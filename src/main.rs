use clap::error::ErrorKind;
use clap::{ArgMatches, Args, CommandFactory, FromArgMatches, Parser as ClapParser, Subcommand};
use colored_json::{ColoredFormatter, CompactFormatter, Styler};
use indicatif::{ProgressBar, ProgressStyle};
use log2src::{
    Cache, CacheEntryInfo, LogCall, LogError, LogFormat, LogLevel, LogMapping, LogMatchOptions,
    LogMatcher, LogRef, LogRefBuilder, ProgressTracker, ProgressUpdate, SourceLanguage,
    StatementRef, CACHE_REVISION,
};
use miette::{miette, IntoDiagnostic, MietteHandlerOpts, Report};
use serde::Serialize;
use serde_json::json;
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::io::{stdout, BufRead, BufReader, Write};
use std::path::Path;
use std::sync::atomic::Ordering;
use std::sync::Arc;
use std::thread::{sleep, JoinHandle};
use std::time::{Duration, Instant};
use std::{env, fs, io, path::PathBuf};

fn get_footer() -> String {
    let mut footer = String::new();
    if let Ok(cache) = Cache::locate() {
        footer.push_str("Paths:\n");
        footer.push_str(
            format!(
                "    Cache directory: {}\n",
                cache.location.to_string_lossy()
            )
            .as_str(),
        );
    }
    footer.push_str("\nFor more information, see https://github.com/ttiimm/log2src\n");
    footer
}

/// The log2src command maps log statements back to the source code that emitted them.
#[derive(ClapParser)]
#[command(author, version, about, long_about)]
#[command(after_help = get_footer())]
struct Cli {
    /// The source directories to map logs onto
    #[arg(short = 'd', long = "source", value_name = "SOURCE", global = true)]
    sources: Vec<String>,

    /// Print progress information to standard error
    #[arg(short, long, global = true)]
    verbose: bool,

    /// Do not read or write the cache of log statements.  With `cache update`, rebuild the
    /// entries from scratch instead of reading them first.
    #[arg(long, global = true)]
    no_cache: bool,

    #[command(subcommand)]
    command: Command,

    /// The names of the sub-commands that were given, like `["cache", "update"]`.
    #[arg(skip)]
    command_path: Vec<String>,
}

#[derive(Subcommand)]
enum Command {
    /// Map log messages to the source code that emitted them
    Match(MatchArgs),
    /// Print the log statements found in the source directories
    Statements(StatementsArgs),
    /// Print the logging functions/macros/methods called by the statements that have a level,
    /// for each source directory
    Calls,
    /// Find the source file for a path, like one from a stack trace
    Locate(LocateArgs),
    /// Find the statements that could have produced a message, like one copied from a log, a
    /// screenshot, or a GUI, and the sources of the values in it
    Find(FindArgs),
    /// Manage the cache of log statements
    #[command(subcommand)]
    Cache(CacheCommand),
}

#[derive(Args)]
struct MatchArgs {
    /// A log file to use, if not from stdin
    #[arg(short, long, value_name = "LOG", conflicts_with = "message")]
    log: Option<PathBuf>,

    /// A single log message to match, instead of reading a log
    #[arg(short, long, value_name = "MESSAGE")]
    message: Option<String>,

    /// The regex of a log format being used
    #[arg(short, long, value_name = "FORMAT")]
    format: Option<String>,

    /// The first line in the log to use (0 based)
    #[arg(short, long, value_name = "START", conflicts_with = "message")]
    start: Option<usize>,

    /// The number of log messages to process
    #[arg(short, long, value_name = "COUNT", conflicts_with = "message")]
    count: Option<usize>,

    /// Do not extract the values of variables from the messages
    #[arg(long)]
    no_vars: bool,

    /// When no logging call matches a message, look for other statements that could have
    /// produced it, like a `println!()` or the message of an exception that was logged.  This is
    /// slower, since there are a lot of those statements.
    #[arg(long)]
    fallback: bool,
}

#[derive(Args)]
struct StatementsArgs {
    /// Only print statements with these levels
    #[arg(long, value_name = "LEVEL", value_delimiter = ',', ignore_case = true)]
    level: Vec<LogLevel>,

    /// Only print statements in these languages
    #[arg(long, value_name = "LANG", value_delimiter = ',', ignore_case = true)]
    lang: Vec<SourceLanguage>,

    /// Only print statements in this source file
    #[arg(long, value_name = "FILE")]
    file: Option<PathBuf>,

    /// Print the number of statements by language and level instead of the statements
    #[arg(long)]
    summary: bool,
}

#[derive(Args)]
struct FindArgs {
    /// The messages to find
    #[arg(required = true, value_name = "MESSAGE")]
    messages: Vec<String>,

    /// Do not extract the values of variables from the messages
    #[arg(long)]
    no_vars: bool,
}

#[derive(Args)]
struct LocateArgs {
    /// The paths to find
    #[arg(required = true, value_name = "PATH")]
    paths: Vec<PathBuf>,
}

#[derive(Subcommand)]
enum CacheCommand {
    /// Print the location of the cache directory
    Path,
    /// List the entries in the cache, or only the ones for the given sources
    List,
    /// Find the log statements in the given sources and save them to the cache
    Update,
    /// Remove all of the entries in the cache, or only the ones for the given sources
    Clear,
}

fn get_colored_formatter() -> ColoredFormatter<CompactFormatter> {
    let compact_formatter = CompactFormatter {};

    ColoredFormatter::with_styler(compact_formatter, Styler::default())
}

/// Print a value to stdout as a line of JSON.  Returns false if the reader went away, like
/// when piping to `head`, so the caller can stop.
fn print_json<T: Serialize>(value: &T) -> bool {
    let line = get_colored_formatter().to_colored_json_auto(value).unwrap();
    writeln!(stdout().lock(), "{}", line).is_ok()
}

#[must_use]
struct MessageAccumulator {
    log_matcher: LogMatcher,
    log_format: Option<LogFormat>,
    match_options: LogMatchOptions,
    content: String,
    message_count: usize,
    limit: usize,
}

impl MessageAccumulator {
    fn new(
        log_matcher: LogMatcher,
        log_format: Option<LogFormat>,
        match_options: LogMatchOptions,
        limit: usize,
    ) -> Self {
        Self {
            log_matcher,
            log_format,
            match_options,
            content: String::new(),
            message_count: 0,
            limit,
        }
    }

    fn get_log_mapping<'a>(&self, log_ref: LogRef<'a>) -> LogMapping<'a, '_> {
        self.log_matcher
            .match_log_statement(&log_ref, &self.match_options)
            .unwrap_or_else(move || LogMapping {
                log_ref,
                src_ref: None,
                prefix: None,
                variables: vec![],
            })
    }

    fn process_msg(&mut self) {
        if let Some(captures) = self.log_format.as_ref().unwrap().captures(&self.content) {
            self.message_count += 1;
            let log_ref = LogRefBuilder::new().build_from_captures(captures, &self.content);
            let log_mapping = self.get_log_mapping(log_ref);
            let serialized = get_colored_formatter().to_colored_json_auto(&log_mapping);
            println!("{}", serialized.unwrap());
        }
        self.content.clear();
    }

    fn new_msg(&mut self, line: &str) {
        if !self.content.is_empty() {
            self.process_msg();
        }

        self.content.push_str(line);
    }

    fn continued_line(&mut self, line: &str) {
        if self.content.is_empty() {
            return;
        }
        self.content.push('\n');
        self.content.push_str(line);
    }

    fn process_bare_msg(&self, line: &str) {
        let log_ref = LogRefBuilder::new().with_body(Some(line)).build(line);
        let log_mapping = self.get_log_mapping(log_ref);
        println!(
            "{}",
            get_colored_formatter()
                .to_colored_json_auto(&log_mapping)
                .unwrap()
        );
    }

    fn consume_line(&mut self, line: &str) {
        match &self.log_format {
            Some(format) => {
                if format.is_match(line) {
                    self.new_msg(line);
                } else {
                    self.continued_line(line);
                }
            }
            None => {
                self.process_bare_msg(line);
            }
        }
    }

    fn flush(&mut self) {
        if !self.content.is_empty() && !self.at_limit() {
            self.process_msg();
        }
    }

    fn at_limit(&self) -> bool {
        self.message_count >= self.limit
    }

    fn eof(mut self) -> miette::Result<()> {
        self.flush();

        if self.log_format.is_some() && self.message_count == 0 {
            Err(LogError::NoLogMessages.into())
        } else {
            Ok(())
        }
    }
}

#[derive(Debug, Serialize)]
struct SerializableDiagnostic {
    message: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    code: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    severity: Option<miette::Severity>,
    #[serde(skip_serializing_if = "Option::is_none")]
    source: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    help: Option<String>,
}

impl From<Report> for SerializableDiagnostic {
    fn from(value: Report) -> Self {
        Self {
            message: value.to_string(),
            code: value.code().map(|c| c.to_string()),
            severity: value.severity(),
            source: value.source().map(|s| s.to_string()),
            help: value.help().map(|h| h.to_string()),
        }
    }
}

#[derive(Debug, Serialize)]
struct ErrorWrapper {
    error: SerializableDiagnostic,
}

/// Print the progress updates from the tracker to stderr until it is dropped.  A step shows a
/// spinner with the time spent on it, and its current part, until it ends or has a known amount
/// of work, which shows a progress bar instead.  Nothing is drawn if stderr is not a terminal,
/// but the result of each step is still printed.
fn spawn_progress_listener(tracker: &mut ProgressTracker) -> JoinHandle<()> {
    let listener = tracker.subscribe();
    std::thread::spawn(move || {
        let mut prefix = String::new();
        let mut spinner: Option<ProgressBar> = None;
        let mut step_start = Instant::now();
        let new_spinner = |prefix: &str, message: &str, step_start: Instant| {
            let spinner = ProgressBar::new_spinner()
                .with_elapsed(step_start.elapsed())
                .with_prefix(prefix.to_string())
                .with_message(message.to_string())
                .with_style(
                    ProgressStyle::with_template("{prefix}... {spinner} {msg} ({elapsed})")
                        .unwrap(),
                );
            spinner.enable_steady_tick(Duration::from_millis(100));
            spinner
        };
        for update in listener {
            match update {
                ProgressUpdate::Step(msg) => match &spinner {
                    Some(spinner) => spinner.set_message(msg),
                    None => eprintln!("{}", msg),
                },
                ProgressUpdate::BeginStep(msg) => {
                    step_start = Instant::now();
                    spinner = Some(new_spinner(&msg, "", step_start));
                    prefix = msg;
                }
                ProgressUpdate::EndStep(msg) => {
                    if let Some(spinner) = spinner.take() {
                        spinner.finish_and_clear();
                    }
                    eprintln!("{}... {}", prefix, msg);
                    prefix.clear();
                }
                ProgressUpdate::Work(info) => {
                    let message = spinner.take().map(|spinner| {
                        spinner.finish_and_clear();
                        spinner.message()
                    });
                    // XXX Take the stdout lock so that the actual output does not interfere
                    // with the progress bar updates on stderr.
                    let _stdout_lock = stdout().lock();
                    let template = if info.units == "bytes" {
                        "{prefix}... {bar} {bytes:>10}/{total_bytes:10}"
                    } else {
                        "{prefix}... {bar} {pos:>7}/{len:7}"
                    };
                    let bar = ProgressBar::new(info.total)
                        .with_prefix(prefix.clone())
                        .with_style(ProgressStyle::with_template(template).unwrap());
                    while info.is_in_progress() {
                        bar.set_position(info.completed.load(Ordering::Relaxed));
                        sleep(Duration::from_millis(33));
                    }
                    bar.finish_and_clear();
                    // The step can still have work to do after this, like the post-processing
                    // after reading the cache.
                    spinner = message.map(|message| new_spinner(&prefix, &message, step_start));
                }
            }
        }
    })
}

/// How the cache is used when building a LogMatcher.
#[derive(Copy, Clone, PartialEq)]
enum CacheMode {
    /// Load the statements from the cache and save them if anything changed.
    ReadWrite,
    /// Load the statements from the cache and always save them.
    ForceWrite,
    /// Do not load the statements from the cache, but always save them.
    Rebuild,
    /// Do not touch the cache.
    Disabled,
}

/// Find the log statements in the source trees, using the cache when possible.
fn build_log_matcher(
    sources: &[String],
    verbose: bool,
    cache_mode: CacheMode,
    require_statements: bool,
    tracker: &ProgressTracker,
) -> miette::Result<LogMatcher> {
    let mut log_matcher = LogMatcher::new();
    for source in sources {
        log_matcher
            .add_root(&PathBuf::from(source))
            .into_diagnostic()?;
    }

    // Saving is all that is wanted in these modes, so not being able to is an error, while the
    // other modes can do without the cache.
    let must_save = matches!(cache_mode, CacheMode::ForceWrite | CacheMode::Rebuild);
    let cache = if cache_mode == CacheMode::Disabled {
        None
    } else {
        match Cache::open() {
            Ok(cache) => Some(cache),
            Err(err) if must_save => return Err(err.into()),
            Err(err) => {
                if verbose {
                    eprintln!("{:?}", Report::new(err));
                }
                None
            }
        }
    };

    let load_from = cache.as_ref().filter(|_| cache_mode != CacheMode::Rebuild);
    let mut summary = log_matcher.refresh(load_from, tracker);
    for err in summary.cache_errors.drain(..) {
        let report = Report::new(err);
        if verbose
            || report.severity().unwrap_or(miette::Severity::Error) != miette::Severity::Advice
        {
            eprintln!("{:?}", report);
        }
    }
    summary
        .extract
        .errors
        .drain(..)
        .for_each(|err| eprintln!("{:?}", Report::new(err)));
    if require_statements && log_matcher.is_empty() {
        return Err(LogError::NoLogStatements.into());
    }

    if summary.changes() > 0 || must_save {
        if let Some(cache) = &cache {
            let res = log_matcher.cache_to(cache, tracker);
            if let Err(err) = res {
                if must_save {
                    return Err(err.into());
                }
                eprintln!("{:?}", Report::new(err));
            }
        }
    }

    Ok(log_matcher)
}

/// Build a LogMatcher for the sources given on the command line, printing progress if asked.
fn load_log_matcher(
    cli: &Cli,
    cache_mode: CacheMode,
    require_statements: bool,
) -> miette::Result<LogMatcher> {
    if cli.sources.is_empty() {
        // Report the error against the sub-command so its usage is printed.
        let mut command = Cli::command();
        command.build();
        let mut sub_command = &mut command;
        for name in &cli.command_path {
            sub_command = sub_command.find_subcommand_mut(name).unwrap();
        }
        sub_command
            .error(
                ErrorKind::MissingRequiredArgument,
                "at least one source directory must be given with '--source <SOURCE>'",
            )
            .exit();
    }
    if !require_statements {
        // When statements are required, a typo is reported as there being no statements.
        // Otherwise, it looks like a source tree that just doesn't have any.
        if let Some(missing) = cli
            .sources
            .iter()
            .find(|source| !Path::new(source).exists())
        {
            return Err(miette!("source directory \"{}\" does not exist", missing));
        }
    }

    let mut tracker = ProgressTracker::new();
    let listener_thread = cli.verbose.then(|| spawn_progress_listener(&mut tracker));
    let cache_mode = if cli.no_cache {
        match cache_mode {
            CacheMode::ForceWrite | CacheMode::Rebuild => CacheMode::Rebuild,
            _ => CacheMode::Disabled,
        }
    } else {
        cache_mode
    };
    let matcher_res = build_log_matcher(
        &cli.sources,
        cli.verbose,
        cache_mode,
        require_statements,
        &tracker,
    );
    // Nothing else reports progress, so close the channel and wait for the listener to print
    // the remaining updates.  Otherwise, they are lost if the program exits early.
    drop(tracker);
    if let Some(handle) = listener_thread {
        let _ = handle.join();
    }
    matcher_res
}

fn run_match(cli: &Cli, args: &MatchArgs) -> miette::Result<()> {
    let log_format: Option<LogFormat> = if let Some(format) = &args.format {
        Some(format.as_str().try_into()?)
    } else {
        None
    };

    let reader: Box<dyn io::Read> = match (&args.log, &args.message) {
        (_, Some(message)) => Box::new(io::Cursor::new(message.clone().into_bytes())),
        (None, None) => Box::new(io::stdin()),
        (Some(filename), None) => {
            let path = PathBuf::from(filename);
            match fs::File::open(&path) {
                Ok(file) => Box::new(file),
                Err(err) => {
                    return Err(LogError::CannotReadLogFile {
                        path,
                        source: err.into(),
                    }
                    .into());
                }
            }
        }
    };

    let log_matcher = load_log_matcher(cli, CacheMode::ReadWrite, true)?;

    let start = args.start.unwrap_or(0);
    let count = args.count.unwrap_or(usize::MAX);
    let match_options = LogMatchOptions {
        extract_variables: !args.no_vars,
        fallback: args.fallback,
    };
    let mut accumulator = MessageAccumulator::new(log_matcher, log_format, match_options, count);

    if let (Some(message), None) = (&args.message, &args.format) {
        // This is a single message, even if it has more than one line.
        accumulator.process_bare_msg(message.trim_end_matches(['\r', '\n']));
        return finish_match(cli, accumulator);
    }

    let reader = BufReader::new(reader);
    for (lineno, line_res) in reader.lines().skip(start).enumerate() {
        if accumulator.at_limit() {
            break;
        }
        match line_res {
            Ok(line) => accumulator.consume_line(&line),
            Err(err) => {
                accumulator.flush();
                let report: Report = LogError::UnableToReadLine {
                    line: lineno,
                    source: err.into(),
                }
                .into();
                let wrapper = ErrorWrapper {
                    error: SerializableDiagnostic::from(report),
                };
                println!(
                    "{}",
                    get_colored_formatter()
                        .to_colored_json_auto(&wrapper)
                        .unwrap()
                );
            }
        }
    }

    finish_match(cli, accumulator)
}

fn finish_match(cli: &Cli, accumulator: MessageAccumulator) -> miette::Result<()> {
    let retval = accumulator.eof();
    if cli.verbose {
        eprintln!("{}", log2src::take_match_stats());
    }
    retval
}

fn run_statements(cli: &Cli, args: &StatementsArgs) -> miette::Result<()> {
    let log_matcher = load_log_matcher(cli, CacheMode::ReadWrite, true)?;

    let mut statements: Vec<StatementRef> = match &args.file {
        Some(path) => {
            let Some(found) = log_matcher.find_file(path) else {
                return Err(miette!("cannot find source file \"{}\"", path.display()));
            };
            found
                .statements()
                .into_iter()
                .flat_map(|sif| sif.statements())
                .collect()
        }
        None => log_matcher.statements().collect(),
    };
    statements.retain(|stmt| {
        (args.level.is_empty() || args.level.contains(&stmt.level))
            && (args.lang.is_empty() || args.lang.contains(&stmt.language()))
    });
    statements.sort_by(|lhs, rhs| {
        (lhs.source_path(), lhs.line_no, lhs.column).cmp(&(
            rhs.source_path(),
            rhs.line_no,
            rhs.column,
        ))
    });

    if args.summary {
        let mut by_language: BTreeMap<&str, BTreeMap<String, usize>> = BTreeMap::new();
        for stmt in &statements {
            *by_language
                .entry(stmt.language().as_str())
                .or_default()
                .entry(format!("{:?}", stmt.level))
                .or_default() += 1;
        }
        let files: BTreeSet<&str> = statements.iter().map(|stmt| stmt.source_path()).collect();
        let summary = json!({
            "statements": statements.len(),
            "files": files.len(),
            "byLanguage": by_language,
        });
        print_json(&summary);
        return Ok(());
    }

    for stmt in statements {
        if !print_json(&stmt) {
            break;
        }
    }

    Ok(())
}

/// A line of output from the `calls` sub-command.
#[derive(Serialize)]
struct CallOutput<'a> {
    root: Cow<'a, str>,
    name: &'a str,
    #[serde(flatten)]
    log_call: &'a LogCall,
}

fn run_calls(cli: &Cli) -> miette::Result<()> {
    let log_matcher = load_log_matcher(cli, CacheMode::ReadWrite, true)?;

    for (root, log_calls) in log_matcher.log_calls() {
        for (name, log_call) in log_calls {
            let result = CallOutput {
                root: root.to_string_lossy(),
                name,
                log_call,
            };
            if !print_json(&result) {
                return Ok(());
            }
        }
    }

    Ok(())
}

fn run_locate(cli: &Cli, args: &LocateArgs) -> miette::Result<()> {
    let log_matcher = load_log_matcher(cli, CacheMode::ReadWrite, false)?;

    for path in &args.paths {
        let found = log_matcher.find_file(path);
        let result = json!({
            "path": path.to_string_lossy(),
            "file": found.map(|found| found.path.to_string_lossy().to_string()),
        });
        if !print_json(&result) {
            break;
        }
    }

    Ok(())
}

fn run_find(cli: &Cli, args: &FindArgs) -> miette::Result<()> {
    let log_matcher = load_log_matcher(cli, CacheMode::ReadWrite, false)?;

    for message in &args.messages {
        let result = json!({
            "message": message,
            "sources": log_matcher.find_message_sources(message, !args.no_vars),
        });
        if !print_json(&result) {
            break;
        }
    }

    Ok(())
}

/// The files in the cache directory whose names match the given predicate, sorted.
fn cache_files(cache: &Cache, predicate: impl Fn(&str) -> bool) -> Vec<PathBuf> {
    let Ok(dir) = fs::read_dir(&cache.location) else {
        return vec![];
    };
    let mut retval: Vec<PathBuf> = dir
        .filter_map(|entry| entry.ok())
        .map(|entry| entry.path())
        .filter(|path| {
            path.is_file()
                && path
                    .file_name()
                    .and_then(|name| name.to_str())
                    .is_some_and(&predicate)
        })
        .collect();
    retval.sort();
    retval
}

/// The databases in the cache, or only the ones for the given sources, with what they hold if
/// they can be read.  Nested roots are merged when they are cached, so a source matches the
/// entry of any root that contains it or that it contains.
fn cache_entries(
    cache: &Cache,
    sources: &[String],
) -> Vec<(PathBuf, Result<CacheEntryInfo, LogError>)> {
    let entries = cache_files(cache, |name| name.ends_with(".db"))
        .into_iter()
        .map(|entry_path| {
            let info = CacheEntryInfo::read(&entry_path);
            (entry_path, info)
        });
    if sources.is_empty() {
        return entries.collect();
    }

    let sources: Vec<PathBuf> = sources
        .iter()
        .map(|source| {
            let path = Path::new(source);
            path.canonicalize().unwrap_or(path.to_owned())
        })
        .collect();
    // The hash of a root is in the name of each of its databases, one for each layout of the
    // tables.
    let source_hashes: Vec<String> = sources
        .iter()
        .filter_map(|source| Cache::entry_root_hash(&cache.entry_path(source)).map(str::to_string))
        .collect();
    entries
        .filter(|(entry_path, info)| {
            let Some(root) = info.as_ref().ok().and_then(|info| info.root.as_ref()) else {
                // One that this build can't read, like one with another layout, is only known
                // by the hash of its root.
                return Cache::entry_root_hash(entry_path)
                    .is_some_and(|hash| source_hashes.iter().any(|source| source == hash));
            };
            let root = Path::new(root);
            sources
                .iter()
                .any(|source| source.starts_with(root) || root.starts_with(source))
        })
        .collect()
}

/// Print what each cache entry holds.
fn list_cache_entries(cache: &Cache, sources: &[String]) -> miette::Result<()> {
    for (entry_path, info) in cache_entries(cache, sources) {
        let size: u64 = std::iter::once(entry_path.clone())
            .chain(Cache::entry_sidecars(&entry_path))
            .filter_map(|path| fs::metadata(path).ok())
            .map(|meta| meta.len())
            .sum();
        let result = match info {
            Ok(info) => json!({
                "entry": entry_path.to_string_lossy(),
                "root": info.root,
                "revisions": info.revisions,
                "timestamp": info.last_sync,
                "files": info.files,
                "size": size,
                "stale": !info.revisions.contains(&CACHE_REVISION),
            }),
            Err(err) => json!({
                "entry": entry_path.to_string_lossy(),
                "size": size,
                "error": err.to_string(),
            }),
        };
        if !print_json(&result) {
            break;
        }
    }

    Ok(())
}

fn run_cache(cli: &Cli, command: &CacheCommand) -> miette::Result<()> {
    let cache = Cache::locate()?;
    match command {
        CacheCommand::Path => {
            let _ = writeln!(stdout().lock(), "{}", cache.location.display());
        }
        CacheCommand::List => {
            list_cache_entries(&cache, &cli.sources)?;
        }
        CacheCommand::Update => {
            load_log_matcher(cli, CacheMode::ForceWrite, false)?;
            list_cache_entries(&cache, &cli.sources)?;
        }
        CacheCommand::Clear => {
            let entries = cache_entries(&cache, &cli.sources);
            for (entry_path, _) in &entries {
                Cache::remove_entry(entry_path).map_err(|err| LogError::FailedToWriteCache {
                    source: Arc::new(err),
                })?;
                if cli.verbose {
                    eprintln!("Removed {}", entry_path.display());
                }
            }
            if cli.sources.is_empty() {
                // The files that the roots were cached in before there was a database for each
                // one, and the temporary files left behind if saving one was interrupted.
                for path in cache_files(&cache, |name| {
                    name.starts_with("cache.")
                        || (name.starts_with(".tmp") && name.ends_with(".tmp"))
                }) {
                    fs::remove_file(&path).map_err(|err| LogError::FailedToWriteCache {
                        source: Arc::new(err),
                    })?;
                    if cli.verbose {
                        eprintln!("Removed {}", path.display());
                    }
                }
            }
        }
    }

    Ok(())
}

fn main() -> miette::Result<()> {
    let _ = miette::set_hook(Box::new(move |_| {
        Box::new(
            MietteHandlerOpts::new()
                .width(env::var("COLS").unwrap_or_default().parse().unwrap_or(80))
                .break_words(false)
                .build(),
        )
    }));

    let matches = Cli::command().get_matches();
    let mut cli = Cli::from_arg_matches(&matches).unwrap_or_else(|err| err.exit());
    let mut sub_matches: &ArgMatches = &matches;
    while let Some((name, next)) = sub_matches.subcommand() {
        cli.command_path.push(name.to_string());
        sub_matches = next;
    }

    match &cli.command {
        Command::Match(args) => run_match(&cli, args),
        Command::Statements(args) => run_statements(&cli, args),
        Command::Calls => run_calls(&cli),
        Command::Locate(args) => run_locate(&cli, args),
        Command::Find(args) => run_find(&cli, args),
        Command::Cache(command) => run_cache(&cli, command),
    }
}
