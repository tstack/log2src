use directories::ProjectDirs;
use itertools::Itertools;
use miette::Diagnostic;
use rayon::prelude::*;
use regex::{Captures, Regex};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::cmp::{Ordering, Reverse};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::error::Error;
use std::ffi::{OsStr, OsString};
use std::fs::File;
use std::ops::{Deref, Range};
use std::path::{Component, Path, PathBuf};
use std::sync::{Arc, LazyLock, Mutex, OnceLock, PoisonError, RwLock};
use std::time::{Duration, SystemTime, UNIX_EPOCH};
use std::{fs, io};
use thiserror::Error;
use tree_sitter::{Language, Query};

mod cache_db;
mod code_source;
mod java_symbols;
mod log_format;
mod match_stats;
mod message_source;
mod prefilter;
mod progress;
mod source_hier;
mod source_query;
mod source_ref;
mod statement_changes;
mod value_kind;
mod wrappers;

// TODO: doesn't need to be exposed if we can clean up the arguments to do_mapping
use crate::java_symbols::{JavaSymbols, MessageRef, StringConstant};
use crate::prefilter::{Prefilter, StatementID};
use crate::progress::WorkGuard;
use crate::source_hier::{
    ScanEvent, SourceFileID, SourceHierContent, SourceHierTree, TreeEntry, TreeEntryFile,
};
use crate::source_query::ConcatPart;
use crate::source_ref::{ChainFrame, FormatArgument, Splice};
use crate::value_kind::SplitOrder;
pub use cache_db::CacheEntryInfo;
use cache_db::{CacheDb, FileKey, FileRow, LoadedFile};
pub use code_source::CodeSource;
pub use log_format::LogFormat;
pub use match_stats::{match_stats, take_match_stats, MatchStats, PhaseStats};
use match_stats::{Outcome, Step};
pub use message_source::{find_message_sources, MessageSource};
pub use progress::ProgressTracker;
pub use progress::ProgressUpdate;
pub use progress::WorkInfo;
use source_query::QueryResult;
pub use source_query::SourceQuery;
pub use source_ref::{LogLevel, MessageCategory, Quality, Statement};
pub use statement_changes::{DetachedChanges, PreviousMatch, Recheck, StatementChanges};

#[derive(Error, Debug, Diagnostic, Clone, Default)]
pub enum LogError {
    #[default]
    #[error("unknown error")]
    Unknown,
    #[error("unable to read line {line}")]
    UnableToReadLine { line: usize, source: Arc<io::Error> },
    #[error("invalid log format regular expression")]
    InvalidFormatRegex { source: regex::Error },
    #[error("unknown capture in log format: {name}")]
    #[diagnostic(help(
        "The supported captures are: timestamp, thread, level, file, line, method, and body"
    ))]
    UnknownFormatCapture { name: String },
    #[error("log format is missing capture: {name}")]
    #[diagnostic(help("A log format must have a 'body' capture at a minimum"))]
    FormatMissingCapture { name: String },
    #[error("\"{path}\" is already covered by \"{root}\"")]
    PathExists { path: PathBuf, root: PathBuf },
    #[error("cannot read source file \"{path}\"")]
    #[diagnostic(severity(warning))]
    CannotReadSourceFile {
        path: PathBuf,
        source: Arc<io::Error>,
    },
    #[error("cannot read log file \"{path}\"")]
    CannotReadLogFile {
        path: PathBuf,
        source: Arc<io::Error>,
    },
    #[error("no log statements found")]
    #[diagnostic(help(
        "\
    Make sure the source path is valid and refers to a tree with \
    supported source code and logging statements"
    ))]
    NoLogStatements,
    #[error("cannot access path \"{path}\"")]
    #[diagnostic(severity(warning))]
    CannotAccessPath {
        path: PathBuf,
        source: Arc<io::Error>,
    },
    #[error("unsupported file type \"{name}\"")]
    UnsupportedFileType { name: String },
    #[error("no log messages found in input")]
    #[diagnostic(help("Make sure the log format matches the input"))]
    NoLogMessages,
    #[error("failed to find user cache directory")]
    #[diagnostic(severity(warning))]
    CannotFindCache,
    #[error("failed to create cache directory \"{path}\"")]
    #[diagnostic(severity(warning))]
    CannotCreateCache {
        path: PathBuf,
        source: Arc<dyn Error + Send + Sync>,
    },
    #[error("failed to write cache file")]
    #[diagnostic(severity(warning))]
    FailedToWriteCache {
        source: Arc<dyn Error + Send + Sync>,
    },
    #[error("outdated cache file \"{path}\"")]
    #[diagnostic(severity(info))]
    OldCacheEntry { path: PathBuf },
    #[error("failed to read cache file \"{path}\"")]
    #[diagnostic(severity(warning))]
    FailedToReadCache {
        path: PathBuf,
        source: Arc<dyn Error + Send + Sync>,
    },
    #[error("the SQLite library is not thread-safe, so log statements are not cached")]
    #[diagnostic(severity(warning))]
    CacheNotThreadSafe,
}

/// Handle for the source tree cache
pub struct Cache {
    pub location: PathBuf,
}

impl Cache {
    /// Try to get a handle on the cache in the user's default location, for loading and saving
    /// log statements.
    pub fn open() -> Result<Cache, LogError> {
        let retval = Self::locate()?;
        if !cache_db::is_threadsafe() {
            return Err(LogError::CacheNotThreadSafe);
        }
        Ok(retval)
    }

    /// The cache in the user's default location, for managing its entries, like listing or
    /// removing them, which is done from one thread, so it does not need a thread-safe SQLite
    /// library like [`Self::open()`] does.
    pub fn locate() -> Result<Cache, LogError> {
        // XXX we don't own log2src.org
        let project_dirs =
            ProjectDirs::from("org", "log2src", "log2src").ok_or(LogError::CannotFindCache {})?;
        let location = project_dirs.cache_dir().to_path_buf();
        Ok(Cache { location })
    }

    /// Remove the databases that no process has used for a while, along with the files of the
    /// roots that were cached before there was a database for each one.  It's done once for
    /// each location, the first time something is saved to it.
    fn sweep_once(&self) {
        static SWEPT: LazyLock<Mutex<HashSet<PathBuf>>> = LazyLock::new(Mutex::default);
        let first = SWEPT
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .insert(self.location.clone());
        if first {
            self.sweep(SystemTime::now());
        }
    }

    fn sweep(&self, now: SystemTime) {
        let Ok(dir) = fs::read_dir(&self.location) else {
            return;
        };
        for entry in dir.filter_map(Result::ok) {
            let path = entry.path();
            let Some(name) = path.file_name().and_then(OsStr::to_str) else {
                continue;
            };
            let age = entry
                .metadata()
                .and_then(|meta| meta.modified())
                .ok()
                .and_then(|modified| now.duration_since(modified).ok())
                .unwrap_or_default();
            if name.ends_with(".db") {
                if age > cache_db::ENTRY_MAX_AGE {
                    let _ = cache_db::remove_db(&path);
                }
            } else if name.starts_with("cache.")
                || (name.starts_with(".tmp")
                    && name.ends_with(".tmp")
                    && age > cache_db::GC_INTERVAL)
            {
                // A root's cache from before there was a database for each one, or one that
                // was left behind when saving it was interrupted.
                let _ = fs::remove_file(&path);
            }
        }
    }

    /// The path of the database that holds the log statements for the given source root.
    pub fn entry_path(&self, root: &Path) -> PathBuf {
        let root = root.canonicalize().unwrap_or(root.to_owned());
        self.location.join(to_cached_name(&root))
    }

    /// The files that SQLite keeps next to the database at `path`, see [`Self::entry_path()`].
    pub fn entry_sidecars(path: &Path) -> impl Iterator<Item = PathBuf> {
        cache_db::sidecar_paths(path).into_iter()
    }

    /// The hash of the root in the name of the database at `path`, see [`Self::entry_path()`],
    /// which is the same for the databases of the root with any layout of the tables.
    pub fn entry_root_hash(path: &Path) -> Option<&str> {
        let name = path.file_name()?.to_str()?.strip_suffix(".db")?;
        let (rest, version) = name.rsplit_once(".v")?;
        if version.is_empty() || !version.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        let hash = rest.get(rest.len().checked_sub(ENTRY_HASH_DIGITS)?..)?;
        let before = &rest[..rest.len() - hash.len()];
        (hash.bytes().all(|b| b.is_ascii_hexdigit())
            && (before.is_empty() || before.ends_with('-')))
        .then_some(hash)
    }

    /// Remove the database at `path`, see [`Self::entry_path()`], with the files next to it.
    pub fn remove_entry(path: &Path) -> io::Result<()> {
        cache_db::remove_db(path)
    }
}

/// The revision of what extraction produces, which is bumped whenever that changes.  A cache
/// database keeps what each revision extracted separately, and only this one's are used.
pub const CACHE_REVISION: u32 = 90;

/// A log statement and the file it is in, which has the details shared by all of the
/// statements in the file.  This is what the matching API returns, and it serializes to a
/// self-contained description of the statement for the JSON output.
#[derive(Copy, Clone, Debug)]
pub struct StatementRef<'s> {
    pub file: &'s StatementsInFile,
    pub stmt: &'s Statement,
}

impl<'s> StatementRef<'s> {
    pub fn source_path(&self) -> &'s str {
        &self.file.path
    }

    pub fn language(&self) -> SourceLanguage {
        self.file.language
    }
}

impl Serialize for StatementRef<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeStruct;

        let stmt = self.stmt;
        // The fields used for matching, like the segments and the kinds of the arguments, are
        // left out: they are internal, and `LogMapping::variables` has what they found.
        let mut state = serializer.serialize_struct("StatementRef", 14)?;
        state.serialize_field("sourcePath", self.source_path())?;
        state.serialize_field("language", &self.language())?;
        state.serialize_field("lineNumber", &stmt.line_no)?;
        state.serialize_field("endLineNumber", &stmt.end_line_no)?;
        state.serialize_field("column", &stmt.column)?;
        state.serialize_field("name", &stmt.name)?;
        state.serialize_field("qualifiedName", &stmt.qualified_name)?;
        state.serialize_field("blockId", &stmt.block_id)?;
        state.serialize_field("text", &stmt.text)?;
        state.serialize_field("level", &stmt.level)?;
        state.serialize_field("category", &stmt.category)?;
        state.serialize_field("callName", &stmt.call_name)?;
        state.serialize_field("pattern", &stmt.pattern_source())?;
        if !stmt.call_chain.is_empty() {
            state.serialize_field("callChain", &stmt.call_chain)?;
        }
        if !stmt.continuations.is_empty() {
            state.serialize_field("continuations", &stmt.continuations)?;
        }
        state.end()
    }
}

impl Deref for StatementRef<'_> {
    type Target = Statement;

    fn deref(&self) -> &Statement {
        self.stmt
    }
}

/// Collection of log statements in a single source file
#[derive(Debug, Serialize, Deserialize)]
pub struct StatementsInFile {
    /// The path of the file.  Like `id` and `epoch`, it is not part of what is cached for the
    /// file's contents, see [`cache_db`], but kept with the file's row.
    #[serde(skip)]
    pub path: String,
    pub language: SourceLanguage,
    #[serde(skip)]
    id: SourceFileID,
    /// The [`SourceHierTree::epoch()`] that `id` was given out in, for [`StatementId`].
    #[serde(skip)]
    epoch: u64,
    /// The statements with a string-literal message.  Use `statements()` to also get the ones
    /// whose message is a constant.
    log_statements: Vec<Statement>,
    /// The locations, as line and column, of the statements whose level comes from an
    /// argument, like `syslog(LOG_ERR, ...)`, instead of the name of the call.  Those levels
    /// are never pruned by `prune_log_calls()`.
    arg_levels: BTreeSet<(usize, usize)>,
    /// The statements whose message is a constant, or a concatenation with constants in it.
    /// The constants are usually defined in other files, so these are rebuilt by
    /// `SourceTree::resolve_message_refs()` instead of cached.
    #[serde(skip)]
    resolved_statements: Vec<Statement>,
    /// The statements derived from the ones in this file for calls that pass a string for a
    /// placeholder, which can be in other files, so these are rebuilt by
    /// `SourceTree::derive_call_statements()` instead of cached.  They are only used for
    /// matching, not listed with the other statements.
    #[serde(skip)]
    derived_statements: Vec<Statement>,
    /// The [`content_key()`] of each of `resolved_statements` and `derived_statements`, for
    /// [`StatementId`].  Unlike the statements with a string-literal message, which only depend
    /// on this file, the others come and go with other files, so their places in the lists do
    /// not name them. Set by `rekey()` after rebuilding and classifying the statements.
    #[serde(skip)]
    resolved_keys: Vec<u64>,
    #[serde(skip)]
    derived_keys: Vec<u64>,
    /// The Linux kernel continuations without any literal text, like `pr_cont(" %s", x)` or
    /// `pr_cont("\n")`, which are not matched to log messages on their own, but are joined to
    /// the line that an earlier statement started, see `join_continued_lines()`.
    bare_continuations: Vec<Statement>,
    /// The C and C++ macros defined in this file that pass their arguments to another call.
    macros: Vec<wrappers::MacroWrapper>,
    /// The Java string constants defined in this file.
    constants: Vec<StringConstant>,
    /// The Java log calls in this file whose message is a constant.
    message_refs: Vec<MessageRef>,
    /// The Java log statements in this file whose message is a concatenation with a piece that
    /// could be a constant, like `PREFIX + ": " + name`.
    constant_concats: Vec<ConstantConcat>,
}

/// A Java log statement whose message is a concatenation with a piece that could be a
/// constant.  Until the constants are known, every piece that is not a literal is a
/// placeholder, so `LOAD_BALANCING_PREFIX + ": " + node` would be `"{}: {}"`, which matches
/// nearly anything.  See `Statement::with_constants()`.
#[derive(Debug, Serialize, Deserialize)]
struct ConstantConcat {
    stmt: Statement,
    parts: Vec<ConcatPart>,
}

impl StatementsInFile {
    /// Iterate over all of the statements, paired with the file's language and whether their
    /// level came from an argument, for `prune_log_calls()`.
    fn statements_for_pruning(
        &mut self,
    ) -> impl Iterator<Item = (&mut Statement, SourceLanguage, bool)> {
        let arg_levels = &self.arg_levels;
        let language = self.language;
        self.log_statements
            .iter_mut()
            .chain(self.resolved_statements.iter_mut())
            .map(move |stmt| {
                let from_arg = arg_levels.contains(&(stmt.line_no, stmt.column));
                (stmt, language, from_arg)
            })
    }

    /// Iterate over all of the statements, the ones with a string-literal message first.
    pub fn statements(&self) -> impl Iterator<Item = StatementRef<'_>> {
        self.log_statements
            .iter()
            .chain(self.resolved_statements.iter())
            .map(move |stmt| StatementRef { file: self, stmt })
    }

    /// Iterate over the statements that log messages are matched against, which are the ones
    /// from `statements()` followed by the derived ones.
    fn matchable_statements(&self) -> impl Iterator<Item = StatementRef<'_>> {
        self.statements().chain(
            self.derived_statements
                .iter()
                .map(move |stmt| StatementRef { file: self, stmt }),
        )
    }

    /// Get a statement by its index in `matchable_statements()`.
    fn statement(&self, index: usize) -> Option<StatementRef<'_>> {
        let resolved_start = self.log_statements.len();
        let derived_start = resolved_start + self.resolved_statements.len();
        let stmt = if index < resolved_start {
            self.log_statements.get(index)
        } else if index < derived_start {
            self.resolved_statements.get(index - resolved_start)
        } else {
            self.derived_statements.get(index - derived_start)
        }?;
        Some(StatementRef { file: self, stmt })
    }

    /// The index in `matchable_statements()` of a statement in this file, or `None` if it is
    /// not one of them.
    fn index_of(&self, stmt: &Statement) -> Option<usize> {
        let addr = stmt as *const Statement as usize;
        let size = size_of::<Statement>();
        let mut base = 0;
        for stmts in [
            &self.log_statements,
            &self.resolved_statements,
            &self.derived_statements,
        ] {
            let start = stmts.as_ptr() as usize;
            if (start..start + stmts.len() * size).contains(&addr) {
                return Some(base + (addr - start) / size);
            }
            base += stmts.len();
        }
        None
    }

    /// The kind and slot, see [`StatementId`], of the statement at `index` in
    /// `matchable_statements()`.
    fn key_at(&self, index: usize) -> Option<(StatementKind, u64)> {
        debug_assert_eq!(self.resolved_keys.len(), self.resolved_statements.len());
        debug_assert_eq!(self.derived_keys.len(), self.derived_statements.len());
        let resolved_start = self.log_statements.len();
        let derived_start = resolved_start + self.resolved_statements.len();
        if index < resolved_start {
            Some((StatementKind::Literal, index as u64))
        } else if index < derived_start {
            let key = self.resolved_keys.get(index - resolved_start)?;
            Some((StatementKind::Resolved, *key))
        } else {
            let key = self.derived_keys.get(index - derived_start)?;
            Some((StatementKind::Derived, *key))
        }
    }

    /// The index in `matchable_statements()` of the statement with the kind and slot, see
    /// [`StatementId`].  Two resolved or derived statements with the same key are the same
    /// statement, as far as matching goes, so the first is taken.
    fn index_for(&self, kind: StatementKind, slot: u64) -> Option<usize> {
        let resolved_start = self.log_statements.len();
        let derived_start = resolved_start + self.resolved_statements.len();
        match kind {
            StatementKind::Literal => usize::try_from(slot)
                .ok()
                .filter(|index| *index < resolved_start),
            StatementKind::Resolved => self
                .resolved_keys
                .iter()
                .position(|key| *key == slot)
                .map(|pos| resolved_start + pos),
            StatementKind::Derived => self
                .derived_keys
                .iter()
                .position(|key| *key == slot)
                .map(|pos| derived_start + pos),
        }
    }

    /// Compute `resolved_keys` and `derived_keys` for the statements in the lists now.
    fn rekey(&mut self) {
        self.resolved_keys = self.resolved_statements.iter().map(content_key).collect();
        self.derived_keys = self.derived_statements.iter().map(content_key).collect();
    }

    fn to_lookup_pair(&self) -> Option<(String, SourceFileID)> {
        PATH_TO_NAME_REGEX
            .captures(&self.path)
            .into_iter()
            .flat_map(|caps| caps.get(1))
            .map(|name_match| (name_match.as_str().to_owned(), self.id))
            .next()
    }
}

/// A file found by [`LogMatcher::find_file()`]: the root it is under, its ID in that root's
/// tree and its path.
#[derive(Clone, Debug)]
pub struct FoundFile<'a> {
    pub root: &'a SourceTree,
    pub id: SourceFileID,
    pub path: PathBuf,
}

/// Every file found in a tree, in any language and whether or not it could be read, so that
/// [`LogMatcher::find_file()`] can find any file without walking the tree.  The files are kept
/// by name with the directory they are in, relative to the root, and each directory is stored
/// once, since most of them hold several files.  The names are kept as they are, since they
/// might not be UTF-8.
#[derive(Debug, Default)]
struct FileIndex {
    /// The directories with files, relative to the root.
    dirs: Vec<OsString>,
    /// The index of each of `dirs`, to add files.  It isn't cached, so it is rebuilt when a file
    /// is first added after loading.
    dir_ids: HashMap<OsString, u32>,
    /// The files by name, with their IDs and the indexes of their directories.
    files: HashMap<OsString, Vec<(SourceFileID, u32)>>,
}

impl FileIndex {
    /// The directory of a root that is a file itself.
    const ROOT_FILE: u32 = u32::MAX;

    /// Add the file at `path`, under `root_path`.  A file that could not be read is scanned
    /// again on the next run with the same ID, so it is only added once.
    fn add(&mut self, root_path: &Path, path: &Path, id: SourceFileID) -> bool {
        let (Some(name), Ok(rel_path)) = (path.file_name(), path.strip_prefix(root_path)) else {
            return false;
        };
        let dir = match rel_path.parent() {
            None => Self::ROOT_FILE,
            Some(dir) => {
                if self.dir_ids.len() != self.dirs.len() {
                    self.dir_ids = (0..)
                        .zip(&self.dirs)
                        .map(|(index, dir)| (dir.clone(), index))
                        .collect();
                }
                let dir = dir.as_os_str();
                match self.dir_ids.get(dir) {
                    Some(index) => *index,
                    None => {
                        let index = self.dirs.len() as u32;
                        self.dirs.push(dir.to_os_string());
                        self.dir_ids.insert(dir.to_os_string(), index);
                        index
                    }
                }
            }
        };
        let files = self.files.entry(name.to_os_string()).or_default();
        if files.iter().any(|(elem, _)| *elem == id) {
            return false;
        }
        files.push((id, dir));
        true
    }

    /// Remove the file at `path`.  Its directory is kept, since it usually has other files and
    /// the directories are only a small part of the index.
    fn remove(&mut self, path: &Path, id: SourceFileID) {
        let Some(name) = path.file_name() else {
            return;
        };
        if let Some(files) = self.files.get_mut(name) {
            files.retain(|(elem, _)| *elem != id);
            if files.is_empty() {
                self.files.remove(name);
            }
        }
    }

    /// The files named `name` under `root_path`, with their IDs, and the directory and the
    /// subdirectory they are in, which are joined with the name for their paths.
    fn get<'a>(
        &'a self,
        root_path: &'a Path,
        name: &'a OsStr,
    ) -> impl Iterator<Item = (SourceFileID, &'a Path, &'a Path)> + 'a {
        self.files
            .get(name)
            .into_iter()
            .flatten()
            .map(move |(id, dir)| match self.dirs.get(*dir as usize) {
                Some(dir) => (*id, root_path, Path::new(dir)),
                None => (
                    *id,
                    root_path.parent().unwrap_or(Path::new("")),
                    Path::new(""),
                ),
            })
    }
}

impl<'a> FoundFile<'a> {
    /// The log statements in the file, if it has any.
    pub fn statements(&self) -> Option<&'a StatementsInFile> {
        self.root.files_with_statements.get(&self.id)
    }
}

/// Collection of individual source files under a root path
#[derive(Debug)]
pub struct SourceTree {
    pub tree: SourceHierTree,
    pub files_with_statements: HashMap<SourceFileID, StatementsInFile>,
    /// Most log statements only have the file name, so we keep an extra map from the name
    /// to the source file IDs to speed up matches.
    pub file_name_to_sources: HashMap<String, Vec<SourceFileID>>,
    /// Every file found in the tree, see [`FileIndex`].
    found_files: FileIndex,
    /// Finds the candidate statements for matching all of a log message: the logging calls.
    /// The prefilters are reset whenever the statements change and built the first time they
    /// are needed, since building them for a big tree takes a while and the statements usually
    /// change more than once before then, like after loading the cache and again after deriving
    /// the statements for calls through wrappers.
    log_prefilter: OnceLock<Prefilter>,
    /// Finds the statements that are not logging calls that can be matched to all of a log
    /// message when no logging call matches, like a `println!()` or the message of an
    /// exception that was logged, but only when that is asked for, see
    /// [`LogMatchOptions::fallback`].
    fallback_prefilter: OnceLock<Prefilter>,
    /// Finds the candidate statements for the parts of a log message, for
    /// [`message_source::best_log_source`], which only uses the ones with enough literal text.
    find_prefilter: OnceLock<Prefilter>,
    /// Finds the statements that could have written the header of a log message along with its
    /// body, see [`header_reading()`].
    header_prefilter: OnceLock<Prefilter>,
    /// The statements that matched log messages with a given file name and line number.  They
    /// are tried before the prefilter when another message has the same file and line.  An
    /// entry without statements is for a message that matched nothing, so the next ones with
    /// the same file and line are not looked for again.  Cleared whenever the statements change.
    line_cache: RwLock<LineCache>,
    /// The source files that a file name in a log message refers to, sorted, for the names that
    /// were looked up.  A name that is not the name of any file, like a partial path, is looked
    /// for in all of the paths, which is too slow to do for every statement found by the
    /// prefilter.  Cleared whenever the statements change.
    files_by_name: RwLock<HashMap<String, Arc<[SourceFileID]>>>,
    /// The source files that the names of loggers refer to, see [`Self::files_of_logger()`].
    files_by_logger: RwLock<HashMap<String, Arc<[SourceFileID]>>>,
    /// The prefixes that were found in front of the messages of a statement, like the device
    /// name that the Linux kernel's `dev_info()` adds, so the next message from the statement
    /// is matched without looking for the prefix again, see `learned_match()`.  Cleared
    /// whenever the statements change.
    learned_prefixes: RwLock<HashMap<StatementID, Vec<LearnedPrefix>>>,
    /// The logging functions/macros/methods called by the statements under this root, keyed by
    /// the name of the call.  Rebuilt after loading/extracting.
    pub log_calls: BTreeMap<String, LogCall>,
    /// The languages of the files with statements under this root.  Rebuilt with `log_calls`.
    pub languages: BTreeSet<SourceLanguage>,
    /// Set after the first cache lookup or extraction. Loading a cache entry after that could
    /// overwrite the live tree.
    skip_cache_load: bool,
    /// The key of the contents of each file that was read, see [`FileKey`].
    file_keys: HashMap<SourceFileID, FileKey>,
    /// What changed since the tree was loaded from the cache or saved to it.
    unsaved: Mutex<UnsavedChanges>,
    /// The files that were modified right before they were read, see [`RACY_MODIFICATION`].
    racy: HashSet<SourceFileID>,
}

/// The files of a [`SourceTree`] that need to be saved to the cache.
#[derive(Debug)]
struct UnsavedChanges {
    /// True if the tree was not loaded from the cache, so all of it is saved, replacing what
    /// is there.
    all: bool,
    /// The paths, relative to the root, of the files that were added, changed or removed.
    paths: BTreeSet<PathBuf>,
    /// The files whose statements were extracted, which need to be saved for their keys.  The
    /// statements of the other files are already in the cache.
    extracted: HashSet<SourceFileID>,
}

/// A logging function/macro/method, like `ws_debug` or `logger.info`, and the levels of the
/// statements that call it.
#[derive(Debug, Default, Serialize)]
pub struct LogCall {
    /// The number of statements that call it.
    pub statements: usize,
    /// The number of statements with each level, before pruning.  The level usually comes
    /// from the name of the call, but it can also come from an argument, like
    /// `syslog(LOG_ERR, ...)`.
    pub levels: BTreeMap<LogLevel, usize>,
    /// The prefix shared with other calls, like `ws` for `ws_debug`, if the level comes from
    /// a prefix that might not be a logger.  See [`LogLevel::call_family`].
    #[serde(skip_serializing_if = "Option::is_none")]
    pub family: Option<String>,
    /// True if the family does not look like logging, so the statements that got their level
    /// from the name of this call were changed to `Unknown` and `MessageCategory::Other`.
    pub pruned: bool,
}

/// Collect the calls of the statements that have a level, which are the ones identified as
/// logging.  Then, for the calls whose level comes from a prefix that might not be a logger,
/// like `ws_warning`, `luaL_error`, or `zbee_append_info`, check that the calls with the same
/// prefix have at least two levels other than `Info`.  A logger has several levels, but
/// something like `luaL_error` raises an error and `append_info` adds text to the packet info.
/// "info" and "message" are not counted since they are usually nouns.  The statements in a
/// family that fails the check have their level changed to `Unknown` and their category changed
/// to `MessageCategory::Other`, except for the Linux kernel's prints, like `dev_info`.
///
/// The statements are paired with whether their level came from an argument.  Pruning can be
/// done again, like after a file changes, since each statement starts again from the level it
/// was extracted with.  So, what is cached for a file only depends on the file.  The calls that are
/// known not to be logging, see [`MessageCategory::from_call`], are skipped.
#[cfg(test)]
fn prune_log_calls(
    stmts: Vec<(&mut Statement, SourceLanguage, bool)>,
) -> BTreeMap<String, LogCall> {
    prune_log_calls_with(stmts, &HashMap::new())
}

/// The level that a C macro gives the messages passed to it, when its name does not have one,
/// see [`macro_levels`].
#[derive(Clone, Debug, PartialEq)]
struct MacroLevel {
    level: LogLevel,
    /// The family that the macro's level is counted in, see [`LogLevel::call_family`]: the
    /// macro's own, like `v4l2` for `v4l2_err`, if its name has one, or else the one of the
    /// call that the level comes from, like `drm` for the `__drm_dbg` that `DRM_DEBUG_KMS`
    /// calls.
    family: Option<String>,
    /// True if a definition of the macro reaches a call that is known to be logging, or passes
    /// a level to its call, like the `KERN_ERR` in `printk(KERN_ERR fmt, ...)`, so the macro is
    /// logging even if the rest of its family is not.
    logging: bool,
}

/// The levels of the C macros whose names do not say what level they log at, but that call
/// something that does, like `#define DRM_DEBUG_KMS(fmt, ...) __drm_dbg(DRM_UT_KMS, fmt, ...)`
/// in the Linux kernel, or pass a level to the call, like `printk(KERN_ERR fmt, ...)`.  The
/// macros are followed through the ones they call.  A macro with definitions that do not agree
/// on a level has none, since it is not known which one a call uses.
fn macro_levels<'a>(
    files: impl Iterator<Item = &'a StatementsInFile>,
) -> HashMap<String, MacroLevel> {
    // Sort by path so the first definition of a macro, whose family is used, is always the same.
    let mut files: Vec<&StatementsInFile> = files
        .filter(|sif| sif.language.is_c_family() && !sif.macros.is_empty())
        .collect();
    files.sort_by(|lhs, rhs| lhs.path.cmp(&rhs.path));
    let mut defs: HashMap<&str, Vec<&wrappers::MacroWrapper>> = HashMap::new();
    for sif in files {
        for wrapper in &sif.macros {
            defs.entry(wrapper.name.as_str()).or_default().push(wrapper);
        }
    }
    // A name with a level from a prefix that might not be a logger, like `my_alert`, is better
    // evidence of logging when the macro calls a logger.
    defs.keys()
        .filter(|name| !is_known_logging_name(name))
        .filter_map(|name| {
            resolve_macro_level(name, &defs, 0).map(|level| (name.to_string(), level))
        })
        .collect()
}

/// Check if the name of a call says that it is logging, and at what level, without a prefix
/// that might not be a logger, see [`LogLevel::call_family`].
fn is_known_logging_name(name: &str) -> bool {
    LogLevel::from_name(name).is_some() && LogLevel::call_family(name).is_none()
}

/// The level that the macro with the name gives its messages, see [`macro_levels`].  A
/// definition that reaches a known logger, or passes a level, like the
/// `netdev_printk(KERN_DEBUG, ...)` of one of the `netdev_dbg` definitions, shows that the
/// macro is logging, see [`MacroLevel::logging`].
fn resolve_macro_level(
    name: &str,
    defs: &HashMap<&str, Vec<&wrappers::MacroWrapper>>,
    depth: usize,
) -> Option<MacroLevel> {
    if depth >= MAX_WRAPPER_DEPTH {
        return None;
    }
    let callee_level = |callee: &str| {
        if is_known_logging_name(callee) {
            return LogLevel::from_name(callee).map(|level| MacroLevel {
                level,
                family: None,
                logging: true,
            });
        }
        // A macro says more than a name with a prefix that might not be a logger.
        resolve_macro_level(callee, defs, depth + 1).or_else(|| {
            LogLevel::from_name(callee).map(|level| MacroLevel {
                level,
                family: LogLevel::call_family(callee),
                logging: false,
            })
        })
    };
    let mut level = None;
    let mut logging = false;
    let mut callee_family = None;
    for def in defs.get(name)? {
        let def_level = match &def.body {
            wrappers::MacroBody::Call { callee, args } => args
                .iter()
                .find_map(|arg| {
                    let first = arg
                        .trim()
                        .split(|c: char| !(c.is_alphanumeric() || c == '_'))
                        .next()?;
                    LogLevel::from_level_arg(first)
                })
                .map(|level| MacroLevel {
                    level,
                    family: None,
                    logging: true,
                })
                .or_else(|| callee_level(callee))?,
            wrappers::MacroBody::Alias(target) => callee_level(target)?,
            // Text, like a `pr_fmt`, is not a call.
            _ => return None,
        };
        match level {
            None => level = Some(def_level.level),
            Some(prev) if prev == def_level.level => {}
            Some(_) => return None,
        }
        logging |= def_level.logging;
        if let Some(family) = def_level.family {
            callee_family.get_or_insert(family);
        }
    }
    Some(MacroLevel {
        level: level?,
        family: LogLevel::call_family(name).or(callee_family),
        logging,
    })
}

/// [`prune_log_calls`], with the levels of the C macros under the root whose names do not
/// have one, see [`macro_levels`].
fn prune_log_calls_with(
    mut stmts: Vec<(&mut Statement, SourceLanguage, bool)>,
    macro_levels: &HashMap<String, MacroLevel>,
) -> BTreeMap<String, LogCall> {
    // The level from the name of each call, which only needs to be computed once per name.
    let mut name_levels: HashMap<String, Option<LogLevel>> = HashMap::new();
    let mut log_calls: BTreeMap<String, LogCall> = BTreeMap::new();
    // The Linux kernel's own calls, like `dev_info`, which are logging even if the source does
    // not use enough levels to show it, like a single driver.
    let mut kernel_prints: HashSet<String> = HashSet::new();
    for (stmt, language, from_arg) in stmts.iter_mut() {
        if !*from_arg {
            // Start from the extracted level, since one from an earlier pruning might have come
            // from a macro in another file that has changed since.
            stmt.level = *stmt.extracted_level.get_or_insert(stmt.level);
        }
        let Some(call_name) = stmt.call_name.as_deref() else {
            continue;
        };
        if MessageCategory::from_call(stmt, *language).is_some() {
            // A call that is known not to be logging, like `Err(...)`, is never counted.
            continue;
        }
        // A call in another language, like Java's `sb.append("...")`, is not to a macro.
        let macro_level = macro_levels
            .get(call_name)
            .filter(|_| language.is_c_family());
        if stmt.level == LogLevel::Unknown && !*from_arg {
            let name_level = match (macro_level, name_levels.get(call_name)) {
                (Some(ml), _) => Some(ml.level),
                (None, Some(level)) => *level,
                (None, None) => {
                    let level = LogLevel::from_name(call_name);
                    name_levels.insert(call_name.to_string(), level);
                    level
                }
            };
            if let Some(level) = name_level {
                stmt.level = level;
            }
        }
        if stmt.level == LogLevel::Unknown {
            continue;
        }
        if (language.is_c_family() || *language == SourceLanguage::Rust)
            && source_ref::is_kernel_print(call_name)
            && !kernel_prints.contains(call_name)
        {
            kernel_prints.insert(call_name.to_string());
        }
        if !log_calls.contains_key(call_name) {
            log_calls.insert(
                call_name.to_string(),
                LogCall {
                    family: LogLevel::call_family(call_name),
                    ..LogCall::default()
                },
            );
        }
        let log_call = log_calls.get_mut(call_name).unwrap();
        if let Some(ml) = macro_level {
            // The macro's level comes from the call it makes.
            if log_call.family != ml.family {
                log_call.family = ml.family.clone();
            }
        }
        log_call.statements += 1;
        *log_call.levels.entry(stmt.level).or_default() += 1;
    }
    let mut family_levels: HashMap<&str, BTreeSet<LogLevel>> = HashMap::new();
    for log_call in log_calls.values() {
        if let Some(family) = &log_call.family {
            family_levels.entry(family.as_str()).or_default().extend(
                log_call
                    .levels
                    .keys()
                    .filter(|level| **level != LogLevel::Info),
            );
        }
    }
    let pruned_families: HashSet<String> = family_levels
        .into_iter()
        .filter(|(_, levels)| levels.len() < 2)
        .map(|(family, _)| family.to_string())
        .collect();
    for (call_name, log_call) in log_calls.iter_mut() {
        // A macro that is shown to be logging, or a kernel print, still counts in its family,
        // but is not pruned with it.
        let logging = kernel_prints.contains(call_name)
            || macro_levels.get(call_name).is_some_and(|ml| ml.logging);
        log_call.pruned = !logging
            && log_call
                .family
                .as_ref()
                .is_some_and(|family| pruned_families.contains(family));
    }
    for (stmt, language, from_arg) in stmts.iter_mut() {
        if stmt.category_from_use {
            continue;
        }
        stmt.category = MessageCategory::Log;
        // A level from an argument, like `syslog(LOG_ERR, ...)`, is kept.
        if *from_arg {
            continue;
        }
        let pruned = stmt
            .call_name
            .as_deref()
            .and_then(|call_name| log_calls.get(call_name))
            .is_some_and(|log_call| log_call.pruned);
        if pruned {
            stmt.level = LogLevel::Unknown;
            stmt.category = MessageCategory::Other;
        } else {
            stmt.category = MessageCategory::classify(stmt, *language);
        }
    }
    log_calls
}

/// Names of loggers that say nothing about the file: Python's default logger, and the
/// `__name__` of whichever script was run.
const GENERIC_LOGGER_NAMES: &[&str] = &["root", "__main__"];

/// The name of a logger that can refer to source files, see [`SourceTree::files_of_logger()`].
pub(crate) struct LoggerName<'a> {
    parts: Vec<&'a OsStr>,
}

impl<'a> LoggerName<'a> {
    /// Returns `None` for a name that says nothing about the file.
    pub(crate) fn new(name: &'a str) -> Option<Self> {
        (!GENERIC_LOGGER_NAMES.contains(&name)).then(|| Self {
            parts: name.split('.').map(OsStr::new).collect(),
        })
    }

    /// Check if the file at `path`, under `root`, is the module or class with this name, or is
    /// in the package with it.
    pub(crate) fn refers_to(&self, root: &Path, path: &str) -> bool {
        let root_len = root.components().count();
        let path = Path::new(path).with_extension("");
        let path: Vec<&OsStr> = path.components().map(Component::as_os_str).collect();
        path.windows(self.parts.len())
            .enumerate()
            .any(|(start, part)| start + self.parts.len() > root_len && part == self.parts)
    }
}

/// The most names that `SourceTree::files_by_name` and `SourceTree::files_by_logger` remember.
const MAX_FILES_BY_NAME: usize = 4096;

/// Maps the source file that the file name in a log message refers to, and the message's line
/// number, to the statements that matched it.  No statements means that a message with that
/// file and line matched nothing without [`LogMatchOptions::fallback`], see
/// `LogMatcher::known_unmatched()`.
type LineCache = HashMap<(SourceFileID, usize), Vec<StatementID>>;

/// A prefix that was found in front of a message from a statement, see
/// `SourceTree::learned_prefixes`.  Only the separator is kept, since the prefix itself is
/// different for each message, like the name of the device.
#[derive(Debug)]
struct LearnedPrefix {
    /// The text between the prefix and the statement's text, like `": "`.
    separator: String,
}

/// A statement that a log message was matched to with a prefix in front of it, from
/// `LogMatcher::explain_log_body()`, so the prefix can be learned.
struct Learnable<'s> {
    tree: &'s SourceTree,
    id: StatementID,
}

/// The outcome of resolving the log calls that use message constants.
#[derive(Default)]
struct MessageRefSummary {
    resolved: usize,
    /// The constant could not be found, e.g. it is defined in a library.
    not_found: usize,
    /// The constant has no literal text to match, like "{}".
    no_text: usize,
}

impl SourceTree {
    fn new(tree: SourceHierTree) -> Self {
        Self {
            tree,
            files_with_statements: HashMap::new(),
            file_name_to_sources: HashMap::new(),
            found_files: FileIndex::default(),
            log_prefilter: OnceLock::new(),
            fallback_prefilter: OnceLock::new(),
            find_prefilter: OnceLock::new(),
            header_prefilter: OnceLock::new(),
            line_cache: RwLock::default(),
            files_by_name: RwLock::default(),
            files_by_logger: RwLock::default(),
            learned_prefixes: RwLock::default(),
            log_calls: BTreeMap::new(),
            languages: BTreeSet::new(),
            skip_cache_load: false,
            file_keys: HashMap::new(),
            unsaved: Mutex::new(UnsavedChanges {
                all: true,
                paths: BTreeSet::new(),
                extracted: HashSet::new(),
            }),
            racy: HashSet::new(),
        }
    }

    /// Save the changes to this tree to its cache database, see [`LogMatcher::cache_to()`].
    /// Returns the number of files saved.
    fn save_to(&self, cache: &Cache, root_path: &Path) -> Result<u64, LogError> {
        let mut unsaved = self.unsaved.lock().unwrap_or_else(PoisonError::into_inner);
        let db_path = cache.location.join(to_cached_name(root_path));
        let retval = match self.save_changes(&db_path, root_path, &mut unsaved) {
            Err(err) if cache_db::is_corrupt(&err) => {
                // It's a cache, so start over with a new database, which gets all of the tree.
                cache_db::remove_db(&db_path).map_err(cache_db::write_error)?;
                unsaved.all = true;
                self.save_changes(&db_path, root_path, &mut unsaved)
            }
            retval => retval,
        }?;
        // The file the root was cached in before.
        let _ = fs::remove_file(cache.location.join(to_legacy_cached_name(root_path)));
        Ok(retval)
    }

    /// Save the changes in `unsaved` to the database at `db_path`, see [`Self::save_to()`].
    fn save_changes(
        &self,
        db_path: &Path,
        root_path: &Path,
        unsaved: &mut UnsavedChanges,
    ) -> Result<u64, LogError> {
        if unsaved.all && matches!(self.tree.root_node.content, SourceHierContent::Unknown {}) {
            // The tree was never synced, so it has nothing to save, and saving it would throw
            // out what another process saved.
            return Ok(0);
        }
        if !unsaved.all && unsaved.paths.is_empty() {
            return Ok(0);
        }
        let entries: Vec<(PathBuf, Option<TreeEntry>)> = if unsaved.all {
            self.tree
                .entries()
                .into_iter()
                .map(|entry| (entry.rel_path.clone(), Some(entry)))
                .collect()
        } else {
            unsaved
                .paths
                .iter()
                .map(|rel_path| (rel_path.clone(), self.tree.entry(rel_path)))
                .collect()
        };
        let config = bincode::config::standard();
        // Encoding the statements is most of the work for a big tree, so it's done in parallel.
        // A file's row, with its statements if they need to be saved, which are `None` if it
        // has none.
        type Encoded = (PathBuf, Option<(FileRow, Option<Option<Vec<u8>>>)>);
        let rows: Vec<Result<Encoded, LogError>> = entries
            .into_par_iter()
            .map(|(rel_path, entry)| {
                let Some(entry) = entry else {
                    return Ok((rel_path, None));
                };
                let key = self
                    .file_keys
                    .get(&entry.id)
                    .copied()
                    .filter(|_| entry.scanned && entry.file.is_some());
                let sif = key.and(self.files_with_statements.get(&entry.id));
                let data = if unsaved.all || unsaved.extracted.contains(&entry.id) {
                    let data = sif
                        .map(|sif| bincode::serde::encode_to_vec(sif, config))
                        .transpose()
                        .map_err(cache_db::write_error)?;
                    Some(data)
                } else {
                    None
                };
                // A file that might have changed after it was read is saved with a modified
                // time that it can't have, so that it is read again the next time.
                let racy = self.racy.contains(&entry.id);
                let row = FileRow {
                    rel_path: entry.rel_path,
                    id: entry.id,
                    epoch: sif.map(|sif| sif.epoch),
                    state: entry.file.map(|file| {
                        let modified = if racy {
                            UNIX_EPOCH
                        } else {
                            file.last_modified_time
                        };
                        (modified, file.size)
                    }),
                    key,
                };
                Ok((rel_path, Some((row, data))))
            })
            .collect();

        let mut db = CacheDb::create(db_path)?;
        let tx = db.write()?;
        if unsaved.all {
            tx.clear_files()?;
        }
        let mut retval: u64 = 0;
        for row in rows {
            match row? {
                (_, Some((row, data))) => {
                    if let (Some(key), Some(data)) = (&row.key, data) {
                        tx.put_extract(key, CACHE_REVISION, data.as_deref())?;
                    }
                    tx.put_file(&row)?;
                }
                (rel_path, None) => tx.delete_file(&rel_path)?,
            }
            retval += 1;
        }
        let now = cache_db::now_secs();
        let collect_garbage = tx.collect_garbage(now, CACHE_REVISION)?;
        tx.set_meta("root", cache_db::root_value(root_path))?;
        tx.set_meta("last_sync", now)?;
        tx.commit()?;
        unsaved.all = false;
        unsaved.paths.clear();
        unsaved.extracted.clear();
        if collect_garbage {
            db.incremental_vacuum()?;
        }
        Ok(retval)
    }

    /// Turn the log calls whose message is a constant into statements.  The constants are
    /// usually defined in other files, so this needs to be redone whenever any file changes.
    fn resolve_message_refs(&mut self) -> MessageRefSummary {
        // Sort by path so the same definition wins when a constant name is duplicated.
        let mut files: Vec<&StatementsInFile> = self.files_with_statements.values().collect();
        files.sort_by(|lhs, rhs| lhs.path.cmp(&rhs.path));
        let constants =
            java_symbols::constants_by_name(files.into_iter().flat_map(|sif| sif.constants.iter()));
        let mut summary = MessageRefSummary::default();
        for sif in self.files_with_statements.values_mut() {
            sif.resolved_statements.clear();
            for message_ref in &sif.message_refs {
                let Some(value) = java_symbols::resolve(message_ref, &constants) else {
                    summary.not_found += 1;
                    continue;
                };
                match Statement::from_message_ref(message_ref, value) {
                    Some(src_ref) => {
                        sif.resolved_statements.push(src_ref);
                        summary.resolved += 1;
                    }
                    None => summary.no_text += 1,
                }
            }
            for concat in &sif.constant_concats {
                if let Some(src_ref) =
                    concat
                        .stmt
                        .with_constants(&concat.parts, &constants, sif.language)
                {
                    sif.resolved_statements.push(src_ref);
                }
            }
        }
        summary
    }

    /// Collect the logging calls under this root and prune the levels of the ones that don't
    /// look like logging, see `prune_log_calls()`.  This needs to be redone whenever any file
    /// changes, since the decision depends on the calls in all of the files.
    fn prune_log_calls(&mut self) {
        let macro_levels = macro_levels(self.files_with_statements.values());
        let stmts = self
            .files_with_statements
            .values_mut()
            .flat_map(|sif| sif.statements_for_pruning())
            .collect();
        self.log_calls = prune_log_calls_with(stmts, &macro_levels);
        self.languages = self
            .files_with_statements
            .values()
            .filter(|sif| sif.statements().next().is_some())
            .map(|sif| sif.language)
            .collect();
    }

    fn rebuild_prefilter(&mut self) {
        self.log_prefilter = OnceLock::new();
        self.fallback_prefilter = OnceLock::new();
        self.find_prefilter = OnceLock::new();
        self.header_prefilter = OnceLock::new();
        // The statement IDs in the cache may now refer to different statements.
        self.line_cache
            .get_mut()
            .unwrap_or_else(PoisonError::into_inner)
            .clear();
        self.files_by_name
            .get_mut()
            .unwrap_or_else(PoisonError::into_inner)
            .clear();
        self.files_by_logger
            .get_mut()
            .unwrap_or_else(PoisonError::into_inner)
            .clear();
        self.learned_prefixes
            .get_mut()
            .unwrap_or_else(PoisonError::into_inner)
            .clear();
    }

    /// Remember that a message from the statement had a prefix in front of it that ended with
    /// `separator`, see `learned_match()`.
    fn learn_prefix(&self, id: StatementID, separator: &str) {
        let known = |learned: &HashMap<StatementID, Vec<LearnedPrefix>>| {
            learned
                .get(&id)
                .is_some_and(|prefixes| prefixes.iter().any(|lp| lp.separator == separator))
        };
        if known(
            &self
                .learned_prefixes
                .read()
                .unwrap_or_else(PoisonError::into_inner),
        ) {
            return;
        }
        let mut learned = self
            .learned_prefixes
            .write()
            .unwrap_or_else(PoisonError::into_inner);
        if !known(&learned) {
            learned.entry(id).or_default().push(LearnedPrefix {
                separator: separator.to_string(),
            });
        }
    }

    /// Find the statement for a log message whose text is after a prefix, like an earlier
    /// message from the statement had, so the prefix does not have to be looked for again by
    /// `LogMatcher::explain_log_body()`.  Each place after the separator is tried, see
    /// `message_source::learned_prefix_starts()`.  The prefix has to end like one, see
    /// `message_source::prefix_end()`, and the statement has to explain enough of the rest of the
    /// message, the same as when the whole message is matched, or else the message is left to be
    /// read the slow way, which could find a better reading of it.  Returns the statement, where
    /// its text starts in the trimmed body, and the score of the reading, the same as
    /// `message_source::best_log_source()` would give it without the values, so it can be
    /// compared the same way.  Like the line cache, this depends on the messages that were
    /// matched before, so a reading that the slow way would prefer, like a chain of messages,
    /// can be missed.  Without `fallback`, only logging calls are used, see
    /// [`LogMatchOptions::fallback`].
    fn learned_match(
        &self,
        log_ref: &LogRef,
        fallback: bool,
    ) -> Option<(StatementRef<'_>, usize, Quality)> {
        let learned = self
            .learned_prefixes
            .read()
            .unwrap_or_else(PoisonError::into_inner);
        if learned.is_empty() {
            return None;
        }
        let body = log_ref.body().trim();
        let lineno = log_ref.details.as_ref().and_then(|details| details.lineno);
        let level = log_ref.level();
        // The prefix was learned from a reading by `explain_log_body()`, which only uses the
        // statements in this prefilter, found in the head of the message.
        let prefilter = self.find_prefilter();
        let mut candidates: Vec<(StatementID, StatementRef)> = self
            .prefiltered_candidates(prefilter, log_ref, message_source::log_head(body))
            .into_iter()
            .filter(|(id, src_ref)| {
                learned.contains_key(id) && (fallback || src_ref.category == MessageCategory::Log)
            })
            .collect();
        candidates.sort_by_cached_key(|((file_id, _), src_ref)| {
            candidate_key(src_ref, prefilter.rank(*file_id), lineno, level)
        });
        candidates.into_iter().find_map(|(id, src_ref)| {
            learned.get(&id)?.iter().find_map(|lp| {
                message_source::learned_prefix_starts(body, &lp.separator).find_map(|start| {
                    let rest = &body[start..];
                    match_stats::record_pattern_check();
                    if !src_ref.pattern().is_match(rest) || !explains_enough(Some(&src_ref), rest) {
                        return None;
                    }
                    let score = if src_ref.values_fit_kinds(src_ref.pattern(), rest) {
                        src_ref.quality
                    } else {
                        Quality::ZERO
                    };
                    Some((src_ref, start, score))
                })
            })
        })
    }

    /// The part of a log message's body that a statement, which matched the message, produced,
    /// for [`LogMatcher::extract_variables()`].  The match chose between the readings of the
    /// message with all of its statements, which is not done again, so this looks for the
    /// reading that the match most likely chose with only this statement: all of the body, if
    /// the statement explains enough of it and the values fit, then after a prefix that was
    /// learned for the statement, then the statement's piece of a reading of the body, like
    /// after a prefix that was not learned yet, or the start of a chain, then all of the body
    /// anyway, and, when the statement does not match all of it, after any place that a prefix
    /// could end, like for a statement that starts with whitespace, and then the lines at the start
    /// of the body, like for a Python `logger.exception()`, whose message is followed by a
    /// traceback that the match read as other messages.  A chain whose other messages
    /// are from other statements is otherwise missed, like `"Checking ext4: /dev/sda1"` from `"Checking
    /// %s"` and `"%s: %s"`, so the value is the rest of the message, `"ext4: /dev/sda1"`.
    fn statement_text<'b>(
        &self,
        src_ref: StatementRef,
        id: StatementID,
        body: &'b str,
    ) -> Option<&'b str> {
        let pattern = src_ref.pattern();
        let fits = |text: &str| {
            match_stats::record_pattern_check();
            pattern.is_match(text) && src_ref.values_fit_kinds(pattern, text)
        };
        // A statement that starts with a placeholder, like `"%s: ready"`, also matches all of a
        // message with a prefix, but the match only takes that when the statement explains
        // enough of the message.
        if fits(body) && explains_enough(Some(&src_ref), body) {
            return Some(body);
        }
        let trimmed = body.trim();
        let after_learned = {
            let learned = self
                .learned_prefixes
                .read()
                .unwrap_or_else(PoisonError::into_inner);
            learned.get(&id).into_iter().flatten().find_map(|lp| {
                message_source::learned_prefix_starts(trimmed, &lp.separator)
                    .map(|start| &trimmed[start..])
                    .find(|rest| {
                        match_stats::record_pattern_check();
                        pattern.is_match(rest)
                    })
            })
        };
        if after_learned.is_some() {
            return after_learned;
        }
        let read = message_source::best_log_source([src_ref], body, true).and_then(|source| {
            let from = source.prefix.as_deref().map_or(0, str::len);
            let rest = trimmed.get(from..)?;
            let pos = rest.find(&source.text)?;
            Some(&rest[pos..pos + source.text.len()])
        });
        read.or_else(|| {
            match_stats::record_pattern_check();
            pattern.is_match(body).then_some(body)
        })
        .or_else(|| {
            message_source::prefix_starts(trimmed)
                .map(|start| &trimmed[start..])
                .find(|rest| fits(rest))
        })
        .or_else(|| {
            trimmed
                .match_indices('\n')
                .map(|(end, _)| &trimmed[..end])
                .find(|lines| fits(lines))
        })
    }

    /// The source files that the file name in a log message refers to: the ones with that name,
    /// or else the ones whose path contains it, or else, for a path from another machine, like
    /// the build directory in a `file!()`, the ones that share the longest trailing run of
    /// components with it.
    fn files_named(&self, name: &str) -> Arc<[SourceFileID]> {
        if let Some(ids) = self
            .files_by_name
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .get(name)
        {
            return ids.clone();
        }
        let mut ids: Vec<SourceFileID> = match self.file_name_to_sources.get(name) {
            Some(ids) => ids.clone(),
            None => self
                .files_with_statements
                .values()
                .filter(|sif| sif.path.contains(name))
                .map(|sif| sif.id)
                .collect(),
        };
        if ids.is_empty() && Path::new(name).has_root() {
            ids = self.files_with_path_suffix(name);
        }
        ids.sort_unstable();
        let ids: Arc<[SourceFileID]> = ids.into();
        let mut cache = self
            .files_by_name
            .write()
            .unwrap_or_else(PoisonError::into_inner);
        // A long-running reader can see all sorts of file names, like temporary paths, so the
        // cache is started over instead of growing without a limit.
        if cache.len() >= MAX_FILES_BY_NAME {
            cache.clear();
        }
        cache.insert(name.to_string(), ids.clone());
        ids
    }

    /// The source files that the name of a logger refers to, see [`LogRef::logger_name()`]: the
    /// file of the module or class, like `app/db.py` for `app.db`, or all of the ones in the
    /// package.  The name can start above the root, like when the root is the `app` directory,
    /// but it has to end below it, since the root's own path says nothing about the files.  Only
    /// the files with a statement that can win a match count, like for
    /// [`StatementChanges::recheck()`](statement_changes::StatementChanges::recheck).
    fn files_of_logger(&self, name: &str) -> Arc<[SourceFileID]> {
        if let Some(ids) = self
            .files_by_logger
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .get(name)
        {
            return ids.clone();
        }
        let mut ids: Vec<SourceFileID> = LoggerName::new(name).map_or_else(Vec::new, |logger| {
            self.files_with_statements
                .values()
                .filter(|sif| {
                    logger.refers_to(&self.tree.root_path, &sif.path)
                        && sif
                            .matchable_statements()
                            .any(|src_ref| statement_changes::can_win(src_ref.stmt))
                })
                .map(|sif| sif.id)
                .collect()
        });
        ids.sort_unstable();
        let ids: Arc<[SourceFileID]> = ids.into();
        let mut cache = self
            .files_by_logger
            .write()
            .unwrap_or_else(PoisonError::into_inner);
        if cache.len() >= MAX_FILES_BY_NAME {
            cache.clear();
        }
        cache.insert(name.to_string(), ids.clone());
        ids
    }

    /// The source files that share the most trailing components with `path`, if they share at
    /// least the file name, like the ones for an absolute path from the machine a log came from.
    fn files_with_path_suffix(&self, path: &str) -> Vec<SourceFileID> {
        let names: Vec<_> = Path::new(path)
            .components()
            .filter_map(|comp| match comp {
                Component::Normal(name) => Some(name),
                _ => None,
            })
            .collect();
        let mut best = 0;
        let mut ids = Vec::new();
        for sif in self.files_with_statements.values() {
            let matched = Path::new(&sif.path)
                .components()
                .rev()
                .zip(names.iter().rev())
                .take_while(|(comp, name)| comp.as_os_str() == **name)
                .count();
            if matched == 0 || matched < best {
                continue;
            }
            if matched > best {
                best = matched;
                ids.clear();
            }
            ids.push(sif.id);
        }
        ids
    }

    /// The line cache key for a log message, if it has a file name and line number and the
    /// file name refers to a single source file: that file and the line number.  Messages for
    /// file names shared by several source files are not cached, since a statement in one could
    /// hide a better match in another.
    fn line_cache_key(&self, log_ref: &LogRef) -> Option<(SourceFileID, usize)> {
        let (filename, lineno) = log_ref.file_and_line()?;
        match self.file_name_to_sources.get(filename)?.as_slice() {
            [id] => Some((*id, lineno)),
            _ => None,
        }
    }

    /// What the line cache knows about matching a log message in this tree without
    /// [`LogMatchOptions::fallback`]: `Some(true)` if an earlier message with the same file and
    /// line matched nothing, `Some(false)` if the message's file name refers to no files here,
    /// so nothing here can match it, and `None` if it has to be looked for.
    fn known_unmatched(&self, log_ref: &LogRef) -> Option<bool> {
        let (filename, _) = log_ref.file_and_line()?;
        if let Some(key) = self.line_cache_key(log_ref) {
            let cache = self
                .line_cache
                .read()
                .unwrap_or_else(PoisonError::into_inner);
            return cache.get(&key).filter(|ids| ids.is_empty()).map(|_| true);
        }
        self.files_named(filename).is_empty().then_some(false)
    }

    /// Remember that a log message matched nothing, if it has a file name and line number that
    /// can be cached and no earlier message with them matched anything.  An entry with
    /// statements is left alone, since those may match the next message.  Nothing is
    /// remembered when a logging call in the file covers the line: the message is then from
    /// another version of that call, like one from before an edit to its text, and the next
    /// message with the same file and line can be from this version.
    fn remember_unmatched(&self, log_ref: &LogRef) {
        if let Some(key) = self.line_cache_key(log_ref) {
            let covered = self.files_with_statements.get(&key.0).is_some_and(|sif| {
                sif.matchable_statements().any(|src_ref| {
                    src_ref.category == MessageCategory::Log
                        && (src_ref.line_no..=src_ref.end_line_no).contains(&key.1)
                })
            });
            if covered {
                return;
            }
            self.line_cache
                .write()
                .unwrap_or_else(PoisonError::into_inner)
                .entry(key)
                .or_default();
        }
    }

    /// Find the highest quality statement that previously matched a log message with the same
    /// file name and line number as this one, and matches this one too.  Without `fallback`,
    /// only logging calls are used, see [`LogMatchOptions::fallback`].
    fn find_cached_match(
        &self,
        log_ref: &LogRef,
        fallback: bool,
    ) -> Option<(StatementRef<'_>, bool)> {
        let key = self.line_cache_key(log_ref)?;
        let lineno = key.1;
        let body = log_ref.body();
        let cache = self
            .line_cache
            .read()
            .unwrap_or_else(PoisonError::into_inner);
        let candidates = cache
            .get(&key)?
            .iter()
            .filter_map(|(file_id, index)| {
                self.files_with_statements.get(file_id)?.statement(*index)
            })
            .filter(|src_ref| fallback || src_ref.category == MessageCategory::Log)
            .sorted_by(|lhs, rhs| compare_candidates(lhs, rhs, Some(lineno), log_ref.level()));
        let found = first_match_full(candidates, body, Some(lineno), true, |src_ref| src_ref.stmt);
        if found.is_some() {
            match_stats::record_line_cache_hit();
        }
        found
    }

    /// Find the highest quality statement that matches the given log message, preferring the one
    /// closest to the message's line number for a tie.  The logging calls are tried first, and
    /// then, with `fallback`, the other statements, see [`LogMatchOptions::fallback`].  This is
    /// the same as [`first_match`] with all of them in order, since it only goes on to the
    /// statements that are not logging calls when none of the logging calls match.  If the
    /// message has a file name and line number, the statement is added to the cache for them.
    fn find_best_match(
        &self,
        log_ref: &LogRef,
        fallback: bool,
    ) -> Option<(StatementRef<'_>, bool)> {
        let ((stmt_id, src_ref), without_empty_values) = self
            .first_match_in(self.log_prefilter(), log_ref)
            .or_else(|| {
                fallback
                    .then(|| self.first_match_in(self.fallback_prefilter(), log_ref))
                    .flatten()
            })?;
        if let Some(key) = self.line_cache_key(log_ref) {
            let mut cache = self
                .line_cache
                .write()
                .unwrap_or_else(PoisonError::into_inner);
            let ids = cache.entry(key).or_default();
            if !ids.contains(&stmt_id) {
                ids.push(stmt_id);
            }
        }
        Some((src_ref, without_empty_values))
    }

    /// The [`first_match`] for a log message of the statements in `prefilter`.
    fn first_match_in(
        &self,
        prefilter: &Prefilter,
        log_ref: &LogRef,
    ) -> Option<((StatementID, StatementRef<'_>), bool)> {
        let body = log_ref.body();
        let lineno = log_ref.details.as_ref().and_then(|details| details.lineno);
        let level = log_ref.level();
        let mut candidates = self.prefiltered_candidates(prefilter, log_ref, body);
        match_stats::record_prefilter_candidates(candidates.len());
        // A long message, like a JSON object, has the key literals of a lot of the statements, so
        // they are ordered by a key, instead of by comparing their paths over and over.
        candidates.sort_by_cached_key(|((file_id, _), src_ref)| {
            candidate_key(src_ref, prefilter.rank(*file_id), lineno, level)
        });
        debug_assert!(candidates.is_sorted_by(|lhs, rhs| {
            compare_candidates(&lhs.1, &rhs.1, lineno, level) != Ordering::Greater
        }));
        first_match_full(
            candidates,
            body,
            lineno,
            log_ref.has_file(),
            |(_, src_ref)| src_ref.stmt,
        )
    }

    /// The prefilter for matching all of a log message, which is built if it has not been yet.
    fn log_prefilter(&self) -> &Prefilter {
        self.log_prefilter.get_or_init(|| {
            Prefilter::new(self.files_with_statements.values(), |stmt| {
                stmt.category == MessageCategory::Log
            })
        })
    }

    /// The prefilter for matching all of a log message to a statement that is not a logging
    /// call, which is built if it has not been yet.  It is not built with the others, since it is
    /// only used when asked for.
    fn fallback_prefilter(&self) -> &Prefilter {
        self.fallback_prefilter.get_or_init(|| {
            Prefilter::new(self.files_with_statements.values(), |stmt| {
                stmt.category != MessageCategory::Log && has_fallback_quality(stmt)
            })
        })
    }

    /// The prefilter for the parts of a log message, which is built if it has not been yet.
    fn find_prefilter(&self) -> &Prefilter {
        self.find_prefilter.get_or_init(|| {
            Prefilter::new(self.files_with_statements.values(), |stmt| {
                has_fallback_quality(stmt)
            })
        })
    }

    /// The prefilter for the statements that could have written a message's header, which is
    /// built if it has not been yet.  A logging call does not write the header, the logger
    /// does, so these are the other statements with enough literal text, like a
    /// `System.out.printf("%s:INFO:Loaded %s%n", Instant.now(), name)`.
    fn header_prefilter(&self) -> &Prefilter {
        self.header_prefilter.get_or_init(|| {
            Prefilter::new_header(self.files_with_statements.values(), is_header_candidate)
        })
    }

    /// The statements that wrote the header and the body of a log message, with the quality of
    /// their literal text in the body, see [`header_reading()`].  `text` is the header and the
    /// body, and the header is the first `header_len` bytes.  Only the statements with more
    /// literal text than `beat` are tried, since the text in the body is part of it.
    fn header_readings(
        &self,
        log_ref: &LogRef,
        text: &str,
        header_len: usize,
        beat: Quality,
    ) -> Vec<(StatementRef<'_>, Quality)> {
        let file_ids = self.message_file_ids(log_ref);
        if file_ids.as_ref().is_some_and(|ids| ids.is_empty()) {
            return vec![];
        }
        let mut readings = Vec::new();
        self.header_prefilter()
            .candidates_starting_before(text, header_len, |(file_id, index)| {
                if file_ids
                    .as_ref()
                    .is_some_and(|ids| ids.binary_search(&file_id).is_err())
                {
                    return;
                }
                let Some(stmt) = self
                    .files_with_statements
                    .get(&file_id)
                    .and_then(|sif| sif.statement(index))
                else {
                    return;
                };
                if stmt.quality <= beat {
                    return;
                }
                if let Some(quality) = header_reading(stmt.stmt, text, header_len) {
                    readings.push((stmt, quality));
                }
            });
        readings
    }

    /// The files that the file name in a log message refers to, see [`Self::files_named()`] and
    /// [`Self::files_of_logger()`], or `None` if the message has no file name.
    fn message_file_ids(&self, log_ref: &LogRef) -> Option<Arc<[SourceFileID]>> {
        if let Some(name) = log_ref.logger_name() {
            return Some(self.files_of_logger(name));
        }
        match log_ref.details {
            Some(LogDetails {
                file: Some(filename),
                ..
            }) => Some(self.files_named(filename)),
            _ => None,
        }
    }

    /// The statements in `prefilter` that might match some or all of `text`, which is the body
    /// of the log message or the start of it, since their key literal is in it, limited to the
    /// source files with the message's file name, if it has one.  A statement that matches part
    /// of the text has its key literal in that part, so these are also the candidates for the
    /// parts of a message, like the value of a placeholder or the text after a prefix.
    fn prefiltered_candidates(
        &self,
        prefilter: &Prefilter,
        log_ref: &LogRef,
        text: &str,
    ) -> Vec<(StatementID, StatementRef<'_>)> {
        let mut candidates = Vec::new();
        let file_ids = self.message_file_ids(log_ref);
        // None of the statements are in the message's file, like one from a library.
        if file_ids.as_ref().is_some_and(|ids| ids.is_empty()) {
            return candidates;
        }
        prefilter.candidates(text, |(file_id, index)| {
            if file_ids
                .as_ref()
                .is_some_and(|ids| ids.binary_search(&file_id).is_err())
            {
                return;
            }
            if let Some(stmt) = self
                .files_with_statements
                .get(&file_id)
                .and_then(|sif| sif.statement(index))
            {
                candidates.push(((file_id, index), stmt));
            }
        });
        candidates
    }
}

/// Check if a C or C++ file is a header, which can be included by other files.
fn is_c_header(path: &str) -> bool {
    Path::new(path)
        .extension()
        .and_then(OsStr::to_str)
        .is_some_and(|ext| matches!(ext, "h" | "hh" | "hpp" | "hxx" | "tpp" | "inc"))
}

/// The most macros and functions to follow from a call to the statement that prints its message.
const MAX_WRAPPER_DEPTH: usize = 6;

/// The most continuations of a line that are in a different block than the statement that
/// starts it, like in an `if`, which can be left out of the line.  Every combination of them is
/// tried, so there are up to 2^N statements for a line.
const MAX_OPTIONAL_CONTINUATIONS: usize = 6;

/// Derive the statements for the lines in the Linux kernel that are printed by a statement and
/// then continued by the `pr_cont()` or `printk(KERN_CONT ...)` calls after it in the same
/// function, like
///
/// ```c
/// pr_info("Console: switching ");
/// if (!deflt)
///     pr_cont("consoles %d-%d ", first + 1, last + 1);
/// pr_cont("to %s\n", desc);
/// ```
///
/// The continuations in the same block as the start are always printed, but the others, like
/// in an `if` or a loop, might not be, so a statement is derived for each combination of them,
/// up to the first one that ends the line.  Whether the branches of an `if` exclude each other
/// is not known, so some of the combinations cannot happen.  A loop that prints a continuation more than once
/// is not handled.  The start can also be one of the statements derived for a wrapper, like
/// the one with the prefix from `pr_fmt()`.  See `Statement::join()`.
fn join_continued_lines(sif: &StatementsInFile) -> Vec<Statement> {
    let mut order: Vec<&Statement> = sif
        .log_statements
        .iter()
        .chain(&sif.bare_continuations)
        .collect();
    order.sort_by_key(|stmt| (stmt.line_no, stmt.column));
    let mut lines: Vec<(&Statement, Vec<&Statement>)> = vec![];
    let mut current: Option<(&Statement, Vec<&Statement>)> = None;
    for stmt in order {
        if current
            .as_ref()
            .is_some_and(|(start, _)| start.qualified_name != stmt.qualified_name)
        {
            lines.extend(current.take());
        }
        if stmt.is_continuation() {
            if let Some((start, conts)) = current.as_mut() {
                conts.push(stmt);
                if stmt.block_id == start.block_id && stmt.ends_line() {
                    lines.extend(current.take());
                }
            }
        } else if stmt.is_kernel_print() {
            // Any other print starts a new line, even if the last one was not ended.
            lines.extend(current.take());
            if !stmt.ends_line() {
                current = Some((stmt, vec![]));
            }
        }
    }
    lines.extend(current);

    let mut joined = vec![];
    for (start, conts) in lines {
        if conts.is_empty() {
            continue;
        }
        let mut optional = 0;
        let conts: Vec<(&Statement, bool)> = conts
            .into_iter()
            .filter_map(|cont| {
                if cont.block_id == start.block_id {
                    Some((cont, false))
                } else if optional < MAX_OPTIONAL_CONTINUATIONS {
                    optional += 1;
                    Some((cont, true))
                } else {
                    None
                }
            })
            .collect();
        let starts = std::iter::once(start).chain(sif.derived_statements.iter().filter(|stmt| {
            stmt.line_no == start.line_no
                && stmt.column == start.column
                && stmt.continuations.is_empty()
        }));
        let starts: Vec<&Statement> = starts.collect();
        let mut seen: HashSet<Vec<(usize, usize)>> = HashSet::new();
        for mask in 0..(1usize << optional) {
            let mut bit = 0;
            let mut chosen: Vec<&Statement> = conts
                .iter()
                .filter(|(_, is_optional)| {
                    if *is_optional {
                        bit += 1;
                        mask & (1 << (bit - 1)) != 0
                    } else {
                        true
                    }
                })
                .map(|(cont, _)| *cont)
                .collect();
            // The line ends at the first continuation that ends it, and the rest are a line
            // of their own.
            if let Some(end) = chosen.iter().position(|cont| cont.ends_line()) {
                chosen.truncate(end + 1);
            }
            let key = chosen
                .iter()
                .map(|cont| (cont.line_no, cont.column))
                .collect();
            if chosen.is_empty() || !seen.insert(key) {
                continue;
            }
            joined.extend(starts.iter().filter_map(|start| start.join(&chosen)));
        }
    }
    joined
}

/// The C and C++ wrappers that a message can go through, see `LogMatcher::link_statements()`.
struct Wrappers<'s> {
    macros: HashMap<&'s str, Vec<(&'s StatementsInFile, &'s wrappers::MacroWrapper)>>,
    /// The statements with placeholders, by the name of the function they are in.
    functions: HashMap<&'s str, Vec<(&'s StatementsInFile, &'s Statement)>>,
}

impl<'s> Wrappers<'s> {
    /// The definitions with the name that a call in the file uses.  A definition in the file
    /// with the call wins, like a `pr_fmt` that a file defines before it includes the headers.
    /// Otherwise, the definitions have to be in a single file, or else in a single header, like
    /// the default `pr_fmt` in `printk.h` when several files define their own, since it is not
    /// known which one is used.  A macro is only seen by the file it is defined in and the ones
    /// that include it, so, when `file_scoped`, the single file has to be a header.
    fn pick<T: Copy>(
        defs: Option<&Vec<(&'s StatementsInFile, T)>>,
        call_site: &StatementsInFile,
        file_scoped: bool,
    ) -> Vec<(&'s StatementsInFile, T)> {
        let Some(defs) = defs else {
            return vec![];
        };
        // The IDs of files are only unique within a root, and the definitions can be in any root.
        let in_call_site: Vec<_> = defs
            .iter()
            .filter(|(sif, _)| std::ptr::eq(*sif, call_site))
            .copied()
            .collect();
        if !in_call_site.is_empty() {
            return in_call_site;
        }
        if !file_scoped && defs.iter().map(|(sif, _)| &sif.path).all_equal() {
            return defs.clone();
        }
        let in_headers: Vec<_> = defs
            .iter()
            .filter(|(sif, _)| is_c_header(&sif.path))
            .copied()
            .collect();
        if !in_headers.is_empty() && in_headers.iter().map(|(sif, _)| &sif.path).all_equal() {
            return in_headers;
        }
        vec![]
    }

    /// The macros with the name that a call in the file can use, see `pick()`.
    fn pick_macros(
        &self,
        name: &str,
        call_site: &StatementsInFile,
    ) -> Vec<(&'s StatementsInFile, &'s wrappers::MacroWrapper)> {
        Self::pick(self.macros.get(name), call_site, true)
    }

    /// The C code of the string macro with the name that a call in the file uses, like the
    /// `"\"%s\": %d %d"` of `DRM_MODE_FMT`, see [`wrappers::MacroBody::Literal`].  None if
    /// the definitions that it could use are not all the same string.
    fn string_macro(&self, name: &str, call_site: &StatementsInFile) -> Option<&'s str> {
        let defs = self.pick_macros(name, call_site);
        let (first, rest) = defs.split_first()?;
        let value = first.1.literal()?;
        rest.iter()
            .all(|(_, wrapper)| wrapper.literal() == Some(value))
            .then_some(value)
    }

    /// The statement for a call whose message is built with string macros, with their text in
    /// place of their placeholders, see [`Statement::with_string_macros`].  The statement as it
    /// is matches messages from other versions of the macros too, so it is kept.
    fn expand(&self, call: &Statement, sif: &'s StatementsInFile) -> Option<Statement> {
        call.with_string_macros(&|name| self.string_macro(name, sif), sif.language)
    }

    fn frame(path: &str, wrapper: &wrappers::MacroWrapper, parameter: &str) -> ChainFrame {
        ChainFrame {
            source_path: path.to_string(),
            line_number: wrapper.line_no,
            column: wrapper.column,
            name: wrapper.name.clone(),
            call_name: wrapper.callee().unwrap_or_default().to_string(),
            text: wrapper.text.clone(),
            parameter: parameter.to_string(),
        }
    }

    /// The statements derived for a call whose message goes through wrappers that change it.
    fn link(&self, call: &Statement, sif: &'s StatementsInFile) -> Vec<Statement> {
        let (Some(position), Some(callee)) = (call.arg_position, call.call_name.as_deref()) else {
            return vec![];
        };
        // A text macro, like `pr_fmt`, following aliases, like `#define dev_fmt pr_fmt`.
        let lookup = |name: &str| {
            let mut name = name;
            for _ in 0..MAX_WRAPPER_DEPTH {
                let defs = self.pick_macros(name, sif);
                if let Some((def_file, wrapper)) =
                    defs.iter().find(|(_, wrapper)| wrapper.is_text())
                {
                    return Some((def_file.path.as_str(), *wrapper));
                }
                match defs.iter().find_map(|(_, wrapper)| match &wrapper.body {
                    wrappers::MacroBody::Alias(target) => Some(target.as_str()),
                    _ => None,
                }) {
                    Some(target) => name = target,
                    None => return None,
                }
            }
            None
        };
        let mut position = position as usize;
        let mut name = callee;
        let mut frames: Vec<ChainFrame> = vec![];
        let mut prefix = String::new();
        let mut suffix = String::new();
        let mut last_macro: Option<&wrappers::MacroWrapper> = None;
        for _ in 0..MAX_WRAPPER_DEPTH {
            let defs: Vec<_> = self
                .pick_macros(name, sif)
                .into_iter()
                .filter(|(_, wrapper)| wrapper.callee().is_some())
                .collect();
            let mut applied = vec![];
            let Some((def_file, wrapper, forward)) = defs.iter().find_map(|(def_file, wrapper)| {
                let forward = wrapper.forward(position, &lookup, &mut applied)?;
                Some((*def_file, *wrapper, forward))
            }) else {
                if !defs.is_empty() {
                    // The macro changes the message in a way that is not known, so the text
                    // around it is not known either.
                    return vec![];
                }
                let derived = self.link_function(
                    call, name, position, sif, &frames, &prefix, &suffix, last_macro,
                );
                if !derived.is_empty() {
                    return derived;
                }
                break;
            };
            frames.push(Self::frame(
                &def_file.path,
                wrapper,
                &wrapper.params[position],
            ));
            for (path, text_macro) in applied {
                frames.push(Self::frame(path, text_macro, &text_macro.params[0]));
            }
            prefix = format!("{}{}", forward.prefix, prefix);
            suffix.push_str(&forward.suffix);
            position = forward.position;
            name = wrapper.callee().unwrap_or_default();
            last_macro = Some(wrapper);
        }
        if prefix.is_empty() && suffix.is_empty() {
            // The macros only pass the message on, so the call already matches it.
            return vec![];
        }
        vec![call.with_affixes(&prefix, &suffix, frames)]
    }

    /// The statements derived for a call whose message is passed to a function with a
    /// statement that prints it.
    #[allow(clippy::too_many_arguments)]
    fn link_function(
        &self,
        call: &Statement,
        name: &str,
        position: usize,
        call_site: &StatementsInFile,
        frames: &[ChainFrame],
        prefix: &str,
        suffix: &str,
        last_macro: Option<&wrappers::MacroWrapper>,
    ) -> Vec<Statement> {
        let mut retval = vec![];
        for (def_file, inner) in Self::pick(self.functions.get(name), call_site, false) {
            let params = source_ref::c_parameter_names(&inner.name);
            let Some(param) = params.get(position).filter(|param| !param.is_empty()) else {
                continue;
            };
            let exprs = inner.arg_exprs();
            let specs = inner.c_placeholder_specs();
            let is_format = source_ref::c_is_variadic(&inner.name) && position + 2 == params.len();
            let placeholder = if is_format {
                // The format string of a variadic function, printed with the arguments by
                // the Linux kernel's `%pV`.
                specs.and_then(|specs| specs.iter().position(|spec| spec.ends_with("pV")))
            } else if call.kinds.is_empty() && inner.category == MessageCategory::Log {
                // A string printed with `%s` by a log statement.
                exprs.iter().enumerate().position(|(index, expr)| {
                    expr.trim() == param
                        && specs
                            .as_ref()
                            .and_then(|specs| specs.get(index))
                            .is_some_and(|spec| spec.ends_with('s'))
                })
            } else {
                None
            };
            let Some(placeholder) = placeholder else {
                continue;
            };
            let param_index = |expr: &str| {
                let expr = expr.trim();
                params
                    .iter()
                    .position(|param| !param.is_empty() && param == expr)
            };
            // A Linux kernel level, like `KERN_INFO`, is taken out of the message by printk().
            let empty = exprs
                .iter()
                .enumerate()
                .filter(|(index, expr)| {
                    *index != placeholder
                        && param_index(expr)
                            .and_then(|pos| last_macro?.constant_arg(pos))
                            .is_some_and(wrappers::is_kernel_log_level)
                })
                .map(|(index, _)| index)
                .collect();
            // Without a macro in between, the arguments after the message are the call's.
            let caller_exprs = exprs
                .iter()
                .map(|expr| {
                    if !frames.is_empty() {
                        return None;
                    }
                    let pos = param_index(expr).filter(|pos| *pos > position)?;
                    call.trailing_args().get(pos - position - 1).cloned()
                })
                .collect();
            let mut frames = frames.to_vec();
            frames.push(ChainFrame {
                source_path: def_file.path.clone(),
                line_number: inner.line_no,
                column: inner.column,
                name: inner.name.clone(),
                call_name: inner.call_name.clone().unwrap_or_default(),
                text: inner.text.clone(),
                parameter: param.clone(),
            });
            retval.extend(call.splice(&Splice {
                inner,
                placeholder,
                prefix: prefix.to_string(),
                suffix: suffix.to_string(),
                empty,
                caller_exprs,
                frames,
            }));
        }
        retval
    }
}

/// The least fraction of the non-whitespace text in a log message that the literal text of the
/// statement matched to it has to cover, as a percentage, before other readings of the message
/// are tried, like one with a prefix that is not from the source.  A value without whitespace in
/// it counts as one character, see [`explains_enough`].
const MIN_EXPLAINED_PERCENT: usize = 50;

/// Check if the statement matched to a log message explains enough of the message that other
/// readings of it are not needed.
///
/// A long value does not make a message less explained: only a value with words in it can be
/// another statement's text that this statement's placeholder took, like the `"New USB device
/// strings: Mfr=3"` that `"{}: {}"` takes from `"usb 1-5: New USB device strings: Mfr=3"`.  So
/// a value without whitespace, like an id, a UUID, a path, or a number, counts as one character.
/// When no value has whitespace, which is when the message has no more runs of whitespace
/// between its text than the statement's literal text does
/// ([`Statement::literal_whitespace_runs`]), that leaves the literal text and a character per
/// value, so the test is that the literal text is at least as long as the number of values.
/// Before this, a message with long ids, like `"Setting FINISH state: Completed for <uuid>
/// [ruuid=<id>]"`, failed the test, and the other readings were tried for it: on a 100M-line log
/// that was 47% of the time spent matching, and they never found a better reading there
/// (2026-11-28).  Finding the values with the pattern's captures instead cost most of what it
/// saved: on 1M of those messages, 1.1 s of captures for 1.4 s less of the other readings; this
/// way, matching them took 1.14 s instead of 2.49 s.
fn explains_enough(best: Option<&StatementRef>, body: &str) -> bool {
    let Some(best) = best else {
        return false;
    };
    // The non-whitespace characters, and the runs of whitespace between them.
    let (mut total, mut runs, mut in_ws) = (0, 0, false);
    for c in body.chars() {
        if c.is_whitespace() {
            in_ws = true;
        } else {
            if in_ws && total > 0 {
                runs += 1;
            }
            in_ws = false;
            total += 1;
        }
    }
    explains_with(best.stmt, best.quality, total, runs)
}

/// [`explains_enough()`] for a statement whose literal text in the message has `literal`
/// quality, where the message has `total` characters that are not whitespace and `runs` runs
/// of whitespace between them.
fn explains_with(stmt: &Statement, literal: Quality, total: usize, runs: usize) -> bool {
    let literal = literal.total();
    if literal * 100 >= total * MIN_EXPLAINED_PERCENT {
        return true;
    }
    let values = stmt.pattern().captures_len() - 1;
    literal >= values && runs <= stmt.literal_whitespace_runs()
}

/// [`explains_enough()`] for a statement that wrote the header of a message too, and whose
/// literal text in `body` has `literal` quality, see [`header_reading()`].
fn explains_after_header(stmt: &Statement, literal: Quality, body: &str) -> bool {
    let total = Quality::of_text(body).total();
    let runs = body.split_whitespace().count().saturating_sub(1);
    explains_with(stmt, literal, total, runs)
}

/// Find the first of the ordered candidates whose statement matches `body`.  A statement that
/// only matches with an empty value for a placeholder is passed over for a later candidate that
/// matches without one, even a lower quality one, since a missing value is less likely than the
/// line coming from a different statement.  The exception is when the statement is closer to
/// the line number in the log message, which is better evidence than the values.  The
/// candidates are ordered by [`MessageCategory::match_priority`] first, and a later tier is only
/// searched when nothing in an earlier tier matched, even with an empty value.  Statements that
/// are not `Log` need [`MIN_FALLBACK_QUALITY`], since there are a lot of them, like
/// `format!("{}/{}", dir, name)`, and they would match lines that are not from this source.
/// `in_file` says if the log message has a file name, which the candidates are limited to, see
/// [`can_match()`].
fn first_match<'a, T>(
    candidates: impl IntoIterator<Item = T>,
    body: &str,
    lineno: Option<usize>,
    in_file: bool,
    src_ref: impl Fn(&T) -> &'a Statement,
) -> Option<T> {
    first_match_full(candidates, body, lineno, in_file, src_ref).map(|(candidate, _)| candidate)
}

/// [`first_match`], and whether the candidate matched without an empty value, so the choice can
/// be made again between the matches from several roots without matching them again, see
/// [`choose_match`].
fn first_match_full<'a, T>(
    candidates: impl IntoIterator<Item = T>,
    body: &str,
    lineno: Option<usize>,
    in_file: bool,
    src_ref: impl Fn(&T) -> &'a Statement,
) -> Option<(T, bool)> {
    choose_match(candidates, lineno, in_file, &src_ref, |candidate| {
        let stmt = src_ref(candidate);
        match_stats::record_pattern_check();
        // A statement whose values do not look like the kinds in its format string, like a
        // word for a `%d`, did not produce the message, even though its pattern matches, which
        // happens a lot for one with little literal text, like `"%dx%d"`.
        (stmt.pattern().is_match(body) && stmt.values_fit_kinds(stmt.pattern(), body))
            .then(|| stmt.matches_without_empty_values(body))
    })
}

/// The choice made by [`first_match`] among the ordered candidates, where `matches` says if a
/// candidate matches the message, and if so, whether it does without an empty value.
fn choose_match<'a, T>(
    candidates: impl IntoIterator<Item = T>,
    lineno: Option<usize>,
    in_file: bool,
    src_ref: impl Fn(&T) -> &'a Statement,
    mut matches: impl FnMut(&T) -> Option<bool>,
) -> Option<(T, bool)> {
    let mut with_empty_value: Option<T> = None;
    for candidate in candidates {
        let stmt = src_ref(&candidate);
        if with_empty_value.as_ref().is_some_and(|prior| {
            src_ref(prior).category.match_priority() < stmt.category.match_priority()
        }) {
            break;
        }
        if !can_match(stmt, in_file) {
            continue;
        }
        let Some(without_empty_values) = matches(&candidate) else {
            continue;
        };
        if without_empty_values {
            return match with_empty_value {
                Some(prior)
                    if line_distance(src_ref(&prior), lineno) < line_distance(stmt, lineno) =>
                {
                    Some((prior, false))
                }
                _ => Some((candidate, true)),
            };
        }
        with_empty_value.get_or_insert(candidate);
    }
    with_empty_value.map(|candidate| (candidate, false))
}

/// The least amount of literal text, not counting whitespace, for a statement that is not `Log` to
/// be matched to a log message.
const MIN_FALLBACK_QUALITY: usize = 5;

/// The least amount of alphanumeric literal text for a statement that is not `Log` to be matched
/// to a log message, so one that only joins values with punctuation, like
/// `format!("{}/{}.{}", dir, name, ext)`, is not used.
const MIN_FALLBACK_ALNUM: usize = 3;

/// Check if a statement has enough literal text to be used even when it is not `Log`, see
/// [`MIN_FALLBACK_QUALITY`] and [`MIN_FALLBACK_ALNUM`].
fn has_fallback_quality(stmt: &Statement) -> bool {
    stmt.quality.total() >= MIN_FALLBACK_QUALITY && stmt.quality.alnum >= MIN_FALLBACK_ALNUM
}

/// Check if a statement says enough to be matched to a log message.  A logging call that only
/// joins values with punctuation, like `log.info("%s: %s", a, b)`, matches nearly any text, like a
/// thread dump from a library, so it is only used for a message with the name of its file, which
/// is what `in_file` says.  The line number is not checked, since the log can be from another
/// version of the source.  One without any values, like a `"-----"` separator, only matches
/// itself.
fn can_match(stmt: &Statement, in_file: bool) -> bool {
    if stmt.category != MessageCategory::Log {
        return has_fallback_quality(stmt);
    }
    stmt.quality.alnum > 0 || stmt.kinds.is_empty() || in_file
}

/// Check if a statement could have written the header of a log message, see
/// [`header_reading()`]: a statement that is not a logging call, since the logger writes the
/// header for those, with enough literal text to be matched.
fn is_header_candidate(stmt: &Statement) -> bool {
    stmt.category != MessageCategory::Log && has_fallback_quality(stmt)
}

/// Check if a statement wrote the header of a log message as well as its body, like a
/// `System.out.printf("%s:INFO:Loaded %s%n", Instant.now(), name)` whose timestamp and level
/// the log format read as the header, and return the quality of its literal text in the body.
/// `text` is the header and the body, as they are in the line, and the header is the first
/// `header_len` bytes.  The statement has to match all of `text` and have some of its literal
/// text in the header, since otherwise a placeholder took all of the header, and the body is
/// matched by itself for that.  Since the log format already read the header, only the
/// literal text in the body counts, so a header's `:INFO:` does not make a statement better
/// than one that matches the body by itself.  That has to be enough to match a statement that
/// is not a logging call, see [`has_fallback_quality()`].
fn header_reading(stmt: &Statement, text: &str, header_len: usize) -> Option<Quality> {
    // The prefilter found the statement by text in the header, but one that starts with
    // literal text, like `"cargo"`, has to be at the start of the line.
    if stmt
        .leading_literal()
        .is_some_and(|literal| !text.starts_with(literal))
    {
        return None;
    }
    let pattern = stmt.pattern();
    match_stats::record_pattern_check();
    if !pattern.is_match(text) || !stmt.values_fit_kinds(pattern, text) {
        return None;
    }
    let caps = pattern.captures(text)?;
    let (mut in_header, mut in_body) = (Quality::ZERO, Quality::ZERO);
    let mut add_literal = |start: usize, end: usize| {
        let split = header_len.clamp(start, end);
        in_header += Quality::of_text(&text[start..split]);
        in_body += Quality::of_text(&text[split..end]);
    };
    let mut last = 0;
    for value in caps.iter().skip(1).flatten() {
        if value.start() > last {
            add_literal(last, value.start());
        }
        last = last.max(value.end());
    }
    add_literal(last, text.len());
    let enough = in_body.total() >= MIN_FALLBACK_QUALITY && in_body.alnum >= MIN_FALLBACK_ALNUM;
    (in_header.total() > 0 && enough).then_some(in_body)
}

/// How far a statement is from the line number in a log message, or zero if there is none.
fn line_distance(src_ref: &Statement, lineno: Option<usize>) -> usize {
    lineno.map_or(0, |lineno| {
        if lineno < src_ref.line_no {
            src_ref.line_no - lineno
        } else {
            lineno.saturating_sub(src_ref.end_line_no)
        }
    })
}

/// Order the candidate statements for a log message from best to worst.  `Log` statements are
/// better than the other categories, so those are only a fallback.  Then, higher quality is
/// better and, for the same quality, a statement with the same level as the log message, and
/// then one closer to the line number in the log message.  The line number is only a
/// tie-breaker since it is not always the line of the log call, like for a message built in a
/// lambda.  Then, a statement with fewer placeholders is better.  Any remaining tie goes to the
/// earliest location in the source so that the choice does not depend on the order the
/// candidates were found in.
fn compare_candidates(
    lhs: &StatementRef,
    rhs: &StatementRef,
    lineno: Option<usize>,
    level: Option<LogLevel>,
) -> Ordering {
    let distance = |src_ref: &StatementRef| line_distance(src_ref, lineno);
    let level_matches = |src_ref: &StatementRef| level == Some(src_ref.level);
    lhs.category
        .match_priority()
        .cmp(&rhs.category.match_priority())
        .then_with(|| rhs.quality.cmp(&lhs.quality))
        .then_with(|| level_matches(rhs).cmp(&level_matches(lhs)))
        .then_with(|| distance(lhs).cmp(&distance(rhs)))
        // A placeholder can be empty, so a message like "Done" matches both "Done" and "Done{}".
        .then_with(|| lhs.kinds.len().cmp(&rhs.kinds.len()))
        .then_with(|| {
            (lhs.source_path(), lhs.line_no, lhs.column).cmp(&(
                rhs.source_path(),
                rhs.line_no,
                rhs.column,
            ))
        })
}

/// The key that orders candidates in a single root the same as [`compare_candidates`], where
/// `path_rank` is the position of the statement's file in the order of the paths of the files in
/// the root, from [`Prefilter::rank`].
fn candidate_key(
    src_ref: &StatementRef,
    path_rank: u32,
    lineno: Option<usize>,
    level: Option<LogLevel>,
) -> (u8, Reverse<Quality>, bool, usize, usize, u32, usize, usize) {
    (
        src_ref.category.match_priority(),
        Reverse(src_ref.quality),
        level != Some(src_ref.level),
        line_distance(src_ref, lineno),
        src_ref.kinds.len(),
        path_rank,
        src_ref.line_no,
        src_ref.column,
    )
}

/// Collection of root paths to their tree of source files
/// that contain log statements.
#[derive(Default)]
pub struct LogMatcher {
    roots: HashMap<PathBuf, SourceTree>,
    /// See [`LogMatcher::generation()`].
    generation: u64,
    /// See [`LogMatcher::changes_since()`].
    history: statement_changes::ChangeHistory,
}

/// Options for matching log statements.
#[derive(Debug, Copy, Clone)]
pub struct LogMatchOptions {
    /// Whether to extract variables from log statements.
    pub extract_variables: bool,
    /// Whether a log message can be matched to a statement that is not a logging call when no
    /// logging call matches it, like a `println!()`, a thread dump written to a stream, or the
    /// message of an exception that is logged as is with `log.error(e.getMessage())`.  There are
    /// a lot of those statements, like every string passed to a function, so looking through them
    /// is slow, and they rarely explain a log message, so this is only for when the source of a
    /// message is asked for, not for scanning a whole log.
    pub fallback: bool,
}

impl Default for LogMatchOptions {
    fn default() -> Self {
        Self {
            extract_variables: true,
            fallback: false,
        }
    }
}

/// Identifies a statement in a [`LogMatcher`], so it can be looked up again with
/// [`LogMatcher::statement()`] without matching a message to it again.  It is written out with
/// `to_string()` and read back with `parse()`, so it can be kept anywhere, like as the schema of
/// the statement's messages.  An ID names the same statement for as long as the statement's file
/// is unchanged, through scans of the source and in other processes that load the cache, and no
/// statement once the file changes or the cache is built again.
///
/// A resolved or derived statement, whose message comes from other files too, like a Java
/// constant, or a call through a wrapper, is named by its content (see [`content_key()`]), so
/// it keeps its ID when other files change as long as its match and extraction data stay the same.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct StatementId {
    /// The [`SourceHierTree::epoch()`] that the file's ID was given out in.
    epoch: u64,
    file: SourceFileID,
    kind: StatementKind,
    /// For a [`StatementKind::Literal`] statement, its index in the file's statements with a
    /// string-literal message; else, its [`content_key()`].
    slot: u64,
}

/// Which of a file's lists of statements a [`StatementId`] is for.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
enum StatementKind {
    /// A statement with a string-literal message.
    Literal,
    /// A statement whose message is a constant, or a concatenation with constants in it.
    Resolved,
    /// A statement derived for a call through a wrapper, or for continued lines.
    Derived,
}

impl StatementKind {
    fn as_char(self) -> char {
        match self {
            Self::Literal => 'l',
            Self::Resolved => 'r',
            Self::Derived => 'd',
        }
    }

    fn from_char(ch: char) -> Option<Self> {
        match ch {
            'l' => Some(Self::Literal),
            'r' => Some(Self::Resolved),
            'd' => Some(Self::Derived),
            _ => None,
        }
    }
}

/// Names a resolved or derived statement by its call site, effective message pattern, and
/// argument bindings. A wrapper can produce several patterns from the same source text.
fn content_key(stmt: &Statement) -> u64 {
    let identity = (
        stmt.line_no,
        stmt.end_line_no,
        stmt.column,
        &stmt.text,
        &stmt.segments,
        &stmt.choices,
        (&stmt.kinds, stmt.element_specs),
        (&stmt.args, &stmt.arg_kinds, &stmt.vars, &stmt.var_kinds),
        stmt.level,
        stmt.category,
    );
    let bytes = bincode::serde::encode_to_vec(identity, bincode::config::standard())
        .expect("statement identity can be encoded");
    let digest = Sha256::digest(bytes);
    u64::from_le_bytes(digest[..8].try_into().unwrap())
}

/// The same for two statements of a kind that match the same log messages, and get the same
/// values out of them, as long as their positions in the source, levels and categories don't
/// matter, see [`statement_changes`].  Unlike [`content_key()`], it leaves out where the
/// statement is, so a statement keeps it when an edit moves it to another line.  The level and
/// category are left out too, since `prune_log_calls()` can change them without the statement
/// getting another ID, so the signature of a statement with the same ID stays the same.
pub(crate) fn match_signature(kind: StatementKind, stmt: &Statement) -> u64 {
    let identity = (
        kind.as_char(),
        &stmt.text,
        &stmt.segments,
        &stmt.choices,
        (&stmt.kinds, stmt.element_specs),
        (&stmt.args, &stmt.arg_kinds, &stmt.vars, &stmt.var_kinds),
        stmt.quality,
    );
    let bytes = bincode::serde::encode_to_vec(identity, bincode::config::standard())
        .expect("statement identity can be encoded");
    let mut hasher = std::hash::DefaultHasher::new();
    std::hash::Hash::hash(&bytes, &mut hasher);
    std::hash::Hasher::finish(&hasher)
}

/// `<epoch>.<file>.<kind><slot>`, the numbers in hex, like `9f3c0a6b2e417d58.2a.l3`.
impl std::fmt::Display for StatementId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "{:016x}.{:x}.{}{:x}",
            self.epoch,
            self.file.to_raw(),
            self.kind.as_char(),
            self.slot
        )
    }
}

/// Text that is not a [`StatementId`] as `to_string()` writes it.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
#[error("not a statement ID: {0:?}")]
pub struct ParseStatementIdError(String);

impl std::str::FromStr for StatementId {
    type Err = ParseStatementIdError;

    /// An ID that was written out by `to_string()`.  One that was made up names no statement,
    /// unless it is the same as a real one.
    fn from_str(text: &str) -> Result<Self, Self::Err> {
        let parse = || {
            let mut parts = text.split('.');
            let epoch = u64::from_str_radix(parts.next()?, 16).ok()?;
            let file = u32::from_str_radix(parts.next()?, 16).ok()?;
            let rest = parts.next()?;
            if parts.next().is_some() {
                return None;
            }
            let mut chars = rest.chars();
            let kind = StatementKind::from_char(chars.next()?)?;
            let slot = u64::from_str_radix(chars.as_str(), 16).ok()?;
            Some(Self {
                epoch,
                file: SourceFileID::from_raw(file),
                kind,
                slot,
            })
        };
        parse().ok_or_else(|| ParseStatementIdError(text.to_string()))
    }
}

/// The statement that a log message was matched to by [`LogMatcher::match_statement()`].  Only
/// the [`StatementId`] needs to be kept to get the values of the statement's variables later,
/// with [`LogMatcher::extract_variables()`], without matching the message again.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct StatementMatch {
    pub id: StatementId,
    /// See [`LogMapping::explains_message()`].
    pub explains_message: bool,
    /// True if the statement was found by reading the message in pieces, like a prefix that
    /// no statement produced and then the statement's text, or a chain like `"outer: inner"`,
    /// or by a prefix learned from such a reading.  Unlike a match of the whole message, that
    /// depends on other statements than this one, so it has to be found again when any
    /// statement is removed, see [`StatementChanges::recheck()`].
    pub from_reading: bool,
    /// The offsets in the body of the text that the statement produced, which is all of the
    /// body unless the statement only produced some of it, like after a prefix, or the start
    /// of a chain of messages, like `"outer: inner"`.
    text: (u32, u32),
    /// The offsets of the text at the start of the message that no statement produced, like
    /// the device name that the Linux kernel's `dev_info()` adds.
    prefix: Option<(u32, u32)>,
    /// True if the statement wrote the header of the message too, like a
    /// `System.out.printf("%s:INFO:...", Instant.now())`, so it produced the header and all of
    /// the body, see [`LogRef::header_and_body()`].
    pub header: bool,
}

impl StatementMatch {
    /// The text at the start of `body`, the one that was matched, that no statement produced.
    pub fn prefix<'a>(&self, body: &'a str) -> Option<&'a str> {
        let (start, end) = self.prefix?;
        body.get(start as usize..end as usize)
    }

    fn text<'a>(&self, body: &'a str) -> Option<&'a str> {
        body.get(self.text.0 as usize..self.text.1 as usize)
    }

    /// The text of `log_ref` that the statement produced: the header and the body for a
    /// statement that wrote the header too, see [`Self::header`], or else its part of the body.
    fn text_in<'a>(&self, log_ref: &LogRef<'a>) -> Option<&'a str> {
        if self.header {
            log_ref.header_and_body().map(|(text, _)| text)
        } else {
            self.text(log_ref.body())
        }
    }
}

/// The offsets of `part`, which is a slice of `body`, in it.
fn offsets_in(body: &str, part: &str) -> Option<(u32, u32)> {
    let start = (part.as_ptr() as usize).checked_sub(body.as_ptr() as usize)?;
    let end = start + part.len();
    if end > body.len() {
        return None;
    }
    Some((u32::try_from(start).ok()?, u32::try_from(end).ok()?))
}

/// The number of hex digits of the hash of a root's path in the name of its database, see
/// [`to_cached_name()`].  64 bits is plenty to tell apart the roots of one user.
const ENTRY_HASH_DIGITS: usize = 16;

/// The most characters of a root's base name in the name of its database.
const ENTRY_NAME_CHARS: usize = 32;

/// The name of the database of the root at `path`: part of the root's base name, so a person can
/// tell which root it's for, a hash of the path, which is what tells the roots apart, and the
/// layout of the tables, like `linux-7625a44db62bffff.v2.db`.  The base name only keeps letters,
/// digits, `_` and `-`, so it can't be mistaken for the rest.
fn to_cached_name(path: &Path) -> String {
    let digest = Sha256::digest(path.as_os_str().as_encoded_bytes());
    let hash: String = digest[..ENTRY_HASH_DIGITS / 2]
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect();
    let name: String = path
        .file_name()
        .map(|name| {
            name.to_string_lossy()
                .chars()
                .take(ENTRY_NAME_CHARS)
                .map(|c| {
                    if c.is_ascii_alphanumeric() || c == '_' || c == '-' {
                        c
                    } else {
                        '_'
                    }
                })
                .collect()
        })
        .unwrap_or_default();
    let version = cache_db::SCHEMA_VERSION;
    if name.is_empty() {
        format!("{hash}.v{version}.db")
    } else {
        format!("{name}-{hash}.v{version}.db")
    }
}

/// The path of a file relative to the root it is under, which is empty for a root that is a
/// file.
fn rel_path<'a>(root_path: &Path, path: &'a Path) -> &'a Path {
    path.strip_prefix(root_path).unwrap_or(Path::new(""))
}

/// The path of a file from its path relative to the root it is under, see [`rel_path()`].
fn full_path(root_path: &Path, rel_path: &Path) -> PathBuf {
    if rel_path.as_os_str().is_empty() {
        root_path.to_path_buf()
    } else {
        root_path.join(rel_path)
    }
}

/// How close to when a file was read its modified time can be for it to have possibly changed
/// again afterwards without the time changing, on a file system that only keeps the time to
/// the second, or two seconds for FAT.
const RACY_MODIFICATION: Duration = Duration::from_secs(2);

/// Whether a file that was modified at `modified` and read at `read_at` could have changed
/// after it was read without its modified time changing.  A time with a fraction of a second
/// is from a file system that keeps those, where that won't happen.
fn is_racy(modified: SystemTime, read_at: SystemTime) -> bool {
    let whole_seconds = modified
        .duration_since(UNIX_EPOCH)
        .is_ok_and(|since| since.subsec_nanos() == 0);
    whole_seconds && modified + RACY_MODIFICATION >= read_at
}

/// A file that [`LogMatcher::extract_log_statements_with()`] read.
enum NewFile {
    /// The contents are the same as before the file changed, so it's put back with its old ID.
    Unchanged {
        path: PathBuf,
        id: SourceFileID,
        old_id: SourceFileID,
        key: FileKey,
        read_at: SystemTime,
    },
    Extracted {
        path: PathBuf,
        id: SourceFileID,
        key: FileKey,
        sif: Option<Box<StatementsInFile>>,
        from_cache: bool,
        read_at: SystemTime,
    },
}

/// The name of the file that a root was cached in before there was a database for each one.
fn to_legacy_cached_name(path: &Path) -> String {
    format!(
        "cache.{:x}",
        Sha256::digest(path.as_os_str().as_encoded_bytes())
    )
}

/// The files that [`LogMatcher::refresh()`] found changed.  Useful for knowing if there were
/// any changes that need to be saved to the cache.
#[derive(Default, Debug)]
pub struct ExtractLogSummary {
    pub deleted: u64,
    pub new: u64,
    /// The new files whose statements were in the cache, by the key of their contents, so
    /// they were not extracted.  They are counted in `new` too.
    pub from_cache: u64,
    /// The files whose modified time or size changed, but whose contents did not, so they kept
    /// their statements.
    pub unchanged: u64,
    /// The files in languages that are not scanned that were added or deleted, which only
    /// change the index of files used by [`LogMatcher::find_file()`].
    pub unsupported: u64,
    /// Problems encountered while reading source files.
    pub errors: Vec<LogError>,
}

/// What [`LogMatcher::refresh()`] did.
#[derive(Debug, Default)]
#[non_exhaustive]
pub struct RefreshSummary {
    /// Problems loading the cache, like an entry from an older version.  Most are advice: the
    /// root's files are extracted instead.
    pub cache_errors: Vec<LogError>,
    /// The files that changed, with the problems finding or reading them.
    pub extract: ExtractLogSummary,
}

impl RefreshSummary {
    pub fn changes(&self) -> u64 {
        self.extract.changes()
    }
}

/// What [`LogMatcher::add_root()`] changed.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub struct AddRootSummary {
    /// Whether the path became a root.  False when an existing root already covers it.
    pub added: bool,
    /// The existing roots under the path, which it replaced.
    pub replaced: Vec<PathBuf>,
}

impl ExtractLogSummary {
    pub fn changes(&self) -> u64 {
        self.new
            .saturating_add(self.deleted)
            .saturating_add(self.unsupported)
            .saturating_add(self.unchanged)
    }
}

impl LogMatcher {
    /// Create an empty LogMatcher
    pub fn new() -> Self {
        Self::default()
    }

    /// Find a file, in any language, under one of the roots.  The file with the same name that
    /// shares the longest trailing run of components with the path is chosen, so a path that is
    /// not under a root, like an absolute path from the machine that produced a stack trace,
    /// still matches.  If the path only partially matches more than one file, it is ambiguous
    /// and nothing is returned rather than guessing.
    ///
    /// A relative path with directories, like a Java package's, has to match at least the file
    /// and the directory it is in: `com/foo/Bar.java` is not `com/other/Bar.java`.  A Windows
    /// path, like `C:\src\App\Program.cs` in a .NET trace, is read with `\` as the separator.
    ///
    /// Only the files indexed by [`Self::refresh()`] are found: after just [`Self::add_root()`],
    /// nothing is.
    pub fn find_file(&self, path: &Path) -> Option<FoundFile<'_>> {
        let windows_path = Self::from_windows_path(path);
        let path = windows_path.as_deref().unwrap_or(path);
        let names: Vec<_> = path
            .components()
            .filter_map(|comp| match comp {
                Component::Normal(name) => Some(name),
                _ => None,
            })
            .collect();
        let file_name = *names.last()?;
        // Files are compared by their directories without building their paths, since there can
        // be a lot of files with a common name, like `Makefile`.  They all have the same name.
        fn dir_cmp((lbase, ldir): (&Path, &Path), (rbase, rdir): (&Path, &Path)) -> Ordering {
            let lhs = lbase.components().chain(ldir.components());
            lhs.cmp(rbase.components().chain(rdir.components()))
        }
        // The number of trailing components that match, how many files match that many, and the
        // first of them by path, so that the result does not depend on the order of the roots.
        let mut best: Option<(usize, usize, &SourceTree, SourceFileID, &Path, &Path)> = None;
        for root in self.roots.values() {
            for (id, base, dir) in root.found_files.get(&root.tree.root_path, file_name) {
                let len = std::iter::once(Component::Normal(file_name))
                    .chain(dir.components().rev())
                    .chain(base.components().rev())
                    .zip(names.iter().rev())
                    .take_while(|(comp, name)| comp.as_os_str() == **name)
                    .count();
                match &mut best {
                    Some((best_len, ..)) if len < *best_len => {}
                    Some((best_len, count, best_root, best_id, best_base, best_dir))
                        if len == *best_len =>
                    {
                        *count += 1;
                        if dir_cmp((base, dir), (*best_base, *best_dir)).is_lt() {
                            (*best_root, *best_id, *best_base, *best_dir) = (root, id, base, dir);
                        }
                    }
                    _ => best = Some((len, 1, root, id, base, dir)),
                }
            }
        }
        let (best_len, count, root, id, base, dir) = best?;
        if !path.has_root() && best_len < names.len().min(2) {
            // Only the file name is the same, and the path's directories say where it is.
            return None;
        }
        if count > 1 && best_len < names.len() {
            return None;
        }
        Some(FoundFile {
            root,
            id,
            path: base.join(dir).join(file_name),
        })
    }

    /// `path` with `/` for `\` and without its drive letter, if it's a Windows path: it has
    /// backslashes and no slashes.
    fn from_windows_path(path: &Path) -> Option<PathBuf> {
        let path_str = path.to_str()?;
        if !path_str.contains('\\') || path_str.contains('/') {
            return None;
        }
        let path_str = path_str.replace('\\', "/");
        let bytes = path_str.as_bytes();
        let without_drive =
            if bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':' {
                &path_str[2..]
            } else {
                &path_str[..]
            };
        Some(PathBuf::from(without_drive))
    }

    /// Load a root's tree and statements from its cache database.  The files that this
    /// revision did not extract, or that could not be read before, are left to be scanned.
    fn load_cache_entry(
        root_path: &Path,
        db: &CacheDb,
        on_row: impl FnMut(),
    ) -> Result<SourceTree, LogError> {
        let files = db.load_files(CACHE_REVISION, on_row)?;
        let config = bincode::config::standard();
        let mut entries: Vec<TreeEntry> = Vec::with_capacity(files.len());
        // The statements and the keys of the entries that have them, by the entry's index.
        let mut sifs: Vec<(usize, StatementsInFile)> = Vec::new();
        let mut keys: Vec<(usize, FileKey)> = Vec::new();
        let mut seen_ids: HashSet<SourceFileID> = HashSet::with_capacity(files.len());
        let mut duplicates: Vec<usize> = Vec::new();
        for LoadedFile { row, extract } in files {
            let index = entries.len();
            let path = full_path(root_path, &row.rel_path);
            let file = match (SourceLanguage::from_path(&path), row.state) {
                (Some(language), Some((last_modified_time, size))) => Some(TreeEntryFile {
                    language,
                    last_modified_time,
                    size,
                }),
                // A file in a language that is not scanned, or that was not when it was saved,
                // which is synced again if it is now.
                _ => None,
            };
            let mut scanned = file.is_none();
            if let (Some(_), Some(key), Some(data)) = (&file, row.key, extract) {
                match data {
                    None => scanned = true,
                    Some(data) => {
                        let decoded =
                            bincode::serde::decode_from_slice::<StatementsInFile, _>(&data, config);
                        if let (Ok((mut sif, _)), Some(epoch)) = (decoded, row.epoch) {
                            sif.path = path.to_string_lossy().to_string();
                            sif.id = row.id;
                            sif.epoch = epoch;
                            sifs.push((index, sif));
                            scanned = true;
                        }
                    }
                }
                if scanned {
                    keys.push((index, key));
                }
            }
            if !seen_ids.insert(row.id) {
                duplicates.push(index);
            }
            entries.push(TreeEntry {
                rel_path: row.rel_path,
                id: row.id,
                file,
                scanned,
            });
        }
        // Two processes that added files at the same time could have given the same ID to
        // different files.  The files after the first get new IDs, like new files do.
        let mut next_id = entries
            .iter()
            .map(|entry| entry.id.to_raw().saturating_add(1))
            .max()
            .unwrap_or(0);
        for index in &duplicates {
            entries[*index].id = SourceFileID::from_raw(next_id);
            next_id = next_id.saturating_add(1);
        }
        let ids: Vec<SourceFileID> = entries.iter().map(|entry| entry.id).collect();
        let found: Vec<PathBuf> = entries
            .iter()
            .map(|entry| full_path(root_path, &entry.rel_path))
            .collect();
        let reassigned: BTreeSet<PathBuf> = duplicates
            .iter()
            .map(|index| entries[*index].rel_path.clone())
            .collect();

        let mut retval = SourceTree::new(SourceHierTree::from_entries(root_path, entries));
        for (path, id) in found.iter().zip(&ids) {
            retval.found_files.add(root_path, path, *id);
        }
        for (index, key) in keys {
            retval.file_keys.insert(ids[index], key);
        }
        let epoch = retval.tree.epoch();
        for (index, mut sif) in sifs {
            if sif.id != ids[index] {
                sif.id = ids[index];
                sif.epoch = epoch;
            }
            sif.to_lookup_pair().into_iter().for_each(|(name, sid)| {
                retval
                    .file_name_to_sources
                    .entry(name)
                    .or_default()
                    .push(sid);
            });
            retval.files_with_statements.insert(sif.id, sif);
        }
        *retval
            .unsaved
            .get_mut()
            .unwrap_or_else(PoisonError::into_inner) = UnsavedChanges {
            all: false,
            paths: reassigned,
            extracted: HashSet::new(),
        };
        retval.resolve_message_refs();
        retval.prune_log_calls();
        for sif in retval.files_with_statements.values_mut() {
            sif.rekey();
        }
        retval.rebuild_prefilter();
        Ok(retval)
    }

    /// Try to load SourceTrees from the cache for roots that have yet to be looked up or scanned.
    #[must_use]
    fn load_from_cache(&mut self, cache: &Cache, tracker: &ProgressTracker) -> Vec<LogError> {
        tracker.begin_step(format!(
            "Loading cached log statements from: {}",
            cache.location.display()
        ));
        let mut old_roots: HashMap<PathBuf, SourceTree> = HashMap::new();
        let mut retval: Vec<LogError> = Vec::new();
        std::mem::swap(&mut self.roots, &mut old_roots);
        // The database of each root that has one, with its number of files.
        type Opened = Option<Result<(CacheDb, u64), LogError>>;
        let entries: Vec<(PathBuf, SourceTree, Opened)> = old_roots
            .into_iter()
            .map(|(root_path, old_root)| {
                let opened = if old_root.skip_cache_load {
                    None
                } else {
                    let db_path = cache.location.join(to_cached_name(&root_path));
                    CacheDb::open_existing(&db_path)
                        .and_then(|db| {
                            db.map(|db| db.file_count().map(|count| (db, count)))
                                .transpose()
                        })
                        .transpose()
                };
                (root_path, old_root, opened)
            })
            .collect();
        let total_files = entries
            .iter()
            .map(|entry| match &entry.2 {
                Some(Ok((_, count))) => *count,
                _ => 0,
            })
            .sum();
        let work_guard = tracker.doing_work(total_files, "files".to_string());
        let mut found = 0;
        let mut not_found = 0;
        let mut skipped = 0;
        let mut current = 0;
        for (root_path, old_root, opened) in entries {
            if old_root.skip_cache_load {
                current += 1;
                self.roots.insert(root_path, old_root);
                continue;
            }
            let mut new_root = match opened {
                Some(Ok((db, count))) => {
                    let start = work_guard.completed();
                    let loaded = Self::load_cache_entry(&root_path, &db, || work_guard.inc(1));
                    // An entry that failed will not have been read all the way through.
                    work_guard.inc(count.saturating_sub(work_guard.completed() - start));
                    match loaded {
                        Ok(new_root) => {
                            found += 1;
                            // The time it was modified is when it was last used, see
                            // `Cache::sweep()`.
                            let _ = File::options()
                                .write(true)
                                .open(cache.location.join(to_cached_name(&root_path)))
                                .and_then(|file| file.set_modified(SystemTime::now()));
                            new_root
                        }
                        Err(err) => {
                            skipped += 1;
                            retval.push(err);
                            old_root
                        }
                    }
                }
                Some(Err(err)) => {
                    skipped += 1;
                    retval.push(err);
                    old_root
                }
                None => {
                    not_found += 1;
                    old_root
                }
            };
            new_root.skip_cache_load = true;
            self.roots.insert(root_path, new_root);
        }
        if found > 0 {
            self.generation += 1;
        }
        tracker.end_step(format!(
            "found {}; skipped {}; not found {}; already checked or scanned {}",
            found, skipped, not_found, current
        ));

        retval
    }

    /// Save the changes to the log statements to the cache: for each root, the files that were
    /// added, changed or removed since it was loaded from the cache or last saved, or all of
    /// them if it was not loaded from the cache.
    pub fn cache_to(&self, cache: &Cache, tracker: &ProgressTracker) -> Result<(), LogError> {
        tracker.begin_step(format!(
            "Saving log statements to: {}",
            cache.location.display()
        ));
        cache.sweep_once();
        let work_guard = tracker.doing_work(self.roots.len() as u64, "root".to_string());
        let mut saved: u64 = 0;
        for (root_path, root) in &self.roots {
            saved += root.save_to(cache, root_path)?;
            work_guard.inc(1);
        }
        tracker.end_step(format!(
            "{} files saved for {} roots",
            saved,
            self.roots.len()
        ));

        Ok(())
    }

    /// True if no log statements are recognized by this matcher.
    pub fn is_empty(&self) -> bool {
        self.statements().next().is_none()
    }

    /// A number that changes whenever the roots, their statements, or the files found under them
    /// might have changed: when a root is added, and when [`Self::refresh()`] loads a cache entry
    /// or finds new, changed, or deleted files.  A caller that keeps something derived from the
    /// statements, like which statement each log message came from, only has to redo it when
    /// this changes.
    pub fn generation(&self) -> u64 {
        self.generation
    }

    /// Bring the statements up to date with the source under the roots: load the cached
    /// statements of the roots that have not been looked up yet, when given a cache, find the
    /// files under the roots, and extract the statements from the new and changed ones.  Then
    /// the statements for calls through wrappers are derived again and the prefilters built.
    /// The cache is not written: call [`Self::cache_to()`] when the summary has changes.
    pub fn refresh(&mut self, cache: Option<&Cache>, tracker: &ProgressTracker) -> RefreshSummary {
        let mut retval = RefreshSummary::default();
        if let Some(cache) = cache {
            retval.cache_errors = self.load_from_cache(cache, tracker);
        }
        let mut errors = self.discover_sources(tracker);
        retval.extract = self.extract_log_statements_with(cache, tracker);
        errors.append(&mut retval.extract.errors);
        retval.extract.errors = errors;
        self.record_changes();
        retval
    }

    /// Add a source root path
    /// Add a directory to search for source files.  A path under an existing root
    /// is already covered and ignored.  Existing roots under the new path are
    /// replaced by it, so a file is only ever in one root; otherwise its statements
    /// would be found (and reported) once per root.  The summary says what changed,
    /// so a caller knows if there's anything new to load or scan.
    pub fn add_root(&mut self, path: &Path) -> Result<AddRootSummary, LogError> {
        let path = path.canonicalize().unwrap_or(path.to_owned());
        let mut retval = AddRootSummary::default();
        if self.match_path(&path).is_some() {
            return Ok(retval);
        }
        self.roots.retain(|existing_path, _| {
            let under = existing_path.starts_with(&path);
            if under {
                retval.replaced.push(existing_path.clone());
            }
            !under
        });
        self.roots
            .entry(path.to_owned())
            .or_insert_with(|| SourceTree::new(SourceHierTree::from(&path)));
        self.generation += 1;
        retval.added = true;
        retval.replaced.sort();
        Ok(retval)
    }

    /// Check if the given path is covered by any of the roots in this matcher.
    pub fn match_path(&self, path: &Path) -> Option<(&PathBuf, &SourceTree)> {
        self.roots
            .iter()
            .find(|(existing_path, _coll)| path.starts_with(existing_path))
    }

    pub fn find_source_file_statements(&self, path: &Path) -> Vec<&StatementsInFile> {
        self.roots
            .values()
            .flat_map(|root| {
                root.tree
                    .find_file(path)
                    .into_iter()
                    .filter_map(|(_actual_path, info)| root.files_with_statements.get(&info.id))
            })
            .collect()
    }

    /// Traverse the roots looking for supported source files.
    #[must_use]
    fn discover_sources(&mut self, tracker: &ProgressTracker) -> Vec<LogError> {
        tracker.begin_step("Finding source code".to_string());
        let pguard = tracker.doing_work(self.roots.len() as u64, "paths".to_string());
        self.roots.par_iter_mut().for_each(|(_path, coll)| {
            coll.tree.sync();
            pguard.inc(1);
        });
        let mut retval: Vec<LogError> = Vec::new();
        let mut file_count: usize = 0;
        self.roots.values().for_each(|coll| {
            coll.tree.visit(|node| match &node.content {
                SourceHierContent::File { .. } => file_count += 1,
                SourceHierContent::UnsupportedFile { .. } => {}
                SourceHierContent::Directory { .. } => {}
                SourceHierContent::Error { ref source } => retval.push(source.clone()),
                SourceHierContent::Unknown { .. } => {}
            });
        });
        tracker.end_step(format!("{} files found", file_count));

        retval
    }

    /// Scan the source files looking for potential log statements.
    #[cfg(test)]
    fn extract_log_statements(&mut self, tracker: &ProgressTracker) -> ExtractLogSummary {
        self.extract_log_statements_with(None, tracker)
    }

    /// Scan the source files looking for potential log statements, getting what was extracted
    /// from the files with the same contents from the cache, if there is one.
    fn extract_log_statements_with(
        &mut self,
        cache: Option<&Cache>,
        tracker: &ProgressTracker,
    ) -> ExtractLogSummary {
        let mut retval = ExtractLogSummary::default();
        let mut ref_summary = MessageRefSummary::default();
        tracker.begin_step("Extracting log statements".to_string());
        let mut indexed_file = false;
        self.roots.iter_mut().for_each(|(_path, coll)| {
            coll.skip_cache_load = true;
            let events: Vec<ScanEvent> = coll.tree.scan().collect();
            let new_files = events
                .iter()
                .filter(|event| matches!(event, ScanEvent::NewFile(..)))
                .count();
            let guard = tracker.doing_work(new_files as u64, "files".to_string());
            let mut new_files = Vec::with_capacity(new_files);
            // The files that were removed, or changed, with their IDs and keys.  A changed file
            // whose contents turn out to be the same is put back the way it was.
            let mut removed: HashMap<PathBuf, (SourceFileID, Option<FileKey>)> = HashMap::new();
            let mut removed_sifs: HashMap<SourceFileID, StatementsInFile> = HashMap::new();
            let unsaved = coll
                .unsaved
                .get_mut()
                .unwrap_or_else(PoisonError::into_inner);
            for event in events {
                let (ScanEvent::NewFile(path, _)
                | ScanEvent::NewUnsupportedFile(path, _)
                | ScanEvent::DeletedFile(path, _)) = &event;
                if !unsaved.all {
                    unsaved
                        .paths
                        .insert(rel_path(&coll.tree.root_path, path).to_path_buf());
                }
                match event {
                    ScanEvent::NewFile(path, info) => {
                        indexed_file |= coll.found_files.add(&coll.tree.root_path, &path, info.id);
                        new_files.push((path, info));
                    }
                    ScanEvent::NewUnsupportedFile(path, id) => {
                        retval.unsupported += 1;
                        coll.found_files.add(&coll.tree.root_path, &path, id);
                    }
                    ScanEvent::DeletedFile(path, id) => {
                        if let Some(sif) = coll.files_with_statements.remove(&id) {
                            removed_sifs.insert(id, sif);
                        }
                        coll.racy.remove(&id);
                        coll.found_files.remove(&path, id);
                        if SourceLanguage::from_path(&path).is_some() {
                            removed.insert(path, (id, coll.file_keys.remove(&id)));
                        } else {
                            retval.unsupported += 1;
                        }
                    }
                }
            }
            // Removed in one pass, since every file can change at once, like after switching
            // branches.
            if !removed_sifs.is_empty() {
                coll.file_name_to_sources.retain(|_, ids| {
                    ids.retain(|id| !removed_sifs.contains_key(id));
                    !ids.is_empty()
                });
            }
            // What was extracted from the files with the same contents is in the cache, unless
            // this is the first time the root is scanned.
            let db = cache
                .and_then(|cache| {
                    CacheDb::open_existing(
                        &cache.location.join(to_cached_name(&coll.tree.root_path)),
                    )
                    .ok()
                    .flatten()
                })
                .map(Mutex::new);
            let epoch = coll.tree.epoch();
            // Each file is read and extracted by the same worker, so the work is spread over all
            // of the threads and only the files being worked on are in memory.
            let results: Vec<Result<NewFile, (PathBuf, LogError)>> = new_files
                .into_par_iter()
                .map(|(path, info)| {
                    let read_at = SystemTime::now();
                    let code = File::open(&path)
                        .map_err(|err| LogError::CannotReadSourceFile {
                            path: path.clone(),
                            source: Arc::new(err),
                        })
                        .and_then(|file| CodeSource::new(&path, info, file));
                    let code = match code {
                        Ok(code) => code,
                        Err(err) => {
                            guard.inc(1);
                            return Err((path, err));
                        }
                    };
                    let id = code.info.id;
                    let key = code.key;
                    if let Some((old_id, _)) = removed
                        .get(&path)
                        .filter(|(_, old_key)| *old_key == Some(key))
                    {
                        guard.inc(1);
                        return Ok(NewFile::Unchanged {
                            path,
                            id,
                            old_id: *old_id,
                            key,
                            read_at,
                        });
                    }
                    let cached = db.as_ref().and_then(|db| {
                        let data = db
                            .lock()
                            .unwrap_or_else(PoisonError::into_inner)
                            .extract(&key, CACHE_REVISION)
                            .ok()??;
                        match data {
                            None => Some(None),
                            Some(data) => {
                                let config = bincode::config::standard();
                                let (mut sif, _) = bincode::serde::decode_from_slice::<
                                    StatementsInFile,
                                    _,
                                >(&data, config)
                                .ok()?;
                                sif.path = code.filename.clone();
                                sif.id = id;
                                Some(Some(sif))
                            }
                        }
                    });
                    let from_cache = cached.is_some();
                    let sif = match cached {
                        Some(sif) => {
                            guard.inc(1);
                            sif
                        }
                        None => extract_logging_guarded(std::slice::from_ref(&code), &guard).pop(),
                    };
                    Ok(NewFile::Extracted {
                        path,
                        id,
                        key,
                        sif: sif.map(Box::new),
                        from_cache,
                        read_at,
                    })
                })
                .collect();
            drop(db);
            let mut unreadable: Vec<PathBuf> = Vec::new();
            for result in results {
                let (path, id, key, read_at) = match result {
                    Ok(NewFile::Unchanged {
                        path,
                        id,
                        old_id,
                        key,
                        read_at,
                    }) => {
                        retval.unchanged += 1;
                        removed.remove(&path);
                        coll.tree.set_file_id(&path, old_id);
                        coll.found_files.remove(&path, id);
                        coll.found_files.add(&coll.tree.root_path, &path, old_id);
                        if let Some(sif) = removed_sifs.remove(&old_id) {
                            sif.to_lookup_pair().into_iter().for_each(|(name, sid)| {
                                coll.file_name_to_sources.entry(name).or_default().push(sid);
                            });
                            coll.files_with_statements.insert(old_id, sif);
                        }
                        (path, old_id, key, read_at)
                    }
                    Ok(NewFile::Extracted {
                        path,
                        id,
                        key,
                        sif,
                        from_cache,
                        read_at,
                    }) => {
                        retval.new += 1;
                        if from_cache {
                            retval.from_cache += 1;
                        } else {
                            unsaved.extracted.insert(id);
                        }
                        if let Some(mut sif) = sif.map(|sif| *sif) {
                            // The file's ID was given out by this tree as it is now, since a
                            // file with statements from earlier is kept with its old ID.
                            sif.epoch = epoch;
                            sif.to_lookup_pair().into_iter().for_each(|(name, sid)| {
                                coll.file_name_to_sources.entry(name).or_default().push(sid);
                            });
                            coll.files_with_statements.insert(sif.id, sif);
                        }
                        (path, id, key, read_at)
                    }
                    Err((path, err)) => {
                        retval.errors.push(err);
                        unreadable.push(path);
                        continue;
                    }
                };
                coll.file_keys.insert(id, key);
                // A file that was changed right before it was read could have been changed
                // again right after without its modified time changing, if the file system
                // only keeps it to the second.
                let modified = coll
                    .tree
                    .entry(rel_path(&coll.tree.root_path, &path))
                    .and_then(|entry| entry.file)
                    .map(|file| file.last_modified_time);
                if modified.is_some_and(|modified| is_racy(modified, read_at)) {
                    coll.racy.insert(id);
                }
            }
            retval.deleted += removed.len() as u64;
            // The scan marked these as done, but they need to be retried on the next run.
            unreadable
                .iter()
                .for_each(|path| coll.tree.mark_unscanned(path));
            let summary = coll.resolve_message_refs();
            ref_summary.resolved += summary.resolved;
            ref_summary.not_found += summary.not_found;
            ref_summary.no_text += summary.no_text;
            coll.prune_log_calls();
        });
        tracker.step("linking calls through wrappers".to_string());
        let (derived, joined) = self.link_statements();
        // Built now, instead of when the first message is matched, so the time is reported
        // with the rest of the work of loading the statements.
        tracker.step("indexing the statements".to_string());
        self.roots.par_iter().for_each(|(_path, coll)| {
            rayon::join(|| coll.log_prefilter(), || coll.find_prefilter());
        });
        let mut found = format!("{} found", self.statements().count());
        if derived > 0 {
            found.push_str(&format!(", {derived} more for calls through wrappers"));
        }
        if joined > 0 {
            found.push_str(&format!(", {joined} more for continued lines"));
        }
        if ref_summary.resolved + ref_summary.not_found + ref_summary.no_text > 0 {
            found.push_str(&format!(
                " ({} with a message constant; {} constants not found, {} without text)",
                ref_summary.resolved, ref_summary.not_found, ref_summary.no_text
            ));
        }
        tracker.end_step(found);
        if retval.changes() > 0 || indexed_file {
            self.generation += 1;
        }

        retval
    }

    /// Derive statements for the C and C++ calls whose message goes through a wrapper that
    /// changes it, and rebuild the prefilters with them.  A wrapper is a function-like macro
    /// that passes the message on, like
    /// `#define acpi_handle_info(handle, fmt, ...) acpi_handle_printk(KERN_INFO, handle, fmt, ...)`,
    /// which can add text, like `"foo: " fmt`, and a function that prints the message with a
    /// statement of its own, either a string passed for a `%s`, like the
    /// `show_string(udev, "Product", udev->product)` calls of
    /// `dev_info(&udev->dev, "%s: %s\n", id, string)` in `show_string()`, or the format string
    /// of a variadic function printed with the Linux kernel's `%pV`, like the
    /// `printk("%sACPI: %s: %pV", ...)` in `acpi_handle_printk()`.  The wrappers can be in any
    /// root, like a macro in a header.  A wrapper defined in the same file as the call is used
    /// before one in other files, since C functions are often `static`, and one defined in
    /// several other files is not used, since it is not known which one is called.  Then, the
    /// statements for the lines that are continued, see `join_continued_lines()`, are derived.
    /// Returns the number of statements derived for wrappers and for continued lines.  See
    /// `Statement::splice()`.
    fn link_statements(&mut self) -> (usize, usize) {
        for coll in self.roots.values_mut() {
            for sif in coll.files_with_statements.values_mut() {
                sif.derived_statements.clear();
            }
        }
        let c_files = || {
            self.roots
                .iter()
                .flat_map(|(root, coll)| {
                    coll.files_with_statements
                        .values()
                        .map(move |sif| (root, sif))
                })
                .filter(|(_, sif)| sif.language.is_c_family())
        };
        let mut macros: HashMap<&str, Vec<(&StatementsInFile, &wrappers::MacroWrapper)>> =
            HashMap::new();
        let mut functions: HashMap<&str, Vec<(&StatementsInFile, &Statement)>> = HashMap::new();
        for (_, sif) in c_files() {
            for wrapper in &sif.macros {
                macros
                    .entry(wrapper.name.as_str())
                    .or_default()
                    .push((sif, wrapper));
            }
            for stmt in &sif.log_statements {
                // Not only log statements, since a wrapper can print with a call that does
                // not look like logging, like `printk("%sACPI: %s: %pV", level, ...)`.
                if !stmt.kinds.is_empty() {
                    functions
                        .entry(stmt.qualified_name.as_str())
                        .or_default()
                        .push((sif, stmt));
                }
            }
        }
        let wrappers = Wrappers { macros, functions };
        let derived: Vec<(PathBuf, SourceFileID, Statement)> = c_files()
            .flat_map(|(root, sif)| {
                let wrappers = &wrappers;
                sif.log_statements.iter().flat_map(move |call| {
                    let mut stmts = wrappers.link(call, sif);
                    if let Some(expanded) = wrappers.expand(call, sif) {
                        stmts.extend(wrappers.link(&expanded, sif));
                        stmts.push(expanded);
                    }
                    stmts
                        .into_iter()
                        .map(move |stmt| (root.clone(), sif.id, stmt))
                })
            })
            .collect();
        let count = derived.len();
        for (root, file_id, stmt) in derived {
            if let Some(sif) = self
                .roots
                .get_mut(&root)
                .and_then(|coll| coll.files_with_statements.get_mut(&file_id))
            {
                sif.derived_statements.push(stmt);
            }
        }
        let mut joined_count = 0;
        for coll in self.roots.values_mut() {
            for sif in coll.files_with_statements.values_mut() {
                if sif.language.is_c_family() {
                    let joined = join_continued_lines(sif);
                    joined_count += joined.len();
                    sif.derived_statements.extend(joined);
                }
                sif.rekey();
            }
        }
        self.roots
            .values_mut()
            .for_each(SourceTree::rebuild_prefilter);
        (count, joined_count)
    }

    /// Attempt to match the given log message, and get the values of the statement's variables
    /// in it, when [`LogMatchOptions::extract_variables`] asks for them.  This is
    /// [`Self::match_statement()`], [`Self::statement()`] and [`Self::extract_variables()`] in
    /// one: use those to only get the values of the messages that need them, like the ones on
    /// the screen, without matching the messages again.
    pub fn match_log_statement<'a, 's>(
        &'s self,
        log_ref: &LogRef<'a>,
        options: &LogMatchOptions,
    ) -> Option<LogMapping<'a, 's>> {
        let found = self.match_statement(log_ref, options.fallback)?;
        let body = log_ref.body();
        let src_ref = self.statement(found.id)?;
        // The text that the statement produced is known here, so it is not looked for again.
        let variables = if options.extract_variables {
            match_stats::timed(Step::Variables, || {
                Some(extract_variables_from(
                    found.text_in(log_ref)?,
                    src_ref.stmt,
                ))
            })?
        } else {
            Vec::new()
        };
        Some(LogMapping {
            log_ref: *log_ref,
            src_ref: Some(src_ref),
            prefix: found.prefix(body),
            variables,
        })
    }

    /// Find the statement that produced the given log message, without getting the values of
    /// its variables, see [`StatementMatch`].  If the message has a file name and line number,
    /// the statements in a root that matched earlier messages with the same ones are tried
    /// before the rest of that root.  The best match from each root is found and then the best
    /// of those is chosen the same way as within a root, so a generic statement in one root,
    /// like `"%s\n"`, does not hide a better one in another, and the result does not depend on
    /// the order of the roots.  See [`LogMatchOptions::fallback`] for `fallback`.
    ///
    /// Without `fallback`, a message that matches nothing is remembered by its file name and
    /// line number, and the next messages with the same ones are not looked for, so the time
    /// spent on a log with a lot of messages from code that is not in the roots, or that
    /// log2src does not understand, is not spent over and over.  A line that a logging call
    /// covers is not remembered, since a message from another version of that call, like one
    /// logged before its text was edited, says nothing about the next one.  Otherwise, like the
    /// cache of the statements that matched, this depends on the order of the messages: a
    /// message that would match is not found if one with the same file and line that did not
    /// match came first.
    ///
    /// The file name can also be the name of the logger, like `app.db`, if there is no line
    /// number.  Only the statements in the files for it are used, if there are any.
    pub fn match_statement(&self, log_ref: &LogRef, fallback: bool) -> Option<StatementMatch> {
        let start = std::time::Instant::now();
        let log_ref = &self.resolve_logger(log_ref);
        if !fallback && self.known_unmatched(log_ref) {
            match_stats::record_line_cache_negative_hit();
            match_stats::record_message(start, Outcome::Unmatched, log_ref.body());
            return None;
        }
        let (found, outcome) = self.match_statement_inner(log_ref, fallback);
        if !fallback && matches!(outcome, Outcome::Unmatched) {
            self.roots
                .values()
                .for_each(|coll| coll.remember_unmatched(log_ref));
        }
        match_stats::record_message(start, outcome, log_ref.body());
        found
    }

    /// Leave out the file name of a log message if it is the name of a logger that no root has
    /// files for.  Unlike a file name, that does not mean the message is from somewhere else,
    /// since a logger can be given any name.
    fn resolve_logger<'a>(&self, log_ref: &LogRef<'a>) -> LogRef<'a> {
        let mut resolved = *log_ref;
        if let (Some(name), Some(details)) = (log_ref.logger_name(), resolved.details.as_mut()) {
            let mut roots = self.roots.values();
            if roots.all(|coll| coll.files_of_logger(name).is_empty()) {
                details.file = None;
            }
        }
        resolved
    }

    /// The statement with the given ID, from [`Self::match_statement()`], or `None` if the ID
    /// names no statement any more, see [`StatementId`].
    pub fn statement(&self, id: StatementId) -> Option<StatementRef<'_>> {
        self.locate(id).map(|(_, src_ref, _)| src_ref)
    }

    /// Get the values of the variables of a statement in a log message's body, where the
    /// statement is the one that [`Self::match_statement()`] found for the message, so only its
    /// ID has to be kept, not anything about the message.  `None` if the statement is not
    /// found, see [`Self::statement()`], or it did not produce any of the body.
    ///
    /// The statement might only have produced part of the body, like after a prefix, so that
    /// part is looked for again, but only with this statement, which is much less work than
    /// matching the message: the statement is tried on all of the body, then after the prefixes
    /// learned for it, and then the body is read with only it, the way the match did when the
    /// message had a prefix or was a chain, like `"outer: inner"`.
    pub fn extract_variables(&self, id: StatementId, body: &str) -> Option<Vec<VariablePair>> {
        let (tree, src_ref, index) = self.locate(id)?;
        match_stats::timed(Step::Variables, || {
            let text = tree.statement_text(src_ref, (id.file, index), body)?;
            Some(extract_variables_from(text, src_ref.stmt))
        })
    }

    /// [`Self::extract_variables()`] for all of a log message, which, unlike its body, also
    /// has the values in the header of a message whose statement wrote the header too, like
    /// the timestamp of a `System.out.printf("%s:INFO:...", Instant.now())`, see
    /// [`StatementMatch::header`].  `found` is the match of `log_ref` from
    /// [`Self::match_statement()`], which says which of its text the statement produced.
    pub fn extract_variables_in(
        &self,
        found: &StatementMatch,
        log_ref: &LogRef,
    ) -> Option<Vec<VariablePair>> {
        if found.header {
            let (_, src_ref, _) = self.locate(found.id)?;
            let text = found.text_in(log_ref)?;
            return Some(match_stats::timed(Step::Variables, || {
                extract_variables_from(text, src_ref.stmt)
            }));
        }
        self.extract_variables(found.id, log_ref.body())
    }

    /// [`Self::extract_variables_in()`] for a statement that only the ID is known for, like one
    /// from a schema that was kept, without the [`StatementMatch`] that says whether it wrote
    /// the header of the message too.  That is checked again, with only this statement: if it
    /// matches the header and the body together, the way [`Self::match_statement()`] found such
    /// a statement, the values come from both, or else they come from the body, see
    /// [`Self::extract_variables()`].  `None` if the statement is not found or it produced none
    /// of the message.
    pub fn extract_variables_by_id(
        &self,
        id: StatementId,
        log_ref: &LogRef,
    ) -> Option<Vec<VariablePair>> {
        let (_, src_ref, _) = self.locate(id)?;
        let header_text = log_ref
            .header_and_body()
            .filter(|(text, header_len)| header_reading(src_ref.stmt, text, *header_len).is_some());
        if let Some((text, _)) = header_text {
            return Some(match_stats::timed(Step::Variables, || {
                extract_variables_from(text, src_ref.stmt)
            }));
        }
        self.extract_variables(id, log_ref.body())
    }

    /// The statement with the given ID, the tree it is in, and its index in its file's
    /// `matchable_statements()`.  The roots number their files separately, so the file is
    /// looked for in each, with the ID's epoch, which only one has.
    fn locate(&self, id: StatementId) -> Option<(&SourceTree, StatementRef<'_>, usize)> {
        self.roots.values().find_map(|tree| {
            let sif = tree
                .files_with_statements
                .get(&id.file)
                .filter(|sif| sif.epoch == id.epoch)?;
            let index = sif.index_for(id.kind, id.slot)?;
            Some((tree, sif.statement(index)?, index))
        })
    }

    /// The ID of a statement from this matcher, like one from [`Self::find_source_file_statements()`],
    /// see [`StatementId`].  `None` for one that is not matched to messages, like a bare
    /// continuation.
    pub fn statement_id(&self, src_ref: StatementRef) -> Option<StatementId> {
        let sif = src_ref.file;
        let (kind, slot) = sif.key_at(sif.index_of(src_ref.stmt)?)?;
        Some(StatementId {
            epoch: sif.epoch,
            file: sif.id,
            kind,
            slot,
        })
    }

    /// The match for a statement that produced `text`, and the `prefix` in front of it, which
    /// are slices of `body`.
    fn to_statement_match(
        &self,
        src_ref: StatementRef,
        body: &str,
        text: &str,
        prefix: Option<&str>,
        explains_message: bool,
        from_reading: bool,
    ) -> Option<StatementMatch> {
        Some(StatementMatch {
            id: self.statement_id(src_ref)?,
            explains_message,
            from_reading,
            text: offsets_in(body, text)?,
            prefix: match prefix {
                Some(prefix) => Some(offsets_in(body, prefix)?),
                None => None,
            },
            header: false,
        })
    }

    /// Check if an earlier message with the same file name and line number as this one matched
    /// nothing, and nothing else could match it: every root either remembers that, or has no
    /// files with that name.
    fn known_unmatched(&self, log_ref: &LogRef) -> bool {
        let mut remembered = false;
        for coll in self.roots.values() {
            match coll.known_unmatched(log_ref) {
                Some(true) => remembered = true,
                Some(false) => {}
                None => return false,
            }
        }
        remembered
    }

    fn match_statement_inner(
        &self,
        log_ref: &LogRef,
        fallback: bool,
    ) -> (Option<StatementMatch>, Outcome) {
        let lineno = log_ref.details.as_ref().and_then(|details| details.lineno);
        let level = log_ref.level();
        let body = log_ref.body();
        let candidates = self
            .roots
            .values()
            .filter_map(|coll| {
                match_stats::timed(Step::LineCache, || {
                    coll.find_cached_match(log_ref, fallback)
                })
                .or_else(|| {
                    match_stats::timed(Step::Prefilter, || coll.find_best_match(log_ref, fallback))
                })
            })
            .sorted_by(|lhs, rhs| compare_candidates(&lhs.0, &rhs.0, lineno, level));
        // Each root's statement already matched, so only the choice between them is made again.
        let best = choose_match(
            candidates,
            lineno,
            log_ref.has_file(),
            |(src_ref, _)| src_ref.stmt,
            |(_, without_empty_values)| Some(*without_empty_values),
        )
        .map(|((src_ref, _), _)| src_ref);
        let best_explains = explains_enough(best.as_ref(), body);
        if !best_explains {
            // A statement that wrote the header too competes with the best one for the body,
            // like a logging call does, since the body alone often matches a statement with
            // less text that did not write it, like `"{}: {}"`.  Like the readings below, it is
            // only looked for when the best statement does not explain enough of the body, and
            // they compete with it, so one that finds a better statement is used instead.
            let header =
                match_stats::timed(Step::Header, || self.header_match(log_ref, best.as_ref()));
            // A reading has to be better than the best statement and the header's.
            let beats = |score: Quality| {
                best.as_ref().is_none_or(|best| score > best.quality)
                    && header.as_ref().is_none_or(|(_, quality)| score > *quality)
            };
            let trimmed = body.trim();
            // A prefix that was found in front of an earlier message from the statement.
            let learned = match_stats::timed(Step::Learned, || {
                self.roots
                    .values()
                    .filter_map(|coll| coll.learned_match(log_ref, fallback))
                    .min_by(|lhs, rhs| compare_candidates(&lhs.0, &rhs.0, lineno, level))
            });
            // The same test as for the slow way's reading below.
            if let Some((src_ref, start, score)) = learned {
                if beats(score) {
                    let prefix = message_source::prefix_end(trimmed, start)
                        .and_then(|end| trim_prefix(&trimmed[..end]));
                    let explains = explains_after_prefix(&src_ref, body, prefix);
                    let found = self.to_statement_match(
                        src_ref,
                        body,
                        &trimmed[start..],
                        prefix,
                        explains,
                        true,
                    );
                    if found.is_some() {
                        return (found, Outcome::Learned);
                    }
                }
            }
            let explained = match_stats::timed(Step::Explain, || {
                self.explain_log_body(log_ref, fallback, best.as_ref())
            });
            if let Some((source, learnable)) = explained {
                if beats(source.score) {
                    if let (Some(learnable), Some(prefix), Some(start)) =
                        (&learnable, source.prefix.as_deref(), source.start)
                    {
                        if let Some(separator) = trimmed.get(prefix.len()..start) {
                            learnable.tree.learn_prefix(learnable.id, separator);
                        }
                    }
                    let prefix = source.prefix.as_deref().and_then(|prefix| {
                        let body = body.trim_start();
                        trim_prefix(body.get(..prefix.len()).filter(|start| *start == prefix)?)
                    });
                    // The statement's text is the first piece of the message after the prefix.
                    let from = source.prefix.as_deref().map_or(0, str::len);
                    let text = trimmed.get(from..).and_then(|rest| {
                        rest.find(&source.text)
                            .map(|pos| &rest[pos..pos + source.text.len()])
                    });
                    debug_assert!(text.is_some(), "{:?} not in {trimmed:?}", source.text);
                    if let Some(text) = text {
                        let explains = explains_after_prefix(&source.stmt, body, prefix);
                        let found = self.to_statement_match(
                            source.stmt,
                            body,
                            text,
                            prefix,
                            explains,
                            true,
                        );
                        if found.is_some() {
                            return (found, Outcome::Explained);
                        }
                    }
                }
            }
            if let Some((found, _)) = header {
                return (Some(found), Outcome::Header);
            }
        }
        let found = best.and_then(|src_ref| {
            self.to_statement_match(src_ref, body, body, None, best_explains, false)
        });
        let outcome = if found.is_some() {
            Outcome::Direct
        } else {
            Outcome::Unmatched
        };
        (found, outcome)
    }

    /// The statement that wrote the header of a log message along with its body, if one did
    /// and it is better than `best`, the statement that matched the body by itself, see
    /// [`header_reading()`].  It is better when it has more literal text in the body, or
    /// `best` is not a logging call, since one that wrote the header is logging.  For the same
    /// text, `best` is kept, since a match of the body is what is expected.  The quality of the
    /// statement's literal text in the body is returned too.
    fn header_match(
        &self,
        log_ref: &LogRef,
        best: Option<&StatementRef>,
    ) -> Option<(StatementMatch, Quality)> {
        let (text, header_len) = log_ref.header_and_body()?;
        let lineno = log_ref.details.as_ref().and_then(|details| details.lineno);
        let level = log_ref.level();
        // The quality that a reading has to beat: a logging call's, or nothing for the other
        // statements, which one that wrote the header is better than.
        let beat = best
            .filter(|best| best.category == MessageCategory::Log)
            .map_or(Quality::ZERO, |best| best.quality);
        let (src_ref, quality) = self
            .roots
            .values()
            .flat_map(|coll| coll.header_readings(log_ref, text, header_len, beat))
            .min_by(|(lhs, lhs_quality), (rhs, rhs_quality)| {
                rhs_quality
                    .cmp(lhs_quality)
                    .then_with(|| compare_candidates(lhs, rhs, lineno, level))
            })?;
        let better =
            best.is_none_or(|best| best.category != MessageCategory::Log || quality > best.quality);
        if !better {
            return None;
        }
        let body = log_ref.body();
        let found = StatementMatch {
            id: self.statement_id(src_ref)?,
            explains_message: explains_after_header(src_ref.stmt, quality, body),
            from_reading: false,
            text: offsets_in(body, body)?,
            prefix: None,
            header: true,
        };
        Some((found, quality))
    }

    /// Find the statement that produced the most of a log message when none matches enough of
    /// all of it, like a message with a prefix that is not from the source, such as the device
    /// name that the Linux kernel's `dev_info()` adds, or one that wraps a message made
    /// somewhere else.  See [`message_source::best_log_source`].  Only the statements found by
    /// the prefilters are used, which keeps this fast, since the statement for any part of the
    /// message has its key literal in that part.  Only the start of a long message is read, so
    /// only that is prefiltered.  When the reading is a prefix and a statement, the statement is
    /// returned too, so the prefix can be learned.
    fn explain_log_body<'s>(
        &'s self,
        log_ref: &LogRef,
        fallback: bool,
        best: Option<&StatementRef>,
    ) -> Option<(message_source::LogSource<'s>, Option<Learnable<'s>>)> {
        let head = message_source::log_head(log_ref.body().trim());
        // Without `fallback`, the reading has to be from a logging call, and the statements in
        // the other categories that can make the values in it are errors and formatted
        // messages, so the rest are never used.
        let candidates: Vec<(&SourceTree, Vec<(StatementID, StatementRef)>)> = self
            .roots
            .values()
            .map(|coll| {
                let mut found = coll.prefiltered_candidates(coll.find_prefilter(), log_ref, head);
                if !fallback {
                    found.retain(|(_, stmt)| stmt.category != MessageCategory::Other);
                }
                (coll, found)
            })
            .collect();
        match_stats::record_explain_candidates(
            candidates.iter().map(|(_, found)| found.len()).sum(),
        );
        // A reading is only used if it explains more literal text than `best`, which it can
        // only do with another statement: `best` by itself, even after a prefix, explains the
        // same text.  So, when no other statement's key literal is in the message, which is
        // most of the time, the message does not have to be read.  A chain of `best` with
        // itself, like `"retry: retry"`, is missed, but that is not worth reading every
        // message for.
        let others = candidates
            .iter()
            .flat_map(|(_, found)| found)
            .any(|(_, stmt)| best.is_none_or(|best| !std::ptr::eq(stmt.stmt, best.stmt)));
        if !others {
            match_stats::record_explain_skipped();
            return None;
        }
        let statements = candidates
            .iter()
            .flat_map(|(_, found)| found.iter().map(|(_, stmt)| *stmt));
        let source = message_source::best_log_source(statements, log_ref.body(), fallback)?;
        let learnable = source.start.and_then(|_| {
            candidates.iter().find_map(|(tree, found)| {
                found
                    .iter()
                    .find(|(_, stmt)| std::ptr::eq(stmt.stmt, source.stmt.stmt))
                    .map(|(id, _)| Learnable { tree, id: *id })
            })
        });
        Some((source, learnable))
    }

    #[doc(hidden)]
    pub fn rebuild_prefilters(&mut self) {
        self.roots
            .values_mut()
            .for_each(SourceTree::rebuild_prefilter);
    }

    /// Iterate over the logging calls found under each root.
    pub fn log_calls(&self) -> impl Iterator<Item = (&PathBuf, &BTreeMap<String, LogCall>)> {
        self.roots
            .iter()
            .map(|(root, coll)| (root, &coll.log_calls))
    }

    /// The languages of the log statements found under all of the roots, each once.
    pub fn languages(&self) -> BTreeSet<SourceLanguage> {
        self.roots
            .values()
            .flat_map(|coll| coll.languages.iter().copied())
            .collect()
    }

    /// Iterate over all of the log statements that were found.
    pub fn statements(&self) -> impl Iterator<Item = StatementRef<'_>> {
        self.roots
            .values()
            .flat_map(|coll| coll.files_with_statements.values())
            .flat_map(|sif| sif.statements())
    }

    /// Find the statements that could have produced a message, like one copied from a log, a
    /// screenshot, or a GUI, and the sources of the values in it.  See
    /// [`find_message_sources`].
    pub fn find_message_sources(
        &self,
        message: &str,
        extract_variables: bool,
    ) -> Vec<MessageSource<'_>> {
        let statements = self
            .roots
            .values()
            .flat_map(|coll| coll.files_with_statements.values())
            .flat_map(|sif| sif.matchable_statements());
        let mut sources = find_message_sources(statements, message);
        if !extract_variables {
            fn clear(sources: &mut [MessageSource]) {
                for source in sources {
                    source.variables.clear();
                    clear(&mut source.causes);
                }
            }
            clear(&mut sources);
        }
        sources
    }
}

/// The text in front of a message that no statement produced, without the separator after it,
/// like the `: ` in `"usb 1-5: new device"`, or `None` if there is nothing else.
fn trim_prefix(prefix: &str) -> Option<&str> {
    Some(prefix.trim_end().trim_end_matches(':').trim_end()).filter(|prefix| !prefix.is_empty())
}

/// Named by their LSP language identifiers ("rust", "java", "cpp", ...) in the JSON output,
/// on the command line, and by [SourceLanguage::as_str].
#[derive(
    Debug, Eq, PartialEq, Ord, PartialOrd, Copy, Clone, Serialize, Deserialize, clap::ValueEnum,
)]
#[serde(rename_all = "lowercase")]
pub enum SourceLanguage {
    Rust,
    Java,
    C,
    #[value(alias = "c++")]
    Cpp,
    Python,
    Kotlin,
}

impl From<SourceLanguage> for Language {
    fn from(value: SourceLanguage) -> Self {
        match value {
            SourceLanguage::Rust => tree_sitter_rust_orchard::LANGUAGE.into(),
            SourceLanguage::Java => tree_sitter_java::LANGUAGE.into(),
            SourceLanguage::C => tree_sitter_c::LANGUAGE.into(),
            SourceLanguage::Cpp => tree_sitter_cpp::LANGUAGE.into(),
            SourceLanguage::Python => tree_sitter_python::LANGUAGE.into(),
            SourceLanguage::Kotlin => tree_sitter_kotlin_ng::LANGUAGE.into(),
        }
    }
}

const IDENTS_RS: &[&str] = &["debug", "info", "warn"];
const IDENTS_JAVA: &[&str] = &["logger", "log", "fine", "debug", "info", "warn", "trace"];
const IDENTS_CPP: &[&str] = &["debug", "info", "warn", "trace"];

const IDENTS_PYTHON: &[&str] = &["debug", "info", "warn", "trace"];

const IDENTS_KOTLIN: &[&str] = IDENTS_JAVA;

/// The `{{` and `}}` alternatives are escaped braces, which are found so that they are not
/// mistaken for the start or end of a placeholder.
static RUST_PLACEHOLDER_REGEX: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r#"\{\{|\}\}|\{(?:([a-zA-Z_][a-zA-Z0-9_.]*)|([0-9]+))?\s*(?::[^}]*)?}"#).unwrap()
});

/// Other braces in an SLF4J message are literal, so a placeholder cannot contain a `{`.
/// The names of Java loggers and of their methods that log at a level.  `config` is anchored
/// since it is part of so many other names, like `loadConfig`.  A capitalized `Log` has to be
/// the last word of a longer name, like `auditLog`, since `Log` by itself is a class.
const JAVA_LOGGER_OBJECT: &str = "log(ger)?|LOG(GER)?|[a-z0-9_]Log(ger)?$";
/// The names that only match `JAVA_LOGGER_OBJECT` because of a word that has "log" in it, like
/// `errorDialog`, `catalog`, or `loginService`, and not `loginLogger`, which has another "log"
/// after that word.  The part after the word matches any text without a "log" in it, which can
/// end with the start of one, like the `l` in `dialogPanel`.
const JAVA_NOT_LOGGER_OBJECT: &str = "(([dD]ia|[cC]ata|[aA]na|[bB]ack|[pP]ro|(^|_)b|B)log|(DIA|CATA|ANA|BACK|PRO|(^|_)B)LOG|log(in|ic|on|out|o([^a-z]|$))|LOG(IN|IC|ON|OUT|O([^A-Z]|$)))([^lL]|[lL]([lL]|[oO][lL])*([^lLoO]|[oO][^lLgG]))*([lL]([lL]|[oO][lL])*[oO]?)?$";
const JAVA_LEVEL_METHODS: &str = "fine|^config$|debug|info|warn|trace|error|severe|fatal";

/// The methods that are not given to the patterns for builders in the Java query, since a
/// level name would make a call on something that is not a logger, like `parser.error("...")`,
/// look like logging.  The calls on a logger are found by the other patterns.
const JAVA_NOT_BUILDER_METHODS: &str =
    "^(log|fine|finer|finest|config|debug|info|warn|warning|trace|error|severe|fatal)$";

/// The comments that can come before an argument, like the `// language=sql` in front of SQL,
/// for the patterns with an anchor.
const JAVA_COMMENTS: &str = "[(line_comment) (block_comment)]*";

/// The object that a method is called on, or the field that holds it, like the `logger` in
/// `this.logger.info("...")` or `Message.logger.trace("...")`.
const JAVA_OBJECT_NAME: &str =
    "[(identifier) @object-name (field_access field: (identifier) @object-name)]";

/// The nodes with the text of a message that is logged or thrown.  A conditional is only looked
/// for there, since the strings that are chosen for other calls are rarely messages.
const JAVA_LOGGED: &str = "(string_literal) (binary_expression) (ternary_expression)";

static JAVA_QUERY: LazyLock<String> = LazyLock::new(|| {
    format!(
        r#"
                    (method_invocation
                        object: {JAVA_OBJECT_NAME}
                        name: (identifier) @method-name
                        arguments: [
                            (argument_list (template_expression
                                template_argument: (string_literal) @arguments))
                            (argument_list . [{JAVA_LOGGED}] @arguments)
                            ; java.util.logging's log(Level, String, ...) or a SLF4J Marker
                            (argument_list . [(field_access) (identifier)] .
                                [{JAVA_LOGGED}] @arguments)
                        ]
                        (#match? @object-name "{JAVA_LOGGER_OBJECT}")
                        (#not-match? @object-name "{JAVA_NOT_LOGGER_OBJECT}")
                        (#match? @method-name "^log$|{JAVA_LEVEL_METHODS}")
                    )
                    ; A message that is built by another call, like String.format("...", x)
                    (method_invocation
                        object: {JAVA_OBJECT_NAME}
                        name: (identifier) @method-name
                        arguments: [
                            (argument_list . (method_invocation) @message-call)
                            (argument_list . [(field_access) (identifier)] .
                                (method_invocation) @message-call)
                        ]
                        (#match? @object-name "{JAVA_LOGGER_OBJECT}")
                        (#not-match? @object-name "{JAVA_NOT_LOGGER_OBJECT}")
                        (#match? @method-name "^log$|{JAVA_LEVEL_METHODS}")
                    )
                    ; A Supplier for the message, like log.fine(() -> "...") or
                    ; log.log(Level.WARNING, e, () -> "...")
                    (method_invocation
                        object: {JAVA_OBJECT_NAME}
                        name: (identifier) @method-name
                        arguments: [
                            (argument_list . (lambda_expression
                                body: [{JAVA_LOGGED}] @arguments))
                            (argument_list . (_) . (lambda_expression
                                body: [{JAVA_LOGGED}] @arguments))
                            (argument_list . (_) . (_) . (lambda_expression
                                body: [{JAVA_LOGGED}] @arguments))
                            (argument_list . (lambda_expression
                                body: (method_invocation) @message-call))
                            (argument_list . (_) . (lambda_expression
                                body: (method_invocation) @message-call))
                            (argument_list . (_) . (_) . (lambda_expression
                                body: (method_invocation) @message-call))
                        ]
                        (#match? @object-name "{JAVA_LOGGER_OBJECT}")
                        (#not-match? @object-name "{JAVA_NOT_LOGGER_OBJECT}")
                        (#match? @method-name "^log$|{JAVA_LEVEL_METHODS}")
                    )
                    ; A message that is a constant, like log.info(Messages.LOG_STARTING, name)
                    (method_invocation
                        object: {JAVA_OBJECT_NAME}
                        name: (identifier) @method-name
                        arguments: (argument_list . [(identifier) (field_access)] @message-ref)
                        (#match? @object-name "{JAVA_LOGGER_OBJECT}")
                        (#not-match? @object-name "{JAVA_NOT_LOGGER_OBJECT}")
                        (#match? @method-name "{JAVA_LEVEL_METHODS}")
                    )
                    ; java.util.logging's log(Level, String, ...) with a constant message
                    (method_invocation
                        object: {JAVA_OBJECT_NAME}
                        name: (identifier) @method-name
                        arguments: (argument_list . (_) . [(identifier) (field_access)] @message-ref)
                        (#match? @object-name "{JAVA_LOGGER_OBJECT}")
                        (#not-match? @object-name "{JAVA_NOT_LOGGER_OBJECT}")
                        (#eq? @method-name "log")
                    )
                    ; A printf-style format that is a constant, like System.out.printf(FORMAT, x),
                    ; or after a Locale, like System.out.printf(Locale.ROOT, FORMAT, x)
                    (method_invocation
                        name: (identifier) @method-name
                        arguments: (argument_list . [(identifier) (field_access)] @printf-ref)
                        (#match? @method-name "^(printf|format)$")
                    )
                    (method_invocation
                        name: (identifier) @method-name
                        arguments: (argument_list . (_) . [(identifier) (field_access)] @printf-ref)
                        (#match? @method-name "^(printf|format)$")
                    )
                    ; The format of a method in the file that is a wrapper for a printf-style call,
                    ; like logInfo("Loaded %s", name) or logInfo(FORMAT, name), which is checked
                    ; by `is_printf_wrapper_format()`
                    (expression_statement
                        (method_invocation
                            name: (identifier) @method-name
                            arguments: (argument_list
                                [(string_literal) (binary_expression) (identifier) (field_access)] @wrapper-format)
                        )
                    )
                    (lambda_expression
                        body: (method_invocation
                            name: (identifier) @method-name
                            arguments: (argument_list
                                [(string_literal) (binary_expression) (identifier) (field_access)] @wrapper-format)
                        )
                    )
                    ; An exception, like throw new IllegalStateException("...") or
                    ; throw new IOException(String.format("...", x))
                    (throw_statement
                        (object_creation_expression
                            type: (_) @exception-name
                            arguments: [
                                (argument_list . [{JAVA_LOGGED}] @arguments)
                                (argument_list . (method_invocation) @message-call)
                            ]
                        )
                    )
                    ; Text passed to a method of a builder, like the `.append(" is not valid")`
                    ; in `new StringBuilder().append(name).append(" is not valid")`, or the
                    ; first link of a chain, like `sql.append(" OR (").append(clause)`
                    (method_invocation
                        object: [(method_invocation) (object_creation_expression)]
                        name: (identifier) @method-name
                        arguments: (argument_list . {JAVA_COMMENTS} . [(string_literal) (binary_expression)] @arguments)
                        (#not-match? @method-name "{JAVA_NOT_BUILDER_METHODS}")
                    )
                    (method_invocation
                        object: (method_invocation
                            name: (identifier) @method-name
                            arguments: (argument_list . {JAVA_COMMENTS} . [(string_literal) (binary_expression)] @arguments)
                        )
                        (#not-match? @method-name "{JAVA_NOT_BUILDER_METHODS}")
                    )
                    ; Text passed to a constructor, like `new StringBuilder("SELECT ...")`.  The
                    ; name of an exception that is thrown is changed by `exception_call_name()`.
                    (object_creation_expression
                        type: (_) @type-name
                        arguments: (argument_list . {JAVA_COMMENTS} . [(string_literal) (binary_expression)] @arguments)
                    )
                    ; Text passed to a method by itself, like `sql.append(" ORDER BY 1");`
                    (expression_statement
                        (method_invocation
                            name: (identifier) @method-name
                            arguments: (argument_list . {JAVA_COMMENTS} . [(string_literal) (binary_expression)] @arguments)
                        )
                        (#not-match? @method-name "{JAVA_NOT_BUILDER_METHODS}")
                    )
                "#
    )
});

/// The object that a method is called on, or the field that holds it, like the `logger` in
/// `this.logger.info("...")` or `Main.logger.info("...")`, or the function that returns it, like
/// `thisLogger().info("...")` or `LoggerFactory.getLogger("main").info("...")`.
const KOTLIN_OBJECT_NAME: &str = "[
    (identifier) @object-name
    (navigation_expression (identifier) @object-name .)
    (call_expression . (identifier) @object-name)
    (call_expression . (navigation_expression (identifier) @object-name .))
]";

/// A logger from a method of its class, like the IntelliJ Platform's
/// `Logger.getInstance(Main::class.java)`.  The class is matched by its whole name, since the
/// name of the method does not say that it returns a logger.
const KOTLIN_LOGGER_FACTORY: &str = "(call_expression . (navigation_expression [
    (identifier) @object-name
    (navigation_expression (identifier) @object-name .)
] . (identifier) .))";

static KOTLIN_QUERY: LazyLock<String> = LazyLock::new(|| {
    let calls_on = |object: &str, is_logger: &str| {
        format!(
            r#"
                    (call_expression
                        (navigation_expression
                            {object}
                            (identifier) @method-name)
                        (value_arguments .
                            (value_argument . [(string_literal) (binary_expression) (if_expression)] @arguments))
                        {is_logger}
                        (#match? @method-name "debug|info|warn|trace|error")
                    )
                    ; kotlin-logging's lazy messages, like logger.info {{ "..." }}
                    (call_expression
                        (navigation_expression
                            {object}
                            (identifier) @method-name)
                        (annotated_lambda
                            (lambda_literal [(string_literal) (binary_expression) (if_expression)] @arguments .))
                        {is_logger}
                        (#match? @method-name "debug|info|warn|trace|error")
                    )
                    ; ... with a throwable, like logger.error(e) {{ "..." }}
                    (call_expression
                        (call_expression
                            (navigation_expression
                                {object}
                                (identifier) @method-name))
                        (annotated_lambda
                            (lambda_literal [(string_literal) (binary_expression) (if_expression)] @arguments .))
                        {is_logger}
                        (#match? @method-name "debug|info|warn|trace|error")
                    )
                "#
        )
    };
    let named_logger = format!(
        r#"(#match? @object-name "{JAVA_LOGGER_OBJECT}")
                        (#not-match? @object-name "{JAVA_NOT_LOGGER_OBJECT}")"#
    );
    calls_on(KOTLIN_OBJECT_NAME, &named_logger)
        + &calls_on(
            KOTLIN_LOGGER_FACTORY,
            r#"(#match? @object-name "^Logger$")"#,
        )
});

/// The groups are the expression in a string template, like `\{name}`, and the index of the
/// argument for a `MessageFormat` placeholder, like `{1}` or `{0,number,#.##}`.  The index is
/// not a `\d` since that matches digits that `parse()` does not accept.
static JAVA_PLACEHOLDER_REGEX: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r#"\\\{([^}]*)}|\{\s*([0-9]{1,4})\s*(?:,[^{}]*)?}|\{[^{}]*}"#).unwrap()
});

/// A printf-style conversion, like `%-5d`, `%'.2f`, `%1$s`, or glibc's `%m`, followed by the
/// conversion characters that are accepted.  There are no capture groups since the other
/// placeholders in a language's regex are identified by their group.
const PRINTF_CONVERSION: &str = r#"%(?:\d+\$)?[-+ #0']*(?:\d+|\*)?(?:\.(?:\d+|\*))?[hlLzjt]*"#;
/// The Linux kernel's printk() extends `%p` with the alphanumeric characters that follow it,
/// like `%pR` for a resource or `%pOFn` for a device tree node, which print something other
/// than the address.  Plain printf() would print the address followed by those characters,
/// but that is rare in a format string, so they are treated as part of the conversion.
const C_CONVERSIONS: &str = "(?:[diuoxXfFeEgGaAcsnm%]|p[0-9A-Za-z]*)";

/// The extension characters after the `p` of a C pointer conversion, like `R` for `%pR`, or
/// `None` if the conversion is not a pointer.  `spec` is the conversion without the `%`.  The
/// flags, width, precision, and length modifiers that come before the conversion character do
/// not contain a `p`, so the first one starts the conversion.
pub(crate) fn pointer_extension(spec: &str) -> Option<&str> {
    spec.split_once('p').map(|(_, ext)| ext)
}

/// C only has printf-style placeholders.
static C_PLACEHOLDER_REGEX: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(&format!("{PRINTF_CONVERSION}{C_CONVERSIONS}")).unwrap());

static CPP_PLACEHOLDER_REGEX: LazyLock<Regex> =
    LazyLock::new(|| cpp_placeholder_regex(PRINTF_CONVERSION));

/// The placeholders of a C++ string with a `{}`.  A `%` followed by a space is a percent sign
/// there, like in `"CPU at {}% idle"`, and not a conversion with a space flag.  The other
/// conversions are still accepted, since the macros and expressions in a printf-style message
/// are replaced with a `{}`.
static CPP_BRACE_PLACEHOLDER_REGEX: LazyLock<Regex> =
    LazyLock::new(|| cpp_placeholder_regex(&PRINTF_CONVERSION.replace("[-+ #0']", "[-+#0']")));

fn cpp_placeholder_regex(printf_conversion: &str) -> Regex {
    Regex::new(&format!(
        r#"{printf_conversion}{C_CONVERSIONS}|\{{\{{|\}}\}}|\{{(?:([a-zA-Z_][a-zA-Z0-9_.]*)|(\d+))?\s*(?::[^}}]*)?}}"#
    ))
    .unwrap()
}

/// SLF4J-style placeholders.  String templates are converted to these placeholders, too.
static KOTLIN_PLACEHOLDER_REGEX: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r#"\{[^{}]*}"#).unwrap());

static PYTHON_PLACEHOLDER_REGEX: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r#"%[-+ #0]*(?:\d+|\*)?(?:\.(?:\d+|\*))?[hlLzjt]*[diuoxXfFeEgGaAcrspn%]"#).unwrap()
});

/// Calls that take string-literals that are not messages, like `strcpy` or `getenv`.
const C_NOT_LOGGING_CALLS: &str = "(^|::)(strcpy|strncpy|strcat|strncat|strcmp|strncmp|strcasecmp|strncasecmp|strstr|strchr|strrchr|strdup|strtok|setenv|getenv|fopen|open|access|stat)$";

/// Names with a word about errors or messages, like `make_error`, `user_message::error`,
/// `Err`, or `zErrMsg`, where a word starts after a non-letter or is a capitalized part of
/// a camel-case name.
const C_MESSAGE_NAME: &str = "((^|[^A-Za-z])(?i:err|error|fail|failure|warn|warning|msg|message|exception)|[a-z0-9](Err|Error|Fail|Failure|Warn|Warning|Msg|Message|Exception))s?([^a-z]|$)";

/// The query for C and C++ calls with a message, where `literals` are the kinds of nodes that
/// are messages.  C++ also has the messages of the exceptions that are thrown, like
/// `throw std::runtime_error("...")`, and the messages passed to a method of a builder that
/// is part of a larger expression, like the `.append("...")` in
/// `report(attr_line_t().append_quoted(x).append(" is not valid"))`, or that start a chain,
/// like the `" OR ("` in `sql.append(" OR (").append(clause);`, and the text passed to a
/// constructor, like `std::string sql("SELECT ...");`.
fn c_family_query(literals: &str, cpp: bool) -> String {
    let cpp_only = if cpp {
        format!(
            r#"
            (call_expression
                function: (field_expression argument: (call_expression)) @fname
                arguments: (argument_list [{literals}] @arguments)
            )
            ; the first link of a chain, like `sql.append(" OR (").append(x)` or
            ; `attr_line_t("invalid value ").append(x)`
            (field_expression
                argument: (call_expression
                    function: (_) @fname
                    arguments: (argument_list [{literals}] @arguments)
                )
            )
            ; a constructor, like `std::string sql("SELECT ...");`
            (declaration
                type: (_) @fname
                declarator: (init_declarator
                    value: (argument_list [{literals}] @arguments)
                )
            )
            (throw_statement
                (call_expression
                    function: (_) @fname
                    arguments: (argument_list . [{literals}] @arguments)
                )
            )
            (throw_statement
                (call_expression
                    function: (_) @fname
                    arguments: (argument_list . (call_expression) @message-call)
                )
            )
            "#
        )
    } else {
        String::new()
    };
    format!(
        r#"
            (
                (expression_statement
                    (call_expression
                        function: (_) @fname
                        arguments: (argument_list [{literals}] @arguments)
                    )
                )
                (#not-match? @fname "{C_NOT_LOGGING_CALLS}")
            )
            ; A message that is built by another call, like fmt::format("...", x) or _("...")
            (
                (expression_statement
                    (call_expression
                        function: (_) @fname
                        arguments: (argument_list (call_expression) @message-call)
                    )
                )
                (#not-match? @fname "{C_NOT_LOGGING_CALLS}")
            )
            ; A message for a call whose result is used, like `return ec.make_error("...")`,
            ; `msg = user_message::error("...")`, or `return Err(fmt::format("...", x))`.  The
            ; results of all sorts of calls are used, like `auto msg = fmt::format("...")` or
            ; `auto it = m.find("key")`, so only calls named for errors and messages are kept.
            (
                (call_expression
                    function: (_) @fname
                    arguments: (argument_list [{literals}] @arguments)
                )
                (#match? @fname "{C_MESSAGE_NAME}")
            )
            (
                (call_expression
                    function: (_) @fname
                    arguments: (argument_list (call_expression) @message-call)
                )
                (#match? @fname "{C_MESSAGE_NAME}")
            )
            ; A message assigned to an error, like `tab->zErrMsg = sqlite3_mprintf("...")`
            (
                (assignment_expression
                    left: (_) @_lhs
                    right: (call_expression
                        function: (_) @fname
                        arguments: (argument_list [{literals}] @arguments)
                    )
                )
                (#match? @_lhs "{C_MESSAGE_NAME}")
                (#not-match? @fname "{C_NOT_LOGGING_CALLS}")
            )
            {cpp_only}
        "#
    )
}

/// Like C++, but without raw strings, and `+` on a string-literal is never a concatenation.
static C_QUERY: LazyLock<String> = LazyLock::new(|| {
    c_family_query(
        "(string_literal) (concatenated_string) (conditional_expression)",
        false,
    )
});
static CPP_QUERY: LazyLock<String> = LazyLock::new(|| {
    c_family_query(
        "(string_literal) (raw_string_literal) (concatenated_string) (binary_expression) \
         (user_defined_literal) (conditional_expression)",
        true,
    )
});

/// The nodes with the text of a message in Python, which can be in its own parentheses, like
/// `logger.info(("a " "b"))`, or be a choice, like `logger.info("a" if x else "b")`.
const PYTHON_MESSAGE: &str = "(string) (concatenated_string) (binary_operator) \
     (parenthesized_expression) (conditional_expression)";

/// The Python queries for a call that takes the level before the message, for functions whose
/// name matches `func` and nodes for the level that match `level`.
fn python_level_first_query(func: &str, level: &str) -> String {
    format!(
        r#"
                ; `logger.log(logging.WARNING, "...")`
                (
                    (expression_statement
                      (call
                        function: (_) @func
                        arguments: (argument_list . (comment)* .
                          {level} . (comment)* .
                          [{PYTHON_MESSAGE}] @args
                        )
                      )
                    )
                    (#match? @func "(^|\\.){func}$")
                )
                ; `logging.log(logging.INFO, "{{}} done".format(name))`
                (
                    (expression_statement
                      (call
                        function: (_) @func
                        arguments: (argument_list . (comment)* .
                          {level} . (comment)* .
                          (call
                            function: (attribute
                              object: [(string) (concatenated_string)]
                              attribute: (identifier) @_format)) @args
                        )
                      )
                    )
                    (#eq? @_format "format")
                    (#match? @func "(^|\\.){func}$")
                )
"#
    )
}

/// A comment can come before the message, like `logger.error(  # type: ignore`.
static PYTHON_QUERY: LazyLock<String> = LazyLock::new(|| {
    // A class's own `_log()` can take the message first, so a string in front of another one is
    // the message, like in `self._log("Running %s", "setup")`, and not the level.
    let level_first = python_level_first_query("log", "(_)")
        + &python_level_first_query("_log", "[(attribute) (identifier) (integer)]");
    format!(
        r#"
                (
                    (expression_statement
                      (call
                        function: (_) @func
                        arguments: (argument_list . (comment)* .
                          [{PYTHON_MESSAGE}] @args
                        )
                      )
                    )
                )
                ; `logger.info("{{}} done".format(name))`
                (
                    (expression_statement
                      (call
                        function: (_) @func
                        arguments: (argument_list . (comment)* .
                          (call
                            function: (attribute
                              object: [(string) (concatenated_string)]
                              attribute: (identifier) @_format)) @args
                        )
                      )
                    )
                    (#eq? @_format "format")
                )
                {level_first}
                ; an exception, like `raise ValueError(f"...")`
                (raise_statement
                  (call
                    function: (_) @func
                    arguments: (argument_list . (comment)* .
                      [{PYTHON_MESSAGE}] @args
                    )
                  )
                )
                ; `raise ValueError("{{}} failed".format(name))`
                (
                  (raise_statement
                    (call
                      function: (_) @func
                      arguments: (argument_list . (comment)* .
                        (call
                          function: (attribute
                            object: [(string) (concatenated_string)]
                            attribute: (identifier) @_format)) @args
                      )
                    )
                  )
                  (#eq? @_format "format")
                )
                "#
    )
});

static PATH_TO_NAME_REGEX: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r#"[/\\]([^/\\]+)$"#).unwrap());

impl SourceLanguage {
    /// C and C++ share most of their grammar and logging conventions.
    pub fn is_c_family(&self) -> bool {
        matches!(self, SourceLanguage::C | SourceLanguage::Cpp)
    }

    /// The LSP language identifier.
    pub fn as_str(&self) -> &'static str {
        match self {
            SourceLanguage::Rust => "rust",
            SourceLanguage::Java => "java",
            SourceLanguage::C => "c",
            SourceLanguage::Cpp => "cpp",
            SourceLanguage::Python => "python",
            SourceLanguage::Kotlin => "kotlin",
        }
    }

    /// Every language that can be parsed.
    pub fn all() -> &'static [SourceLanguage] {
        <Self as clap::ValueEnum>::value_variants()
    }

    /// The extensions, without the dot, of this language's source files.  They are matched
    /// case-sensitively.  A `.h` header is listed under C++, though its contents may make it C
    /// (see [SourceLanguage::from_contents]).  Tools that watch source files, like editor
    /// plugins, can use these to tell which changes matter.
    pub fn extensions(&self) -> &'static [&'static str] {
        match self {
            SourceLanguage::Rust => &["rs"],
            SourceLanguage::Java => &["java"],
            SourceLanguage::C => &["c"],
            SourceLanguage::Cpp => &["h", "hh", "hpp", "hxx", "tpp", "cc", "cpp", "cxx"],
            SourceLanguage::Python => &["py"],
            SourceLanguage::Kotlin => &["kt", "kts"],
        }
    }

    fn from_extension(extension: &OsStr) -> Option<Self> {
        let extension = extension.to_str()?;
        Self::all()
            .iter()
            .copied()
            .find(|lang| lang.extensions().contains(&extension))
    }

    /// The language of a source file, using its contents for a `.h` header, which could be C
    /// or C++.  A C header parsed as C++ breaks on identifiers that are C++ keywords, like
    /// `new` or `class`.
    pub(crate) fn from_contents(path: &Path, language: Self, contents: &str) -> Self {
        static CPP_REGEX: LazyLock<Regex> = LazyLock::new(|| {
            Regex::new(
                r"(?m)\bclass\s+\w+\s*[:{;]|\bnamespace\b|\btemplate\s*<|^\s*(public|private|protected)\s*:|::|\b(virtual|nullptr|constexpr|operator|typename)\b|^\s*#\s*include\s*<\w+>",
            )
            .unwrap()
        });
        let is_header = path.extension().is_some_and(|ext| ext == "h");
        if language == Self::Cpp && is_header && !CPP_REGEX.is_match(contents) {
            Self::C
        } else {
            language
        }
    }

    fn from_path(path: &Path) -> Option<Self> {
        match path.extension() {
            Some(extension) => Self::from_extension(extension),
            // Some languages might have well-known file names without an extension
            None => None,
        }
    }

    /// The query for the log statements in this language, which is compiled the first time it
    /// is needed and then shared, since compiling it takes longer than running it on most
    /// files.
    fn compiled_query(&self) -> &'static Query {
        static QUERIES: [OnceLock<Query>; 6] = [const { OnceLock::new() }; 6];
        let index = match self {
            SourceLanguage::Rust => 0,
            SourceLanguage::Java => 1,
            SourceLanguage::C => 2,
            SourceLanguage::Cpp => 3,
            SourceLanguage::Python => 4,
            SourceLanguage::Kotlin => 5,
        };
        QUERIES[index].get_or_init(|| {
            Query::new(&(*self).into(), self.get_query()).expect("the query is valid")
        })
    }

    fn get_query(&self) -> &str {
        match self {
            SourceLanguage::Rust => {
                // XXX: assumes it's a debug macro
                r#"
                    (macro_invocation macro: (_) @macro-name
                        (token_tree .
                            (string_literal) @log
                        )
                        ; standard macros that build strings or read files at compile time, but
                        ; not `format!`, whose messages end up in errors and output
                        (#not-match? @macro-name "(^|::)(vec|env|option_env|include|include_str|include_bytes|concat|stringify|compile_error)$")
                    )
                    ; a format string built with `concat!`, like `info!(concat!("a ", "{}"), x)`
                    (macro_invocation macro: (_) @macro-name
                        (token_tree .
                            (identifier) @_concat . "!" . (token_tree) @log
                        )
                        (#eq? @_concat "concat")
                        (#not-match? @macro-name "(^|::)(vec|env|option_env|include|include_str|include_bytes|concat|stringify|compile_error)$")
                    )
                    ; macros that take the level before the format string, like
                    ; `log!(Level::Warn, "...")` or `tracing::event!(Level::INFO, "...")`
                    (macro_invocation macro: (_) @macro-name
                        (token_tree .
                            (identifier) @_level . (string_literal) @log
                        )
                        (#match? @macro-name "(^|::)(log|event)$")
                        (#not-eq? @_level "target")
                    )
                    (macro_invocation macro: (_) @macro-name
                        (token_tree .
                            (identifier) . (identifier) . (string_literal) @log
                        )
                        (#match? @macro-name "(^|::)(log|event)$")
                    )
                    (macro_invocation macro: (_) @macro-name
                        (token_tree .
                            (identifier) . (identifier) . (identifier) . (string_literal) @log
                        )
                        (#match? @macro-name "(^|::)(log|event)$")
                    )
                    ; a message written by a `Display` or `Debug` impl, like `write!(f, "...")`
                    (macro_invocation macro: (_) @macro-name
                        (token_tree . (identifier) . (string_literal) @log)
                        (#match? @macro-name "^(write|writeln)$")
                    )
                    ; error and panic messages passed to a method, like `.context("...")`
                    (call_expression
                        function: (field_expression field: (field_identifier) @macro-name)
                        arguments: (arguments . (string_literal) @log)
                        (#match? @macro-name "^(context|with_context|wrap_err|wrap_err_with|expect|expect_err|ok_or)$")
                    )
                    ; thiserror's `#[error("...")]`
                    (attribute (identifier) @macro-name
                        arguments: (token_tree . (string_literal) @log)
                        (#eq? @macro-name "error")
                    )
                "#
            }
            SourceLanguage::Java => JAVA_QUERY.as_str(),
            SourceLanguage::C => C_QUERY.as_str(),
            SourceLanguage::Cpp => CPP_QUERY.as_str(),
            SourceLanguage::Python => PYTHON_QUERY.as_str(),
            SourceLanguage::Kotlin => KOTLIN_QUERY.as_str(),
        }
    }

    fn get_identifiers(&self) -> &[&str] {
        match self {
            SourceLanguage::Rust => IDENTS_RS,
            SourceLanguage::Java => IDENTS_JAVA,
            SourceLanguage::C | SourceLanguage::Cpp => IDENTS_CPP,
            SourceLanguage::Python => IDENTS_PYTHON,
            SourceLanguage::Kotlin => IDENTS_KOTLIN,
        }
    }

    fn get_placeholder_regex(&self) -> &'static Regex {
        match self {
            SourceLanguage::Rust => RUST_PLACEHOLDER_REGEX.deref(),
            SourceLanguage::Java => JAVA_PLACEHOLDER_REGEX.deref(),
            SourceLanguage::C => C_PLACEHOLDER_REGEX.deref(),
            SourceLanguage::Cpp => CPP_PLACEHOLDER_REGEX.deref(),
            SourceLanguage::Python => PYTHON_PLACEHOLDER_REGEX.deref(),
            SourceLanguage::Kotlin => KOTLIN_PLACEHOLDER_REGEX.deref(),
        }
    }

    /// The regex for the placeholders in `text`, a whole format string, which can depend on what
    /// else is in it, see [`CPP_BRACE_PLACEHOLDER_REGEX`].
    fn placeholder_regex_for(&self, text: &str) -> &'static Regex {
        let regex = self.get_placeholder_regex();
        let has_brace = || {
            regex
                .find_iter(text)
                .any(|found| found.as_str().starts_with('{') && found.as_str() != "{{")
        };
        if *self == SourceLanguage::Cpp && text.contains("% ") && has_brace() {
            CPP_BRACE_PLACEHOLDER_REGEX.deref()
        } else {
            regex
        }
    }

    fn captures_to_format_arg(&self, caps: &Captures) -> FormatArgument {
        for (index, cap) in caps.iter().skip(1).enumerate() {
            if let Some(cap) = cap {
                return match (self, index) {
                    (SourceLanguage::Rust | SourceLanguage::Java | SourceLanguage::Cpp, 0) => {
                        FormatArgument::Named(cap.as_str().to_string())
                    }
                    (SourceLanguage::Rust | SourceLanguage::Java | SourceLanguage::Cpp, 1) => {
                        FormatArgument::Positional(cap.as_str().parse().unwrap())
                    }
                    _ => unreachable!(),
                };
            }
        }
        FormatArgument::Placeholder
    }
}

#[derive(PartialEq, Clone, Debug, Serialize)]
pub struct VariablePair {
    pub expr: String,
    pub value: String,
    /// The line could also be split so that this variable has a different value.
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub ambiguous: bool,
}

#[derive(Serialize)]
pub struct LogMapping<'a, 's> {
    #[serde(rename(serialize = "logRef"))]
    pub log_ref: LogRef<'a>,
    #[serde(rename(serialize = "srcRef"))]
    pub src_ref: Option<StatementRef<'s>>,
    /// The text at the start of the message that no statement produced, like the device name
    /// that the Linux kernel's `dev_info()` adds, when the statement only produced the rest.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub prefix: Option<&'a str>,
    pub variables: Vec<VariablePair>,
}

impl LogMapping<'_, '_> {
    /// Check if the literal text of the statement covers enough of the text that it produced,
    /// which is the message without the `prefix`, that the statement most likely produced it.
    /// A statement that is almost all placeholders, like `"%s: %s"`, matches a lot of
    /// messages, so the things that are known about it, like its level, are not good evidence
    /// for this message.  See [`MIN_EXPLAINED_PERCENT`].
    pub fn explains_message(&self) -> bool {
        self.src_ref
            .as_ref()
            .is_some_and(|src_ref| explains_after_prefix(src_ref, self.log_ref.body(), self.prefix))
    }
}

/// [`LogMapping::explains_message()`] for a statement that produced `body` after `prefix`.
fn explains_after_prefix(src_ref: &StatementRef, body: &str, prefix: Option<&str>) -> bool {
    let text = prefix
        .and_then(|prefix| body.trim_start().strip_prefix(prefix))
        .unwrap_or(body);
    explains_enough(Some(src_ref), text)
}

#[derive(Copy, Clone, Debug, PartialEq, Serialize)]
pub struct LogRef<'a> {
    #[serde(skip_serializing)]
    pub line: &'a str,
    #[serde(skip_serializing_if = "is_only_body")]
    pub details: Option<LogDetails<'a>>,
}

fn is_only_body(details: &Option<LogDetails>) -> bool {
    if let Some(details) = details {
        details.thread.is_none() && details.file.is_none() && details.lineno.is_none()
    } else {
        true
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Serialize, Default)]
pub struct LogDetails<'a> {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub thread: Option<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub file: Option<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub lineno: Option<usize>,
    #[serde(skip_serializing)]
    pub level: Option<LogLevel>,
    #[serde(skip_serializing)]
    pub body: Option<&'a str>,
    /// The text in front of the body that the log format read, like the timestamp and level,
    /// which is part of the line right before the body.  A statement can have written it too,
    /// like a `System.out.printf("%s:INFO:Loaded %s%n", Instant.now(), name)` that prints its
    /// own header, see [`LogRef::header_and_body()`].
    #[serde(skip_serializing)]
    pub header: Option<&'a str>,
}

impl<'a> LogDetails<'a> {
    fn is_empty(&self) -> bool {
        self.thread.is_none()
            && self.file.is_none()
            && self.lineno.is_none()
            && self.level.is_none()
            && self.body.is_none()
    }
}

#[derive(Default)]
pub struct LogRefBuilder<'a> {
    details: LogDetails<'a>,
}

impl<'a> LogRefBuilder<'a> {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn build_from_captures(self, captures: Captures<'a>, content: &'a str) -> LogRef<'a> {
        self.with_file(captures.name("file").map(|m| m.as_str()))
            .with_lineno(
                captures
                    .name("line")
                    .map(|m| m.as_str().parse::<usize>().unwrap_or_default()),
            )
            .with_thread(captures.name("thread").map(|m| m.as_str()))
            .with_level(captures.name("level").map(|m| m.as_str()))
            .with_body(captures.name("body").map(|m| m.as_str()))
            .with_header(captures.name("body").map(|m| &content[..m.start()]))
            .build(content)
    }

    pub fn with_thread(mut self, thread: Option<&'a str>) -> Self {
        self.details.thread = thread;
        self
    }
    pub fn with_file(mut self, file: Option<&'a str>) -> Self {
        self.details.file = file;
        self
    }
    /// The lines are counted from one, so a zero, like from a caller that has a number for every
    /// message, or a log with a line that is not a number, is the same as none.
    pub fn with_lineno(mut self, lineno: Option<usize>) -> Self {
        self.details.lineno = lineno.filter(|lineno| *lineno > 0);
        self
    }
    pub fn with_level(mut self, level: Option<&'a str>) -> Self {
        self.details.level = level.and_then(LogLevel::from_log_text);
        self
    }
    /// Like [`LogRefBuilder::with_level`], for a level that is already known instead of the
    /// text from the log message.  An `Unknown` level is the same as none.
    pub fn with_log_level(mut self, level: Option<LogLevel>) -> Self {
        self.details.level = level.filter(|level| *level != LogLevel::Unknown);
        self
    }

    /// The text in front of the body in the line, see [`LogDetails::header`].  It has to be a
    /// slice of the line that [`Self::build()`] gets, right before the body, or it is not used.
    pub fn with_header(mut self, header: Option<&'a str>) -> Self {
        self.details.header = header.filter(|header| !header.is_empty());
        self
    }

    pub fn with_body(mut self, body: Option<&'a str>) -> Self {
        // A stack trace after the message is not from the statement, like the exception that
        // was passed to `log.error("Failed to connect", e)`, so it is left out.
        self.details.body = body.map(|body| match trace_start(body) {
            Some(start) => body[..start].trim_end(),
            None => body,
        });
        self
    }

    pub fn build(self, line: &'a str) -> LogRef<'a> {
        let details = if self.details.is_empty() {
            None
        } else {
            Some(self.details)
        };
        LogRef { line, details }
    }
}

/// Where a Java or Python stack trace starts in the body of a log message, if it has one.  A
/// Java trace is one or more lines with an exception, like `java.io.IOException: closed` or
/// `Caused by: ...`, followed by a frame, like `\tat com.example.Foo.run(Foo.java:12)`.  A
/// Python trace starts with `Traceback (most recent call last):` followed by a frame, like
/// `  File "foo.py", line 12, in run`.  Only the start is found, since the frames are left to
/// the caller, like lnav, which finds them in the whole message.
fn trace_start(body: &str) -> Option<usize> {
    // A trace has more than one line, and most messages have only one.
    if !body.contains('\n') {
        return None;
    }
    let mut offset = 0;
    // Where the run of exception lines in front of the current line starts.
    let mut exceptions_start = None;
    let mut traceback_start = None;
    for line in body.split_inclusive('\n') {
        let start = offset;
        offset += line.len();
        let line = line.trim_end();
        if traceback_start.is_some() && line.trim_start().starts_with("File \"") {
            return traceback_start;
        }
        traceback_start = (line == "Traceback (most recent call last):").then_some(start);
        if exceptions_start.is_some() && is_java_frame(line) {
            return exceptions_start;
        }
        exceptions_start = if is_java_exception(line) {
            exceptions_start.or(Some(start))
        } else {
            None
        };
    }
    None
}

/// Check if a line of a Java stack trace is a frame, like `\tat com.example.Foo.run(...)`.
fn is_java_frame(line: &str) -> bool {
    let trimmed = line.trim_start();
    trimmed.len() < line.len() && trimmed.starts_with("at ")
}

/// Check if a line of a Java stack trace names an exception, like `java.io.IOException: closed`,
/// `MyError`, or `Caused by: ...`.
fn is_java_exception(line: &str) -> bool {
    let trimmed = line.trim_start();
    if trimmed.starts_with("Caused by:") || trimmed.starts_with("Suppressed:") {
        return true;
    }
    let class = line.split(':').next().unwrap_or(line);
    !class.is_empty()
        && !class.contains(char::is_whitespace)
        && (class.ends_with("Exception") || class.ends_with("Error"))
}

/// The extensions of source files in languages that are not supported, to tell the name of a
/// file from the name of a logger.  The ones that are also likely names of modules, like `fs` or
/// `ml`, are left out.
const OTHER_SOURCE_EXTENSIONS: &[&str] = &[
    "cjs", "clj", "cs", "dart", "erl", "ex", "exs", "go", "groovy", "hs", "js", "jsx", "lua",
    "mjs", "php", "pl", "rb", "scala", "sh", "swift", "ts", "tsx", "vue", "zig",
];

impl<'a> LogRef<'a> {
    /// True if the message has the name of the source file it is from.  The name of a logger is
    /// not one, since it can stand for a whole package.
    fn has_file(&self) -> bool {
        self.details.is_some_and(|details| details.file.is_some()) && self.logger_name().is_none()
    }

    /// The name of the logger, if a log format gives that as the file, since a logger is often
    /// named after its module or class, like `app.db`.  The logger does not know the line, so a
    /// name with a line number is from the source file, and so is one with the extension of a
    /// source file, even if the language is not supported.
    fn logger_name(self) -> Option<&'a str> {
        let details = self.details?;
        let name = details.file.filter(|name| !name.is_empty())?;
        let path = Path::new(name);
        let other_source = path
            .extension()
            .and_then(OsStr::to_str)
            .is_some_and(|ext| OTHER_SOURCE_EXTENSIONS.contains(&ext));
        (details.lineno.is_none()
            && !name.contains(['/', '\\'])
            && !other_source
            && SourceLanguage::from_path(path).is_none())
        .then_some(name)
    }

    /// The file name and line number of the log statement, if the message has both.
    fn file_and_line(self) -> Option<(&'a str, usize)> {
        match self.details {
            Some(LogDetails {
                file: Some(file),
                lineno: Some(lineno),
                ..
            }) => Some((file, lineno)),
            _ => None,
        }
    }

    pub fn body(self) -> &'a str {
        if let Some(LogDetails { body: Some(s), .. }) = self.details {
            s
        } else {
            self.line
        }
    }

    /// The header and the body together, as they are in the line, and the length of the
    /// header, if the message has a header, see [`LogDetails::header`].  `None` if the header
    /// is not the text of the line right before the body.
    pub fn header_and_body(self) -> Option<(&'a str, usize)> {
        let LogDetails {
            header: Some(header),
            body: Some(body),
            ..
        } = self.details?
        else {
            return None;
        };
        let (header_start, header_end) = offsets_in(self.line, header)?;
        let (body_start, body_end) = offsets_in(self.line, body)?;
        (header_end == body_start).then(|| {
            (
                &self.line[header_start as usize..body_end as usize],
                header.len(),
            )
        })
    }

    pub fn level(&self) -> Option<LogLevel> {
        self.details.and_then(|details| details.level)
    }
}

pub fn link_to_source<'a>(log_ref: &LogRef, sif: &'a StatementsInFile) -> Option<StatementRef<'a>> {
    let candidates = sif
        .statements()
        .sorted_by(|lhs, rhs| compare_candidates(lhs, rhs, None, log_ref.level()));
    first_match(
        candidates,
        log_ref.body(),
        None,
        log_ref.has_file(),
        |src_ref| src_ref.stmt,
    )
}

pub fn lookup_source<'a>(
    log_ref: &LogRef,
    log_format: &LogFormat,
    sif: &'a StatementsInFile,
) -> Option<StatementRef<'a>> {
    if let Some(captures) = log_format.captures(log_ref.body()) {
        let file_name = captures.name("file").map_or("", |m| m.as_str());
        let line_no: usize = captures
            .name("line")
            .map_or(0, |m| m.as_str().parse::<usize>().unwrap_or_default());
        // println!("{:?} {:?}", file_name, line_no);

        sif.statements().find(|source_ref| {
            source_ref.source_path().contains(file_name) && source_ref.line_no == line_no
        })
    } else {
        None
    }
}

pub fn extract_variables(log_ref: &LogRef, src_ref: &Statement) -> Vec<VariablePair> {
    let line = match log_ref.details {
        Some(details) => details.body.unwrap_or(log_ref.line),
        None => log_ref.line,
    };
    extract_variables_from(line, src_ref)
}

/// Extract the values of the statement's placeholders from the text it produced.
fn extract_variables_from(line: &str, src_ref: &Statement) -> Vec<VariablePair> {
    extract_variables_with(line, src_ref, src_ref.pattern())
}

/// The variables in the text that `find_message_sources()` found the statement for, which
/// might only match the statement's relaxed pattern, like text whose whitespace was collapsed
/// or that does not have the whitespace the statement starts with.
pub(crate) fn find_variables(text: &str, src_ref: &Statement) -> Vec<VariablePair> {
    let pattern = if src_ref.pattern().is_match(text) {
        src_ref.pattern()
    } else {
        src_ref.relaxed_pattern()
    };
    extract_variables_with(text, src_ref, pattern)
}

/// [`extract_variables_from`] with the values found by `pattern`, which is the statement's
/// pattern or its relaxed pattern.
fn extract_variables_with(line: &str, src_ref: &Statement, pattern: &Regex) -> Vec<VariablePair> {
    let mut variables = Vec::new();
    if let Some(captures) = pattern.captures(line) {
        let exprs = src_ref.arg_exprs();
        let greedy = captures
            .iter()
            .skip(1)
            .map(|cap| cap.unwrap().range())
            .collect();
        let (ranges, ambiguous) = find_values(line, src_ref, greedy);
        for ((expr, range), ambiguous) in std::iter::zip(exprs, ranges).zip(ambiguous) {
            variables.push(VariablePair {
                expr: expr.to_string(),
                value: line[range].to_string(),
                ambiguous,
            });
        }
    }

    variables
}

/// Find the values of the placeholders in a line, starting from the greedy captures of the
/// statement's matcher, and whether each value is ambiguous.  The greedy captures give
/// everything to the first placeholder when the placeholders are next to each other, so the line
/// might be re-split using the kinds of values expected for each placeholder.
fn find_values(
    line: &str,
    src_ref: &Statement,
    greedy: Vec<Range<usize>>,
) -> (Vec<Range<usize>>, Vec<bool>) {
    let not_ambiguous = vec![false; greedy.len()];
    let kinds = src_ref.value_kinds();
    if let ([range], [kind]) = (&greedy[..], kinds) {
        // With one placeholder, there is only one way to split the line, but the value might
        // be padded.
        let value = kind
            .value_range(&line[range.clone()])
            .map_or(range.clone(), |value| {
                range.start + value.start..range.start + value.end
            });
        return (vec![value], not_ambiguous);
    }
    if greedy.len() < 2 || kinds.len() != greedy.len() {
        return (greedy, not_ambiguous);
    }
    // The lazy captures find the split with the shortest values for the earlier placeholders.
    // If that is the same as the greedy split, there is only one way to split the line.  The
    // lazy captures are skipped when a cheaper check shows there is no other split.
    let may_be_ambiguous = src_ref
        .separators()
        .is_none_or(|separators| value_kind::may_be_ambiguous(line, &greedy, separators));
    let lazy: Option<Vec<Range<usize>>> = src_ref
        .lazy_matcher()
        .filter(|_| may_be_ambiguous)
        .and_then(|matcher| matcher.captures(line))
        .map(|caps| {
            caps.iter()
                .skip(1)
                .map(|cap| cap.unwrap().range())
                .collect()
        });
    let unique = lazy.as_ref().is_none_or(|lazy| *lazy == greedy);
    if unique && value_kind::is_plausible(line, &greedy, kinds) {
        return (greedy, not_ambiguous);
    }
    let differs = |lhs: &[Range<usize>], rhs: &[Range<usize>]| -> Vec<bool> {
        std::iter::zip(lhs, rhs).map(|(l, r)| l != r).collect()
    };
    let split = |order| {
        src_ref.segment_matchers().and_then(|segments| {
            let choices = src_ref.choice_matchers().unwrap_or_default();
            value_kind::split_values(line, segments, kinds, choices, order)
        })
    };
    match split(SplitOrder::LongestFirst) {
        Some(longest) if unique => (longest, not_ambiguous),
        Some(longest) => {
            // The values that are the same whether the split prefers longer or shorter values
            // are not ambiguous.
            let ambiguous = split(SplitOrder::ShortestFirst)
                .map_or(not_ambiguous, |shortest| differs(&longest, &shortest));
            (longest, ambiguous)
        }
        // No split has values that look like their kinds, so use the greedy captures.
        None => {
            let ambiguous = lazy.map_or(not_ambiguous, |lazy| differs(&greedy, &lazy));
            (greedy, ambiguous)
        }
    }
}

pub fn extract_logging_guarded(sources: &[CodeSource], guard: &WorkGuard) -> Vec<StatementsInFile> {
    sources
        .par_iter()
        .flat_map(|code| {
            /// Where the "args" results go.  They belong to the message that precedes them, so
            /// they need to be dropped if that message was not usable.
            enum ArgsTarget {
                None,
                Statement,
                MessageRef,
            }

            let mut matched = vec![];
            let mut message_refs: Vec<MessageRef> = vec![];
            let mut arg_levels = BTreeSet::new();
            let mut args_target = ArgsTarget::None;
            let src_query = SourceQuery::new(code);
            let symbols = if code.info.language == SourceLanguage::Java {
                JavaSymbols::extract(&src_query)
            } else {
                Default::default()
            };
            let mut results = src_query.query(code.info.language.compiled_query(), None);
            let queried = results.len();
            // The query can read some of these too, like the start of
            // `event!(Level::INFO, count, "...")`, so its reading of them is dropped.
            let tracing_events = src_query.tracing_events();
            let tracing_messages: HashSet<usize> = tracing_events
                .iter()
                .filter(|result| result.kind == "string_literal")
                .map(|result| result.range.start_byte)
                .collect();
            results.extend(src_query.append_chains());
            results.extend(src_query.python_message_vars());
            results.extend(src_query.glyph_literals());
            results.extend(tracing_events);
            for (index, result) in results.into_iter().enumerate() {
                if index < queried
                    && result.kind == "string_literal"
                    && tracing_messages.contains(&result.range.start_byte)
                {
                    args_target = ArgsTarget::None;
                    continue;
                }
                // println!("node.kind()={:?} range={:?}", result.kind, result.range);
                match result.kind.as_str() {
                    "string_literal" | "string" | "concatenated_string" | "binary_expression" => {
                        args_target = ArgsTarget::None;
                        let from_arg = result.arg_level().is_some();
                        let mut result = result;
                        for part in &mut result.concat_parts {
                            if let ConcatPart::Expr {
                                text,
                                candidates,
                                constant_at: Some(at),
                                ..
                            } = part
                            {
                                *candidates = symbols.candidates(text, *at);
                            }
                        }
                        if let Some(src_ref) = Statement::new(code, result) {
                            if from_arg {
                                arg_levels.insert((src_ref.line_no, src_ref.column));
                            }
                            matched.push(src_ref);
                            args_target = ArgsTarget::Statement;
                        }
                    }
                    "message_ref" | "printf_ref" | "wrapper_ref" => {
                        let range = result.range;
                        let text = &code.buffer[range.start_byte..range.end_byte];
                        let level = result.level();
                        let line_no = range.start_point.row + 1;
                        let column = range.start_point.column;
                        if result.arg_level().is_some() {
                            arg_levels.insert((line_no, column));
                        }
                        message_refs.push(MessageRef {
                            line_no,
                            end_line_no: range.end_point.row + 1,
                            column,
                            name: result.name,
                            qualified_name: result.qualified_name,
                            block_id: result.block_id,
                            text: text.to_string(),
                            level,
                            call_name: result.call_name.clone(),
                            vars: vec![],
                            var_kinds: vec![],
                            candidates: symbols.candidates(text, range.start_byte),
                            printf: matches!(result.kind.as_str(), "printf_ref" | "wrapper_ref"),
                            printf_wrapper: result.kind == "wrapper_ref",
                        });
                        args_target = ArgsTarget::MessageRef;
                    }
                    // Arguments are only kept for the message that precedes them.
                    "args" | "this" => {
                        if matches!(args_target, ArgsTarget::None) {
                            continue;
                        }
                        let range = result.range;
                        let source = code.buffer.as_str();
                        let text = source[range.start_byte..range.end_byte].to_string();
                        // eprintln!("text={} matched.len()={}", text, matched.len());
                        // check the text doesn't match any of the logging related identifiers
                        if code
                            .info
                            .language
                            .get_identifiers()
                            .iter()
                            .all(|&s| s != text.to_lowercase())
                        {
                            let end_line_no = result.range.end_point.row + 1;
                            let var = source_ref::normalize_expr(&text);
                            if let ArgsTarget::MessageRef = args_target {
                                let prior = message_refs.last_mut().unwrap();
                                prior.end_line_no = end_line_no;
                                prior.vars.push(var);
                                prior.var_kinds.push(result.value_kind);
                            } else {
                                let prior = matched.last_mut().unwrap();
                                prior.end_line_no = end_line_no;
                                prior.vars.push(var);
                                prior.var_kinds.push(result.value_kind);
                                prior.var_choices.push(result.value_choices);
                            }
                        }
                    }
                    _ => {} // eprintln!("ignoring {}", result.kind),
                }
                // println!("*****");
            }
            // Taken out after their arguments were added, since those follow the message, but
            // before the choices of the arguments add to the quality, since a continuation like
            // `pr_cont(" %s", on ? "on" : "off")` still has no literal text of its own.
            let (mut bare_continuations, mut matched): (Vec<_>, Vec<_>) = matched
                .into_iter()
                .partition(Statement::is_bare_continuation);
            matched.iter_mut().for_each(Statement::resolve_choices);
            bare_continuations
                .iter_mut()
                .for_each(Statement::resolve_choices);
            // The concatenations with constants are rebuilt once the constants are known.
            let (concats, matched): (Vec<_>, Vec<_>) = matched
                .into_iter()
                .partition(|stmt| !stmt.concat.is_empty());
            let constant_concats: Vec<ConstantConcat> = concats
                .into_iter()
                .map(|mut stmt| {
                    let parts = std::mem::take(&mut stmt.concat);
                    ConstantConcat { stmt, parts }
                })
                .collect();
            let macros = src_query.macro_wrappers();
            guard.inc(1);
            if matched.is_empty()
                && message_refs.is_empty()
                && constant_concats.is_empty()
                && symbols.constants.is_empty()
                && macros.is_empty()
            {
                None
            } else {
                Some(StatementsInFile {
                    path: code.filename.clone(),
                    language: code.info.language,
                    id: code.info.id,
                    // Set when the file is added to its tree.
                    epoch: 0,
                    arg_levels,
                    log_statements: matched,
                    bare_continuations,
                    resolved_statements: vec![],
                    derived_statements: vec![],
                    resolved_keys: vec![],
                    derived_keys: vec![],
                    macros,
                    constants: symbols.constants,
                    message_refs,
                    constant_concats,
                })
            }
        })
        .collect()
}

pub fn extract_logging(sources: &[CodeSource], tracker: &ProgressTracker) -> Vec<StatementsInFile> {
    let guard = tracker.doing_work(sources.len() as u64, "files".to_string());
    extract_logging_guarded(sources, &guard)
}

#[cfg(test)]
mod tests {
    use super::*;
    use insta::{assert_snapshot, assert_yaml_snapshot};
    use std::ptr;

    fn from_log_format_and_line<'a>(buffer: &'a str, log_format: LogFormat) -> LogRef<'a> {
        let captures = log_format.captures(buffer).unwrap();
        LogRefBuilder::new().build_from_captures(captures, buffer)
    }

    #[test]
    fn test_source_language_extensions() {
        let ext = |e: &str| SourceLanguage::from_extension(OsStr::new(e));
        assert_eq!(ext("rs"), Some(SourceLanguage::Rust));
        assert_eq!(ext("kts"), Some(SourceLanguage::Kotlin));
        assert_eq!(ext("h"), Some(SourceLanguage::Cpp));
        assert_eq!(ext("c"), Some(SourceLanguage::C));
        assert_eq!(ext("RS"), None);
        assert_eq!(ext("txt"), None);
        // Every language has extensions, and no extension is two languages'.
        let mut seen = std::collections::HashSet::new();
        for lang in SourceLanguage::all() {
            assert!(!lang.extensions().is_empty(), "{:?}", lang);
            for e in lang.extensions() {
                assert!(seen.insert(*e), "{} is listed twice", e);
                assert_eq!(ext(e), Some(*lang));
            }
        }
    }

    #[test]
    fn test_source_language_names_are_lsp_ids() {
        use clap::ValueEnum;
        let expected = ["rust", "java", "c", "cpp", "python", "kotlin"];
        let langs = SourceLanguage::value_variants();
        assert_eq!(langs.len(), expected.len());
        for (lang, name) in langs.iter().zip(expected) {
            assert_eq!(lang.as_str(), name);
            assert_eq!(serde_json::to_string(lang).unwrap(), format!("\"{name}\""));
            assert_eq!(SourceLanguage::from_str(name, false), Ok(*lang));
        }
        assert_eq!(
            SourceLanguage::from_str("c++", false),
            Ok(SourceLanguage::Cpp)
        );
    }

    #[test]
    fn test_log_ref_builder() {
        let buffer = String::from(
            "2025-04-10 22:12:52 INFO  JvmPauseMonitor:146 - JvmPauseMonitor-n0: Started",
        );
        let regex = r"^(?<timestamp>\d{4}-\d{2}-\d{2} \d{2}:\d{2}:\d{2}) (?<level>\w+)\s+ (?<file>[\w$.]+):(?<line>\d+) - (?<body>.*)$";
        let log_format: LogFormat = regex.try_into().unwrap();
        let captures = log_format.captures(&buffer).unwrap();
        let result = LogRefBuilder::new().build_from_captures(captures, &buffer);
        let details = Some(LogDetails {
            thread: None,
            file: Some("JvmPauseMonitor"),
            lineno: Some(146),
            level: Some(LogLevel::Info),
            body: Some("JvmPauseMonitor-n0: Started"),
            header: Some("2025-04-10 22:12:52 INFO  JvmPauseMonitor:146 - "),
        });
        assert_eq!(
            result,
            LogRef {
                line: "2025-04-10 22:12:52 INFO  JvmPauseMonitor:146 - JvmPauseMonitor-n0: Started",
                details
            }
        );
    }

    const TEST_SOURCE: &str = r#"
#[macro_use]
extern crate log;

fn main() {
    env_logger::init();
    debug!("you're only as funky as your last cut");
    for i in 0..3 {
        foo(i);
    }
}

fn foo(i: u32) {
    nope(i);
}

fn nope(i: u32, j: i32) {
    log::debug!("this won't match i={}; j={}", i, j);
}

fn namedarg0(salutation: &str, name: &str) {
    debug!("{salutation}, {name}!"); // lower quality than the next one
}

fn namedarg(name: &str) {
    let msg = format!("Goodbye, {name}!");
    debug!("Hello, {name}!");
}

fn namedarg2(salutation: &str, name: &str) {
    debug!("{salutation}, {name}!"); // lower quality than the previous one
}
    "#;

    #[test]
    fn test_extract_logging() {
        let code = CodeSource::from_string(Path::new("in-mem.rs"), TEST_SOURCE);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        assert_yaml_snapshot!(sif.statements().collect::<Vec<_>>());
    }

    #[test]
    fn test_link_to_source() {
        let lf = r#"^\[\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z \w+ \w+\]\s+(?<body>.*)"#
            .try_into()
            .unwrap();
        let log_ref = from_log_format_and_line(
            "[2024-05-09T19:58:53Z DEBUG main] you're only as funky as your last cut",
            lf,
        );
        let code = CodeSource::from_string(Path::new("in-mem.rs"), TEST_SOURCE);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = &sif.log_statements;
        assert_eq!(src_refs.len(), 6);
        let result = link_to_source(&log_ref, &sif);
        assert!(ptr::eq(result.unwrap().stmt, &src_refs[0]));
    }

    #[test]
    fn test_link_to_quality_source() {
        let lf = r#"^\[\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z \w+ \w+\]\s+(?<body>.*)"#
            .try_into()
            .unwrap();
        let log_ref =
            from_log_format_and_line("[2024-05-09T19:58:53Z DEBUG main] Hello, Leander!", lf);
        let code = CodeSource::from_string(Path::new("in-mem.rs"), TEST_SOURCE);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let result = link_to_source(&log_ref, &sif);
        assert_yaml_snapshot!(result);
    }

    const MULTILINE_SOURCE: &str = r#"
#[macro_use]
extern crate log;

fn main() {
    env_logger::init();
    let adjective = "funky";
    debug!("you're only as {}\n as your last cut", adjective);
}
"#;
    #[test]
    fn test_link_multiline() {
        let lf = r#"^\[\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z \w+ \w+\]\s+(?<body>.*)"#
            .try_into()
            .unwrap();
        let log_ref = from_log_format_and_line(
            "[2024-05-09T19:58:53Z DEBUG main] you're only as funky\n as your last cut",
            lf,
        );
        let code = CodeSource::from_string(Path::new("in-mem.rs"), MULTILINE_SOURCE);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = &sif.log_statements;
        assert_eq!(src_refs.len(), 1);
        let result = link_to_source(&log_ref, &sif);
        assert!(ptr::eq(result.unwrap().stmt, &src_refs[0]));
        let vars = extract_variables(&log_ref, &src_refs[0]);
        assert_eq!(
            vars,
            [VariablePair {
                expr: "adjective".to_string(),
                value: "funky".to_string(),
                ambiguous: false,
            }]
        );
    }

    #[test]
    fn test_link_to_source_no_matches() {
        let log_ref = LogRefBuilder::new().build("nope!");
        let code = CodeSource::from_string(Path::new("in-mem.rs"), TEST_SOURCE);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = &sif.log_statements;
        assert_eq!(src_refs.len(), 6);
        let result = link_to_source(&log_ref, &sif);
        assert!(result.is_none());
    }

    #[test]
    fn test_extract_variables() {
        let log_ref = LogRefBuilder::new().build("this won't match i=1; j=2");
        let code = CodeSource::from_string(Path::new("in-mem.rs"), TEST_SOURCE);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = &sif.log_statements;
        assert_eq!(src_refs.len(), 6);
        let vars = extract_variables(&log_ref, &src_refs[1]);
        assert_eq!(
            vars,
            vec![
                VariablePair {
                    expr: "i".to_string(),
                    value: "1".to_string(),
                    ambiguous: false,
                },
                VariablePair {
                    expr: "j".to_string(),
                    value: "2".to_string(),
                    ambiguous: false,
                }
            ]
        );
    }

    #[test]
    fn test_extract_named() {
        let log_ref = LogRefBuilder::new().build("Hello, Tim!");
        let code = CodeSource::from_string(Path::new("in-mem.rs"), TEST_SOURCE);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = &sif.log_statements;
        assert_eq!(src_refs.len(), 6);
        let vars = extract_variables(&log_ref, &src_refs[4]);
        assert_eq!(
            vars,
            vec![VariablePair {
                expr: "name".to_string(),
                value: "Tim".to_string(),
                ambiguous: false,
            },]
        );
    }

    const TEST_PUNC_SRC: &str = r#"""
  private void run() {
    LOG.info("{}: Started", this);
    try {
      for (; Thread.currentThread().equals(threadRef.get()); ) {
        detectPause();
      }
    } finally {
      LOG.info("{}: Stopped", this);
    }
  }
"""#;
    #[test]
    fn test_extract_var_punctuation() {
        let lf =
            r"^(?<timestamp>\d{4}-\d{2}-\d{2} \d{2}:\d{2}:\d{2}) (?<level>\w+)\s+ (?<file>[\w$.]+):(?<line>\d+) - (?<body>.*)$".try_into().unwrap();
        let log_ref = from_log_format_and_line(
            "2025-04-10 22:12:52 INFO  JvmPauseMonitor:146 - JvmPauseMonitor-n0: Started",
            lf,
        );
        let code = CodeSource::from_string(&PathBuf::from("in-mem.java"), TEST_PUNC_SRC);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = &sif.log_statements;
        assert_eq!(src_refs.len(), 2);
        let vars = extract_variables(&log_ref, &src_refs[0]);
        assert_eq!(
            vars,
            vec![VariablePair {
                expr: "this".to_string(),
                value: "JvmPauseMonitor-n0".to_string(),
                ambiguous: false,
            },]
        );
    }

    const TEST_JUL_SRC: &str = r#"""
  void load(ClassLoader cl, Exception e) {
    LOGGER.log(Level.FINE, "Loading driver configuration via classloader {0}", cl);
    LOGGER.log(Level.WARNING, "Unexpected interrupt while executing onClean", e);
    LOGGER.isLoggable(Level.FINE);
    LOG.info("not a {}", "statement");
  }
"""#;

    #[test]
    fn test_extract_java_util_logging() {
        let code = CodeSource::from_string(&PathBuf::from("in-mem.java"), TEST_JUL_SRC);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = &sif.log_statements;
        assert_eq!(src_refs.len(), 3);
        assert_eq!(src_refs[2].text, r#""not a {}""#);
        let line = "Loading driver configuration via classloader jdk.internal.loader";
        let log_ref = LogRefBuilder::new().with_body(Some(line)).build(line);
        assert!(ptr::eq(
            link_to_source(&log_ref, &sif).unwrap().stmt,
            &src_refs[0]
        ));
        let vars = extract_variables(&log_ref, &src_refs[0]);
        assert_eq!(
            vars,
            vec![VariablePair {
                expr: "cl".to_string(),
                value: "jdk.internal.loader".to_string(),
                ambiguous: false,
            },]
        );
        assert_eq!(src_refs[1].line_no, 4);
    }

    #[test]
    fn test_java_numbered_placeholders() {
        let code = CodeSource::from_string(
            Path::new("in-mem.java"),
            r#"
class Main {
  void run(String x, String y) {
    log.info(MessageFormat.format("bee {1} ay {0} end", x, y));
    LOGGER.log(Level.INFO, "jul {1,number,#.##} then {0} and {1}", x, y);
    log.info(MessageFormat.format("joined {1} " + z + " and {0}", x, y));
    log.info("slf4j {} then {}", x, y);
    log.info("arabic {١}", x);
  }
}
"#,
        );
        let stmts = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap()
            .log_statements;
        let found: Vec<Vec<(String, String)>> = std::iter::zip(
            &stmts,
            [
                "bee 1 ay 2 end",
                "jul 1 then 2 and 3",
                "joined 1 2 and 3",
                "slf4j 1 then 2",
                "arabic 1",
            ],
        )
        .map(|(stmt, line)| {
            extract_variables(&LogRefBuilder::new().build(line), stmt)
                .into_iter()
                .map(|var| (var.expr, var.value))
                .collect()
        })
        .collect();
        let vars = |pairs: &[(&str, &str)]| -> Vec<(String, String)> {
            pairs
                .iter()
                .map(|(expr, value)| (expr.to_string(), value.to_string()))
                .collect()
        };
        assert_eq!(
            found,
            vec![
                vars(&[("y", "1"), ("x", "2")]),
                vars(&[("y", "1"), ("x", "2"), ("y", "3")]),
                vars(&[("y", "1"), ("z", "2"), ("x", "3")]),
                vars(&[("x", "1"), ("y", "2")]),
                // Only ASCII digits are an index.
                vars(&[("x", "1")]),
            ]
        );
    }

    #[test]
    fn test_java_message_format_quotes() {
        let code = CodeSource::from_string(
            Path::new("in-mem.java"),
            r#"
class Main {
  void run(String x, String y) {
    log.info(MessageFormat.format("Can''t open {0} file", x));
    log.info(MessageFormat.format("set '{0}' to {0}", x));
    log.info(MessageFormat.format("Didn\''t load " + y + " for '{' {0}", x));
    log.info(MessageFormat.format("no quotes {0}", x));
    log.info("Can''t format {}", x);
    log.info(String.format("Can''t print %s", x));
  }
}
"#,
        );
        let stmts = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap()
            .log_statements;
        let patterns: Vec<&str> = stmts.iter().map(|s| s.pattern().as_str()).collect();
        assert_eq!(
            patterns,
            vec![
                "(?s)^Can't open (.*) file$",
                r"(?s)^set \{0\} to (.*)$",
                r"(?s)^Didn't load (.*) for \{ (.*)$",
                "(?s)^no quotes (.*)$",
                // Only MessageFormat uses these quotes.
                "(?s)^Can''t format (.*)$",
                "(?s)^Can''t print (.*)$",
            ]
        );
        let line = "Didn't load b for { a";
        let vars: Vec<(String, String)> =
            extract_variables(&LogRefBuilder::new().build(line), &stmts[2])
                .into_iter()
                .map(|var| (var.expr, var.value))
                .collect();
        assert_eq!(
            vars,
            vec![
                ("y".to_string(), "b".to_string()),
                ("x".to_string(), "a".to_string())
            ]
        );
    }

    #[test]
    fn test_java_logger_in_a_field() {
        let code = CodeSource::from_string(
            Path::new("in-mem.java"),
            r#"
class Main {
  void run(String name, int count) {
    Message.logger.trace("Received: {}, v={}", name, count);
    this.logger.info("Plain " + name);
    outer.inner.LOG.warn(String.format("Slow %s", name));
    this.log.log(Level.FINE, () -> "sending " + name);
    this.logger.info(Messages.STARTING, name);
    this.logger.log(Level.WARNING, STOPPING, name);
    this.names.info("not a logger {}", name);
    this.names.info(Messages.NOT_LOGGED, name);
    logger.names.info("not a logger either {}", name);
    this.dialog.error("not a logger {}", name);
    errorDialog.error("not a logger {}", name);
    this.catalog.warn("not a logger {}", name);
    LOGIN_SERVICE.error("not a logger {}", name);
    this.loginLogger.info("Login {}", name);
    klog.info("Kernel {}", name);
    auditLogger.info("Audit {}", name);
    this.requestLog.warn("Request {}", name);
    dialogLog.info("Dialog {}", name);
    userLogService.error("not a logger {}", name);
    Log.info("not a logger {}", name);
    this.dialogPanel.error("not a logger {}", name);
    dialogModel.error("not a logger {}", name);
    this.loginUtil.warn("not a logger {}", name);
    LOGIN_URL.error("not a logger {}", name);
    this.dialogHello.error("not a logger {}", name);
    this.dialogPanelLogger.info("Panel {}", name);
  }
}
"#,
        );
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let found: Vec<(&str, LogLevel, usize)> = sif
            .log_statements
            .iter()
            .filter(|s| s.category == MessageCategory::Log)
            .map(|s| (s.pattern().as_str(), s.level, s.line_no))
            .collect();
        assert_eq!(
            found,
            vec![
                ("(?s)^Received: (.*), v=(.*)$", LogLevel::Trace, 4),
                ("(?s)^Plain (.*)$", LogLevel::Info, 5),
                ("(?s)^Slow (.*)$", LogLevel::Warn, 6),
                ("(?s)^sending (.*)$", LogLevel::Debug, 7),
                ("(?s)^Login (.*)$", LogLevel::Info, 17),
                ("(?s)^Kernel (.*)$", LogLevel::Info, 18),
                ("(?s)^Audit (.*)$", LogLevel::Info, 19),
                ("(?s)^Request (.*)$", LogLevel::Warn, 20),
                ("(?s)^Dialog (.*)$", LogLevel::Info, 21),
                ("(?s)^Panel (.*)$", LogLevel::Info, 29),
            ]
        );
        // The messages that are constants are resolved after extraction.
        let refs: Vec<(&str, LogLevel, usize)> = sif
            .message_refs
            .iter()
            .map(|r| (r.text.as_str(), r.level, r.line_no))
            .collect();
        assert_eq!(
            refs,
            vec![
                ("Messages.STARTING", LogLevel::Info, 8),
                ("STOPPING", LogLevel::Warn, 9),
            ]
        );
    }

    const TEST_JAVA_CONCAT_SRC: &str = r#"""
  void run(String name, String host, int a, int b) {
    LOGGER.log(Level.FINE, "Can''t find our classloader for the Driver; "
        + "attempting to use the thread context classloader");
    log.info("User " + name + " logged in from {}", host);
    log.info(a + b + " total");
    log.info(a + b);
    log.debug("sum=" + (a + b) + "!");
  }
"""#;

    #[test]
    fn test_extract_java_wrapped_message() {
        let code = CodeSource::from_string(
            &PathBuf::from("in-mem.java"),
            r#"
class Main {
  void run(String name, int count, Exception e) {
    LOG.info(String.format("Session '%s' expired after %d ms.%n", name, count));
    LOGGER.log(Level.WARNING, String.format(Locale.ROOT, "Cannot parse %s, 100%%", name), e);
    LOGGER.fine(() -> "sending " + name);
    LOGGER.log(Level.SEVERE, e, () -> "Uncaught exception in thread " + name);
    LOGGER.log(Level.FINER, () -> String.format("Jar file cache hit %16X", count));
    LOGGER.log(Level.CONFIG, "JAR Cache is not defined for channel {0}", name);
    LOG.info(name.toString());
    LOG.info(String.format("a " + name + " %s", count));
  }
}
"#,
        );
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = &sif.log_statements;
        let found: Vec<(&str, LogLevel)> = src_refs
            .iter()
            .map(|s| (s.pattern().as_str(), s.level))
            .collect();
        assert_eq!(
            found,
            vec![
                (
                    "(?s)^Session '(.*)' expired after (.*) ms\\.\\s*$",
                    LogLevel::Info
                ),
                ("(?s)^Cannot parse (.*), 100%$", LogLevel::Warn),
                ("(?s)^sending (.*)$", LogLevel::Debug),
                ("(?s)^Uncaught exception in thread (.*)$", LogLevel::Error),
                ("(?s)^Jar file cache hit (.*)$", LogLevel::Trace),
                (
                    "(?s)^JAR Cache is not defined for channel (.*)$",
                    LogLevel::Info
                ),
            ]
        );
        assert_eq!(src_refs[0].vars, vec!["name", "count"]);
        assert_eq!(src_refs[1].vars, vec!["name"]);

        let line = "Session 'abc' expired after 10 ms.\n";
        let log_ref = LogRefBuilder::new().with_body(Some(line)).build(line);
        assert_eq!(
            extract_variables(&log_ref, &src_refs[0]),
            vec![
                VariablePair {
                    expr: "name".to_string(),
                    value: "abc".to_string(),
                    ambiguous: false,
                },
                VariablePair {
                    expr: "count".to_string(),
                    value: "10".to_string(),
                    ambiguous: false,
                },
            ]
        );
    }

    /// The message is in a local variable, or starts with one.
    #[test]
    fn test_java_local_messages() {
        let code = CodeSource::from_string(
            Path::new("in-mem.java"),
            r#"
class Main {
  void run(String label, String id, Task task, boolean ok) {
    final var msg = String.format("No feeds from %s (%2$s)", label, getId());
    log.debug(msg + ": " + task);
    if (ok) {
      String text = "user " + label;
      final String both = text + " left";
      run(() -> { log.info(both); });
    }
    String done = "done {}".formatted(id);
    log.warn(done + " after {}", task);
    String changed = "first " + id;
    changed = "second " + id;
    log.info(changed + ": " + task);
    log.info(changed);
    String unknown = task.toString();
    log.info(unknown);
    String error = "cannot start " + id;
    throw new IllegalStateException(error + ": " + task);
  }
  void other(String msg) {
    log.info(msg);
    log.info(msg, "a literal");
  }
}
"#,
        );
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let found: Vec<(&str, usize, LogLevel)> = sif
            .log_statements
            .iter()
            .map(|s| (s.pattern().as_str(), s.line_no, s.level))
            .collect();
        assert_eq!(
            found,
            vec![
                (
                    r"(?s)^No feeds from (.*) \((.*)\): (.*)$",
                    5,
                    LogLevel::Debug
                ),
                (r"(?s)^user (.*) left$", 9, LogLevel::Info),
                (r"(?s)^done \{\} after (.*)$", 12, LogLevel::Warn),
                // The variable could be either text.
                (r"(?s)^(.*): (.*)$", 15, LogLevel::Info),
                (r"(?s)^cannot start (.*): (.*)$", 20, LogLevel::Unknown),
                // The variable in front is read as a marker.
                (r"(?s)^a literal$", 24, LogLevel::Info),
            ]
        );
        let line = "No feeds from plex (n1): Task{x: 1}";
        let log_ref = LogRefBuilder::new().with_body(Some(line)).build(line);
        let values: Vec<(String, String)> = extract_variables(&log_ref, &sif.log_statements[0])
            .into_iter()
            .map(|pair| (pair.expr, pair.value))
            .collect();
        assert_eq!(
            values,
            pairs(&[("label", "plex"), ("getId()", "n1"), ("task", "Task{x: 1}")])
        );
    }

    #[test]
    fn test_extract_java_concatenation() {
        let code = CodeSource::from_string(&PathBuf::from("in-mem.java"), TEST_JAVA_CONCAT_SRC);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = &sif.log_statements;
        let patterns: Vec<&str> = src_refs.iter().map(|s| s.pattern().as_str()).collect();
        assert_eq!(
            patterns,
            vec![
                "(?s)^Can''t find our classloader for the Driver; attempting to use the thread context classloader$",
                "(?s)^User (.*) logged in from (.*)$",
                "(?s)^(.*) total$",
                "(?s)^sum=(.*)!$",
            ]
        );
        assert_eq!((src_refs[0].line_no, src_refs[0].end_line_no), (3, 4));

        let line = "User alice logged in from example.com";
        let log_ref = LogRefBuilder::new().with_body(Some(line)).build(line);
        assert_eq!(
            extract_variables(&log_ref, &src_refs[1]),
            vec![
                VariablePair {
                    expr: "name".to_string(),
                    value: "alice".to_string(),
                    ambiguous: false,
                },
                VariablePair {
                    expr: "host".to_string(),
                    value: "example.com".to_string(),
                    ambiguous: false,
                },
            ]
        );

        let line = "42 total";
        let log_ref = LogRefBuilder::new().with_body(Some(line)).build(line);
        assert_eq!(
            extract_variables(&log_ref, &src_refs[2]),
            vec![VariablePair {
                expr: "a + b".to_string(),
                value: "42".to_string(),
                ambiguous: false,
            }]
        );
        assert_eq!(
            src_refs[3].args,
            vec![FormatArgument::Named("(a + b)".to_string())]
        );
    }

    const MESSAGES_SRC: &str = r#"package com.example.cc;

class Messages {
    static final String LOG_INIT_GROUND_PROXY = "Starting ground proxy" +
            " with CloudProxy {}, JCC {}:{}";
    static final String LOG_KEY_FILE = "Key material file: {}";
}
"#;

    const OTHER_MESSAGES_SRC: &str = r#"package com.example.config;

public class Messages {
    public static final String LOG_KEY_FILE = "Config key file: {}";
    public static final String LOG_LOADED = "Loaded {} keys";
}
"#;

    const CALLER_SRC: &str = r#"package com.example.cc;

import static com.example.config.Messages.*;

class Caller {
    void start(String uri, String host, int port, String name) {
        log.info(Messages.LOG_INIT_GROUND_PROXY, uri, host,
                port);
        log.debug(Messages.LOG_KEY_FILE, name);
        log.debug(LOG_LOADED, port - 1);
        log.info(Messages.NOT_DEFINED, name);
    }
}
"#;

    fn write_message_tree(root: &Path) {
        for (path, src) in [
            ("com/example/cc/Messages.java", MESSAGES_SRC),
            ("com/example/config/Messages.java", OTHER_MESSAGES_SRC),
            ("com/example/cc/Caller.java", CALLER_SRC),
        ] {
            let path = root.join(path);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, src).unwrap();
        }
    }

    fn matcher_for(root: &Path) -> LogMatcher {
        let tracker = ProgressTracker::new();
        let mut matcher = LogMatcher::new();
        matcher.add_root(root).unwrap();
        assert!(matcher.discover_sources(&tracker).is_empty());
        matcher.extract_log_statements(&tracker);
        matcher
    }

    /// Match the message and return the line number and variables of the statement.
    fn match_message(matcher: &LogMatcher, msg: &str) -> Option<(usize, Vec<(String, String)>)> {
        let log_ref = LogRefBuilder::new().with_body(Some(msg)).build(msg);
        matcher
            .match_log_statement(&log_ref, &LogMatchOptions::default())
            .map(|mapping| {
                let src_ref = mapping.src_ref.unwrap();
                assert!(src_ref.source_path().ends_with("Caller.java"));
                (
                    src_ref.line_no,
                    mapping
                        .variables
                        .into_iter()
                        .map(|var| (var.expr, var.value))
                        .collect(),
                )
            })
    }

    const DUP_SRC: &str = r#"package com.example;

class Dup {
    void run(int count) {
        log.info("count is {}", count);
        log.info("total is {}", count);
    }
}
"#;

    #[test]
    fn test_line_cache() {
        let temp_dir = tempfile::tempdir().unwrap();
        let path = temp_dir.path().join("com/example/Dup.java");
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, DUP_SRC).unwrap();
        let mut matcher = matcher_for(temp_dir.path());

        let match_line = |matcher: &LogMatcher, msg: &str| {
            let log_ref = LogRefBuilder::new()
                .with_file(Some("Dup.java"))
                .with_lineno(Some(6))
                .with_body(Some(msg))
                .build(msg);
            matcher
                .match_log_statement(&log_ref, &LogMatchOptions::default())
                .and_then(|mapping| mapping.src_ref)
                .map(|src_ref| src_ref.line_no)
        };
        let cached_lines = |matcher: &LogMatcher| {
            let coll = matcher.roots.values().next().unwrap();
            let cache = coll.line_cache.read().unwrap();
            let file_id = coll.file_name_to_sources["Dup.java"][0];
            let mut lines: Vec<usize> = cache
                .get(&(file_id, 6))
                .into_iter()
                .flatten()
                .map(|(file_id, index)| {
                    coll.files_with_statements[file_id]
                        .statement(*index)
                        .unwrap()
                        .line_no
                })
                .collect();
            lines.sort();
            lines
        };

        assert_eq!(match_line(&matcher, "total is 3"), Some(6));
        assert_eq!(cached_lines(&matcher), vec![6]);
        // Found in the cache, so nothing is added.
        assert_eq!(match_line(&matcher, "total is 4"), Some(6));
        assert_eq!(cached_lines(&matcher), vec![6]);
        // The cached statement doesn't match, so fall back to the prefilter and remember it.
        assert_eq!(match_line(&matcher, "count is 3"), Some(5));
        assert_eq!(cached_lines(&matcher), vec![5, 6]);
        assert_eq!(match_line(&matcher, "nothing like it"), None);
        assert_eq!(cached_lines(&matcher), vec![5, 6]);

        // A change to the source clears the cache.
        fs::write(&path, DUP_SRC.replace("class Dup {", "class Dup {\n")).unwrap();
        let tracker = ProgressTracker::new();
        assert!(matcher.discover_sources(&tracker).is_empty());
        matcher.extract_log_statements(&tracker);
        assert_eq!(cached_lines(&matcher), Vec::<usize>::new());
        assert_eq!(match_line(&matcher, "count is 3"), Some(6));
        assert_eq!(cached_lines(&matcher), vec![6]);
    }

    #[test]
    fn test_line_cache_unmatched() {
        let temp_dir = tempfile::tempdir().unwrap();
        let path = temp_dir.path().join("com/example/Dup.java");
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, DUP_SRC).unwrap();
        let mut matcher = matcher_for(temp_dir.path());

        let match_line = |matcher: &LogMatcher, msg: &str, fallback: bool| {
            let log_ref = LogRefBuilder::new()
                .with_file(Some("Dup.java"))
                .with_lineno(Some(20))
                .with_body(Some(msg))
                .build(msg);
            let options = LogMatchOptions {
                fallback,
                ..LogMatchOptions::default()
            };
            matcher
                .match_log_statement(&log_ref, &options)
                .and_then(|mapping| mapping.src_ref)
                .map(|src_ref| src_ref.line_no)
        };
        let cached = |matcher: &LogMatcher| {
            let coll = matcher.roots.values().next().unwrap();
            let file_id = coll.file_name_to_sources["Dup.java"][0];
            coll.line_cache.read().unwrap().get(&(file_id, 20)).cloned()
        };

        // Not remembered when looking for other kinds of statements too.
        assert_eq!(match_line(&matcher, "nothing like it", true), None);
        assert_eq!(cached(&matcher), None);
        assert_eq!(match_line(&matcher, "nothing like it", false), None);
        assert_eq!(cached(&matcher), Some(vec![]));
        // Remembered, so a message with the same file and line is not looked for...
        assert_eq!(match_line(&matcher, "count is 3", false), None);
        // ...unless other kinds of statements are wanted too.
        assert_eq!(match_line(&matcher, "count is 3", true), Some(5));

        // A change to the source forgets it.
        fs::write(&path, DUP_SRC.replace("class Dup {", "class Dup {\n")).unwrap();
        let tracker = ProgressTracker::new();
        assert!(matcher.discover_sources(&tracker).is_empty());
        matcher.extract_log_statements(&tracker);
        assert_eq!(cached(&matcher), None);
        assert_eq!(match_line(&matcher, "count is 3", false), Some(6));
    }

    #[test]
    fn test_line_cache_unmatched_from_edited_statement() {
        let temp_dir = tempfile::tempdir().unwrap();
        let path = temp_dir.path().join("com/example/Dup.java");
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, DUP_SRC).unwrap();
        let matcher = matcher_for(temp_dir.path());

        let match_line = |msg: &str| {
            let log_ref = LogRefBuilder::new()
                .with_file(Some("Dup.java"))
                .with_lineno(Some(6))
                .with_body(Some(msg))
                .build(msg);
            matcher
                .match_log_statement(&log_ref, &LogMatchOptions::default())
                .and_then(|mapping| mapping.src_ref)
                .map(|src_ref| src_ref.line_no)
        };

        // A message from before the statement on line 6 was edited to say "total is": it
        // matches nothing, but isn't remembered, since a statement is on that line...
        assert_eq!(match_line("sum was 3"), None);
        let coll = matcher.roots.values().next().unwrap();
        assert!(coll.line_cache.read().unwrap().is_empty());
        // ...so a message from the edited statement, with the same file and line, is found.
        assert_eq!(match_line("total is 4"), Some(6));
    }

    #[test]
    fn test_line_cache_ambiguous_name() {
        let temp_dir = tempfile::tempdir().unwrap();
        let generic = temp_dir.path().join("com/a/Dup.java");
        let specific = temp_dir.path().join("com/b/Dup.java");
        fs::create_dir_all(generic.parent().unwrap()).unwrap();
        fs::create_dir_all(specific.parent().unwrap()).unwrap();
        fs::write(
            &generic,
            "package com.a;\n\nclass Dup {\n    void run(String msg) {\n        log.info(\"count {}\", msg);\n    }\n}\n",
        )
        .unwrap();
        fs::write(&specific, DUP_SRC).unwrap();
        let matcher = matcher_for(temp_dir.path());

        let match_path = |msg: &str| {
            let log_ref = LogRefBuilder::new()
                .with_file(Some("Dup.java"))
                .with_lineno(Some(6))
                .with_body(Some(msg))
                .build(msg);
            matcher
                .match_log_statement(&log_ref, &LogMatchOptions::default())
                .and_then(|mapping| mapping.src_ref)
                .map(|src_ref| src_ref.source_path().to_string())
        };

        assert!(match_path("count xyz").unwrap().ends_with("com/a/Dup.java"));
        // The generic statement also matches, but must not hide the better one in the other file.
        assert!(match_path("count is 3")
            .unwrap()
            .ends_with("com/b/Dup.java"));
        let coll = matcher.roots.values().next().unwrap();
        assert!(coll.line_cache.read().unwrap().is_empty());
    }

    #[test]
    fn test_match_file_name_is_part_of_path() {
        let temp_dir = tempfile::tempdir().unwrap();
        let generic = temp_dir.path().join("com/a/Dup.java");
        let specific = temp_dir.path().join("com/b/Dup.java");
        fs::create_dir_all(generic.parent().unwrap()).unwrap();
        fs::create_dir_all(specific.parent().unwrap()).unwrap();
        fs::write(
            &generic,
            "package com.a;\n\nclass Dup {\n    void run(String msg) {\n        log.info(\"count {}\", msg);\n    }\n}\n",
        )
        .unwrap();
        fs::write(&specific, DUP_SRC).unwrap();
        let matcher = matcher_for(temp_dir.path());

        let match_path = |file: &str, msg: &str| {
            let log_ref = LogRefBuilder::new()
                .with_file(Some(file))
                .with_body(Some(msg))
                .build(msg);
            matcher
                .match_log_statement(&log_ref, &LogMatchOptions::default())
                .and_then(|mapping| mapping.src_ref)
                .map(|src_ref| src_ref.source_path().to_string())
        };

        // A file name that is not the name of a file is looked for in the paths.
        assert!(match_path("a/Dup.java", "count is 3")
            .unwrap()
            .ends_with("com/a/Dup.java"));
        assert!(match_path("b/Dup.java", "count is 3")
            .unwrap()
            .ends_with("com/b/Dup.java"));
        // Asked again, the files for the name are remembered.
        assert!(match_path("a/Dup.java", "count xyz")
            .unwrap()
            .ends_with("com/a/Dup.java"));
        // An absolute path from another machine, like a build directory in a `file!()`, is
        // the file that shares the most of its trailing components.
        assert!(match_path("/build/tmp/src/com/b/Dup.java", "count is 3")
            .unwrap()
            .ends_with("com/b/Dup.java"));
        assert!(match_path("/build/tmp/src/com/a/Dup.java", "count is 3")
            .unwrap()
            .ends_with("com/a/Dup.java"));
        // No statement is in a file that is not in the tree, like one in a library.
        assert_eq!(match_path("Other.java", "count is 3"), None);
        assert_eq!(match_path("/build/tmp/src/Other.java", "count is 3"), None);
        let coll = matcher.roots.values().next().unwrap();
        assert_eq!(coll.files_by_name.read().unwrap().len(), 6);
    }

    #[test]
    fn test_match_logger_name() {
        let temp_dir = tempfile::tempdir().unwrap();
        let root = temp_dir.path().canonicalize().unwrap().join("app");
        let write = |name: &str, text: &str| {
            let path = root.join(name);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(
                path,
                format!("def run(a, b):\n    logger.info({text}, a, b)\n"),
            )
            .unwrap();
        };
        write("db.py", "\"failed %s with %s\"");
        write("web/__init__.py", "\"failed %s with %s\"");
        write("web/views.py", "\"viewed %s by %s\"");
        write("webhook.py", "\"viewed %s by %s\"");
        write("pair.py", "\"%s: %s\"");
        let matcher = matcher_for(&root);
        let log_ref = |name, lineno, msg| {
            LogRefBuilder::new()
                .with_file(Some(name))
                .with_lineno(lineno)
                .with_body(Some(msg))
                .build(msg)
        };
        let match_line = |name, lineno, msg| {
            matcher
                .match_log_statement(&log_ref(name, lineno, msg), &LogMatchOptions::default())
                .and_then(|mapping| mapping.src_ref)
                .map(|src_ref| {
                    let path = Path::new(src_ref.source_path());
                    let path = path.strip_prefix(&root).unwrap();
                    path.to_string_lossy().replace('\\', "/")
                })
        };
        let match_name = |name, msg| {
            let found = match_line(name, None, msg);
            // A zero is the same as no line number, which lnav gives for that.
            assert_eq!(match_line(name, Some(0), msg), found);
            found
        };
        let failed = "failed x with y";
        let viewed = "viewed x by y";

        // The name starts with the root's own directory.
        assert_eq!(match_name("app.db", failed).unwrap(), "db.py");
        assert_eq!(match_name("app.web", failed).unwrap(), "web/__init__.py");
        // A package has the files in it, but not the ones that only start with its name.
        assert_eq!(match_name("app.web", viewed).unwrap(), "web/views.py");
        assert_eq!(match_name("app.webhook", viewed).unwrap(), "webhook.py");
        assert_eq!(match_name("app.db", viewed), None);
        // A made up name says nothing about the file, and neither does the root's.
        assert!(match_name("app.jobs.nightly", failed).is_some());
        assert!(match_name("root", viewed).is_some());
        assert!(match_name("app", viewed).is_some());
        // A file that is not in the root is still somewhere else, and so is a name with a line.
        assert_eq!(match_name("other.py", failed), None);
        assert_eq!(match_line("app.jobs.nightly", Some(2), failed), None);
        // A format without any text needs the name of the file.
        assert_eq!(match_name("app.pair", "x: y"), None);
        assert_eq!(match_name("pair.py", "x: y").unwrap(), "pair.py");
    }

    /// Some names say nothing about the file, and the name of a source file is not a logger.
    #[test]
    fn test_match_generic_logger_name() {
        let temp_dir = tempfile::tempdir().unwrap();
        let root = temp_dir.path().canonicalize().unwrap();
        for (name, text) in [
            ("tools/__main__.py", "closed %s"),
            ("root/util.py", "opened %s"),
            ("scripts/run.py", "running job %s"),
        ] {
            let path = root.join(name);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(
                path,
                format!("def run(a):\n    logger.info(\"{text}\", a)\n"),
            )
            .unwrap();
        }
        let matcher = matcher_for(&root);
        let msg = "running job 3";
        let matches = |name| {
            let log_ref = LogRefBuilder::new()
                .with_file(Some(name))
                .with_body(Some(msg))
                .build(msg);
            matcher.match_statement(&log_ref, false).is_some()
        };
        assert!(matches("__main__"));
        assert!(matches("root"));
        assert!(matches("scripts.run"));
        assert!(!matches("tools"));
        assert!(!matches("tools.__main__"));
        for name in ["server.go", "Main.scala", "index.ts"] {
            assert!(!matches(name), "{name}");
        }
    }

    /// A percent sign after a `{}` is not the start of a conversion.
    #[test]
    fn test_cpp_percent_sign() {
        let code = CodeSource::from_string(
            Path::new("in-mem.cc"),
            r#"
void f(int x) {
    spdlog::info("CPU at {}% idle", x);
    spdlog::info("used {}% of disk {}", x, x);
    log_info("100% done with " + name);
    log_info("offset % d", x);
    log_info("took %d of " SOME_UNIT " ms", x);
}
"#,
        );
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let patterns: Vec<&str> = sif
            .log_statements
            .iter()
            .map(|stmt| stmt.pattern().as_str())
            .collect();
        assert_eq!(
            patterns,
            [
                r"(?s)^CPU at (.*)% idle$",
                r"(?s)^used (.*)% of disk (.*)$",
                r"(?s)^100% done with (.*)$",
                r"(?s)^offset (.*)$",
                r"(?s)^took (.*) of (.*) ms$",
            ]
        );
        assert_eq!(sif.log_statements[2].args.len(), 1);
    }

    /// The level of a macro does not depend on the order the files are visited in.
    #[test]
    fn test_macro_levels_order() {
        let temp_dir = tempfile::tempdir().unwrap();
        for (name, text) in [
            (
                "a.c",
                "#define FOO(fmt, ...) aaa_err(fmt, ##__VA_ARGS__)\n\
                 void a(int x) { aaa_err(\"first thing %d\", x); }\n",
            ),
            (
                "b.c",
                "#define FOO(fmt, ...) bbb_err(fmt, ##__VA_ARGS__)\n\
                 void b(int x) { bbb_err(\"second thing %d\", x); bbb_warn(\"third thing %d\", x); }\n",
            ),
            ("c.c", "void c(int x) { FOO(\"fourth thing %d\", x); }\n"),
        ] {
            fs::write(temp_dir.path().join(name), text).unwrap();
        }
        // Each matcher's maps have another order.
        let found: BTreeSet<(LogLevel, MessageCategory)> = (0..30)
            .map(|_| {
                let matcher = matcher_for(temp_dir.path());
                let stmt = matcher
                    .statements()
                    .find(|stmt| stmt.text.contains("fourth"))
                    .unwrap();
                (stmt.level, stmt.category)
            })
            .collect();
        assert_eq!(found.len(), 1, "{found:?}");
    }

    const SAME_TEXT_SRC: &str = r#"package com.example;

class Same {
    void start(int count) {
        log.info("count is {}", count);
    }

    void stop(int count) {
        log.info("count is {}", count);
    }
}
"#;

    #[test]
    fn test_closest_line() {
        let temp_dir = tempfile::tempdir().unwrap();
        let first = temp_dir.path().join("com/a/Same.java");
        let second = temp_dir.path().join("com/b/Same.java");
        fs::create_dir_all(first.parent().unwrap()).unwrap();
        fs::create_dir_all(second.parent().unwrap()).unwrap();
        fs::write(&first, SAME_TEXT_SRC).unwrap();
        // Shift the statements so they are on different lines from the first file.
        fs::write(
            &second,
            SAME_TEXT_SRC.replace("class Same {", "class Same {\n\n\n\n\n"),
        )
        .unwrap();
        let matcher = matcher_for(temp_dir.path());

        let match_line = |lineno: Option<usize>| {
            let msg = "count is 3";
            let log_ref = LogRefBuilder::new()
                .with_file(Some("Same.java"))
                .with_lineno(lineno)
                .with_body(Some(msg))
                .build(msg);
            matcher
                .match_log_statement(&log_ref, &LogMatchOptions::default())
                .and_then(|mapping| mapping.src_ref)
                .map(|src_ref| {
                    let dir = if src_ref.source_path().ends_with("com/a/Same.java") {
                        "a"
                    } else {
                        "b"
                    };
                    (dir, src_ref.line_no)
                })
        };

        assert_eq!(match_line(Some(5)), Some(("a", 5)));
        assert_eq!(match_line(Some(9)), Some(("a", 9)));
        assert_eq!(match_line(Some(10)), Some(("b", 10)));
        assert_eq!(match_line(Some(14)), Some(("b", 14)));
        // Not exactly on a statement, so the nearest one.
        assert_eq!(match_line(Some(8)), Some(("a", 9)));
        // Equally close to a:5 and a:9, so the earlier one.
        assert_eq!(match_line(Some(7)), Some(("a", 5)));
        assert_eq!(match_line(Some(100)), Some(("b", 14)));
        // Without a line number, any of them will do.
        assert!(match_line(None).is_some());
    }

    #[test]
    fn test_closest_line_cached() {
        let temp_dir = tempfile::tempdir().unwrap();
        let path = temp_dir.path().join("com/example/Same.java");
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, SAME_TEXT_SRC).unwrap();
        let matcher = matcher_for(temp_dir.path());

        let match_line = |lineno: usize| {
            let msg = "count is 3";
            let log_ref = LogRefBuilder::new()
                .with_file(Some("Same.java"))
                .with_lineno(Some(lineno))
                .with_body(Some(msg))
                .build(msg);
            matcher
                .match_log_statement(&log_ref, &LogMatchOptions::default())
                .and_then(|mapping| mapping.src_ref)
                .map(|src_ref| src_ref.line_no)
        };

        // The second lookup for each line is answered by the cache.
        for _ in 0..2 {
            assert_eq!(match_line(9), Some(9));
            assert_eq!(match_line(5), Some(5));
        }
    }

    fn vars(pairs: &[(&str, &str)]) -> Vec<(String, String)> {
        pairs
            .iter()
            .map(|(expr, value)| (expr.to_string(), value.to_string()))
            .collect()
    }

    #[test]
    fn test_message_constants() {
        let temp_dir = tempfile::tempdir().unwrap();
        write_message_tree(temp_dir.path());
        let matcher = matcher_for(temp_dir.path());

        assert_eq!(
            match_message(
                &matcher,
                "Starting ground proxy with CloudProxy http://proxy, JCC localhost:8090"
            ),
            Some((
                7,
                vars(&[
                    ("uri", "http://proxy"),
                    ("host", "localhost"),
                    ("port", "8090")
                ])
            ))
        );
        // The same name in two packages resolves to the one for the caller's package.
        assert_eq!(
            match_message(&matcher, "Key material file: /etc/key.pem"),
            Some((9, vars(&[("name", "/etc/key.pem")])))
        );
        assert_eq!(
            match_message(&matcher, "Config key file: /etc/key.pem"),
            None
        );
        // A bare name from a static import.
        assert_eq!(
            match_message(&matcher, "Loaded 3 keys"),
            Some((10, vars(&[("port - 1", "3")])))
        );
        let caller: Vec<StatementRef> = matcher
            .statements()
            .filter(|stmt| stmt.source_path().ends_with("Caller.java"))
            .collect();
        assert_eq!(caller.len(), 3);
        assert!(caller
            .iter()
            .all(|stmt| stmt.qualified_name == "com.example.cc.Caller.start"));
    }

    const PRINTF_SRC: &str = r#"package com.example.cc;

class Caller {
    private static final String USING_DIR = "%s:INFO:Using key directory: %s%n";
    private static final String NOT_FOUND = "Cannot find bootstrap class: %s";
    void start(String dir, String name, int count, long ms) {
        System.out.printf("%s:INFO:JCC lib path %s%n", now(), dir);
        System.err.printf("%s:ERROR:Unable to delete %s: %d%%%n", now(), name, count);
        System.out.format("Took %2$d ms for %1$s%n", name, ms);
        System.out.printf(USING_DIR, now(), dir);
        System.out.printf(USING_DIR, "literal time", dir);
        LOG.warn(String.format(NOT_FOUND, name));
        String path = String.format(NOT_FOUND, name);
        formatter.format(DATE_PATTERN);
        LOG.info("{} used 100% of {}", name, dir);
    }
}
"#;

    #[test]
    fn test_java_printf() {
        let temp_dir = tempfile::tempdir().unwrap();
        let path = temp_dir.path().join("com/example/cc/Caller.java");
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, PRINTF_SRC).unwrap();
        let matcher = matcher_for(temp_dir.path());

        let found: Vec<(usize, MessageCategory, LogLevel, String)> = matcher
            .statements()
            .map(|stmt| {
                (
                    stmt.line_no,
                    stmt.category,
                    stmt.level,
                    stmt.pattern().as_str().to_string(),
                )
            })
            .sorted()
            .collect();
        let other = MessageCategory::Other;
        let unknown = LogLevel::Unknown;
        assert_eq!(
            found,
            vec![
                (
                    7,
                    other,
                    unknown,
                    r"(?s)^(.*):INFO:JCC lib path (.*?)\s*$".to_string()
                ),
                (
                    8,
                    other,
                    unknown,
                    r"(?s)^(.*):ERROR:Unable to delete (.*): (.*)%\s*$".to_string()
                ),
                (
                    9,
                    other,
                    unknown,
                    r"(?s)^Took (.*) ms for (.*?)\s*$".to_string()
                ),
                (
                    10,
                    other,
                    unknown,
                    r"(?s)^(.*):INFO:Using key directory: (.*?)\s*$".to_string()
                ),
                (
                    11,
                    other,
                    unknown,
                    r"(?s)^(.*):INFO:Using key directory: (.*?)\s*$".to_string()
                ),
                (
                    12,
                    MessageCategory::Log,
                    LogLevel::Warn,
                    r"(?s)^Cannot find bootstrap class: (.*)$".to_string()
                ),
                // A `%` in a logger's message is not a conversion.
                (
                    15,
                    MessageCategory::Log,
                    LogLevel::Info,
                    r"(?s)^(.*) used 100% of (.*)$".to_string()
                ),
            ]
        );

        let fallback = LogMatchOptions {
            fallback: true,
            ..Default::default()
        };
        let match_line = |msg: &str| {
            let log_ref = LogRefBuilder::new().with_body(Some(msg)).build(msg);
            matcher
                .match_log_statement(&log_ref, &fallback)
                .and_then(|mapping| {
                    let line_no = mapping.src_ref?.line_no;
                    let vars: Vec<(String, String)> = mapping
                        .variables
                        .into_iter()
                        .map(|var| (var.expr, var.value))
                        .collect();
                    Some((line_no, vars))
                })
        };
        assert_eq!(
            match_line("2026-12-18T23:35:56.010Z:INFO:JCC lib path /opt/jcc"),
            Some((
                7,
                vars(&[("now()", "2026-12-18T23:35:56.010Z"), ("dir", "/opt/jcc")])
            ))
        );
        assert_eq!(
            match_line("2026-12-18T23:35:56.010Z:ERROR:Unable to delete a.jar: 5%"),
            Some((
                8,
                vars(&[
                    ("now()", "2026-12-18T23:35:56.010Z"),
                    ("name", "a.jar"),
                    ("count", "5")
                ])
            ))
        );
        // The explicit indexes pick the arguments out of order.
        assert_eq!(
            match_line("Took 12 ms for load"),
            Some((9, vars(&[("ms", "12"), ("name", "load")])))
        );
        assert_eq!(
            match_line("Cannot find bootstrap class: com.example.Main"),
            Some((12, vars(&[("name", "com.example.Main")])))
        );
    }

    /// A statement that wrote the header of a message, which the log format read, along with
    /// its body: the body by itself matches a logging call with less text.
    const HEADER_SRC: &str = r#"package com.example.cc;

class Caller {
    private static final String USING_DIR = "%s:INFO:Using key directory: %s%n";
    void start(String dir, String name, String key) {
        System.out.printf("%s:INFO:Found main class: %s for key: %s%n", now(), name, key);
        System.out.printf(USING_DIR, now(), dir);
        LOG.info("Found {}", name);
        LOG.info("{}: {}", name, dir);
        LOG.info("Loaded {} for key: {}", name, key);
        System.out.printf("%s:INFO:Loaded %s for key: %s%n", now(), name, key);
        System.out.println("[WARN] Disk is full");
        System.out.printf(Locale.ROOT, FETCHED, now(), name);
    }
    private static final String FETCHED = "%s:INFO:Fetched %s from cache%n";
}
"#;

    #[test]
    fn test_header_reading() {
        let temp_dir = tempfile::tempdir().unwrap();
        let path = temp_dir.path().join("com/example/cc/Caller.java");
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, HEADER_SRC).unwrap();
        let matcher = matcher_for(temp_dir.path());
        let format =
            Regex::new(r"^(?<timestamp>\d{4}-\d\d-\d\dT[\d:.]+Z):(?<level>[A-Z]+):(?<body>.*)$")
                .unwrap();

        // Returns the line of the statement, if it wrote the header, and the values.
        let match_line = |line: &str| {
            let log_ref = match format.captures(line) {
                Some(captures) => LogRefBuilder::new().build_from_captures(captures, line),
                None => LogRefBuilder::new()
                    .with_level(Some("WARN"))
                    .with_header(Some(&line[..7]))
                    .with_body(Some(&line[7..]))
                    .build(line),
            };
            let found = matcher.match_statement(&log_ref, false)?;
            let src_ref = matcher.statement(found.id)?;
            let found_vars = matcher.extract_variables_in(&found, &log_ref)?;
            assert_eq!(
                matcher.extract_variables_by_id(found.id, &log_ref).as_ref(),
                Some(&found_vars)
            );
            let vars: Vec<(String, String)> = found_vars
                .into_iter()
                .map(|var| (var.expr, var.value))
                .collect();
            Some((src_ref.line_no, found.header, vars))
        };
        let ts = "2026-12-18T23:35:56.010Z";
        assert_eq!(
            match_line(&format!("{ts}:INFO:Found main class: Main for key: jcc")),
            Some((
                6,
                true,
                vars(&[("now()", ts), ("name", "Main"), ("key", "jcc")])
            ))
        );
        // From a constant.
        assert_eq!(
            match_line(&format!("{ts}:INFO:Using key directory: /etc/keys")),
            Some((7, true, vars(&[("now()", ts), ("dir", "/etc/keys")])))
        );
        // The logging call has as much text in the body, so it is kept.
        assert_eq!(
            match_line(&format!("{ts}:INFO:Loaded Main for key: jcc")),
            Some((10, false, vars(&[("name", "Main"), ("key", "jcc")])))
        );
        // A header without a placeholder, with the level read from `[WARN]`.
        assert_eq!(match_line("[WARN] Disk is full"), Some((12, true, vec![])));
        // A constant format after a Locale.
        assert_eq!(
            match_line(&format!("{ts}:INFO:Fetched Main from cache")),
            Some((13, true, vars(&[("now()", ts), ("name", "Main")])))
        );
        // A body that was not written with a header matches as usual.
        assert_eq!(
            match_line(&format!("{ts}:INFO:Found something")),
            Some((8, false, vars(&[("name", "something")])))
        );
    }

    /// Methods that format their arguments, see `PrintfWrapper` in source_query.rs.
    const PRINTF_WRAPPER_SRC: &str = r#"package com.example.cc;

class Caller {
    private static final String LOG_INFO_FORMAT = "%s:INFO:%s%n";
    private static final String USING_DIR = "Using key directory: %s";
    private static final String BRACES = "Constant 100% done {}";
    void start(String dir, String name, List<String> keys) {
        logInfo("JCC lib path %s", dir);
        logInfo(USING_DIR, dir);
        Caller.logError("Unable to delete %s: %s", dir, name);
        keys.forEach(key -> this.logInfo("Found key %s", key));
        log(Level.WARNING, "Low on %s", name);
        logPlain("Not a format %s");
        logPlain("Is a format %s", name);
        logBraces("Braces {} and %s", name);
        LOG.info("Logger {} and %s", name);
        logInfo(dir, name);
        logInfo("Literal 100% done {}", name);
        logInfo("Concat " + dir + " 100% done {}", name);
        logInfo(BRACES, name);
        System.out.printf("Direct {} and %s", name);
    }
    private static void logInfo(String format, Object... args) {
        System.out.printf(LOG_INFO_FORMAT, Instant.now(), String.format(format, args));
    }
    private static void logError(String format, Object... args) {
        System.err.println(format.formatted(args));
    }
    private static void log(Level level, String format, Object... args) {
        System.out.printf(Locale.ROOT, format, args);
    }
    private static void logPlain(String msg) {
        System.out.println(msg);
    }
    private static void logPlain(String format, Object... args) {
        logPlain(String.format(format, args));
    }
    private static void logBraces(String format, Object... args) {
        LOG.info(format, args);
    }
    private static void info(String format, Object... args) {
        System.out.printf(format, args);
    }
}
"#;

    #[test]
    fn test_java_printf_wrapper() {
        let temp_dir = tempfile::tempdir().unwrap();
        let path = temp_dir.path().join("com/example/cc/Caller.java");
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, PRINTF_WRAPPER_SRC).unwrap();
        let matcher = matcher_for(temp_dir.path());

        let found: Vec<(usize, MessageCategory, LogLevel, String)> = matcher
            .statements()
            .filter(|stmt| stmt.name == "start")
            .map(|stmt| {
                (
                    stmt.line_no,
                    stmt.category,
                    stmt.level,
                    stmt.pattern().as_str().to_string(),
                )
            })
            .sorted()
            .collect();
        let log = MessageCategory::Log;
        let expected = [
            (8, log, LogLevel::Info, r"(?s)^JCC lib path (.*)$"),
            (9, log, LogLevel::Info, r"(?s)^Using key directory: (.*)$"),
            (
                10,
                log,
                LogLevel::Error,
                r"(?s)^Unable to delete (.*): (.*)$",
            ),
            (11, log, LogLevel::Info, r"(?s)^Found key (.*)$"),
            (12, log, LogLevel::Warn, r"(?s)^Low on (.*)$"),
            // The overload that does not format the message is not told apart.
            (
                13,
                MessageCategory::Other,
                LogLevel::Unknown,
                r"(?s)^Not a format (.*)$",
            ),
            (
                14,
                MessageCategory::Other,
                LogLevel::Unknown,
                r"(?s)^Is a format (.*)$",
            ),
            (
                15,
                MessageCategory::Other,
                LogLevel::Unknown,
                r"(?s)^Braces (.*) and %s$",
            ),
            // Not a call to the method in the file.
            (16, log, LogLevel::Info, r"(?s)^Logger (.*) and %s$"),
            // The `{}` is preferred for a wrapper, but not for the printf-style call itself.
            (18, log, LogLevel::Info, r"(?s)^Literal 100% done (.*)$"),
            (19, log, LogLevel::Info, r"(?s)^Concat (.*) 100% done (.*)$"),
            (20, log, LogLevel::Info, r"(?s)^Constant 100% done (.*)$"),
            (
                21,
                MessageCategory::Other,
                LogLevel::Unknown,
                r"(?s)^Direct \{\} and (.*)$",
            ),
        ]
        .map(|(line_no, category, level, pattern)| (line_no, category, level, pattern.to_string()));
        assert_eq!(found, expected);

        // The wrapper writes the header, which the log format reads.
        let format =
            Regex::new(r"^(?<timestamp>\d{4}-\d\d-\d\dT[\d:.]+Z):(?<level>[A-Z]+):(?<body>.*)$")
                .unwrap();
        let match_line = |line: &str| {
            let log_ref =
                LogRefBuilder::new().build_from_captures(format.captures(line).unwrap(), line);
            let found = matcher.match_statement(&log_ref, false)?;
            let vars: Vec<(String, String)> = matcher
                .extract_variables_in(&found, &log_ref)?
                .into_iter()
                .map(|var| (var.expr, var.value))
                .collect();
            Some((matcher.statement(found.id)?.line_no, vars))
        };
        assert_eq!(
            match_line("2026-12-18T23:35:56.010Z:INFO:JCC lib path /opt/jcc"),
            Some((8, vars(&[("dir", "/opt/jcc")])))
        );
        assert_eq!(
            match_line("2026-12-18T23:35:56.010Z:INFO:Using key directory: /etc/keys"),
            Some((9, vars(&[("dir", "/etc/keys")])))
        );
    }

    /// The line, pattern, and arguments of the statements in the methods named `start`.
    fn wrapper_statements(source: &str) -> Vec<(usize, String, Vec<FormatArgument>)> {
        let temp_dir = tempfile::tempdir().unwrap();
        fs::write(temp_dir.path().join("Caller.java"), source).unwrap();
        let matcher = matcher_for(temp_dir.path());
        matcher
            .statements()
            .filter(|stmt| stmt.name == "start")
            .map(|stmt| {
                (
                    stmt.line_no,
                    stmt.pattern().as_str().to_string(),
                    stmt.args.clone(),
                )
            })
            .sorted_by_key(|(line_no, _, _)| *line_no)
            .collect()
    }

    #[test]
    fn test_java_printf_wrapper_concatenation() {
        let found = wrapper_statements(
            r#"class Caller {
    private static final String PREFIX = "Cache";
    void start(String name, int ms) {
        logInfo("Concat " + name);
        logInfo("Mixed " + name + " took %d ms", ms);
        logInfo(PREFIX + " is ready");
    }
    static void logInfo(String format, Object... args) {
        System.out.println(String.format(format, args));
    }
}
"#,
        );
        let name = || FormatArgument::Named("name".to_string());
        let expected = [
            (4, r"(?s)^Concat (.*)$", vec![name()]),
            // Line 5 mixes expressions and conversions, which is not supported.
            (6, r"(?s)^Cache is ready$", vec![]),
        ]
        .map(|(line_no, pattern, args)| (line_no, pattern.to_string(), args));
        assert_eq!(found, expected);
    }

    #[test]
    fn test_java_printf_wrapper_overloads() {
        let found = wrapper_statements(
            r#"class Caller {
    void start(String name, IOException e) {
        logError("Failed to start", e);
        logError("Broken " + name, e);
        logError("Unable to write %s: %s", name, e);
    }
    static void logError(String msg, Throwable t) {
        System.err.println(msg + t);
    }
    static void logError(String format, Object... args) {
        System.err.println(String.format(format, args));
    }
}
"#,
        );
        let found: Vec<(usize, &str)> = found
            .iter()
            .map(|(line_no, pattern, _)| (*line_no, pattern.as_str()))
            .collect();
        let expected = [
            (3, r"(?s)^Failed to start$"),
            (4, r"(?s)^Broken (.*)$"),
            (5, r"(?s)^Unable to write (.*): (.*)$"),
        ];
        assert_eq!(found, expected);
    }

    #[test]
    fn test_message_constants_change() {
        let temp_dir = tempfile::tempdir().unwrap();
        let root = temp_dir.path();
        write_message_tree(root);
        let tracker = ProgressTracker::new();
        let mut matcher = matcher_for(root);

        // Only the file with the constants changes, the caller is not re-extracted.
        let messages_path = root.join("com/example/cc/Messages.java");
        fs::write(
            &messages_path,
            MESSAGES_SRC.replace("Key material file", "Key file is"),
        )
        .unwrap();
        let later = SystemTime::now() + std::time::Duration::from_secs(5);
        File::options()
            .write(true)
            .open(&messages_path)
            .unwrap()
            .set_modified(later)
            .unwrap();
        let _ = matcher.discover_sources(&tracker);
        let summary = matcher.extract_log_statements(&tracker);
        assert_eq!((summary.new, summary.deleted), (1, 1));

        assert_eq!(
            match_message(&matcher, "Key material file: /etc/key.pem"),
            None
        );
        assert_eq!(
            match_message(&matcher, "Key file is: /etc/key.pem"),
            Some((9, vars(&[("name", "/etc/key.pem")])))
        );
        assert_eq!(matcher.statements().count(), 3);
    }

    const CONCAT_CALLER_SRC: &str = r#"package com.example.cc;

class Balancer {
    static final String LOAD_BALANCING_PREFIX = "LOAD_BALANCING";

    void run(String node, String name, int port) {
        log.info(LOAD_BALANCING_PREFIX + ": " + node);
        log.info(Messages.LOG_KEY_FILE + " (from " + name + ")", node);
        log.info(Library.TAG + ": " + node);
        log.info(Library.TAG + node);
        log.info("Prefix is " + LOAD_BALANCING_PREFIX);
    }
}
"#;

    fn write_concat_tree(root: &Path) {
        write_message_tree(root);
        let path = root.join("com/example/cc/Balancer.java");
        fs::write(path, CONCAT_CALLER_SRC).unwrap();
    }

    #[test]
    fn test_message_constant_concatenation() {
        let temp_dir = tempfile::tempdir().unwrap();
        write_concat_tree(temp_dir.path());
        let matcher = matcher_for(temp_dir.path());
        let balancer = |matcher: &LogMatcher| -> Vec<String> {
            let mut patterns: Vec<String> = matcher
                .statements()
                .filter(|stmt| stmt.source_path().ends_with("Balancer.java"))
                .map(|stmt| stmt.pattern().as_str().to_string())
                .collect();
            patterns.sort();
            patterns
        };
        let match_message = |msg: &str| {
            let log_ref = LogRefBuilder::new().with_body(Some(msg)).build(msg);
            matcher
                .match_log_statement(&log_ref, &LogMatchOptions::default())
                .map(|mapping| {
                    let src_ref = mapping.src_ref.unwrap();
                    assert!(src_ref.source_path().ends_with("Balancer.java"));
                    let vars: Vec<(String, String)> = mapping
                        .variables
                        .into_iter()
                        .map(|var| (var.expr, var.value))
                        .collect();
                    (src_ref.line_no, vars)
                })
        };

        // A constant in the same class, one in another file, and one that is not in the tree,
        // which is left as a placeholder, unless that leaves no literal text at all.
        assert_eq!(
            balancer(&matcher),
            vec![
                "(?s)^(.*): (.*)$",
                "(?s)^Key material file: (.*) \\(from (.*)\\)$",
                "(?s)^LOAD_BALANCING: (.*)$",
                "(?s)^Prefix is LOAD_BALANCING$",
            ]
        );
        assert_eq!(
            match_message("LOAD_BALANCING: node-1"),
            Some((7, vars(&[("node", "node-1")])))
        );
        // The placeholder from the constant takes the call's argument, and the expression
        // concatenated after it is its own value.
        assert_eq!(
            match_message("Key material file: /etc/key.pem (from proxy)"),
            Some((8, vars(&[("node", "/etc/key.pem"), ("name", "proxy")])))
        );

        // From the cache, the constants are resolved again.  The cache is outside of the root,
        // so it is not a new file there.
        let cache_dir = tempfile::tempdir().unwrap();
        let cache = Cache {
            location: cache_dir.path().join("cache"),
        };
        let tracker = ProgressTracker::new();
        matcher.cache_to(&cache, &tracker).unwrap();
        let mut cached = LogMatcher::new();
        cached.add_root(temp_dir.path()).unwrap();
        assert!(cached.load_from_cache(&cache, &tracker).is_empty());
        let _ = cached.discover_sources(&tracker);
        assert_eq!(cached.extract_log_statements(&tracker).changes(), 0);
        assert_eq!(balancer(&cached), balancer(&matcher));
    }

    /// The values from a statement's ID and the message's body are the same as from matching
    /// the message with them, even with a prefix in front of the statement's text.
    #[test]
    fn test_statement_match_then_extract() {
        let temp_dir = tempfile::tempdir().unwrap();
        fs::write(
            temp_dir.path().join("hub.c"),
            r#"
#include <syslog.h>

void hub_port_init(int port, const char *driver)
{
    syslog(LOG_INFO, "new high-speed USB device number %d using %s\n", port, driver);
    syslog(LOG_INFO, "hub %d is ready\n", port);
}
"#,
        )
        .unwrap();
        let matcher = matcher_for(temp_dir.path());
        for (msg, prefix) in [
            ("hub 3 is ready", None),
            (
                "usb 1-5: new high-speed USB device number 2 using xhci_hcd",
                Some("usb 1-5"),
            ),
        ] {
            let log_ref = LogRefBuilder::new().with_body(Some(msg)).build(msg);
            let mapping = matcher
                .match_log_statement(&log_ref, &LogMatchOptions::default())
                .unwrap();
            let found = matcher.match_statement(&log_ref, false).unwrap();
            assert_eq!(found.prefix(msg), prefix, "{msg}");
            assert_eq!(found.prefix(msg), mapping.prefix, "{msg}");
            assert_eq!(found.explains_message, mapping.explains_message(), "{msg}");
            let id: StatementId = found.id.to_string().parse().unwrap();
            assert_eq!(id, found.id);
            let src_ref = matcher.statement(id).unwrap();
            assert!(std::ptr::eq(src_ref.stmt, mapping.src_ref.unwrap().stmt));
            // Only the ID and the body are needed, which a caller keeps anyway.
            let body = msg.to_string();
            assert_eq!(
                matcher.extract_variables(id, &body),
                Some(mapping.variables),
                "{msg}"
            );
            assert_eq!(matcher.extract_variables(id, "something else"), None);
        }
    }

    /// The values of a statement whose message was matched with a traceback after it, which the
    /// match read as other messages, are found from the ID too.
    #[test]
    fn test_statement_match_then_extract_traceback() {
        let temp_dir = tempfile::tempdir().unwrap();
        fs::write(
            temp_dir.path().join("log_example.py"),
            r#"
import logging

def main():
    logger = logging.getLogger("example")
    logger.info(f"info message:\nprocessing started -- {name}")
    logger.error("error message: failed to open resource")
    try:
        1 / 0
    except Exception:
        logger.exception("exception message: caught unexpected error")
"#,
        )
        .unwrap();
        let matcher = matcher_for(temp_dir.path());
        let msg = "exception message: caught unexpected error\n\
                   Traceback (most recent call last):\n  \
                   File \"/path/to/log_example.py\", line 25, in main\n    \
                   1 / 0\n    ~~^~~\n\
                   ZeroDivisionError: division by zero";
        let log_ref = LogRefBuilder::new().with_body(Some(msg)).build(msg);
        let mapping = matcher
            .match_log_statement(&log_ref, &LogMatchOptions::default())
            .unwrap();
        let found = matcher.match_statement(&log_ref, false).unwrap();
        assert_eq!(
            matcher.extract_variables(found.id, msg),
            Some(mapping.variables)
        );
    }

    /// An ID names the same statement through scans that change other files, and none once its
    /// file changes, or in a matcher whose trees were built again.
    #[test]
    fn test_statement_id_across_scans() {
        let temp_dir = tempfile::tempdir().unwrap();
        let root = temp_dir.path().join("src");
        write_message_tree(&root);
        let other = temp_dir.path().join("other");
        fs::create_dir_all(&other).unwrap();
        fs::write(
            other.join("main.rs"),
            "fn main() { info!(\"other root\"); }",
        )
        .unwrap();
        let tracker = ProgressTracker::new();
        let new_matcher = || {
            let mut matcher = LogMatcher::new();
            matcher.add_root(&root).unwrap();
            matcher.add_root(&other).unwrap();
            matcher.refresh(None, &tracker);
            matcher
        };
        let mut matcher = new_matcher();
        let ids: Vec<(StatementId, String, usize)> = matcher
            .statements()
            .map(|src_ref| {
                let id = matcher.statement_id(src_ref).unwrap();
                (id, src_ref.source_path().to_string(), src_ref.line_no)
            })
            .collect();
        assert!(ids.len() > 1);
        // Every statement, in every root, is found by its ID, also after writing it out.
        for ((id, _, _), src_ref) in ids.iter().zip(matcher.statements()) {
            assert_eq!(id.to_string().parse::<StatementId>(), Ok(*id));
            assert!(std::ptr::eq(
                matcher.statement(*id).unwrap().stmt,
                src_ref.stmt
            ));
        }
        let found = |matcher: &LogMatcher, id: &StatementId| {
            matcher
                .statement(*id)
                .map(|src_ref| (src_ref.source_path().to_string(), src_ref.line_no))
        };
        // A new file changes the generation, but not the other files' statements.
        let generation = matcher.generation();
        fs::write(other.join("lib.rs"), "fn f() { info!(\"more\"); }").unwrap();
        matcher.refresh(None, &tracker);
        assert_ne!(matcher.generation(), generation);
        for (id, path, line) in &ids {
            assert_eq!(found(&matcher, id), Some((path.clone(), *line)));
        }
        // A changed file's statements are not found by their old IDs.
        fs::write(
            other.join("main.rs"),
            "fn main() {\n    info!(\"moved\");\n}",
        )
        .unwrap();
        matcher.refresh(None, &tracker);
        for (id, path, line) in &ids {
            // The source path is canonical, like /private/var/... for /var/... on macOS.
            let changed = Path::new(path).ends_with("other/main.rs");
            let expected = (!changed).then(|| (path.clone(), *line));
            assert_eq!(found(&matcher, id), expected, "{path}");
        }
        // Trees built again give out the same file numbers, but in another epoch.
        let rebuilt = new_matcher();
        assert!(ids
            .iter()
            .all(|(id, _, _)| rebuilt.statement(*id).is_none()));
        assert!("not an id".parse::<StatementId>().is_err());
        assert!("1.2.x3".parse::<StatementId>().is_err());
    }

    /// A statement derived for a call through a wrapper keeps its ID when a wrapper in another
    /// file adds statements in front of it.
    #[test]
    fn test_derived_statement_id_across_scans() {
        let temp_dir = tempfile::tempdir().unwrap();
        fs::write(
            temp_dir.path().join("show.c"),
            r#"void show_string(int dev, const char *id, const char *value)
{
    syslog(LOG_INFO, "%s: %s\n", id, value);
}
"#,
        )
        .unwrap();
        fs::write(
            temp_dir.path().join("hub.c"),
            r#"static void announce(int dev, const char *product)
{
    show_other(dev, "Serial", product);
    show_string(dev, "Product", product);
}
"#,
        )
        .unwrap();
        let tracker = ProgressTracker::new();
        let mut matcher = LogMatcher::new();
        matcher.add_root(temp_dir.path()).unwrap();
        matcher.refresh(None, &tracker);
        let match_id = |matcher: &LogMatcher, msg: &str| {
            let log_ref = LogRefBuilder::new().with_body(Some(msg)).build(msg);
            matcher
                .match_statement(&log_ref, false)
                .map(|found| found.id)
        };
        let product = match_id(&matcher, "Product: USB2.0 HUB").unwrap();
        assert_eq!(product.kind, StatementKind::Derived);
        assert_eq!(match_id(&matcher, "Serial = 1234"), None);
        fs::write(
            temp_dir.path().join("other.c"),
            r#"void show_other(int dev, const char *id, const char *value)
{
    syslog(LOG_INFO, "%s = %s\n", id, value);
}
"#,
        )
        .unwrap();
        matcher.refresh(None, &tracker);
        assert!(match_id(&matcher, "Serial = 1234").is_some());
        assert_eq!(match_id(&matcher, "Product: USB2.0 HUB"), Some(product));
        assert_eq!(matcher.statement(product).unwrap().line_no, 4);
    }

    #[test]
    fn test_distinct_statement_ids_for_wrapper_outputs() {
        let temp_dir = tempfile::tempdir().unwrap();
        fs::write(
            temp_dir.path().join("wrapper.c"),
            r#"#include <syslog.h>
void wrap(const char *tag, const char *a, const char *b) {
    syslog(LOG_INFO, "first %s: %s", tag, a);
    syslog(LOG_INFO, "second %s: %s", tag, b);
}
void report(const char *first, const char *second) {
    wrap("Product", first, second);
}
"#,
        )
        .unwrap();
        let matcher = matcher_for(temp_dir.path());
        let options = LogMatchOptions {
            fallback: true,
            extract_variables: true,
        };
        let check = |msg, line, expr| {
            let log_ref = LogRefBuilder::new().with_body(Some(msg)).build(msg);
            let found = matcher.match_statement(&log_ref, options.fallback).unwrap();
            assert_eq!(found.id.kind, StatementKind::Derived);
            let stmt = matcher.statement(found.id).unwrap();
            assert_eq!(stmt.call_chain[0].line_number, line);
            let mapping = matcher.match_log_statement(&log_ref, &options).unwrap();
            assert_eq!(mapping.variables.len(), 1);
            assert_eq!(mapping.variables[0].expr, expr);
            assert_eq!(mapping.variables[0].value, "OK");
            assert_eq!(
                matcher.extract_variables(found.id, msg),
                Some(mapping.variables)
            );
            found.id
        };
        let first = check("first Product: OK", 3, "first");
        let second = check("second Product: OK", 4, "second");
        assert_ne!(first, second);
    }

    /// A scan that finds nothing new leaves the generation alone, and a root that was already
    /// loaded isn't replaced by a cache entry that another process wrote since.
    #[test]
    fn test_generation_and_cache_reload() {
        let temp_dir = tempfile::tempdir().unwrap();
        let root = temp_dir.path().join("src");
        write_message_tree(&root);
        let cache_dir = tempfile::tempdir().unwrap();
        let cache = Cache {
            location: cache_dir.path().join("cache"),
        };
        let tracker = ProgressTracker::new();
        let scan = |matcher: &mut LogMatcher| {
            let summary = matcher.refresh(Some(&cache), &tracker);
            assert!(summary.cache_errors.is_empty());
            assert!(summary.extract.errors.is_empty());
            summary.changes()
        };

        let mut matcher = LogMatcher::new();
        assert_eq!(matcher.generation(), 0);
        matcher.add_root(&root).unwrap();
        assert!(scan(&mut matcher) > 0);
        matcher.cache_to(&cache, &tracker).unwrap();
        let generation = matcher.generation();
        assert!(generation > 0);
        let statements = matcher.statements().count();
        assert!(statements > 0);

        // Nothing changed.
        assert!(!matcher.add_root(&root).unwrap().added);
        assert_eq!(scan(&mut matcher), 0);
        assert_eq!(matcher.generation(), generation);

        // Another process caches the root without its statements; this one keeps its own.
        let mut other = LogMatcher::new();
        other.add_root(&root).unwrap();
        other.cache_to(&cache, &tracker).unwrap();
        assert_eq!(scan(&mut matcher), 0);
        assert_eq!(matcher.generation(), generation);
        assert_eq!(matcher.statements().count(), statements);

        // A new file is a change.
        let path = root.join("com/example/cc/More.java");
        fs::write(&path, CALLER_SRC.replace("class Caller", "class More")).unwrap();
        assert!(scan(&mut matcher) > 0);
        assert!(matcher.generation() > generation);

        // A matcher that adds the root later still starts from the cache.
        matcher.cache_to(&cache, &tracker).unwrap();
        let mut later = LogMatcher::new();
        later.add_root(&root).unwrap();
        assert!(later.load_from_cache(&cache, &tracker).is_empty());
        assert_eq!(later.statements().count(), matcher.statements().count());
    }

    /// Write a C file under `root` with one statement, whose text has `text`.
    fn write_c_file(root: &Path, name: &str, text: &str) {
        fs::create_dir_all(root).unwrap();
        fs::write(
            root.join(name),
            format!("void f(int x) {{ printf(\"{text} %d\\n\", x); }}\n"),
        )
        .unwrap();
    }

    /// The number of files saved by `cache_to()`.
    fn save_count(matcher: &LogMatcher, cache: &Cache) -> u64 {
        matcher
            .roots
            .iter()
            .map(|(root_path, root)| root.save_to(cache, root_path).unwrap())
            .sum()
    }

    /// The ID, written out, of the statement whose text has `text`.
    fn id_of(matcher: &LogMatcher, text: &str) -> String {
        let stmt = matcher
            .statements()
            .find(|stmt| stmt.text.contains(text))
            .unwrap();
        matcher.statement_id(stmt).unwrap().to_string()
    }

    /// The text of the statement with the given ID, written out.
    fn text_of(matcher: &LogMatcher, id: &str) -> Option<String> {
        matcher
            .statement(id.parse().unwrap())
            .map(|stmt| stmt.text.clone())
    }

    /// Saving after a change only writes the files that changed, and another process that
    /// loads the cache has the same statements, with the same IDs.
    #[test]
    fn test_cache_saves_changes() {
        let temp_dir = tempfile::tempdir().unwrap();
        let root = temp_dir.path().join("src");
        write_c_file(&root, "a.c", "alpha");
        write_c_file(&root, "b.c", "bravo");
        write_c_file(&root, "c.c", "charlie");
        fs::write(root.join("notes.txt"), "notes").unwrap();
        let cache = Cache {
            location: temp_dir.path().join("cache"),
        };
        let tracker = ProgressTracker::new();
        let load = || {
            let mut matcher = LogMatcher::new();
            matcher.add_root(&root).unwrap();
            let summary = matcher.refresh(Some(&cache), &tracker);
            assert!(summary.cache_errors.is_empty());
            assert!(summary.extract.errors.is_empty());
            (matcher, summary)
        };

        let (first, summary) = load();
        assert_eq!(summary.extract.new, 3);
        assert_eq!(save_count(&first, &cache), 4);
        assert_eq!(save_count(&first, &cache), 0);
        let alpha = id_of(&first, "alpha");
        assert!(cache.entry_path(&root).exists());

        // Another process loads the statements without extracting them, with the same IDs.
        let (second, summary) = load();
        assert_eq!(summary.changes(), 0);
        assert_eq!(second.statements().count(), 3);
        assert_eq!(text_of(&second, &alpha), text_of(&first, &alpha));
        assert!(second.find_file(Path::new("notes.txt")).is_some());

        // Only the file that changed is saved, and then only the one that was removed.
        write_c_file(&root, "b.c", "bravo again");
        let (mut third, summary) = load();
        assert_eq!((summary.extract.new, summary.extract.deleted), (1, 1));
        assert_eq!(save_count(&third, &cache), 1);
        fs::remove_file(root.join("c.c")).unwrap();
        let summary = third.refresh(Some(&cache), &tracker);
        assert_eq!((summary.extract.new, summary.extract.deleted), (0, 1));
        assert_eq!(save_count(&third, &cache), 1);

        let (fourth, summary) = load();
        assert_eq!(summary.changes(), 0);
        let texts: Vec<String> = fourth
            .statements()
            .map(|stmt| stmt.text.clone())
            .sorted()
            .collect();
        assert_eq!(texts, ["\"alpha %d\\n\"", "\"bravo again %d\\n\""]);
        assert_eq!(text_of(&fourth, &alpha), text_of(&first, &alpha));
    }

    /// Two processes that add a file at the same time can give their files the same ID.  The
    /// one loaded second gets a new ID, so the statements of both are kept apart, and the ID
    /// of the first is still valid.
    #[test]
    fn test_cache_id_collision() {
        let temp_dir = tempfile::tempdir().unwrap();
        let root = temp_dir.path().join("src");
        write_c_file(&root, "a.c", "alpha");
        let cache = Cache {
            location: temp_dir.path().join("cache"),
        };
        let tracker = ProgressTracker::new();
        let load = || {
            let mut matcher = LogMatcher::new();
            matcher.add_root(&root).unwrap();
            assert!(matcher
                .refresh(Some(&cache), &tracker)
                .cache_errors
                .is_empty());
            matcher
        };
        let first = load();
        first.cache_to(&cache, &tracker).unwrap();

        let mut one = load();
        let mut two = load();
        // Each process sees only its own new file.
        write_c_file(&root, "b.c", "bravo");
        assert_eq!(one.refresh(Some(&cache), &tracker).extract.new, 1);
        let moved = temp_dir.path().join("b.c");
        fs::rename(root.join("b.c"), &moved).unwrap();
        write_c_file(&root, "c.c", "charlie");
        assert_eq!(two.refresh(Some(&cache), &tracker).extract.new, 1);
        // Moving the file back keeps its modified time, so it is not changed.
        fs::rename(&moved, root.join("b.c")).unwrap();
        let bravo = id_of(&one, "bravo");
        let charlie = id_of(&two, "charlie");
        let raw_file = |id: &str| id.split('.').nth(1).unwrap().to_string();
        assert_eq!(raw_file(&bravo), raw_file(&charlie));
        one.cache_to(&cache, &tracker).unwrap();
        two.cache_to(&cache, &tracker).unwrap();

        let third = load();
        assert_eq!(third.statements().count(), 3);
        assert_eq!(text_of(&third, &bravo), text_of(&one, &bravo));
        assert_eq!(text_of(&third, &charlie), None);
        assert_ne!(raw_file(&id_of(&third, "charlie")), raw_file(&bravo));
        // The file with the new ID is saved with it.
        assert_eq!(save_count(&third, &cache), 1);
        let fourth = load();
        assert_eq!(save_count(&fourth, &cache), 0);
        assert_eq!(id_of(&fourth, "charlie"), id_of(&third, "charlie"));
    }

    /// The name of a root's database has part of its base name, made safe, and a short hash,
    /// which can be found in it again.
    #[test]
    fn test_cached_name() {
        let version = cache_db::SCHEMA_VERSION;
        let check = |path: &str, name: &str| {
            let cached = to_cached_name(Path::new(path));
            let hash = Cache::entry_root_hash(Path::new(&cached)).unwrap();
            assert_eq!(hash.len(), ENTRY_HASH_DIGITS);
            assert_eq!(cached, format!("{name}{hash}.v{version}.db"), "{path}");
        };
        check("/src/linux", "linux-");
        check("/", "");
        check("/src/main.rs", "main_rs-");
        check("/src/my project.v1", "my_project_v1-");
        check("/src/donn\u{e9}es", "donn_es-");
        // Something that looks like a hash or a version in the name isn't taken for one.
        check(
            "/src/foo-0123456789abcdef.v3.db",
            "foo-0123456789abcdef_v3_db-",
        );
        check(
            &format!("/src/{}", "x".repeat(40)),
            &format!("{}-", "x".repeat(32)),
        );
        assert_ne!(
            to_cached_name(Path::new("/a/linux")),
            to_cached_name(Path::new("/b/linux"))
        );
        for name in [
            "linux.v2.db",
            "linux-0123.v2.db",
            "linux-0123456789abcdeg.v2.db",
            "x0123456789abcdef.v2.db",
            "0123456789abcdef.v.db",
            "0123456789abcdef.db",
        ] {
            assert_eq!(Cache::entry_root_hash(Path::new(name)), None, "{name}");
        }
    }

    /// The database of a root is named for the layout of its tables too, so a build with
    /// another layout, like an older one in lnav, has its own and leaves this one's alone.
    #[test]
    fn test_cache_other_schema_left_alone() {
        let temp_dir = tempfile::tempdir().unwrap();
        let root = temp_dir.path().join("src");
        write_c_file(&root, "a.c", "alpha");
        let cache = Cache {
            location: temp_dir.path().join("cache"),
        };
        let entry_path = cache.entry_path(&root);
        let name = entry_path.file_name().unwrap().to_str().unwrap();
        let suffix = format!(".v{}.db", cache_db::SCHEMA_VERSION);
        assert!(name.ends_with(&suffix), "{name}");
        let other_path =
            entry_path.with_file_name(name.replace(&suffix, &format!(".v{}.db", 1000)));
        fs::create_dir_all(&cache.location).unwrap();
        fs::write(&other_path, "another layout").unwrap();

        let tracker = ProgressTracker::new();
        let mut matcher = LogMatcher::new();
        matcher.add_root(&root).unwrap();
        assert!(matcher
            .refresh(Some(&cache), &tracker)
            .cache_errors
            .is_empty());
        matcher.cache_to(&cache, &tracker).unwrap();
        assert!(entry_path.exists());
        assert_eq!(fs::read_to_string(&other_path).unwrap(), "another layout");
    }

    /// Set the modified time of a file.
    fn set_mtime(path: &Path, mtime: SystemTime) {
        File::options()
            .write(true)
            .open(path)
            .unwrap()
            .set_modified(mtime)
            .unwrap();
    }

    /// A file whose modified time changed, but whose contents did not, keeps its statements
    /// and their IDs, in this process and in the next one.
    #[test]
    fn test_touched_file_is_unchanged() {
        let temp_dir = tempfile::tempdir().unwrap();
        let root = temp_dir.path().join("src");
        write_c_file(&root, "a.c", "alpha");
        let cache = Cache {
            location: temp_dir.path().join("cache"),
        };
        let tracker = ProgressTracker::new();
        let mut matcher = LogMatcher::new();
        matcher.add_root(&root).unwrap();
        matcher.refresh(Some(&cache), &tracker);
        matcher.cache_to(&cache, &tracker).unwrap();
        let alpha = id_of(&matcher, "alpha");

        let later = SystemTime::now() + Duration::from_millis(5500);
        set_mtime(&root.join("a.c"), later);
        let summary = matcher.refresh(Some(&cache), &tracker).extract;
        assert_eq!((summary.new, summary.deleted, summary.unchanged), (0, 0, 1));
        assert_eq!(id_of(&matcher, "alpha"), alpha);
        assert_eq!(matcher.find_file(Path::new("a.c")).unwrap().id, {
            let id: StatementId = alpha.parse().unwrap();
            id.file
        });
        assert_eq!(save_count(&matcher, &cache), 1);

        // The next process has the new modified time.
        let mut other = LogMatcher::new();
        other.add_root(&root).unwrap();
        assert_eq!(other.refresh(Some(&cache), &tracker).changes(), 0);
        assert_eq!(text_of(&other, &alpha), text_of(&matcher, &alpha));
    }

    /// A file that is changed back, like by switching branches, has its statements loaded from
    /// the cache instead of extracted again.
    #[test]
    fn test_changed_back_file_is_from_cache() {
        let temp_dir = tempfile::tempdir().unwrap();
        let root = temp_dir.path().join("src");
        write_c_file(&root, "a.c", "alpha");
        let cache = Cache {
            location: temp_dir.path().join("cache"),
        };
        let tracker = ProgressTracker::new();
        let load = || {
            let mut matcher = LogMatcher::new();
            matcher.add_root(&root).unwrap();
            let summary = matcher.refresh(Some(&cache), &tracker);
            matcher.cache_to(&cache, &tracker).unwrap();
            (matcher, summary.extract)
        };
        let (first, _) = load();
        let alpha = id_of(&first, "alpha");

        write_c_file(&root, "a.c", "bravo");
        let (_, summary) = load();
        assert_eq!((summary.new, summary.from_cache), (1, 0));

        write_c_file(&root, "a.c", "alpha");
        let (matcher, summary) = load();
        assert_eq!((summary.new, summary.from_cache), (1, 1));
        let texts: Vec<String> = matcher.statements().map(|stmt| stmt.text.clone()).collect();
        assert_eq!(texts, ["\"alpha %d\\n\""]);
        // The file changed, so the statement has a new ID.
        assert_ne!(id_of(&matcher, "alpha"), alpha);
        assert_eq!(text_of(&matcher, &alpha), None);
    }

    /// A file that was modified right before it was read, on a file system that only keeps
    /// the second, is read again by the next process, in case it changed again after.
    #[test]
    fn test_racy_file_is_read_again() {
        let temp_dir = tempfile::tempdir().unwrap();
        let root = temp_dir.path().join("src");
        write_c_file(&root, "a.c", "alpha");
        write_c_file(&root, "b.c", "bravo");
        let whole_second = |time: SystemTime| {
            let since = time.duration_since(UNIX_EPOCH).unwrap();
            UNIX_EPOCH + Duration::from_secs(since.as_secs())
        };
        set_mtime(&root.join("a.c"), whole_second(SystemTime::now()));
        set_mtime(
            &root.join("b.c"),
            whole_second(SystemTime::now()) - Duration::from_secs(60),
        );
        let cache = Cache {
            location: temp_dir.path().join("cache"),
        };
        let tracker = ProgressTracker::new();
        let load = || {
            let mut matcher = LogMatcher::new();
            matcher.add_root(&root).unwrap();
            let summary = matcher.refresh(Some(&cache), &tracker);
            matcher.cache_to(&cache, &tracker).unwrap();
            summary.extract
        };
        assert_eq!(load().new, 2);
        // Only the file that was modified right before it was read.
        let summary = load();
        assert_eq!((summary.new, summary.unchanged), (0, 1));
    }

    /// Run SQL on the cache database of a root, for setting up a test.
    fn cache_sql(cache: &Cache, root: &Path, sql: &str) {
        rusqlite::Connection::open(cache.entry_path(root))
            .unwrap()
            .execute_batch(sql)
            .unwrap();
    }

    /// The keys, revisions and last used times of the statements in the cache database of a
    /// root.
    fn cached_extracts(cache: &Cache, root: &Path) -> Vec<(Vec<u8>, u32, i64)> {
        let conn = rusqlite::Connection::open(cache.entry_path(root)).unwrap();
        let mut stmt = conn
            .prepare("SELECT key, revision, used FROM extracts ORDER BY key, revision")
            .unwrap();
        stmt.query_map([], |row| Ok((row.get(0)?, row.get(1)?, row.get(2)?)))
            .unwrap()
            .collect::<Result<_, _>>()
            .unwrap()
    }

    /// Statements are removed once they have not been used for long enough: the ones of this
    /// revision that no file has after a month, and the ones of other revisions after three
    /// months.  The ones of this revision that a file has are marked as used when garbage is
    /// collected, so they are kept for a while after no file has them, and each revision does
    /// that on its own.
    #[test]
    fn test_cache_garbage_collection() {
        const DAY: i64 = 24 * 60 * 60;
        let temp_dir = tempfile::tempdir().unwrap();
        let root = temp_dir.path().join("src");
        write_c_file(&root, "a.c", "alpha");
        let cache = Cache {
            location: temp_dir.path().join("cache"),
        };
        let tracker = ProgressTracker::new();
        let mut matcher = LogMatcher::new();
        matcher.add_root(&root).unwrap();
        let refresh = |matcher: &mut LogMatcher| {
            matcher.refresh(Some(&cache), &tracker);
            matcher.cache_to(&cache, &tracker).unwrap();
        };
        let keys = |rows: &[(Vec<u8>, u32, i64)]| -> Vec<(Vec<u8>, u32)> {
            rows.iter()
                .map(|(key, revision, _)| (key.clone(), *revision))
                .collect()
        };
        let used = |key: &[u8], revision: u32| -> Option<i64> {
            cached_extracts(&cache, &root)
                .into_iter()
                .find(|row| row.0 == key && row.1 == revision)
                .map(|row| row.2)
        };
        let sql = |sql: &str| cache_sql(&cache, &root, sql);
        let hex = |key: &[u8]| -> String { key.iter().map(|b| format!("{b:02x}")).collect() };
        let due = format!("UPDATE meta SET value = 0 WHERE key = 'last_gc:{CACHE_REVISION}';");
        let now = cache_db::now_secs();

        refresh(&mut matcher);
        let alpha = cached_extracts(&cache, &root)[0].0.clone();
        write_c_file(&root, "a.c", "bravo");
        refresh(&mut matcher);
        let both = cached_extracts(&cache, &root);
        assert_eq!(both.len(), 2);
        let bravo = both.iter().find(|row| row.0 != alpha).unwrap().0.clone();
        // Another revision's copies of both, which a file has or had.
        let other = CACHE_REVISION - 1;
        sql(&format!(
            "INSERT INTO extracts SELECT key, {other}, data, used FROM extracts;"
        ));

        // Statements that a file has are marked as used when they're getting old, and the
        // ones that no file has are kept for a month.
        sql(&format!("UPDATE extracts SET used = {};", now - 20 * DAY));
        sql(&due);
        write_c_file(&root, "b.c", "charlie");
        refresh(&mut matcher);
        assert!(used(&bravo, CACHE_REVISION).unwrap() >= now);
        assert_eq!(used(&alpha, CACHE_REVISION), Some(now - 20 * DAY));
        // Another revision's are not marked by this one.
        assert_eq!(used(&bravo, other), Some(now - 20 * DAY));

        // Statements that were used recently are not marked again.
        sql(&format!(
            "UPDATE extracts SET used = {} WHERE key = x'{}';",
            now - 10 * DAY,
            hex(&bravo)
        ));
        sql(&due);
        write_c_file(&root, "c.c", "delta");
        refresh(&mut matcher);
        assert_eq!(used(&bravo, CACHE_REVISION), Some(now - 10 * DAY));

        // After a month, this revision's statements that no file has are removed, but not
        // another revision's.
        sql(&format!(
            "UPDATE extracts SET used = {} WHERE key = x'{}';",
            now - 31 * DAY,
            hex(&alpha)
        ));
        sql(&due);
        write_c_file(&root, "d.c", "echo");
        refresh(&mut matcher);
        assert_eq!(used(&alpha, CACHE_REVISION), None);
        assert_eq!(used(&alpha, other), Some(now - 31 * DAY));

        // Another revision's are removed after three months, whether a file has them or not.
        sql(&format!(
            "UPDATE extracts SET used = {} WHERE revision = {other};",
            now - 91 * DAY
        ));
        // It's only done once a day for each revision, even if another one is due.
        sql(&format!(
            "UPDATE meta SET value = 0 WHERE key = 'last_gc:{other}';"
        ));
        write_c_file(&root, "e.c", "foxtrot");
        refresh(&mut matcher);
        assert_eq!(used(&bravo, other), Some(now - 91 * DAY));
        sql(&due);
        write_c_file(&root, "f.c", "golf");
        refresh(&mut matcher);
        let kept = keys(&cached_extracts(&cache, &root));
        assert!(kept.iter().all(|(_, revision)| *revision == CACHE_REVISION));
        assert!(kept.contains(&(bravo.clone(), CACHE_REVISION)));
    }

    /// The databases that were not used for a while are removed, along with the files of the
    /// caches from before, but not the ones in use.
    #[test]
    fn test_cache_sweep() {
        let temp_dir = tempfile::tempdir().unwrap();
        let cache = Cache {
            location: temp_dir.path().to_path_buf(),
        };
        let now = SystemTime::now();
        let old = now - cache_db::ENTRY_MAX_AGE - Duration::from_secs(60);
        for (name, mtime) in [
            ("old.db", old),
            ("old.db-wal", now),
            ("new.db", now - Duration::from_secs(60)),
            ("cache.0123abcd", now),
            (".tmpAbCd.tmp", old),
            (".tmpEfGh.tmp", now),
            ("other", old),
        ] {
            let path = temp_dir.path().join(name);
            fs::write(&path, "").unwrap();
            set_mtime(&path, mtime);
        }
        cache.sweep(now);
        let mut left: Vec<String> = fs::read_dir(temp_dir.path())
            .unwrap()
            .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
            .collect();
        left.sort();
        assert_eq!(left, [".tmpEfGh.tmp", "new.db", "other"]);
    }

    /// Loading a database marks it as used, so it isn't swept away while it's still used.
    #[test]
    fn test_cache_load_marks_used() {
        let temp_dir = tempfile::tempdir().unwrap();
        let root = temp_dir.path().join("src");
        write_c_file(&root, "a.c", "alpha");
        let cache = Cache {
            location: temp_dir.path().join("cache"),
        };
        let tracker = ProgressTracker::new();
        let mut matcher = LogMatcher::new();
        matcher.add_root(&root).unwrap();
        matcher.refresh(Some(&cache), &tracker);
        matcher.cache_to(&cache, &tracker).unwrap();
        let db_path = cache.entry_path(&root);
        let old = SystemTime::now() - Duration::from_secs(100 * 24 * 60 * 60);
        set_mtime(&db_path, old);
        let mut other = LogMatcher::new();
        other.add_root(&root).unwrap();
        assert!(other.load_from_cache(&cache, &tracker).is_empty());
        let modified = fs::metadata(&db_path).unwrap().modified().unwrap();
        assert!(modified > old + Duration::from_secs(60));
    }

    /// A database that broke while a process had the tree loaded is made again, with all of
    /// the tree, the next time it's saved.
    #[test]
    fn test_cache_corrupt_database_is_replaced() {
        let temp_dir = tempfile::tempdir().unwrap();
        let root = temp_dir.path().join("src");
        for index in 0..50 {
            write_c_file(&root, &format!("f{index}.c"), &format!("message {index}"));
        }
        let cache = Cache {
            location: temp_dir.path().join("cache"),
        };
        let tracker = ProgressTracker::new();
        let mut matcher = LogMatcher::new();
        matcher.add_root(&root).unwrap();
        matcher.refresh(Some(&cache), &tracker);
        matcher.cache_to(&cache, &tracker).unwrap();

        let db_path = cache.entry_path(&root);
        let mut contents = fs::read(&db_path).unwrap();
        assert!(contents.len() > 3 * 4096);
        for byte in &mut contents[4096..] {
            *byte = 0x5a;
        }
        fs::write(&db_path, &contents).unwrap();
        let mut broken = LogMatcher::new();
        broken.add_root(&root).unwrap();
        let errors = broken.load_from_cache(&cache, &tracker);
        assert!(errors.iter().any(cache_db::is_corrupt), "{errors:?}");

        write_c_file(&root, "new.c", "new message");
        matcher.refresh(Some(&cache), &tracker);
        matcher.cache_to(&cache, &tracker).unwrap();
        let mut fixed = LogMatcher::new();
        fixed.add_root(&root).unwrap();
        let summary = fixed.refresh(Some(&cache), &tracker);
        assert!(
            summary.cache_errors.is_empty(),
            "{:?}",
            summary.cache_errors
        );
        assert_eq!(summary.changes(), 0);
        assert_eq!(fixed.statements().count(), 51);
    }

    #[test]
    fn test_first_cache_lookup_preserves_scanned_root() {
        let temp_dir = tempfile::tempdir().unwrap();
        let root = temp_dir.path().join("src");
        write_message_tree(&root);
        let cache = Cache {
            location: temp_dir.path().join("cache"),
        };
        let tracker = ProgressTracker::new();
        let mut empty = LogMatcher::new();
        empty.add_root(&root).unwrap();
        empty.cache_to(&cache, &tracker).unwrap();

        let mut matcher = matcher_for(&root);
        let statements = matcher.statements().count();
        assert!(statements > 0);
        let generation = matcher.generation();
        assert!(matcher.load_from_cache(&cache, &tracker).is_empty());
        assert_eq!(matcher.statements().count(), statements);
        assert_eq!(matcher.generation(), generation);
    }

    #[test]
    fn test_unreadable_new_file_changes_generation_once() {
        let temp_dir = tempfile::tempdir().unwrap();
        let path = temp_dir.path().join("new.c");
        fs::write(&path, "").unwrap();
        let tracker = ProgressTracker::new();
        let mut matcher = LogMatcher::new();
        matcher.add_root(temp_dir.path()).unwrap();
        assert!(matcher.discover_sources(&tracker).is_empty());
        assert!(matcher.find_file(Path::new("new.c")).is_none());
        // Remove the file between discovery and extraction to make opening it fail.
        fs::remove_file(&path).unwrap();

        let generation = matcher.generation();
        let summary = matcher.extract_log_statements(&tracker);
        assert_eq!(summary.errors.len(), 1);
        assert_eq!(summary.changes(), 0);
        assert!(matcher.find_file(Path::new("new.c")).is_some());
        assert!(matcher.generation() > generation);

        let generation = matcher.generation();
        assert_eq!(matcher.extract_log_statements(&tracker).errors.len(), 1);
        assert_eq!(matcher.generation(), generation);
    }

    /// Get the totals of the deterministic work reported to the listener so far.
    fn work_totals(listener: &progress::ProgressListener) -> Vec<(u64, String)> {
        let mut retval = Vec::new();
        while let Some(update) = listener.try_next_for(std::time::Duration::from_millis(10)) {
            if let ProgressUpdate::Work(info) = update {
                retval.push((info.total, info.units.clone()));
            }
        }
        retval
    }

    #[test]
    fn test_progress_totals() {
        let temp_dir = tempfile::tempdir().unwrap();
        let root = temp_dir.path().join("src");
        write_message_tree(&root);
        let cache = Cache {
            location: temp_dir.path().join("cache"),
        };
        let mut tracker = ProgressTracker::new();
        let listener = tracker.subscribe();
        let mut matcher = LogMatcher::new();
        matcher.add_root(&root).unwrap();
        let _ = matcher.discover_sources(&tracker);
        matcher.extract_log_statements(&tracker);
        matcher.cache_to(&cache, &tracker).unwrap();
        assert_eq!(
            work_totals(&listener),
            vec![
                (1, "paths".to_string()),
                (3, "files".to_string()),
                (1, "root".to_string())
            ]
        );

        // Loading reports the number of files in the cache.
        let mut matcher = LogMatcher::new();
        matcher.add_root(&root).unwrap();
        assert!(matcher.load_from_cache(&cache, &tracker).is_empty());
        assert_eq!(work_totals(&listener), vec![(3, "files".to_string())]);

        // Only the changed file is counted when extracting.
        let caller_path = root.join("com/example/cc/Caller.java");
        let later = SystemTime::now() + std::time::Duration::from_secs(5);
        File::options()
            .write(true)
            .open(&caller_path)
            .unwrap()
            .set_modified(later)
            .unwrap();
        let _ = matcher.discover_sources(&tracker);
        matcher.extract_log_statements(&tracker);
        assert_eq!(
            work_totals(&listener),
            vec![(1, "paths".to_string()), (1, "files".to_string())]
        );
    }

    #[test]
    fn test_nested_roots_find_statements_once() {
        let temp_dir = tempfile::tempdir().unwrap();
        let project = temp_dir.path().join("project");
        let src = project.join("src");
        write_message_tree(&src);
        let caller = src
            .join("com/example/cc/Caller.java")
            .canonicalize()
            .unwrap();
        let count = |matcher: &LogMatcher| -> usize {
            matcher
                .find_source_file_statements(&caller)
                .iter()
                .map(|stmts| stmts.statements().count())
                .sum()
        };
        let tracker = ProgressTracker::new();

        // The parent added after the child replaces it.
        let mut matcher = LogMatcher::new();
        assert!(matcher.add_root(&src).unwrap().added);
        let summary = matcher.add_root(&project).unwrap();
        assert!(summary.added);
        assert_eq!(summary.replaced, vec![src.canonicalize().unwrap()]);
        // Adding a root again changes nothing.
        assert_eq!(
            matcher.add_root(&project).unwrap(),
            AddRootSummary::default()
        );
        assert!(matcher.discover_sources(&tracker).is_empty());
        matcher.extract_log_statements(&tracker);
        let once = count(&matcher);
        assert!(once > 0);
        assert_eq!(matcher.find_source_file_statements(&caller).len(), 1);
        // A file with statements has its path without walking the tree.
        let found = matcher.find_file(&caller).unwrap();
        assert_eq!(found.path, caller);
        assert!(found.statements().is_some());

        // The child added after the parent is already covered.
        let mut matcher = LogMatcher::new();
        assert!(matcher.add_root(&project).unwrap().added);
        assert!(!matcher.add_root(&src).unwrap().added);
        assert!(matcher.discover_sources(&tracker).is_empty());
        matcher.extract_log_statements(&tracker);
        assert_eq!(count(&matcher), once);
    }

    /// The line number, variables, and prefix of the statement matched to a C message.
    type CMatch = (usize, Vec<(String, String)>, Option<String>);

    /// Match a message and return the line number, variables, and prefix of the statement.
    fn match_c_message(matcher: &LogMatcher, msg: &str) -> Option<CMatch> {
        let log_ref = LogRefBuilder::new().with_body(Some(msg)).build(msg);
        let mapping = matcher.match_log_statement(&log_ref, &LogMatchOptions::default())?;
        let vars = mapping
            .variables
            .into_iter()
            .map(|var| (var.expr, var.value))
            .collect();
        Some((
            mapping.src_ref?.line_no,
            vars,
            mapping.prefix.map(str::to_string),
        ))
    }

    #[test]
    fn test_match_kernel_level_prints_nothing() {
        let temp_dir = tempfile::tempdir().unwrap();
        fs::write(
            temp_dir.path().join("dquot.c"),
            r#"static int __init dquot_init(void)
{
    printk(KERN_NOTICE "VFS: Disk quotas %s\n", __DQUOT_VERSION__);
    return 0;
}
"#,
        )
        .unwrap();
        let matcher = matcher_for(temp_dir.path());
        let patterns: Vec<String> = matcher
            .statements()
            .map(|stmt| stmt.pattern().as_str().to_string())
            .collect();
        assert_eq!(patterns, vec![r"(?s)^VFS: Disk quotas (.*?)\s*$"]);
        let version = vec![("__DQUOT_VERSION__".to_string(), "dquot_6.6.0".to_string())];
        assert_eq!(
            match_c_message(&matcher, "VFS: Disk quotas dquot_6.6.0"),
            Some((3, version.clone(), None))
        );
        // The level is not a placeholder, so it does not take the text in front of the message,
        // like the timestamp from dmesg, which is found as a prefix instead.
        assert_eq!(
            match_c_message(&matcher, "[    0.160216] VFS: Disk quotas dquot_6.6.0"),
            Some((3, version, Some("[    0.160216]".to_string())))
        );
    }

    /// A level that came from a macro in another file follows the macro when it changes, since
    /// pruning starts again from the level that was extracted.
    #[test]
    fn test_macro_level_follows_changed_macro() {
        let temp_dir = tempfile::tempdir().unwrap();
        let header = temp_dir.path().join("print.h");
        fs::write(
            &header,
            "#define DRV_MSG(fmt, ...) printk(KERN_ALERT fmt, ##__VA_ARGS__)\n",
        )
        .unwrap();
        fs::write(
            temp_dir.path().join("drv.c"),
            "void f(int x)\n{\n    DRV_MSG(\"on fire %d\\n\", x);\n}\n",
        )
        .unwrap();
        let tracker = ProgressTracker::new();
        let mut matcher = LogMatcher::new();
        matcher.add_root(temp_dir.path()).unwrap();
        let level = |matcher: &LogMatcher| {
            matcher
                .statements()
                .find(|stmt| stmt.text.contains("on fire"))
                .map(|stmt| stmt.level)
        };
        assert!(matcher.refresh(None, &tracker).extract.errors.is_empty());
        assert_eq!(level(&matcher), Some(LogLevel::Fatal));

        fs::write(
            &header,
            "#define DRV_MSG(fmt, ...) printk(KERN_WARNING fmt, ##__VA_ARGS__)\n",
        )
        .unwrap();
        assert!(matcher.refresh(None, &tracker).changes() > 0);
        assert_eq!(level(&matcher), Some(LogLevel::Warn));
    }

    #[test]
    fn test_macro_levels_other_language() {
        let temp_dir = tempfile::tempdir().unwrap();
        for (name, src) in [
            (
                "a.h",
                "#define append(fmt, ...) log_error(\"native \" fmt, ##__VA_ARGS__)\n",
            ),
            (
                "a.c",
                "void f(int x)\n{\n    append(\"from c %d\", x);\n}\n",
            ),
            (
                "A.java",
                "class A {\n  void f(StringBuilder sb) {\n    sb.append(\"from java\");\n  }\n}\n",
            ),
        ] {
            fs::write(temp_dir.path().join(name), src).unwrap();
        }
        let matcher = matcher_for(temp_dir.path());
        let found: BTreeMap<String, (LogLevel, MessageCategory)> = matcher
            .statements()
            .map(|stmt| (stmt.text.clone(), (stmt.level, stmt.category)))
            .collect();
        assert_eq!(
            found.get(r#""from c %d""#),
            Some(&(LogLevel::Error, MessageCategory::Log))
        );
        // The macro has the same name, but is only for C and C++.
        assert_eq!(
            found.get(r#""from java""#),
            Some(&(LogLevel::Unknown, MessageCategory::Other))
        );
    }

    #[test]
    fn test_macro_levels() {
        let temp_dir = tempfile::tempdir().unwrap();
        fs::write(
            temp_dir.path().join("print.h"),
            r#"#define DRM_DEBUG_KMS(fmt, ...) __drm_dbg(DRM_UT_KMS, fmt, ##__VA_ARGS__)
#define MY_ALERT(fmt, ...) printk(KERN_ALERT fmt, ##__VA_ARGS__)
#define LUA_FAIL(fmt, ...) luaL_error(L, fmt, ##__VA_ARGS__)
#ifdef DYNAMIC
#define net_dbg(dev, fmt, ...) dynamic_net_dbg(dev, fmt, ##__VA_ARGS__)
#else
#define net_dbg(dev, fmt, ...) net_printk(KERN_DEBUG, dev, fmt, ##__VA_ARGS__)
#endif
#define vv_err(dev, fmt, ...) vv_printk(KERN_ERR, dev, fmt, ##__VA_ARGS__)
#define vv_dbg(level, dev, fmt, ...) do { if (level) vv_printk(KERN_DEBUG, dev, fmt); } while (0)
"#,
        )
        .unwrap();
        fs::write(
            temp_dir.path().join("drv.c"),
            r#"void f(struct drm_device *dev, int x)
{
    DRM_DEBUG_KMS("mode %d\n", x);
    MY_ALERT("on fire %d\n", x);
    drm_err(dev, "bad mode %d\n", x);
    LUA_FAIL("lua %d", x);
    net_dbg(dev, "net %d\n", x);
    vv_err(dev, "vv failed %d\n", x);
    vv_dbg(1, dev, "vv state %d\n", x);
}
"#,
        )
        .unwrap();
        let matcher = matcher_for(temp_dir.path());
        let found: BTreeMap<String, (LogLevel, MessageCategory)> = matcher
            .statements()
            .map(|stmt| (stmt.text.clone(), (stmt.level, stmt.category)))
            .collect();
        let level_of = |text: &str| found.get(text).copied();
        // The level comes from the call that the macro makes, which is in a family of
        // logging calls, since `drm_err` has another level.
        assert_eq!(
            level_of(r#""mode %d\n""#),
            Some((LogLevel::Debug, MessageCategory::Log))
        );
        // The level comes from an argument of the call that the macro makes.
        assert_eq!(
            level_of(r#""on fire %d\n""#),
            Some((LogLevel::Fatal, MessageCategory::Log))
        );
        // The family of the call that the macro makes has only one level, so it is not
        // logging, like it would not be if `luaL_error` were called directly.
        assert_eq!(
            level_of(r#""lua %d""#),
            Some((LogLevel::Unknown, MessageCategory::Other))
        );
        // One of the definitions passes a level, so the macro is logging, even though the
        // other one calls something that is not known to be.
        assert_eq!(
            level_of(r#""net %d\n""#),
            Some((LogLevel::Debug, MessageCategory::Log))
        );
        // `vv_err` is logging since it passes a level, and still counts in the `vv` family,
        // so `vv_dbg`, which is not a wrapper, keeps the level from its name.
        assert_eq!(
            level_of(r#""vv failed %d\n""#),
            Some((LogLevel::Error, MessageCategory::Log))
        );
        assert_eq!(
            level_of(r#""vv state %d\n""#),
            Some((LogLevel::Debug, MessageCategory::Log))
        );
    }

    #[test]
    fn test_string_macros() {
        let temp_dir = tempfile::tempdir().unwrap();
        fs::write(
            temp_dir.path().join("modes.h"),
            r#"#define DRM_MODE_FMT    "\"%s\": %d %d 0x%x"
#define WRAPPED_FMT "<" DRM_MODE_FMT ">"
"#,
        )
        .unwrap();
        fs::write(
            temp_dir.path().join("modes.c"),
            r#"void show(struct drm_display_mode *mode, int a)
{
    printk(KERN_INFO "Modeline " DRM_MODE_FMT "\n", DRM_MODE_ARG(mode));
    printk(KERN_INFO "nested " WRAPPED_FMT " done\n", DRM_MODE_ARG(mode));
    printk(KERN_INFO "unknown " UNKNOWN_FMT " %d\n", a);
}
"#,
        )
        .unwrap();
        let matcher = matcher_for(temp_dir.path());
        let matched = |msg: &str| {
            let log_ref = LogRefBuilder::new().with_body(Some(msg)).build(msg);
            matcher
                .match_log_statement(&log_ref, &LogMatchOptions::default())
                .and_then(|mapping| {
                    let values: Vec<String> =
                        mapping.variables.into_iter().map(|var| var.value).collect();
                    let src_ref = mapping.src_ref?;
                    Some((
                        src_ref.line_no,
                        src_ref.pattern().as_str().to_string(),
                        values,
                    ))
                })
        };
        // The macro's conversions take the call's arguments, so the values are found.
        assert_eq!(
            matched(r#"Modeline "1360x768": 60 85500 0x48"#),
            Some((
                3,
                r#"(?s)^Modeline "(.*)": (.*) (.*) 0x(.*?)\s*$"#.to_string(),
                vec!["1360x768", "60", "85500", "48"]
                    .into_iter()
                    .map(String::from)
                    .collect()
            ))
        );
        // A string macro can be built from another one.
        assert_eq!(
            matched(r#"nested <"640x480": 60 25175 0x40> done"#).map(|(line, ..)| line),
            Some(4)
        );
        // A message from another version of the macro still matches the statement as it is.
        assert_eq!(
            matched(r#"Modeline 56:"1360x768" 60 85500 0x48"#)
                .map(|(line, pattern, _)| (line, pattern)),
            Some((3, r#"(?s)^Modeline (.*?)\s*$"#.to_string()))
        );
        // An unknown macro is not a string that could be put in, so the statement is as is.
        assert_eq!(
            matched("unknown FOO 3").map(|(line, pattern, _)| (line, pattern)),
            Some((5, r#"(?s)^unknown (.*) (.*?)\s*$"#.to_string()))
        );
    }

    #[test]
    fn test_mapping_explains_message() {
        let temp_dir = tempfile::tempdir().unwrap();
        fs::write(
            temp_dir.path().join("dev.c"),
            r#"void show(struct device *dev, const char *a, const char *b, int n)
{
    printk(KERN_ERR "%s: Power %s\n", a, b);
    printk(KERN_INFO "New USB device found, idVendor=%04x\n", n);
}
"#,
        )
        .unwrap();
        let matcher = matcher_for(temp_dir.path());
        let explains = |msg: &str| {
            let log_ref = LogRefBuilder::new().with_body(Some(msg)).build(msg);
            matcher
                .match_log_statement(&log_ref, &LogMatchOptions::default())
                .filter(|mapping| mapping.src_ref.is_some())
                .map(|mapping| (mapping.src_ref.unwrap().line_no, mapping.explains_message()))
        };
        // A statement that is almost all placeholders matches, but explains little.
        assert_eq!(
            explains("ACPI: Power Resource [C230] (off)"),
            Some((3, false))
        );
        assert_eq!(
            explains("New USB device found, idVendor=1d6b"),
            Some((4, true))
        );
        // The prefix that no statement produced does not count against the statement.
        assert_eq!(
            explains("usb usb1: New USB device found, idVendor=1d6b"),
            Some((4, true))
        );
    }

    #[test]
    fn test_match_values_fit_kinds() {
        let temp_dir = tempfile::tempdir().unwrap();
        fs::write(
            temp_dir.path().join("fb.c"),
            r#"void show(int w, int h)
{
    printk(KERN_INFO "%d by %d\n", w, h);
}
"#,
        )
        .unwrap();
        let matcher = matcher_for(temp_dir.path());
        assert_eq!(
            match_c_message(&matcher, "1024 by 768"),
            Some((
                3,
                vec![
                    ("w".to_string(), "1024".to_string()),
                    ("h".to_string(), "768".to_string())
                ],
                None
            ))
        );
        // The pattern matches any text with ` by ` in it, but the values are not numbers.
        assert_eq!(match_c_message(&matcher, "Written by Linus Torvalds"), None);
    }

    /// A `{:02x}` in C++ or Rust can print more than one number, like the elements of a list.
    #[test]
    fn test_match_element_specs() {
        let temp_dir = tempfile::tempdir().unwrap();
        fs::write(
            temp_dir.path().join("dump.cpp"),
            r#"void dump(const std::vector<int> &v, int n)
{
    spdlog::info("payload bytes: {:02x}", fmt::join(v, " "));
    spdlog::info("item ids {:d} done", fmt::join(v, ", "));
    spdlog::info("{:d} by {:d}", n, n);
    spdlog::info("ratios {:.2e}", fmt::join(v, ", "));
}
"#,
        )
        .unwrap();
        fs::write(
            temp_dir.path().join("session.rs"),
            r#"fn open(id: Uuid) {
    info!("session id {:x} opened", id);
}
"#,
        )
        .unwrap();
        let matcher = matcher_for(temp_dir.path());
        let value_of = |msg: &str| {
            match_c_message(&matcher, msg)
                .map(|(line_no, vars, _)| (line_no, vars.into_iter().map(|var| var.1).join("|")))
        };
        let found = |line_no: usize, value: &str| Some((line_no, value.to_string()));
        assert_eq!(value_of("payload bytes: 0a"), found(3, "0a"));
        assert_eq!(value_of("payload bytes: 0a 0b ff"), found(3, "0a 0b ff"));
        assert_eq!(value_of("item ids 1, -2, 3 done"), found(4, "1, -2, 3"));
        assert_eq!(
            value_of("ratios 1.50e-01, 2.00e+00"),
            found(6, "1.50e-01, 2.00e+00")
        );
        let id = "67e55044-10b1-426f-9247-bb680e5fe0c8";
        assert_eq!(value_of(&format!("session id {id} opened")), found(2, id));
        // Words are still not numbers.
        assert_eq!(value_of("Written by Linus Torvalds"), None);
        assert_eq!(value_of("item ids are all done"), None);
    }

    #[test]
    fn test_match_explains_rest_of_message() {
        let temp_dir = tempfile::tempdir().unwrap();
        fs::write(
            temp_dir.path().join("hub.rs"),
            r#"fn announce(dev: &str, mfr: u32) {
    warn!("{}: New {}", dev, mfr);
    info!("New USB device strings: Mfr={}", mfr);
}
"#,
        )
        .unwrap();
        let matcher = matcher_for(temp_dir.path());
        let matched = |msg: &str| {
            let log_ref = LogRefBuilder::new().with_body(Some(msg)).build(msg);
            matcher
                .match_log_statement(&log_ref, &LogMatchOptions::default())
                .and_then(|mapping| {
                    let vars: Vec<(String, String)> = mapping
                        .variables
                        .into_iter()
                        .map(|var| (var.expr, var.value))
                        .collect();
                    mapping.src_ref.map(|src_ref| (src_ref.line_no, vars))
                })
        };

        // A generic statement matches all of the line, but most of it is explained by the
        // statement for the text after the device name, whose values are taken from that text.
        assert_eq!(
            matched("usb 1-5: New USB device strings: Mfr=3"),
            Some((3, vec![("mfr".to_string(), "3".to_string())]))
        );
        // A line that is mostly explained by a generic statement keeps it.
        assert_eq!(
            matched("usb 1-5: New 3"),
            Some((
                2,
                vec![
                    ("dev".to_string(), "usb 1-5".to_string()),
                    ("mfr".to_string(), "3".to_string())
                ]
            ))
        );
    }

    #[test]
    fn test_match_long_values_explain_message() {
        let temp_dir = tempfile::tempdir().unwrap();
        fs::write(
            temp_dir.path().join("finish.rs"),
            r#"fn finish(state: &str, id: &str, ruuid: &str) {
    info!("Setting FINISH state: {} for {} [ruuid={}]", state, id, ruuid);
    info!("Extracting {} into {}", state, id);
}
"#,
        )
        .unwrap();
        let matcher = matcher_for(temp_dir.path());
        let mapping_of = |msg: &'static str| {
            let log_ref = LogRefBuilder::new().with_body(Some(msg)).build(msg);
            matcher
                .match_log_statement(&log_ref, &LogMatchOptions::default())
                .unwrap()
        };

        // Most of the text is the ids, but they're one value each: the statement explains the
        // message, so the other readings aren't tried, and the variables are the same.
        let ids = mapping_of(
            "Setting FINISH state: Completed for 91abf042-7111-472d-921d-1c456ec25d0b \
             [ruuid=5ca3aeb82cf68b11a34c90f9_e2f7885e-8f77-40b4-a8f2-c3313478a343]",
        );
        assert!(ids.explains_message());
        assert_eq!(ids.src_ref.unwrap().line_no, 2);
        assert_eq!(
            ids.variables
                .iter()
                .map(|var| (var.expr.as_str(), var.value.as_str()))
                .collect::<Vec<_>>(),
            vec![
                ("state", "Completed"),
                ("id", "91abf042-7111-472d-921d-1c456ec25d0b"),
                (
                    "ruuid",
                    "5ca3aeb82cf68b11a34c90f9_e2f7885e-8f77-40b4-a8f2-c3313478a343"
                ),
            ]
        );
        // The whitespace before the last value is between text too, when nothing follows it.
        let ends = mapping_of(
            "Extracting workday-1-main36611.jar into \
             /opt/snaplogic/run/jcc/classes/sidekick/workday-snap-1-main36611.zip/W/535115f1",
        );
        assert!(ends.explains_message());
        assert_eq!(ends.src_ref.unwrap().line_no, 3);
        // A value with words in it counts in full: it could be another statement's text.
        let words = mapping_of(
            "Setting FINISH state: Completed for the pipeline that failed while uploading its \
             results to the server [ruuid=5ca3]",
        );
        assert!(!words.explains_message());
    }

    #[test]
    fn test_match_explains_rest_of_long_message() {
        let temp_dir = tempfile::tempdir().unwrap();
        fs::write(
            temp_dir.path().join("dump.rs"),
            r#"fn dump(dev: &str, mfr: &str, count: u32, when: &str) {
    warn!("{}: {}", dev, mfr);
    info!("New USB device strings: Mfr={}", mfr);
    info!("Dump of {} threads at {}", count, when);
}
"#,
        )
        .unwrap();
        let matcher = matcher_for(temp_dir.path());
        let matched = |msg: &str| {
            let log_ref = LogRefBuilder::new().with_body(Some(msg)).build(msg);
            let mapping = matcher
                .match_log_statement(&log_ref, &LogMatchOptions::default())
                .unwrap();
            let vars: Vec<(String, String)> = mapping
                .variables
                .into_iter()
                .map(|var| (var.expr, var.value))
                .collect();
            (mapping.src_ref.unwrap().line_no, vars)
        };

        // A statement that matches all of a long message is still found, though only its
        // start is read for a prefix or a chain.
        let threads = "\"main\": running\n\"worker-1\": waiting\n".repeat(50);
        let when = format!("noon\n\n{threads}");
        assert_eq!(
            matched(&format!("Dump of 100 threads at {when}")),
            (
                4,
                vec![
                    ("count".to_string(), "100".to_string()),
                    ("when".to_string(), when)
                ]
            )
        );
        // Only the start of the line is read, but the statement after the prefix produced the
        // rest too, so its values are taken from all of it.
        let mfr = "3".repeat(2 * message_source::MAX_LOG_HEAD_LEN);
        assert_eq!(
            matched(&format!("usb 1-5: New USB device strings: Mfr={mfr}")),
            (3, vec![("mfr".to_string(), mfr.clone())])
        );
        // The head of a long message is cut at a line break, without the '\r' of a CRLF.
        let lines = "more\r\n".repeat(400);
        assert_eq!(
            matched(&format!(
                "usb 1-5: New USB device strings: Mfr=3\r\n{lines}"
            )),
            (
                3,
                vec![(
                    "mfr".to_string(),
                    format!("3\r\n{lines}").trim_end().to_string()
                )]
            )
        );
    }

    #[test]
    fn test_match_prefixed_multi_line_message() {
        let temp_dir = tempfile::tempdir().unwrap();
        fs::write(
            temp_dir.path().join("multi.rs"),
            r#"fn multi(dev: &str, mfr: &str, count: u32) {
    warn!("{}: {}", dev, mfr);
    info!("Line one\nLine two {}", count);
}
"#,
        )
        .unwrap();
        let matcher = matcher_for(temp_dir.path());
        let msg = "usb 1-5: Line one\nLine two 42";
        let log_ref = LogRefBuilder::new().with_body(Some(msg)).build(msg);
        let mapping = matcher
            .match_log_statement(&log_ref, &LogMatchOptions::default())
            .unwrap();
        assert_eq!(mapping.src_ref.unwrap().line_no, 3);
        assert_eq!(mapping.variables[0].value, "42");
    }

    #[test]
    fn test_match_explains_rest_of_message_keeps_evidence() {
        let temp_dir = tempfile::tempdir().unwrap();
        fs::write(
            temp_dir.path().join("disk.rs"),
            r#"fn check(dev: &str, ctl: &str) -> String {
    warn!("Got {} from {}", dev, ctl);
    let err = format!("disk failure on {}", dev);
    let chained = format!("Controller {} reset", ctl);
    warn!("Got {} from {}", dev, ctl);
    err
}
"#,
        )
        .unwrap();
        let matcher = matcher_for(temp_dir.path());
        let matched_with = |msg: &str, lineno: Option<usize>, fallback: bool| {
            let log_ref = LogRefBuilder::new()
                .with_body(Some(msg))
                .with_lineno(lineno)
                .build(msg);
            let options = LogMatchOptions {
                fallback,
                ..LogMatchOptions::default()
            };
            let mapping = matcher.match_log_statement(&log_ref, &options)?;
            Some((
                mapping.src_ref.unwrap().line_no,
                mapping.prefix.map(str::to_string),
            ))
        };
        let matched = |msg: &str, lineno: Option<usize>| matched_with(msg, lineno, false).unwrap();
        // The values of the line are explained by other statements, but the reading of all of
        // it does not change which of the statements that match all of it is the best.
        let msg = "Got disk failure on sda1 from controller zero";
        assert_eq!(matched(msg, Some(5)), (5, None));
        assert_eq!(matched(msg, Some(2)), (2, None));
        // The text in front of a chain of messages is not from any statement.  The chain is
        // from formatted messages, not a logging call, so it is only used with the fallback.
        let chain = "usb 1-5: disk failure on sda1: Controller one reset";
        assert_eq!(
            matched_with(chain, None, true),
            Some((3, Some("usb 1-5".to_string())))
        );
        assert_eq!(matched_with(chain, None, false), None);
    }

    #[test]
    fn test_match_through_call_chain() {
        let temp_dir = tempfile::tempdir().unwrap();
        fs::write(
            temp_dir.path().join("hub.c"),
            r#"static void show_string(int dev, const char *id, const char *value)
{
    syslog(LOG_INFO, "%s: %s\n", id, value);
}

static void announce(int dev, const char *product)
{
    show_string(dev, "Product", product);
    show_string(dev, "Manufacturer", product);
}
"#,
        )
        .unwrap();
        let matcher = matcher_for(temp_dir.path());
        let msg = "usb 1-5: Product: USB2.0 HUB";
        let log_ref = LogRefBuilder::new().with_body(Some(msg)).build(msg);
        let mapping = matcher
            .match_log_statement(&log_ref, &LogMatchOptions::default())
            .unwrap();
        let src_ref = mapping.src_ref.unwrap();
        // The call that has the text, then the statement that printed it.
        assert_eq!(src_ref.line_no, 8);
        let chain: Vec<(usize, &str, &str, &str)> = src_ref
            .call_chain
            .iter()
            .map(|frame| {
                (
                    frame.line_number,
                    frame.call_name.as_str(),
                    frame.parameter.as_str(),
                    frame.text.as_str(),
                )
            })
            .collect();
        assert_eq!(chain, vec![(3, "syslog", "id", "\"%s: %s\\n\"")]);
        // The value is for the expression in the call, not the parameter.
        let vars: Vec<(&str, &str)> = mapping
            .variables
            .iter()
            .map(|var| (var.expr.as_str(), var.value.as_str()))
            .collect();
        assert_eq!(vars, vec![("product", "USB2.0 HUB")]);
        assert_eq!(mapping.prefix, Some("usb 1-5"));

        // The derived statements are only used for matching.
        assert_eq!(
            matcher
                .statements()
                .filter(|stmt| !stmt.call_chain.is_empty())
                .count(),
            0
        );
        // A message from the statement without the call is still matched to it as is, when it
        // has the file name, since `"%s: %s"` could be from anywhere, see `can_match()`.
        let msg = "Serial: 1234";
        let log_ref = LogRefBuilder::new().with_body(Some(msg)).build(msg);
        assert!(matcher.match_statement(&log_ref, false).is_none());
        let log_ref = LogRefBuilder::new()
            .with_file(Some("hub.c"))
            .with_body(Some(msg))
            .build(msg);
        let src_ref = matcher
            .match_log_statement(&log_ref, &LogMatchOptions::default())
            .and_then(|mapping| mapping.src_ref)
            .unwrap();
        assert_eq!(src_ref.line_no, 3);
        assert!(src_ref.call_chain.is_empty());
    }

    /// A known gap, so remove the `should_panic` when it is fixed.  The Linux kernel logs values
    /// joined with only punctuation, and when the label is not a literal in the calls of the
    /// function, unlike in [`test_match_through_call_chain`], there is no text to go by.
    /// These matched until `can_match()` started to need a letter or a digit, or the file name,
    /// since the same format also matched every message with a `: ` from code that is not in the
    /// tree, like the ones in [`test_punctuation_needs_file_name`], which should stay unmatched.
    #[test]
    #[should_panic(expected = "assertion `left == right` failed")]
    fn test_match_linux_punctuation_format_xfail() {
        let temp_dir = tempfile::tempdir().unwrap();
        fs::write(
            temp_dir.path().join("hub.c"),
            r#"static void show_string(struct usb_device *udev, char *id, char *string)
{
	printk(KERN_INFO "%s: %s\n", id, string);
}

static void show_all(struct usb_device *udev, struct usb_string *str)
{
	show_string(udev, str->id, str->s);
}
"#,
        )
        .unwrap();
        let matcher = matcher_for(temp_dir.path());
        let lines: Vec<Option<usize>> = ["Serial: 1234", "usb 1-5: Serial: 1234"]
            .iter()
            .map(|msg| {
                let log_ref = LogRefBuilder::new().with_body(Some(msg)).build(msg);
                matcher
                    .match_statement(&log_ref, false)
                    .and_then(|found| matcher.statement(found.id))
                    .map(|src_ref| src_ref.line_no)
            })
            .collect();
        assert_eq!(lines, vec![Some(3), Some(3)]);
    }

    #[test]
    fn test_match_linux_dev_info_prefix() {
        let temp_dir = tempfile::tempdir().unwrap();
        // From drivers/usb/core/hub.c in the Linux kernel.  The functions after the ones that
        // announce a device have the other levels of the `dev_` calls, so they are recognized as
        // logging, like in the whole kernel.
        fs::write(
            temp_dir.path().join("hub.c"),
            r#"static void show_string(struct usb_device *udev, char *id, char *string)
{
	if (!string)
		return;
	dev_info(&udev->dev, "%s: %s\n", id, string);
}

static void announce_device_ids(struct usb_device *udev)
{
	u16 bcdDevice = le16_to_cpu(udev->descriptor.bcdDevice);

	dev_info(&udev->dev,
		"New USB device found: idVendor=%04x, idProduct=%04x, bcdDevice=%x.%02x\n",
		le16_to_cpu(udev->descriptor.idVendor),
		le16_to_cpu(udev->descriptor.idProduct),
		bcdDevice >> 8, bcdDevice & 0xff);
}

static void announce_device_strings(struct usb_device *udev)
{
	dev_info(&udev->dev,
		"New USB device strings: Mfr=%d, Product=%d, SerialNumber=%d\n",
		udev->descriptor.iManufacturer,
		udev->descriptor.iProduct,
		udev->descriptor.iSerialNumber);
	show_string(udev, "Product", udev->product);
	show_string(udev, "Manufacturer", udev->manufacturer);
	show_string(udev, "SerialNumber", udev->serial);
}

static int hub_port_disable(struct usb_hub *hub, int port1, int set_state)
{
	struct usb_port *port_dev = hub->ports[port1 - 1];
	struct usb_device *hdev = hub->hdev;
	int ret = 0;

	if (!hub->error) {
		if (hub_is_superspeed(hub->hdev)) {
			hub_usb3_port_prepare_disable(hub, port_dev);
			ret = hub_set_port_link_state(hub, port_dev->portnum,
						      USB_SS_PORT_LS_U3);
		} else {
			ret = usb_clear_port_feature(hdev, port1,
					USB_PORT_FEAT_ENABLE);
		}
	}
	if (port_dev->child && set_state)
		usb_set_device_state(port_dev->child, USB_STATE_NOTATTACHED);
	if (ret && ret != -ENODEV)
		dev_err(&port_dev->dev, "cannot disable (err = %d)\n", ret);
	return ret;
}

static int usb_set_device_initiated_lpm(struct usb_device *udev,
		enum usb3_link_state state, bool enable)
{
	int ret;
	int feature;

	switch (state) {
	case USB3_LPM_U1:
		feature = USB_DEVICE_U1_ENABLE;
		break;
	case USB3_LPM_U2:
		feature = USB_DEVICE_U2_ENABLE;
		break;
	default:
		dev_warn(&udev->dev, "%s: Can't %s non-U1 or U2 state.\n",
				__func__, str_enable_disable(enable));
		return -EINVAL;
	}

	if (udev->state != USB_STATE_CONFIGURED) {
		dev_dbg(&udev->dev, "%s: Can't %s %s state "
				"for unconfigured device.\n",
				__func__, str_enable_disable(enable),
				usb3_lpm_names[state]);
		return -EINVAL;
	}

	if (enable) {
		/*
		 * Now send the control transfer to enable device-initiated LPM
		 * for either U1 or U2.
		 */
		ret = usb_control_msg(udev, usb_sndctrlpipe(udev, 0),
				USB_REQ_SET_FEATURE,
				USB_RECIP_DEVICE,
				feature,
				0, NULL, 0,
				USB_CTRL_SET_TIMEOUT);
	} else {
		ret = usb_control_msg(udev, usb_sndctrlpipe(udev, 0),
				USB_REQ_CLEAR_FEATURE,
				USB_RECIP_DEVICE,
				feature,
				0, NULL, 0,
				USB_CTRL_SET_TIMEOUT);
	}
	if (ret < 0) {
		dev_warn(&udev->dev, "%s of device-initiated %s failed.\n",
			 str_enable_disable(enable), usb3_lpm_names[state]);
		return -EBUSY;
	}
	return 0;
}
"#,
        )
        .unwrap();
        let matcher = matcher_for(temp_dir.path());
        let matched = |msg: &str| {
            let log_ref = LogRefBuilder::new().with_body(Some(msg)).build(msg);
            let mapping = matcher
                .match_log_statement(&log_ref, &LogMatchOptions::default())
                .unwrap();
            let vars: Vec<(String, String)> = mapping
                .variables
                .iter()
                .map(|var| (var.expr.clone(), var.value.clone()))
                .collect();
            (
                mapping.src_ref.unwrap().line_no,
                vars,
                mapping.prefix.map(str::to_string),
            )
        };
        let vars = |pairs: &[(&str, &str)]| -> Vec<(String, String)> {
            pairs
                .iter()
                .map(|(expr, value)| (expr.to_string(), value.to_string()))
                .collect()
        };

        // The device name that `dev_info()` adds is not in the format string, so it is the
        // prefix, and the values are taken from the text after it.
        assert_eq!(
            matched(
                "usb 1-5: New USB device found: idVendor=05e3, idProduct=0610, bcdDevice=60.60"
            ),
            (
                13,
                vars(&[
                    ("le16_to_cpu(udev->descriptor.idVendor)", "05e3"),
                    ("le16_to_cpu(udev->descriptor.idProduct)", "0610"),
                    ("bcdDevice >> 8", "60"),
                    ("bcdDevice & 0xff", "60"),
                ]),
                Some("usb 1-5".to_string())
            )
        );
        assert_eq!(
            matched("usb 1-5: New USB device strings: Mfr=0, Product=1, SerialNumber=0"),
            (
                22,
                vars(&[
                    ("udev->descriptor.iManufacturer", "0"),
                    ("udev->descriptor.iProduct", "1"),
                    ("udev->descriptor.iSerialNumber", "0"),
                ]),
                Some("usb 1-5".to_string())
            )
        );
        // Printed by `show_string()`, so it is matched to the call that has the text.
        assert_eq!(
            matched("usb 1-5: Product: USB2.0 Hub"),
            (
                26,
                vars(&[("udev->product", "USB2.0 Hub")]),
                Some("usb 1-5".to_string())
            )
        );
    }

    const PREFIX_SRC: &str = r#"fn work(id: u32, count: u32, path: &str) {
    info!("Started worker {} with {} tasks", id, count);
    info!("open file: {}", path);
}
"#;

    /// The line number, variables, and prefix of the statement matched to a message.
    type PrefixedMatch = (usize, Vec<(String, String)>, Option<String>);

    /// Match the message and return the line number, variables, and prefix of the statement.
    fn match_with_prefix(matcher: &LogMatcher, msg: &str) -> Option<PrefixedMatch> {
        let log_ref = LogRefBuilder::new().with_body(Some(msg)).build(msg);
        let mapping = matcher.match_log_statement(&log_ref, &LogMatchOptions::default())?;
        let vars = mapping
            .variables
            .iter()
            .map(|var| (var.expr.clone(), var.value.clone()))
            .collect();
        Some((
            mapping.src_ref?.line_no,
            vars,
            mapping.prefix.map(str::to_string),
        ))
    }

    #[test]
    fn test_match_prefix_separators() {
        let temp_dir = tempfile::tempdir().unwrap();
        fs::write(temp_dir.path().join("work.rs"), PREFIX_SRC).unwrap();
        let matcher = matcher_for(temp_dir.path());
        let started = |prefix: &str| {
            Some((
                2,
                vec![
                    ("id".to_string(), "3".to_string()),
                    ("count".to_string(), "10".to_string()),
                ],
                Some(prefix.to_string()),
            ))
        };

        // The prefix can end with any punctuation, so the separator does not have to be known.
        // A closing bracket is part of the prefix, but a separator like `|` is not.
        for (msg, prefix) in [
            ("[main] Started worker 3 with 10 tasks", "[main]"),
            ("<12>Started worker 3 with 10 tasks", "<12>"),
            ("svc | Started worker 3 with 10 tasks", "svc"),
            ("host1\tStarted worker 3 with 10 tasks", "host1"),
        ] {
            assert_eq!(match_with_prefix(&matcher, msg), started(prefix), "{msg}");
        }
        // A statement whose text starts after a space between words is a fragment of another
        // message, not the text after a prefix.
        assert_eq!(
            match_with_prefix(&matcher, "Failed to open file: /tmp/x"),
            None
        );
    }

    #[test]
    fn test_match_long_message_partly_explained() {
        let temp_dir = tempfile::tempdir().unwrap();
        fs::write(temp_dir.path().join("work.rs"), PREFIX_SRC).unwrap();
        let matcher = matcher_for(temp_dir.path());
        // Only the head of a long message is read, but a statement that explains the head and
        // not the rest is not used, since its values would be cut off.
        let lines = "more\n".repeat(400);
        for msg in [
            format!("Started worker 3 with 10 tasks\n{lines}"),
            format!("[main] Started worker 3 with 10 tasks\n{lines}"),
        ] {
            assert_eq!(match_with_prefix(&matcher, &msg), None);
        }
    }

    #[test]
    fn test_match_learned_prefix() {
        let temp_dir = tempfile::tempdir().unwrap();
        fs::write(temp_dir.path().join("work.rs"), PREFIX_SRC).unwrap();
        let matcher = matcher_for(temp_dir.path());
        let coll = matcher.roots.values().next().unwrap();
        let learned = |msg: &str| {
            let log_ref = LogRefBuilder::new().with_body(Some(msg)).build(msg);
            coll.learned_match(&log_ref, false)
                .map(|(src_ref, start, _)| (src_ref.line_no, start))
        };
        let separators = || -> Vec<String> {
            coll.learned_prefixes
                .read()
                .unwrap()
                .values()
                .flatten()
                .map(|lp| lp.separator.clone())
                .collect()
        };

        assert_eq!(learned("[pool-2] Started worker 4 with 1 tasks"), None);
        // Found the slow way, and the separator after the prefix is remembered.
        assert_eq!(
            match_with_prefix(&matcher, "[main] Started worker 3 with 10 tasks"),
            Some((
                2,
                vec![
                    ("id".to_string(), "3".to_string()),
                    ("count".to_string(), "10".to_string()),
                ],
                Some("[main]".to_string())
            ))
        );
        assert_eq!(separators(), vec![" ".to_string()]);
        // Another message from the statement, with a different prefix, is found with it, and
        // the result is the same as the slow way.
        assert_eq!(
            learned("[pool-2] Started worker 4 with 1 tasks"),
            Some((2, 9))
        );
        assert_eq!(
            match_with_prefix(&matcher, "[pool-2] Started worker 4 with 1 tasks"),
            Some((
                2,
                vec![
                    ("id".to_string(), "4".to_string()),
                    ("count".to_string(), "1".to_string()),
                ],
                Some("[pool-2]".to_string())
            ))
        );
        // Each place after the separator is tried, not just the first one that the statement
        // matches after.
        assert_eq!(
            learned("dev Started worker [x] Started worker 4 with 1 tasks"),
            Some((2, 23))
        );
        // The prefix still has to end like one.
        assert_eq!(learned("just Started worker 4 with 1 tasks"), None);
        // The statement has to explain enough of the rest of the message.
        assert_eq!(
            learned(
                "[main] Started worker 3 with 10 tasks, and then a whole lot more text after it"
            ),
            None
        );
        assert_eq!(separators(), vec![" ".to_string()]);

        // A change to the statements forgets them, since the statement IDs can change.
        let mut matcher = matcher;
        matcher.rebuild_prefilters();
        let coll = matcher.roots.values().next().unwrap();
        assert!(coll.learned_prefixes.read().unwrap().is_empty());
    }

    #[test]
    fn test_match_through_format_wrappers() {
        let temp_dir = tempfile::tempdir().unwrap();
        let include = temp_dir.path().join("include");
        let drivers = temp_dir.path().join("drivers");
        fs::create_dir_all(&include).unwrap();
        fs::create_dir_all(&drivers).unwrap();
        // The header, which does not parse, has the default `dev_fmt` and a macro that passes
        // the message to a function that prints it with `%pV`.
        fs::write(
            include.join("acpi.h"),
            r#"#ifndef dev_fmt
#define dev_fmt(fmt) fmt
#endif
__printf(3, 4) void acpi_handle_printk(const char *level, void *handle, const char *fmt, ...);
#define acpi_handle_info(handle, fmt, ...) \
	acpi_handle_printk(KERN_INFO, handle, dev_fmt(fmt), ##__VA_ARGS__)
"#,
        )
        .unwrap();
        fs::write(
            drivers.join("utils.c"),
            r#"void acpi_handle_printk(const char *level, void *handle, const char *fmt, ...)
{
	struct va_format vaf;
	const char *path = acpi_handle_path(handle);
	printk("%sACPI: %s: %pV", level, path, &vaf);
}
"#,
        )
        .unwrap();
        // The file with the call defines its own `dev_fmt` as another name for `pr_fmt`.
        fs::write(
            drivers.join("power.c"),
            r#"#define pr_fmt(fmt) "PM: " fmt
#define dev_fmt pr_fmt

static int add_power_resource(void *handle, int count)
{
	acpi_handle_info(handle, "New power resource %d\n", count);
	return 0;
}
"#,
        )
        .unwrap();
        let tracker = ProgressTracker::new();
        let mut matcher = LogMatcher::new();
        matcher.add_root(&include).unwrap();
        matcher.add_root(&drivers).unwrap();
        assert!(matcher.discover_sources(&tracker).is_empty());
        matcher.extract_log_statements(&tracker);

        let msg = "ACPI: \\_SB_.PWRS: PM: New power resource 2";
        let log_ref = LogRefBuilder::new().with_body(Some(msg)).build(msg);
        let mapping = matcher
            .match_log_statement(
                &log_ref,
                &LogMatchOptions {
                    fallback: true,
                    ..LogMatchOptions::default()
                },
            )
            .unwrap();
        let src_ref = mapping.src_ref.unwrap();
        // The call where the message was written, which explains all of the line.
        assert!(src_ref.source_path().ends_with("power.c"));
        assert_eq!(src_ref.line_no, 6);
        assert_eq!(mapping.prefix, None);
        let chain: Vec<(&str, usize, &str)> = src_ref
            .call_chain
            .iter()
            .map(|frame| {
                let file = Path::new(&frame.source_path).file_name().unwrap();
                (
                    file.to_str().unwrap(),
                    frame.line_number,
                    frame.name.as_str(),
                )
            })
            .collect();
        assert_eq!(
            chain,
            vec![
                ("acpi.h", 5, "acpi_handle_info"),
                ("power.c", 1, "pr_fmt"),
                (
                    "utils.c",
                    5,
                    "acpi_handle_printk(const char *level, void *handle, const char *fmt, ...)"
                ),
            ]
        );
        // The level is taken out of the message by printk(), so it is not a value.
        let vars: Vec<(&str, &str)> = mapping
            .variables
            .iter()
            .map(|var| (var.expr.as_str(), var.value.as_str()))
            .collect();
        assert_eq!(vars, vec![("path", "\\_SB_.PWRS"), ("count", "2")]);
    }

    #[test]
    fn test_match_through_macro_wrappers() {
        let temp_dir = tempfile::tempdir().unwrap();
        fs::write(
            temp_dir.path().join("printk.h"),
            r#"#define pr_info(fmt, ...) printk(KERN_INFO pr_fmt(fmt), ##__VA_ARGS__)
"#,
        )
        .unwrap();
        fs::write(
            temp_dir.path().join("a.c"),
            r#"#define pr_fmt(fmt) "alpha: " fmt
#define DBG(fmt) printk(KERN_DEBUG "drv: " fmt)
#define B(fmt) printk(xlate(fmt))
#define A(fmt, ...) B("bee: " fmt)

void start(void)
{
    pr_info("started up\n");
    DBG("probe complete\n");
    A("hello there\n");
}
"#,
        )
        .unwrap();
        // This file does not define `pr_fmt`, and it cannot see the one in `a.c`.
        fs::write(
            temp_dir.path().join("b.c"),
            r#"void ready(void)
{
    pr_info("ready to go\n");
}
"#,
        )
        .unwrap();
        let matcher = matcher_for(temp_dir.path());
        let cache_dir = tempfile::tempdir().unwrap();
        let cache = Cache {
            location: cache_dir.path().join("cache"),
        };
        let tracker = ProgressTracker::new();
        matcher.cache_to(&cache, &tracker).unwrap();
        let mut cached = LogMatcher::new();
        cached.add_root(temp_dir.path()).unwrap();
        let summary = cached.refresh(Some(&cache), &tracker);
        assert!(summary.cache_errors.is_empty());
        assert!(summary.extract.errors.is_empty());
        assert_eq!(summary.changes(), 0);
        let generation = cached.generation();
        assert_eq!(cached.refresh(Some(&cache), &tracker).changes(), 0);
        assert_eq!(cached.generation(), generation);

        let matched = |msg: &str| {
            let log_ref = LogRefBuilder::new().with_body(Some(msg)).build(msg);
            let mapping = matcher
                .match_log_statement(
                    &log_ref,
                    &LogMatchOptions {
                        fallback: true,
                        ..LogMatchOptions::default()
                    },
                )
                .unwrap();
            let src_ref = mapping.src_ref.unwrap();
            let file = Path::new(src_ref.source_path()).file_name().unwrap();
            let chain: Vec<String> = src_ref
                .call_chain
                .iter()
                .map(|frame| frame.name.clone())
                .collect();
            (
                file.to_str().unwrap().to_string(),
                src_ref.line_no,
                chain,
                mapping.prefix.map(str::to_string),
            )
        };

        assert_eq!(
            matched("alpha: started up"),
            (
                "a.c".to_string(),
                8,
                vec!["pr_info".to_string(), "pr_fmt".to_string()],
                None
            )
        );
        // A macro with one parameter that is a single call is followed.
        assert_eq!(
            matched("drv: probe complete"),
            ("a.c".to_string(), 9, vec!["DBG".to_string()], None)
        );
        // `B()` changes the message in a way that is not known, so the text from `A()` is not
        // added either, and the text in front is not from any statement.
        assert_eq!(
            matched("bee: hello there"),
            ("a.c".to_string(), 10, vec![], Some("bee".to_string()))
        );
        assert_eq!(
            matched("alpha: ready to go"),
            ("b.c".to_string(), 3, vec![], Some("alpha".to_string()))
        );
    }

    #[test]
    fn test_best_match_across_roots() {
        let temp_dir = tempfile::tempdir().unwrap();
        let generic = temp_dir.path().join("generic");
        let specific = temp_dir.path().join("specific");
        fs::create_dir_all(&generic).unwrap();
        fs::create_dir_all(&specific).unwrap();
        fs::write(
            generic.join("dock.c"),
            "void dock(const char *msg, int irq) {\n    pr_info(\"%s with IRQ %d\\n\", msg, irq);\n}\n",
        )
        .unwrap();
        fs::write(
            specific.join("aer.c"),
            "void probe(int irq) {\n    pr_info(\"enabled with IRQ %d\\n\", irq);\n}\n",
        )
        .unwrap();
        let tracker = ProgressTracker::new();
        // The order the roots are visited in is not fixed, so try a few matchers, in both
        // orders, to check that the generic statement in one root never wins.
        for attempt in 0..8 {
            let mut matcher = LogMatcher::new();
            if attempt % 2 == 0 {
                matcher.add_root(&generic).unwrap();
                matcher.add_root(&specific).unwrap();
            } else {
                matcher.add_root(&specific).unwrap();
                matcher.add_root(&generic).unwrap();
            }
            assert!(matcher.discover_sources(&tracker).is_empty());
            matcher.extract_log_statements(&tracker);
            let msg = "enabled with IRQ 122";
            let log_ref = LogRefBuilder::new().with_body(Some(msg)).build(msg);
            let src_ref = matcher
                .match_log_statement(
                    &log_ref,
                    &LogMatchOptions {
                        fallback: true,
                        ..LogMatchOptions::default()
                    },
                )
                .and_then(|mapping| mapping.src_ref)
                .unwrap();
            assert!(src_ref.source_path().ends_with("aer.c"));

            // The generic statement is still used when it is the only one that matches.
            let msg = "requested with IRQ 5";
            let log_ref = LogRefBuilder::new().with_body(Some(msg)).build(msg);
            let src_ref = matcher
                .match_log_statement(
                    &log_ref,
                    &LogMatchOptions {
                        fallback: true,
                        ..LogMatchOptions::default()
                    },
                )
                .and_then(|mapping| mapping.src_ref)
                .unwrap();
            assert!(src_ref.source_path().ends_with("dock.c"));
        }
    }

    #[test]
    fn test_message_constants_from_cache() {
        let temp_dir = tempfile::tempdir().unwrap();
        let root = temp_dir.path().join("src");
        write_message_tree(&root);
        let cache = Cache {
            location: temp_dir.path().join("cache"),
        };
        let tracker = ProgressTracker::new();
        matcher_for(&root).cache_to(&cache, &tracker).unwrap();

        let mut matcher = LogMatcher::new();
        matcher.add_root(&root).unwrap();
        assert!(matcher.load_from_cache(&cache, &tracker).is_empty());
        let _ = matcher.discover_sources(&tracker);
        let summary = matcher.extract_log_statements(&tracker);
        assert_eq!(summary.changes(), 0);
        assert_eq!(matcher.statements().count(), 3);
        assert_eq!(
            match_message(&matcher, "Loaded 12 keys"),
            Some((10, vars(&[("port - 1", "12")])))
        );
    }

    const CPP_SOURCE: &str = r#"
    #include <stdio.h>

    int main(int argc, char* argv[]) {
        printf("Hello, %s!", argv[1]);
    }
    "#;

    const CPP_REJECTED_LITERAL_SOURCE: &str = r#"
    void scan(int line) {
        log_debug("scanned %d", line);
    }

    void result(sqlite3_context* ctx) {
        sqlite3_result_text(
            ctx, "", 0, SQLITE_STATIC);
    }
    "#;

    #[test]
    fn test_rejected_literal_args_are_dropped() {
        let code =
            CodeSource::from_string(&PathBuf::from("in-mem.cc"), CPP_REJECTED_LITERAL_SOURCE);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = &sif.log_statements;
        assert_eq!(src_refs.len(), 1);
        assert_eq!(src_refs[0].line_no, 3);
        assert_eq!(src_refs[0].end_line_no, 3);
        assert_eq!(src_refs[0].vars, vec!["line".to_string()]);
    }

    const CPP_NESTED_SOURCE: &str = r#"
    TEST_CASE("not a log statement") {
        CHECK(true);
    }

    _Pragma("GCC diagnostic ignored \"-Wunused\"")

    bool open_request(int line, int kind) {
    #ifdef HAVE_RUST_DEPS
        log_info("sending line %d", line);
        return true;
    #else
        return false;
    #endif
        switch (kind) {
            case 1:
                log_debug("kind one %d", kind);
                break;
        }
        if (line > 0)
            log_warning("positive line %d", line);
    }
    "#;

    const CPP_CONCAT_SOURCE: &str = r#"
    void open_href(const char* path, unsigned long line, uint64_t size) {
        log_info(
            "Opening href with external editor: "
            "%s:%lu:%lu",
            path,
            line,
            0);
        log_debug("read %" PRIu64 " bytes", size);
        log_debug("unknown " SOME_MACRO " text", size);
    }
    "#;

    #[test]
    fn test_cpp_concatenated_string() {
        let code = CodeSource::from_string(&PathBuf::from("in-mem.cc"), CPP_CONCAT_SOURCE);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = &sif.log_statements;
        assert_eq!(src_refs.len(), 3);
        assert_eq!(
            src_refs[0].pattern().as_str(),
            "(?s)^Opening href with external editor: (.*):(.*):(.*)$"
        );
        assert_eq!((src_refs[0].line_no, src_refs[0].end_line_no), (4, 8));
        assert_eq!(src_refs[0].vars, vec!["path", "line", "0"]);
        assert_eq!(src_refs[1].pattern().as_str(), "(?s)^read (.*) bytes$");
        assert_eq!(src_refs[1].vars, vec!["size"]);
        // A macro whose value is unknown matches anything.
        assert_eq!(src_refs[2].pattern().as_str(), "(?s)^unknown (.*) text$");
        assert_eq!(src_refs[2].arg_exprs(), vec!["SOME_MACRO"]);
    }

    #[test]
    fn test_join_ended_by_newline_only() {
        let source = r#"
static void show_features(int n, const char **names, int extra)
{
    int i;

    pr_info("features:");
    for (i = 0; i < n; i++)
        pr_cont(" name=%s", names[i]);
    pr_cont("\n");
    if (extra)
        pr_cont("extra flag set\n");
    printk(KERN_INFO "regs:");
    printk(KERN_CONT "\n");
    printk(KERN_CONT "after regs\n");
}
"#;
        let code = CodeSource::from_string(&PathBuf::from("in-mem.c"), source);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        // The continuations that only end the line are not matched to messages.
        assert!(sif
            .log_statements
            .iter()
            .all(|stmt| !stmt.quality.is_zero()));
        assert_eq!(
            sif.bare_continuations
                .iter()
                .map(|stmt| stmt.line_no)
                .collect::<Vec<_>>(),
            vec![9, 13]
        );
        let joined = join_continued_lines(&sif);
        let found: Vec<(usize, Vec<usize>, &str)> = joined
            .iter()
            .map(|stmt| {
                (
                    stmt.line_no,
                    stmt.continuations.iter().map(|c| c.line_number).collect(),
                    stmt.pattern().as_str(),
                )
            })
            .sorted()
            .collect();
        // The line ends at the `pr_cont("\n")`, so the continuations after it are not joined.
        assert_eq!(
            found,
            vec![
                (6, vec![8, 9], r"(?s)^features: name=(.*?)\s*$"),
                (6, vec![9], r"(?s)^features:\s*$"),
                (12, vec![13], r"(?s)^regs:\s*$"),
            ]
        );
    }

    #[test]
    fn test_bare_continuation_with_choices() {
        let source = r#"
void show(int on)
{
    pr_info("state:");
    pr_cont(" %s\n", on ? "on" : "off");
}
"#;
        let code = CodeSource::from_string(&PathBuf::from("in-mem.c"), source);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        // The choices do not make the continuation a statement of its own.
        let lines = |stmts: &[Statement]| stmts.iter().map(|s| s.line_no).collect::<Vec<_>>();
        assert_eq!(lines(&sif.log_statements), vec![4]);
        assert_eq!(lines(&sif.bare_continuations), vec![5]);
        let joined = join_continued_lines(&sif);
        let patterns: Vec<&str> = joined.iter().map(|s| s.pattern().as_str()).collect();
        assert_eq!(patterns, vec![r"(?s)^state: (off|on)\s*$"]);
    }

    #[test]
    fn test_join_bare_continuation_in_loop() {
        let temp_dir = tempfile::tempdir().unwrap();
        fs::write(
            temp_dir.path().join("cpu.c"),
            r#"static void show_cpu_features(int n, const char **names)
{
    int i;

    pr_info("CPU features detected:");
    for (i = 0; i < n; i++)
        pr_cont(" %s", names[i]);
    pr_cont("\n");
}
"#,
        )
        .unwrap();
        let matcher = matcher_for(temp_dir.path());
        let matched = |msg: &str| {
            let log_ref = LogRefBuilder::new().with_body(Some(msg)).build(msg);
            let mapping = matcher
                .match_log_statement(
                    &log_ref,
                    &LogMatchOptions {
                        fallback: true,
                        ..LogMatchOptions::default()
                    },
                )
                .unwrap();
            let src_ref = mapping.src_ref.unwrap();
            let conts: Vec<usize> = src_ref
                .continuations
                .iter()
                .map(|cont| cont.line_number)
                .collect();
            let vars: Vec<(String, String)> = mapping
                .variables
                .into_iter()
                .map(|var| (var.expr, var.value))
                .collect();
            (src_ref.line_no, conts, vars)
        };
        // The loop printed its continuation more than once, which is not known, so all of the
        // values are in the one placeholder.
        assert_eq!(
            matched("CPU features detected: fpu vme de pse"),
            (
                5,
                vec![7, 8],
                vec![("names[i]".to_string(), "fpu vme de pse".to_string())]
            )
        );
        // The loop printed nothing, which the start alone matches as well as the joined line.
        let (line_no, _, vars) = matched("CPU features detected:");
        assert_eq!((line_no, vars), (5, vec![]));
        // A continuation without literal text is not matched on its own.
        assert!(matcher
            .statements()
            .all(|stmt| !stmt.is_continuation() || !stmt.quality.is_zero()));
    }

    #[test]
    fn test_join_continued_lines() {
        let source = r#"
static int do_bind_con_driver(int first, int last, int deflt, int j)
{
    pr_info("Console: switching ");
    if (!deflt)
        pr_cont("consoles %d-%d ", first + 1, last + 1);
    if (j >= 0) {
        pr_cont("to %s %dx%d\n", color ? "colour" : "mono", cols, rows);
    } else {
        pr_cont("to %s\n", desc);
    }
    pr_cont("ends the line\n");
}

void dump(int a, int b)
{
    printk(KERN_INFO "regs:");
    printk(KERN_CONT " a=%d", a);
    printk(KERN_CONT " b=%d\n", b);
    printk(KERN_CONT "after the end\n");
    pr_info("complete\n");
    pr_cont("not after a start\n");
    pr_warn("interrupted ");
    pr_err("by another print\n");
    pr_cont("so not continued\n");
}

void other(void)
{
    pr_cont("in another function\n");
}
"#;
        let code = CodeSource::from_string(&PathBuf::from("in-mem.c"), source);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let joined = join_continued_lines(&sif);
        let found: Vec<(usize, Vec<usize>, &str)> = joined
            .iter()
            .map(|stmt| {
                (
                    stmt.line_no,
                    stmt.continuations.iter().map(|c| c.line_number).collect(),
                    stmt.pattern().as_str(),
                )
            })
            .sorted()
            .collect();
        assert_eq!(
            found,
            vec![
                (
                    4,
                    vec![6, 8],
                    r"(?s)^Console: switching\s*consoles (.*)-(.*)\s*to (colour|mono) (.*)x(.*?)\s*$"
                ),
                (
                    4,
                    vec![6, 10],
                    r"(?s)^Console: switching\s*consoles (.*)-(.*)\s*to (.*?)\s*$"
                ),
                (
                    4,
                    vec![6, 12],
                    r"(?s)^Console: switching\s*consoles (.*)-(.*)\s*ends the line\s*$"
                ),
                (
                    4,
                    vec![8],
                    r"(?s)^Console: switching\s*to (colour|mono) (.*)x(.*?)\s*$"
                ),
                (4, vec![10], r"(?s)^Console: switching\s*to (.*?)\s*$"),
                (4, vec![12], r"(?s)^Console: switching\s*ends the line\s*$"),
                // `KERN_CONT` prints nothing, so it is left out.
                (17, vec![18, 19], r"(?s)^regs: a=(.*) b=(.*?)\s*$"),
            ]
        );
        let line = "Console: switching consoles 1-63 to colour 128x48";
        let stmt = joined
            .iter()
            .find(|stmt| stmt.pattern().is_match(line))
            .unwrap();
        assert_eq!(stmt.end_line_no, 8);
        assert_eq!(
            stmt.text,
            r#""Console: switching " "consoles %d-%d " "to %s %dx%d\n""#
        );
        assert_eq!(stmt.level, LogLevel::Info);
        let vars: Vec<(String, String)> = extract_variables_from(line, stmt)
            .into_iter()
            .map(|pair| (pair.expr, pair.value))
            .collect();
        assert_eq!(
            vars,
            vec![
                ("first + 1".to_string(), "1".to_string()),
                ("last + 1".to_string(), "63".to_string()),
                (
                    r#"color ? "colour" : "mono""#.to_string(),
                    "colour".to_string()
                ),
                ("cols".to_string(), "128".to_string()),
                ("rows".to_string(), "48".to_string()),
            ]
        );
    }

    #[test]
    fn test_conditional_string_args() {
        // A conditional whose results are string literals can only print one of them, so a
        // line with something else there did not come from the statement, even though `(.*)`
        // would match it.
        let source = r#"
void con_init(struct vc_data *vc, const char *display_desc) {
    pr_info("Console: %s %s %dx%d\n",
            vc->vc_can_do_color ? "colour" : "mono",
            display_desc, vc->vc_cols, vc->vc_rows);
    pr_info("mode %s\n", fast ? "fast" : (slow ? "slow\t(really)" : "normal"));
    pr_info("padded %-6s|\n", on ? "on" : "off");
    pr_info("either %s\n", on ? "on" : name);
}
"#;
        let code = CodeSource::from_string(&PathBuf::from("in-mem.c"), source);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = &sif.log_statements;
        let patterns: Vec<&str> = src_refs.iter().map(|s| s.pattern().as_str()).collect();
        assert_eq!(
            patterns,
            vec![
                r"(?s)^Console: (colour|mono) (.*) (.*)x(.*?)\s*$",
                r"(?s)^mode (fast|normal|slow\t\(really\))\s*$",
                // The width pads the value, so it is not one of the choices.
                r"(?s)^padded (.*)\|\s*$",
                // `name` can be anything.
                r"(?s)^either (.*?)\s*$",
            ]
        );
        // The literal text of the shortest choice counts toward the quality.
        assert_eq!(
            src_refs[0].quality,
            Quality::of_text("Console:") + Quality::of_text("mono") + Quality::of_text("x")
        );

        let stmt = &src_refs[0];
        assert!(!stmt
            .pattern()
            .is_match("Console: switching to colour frame buffer device 128x48"));
        let vars: Vec<(String, String)> =
            extract_variables_from("Console: colour dummy device 80x25", stmt)
                .into_iter()
                .map(|pair| (pair.expr, pair.value))
                .collect();
        assert_eq!(
            vars,
            vec![
                (
                    r#"vc->vc_can_do_color ? "colour" : "mono""#.to_string(),
                    "colour".to_string()
                ),
                ("display_desc".to_string(), "dummy device".to_string()),
                ("vc->vc_cols".to_string(), "80".to_string()),
                ("vc->vc_rows".to_string(), "25".to_string()),
            ]
        );

        // The choices are kept in the cache.
        let encoded = bincode::serde::encode_to_vec(stmt, bincode::config::standard()).unwrap();
        let (decoded, _): (Statement, usize) =
            bincode::serde::decode_from_slice(&encoded, bincode::config::standard()).unwrap();
        assert_eq!(decoded.pattern().as_str(), stmt.pattern().as_str());
    }

    #[test]
    fn test_c_family_macro_calls_in_concatenation() {
        // Macros that wrap a string-literal, like lnav's ANSI_BOLD("..."), cannot be parsed
        // when they are concatenated with other string-literals.
        let source = r#"
#include "ansi.h"
TEST_CASE("first")
TEST_CASE("second")

void report(char *buf, int count, long secs, long msecs) {
    snprintf(buf, 128,
             ANSI_BOLD("%'d") " row%s matched in " ANSI_BOLD(
                 "%ld.%03ld") " seconds",
             count, count == 1 ? "" : "s", secs, msecs);
    log_info("Press " ANSI_BOLD("TAB") " to focus " ANSI_UNDERLINE("%s"), name);
    log_info(ANSI_BOLD_START "%d" ANSI_NORM " files", count);
    log_info("not rewritten " TWO_ARGS("a", "b"));
    log_info(_("translated %d"), count);
    // log_info("commented " ANSI_BOLD("%d"));
    log_info("See " ANSI_BOLD("https://example.com/" "docs.html") " for more");
    log_info("trailing " ANSI_BOLD("abc/" "def"));
    log_info("got %" G_GINT64_FORMAT " items, %-4" G_GSIZE_FORMAT " bytes", n, size);
}
"#;
        for name in ["in-mem.cc", "in-mem.c"] {
            let code = CodeSource::from_string(&PathBuf::from(name), source);
            let sif = extract_logging(&[code], &ProgressTracker::new())
                .pop()
                .unwrap();
            let src_refs = &sif.log_statements;
            let found: Vec<(&str, usize, Vec<&str>)> = src_refs
                .iter()
                .map(|s| (s.pattern().as_str(), s.line_no, s.arg_exprs()))
                .collect();
            assert_eq!(
                found,
                vec![
                    (
                        r"(?s)^(.*)(.*)(.*) row(|s) matched in (.*)(.*)\.(.*)(.*) seconds$",
                        8,
                        vec![
                            "ANSI_BOLD",
                            "count",
                            "ANSI_BOLD",
                            r#"count == 1 ? "" : "s""#,
                            "ANSI_BOLD",
                            "secs",
                            "msecs",
                            "ANSI_BOLD"
                        ]
                    ),
                    (
                        "(?s)^Press (.*)TAB(.*) to focus (.*)(.*)(.*)$",
                        11,
                        vec![
                            "ANSI_BOLD",
                            "ANSI_BOLD",
                            "ANSI_UNDERLINE",
                            "name",
                            "ANSI_UNDERLINE"
                        ]
                    ),
                    (
                        "(?s)^(.*)(.*)(.*) files$",
                        12,
                        vec!["ANSI_BOLD_START", "count", "ANSI_NORM"]
                    ),
                    ("(?s)^translated (.*)$", 14, vec!["count"]),
                    (
                        r"(?s)^See (.*)https://example\.com/docs\.html(.*) for more$",
                        16,
                        vec!["ANSI_BOLD", "ANSI_BOLD"]
                    ),
                    (
                        "(?s)^trailing (.*)abc/def(.*)$",
                        17,
                        vec!["ANSI_BOLD", "ANSI_BOLD"]
                    ),
                    ("(?s)^got (.*) items, (.*) bytes$", 18, vec!["n", "size"]),
                ],
                "{name}"
            );
            assert_eq!(
                src_refs[1].text, r#""Press " ANSI_BOLD("TAB") " to focus " ANSI_UNDERLINE("%s")"#,
                "{name}"
            );
            assert_eq!(
                src_refs[4].text,
                r#""See " ANSI_BOLD("https://example.com/" "docs.html") " for more""#,
                "{name}"
            );
            assert_eq!(
                src_refs[5].text, r#""trailing " ANSI_BOLD("abc/" "def")"#,
                "{name}"
            );
            let line = "1,234 rows matched in 0.010 seconds";
            let log_ref = LogRefBuilder::new().with_body(Some(line)).build(line);
            assert!(src_refs[0].pattern().is_match(log_ref.body()), "{name}");
        }
    }

    #[test]
    fn test_cpp_raw_string() {
        let code = CodeSource::from_string(
            &PathBuf::from("in-mem.cc"),
            r#"
void load() {
    LOG(Log::DEBUG, R"( [PluginSystem] Plugin {} loaded, path: "{}")", name, path);
    spdlog::error(R"delim(bad\d "{}")delim", input);
}
"#,
        );
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = &sif.log_statements;
        let patterns: Vec<&str> = src_refs.iter().map(|s| s.pattern().as_str()).collect();
        assert_eq!(
            patterns,
            vec![
                r#"(?s)^ \[PluginSystem\] Plugin (.*) loaded, path: "(.*)"$"#,
                r#"(?s)^bad\\d "(.*)"$"#,
            ]
        );
        assert_eq!(src_refs[0].level, LogLevel::Debug);
        assert_eq!(src_refs[0].vars, vec!["name", "path"]);
        assert_eq!(src_refs[1].level, LogLevel::Error);
    }

    #[test]
    fn test_java_builder_chain() {
        let code = CodeSource::from_string(
            &PathBuf::from("in-mem.java"),
            r#"
class Options {
    void check(String value) {
        String msg = new StringBuilder()
            .append(value)
            .append(" is not a valid value for option ")
            .toString();
        logger.info("checked " + value);
        sql.append(" OR ( ").append(clause).append(" ) ");
        sql.append(" ORDER BY 1");
        parser.error("not a log message");
    }
}
"#,
        );
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let found: Vec<(usize, &str, MessageCategory)> = sif
            .log_statements
            .iter()
            .map(|s| (s.line_no, s.text.as_str(), s.category))
            .collect();
        assert_eq!(
            found,
            vec![
                (
                    6,
                    "\" is not a valid value for option \"",
                    MessageCategory::Other
                ),
                (8, "\"checked \" + value", MessageCategory::Log),
                (9, "\" OR ( \"", MessageCategory::Other),
                (9, "\" ) \"", MessageCategory::Other),
                (10, "\" ORDER BY 1\"", MessageCategory::Other),
            ]
        );
    }

    #[test]
    fn test_cpp_builder_chain() {
        let code = CodeSource::from_string(
            &PathBuf::from("in-mem.cc"),
            r#"
void check(ypc_t* ypc, const std::string& value) {
    ypc->report_error(user_message::error(
        attr_line_t()
            .append_quoted(value)
            .append(" is not a valid value for option ")
            .append_quoted(ypc->get_full_path())));
    auto um = attr_line_t().append("unable to open file");
    attr_line_t().append("only once");
    sql.append(" OR ( ").append(clause).append(" ) ");
}
static const handlers h = {
    yajlpp::property_handler("pattern")
        .with_description("A regular expression that matches a frame"),
};
"#,
        );
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let found: Vec<(usize, &str, Option<&str>)> = sif
            .log_statements
            .iter()
            .map(|s| (s.line_no, s.text.as_str(), s.call_name.as_deref()))
            .collect();
        assert_eq!(
            found,
            vec![
                (
                    6,
                    "\" is not a valid value for option \"",
                    Some("attr_line_t().append_quoted().append")
                ),
                (8, "\"unable to open file\"", Some("attr_line_t().append")),
                (9, "\"only once\"", Some("attr_line_t().append")),
                (10, "\" OR ( \"", Some("sql.append")),
                (10, "\" ) \"", Some("sql.append().append().append")),
                // A method of a builder that initializes a static, but not the call at the
                // start of the chain, which could be a macro.
                (
                    14,
                    "\"A regular expression that matches a frame\"",
                    Some("yajlpp::property_handler().with_description")
                ),
                // The text of the chains of appends, see `SourceQuery::append_chains()`.
                (
                    4,
                    "attr_line_t()\n            .append_quoted(value)\n            \
                     .append(\" is not a valid value for option \")\n            \
                     .append_quoted(ypc->get_full_path())",
                    Some("attr_line_t().append_quoted().append().append_quoted")
                ),
                (
                    10,
                    "sql.append(\" OR ( \").append(clause).append(\" ) \")",
                    Some("sql.append().append().append")
                ),
            ]
        );
    }

    #[test]
    fn test_cpp_user_defined_literals() {
        // The string of a user-defined literal, like lnav's `"error"_error`, is the text, but
        // a number with a suffix is not a message.
        let patterns = cpp_patterns(
            r#"
void f() {
    al.append(" ").append("✘ Filter-out"_error).append("  ");
    log_info("hello %d"_fmt, count);
    auto delay = 10_ms;
}
"#,
        );
        assert_eq!(
            patterns,
            vec![
                r"(?s)^✘ Filter-out$",
                r"(?s)^hello (.*)$",
                // The whole chain, whose whitespace at the end is optional.
                r"(?s)^ ✘ Filter-out\s*$",
            ]
        );
    }

    #[test]
    fn test_cpp_append_chains() {
        let code = CodeSource::from_string(
            &PathBuf::from("in-mem.cc"),
            r#"
attr_line_t to_attr_line(level lvl, bool x) {
    switch (lvl) {
        case level::error:
            retval.append("  ").append("error"_error).append(": ");
            retval.al_attrs.emplace_back(line_range{0, 1}, ICON);
            break;
        case level::ok:
            retval.append("  ");
            break;
    }
    retval.append(this->um_message).append("\n");
    if (x) {
        retval.append("maybe");
    }
    retval.append("50% {done}");
    for (auto& i : items) {
        retval.append(i).append(" item");
    }
    retval.append("never");
    return retval;
}
void report() {
    report_error(user_message::error(attr_line_t().append_quoted(n).append(" is bad")));
    auto um = attr_line_t("unable to open: ").append(fn);
}
"#,
        );
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        // Only the text of whole chains, not the string-literals in them.
        let found: Vec<(usize, &str, Vec<usize>, MessageCategory)> = sif
            .log_statements
            .iter()
            .filter(|stmt| !stmt.text.starts_with('"'))
            .map(|stmt| {
                (
                    stmt.line_no,
                    stmt.pattern().as_str(),
                    stmt.continuations.iter().map(|c| c.line_number).collect(),
                    stmt.category,
                )
            })
            .collect();
        assert_eq!(
            found,
            vec![
                // The appends after the `switch` always run, whichever case was taken, and the
                // field of the receiver that is changed does not change its text.  The other
                // case only adds whitespace.
                (
                    5,
                    r"(?s)^  error: (.*?)\s*$",
                    vec![12],
                    MessageCategory::Other
                ),
                // The appends after the `if` always run, until the loop, which might not.  The
                // text is not a format string.
                (
                    14,
                    r"(?s)^maybe50% \{done\}$",
                    vec![16],
                    MessageCategory::Other
                ),
                (18, r"(?s)^(.*) item$", vec![], MessageCategory::Other),
                // The text is made into an error, which is shown somewhere else.
                (24, r"(?s)^(.*) is bad$", vec![], MessageCategory::Error),
                // The text the builder starts with.
                (
                    25,
                    r"(?s)^unable to open: (.*)$",
                    vec![],
                    MessageCategory::Other
                ),
            ]
        );
    }

    #[test]
    fn test_find_glyph() {
        let source = r#"
static block_elem_t wchar_for_icon(ui_icon_t ic) {
    switch (ic) {
        case ui_icon_t::ok:
            return {U'✔', role_t::VCR_OK};
        case ui_icon_t::error:
            return {U'✘', role_t::VCR_ERROR};
    }
}
attr_line_t user_message::to_attr_line() const {
    attr_line_t retval;
    retval.append("  ").append("error"_error).append(": ");
    retval.al_attrs.emplace_back(line_range{0, 1}, VC_ICON.value(ui_icon_t::error));
    retval.append(this->um_message).append("\n");
    return retval;
}
void f() {
    um_error(attr_line_t().append_quoted(name).append(" is already a named search"));
    tl.append("✘"_error);
    char letter = 'x';
    char32_t accent = U'é';
}
"#;
        let code = CodeSource::from_string(&PathBuf::from("in-mem.cc"), source);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let found =
            find_message_sources(sif.statements(), "✘ error: “dup” is already a named search");
        let lines: Vec<(&str, Vec<usize>)> = found
            .iter()
            .map(|source| {
                (
                    source.text.as_str(),
                    source.candidates.iter().map(|stmt| stmt.line_no).collect(),
                )
            })
            .collect();
        // The icon is drawn in place of the first space of the prefix, so it is not part of any
        // text, but the places it could come from are found.  A letter, even one that is not
        // ASCII, is not a glyph.
        assert_eq!(
            lines,
            vec![
                ("✘", vec![7, 19]),
                // The chain matches all of it too, but the prefix is better, since the chain
                // explains the rest.
                ("error: “dup” is already a named search", vec![12, 18]),
            ]
        );
        let causes: Vec<Vec<usize>> = found[1]
            .causes
            .iter()
            .map(|cause| cause.candidates.iter().map(|stmt| stmt.line_no).collect())
            .collect();
        assert_eq!(causes, vec![vec![18]]);
    }

    #[test]
    fn test_find_variables() {
        let source = r#"
attr_line_t user_message::to_attr_line() const {
    attr_line_t retval;
    retval.append("  ").append("error"_error).append(": ");
    retval.append(this->um_message).append("\n");
    return retval;
}
void f() {
    um_error(attr_line_t().append_quoted(name).append(" is already a named search"));
    status.set_value("%'d messages ", count);
}
"#;
        let code = CodeSource::from_string(&PathBuf::from("in-mem.cc"), source);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let variables = |sources: &[MessageSource]| -> Vec<Vec<(String, String)>> {
            sources
                .iter()
                .map(|source| {
                    source
                        .variables
                        .iter()
                        .map(|pair| (pair.expr.clone(), pair.value.clone()))
                        .collect()
                })
                .collect()
        };
        let pair = |expr: &str, value: &str| (expr.to_string(), value.to_string());
        let found =
            find_message_sources(sif.statements(), "error: “dup” is already a named search");
        // The statement only matches without the whitespace it starts with, so the values are
        // found with its relaxed pattern.
        assert_eq!(
            variables(&found),
            vec![vec![pair(
                "this->um_message",
                "“dup” is already a named search"
            )]]
        );
        // The causes have the values of their own statements.
        assert_eq!(
            variables(&found[0].causes),
            vec![vec![pair("name", "“dup”")]]
        );
        // A value that is too short to look up the source of still has a variable.
        let found = find_message_sources(sif.statements(), "42 messages");
        assert_eq!(variables(&found), vec![vec![pair("count", "42")]]);
        assert!(found[0].causes.is_empty());
    }

    #[test]
    fn test_glyph_literals_in_other_languages() {
        let glyphs = |path: &str, source: &str| -> Vec<String> {
            let code = CodeSource::from_string(&PathBuf::from(path), source);
            extract_logging(&[code], &ProgressTracker::new())
                .pop()
                .map(|sif| {
                    sif.log_statements
                        .iter()
                        .map(|stmt| stmt.pattern().as_str().to_string())
                        .collect()
                })
                .unwrap_or_default()
        };
        assert_eq!(
            glyphs(
                "in-mem.rs",
                "fn icon(ok: bool) -> char { if ok { '✔' } else { '\\u{2718}' } }"
            ),
            vec![r"(?s)^✔$", r"(?s)^✘$"]
        );
        assert_eq!(
            glyphs(
                "in-mem.java",
                "class A { char c = '\\u2718'; char d = 'x'; }"
            ),
            vec![r"(?s)^✘$"]
        );
    }

    const PYTHON_FORMATTED_SOURCE: &str = r#"
def main(name, count, err, user, d, a, b, off, old_id):
    logger.info("user %s has %d items" % (name, count))
    logger.warning("Failed: " + str(err) + "!")
    logger.debug("{}: {} missing (byte {offset})".format(name, user.path, offset=off))
    logger.info("{0.name} is {{literal}} 100%".format(user))
    logger.error("100%% of %s" % name)
    logger.info(a + b)
    logger.info("%s took " + "%s", name, count)
    logger.debug("process (%s, %s) is dying" % old_id)
    print("total: %d" % count)
    out.write("\n" + name)
    logging.log(logging.WARNING, "lost " + name)
"#;

    #[test]
    fn test_python_formatted() {
        let code = CodeSource::from_string(Path::new("in-mem.py"), PYTHON_FORMATTED_SOURCE);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = &sif.log_statements;
        let patterns: Vec<&str> = src_refs.iter().map(|s| s.pattern().as_str()).collect();
        assert_eq!(
            patterns,
            vec![
                r"(?s)^user (.*) has (.*) items$",
                r"(?s)^Failed: (.*)!$",
                r"(?s)^(.*): (.*) missing \(byte (.*)\)$",
                r"(?s)^(.*) is \{literal\} 100%$",
                r"(?s)^100% of (.*)$",
                r"(?s)^(.*) took (.*)$",
                r"(?s)^process \((.*), (.*)\) is dying$",
                r"(?s)^lost (.*)$",
            ]
        );
        assert_eq!(src_refs[0].level, LogLevel::Info);
        assert_eq!(src_refs[7].level, LogLevel::Warn);
        assert_eq!(
            extract_pairs(
                "in-mem.py",
                PYTHON_FORMATTED_SOURCE,
                6,
                "process (1, 2) is dying"
            ),
            pairs(&[("old_id[0]", "1"), ("old_id[1]", "2")])
        );
        assert_eq!(src_refs[1].level, LogLevel::Warn);
        assert_eq!(
            extract_pairs(
                "in-mem.py",
                PYTHON_FORMATTED_SOURCE,
                0,
                "user bob has 3 items"
            ),
            pairs(&[("name", "bob"), ("count", "3")])
        );
        assert_eq!(
            extract_pairs(
                "in-mem.py",
                PYTHON_FORMATTED_SOURCE,
                1,
                "Failed: disk full!"
            ),
            pairs(&[("str(err)", "disk full")])
        );
        assert_eq!(
            extract_pairs(
                "in-mem.py",
                PYTHON_FORMATTED_SOURCE,
                2,
                "a1: /tmp/x missing (byte 42)"
            ),
            pairs(&[("name", "a1"), ("user.path", "/tmp/x"), ("off", "42")])
        );
        assert_eq!(
            extract_pairs(
                "in-mem.py",
                PYTHON_FORMATTED_SOURCE,
                3,
                "bob is {literal} 100%"
            ),
            pairs(&[("user.name", "bob")])
        );
        assert_eq!(
            extract_pairs("in-mem.py", PYTHON_FORMATTED_SOURCE, 5, "job took 5s"),
            pairs(&[("name", "job"), ("count", "5s")])
        );
    }

    const PYTHON_MAPPING_SOURCE: &str = r#"
def main(d, port, user, n):
    logger.info("x %(a)s" % d)
    logger.error('bind "%(name)s" port %(port)d: %(error)s' % port)
    logger.info("%(who)s has %(count)d items, 100%%" % {"who": user.name, "count": n})
    logger.info("%(user)s again" % locals())
    logger.info("%(a)s and %s" % d)
    logger.info("%(missing)s" % {"who": user})
    logger.info("%(a)s" % (d,))
    logger.info("%(user)s left %(where)s", {"user": user.name, "where": d})
    logger.info("%(user)s stays", d, n)
"#;

    #[test]
    fn test_python_mapping() {
        let code = CodeSource::from_string(Path::new("in-mem.py"), PYTHON_MAPPING_SOURCE);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let patterns: Vec<&str> = sif
            .log_statements
            .iter()
            .map(|s| s.pattern().as_str())
            .collect();
        // A mix of keys and other placeholders, a missing key, and a tuple are not mappings.
        assert_eq!(
            patterns,
            vec![
                r"(?s)^x (.*)$",
                r#"(?s)^bind "(.*)" port (.*): (.*)$"#,
                r"(?s)^(.*) has (.*) items, 100%$",
                r"(?s)^(.*) again$",
                r"(?s)^(.*) left (.*)$",
                r"(?s)^%\(user\)s stays$",
            ]
        );
        // `logging` formats with the mapping when it is the only argument.
        assert_eq!(
            extract_pairs("in-mem.py", PYTHON_MAPPING_SOURCE, 4, "bob left home"),
            pairs(&[("user.name", "bob"), ("d", "home")])
        );
        assert_eq!(
            extract_pairs("in-mem.py", PYTHON_MAPPING_SOURCE, 0, "x 1"),
            pairs(&[("d['a']", "1")])
        );
        assert_eq!(
            extract_pairs(
                "in-mem.py",
                PYTHON_MAPPING_SOURCE,
                1,
                r#"bind "cc_port" port 8090: in use"#
            ),
            pairs(&[
                ("port['name']", "cc_port"),
                ("port['port']", "8090"),
                ("port['error']", "in use")
            ])
        );
        assert_eq!(
            extract_pairs(
                "in-mem.py",
                PYTHON_MAPPING_SOURCE,
                2,
                "bob has 3 items, 100%"
            ),
            pairs(&[("user.name", "bob"), ("n", "3")])
        );
        assert_eq!(
            extract_pairs("in-mem.py", PYTHON_MAPPING_SOURCE, 3, "bob again"),
            pairs(&[("user", "bob")])
        );
    }

    const PYTHON_MESSAGE_VAR_SOURCE: &str = r#"
def main(port, path, name, n, x):
    msg = 'Could not bind to "%(name)s" port %(port)s' % port
    alerts.append(self._generate_cc_alert('PORT_BIND_ERROR', msg, port))
    text = "user %s left" % name
    logger.warning(text)
    reason = "no such file: " + path
    raise ValueError(reason)
    err_msg = "Bad count {}".format(n)
    report(code=1, msg=err_msg)
    query = "SELECT %s FROM t" % x
    db.execute(query)
    label = "total %s" % n
    widget.set(label)
    fmt = "user %s has %d items"
    logger.info(fmt, name, n)
    sep = ", "
    logger.info(sep)
    unused_msg = "never used %s" % x
"#;

    #[test]
    fn test_python_message_vars() {
        let code = CodeSource::from_string(Path::new("in-mem.py"), PYTHON_MESSAGE_VAR_SOURCE);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let summary: Vec<(&str, usize, Option<&str>, LogLevel, MessageCategory)> = sif
            .log_statements
            .iter()
            .map(|s| {
                (
                    s.pattern().as_str(),
                    s.line_no,
                    s.call_name.as_deref(),
                    s.level,
                    s.category,
                )
            })
            .collect();
        // The SQL and the label are passed to calls that are not about messages, the separator
        // has no text, and the last message is never used.
        assert_eq!(
            summary,
            vec![
                (
                    r#"(?s)^Could not bind to "(.*)" port (.*)$"#,
                    3,
                    Some("self._generate_cc_alert"),
                    LogLevel::Unknown,
                    MessageCategory::Other
                ),
                (
                    r"(?s)^user (.*) left$",
                    5,
                    Some("logger.warning"),
                    LogLevel::Warn,
                    MessageCategory::Log
                ),
                (
                    r"(?s)^no such file: (.*)$",
                    7,
                    Some("raise ValueError"),
                    LogLevel::Unknown,
                    MessageCategory::Error
                ),
                (
                    r"(?s)^Bad count (.*)$",
                    9,
                    Some("report"),
                    LogLevel::Unknown,
                    MessageCategory::Other
                ),
                (
                    r"(?s)^user (.*) has (.*) items$",
                    15,
                    Some("logger.info"),
                    LogLevel::Info,
                    MessageCategory::Log
                ),
            ]
        );
        assert_eq!(
            extract_pairs(
                "in-mem.py",
                PYTHON_MESSAGE_VAR_SOURCE,
                0,
                r#"Could not bind to "cc_port" port 8090"#
            ),
            pairs(&[("port['name']", "cc_port"), ("port['port']", "8090")])
        );
        assert_eq!(
            extract_pairs(
                "in-mem.py",
                PYTHON_MESSAGE_VAR_SOURCE,
                2,
                "no such file: /x"
            ),
            pairs(&[("path", "/x")])
        );
        assert_eq!(
            extract_pairs(
                "in-mem.py",
                PYTHON_MESSAGE_VAR_SOURCE,
                4,
                "user bob has 3 items"
            ),
            pairs(&[("name", "bob"), ("n", "3")])
        );
    }

    /// A message that starts with a variable that was set to the rest of its text.
    #[test]
    fn test_python_followed_concatenation() {
        let code = CodeSource::from_string(
            Path::new("in-mem.py"),
            r#"
def check(a, b, msg):
    log.error(msg + ": early %s", a)
    if a:
        msg = "Daily limit is %d" % a
        log.error(msg + " : %s", b)
    if b:
        msg = "Concurrent limit is " + str(b)
        log.error(msg + " : %s", b)
    log.error(msg + " : either %s", b)
    for x in b:
        text = "first "
        for y in x:
            log.info(text + "inner %s", y)
            text = "next "
    prefix = "[main] "
    where = prefix + "at "
    raise ValueError(where + str(a))
"#,
        );
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let mut found: Vec<(usize, &str)> = sif
            .log_statements
            .iter()
            .filter(|s| s.call_name.is_some())
            .map(|s| (s.line_no, s.pattern().as_str()))
            .collect();
        found.sort_unstable();
        assert_eq!(
            found,
            vec![
                (3, r"(?s)^(.*): early (.*)$"),
                (6, r"(?s)^Daily limit is (.*) : (.*)$"),
                (9, r"(?s)^Concurrent limit is (.*) : (.*)$"),
                (10, r"(?s)^(.*) : either (.*)$"),
                (14, r"(?s)^(.*)inner (.*)$"),
                (18, r"(?s)^\[main\] at (.*)$"),
            ]
        );
    }

    /// Following a long chain of variables stops after a few, and takes no time.
    #[test]
    fn test_python_followed_chain() {
        let mut source = String::from("def check(a):\n    m0 = \"start \" + a\n");
        for i in 1..=60 {
            source.push_str(&format!("    m{i} = m{} + \" p{i}\"\n", i - 1));
        }
        source.push_str("    log.error(m60 + \" end\")\n");
        source.push_str("    log.error(m2 + \" early\")\n");
        let code = CodeSource::from_string(Path::new("in-mem.py"), &source);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let found: Vec<&str> = sif
            .log_statements
            .iter()
            .filter(|s| s.call_name.is_some())
            .map(|s| s.pattern().as_str())
            .collect();
        assert_eq!(
            found,
            vec![
                r"(?s)^(.*) p57 p58 p59 p60 end$",
                r"(?s)^start (.*) p1 p2 early$",
            ]
        );
    }

    /// A variable that is a value for the message of a logging call is not a message.
    #[test]
    fn test_python_log_values() {
        let code = CodeSource::from_string(
            Path::new("in-mem.py"),
            r#"
def export(label, ruuid, date, n):
    name = "%s-%s-%s" % (label, ruuid, date)
    log.info("Creating export of %s: %s", ruuid, name)
    path = "/tmp/%s.zip" % name
    key = "%s/%s" % (label, ruuid)
    log.info("Exported", key=key)
    log.log(logging.INFO, "Writing %s", path)
    text = "wrote %s" % path
    log.log(logging.INFO, text)
    detail = "%s rows left" % n
    log_error(n, detail)
"#,
        );
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let summary: Vec<(&str, usize)> = sif
            .log_statements
            .iter()
            .map(|s| (s.pattern().as_str(), s.line_no))
            .collect();
        assert_eq!(
            summary,
            vec![
                (r"(?s)^Creating export of (.*): (.*)$", 4),
                (r"(?s)^Exported$", 7),
                (r"(?s)^Writing (.*)$", 8),
                (r"(?s)^wrote (.*)$", 9),
                (r"(?s)^(.*) rows left$", 11),
            ]
        );
    }

    const PYTHON_MESSAGE_USE_SOURCE: &str = r#"
def describe(path, n):
    msg = "Could not open %s" % path
    return msg

def results(n, name, x):
    err = "Found %d problems" % n
    warnings.append({"code": "PROBLEMS", "msg": err})
    path = "/tmp/%s" % name
    return path
    fmt = "%(user)s logged in"
    logger.info(fmt, {"user": name})
    msg = "shadowed %s" % x
    report(msg=x)

class BadThing(Exception):
    def __init__(self, thing):
        self.message = "Bad thing: %s" % thing
        self.code = "BAD_%s" % thing
        self.label = "label %s" % thing

    def show(self):
        log.error(self.label)

def mismatch(a, b):
    err = ("Mismatch %s != %s; "
           "check config")
    msg = ""
    msg += err % (a, b)
    tmpl = "user {} has {n} items"
    log.info(tmpl.format(a, n=b))
    return msg
"#;

    #[test]
    fn test_python_message_uses() {
        let code = CodeSource::from_string(Path::new("in-mem.py"), PYTHON_MESSAGE_USE_SOURCE);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let summary: Vec<(&str, usize, Option<&str>, MessageCategory)> = sif
            .log_statements
            .iter()
            .map(|s| {
                (
                    s.pattern().as_str(),
                    s.line_no,
                    s.call_name.as_deref(),
                    s.category,
                )
            })
            .collect();
        // A path that is returned is not a message, a variable that is only the name of a
        // keyword is not used, and an attribute that is not a message is only kept when it is
        // logged.
        assert_eq!(
            summary,
            vec![
                (
                    r"(?s)^Could not open (.*)$",
                    3,
                    Some("return"),
                    MessageCategory::Format
                ),
                (
                    r"(?s)^Found (.*) problems$",
                    7,
                    None,
                    MessageCategory::Format
                ),
                (
                    r"(?s)^(.*) logged in$",
                    11,
                    Some("logger.info"),
                    MessageCategory::Log
                ),
                (r"(?s)^Bad thing: (.*)$", 18, None, MessageCategory::Format),
                (
                    r"(?s)^label (.*)$",
                    20,
                    Some("log.error"),
                    MessageCategory::Log
                ),
                (
                    r"(?s)^Mismatch (.*) != (.*); check config$",
                    26,
                    None,
                    MessageCategory::Format
                ),
                (
                    r"(?s)^user (.*) has (.*) items$",
                    30,
                    Some("log.info"),
                    MessageCategory::Log
                ),
            ]
        );
        // A template is formatted where it is used.
        assert_eq!(
            extract_pairs(
                "in-mem.py",
                PYTHON_MESSAGE_USE_SOURCE,
                5,
                "Mismatch 1 != 2; check config"
            ),
            pairs(&[("a", "1"), ("b", "2")])
        );
        assert_eq!(
            extract_pairs(
                "in-mem.py",
                PYTHON_MESSAGE_USE_SOURCE,
                6,
                "user bob has 3 items"
            ),
            pairs(&[("a", "bob"), ("b", "3")])
        );
        assert_eq!(
            extract_pairs("in-mem.py", PYTHON_MESSAGE_USE_SOURCE, 2, "bob logged in"),
            pairs(&[("name", "bob")])
        );
        assert_eq!(
            extract_pairs("in-mem.py", PYTHON_MESSAGE_USE_SOURCE, 3, "Bad thing: x"),
            pairs(&[("thing", "x")])
        );
    }

    const PYTHON_FORMATTED_EDGE_SOURCE: &str = r#"
def main(name, value, d, x):
    logger.info("hex {:x} done".format(255))
    logger.info("%s: %%d" % name, value)
    logger.info("\N{BULLET} item {}".format(x))
    logging.log(logging.WARNING, "lost {}".format(x))
    logger.info("key {0[k]} {0[1]} end".format(d))
    logger.info("val %s end" % (x))
    logger.info("A " + "b %s" % x + " c")
    logger.info("repr {!r} spaced {:,}".format(x, 1000))
"#;

    #[test]
    fn test_python_formatted_edge_cases() {
        let code = CodeSource::from_string(Path::new("in-mem.py"), PYTHON_FORMATTED_EDGE_SOURCE);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = &sif.log_statements;
        let patterns: Vec<&str> = src_refs.iter().map(|s| s.pattern().as_str()).collect();
        assert_eq!(
            patterns,
            vec![
                r"(?s)^hex (.*) done$",
                r"(?s)^. item (.*)$",
                r"(?s)^lost (.*)$",
                r"(?s)^key (.*) (.*) end$",
                r"(?s)^val (.*) end$",
                r"(?s)^A b (.*) c$",
                r"(?s)^repr (.*) spaced (.*)$",
            ]
        );
        assert_eq!(src_refs[2].level, LogLevel::Warn);
        let pairs_at =
            |index, line| extract_pairs("in-mem.py", PYTHON_FORMATTED_EDGE_SOURCE, index, line);
        assert_eq!(pairs_at(0, "hex ff done"), pairs(&[("255", "ff")]));
        assert_eq!(pairs_at(1, "• item a1"), pairs(&[("x", "a1")]));
        assert_eq!(
            pairs_at(3, "key v1 v2 end"),
            pairs(&[("d['k']", "v1"), ("d[1]", "v2")])
        );
        assert_eq!(pairs_at(4, "val 5 end"), pairs(&[("x", "5")]));
        assert_eq!(pairs_at(5, "A b 5 c"), pairs(&[("x", "5")]));
        assert_eq!(
            pairs_at(6, "repr 'a' spaced 1,000"),
            pairs(&[("x", "'a'"), ("1000", "1,000")])
        );
    }

    #[test]
    fn test_cpp_raw_string_not_logged() {
        let code = CodeSource::from_string(
            &PathBuf::from("in-mem.cc"),
            r#"
void load() {
    auto doc = json::parse(R"({"a": 1})");
    puts(R"(usage: tool [options])");
}
"#,
        );
        let src_refs = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .map(|stmts| stmts.log_statements)
            .unwrap_or_default();
        assert!(src_refs.is_empty());
    }

    #[test]
    fn test_cpp_plus_concatenation() {
        let code = CodeSource::from_string(
            &PathBuf::from("in-mem.cc"),
            r#"
void connect() {
    spdlog::error("Failed to create proxy: " + std::string(error->message));
    spdlog::error(
        "server does not support the events; the "
        "module will be disabled" +
        std::to_string(version));
    spdlog::warn("{} retries " + name + " left", count);
    foo("abc" + 1);
    spdlog::info("abc" + 1);
    add_path("prefix-" + name);
}
"#,
        );
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = &sif.log_statements;
        let patterns: Vec<&str> = src_refs.iter().map(|s| s.pattern().as_str()).collect();
        assert_eq!(
            patterns,
            vec![
                "(?s)^Failed to create proxy: (.*)$",
                "(?s)^server does not support the events; the module will be disabled(.*)$",
                "(?s)^(.*) retries (.*) left$",
            ]
        );
        assert_eq!(src_refs[0].level, LogLevel::Error);
        assert_eq!(src_refs[1].level, LogLevel::Error);
        assert_eq!(src_refs[2].level, LogLevel::Warn);
        assert_eq!(src_refs[2].vars, vec!["count"]);
    }

    #[test]
    fn test_extract_multiline_arg_exprs() {
        let code = CodeSource::from_string(
            &PathBuf::from("in-mem.java"),
            r#"
class Main {
  void run(Request request) {
    LOG.info("handling {} from {}",
        request
            .getPath(),
        request.getRemote(
            true));
  }
}
"#,
        );
        let stmts = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = stmts.log_statements;
        assert_eq!(
            src_refs[0].arg_exprs(),
            vec!["request.getPath()", "request.getRemote(true)"]
        );
    }

    #[test]
    fn test_extract_java_wrapped_message_edge_cases() {
        let code = CodeSource::from_string(
            &PathBuf::from("in-mem.java"),
            r#"
class Main {
  void run(String name, int count, Level level, Exception e) {
    LOG.info(String.format(FORMAT, "literal arg"));
    LOG.info(String.format("%2$s then %1$s, again %<s", name, count));
    LOG.info(String.format("{id} is %s", name));
    LOGGER.log(level, () -> "supplier with var level " + name);
    LOG.info(AUDIT_MARKER, String.format("audit %s", name));
    LOG.loadConfig(CONFIG_PATH);
    LOGGER.config("config message");
  }
}
"#,
        );
        let stmts = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        // The format is resolved with the other constants, but neither `AUDIT_MARKER` nor
        // `CONFIG_PATH` is a message.
        let refs: Vec<(&str, bool, LogLevel, &[String])> = stmts
            .message_refs
            .iter()
            .map(|r| (r.text.as_str(), r.printf, r.level, r.vars.as_slice()))
            .collect();
        assert_eq!(
            refs,
            vec![(
                "FORMAT",
                true,
                LogLevel::Info,
                &["\"literal arg\"".to_string()][..]
            )]
        );
        let src_refs = stmts.log_statements;
        let found: Vec<(&str, LogLevel)> = src_refs
            .iter()
            .map(|s| (s.pattern().as_str(), s.level))
            .collect();
        assert_eq!(
            found,
            vec![
                ("(?s)^(.*) then (.*), again (.*)$", LogLevel::Info),
                (r"(?s)^\{id\} is (.*)$", LogLevel::Info),
                ("(?s)^supplier with var level (.*)$", LogLevel::Unknown),
                ("(?s)^audit (.*)$", LogLevel::Info),
                ("(?s)^config message$", LogLevel::Info),
            ]
        );
        assert_eq!(src_refs[0].arg_exprs(), vec!["count", "name", "name"]);
        assert_eq!(src_refs[1].arg_exprs(), vec!["name"]);

        let line = "5 then bob, again bob";
        let log_ref = LogRefBuilder::new().with_body(Some(line)).build(line);
        let pairs: Vec<(String, String)> = extract_variables(&log_ref, &src_refs[0])
            .into_iter()
            .map(|pair| (pair.expr, pair.value))
            .collect();
        assert_eq!(
            pairs,
            vec![
                ("count".to_string(), "5".to_string()),
                ("name".to_string(), "bob".to_string()),
                ("name".to_string(), "bob".to_string()),
            ]
        );
    }

    #[test]
    fn test_level_from_name_not_logging() {
        for name in [
            "dialog->setErrorText",
            "dialog.show_warning",
            "catalog.add_info_entry",
            "logger.isDebugEnabled",
            "log_config",
        ] {
            assert_eq!(LogLevel::from_name(name), None, "{name}");
        }
        assert_eq!(
            LogLevel::from_name("logger.warning_once"),
            Some(LogLevel::Warn)
        );
        assert_eq!(LogLevel::from_name("log_warn_once"), Some(LogLevel::Warn));
        assert_eq!(LogLevel::from_name("config"), Some(LogLevel::Info));
        assert_eq!(
            LogLevel::from_level_arg("Level.CONFIG"),
            Some(LogLevel::Info)
        );
        assert_eq!(LogLevel::from_log_text("CONFIG"), Some(LogLevel::Info));
    }

    #[test]
    fn test_cpp_wrapped_message() {
        let code = CodeSource::from_string(
            &PathBuf::from("in-mem.cc"),
            r#"
void connect() {
    tr_logAddInfo(fmt::format("Cached {} global address {}", family, addr));
    tr_logAddError(_("Couldn't obtain source address"));
    tr_logAddWarn(fmt::format(fmt::runtime(_("Couldn't read '{path}'")), fmt::arg("path", name)));
    tr_logAddDebugTor(tor, fmt::format("Verifying {} pieces", count));
    tr_logAddTraceHand(this, "sending vc");
    label->setText(tr("not a log message"));
    auto msg = fmt::format("not logged {}", count);
    report(fmt::format("not a log message {}", count));
    m_dialog->setErrorText(fmt::format("Bad value {}", count));
    logger->info(fmt::runtime(_("Loaded {}")), "file.txt");
}
"#,
        );
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = &sif.log_statements;
        let found: Vec<(&str, LogLevel)> = src_refs
            .iter()
            .map(|s| (s.pattern().as_str(), s.level))
            .collect();
        assert_eq!(
            found,
            vec![
                ("(?s)^Cached (.*) global address (.*)$", LogLevel::Info),
                ("(?s)^Couldn't obtain source address$", LogLevel::Error),
                ("(?s)^Couldn't read '(.*)'$", LogLevel::Warn),
                ("(?s)^Verifying (.*) pieces$", LogLevel::Debug),
                ("(?s)^sending vc$", LogLevel::Trace),
                ("(?s)^not a log message (.*)$", LogLevel::Unknown),
                ("(?s)^Bad value (.*)$", LogLevel::Unknown),
                ("(?s)^Loaded (.*)$", LogLevel::Info),
            ]
        );
        assert_eq!(src_refs[5].category, MessageCategory::Format);
        assert_eq!(src_refs[5].call_name.as_deref(), Some("fmt::format"));
        assert_eq!(src_refs[6].category, MessageCategory::Format);
        assert_eq!(src_refs[7].vars, vec!["\"file.txt\""]);
        assert_eq!(src_refs[0].vars, vec!["family", "addr"]);
        assert_eq!(src_refs[3].vars, vec!["count"]);
    }

    #[test]
    fn test_cpp_returned_message() {
        let code = CodeSource::from_string(
            &PathBuf::from("in-mem.cc"),
            r#"
Result<std::string, user_message> com_unix_time(exec_context& ec) {
    if (bad) {
        return ec.make_error("invalid unix time -- {}", args[1]);
    }
    if (url.empty()) {
        return Err(lnav::console::user_message::error(
            "expecting a regex101.com URL to import"));
    }
    if (missing) {
        return Err(fmt::format(FMT_STRING("failed to find file: {} -- {}"), path, err));
    }
    msg = lnav::console::user_message::error("unexpected JSON value");
    tab->zErrMsg = sqlite3_mprintf("Environment variable names cannot contain '='");
    auto msg = fmt::format("not logged {}", count);
    auto it = m.find("key");
    auto rc = get_preferred("not an error");
    name = sqlite3_mprintf("not an error %s", x);
    return std::string("not a message");
}
"#,
        );
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let found: Vec<(&str, Option<&str>)> = sif
            .log_statements
            .iter()
            .map(|s| (s.pattern().as_str(), s.call_name.as_deref()))
            .collect();
        assert_eq!(
            found,
            vec![
                ("(?s)^invalid unix time -- (.*)$", Some("ec.make_error")),
                (
                    "(?s)^expecting a regex101\\.com URL to import$",
                    Some("lnav::console::user_message::error")
                ),
                ("(?s)^failed to find file: (.*) -- (.*)$", Some("Err")),
                (
                    "(?s)^unexpected JSON value$",
                    Some("lnav::console::user_message::error")
                ),
                (
                    "(?s)^Environment variable names cannot contain '='$",
                    Some("sqlite3_mprintf")
                ),
            ]
        );
        // `Err` makes an error, it is not a log call with a level.
        let err = &sif.log_statements[2];
        assert_eq!(err.category, MessageCategory::Error);
        assert_eq!(err.level, LogLevel::Unknown);
    }

    /// The patterns of the statements found in a C++ snippet.
    fn cpp_patterns(source: &str) -> Vec<String> {
        let code = CodeSource::from_string(&PathBuf::from("in-mem.cc"), source);
        // A file without any statements has no entry.
        extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .map(|sif| {
                sif.log_statements
                    .iter()
                    .map(|s| s.pattern().as_str().to_string())
                    .collect()
            })
            .unwrap_or_default()
    }

    /// The text of each source of a message found in a C++ snippet, with the line of its best
    /// candidate.
    fn cpp_find(source: &str, message: &str) -> Vec<(String, Option<usize>)> {
        let code = CodeSource::from_string(&PathBuf::from("in-mem.cc"), source);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        find_message_sources(sif.statements(), message)
            .iter()
            .map(|source| {
                (
                    source.text.clone(),
                    source.candidates.first().map(|stmt| stmt.line_no),
                )
            })
            .collect()
    }

    #[test]
    fn test_cpp_find_rewrapped_message() {
        // The message has two spaces after a sentence, but it was copied from a man page that
        // wrapped and indented it.  A generic statement matches the text as is, so the exact
        // whitespace is not enough.
        let source = r#"
void f() {
    help_text(":add-source-path")
        .with_summary(
            "Add a path to the source code that generated log messages.  "
            "Adding source allows lnav to more accurately extract values "
            "from log messages");
    status.set_value("%'d messages ", count);
}
"#;
        assert_eq!(
            cpp_find(
                source,
                "           Add a path to the source code that generated log messages.  Adding
           source allows lnav to more accurately extract values from log
           messages
"
            ),
            vec![(
                "Add a path to the source code that generated log messages. Adding source \
                 allows lnav to more accurately extract values from log messages"
                    .to_string(),
                Some(5)
            )]
        );
    }

    #[test]
    fn test_cpp_find_checks_value_kinds() {
        let source = r#"
void f() {
    status.set_value("%'d messages ", count);
    help_text(":filter-in").with_summary("Only show lines that match the given messages");
}
"#;
        // A grouped number is a value of `%'d`.
        assert_eq!(
            cpp_find(source, "1,234 messages"),
            vec![("1,234 messages".to_string(), Some(3))]
        );
        // Text is not, so the fragment of the other message is found instead.
        assert_eq!(
            cpp_find(source, "show lines that match the given messages"),
            vec![(
                "show lines that match the given messages".to_string(),
                Some(4)
            )]
        );
        // But it is better than nothing.
        assert_eq!(
            cpp_find(source, "Some other messages"),
            vec![("Some other messages".to_string(), Some(3))]
        );
    }

    #[test]
    fn test_cpp_find_fragment_skips_weaker_overlaps() {
        let source = r#"
void f() {
    one.append(" is already a named search");
    two.append(" is already a named search");
    um_error("a named search must have a name");
    log_info("%s: using %zu named search hits in [%d:%d)", a, b, c, d);
    um_error("Unable to open file");
}
"#;
        let code = CodeSource::from_string(&PathBuf::from("in-mem.cc"), source);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let found =
            find_message_sources(sif.statements(), "✘ error: “dup” is already a named search");
        let lines: Vec<(bool, Vec<usize>)> = found
            .iter()
            .map(|source| {
                (
                    source.partial,
                    source.candidates.iter().map(|stmt| stmt.line_no).collect(),
                )
            })
            .collect();
        // The statements that only share "a named search" or " named search", which the best
        // ones share too, are left out, but the ones that are as good are kept.
        assert_eq!(lines, vec![(true, vec![3, 4])]);
    }

    #[test]
    fn test_cpp_find_fragment_of_value() {
        let source = r#"
void f(attr_line_t& al) {
    al.append(" is already a named search");
}

void g() {
    err.set_value("error: %s", msg);
}
"#;
        let code = CodeSource::from_string(&PathBuf::from("in-mem.cc"), source);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let found =
            find_message_sources(sif.statements(), "✘ error: “dup” is already a named search");
        // The generic statement matches after the prefix, but its value is only partly from
        // another statement, which is found too.  The statements are in different functions,
        // so the pieces are not put together, and `"error: "` is too short to be a piece from
        // another function anyway.
        let last = found.last().unwrap();
        assert_eq!(last.candidates.first().map(|stmt| stmt.line_no), Some(7));
        let lines: Vec<(bool, Vec<usize>)> = last
            .causes
            .iter()
            .map(|cause| {
                (
                    cause.partial,
                    cause.candidates.iter().map(|stmt| stmt.line_no).collect(),
                )
            })
            .collect();
        assert_eq!(lines, vec![(true, vec![3])]);
    }

    // The tests below are known gaps, found by running `log2src find` on the expected error
    // output of lnav's tests.  They are expected to fail, so remove the `should_panic` when one
    // is fixed.

    #[test]
    #[should_panic(expected = "assertion `left == right` failed")]
    fn test_cpp_message_in_conditional_xfail() {
        // Each branch of the conditional is a message.
        let found = cpp_patterns(
            r#"
void list() {
    auto um = console::user_message::error(
        total == 0 ? "no running lnav instances were found"
                   : "no running lnav instances matched");
}
"#,
        );
        assert_eq!(
            found,
            vec![
                "(?s)^no running lnav instances were found$",
                "(?s)^no running lnav instances matched$",
            ]
        );
    }

    #[test]
    #[should_panic(expected = "assertion `left == right` failed")]
    fn test_cpp_message_in_brace_init_xfail() {
        // A result type that is made with a brace initializer.
        let found = cpp_patterns(
            r#"
scan_result scan(string_fragment line_frag) {
    if (!line_frag.startswith("{")) {
        return scan_no_match{"line is not a JSON object"};
    }
}
"#,
        );
        assert_eq!(found, vec!["(?s)^line is not a JSON object$"]);
    }

    #[test]
    #[should_panic(expected = "assertion `left == right` failed")]
    fn test_cpp_message_wrapped_in_builder_arg_xfail() {
        // The literal is wrapped in a constructor that is the argument of a builder method.
        let found = cpp_patterns(
            r#"
void check() {
    errors.emplace_back(
        lnav::console::user_message::error("invalid sample")
            .with_help(attr_line_t(
                "A timestamp needs to be captured in order for a "
                "line to be recognized as a log message")));
}
"#,
        );
        assert_eq!(
            found,
            vec![
                "(?s)^invalid sample$",
                "(?s)^A timestamp needs to be captured in order for a line to be recognized as a log message$",
            ]
        );
    }

    #[test]
    fn test_find_prefers_longer_prefix() {
        // The statement with the `: ` covers more of the message than the one without it, so
        // it wins, rather than splitting the message at the end of the shorter one.  The text
        // of the builder is from the whole chain of appends.
        let found = cpp_find(
            r#"
Result<void, user_message> exec(exec_context& ec) {
    return ec.make_error("unable to open file");
}
void open_files() {
    auto um = lnav::console::user_message::error(
        attr_line_t("unable to open file: ").append(lnav::roles::file(fn)));
}
"#,
            "unable to open file: badfilename",
        );
        assert_eq!(
            found,
            vec![("unable to open file: badfilename".to_string(), Some(7))]
        );
    }

    #[test]
    #[should_panic(expected = "assertion failed")]
    fn test_find_ignores_single_words_in_values_xfail() {
        // Statements that are a single word, like `"level"`, should not be matched to words
        // inside a quoted value, like a path.
        let sources = cpp_find(
            r#"
void report() {
    errors.emplace_back(attr_line_t("invalid value ").append_quoted(path));
    out.append("value");
    out.append("level");
}
"#,
            "invalid value “/invalid_props_log/value/log_level”",
        );
        assert!(sources
            .iter()
            .all(|(text, line)| line.is_none() || text.starts_with("invalid value")));
    }

    const CPP_SPLIT_ELSE_SOURCE: &str = r#"
    bool load(int fd) {
        int rc = 0;
        if (fd == 0) {
            rc = 1;
        }
    #ifdef HAVE_BZLIB_H // ü
        else if (fd == 1) {
            rc = 2;
        }
    #endif
        else {
            rc = 3;
        }
        log_debug("END load fd(%d): %d", fd, rc);
        return true;
    }
    "#;

    #[test]
    fn test_cpp_else_split_by_preproc() {
        let code = CodeSource::from_string(&PathBuf::from("in-mem.cc"), CPP_SPLIT_ELSE_SOURCE);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = &sif.log_statements;
        assert_eq!(src_refs.len(), 1);
        assert_eq!(src_refs[0].line_no, 15);
        assert_eq!(src_refs[0].text, r#""END load fd(%d): %d""#);
        assert_eq!(src_refs[0].vars, vec!["fd", "rc"]);
    }

    const CPP_SPLIT_ELSE_COMPLEX_SOURCE: &str = r#"
bool load(int fd) {
    int rc = 0;
    if (fd == 0) {
        rc = 1;
    }
#if defined(HAVE_BZLIB_H) && (BZ_VERSION >= 0x0106 || \
        !defined(_WIN32)) /* ü */
    else if (fd == 1) {
        rc = 2;
    }
#elif (defined(HAVE_ZLIB_H) && ZLIB_VERNUM > 0x1200) || defined(__APPLE__)
    else if (fd == 2) {
        rc = 4;
    }
#endif
    else {
        rc = 3;
    }
    log_debug("END load fd(%d): %d", fd, rc);
    return true;
}

int other(int x) {
    log_debug("second %d", x);
    return 1;
}
"#;

    #[test]
    fn test_cpp_else_split_by_complex_preproc() {
        let code =
            CodeSource::from_string(&PathBuf::from("in-mem.cc"), CPP_SPLIT_ELSE_COMPLEX_SOURCE);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = &sif.log_statements;
        assert_eq!(src_refs.len(), 2);
        assert_eq!(src_refs[0].line_no, 20);
        assert_eq!(src_refs[0].qualified_name, "load");
        assert_eq!(src_refs[0].vars, vec!["fd", "rc"]);
        assert_eq!(src_refs[1].line_no, 25);
        assert_eq!(src_refs[1].qualified_name, "other");
    }

    const CPP_SPLIT_SIGNATURE_SOURCE: &str = r#"
#ifdef WIN32
int load(int fd, HANDLE h) {
#else
int load(int fd) {
#endif
    log_debug("first %d", fd);
    return 0;
}

int other(int x) {
    log_debug("second %d", x);
    return 1;
}
"#;

    #[test]
    fn test_cpp_signature_split_by_preproc() {
        let code = CodeSource::from_string(&PathBuf::from("in-mem.cc"), CPP_SPLIT_SIGNATURE_SOURCE);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = &sif.log_statements;
        assert_eq!(src_refs.len(), 2);
        assert_eq!(src_refs[0].qualified_name, "load");
        assert_eq!(src_refs[1].qualified_name, "other");
    }

    #[test]
    fn test_cpp_nested_statements() {
        let code = CodeSource::from_string(&PathBuf::from("in-mem.cc"), CPP_NESTED_SOURCE);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = &sif.log_statements;
        let found: Vec<(usize, &str)> = src_refs
            .iter()
            .map(|s| (s.line_no, s.text.as_str()))
            .collect();
        assert_eq!(
            found,
            vec![
                (10, r#""sending line %d""#),
                (17, r#""kind one %d""#),
                (21, r#""positive line %d""#),
            ]
        );
    }

    #[test]
    fn test_basic_cpp() {
        let log_ref = LogRefBuilder::new().build("Hello, Steve!");
        let code = CodeSource::from_string(Path::new("in-mem.cc"), CPP_SOURCE);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = &sif.log_statements;
        assert_eq!(src_refs.len(), 1);
        let vars = extract_variables(&log_ref, &src_refs[0]);
        assert_eq!(
            vars,
            vec![VariablePair {
                expr: "argv[1]".to_string(),
                value: "Steve".to_string(),
                ambiguous: false,
            },]
        );
    }

    const C_SOURCE: &str = r#"
#include <stdio.h>
#include <inttypes.h>

LOG_DEFINE("not a log statement");

static struct node *
node_insert(struct node *list, const char *class, uint64_t size)
{
    struct node *new = calloc(1, sizeof(*new));

    if (new == NULL)
        fatal_fr(errno, "calloc %s", class);
    serverLog(LL_WARNING, "inserted %s with %" PRIu64 " bytes", class, size);
    debug3_f("list " "head %p", list);
    puts("abc" + size);
    return new;
}
"#;

    #[test]
    fn test_basic_c() {
        let code = CodeSource::from_string(Path::new("in-mem.c"), C_SOURCE);
        assert_eq!(code.info.language, SourceLanguage::C);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = &sif.log_statements;
        let summary: Vec<_> = src_refs
            .iter()
            .map(|s| {
                (
                    s.line_no,
                    s.level,
                    s.qualified_name.as_str(),
                    s.text.as_str(),
                )
            })
            .collect();
        assert_eq!(
            summary,
            vec![
                (13, LogLevel::Fatal, "node_insert", r#""calloc %s""#),
                (
                    14,
                    LogLevel::Warn,
                    "node_insert",
                    r#""inserted %s with %" PRIu64 " bytes""#
                ),
                (15, LogLevel::Debug, "node_insert", r#""list " "head %p""#),
            ]
        );
        assert_eq!(
            src_refs[0].name,
            "node_insert(struct node *list, const char *class, uint64_t size)"
        );
        assert_eq!(src_refs[0].vars, vec!["class".to_string()]);
        assert_eq!(
            src_refs[1].vars,
            vec!["class".to_string(), "size".to_string()]
        );

        let log_ref = LogRefBuilder::new().build("inserted widget with 42 bytes");
        let result = link_to_source(&log_ref, &sif).unwrap();
        assert_eq!(result.line_no, 14);
        assert_eq!(
            extract_variables(&log_ref, &result),
            vec![
                VariablePair {
                    expr: "class".to_string(),
                    value: "widget".to_string(),
                    ambiguous: false,
                },
                VariablePair {
                    expr: "size".to_string(),
                    value: "42".to_string(),
                    ambiguous: false,
                },
            ]
        );
    }

    #[test]
    fn test_c_header_language() {
        let c_header = "static inline void push(struct node *new, const char *class) {\n    log_info(\"push %s\", class);\n}\n";
        let code = CodeSource::from_string(Path::new("list.h"), c_header);
        assert_eq!(code.info.language, SourceLanguage::C);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = &sif.log_statements;
        assert_eq!(src_refs.len(), 1);
        assert_eq!(
            src_refs[0].name,
            "push(struct node *new, const char *class)"
        );
        assert_eq!(sif.language, SourceLanguage::C);

        for cpp_header in [
            "namespace net { void f(); }",
            "class Server : public Base {};",
            "template <typename T> T max(T a, T b);",
            "#include <string>\n",
            "void f() { std::cout << 1; }",
        ] {
            let code = CodeSource::from_string(Path::new("x.h"), cpp_header);
            assert_eq!(code.info.language, SourceLanguage::Cpp, "{cpp_header}");
        }
        let code = CodeSource::from_string(Path::new("x.hpp"), "int x;");
        assert_eq!(code.info.language, SourceLanguage::Cpp);
    }

    #[test]
    fn test_c_printf_extensions() {
        let code = CodeSource::from_string(
            Path::new("in-mem.c"),
            r#"
void f(const char *path, int a, int b, long total) {
    syslog(LOG_ERR, "open %s failed: %m", path);
    printf("%2$d before %1$d\n", a, b);
    log_info("total %'ld bytes", total);
    strcpy(buf, "default");
    strcat(path, "/");
    setenv("LANG", "C", 1);
    vsnprintf(buf, sizeof(buf), "formatted %d", a);
}
"#,
        );
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = &sif.log_statements;
        let patterns: Vec<(&str, MessageCategory)> = src_refs
            .iter()
            .map(|s| (s.pattern().as_str(), s.category))
            .collect();
        assert_eq!(
            patterns,
            vec![
                ("(?s)^open (.*) failed: (.*)$", MessageCategory::Log),
                (r"(?s)^(.*) before (.*?)\s*$", MessageCategory::Other),
                ("(?s)^total (.*) bytes$", MessageCategory::Log),
                ("(?s)^formatted (.*)$", MessageCategory::Format),
            ]
        );
        let pairs = |index: usize, line: &str| -> Vec<(String, String)> {
            let log_ref = LogRefBuilder::new().build(line);
            extract_variables(&log_ref, &src_refs[index])
                .into_iter()
                .map(|pair| (pair.expr, pair.value))
                .collect()
        };
        assert_eq!(
            pairs(0, "open /etc/x failed: No such file or directory"),
            vec![
                ("path".to_string(), "/etc/x".to_string()),
                (
                    "strerror(errno)".to_string(),
                    "No such file or directory".to_string()
                ),
            ]
        );
        assert_eq!(
            pairs(1, "2 before 1\n"),
            vec![
                ("b".to_string(), "2".to_string()),
                ("a".to_string(), "1".to_string()),
            ]
        );
        assert_eq!(
            pairs(2, "total 1,024 bytes"),
            vec![("total".to_string(), "1,024".to_string())]
        );
    }

    #[test]
    fn test_cpp_encoding_prefixes() {
        // The prefix is not part of the text, and the escapes are decoded the same.
        let patterns = cpp_patterns(
            r#"
void f() {
    log_error(u8"✘ handler %s exited", name);
    log_error(L"wide string %s", name);
    log_error(u"utf-16 string %s", name);
    log_error(U"utf-32 string %s", name);
    log_error(u8"joined " "pieces %s", name);
    log_error("\xe2\x9c\x98 byte escapes %s", name);
}
"#,
        );
        assert_eq!(
            patterns,
            vec![
                r"(?s)^✘ handler (.*) exited$",
                r"(?s)^wide string (.*)$",
                r"(?s)^utf-16 string (.*)$",
                r"(?s)^utf-32 string (.*)$",
                r"(?s)^joined pieces (.*)$",
                r"(?s)^✘ byte escapes (.*)$",
            ]
        );
    }

    #[test]
    fn test_c_escapes_and_placeholders() {
        let code = CodeSource::from_string(
            Path::new("in-mem.c"),
            r#"
void f(int n) {
    log_info("{literal} %d\e[0m", n);
}
"#,
        );
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = &sif.log_statements;
        assert_eq!(src_refs.len(), 1);
        // Braces are not placeholders in C.
        let log_ref = LogRefBuilder::new().build("{literal} 7\x1b[0m");
        let result = link_to_source(&log_ref, &sif).unwrap();
        assert_eq!(
            extract_variables(&log_ref, &result),
            vec![VariablePair {
                expr: "n".to_string(),
                value: "7".to_string(),
                ambiguous: false,
            }]
        );
    }

    const PYTHON_CONCAT_SOURCE: &str = r#"
def main(name, count, x):
    logger.info("first part "
                "second part %s", name)
    logger.info(f"user {name} " "has %d items", count)
    logger.info(r"C:\dir " "x\tz")
    logger.info(f"{{literal}} {name}")
    logger.info(R"raw\d {x}")
"#;

    #[test]
    fn test_python_concatenation() {
        let code = CodeSource::from_string(Path::new("in-mem.py"), PYTHON_CONCAT_SOURCE);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = &sif.log_statements;
        let patterns: Vec<&str> = src_refs.iter().map(|s| s.pattern().as_str()).collect();
        assert_eq!(
            patterns,
            vec![
                r"(?s)^first part second part (.*)$",
                r"(?s)^user (.*) has (.*) items$",
                r"(?s)^C:\\dir x\tz$",
                r"(?s)^\{literal\} (.*)$",
                r"(?s)^raw\\d \{x\}$",
            ]
        );
        assert_eq!((src_refs[0].line_no, src_refs[0].end_line_no), (3, 4));
        assert_eq!(src_refs[0].vars, vec!["name"]);

        let line = "user bob has 3 items";
        let log_ref = LogRefBuilder::new().with_body(Some(line)).build(line);
        assert_eq!(
            extract_variables(&log_ref, &src_refs[1]),
            vec![
                VariablePair {
                    expr: "name".to_string(),
                    value: "bob".to_string(),
                    ambiguous: false,
                },
                VariablePair {
                    expr: "count".to_string(),
                    value: "3".to_string(),
                    ambiguous: false,
                },
            ]
        );
        let line = "C:\\dir x\tz";
        assert!(src_refs[2].pattern().is_match(line));
    }

    const PYTHON_PARENTHESES_SOURCE: &str = r#"
def main(name, count, level, retry):
    logger.debug(
        (
            "user %s"
            " has %d items"
        ),
        name,
        count
    )
    logger.log(level, ("left %s"), name)
    logger.warning((f"no {name}"))
    logger.info(("job %s took %d" % (name, count)))
    logger.info(("{} is done".format(name)))
    logger.error((  # why
        ("nested %s")
    ), name)
    logger.info(("%(user)s left"), {"user": name})
    logger.info(("again" if retry else "first"), name)
    logger.info((name))
    raise ValueError(("bad name " "given"))
"#;

    #[test]
    fn test_python_parentheses() {
        let code = CodeSource::from_string(Path::new("in-mem.py"), PYTHON_PARENTHESES_SOURCE);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = &sif.log_statements;
        let found: Vec<_> = src_refs
            .iter()
            .map(|s| (s.line_no, s.pattern().as_str(), s.level))
            .collect();
        assert_eq!(
            found,
            vec![
                (5, r"(?s)^user (.*) has (.*) items$", LogLevel::Debug),
                (11, r"(?s)^left (.*)$", LogLevel::Unknown),
                (12, r"(?s)^no (.*)$", LogLevel::Warn),
                (13, r"(?s)^job (.*) took (.*)$", LogLevel::Info),
                (14, r"(?s)^(.*) is done$", LogLevel::Info),
                (16, r"(?s)^nested (.*)$", LogLevel::Error),
                (18, r"(?s)^(.*) left$", LogLevel::Info),
                (19, r"(?s)^again$", LogLevel::Info),
                (19, r"(?s)^first$", LogLevel::Info),
                (21, r"(?s)^bad name given$", LogLevel::Unknown),
            ]
        );
        assert_eq!(src_refs[0].vars, vec!["name", "count"]);
        assert_eq!(src_refs[1].vars, vec!["name"]);
        assert_eq!(src_refs[5].vars, vec!["name"]);
        let values =
            |index, line| extract_pairs("in-mem.py", PYTHON_PARENTHESES_SOURCE, index, line);
        assert_eq!(
            values(0, "user bob has 3 items"),
            pairs(&[("name", "bob"), ("count", "3")])
        );
        assert_eq!(
            values(3, "job sync took 5"),
            pairs(&[("name", "sync"), ("count", "5")])
        );
        assert_eq!(values(6, "bob left"), pairs(&[("name", "bob")]));
    }

    /// The line, level, and pattern of each statement in `source`.
    fn found_in(path: &str, source: &str) -> Vec<(usize, LogLevel, String)> {
        let code = CodeSource::from_string(Path::new(path), source);
        extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .map(|sif| sif.log_statements)
            .unwrap_or_default()
            .iter()
            .map(|s| {
                let pattern = s.pattern().as_str();
                let text = pattern.trim_start_matches("(?s)^").trim_end_matches('$');
                (s.line_no, s.level, text.to_string())
            })
            .collect()
    }

    fn found(expected: &[(usize, LogLevel, &str)]) -> Vec<(usize, LogLevel, String)> {
        expected
            .iter()
            .map(|(line, level, text)| (*line, *level, text.to_string()))
            .collect()
    }

    const PYTHON_CHOICE_SOURCE: &str = r#"
def main(title, migrating, msg, x):
    logger.error(
        "Error migrating %s: %s"
        if migrating  # a comment
        else "Error setting up %s: %s",
        title,
        x
    )
    logger.info(("a " "b") if x else msg, title)
    logger.info(f"one {x}" if x == 1 else ("two %d" % x) if x == 2 else "more")
    logger.log(logging.WARNING, ("odd" if x % 2 else "even"))
    logger.info(msg if x else title)
    logger.info("is %s", "on" if x else "off")
    parts.append("album" if x else "artist")
    raise ValueError("too low" if x < 0 else "too high")
"#;

    #[test]
    fn test_python_choice() {
        assert_eq!(
            found_in("in-mem.py", PYTHON_CHOICE_SOURCE),
            found(&[
                (4, LogLevel::Error, "Error migrating (.*): (.*)"),
                (6, LogLevel::Error, "Error setting up (.*): (.*)"),
                (10, LogLevel::Info, "a b"),
                (11, LogLevel::Info, "one (.*)"),
                (11, LogLevel::Info, "two (.*)"),
                (11, LogLevel::Info, "more"),
                (12, LogLevel::Warn, "odd"),
                (12, LogLevel::Warn, "even"),
                (14, LogLevel::Info, "is (off|on)"),
                (16, LogLevel::Unknown, "too low"),
                (16, LogLevel::Unknown, "too high"),
            ])
        );
        // Both have the values.
        for (index, line) in [
            (0, "Error migrating demo: bad"),
            (1, "Error setting up demo: bad"),
        ] {
            assert_eq!(
                extract_pairs("in-mem.py", PYTHON_CHOICE_SOURCE, index, line),
                pairs(&[("title", "demo"), ("x", "bad")])
            );
        }
        assert_eq!(
            extract_pairs("in-mem.py", PYTHON_CHOICE_SOURCE, 4, "two 2"),
            pairs(&[("x", "2")])
        );
    }

    /// A class's own `_log()` is logging, and what it puts in front of the message is a prefix.
    #[test]
    fn test_python_log_method() {
        let temp_dir = tempfile::tempdir().unwrap();
        let source = r#"
class Script:
    def run(self, what):
        self._log("Running %s", what, level=logging.DEBUG)
        self._login("Welcome back %s", what)
        self._log(logging.WARNING, "Level first %s", what)
        self._log(logging.ERROR, "Formatted {}".format(what))
        self._log("Stage %s", "a literal value")

    def _log(self, msg, *args, level=logging.INFO):
        msg = f"%s: {msg}"
        self._logger.log(level, msg, self.name, *args)
"#;
        fs::write(temp_dir.path().join("script.py"), source).unwrap();
        let matcher = matcher_for(temp_dir.path());
        let find = |msg| {
            let log_ref = LogRefBuilder::new().with_body(Some(msg)).build(msg);
            let mapping = matcher.match_log_statement(&log_ref, &LogMatchOptions::default())?;
            Some((
                mapping.src_ref?.line_no,
                mapping.prefix.map(str::to_string),
                mapping.variables,
            ))
        };
        let (line, prefix, variables) = find("lights: Running script sequence").unwrap();
        assert_eq!((line, prefix.as_deref()), (4, Some("lights")));
        assert_eq!(variables.len(), 1);
        assert_eq!(variables[0].value, "script sequence");
        assert!(find("Welcome back bob").is_none());
        assert_eq!(find("Level first bob").unwrap().0, 6);
        assert_eq!(find("Formatted bob").unwrap().0, 7);
        assert_eq!(find("Stage a literal value").unwrap().0, 8);
        // The value for the message is not a message.
        assert!(find("a literal value").is_none());
        let levels: Vec<(usize, LogLevel)> = matcher
            .statements()
            .map(|src_ref| (src_ref.line_no, src_ref.level))
            .filter(|(line_no, _)| (6..=8).contains(line_no))
            .sorted()
            .collect();
        assert_eq!(
            levels,
            vec![
                (6, LogLevel::Warn),
                (7, LogLevel::Error),
                (8, LogLevel::Unknown)
            ]
        );
    }

    #[test]
    fn test_python_comment_before_message() {
        let source = r#"
def main(name, level):
    logger.error(  # type: ignore[unreachable]
        "one %s", name
    )
    logger.log(  # why
        level,  # why not
        # really
        "two %s", name
    )
    logger.info(  # why
        "{} three".format(name)
    )
    raise ValueError(  # why
        ("four")
    )
"#;
        assert_eq!(
            found_in("in-mem.py", source),
            found(&[
                (4, LogLevel::Error, "one (.*)"),
                (9, LogLevel::Unknown, "two (.*)"),
                (12, LogLevel::Info, "(.*) three"),
                (15, LogLevel::Unknown, "four"),
            ])
        );
        assert_eq!(
            extract_pairs("in-mem.py", source, 1, "two bob"),
            pairs(&[("name", "bob")])
        );
    }

    const JAVA_CHOICE_SOURCE: &str = r#"
class Main {
  void run(boolean ok, String name, String msg) {
    logger.info(ok ? "started {}" : "failed {}", name);
    logger.log(Level.WARNING, ok ? "good " + name : ("bad"));
    logger.debug(() -> ok ? "lazy yes" : "lazy no");
    logger.warn(ok ? msg : "only {}", name);
    logger.info(ok ? msg : name);
    logger.info("is {}", ok ? "on" : "off");
    System.setProperty(name, ok ? "x one" : "x two");
    sql.append(ok ? " AND a" : " AND b");
    throw new IOException(ok ? "odd state" : "closed");
  }
  void values(boolean ok, String msg) {
    logger.info(MSG, ok ? "aon" : "aoff");
    logger.info(msg, ok ? "bon" : "boff");
    logger.info(AUDIT_MARKER, ok ? "marked yes" : "marked no");
  }
}
"#;

    #[test]
    fn test_java_choice() {
        assert_eq!(
            found_in("in-mem.java", JAVA_CHOICE_SOURCE),
            found(&[
                (4, LogLevel::Info, "started (.*)"),
                (4, LogLevel::Info, "failed (.*)"),
                (5, LogLevel::Warn, "good (.*)"),
                (5, LogLevel::Warn, "bad"),
                (6, LogLevel::Debug, "lazy yes"),
                (6, LogLevel::Debug, "lazy no"),
                (7, LogLevel::Warn, "only (.*)"),
                (9, LogLevel::Info, "is (off|on)"),
                (12, LogLevel::Unknown, "odd state"),
                (12, LogLevel::Unknown, "closed"),
                (17, LogLevel::Info, "marked yes"),
                (17, LogLevel::Info, "marked no"),
            ])
        );
        for (index, line) in [(0, "started db"), (1, "failed db"), (6, "only db")] {
            assert_eq!(
                extract_pairs("in-mem.java", JAVA_CHOICE_SOURCE, index, line),
                pairs(&[("name", "db")])
            );
        }
    }

    #[test]
    fn test_kotlin_choice() {
        let source = r#"
class Main {
  fun run(ok: Boolean, name: String, msg: String) {
    logger.info(if (ok) "started $name" else "failed $name")
    logger.warn(if (ok) { "good {}" } else if (name == "x") "bad {}" else msg, name)
    logger.debug { if (ok) "lazy yes" else "lazy no" }
  }
}
"#;
        assert_eq!(
            found_in("in-mem.kt", source),
            found(&[
                (4, LogLevel::Info, "started (.*)"),
                (4, LogLevel::Info, "failed (.*)"),
                (5, LogLevel::Warn, "good (.*)"),
                (5, LogLevel::Warn, "bad (.*)"),
                (6, LogLevel::Debug, "lazy yes"),
                (6, LogLevel::Debug, "lazy no"),
            ])
        );
        for (index, line) in [(1, "failed db"), (3, "bad db")] {
            assert_eq!(
                extract_pairs("in-mem.kt", source, index, line),
                pairs(&[("name", "db")])
            );
        }
    }

    #[test]
    fn test_c_family_choice() {
        let source = r#"
void run(bool ok, const char *name) {
    log_info(ok ? "started %s" : "failed %s", name);
    log_warn(LOG_CTX, ok ? "good " "one" : ("bad"));
    log_info("is %s", ok ? "on" : "off");
    log_info(ok ? name : NULL);
    log_info(fmt, name, name, ok ? "" : ", which is late");
    set_mode(ok ? "mode one" : "mode two");
    log_info(ok ? "began %s" : "ended %s", ok ? "aon" : "aoff");
    log_info(ok ? "x1 %s" : "x2 %s", ok ? name : "nope");
    log_info(fmt, ok ? "con" : "coff");
    log_info(get(ok), n == 1 ? "" : "s");
    print_error(name, n == 1 ? "x" : "ys");
    log_info(LOG_FMT, ok ? "don" : "doff");
    dev_info(&pdev->dev, ok ? "link up" : "link down");
    snprintf(buf, n, ok ? "yes %s" : "no %s", name);
    snprintf(buf, n, fmt, ok ? "eon" : "eoff");
    sprintf(buf, fmt, ok ? "fon" : "foff");
}
"#;
        for path in ["in-mem.c", "in-mem.cpp"] {
            assert_eq!(
                found_in(path, source),
                found(&[
                    (3, LogLevel::Info, "started (.*)"),
                    (3, LogLevel::Info, "failed (.*)"),
                    (4, LogLevel::Warn, "good one"),
                    (4, LogLevel::Warn, "bad"),
                    (5, LogLevel::Info, "is (off|on)"),
                    (9, LogLevel::Info, "began (aoff|aon)"),
                    (9, LogLevel::Info, "ended (aoff|aon)"),
                    (10, LogLevel::Info, "x1 (.*)"),
                    (10, LogLevel::Info, "x2 (.*)"),
                    (15, LogLevel::Info, "link up"),
                    (15, LogLevel::Info, "link down"),
                    (16, LogLevel::Unknown, "yes (.*)"),
                    (16, LogLevel::Unknown, "no (.*)"),
                ]),
                "{path}"
            );
            assert_eq!(
                extract_pairs(path, source, 1, "failed db"),
                pairs(&[("name", "db")])
            );
        }
    }

    /// A conditional before the message does not make the message a value.
    #[test]
    fn test_cpp_message_after_choice() {
        let source = r#"
void run(bool ok, int x, int y) {
    chassert(ok ? x <= y : has(x), fmt::format("Unexpected state {}", x));
    send(ErrorOrNoticeResponse(ok ? "57014" : "2F000", fmt::format("COPY failed: {}", x)));
}
"#;
        assert_eq!(
            found_in("in-mem.cpp", source),
            found(&[
                (3, LogLevel::Unknown, "Unexpected state (.*)"),
                (4, LogLevel::Unknown, "COPY failed: (.*)"),
            ])
        );
    }

    const PYTHON_SOURCE: &str = r#"
def main(args):
    logger.info("foo %s \N{greek small letter pi}", test_var)
    logging.info(f'Hello, {args[1]}!')
    logger.warning(f"warning message:\nlow disk space")
    logger.info(rf"""info message:
processing \started -- {args[0]}""")
"#;

    #[test]
    fn test_basic_python() {
        let log_ref = LogRefBuilder::new().build("foo bar π");
        let code = CodeSource::from_string(Path::new("in-mem.py"), PYTHON_SOURCE);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = &sif.log_statements;
        assert_yaml_snapshot!(sif.statements().collect::<Vec<_>>());
        let vars = extract_variables(&log_ref, &src_refs[0]);
        assert_eq!(
            vars,
            vec![VariablePair {
                expr: "test_var".to_string(),
                value: "bar".to_string(),
                ambiguous: false,
            },]
        );
    }

    fn qualified_names(filename: &str, source: &str) -> Vec<(String, String)> {
        let code = CodeSource::from_string(&PathBuf::from(filename), source);
        extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap()
            .log_statements
            .into_iter()
            .map(|s| (s.name, s.qualified_name))
            .collect()
    }

    fn pairs(expected: &[(&str, &str)]) -> Vec<(String, String)> {
        expected
            .iter()
            .map(|(name, qname)| (name.to_string(), qname.to_string()))
            .collect()
    }

    #[test]
    fn test_qualified_name_rust() {
        let source = r#"
mod net {
    struct Server;
    impl Server {
        fn handle(&self) {
            info!("handling");
        }
    }
    impl Drop for Server {
        fn drop(&mut self) {
            info!("dropping");
        }
    }
    trait Greet {
        fn greet(&self) {
            fn inner() {
                info!("inner");
            }
            let f = || info!("closure");
        }
    }
}
"#;
        assert_eq!(
            qualified_names("in-mem.rs", source),
            pairs(&[
                ("handle", "net::Server::handle"),
                ("drop", "net::<Server as Drop>::drop"),
                ("inner", "net::Greet::greet::inner"),
                ("greet", "net::Greet::greet"),
            ])
        );
    }

    #[test]
    fn test_qualified_name_java() {
        let source = r#"package com.example
    .net;

class Server {
    Server() {
        logger.info("constructing");
    }

    void handle() {
        logger.info("handling");
        Runnable r = () -> logger.info("lambda");
    }

    static class Inner {
        void run() {
            logger.info("inner");
        }
    }
}
"#;
        assert_eq!(
            qualified_names("Server.java", source),
            pairs(&[
                ("Server", "com.example.net.Server.Server"),
                ("handle", "com.example.net.Server.handle"),
                ("handle", "com.example.net.Server.handle"),
                ("run", "com.example.net.Server.Inner.run"),
            ])
        );
    }

    #[test]
    fn test_qualified_name_cpp() {
        let source = r#"
namespace net {
namespace {
void helper() {
    printf("helper");
}
}

class Server {
    void handle() {
        printf("handle");
    }
};

const char *Server::name(int x) const {
    printf("name %d", x);
}

Server &Server::self() {
    printf("self");
}
}
"#;
        assert_eq!(
            qualified_names("in-mem.cc", source),
            pairs(&[
                ("helper()", "net::(anonymous namespace)::helper"),
                ("handle()", "net::Server::handle"),
                ("Server::name(int x) const", "net::Server::name"),
                ("Server::self()", "net::Server::self"),
            ])
        );
    }

    #[test]
    fn test_qualified_name_python() {
        let source = r#"
logger.info("top")

class Server:
    def handle(self):
        logger.info("handle")

        def inner():
            logger.info("inner")
"#;
        assert_eq!(
            qualified_names("in-mem.py", source),
            pairs(&[
                ("<module>", "<module>"),
                ("handle", "Server.handle"),
                ("inner", "Server.handle.<locals>.inner"),
            ])
        );
    }

    #[test]
    fn test_name_cpp_namespace_scope() {
        let source = r#"
namespace net {
auto init = [] { LOG(INFO, "start"); };
}
"#;
        assert_eq!(
            qualified_names("in-mem.cc", source),
            pairs(&[("init", "net::init")])
        );
    }

    #[test]
    fn test_name_in_attribute() {
        let source = r#"
mod net {
    #[doc = my_macro!("in attr")]
    // a comment
    #[inline]
    fn handle() {}
}
"#;
        assert_eq!(
            qualified_names("in-mem.rs", source),
            pairs(&[("handle", "net::handle")])
        );
    }

    #[test]
    fn test_rust_concat_format() {
        let source = r#"
fn main() {
    info!(concat!("request ", "{} done"), id);
    warn!(concat!("x", env!("Y")));
    let p = Config::load(concat!("a", "b"));
}
"#;
        let code = CodeSource::from_string(&PathBuf::from("in-mem.rs"), source);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = &sif.log_statements;
        let patterns: Vec<&str> = src_refs.iter().map(|s| s.pattern().as_str()).collect();
        assert_eq!(patterns, vec![r"(?s)^request (.*) done$"]);
        assert_eq!(src_refs[0].level, LogLevel::Info);
        assert_eq!(src_refs[0].vars, vec!["id"]);
    }

    #[test]
    fn test_rust_tracing_events() {
        let source = r#"
fn main() {
    trace!(target: "gc", "saving last-use data");
    debug!(target: "net", "fetching {} from {url}", name);
    tracing::debug!(?path, %why, includes, "load config from file");
    trace!(token = t, count = ?self.items.len(), "finish");
    debug!(target: "x", pending);
    tracing::trace!(start = now().to_string());
    info!(r#type = kind, "typed");
    debug!(span = field::Empty, done, "with empty");
    tracing::event!(Level::WARN, retries, "giving up");
    tracing::event!(target: "y", tracing::Level::ERROR, "failed {}", code);
    warn!(target: "z", concat!("joined ", "{}"), v);
    info!("plain {}", x);
    debug!(1 + 2, "not a field");
}
"#;
        let code = CodeSource::from_string(&PathBuf::from("in-mem.rs"), source);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let mut stmts: Vec<_> = sif.log_statements.iter().collect();
        stmts.sort_by_key(|stmt| stmt.line_no);
        let actual: Vec<(&str, LogLevel, Vec<&str>)> = stmts
            .iter()
            .map(|stmt| (stmt.pattern().as_str(), stmt.level, stmt.arg_exprs()))
            .collect();
        assert_eq!(
            actual,
            vec![
                (r"(?s)^saving last-use data$", LogLevel::Trace, vec![]),
                (
                    r"(?s)^fetching (.*) from (.*)$",
                    LogLevel::Debug,
                    vec!["name", "url"]
                ),
                (
                    r"(?s)^load config from file path=(.*) why=(.*) includes=(.*)$",
                    LogLevel::Debug,
                    vec!["path", "why", "includes"]
                ),
                (
                    r"(?s)^finish token=(.*) count=(.*)$",
                    LogLevel::Trace,
                    vec!["t", "self.items.len()"]
                ),
                (r"(?s)^pending=(.*)$", LogLevel::Debug, vec!["pending"]),
                (
                    r"(?s)^start=(.*)$",
                    LogLevel::Trace,
                    vec!["now().to_string()"]
                ),
                (r"(?s)^typed type=(.*)$", LogLevel::Info, vec!["kind"]),
                (r"(?s)^with empty done=(.*)$", LogLevel::Debug, vec!["done"]),
                (
                    r"(?s)^giving up retries=(.*)$",
                    LogLevel::Warn,
                    vec!["retries"]
                ),
                (r"(?s)^failed (.*)$", LogLevel::Error, vec!["code"]),
                (r"(?s)^joined (.*)$", LogLevel::Warn, vec!["v"]),
                (r"(?s)^plain (.*)$", LogLevel::Info, vec!["x"]),
            ]
        );

        // The values of the fields are the variables, as `tracing-subscriber` prints them.
        let temp_dir = tempfile::tempdir().unwrap();
        fs::write(temp_dir.path().join("main.rs"), source).unwrap();
        let matcher = matcher_for(temp_dir.path());
        let match_message = |msg: &str| {
            let log_ref = LogRefBuilder::new().with_body(Some(msg)).build(msg);
            let mapping = matcher.match_log_statement(&log_ref, &LogMatchOptions::default())?;
            Some((
                mapping.src_ref?.line_no,
                mapping
                    .variables
                    .into_iter()
                    .map(|var| (var.expr, var.value))
                    .collect::<Vec<_>>(),
            ))
        };
        let pairs = |vars: &[(&str, &str)]| -> Vec<(String, String)> {
            vars.iter()
                .map(|(expr, value)| (expr.to_string(), value.to_string()))
                .collect()
        };
        assert_eq!(
            match_message(r#"load config from file path="/a/b" why=Cli includes=true"#),
            Some((
                5,
                pairs(&[("path", r#""/a/b""#), ("why", "Cli"), ("includes", "true")])
            ))
        );
        assert_eq!(
            match_message("pending=3"),
            Some((7, pairs(&[("pending", "3")])))
        );
    }

    #[test]
    fn test_name_outside_function() {
        // Statements outside of a function should not be named after the whole file, and
        // compile-time macros, like `env!()`, are not logging.
        let source = r#"
const VERSION: &str = env!("VERSION");
static DEFAULTS: &str = include_str!("defaults.toml");
static CONFIG: LazyLock<Config> = LazyLock::new(|| {
    info!("loading config");
    Config::load(concat!("a", "b"))
});
mod net {
    static NAME: LazyLock<String> = LazyLock::new(|| {
        debug!("naming");
        std::env!("NAME").to_string()
    });
}
"#;
        assert_eq!(
            qualified_names("in-mem.rs", source),
            pairs(&[("CONFIG", "CONFIG"), ("NAME", "net::NAME")])
        );
    }

    /// Map the message of each log statement, without quotes, to its block ID.
    fn block_ids(filename: &str, source: &str) -> HashMap<String, u32> {
        let code = CodeSource::from_string(&PathBuf::from(filename), source);
        extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap()
            .log_statements
            .into_iter()
            .map(|s| (s.text.trim_matches('"').to_string(), s.block_id))
            .collect()
    }

    /// Check that the statements in each group share a block and that the groups differ.
    fn assert_blocks(ids: &HashMap<String, u32>, groups: &[&[&str]]) {
        let mut seen = std::collections::HashSet::new();
        for group in groups {
            let id = ids[group[0]];
            for msg in &group[1..] {
                assert_eq!(
                    ids[*msg], id,
                    "{} should be in the block of {}",
                    msg, group[0]
                );
            }
            assert!(seen.insert(id), "{} should be in its own block", group[0]);
        }
        assert_eq!(
            ids.len(),
            groups.iter().map(|group| group.len()).sum::<usize>()
        );
    }

    #[test]
    fn test_block_id_rust() {
        let source = r#"
fn run(x: Result<(), ()>, c: bool) {
    info!("a");
    if c {
        info!("b");
    }
    info!("c");
    match x {
        Ok(_) => info!("d"),
        Err(_) => info!("e"),
    }
}
"#;
        assert_blocks(
            &block_ids("in-mem.rs", source),
            &[&["a", "c"], &["b"], &["d"], &["e"]],
        );
    }

    #[test]
    fn test_block_id_java() {
        let source = r#"
class Server {
    void handle(boolean x, int y) {
        logger.info("a");
        if (x) logger.info("b");
        else logger.info("c");
        for (int i = 0; i < y; i++) {
            logger.info("d");
        }
        logger.info("e");
        switch (y) {
            case 1:
                logger.info("f");
                break;
        }
    }
}
"#;
        assert_blocks(
            &block_ids("Server.java", source),
            &[&["a", "e"], &["b"], &["c"], &["d"], &["f"]],
        );
    }

    #[test]
    fn test_block_id_java_finally() {
        let source = r#"
class Server {
    void handle() {
        logger.info("a");
        try {
            logger.info("b");
        } catch (IOException e) {
            logger.info("c");
        } finally {
            logger.info("d");
        }
        try (Reader r = open()) {
            logger.info("e");
        } finally {
            logger.info("f");
        }
    }
}
"#;
        assert_blocks(
            &block_ids("Server.java", source),
            &[&["a"], &["b", "d"], &["c"], &["e", "f"]],
        );
    }

    #[test]
    fn test_block_id_cpp() {
        let source = r#"
void handle(bool x, int y) {
    printf("a");
    if (x) printf("b");
    while (y--) {
        printf("c");
    }
    printf("d");
    switch (y) {
        case 1:
            printf("e");
            break;
    }
}
"#;
        assert_blocks(
            &block_ids("in-mem.cc", source),
            &[&["a", "d"], &["b"], &["c"], &["e"]],
        );
    }

    #[test]
    fn test_block_id_cpp_preproc() {
        let source = r#"
void handle(bool x) {
    printf("a");
#ifdef X
    printf("b");
#elif defined(Y)
    printf("c");
#else
    printf("d");
#endif
    if (x) {
#if X
        printf("e");
#else
        printf("f");
#endif
    }
}
"#;
        assert_blocks(
            &block_ids("in-mem.cc", source),
            &[&["a", "b", "c", "d"], &["e", "f"]],
        );
    }

    #[test]
    fn test_block_id_python() {
        let source = r#"
logger.info("a")

def handle(x):
    logger.info("b")
    if x:
        logger.info("c")
    logger.info("d")
"#;
        let ids = block_ids("in-mem.py", source);
        assert_eq!(ids["a"], 0);
        assert_blocks(&ids, &[&["a"], &["b", "d"], &["c"]]);
    }

    #[test]
    fn test_block_id_python_finally() {
        let source = r#"
def handle():
    logger.info("a")
    try:
        logger.info("b")
    except IOError:
        logger.info("c")
    finally:
        logger.info("d")
"#;
        assert_blocks(
            &block_ids("in-mem.py", source),
            &[&["a"], &["b", "d"], &["c"]],
        );
    }

    const KOTLIN_SOURCE: &str = r#"package com.example

class Server {
    fun handle(user: User, count: Int, e: Exception) {
        logger.info("Started {} with {} threads", user.name, count)
        logger.info("Hello $user, you have ${user.messages.size} messages")
        logger.debug("Mixed {} and $count \$5\ttab", user)
        logger.info { "Lazy ${user.id}" }
        logger.error(e) { "Failed for $user" }
        logger.warn("Concat " + count + " items")
        logger.warn(e) {
            "Failed [count=${user.messages.size}] " +
                "after ${count / 1000.0} sec, " + count + " left"
        }
        logger.info("""raw $user""")
        println("not a log $user")
    }
}
"#;

    fn kotlin_statements() -> StatementsInFile {
        let code = CodeSource::from_string(Path::new("Server.kt"), KOTLIN_SOURCE);
        extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap()
    }

    fn kotlin_vars(src_ref: &Statement, line: &str) -> Vec<(String, String)> {
        let log_ref = LogRefBuilder::new().build(line);
        extract_variables(&log_ref, src_ref)
            .into_iter()
            .map(|pair| (pair.expr, pair.value))
            .collect()
    }

    #[test]
    fn test_basic_kotlin() {
        let sif = kotlin_statements();
        let src_refs = &sif.log_statements;
        assert_yaml_snapshot!(sif.statements().collect::<Vec<_>>());
        // The raw string and println() are skipped.
        assert_eq!(src_refs.len(), 7);
        assert_eq!(
            kotlin_vars(&src_refs[0], "Started api with 4 threads"),
            pairs(&[("user.name", "api"), ("count", "4")])
        );
        assert_eq!(
            kotlin_vars(&src_refs[1], "Hello bob, you have 3 messages"),
            pairs(&[("user", "bob"), ("user.messages.size", "3")])
        );
        assert_eq!(
            kotlin_vars(&src_refs[2], "Mixed bob and 7 $5\ttab"),
            pairs(&[("user", "bob"), ("count", "7")])
        );
        assert_eq!(
            kotlin_vars(&src_refs[3], "Lazy 42"),
            pairs(&[("user.id", "42")])
        );
        assert_eq!(
            kotlin_vars(&src_refs[4], "Failed for bob"),
            pairs(&[("user", "bob")])
        );
        assert_eq!(
            kotlin_vars(&src_refs[5], "Concat 9 items"),
            pairs(&[("count", "9")])
        );
        assert_eq!(
            kotlin_vars(&src_refs[6], "Failed [count=3] after 1.5 sec, 1500 left"),
            pairs(&[
                ("user.messages.size", "3"),
                ("count / 1000.0", "1.5"),
                ("count", "1500")
            ])
        );
    }

    #[test]
    fn test_kotlin_logger_in_a_field() {
        let code = CodeSource::from_string(
            Path::new("in-mem.kt"),
            r#"
class Main {
  fun run(name: String, count: Int) {
    this.logger.info("This $name")
    Message.logger.debug("Received: {}, v={}", name, count)
    outer.inner.LOG.warn { "Slow $name" }
    this@Main.log.error(e) { "Failed $name" }
    this.names.info("not a logger $name")
    logger.names.info("not a logger either $name")
    this.dialog.error("not a logger $name")
    loginService.error { "not a logger $name" }
    auditLogger.info { "Audit $name" }
    this.requestLog.warn("Request $name")
  }
}
"#,
        );
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let found: Vec<(&str, LogLevel, usize)> = sif
            .log_statements
            .iter()
            .map(|s| (s.pattern().as_str(), s.level, s.line_no))
            .collect();
        assert_eq!(
            found,
            vec![
                ("(?s)^This (.*)$", LogLevel::Info, 4),
                ("(?s)^Received: (.*), v=(.*)$", LogLevel::Debug, 5),
                ("(?s)^Slow (.*)$", LogLevel::Warn, 6),
                ("(?s)^Failed (.*)$", LogLevel::Error, 7),
                ("(?s)^Audit (.*)$", LogLevel::Info, 12),
                ("(?s)^Request (.*)$", LogLevel::Warn, 13),
            ]
        );
    }

    /// The pattern and the line of each log statement in a Kotlin file.
    fn kotlin_patterns(source: &str) -> Vec<(String, usize)> {
        let code = CodeSource::from_string(Path::new("in-mem.kt"), source);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        sif.log_statements
            .iter()
            .map(|s| (s.pattern().as_str().to_string(), s.line_no))
            .collect()
    }

    #[test]
    fn test_kotlin_logger_from_a_call() {
        let found = kotlin_patterns(
            r##"
class Main {
  fun run(name: String) {
    thisLogger().info("This $name")
    logger<Main>().debug { "Generic $name" }
    fileLogger().warn(e) { "File $name" }
    Logger.getInstance(Main::class.java).error("Instance $name", e)
    com.intellij.openapi.diagnostic.Logger
      .getInstance("#main")
      .warn("Qualified $name")
    LoggerFactory.getLogger(Main::class.java).info("Factory $name")
    this@Main.thisLogger().info("Labeled $name")
    names().info("not a logger $name")
    Names.getInstance(logger).info("not a logger $name")
    showDialog().error("not a logger $name")
    logger.names().info("not a logger $name")
    loginUtil().warn("not a logger $name")
  }
}
"##,
        );
        assert_eq!(
            found,
            [
                ("(?s)^This (.*)$", 4),
                ("(?s)^Generic (.*)$", 5),
                ("(?s)^File (.*)$", 6),
                ("(?s)^Instance (.*)$", 7),
                ("(?s)^Qualified (.*)$", 10),
                ("(?s)^Factory (.*)$", 11),
                ("(?s)^Labeled (.*)$", 12),
            ]
            .map(|(pattern, line)| (pattern.to_string(), line))
        );
    }

    #[test]
    fn test_kotlin_catches_on_their_own_lines() {
        let found = kotlin_patterns(
            r#"
class Main {
  private val text = """é }
    catch (this) $name"""

  fun run(name: String) {
    logger.info("Before $name")
    try {
      work()
    }
    catch (e: IOException) {
      logger.warn("First $name", e)
    }
    // The other ones, é
    catch (e: Exception) {
      logger.warn("Second $name", e)
    }
    catch (e: Throwable) {
      logger.error("Third $name", e)
    }
    finally {
      logger.info("Finally $name")
    }
  }

  fun after(name: String) {
    logger.info("After $name")
  }
}
"#,
        );
        assert_eq!(
            found,
            [
                ("(?s)^Before (.*)$", 7),
                ("(?s)^First (.*)$", 12),
                ("(?s)^Second (.*)$", 16),
                ("(?s)^Third (.*)$", 19),
                ("(?s)^Finally (.*)$", 22),
                ("(?s)^After (.*)$", 27),
            ]
            .map(|(pattern, line)| (pattern.to_string(), line))
        );
    }

    #[test]
    fn test_qualified_name_kotlin() {
        let source = r#"package com.example.net

class Server {
    constructor(x: Int) {
        logger.info("constructing")
    }

    init {
        logger.info("initializing")
    }

    fun handle() {
        logger.info("handling")
        val r = Runnable { logger.info("lambda") }
    }

    companion object {
        fun create() {
            logger.info { "creating" }
        }
    }
}

object Registry {
    fun register() {
        logger.info("registering")
    }
}

fun main() {
    logger.info("main")
}
"#;
        assert_eq!(
            qualified_names("my-server.kt", source),
            pairs(&[
                ("Server", "com.example.net.Server.Server"),
                ("Server", "com.example.net.Server.Server"),
                ("handle", "com.example.net.Server.handle"),
                ("handle", "com.example.net.Server.handle"),
                ("create", "com.example.net.Server.Companion.create"),
                ("register", "com.example.net.Registry.register"),
                ("main", "com.example.net.My_serverKt.main"),
            ])
        );
        let renamed = format!("@file:JvmName(\"Util\")\n{}", source);
        assert_eq!(
            qualified_names("main.kt", &renamed).last().unwrap().1,
            "com.example.net.Util.main"
        );
    }

    #[test]
    fn test_block_id_kotlin() {
        let source = r#"
fun handle(x: Boolean, y: Int) {
    logger.info("a")
    if (x) logger.info("b") else logger.info("c")
    for (i in 0 until y) {
        logger.info("d")
    }
    logger.info { "e" }
    when (y) {
        1 -> logger.info("f")
        else -> {
            logger.info("g")
        }
    }
    try {
        logger.info("h")
    } catch (e: Exception) {
        logger.error(e) { "i" }
    } finally {
        logger.info("j")
    }
    items.forEach { logger.info("k") }
}
"#;
        assert_blocks(
            &block_ids("in-mem.kt", source),
            &[
                &["a", "e"],
                &["b"],
                &["c"],
                &["d"],
                &["f"],
                &["g"],
                &["h", "j"],
                &["i"],
                &["k"],
            ],
        );
    }

    fn extract_pairs(path: &str, source: &str, index: usize, line: &str) -> Vec<(String, String)> {
        let log_ref = LogRefBuilder::new().build(line);
        let code = CodeSource::from_string(Path::new(path), source);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = &sif.log_statements;
        extract_variables(&log_ref, &src_refs[index])
            .into_iter()
            .map(|pair| (pair.expr, pair.value))
            .collect()
    }

    const JAVA_ADJACENT_SOURCE: &str = r#"
public class Adjacent {
    public void run() {
        log.debug("foo bar: {} {} {}", a, b, c);
        log.debug("sizes: {} {} {}", name, items.size(), other);
        log.debug("flags: {}{}", ready, map.isEmpty());
    }
}
"#;

    #[test]
    fn test_adjacent_java() {
        assert_eq!(
            extract_pairs(
                "in-mem.java",
                JAVA_ADJACENT_SOURCE,
                0,
                "foo bar: 1 2 [a, b]"
            ),
            pairs(&[("a", "1"), ("b", "2"), ("c", "[a, b]")])
        );
        assert_eq!(
            extract_pairs(
                "in-mem.java",
                JAVA_ADJACENT_SOURCE,
                0,
                "foo bar: {k=v, z=1} [x, y] 42"
            ),
            pairs(&[("a", "{k=v, z=1}"), ("b", "[x, y]"), ("c", "42")])
        );
        assert_eq!(
            extract_pairs(
                "in-mem.java",
                JAVA_ADJACENT_SOURCE,
                1,
                "sizes: hello world 5 foo bar"
            ),
            pairs(&[
                ("name", "hello world"),
                ("items.size()", "5"),
                ("other", "foo bar")
            ])
        );
        assert_eq!(
            extract_pairs("in-mem.java", JAVA_ADJACENT_SOURCE, 2, "flags: truefalse"),
            pairs(&[("ready", "true"), ("map.isEmpty()", "false")])
        );
        // Without any hints, the split is ambiguous and the earlier placeholder gets more.
        assert_eq!(
            extract_pairs(
                "in-mem.java",
                JAVA_ADJACENT_SOURCE,
                0,
                "foo bar: 1 hello world 3"
            ),
            pairs(&[("a", "1 hello"), ("b", "world"), ("c", "3")])
        );
    }

    const RUST_ADJACENT_SOURCE: &str = r#"
fn adjacent(mask: u32, name: &str, point: Point) {
    debug!("mask: {:x} {}", mask, name);
    debug!("point: {:?} {:?}", name, point);
    debug!("count: {} {}", name, v.len());
    debug!("trailing: {} {}\n", name, point);
    debug!("len: {} {}", v.len(), name);
    debug!("cast: {} {}", x as u8, name);
}
"#;

    #[test]
    fn test_adjacent_rust() {
        assert_eq!(
            extract_pairs("in-mem.rs", RUST_ADJACENT_SOURCE, 0, "mask: ff hello world"),
            pairs(&[("mask", "ff"), ("name", "hello world")])
        );
        assert_eq!(
            extract_pairs(
                "in-mem.rs",
                RUST_ADJACENT_SOURCE,
                1,
                r#"point: "a b" Point { x: 1, y: 2 }"#
            ),
            pairs(&[("name", r#""a b""#), ("point", "Point { x: 1, y: 2 }")])
        );
        assert_eq!(
            extract_pairs("in-mem.rs", RUST_ADJACENT_SOURCE, 2, "count: a b c 3"),
            pairs(&[("name", "a b c"), ("v.len()", "3")])
        );
        // The trailing newline is optional and is not part of the last value.
        for line in ["trailing: a [b, c]", "trailing: a [b, c]\n"] {
            assert_eq!(
                extract_pairs("in-mem.rs", RUST_ADJACENT_SOURCE, 3, line),
                pairs(&[("name", "a"), ("point", "[b, c]")])
            );
        }
        // The arguments of a macro are tokens, so they are parsed to get the kind of value.
        assert_eq!(
            extract_pairs("in-mem.rs", RUST_ADJACENT_SOURCE, 4, "len: 3 a b c"),
            pairs(&[("v.len()", "3"), ("name", "a b c")])
        );
        assert_eq!(
            extract_pairs("in-mem.rs", RUST_ADJACENT_SOURCE, 5, "cast: 7 a b"),
            pairs(&[("x as u8", "7"), ("name", "a b")])
        );
    }

    const CPP_ADJACENT_SOURCE: &str = r#"
    #include <stdio.h>

    int main(int argc, char* argv[]) {
        printf("got: %d %s %5d|", argc, argv[1], count);
        printf("char: %s%3c|", name, c);
        spdlog::info("day {:%Y-%m-%d} {}", tp, name);
        printf("padded: %5d|", count);
    }
    "#;

    #[test]
    fn test_adjacent_cpp() {
        assert_eq!(
            extract_pairs(
                "in-mem.cc",
                CPP_ADJACENT_SOURCE,
                0,
                "got: 1 hello world    42|"
            ),
            pairs(&[("argc", "1"), ("argv[1]", "hello world"), ("count", "42")])
        );
        assert_eq!(
            extract_pairs("in-mem.cc", CPP_ADJACENT_SOURCE, 1, "char: a b  z|"),
            pairs(&[("name", "a b"), ("c", "z")])
        );
        // A date/time spec does not end with a kind of value.
        assert_eq!(
            extract_pairs("in-mem.cc", CPP_ADJACENT_SOURCE, 2, "day 2026-10-25 a b"),
            pairs(&[("tp", "2026-10-25 a"), ("name", "b")])
        );
        // The padding is left out of the value even when there is only one placeholder.
        assert_eq!(
            extract_pairs("in-mem.cc", CPP_ADJACENT_SOURCE, 3, "padded:    42|"),
            pairs(&[("count", "42")])
        );
    }

    #[test]
    fn test_type_mismatch_still_matches() {
        // The format spec only helps split the values, so a value that does not look like the
        // spec still matches.
        let source = r#"
    int main() {
        printf("value: %f", x);
        printf("values: %f %s", x, name);
    }
    "#;
        assert_eq!(
            extract_pairs("in-mem.cc", source, 0, "value: -nan(ind)"),
            pairs(&[("x", "-nan(ind)")])
        );
        // With more than one placeholder, there is no split where the values match their kinds,
        // so the greedy split is used.
        assert_eq!(
            extract_pairs("in-mem.cc", source, 1, "values: -nan(ind) hello world"),
            pairs(&[("x", "-nan(ind) hello"), ("name", "world")])
        );
    }

    /// Extract the variables and get the names of the ones that are ambiguous.
    fn ambiguous_vars(path: &str, source: &str, index: usize, line: &str) -> Vec<String> {
        let log_ref = LogRefBuilder::new().build(line);
        let code = CodeSource::from_string(Path::new(path), source);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = &sif.log_statements;
        extract_variables(&log_ref, &src_refs[index])
            .into_iter()
            .filter(|pair| pair.ambiguous)
            .map(|pair| pair.expr)
            .collect()
    }

    #[test]
    fn test_ambiguous_variables() {
        let java = |index, line| ambiguous_vars("in-mem.java", JAVA_ADJACENT_SOURCE, index, line);
        // Every value could be different: "1 hello", "world", "3" or "1", "hello", "world 3".
        assert_eq!(
            java(0, "foo bar: 1 hello world 3"),
            vec!["a".to_string(), "b".to_string(), "c".to_string()]
        );
        // The brackets and the kinds of values leave only one valid split.
        assert!(java(0, "foo bar: 1 2 [a, b]").is_empty());
        assert!(java(1, "sizes: hello world 5 foo bar").is_empty());
        // There is only one way to split the line.
        assert!(java(0, "foo bar: 1 2 3").is_empty());

        let source = r#"
    int main() {
        printf("pair: %s %s, count=%d", a, b, count);
        printf("padded: %5d %5d|", x, y);
        printf("values: %f %s", x, name);
    }
    "#;
        let cpp = |index, line| ambiguous_vars("in-mem.cc", source, index, line);
        // Only the values next to each other are ambiguous.
        assert_eq!(
            cpp(0, "pair: a b c, count=5"),
            vec!["a".to_string(), "b".to_string()]
        );
        // Padding is not ambiguity.
        assert!(cpp(1, "padded:     1     2|").is_empty());
        // No split has values that look like their kinds.
        assert_eq!(
            cpp(2, "values: -nan(ind) hello world"),
            vec!["x".to_string(), "name".to_string()]
        );
    }

    #[test]
    fn test_ambiguous_json() {
        let pair = |ambiguous| VariablePair {
            expr: "a".to_string(),
            value: "1".to_string(),
            ambiguous,
        };
        assert_eq!(
            serde_json::to_string(&pair(false)).unwrap(),
            r#"{"expr":"a","value":"1"}"#
        );
        assert_eq!(
            serde_json::to_string(&pair(true)).unwrap(),
            r#"{"expr":"a","value":"1","ambiguous":true}"#
        );
    }

    #[test]
    fn test_empty_values() {
        let java = r#"
public class Empty {
    public void run() {
        log.info("user={} logged in", name);
        log.info("pair: [{}] [{}]", a, b);
    }
}
"#;
        assert_eq!(
            extract_pairs("in-mem.java", java, 0, "user= logged in"),
            pairs(&[("name", "")])
        );
        assert_eq!(
            extract_pairs("in-mem.java", java, 1, "pair: [] [x y]"),
            pairs(&[("a", ""), ("b", "x y")])
        );
        let rust = r#"
fn f(a: &str, b: u32) {
    debug!("a={} b={}", a, b);
}
"#;
        assert_eq!(
            extract_pairs("in-mem.rs", rust, 0, "a= b=2"),
            pairs(&[("a", ""), ("b", "2")])
        );
        let cpp = r#"
    int main() {
        printf("name: '%s'", name);
    }
    "#;
        assert_eq!(
            extract_pairs("in-mem.cc", cpp, 0, "name: ''"),
            pairs(&[("name", "")])
        );
        let python = r#"
def main(name):
    logger.info("name=%s.", name)
    logger.info(f"name={name}.")
"#;
        for index in [0, 1] {
            assert_eq!(
                extract_pairs("in-mem.py", python, index, "name=."),
                pairs(&[("name", "")])
            );
        }
        let kotlin = r#"
class Empty {
    fun run(name: String) {
        logger.info("name=$name.")
    }
}
"#;
        assert_eq!(
            extract_pairs("in-mem.kt", kotlin, 0, "name=."),
            pairs(&[("name", "")])
        );
    }

    #[test]
    fn test_escaped_braces() {
        let rust = r#"
fn f(x: &str) {
    debug!("set {{{}}}", x);
}
"#;
        assert_eq!(
            extract_pairs("in-mem.rs", rust, 0, "set {a b}"),
            pairs(&[("x", "a b")])
        );
        let cpp = r#"
    void f() {
        spdlog::info("map {{{}: {}}}", k, v);
    }
    "#;
        assert_eq!(
            extract_pairs("in-mem.cc", cpp, 0, "map {a: 1}"),
            pairs(&[("k", "a"), ("v", "1")])
        );
        let java = r#"
public class Braces {
    public void run() {
        log.info("json {\"a\": {}}", v);
    }
}
"#;
        assert_eq!(
            extract_pairs("in-mem.java", java, 0, r#"json {"a": 1}"#),
            pairs(&[("v", "1")])
        );
        let kotlin = r#"
class Braces {
    fun run(a: String, b: String) {
        logger.info("obj {} {{}}", a, b)
    }
}
"#;
        assert_eq!(
            extract_pairs("in-mem.kt", kotlin, 0, "obj a {b}"),
            pairs(&[("a", "a"), ("b", "b")])
        );
    }

    #[test]
    fn test_empty_values_ambiguous() {
        let source = r#"
public class Empty {
    public void run() {
        log.info("joined: {}{}", a, b);
        log.info("words: {} {}", a, b);
    }
}
"#;
        // Either value could be empty.
        assert_eq!(
            ambiguous_vars("in-mem.java", source, 0, "joined: ab"),
            vec!["a".to_string(), "b".to_string()]
        );
        // Neither value can be empty since the message does not have a space next to them.
        assert!(ambiguous_vars("in-mem.java", source, 1, "words: a b").is_empty());
        // The first value is empty.
        assert!(ambiguous_vars("in-mem.java", source, 1, "words:  b").is_empty());
    }

    #[test]
    fn test_prefer_fewer_placeholders() {
        let dir = tempfile::tempdir().unwrap();
        fs::write(
            dir.path().join("Done.java"),
            r#"
public class Done {
    public void run() {
        log.info("Done{}", suffix);
        log.info("Done");
    }
}
"#,
        )
        .unwrap();
        let matcher = matcher_for(dir.path());
        let line_of = |msg: &str| {
            let log_ref = LogRefBuilder::new().with_body(Some(msg)).build(msg);
            matcher
                .match_log_statement(&log_ref, &LogMatchOptions::default())
                .and_then(|mapping| mapping.src_ref.map(|src_ref| src_ref.line_no))
        };
        // Both statements match, but "Done{}" would need an empty value.
        assert_eq!(line_of("Done"), Some(5));
        assert_eq!(line_of("Done now"), Some(4));
    }

    #[test]
    fn test_prefer_non_empty_values() {
        let dir = tempfile::tempdir().unwrap();
        fs::write(
            dir.path().join("Failed.java"),
            r#"
public class Failed {
    public void run() {
        log.info("Failed: {} at {}", what, where);
        log.info("Failed: {}", what);
        log.info("Stopped {} at {}", what, where);
    }
}
"#,
        )
        .unwrap();
        let matcher = matcher_for(dir.path());
        let line_of = |msg: &str| {
            let log_ref = LogRefBuilder::new().with_body(Some(msg)).build(msg);
            matcher
                .match_log_statement(&log_ref, &LogMatchOptions::default())
                .and_then(|mapping| mapping.src_ref.map(|src_ref| src_ref.line_no))
        };
        // The higher quality statement would need an empty value.
        assert_eq!(line_of("Failed: x at "), Some(5));
        assert_eq!(line_of("Failed: x at y"), Some(4));
        // An empty value is fine when no other statement matches.
        assert_eq!(line_of("Stopped x at "), Some(6));

        // A line number is better evidence than whether a value is empty.
        let line_at = |msg: &str, lineno: usize| {
            let log_ref = LogRefBuilder::new()
                .with_file(Some("Failed.java"))
                .with_lineno(Some(lineno))
                .with_body(Some(msg))
                .build(msg);
            matcher
                .match_log_statement(&log_ref, &LogMatchOptions::default())
                .and_then(|mapping| mapping.src_ref.map(|src_ref| src_ref.line_no))
        };
        assert_eq!(line_at("Failed: x at ", 4), Some(4));
        assert_eq!(line_at("Failed: x at ", 5), Some(5));
        // The second time, the statement is found through the line number cache.
        assert_eq!(line_at("Failed: x at ", 4), Some(4));
        assert_eq!(line_at("Failed: x at ", 5), Some(5));
    }

    #[test]
    fn test_link_to_source_prefers_non_empty_values() {
        let code = CodeSource::from_string(
            Path::new("in-mem.java"),
            r#"
public class Done {
    public void run() {
        log.info("Done{}", suffix);
        log.info("Done");
    }
}
"#,
        );
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let line_of = |msg: &str| {
            let log_ref = LogRefBuilder::new().build(msg);
            link_to_source(&log_ref, &sif).map(|src_ref| src_ref.line_no)
        };
        assert_eq!(line_of("Done"), Some(5));
        assert_eq!(line_of("Done now"), Some(4));
    }

    const PYTHON_ADJACENT_SOURCE: &str = r#"
def main(args):
    logger.info(f"stats: {name} {count:d} {other}")
    logger.info("items: %s %s", len(items), rest)
    logger.info(f"bits: {mask:b} {name}")
    logger.info(f"day: {d:%Y-%m-%d}")
"#;

    #[test]
    fn test_adjacent_python() {
        assert_eq!(
            extract_pairs(
                "in-mem.py",
                PYTHON_ADJACENT_SOURCE,
                0,
                "stats: hello world 3 foo bar"
            ),
            pairs(&[
                ("name", "hello world"),
                ("count", "3"),
                ("other", "foo bar")
            ])
        );
        assert_eq!(
            extract_pairs(
                "in-mem.py",
                PYTHON_ADJACENT_SOURCE,
                1,
                "items: 3 ['a b', 'c']"
            ),
            pairs(&[("len(items)", "3"), ("rest", "['a b', 'c']")])
        );
        assert_eq!(
            extract_pairs("in-mem.py", PYTHON_ADJACENT_SOURCE, 2, "bits: 101 a b"),
            pairs(&[("mask", "101"), ("name", "a b")])
        );
        assert_eq!(
            extract_pairs("in-mem.py", PYTHON_ADJACENT_SOURCE, 3, "day: 2026-10-25"),
            pairs(&[("d", "2026-10-25")])
        );
    }

    const KOTLIN_ADJACENT_SOURCE: &str = r#"
class Adjacent {
    fun run(name: String, items: List<String>, other: String) {
        logger.info("sizes: $name ${items.size} $other")
    }
}
"#;

    #[test]
    fn test_adjacent_kotlin() {
        assert_eq!(
            extract_pairs(
                "in-mem.kt",
                KOTLIN_ADJACENT_SOURCE,
                0,
                "sizes: hello world 5 [a, b]"
            ),
            pairs(&[
                ("name", "hello world"),
                ("items.size", "5"),
                ("other", "[a, b]")
            ])
        );
    }

    #[test]
    fn test_adjacent_after_cache_round_trip() {
        let code = CodeSource::from_string(Path::new("in-mem.java"), JAVA_ADJACENT_SOURCE);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = &sif.log_statements;
        let encoded =
            bincode::serde::encode_to_vec(&src_refs[1], bincode::config::standard()).unwrap();
        let (decoded, _): (Statement, usize) =
            bincode::serde::decode_from_slice(&encoded, bincode::config::standard()).unwrap();
        let log_ref = LogRefBuilder::new().build("sizes: hello world 5 foo bar");
        let vars: Vec<(String, String)> = extract_variables(&log_ref, &decoded)
            .into_iter()
            .map(|pair| (pair.expr, pair.value))
            .collect();
        assert_eq!(
            vars,
            pairs(&[
                ("name", "hello world"),
                ("items.size()", "5"),
                ("other", "foo bar")
            ])
        );
    }

    const CPP_PERCENT_SOURCE: &str = r#"
    #include <stdio.h>

    int main(int argc, char* argv[]) {
        printf("100%% done in %d steps", steps);
        printf("[%*d] %s", width, value, name);
        printf("wrote%n %s", &count, name);
    }
    "#;

    #[test]
    fn test_percent_cpp() {
        assert_eq!(
            extract_pairs("in-mem.cc", CPP_PERCENT_SOURCE, 0, "100% done in 5 steps"),
            pairs(&[("steps", "5")])
        );
        assert_eq!(
            extract_pairs("in-mem.cc", CPP_PERCENT_SOURCE, 1, "[   42] bob"),
            pairs(&[("value", "42"), ("name", "bob")])
        );
        assert_eq!(
            extract_pairs("in-mem.cc", CPP_PERCENT_SOURCE, 2, "wrote bob"),
            pairs(&[("name", "bob")])
        );
    }

    const PYTHON_PERCENT_SOURCE: &str = r#"
def main(x, t, pct):
    logger.info("100% done")
    logger.info("50% done", exc_info=True)
    logger.info(f"{x} is 50% done")
    logger.info(f"{x} took %s", t)
    logger.info("%d%% done", pct)
"#;

    #[test]
    fn test_percent_python() {
        let code = CodeSource::from_string(Path::new("in-mem.py"), PYTHON_PERCENT_SOURCE);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = &sif.log_statements;
        let patterns: Vec<&str> = src_refs.iter().map(|s| s.pattern().as_str()).collect();
        assert_eq!(
            patterns,
            vec![
                r"(?s)^100% done$",
                r"(?s)^50% done$",
                r"(?s)^(.*) is 50% done$",
                r"(?s)^(.*) took (.*)$",
                r"(?s)^(.*)% done$",
            ]
        );
        assert_eq!(
            extract_pairs("in-mem.py", PYTHON_PERCENT_SOURCE, 2, "job is 50% done"),
            pairs(&[("x", "job")])
        );
        assert_eq!(
            extract_pairs("in-mem.py", PYTHON_PERCENT_SOURCE, 3, "job took 5s"),
            pairs(&[("x", "job"), ("t", "5s")])
        );
        assert_eq!(
            extract_pairs("in-mem.py", PYTHON_PERCENT_SOURCE, 4, "75% done"),
            pairs(&[("pct", "75")])
        );
    }

    fn extract_levels(path: &str, source: &str) -> Vec<(String, LogLevel)> {
        let code = CodeSource::from_string(Path::new(path), source);
        let mut sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        prune_log_calls(sif.statements_for_pruning().collect());
        sif.log_statements
            .into_iter()
            .map(|src_ref| (src_ref.text, src_ref.level))
            .collect()
    }

    #[test]
    fn test_kernel_level_args() {
        let code = CodeSource::from_string(
            Path::new("sd.c"),
            r#"
void sd(struct scsi_disk *sdkp, struct scsi_device *sdp, int wp, const char *name) {
    sd_printk(KERN_NOTICE, sdkp, "Write Protect is %s\n", wp ? "on" : "off");
    sdev_printk(KERN_ERR, sdp, "Unable to read %s\n", name);
    printk(KERN_INFO "Booting paravirtualized kernel on %s\n", name);
    printk(KERN_WARNING "disk %s is slow\n", name);
    printk(LOG_ERR "syslog style %s\n", name);
    printk(KERN_CONT " and more\n");
    printk(KERN_DEFAULT "no level %s\n", name);
    printk(PREFIX "not a level %s\n", name);
}
"#,
        );
        let mut sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        prune_log_calls(sif.statements_for_pruning().collect());
        let found: Vec<(String, LogLevel, MessageCategory)> = sif
            .log_statements
            .iter()
            .map(|stmt| (stmt.text.clone(), stmt.level, stmt.category))
            .collect();
        let expected = |text: &str, level, category| (text.to_string(), level, category);
        assert_eq!(
            found,
            vec![
                // The level is the argument in front of the message, so the call is logging
                // although its name has no level and its family has only one.
                expected(
                    "\"Write Protect is %s\\n\"",
                    LogLevel::Info,
                    MessageCategory::Log
                ),
                expected(
                    "\"Unable to read %s\\n\"",
                    LogLevel::Error,
                    MessageCategory::Log
                ),
                // The level is a macro in front of the string.
                expected(
                    "KERN_INFO \"Booting paravirtualized kernel on %s\\n\"",
                    LogLevel::Info,
                    MessageCategory::Log
                ),
                expected(
                    "KERN_WARNING \"disk %s is slow\\n\"",
                    LogLevel::Warn,
                    MessageCategory::Log
                ),
                expected(
                    "LOG_ERR \"syslog style %s\\n\"",
                    LogLevel::Error,
                    MessageCategory::Log
                ),
                // `KERN_CONT` and `KERN_DEFAULT` are not levels, and neither is any other macro.
                expected(
                    "KERN_CONT \" and more\\n\"",
                    LogLevel::Unknown,
                    MessageCategory::Other
                ),
                expected(
                    "KERN_DEFAULT \"no level %s\\n\"",
                    LogLevel::Unknown,
                    MessageCategory::Other
                ),
                expected(
                    "PREFIX \"not a level %s\\n\"",
                    LogLevel::Unknown,
                    MessageCategory::Other
                ),
            ]
        );
    }

    #[test]
    fn test_prune_log_calls() {
        let codes = [
            CodeSource::from_string(
                Path::new("a.c"),
                r#"
int main(int argc, char *argv[]) {
    log_debug("first debug message %d", argc);
    syslog(LOG_ERR, "syslog error message");
    syslog(LOG_INFO, "syslog info message");
    printf("plain message\n");
    ws_debug("ws debug message");
    ws_info("ws info message");
    luaL_error(L, "lua error message");
}
"#,
            ),
            CodeSource::from_string(
                Path::new("b.c"),
                r#"
void dissect(void) {
    ws_warning("ws warn message");
    ws_warning(_("ws wrapped message"));
    dissect_error("dissect error message");
    dissect_error(LOG_ERR, "dissect syslog message");
    dissect_info("dissect info message");
}
"#,
            ),
        ];
        let mut tree = SourceTree::new(SourceHierTree::from(Path::new("in-mem")));
        for sif in extract_logging(&codes, &ProgressTracker::new()) {
            tree.files_with_statements.insert(sif.id, sif);
        }
        // Pruning again, like after a file changes, starts over from the extracted levels.  The
        // statements are restored from their call names, so nothing else needs to be kept.
        tree.prune_log_calls();
        tree.prune_log_calls();
        assert_eq!(tree.languages, BTreeSet::from([SourceLanguage::C]));
        let found: Vec<(&str, Vec<(LogLevel, usize)>, Option<&str>, bool)> = tree
            .log_calls
            .iter()
            .map(|(name, log_call)| {
                (
                    name.as_str(),
                    log_call.levels.clone().into_iter().collect(),
                    log_call.family.as_deref(),
                    log_call.pruned,
                )
            })
            .collect();
        // `printf` has no level, so it is not identified as logging.  The `ws` family has two
        // levels other than `Info`, but `dissect` and `luaL` only have one.
        assert_eq!(
            found,
            vec![
                (
                    "dissect_error",
                    vec![(LogLevel::Error, 2)],
                    Some("dissect"),
                    true
                ),
                (
                    "dissect_info",
                    vec![(LogLevel::Info, 1)],
                    Some("dissect"),
                    true
                ),
                ("log_debug", vec![(LogLevel::Debug, 1)], None, false),
                (
                    "luaL_error",
                    vec![(LogLevel::Error, 1)],
                    Some("lua_l"),
                    true
                ),
                (
                    "syslog",
                    vec![(LogLevel::Info, 1), (LogLevel::Error, 1)],
                    None,
                    false
                ),
                ("ws_debug", vec![(LogLevel::Debug, 1)], Some("ws"), false),
                ("ws_info", vec![(LogLevel::Info, 1)], Some("ws"), false),
                ("ws_warning", vec![(LogLevel::Warn, 2)], Some("ws"), false),
            ]
        );
        let mut levels: Vec<(&str, LogLevel, MessageCategory)> = tree
            .files_with_statements
            .values()
            .flat_map(|sif| sif.statements())
            .map(|stmt| stmt.stmt)
            .map(|stmt| (stmt.text.as_str(), stmt.level, stmt.category))
            .collect();
        levels.sort();
        use MessageCategory::{Log, Other};
        assert_eq!(
            levels,
            vec![
                ("\"dissect error message\"", LogLevel::Unknown, Other),
                ("\"dissect info message\"", LogLevel::Unknown, Other),
                // The level from `LOG_ERR` is kept, although the family is pruned.
                ("\"dissect syslog message\"", LogLevel::Error, Log),
                ("\"first debug message %d\"", LogLevel::Debug, Log),
                ("\"lua error message\"", LogLevel::Unknown, Other),
                ("\"plain message\\n\"", LogLevel::Unknown, Other),
                ("\"syslog error message\"", LogLevel::Error, Log),
                ("\"syslog info message\"", LogLevel::Info, Log),
                ("\"ws debug message\"", LogLevel::Debug, Log),
                ("\"ws info message\"", LogLevel::Info, Log),
                ("\"ws warn message\"", LogLevel::Warn, Log),
                // A wrapped message is found for a family that is only known to be logging
                // after pruning.
                ("\"ws wrapped message\"", LogLevel::Warn, Log),
            ]
        );
    }

    /// The kernel's prints are logging even when a driver only uses one of them.
    #[test]
    fn test_prune_keeps_kernel_prints() {
        for call in ["dev_info", "dev_err", "netdev_dbg"] {
            let temp_dir = tempfile::tempdir().unwrap();
            fs::write(
                temp_dir.path().join("sensor.c"),
                format!(
                    r#"void probe(struct device *dev, int irq)
{{
    {call}(dev, "sensor ready on irq %d\n", irq);
    widget_error(dev, "widget text %d", irq);
}}
"#
                ),
            )
            .unwrap();
            let matcher = matcher_for(temp_dir.path());
            let categories: Vec<(usize, MessageCategory)> = matcher
                .statements()
                .map(|src_ref| (src_ref.line_no, src_ref.category))
                .sorted()
                .collect();
            assert_eq!(
                categories,
                vec![(3, MessageCategory::Log), (4, MessageCategory::Other)],
                "{call}"
            );
            assert_eq!(
                match_c_message(&matcher, "sensor ready on irq 5").map(|found| found.0),
                Some(3),
                "{call}"
            );
        }
    }

    #[test]
    fn test_categories_rust() {
        let code = CodeSource::from_string(
            Path::new("in-mem.rs"),
            r#"
#[derive(thiserror::Error, Debug)]
enum ConfigError {
    #[error("cannot read config {0}")]
    Read(String),
}

struct ParseError;

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "parse failed at {}", self.0)
    }
}

impl fmt::Display for Point {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "point ({}, {})", self.x, self.y)
    }
}

mod wire {
    impl<T> fmt::Display for super::FrameErr<T> {
        fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
            write!(f, "bad frame {}", self.0)
        }
    }
}

fn main() -> Result<()> {
    info!("starting up");
    log!(lvl, "level variable message");
    println!("plain output {}", 1);
    writeln!(out, "written output {}", 2)?;
    let path = format!("dir {}", 3);
    let f = File::open(&path).context("failed to open file")?;
    let g = File::open(&path).with_context(|| format!("failed to open {}", path))?;
    let h = File::open(&path).map_err(|e| format!("cannot open {}: {}", path, e))?;
    let v = parse(&path).expect("parse must succeed");
    if v.is_empty() {
        bail!("no values in {}", path);
    }
    if v.len() > 10 {
        return Err(format!("too many values in {}", path));
    }
    panic!("unreachable state {}", 4);
    custom_macro!("custom message {}", 5);
}
"#,
        );
        let mut sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        prune_log_calls(sif.statements_for_pruning().collect());
        let found: Vec<(&str, Option<&str>, MessageCategory)> = sif
            .statements()
            .map(|stmt| stmt.stmt)
            .map(|stmt| (stmt.text.as_str(), stmt.call_name.as_deref(), stmt.category))
            .collect();
        use MessageCategory::*;
        assert_eq!(
            found,
            vec![
                // An attribute is not mistaken for the `error!` macro.
                ("\"cannot read config {0}\"", Some("#[error]"), Error),
                // A `Display` impl for an error type is an error message.
                ("\"parse failed at {}\"", Some("write"), Error),
                ("\"point ({}, {})\"", Some("write"), Format),
                ("\"bad frame {}\"", Some("write"), Error),
                ("\"starting up\"", Some("info"), Log),
                ("\"level variable message\"", Some("log"), Log),
                ("\"plain output {}\"", Some("println"), Other),
                ("\"written output {}\"", Some("writeln"), Other),
                ("\"dir {}\"", Some("format"), Format),
                ("\"failed to open file\"", Some("context"), Error),
                // A `format!` is named after the call that consumes the message.
                ("\"failed to open {}\"", Some("with_context"), Error),
                ("\"cannot open {}: {}\"", Some("map_err"), Error),
                ("\"parse must succeed\"", Some("expect"), Error),
                ("\"no values in {}\"", Some("bail"), Error),
                ("\"too many values in {}\"", Some("Err"), Error),
                ("\"unreachable state {}\"", Some("panic"), Error),
                ("\"custom message {}\"", Some("custom_macro"), Other),
            ]
        );
    }

    #[test]
    fn test_find_message_sources() {
        let code = CodeSource::from_string(
            Path::new("in-mem.rs"),
            r#"
#[derive(thiserror::Error, Debug)]
enum StoreError {
    #[error("cannot open store at {0}")]
    Open(String),
}

fn load(path: &str) -> Result<()> {
    let store = Store::open(path).context("failed to load the cache")?;
    warn!("Unable to read file: {}", err);
    eprintln!("tool: error: {}", e);
    let key = format!("{}/{}", dir, name);
}
"#,
        );
        let mut sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        prune_log_calls(sif.statements_for_pruning().collect());
        // The text of each source with the line of its best candidate, and its causes.
        fn summary(sources: &[MessageSource]) -> Vec<(String, Option<usize>, Vec<String>)> {
            sources
                .iter()
                .map(|source| {
                    (
                        source.text.clone(),
                        source.candidates.first().map(|stmt| stmt.line_no),
                        source
                            .causes
                            .iter()
                            .map(|cause| {
                                let line = cause.candidates.first().map(|stmt| stmt.line_no);
                                format!("{} @ {:?}", cause.text, line)
                            })
                            .collect(),
                    )
                })
                .collect()
        }
        let find = |message: &str| summary(&find_message_sources(sif.statements(), message));

        // The value in a log message is found in an error that was made somewhere else.
        assert_eq!(
            find("Unable to read file: cannot open store at /var/cache"),
            vec![(
                "Unable to read file: cannot open store at /var/cache".to_string(),
                Some(10),
                vec!["cannot open store at /var/cache @ Some(4)".to_string()],
            )]
        );
        // A chain of errors, like anyhow's `{:#}`, is split when no statement matches it all.
        // The formatted message has too little literal text to be a source.
        assert_eq!(
            find("failed to load the cache: Permission denied (os error 13)"),
            vec![
                ("failed to load the cache".to_string(), Some(9), vec![]),
                ("Permission denied (os error 13)".to_string(), None, vec![]),
            ]
        );
        // The message of an error that is printed by itself.
        assert_eq!(
            find("tool: error: failed to load the cache"),
            vec![(
                "tool: error: failed to load the cache".to_string(),
                Some(11),
                vec!["failed to load the cache @ Some(9)".to_string()],
            )]
        );
        assert_eq!(find("nothing like this"), vec![]);
    }

    #[test]
    fn test_find_message_fragments() {
        let code = CodeSource::from_string(
            Path::new("in-mem.rs"),
            r#"
fn load(path: &str) -> Result<()> {
    let store = Store::open(path).context("failed to load the cache")?;
    bail!("cannot open the settings file at {}", path);
    warn!("Unable to read file: {}", err);
    bail!("cannot open config.toml (read-only) at {}", path);
    warn!(" is not a valid value for option ");
}
"#,
        );
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        // The text, line of the best candidate, and whether it is partial, for each source.
        let find = |message: &str| -> Vec<(String, Option<usize>, bool)> {
            find_message_sources(sif.statements(), message)
                .iter()
                .map(|source| {
                    (
                        source.text.clone(),
                        source.candidates.first().map(|stmt| stmt.line_no),
                        source.partial,
                    )
                })
                .collect()
        };

        // A message that was wrapped differently in a GUI.
        assert_eq!(
            find("cannot open the settings\n  file at /etc/app.toml"),
            vec![(
                "cannot open the settings file at /etc/app.toml".to_string(),
                Some(4),
                false
            )]
        );
        // A message with text put in front of it.
        assert_eq!(
            find("Error: failed to load the cache"),
            vec![
                ("Error".to_string(), None, false),
                ("failed to load the cache".to_string(), Some(3), false),
            ]
        );
        // Only part of a message was copied.
        assert_eq!(
            find("open the settings file"),
            vec![("open the settings file".to_string(), Some(4), true)]
        );
        // The end of one literal part and some of a value.
        assert_eq!(
            find("to read file: permission den"),
            vec![("to read file: permission den".to_string(), Some(5), true)]
        );
        // Text with characters that are special in a regex.
        assert_eq!(
            find("open config.toml (read-only)"),
            vec![("open config.toml (read-only)".to_string(), Some(6), true)]
        );
        assert_eq!(
            find("config.toml (read-only) at"),
            vec![("config.toml (read-only) at".to_string(), Some(6), true)]
        );
        // A message with values on both sides of a literal that ends with whitespace, whose
        // optional match is not part of the literal text.
        assert_eq!(
            find("“foolang” is not a valid value for option “/log/languages#”"),
            vec![(
                "“foolang” is not a valid value for option “/log/languages#”".to_string(),
                Some(7),
                true
            )]
        );
        // Too little in common.
        assert_eq!(find("the cache"), vec![]);
    }

    #[test]
    fn test_find_assembled_message() {
        let code = CodeSource::from_string(
            Path::new("in-mem.java"),
            r#"
class Meta {
    String procs(String schema) {
        StringBuilder sql = new StringBuilder("SELECT p.proname FROM pg_proc p WHERE p.oid > 0");
        if (schema != null) {
            sql.append(" AND n.nspname LIKE ?");
        }
        sql.append(" ORDER BY p.proname");
        return sql.toString();
    }
    String any(String table) {
        StringBuilder sql = new StringBuilder("SELECT " + table);
        sql.append(" AND n.nspname LIKE ?");
        return sql.toString();
    }
}
"#,
        );
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let find = |message: &str| -> Vec<(String, Option<usize>)> {
            find_message_sources(sif.statements(), message)
                .iter()
                .map(|source| {
                    (
                        source.text.clone(),
                        source.candidates.first().map(|stmt| stmt.line_no),
                    )
                })
                .collect()
        };

        // The pieces are from the function that built the text, even though another function
        // has one of them and a generic statement matches all of it.
        assert_eq!(
            find("SELECT p.proname FROM pg_proc p WHERE p.oid > 0 AND n.nspname LIKE ? ORDER BY p.proname"),
            vec![
                (
                    "SELECT p.proname FROM pg_proc p WHERE p.oid > 0".to_string(),
                    Some(4)
                ),
                ("AND n.nspname LIKE ?".to_string(), Some(6)),
                ("ORDER BY p.proname".to_string(), Some(8)),
            ]
        );
        // The text between the pieces is from somewhere else, like the value of the
        // placeholder at the end of `"SELECT " + table`.
        assert_eq!(
            find("SELECT pg_class AND n.nspname LIKE ? AND x = 1"),
            vec![
                ("SELECT".to_string(), Some(12)),
                ("pg_class".to_string(), None),
                ("AND n.nspname LIKE ?".to_string(), Some(13)),
                ("AND x = 1".to_string(), None),
            ]
        );
    }

    #[test]
    fn test_find_message_sources_unknown_prefix() {
        let code = CodeSource::from_string(
            Path::new("in-mem.c"),
            r#"
void announce(struct device *dev, const char *a, const char *b, int m) {
    pr_info("%s strings: %s\n", a, b);
    dev_info(dev, "New USB device strings: Mfr=%d\n", m);
}
"#,
        );
        let mut sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        prune_log_calls(sif.statements_for_pruning().collect());
        let find = |message: &str| -> Vec<(String, Option<usize>)> {
            find_message_sources(sif.statements(), message)
                .iter()
                .map(|source| {
                    (
                        source.text.clone(),
                        source.candidates.first().map(|stmt| stmt.line_no),
                    )
                })
                .collect()
        };
        // The device name that `dev_info()` adds is not from a statement, but the generic
        // statement that matches all of the message must not hide the one for the rest of it.
        assert_eq!(
            find("usb 1-5: New USB device strings: Mfr=3"),
            vec![
                ("usb 1-5".to_string(), None),
                ("New USB device strings: Mfr=3".to_string(), Some(4)),
            ]
        );
        // The generic statement is still used when nothing explains more of the message.
        assert_eq!(
            find("foo: bar strings: baz"),
            vec![("foo: bar strings: baz".to_string(), Some(3))]
        );
    }

    #[test]
    fn test_find_message_sources_like_match() {
        let code = CodeSource::from_string(
            Path::new("in-mem.rs"),
            r#"
#[derive(thiserror::Error, Debug)]
enum StepError {
    #[error("error in {0}")]
    In(String),
}

fn run(a: &str, b: &str) {
    warn!("{}: {}", a, b);
    warn!("server ready{}", a);
    info!("server ready");
}
"#,
        );
        let mut sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        prune_log_calls(sif.statements_for_pruning().collect());
        let find = |message: &str| -> Vec<(String, Option<usize>)> {
            find_message_sources(sif.statements(), message)
                .iter()
                .map(|source| {
                    (
                        source.text.clone(),
                        source.candidates.first().map(|stmt| stmt.line_no),
                    )
                })
                .collect()
        };
        // A wrapper that only adds the separator does not hide the parts of a chain.
        assert_eq!(
            find("error in step0: error in step1: error in step2"),
            vec![
                ("error in step0".to_string(), Some(4)),
                ("error in step1".to_string(), Some(4)),
                ("error in step2".to_string(), Some(4)),
            ]
        );
        // The best statement is the one that matching a log line would choose, which does not
        // need an empty value.
        let line = "server ready";
        let log_ref = LogRefBuilder::new().with_body(Some(line)).build(line);
        let matched = link_to_source(&log_ref, &sif).map(|stmt| stmt.line_no);
        assert_eq!(matched, Some(11));
        assert_eq!(find(line), vec![(line.to_string(), matched)]);
    }

    #[test]
    fn test_categories_python() {
        let code = CodeSource::from_string(
            Path::new("in-mem.py"),
            r#"
def load(path, count):
    logger.info("loading %s", path)
    logger.log(level, "level variable message")
    print("plain output", count)
    if count < 0:
        raise ValueError(f"negative count {count}")
    if count > 100:
        raise ConfigError("too many entries in {}".format(path)) from None
    if not path:
        raise RuntimeError("no path given for %s" % name)
    raise errors.LoadError("cannot load file")
"#,
        );
        let mut sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        prune_log_calls(sif.statements_for_pruning().collect());
        let found: Vec<(&str, Option<&str>, LogLevel, MessageCategory)> = sif
            .statements()
            .map(|stmt| stmt.stmt)
            .map(|stmt| {
                (
                    stmt.pattern().as_str(),
                    stmt.call_name.as_deref(),
                    stmt.level,
                    stmt.category,
                )
            })
            .collect();
        use MessageCategory::*;
        assert_eq!(
            found,
            vec![
                (
                    "(?s)^loading (.*)$",
                    Some("logger.info"),
                    LogLevel::Info,
                    Log
                ),
                (
                    "(?s)^level variable message$",
                    Some("logger.log"),
                    LogLevel::Unknown,
                    Log
                ),
                (
                    "(?s)^plain output$",
                    Some("print"),
                    LogLevel::Unknown,
                    Other
                ),
                (
                    "(?s)^negative count (.*)$",
                    Some("raise ValueError"),
                    LogLevel::Unknown,
                    Error
                ),
                (
                    "(?s)^too many entries in (.*)$",
                    Some("raise ConfigError"),
                    LogLevel::Unknown,
                    Error
                ),
                (
                    "(?s)^no path given for (.*)$",
                    Some("raise RuntimeError"),
                    LogLevel::Unknown,
                    Error
                ),
                (
                    "(?s)^cannot load file$",
                    Some("raise errors.LoadError"),
                    LogLevel::Unknown,
                    Error
                ),
            ]
        );
    }

    #[test]
    fn test_categories_java() {
        let code = CodeSource::from_string(
            Path::new("Loader.java"),
            r#"
class Loader {
    void load(String path, int count) throws IOException {
        log.info("loading {}", path);
        if (count < 0) {
            throw new IllegalArgumentException("negative count " + count);
        }
        if (count > 100) {
            throw new IOException(String.format("too many entries in %s", path));
        }
        throw new java.io.UncheckedIOException("cannot load file", cause);
    }
}
"#,
        );
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = &sif.log_statements;
        let found: Vec<(&str, Option<&str>, LogLevel, MessageCategory)> = src_refs
            .iter()
            .map(|stmt| {
                (
                    stmt.pattern().as_str(),
                    stmt.call_name.as_deref(),
                    stmt.level,
                    stmt.category,
                )
            })
            .collect();
        use MessageCategory::*;
        assert_eq!(
            found,
            vec![
                ("(?s)^loading (.*)$", Some("info"), LogLevel::Info, Log),
                (
                    "(?s)^negative count (.*)$",
                    Some("throw IllegalArgumentException"),
                    LogLevel::Unknown,
                    Error
                ),
                (
                    "(?s)^too many entries in (.*)$",
                    Some("throw IOException"),
                    LogLevel::Unknown,
                    Error
                ),
                (
                    "(?s)^cannot load file$",
                    Some("throw java.io.UncheckedIOException"),
                    LogLevel::Unknown,
                    Error
                ),
            ]
        );
    }

    #[test]
    fn test_categories_cpp() {
        let code = CodeSource::from_string(
            Path::new("in-mem.cc"),
            r#"
void load(const std::string &path, int count) {
    LOG_INFO("loading %s", path.c_str());
    printf("plain output %d\n", count);
    snprintf(buf, sizeof(buf), "%s/cache-%d", path.c_str(), count);
    report(fmt::format("cannot parse {}", path));
    if (count < 0) {
        throw std::runtime_error("negative count");
    }
    if (count > 100) {
        throw ConfigError(fmt::format("too many entries in {}", path));
    }
    g_set_error(error, G_IO_ERROR, G_IO_ERROR_FAILED, "Failed to open %s", path.c_str());
}
"#,
        );
        let mut sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        prune_log_calls(sif.statements_for_pruning().collect());
        let found: Vec<(&str, Option<&str>, MessageCategory)> = sif
            .statements()
            .map(|stmt| stmt.stmt)
            .map(|stmt| (stmt.text.as_str(), stmt.call_name.as_deref(), stmt.category))
            .collect();
        use MessageCategory::*;
        assert_eq!(
            found,
            vec![
                ("\"loading %s\"", Some("LOG_INFO"), Log),
                ("\"plain output %d\\n\"", Some("printf"), Other),
                ("\"%s/cache-%d\"", Some("snprintf"), Format),
                ("\"cannot parse {}\"", Some("fmt::format"), Format),
                (
                    "\"negative count\"",
                    Some("throw std::runtime_error"),
                    Error
                ),
                (
                    "\"too many entries in {}\"",
                    Some("throw ConfigError"),
                    Error
                ),
                ("\"Failed to open %s\"", Some("g_set_error"), Error),
            ]
        );
    }

    #[test]
    fn test_categories_cpp_translated() {
        let code = CodeSource::from_string(
            Path::new("in-mem.cc"),
            r#"
void load(const char *path, int count) {
    snprintf(buf, sizeof(buf), _("Could not open the file %s"), path);
    g_strdup_printf(_("Cannot load the profile %s"), path);
    g_set_error(error, G_IO_ERROR, G_IO_ERROR_FAILED, _("Failed to read the file %s"), path);
    throw std::runtime_error(_("bad configuration value"));
    label->setText(tr("not a message"));
}
"#,
        );
        let mut sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        prune_log_calls(sif.statements_for_pruning().collect());
        let found: Vec<(&str, Option<&str>, MessageCategory)> = sif
            .statements()
            .map(|stmt| stmt.stmt)
            .map(|stmt| {
                (
                    stmt.pattern().as_str(),
                    stmt.call_name.as_deref(),
                    stmt.category,
                )
            })
            .collect();
        use MessageCategory::*;
        // A translated message is kept for a call that formats or makes an error, but not
        // for other calls.
        assert_eq!(
            found,
            vec![
                (
                    "(?s)^Could not open the file (.*)$",
                    Some("snprintf"),
                    Format
                ),
                (
                    "(?s)^Cannot load the profile (.*)$",
                    Some("g_strdup_printf"),
                    Format
                ),
                (
                    "(?s)^Failed to read the file (.*)$",
                    Some("g_set_error"),
                    Error
                ),
                (
                    "(?s)^bad configuration value$",
                    Some("throw std::runtime_error"),
                    Error
                ),
            ]
        );
        assert_eq!(sif.statements().next().unwrap().vars, vec!["path"]);
    }

    #[test]
    fn test_format_consumers() {
        let code = CodeSource::from_string(
            Path::new("in-mem.rs"),
            r#"
fn check(p: &str) -> Result<()> {
    names.push(format!("failed to open the file {}", p));
    let path = PathBuf::from(format!("{}/sessions/{}.db", root, p));
    let f = File::open(p).with_context(|| format!("cannot read {}", p))?;
    bail!("failed to open the file {}", p);
}
"#,
        );
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = &sif.log_statements;
        let found: Vec<(usize, Option<&str>, MessageCategory)> = src_refs
            .iter()
            .map(|stmt| (stmt.line_no, stmt.call_name.as_deref(), stmt.category))
            .collect();
        // Only a `format!` passed to an error call is named after that call.
        assert_eq!(
            found,
            vec![
                (3, Some("format"), MessageCategory::Format),
                (4, Some("format"), MessageCategory::Format),
                (5, Some("with_context"), MessageCategory::Error),
                (6, Some("bail"), MessageCategory::Error),
            ]
        );
        let line = "failed to open the file /x";
        let log_ref = LogRefBuilder::new().with_body(Some(line)).build(line);
        assert_eq!(
            link_to_source(&log_ref, &sif).map(|src_ref| src_ref.line_no),
            Some(6)
        );
    }

    #[test]
    fn test_alnum_beats_punctuation() {
        let code = CodeSource::from_string(
            Path::new("in-mem.rs"),
            r#"
fn main() {
    info!("{}: {} [{}] ({})", a, b, c, d);
    info!("Done{}", rest);
}
"#,
        );
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let line = "Done: x [y] (z)";
        let log_ref = LogRefBuilder::new().with_body(Some(line)).build(line);
        // Both match, but the one with text wins over the one with more punctuation.
        assert_eq!(
            link_to_source(&log_ref, &sif).map(|src_ref| src_ref.line_no),
            Some(4)
        );
    }

    #[test]
    fn test_punctuation_needs_file_name() {
        let temp_dir = tempfile::tempdir().unwrap();
        fs::write(
            temp_dir.path().join("main.rs"),
            r#"
fn main() {
    info!("{}: {}", a, b);
    info!("--------");
    info!("{}-{} done", a, b);
}
"#,
        )
        .unwrap();
        let matcher = matcher_for(temp_dir.path());
        let best = |line: &str, file: Option<&str>, lineno: Option<usize>| {
            let log_ref = LogRefBuilder::new()
                .with_file(file)
                .with_lineno(lineno)
                .with_body(Some(line))
                .build(line);
            matcher
                .match_statement(&log_ref, false)
                .and_then(|found| matcher.statement(found.id))
                .map(|src_ref| src_ref.line_no)
        };
        let msg = "JDBC URL: jdbc:x";
        assert_eq!(best(msg, None, None), None);
        // A line number without a file name could be from any file.
        assert_eq!(best(msg, None, Some(3)), None);
        assert_eq!(best(msg, Some("Other.java"), Some(3)), None);
        assert_eq!(best(msg, Some("main.rs"), None), Some(3));
        assert_eq!(best(msg, Some("main.rs"), Some(3)), Some(3));
        // The log can be from another version of the file, where the statement is elsewhere.
        assert_eq!(best(msg, Some("main.rs"), Some(50)), Some(3));
        assert_eq!(best("--------", None, None), Some(4));
        assert_eq!(best("a-b done", None, None), Some(5));
    }

    #[test]
    fn test_fallback_quality() {
        let code = CodeSource::from_string(
            Path::new("in-mem.rs"),
            r#"
fn main() {
    let a = format!("{}/{}", dir, name);
    let b = format!("ready: {}", name);
    let c = format!("[{}] <{}> ({})", x, y, z);
}
"#,
        );
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let best = |line: &str| {
            let log_ref = LogRefBuilder::new().with_body(Some(line)).build(line);
            link_to_source(&log_ref, &sif).map(|src_ref| src_ref.line_no)
        };
        // Too little literal text to match a log message unless it is a log statement.
        assert_eq!(best("usr/bin"), None);
        assert_eq!(best("ready: now"), Some(4));
        // Enough punctuation, but no text.
        assert_eq!(best("[a] <b> (c)"), None);
    }

    #[test]
    fn test_match_prefers_log_category() {
        let code = CodeSource::from_string(
            Path::new("a.c"),
            r#"
int main(int argc, char *argv[]) {
    luaL_error(L, "cannot open file %s", argv[0]);
    log_warn("cannot open %s", argv[0]);
    luaL_error(L, "cannot parse %s", argv[0]);
    log_warn("server ready%s", argv[0]);
    luaL_error(L, "server ready");
}
"#,
        );
        let mut tree = SourceTree::new(SourceHierTree::from(Path::new("in-mem")));
        for sif in extract_logging(&[code], &ProgressTracker::new()) {
            tree.files_with_statements.insert(sif.id, sif);
        }
        tree.prune_log_calls();
        tree.rebuild_prefilter();
        let best_with = |line: &str, fallback: bool| {
            let log_ref = LogRefBuilder::new().with_body(Some(line)).build(line);
            tree.find_best_match(&log_ref, fallback)
                .map(|(src_ref, _)| (src_ref.line_no, src_ref.category))
        };
        let best = |line: &str| best_with(line, true);
        // The `luaL` family is pruned, so the log statement wins although the other one has
        // more literal text.
        assert_eq!(
            best("cannot open file foo"),
            Some((4, MessageCategory::Log))
        );
        // The other categories are still matched when no log statement does.
        assert_eq!(best("cannot parse foo"), Some((5, MessageCategory::Other)));
        // A log statement is used even if it only matches with an empty value and the other
        // statement matches without one.
        assert_eq!(best("server ready"), Some((6, MessageCategory::Log)));
        // Without the fallback, only the logging calls are used.
        assert_eq!(best_with("cannot parse foo", false), None);
        assert_eq!(
            best_with("cannot open file foo", false),
            Some((4, MessageCategory::Log))
        );
    }

    #[test]
    fn test_prefilter_single_byte_literals() {
        let code = CodeSource::from_string(
            &PathBuf::from("in-mem.c"),
            r#"
void f(const char *key, int value) {
    log_info("%s=%d", key, value);
    log_info("%s: %d", key, value);
}
"#,
        );
        let mut tree = SourceTree::new(SourceHierTree::from(Path::new("in-mem")));
        for sif in extract_logging(&[code], &ProgressTracker::new()) {
            tree.files_with_statements.insert(sif.id, sif);
        }
        tree.rebuild_prefilter();
        let candidates_in = |prefilter: &Prefilter, line: &str| {
            let log_ref = LogRefBuilder::new().with_body(Some(line)).build(line);
            tree.prefiltered_candidates(prefilter, &log_ref, line)
                .into_iter()
                .map(|(_, stmt)| stmt.line_no)
                .sorted()
                .collect::<Vec<_>>()
        };
        let candidates = |line: &str| candidates_in(tree.log_prefilter(), line);
        // The literal of the first statement is a single byte, which is looked up by byte
        // instead of in the automaton.
        assert_eq!(candidates("a=1"), vec![3]);
        assert_eq!(candidates("a: 1"), vec![4]);
        assert_eq!(candidates("a=b: 1="), vec![3, 4]);
        assert!(candidates("nothing").is_empty());
        // Neither has enough literal text to explain a part of a message.
        assert!(candidates_in(tree.find_prefilter(), "a=b: 1=").is_empty());
    }

    #[test]
    fn test_levels_rust() {
        let levels = extract_levels(
            "in-mem.rs",
            r#"
fn main() {
    trace!("trace message");
    debug!("debug message");
    info!("info message");
    log::warn!("warn message");
    tracing::error!("error message");
    println!("plain message");
    log::log!(Level::Warn, "log macro message");
    tracing::event!(tracing::Level::INFO, "event macro message");
    log!(lvl, "level variable message");
    log!(target: "app", "target message");
}
"#,
        );
        assert_eq!(
            levels,
            vec![
                ("\"trace message\"".to_string(), LogLevel::Trace),
                ("\"debug message\"".to_string(), LogLevel::Debug),
                ("\"info message\"".to_string(), LogLevel::Info),
                ("\"warn message\"".to_string(), LogLevel::Warn),
                ("\"error message\"".to_string(), LogLevel::Error),
                ("\"plain message\"".to_string(), LogLevel::Unknown),
                ("\"log macro message\"".to_string(), LogLevel::Warn),
                ("\"event macro message\"".to_string(), LogLevel::Info),
                ("\"level variable message\"".to_string(), LogLevel::Unknown),
            ]
        );
    }

    #[test]
    fn test_levels_java() {
        let levels = extract_levels(
            "in-mem.java",
            r#"
class Main {
    void run() {
        LOG.trace("trace message");
        log.debug("debug message");
        logger.info("info message");
        LOGGER.warn("warn message");
        LOG.error("error message");
        log.severe("severe message");
        LOG.fatal("fatal message");
        log.finest("finest message");
        log.log(Level.WARNING, "level arg message");
    }
}
"#,
        );
        assert_eq!(
            levels,
            vec![
                ("\"trace message\"".to_string(), LogLevel::Trace),
                ("\"debug message\"".to_string(), LogLevel::Debug),
                ("\"info message\"".to_string(), LogLevel::Info),
                ("\"warn message\"".to_string(), LogLevel::Warn),
                ("\"error message\"".to_string(), LogLevel::Error),
                ("\"severe message\"".to_string(), LogLevel::Error),
                ("\"fatal message\"".to_string(), LogLevel::Fatal),
                ("\"finest message\"".to_string(), LogLevel::Trace),
                ("\"level arg message\"".to_string(), LogLevel::Warn),
            ]
        );
    }

    #[test]
    fn test_levels_cpp() {
        let levels = extract_levels(
            "in-mem.cc",
            r#"
int main(int argc, char* argv[]) {
    spdlog::info("info message");
    logger->warn("warn message");
    SPDLOG_ERROR("error message");
    spdlog::critical("critical message");
    log_debug("lnav debug message");
    log_warning("lnav warn message");
    log_warn_once("suffix warn message");
    logger.warning_once("qualified suffix message");
    on_error_log("not a suffix log message");
    syslog(LOG_ERR, "syslog error message");
    spdlog::log(spdlog::level::trace, "spdlog trace message");
    report_error("not a log message");
    printf("plain message");
    log_info("conn error", "second message");
    logger->info(err, "variable arg message");
    logInfo("camel message");
    errors.error("not a log message either");
    qWarning("qt warn message");
    qCritical("qt critical message");
    g_message("glib message");
    g_warning("glib warn message");
    q_tool("not a qt log message");
    on_error("not a log message handler");
    x_y_debug("single letter prefix message");
}
"#,
        );
        assert_eq!(
            levels,
            vec![
                ("\"info message\"".to_string(), LogLevel::Info),
                ("\"warn message\"".to_string(), LogLevel::Warn),
                ("\"error message\"".to_string(), LogLevel::Error),
                ("\"critical message\"".to_string(), LogLevel::Fatal),
                ("\"lnav debug message\"".to_string(), LogLevel::Debug),
                ("\"lnav warn message\"".to_string(), LogLevel::Warn),
                ("\"suffix warn message\"".to_string(), LogLevel::Warn),
                ("\"qualified suffix message\"".to_string(), LogLevel::Warn),
                (
                    "\"not a suffix log message\"".to_string(),
                    LogLevel::Unknown
                ),
                ("\"syslog error message\"".to_string(), LogLevel::Error),
                ("\"spdlog trace message\"".to_string(), LogLevel::Trace),
                ("\"not a log message\"".to_string(), LogLevel::Unknown),
                ("\"plain message\"".to_string(), LogLevel::Unknown),
                ("\"conn error\"".to_string(), LogLevel::Info),
                ("\"second message\"".to_string(), LogLevel::Info),
                ("\"variable arg message\"".to_string(), LogLevel::Info),
                ("\"camel message\"".to_string(), LogLevel::Info),
                (
                    "\"not a log message either\"".to_string(),
                    LogLevel::Unknown
                ),
                ("\"qt warn message\"".to_string(), LogLevel::Warn),
                ("\"qt critical message\"".to_string(), LogLevel::Fatal),
                ("\"glib message\"".to_string(), LogLevel::Info),
                ("\"glib warn message\"".to_string(), LogLevel::Warn),
                ("\"not a qt log message\"".to_string(), LogLevel::Unknown),
                (
                    "\"not a log message handler\"".to_string(),
                    LogLevel::Unknown
                ),
                (
                    "\"single letter prefix message\"".to_string(),
                    LogLevel::Debug
                ),
            ]
        );
    }

    #[test]
    fn test_levels_python() {
        let levels = extract_levels(
            "in-mem.py",
            r#"
def main():
    logger.debug("debug message")
    logging.info("info message")
    logger.warning("warn message")
    self.log.error("error message")
    logger.exception("exception message")
    logger.critical("critical message")
    print("plain message")
    warnings.warn("deprecated message")
    parser.error("bad arg message")
    logger.log(logging.WARNING, "level arg message")
    logging.log(level, "level variable message")
"#,
        );
        assert_eq!(
            levels,
            vec![
                ("\"debug message\"".to_string(), LogLevel::Debug),
                ("\"info message\"".to_string(), LogLevel::Info),
                ("\"warn message\"".to_string(), LogLevel::Warn),
                ("\"error message\"".to_string(), LogLevel::Error),
                ("\"exception message\"".to_string(), LogLevel::Error),
                ("\"critical message\"".to_string(), LogLevel::Fatal),
                ("\"plain message\"".to_string(), LogLevel::Unknown),
                ("\"deprecated message\"".to_string(), LogLevel::Unknown),
                ("\"bad arg message\"".to_string(), LogLevel::Unknown),
                ("\"level arg message\"".to_string(), LogLevel::Warn),
                ("\"level variable message\"".to_string(), LogLevel::Unknown),
            ]
        );
    }

    #[test]
    fn test_link_to_source_by_level() {
        let code = CodeSource::from_string(
            Path::new("in-mem.rs"),
            r#"
fn main() {
    debug!("retry");
    warn!("retry");
}
"#,
        );
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let log_format: LogFormat = r"^(?<level>\w+) (?<body>.*)$".try_into().unwrap();
        for (line, expected) in [
            ("DEBUG retry", LogLevel::Debug),
            ("WARN retry", LogLevel::Warn),
        ] {
            let log_ref =
                LogRefBuilder::new().build_from_captures(log_format.captures(line).unwrap(), line);
            let result = link_to_source(&log_ref, &sif).unwrap();
            assert_eq!(result.level, expected, "{line}");
        }
    }

    #[test]
    fn test_with_log_level() {
        let code = CodeSource::from_string(
            Path::new("in-mem.rs"),
            r#"
fn main() {
    debug!("retry");
    warn!("retry");
}
"#,
        );
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        for level in [LogLevel::Debug, LogLevel::Warn] {
            let log_ref = LogRefBuilder::new()
                .with_log_level(Some(level))
                .with_body(Some("retry"))
                .build("retry");
            assert_eq!(log_ref.level(), Some(level));
            let result = link_to_source(&log_ref, &sif).unwrap();
            assert_eq!(result.level, level);
        }
        let log_ref = LogRefBuilder::new()
            .with_log_level(Some(LogLevel::Unknown))
            .build("retry");
        assert_eq!(log_ref.level(), None);
    }

    const TRACE: &str = r#"JvmPauseMonitor-n0: Started
java.lang.IllegalStateException: simulated failure for demo
    at org.example.Main.simulateError(Main.java:50)
    at org.example.Main.main(Main.java:41)
    at org.codehaus.mojo.exec.ExecJavaMojo$1.run(ExecJavaMojo.java:279)
    at java.base/java.lang.Thread.run(Thread.java:1447)
"#;

    #[test]
    fn test_backtrace_re() {
        let code = CodeSource::from_string(&PathBuf::from("in-mem.java"), TEST_PUNC_SRC);
        let log_ref = LogRefBuilder::new().with_body(Some(TRACE)).build(TRACE);
        assert_snapshot!(log_ref.line);
        assert_yaml_snapshot!(log_ref);
        let sif = extract_logging(&[code], &ProgressTracker::new())
            .pop()
            .unwrap();
        let src_refs = &sif.log_statements;
        assert_yaml_snapshot!(sif.statements().collect::<Vec<_>>());
        let vars = extract_variables(&log_ref, &src_refs[0]);
        assert_yaml_snapshot!(vars);
    }

    fn find_file_matcher() -> (tempfile::TempDir, LogMatcher) {
        let dir = tempfile::tempdir().unwrap();
        for rel in [
            "cmd/server/main.go",
            "src/main/java/com/foo/Bar.java",
            "src/main/java/com/other/Bar.java",
            "src/main/kotlin/com/MyCo/app/UserId.kt",
        ] {
            let path = dir.path().join(rel);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(&path, "class Bar {}\n").unwrap();
        }
        let mut log_matcher = LogMatcher::new();
        log_matcher.add_root(dir.path()).unwrap();
        let tracker = ProgressTracker::new();
        assert!(log_matcher.discover_sources(&tracker).is_empty());
        log_matcher.extract_log_statements(&tracker);
        (dir, log_matcher)
    }

    #[test]
    fn test_find_file() {
        let (dir, log_matcher) = find_file_matcher();
        let root = dir.path().canonicalize().unwrap();
        let canon =
            |found: Option<FoundFile>| found.map(|found| found.path.canonicalize().unwrap());
        let main_go = Some(root.join("cmd/server/main.go"));

        // Files in languages that are not scanned for log statements are found too.
        assert_eq!(
            canon(log_matcher.find_file(Path::new("cmd/server/main.go"))),
            main_go
        );
        assert_eq!(
            canon(log_matcher.find_file(Path::new("./cmd/server/main.go"))),
            main_go
        );
        // An absolute path from another machine is matched by its suffix.
        assert_eq!(
            canon(log_matcher.find_file(Path::new("/build/agent/work/cmd/server/main.go"))),
            main_go
        );
        assert!(log_matcher
            .find_file(Path::new("cmd/server/missing.go"))
            .is_none());

        let foo_bar = Some(root.join("src/main/java/com/foo/Bar.java"));
        // The longest matching suffix wins.
        assert_eq!(
            canon(log_matcher.find_file(Path::new("x/foo/Bar.java"))),
            foo_bar
        );
        // Both Bar.java files match only by name, so it is ambiguous.
        assert!(log_matcher
            .find_file(Path::new("com/zzz/Bar.java"))
            .is_none());
        // A bare name is matched completely by both, so the first one is picked.
        assert_eq!(canon(log_matcher.find_file(Path::new("Bar.java"))), foo_bar);

        // A relative path's directories say where the file is: the only main.go is in another
        // directory, so it isn't this one.
        assert!(log_matcher
            .find_file(Path::new("net/other/main.go"))
            .is_none());
        // An absolute path from another machine can fall back to the file name alone.
        assert_eq!(
            canon(log_matcher.find_file(Path::new("/build/agent/main.go"))),
            main_go
        );
        // A Windows path, as in a .NET trace.
        assert_eq!(
            canon(log_matcher.find_file(Path::new(r"C:\build\agent\cmd\server\main.go"))),
            main_go
        );
        assert_eq!(
            canon(log_matcher.find_file(Path::new(r"cmd\server\main.go"))),
            main_go
        );
    }

    /// Files that can't be read and names that aren't UTF-8 or that contain a `\\` are found,
    /// and unsupported files are counted as changes so that the cache is written.
    #[cfg(unix)]
    #[test]
    fn test_find_file_any_name() {
        use std::os::unix::ffi::OsStrExt;
        use std::os::unix::fs::PermissionsExt;

        let dir = tempfile::tempdir().unwrap();
        let root = dir.path().canonicalize().unwrap();
        fs::create_dir(root.join("src")).unwrap();
        let locked = root.join("src/locked.c");
        fs::write(&locked, "void f(void) {}\n").unwrap();
        fs::set_permissions(&locked, fs::Permissions::from_mode(0o000)).unwrap();
        let latin1 = root.join("src").join(OsStr::from_bytes(b"caf\xe9.c"));
        // Some file systems, like APFS, refuse names that aren't UTF-8.
        let latin1 = fs::write(&latin1, "void g(void) {}\n").ok().map(|_| latin1);
        let backslash = root.join("src/a\\b.c");
        fs::write(
            &backslash,
            "void h(int x) {\n    printf(\"hello %d\\n\", x);\n}\n",
        )
        .unwrap();
        fs::write(root.join("notes.txt"), "notes\n").unwrap();

        let tracker = ProgressTracker::new();
        let mut log_matcher = LogMatcher::new();
        log_matcher.add_root(&root).unwrap();
        assert!(log_matcher.discover_sources(&tracker).is_empty());
        let summary = log_matcher.extract_log_statements(&tracker);
        let readable = fs::File::open(&locked).is_ok();
        assert_eq!(summary.errors.is_empty(), readable);
        assert_eq!(summary.unsupported, 1);

        fn found(matcher: &LogMatcher, path: &Path) -> Option<PathBuf> {
            matcher.find_file(path).map(|found| found.path.to_owned())
        }
        assert_eq!(found(&log_matcher, &locked), Some(locked.clone()));
        if let Some(latin1) = &latin1 {
            assert_eq!(found(&log_matcher, latin1), Some(latin1.clone()));
        }
        assert_eq!(found(&log_matcher, &backslash), Some(backslash.clone()));
        assert!(log_matcher
            .find_file(&backslash)
            .unwrap()
            .statements()
            .is_some());
        assert_eq!(
            found(&log_matcher, &root.join("notes.txt")),
            Some(root.join("notes.txt"))
        );

        // The unreadable file is tried again, and is still only indexed once.
        assert!(log_matcher.discover_sources(&tracker).is_empty());
        log_matcher.extract_log_statements(&tracker);
        let coll = log_matcher.roots.values().next().unwrap();
        assert_eq!(coll.found_files.files[OsStr::new("locked.c")].len(), 1);

        fs::remove_file(root.join("notes.txt")).unwrap();
        assert!(log_matcher.discover_sources(&tracker).is_empty());
        let summary = log_matcher.extract_log_statements(&tracker);
        assert_eq!(summary.unsupported, 1);
        assert!(summary.changes() > 0);
        assert_eq!(found(&log_matcher, &root.join("notes.txt")), None);
        fs::set_permissions(&locked, fs::Permissions::from_mode(0o644)).unwrap();
    }

    /// The directories are stored once, also after loading the cache, and a root can be a file.
    #[test]
    fn test_find_file_dirs() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path().canonicalize().unwrap().join("root");
        fs::create_dir_all(root.join("src")).unwrap();
        fs::write(root.join("src/a.c"), "void f(void) {}\n").unwrap();
        fs::write(root.join("top.c"), "void g(void) {}\n").unwrap();
        let cache = Cache {
            location: dir.path().join("cache"),
        };
        let tracker = ProgressTracker::new();
        let mut matcher = LogMatcher::new();
        matcher.add_root(&root).unwrap();
        assert!(matcher.discover_sources(&tracker).is_empty());
        matcher.extract_log_statements(&tracker);
        matcher.cache_to(&cache, &tracker).unwrap();

        let mut cached = LogMatcher::new();
        cached.add_root(&root).unwrap();
        assert!(cached.load_from_cache(&cache, &tracker).is_empty());
        fs::write(root.join("src/b.txt"), "notes\n").unwrap();
        assert!(cached.discover_sources(&tracker).is_empty());
        cached.extract_log_statements(&tracker);
        let coll = cached.roots.values().next().unwrap();
        let mut dirs = coll.found_files.dirs.clone();
        dirs.sort();
        assert_eq!(dirs, [OsString::new(), OsString::from("src")]);
        for path in [
            root.join("src/a.c"),
            root.join("src/b.txt"),
            root.join("top.c"),
        ] {
            assert_eq!(cached.find_file(&path).map(|found| found.path), Some(path));
        }

        let mut single = LogMatcher::new();
        single.add_root(&root.join("top.c")).unwrap();
        assert!(single.discover_sources(&tracker).is_empty());
        single.extract_log_statements(&tracker);
        assert_eq!(
            single.find_file(Path::new("top.c")).map(|found| found.path),
            Some(root.join("top.c"))
        );
    }

    #[test]
    fn test_from_windows_path() {
        let cases = [
            (r"C:\build\agent\main.go", Some("/build/agent/main.go")),
            (r"c:\src\App\Program.cs", Some("/src/App/Program.cs")),
            (r"C:\", Some("/")),
            (r"cmd\server\main.go", Some("cmd/server/main.go")),
            (r"\\server\share\App.cs", Some("//server/share/App.cs")),
            // Not Windows paths, so they are left alone.
            ("cmd/server/main.go", None),
            (r"C:\build/agent\main.go", None),
            ("main.go", None),
            ("C:", None),
        ];
        for (input, expected) in cases {
            assert_eq!(
                LogMatcher::from_windows_path(Path::new(input)),
                expected.map(PathBuf::from),
                "input: {input}"
            );
        }
    }

    #[cfg(unix)]
    #[test]
    fn test_from_windows_path_not_utf8() {
        use std::os::unix::ffi::OsStrExt;

        let path = Path::new(std::ffi::OsStr::from_bytes(b"C:\\build\\\xff.go"));
        assert_eq!(LogMatcher::from_windows_path(path), None);
    }

    const PYTHON_TRACE: &str = r#"\
Traceback (most recent call last):
  File "python-logging-example/python_logging_example/__main__.py", line 26, in main
    helper.fail_now()
    ~~~~~~~~~~~~~~~^^
  File "python-logging-example/python_logging_example/helper.py", line 3, in fail_now
    return 1 / 0
           ~~^~~
ZeroDivisionError: division by zero
"#;

    #[test]
    fn test_trace_start() {
        fn body(text: &str) -> Option<&str> {
            LogRefBuilder::new()
                .with_body(Some(text))
                .build(text)
                .details
                .and_then(|details| details.body)
        }
        assert_eq!(body(TRACE), Some("JvmPauseMonitor-n0: Started"));
        assert_eq!(
            body(&format!(
                "Failed to divide\n{}",
                PYTHON_TRACE.trim_start_matches("\\\n")
            )),
            Some("Failed to divide")
        );
        // The trace can be all of the message, like for `log.error("", e)`.
        assert_eq!(body(PYTHON_TRACE.trim_start_matches("\\\n")), Some(""));
        // A chain of causes, with tabs.
        assert_eq!(
            body("Request failed\nWrapperException: outer\n\tat a.B.c(B.java:1)\nCaused by: java.io.IOException: inner\n\tat d.E.f(E.java:2)\n"),
            Some("Request failed")
        );
        // Without a frame after it, an exception's name is just part of the message.
        assert_eq!(
            body("ConnectionError: timeout"),
            Some("ConnectionError: timeout")
        );
        assert_eq!(
            body("Retrying\nConnectionError: timeout"),
            Some("Retrying\nConnectionError: timeout")
        );
        // A frame needs an exception in front of it.
        assert_eq!(
            body("Steps:\n  at home\n  at work"),
            Some("Steps:\n  at home\n  at work")
        );
    }
}
