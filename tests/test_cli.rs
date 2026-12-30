use insta_cmd::assert_cmd_snapshot;
use std::path::Path;

mod common_settings;

#[test]
fn statements_in_file() -> Result<(), Box<dyn std::error::Error>> {
    let mut cmd = common_settings::CommandGuard::new("statements")?;
    cmd.arg("-d").arg("examples").arg("--file").arg("basic.rs");

    assert_cmd_snapshot!(cmd.cmd);
    Ok(())
}

#[test]
fn statements_summary() -> Result<(), Box<dyn std::error::Error>> {
    let mut cmd = common_settings::CommandGuard::new("statements")?;
    let source = Path::new("tests").join("java");
    cmd.arg("-d")
        .arg(source.to_str().expect("test case path is valid"))
        .arg("--summary");

    assert_cmd_snapshot!(cmd.cmd);
    Ok(())
}

#[test]
fn statements_by_level() -> Result<(), Box<dyn std::error::Error>> {
    let mut cmd = common_settings::CommandGuard::new("statements")?;
    let source = Path::new("tests").join("java");
    cmd.arg("-d")
        .arg(source.to_str().expect("test case path is valid"))
        .arg("--level")
        .arg("info");

    assert_cmd_snapshot!(cmd.cmd);
    Ok(())
}

#[test]
fn calls() -> Result<(), Box<dyn std::error::Error>> {
    let mut cmd = common_settings::CommandGuard::new("calls")?;
    cmd.arg("-d").arg("examples");

    assert_cmd_snapshot!(cmd.cmd);
    Ok(())
}

#[test]
fn statements_missing_file() -> Result<(), Box<dyn std::error::Error>> {
    let mut cmd = common_settings::CommandGuard::new("statements")?;
    cmd.arg("-d").arg("examples").arg("--file").arg("nope.rs");

    assert_cmd_snapshot!(cmd.cmd);
    Ok(())
}

#[test]
fn locate() -> Result<(), Box<dyn std::error::Error>> {
    let mut cmd = common_settings::CommandGuard::new("locate")?;
    let source = Path::new("tests").join("java");
    cmd.arg("-d")
        .arg(source.to_str().expect("test case path is valid"))
        .arg(r"C:\build\src\BasicWithLog.java")
        .arg("other/BasicWithLog.java");

    assert_cmd_snapshot!(cmd.cmd);
    Ok(())
}

#[test]
fn match_message() -> Result<(), Box<dyn std::error::Error>> {
    let mut cmd = common_settings::CommandGuard::new("match")?;
    let source = Path::new("examples").join("basic.rs");
    cmd.arg("-d")
        .arg(source.to_str().expect("test case path is valid"))
        .arg("--message")
        .arg("Hello from foo i=42");

    assert_cmd_snapshot!(cmd.cmd);
    Ok(())
}

/// A message with more than one line is still a single message.
#[test]
fn match_multi_line_message() -> Result<(), Box<dyn std::error::Error>> {
    let source_dir = tempfile::tempdir()?;
    let source = source_dir.path().join("Main.java");
    std::fs::write(
        &source,
        r#"class Main {
  void run(String a, String b) {
    log.info("first {}\nsecond {}", a, b);
  }
}
"#,
    )?;
    let mut cmd = common_settings::CommandGuard::new("match")?;
    cmd.arg("-d")
        .arg(source_dir.path().to_str().unwrap())
        .arg("--message")
        .arg("first 1\nsecond 2\n");
    let output = cmd.cmd.output()?;
    let stdout = String::from_utf8(output.stdout)?;
    assert_eq!(stdout.lines().count(), 1, "{stdout}");
    assert!(
        stdout.contains(r#""variables":[{"expr":"a","value":"1"},{"expr":"b","value":"2"}]"#),
        "{stdout}"
    );
    Ok(())
}

#[test]
fn missing_source() -> Result<(), Box<dyn std::error::Error>> {
    let mut cmd = common_settings::CommandGuard::new("statements")?;

    assert_cmd_snapshot!(cmd.cmd);
    Ok(())
}

#[test]
fn missing_source_dir() -> Result<(), Box<dyn std::error::Error>> {
    let mut cmd = common_settings::CommandGuard::new("cache")?;
    cmd.arg("update").arg("-d").arg("does-not-exist");

    assert_cmd_snapshot!(cmd.cmd);
    Ok(())
}

#[test]
fn statements_by_lang() -> Result<(), Box<dyn std::error::Error>> {
    let mut cmd = common_settings::CommandGuard::new("statements")?;
    cmd.arg("-d")
        .arg("tests")
        .arg("--lang")
        .arg("KOTLIN,cpp")
        .arg("--summary");

    assert_cmd_snapshot!(cmd.cmd);
    Ok(())
}

#[test]
fn match_message_with_start() -> Result<(), Box<dyn std::error::Error>> {
    let mut cmd = common_settings::CommandGuard::new("match")?;
    cmd.arg("-d")
        .arg("examples")
        .arg("--message")
        .arg("hello")
        .arg("--start")
        .arg("1");

    assert_cmd_snapshot!(cmd.cmd);
    Ok(())
}

/// An update that can't save anything fails, but a command that only uses the cache does not.
#[test]
fn cache_update_unwritable() -> Result<(), Box<dyn std::error::Error>> {
    let mut path = common_settings::CommandGuard::new("cache")?;
    path.arg("path");
    let location = String::from_utf8(path.cmd.output()?.stdout)?;
    let location = Path::new(location.trim_end());
    assert!(location.starts_with(path.home_path()));
    // A file where the directory should be can't be written to, even by root.
    std::fs::create_dir_all(location.parent().unwrap())?;
    std::fs::write(location, "in the way")?;

    for args in [&["update"][..], &["update", "--no-cache"]] {
        let mut update = path.sibling("cache")?;
        update.args(args).arg("-d").arg("examples");
        let output = update.output()?;
        assert_eq!(output.status.code(), Some(1), "{args:?}");
        assert!(String::from_utf8(output.stderr)?.contains("failed to "));
    }
    let mut statements = path.sibling("statements")?;
    statements.arg("-d").arg("examples");
    assert!(statements.output()?.status.success());
    Ok(())
}

/// Clearing a source also removes its database from a build with another layout of the tables,
/// which this build can't read.
#[test]
fn cache_clear_other_schema() -> Result<(), Box<dyn std::error::Error>> {
    let mut cmd = common_settings::CommandGuard::new("cache")?;
    cmd.arg("update").arg("-d").arg("examples");
    assert!(cmd.cmd.output()?.status.success());
    let entries: Vec<_> = walkdir::WalkDir::new(cmd.home_path())
        .into_iter()
        .filter_map(Result::ok)
        .filter(|entry| entry.file_name().to_string_lossy().ends_with(".db"))
        .map(|entry| entry.into_path())
        .collect();
    assert_eq!(entries.len(), 1);
    let name = entries[0]
        .file_name()
        .unwrap()
        .to_string_lossy()
        .into_owned();
    assert!(name.starts_with("examples-"), "{name}");
    let (prefix, _) = name.rsplit_once(".v").unwrap();
    let other = entries[0].with_file_name(format!("{prefix}.v1000.db"));
    std::fs::write(&other, "another layout")?;

    let mut clear = cmd.sibling("cache")?;
    clear.arg("clear").arg("-d").arg("examples");
    assert!(clear.output()?.status.success());
    assert!(!entries[0].exists());
    assert!(!other.exists());
    Ok(())
}

#[test]
fn cache_clear_nested_source() -> Result<(), Box<dyn std::error::Error>> {
    let mut cmd = common_settings::CommandGuard::new("cache")?;
    let source = Path::new("tests").join("java");
    cmd.arg("update")
        .arg("-d")
        .arg("tests")
        .arg("-d")
        .arg(&source);
    assert!(cmd.cmd.output()?.status.success());

    // The entry is for `tests`, which contains `tests/java`.
    let mut clear = cmd.sibling("cache")?;
    clear.arg("clear").arg("-v").arg("-d").arg(&source);
    let output = clear.output()?;
    assert!(output.status.success());
    assert!(String::from_utf8(output.stderr)?.contains("Removed "));

    let mut list = cmd.sibling("cache")?;
    list.arg("list");
    assert!(list.output()?.stdout.is_empty());
    Ok(())
}

#[test]
fn find_message() -> Result<(), Box<dyn std::error::Error>> {
    let source = tempfile::tempdir()?;
    std::fs::write(
        source.path().join("errors.rs"),
        r#"
#[derive(thiserror::Error, Debug)]
enum StoreError {
    #[error("cannot open store at {0}")]
    Open(String),
}

fn load(path: &str) -> Result<Store> {
    Store::open(path).context("failed to load the cache")
}

fn main() {
    if let Err(err) = load("/var/cache") {
        warn!("Unable to start: {:#}", err);
    }
}
"#,
    )?;
    let mut cmd = common_settings::CommandGuard::new("find")?;
    // Only match the name of the temporary directory, since the path that is printed can be
    // different, like `/private/var/...` for `/var/...` on macOS, or have escaped backslashes on
    // Windows.
    let dir_name = source.path().file_name().expect("temp dir has a name");
    let mut settings = insta::Settings::clone_current();
    settings.add_filter(
        &format!(
            r#""[^"]*{}(?:/|\\\\?)"#,
            regex::escape(dir_name.to_string_lossy().as_ref())
        ),
        "\"{source_dir}/",
    );
    let _filter_guard = settings.bind_to_scope();
    cmd.arg("-d")
        .arg(source.path())
        .arg("Unable to start: failed to load the cache: cannot open store at /var/cache");

    assert_cmd_snapshot!(cmd.cmd);
    Ok(())
}
