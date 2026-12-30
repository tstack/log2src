//! The cache of the log statements found under a source root: a SQLite database for each root.
//!
//! The `files` table has the state of every file under the root, supported or not, as of the
//! last save: its ID, modified time and size, and the key of its contents.  The `extracts`
//! table has what extraction found in a file, by its key and the [`crate::CACHE_REVISION`]
//! that extracted it.  The key is a hash of the file's name and contents, which is all that
//! extraction looks at, so a file that is changed back, like by switching branches, still has
//! its statements in the cache, and the builds of different revisions, like the one in lnav
//! and the command line, don't throw out each other's.
//!
//! Saving only writes the rows of the files that changed, so the cost of a change does not
//! depend on the size of the tree.

use crate::source_hier::SourceFileID;
use crate::LogError;
use rusqlite::{params, Connection, OpenFlags, OptionalExtension, Transaction};
use sha2::{Digest, Sha256};
use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

/// The version of the layout of the tables, kept in `PRAGMA user_version`.  It's also in the
/// name of the database file, see `to_cached_name()`, so builds with different layouts, like the
/// one in lnav and the command line, each have their own database instead of removing each
/// other's.  A database with a different one is removed and made again.
pub(crate) const SCHEMA_VERSION: i64 = 2;

/// How long to wait for another process that is writing to the database.
const BUSY_TIMEOUT: Duration = Duration::from_secs(10);

/// How often a database has its old statements removed, see [`CacheWrite::collect_garbage()`].
pub(crate) const GC_INTERVAL: Duration = Duration::from_secs(24 * 60 * 60);

/// How long the statements of this revision that no file has used are kept, so that the ones
/// from a branch that was switched away from are still there when it is switched back to.
const EXTRACT_MAX_AGE: Duration = Duration::from_secs(30 * 24 * 60 * 60);

/// How old the time statements were last used gets before it is updated for a file that still
/// has them, so that they are not all written again each time garbage is collected.  It's less
/// than [`EXTRACT_MAX_AGE`], so statements that a file had at the last collection are kept
/// for at least the difference after no file has them.
const USED_REFRESH_AGE: Duration = Duration::from_secs(15 * 24 * 60 * 60);

/// How long the statements of another revision are kept after it last used them.  That
/// revision's build, like the one in lnav, keeps them used while it runs, see
/// [`CacheWrite::collect_garbage()`], so this is only for the ones of builds that are gone.
const OTHER_REVISION_MAX_AGE: Duration = Duration::from_secs(90 * 24 * 60 * 60);

/// How long a database that no process has used is kept.
pub(crate) const ENTRY_MAX_AGE: Duration = Duration::from_secs(90 * 24 * 60 * 60);

const SCHEMA: &str = "
CREATE TABLE IF NOT EXISTS meta (
    key   TEXT PRIMARY KEY NOT NULL,
    value
) WITHOUT ROWID;

CREATE TABLE IF NOT EXISTS files (
    rel_path BLOB PRIMARY KEY NOT NULL,
    file_id  INTEGER NOT NULL,
    -- The epoch that the file's ID was given out in, for a file with statements.
    epoch    INTEGER,
    -- NULL for a file in a language that is not scanned.
    mtime_ns INTEGER,
    size     INTEGER,
    -- NULL for a file that is not scanned or that could not be read.
    key      BLOB
) WITHOUT ROWID;

CREATE TABLE IF NOT EXISTS extracts (
    key      BLOB NOT NULL,
    revision INTEGER NOT NULL,
    -- The file's statements, in bincode, or NULL if it has none.
    data     BLOB,
    -- When the statements were last saved or known to be used by a file, in seconds since
    -- the Unix epoch, for removing the ones that are not used anymore.
    used     INTEGER NOT NULL,
    PRIMARY KEY (key, revision)
) WITHOUT ROWID;
";

/// The key of a file's contents: a hash of its name and its bytes, which are what extraction
/// looks at.  The name is part of it since some names come from it, like the class of a Java
/// method that is not in a class.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct FileKey([u8; 32]);

impl FileKey {
    pub(crate) fn of(name: &OsStr, contents: &[u8]) -> Self {
        let mut hasher = Sha256::new();
        hasher.update(name.as_encoded_bytes());
        hasher.update([0]);
        hasher.update(contents);
        Self(hasher.finalize().into())
    }

    fn from_blob(blob: Vec<u8>) -> Option<Self> {
        Some(Self(blob.try_into().ok()?))
    }
}

/// A row of the `files` table.
#[derive(Debug)]
pub(crate) struct FileRow {
    pub rel_path: PathBuf,
    pub id: SourceFileID,
    pub epoch: Option<u64>,
    /// The modified time and size of a file in a supported language.
    pub state: Option<(SystemTime, u64)>,
    pub key: Option<FileKey>,
}

/// A row of the `files` table with what was extracted from the file by this revision.
#[derive(Debug)]
pub(crate) struct LoadedFile {
    pub row: FileRow,
    /// `None` if this revision did not extract the file, else the file's statements, which
    /// are `None` if there are none.
    pub extract: Option<Option<Vec<u8>>>,
}

pub(crate) fn read_error(
    path: &Path,
    err: impl std::error::Error + Send + Sync + 'static,
) -> LogError {
    LogError::FailedToReadCache {
        path: path.to_owned(),
        source: Arc::new(err),
    }
}

pub(crate) fn write_error(err: impl std::error::Error + Send + Sync + 'static) -> LogError {
    LogError::FailedToWriteCache {
        source: Arc::new(err),
    }
}

/// Whether the error is from a file that is broken or is not a database, which can be removed
/// and made again, unlike an error from a database that is in use, like `SQLITE_BUSY`.
pub(crate) fn is_broken(err: &rusqlite::Error) -> bool {
    err.sqlite_error_code().is_some_and(|code| {
        matches!(
            code,
            rusqlite::ErrorCode::DatabaseCorrupt | rusqlite::ErrorCode::NotADatabase
        )
    })
}

/// Whether the error is from a database that is broken, which is removed and made again.
pub(crate) fn is_corrupt(err: &LogError) -> bool {
    let source = match err {
        LogError::FailedToReadCache { source, .. } | LogError::FailedToWriteCache { source } => {
            source
        }
        _ => return false,
    };
    source
        .downcast_ref::<rusqlite::Error>()
        .is_some_and(is_broken)
}

/// Whether the SQLite library can be used from more than one thread, like the threads of lnav
/// and the one that refreshes the source trees.
pub(crate) fn is_threadsafe() -> bool {
    // SAFETY: `sqlite3_threadsafe()` only returns a compile-time setting.
    unsafe { rusqlite::ffi::sqlite3_threadsafe() != 0 }
}

#[cfg(unix)]
fn path_to_blob(path: &Path) -> Vec<u8> {
    use std::os::unix::ffi::OsStrExt;
    path.as_os_str().as_bytes().to_vec()
}

#[cfg(not(unix))]
fn path_to_blob(path: &Path) -> Vec<u8> {
    path.to_string_lossy().as_bytes().to_vec()
}

#[cfg(unix)]
fn blob_to_path(blob: Vec<u8>) -> PathBuf {
    use std::os::unix::ffi::OsStringExt;
    PathBuf::from(std::ffi::OsString::from_vec(blob))
}

#[cfg(not(unix))]
fn blob_to_path(blob: Vec<u8>) -> PathBuf {
    PathBuf::from(String::from_utf8_lossy(&blob).into_owned())
}

/// A time as nanoseconds since the Unix epoch, which is negative for one before it.
fn to_nanos(time: SystemTime) -> i64 {
    match time.duration_since(UNIX_EPOCH) {
        Ok(since) => i64::try_from(since.as_nanos()).unwrap_or(i64::MAX),
        Err(err) => i64::try_from(err.duration().as_nanos()).map_or(i64::MIN, |nanos| -nanos),
    }
}

fn from_nanos(nanos: i64) -> SystemTime {
    match u64::try_from(nanos) {
        Ok(nanos) => UNIX_EPOCH + Duration::from_nanos(nanos),
        Err(_) => UNIX_EPOCH - Duration::from_nanos(nanos.unsigned_abs()),
    }
}

pub(crate) fn now_secs() -> i64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |since| since.as_secs() as i64)
}

/// The files that SQLite keeps next to a database in WAL mode.
pub(crate) fn sidecar_paths(path: &Path) -> [PathBuf; 2] {
    let with_suffix = |suffix: &str| {
        let mut name = path.as_os_str().to_os_string();
        name.push(suffix);
        PathBuf::from(name)
    };
    [with_suffix("-wal"), with_suffix("-shm")]
}

/// Remove a database and the files next to it.
pub(crate) fn remove_db(path: &Path) -> std::io::Result<()> {
    for sidecar in sidecar_paths(path) {
        match fs::remove_file(sidecar) {
            Err(err) if err.kind() != std::io::ErrorKind::NotFound => return Err(err),
            _ => {}
        }
    }
    match fs::remove_file(path) {
        Err(err) if err.kind() != std::io::ErrorKind::NotFound => Err(err),
        _ => Ok(()),
    }
}

/// The cache database of one source root.
pub(crate) struct CacheDb {
    conn: Connection,
    path: PathBuf,
}

impl CacheDb {
    /// Open the database at `path` to load it, if it exists and has its tables.  One with
    /// another layout is an old entry, which is left for [`Self::create()`] to replace.
    pub(crate) fn open_existing(path: &Path) -> Result<Option<Self>, LogError> {
        Self::open_existing_with(path, OpenFlags::SQLITE_OPEN_READ_WRITE)
    }

    /// [`Self::open_existing()`], with the flags for how to open it, like read-only.
    fn open_existing_with(path: &Path, flags: OpenFlags) -> Result<Option<Self>, LogError> {
        if !path.exists() {
            return Ok(None);
        }
        let conn = Connection::open_with_flags(path, flags | OpenFlags::SQLITE_OPEN_NO_MUTEX)
            .map_err(|err| read_error(path, err))?;
        conn.busy_timeout(BUSY_TIMEOUT)
            .map_err(|err| read_error(path, err))?;
        let retval = Self {
            conn,
            path: path.to_owned(),
        };
        match retval
            .schema_version()
            .map_err(|err| read_error(path, err))?
        {
            SCHEMA_VERSION => Ok(Some(retval)),
            // No layout yet, which is also how it looks while another process is making it.
            0 => Ok(None),
            _ => Err(LogError::OldCacheEntry {
                path: path.to_owned(),
            }),
        }
    }

    /// Open the database at `path` to save to it, making it if needed.  A database that has
    /// another layout or that is broken is removed and made again, since it's a cache.  Any
    /// other error, like another process holding the lock for too long, is returned, so that
    /// a database that is in use is not removed.
    pub(crate) fn create(path: &Path) -> Result<Self, LogError> {
        if let Some(dir) = path.parent() {
            fs::create_dir_all(dir).map_err(write_error)?;
        }
        match Self::create_int(path) {
            Ok(Some(retval)) => return Ok(retval),
            Ok(None) => {}
            Err(err) if is_broken(&err) => {}
            Err(err) => return Err(write_error(err)),
        }
        remove_db(path).map_err(write_error)?;
        // Another process could have made one with another layout in the meantime.
        Self::create_int(path)
            .map_err(write_error)?
            .ok_or_else(|| LogError::OldCacheEntry {
                path: path.to_owned(),
            })
    }

    /// Open or make the database at `path`, see [`Self::create()`].  Returns `None` for a
    /// database with another layout.
    fn create_int(path: &Path) -> Result<Option<Self>, rusqlite::Error> {
        let conn = Connection::open(path)?;
        conn.busy_timeout(BUSY_TIMEOUT)?;
        let version: i64 = conn.query_row("PRAGMA user_version", [], |row| row.get(0))?;
        if version != 0 && version != SCHEMA_VERSION {
            return Ok(None);
        }
        if version == 0 {
            // `auto_vacuum` only takes effect if it's set before the tables are made.
            conn.execute_batch("PRAGMA auto_vacuum = INCREMENTAL;")?;
        }
        conn.query_row("PRAGMA journal_mode = WAL", [], |_row| Ok(()))?;
        conn.execute_batch("PRAGMA synchronous = NORMAL;")?;
        if version == 0 {
            let tx = Transaction::new_unchecked(&conn, rusqlite::TransactionBehavior::Immediate)?;
            tx.execute_batch(SCHEMA)?;
            tx.execute_batch(&format!("PRAGMA user_version = {SCHEMA_VERSION};"))?;
            tx.commit()?;
        }
        Ok(Some(Self {
            conn,
            path: path.to_owned(),
        }))
    }

    fn schema_version(&self) -> Result<i64, rusqlite::Error> {
        self.conn
            .query_row("PRAGMA user_version", [], |row| row.get(0))
    }

    /// The number of files in the `files` table.
    pub(crate) fn file_count(&self) -> Result<u64, LogError> {
        self.conn
            .query_row("SELECT count(*) FROM files", [], |row| row.get::<_, i64>(0))
            .map(|count| count as u64)
            .map_err(|err| read_error(&self.path, err))
    }

    /// Every file, with what the given revision extracted from it.  `on_row` is called after
    /// each one, for reporting progress.
    pub(crate) fn load_files(
        &self,
        revision: u32,
        mut on_row: impl FnMut(),
    ) -> Result<Vec<LoadedFile>, LogError> {
        let to_err = |err| read_error(&self.path, err);
        let mut stmt = self
            .conn
            .prepare(
                "SELECT f.rel_path, f.file_id, f.epoch, f.mtime_ns, f.size, f.key,
                        e.key IS NOT NULL, e.data
                   FROM files f
                   LEFT JOIN extracts e ON e.key = f.key AND e.revision = ?1
                  ORDER BY f.rel_path",
            )
            .map_err(to_err)?;
        let rows = stmt
            .query_map([revision], |row| {
                let mtime: Option<i64> = row.get(3)?;
                let size: Option<i64> = row.get(4)?;
                let extracted: bool = row.get(6)?;
                Ok(LoadedFile {
                    row: FileRow {
                        rel_path: blob_to_path(row.get(0)?),
                        id: SourceFileID::from_raw(row.get(1)?),
                        epoch: row.get::<_, Option<i64>>(2)?.map(|epoch| epoch as u64),
                        state: mtime
                            .zip(size)
                            .map(|(mtime, size)| (from_nanos(mtime), size as u64)),
                        key: row
                            .get::<_, Option<Vec<u8>>>(5)?
                            .and_then(FileKey::from_blob),
                    },
                    extract: extracted.then(|| row.get(7)).transpose()?,
                })
            })
            .map_err(to_err)?;
        let mut retval = Vec::new();
        for row in rows {
            retval.push(row.map_err(to_err)?);
            on_row();
        }
        Ok(retval)
    }

    /// What the given revision extracted from the file with the given key, see
    /// [`LoadedFile::extract`].
    pub(crate) fn extract(
        &self,
        key: &FileKey,
        revision: u32,
    ) -> Result<Option<Option<Vec<u8>>>, LogError> {
        self.conn
            .prepare_cached("SELECT data FROM extracts WHERE key = ?1 AND revision = ?2")
            .and_then(|mut stmt| {
                stmt.query_row(params![&key.0[..], revision], |row| row.get(0))
                    .optional()
            })
            .map_err(|err| read_error(&self.path, err))
    }

    /// Give the space of the rows that were removed back to the file system.
    pub(crate) fn incremental_vacuum(&self) -> Result<(), LogError> {
        // Each step only frees a page, and `execute_batch()` only takes one.
        let vacuum = || {
            let mut stmt = self.conn.prepare("PRAGMA incremental_vacuum")?;
            let mut rows = stmt.query([])?;
            while rows.next()?.is_some() {}
            Ok::<_, rusqlite::Error>(())
        };
        vacuum().map_err(write_error)
    }

    /// Start writing.  The write lock is taken right away, so another process that is saving
    /// the same root waits for this one instead of failing partway through.
    pub(crate) fn write(&mut self) -> Result<CacheWrite<'_>, LogError> {
        let tx = self
            .conn
            .transaction_with_behavior(rusqlite::TransactionBehavior::Immediate)
            .map_err(write_error)?;
        Ok(CacheWrite { tx })
    }
}

/// The changes being saved to a [`CacheDb`], which are kept when [`Self::commit()`] is called.
pub(crate) struct CacheWrite<'a> {
    tx: Transaction<'a>,
}

impl CacheWrite<'_> {
    /// Forget every file, for saving a tree that was not loaded from the database.
    pub(crate) fn clear_files(&self) -> Result<(), LogError> {
        self.tx
            .execute("DELETE FROM files", [])
            .map(|_| ())
            .map_err(write_error)
    }

    pub(crate) fn put_file(&self, row: &FileRow) -> Result<(), LogError> {
        self.tx
            .prepare_cached(
                "INSERT OR REPLACE INTO files (rel_path, file_id, epoch, mtime_ns, size, key)
                 VALUES (?1, ?2, ?3, ?4, ?5, ?6)",
            )
            .and_then(|mut stmt| {
                stmt.execute(params![
                    path_to_blob(&row.rel_path),
                    row.id.to_raw(),
                    row.epoch.map(|epoch| epoch as i64),
                    row.state.map(|(mtime, _)| to_nanos(mtime)),
                    row.state.map(|(_, size)| size as i64),
                    row.key.as_ref().map(|key| &key.0[..]),
                ])
            })
            .map(|_| ())
            .map_err(write_error)
    }

    pub(crate) fn delete_file(&self, rel_path: &Path) -> Result<(), LogError> {
        self.tx
            .prepare_cached("DELETE FROM files WHERE rel_path = ?1")
            .and_then(|mut stmt| stmt.execute([path_to_blob(rel_path)]))
            .map(|_| ())
            .map_err(write_error)
    }

    /// Save what was extracted from the file with the given key.  An existing row is replaced,
    /// since it was extracted by the same revision from the same contents, unless the code
    /// changed without the revision, like while working on it.
    pub(crate) fn put_extract(
        &self,
        key: &FileKey,
        revision: u32,
        data: Option<&[u8]>,
    ) -> Result<(), LogError> {
        self.tx
            .prepare_cached(
                "INSERT OR REPLACE INTO extracts (key, revision, data, used)
                 VALUES (?1, ?2, ?3, ?4)",
            )
            .and_then(|mut stmt| stmt.execute(params![&key.0[..], revision, data, now_secs()]))
            .map(|_| ())
            .map_err(write_error)
    }

    pub(crate) fn set_meta(&self, key: &str, value: impl rusqlite::ToSql) -> Result<(), LogError> {
        self.tx
            .execute(
                "INSERT OR REPLACE INTO meta (key, value) VALUES (?1, ?2)",
                params![key, value],
            )
            .map(|_| ())
            .map_err(write_error)
    }

    fn meta_i64(&self, key: &str) -> Result<Option<i64>, LogError> {
        self.tx
            .query_row("SELECT value FROM meta WHERE key = ?1", [key], |row| {
                row.get(0)
            })
            .optional()
            .map_err(write_error)
    }

    /// Remove the statements that are not used anymore, if this revision has not done so for
    /// [`GC_INTERVAL`]: the ones of this revision that no file has used for
    /// [`EXTRACT_MAX_AGE`], and the ones of other revisions that were not used for
    /// [`OTHER_REVISION_MAX_AGE`].  The statements of this revision that a file has are marked
    /// as used first.  Each revision keeps the time it last did this, so a build of another
    /// revision that saves first does not stop this one from marking its statements as used.
    /// `now` is in seconds since the Unix epoch.  Returns whether it was done.
    pub(crate) fn collect_garbage(&self, now: i64, revision: u32) -> Result<bool, LogError> {
        let secs = |duration: Duration| duration.as_secs() as i64;
        let last_gc_key = format!("last_gc:{revision}");
        let due = self
            .meta_i64(&last_gc_key)?
            .is_none_or(|last_gc| now - last_gc >= secs(GC_INTERVAL));
        if !due {
            return Ok(false);
        }
        self.tx
            .execute(
                "UPDATE extracts SET used = ?1
                  WHERE revision = ?2
                    AND used < ?3
                    AND key IN (SELECT key FROM files WHERE key IS NOT NULL)",
                params![now, revision, now - secs(USED_REFRESH_AGE)],
            )
            .map_err(write_error)?;
        self.tx
            .execute(
                "DELETE FROM extracts
                  WHERE (revision = ?1 AND used < ?2)
                     OR (revision != ?1 AND used < ?3)",
                params![
                    revision,
                    now - secs(EXTRACT_MAX_AGE),
                    now - secs(OTHER_REVISION_MAX_AGE)
                ],
            )
            .map_err(write_error)?;
        self.set_meta(&last_gc_key, now)?;
        Ok(true)
    }

    pub(crate) fn commit(self) -> Result<(), LogError> {
        self.tx.commit().map_err(write_error)
    }
}

/// What `log2src cache list` shows about a database, read without changing it.
#[derive(Debug)]
pub struct CacheEntryInfo {
    pub root: Option<String>,
    pub last_sync: Option<i64>,
    pub files: u64,
    /// The revisions that have extracted files in the database, sorted.
    pub revisions: Vec<u32>,
}

impl CacheEntryInfo {
    pub fn read(path: &Path) -> Result<Self, LogError> {
        // Read-only, so the database is not changed, though SQLite could still make the files
        // it keeps next to it, see `sidecar_paths()`, if they are not there.
        let db = CacheDb::open_existing_with(path, OpenFlags::SQLITE_OPEN_READ_ONLY)?
            .ok_or_else(|| read_error(path, std::io::Error::from(std::io::ErrorKind::NotFound)))?;
        let to_err = |err| read_error(path, err);
        let meta = |key: &str| -> Result<Option<rusqlite::types::Value>, LogError> {
            db.conn
                .query_row("SELECT value FROM meta WHERE key = ?1", [key], |row| {
                    row.get(0)
                })
                .optional()
                .map_err(to_err)
        };
        let root = match meta("root")? {
            Some(rusqlite::types::Value::Text(root)) => Some(root),
            Some(rusqlite::types::Value::Blob(root)) => {
                Some(blob_to_path(root).to_string_lossy().into_owned())
            }
            _ => None,
        };
        let last_sync = match meta("last_sync")? {
            Some(rusqlite::types::Value::Integer(secs)) => Some(secs),
            _ => None,
        };
        let mut stmt = db
            .conn
            .prepare("SELECT DISTINCT revision FROM extracts ORDER BY revision")
            .map_err(to_err)?;
        let revisions = stmt
            .query_map([], |row| row.get(0))
            .and_then(|rows| rows.collect::<Result<Vec<u32>, _>>())
            .map_err(to_err)?;
        Ok(Self {
            root,
            last_sync,
            files: db.file_count()?,
            revisions,
        })
    }
}

/// The value saved as the root of a database, see [`CacheEntryInfo::root`].
pub(crate) fn root_value(root: &Path) -> Vec<u8> {
    path_to_blob(root)
}

#[cfg(test)]
mod test {
    use super::*;

    fn sqlite_error(code: std::ffi::c_int) -> rusqlite::Error {
        rusqlite::Error::SqliteFailure(rusqlite::ffi::Error::new(code), None)
    }

    #[test]
    fn test_is_broken() {
        assert!(is_broken(&sqlite_error(rusqlite::ffi::SQLITE_CORRUPT)));
        assert!(is_broken(&sqlite_error(rusqlite::ffi::SQLITE_NOTADB)));
        assert!(!is_broken(&sqlite_error(rusqlite::ffi::SQLITE_BUSY)));
        assert!(!is_broken(&sqlite_error(rusqlite::ffi::SQLITE_IOERR)));
        assert!(!is_broken(&rusqlite::Error::InvalidQuery));
    }

    /// A file that is not a database, or a database with another layout, is replaced.
    #[test]
    fn test_create_replaces_unusable() {
        let temp_dir = tempfile::tempdir().unwrap();
        let path = temp_dir.path().join("root.db");
        fs::write(&path, vec![0x5a; 4096]).unwrap();
        let db = CacheDb::create(&path).unwrap();
        assert_eq!(db.schema_version().unwrap(), SCHEMA_VERSION);
        drop(db);

        let conn = Connection::open(&path).unwrap();
        conn.execute_batch(&format!("PRAGMA user_version = {};", SCHEMA_VERSION + 1))
            .unwrap();
        drop(conn);
        let db = CacheDb::create(&path).unwrap();
        assert_eq!(db.schema_version().unwrap(), SCHEMA_VERSION);
    }

    /// All of the free pages are given back, and not only the first one.
    #[test]
    fn test_incremental_vacuum() {
        let temp_dir = tempfile::tempdir().unwrap();
        let mut db = CacheDb::create(&temp_dir.path().join("root.db")).unwrap();
        let tx = db.write().unwrap();
        let key = FileKey::of(OsStr::new("a.c"), b"a");
        tx.put_extract(&key, 1, Some(&[0x5a; 200_000])).unwrap();
        tx.commit().unwrap();
        db.conn.execute("DELETE FROM extracts", []).unwrap();
        let free_pages = || -> i64 {
            db.conn
                .query_row("PRAGMA freelist_count", [], |row| row.get(0))
                .unwrap()
        };
        assert!(free_pages() > 10);
        db.incremental_vacuum().unwrap();
        assert_eq!(free_pages(), 0);
    }

    /// Reading what a database holds lists the revisions in it and does not change it.
    #[test]
    fn test_entry_info_read() {
        let temp_dir = tempfile::tempdir().unwrap();
        let path = temp_dir.path().join("root.db");
        let mut db = CacheDb::create(&path).unwrap();
        let tx = db.write().unwrap();
        for (contents, revision) in [("a", 3), ("b", 1), ("c", 3)] {
            let key = FileKey::of(OsStr::new("a.c"), contents.as_bytes());
            tx.put_extract(&key, revision, None).unwrap();
        }
        tx.set_meta("root", root_value(Path::new("/src"))).unwrap();
        tx.commit().unwrap();
        drop(db);
        let before = fs::read(&path).unwrap();

        let info = CacheEntryInfo::read(&path).unwrap();
        assert_eq!(info.revisions, vec![1, 3]);
        assert_eq!(info.root.as_deref(), Some("/src"));
        assert_eq!(fs::read(&path).unwrap(), before);
    }
}
