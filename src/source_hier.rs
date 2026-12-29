use crate::{LogError, SourceLanguage};
use ignore::gitignore::{Gitignore, GitignoreBuilder};
use ignore::Match;
use serde::{Deserialize, Serialize};
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::ffi::{OsStr, OsString};
use std::path::{Component, Path, PathBuf};
use std::sync::Arc;
use std::time::SystemTime;
use std::{fs, io};

fn is_ignored_dir(name: &OsStr) -> bool {
    name == ".git" || name == ".hg" || name == ".svn" || name == ".vscode"
}

const GITIGNORE: &str = ".gitignore";

/// The .gitignore files that apply to a directory, ordered from the furthest away to the
/// closest.
#[derive(Clone, Default)]
struct IgnoreChain {
    matchers: Vec<Arc<Gitignore>>,
}

impl IgnoreChain {
    /// Build the chain for the .gitignore files in the directories above the given path, up to
    /// the root of the git repository that contains it.  If the path is the root of a
    /// repository, there are none, since git does not look in the directories above it, even if
    /// they are in another repository, like a home directory that is kept in git.
    fn for_ancestors_of(path: &Path) -> Self {
        if path.join(".git").exists() {
            return Self::default();
        }
        let ancestors: Vec<&Path> = path.ancestors().skip(1).collect();
        let Some(repo_index) = ancestors.iter().position(|dir| dir.join(".git").exists()) else {
            return Self::default();
        };
        ancestors[..=repo_index]
            .iter()
            .rev()
            .fold(Self::default(), |chain, dir| {
                chain.descend(dir, dir.join(GITIGNORE).is_file())
            })
    }

    /// Get the chain for the given directory, which includes its .gitignore, if it has one.
    fn descend(&self, dir: &Path, has_gitignore: bool) -> Self {
        if has_gitignore {
            let mut builder = GitignoreBuilder::new(dir);
            builder.add(dir.join(GITIGNORE));
            if let Ok(gi) = builder.build() {
                if !gi.is_empty() {
                    let mut retval = self.clone();
                    retval.matchers.push(Arc::new(gi));
                    return retval;
                }
            }
        }
        self.clone()
    }

    /// Check if the path is ignored.  Like git, the closest .gitignore that matches the path
    /// wins, so a subdirectory can whitelist something its parent ignored.
    fn is_ignored(&self, path: &Path, is_dir: bool) -> bool {
        for gi in self.matchers.iter().rev() {
            match gi.matched(path, is_dir) {
                Match::Ignore(_) => return true,
                Match::Whitelist(_) => return false,
                Match::None => {}
            }
        }
        false
    }
}

/// Result of a shallow check of a file system path.  Mainly interested in getting a directory
/// listing without descending into the child trees.
enum ShallowCheckResult {
    File {
        latest_modified_time: SystemTime,
        size: u64,
    },
    Directory {
        latest_entries: BTreeMap<OsString, Result<fs::Metadata, io::Error>>,
    },
    Error,
}

/// A unique identifier for a file that can be used instead of retaining the full path.
#[derive(
    Copy, Clone, Debug, Default, Serialize, Deserialize, Hash, Eq, PartialEq, Ord, PartialOrd,
)]
pub struct SourceFileID(u32);

/// A summary of a source code file
#[derive(Copy, Clone, Debug, Serialize, Deserialize, Eq, PartialEq)]
pub struct SourceFileInfo {
    pub language: SourceLanguage,
    pub id: SourceFileID,
}

impl SourceFileID {
    /// The number of the ID, for writing out a [`crate::StatementId`].
    pub(crate) fn to_raw(self) -> u32 {
        self.0
    }

    /// The ID with the given number, from a [`crate::StatementId`] that was written out.
    pub(crate) fn from_raw(raw: u32) -> Self {
        Self(raw)
    }

    // Allow the ID counter to be set for a thread from the SourceHierTree.
    thread_local! {
        static NEXT_ID: RefCell<u32> = const { RefCell::new(0) };
    }

    /// Allocate the next ID from the counter for the tree being synced.
    fn next() -> Self {
        Self::NEXT_ID.with(|next_id| {
            let mut inner = next_id.borrow_mut();
            let id = SourceFileID(*inner);
            // IDs are never reused, but a tree would need billions of changed files to run out.
            *inner = inner.checked_add(1).expect("ran out of source file IDs");
            id
        })
    }
}

/// A random number for [`SourceHierTree::epoch()`].
fn new_epoch() -> u64 {
    use std::hash::{BuildHasher, Hasher};
    // `RandomState` is seeded randomly for each process, and differently for each new one.
    let mut hasher = std::collections::hash_map::RandomState::new().build_hasher();
    hasher.write_u128(
        SystemTime::now()
            .duration_since(SystemTime::UNIX_EPOCH)
            .map_or(0, |since| since.as_nanos()),
    );
    hasher.write_u32(std::process::id());
    hasher.finish()
}

impl SourceFileInfo {
    pub fn new(language: SourceLanguage) -> Self {
        Self {
            language,
            id: SourceFileID::next(),
        }
    }
}

/// The type of content in a node in the source hierarchy
#[derive(Debug, Serialize, Deserialize)]
pub enum SourceHierContent {
    File {
        info: SourceFileInfo,
        last_modified_time: SystemTime,
        size: u64,
    },
    UnsupportedFile {
        id: SourceFileID,
    },
    Directory {
        entries: BTreeMap<OsString, SourceHierNode>,
    },
    Error {
        #[serde(skip)]
        source: LogError,
    },
    Unknown {},
}

impl SourceHierContent {
    fn entries_of(
        path: &Path,
    ) -> Result<BTreeMap<OsString, Result<fs::Metadata, io::Error>>, io::Error> {
        Ok(fs::read_dir(path)?
            .flat_map(|entry| match entry {
                Ok(entry) => Some((entry.file_name(), entry.metadata())),
                Err(_err) => None,
            })
            .collect())
    }

    fn from_dir(path: &Path, gi: &IgnoreChain) -> Self {
        match Self::entries_of(path) {
            Ok(entries) => {
                let gi = &gi.descend(path, entries.contains_key(OsStr::new(GITIGNORE)));
                Self::Directory {
                    entries: entries
                        .into_iter()
                        .filter(|entry| {
                            !is_ignored_dir(&entry.0) && {
                                let child_path = path.join(&entry.0);
                                let is_dir = entry.1.as_ref().map(|m| m.is_dir()).unwrap_or(false);
                                !gi.is_ignored(&child_path, is_dir)
                            }
                        })
                        .map(|(entry_name, meta)| {
                            (
                                entry_name.to_os_string(),
                                SourceHierNode::from_int(&path.join(entry_name), meta, gi),
                            )
                        })
                        .collect(),
                }
            }
            Err(err) => Self::Error {
                source: LogError::CannotAccessPath {
                    path: path.to_path_buf(),
                    source: err.into(),
                },
            },
        }
    }

    fn from(path: &Path, metadata: Result<fs::Metadata, io::Error>, gi: &IgnoreChain) -> Self {
        match metadata {
            Ok(meta) => {
                if meta.is_dir() {
                    Self::from_dir(path, gi)
                } else if meta.is_file() {
                    match SourceLanguage::from_path(path) {
                        Some(language) => match meta.modified() {
                            Ok(last_modified_time) => Self::File {
                                info: SourceFileInfo::new(language),
                                last_modified_time,
                                size: meta.len(),
                            },
                            Err(err) => Self::Error {
                                source: LogError::CannotAccessPath {
                                    path: path.to_path_buf(),
                                    source: err.into(),
                                },
                            },
                        },
                        None => Self::UnsupportedFile {
                            id: SourceFileID::next(),
                        },
                    }
                } else {
                    Self::Unknown {}
                }
            }
            Err(err) => Self::Error {
                source: LogError::CannotAccessPath {
                    path: path.to_path_buf(),
                    source: err.into(),
                },
            },
        }
    }

    fn shallow_check(
        path: &Path,
        metadata: &Result<fs::Metadata, io::Error>,
    ) -> ShallowCheckResult {
        match metadata {
            Ok(meta) => {
                if meta.is_file() {
                    match meta.modified() {
                        Ok(latest_modified_time) => ShallowCheckResult::File {
                            latest_modified_time,
                            size: meta.len(),
                        },
                        Err(_) => ShallowCheckResult::Error,
                    }
                } else if meta.is_dir() {
                    match Self::entries_of(path) {
                        Ok(latest_entries) => ShallowCheckResult::Directory { latest_entries },
                        Err(_) => ShallowCheckResult::Error,
                    }
                } else {
                    ShallowCheckResult::Error
                }
            }
            Err(_) => ShallowCheckResult::Error,
        }
    }

    /// Synchronized this content with the current state on the file system.
    ///
    /// # Cases
    /// ## Files
    /// If a file exists and has the same modified time and size as the last sync, nothing is
    /// done.
    /// Otherwise, a new content value is created from the file system state and self is
    /// overwritten with that value.
    ///
    /// ## Directories
    /// A shallow scan of the directory is done to gather file names and metadata.  If files in
    /// the current state are not found in the shallow scan, ScanEvent::DeletedFile events will
    /// be added to the "deleted_events" vector.  If files in the current state are in the
    /// shallow state, they will be synced individually.  If there are files in the shallow scan
    /// that are not in the current state, they will be instantiated added as children of the
    /// directory.
    fn sync_int(
        &mut self,
        path: &Path,
        latest_meta: Result<fs::Metadata, io::Error>,
        deleted_events: &mut Vec<ScanEvent>,
        gi: &IgnoreChain,
    ) -> bool {
        let latest_content = Self::shallow_check(path, &latest_meta);
        *self = match self {
            SourceHierContent::File {
                last_modified_time,
                size,
                info,
            } => match latest_content {
                ShallowCheckResult::File {
                    latest_modified_time,
                    size: latest_size,
                } if *last_modified_time == latest_modified_time && *size == latest_size => {
                    return false;
                }
                _ => {
                    deleted_events.push(ScanEvent::DeletedFile(PathBuf::from(path), info.id));
                    Self::from(path, latest_meta, gi)
                }
            },
            SourceHierContent::Directory { ref mut entries } => match latest_content {
                ShallowCheckResult::Directory { latest_entries } => {
                    let gi = &gi.descend(path, latest_entries.contains_key(OsStr::new(GITIGNORE)));
                    let mut changed = false;
                    entries.retain(|name, node| {
                        let exists = latest_entries.contains_key(name);
                        if !exists {
                            node.deleted(path, name, deleted_events);
                            changed = true;
                        }
                        exists
                    });
                    let mut new_entries: Vec<(OsString, Result<fs::Metadata, io::Error>)> =
                        Vec::new();
                    for (name, meta) in latest_entries {
                        let child_path = path.join(&name);
                        let is_dir = meta.as_ref().map(|m| m.is_dir()).unwrap_or(false);
                        if is_ignored_dir(name.as_os_str()) || gi.is_ignored(&child_path, is_dir) {
                            // The entry might have been ignored since the last sync.
                            if let Some(node) = entries.remove(&name) {
                                node.deleted(path, &name, deleted_events);
                                changed = true;
                            }
                        } else if let Some(existing_entry) = entries.get_mut(&name) {
                            existing_entry.sync(&child_path, meta, deleted_events, gi)
                        } else {
                            new_entries.push((name, meta));
                            changed = true;
                        }
                    }
                    new_entries.into_iter().for_each(|(name, meta)| {
                        let node = SourceHierNode::from_int(&path.join(&name), meta, gi);
                        entries.insert(name, node);
                    });
                    return changed;
                }
                _ => {
                    // The directory is gone or can't be read, so everything in it is too.
                    for (name, node) in entries.iter() {
                        node.deleted(path, name, deleted_events);
                    }
                    Self::from(path, latest_meta, gi)
                }
            },
            // Whether a file is supported only depends on its path, so a file stays unsupported
            // unless this build supports its language.
            SourceHierContent::UnsupportedFile { id } => match latest_content {
                ShallowCheckResult::File { .. } if SourceLanguage::from_path(path).is_none() => {
                    return false
                }
                _ => {
                    deleted_events.push(ScanEvent::DeletedFile(PathBuf::from(path), *id));
                    Self::from(path, latest_meta, gi)
                }
            },
            _ => Self::from(path, latest_meta, gi),
        };
        true
    }

    pub fn find_file(
        &self,
        self_path: &Path,
        desired_path: &Path,
        accum: &mut Vec<(PathBuf, SourceFileInfo)>,
    ) {
        match self {
            SourceHierContent::File { info, .. } if desired_path == Path::new("") => {
                accum.push((self_path.to_path_buf(), *info));
            }
            SourceHierContent::Directory { ref entries } => {
                let mut components = desired_path.components();
                if let Some(Component::Normal(name)) = components.next() {
                    if let Some(node) = entries.get(name) {
                        node.content
                            .find_file(&self_path.join(name), components.as_path(), accum);
                    } else {
                        for (name, entry) in entries {
                            let sub_path = self_path.join(name);
                            entry.content.find_file(&sub_path, desired_path, accum);
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

/// A node in the SourceHierTree.  It contains information that is common to all types of content
/// and the content itself (e.g. file, directory, error, ...).
#[derive(Debug, Serialize, Deserialize)]
pub struct SourceHierNode {
    pub last_scan_time: Option<SystemTime>,
    pub content: SourceHierContent,
}

impl SourceHierNode {
    fn from_int(path: &Path, metadata: Result<fs::Metadata, io::Error>, gi: &IgnoreChain) -> Self {
        match metadata {
            Ok(meta) => {
                if meta.is_dir() {
                    Self {
                        last_scan_time: None,
                        content: SourceHierContent::from_dir(path, gi),
                    }
                } else if meta.is_file() {
                    match SourceLanguage::from_path(path) {
                        Some(language) => match meta.modified() {
                            Ok(last_modified_time) => Self {
                                last_scan_time: None,
                                content: SourceHierContent::File {
                                    info: SourceFileInfo::new(language),
                                    last_modified_time,
                                    size: meta.len(),
                                },
                            },
                            Err(err) => Self {
                                last_scan_time: None,
                                content: SourceHierContent::Error {
                                    source: LogError::CannotAccessPath {
                                        path: path.to_path_buf(),
                                        source: err.into(),
                                    },
                                },
                            },
                        },
                        None => Self {
                            last_scan_time: None,
                            content: SourceHierContent::UnsupportedFile {
                                id: SourceFileID::next(),
                            },
                        },
                    }
                } else {
                    Self {
                        last_scan_time: None,
                        content: SourceHierContent::Unknown {},
                    }
                }
            }
            Err(err) => Self {
                last_scan_time: None,
                content: SourceHierContent::Error {
                    source: LogError::CannotAccessPath {
                        path: path.to_path_buf(),
                        source: err.into(),
                    },
                },
            },
        }
    }

    /// Create a node with unknown content that will be synced at a later point.
    fn stub() -> Self {
        SourceHierNode {
            last_scan_time: None,
            content: SourceHierContent::Unknown {},
        }
    }

    fn deleted(&self, path: &Path, name: &OsStr, deleted_events: &mut Vec<ScanEvent>) {
        match &self.content {
            SourceHierContent::File { info, .. } => {
                deleted_events.push(ScanEvent::DeletedFile(path.join(name), info.id))
            }
            SourceHierContent::UnsupportedFile { id } => {
                deleted_events.push(ScanEvent::DeletedFile(path.join(name), *id))
            }
            SourceHierContent::Directory { entries } => {
                let dir_path = path.join(name);
                for (child_name, node) in entries {
                    node.deleted(&dir_path, child_name, deleted_events);
                }
            }
            SourceHierContent::Error { .. } => {}
            SourceHierContent::Unknown { .. } => {}
        }
    }

    fn sync(
        &mut self,
        path: &Path,
        meta: Result<fs::Metadata, io::Error>,
        deleted_events: &mut Vec<ScanEvent>,
        gi: &IgnoreChain,
    ) {
        if self.content.sync_int(path, meta, deleted_events, gi) {
            self.last_scan_time = None;
        }
    }
}

/// An event when iterating over the value returned by the [`scan()`](SourceHierTree::scan())
/// method.
#[derive(Debug, Serialize, Deserialize)]
#[allow(clippy::enum_variant_names)]
pub enum ScanEvent {
    NewFile(PathBuf, SourceFileInfo),
    /// A file in a language that is not scanned for log statements.
    NewUnsupportedFile(PathBuf, SourceFileID),
    DeletedFile(PathBuf, SourceFileID),
}

struct TreeCursorMut<'a> {
    curr_path: PathBuf,
    curr_node: &'a mut SourceHierNode,
}

pub struct TreeScanner<'a> {
    deleted_events: Vec<ScanEvent>,
    stack: Vec<TreeCursorMut<'a>>,
}

impl Iterator for TreeScanner<'_> {
    type Item = ScanEvent;

    fn next(&mut self) -> Option<Self::Item> {
        if let Some(event) = self.deleted_events.pop() {
            return Some(event);
        }
        while let Some(cursor) = self.stack.pop() {
            let last_scan_time = cursor.curr_node.last_scan_time;
            cursor.curr_node.last_scan_time = Some(SystemTime::now());
            match &mut cursor.curr_node.content {
                SourceHierContent::File { info, .. } => match last_scan_time {
                    Some(_) => {}
                    _ => return Some(ScanEvent::NewFile(cursor.curr_path, *info)),
                },
                SourceHierContent::UnsupportedFile { id } => match last_scan_time {
                    Some(_) => {}
                    _ => return Some(ScanEvent::NewUnsupportedFile(cursor.curr_path, *id)),
                },
                SourceHierContent::Directory { ref mut entries } => {
                    for child in entries.iter_mut() {
                        self.stack.push(TreeCursorMut {
                            curr_path: cursor.curr_path.join(child.0),
                            curr_node: child.1,
                        });
                    }
                }
                SourceHierContent::Error { .. } => {}
                SourceHierContent::Unknown {} => {}
            }
        }
        None
    }
}

#[derive(Debug, Serialize, Deserialize, Default)]
pub struct SourceHierStats {
    pub files: usize,
    pub unsupported_files: usize,
    pub directories: usize,
    pub errors: usize,
}

/// A SourceHierTree tracks the state of a source code hierarchy.
#[derive(Debug, Serialize, Deserialize)]
pub struct SourceHierTree {
    pub root_path: PathBuf,
    pub root_node: SourceHierNode,
    next_id: u32,
    /// Tells apart the IDs that this tree gives out from the ones that the same tree, as another
    /// process loaded it from the cache, or one built again from scratch, gives out, since those
    /// count from the same `next_id`, or from 0.  See [`Self::epoch()`].
    #[serde(skip, default = "new_epoch")]
    epoch: u64,
    #[serde(skip)]
    deleted_events: Vec<ScanEvent>,
    stats: SourceHierStats,
}

impl SourceHierTree {
    pub fn from(path: &Path) -> SourceHierTree {
        SourceHierTree {
            root_path: path.to_path_buf(),
            root_node: SourceHierNode::stub(),
            next_id: 0,
            epoch: new_epoch(),
            deleted_events: Vec::new(),
            stats: SourceHierStats::default(),
        }
    }

    /// A random number for the file IDs that this tree gives out from now on: a file's ID with
    /// the epoch it was given out in names that file, and only it, in any process, for as long
    /// as the file is unchanged.  It is different each time the tree is built or loaded from the
    /// cache, so two processes that load the same cache entry, and both give out the next ID to
    /// a different file, don't give the same file ID and epoch to both.
    pub fn epoch(&self) -> u64 {
        self.epoch
    }

    /// Synchronize the state of this tree with the file system.
    pub fn sync(&mut self) {
        let gi = IgnoreChain::for_ancestors_of(&self.root_path);
        SourceFileID::NEXT_ID.with(|id_opt| {
            *id_opt.borrow_mut() = self.next_id;
        });
        self.root_node.sync(
            &self.root_path,
            fs::metadata(&self.root_path),
            &mut self.deleted_events,
            &gi,
        );
        self.next_id = SourceFileID::NEXT_ID.with(|id_opt| *id_opt.borrow());
        self.stats = self.compute_stats();
    }

    /// Scan the tree for changes that have happened since the last scan.  Changes to the tree
    /// are introduced by the sync() method.
    pub fn scan(&'_ mut self) -> TreeScanner<'_> {
        let deleted_events = std::mem::take(&mut self.deleted_events);
        TreeScanner {
            deleted_events,
            stack: vec![TreeCursorMut {
                curr_path: self.root_path.clone(),
                curr_node: &mut self.root_node,
            }],
        }
    }

    /// Forget that the file at the given path was scanned so that the next scan reports it as
    /// a new file again, e.g. after it could not be read.
    pub fn mark_unscanned(&mut self, path: &Path) {
        let Ok(sub_path) = path.strip_prefix(&self.root_path) else {
            return;
        };
        let mut node = &mut self.root_node;
        for component in sub_path.components() {
            let Component::Normal(name) = component else {
                return;
            };
            node = match &mut node.content {
                SourceHierContent::Directory { entries } => match entries.get_mut(name) {
                    Some(child) => child,
                    None => return,
                },
                _ => return,
            };
        }
        if let SourceHierContent::File { .. } = node.content {
            node.last_scan_time = None;
        }
    }

    /// Give the file at the given path another ID, like the one it had before it was synced
    /// again, when its contents turned out to be the same.
    pub fn set_file_id(&mut self, path: &Path, id: SourceFileID) {
        let Ok(sub_path) = path.strip_prefix(&self.root_path) else {
            return;
        };
        let mut node = &mut self.root_node;
        for component in sub_path.components() {
            let Component::Normal(name) = component else {
                return;
            };
            node = match &mut node.content {
                SourceHierContent::Directory { entries } => match entries.get_mut(name) {
                    Some(child) => child,
                    None => return,
                },
                _ => return,
            };
        }
        if let SourceHierContent::File { info, .. } = &mut node.content {
            info.id = id;
        }
    }

    pub fn find_file(&self, path: &Path) -> Vec<(PathBuf, SourceFileInfo)> {
        let path_to_find = if path.is_absolute() {
            match path.strip_prefix(&self.root_path) {
                Ok(sub_path) => sub_path,
                Err(_) => return vec![],
            }
        } else {
            path
        };
        let mut retval = vec![];
        self.root_node
            .content
            .find_file(&self.root_path, path_to_find, &mut retval);
        retval
    }

    /// Visit every node in the hierarchy, depth-first, calling `f` on each.
    pub fn visit<F>(&self, mut f: F)
    where
        F: FnMut(&SourceHierNode),
    {
        fn walk<F>(node: &SourceHierNode, f: &mut F)
        where
            F: FnMut(&SourceHierNode),
        {
            f(node);
            if let SourceHierContent::Directory { entries } = &node.content {
                for child in entries.values() {
                    walk(child, f);
                }
            }
        }
        walk(&self.root_node, &mut f);
    }

    fn compute_stats(&self) -> SourceHierStats {
        let mut retval = SourceHierStats::default();

        self.visit(|node| match node.content {
            SourceHierContent::File { .. } => retval.files += 1,
            SourceHierContent::UnsupportedFile { .. } => retval.unsupported_files += 1,
            SourceHierContent::Directory { .. } => retval.directories += 1,
            SourceHierContent::Error { .. } => retval.errors += 1,
            SourceHierContent::Unknown { .. } => {}
        });

        retval
    }

    pub fn stats(&self) -> &SourceHierStats {
        &self.stats
    }

    /// Build a tree from the files that [`Self::entries()`] listed, for loading a tree that was
    /// saved.  The directories are made from the paths of the files, and [`Self::sync()`] finds
    /// anything else, like the files that changed since.  The next ID given out is after the
    /// highest ID of the entries.
    pub fn from_entries(path: &Path, entries: impl IntoIterator<Item = TreeEntry>) -> Self {
        let mut retval = Self::from(path);
        let now = SystemTime::now();
        for entry in entries {
            retval.next_id = retval.next_id.max(entry.id.0.saturating_add(1));
            let content = match entry.file {
                Some(file) => SourceHierContent::File {
                    info: SourceFileInfo {
                        language: file.language,
                        id: entry.id,
                    },
                    last_modified_time: file.last_modified_time,
                    size: file.size,
                },
                None => SourceHierContent::UnsupportedFile { id: entry.id },
            };
            let node = SourceHierNode {
                last_scan_time: entry.scanned.then_some(now),
                content,
            };
            retval.insert(&entry.rel_path, node);
        }
        retval.stats = retval.compute_stats();
        retval
    }

    /// Put a node at the given path relative to the root, making the directories above it.
    fn insert(&mut self, rel_path: &Path, node: SourceHierNode) {
        let mut names = rel_path
            .components()
            .filter_map(|comp| match comp {
                Component::Normal(name) => Some(name),
                _ => None,
            })
            .peekable();
        let mut curr = &mut self.root_node;
        if names.peek().is_none() {
            // The root is the file.
            *curr = node;
            return;
        }
        while let Some(name) = names.next() {
            if !matches!(curr.content, SourceHierContent::Directory { .. }) {
                curr.content = SourceHierContent::Directory {
                    entries: BTreeMap::new(),
                };
            }
            let SourceHierContent::Directory { entries } = &mut curr.content else {
                unreachable!();
            };
            if names.peek().is_none() {
                entries.insert(name.to_os_string(), node);
                return;
            }
            curr = entries
                .entry(name.to_os_string())
                .or_insert_with(|| SourceHierNode {
                    last_scan_time: None,
                    content: SourceHierContent::Directory {
                        entries: BTreeMap::new(),
                    },
                });
        }
    }

    /// The files in the tree, supported or not, ordered by their paths, for saving the tree.
    pub fn entries(&self) -> Vec<TreeEntry> {
        fn walk(rel_path: &Path, node: &SourceHierNode, accum: &mut Vec<TreeEntry>) {
            match &node.content {
                SourceHierContent::Directory { entries } => {
                    for (name, child) in entries {
                        walk(&rel_path.join(name), child, accum);
                    }
                }
                _ => accum.extend(TreeEntry::from_node(rel_path, node)),
            }
        }
        let mut retval = Vec::new();
        walk(Path::new(""), &self.root_node, &mut retval);
        retval
    }

    /// The file at the given path, relative to the root, if there is one.
    pub fn entry(&self, rel_path: &Path) -> Option<TreeEntry> {
        let mut node = &self.root_node;
        for component in rel_path.components() {
            let Component::Normal(name) = component else {
                return None;
            };
            node = match &node.content {
                SourceHierContent::Directory { entries } => entries.get(name)?,
                _ => return None,
            };
        }
        TreeEntry::from_node(rel_path, node)
    }
}

/// The state of a file in a supported language, see [`TreeEntry`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TreeEntryFile {
    pub language: SourceLanguage,
    pub last_modified_time: SystemTime,
    pub size: u64,
}

/// A file in a [`SourceHierTree`], as [`SourceHierTree::entries()`] lists it and
/// [`SourceHierTree::from_entries()`] takes it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TreeEntry {
    /// The path relative to the root, which is empty when the root is the file.
    pub rel_path: PathBuf,
    pub id: SourceFileID,
    /// The state of a file in a supported language, or `None` for any other file.
    pub file: Option<TreeEntryFile>,
    /// Whether the file was scanned, so it is not reported by [`SourceHierTree::scan()`] again.
    pub scanned: bool,
}

impl TreeEntry {
    fn from_node(rel_path: &Path, node: &SourceHierNode) -> Option<Self> {
        let (id, file) = match &node.content {
            SourceHierContent::File {
                info,
                last_modified_time,
                size,
            } => (
                info.id,
                Some(TreeEntryFile {
                    language: info.language,
                    last_modified_time: *last_modified_time,
                    size: *size,
                }),
            ),
            SourceHierContent::UnsupportedFile { id } => (*id, None),
            _ => return None,
        };
        Some(Self {
            rel_path: rel_path.to_path_buf(),
            id,
            file,
            scanned: node.last_scan_time.is_some(),
        })
    }
}

#[cfg(test)]
mod test {
    use crate::source_hier::{
        ScanEvent, SourceFileID, SourceFileInfo, SourceHierContent, SourceHierTree,
    };
    use crate::SourceLanguage;
    use fs_extra::dir::copy;
    use fs_extra::dir::CopyOptions;
    use insta::assert_yaml_snapshot;
    use std::fs;
    use std::fs::File;
    use std::io::Write;
    use std::path::Path;
    use std::path::PathBuf;
    use tempfile::{tempdir, TempDir};

    fn setup_test_environment(source_dir: &Path) -> TempDir {
        let temp_dir = tempdir().expect("Failed to create temporary directory");
        let dest_path = temp_dir.path().to_path_buf();

        // Copy the source directory content to the temporary directory
        let mut options = CopyOptions::new();
        options.overwrite = true; // Overwrite if files exist
        options.copy_inside = true; // Copy contents of source_dir into dest_path

        copy(source_dir, &dest_path, &options)
            .expect("Failed to copy source directory to temporary directory");

        temp_dir
    }

    fn redact_event(event: ScanEvent) -> ScanEvent {
        match event {
            ScanEvent::NewFile(path, info) => {
                ScanEvent::NewFile(path.file_name().unwrap().into(), info)
            }
            ScanEvent::DeletedFile(path, id) => {
                ScanEvent::DeletedFile(path.file_name().unwrap().into(), id)
            }
            ScanEvent::NewUnsupportedFile(path, id) => {
                ScanEvent::NewUnsupportedFile(path.file_name().unwrap().into(), id)
            }
        }
    }

    #[test]
    fn test_with_resources_dir() {
        let tests_path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests");
        let temp_test_dir = setup_test_environment(&tests_path);
        // Only the sources are kept, so that the IDs in the snapshots do not change whenever a
        // snapshot or a log file is added.
        for dir in ["snapshots", "resources"] {
            fs::remove_dir_all(temp_test_dir.path().join("tests").join(dir)).unwrap();
        }
        fs::create_dir(temp_test_dir.path().join(".git")).unwrap();
        File::create_new(temp_test_dir.path().join(".git/config"))
            .unwrap()
            .write_all("abc".as_bytes())
            .unwrap();
        let basic_path = temp_test_dir.path().join("tests/java/Basic.java");
        {
            let metadata = fs::metadata(&basic_path).unwrap();
            let mut perms = metadata.permissions();
            // Only the test's own temporary copy is made writable.
            #[allow(clippy::permissions_set_readonly_false)]
            perms.set_readonly(false);
            fs::set_permissions(&basic_path, perms).unwrap();
        }
        let mut tree = SourceHierTree::from(temp_test_dir.path());
        tree.sync();
        let events: Vec<ScanEvent> = tree.scan().map(redact_event).collect();
        assert_yaml_snapshot!(events);
        let find_res = tree.find_file(&basic_path);
        assert_eq!(
            find_res,
            vec![(
                basic_path.clone(),
                SourceFileInfo {
                    language: SourceLanguage::Java,
                    id: SourceFileID(1)
                }
            )]
        );
        let no_events: Vec<ScanEvent> = tree.scan().map(redact_event).collect();
        assert_yaml_snapshot!(no_events);
        fs::remove_file(temp_test_dir.path().join("tests/test_java.rs")).unwrap();
        File::create(temp_test_dir.path().join("new.rs"))
            .unwrap()
            .write_all("abc".as_bytes())
            .unwrap();
        File::options()
            .append(true)
            .open(&basic_path)
            .unwrap()
            .write_all("def".as_bytes())
            .unwrap();
        tree.sync();
        let new_and_updated_events: Vec<ScanEvent> = tree.scan().map(redact_event).collect();
        assert_yaml_snapshot!(new_and_updated_events);
        fs::remove_dir_all(temp_test_dir.path().join("tests/java")).unwrap();
        tree.sync();
        let deleted_dir_events: Vec<ScanEvent> = tree.scan().map(redact_event).collect();
        assert_yaml_snapshot!(deleted_dir_events);
    }

    /// A tree rebuilt from its entries is the same tree: it lists the same entries, gives out
    /// the next ID after the highest one and finds nothing new when it is synced again.
    #[test]
    fn test_entries_round_trip() {
        let temp_dir = tempdir().unwrap();
        let root = temp_dir.path();
        fs::create_dir_all(root.join("src/sub")).unwrap();
        fs::write(root.join("src/main.rs"), "fn main() {}").unwrap();
        fs::write(root.join("src/sub/lib.c"), "int x;").unwrap();
        fs::write(root.join("README.md"), "readme").unwrap();
        fs::write(root.join("new.java"), "class New {}").unwrap();
        let mut tree = SourceHierTree::from(root);
        tree.sync();
        let scanned: Vec<ScanEvent> = tree.scan().collect();
        assert_eq!(scanned.len(), 4);
        let entries = tree.entries();
        assert_eq!(
            entries
                .iter()
                .map(|entry| (entry.rel_path.clone(), entry.file.is_some(), entry.scanned))
                .collect::<Vec<_>>(),
            vec![
                (PathBuf::from("README.md"), false, true),
                (PathBuf::from("new.java"), true, true),
                (PathBuf::from("src/main.rs"), true, true),
                (PathBuf::from("src/sub/lib.c"), true, true),
            ]
        );
        assert_eq!(
            tree.entry(Path::new("src/sub/lib.c")).as_ref(),
            entries.last()
        );
        assert!(tree.entry(Path::new("src/sub")).is_none());

        let mut rebuilt = SourceHierTree::from_entries(root, entries.clone());
        assert_eq!(rebuilt.entries(), entries);
        assert_eq!(rebuilt.next_id, tree.next_id);
        assert_eq!(rebuilt.stats().files, 3);
        rebuilt.sync();
        assert_eq!(rebuilt.scan().count(), 0);
        assert_eq!(rebuilt.entries(), entries);

        // An entry that was not scanned is reported again.
        let mut unscanned = entries.clone();
        unscanned[1].scanned = false;
        let mut rebuilt = SourceHierTree::from_entries(root, unscanned);
        rebuilt.sync();
        let events: Vec<ScanEvent> = rebuilt.scan().collect();
        assert!(matches!(&events[..], [ScanEvent::NewFile(path, info)]
                if path == &root.join("new.java") && info.id == entries[1].id));

        // A root that is a file is its own entry.
        let file_root = root.join("new.java");
        let mut file_tree = SourceHierTree::from(&file_root);
        file_tree.sync();
        let file_entries = file_tree.entries();
        assert_eq!(file_entries.len(), 1);
        assert_eq!(file_entries[0].rel_path, PathBuf::new());
        let mut rebuilt = SourceHierTree::from_entries(&file_root, file_entries.clone());
        assert_eq!(rebuilt.entries(), file_entries);
        rebuilt.sync();
        assert_eq!(rebuilt.scan().count(), 1);
    }

    /// A file whose size changed is synced again, even if its modified time is the same.
    #[test]
    fn test_size_change_with_same_mtime() {
        let temp_dir = tempdir().unwrap();
        let path = temp_dir.path().join("a.c");
        fs::write(&path, "int x;").unwrap();
        let mtime = fs::metadata(&path).unwrap().modified().unwrap();
        let mut tree = SourceHierTree::from(temp_dir.path());
        tree.sync();
        assert_eq!(tree.scan().count(), 1);
        fs::write(&path, "int x, y;").unwrap();
        File::options()
            .write(true)
            .open(&path)
            .unwrap()
            .set_modified(mtime)
            .unwrap();
        tree.sync();
        let events: Vec<ScanEvent> = tree.scan().collect();
        assert!(matches!(
            &events[..],
            [ScanEvent::DeletedFile(..), ScanEvent::NewFile(..)]
        ));
    }

    #[test]
    fn test_unsupported_file_id() {
        let temp_dir = tempdir().expect("Failed to create temporary directory");
        let root = temp_dir.path();
        File::create(root.join("a.rs"))
            .unwrap()
            .write_all(b"fn main() {}")
            .unwrap();
        File::create(root.join("notes.txt"))
            .unwrap()
            .write_all(b"notes")
            .unwrap();

        fn ids(tree: &SourceHierTree) -> (SourceFileID, SourceFileID) {
            let mut file_id = None;
            let mut unsupported_id = None;
            tree.visit(|node| match &node.content {
                SourceHierContent::File { info, .. } => file_id = Some(info.id),
                SourceHierContent::UnsupportedFile { id } => unsupported_id = Some(*id),
                _ => {}
            });
            (file_id.unwrap(), unsupported_id.unwrap())
        }

        let mut tree = SourceHierTree::from(root);
        tree.sync();
        let (file_id, unsupported_id) = ids(&tree);
        assert_ne!(file_id, unsupported_id);
        let events: Vec<ScanEvent> = tree.scan().map(redact_event).collect();
        assert_eq!(events.len(), 2);
        assert!(events.iter().any(|event| matches!(
            event,
            ScanEvent::NewUnsupportedFile(path, id) if path == Path::new("notes.txt") && *id == unsupported_id
        )));

        tree.sync();
        assert_eq!(ids(&tree), (file_id, unsupported_id));
        assert_eq!(tree.scan().count(), 0);

        fs::remove_file(root.join("notes.txt")).unwrap();
        tree.sync();
        let events: Vec<ScanEvent> = tree.scan().map(redact_event).collect();
        assert!(matches!(
            events.as_slice(),
            [ScanEvent::DeletedFile(path, id)] if path == Path::new("notes.txt") && *id == unsupported_id
        ));
    }

    #[test]
    fn test_dir_replaced_by_file() {
        let temp_dir = tempdir().expect("Failed to create temporary directory");
        let root = temp_dir.path();
        fs::create_dir(root.join("docs")).unwrap();
        fs::write(root.join("docs/a.md"), "a").unwrap();
        let mut tree = SourceHierTree::from(root);
        tree.sync();
        assert_eq!(tree.scan().count(), 1);

        fs::remove_dir_all(root.join("docs")).unwrap();
        fs::write(root.join("docs"), "docs").unwrap();
        tree.sync();
        let events: Vec<ScanEvent> = tree.scan().map(redact_event).collect();
        assert!(events.iter().any(|event| matches!(
            event,
            ScanEvent::DeletedFile(path, _) if path == Path::new("a.md")
        )));
    }

    #[test]
    fn test_mark_unscanned() {
        let temp_dir = tempdir().expect("Failed to create temporary directory");
        let root = temp_dir.path();
        fs::create_dir(root.join("src")).unwrap();
        File::create(root.join("src/main.rs"))
            .unwrap()
            .write_all(b"fn main() {}")
            .unwrap();
        File::create(root.join("src/lib.rs"))
            .unwrap()
            .write_all(b"fn lib() {}")
            .unwrap();

        let mut tree = SourceHierTree::from(root);
        tree.sync();
        assert_eq!(tree.scan().count(), 2);
        assert_eq!(tree.scan().count(), 0);

        let main_path = root.join("src/main.rs");
        tree.mark_unscanned(&main_path);
        tree.mark_unscanned(&root.join("src/missing.rs"));
        tree.mark_unscanned(Path::new("/elsewhere/main.rs"));
        let paths: Vec<PathBuf> = tree
            .scan()
            .map(|event| match event {
                ScanEvent::NewFile(path, _) => path,
                ScanEvent::NewUnsupportedFile(path, _) => panic!("unexpected new {:?}", path),
                ScanEvent::DeletedFile(path, _) => panic!("unexpected delete of {:?}", path),
            })
            .collect();
        assert_eq!(paths, vec![main_path]);
    }

    #[test]
    fn test_gitignore_filtering() {
        let temp_dir = tempdir().expect("Failed to create temporary directory");
        let root = temp_dir.path();

        // Create a .gitignore that ignores *.log files and the "build/" directory
        let mut gitignore = File::create(root.join(".gitignore")).unwrap();
        writeln!(gitignore, "*.log").unwrap();
        writeln!(gitignore, "build/").unwrap();
        drop(gitignore);

        // Create files: one that should be found, ones that should be ignored
        fs::create_dir(root.join("src")).unwrap();
        File::create(root.join("src/main.rs"))
            .unwrap()
            .write_all(b"fn main() {}")
            .unwrap();
        File::create(root.join("debug.log"))
            .unwrap()
            .write_all(b"some log")
            .unwrap();
        fs::create_dir(root.join("build")).unwrap();
        File::create(root.join("build/output.rs"))
            .unwrap()
            .write_all(b"generated")
            .unwrap();

        let mut tree = SourceHierTree::from(root);
        tree.sync();
        let events: Vec<ScanEvent> = tree.scan().map(redact_event).collect();

        // Only main.rs should appear as a NewFile event
        assert!(events
            .iter()
            .any(|e| matches!(e, ScanEvent::NewFile(p, _) if p == Path::new("main.rs"))));
        assert!(!events
            .iter()
            .any(|e| matches!(e, ScanEvent::NewFile(p, _) if p == Path::new("debug.log"))));
        assert!(!events
            .iter()
            .any(|e| matches!(e, ScanEvent::NewFile(p, _) if p == Path::new("output.rs"))));

        // Verify stats don't count ignored files
        let stats = tree.stats();
        assert_eq!(stats.files, 1);
    }

    fn write_file(path: &Path, content: &str) {
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, content).unwrap();
    }

    fn new_file_names(tree: &mut SourceHierTree) -> Vec<String> {
        let mut names: Vec<String> = tree
            .scan()
            .filter_map(|event| match event {
                ScanEvent::NewFile(path, _) => {
                    Some(path.file_name().unwrap().to_string_lossy().to_string())
                }
                ScanEvent::NewUnsupportedFile(..) | ScanEvent::DeletedFile(..) => None,
            })
            .collect();
        names.sort();
        names
    }

    #[test]
    fn test_nested_gitignore() {
        let temp_dir = tempdir().expect("Failed to create temporary directory");
        let root = temp_dir.path();

        write_file(&root.join(".gitignore"), "*.py\n");
        write_file(&root.join("src/main.rs"), "fn main() {}");
        write_file(&root.join("other.py"), "");
        // A virtualenv ignores everything inside of it.
        write_file(&root.join(".venv/.gitignore"), "*\n");
        write_file(&root.join(".venv/lib/site-packages/pkg.py"), "");
        // A closer .gitignore can whitelist what a parent ignored and vice-versa.
        write_file(&root.join("gen/.gitignore"), "*.rs\n!keep.rs\n!tool.py\n");
        write_file(&root.join("gen/out.rs"), "");
        write_file(&root.join("gen/keep.rs"), "");
        write_file(&root.join("gen/tool.py"), "");

        let mut tree = SourceHierTree::from(root);
        tree.sync();
        assert_eq!(
            new_file_names(&mut tree),
            vec!["keep.rs", "main.rs", "tool.py"]
        );
        assert_eq!(tree.stats().files, 3);
    }

    #[test]
    fn test_gitignore_in_parent_of_root() {
        let temp_dir = tempdir().expect("Failed to create temporary directory");
        let repo = temp_dir.path();

        fs::create_dir(repo.join(".git")).unwrap();
        write_file(&repo.join(".gitignore"), "skip/\n");
        write_file(&repo.join("project/.gitignore"), "*.py\n");
        write_file(&repo.join("project/main.rs"), "");
        write_file(&repo.join("project/app.py"), "");
        write_file(&repo.join("project/skip/gen.rs"), "");

        let mut tree = SourceHierTree::from(&repo.join("project"));
        tree.sync();
        assert_eq!(new_file_names(&mut tree), vec!["main.rs"]);
    }

    #[test]
    fn test_gitignore_above_nested_repo() {
        let temp_dir = tempdir().expect("Failed to create temporary directory");
        let outer = temp_dir.path();

        fs::create_dir(outer.join(".git")).unwrap();
        write_file(&outer.join(".gitignore"), "*\n");
        write_file(&outer.join("project/.gitignore"), "*.py\n");
        write_file(&outer.join("project/main.rs"), "");
        write_file(&outer.join("project/app.py"), "");

        // The project is ignored until it is a repository of its own.
        let mut tree = SourceHierTree::from(&outer.join("project"));
        tree.sync();
        assert!(new_file_names(&mut tree).is_empty());

        fs::create_dir(outer.join("project/.git")).unwrap();
        tree.sync();
        assert_eq!(new_file_names(&mut tree), vec!["main.rs"]);
    }

    #[test]
    fn test_newly_ignored_files_are_deleted() {
        let temp_dir = tempdir().expect("Failed to create temporary directory");
        let root = temp_dir.path();

        write_file(&root.join("src/main.rs"), "");
        write_file(&root.join(".venv/lib/pkg.py"), "");

        let mut tree = SourceHierTree::from(root);
        tree.sync();
        assert_eq!(new_file_names(&mut tree), vec!["main.rs", "pkg.py"]);

        write_file(&root.join(".venv/.gitignore"), "*\n");
        tree.sync();
        let events: Vec<ScanEvent> = tree.scan().map(redact_event).collect();
        assert_eq!(events.len(), 1);
        assert!(matches!(&events[0], ScanEvent::DeletedFile(p, _) if p == Path::new("pkg.py")));
        assert_eq!(tree.stats().files, 1);
    }
}
