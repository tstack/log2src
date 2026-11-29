//! What changed in a [`LogMatcher`]'s statements from one [`LogMatcher::generation()`] to
//! another, so a caller that matched a lot of log messages, like lnav, only has to match again
//! the ones whose statement might be different now, instead of all of them.
//!
//! A match only depends on the statement that won it, as long as it matched the whole message:
//! the candidates are tried in order and the first one that fits is taken, see
//! `choose_match()`, so removing a statement that did not win leaves the winner alone, and a
//! statement that was added can only win a message that it matches.  A match found by reading
//! the message in pieces depends on the statements for the other pieces too, see
//! [`StatementMatch::from_reading`].
//!
//! The changes are kept per file, since a file that changed gets a new ID, and so do all of its
//! statements.  A file whose statements' levels or categories changed, which
//! `prune_log_calls()` can do without the file changing, is counted as removed and added.
//! Only the statements that can win a match, see [`can_win()`], are counted, so a change to a
//! file that only has, say, `println!()`s does not change any match.

use crate::prefilter::Prefilter;
use crate::source_hier::SourceFileID;
use crate::{
    has_fallback_quality, LogMatcher, LogRef, MessageCategory, Statement, StatementId,
    StatementMatch, StatementsInFile,
};
use std::collections::{HashMap, HashSet, VecDeque};
use std::hash::{DefaultHasher, Hash, Hasher};
use std::path::PathBuf;
use std::sync::{Arc, PoisonError, RwLock};

/// The most changes that are kept, so a caller that is a few scans behind, like one that was
/// partway through matching its messages again when the source was scanned again, can still
/// catch up without matching everything.  A scan that changed nothing is not counted.
const MAX_STEPS: usize = 4;

/// The most generations before the last one whose scans changed nothing that are kept, for
/// each step, see [`Step::from`].
const MAX_SAME: usize = 16;

/// The most statements that the kept steps can have removed and added, all together, counted
/// by the statements in the files that changed, since the prefilter of the added ones takes
/// memory and time, and a statement that was both counts twice.  Past this, the oldest steps
/// are dropped, and a single scan that changed more than this, like after checking out another
/// branch, is not kept at all, so everything is matched again, which is not much more work
/// than checking a lot of changes anyway.
const MAX_CHANGES: usize = 50_000;

/// What [`StatementChanges::recheck()`] says to do with a log message.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Recheck {
    /// The message's match, or lack of one, is still what matching it again would give.
    Keep,
    /// The message has to be matched again.
    Rematch,
}

/// True if a statement can win a match, see `choose_match()`, so a change to it matters.
pub(crate) fn can_win(stmt: &Statement) -> bool {
    stmt.category == MessageCategory::Log || has_fallback_quality(stmt)
}

/// A file with statements, as the [`SourceHierTree::epoch()`](crate::SourceHierTree::epoch)
/// its ID was given out in and the ID, like in a [`StatementId`](crate::StatementId).
type FileKey = (u64, SourceFileID);

/// What is kept about a file's statements that can win a match.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
struct FileStatements {
    /// A hash of the ID, level and category of each of them.
    hash: u64,
    /// How many there are.
    count: usize,
}

/// The files with statements that can win a match, as of a generation.
type Snapshot = HashMap<FileKey, FileStatements>;

/// The changes from one generation to the next.
#[derive(Debug)]
struct Step {
    /// The generation before this step, and the ones before that whose scans changed nothing,
    /// up to [`MAX_SAME`] of them.
    from: Vec<u64>,
    /// The files that are gone, or whose statements' levels or categories changed.
    removed: HashSet<FileKey>,
    /// The files that are new, or whose statements' levels or categories changed.
    added: Vec<FileKey>,
    /// The statements in `removed` and `added`, see [`MAX_CHANGES`].
    changes: usize,
}

/// The last few [`Step`]s, and the statements as of the last one, see
/// [`LogMatcher::changes_since()`].
#[derive(Debug)]
pub(crate) struct ChangeHistory {
    /// The generation of `snapshot`, or `None` before the first scan.
    generation: Option<u64>,
    snapshot: Snapshot,
    /// The generations after the last step whose statements are the same as `generation`'s,
    /// since the scans that got to them changed nothing, up to [`MAX_SAME`] of them.
    same_as_now: Vec<u64>,
    /// Oldest first.
    steps: VecDeque<Step>,
    /// The [`Combined`] changes since a generation, built the first time they are asked for.
    /// They refer to the statements in the matcher, so they are dropped whenever the
    /// statements are scanned.
    combined: RwLock<HashMap<u64, Arc<Combined>>>,
    /// [`MAX_CHANGES`], which a test can lower.
    max_changes: usize,
}

impl Default for ChangeHistory {
    fn default() -> Self {
        Self {
            generation: None,
            snapshot: Snapshot::default(),
            same_as_now: Vec::new(),
            steps: VecDeque::new(),
            combined: RwLock::default(),
            max_changes: MAX_CHANGES,
        }
    }
}

/// All of the steps since a generation.
#[derive(Debug)]
struct Combined {
    removed: HashSet<FileKey>,
    /// For each root that has any, a prefilter of the statements in the files that were added
    /// and are still there, which can match a message, or part of one.
    added: Vec<(PathBuf, Prefilter)>,
}

/// Keep only the last [`MAX_SAME`] of `generations`.
fn trim_same(generations: &mut Vec<u64>) {
    let excess = generations.len().saturating_sub(MAX_SAME);
    generations.drain(..excess);
}

impl ChangeHistory {
    /// Remember the statements as of `generation`, and what changed since the last time.
    fn record(&mut self, generation: u64, snapshot: Snapshot) {
        self.combined
            .get_mut()
            .unwrap_or_else(PoisonError::into_inner)
            .clear();
        let Some(from) = self.generation.replace(generation) else {
            self.snapshot = snapshot;
            return;
        };
        if from == generation {
            return;
        }
        let mut changes = 0;
        let removed: HashSet<FileKey> = self
            .snapshot
            .iter()
            .filter(|(key, stmts)| snapshot.get(key) != Some(stmts))
            .map(|(key, stmts)| {
                changes += stmts.count;
                *key
            })
            .collect();
        let added: Vec<FileKey> = snapshot
            .iter()
            .filter(|(key, stmts)| self.snapshot.get(key) != Some(stmts))
            .map(|(key, stmts)| {
                changes += stmts.count;
                *key
            })
            .collect();
        self.snapshot = snapshot;
        self.same_as_now.push(from);
        if removed.is_empty() && added.is_empty() {
            // The statements are the same as `from`'s, so the changes since it are the changes
            // since `generation`.
            trim_same(&mut self.same_as_now);
            return;
        }
        let mut from = std::mem::take(&mut self.same_as_now);
        trim_same(&mut from);
        if changes > self.max_changes {
            // The changes since any earlier generation include this step's, so none are known.
            self.steps.clear();
            return;
        }
        self.steps.push_back(Step {
            from,
            removed,
            added,
            changes,
        });
        let mut total: usize = self.steps.iter().map(|step| step.changes).sum();
        while self.steps.len() > MAX_STEPS || total > self.max_changes {
            let oldest = self.steps.pop_front().expect("there is a step");
            total -= oldest.changes;
        }
    }
}

/// The changes to a [`LogMatcher`]'s statements since a generation, from
/// [`LogMatcher::changes_since()`].
#[derive(Clone)]
pub struct StatementChanges<'a> {
    matcher: &'a LogMatcher,
    combined: Arc<Combined>,
}

impl StatementChanges<'_> {
    /// True if no statements were added, so only the messages whose statement was removed
    /// have to be matched again, which can be told without reading them, see
    /// [`Self::removed()`].
    pub fn nothing_added(&self) -> bool {
        self.combined.added.is_empty()
    }

    /// True if no statements were removed, so a message only has to be matched again if an
    /// added statement might match it.
    pub fn nothing_removed(&self) -> bool {
        self.combined.removed.is_empty()
    }

    /// True if nothing changed, so every message's match is still right.
    pub fn is_empty(&self) -> bool {
        self.nothing_added() && self.nothing_removed()
    }

    /// True if a message whose match was `previous`, or nothing, has to be matched again
    /// because of the statements that were removed.  When [`Self::nothing_added()`], that is
    /// all that has to be checked, so the message does not have to be read.
    pub fn removed(&self, previous: Option<&PreviousMatch>) -> bool {
        let removed = &self.combined.removed;
        previous.is_some_and(|previous| {
            removed.contains(&(previous.id.epoch, previous.id.file))
                || (previous.from_reading && !removed.is_empty())
        })
    }

    /// Check if a log message that was matched to `previous`, or to nothing, with the same
    /// `fallback`, see [`LogMatchOptions::fallback`](crate::LogMatchOptions::fallback), has to
    /// be matched again: its statement was removed, see [`Self::removed()`], or a statement
    /// that was added has its key literal in the message, so it might match all or part of it.
    /// That is checked with a prefilter of only the added statements, which is much faster than
    /// matching the message.
    pub fn recheck(
        &self,
        log_ref: &LogRef,
        fallback: bool,
        previous: Option<&PreviousMatch>,
    ) -> Recheck {
        if self.removed(previous) || self.might_match_added(log_ref, fallback) {
            Recheck::Rematch
        } else {
            Recheck::Keep
        }
    }

    fn might_match_added(&self, log_ref: &LogRef, fallback: bool) -> bool {
        let body = log_ref.body();
        self.combined.added.iter().any(|(root, prefilter)| {
            let Some(tree) = self.matcher.roots.get(root) else {
                return false;
            };
            // The same statements that matching the message, or explaining it, would use, see
            // `LogMatcher::explain_log_body()`.
            tree.prefiltered_candidates(prefilter, log_ref, body)
                .iter()
                .any(|(_, src_ref)| fallback || src_ref.category != MessageCategory::Other)
        })
    }
}

/// [`StatementChanges`] kept without borrowing the matcher, like between calls that each lock
/// it, see [`StatementChanges::detach()`] and [`LogMatcher::attach_changes()`], so the changes
/// don't have to be looked up for every message.
#[derive(Clone, Debug)]
pub struct DetachedChanges {
    /// The matcher's generation when these were detached: `combined` refers to its statements.
    generation: u64,
    combined: Arc<Combined>,
}

impl StatementChanges<'_> {
    /// These changes, to keep without borrowing the matcher.
    pub fn detach(&self) -> DetachedChanges {
        DetachedChanges {
            generation: self.matcher.generation,
            combined: self.combined.clone(),
        }
    }
}

/// What is kept about a log message's match to check it with [`StatementChanges::recheck()`].
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct PreviousMatch {
    pub id: StatementId,
    /// See [`StatementMatch::from_reading`].
    pub from_reading: bool,
}

impl From<&StatementMatch> for PreviousMatch {
    fn from(found: &StatementMatch) -> Self {
        Self {
            id: found.id,
            from_reading: found.from_reading,
        }
    }
}

impl LogMatcher {
    /// The changes to the statements since `generation`, a [`Self::generation()`] as of the end
    /// of an earlier [`Self::refresh()`], or `None` if that is too long ago, or was not the end
    /// of a refresh, so everything has to be matched again.  The changes are only known from
    /// one refresh to the next, so a generation in the middle of one is not known.
    pub fn changes_since(&self, generation: u64) -> Option<StatementChanges<'_>> {
        let history = &self.history;
        if history.generation? != self.generation {
            return None;
        }
        if let Some(combined) = history
            .combined
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .get(&generation)
        {
            return Some(StatementChanges {
                matcher: self,
                combined: combined.clone(),
            });
        }
        let start = if generation == self.generation || history.same_as_now.contains(&generation) {
            history.steps.len()
        } else {
            history
                .steps
                .iter()
                .position(|step| step.from.contains(&generation))?
        };
        let steps = history.steps.range(start..);
        let mut removed = HashSet::new();
        let mut added = HashSet::new();
        for step in steps {
            removed.extend(step.removed.iter().copied());
            added.extend(step.added.iter().copied());
        }
        let combined = Arc::new(Combined {
            removed,
            added: self.added_prefilters(&added),
        });
        history
            .combined
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .insert(generation, combined.clone());
        Some(StatementChanges {
            matcher: self,
            combined,
        })
    }

    /// `changes` as [`StatementChanges`] again, or `None` if the statements were scanned since
    /// they were detached, so they are out of date.
    pub fn attach_changes(&self, changes: &DetachedChanges) -> Option<StatementChanges<'_>> {
        (self.history.generation == Some(self.generation) && changes.generation == self.generation)
            .then(|| StatementChanges {
                matcher: self,
                combined: changes.combined.clone(),
            })
    }

    /// For each root with any of the `added` files that are still there, a prefilter of their
    /// statements that can match a message, or part of one.  An added file that is gone was
    /// removed again since, so it does not matter.
    fn added_prefilters(&self, added: &HashSet<FileKey>) -> Vec<(PathBuf, Prefilter)> {
        self.roots
            .iter()
            .filter_map(|(root, tree)| {
                let files: Vec<&StatementsInFile> = added
                    .iter()
                    .filter_map(|(epoch, file)| {
                        tree.files_with_statements
                            .get(file)
                            .filter(|sif| sif.epoch == *epoch)
                    })
                    .filter(|sif| {
                        sif.matchable_statements()
                            .any(|src_ref| can_win(src_ref.stmt))
                    })
                    .collect();
                if files.is_empty() {
                    return None;
                }
                Some((root.clone(), Prefilter::new(files.into_iter(), can_win)))
            })
            .collect()
    }

    /// Remember the statements as of now, and what changed since the last time, for
    /// [`Self::changes_since()`].  Called at the end of [`Self::refresh()`].
    pub(crate) fn record_changes(&mut self) {
        if self.history.generation == Some(self.generation) {
            // The statements did not change, but the derived ones may have been made again, so
            // the prefilters of the added ones are built again too.
            self.history
                .combined
                .get_mut()
                .unwrap_or_else(PoisonError::into_inner)
                .clear();
            return;
        }
        let snapshot = self
            .roots
            .values()
            .flat_map(|tree| tree.files_with_statements.values())
            .filter_map(|sif| {
                let mut hasher = DefaultHasher::new();
                let mut count = 0;
                for (index, src_ref) in sif.matchable_statements().enumerate() {
                    if !can_win(src_ref.stmt) {
                        continue;
                    }
                    let Some(key) = sif.key_at(index) else {
                        continue;
                    };
                    (key, src_ref.level, src_ref.category).hash(&mut hasher);
                    count += 1;
                }
                (count > 0).then(|| {
                    let stmts = FileStatements {
                        hash: hasher.finish(),
                        count,
                    };
                    ((sif.epoch, sif.id), stmts)
                })
            })
            .collect();
        self.history.record(self.generation, snapshot);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{LogRefBuilder, ProgressTracker};
    use std::fs;
    use std::path::Path;

    const MESSAGES: &[&str] = &[
        "starting worker 3",
        "stopped worker 3 after 10 tasks",
        "disk sda is full",
        "request 42 took 7ms",
        "eth0: request 42 took 7ms",
        "connection reset by peer",
        "worker pool ready",
    ];

    fn scan(matcher: &mut LogMatcher) -> u64 {
        let summary = matcher.refresh(None, &ProgressTracker::new());
        assert!(summary.extract.errors.is_empty());
        matcher.generation()
    }

    fn match_all(matcher: &LogMatcher) -> Vec<Option<StatementMatch>> {
        MESSAGES
            .iter()
            .map(|msg| {
                let log_ref = LogRefBuilder::new().with_body(Some(msg)).build(msg);
                matcher.match_statement(&log_ref, false)
            })
            .collect()
    }

    /// The recheck of each of the messages, which were matched to `before`, and that the ones
    /// that are kept match the same as before.
    fn recheck_all(
        matcher: &LogMatcher,
        since: u64,
        before: &[Option<StatementMatch>],
    ) -> Vec<Recheck> {
        let changes = matcher.changes_since(since).unwrap();
        let after = match_all(matcher);
        MESSAGES
            .iter()
            .zip(before.iter().zip(&after))
            .map(|(msg, (before, after))| {
                let log_ref = LogRefBuilder::new().with_body(Some(msg)).build(msg);
                let previous = before.as_ref().map(PreviousMatch::from);
                let recheck = changes.recheck(&log_ref, false, previous.as_ref());
                if recheck == Recheck::Keep {
                    assert_eq!(before, after, "{msg:?} was kept");
                }
                recheck
            })
            .collect()
    }

    fn write(root: &Path, name: &str, body: &str) {
        fs::write(root.join(name), format!("fn f() {{\n{body}}}\n")).unwrap();
    }

    #[test]
    fn test_recheck() {
        use Recheck::{Keep, Rematch};

        let temp_dir = tempfile::tempdir().unwrap();
        let root = temp_dir.path();
        write(
            root,
            "a.rs",
            "    info!(\"starting worker {}\", n);\n    \
             info!(\"stopped worker {} after {} tasks\", n, t);\n    \
             warn!(\"disk {} is full\", d);\n",
        );
        write(
            root,
            "b.rs",
            "    info!(\"request {} took {}ms\", id, ms);\n",
        );
        let mut matcher = LogMatcher::new();
        matcher.add_root(root).unwrap();
        let first = scan(&mut matcher);
        let at_first = match_all(&matcher);
        assert!(at_first[0].is_some_and(|found| !found.from_reading));
        assert!(at_first[4].is_some_and(|found| found.from_reading));
        assert!(at_first[5].is_none());
        assert!(matcher.changes_since(first).unwrap().is_empty());
        assert!(matcher.changes_since(first + 1).is_none());

        // Nothing changed.
        assert_eq!(scan(&mut matcher), first);
        assert!(matcher.changes_since(first).unwrap().is_empty());

        // A new statement in a changed file: the file's other statements get new IDs.
        write(
            root,
            "b.rs",
            "    info!(\"request {} took {}ms\", id, ms);\n    \
             info!(\"connection reset by {}\", who);\n",
        );
        let second = scan(&mut matcher);
        assert_ne!(second, first);
        let changes = matcher.changes_since(first).unwrap();
        assert!(!changes.nothing_added());
        assert_eq!(
            recheck_all(&matcher, first, &at_first),
            [Keep, Keep, Keep, Rematch, Rematch, Rematch, Keep]
        );
        let at_second = match_all(&matcher);
        assert!(at_second[5].is_some());

        // A new file with a statement that matches only one message.
        write(root, "c.rs", "    info!(\"worker pool ready\");\n");
        let third = scan(&mut matcher);
        assert_eq!(
            recheck_all(&matcher, second, &at_second),
            [Keep, Keep, Keep, Keep, Keep, Keep, Rematch]
        );
        // From two scans back, the changes of both are rechecked.
        assert_eq!(
            recheck_all(&matcher, first, &at_first),
            [Keep, Keep, Keep, Rematch, Rematch, Rematch, Rematch]
        );
        let at_third = match_all(&matcher);

        // Removing a file only rematches its messages, and the ones read in pieces, which
        // don't have to be read to tell.
        fs::remove_file(root.join("a.rs")).unwrap();
        scan(&mut matcher);
        let changes = matcher.changes_since(third).unwrap();
        assert!(changes.nothing_added());
        let removed: Vec<bool> = at_third
            .iter()
            .map(|found| changes.removed(found.map(|found| PreviousMatch::from(&found)).as_ref()))
            .collect();
        assert_eq!(removed, [true, true, true, false, true, false, false]);
        assert_eq!(
            recheck_all(&matcher, third, &at_third),
            [Rematch, Rematch, Rematch, Keep, Rematch, Keep, Keep]
        );
    }

    /// A change to statements that can't win a match changes nothing.
    #[test]
    fn test_changes_that_cannot_win() {
        let temp_dir = tempfile::tempdir().unwrap();
        let root = temp_dir.path();
        let mut matcher = LogMatcher::new();
        matcher.add_root(root).unwrap();
        write(root, "a.rs", "    info!(\"starting worker {}\", n);\n");
        let first = scan(&mut matcher);
        write(root, "b.rs", "    println!(\"ok\");\n");
        let second = scan(&mut matcher);
        assert_ne!(second, first);
        assert!(matcher.changes_since(first).unwrap().is_empty());
    }

    /// Scans that changed nothing, like after a file was saved with the same contents, don't
    /// push out the steps that did.
    #[test]
    fn test_scans_without_changes() {
        let temp_dir = tempfile::tempdir().unwrap();
        let root = temp_dir.path();
        let mut matcher = LogMatcher::new();
        matcher.add_root(root).unwrap();
        write(root, "a.rs", "    info!(\"scan 0\");\n");
        let first = scan(&mut matcher);
        write(root, "a.rs", "    info!(\"scan 1\");\n");
        let second = scan(&mut matcher);
        let mut generations = vec![second];
        for _ in 0..=MAX_STEPS {
            write(root, "b.rs", "    println!(\"ok\");\n");
            generations.push(scan(&mut matcher));
            fs::remove_file(root.join("b.rs")).unwrap();
            generations.push(scan(&mut matcher));
        }
        assert!(generations.windows(2).all(|pair| pair[0] != pair[1]));
        let changes = matcher.changes_since(first).unwrap();
        assert!(!changes.nothing_added());
        assert!(!changes.nothing_removed());
        for generation in generations {
            assert!(matcher.changes_since(generation).unwrap().is_empty());
        }
    }

    /// Only the last few scans are kept.
    #[test]
    fn test_changes_since_too_old() {
        let temp_dir = tempfile::tempdir().unwrap();
        let root = temp_dir.path();
        let mut matcher = LogMatcher::new();
        matcher.add_root(root).unwrap();
        write(root, "a.rs", "    info!(\"scan 0\");\n");
        let mut generations = vec![scan(&mut matcher)];
        for scan_no in 1..=MAX_STEPS + 1 {
            write(
                root,
                "a.rs",
                &format!("    info!(\"scan number {scan_no}\");\n"),
            );
            generations.push(scan(&mut matcher));
        }
        assert!(generations.windows(2).all(|pair| pair[0] != pair[1]));
        assert!(matcher.changes_since(generations[0]).is_none());
        let changes = matcher.changes_since(generations[1]).unwrap();
        assert!(!changes.nothing_added());
    }

    /// Past the limit on the changes, the oldest steps are dropped, and a scan that changed
    /// too much is not kept, so the generations before it need everything matched again.
    #[test]
    fn test_changes_limit() {
        let temp_dir = tempfile::tempdir().unwrap();
        let root = temp_dir.path();
        let mut matcher = LogMatcher::new();
        matcher.history.max_changes = 5;
        matcher.add_root(root).unwrap();
        let statements = |count: usize, name: &str| {
            (0..count)
                .map(|n| format!("    info!(\"{name} message {n}\");\n"))
                .collect::<String>()
        };
        write(root, "a.rs", &statements(1, "a"));
        let first = scan(&mut matcher);
        // Two changes each: one statement removed, one added.
        write(root, "a.rs", &statements(1, "b"));
        let second = scan(&mut matcher);
        write(root, "a.rs", &statements(1, "c"));
        let third = scan(&mut matcher);
        assert!(matcher.changes_since(first).is_some());
        write(root, "a.rs", &statements(1, "d"));
        let fourth = scan(&mut matcher);
        // Six changes in all, so the oldest step is dropped.
        assert!(matcher.changes_since(first).is_none());
        assert!(matcher.changes_since(second).is_some());
        assert!(matcher.changes_since(third).is_some());
        // One removed and six added is too many for one step.
        write(root, "a.rs", &statements(6, "e"));
        let fifth = scan(&mut matcher);
        assert!(matcher.changes_since(fourth).is_none());
        assert!(matcher.changes_since(third).is_none());
        assert!(matcher.changes_since(fifth).unwrap().is_empty());
        // The next small change is kept again.
        write(root, "c.rs", &statements(1, "f"));
        scan(&mut matcher);
        let changes = matcher.changes_since(fifth).unwrap();
        assert!(!changes.nothing_added());
    }
}
