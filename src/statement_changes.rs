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
//! A file that changed gets a new ID, and so do all of its statements, but most of them are
//! the same as before, like after an edit somewhere else in the file.  So a changed file's
//! statements are paired with the ones it had by their [`match_signature()`], which leaves out
//! where they are, and a pair is a rename: a message matched to the old ID is matched to the
//! new one now, without matching it again.  Only the statements without a pair are removed and
//! added.  A statement that is on other lines now is "moved": where it is only matters to a
//! message with a line number, see `line_distance()`, so only those are checked again for it.
//! Its column, and its line, also order it after the statements that tie with it in the same
//! file, see `compare_candidates()`, so when the pairs aren't in the same order as before, all
//! of the file's statements are removed and added instead.  A statement whose level or
//! category changed, which `prune_log_calls()` can do without the file changing, has another
//! signature, so it is removed and added too.  Only the statements that can win a match, see
//! [`can_win()`], are counted, so a change to a file that only has, say, `println!()`s does not
//! change any match.
//!
//! A message with the name of a logger, like `app.db`, is only matched in the logger's files, if
//! there are any, see `LogMatcher::resolve_logger()`.  So its match can also change because a
//! file got its first statement, or lost its last one, no matter what the statement is.

use crate::prefilter::Prefilter;
use crate::source_hier::SourceFileID;
use crate::{
    has_fallback_quality, match_signature, LogLevel, LogMatcher, LogRef, LoggerName,
    MessageCategory, Statement, StatementId, StatementMatch, StatementsInFile,
};
use std::collections::{HashMap, HashSet, VecDeque};
use std::path::PathBuf;
use std::sync::{Arc, PoisonError, RwLock};

/// The most changes that are kept, so a caller that is a few scans behind, like one that was
/// partway through matching its messages again when the source was scanned again, can still
/// catch up without matching everything.  A scan that changed nothing is not counted.
const MAX_STEPS: usize = 4;

/// The most generations before the last one whose scans changed nothing that are kept, for
/// each step, see [`Step::from`].
const MAX_SAME: usize = 16;

/// The most statements that the kept steps can have removed and added, all together, since
/// the prefilter of the added ones takes memory and time, and a statement that was both counts
/// twice.  Renames don't count, since they don't need a prefilter.  Past this, the oldest steps
/// are dropped, and a single scan that changed more than this is not kept at all, so
/// everything is matched again, which is not much more work than checking a lot of changes
/// anyway.
const MAX_CHANGES: usize = 50_000;

/// What [`StatementChanges::recheck()`] says to do with a log message.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Recheck {
    /// The message's match, or lack of one, is still what matching it again would give, with
    /// its statement's ID renamed, see [`StatementChanges::renamed()`].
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

/// What is kept about a statement that can win a match.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
struct StatementState {
    id: StatementId,
    /// See [`match_signature()`].  It only depends on the statement, so it is taken from the
    /// last snapshot for a statement with the same ID, see `LogMatcher::record_changes()`.
    content: u64,
    level: LogLevel,
    category: MessageCategory,
    /// The first and last lines, and the column.
    position: (usize, usize, usize),
}

impl StatementState {
    /// What pairs the statement with the one it was before, see the module docs.
    fn signature(&self) -> (u64, LogLevel, MessageCategory) {
        (self.content, self.level, self.category)
    }

    /// Where the statement is, as it orders the statements of a file that tie otherwise.
    fn order(&self) -> (usize, usize) {
        (self.position.0, self.position.2)
    }

    /// Whether `other`, the same statement as this one, is on other lines, see the module
    /// docs.
    fn moved_to(&self, other: &StatementState) -> bool {
        (self.position.0, self.position.1) != (other.position.0, other.position.1)
    }
}

/// The statements that can win a match in a file, in `matchable_statements()` order.
type FileStatements = Vec<StatementState>;

/// The files with statements that can win a match, as of a generation, by their root and path,
/// which stay the same when a file changes, unlike its ID.
type Snapshot = HashMap<FilePath, FileStatements>;

/// The root of a file and its path.
type FilePath = (PathBuf, String);

/// Where a statement's ID went, see the module docs.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
struct Renamed {
    to: StatementId,
    /// Whether the statement is on other lines now.
    moved: bool,
}

/// The changes from one generation to the next.
#[derive(Debug)]
struct Step {
    /// The generation before this step, and the ones before that whose scans changed nothing,
    /// up to [`MAX_SAME`] of them.
    from: Vec<u64>,
    /// The statements that are gone, or whose levels or categories changed.
    removed: HashSet<StatementId>,
    /// The statements that are new, or whose levels or categories changed.
    added: HashSet<StatementId>,
    /// The statements that are the same, with new IDs.
    renamed: HashMap<StatementId, Renamed>,
    /// The files that did not have any statements before.
    gained_files: HashSet<FilePath>,
    /// The files that do not have any statements now.
    lost_files: HashSet<FilePath>,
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
    /// The statements from any generation since that are gone now.
    removed: HashSet<StatementId>,
    /// The statements from any generation since that have another ID now, by their ID then.
    renamed: HashMap<StatementId, Renamed>,
    /// For each root that has any, a prefilter of the statements that were added and are still
    /// there, which can match a message, or part of one.
    added: Vec<(PathBuf, Prefilter)>,
    /// Like `added`, for the statements that moved, see [`Renamed::moved`].
    moved: Vec<(PathBuf, Prefilter)>,
    /// The files that got their first statement in any of the steps.
    gained_files: HashSet<FilePath>,
    /// The files that lost their last statement in any of the steps.
    lost_files: HashSet<FilePath>,
}

/// Keep only the last [`MAX_SAME`] of `generations`.
fn trim_same(generations: &mut Vec<u64>) {
    let excess = generations.len().saturating_sub(MAX_SAME);
    generations.drain(..excess);
}

/// Pair the statements a file had, `before`, with the ones it has now, `after`, by their
/// signatures, see the module docs, and add what changed to `removed`, `added` and `renamed`.
fn diff_file(
    before: &[StatementState],
    after: &[StatementState],
    removed: &mut HashSet<StatementId>,
    added: &mut HashSet<StatementId>,
    renamed: &mut HashMap<StatementId, Renamed>,
) {
    let mut unpaired: HashMap<_, VecDeque<&StatementState>> = HashMap::new();
    for state in before {
        unpaired
            .entry(state.signature())
            .or_default()
            .push_back(state);
    }
    let mut pairs = Vec::new();
    let mut new_only = Vec::new();
    for state in after {
        match unpaired
            .get_mut(&state.signature())
            .and_then(VecDeque::pop_front)
        {
            Some(prev) => pairs.push((prev, state)),
            None => new_only.push(state),
        }
    }

    // In the order they were in, they have to be in the same order now, and tie where they
    // tied.
    pairs.sort_unstable_by_key(|(prev, state)| (prev.order(), state.order()));
    let same_order = pairs.windows(2).all(|window| {
        let ((lhs_prev, lhs), (rhs_prev, rhs)) = (window[0], window[1]);
        lhs_prev.order().cmp(&rhs_prev.order()) == lhs.order().cmp(&rhs.order())
    });
    if !same_order {
        removed.extend(before.iter().map(|state| state.id));
        added.extend(after.iter().map(|state| state.id));
        return;
    }

    removed.extend(unpaired.values().flatten().map(|state| state.id));
    added.extend(new_only.iter().map(|state| state.id));
    for (prev, state) in pairs {
        if prev.id != state.id {
            renamed.insert(
                prev.id,
                Renamed {
                    to: state.id,
                    moved: prev.moved_to(state),
                },
            );
        }
    }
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
        let mut removed = HashSet::new();
        let mut added = HashSet::new();
        let mut renamed = HashMap::new();
        let mut gained_files = HashSet::new();
        let mut lost_files = HashSet::new();
        for (path, before) in &self.snapshot {
            match snapshot.get(path) {
                Some(after) if after == before => {}
                Some(after) => diff_file(before, after, &mut removed, &mut added, &mut renamed),
                None => {
                    removed.extend(before.iter().map(|state| state.id));
                    lost_files.insert(path.clone());
                }
            }
        }
        for (path, after) in &snapshot {
            if !self.snapshot.contains_key(path) {
                added.extend(after.iter().map(|state| state.id));
                gained_files.insert(path.clone());
            }
        }
        let changes = removed.len() + added.len();
        self.snapshot = snapshot;
        self.same_as_now.push(from);
        if changes == 0 && renamed.is_empty() {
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
            renamed,
            gained_files,
            lost_files,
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

/// Whether `log_ref` has a line number, which the statements that moved can matter to.
fn has_lineno(log_ref: &LogRef) -> bool {
    log_ref
        .details
        .as_ref()
        .is_some_and(|details| details.lineno.is_some())
}

impl StatementChanges<'_> {
    /// True if no statements were added, so only the messages whose statement was removed, or
    /// moved, have to be matched again, which can be told without reading them, see
    /// [`Self::removed()`].  This is also false if a file lost all of its statements, since a
    /// message with the name of its logger can match the ones in the other files now, which is
    /// the same as adding them for that message.
    pub fn nothing_added(&self) -> bool {
        self.combined.added.is_empty() && self.combined.lost_files.is_empty()
    }

    /// True if no statements were removed, so a message only has to be matched again if an
    /// added statement might match it, or, for one with a line number, a moved one.
    pub fn nothing_removed(&self) -> bool {
        self.combined.removed.is_empty()
    }

    /// True if no statement that is still there moved to other lines, so the messages with a
    /// line number need no more checking than the others.
    pub fn nothing_moved(&self) -> bool {
        self.combined.moved.is_empty()
    }

    /// True if nothing changed, so every message's match is still right, though some of the
    /// statements may have been renamed, see [`Self::renamed()`].
    pub fn is_empty(&self) -> bool {
        self.nothing_added() && self.nothing_removed() && self.nothing_moved()
    }

    /// The ID now of the statement that had `id`, if that is another one, so a message that
    /// was matched to it and is kept, see [`Self::recheck()`], is matched to that one.
    pub fn renamed(&self, id: StatementId) -> Option<StatementId> {
        self.combined.renamed.get(&id).map(|renamed| renamed.to)
    }

    /// The renames, see [`Self::renamed()`], as the ID before and the ID now.
    pub fn renames(&self) -> impl Iterator<Item = (StatementId, StatementId)> + '_ {
        self.combined
            .renamed
            .iter()
            .map(|(id, renamed)| (*id, renamed.to))
    }

    /// True if a message whose match was `previous`, or nothing, has to be matched again
    /// because of the statements that were removed, or, if it has a line number, `lineno`, the
    /// ones that moved.  When [`Self::nothing_added()`], and the message has no line number or
    /// [`Self::nothing_moved()`], that is all that has to be checked, so the message does not
    /// have to be read.
    pub fn removed(&self, previous: Option<&PreviousMatch>, lineno: bool) -> bool {
        let combined = &self.combined;
        previous.is_some_and(|previous| {
            let moved = lineno
                && combined
                    .renamed
                    .get(&previous.id)
                    .is_some_and(|renamed| renamed.moved);
            combined.removed.contains(&previous.id)
                || moved
                || (previous.from_reading
                    && (!combined.removed.is_empty() || (lineno && !combined.moved.is_empty())))
        })
    }

    /// Check if a log message that was matched to `previous`, or to nothing, with the same
    /// `fallback`, see [`LogMatchOptions::fallback`](crate::LogMatchOptions::fallback), has to
    /// be matched again: its statement was removed, see [`Self::removed()`], or a statement
    /// that was added, or for a message with a line number, one that moved, has its key literal
    /// in the message, so it might match all or part of it.  That is checked with a prefilter
    /// of only those statements, which is much faster than matching the message.  A message with
    /// the name of a logger also has to be matched again if one of the logger's files got its
    /// first statement, or lost its last one, since that can change the files it is matched in.
    pub fn recheck(
        &self,
        log_ref: &LogRef,
        fallback: bool,
        previous: Option<&PreviousMatch>,
    ) -> Recheck {
        if self.logger_files_changed(log_ref) {
            return Recheck::Rematch;
        }
        let log_ref = &self.matcher.resolve_logger(log_ref);
        let lineno = has_lineno(log_ref);
        if self.removed(previous, lineno)
            || self.might_match(&self.combined.added, log_ref, fallback)
            || (lineno && self.might_match(&self.combined.moved, log_ref, fallback))
        {
            Recheck::Rematch
        } else {
            Recheck::Keep
        }
    }

    /// Whether a log message has the name of a logger, and one of the files for it got its first
    /// statement, or lost its last one.
    fn logger_files_changed(&self, log_ref: &LogRef) -> bool {
        let Some(name) = log_ref.logger_name().and_then(LoggerName::new) else {
            return false;
        };
        let combined = &self.combined;
        combined
            .gained_files
            .iter()
            .chain(&combined.lost_files)
            .any(|(root, path)| name.refers_to(root, path))
    }

    fn might_match(
        &self,
        prefilters: &[(PathBuf, Prefilter)],
        log_ref: &LogRef,
        fallback: bool,
    ) -> bool {
        // A statement that wrote the header too, see `header_reading()`, has its key literal in
        // the header and the body, and it is used without `fallback`.
        let header = log_ref.header_and_body();
        let text = header.map_or(log_ref.body(), |(text, _)| text);
        prefilters.iter().any(|(root, prefilter)| {
            let Some(tree) = self.matcher.roots.get(root) else {
                return false;
            };
            // The same statements that matching the message, or explaining it, would use, see
            // `LogMatcher::explain_log_body()`.
            tree.prefiltered_candidates(prefilter, log_ref, text)
                .iter()
                .any(|(_, src_ref)| {
                    fallback
                        || src_ref.category != MessageCategory::Other
                        || (header.is_some() && crate::is_header_candidate(src_ref.stmt))
                })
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

/// The steps, oldest first, combined: see [`Combined`].  The prefilters are left to the caller.
fn combine<'a>(
    steps: impl Iterator<Item = &'a Step>,
) -> (
    HashSet<StatementId>,
    HashMap<StatementId, Renamed>,
    HashSet<StatementId>,
) {
    let mut removed = HashSet::new();
    let mut renamed: HashMap<StatementId, Renamed> = HashMap::new();
    let mut added: HashSet<StatementId> = HashSet::new();
    for step in steps {
        // Where the IDs from before went in this step.
        renamed.retain(|id, renamed| {
            if step.removed.contains(&renamed.to) {
                removed.insert(*id);
                return false;
            }
            if let Some(next) = step.renamed.get(&renamed.to) {
                renamed.to = next.to;
                renamed.moved |= next.moved;
            }
            true
        });
        for (id, next) in &step.renamed {
            renamed.entry(*id).or_insert(*next);
        }
        removed.extend(step.removed.iter().copied());
        added = added
            .into_iter()
            .filter(|id| !step.removed.contains(id))
            .map(|id| step.renamed.get(&id).map_or(id, |next| next.to))
            .collect();
        added.extend(step.added.iter().copied());
    }
    (removed, renamed, added)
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
        let (removed, renamed, added) = combine(history.steps.range(start..));
        let files_of = |files: fn(&Step) -> &HashSet<FilePath>| {
            let steps = history.steps.range(start..);
            steps.flat_map(files).cloned().collect::<HashSet<_>>()
        };
        let moved: HashSet<StatementId> = renamed
            .values()
            .filter(|renamed| renamed.moved)
            .map(|renamed| renamed.to)
            .collect();
        let combined = Arc::new(Combined {
            added: self.prefilters(&added),
            moved: self.prefilters(&moved),
            removed,
            renamed,
            gained_files: files_of(|step| &step.gained_files),
            lost_files: files_of(|step| &step.lost_files),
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

    /// For each root with any of the statements in `ids` that are still there and can win a
    /// match, a prefilter of them.  One that is gone was removed again since, so it does not
    /// matter.
    fn prefilters(&self, ids: &HashSet<StatementId>) -> Vec<(PathBuf, Prefilter)> {
        let mut by_file: HashMap<FileKey, Vec<StatementId>> = HashMap::new();
        for id in ids {
            by_file.entry((id.epoch, id.file)).or_default().push(*id);
        }
        self.roots
            .iter()
            .filter_map(|(root, tree)| {
                let mut keep = HashSet::new();
                let files: Vec<&StatementsInFile> = by_file
                    .iter()
                    .filter_map(|((epoch, file), ids)| {
                        let sif = tree
                            .files_with_statements
                            .get(file)
                            .filter(|sif| sif.epoch == *epoch)?;
                        let before = keep.len();
                        for id in ids {
                            let Some(index) = sif.index_for(id.kind, id.slot) else {
                                continue;
                            };
                            if sif
                                .statement(index)
                                .is_some_and(|src_ref| can_win(src_ref.stmt))
                            {
                                keep.insert((sif.id, index));
                            }
                        }
                        (keep.len() > before).then_some(sif)
                    })
                    .collect();
                if files.is_empty() {
                    return None;
                }
                let prefilter =
                    Prefilter::new_with(files.into_iter(), |sid, _| keep.contains(&sid));
                Some((root.clone(), prefilter))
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
        let previous = &self.history.snapshot;
        let snapshot = self
            .roots
            .iter()
            .flat_map(|(root, tree)| {
                tree.files_with_statements
                    .values()
                    .map(move |sif| (root, sif))
            })
            .filter_map(|(root, sif)| {
                let key = (root.clone(), sif.path.clone());
                // The file's statements as of the last snapshot, in the same order if it did
                // not change, so their signatures do not have to be computed again.
                let before = previous.get(&key).map_or(&[][..], Vec::as_slice);
                let mut ids = HashSet::new();
                let stmts: FileStatements = sif
                    .matchable_statements()
                    .enumerate()
                    .filter(|(_, src_ref)| can_win(src_ref.stmt))
                    .filter_map(|(index, src_ref)| {
                        let (kind, slot) = sif.key_at(index)?;
                        let id = StatementId {
                            epoch: sif.epoch,
                            file: sif.id,
                            kind,
                            slot,
                        };
                        // Two resolved or derived statements with the same key are one, see
                        // `index_for()`.
                        if !ids.insert(id) {
                            return None;
                        }
                        let content = before
                            .get(ids.len() - 1)
                            .filter(|state| state.id == id)
                            .map_or_else(
                                || match_signature(kind, src_ref.stmt),
                                |state| state.content,
                            );
                        Some(StatementState {
                            id,
                            content,
                            level: src_ref.level,
                            category: src_ref.category,
                            position: (src_ref.line_no, src_ref.end_line_no, src_ref.column),
                        })
                    })
                    .collect();
                (!stmts.is_empty()).then_some((key, stmts))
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
                    let renamed = before.map(|mut found| {
                        if let Some(id) = changes.renamed(found.id) {
                            found.id = id;
                        }
                        found
                    });
                    assert_eq!(&renamed, after, "{msg:?} was kept");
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

        // A new statement in a changed file: the file's other statements get new IDs, but
        // they are the same statements, so their messages are kept.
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
        assert!(changes.nothing_removed());
        assert!(changes.nothing_moved());
        assert_eq!(changes.renames().count(), 1);
        assert_eq!(
            recheck_all(&matcher, first, &at_first),
            [Keep, Keep, Keep, Keep, Keep, Rematch, Keep]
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
            [Keep, Keep, Keep, Keep, Keep, Rematch, Rematch]
        );
        let at_third = match_all(&matcher);

        // Removing a file only rematches its messages, and the ones read in pieces.  The others
        // have to be read, since they could have the name of the file's logger.
        fs::remove_file(root.join("a.rs")).unwrap();
        scan(&mut matcher);
        let changes = matcher.changes_since(third).unwrap();
        assert!(!changes.nothing_added());
        let removed: Vec<bool> = at_third
            .iter()
            .map(|found| {
                changes.removed(
                    found.map(|found| PreviousMatch::from(&found)).as_ref(),
                    false,
                )
            })
            .collect();
        assert_eq!(removed, [true, true, true, false, true, false, false]);
        assert_eq!(
            recheck_all(&matcher, third, &at_third),
            [Rematch, Rematch, Rematch, Keep, Rematch, Keep, Keep]
        );
    }

    /// A statement that wrote the header of a message, see `header_reading()`, is not a logging
    /// call, so the messages it could match are rematched when it is added, and kept when the
    /// header is not its.
    #[test]
    fn test_recheck_header() {
        let temp_dir = tempfile::tempdir().unwrap();
        let root = temp_dir.path();
        write(root, "a.rs", "    info!(\"{} ready{}\", a, b);\n");
        let mut matcher = LogMatcher::new();
        matcher.add_root(root).unwrap();
        let first = scan(&mut matcher);
        let lines = [
            "2026-12-18T23:35:56Z:INFO:pool ready in 3ms: ok",
            "2026-12-18T23:35:56Z:INFO:other ready: thing",
        ];
        let log_ref = |line: &'static str| {
            let body_start = line.find(":INFO:").unwrap() + ":INFO:".len();
            LogRefBuilder::new()
                .with_level(Some("INFO"))
                .with_header(Some(&line[..body_start]))
                .with_body(Some(&line[body_start..]))
                .build(line)
        };
        let before: Vec<Option<StatementMatch>> = lines
            .iter()
            .map(|line| matcher.match_statement(&log_ref(line), false))
            .collect();
        assert!(before
            .iter()
            .all(|found| found.is_some_and(|found| !found.header)));

        write(
            root,
            "b.rs",
            "    println!(\"{}:INFO:pool ready in {}ms: {}\", now, ms, status);\n",
        );
        scan(&mut matcher);
        let changes = matcher.changes_since(first).unwrap();
        let rechecks: Vec<Recheck> = lines
            .iter()
            .zip(&before)
            .map(|(line, found)| {
                let previous = found.as_ref().map(PreviousMatch::from);
                changes.recheck(&log_ref(line), false, previous.as_ref())
            })
            .collect();
        assert_eq!(rechecks, [Recheck::Rematch, Recheck::Keep]);
        let after = matcher.match_statement(&log_ref(lines[0]), false).unwrap();
        assert!(after.header);
    }

    /// The messages, with a line number, matched to the statements now.
    fn match_with_lineno(matcher: &LogMatcher, lineno: usize) -> Vec<Option<StatementMatch>> {
        MESSAGES
            .iter()
            .map(|msg| {
                let log_ref = LogRefBuilder::new()
                    .with_lineno(Some(lineno))
                    .with_body(Some(msg))
                    .build(msg);
                matcher.match_statement(&log_ref, false)
            })
            .collect()
    }

    const A_RS: &str = "fn f() {\n    \
                        info!(\"starting worker {}\", n);\n    \
                        info!(\"stopped worker {} after {} tasks\", n, t);\n}\n";

    /// An edit that leaves the statements where they were, like a newline at the end of the
    /// file, only renames them.
    #[test]
    fn test_edit_without_statement_changes() {
        let temp_dir = tempfile::tempdir().unwrap();
        let root = temp_dir.path();
        fs::write(root.join("a.rs"), A_RS).unwrap();
        let mut matcher = LogMatcher::new();
        matcher.add_root(root).unwrap();
        let first = scan(&mut matcher);
        let at_first = match_all(&matcher);
        let with_lineno = match_with_lineno(&matcher, 2);

        fs::write(root.join("a.rs"), format!("{A_RS}\n")).unwrap();
        let second = scan(&mut matcher);
        assert_ne!(second, first);
        let changes = matcher.changes_since(first).unwrap();
        assert!(changes.is_empty());
        assert_eq!(changes.renames().count(), 2);
        assert_eq!(recheck_all(&matcher, first, &at_first), [Recheck::Keep; 7]);
        // Messages with a line number are kept too, since nothing moved.
        for (msg, before) in MESSAGES.iter().zip(&with_lineno) {
            let log_ref = LogRefBuilder::new()
                .with_lineno(Some(2))
                .with_body(Some(msg))
                .build(msg);
            let previous = before.as_ref().map(PreviousMatch::from);
            assert_eq!(
                changes.recheck(&log_ref, false, previous.as_ref()),
                Recheck::Keep,
                "{msg:?}"
            );
        }
    }

    /// A message with the name of a logger can match in any file until the logger's own file has
    /// a statement.
    #[test]
    fn test_logger_file_added() {
        let temp_dir = tempfile::tempdir().unwrap();
        let root = temp_dir.path();
        fs::write(root.join("a.rs"), A_RS).unwrap();
        let mut matcher = LogMatcher::new();
        matcher.add_root(root).unwrap();
        let first = scan(&mut matcher);
        let msg = "starting worker 3";
        let log_ref = |name| {
            LogRefBuilder::new()
                .with_file(Some(name))
                .with_body(Some(msg))
                .build(msg)
        };
        let previous = matcher.match_statement(&log_ref("app.db"), false).unwrap();
        let previous = PreviousMatch::from(&previous);

        fs::create_dir(root.join("app")).unwrap();
        fs::write(
            root.join("app/db.rs"),
            "fn g() {\n    info!(\"closed it\");\n}\n",
        )
        .unwrap();
        scan(&mut matcher);
        let changes = matcher.changes_since(first).unwrap();
        let recheck = |name| changes.recheck(&log_ref(name), false, Some(&previous));
        assert_eq!(recheck("app.db"), Recheck::Rematch);
        assert_eq!(recheck("app.web"), Recheck::Keep);
        assert_eq!(recheck("a"), Recheck::Keep);
        assert_eq!(matcher.match_statement(&log_ref("app.db"), false), None);
    }

    /// The logger's file is added in the same scan that gives the statement that a message
    /// matched a new ID, and the caller does not have to give the match.
    #[test]
    fn test_logger_file_added_with_edit() {
        let temp_dir = tempfile::tempdir().unwrap();
        let root = temp_dir.path();
        fs::write(root.join("a.rs"), A_RS).unwrap();
        let mut matcher = LogMatcher::new();
        matcher.add_root(root).unwrap();
        let first = scan(&mut matcher);
        let msg = "starting worker 3";
        let log_ref = LogRefBuilder::new()
            .with_file(Some("app.db"))
            .with_body(Some(msg))
            .build(msg);
        let previous = matcher.match_statement(&log_ref, false).unwrap();
        let previous = PreviousMatch::from(&previous);

        fs::write(root.join("a.rs"), format!("// a comment\n{A_RS}")).unwrap();
        fs::create_dir(root.join("app")).unwrap();
        write(root, "app/db.rs", "    info!(\"closed it\");\n");
        scan(&mut matcher);
        assert_eq!(matcher.match_statement(&log_ref, false), None);
        let changes = matcher.changes_since(first).unwrap();
        assert!(changes.renamed(previous.id).is_some());
        for previous in [Some(&previous), None] {
            assert_eq!(changes.recheck(&log_ref, false, previous), Recheck::Rematch);
        }
    }

    /// A message with the name of a logger can match in any file again when the logger's own
    /// file is gone, or has no statements that can match.
    #[test]
    fn test_logger_file_lost() {
        let temp_dir = tempfile::tempdir().unwrap();
        let root = temp_dir.path();
        fs::write(root.join("a.rs"), A_RS).unwrap();
        fs::create_dir(root.join("app")).unwrap();
        let mut matcher = LogMatcher::new();
        matcher.add_root(root).unwrap();
        let msg = "starting worker 3";
        let log_ref = |name| {
            LogRefBuilder::new()
                .with_file(Some(name))
                .with_body(Some(msg))
                .build(msg)
        };
        for deleted in [true, false] {
            write(root, "app/db.rs", "    info!(\"closed it\");\n");
            let before = scan(&mut matcher);
            assert_eq!(matcher.match_statement(&log_ref("app.db"), false), None);
            if deleted {
                fs::remove_file(root.join("app/db.rs")).unwrap();
            } else {
                write(root, "app/db.rs", "    println!(\"ok\");\n");
            }
            scan(&mut matcher);
            assert!(matcher.match_statement(&log_ref("app.db"), false).is_some());
            let changes = matcher.changes_since(before).unwrap();
            // The message has to be read to tell.
            assert!(!changes.nothing_added());
            let recheck = |name| changes.recheck(&log_ref(name), false, None);
            assert_eq!(recheck("app.db"), Recheck::Rematch);
            assert_eq!(recheck("app.web"), Recheck::Keep);
        }
    }

    /// Statements on other lines now only matter to the messages with a line number.
    #[test]
    fn test_moved_statements() {
        let temp_dir = tempfile::tempdir().unwrap();
        let root = temp_dir.path();
        fs::write(root.join("a.rs"), A_RS).unwrap();
        let mut matcher = LogMatcher::new();
        matcher.add_root(root).unwrap();
        let first = scan(&mut matcher);
        let at_first = match_all(&matcher);
        let with_lineno = match_with_lineno(&matcher, 2);

        fs::write(root.join("a.rs"), format!("// a comment\n{A_RS}")).unwrap();
        scan(&mut matcher);
        let changes = matcher.changes_since(first).unwrap();
        assert!(changes.nothing_added());
        assert!(changes.nothing_removed());
        assert!(!changes.nothing_moved());
        assert!(!changes.is_empty());
        assert_eq!(recheck_all(&matcher, first, &at_first), [Recheck::Keep; 7]);
        let previous = with_lineno[0].as_ref().map(PreviousMatch::from);
        assert!(previous.is_some());
        assert!(!changes.removed(previous.as_ref(), false));
        assert!(changes.removed(previous.as_ref(), true));
        let log_ref = LogRefBuilder::new()
            .with_lineno(Some(2))
            .with_body(Some(MESSAGES[0]))
            .build(MESSAGES[0]);
        assert_eq!(
            changes.recheck(&log_ref, false, previous.as_ref()),
            Recheck::Rematch
        );
        // A message with a moved statement's key literal might be matched by it now.
        let log_ref = LogRefBuilder::new()
            .with_lineno(Some(2))
            .with_body(Some(MESSAGES[0]))
            .build(MESSAGES[0]);
        assert_eq!(changes.recheck(&log_ref, false, None), Recheck::Rematch);
        let log_ref = LogRefBuilder::new()
            .with_lineno(Some(2))
            .with_body(Some(MESSAGES[5]))
            .build(MESSAGES[5]);
        assert_eq!(changes.recheck(&log_ref, false, None), Recheck::Keep);
    }

    /// Statements that are in another order now are removed and added, since the order breaks
    /// ties between them.
    #[test]
    fn test_reordered_statements() {
        let temp_dir = tempfile::tempdir().unwrap();
        let root = temp_dir.path();
        fs::write(root.join("a.rs"), A_RS).unwrap();
        let mut matcher = LogMatcher::new();
        matcher.add_root(root).unwrap();
        let first = scan(&mut matcher);
        let at_first = match_all(&matcher);

        write(
            root,
            "a.rs",
            "    info!(\"stopped worker {} after {} tasks\", n, t);\n    \
             info!(\"starting worker {}\", n);\n",
        );
        scan(&mut matcher);
        let changes = matcher.changes_since(first).unwrap();
        assert!(!changes.nothing_added());
        assert!(!changes.nothing_removed());
        assert_eq!(changes.renames().count(), 0);
        let removed: Vec<bool> = at_first
            .iter()
            .map(|found| {
                changes.removed(
                    found.map(|found| PreviousMatch::from(&found)).as_ref(),
                    false,
                )
            })
            .collect();
        assert_eq!(removed, [true, true, false, false, false, false, false]);
    }

    /// The renames of several scans are followed to the IDs now, from any of the IDs on the
    /// way.
    #[test]
    fn test_renames_over_several_scans() {
        let temp_dir = tempfile::tempdir().unwrap();
        let root = temp_dir.path();
        fs::write(root.join("a.rs"), A_RS).unwrap();
        let mut matcher = LogMatcher::new();
        matcher.add_root(root).unwrap();
        let first = scan(&mut matcher);
        let id_first = match_all(&matcher)[0].unwrap().id;

        fs::write(root.join("a.rs"), format!("{A_RS}\n")).unwrap();
        let second = scan(&mut matcher);
        let id_second = match_all(&matcher)[0].unwrap().id;
        assert_ne!(id_first, id_second);

        fs::write(root.join("a.rs"), format!("// a comment\n{A_RS}\n")).unwrap();
        scan(&mut matcher);
        let id_now = match_all(&matcher)[0].unwrap().id;
        assert_ne!(id_second, id_now);

        let changes = matcher.changes_since(first).unwrap();
        assert_eq!(changes.renamed(id_first), Some(id_now));
        assert_eq!(changes.renamed(id_second), Some(id_now));
        assert!(changes.nothing_removed());
        let previous = PreviousMatch {
            id: id_first,
            from_reading: false,
        };
        assert!(changes.removed(Some(&previous), true));
        // Since the second scan, the statements only moved.
        let changes = matcher.changes_since(second).unwrap();
        assert_eq!(changes.renamed(id_second), Some(id_now));
        assert!(changes.nothing_added());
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
