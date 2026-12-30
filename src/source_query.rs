use std::borrow::Cow;
use std::collections::HashSet;
use std::ops::Range;
use std::path::Path;
use tree_sitter::{
    InputEdit, Node, Parser, Point, Query, QueryCursor, Range as TSRange, StreamingIterator, Tree,
};

use crate::source_ref::{
    normalize_expr, split_words, ArgCounter, FormatArgument, LogLevel, MessageCategory,
    Substitution,
};
use crate::value_kind::{self, ValueKind};
use crate::wrappers::{self, MacroWrapper};
use crate::{CodeSource, SourceLanguage};
use regex::Regex;
use serde::{Deserialize, Serialize};
use std::sync::LazyLock;

pub struct SourceQuery<'a> {
    pub source: &'a str,
    filename: &'a str,
    tree: Tree,
    source_language: SourceLanguage,
    /// The Java methods in the file that wrap a printf-style call.
    printf_wrappers: Vec<PrintfWrapper>,
}

/// A Java method that passes its last two parameters to a printf-style call, like
/// `void logInfo(String format, Object... args) { System.out.println(String.format(format, args)); }`,
/// so the calls to it are printf-style calls too.
struct PrintfWrapper {
    name: String,
    /// The simple name of the class that declares the method.
    class: String,
    /// The position of the parameter that is the format.
    format_position: usize,
}

/// An argument for a placeholder and the kind of value its expression produces.
pub(crate) type Arg = (FormatArgument, ValueKind);

/// A piece of a Java message that is a concatenation, like the `LOAD_BALANCING_PREFIX`, `": "`,
/// and `node.toString()` in `LOAD_BALANCING_PREFIX + ": " + node.toString()`.  These are kept
/// for a statement with a piece that could be a constant, so the statement can be rebuilt with
/// the constant's value once the constants in the whole tree are known, see
/// `SourceTree::resolve_message_refs()`.  Until then, every expression is a placeholder.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub(crate) enum ConcatPart {
    /// The contents of a string-literal, still in source form, like a constant's value.
    Literal(String),
    Expr {
        /// The expression as written in the source.
        text: String,
        kind: ValueKind,
        /// The fully-qualified names of the constant the expression could refer to, in the
        /// order Java checks them, if it is a name or a field access.  Filled in by
        /// `extract_logging_guarded()`, which knows the file's imports and classes.
        candidates: Vec<String>,
        /// Where the expression starts in the file, if it could be a constant, for finding the
        /// candidates.
        #[serde(skip)]
        constant_at: Option<usize>,
    },
}

/// Check if a Java name, like `PREFIX` or `Messages.PREFIX`, is named like a constant, which
/// is all capitals, digits, and underscores.
fn is_constant_name(name: &str) -> bool {
    let last = name.rsplit('.').next().unwrap_or(name).trim();
    last.starts_with(|c: char| c.is_ascii_uppercase())
        && last
            .chars()
            .all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_')
}

/// The format string and arguments for a concatenation: each literal is added as is, with its
/// own placeholders, and each expression is a placeholder for its value.
pub(crate) fn concat_parts_pattern(
    language: SourceLanguage,
    parts: &[ConcatPart],
) -> (String, Vec<Arg>) {
    let pattern: String = parts
        .iter()
        .map(|part| match part {
            ConcatPart::Literal(text) => text.as_str(),
            ConcatPart::Expr { .. } => "{}",
        })
        .collect();
    // The placeholders in a literal can depend on the other parts.
    let regex = language.placeholder_regex_for(&pattern);
    let mut args = Vec::new();
    for part in parts {
        match part {
            ConcatPart::Literal(text) => {
                for cap in regex.captures_iter(text) {
                    args.push((language.captures_to_format_arg(&cap), ValueKind::Any));
                }
            }
            ConcatPart::Expr { text, kind, .. } => {
                args.push((FormatArgument::Named(text.clone()), *kind));
            }
        }
    }
    (pattern, args)
}

pub(crate) struct QueryResult {
    pub kind: String,
    pub range: TSRange,
    pub name: String,
    pub qualified_name: String,
    pub block_id: u32,
    pub pattern: Option<String>,
    pub args: Vec<Arg>,
    pub raw: bool,
    /// For an argument of the log call, the kind of value it produces.
    pub value_kind: ValueKind,
    /// For an argument of the log call, the regexes for the only values it can produce.  See
    /// `value_kind::value_choices()`.
    pub value_choices: Vec<String>,
    /// The text of the last capture before the format string, which is the name of the logging
    /// function/macro/method being called (e.g. `log::warn`, `logger.info`).
    pub call_name: Option<String>,
    /// The text of the arguments before the format string, which might include the log level,
    /// as in `syslog(LOG_ERR, "...")`.
    pub leading_args: Vec<String>,
    /// For a C or C++ message, the position of the argument that holds it in the call, like 1
    /// for the `"Product"` in `show_string(udev, "Product", udev->product)`.
    pub arg_position: Option<usize>,
    /// For a Java message that is a concatenation with a piece that could be a constant, the
    /// pieces, see [`ConcatPart`].  Empty otherwise.
    pub concat_parts: Vec<ConcatPart>,
    /// The statements after this one that add to the same text, with the name of the method
    /// they call, see [`SourceQuery::append_chains`].
    pub continuations: Vec<(TSRange, String)>,
    /// The category of the statement, if it is known from where the message is used, instead
    /// of from `call_name`, see `MessageCategory::classify()`.
    pub category: Option<MessageCategory>,
}

/// How a Python message variable is used, see [`SourceQuery::python_message_var_use`].
struct VarUse<'a> {
    /// The argument of the call that the variable is passed to, if it is.
    arg: Option<Node<'a>>,
    /// The name of the call, or `return` for a returned message.
    call_name: Option<String>,
    /// The category, if it comes from the use instead of the call.
    category: Option<MessageCategory>,
    /// The expression that formats the message, if it is a template, like `msg % (a, b)` or
    /// `msg.format(a)`.
    formatter: Option<Node<'a>>,
}

/// A field of a `tracing` event, see [`SourceQuery::tracing_field`].
struct TracingField {
    /// The name that is printed, like `path` for `?path`.
    name: String,
    /// The expression for the value, without the `?` or `%`.
    value: TSRange,
    /// The whole field, like `token = t`.
    range: TSRange,
    /// Whether the value is printed with `Debug` or `Display`, instead of as a value.
    formatted: bool,
}

impl QueryResult {
    /// The level of the log call.  A level constant passed as an argument, like
    /// `syslog(LOG_ERR, ...)`, takes precedence over the name of the call.
    pub fn level(&self) -> LogLevel {
        self.arg_level()
            .or_else(|| self.call_name.as_deref().and_then(LogLevel::from_name))
            .unwrap_or(LogLevel::Unknown)
    }

    /// The level from a level constant passed as an argument, if there is one.
    pub fn arg_level(&self) -> Option<LogLevel> {
        self.leading_args
            .iter()
            .find_map(|arg| LogLevel::from_level_arg(arg))
    }
}

/// Move `point`, which is the row and byte column of `offset` in `text`, forward to `target`
/// and return it.
fn advance_point(text: &str, point: &mut Point, offset: &mut usize, target: usize) -> Point {
    let between = &text.as_bytes()[*offset..target];
    match between.iter().rposition(|&b| b == b'\n') {
        Some(last_newline) => {
            point.row += between.iter().filter(|&&b| b == b'\n').count();
            point.column = between.len() - last_newline - 1;
        }
        None => point.column += between.len(),
    }
    *offset = target;
    *point
}

impl<'a> SourceQuery<'a> {
    pub fn new(code: &'a CodeSource) -> SourceQuery<'a> {
        // println!("{}", code.filename);
        let mut parser = Parser::new();
        let language = code.info.language.into();
        parser
            .set_language(&language)
            .unwrap_or_else(|_| panic!("Error loading {:?} grammar", language));
        let source = code.buffer.as_str();
        let mut tree = parser.parse(source, None).expect("source is parsable");
        // The text that `tree` was parsed from, which has the same byte offsets as `source`.
        let mut parsed: Cow<str> = Cow::Borrowed(source);
        if code.info.language.is_c_family() && tree.root_node().has_error() {
            if let Some(rewritten) = Self::rewrite_literal_macro_calls(source) {
                let rewritten_tree = parser.parse(&rewritten, None).expect("source is parsable");
                // A call next to a string-literal is never valid, so the rewrite is kept
                // unless it made things worse.  Some errors remain, like the ones for
                // `"x " ANSI_BOLD "%d"`, but those are handled by `concatenated_pattern()`.
                if Self::error_count(&rewritten_tree) <= Self::error_count(&tree) {
                    tree = rewritten_tree;
                    parsed = Cow::Owned(rewritten);
                }
            }
        }
        if code.info.language.is_c_family() && tree.root_node().has_error() {
            // Masking the conditionals can also break code that parses fine as-is, like
            // alternate function signatures in each branch, so it is only a fallback.
            if let Some((masked_source, masked_ranges)) =
                Self::mask_preproc_conditionals(&parsed, &tree)
            {
                // The masking keeps the byte offsets and lines the same, so the tree can be
                // reparsed incrementally, which only redoes the parts near the directives.
                let mut old_tree = tree.clone();
                let mut point = Point::new(0, 0);
                let mut point_offset = 0;
                for range in masked_ranges {
                    let start = advance_point(&parsed, &mut point, &mut point_offset, range.start);
                    let end = advance_point(&parsed, &mut point, &mut point_offset, range.end);
                    old_tree.edit(&InputEdit {
                        start_byte: range.start,
                        old_end_byte: range.end,
                        new_end_byte: range.end,
                        start_position: start,
                        old_end_position: end,
                        new_end_position: end,
                    });
                }
                let masked = parser
                    .parse(masked_source, Some(&old_tree))
                    .expect("source is parsable");
                if Self::error_count(&masked) < Self::error_count(&tree) {
                    tree = masked;
                }
            }
        }
        if code.info.language == SourceLanguage::Kotlin && tree.root_node().has_error() {
            let ranges = Self::ranges_joining_catches(source);
            if !ranges.is_empty() && parser.set_included_ranges(&ranges).is_ok() {
                let joined = parser.parse(source, None).expect("source is parsable");
                if Self::error_count(&joined) < Self::error_count(&tree) {
                    tree = joined;
                }
            }
        }
        let mut retval = SourceQuery {
            source,
            filename: code.filename.as_str(),
            tree,
            source_language: code.info.language,
            printf_wrappers: vec![],
        };
        if code.info.language == SourceLanguage::Java {
            retval.printf_wrappers = retval.find_printf_wrappers();
        }
        retval
    }

    /// The ranges of a Kotlin file without the line breaks, and any comments, between a `}` and
    /// a `catch`.  The grammar takes a line break after a `catch` block as the end of the
    /// statement, so it cannot handle a `try` with more than one `catch` when they are on their
    /// own lines, and the error can take the rest of the class with it.  Leaving the text out,
    /// instead of changing it, keeps the byte offsets and the lines of the nodes the same.
    /// Returns an empty list if there is nothing to leave out.
    fn ranges_joining_catches(source: &str) -> Vec<TSRange> {
        static CATCH_REGEX: LazyLock<Regex> = LazyLock::new(|| {
            Regex::new(r"\}((?:\s|//[^\n]*\n|/\*(?s:.*?)\*/)*)catch\s*\(").unwrap()
        });
        let mut retval = vec![];
        let mut point = Point::new(0, 0);
        let mut offset = 0;
        let mut start = (0, point);
        for caps in CATCH_REGEX.captures_iter(source) {
            let gap = caps.get(1).unwrap();
            if !gap.as_str().contains('\n') {
                continue;
            }
            let end_point = advance_point(source, &mut point, &mut offset, gap.start());
            retval.push(TSRange {
                start_byte: start.0,
                end_byte: gap.start(),
                start_point: start.1,
                end_point,
            });
            let next = advance_point(source, &mut point, &mut offset, gap.end());
            start = (gap.end(), next);
        }
        if !retval.is_empty() {
            let end_point = advance_point(source, &mut point, &mut offset, source.len());
            retval.push(TSRange {
                start_byte: start.0,
                end_byte: source.len(),
                start_point: start.1,
                end_point,
            });
        }
        retval
    }

    /// Blank out the `#if`/`#else`/`#endif` family of directives so the parser sees the code in
    /// every branch.  The grammar cannot handle a conditional that splits a statement, like an
    /// `else if` chain with one link under `#ifdef`, and its error recovery ends the function
    /// early, which leaves the rest of its log statements at file scope.  The directives are
    /// replaced with spaces so that byte offsets and line numbers still match the original
    /// source.  Directive-like text in comments and string literals, according to the original
    /// `tree`, is left alone.  Returns None if there was nothing to mask.
    fn mask_preproc_conditionals(source: &str, tree: &Tree) -> Option<(String, Vec<Range<usize>>)> {
        static CONDITIONAL_REGEX: LazyLock<Regex> = LazyLock::new(|| {
            Regex::new(
                r"(?m)^[ \t]*#[ \t]*(?:if|ifdef|ifndef|elif|elifdef|elifndef|else|endif)\b(?:[^\n]*\\\r?\n)*[^\n]*",
            )
            .unwrap()
        });
        let mut masked = vec![];
        let retval = CONDITIONAL_REGEX.replace_all(source, |caps: &regex::Captures| {
            let whole = caps.get(0).unwrap();
            let hash_pos = whole.start() + whole.as_str().find('#').unwrap();
            let in_literal = tree
                .root_node()
                .descendant_for_byte_range(hash_pos, hash_pos + 1)
                .is_some_and(|node| {
                    matches!(
                        node.kind(),
                        "comment"
                            | "string_literal"
                            | "string_content"
                            | "raw_string_literal"
                            | "raw_string_content"
                    )
                });
            if in_literal {
                return whole.as_str().to_string();
            }
            masked.push(whole.range());
            // Map by byte so that multibyte characters in a trailing comment keep the
            // same length.
            caps[0]
                .bytes()
                .map(|b| {
                    if b == b'\n' || b == b'\r' {
                        b as char
                    } else {
                        ' '
                    }
                })
                .collect::<String>()
        });
        (!masked.is_empty()).then(|| (retval.into_owned(), masked))
    }

    /// Replace the inner parentheses of a macro call whose only argument is a parenthesized
    /// list with a string-literal in it, like ACPICA's `ACPI_WARNING((AE_INFO, "...", x))`,
    /// with spaces.  The macro passes the list to a function, like
    /// `#define ACPI_WARNING(plist) acpi_warning plist`, so the list is the function's
    /// arguments.  The grammar parses the list as a comma expression, whose parts are not the
    /// arguments of the call, but it parses `ACPI_WARNING( AE_INFO, "...", x )` like any other
    /// call, and the byte offsets stay the same.  The `((` of a condition, like
    /// `if ((x = f()))`, or of an attribute, like `__attribute__((format(printf, 1, 2)))`, is
    /// left alone, since it is not a call or has no string-literal in the list.  Returns None if
    /// there was nothing to rewrite.
    pub(crate) fn rewrite_double_paren_calls(source: &str) -> Option<String> {
        static CALL_REGEX: LazyLock<Regex> =
            LazyLock::new(|| Regex::new(r"\b([A-Za-z_][A-Za-z0-9_]*)\s*\(\s*(\()").unwrap());
        const NOT_CALLS: &[&str] = &[
            "if",
            "while",
            "for",
            "switch",
            "return",
            "sizeof",
            "typeof",
            "__typeof__",
            "_Alignof",
            "alignof",
            "decltype",
            "defined",
            "__attribute__",
            "__declspec",
            "asm",
            "__asm__",
        ];
        let bytes = source.as_bytes();
        let mut code: Option<Vec<bool>> = None;
        let mut retval: Option<Vec<u8>> = None;
        for call in CALL_REGEX.captures_iter(source) {
            let name = call.get(1).unwrap();
            let open = call.get(2).unwrap().start();
            if NOT_CALLS.contains(&name.as_str()) {
                continue;
            }
            let code = code.get_or_insert_with(|| Self::code_bytes(source));
            if !code[name.start()] || !code[open] {
                continue;
            }
            // Find the `)` that closes the list, and check that the list has a comma and a
            // string-literal that are not nested in it.
            let mut depth = 0;
            let mut close = None;
            let mut has_comma = false;
            let mut has_literal = false;
            for (index, &byte) in bytes.iter().enumerate().skip(open) {
                if !code[index] {
                    // The start of a string-literal, not a `"` in a comment or a character.
                    has_literal |= depth == 1 && byte == b'"' && code[index - 1];
                    continue;
                }
                match byte {
                    b'(' | b'[' | b'{' => depth += 1,
                    b')' | b']' | b'}' => {
                        depth -= 1;
                        if depth == 0 {
                            close = Some(index);
                            break;
                        }
                    }
                    b',' if depth == 1 => has_comma = true,
                    // The end of a statement, so the parentheses are not balanced.
                    b';' => break,
                    _ => {}
                }
            }
            let Some(close) = close.filter(|_| has_comma && has_literal) else {
                continue;
            };
            // The list has to be the only argument of the call.
            if !source[close + 1..].trim_start().starts_with(')') {
                continue;
            }
            let retval = retval.get_or_insert_with(|| bytes.to_vec());
            retval[open] = b' ';
            retval[close] = b' ';
        }
        // Only ASCII parentheses were replaced, so the result is still UTF-8.
        retval.map(|retval| String::from_utf8(retval).unwrap())
    }

    /// Replace the parentheses of macro calls that wrap a string-literal and are concatenated
    /// with other string-literals, like `ANSI_BOLD("%d") " rows"`, with spaces.  The grammar
    /// cannot parse these since it does not know the macro expands to a string, but it can
    /// parse `ANSI_BOLD "%d"  " rows"`, which keeps the same byte offsets.  Calls in comments
    /// and literals are left alone.  The tree is not used to find those since its error
    /// recovery for these calls can turn code into a string-literal.  Returns None if there was
    /// nothing to rewrite.
    fn rewrite_literal_macro_calls(source: &str) -> Option<String> {
        static CALL_REGEX: LazyLock<Regex> = LazyLock::new(|| {
            Regex::new(
                r#"\b[A-Za-z_][A-Za-z0-9_]*(\s*\()\s*(?:(?:u8|u|U|L)?"(?:[^"\\\n]|\\.)*"\s*)+(\))"#,
            )
            .unwrap()
        });
        let calls: Vec<_> = CALL_REGEX.captures_iter(source).collect();
        if calls.is_empty() {
            return None;
        }
        let code = Self::code_bytes(source);
        let bounds: Vec<_> = calls
            .iter()
            .map(|call| {
                let whole = call.get(0).unwrap();
                let before = source[..whole.start()].trim_end();
                let after = source[whole.end()..].trim_start();
                (
                    before.len(),
                    whole.start(),
                    whole.end(),
                    source.len() - after.len(),
                )
            })
            .collect();
        // Only rewrite calls that are next to a string-literal, or next to another call that
        // is rewritten, like `"x " A("y") B("z")`, since a call like `_("...")` is valid as-is.
        let mut rewrite: Vec<bool> = bounds
            .iter()
            .map(|&(before_end, start, _, after_start)| {
                let before = &source[..before_end];
                // The `"` of a directive, like `#include "x.h"`, is not part of an expression.
                let after_directive = before
                    .rsplit('\n')
                    .next()
                    .is_some_and(|line| line.trim_start().starts_with('#'));
                code[start]
                    && ((before.ends_with('"') && !after_directive)
                        || source[after_start..].starts_with('"'))
            })
            .collect();
        let adjacent =
            |left: usize, right: usize| code[bounds[right].1] && bounds[left].3 == bounds[right].1;
        for index in 1..calls.len() {
            if rewrite[index - 1] && adjacent(index - 1, index) {
                rewrite[index] = true;
            }
        }
        for index in (1..calls.len()).rev() {
            if rewrite[index] && adjacent(index - 1, index) {
                rewrite[index - 1] = true;
            }
        }
        let mut retval = source.as_bytes().to_vec();
        let mut rewrote_any = false;
        for (call, _) in calls.iter().zip(&rewrite).filter(|(_, rewrite)| **rewrite) {
            let open = call.get(1).unwrap();
            let close = call.get(2).unwrap();
            retval[open.end() - 1] = b' ';
            retval[close.start()] = b' ';
            rewrote_any = true;
        }
        // Only ASCII parentheses were replaced, so the result is still UTF-8.
        rewrote_any.then(|| String::from_utf8(retval).unwrap())
    }

    /// Find which bytes of C or C++ source are code, and not in a comment or a string or
    /// character literal.
    fn code_bytes(source: &str) -> Vec<bool> {
        let bytes = source.as_bytes();
        let mut retval = vec![true; bytes.len()];
        let mut index = 0;
        while index < bytes.len() {
            let start = index;
            let end = match bytes[index] {
                b'/' if bytes.get(index + 1) == Some(&b'/') => {
                    // Line comments can be continued with a backslash, like macros.
                    let mut end = index;
                    while end < bytes.len() && bytes[end] != b'\n' {
                        end += if bytes[end] == b'\\' { 2 } else { 1 };
                    }
                    end
                }
                b'/' if bytes.get(index + 1) == Some(&b'*') => source[index + 2..]
                    .find("*/")
                    .map_or(bytes.len(), |end| index + 2 + end + 2),
                // A digit separator, like `1'000`, is not a character literal.
                b'\'' if index > 0 && bytes[index - 1].is_ascii_hexdigit() => {
                    index += 1;
                    continue;
                }
                quote @ (b'"' | b'\'') => {
                    Self::raw_string_end(source, index).unwrap_or_else(|| {
                        let mut end = index + 1;
                        while end < bytes.len() && bytes[end] != quote && bytes[end] != b'\n' {
                            end += if bytes[end] == b'\\' { 2 } else { 1 };
                        }
                        end + 1
                    })
                }
                _ => {
                    index += 1;
                    continue;
                }
            };
            let end = end.min(bytes.len());
            retval[start..end].fill(false);
            index = end;
        }
        retval
    }

    /// If the `"` at `index` starts a raw string, like `R"delim(...)delim"`, returns the offset
    /// just past its end.  The `R` has to be a whole prefix, so `ANSI_CLEAR"x"` is not one.
    fn raw_string_end(source: &str, index: usize) -> Option<usize> {
        let before = &source[..index];
        let prefix_start = before
            .trim_end_matches(|c: char| c.is_ascii_alphanumeric() || c == '_')
            .len();
        if !matches!(&before[prefix_start..], "R" | "LR" | "uR" | "UR" | "u8R") {
            return None;
        }
        let delim_len = source[index + 1..].find('(')?;
        let delim = &source[index + 1..index + 1 + delim_len];
        if delim.len() > 16
            || delim.contains(|c: char| c.is_whitespace() || matches!(c, ')' | '\\' | '"'))
        {
            return None;
        }
        let terminator = format!("){delim}\"");
        let body = index + 1 + delim_len;
        Some(
            source[body..]
                .find(&terminator)
                .map_or(source.len(), |end| body + end + terminator.len()),
        )
    }

    /// Count the error and missing nodes in a tree.
    fn error_count(tree: &Tree) -> usize {
        let mut count = 0;
        let mut cursor = tree.walk();
        loop {
            let node = cursor.node();
            if node.is_error() || node.is_missing() {
                count += 1;
            }
            // Only subtrees with errors need to be visited.
            if node.has_error() && cursor.goto_first_child() {
                continue;
            }
            while !cursor.goto_next_sibling() {
                if !cursor.goto_parent() {
                    return count;
                }
            }
        }
    }

    pub(crate) fn query(&self, query: &Query, node_kind: Option<&str>) -> Vec<QueryResult> {
        let filter_idx = node_kind.and_then(|kind| query.capture_index_for_name(kind));
        let mut cursor = QueryCursor::new();
        let mut results = Vec::new();
        // The messages that were already found, since a call can match more than one pattern,
        // like a builder method that is also a whole statement, `x().append("...");`.
        let mut seen: HashSet<Range<usize>> = HashSet::new();
        let matches = cursor.matches(query, self.tree.root_node(), self.source.as_bytes());
        matches.for_each(|m| {
            // The messages in an argument that is not a message itself, like the two in
            // `log.info(ok ? "started {}" : "failed {}", name)`, which are read one at a time
            // as if each was the argument.
            let messages = m.captures.iter().find_map(|capture| {
                matches!(
                    query.capture_names()[capture.index as usize],
                    "args" | "arguments"
                )
                .then(|| self.wrapped_messages(capture.node))
                .flatten()
                .map(|messages| (capture.node, messages))
            });
            let passes = messages.as_ref().map_or(1, |(_, messages)| messages.len());
            for pass in 0..passes {
                let mut got_string_literal = false;
                let mut call_name: Option<String> = None;
                for capture in m.captures {
                    // captures starting with an underscore are only used for predicates
                    if query.capture_names()[capture.index as usize].starts_with('_') {
                        continue;
                    }
                    let mut child = capture.node;
                    let mut concat_pattern = None;
                    let mut concat_args = vec![];
                    let mut concat_parts = vec![];
                    // Computed on demand since only some captures need them.
                    let mut leading_args: Option<Vec<String>> = None;
                    let mut kind = child.kind();
                    // The argument of the log call that holds the message, which is not the
                    // message itself when it is wrapped, like `String.format("...", x)`.
                    let mut outer = child;
                    // The node whose following siblings are the arguments for the placeholders.
                    let mut args_anchor = None;
                    let mut printf = false;
                    let mut message_format = false;
                    // The name of the call that formats a wrapped message, like `fmt::format`.
                    let mut format_call = None;
                    if let Some(lambda) = outer.parent().filter(|p| p.kind() == "lambda_expression")
                    {
                        // A Java supplier, like `log.fine(() -> "...")`.
                        outer = lambda;
                    }
                    if let Some((_, messages)) =
                        messages.as_ref().filter(|(arg, _)| *arg == capture.node)
                    {
                        if self.source_language.is_c_family()
                            && !self.is_c_message_position(outer, call_name.as_deref())
                        {
                            // A value, like in `log("is %s", on ? "on" : "off")`, since any of
                            // the arguments can be captured.
                            break;
                        }
                        if self.source_language == SourceLanguage::Java
                            && Self::is_conditional(outer)
                            && !self.is_java_message_position(outer)
                        {
                            // A value, like in `log.info(MSG, on ? "on" : "off")`.
                            break;
                        }
                        if self.source_language == SourceLanguage::Python
                            && Self::is_conditional(Self::unparenthesize(capture.node))
                        {
                            // Strings are chosen for all sorts of calls, so only keep the ones
                            // passed to a logging call or an exception.
                            let leading =
                                leading_args.get_or_insert_with(|| self.leading_args(outer));
                            if !Self::is_python_logging(call_name.as_deref(), leading) {
                                break;
                            }
                        }
                        // The values for the placeholders are after the whole argument.
                        child = messages[pass];
                        kind = child.kind();
                        args_anchor = Some(capture.node);
                    }
                    if query.capture_names()[capture.index as usize] == "message-call" {
                        // A message built by another call, like `fmt::format("...", x)`.
                        let Some(wrapped) = self.unwrap_message_call(child) else {
                            break;
                        };
                        // Only the first message of a call is used, like other captures.
                        if self.follows_message(outer, |_| true) {
                            break;
                        }
                        if wrapped.args_anchor != child {
                            // Not a translation, which only passes the message through.
                            format_call = child
                                .child_by_field_name("function")
                                .map(|function| self.source[function.byte_range()].to_string());
                        }
                        child = wrapped.literal;
                        args_anchor = Some(wrapped.args_anchor);
                        printf = wrapped.printf;
                        message_format = wrapped.message_format;
                        kind = child.kind();
                        if matches!(kind, "identifier" | "field_access") {
                            // A format that is a constant, see `unwrap_message_call()`.
                            kind = "printf_ref";
                        }
                    } else if self.source_language.is_c_family()
                        && self
                            .follows_message(outer, |arg| self.unwrap_message_call(arg).is_some())
                    {
                        // An argument for a wrapped message, like the `"file.txt"` in
                        // `log(fmt::runtime(_("Loaded {}")), "file.txt")`.
                        break;
                    }
                    // The queries for the other languages already require a logger, or take the
                    // text for any call, but C++ strings and calls are wrapped like this for
                    // all sorts of reasons, so only keep the ones passed to a logging call.
                    if !matches!(
                        self.source_language,
                        SourceLanguage::Java | SourceLanguage::Kotlin | SourceLanguage::Python
                    ) && (outer != capture.node || child != capture.node)
                    {
                        // Strings and calls are wrapped like this for all sorts of reasons, so
                        // only keep the ones passed to a logging call or an error, like a C++
                        // `throw`.  A message that is formatted for some other call, like
                        // `report(fmt::format("..."))`, is kept as a message of the format call.
                        let leading = leading_args.get_or_insert_with(|| self.leading_args(outer));
                        // The message of a C or C++ call that formats or makes an error, like
                        // `snprintf(buf, n, _("..."), x)` or `throw X(_("..."))`, is kept too.
                        if !Self::has_level(call_name.as_deref(), leading)
                            && !(self.source_language.is_c_family()
                                && Self::is_c_message_call(call_name.as_deref()))
                        {
                            match format_call.take() {
                                Some(name) => call_name = Some(name),
                                None => break,
                            }
                        }
                    }
                    if self.source_language == SourceLanguage::Java
                        && outer == capture.node
                        && self.is_java_printf_format(child)
                    {
                        // A printf-style call, like `System.out.printf("...%n", x)`.  A wrapper is
                        // only known by its name, so a `{}` in the message means that it is for
                        // some other method that uses the placeholders of a logger.
                        printf = !(self.source[child.byte_range()].contains("{}")
                            && self.is_printf_wrapper_format(child));
                    }
                    if query.capture_names()[capture.index as usize] == "wrapper-format" {
                        // An argument of any call, which is only a message if it is the format of a
                        // method like `logInfo(String format, Object... args)`.
                        if !self.is_printf_wrapper_format(child) {
                            break;
                        }
                        if matches!(kind, "identifier" | "field_access") {
                            if !is_constant_name(&self.source[child.byte_range()]) {
                                break;
                            }
                            kind = "wrapper_ref";
                        }
                    }
                    if query.capture_names()[capture.index as usize] == "message-ref" {
                        // A log message that is a constant defined elsewhere, like
                        // `log.info(Messages.LOG_STARTING, name)`.
                        if self.is_message_ref(child) {
                            kind = "message_ref";
                        } else if let Some(pieces) = self
                            .java_followed_pieces(child)
                            .filter(|_| !self.is_before_message(child))
                        {
                            // Or in a local variable, like `log.info(msg)`.
                            (concat_pattern, concat_args, concat_parts) =
                                self.java_followed_pattern(pieces);
                            kind = "binary_expression";
                        } else {
                            break;
                        }
                    }
                    if query.capture_names()[capture.index as usize] == "printf-ref" {
                        // The format of a printf-style call that is a constant, like
                        // `System.out.printf(FORMAT, x)`.  Unlike a log message, the argument
                        // after it can be a literal.
                        // A `String.format()` is only kept when it is wrapped in a log call or an
                        // exception, like the ones with a literal, which are `message-call`s.
                        let string_format = child
                            .parent()
                            .and_then(|args| args.parent())
                            .and_then(|call| call.child_by_field_name("object"))
                            .is_some_and(|object| {
                                matches!(
                                    &self.source[object.byte_range()],
                                    "String" | "java.lang.String"
                                )
                            });
                        if !printf
                            || string_format
                            || !is_constant_name(&self.source[child.byte_range()])
                        {
                            break;
                        }
                        kind = "printf_ref";
                    }
                    let mut raw = false;
                    // The string-literal in a C++ user-defined literal, like lnav's `"error"_error`,
                    // which is used for the range of the message, since the suffix is not part of
                    // the text.  The literal itself is the argument, so it is used for the rest.
                    let mut literal_node = None;
                    if kind == "user_defined_literal" {
                        match Self::user_defined_string(child) {
                            Some(inner) => {
                                literal_node = Some(inner);
                                kind = inner.kind();
                            }
                            // A number with a suffix, like `10_ms`.
                            None => break,
                        }
                    }
                    if self.source_language == SourceLanguage::Rust && kind == "token_tree" {
                        // The arguments of a `concat!` used as the format string.
                        match self.rust_concat_pattern(child) {
                            Some(pattern) => concat_pattern = Some(pattern),
                            None => break,
                        }
                        kind = "string_literal";
                    }
                    if self.source_language == SourceLanguage::Cpp && kind == "raw_string_literal" {
                        // Raw strings are used for all sorts of things, like JSON and usage text,
                        // so only keep the ones passed to a logging call or used for a message.
                        let leading = leading_args.get_or_insert_with(|| self.leading_args(outer));
                        if !Self::has_level(call_name.as_deref(), leading)
                            && !Self::is_c_message_call(call_name.as_deref())
                        {
                            break;
                        }
                        // The contents of a raw string, like `R"(...)"`, are used as-is.
                        let raw_node = literal_node.unwrap_or(child);
                        let mut cursor = raw_node.walk();
                        let content = raw_node
                            .named_children(&mut cursor)
                            .find(|piece| piece.kind() == "raw_string_content")
                            .map_or("", |piece| &self.source[piece.byte_range()]);
                        concat_pattern = Some(content.to_string());
                        raw = true;
                        kind = "string_literal";
                    }
                    if self.source_language == SourceLanguage::Python
                        && matches!(kind, "binary_operator" | "call")
                        && query.capture_names()[capture.index as usize] == "args"
                    {
                        // A message that is formatted before it is logged, like `"..." % args`.
                        // Strings are built like this for all sorts of calls, so only keep the
                        // ones passed to a logging call or an exception.
                        let leading = leading_args.get_or_insert_with(|| self.leading_args(outer));
                        if !Self::is_python_logging(call_name.as_deref(), leading) {
                            break;
                        }
                        match self.python_expr_pattern(child, Self::has_python_format_args(outer)) {
                            Some((pattern, args)) => {
                                concat_pattern = Some(pattern);
                                concat_args = args;
                            }
                            None => break,
                        }
                        kind = "string";
                    }
                    match kind {
                        "message_ref" | "printf_ref" | "wrapper_ref" => {
                            got_string_literal = true;
                        }
                        "string_literal"
                        | "string"
                        | "concatenated_string"
                        | "binary_expression" => {
                            if self.source_language.is_c_family()
                                && !Self::in_function_body(child)
                                && !Self::is_method_arg(child)
                            {
                                // Calls at file scope are macros like TEST_CASE("...") or
                                // _Pragma("...") and not log statements.  A method can not be one
                                // of those, like the `.with_description("...")` of a builder that
                                // initializes a static.
                                break;
                            }
                            if child.kind() == "concatenated_string"
                                && self.source_language.is_c_family()
                            {
                                match self.concatenated_pattern(child) {
                                    Some((pattern, args)) => {
                                        concat_pattern = Some(pattern);
                                        concat_args = args;
                                    }
                                    None => break,
                                }
                            }
                            if child.kind() == "string_literal"
                                && self.source_language == SourceLanguage::Kotlin
                            {
                                match self.kotlin_pattern(child) {
                                    Some((pattern, args)) => {
                                        concat_pattern = Some(pattern);
                                        concat_args = args;
                                    }
                                    None => break,
                                }
                            }
                            if child.kind() == "binary_expression"
                                && self.source_language.is_c_family()
                                && !Self::has_level(
                                    call_name.as_deref(),
                                    leading_args.get_or_insert_with(|| self.leading_args(outer)),
                                )
                                && !Self::is_c_message_call(call_name.as_deref())
                            {
                                // C++ strings are concatenated for all sorts of calls, like paths
                                // and option names, so only keep the ones passed to a logging call
                                // or used for a message.
                                break;
                            }
                            // The variables of a printf-style format are values, not more of it.
                            let followed = (child.kind() == "binary_expression"
                                && self.source_language == SourceLanguage::Java
                                && !printf
                                && (call_name
                                    .as_deref()
                                    .is_some_and(MessageCategory::is_exception_call)
                                    || Self::has_level(
                                        call_name.as_deref(),
                                        leading_args
                                            .get_or_insert_with(|| self.leading_args(outer)),
                                    )))
                            .then(|| self.java_followed_pieces(child))
                            .flatten();
                            let unquoted = message_format
                                .then(|| self.unquoted_pieces(child, followed.as_deref()))
                                .flatten();
                            if let Some(pieces) = unquoted.or(followed) {
                                (concat_pattern, concat_args, concat_parts) =
                                    self.java_followed_pattern(pieces);
                            } else if child.kind() == "binary_expression" {
                                let concat = match self.source_language {
                                    SourceLanguage::Kotlin => self.kotlin_concat_pattern(child),
                                    _ => self.concat_pattern(child),
                                };
                                match concat {
                                    Some((pattern, args)) => {
                                        concat_pattern = Some(pattern);
                                        concat_args = args;
                                        concat_parts = self.constant_concat_parts(child);
                                    }
                                    None => break,
                                }
                            }
                            if printf {
                                // A Java `String.format()` message, so the printf-style
                                // conversions need to become placeholders.
                                let has_exprs = concat_args
                                    .iter()
                                    .any(|(arg, _)| matches!(arg, FormatArgument::Named(_)));
                                if has_exprs {
                                    // Concatenated expressions would mix the two kinds of
                                    // placeholders, so only keep a message for a wrapper that has
                                    // no conversions, like `logInfo("Loaded " + name)`.
                                    if !self.is_printf_wrapper_format(child)
                                        || concat_pattern.as_ref().is_some_and(|p| p.contains('%'))
                                    {
                                        break;
                                    }
                                } else {
                                    // The constants would have to be resolved before the
                                    // conversions are found, which is not done.
                                    concat_parts.clear();
                                    let Some(text) = concat_pattern
                                        .take()
                                        .map(Cow::Owned)
                                        .or_else(|| self.string_contents(child))
                                    else {
                                        break;
                                    };
                                    let (pattern, args) = printf_to_placeholders(&text);
                                    concat_pattern = Some(pattern);
                                    concat_args = args;
                                }
                            }
                            // only return results after the format string literal, other captures
                            // are not relevant.
                            got_string_literal = true;
                        }
                        _ => {
                            if !got_string_literal {
                                // remember the name of the logging call so the log level can be
                                // derived from it.
                                let range = capture.node.byte_range();
                                call_name = Some(
                                    self.special_call_name(capture.node)
                                        .unwrap_or_else(|| self.source[range].to_string()),
                                );
                                continue;
                            }
                        }
                    }
                    let mut arg_start: Option<(usize, Point)> = None;

                    if !seen.insert(child.byte_range()) {
                        break;
                    }
                    if filter_idx.is_none() || filter_idx.is_some_and(|f| f == capture.index) {
                        let anchor = Self::statement_anchor(outer);
                        let (name, qualified_name) = self.names(anchor);
                        let block_id = self.block_id(anchor);
                        let qr_index = results.len();
                        let mut range = literal_node.unwrap_or(child).range();
                        if let Some(prefix) = Self::concat_error_prefix(child) {
                            range.start_byte = prefix.start_byte();
                            range.start_point = prefix.start_position();
                        }
                        if let Some(close) = self.trailing_macro_call_paren(child) {
                            // The `)` of a macro call at the end, like `"x " ANSI_BOLD("%d")`.
                            range.end_byte = close + 1;
                            range.end_point = Point::new(
                                range.end_point.row,
                                range.end_point.column + (close + 1 - child.end_byte()),
                            );
                        }
                        results.push(QueryResult {
                            kind: kind.to_string(),
                            range,
                            name: name.clone(),
                            qualified_name: qualified_name.clone(),
                            block_id,
                            pattern: concat_pattern.take(),
                            args: std::mem::take(&mut concat_args),
                            raw,
                            value_kind: ValueKind::Any,
                            value_choices: vec![],
                            call_name: call_name.clone(),
                            leading_args: leading_args
                                .take()
                                .unwrap_or_else(|| self.leading_args(outer)),
                            arg_position: self.arg_position(outer),
                            concat_parts: std::mem::take(&mut concat_parts),
                            continuations: vec![],
                            category: None,
                        });
                        let message = child;
                        if let Some(anchor) = args_anchor {
                            child = anchor;
                        }
                        if self.source_language == SourceLanguage::Python
                            && Self::is_python_string(message)
                        {
                            let format_args = Self::has_python_format_args(child);
                            let (pattern, args) = self.python_pattern(message, format_args);
                            // Mapping keys formatted by `logging`, like
                            // `logger.info("%(user)s left", {"user": name})`.
                            let (pattern, args) = format_args
                                .then(|| self.python_logging_mapping(child, &pattern))
                                .flatten()
                                .unwrap_or((pattern, args));
                            results[qr_index].pattern = Some(pattern);
                            results[qr_index].args = args;
                        }
                        if let Some(parent) =
                            child.parent().filter(|p| p.kind() == "value_argument")
                        {
                            // Kotlin wraps each argument, so the separators are the wrapper's
                            // siblings.
                            child = parent;
                        }
                        // The expressions between the current separators.
                        let mut arg_nodes: Vec<Node> = vec![];
                        while let Some(next_child) = child.next_sibling() {
                            if matches!(next_child.kind(), "," | ")") {
                                let value_kind = match (arg_start, &arg_nodes[..]) {
                                    // The arguments of a Rust macro are tokens, not expressions.
                                    (Some(start), _)
                                        if next_child
                                            .parent()
                                            .is_some_and(|p| p.kind() == "token_tree") =>
                                    {
                                        ValueKind::from_rust_tokens(
                                            &self.source[start.0..next_child.start_byte()],
                                        )
                                    }
                                    (_, [node]) => self.value_kind(*node),
                                    _ => ValueKind::Any,
                                };
                                let value_choices = match &arg_nodes[..] {
                                    [node] => value_kind::value_choices(
                                        self.source_language,
                                        *node,
                                        self.source,
                                    ),
                                    _ => vec![],
                                };
                                arg_nodes.clear();
                                if let Some(start) = arg_start {
                                    if start.0 < next_child.start_byte() {
                                        results.push(QueryResult {
                                            kind: "args".to_string(),
                                            range: TSRange {
                                                start_byte: start.0,
                                                start_point: start.1,
                                                end_byte: next_child.start_byte(),
                                                end_point: next_child.start_position(),
                                            },
                                            name: name.clone(),
                                            qualified_name: qualified_name.clone(),
                                            block_id,
                                            pattern: None,
                                            args: vec![],
                                            raw: false,
                                            value_kind,
                                            value_choices,
                                            call_name: None,
                                            leading_args: vec![],
                                            arg_position: None,
                                            concat_parts: vec![],
                                            continuations: vec![],
                                            category: None,
                                        });
                                    }
                                }
                                arg_start =
                                    Some((next_child.end_byte(), next_child.end_position()));
                            } else if arg_start.is_some()
                                && next_child.is_named()
                                && !next_child.kind().contains("comment")
                            {
                                arg_nodes.push(next_child);
                            }
                            child = next_child;
                        }
                    }
                }
            }
        });

        results
    }

    /// The text that C++ code builds with a chain of appends, like the
    /// `"{} is already a named search"` from
    /// `attr_line_t().append_quoted(name).append(" is already a named search")`.  The query
    /// finds each string-literal in a chain on its own, which is all that is known for the
    /// pieces that are only added sometimes, but a chain is always added all at once, so it is
    /// a message of its own too.  An argument that is not a string-literal is a placeholder.
    /// When the chain is called on a variable, the chains on the same variable that always run
    /// after it add to the text too, like the `retval.append(msg)` after a `switch` that adds a
    /// prefix in each `case`, see [`Self::following_appends`].  Only text that is made by more
    /// than one append is returned, since the query already found the others.
    pub(crate) fn append_chains(&self) -> Vec<QueryResult> {
        if self.source_language != SourceLanguage::Cpp {
            return vec![];
        }
        let mut chains = vec![];
        Self::visit(self.tree.root_node(), &mut |node| {
            if self.is_outermost_append(node) {
                chains.push(node);
            }
        });
        chains
            .into_iter()
            .filter_map(|chain| self.append_chain_result(chain))
            .collect()
    }

    /// The Python messages that are put in a variable before they are used, like
    /// `msg = "port %s is in use" % port` followed by `log.error(msg)` or `alert(code, msg)`.
    /// The query only reads a message that is written in the call.  Strings are put in
    /// variables for all sorts of reasons, like paths and SQL, so only the ones whose variable
    /// is later passed to a logging call or an exception are kept, or to any call when the
    /// name of the variable or keyword looks like a message, like `msg` or `msg=`.  A variable
    /// whose name looks like a message is also kept when it is used in some other way, like
    /// `return msg` or `{"msg": msg}`, since it is probably shown to someone, and so is an
    /// attribute like `self.message`, which an exception or a result could show later.  Each
    /// message is followed by the arguments of the call that formats it, if it has any.
    pub(crate) fn python_message_vars(&self) -> Vec<QueryResult> {
        if self.source_language != SourceLanguage::Python {
            return vec![];
        }
        let mut assignments = vec![];
        Self::visit(self.tree.root_node(), &mut |node| {
            if node.kind() == "assignment"
                && node.parent().map(|p| p.kind()) == Some("expression_statement")
                && node.child_by_field_name("type").is_none()
                && node
                    .child_by_field_name("left")
                    .is_some_and(|left| Self::is_python_var(left))
            {
                assignments.push(node);
            }
        });
        assignments
            .into_iter()
            .filter_map(|assignment| self.python_message_var(assignment))
            .flatten()
            .collect()
    }

    /// Check if a Python assignment target is a variable that can be followed, like `msg` or
    /// `self.msg`.
    fn is_python_var(node: Node) -> bool {
        match node.kind() {
            "identifier" => true,
            "attribute" => node
                .child_by_field_name("object")
                .is_some_and(|object| object.kind() == "identifier"),
            _ => false,
        }
    }

    /// Check if the name of a Python variable or keyword argument looks like it holds a
    /// message, like `msg`, `err_msg`, or `errorMessage`.  The last word has to be about a
    /// message, since a name like `error_file` or `REASON_CC_DELETED` is something else.
    fn is_python_message_name(name: &str) -> bool {
        split_words(name).last().is_some_and(|word| {
            matches!(
                word.to_ascii_lowercase().as_str(),
                "msg" | "message" | "errmsg" | "err" | "error" | "reason" | "warning"
            )
        })
    }

    /// The pattern for a Python message with mapping keys that the `logging` module formats
    /// with the only argument, like `logger.info("%(user)s left", {"user": name})`.  The
    /// `template` is the message with its placeholders as written.
    fn python_logging_mapping(&self, message: Node, template: &str) -> Option<(String, Vec<Arg>)> {
        if !template.contains("%(") {
            return None;
        }
        let mut values = vec![];
        let mut next = message.next_named_sibling();
        while let Some(arg) = next {
            match arg.kind() {
                "keyword_argument" | "comment" => {}
                "dictionary_splat" | "list_splat" => return None,
                _ => values.push(arg),
            }
            next = arg.next_named_sibling();
        }
        match values[..] {
            [mapping] => self.python_mapping_pattern(template, Self::unparenthesize(mapping)),
            _ => None,
        }
    }

    /// The results for one assignment, see [`Self::python_message_vars`].
    fn python_message_var(&self, assignment: Node<'a>) -> Option<Vec<QueryResult>> {
        let left = assignment.child_by_field_name("left")?;
        let value = Self::unparenthesize(assignment.child_by_field_name("right")?);
        if !(Self::is_python_string(value) || matches!(value.kind(), "binary_operator" | "call")) {
            return None;
        }
        let var_use = self.python_message_var_use(assignment, left)?;
        // Only a message passed as a positional argument is formatted again by the call.
        let format_args = var_use.arg.is_some_and(|arg| {
            arg.kind() != "keyword_argument" && Self::has_python_format_args(arg)
        });
        let (pattern, args) = if let Some(formatter) = var_use.formatter {
            // A template that is formatted where it is used.
            if !Self::is_python_string(value) {
                return None;
            }
            if formatter.kind() == "binary_operator" {
                self.python_percent_parts(
                    value,
                    formatter.child_by_field_name("right")?,
                    format_args,
                )?
            } else {
                self.python_format_parts(
                    value,
                    formatter.child_by_field_name("arguments")?,
                    format_args,
                )?
            }
        } else if Self::is_python_string(value) {
            let (pattern, args, interpolated) = self.python_template(value, format_args);
            // A string without any formatting of its own is only a message if it has some
            // literal text, so not an empty string or a separator.
            if !interpolated && !pattern.chars().any(char::is_alphabetic) {
                return None;
            }
            match var_use.arg.filter(|_| format_args && !interpolated) {
                Some(arg) => self
                    .python_logging_mapping(arg, &pattern)
                    .unwrap_or((pattern, vec![])),
                None if interpolated => (pattern, args),
                None => (pattern, vec![]),
            }
        } else {
            self.python_expr_pattern(value, format_args)?
        };
        let anchor = Self::statement_anchor(assignment);
        let (name, qualified_name) = self.names(anchor);
        let block_id = self.block_id(anchor);
        let mut retval = vec![QueryResult {
            kind: "string".to_string(),
            range: value.range(),
            name: name.clone(),
            qualified_name: qualified_name.clone(),
            block_id,
            pattern: Some(pattern),
            args,
            raw: false,
            value_kind: ValueKind::Any,
            value_choices: vec![],
            call_name: var_use.call_name,
            leading_args: var_use
                .arg
                .map_or_else(Vec::new, |arg| self.leading_args(arg)),
            arg_position: None,
            concat_parts: vec![],
            continuations: vec![],
            category: var_use.category,
        }];
        if let Some(use_arg) = var_use
            .arg
            .filter(|_| format_args && var_use.formatter.is_none() && Self::is_python_string(value))
        {
            // The arguments that the logging call formats the message with, like the `port` in
            // `log.error(msg, port)`.
            let mut next = use_arg.next_named_sibling();
            while let Some(arg) = next {
                if !matches!(
                    arg.kind(),
                    "keyword_argument" | "dictionary_splat" | "comment"
                ) {
                    retval.push(QueryResult {
                        kind: "args".to_string(),
                        range: arg.range(),
                        name: name.clone(),
                        qualified_name: qualified_name.clone(),
                        block_id,
                        pattern: None,
                        args: vec![],
                        raw: false,
                        value_kind: self.value_kind(arg),
                        value_choices: value_kind::value_choices(
                            self.source_language,
                            arg,
                            self.source,
                        ),
                        call_name: None,
                        leading_args: vec![],
                        arg_position: None,
                        concat_parts: vec![],
                        continuations: vec![],
                        category: None,
                    });
                }
                next = arg.next_named_sibling();
            }
        }
        Some(retval)
    }

    /// Find how a Python message variable is used, see [`Self::python_message_vars`].  A
    /// logging call is preferred over an exception, which is preferred over another call,
    /// which is preferred over any other use of a variable whose name looks like a message.
    fn python_message_var_use(&self, assignment: Node<'a>, left: Node<'a>) -> Option<VarUse<'a>> {
        let var_name = &self.source[left.byte_range()];
        let is_attribute = left.kind() == "attribute";
        let last_name = var_name.rsplit('.').next().unwrap_or(var_name);
        let message_name = Self::is_python_message_name(last_name);
        // The function that a variable is local to, or the module.  An attribute of `self` can
        // be used by any method of the class.
        let object = left
            .child_by_field_name("object")
            .map(|object| &self.source[object.byte_range()]);
        let scope_kinds: &[&str] = if matches!(object, Some("self" | "cls")) {
            &["class_definition"]
        } else {
            &["function_definition", "lambda"]
        };
        let mut scope = assignment;
        while let Some(parent) = scope.parent() {
            scope = parent;
            if scope_kinds.contains(&scope.kind()) {
                break;
            }
        }
        let mut best: Option<(u8, VarUse<'a>)> = None;
        Self::visit(scope, &mut |node| {
            if node.kind() != left.kind()
                || node == left
                || (!is_attribute && node.start_byte() < assignment.end_byte())
                || &self.source[node.byte_range()] != var_name
                || best.as_ref().is_some_and(|(rank, _)| *rank == 0)
                || !self.is_python_read(node)
            {
                return;
            }
            let Some((rank, var_use)) = self.python_var_use_rank(node, message_name) else {
                return;
            };
            if best.as_ref().is_none_or(|(best_rank, _)| rank < *best_rank) {
                best = Some((rank, var_use));
            }
        });
        match best {
            Some((_, var_use)) => Some(var_use),
            // An attribute that is not used here, like the message of an exception that is
            // shown by whatever catches it.
            None if is_attribute && message_name => Some(VarUse {
                arg: None,
                call_name: None,
                category: Some(MessageCategory::Format),
                formatter: None,
            }),
            None => None,
        }
    }

    /// Check if a Python name or attribute is read, instead of being assigned to, or being the
    /// name of a keyword or of an attribute of something else, like the `msg` in `msg=x` or
    /// `alert.msg`.
    fn is_python_read(&self, node: Node) -> bool {
        let Some(parent) = node.parent() else {
            return true;
        };
        let field_is = |field: &str| parent.child_by_field_name(field) == Some(node);
        match parent.kind() {
            "assignment" | "augmented_assignment" => !field_is("left"),
            "keyword_argument" | "default_parameter" | "typed_default_parameter" => {
                !field_is("name")
            }
            "attribute" => !field_is("attribute"),
            "parameters" | "lambda_parameters" => false,
            _ => true,
        }
    }

    /// Check if an argument of a Python logging call can be its message, instead of a value for
    /// the message in front of it, like the `name` in `log.info("Exported %s", name)`.  The
    /// methods of `logging` take the message first, or after the level for `log()`, and so
    /// can a class's own `_log()`.  Any other
    /// function that logs, like `log_error(code, msg)`, can take it anywhere.
    fn is_python_log_message(arg: Node, call_name: &str) -> bool {
        let last_position = match call_name.rsplit('.').next().unwrap_or(call_name) {
            "debug" | "info" | "warning" | "warn" | "error" | "exception" | "critical"
            | "fatal" | "trace" => 0,
            "log" | "_log" => 1,
            _ => return true,
        };
        let mut position = 0;
        let mut prev = arg.prev_named_sibling();
        while let Some(node) = prev {
            if node.kind() != "comment" {
                position += 1;
            }
            prev = node.prev_named_sibling();
        }
        position <= last_position
    }

    /// How a read of a Python message variable uses it, with a rank for how likely it is to
    /// be shown, lowest first, see [`Self::python_message_var_use`].
    fn python_var_use_rank(&self, node: Node<'a>, message_name: bool) -> Option<(u8, VarUse<'a>)> {
        // A template that is formatted here, like `msg % (a, b)` or `msg.format(a)`, in which
        // case the formatted message is what is used.
        let formatter = node.parent().and_then(|parent| match parent.kind() {
            "binary_operator"
                if parent.child_by_field_name("left") == Some(node)
                    && parent
                        .child_by_field_name("operator")
                        .is_some_and(|op| op.kind() == "%") =>
            {
                Some(parent)
            }
            "attribute"
                if parent.child_by_field_name("object") == Some(node)
                    && parent
                        .child_by_field_name("attribute")
                        .is_some_and(|name| &self.source[name.byte_range()] == "format") =>
            {
                parent.parent().filter(|call| {
                    call.kind() == "call" && call.child_by_field_name("function") == Some(parent)
                })
            }
            _ => None,
        });
        let node = formatter.unwrap_or(node);
        // The argument is the variable itself, or the value of a keyword, like `msg=msg`.
        let (arg, keyword) = match node.parent() {
            Some(parent) if parent.kind() == "argument_list" => (Some(node), None),
            Some(parent)
                if parent.kind() == "keyword_argument"
                    && parent.child_by_field_name("value") == Some(node) =>
            {
                let keyword = parent
                    .child_by_field_name("name")
                    .map(|name| &self.source[name.byte_range()]);
                (Some(parent), keyword)
            }
            _ => (None, None),
        };
        let call = arg
            .and_then(|arg| arg.parent())
            .and_then(|list| list.parent())
            .filter(|call| call.kind() == "call");
        if let (Some(arg), Some(function)) = (
            arg,
            call.and_then(|call| call.child_by_field_name("function")),
        ) {
            let call_name = self
                .special_call_name(function)
                .unwrap_or_else(|| self.source[function.byte_range()].to_string());
            let is_logging = Self::has_level(Some(&call_name), &self.leading_args(arg));
            if is_logging
                && !match keyword {
                    Some(keyword) => Self::is_python_message_name(keyword),
                    None => Self::is_python_log_message(arg, &call_name),
                }
            {
                return None;
            }
            let rank = if is_logging {
                0
            } else if MessageCategory::is_exception_call(&call_name) {
                1
            } else if message_name || keyword.is_some_and(Self::is_python_message_name) {
                2
            } else {
                return None;
            };
            return Some((
                rank,
                VarUse {
                    arg: Some(arg),
                    call_name: Some(call_name),
                    category: None,
                    formatter,
                },
            ));
        }
        if !message_name {
            return None;
        }
        // Some other use, like `return msg` or `{"msg": msg}`.
        let returned = node
            .parent()
            .is_some_and(|p| p.kind() == "return_statement");
        Some((
            3,
            VarUse {
                arg: None,
                call_name: returned.then(|| "return".to_string()),
                category: Some(MessageCategory::Format),
                formatter,
            },
        ))
    }

    /// The Rust logging calls whose message is not the first argument, which the query can not
    /// read, since the arguments of a macro are a flat list of tokens: the ones that start with
    /// a `target:`, `parent:`, or `name:`, like `trace!(target: "gc", "saving last-use data")`,
    /// and `tracing` events with fields, like `debug!(?path, includes, "load config from
    /// file")`.  `tracing-subscriber` prints the fields after the message, separated by spaces,
    /// like `load config from file path="/x" includes=true`, so each one adds a ` name={N}` to
    /// the pattern, whose argument is the value of the field.  An event can have fields without
    /// a message, like `debug!(pending)`, which prints `pending=3`.  Each message is followed by
    /// its arguments, the ones for the format string and then the values of the fields, like
    /// the results of the query.
    pub(crate) fn tracing_events(&self) -> Vec<QueryResult> {
        if self.source_language != SourceLanguage::Rust {
            return vec![];
        }
        let mut calls = vec![];
        Self::visit(self.tree.root_node(), &mut |node| {
            if node.kind() == "macro_invocation" {
                calls.push(node);
            }
        });
        calls
            .into_iter()
            .filter_map(|call| self.tracing_event(call))
            .flatten()
            .collect()
    }

    /// The results for one logging call, see [`Self::tracing_events`], or None if the query
    /// already reads it or it is not a logging call that is understood.
    fn tracing_event(&self, call: Node) -> Option<Vec<QueryResult>> {
        let macro_name = call.child_by_field_name("macro")?;
        let call_name = &self.source[macro_name.byte_range()];
        let base = call_name.rsplit("::").next()?;
        if !matches!(
            base,
            "trace" | "debug" | "info" | "warn" | "error" | "event" | "log"
        ) {
            return None;
        }
        let mut cursor = call.walk();
        let tree = call
            .children(&mut cursor)
            .find(|child| child.kind() == "token_tree")?;
        let mut cursor = tree.walk();
        let tokens: Vec<Node> = tree.children(&mut cursor).collect();
        // The arguments, without the delimiters around them, split on commas.
        let mut groups: Vec<Vec<Node>> = vec![vec![]];
        for token in tokens.get(1..tokens.len().saturating_sub(1))? {
            match token.kind() {
                "," => groups.push(vec![]),
                kind if kind.contains("comment") => {}
                _ => groups.last_mut()?.push(*token),
            }
        }
        if groups.last().is_some_and(Vec::is_empty) {
            // A trailing comma.
            groups.pop();
        }
        let mut groups = groups.iter().peekable();
        let mut has_keyword = false;
        while let Some([keyword, colon, ..]) = groups.peek().map(|group| group.as_slice()) {
            let is_keyword = keyword.kind() == "identifier"
                && colon.kind() == ":"
                && matches!(
                    &self.source[keyword.byte_range()],
                    "target" | "parent" | "name"
                );
            if !is_keyword {
                break;
            }
            has_keyword = true;
            groups.next();
        }
        let mut leading_args = vec![];
        if matches!(base, "event" | "log") {
            // The level, like `Level::INFO`.
            leading_args.push(self.group_text(groups.next()?).to_string());
        }
        let mut fields = vec![];
        // The format string, as the contents of a string-literal, and the nodes it spans.
        let mut message = None;
        for group in groups.by_ref() {
            match group.as_slice() {
                [literal] if literal.kind() == "string_literal" => {
                    let text = &self.source[literal.byte_range()];
                    // Not a byte string or a raw string.
                    let contents = text.strip_prefix('"')?.strip_suffix('"')?;
                    message = Some((*literal, *literal, contents.to_string()));
                    break;
                }
                // A format string built with `concat!`, like `concat!("a ", "{}")`.
                [concat, bang, args]
                    if &self.source[concat.byte_range()] == "concat"
                        && bang.kind() == "!"
                        && args.kind() == "token_tree" =>
                {
                    message = Some((*concat, *args, self.rust_concat_pattern(*args)?));
                    break;
                }
                _ => fields.push(self.tracing_field(group)?),
            }
        }
        if !has_keyword && fields.is_empty() {
            // The query reads the ones that start with the message or the level.
            return None;
        }
        let format_args: Vec<&Vec<Node>> = groups.collect();
        let fields: Vec<TracingField> = fields.into_iter().flatten().collect();
        let mut pattern = match &message {
            Some((_, _, contents)) => contents.clone(),
            None if fields.is_empty() || !format_args.is_empty() => return None,
            None => String::new(),
        };
        for (index, field) in fields.iter().enumerate() {
            if !pattern.is_empty() {
                pattern.push(' ');
            }
            let name = field
                .name
                .replace('\\', "\\\\")
                .replace('{', "{{")
                .replace('}', "}}");
            // An explicit index, since the format string can use the arguments in any order.
            pattern.push_str(&format!("{name}={{{}}}", format_args.len() + index));
        }
        let range = match message {
            Some((first, last, _)) => Self::span(first, last),
            None => {
                let first = fields.first()?;
                let last = fields.last()?;
                TSRange {
                    start_byte: first.range.start_byte,
                    start_point: first.range.start_point,
                    end_byte: last.range.end_byte,
                    end_point: last.range.end_point,
                }
            }
        };
        let anchor = message.map_or(call, |(first, _, _)| first);
        let (name, qualified_name) = self.names(anchor);
        let block_id = self.block_id(anchor);
        let result = |kind: &str, range: TSRange, value_kind: ValueKind| QueryResult {
            kind: kind.to_string(),
            range,
            name: name.clone(),
            qualified_name: qualified_name.clone(),
            block_id,
            pattern: None,
            args: vec![],
            raw: false,
            value_kind,
            value_choices: vec![],
            call_name: None,
            leading_args: vec![],
            arg_position: None,
            concat_parts: vec![],
            continuations: vec![],
            category: None,
        };
        let mut retval = vec![QueryResult {
            pattern: Some(pattern),
            call_name: Some(call_name.to_string()),
            leading_args,
            ..result("string_literal", range, ValueKind::Any)
        }];
        for group in format_args {
            let (first, last) = (group.first()?, group.last()?);
            let range = Self::span(*first, *last);
            let text = &self.source[first.start_byte()..last.end_byte()];
            retval.push(result("args", range, ValueKind::from_rust_tokens(text)));
        }
        for field in fields {
            let value_kind = if field.formatted {
                ValueKind::Any
            } else {
                ValueKind::from_rust_tokens(
                    &self.source[field.value.start_byte..field.value.end_byte],
                )
            };
            retval.push(result("args", field.value, value_kind));
        }
        Some(retval)
    }

    /// The text of the tokens in a macro argument.
    fn group_text(&self, group: &[Node]) -> &str {
        match (group.first(), group.last()) {
            (Some(first), Some(last)) => &self.source[first.start_byte()..last.end_byte()],
            _ => "",
        }
    }

    /// The range from the start of `first` to the end of `last`.
    fn span(first: Node, last: Node) -> TSRange {
        TSRange {
            start_byte: first.start_byte(),
            start_point: first.start_position(),
            end_byte: last.end_byte(),
            end_point: last.end_position(),
        }
    }

    /// The field of a `tracing` event for the tokens of a macro argument, like `?path`,
    /// `%name`, `count`, `self.len`, or `token = t`.  Returns `Some(None)` for a field that is
    /// not printed, like `x = field::Empty`, and None for anything else, like an expression.
    fn tracing_field(&self, group: &[Node]) -> Option<Option<TracingField>> {
        let is_path = |nodes: &[Node]| {
            !nodes.is_empty()
                && nodes
                    .iter()
                    .all(|node| matches!(node.kind(), "identifier" | "self" | "."))
        };
        let sigil = |nodes: &[Node]| {
            nodes
                .first()
                .is_some_and(|node| matches!(node.kind(), "?" | "%"))
        };
        let (name_nodes, value_nodes) = match group.iter().position(|node| node.kind() == "=") {
            Some(eq) => (&group[..eq], &group[eq + 1..]),
            None if sigil(group) => (&group[1..], group),
            None => (group, group),
        };
        let name = match name_nodes {
            [literal] if literal.kind() == "string_literal" => {
                let text = &self.source[literal.byte_range()];
                text.strip_prefix('"')?.strip_suffix('"')?
            }
            _ if is_path(name_nodes) => self.group_text(name_nodes),
            _ => return None,
        };
        let formatted = sigil(value_nodes);
        let value_nodes = if formatted {
            &value_nodes[1..]
        } else {
            value_nodes
        };
        let (first, last) = (value_nodes.first()?, value_nodes.last()?);
        let value = &self.source[first.start_byte()..last.end_byte()];
        if value.rsplit("::").next() == Some("Empty") {
            return Some(None);
        }
        Some(Some(TracingField {
            name: name.strip_prefix("r#").unwrap_or(name).to_string(),
            value: Self::span(*first, *last),
            range: Self::span(*group.first()?, *last),
            formatted,
        }))
    }

    /// The character-literals that are glyphs, like the `U'\u2718'` that lnav returns as the
    /// icon for an error, which is drawn in place of a space in front of the message.  Each is
    /// a statement of its own, so that `find_message_sources()` can find where a glyph in a
    /// message came from, even though it is not part of the text of any message.  A glyph is
    /// not a letter, digit, whitespace, or ASCII, see `message_source::is_glyph()`.
    pub(crate) fn glyph_literals(&self) -> Vec<QueryResult> {
        let kind = match self.source_language {
            SourceLanguage::C | SourceLanguage::Cpp | SourceLanguage::Rust => "char_literal",
            SourceLanguage::Java | SourceLanguage::Kotlin => "character_literal",
            SourceLanguage::Python => return vec![],
        };
        let mut retval = vec![];
        Self::visit(self.tree.root_node(), &mut |node| {
            if node.kind() != kind {
                return;
            }
            let text = &self.source[node.byte_range()];
            let (Some(open), Some(close)) = (text.find('\''), text.rfind('\'')) else {
                return;
            };
            let Some(contents) = text.get(open + 1..close) else {
                return;
            };
            let regex = crate::source_ref::literal_to_regex(false, self.source_language, contents);
            let decoded = crate::source_ref::regex_literal_pieces(&regex).concat();
            let mut chars = decoded.chars();
            let is_glyph = match (chars.next(), chars.next()) {
                (Some(c), None) => !c.is_ascii() && !c.is_alphanumeric() && !c.is_whitespace(),
                _ => false,
            };
            if !is_glyph {
                return;
            }
            let anchor = Self::statement_anchor(node);
            let (name, qualified_name) = self.names(anchor);
            retval.push(QueryResult {
                kind: "string_literal".to_string(),
                range: node.range(),
                name,
                qualified_name,
                block_id: self.block_id(anchor),
                // The decoded character, so the placeholders of the language are not a
                // concern, since a glyph is not ASCII.
                pattern: Some(decoded),
                args: vec![],
                raw: true,
                value_kind: ValueKind::Any,
                value_choices: vec![],
                call_name: None,
                leading_args: vec![],
                arg_position: None,
                concat_parts: vec![],
                continuations: vec![],
                category: Some(MessageCategory::Other),
            });
        });
        retval
    }

    /// Call `f` for every node under `node`, and `node` itself, in order.
    fn visit<'t>(node: Node<'t>, f: &mut impl FnMut(Node<'t>)) {
        let mut cursor = node.walk();
        loop {
            f(cursor.node());
            if cursor.goto_first_child() {
                continue;
            }
            loop {
                if cursor.node() == node {
                    return;
                }
                if cursor.goto_next_sibling() {
                    break;
                }
                if !cursor.goto_parent() {
                    return;
                }
            }
        }
    }

    /// The receiver and the first argument of a C++ call to a method that appends text, like
    /// `append()` or lnav's `append_quoted()`, or None if the node is not one.
    fn append_link(&self, node: Node<'a>) -> Option<(Node<'a>, Option<Node<'a>>)> {
        if node.kind() != "call_expression" {
            return None;
        }
        let function = node
            .child_by_field_name("function")
            .filter(|function| function.kind() == "field_expression")?;
        let field = function.child_by_field_name("field")?;
        if !self.source[field.byte_range()].starts_with("append") {
            return None;
        }
        let receiver = function.child_by_field_name("argument")?;
        let mut cursor = node.walk();
        let first_arg = node
            .child_by_field_name("arguments")?
            .named_children(&mut cursor)
            .find(|arg| !arg.kind().contains("comment"));
        Some((receiver, first_arg))
    }

    /// Check if a node is the last append of a chain, which is not the receiver of another one.
    fn is_outermost_append(&self, node: Node<'a>) -> bool {
        self.append_link(node).is_some()
            && !node
                .parent()
                .filter(|parent| parent.kind() == "field_expression")
                .and_then(|parent| parent.parent())
                .and_then(|call| self.append_link(call))
                .is_some_and(|(receiver, _)| receiver == node)
    }

    /// The first arguments of the appends in a chain, in the order they are called, and what
    /// the first one is called on.
    fn append_args(&self, chain: Node<'a>) -> (Vec<Option<Node<'a>>>, Node<'a>) {
        let mut args = vec![];
        let mut curr = chain;
        while let Some((receiver, arg)) = self.append_link(curr) {
            args.push(arg);
            curr = receiver;
        }
        args.reverse();
        (args, curr)
    }

    /// Add the text that the first argument of an append adds.  A string-literal, like `"text"`
    /// or lnav's `"text"_error`, is literal text, and anything else is a placeholder.  The text
    /// is not a format string, so anything that looks like a placeholder is escaped.
    fn append_parts(&self, arg: Option<Node<'a>>, parts: &mut Vec<ConcatPart>) {
        let Some(arg) = arg else {
            return;
        };
        if arg.kind() != "raw_string_literal" {
            if let Some(text) = self.string_contents(arg) {
                let escaped = text
                    .replace('%', "%%")
                    .replace('{', "{{")
                    .replace('}', "}}");
                parts.push(ConcatPart::Literal(escaped));
                return;
            }
        }
        parts.push(ConcatPart::Expr {
            text: normalize_expr(&self.source[arg.byte_range()]),
            kind: self.value_kind(arg),
            candidates: vec![],
            constant_at: None,
        });
    }

    /// The name of the last call of a chain of appends, like `retval.append().append`.
    fn append_call_name(&self, chain: Node<'a>) -> String {
        chain
            .child_by_field_name("function")
            .map(|function| {
                self.special_call_name(function)
                    .unwrap_or_else(|| self.source[function.byte_range()].to_string())
            })
            .unwrap_or_default()
    }

    /// The message for a chain of appends found by [`Self::append_chains`], if it is made of
    /// more than one append and has some literal text.
    fn append_chain_result(&self, chain: Node<'a>) -> Option<QueryResult> {
        if !Self::in_function_body(chain) {
            return None;
        }
        let (args, root) = self.append_args(chain);
        let mut appends = args.len();
        let mut parts = vec![];
        // The text of a builder that is made with some, like `attr_line_t("invalid ")`.
        if root.kind() == "call_expression"
            && root
                .child_by_field_name("function")
                .is_some_and(|function| function.kind() != "field_expression")
        {
            let mut cursor = root.walk();
            let first = root
                .child_by_field_name("arguments")
                .and_then(|list| list.named_children(&mut cursor).next());
            if first.is_some_and(|first| self.string_contents(first).is_some()) {
                self.append_parts(first, &mut parts);
                appends += 1;
            }
        }
        for arg in args {
            self.append_parts(arg, &mut parts);
        }
        let mut continuations = vec![];
        let statement = chain
            .parent()
            .filter(|parent| parent.kind() == "expression_statement");
        if let (Some(statement), "identifier") = (statement, root.kind()) {
            let receiver = &self.source[root.byte_range()];
            for next in self.following_appends(statement, receiver) {
                let (next_args, _) = self.append_args(next);
                appends += next_args.len();
                for arg in next_args {
                    self.append_parts(arg, &mut parts);
                }
                continuations.push((next.range(), self.append_call_name(next)));
            }
        }
        if appends < 2
            || !parts
                .iter()
                .any(|part| matches!(part, ConcatPart::Literal(_)))
        {
            return None;
        }
        let (pattern, args) = concat_parts_pattern(self.source_language, &parts);
        let anchor = Self::statement_anchor(chain);
        let (name, qualified_name) = self.names(anchor);
        Some(QueryResult {
            kind: "string_literal".to_string(),
            range: chain.range(),
            name,
            qualified_name,
            block_id: self.block_id(anchor),
            pattern: Some(pattern),
            args,
            raw: false,
            value_kind: ValueKind::Any,
            value_choices: vec![],
            call_name: Some(self.append_call_name(chain)),
            leading_args: vec![],
            arg_position: None,
            concat_parts: vec![],
            continuations,
            category: self.message_call_category(chain),
        })
    }

    /// The category of text that is passed to a call that makes an error or a message out of
    /// it, like `user_message::error(...)` or `report_error(...)`, which is `Error`, since the
    /// text is shown somewhere else, like the value of another message.
    fn message_call_category(&self, node: Node<'a>) -> Option<MessageCategory> {
        static MESSAGE_NAME: LazyLock<Regex> =
            LazyLock::new(|| Regex::new(crate::C_MESSAGE_NAME).unwrap());
        let mut curr = node;
        let args = loop {
            let parent = curr.parent()?;
            match parent.kind() {
                "argument_list" => break parent,
                "parenthesized_expression" => curr = parent,
                _ => return None,
            }
        };
        let function = args.parent()?.child_by_field_name("function")?;
        MESSAGE_NAME
            .is_match(&self.source[function.byte_range()])
            .then_some(MessageCategory::Error)
    }

    /// The chains of appends to `receiver` in the statements that always run after `stmt` and
    /// before anything else could change it, in order.  The statements after the end of an `if`
    /// or `switch` always run, whichever branch was taken, but the ones in a loop, a branch,
    /// or after a `return` might not.  The walk ends at anything else that uses the receiver,
    /// like a call of another of its methods or passing it to a function, but not at the use of
    /// one of its fields, like lnav's `retval.al_attrs.emplace_back(...)`.
    fn following_appends(&self, stmt: Node<'a>, receiver: &str) -> Vec<Node<'a>> {
        let mut retval = vec![];
        let mut curr = stmt;
        while let Some(next) = Self::next_statement(curr) {
            curr = next;
            match next.kind() {
                "break_statement" => {
                    // The end of a `case`, so the statements after the `switch` are next.
                    let mut up = next.parent();
                    while let Some(node) = up {
                        match node.kind() {
                            "switch_statement" => break,
                            "for_statement" | "for_range_loop" | "while_statement"
                            | "do_statement" => return retval,
                            _ => up = node.parent(),
                        }
                    }
                    match up {
                        Some(switch) => curr = switch,
                        None => break,
                    }
                }
                "return_statement" | "continue_statement" | "goto_statement"
                | "throw_statement" => break,
                _ => {
                    let chain = next
                        .named_child(0)
                        .filter(|_| next.kind() == "expression_statement")
                        .filter(|expr| self.is_outermost_append(*expr))
                        .filter(|expr| {
                            let (_, root) = self.append_args(*expr);
                            root.kind() == "identifier"
                                && &self.source[root.byte_range()] == receiver
                        });
                    match chain {
                        Some(chain)
                            if !self.uses_receiver(
                                chain.child_by_field_name("arguments"),
                                receiver,
                            ) =>
                        {
                            retval.push(chain)
                        }
                        _ if self.uses_receiver(Some(next), receiver) => break,
                        _ => {}
                    }
                }
            }
        }
        retval
    }

    /// The statement that runs after `node` when it does not jump, which is the next one in its
    /// block, or the one after the `if`, `switch`, or block that the block ends, or None if
    /// that is not known, like at the end of a loop, function, or a `case` that falls through.
    fn next_statement(node: Node<'a>) -> Option<Node<'a>> {
        let mut curr = node;
        loop {
            let parent = curr.parent()?;
            match parent.kind() {
                "compound_statement" | "case_statement" => {
                    let mut next = curr.next_named_sibling();
                    while let Some(sibling) = next.filter(|n| n.kind() == "comment") {
                        next = sibling.next_named_sibling();
                    }
                    match next {
                        // Falling into the next case.
                        Some(next) if next.kind() == "case_statement" => return None,
                        Some(next) => return Some(next),
                        None if parent.kind() == "case_statement" => return None,
                        None => curr = parent,
                    }
                }
                // Leaving a branch, so the other branches are skipped.
                "if_statement" | "else_clause" | "switch_statement" => curr = parent,
                _ => return None,
            }
        }
    }

    /// Check if `node` uses the variable `receiver` in a way that could change its text, which
    /// is anything but using one of its fields.
    fn uses_receiver(&self, node: Option<Node<'a>>, receiver: &str) -> bool {
        let Some(node) = node else {
            return false;
        };
        let mut found = false;
        Self::visit(node, &mut |ident| {
            if found || ident.kind() != "identifier" || &self.source[ident.byte_range()] != receiver
            {
                return;
            }
            let field_access = ident
                .parent()
                .filter(|parent| parent.kind() == "field_expression")
                .filter(|parent| parent.child_by_field_name("argument") == Some(ident))
                .is_some_and(|parent| {
                    !parent.parent().is_some_and(|call| {
                        call.kind() == "call_expression"
                            && call.child_by_field_name("function") == Some(parent)
                    })
                });
            if !field_access {
                found = true;
            }
        });
        found
    }

    pub(crate) fn root_node(&self) -> Node<'_> {
        self.tree.root_node()
    }

    /// Check that a captured message argument looks like a reference to a constant, like
    /// `LOG_STARTING` or `Messages.LOG_STARTING`.  If the next argument is a string-literal,
    /// this argument is a Level or Marker and the literal is the message.
    /// Check if a Java node is the format string of a printf-style call, like the first
    /// argument of `System.out.printf()` or `String.format()`, which use `java.util.Formatter`
    /// conversions instead of the `{}` placeholders of a logger.
    ///
    /// The format comes after a Locale, like `System.out.printf(Locale.ROOT, FORMAT, x)`.  A
    /// call that starts with a Level, like log4j2's `logger.printf(Level.INFO, FORMAT, x)`, is
    /// not one, since its first argument is not a format and its level is not in the format.
    fn is_java_printf_format(&self, arg: Node) -> bool {
        if self.is_printf_wrapper_format(arg) {
            return true;
        }
        let Some(args) = arg.parent().filter(|p| p.kind() == "argument_list") else {
            return false;
        };
        let mut cursor = args.walk();
        let mut named = args
            .named_children(&mut cursor)
            .filter(|node| !node.kind().contains("comment"));
        let Some(mut first) = named.next() else {
            return false;
        };
        // A Level, like `Level.INFO` or `org.apache.logging.log4j.Level.INFO`.
        if first.kind() == "field_access"
            && self.source[first.byte_range()].rsplit('.').nth(1) == Some("Level")
        {
            return false;
        }
        // The same test as `unwrap_message_call()`'s.
        if matches!(
            first.kind(),
            "identifier" | "field_access" | "method_invocation"
        ) && self.source[first.byte_range()]
            .to_ascii_lowercase()
            .contains("locale")
        {
            let Some(next) = named.next() else {
                return false;
            };
            first = next;
        }
        first == arg && self.is_java_printf_name(arg)
    }

    /// Check if a Java node is an argument of a printf-style call: a `printf()` of a
    /// `PrintStream`, `PrintWriter` or `Console`, or the `format()` of `String` or of
    /// `System.out` or `System.err`.  Other `format()` methods use other syntaxes, like
    /// `MessageFormat.format()`, or format a value, like a `DateTimeFormatter`.
    fn is_java_printf_name(&self, arg: Node) -> bool {
        let Some(call) = arg
            .parent()
            .filter(|p| p.kind() == "argument_list")
            .and_then(|args| args.parent())
            .filter(|p| p.kind() == "method_invocation")
        else {
            return false;
        };
        let Some(name) = call.child_by_field_name("name") else {
            return false;
        };
        match &self.source[name.byte_range()] {
            "printf" => true,
            "format" => call.child_by_field_name("object").is_some_and(|object| {
                matches!(
                    &self.source[object.byte_range()],
                    "String" | "java.lang.String" | "System.out" | "System.err"
                )
            }),
            _ => false,
        }
    }

    /// Check if a Java node is the format in a call to one of the `printf_wrappers`.  A call on
    /// another object, like `LOG.info("...")`, is not a call to a method in this file.  The
    /// method is only looked up by name, so its overloads are assumed to be wrappers too.
    fn is_printf_wrapper_format(&self, arg: Node) -> bool {
        let Some(args) = arg.parent().filter(|p| p.kind() == "argument_list") else {
            return false;
        };
        let Some(call) = args.parent().filter(|p| p.kind() == "method_invocation") else {
            return false;
        };
        let name = self.field_text(call, "name");
        let object = self.field_text(call, "object");
        self.printf_wrappers.iter().any(|wrapper| {
            name == Some(&wrapper.name)
                && object.is_none_or(|object| object == "this" || object == wrapper.class)
                && Self::non_comments(args).get(wrapper.format_position) == Some(&arg)
        })
    }

    fn field_text(&self, node: Node, field: &str) -> Option<&str> {
        node.child_by_field_name(field)
            .map(|child| &self.source[child.byte_range()])
    }

    fn non_comments(node: Node) -> Vec<Node> {
        let mut cursor = node.walk();
        node.named_children(&mut cursor)
            .filter(|child| !child.kind().contains("comment"))
            .collect()
    }

    /// Find the Java methods in the file that are printf wrappers, see [`PrintfWrapper`].
    fn find_printf_wrappers(&self) -> Vec<PrintfWrapper> {
        let mut wrappers = vec![];
        Self::visit(self.root_node(), &mut |node| {
            if node.kind() == "method_declaration" {
                wrappers.extend(self.printf_wrapper(node));
            }
        });
        wrappers
    }

    fn printf_wrapper(&self, method: Node) -> Option<PrintfWrapper> {
        let params = Self::non_comments(method.child_by_field_name("parameters")?);
        let [.., format, variadic] = params.as_slice() else {
            return None;
        };
        if variadic.kind() != "spread_parameter"
            || self.field_text(*format, "type") != Some("String")
        {
            return None;
        }
        let format_name = self.field_text(*format, "name")?;
        let variadic_name = Self::non_comments(*variadic)
            .into_iter()
            .find_map(|child| self.field_text(child, "name"))?;
        let class = std::iter::successors(method.parent(), |node| node.parent())
            .find(|node| node.kind().ends_with("_declaration"))?;
        let mut formats = false;
        Self::visit(method.child_by_field_name("body")?, &mut |call| {
            formats |= call.kind() == "method_invocation"
                && self.formats_params(call, format_name, variadic_name);
        });
        formats.then_some(PrintfWrapper {
            name: self.field_text(method, "name")?.to_string(),
            class: self.field_text(class, "name")?.to_string(),
            format_position: params.len() - 2,
        })
    }

    /// Check if a Java call is a printf-style one with the given parameters as the format and
    /// all of its arguments, like `String.format(format, args)` or `format.formatted(args)`.
    fn formats_params(&self, call: Node, format: &str, variadic: &str) -> bool {
        let Some(args) = call.child_by_field_name("arguments") else {
            return false;
        };
        let text = |node: &Node| &self.source[node.byte_range()];
        match Self::non_comments(args).as_slice() {
            [.., first, last] => {
                text(first) == format
                    && text(last) == variadic
                    && self.is_java_printf_format(*first)
            }
            [only] => {
                text(only) == variadic
                    && self.field_text(call, "object") == Some(format)
                    && self.field_text(call, "name") == Some("formatted")
            }
            [] => false,
        }
    }

    fn is_message_ref(&self, node: Node) -> bool {
        let text = &self.source[node.start_byte()..node.end_byte()];
        let name = text.rsplit('.').next().unwrap_or(text).trim();
        let is_constant_name = name.starts_with(|c: char| c.is_ascii_uppercase())
            && name
                .chars()
                .all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_');
        is_constant_name && !self.is_before_message(node)
    }

    /// Check if an argument is followed by one that looks like a message, like the marker in
    /// `log.info(AUDIT, "...")`.
    fn is_before_message(&self, node: Node<'a>) -> bool {
        node.next_named_sibling()
            .is_some_and(|next| self.is_message_like(next))
    }

    /// The pieces of a Java message with the local variables among them replaced by the text
    /// they were set to, like the `msg` in `log.debug(msg + ": " + task)` after
    /// `var msg = String.format("No feeds from %s", label)`.  Without that, a message like this
    /// one has no text of its own and matches anything with a `: ` in it.  Returns None if
    /// there is no such variable.
    fn java_followed_pieces(&self, node: Node<'a>) -> Option<Vec<ConcatPiece<'a>>> {
        if self.source_language != SourceLanguage::Java {
            return None;
        }
        let mut pieces = vec![];
        self.flatten_concat(node, &mut pieces);
        self.follow_java_locals(pieces, 0)
    }

    /// The most variables to go through for the text of one, like the `prefix` in
    /// `var msg = prefix + name`, in Java and Python.
    const MAX_FOLLOWED: usize = 4;

    /// Replace the local variables in `pieces`, see [`Self::java_followed_pieces()`].
    fn follow_java_locals(
        &self,
        pieces: Vec<ConcatPiece<'a>>,
        depth: usize,
    ) -> Option<Vec<ConcatPiece<'a>>> {
        let mut followed = false;
        let mut retval = vec![];
        for piece in pieces {
            let text = match &piece {
                ConcatPiece::Expr(expr) if depth < Self::MAX_FOLLOWED => self
                    .java_local_value(*expr)
                    .and_then(|value| self.java_text_pieces(value, depth + 1)),
                _ => None,
            };
            match text {
                Some(text) => {
                    followed = true;
                    retval.extend(text);
                }
                None => retval.push(piece),
            }
        }
        followed.then_some(retval)
    }

    /// The pieces of the text that a Java variable is set to: a string-literal, a
    /// concatenation, or a `String.format("...", x)` or `"...".formatted(x)`.  Returns None if
    /// none of it is literal text.
    fn java_text_pieces(&self, mut value: Node<'a>, depth: usize) -> Option<Vec<ConcatPiece<'a>>> {
        while value.kind() == "parenthesized_expression" {
            value = value.named_child(0)?;
        }
        if value.kind() == "method_invocation" {
            return self.java_format_pieces(value);
        }
        let mut pieces = vec![];
        let has_text = self.flatten_concat(value, &mut pieces);
        self.follow_java_locals(pieces.clone(), depth)
            .or_else(|| has_text.then_some(pieces))
    }

    /// The pieces of the text made by a Java `String.format("...", x)` or `"...".formatted(x)`.
    fn java_format_pieces(&self, call: Node<'a>) -> Option<Vec<ConcatPiece<'a>>> {
        let name = &self.source[call.child_by_field_name("name")?.byte_range()];
        let (format, mut next) = if name == "formatted" {
            let arguments = call.child_by_field_name("arguments")?;
            (
                call.child_by_field_name("object")?,
                arguments.named_child(0),
            )
        } else {
            let wrapped = self
                .unwrap_message_call(call)
                .filter(|wrapped| wrapped.printf)?;
            (wrapped.literal, wrapped.args_anchor.next_named_sibling())
        };
        let mut values = vec![];
        while let Some(value) = next {
            if !value.kind().contains("comment") {
                values.push(value);
            }
            next = value.next_named_sibling();
        }
        let (pattern, args) = printf_to_placeholders(&self.java_literal_value(format)?);
        // Any other brace is escaped, so these are only the conversions.
        let mut texts = pattern.split("{}");
        let mut pieces = vec![ConcatPiece::Literal(Cow::Owned(texts.next()?.to_string()))];
        for (text, (arg, _)) in texts.zip(args) {
            let FormatArgument::Positional(index) = arg else {
                return None;
            };
            pieces.push(ConcatPiece::Expr(*values.get(index)?));
            pieces.push(ConcatPiece::Literal(Cow::Owned(text.to_string())));
        }
        Some(pieces)
    }

    /// What a Java local variable is set to where it is declared, if that is the only place.
    fn java_local_value(&self, var: Node<'a>) -> Option<Node<'a>> {
        if var.kind() != "identifier" {
            return None;
        }
        let name = &self.source[var.byte_range()];
        let mut curr = var;
        while let Some(parent) = curr.parent().filter(|parent| parent.kind() != "class_body") {
            let mut prev = curr.prev_named_sibling();
            while let Some(node) = prev {
                if node.kind() == "local_variable_declaration" {
                    let mut cursor = node.walk();
                    let declarator = node
                        .children_by_field_name("declarator", &mut cursor)
                        .find(|declarator| self.field_text(*declarator, "name") == Some(name));
                    if let Some(declarator) = declarator {
                        let mut assigned = false;
                        Self::visit(parent, &mut |node| {
                            assigned |= node.kind() == "assignment_expression"
                                && self.field_text(node, "left") == Some(name);
                        });
                        return declarator
                            .child_by_field_name("value")
                            .filter(|_| !assigned);
                    }
                }
                prev = node.prev_named_sibling();
            }
            curr = parent;
        }
        None
    }

    /// The pattern, its arguments, and, if any of them could be a constant, the pieces, for the
    /// message in [`Self::java_followed_pieces()`].
    fn java_followed_pattern(
        &self,
        pieces: Vec<ConcatPiece<'a>>,
    ) -> (Option<String>, Vec<Arg>, Vec<ConcatPart>) {
        let parts = self.concat_parts(pieces);
        let (pattern, args) = concat_parts_pattern(self.source_language, &parts);
        (Some(pattern), args, Self::with_constant(parts))
    }

    /// The pieces of a Java `MessageFormat` pattern without its quotes, or None if it does not
    /// have any.  `followed` is from [`Self::java_followed_pieces()`].
    fn unquoted_pieces(
        &self,
        node: Node<'a>,
        followed: Option<&[ConcatPiece<'a>]>,
    ) -> Option<Vec<ConcatPiece<'a>>> {
        let mut pieces = followed.map(<[_]>::to_vec).unwrap_or_else(|| {
            let mut pieces = vec![];
            self.flatten_concat(node, &mut pieces);
            pieces
        });
        let mut found = false;
        let mut quoted = false;
        for piece in &mut pieces {
            if let ConcatPiece::Literal(text) = piece {
                found |= text.contains('\'');
                *text = Cow::Owned(unquote_message_format(text, &mut quoted));
            }
        }
        found.then_some(pieces)
    }

    /// Get the value of a Java string-literal or concatenation of string-literals, like the
    /// initializer for `static final String MSG = "abc " + "def";`.
    pub(crate) fn java_literal_value(&self, node: Node<'a>) -> Option<String> {
        let mut pieces = Vec::new();
        self.flatten_concat(node, &mut pieces);
        let mut retval = String::new();
        for piece in pieces {
            match piece {
                ConcatPiece::Literal(text) => retval.push_str(&text),
                ConcatPiece::Expr(_) => return None,
            }
        }
        Some(retval)
    }

    /// Join the pieces of a C or C++ concatenated string, like `"abc " "def"`, into the
    /// contents of a single string-literal.  A macro whose value is unknown, like the
    /// `ANSI_NORM` in `"%d" ANSI_NORM " rows"`, matches any text.  So does each side of a
    /// macro call, like `ANSI_BOLD("%d")`, which `rewrite_literal_macro_calls()` made parsable.
    /// If there are any macros, the returned arguments list every placeholder in order, with
    /// the macros as named arguments so that they do not use up the arguments of the call.
    /// Returns None if a piece cannot be resolved, like a function call.
    fn concatenated_pattern(&self, node: Node) -> Option<(String, Vec<Arg>)> {
        // The placeholder used for a macro, and where they are in the pattern.
        const MACRO_PLACEHOLDER: &str = "%s";
        let mut macros: Vec<(usize, &str)> = Vec::new();
        let mut pattern = String::new();
        let mut cursor = node.walk();
        let mut pieces: Vec<Node> = vec![];
        if let Some(prefix) = Self::concat_error_prefix(node) {
            let mut prefix_cursor = prefix.walk();
            pieces.extend(prefix.named_children(&mut prefix_cursor));
        }
        pieces.extend(node.named_children(&mut cursor));
        // The name of the macro call whose argument is the next piece.
        let mut call_name = None;
        for piece in pieces {
            let text = &self.source[piece.start_byte()..piece.end_byte()];
            // The C++ grammar wraps a macro that follows a string-literal in an ERROR node.
            let kind = match piece.kind() {
                "ERROR" if is_identifier(text) => "identifier",
                kind => kind,
            };
            match kind {
                "string_literal" => {
                    // Skip any prefix, like L or u8, and the quotes.
                    let start = text.find('"')? + 1;
                    let end = text.rfind('"')?;
                    pattern.push_str(text.get(start..end)?);
                    // Part of the argument of a macro call, which can be several adjacent
                    // string-literals, like `ANSI_BOLD("abc" "def")`.  The call ends after the
                    // last one.  If anything else follows, the call was not rewritten, and the
                    // next piece ends the pattern below.
                    let call_ends = self.source[piece.end_byte()..]
                        .trim_start()
                        .starts_with(')');
                    if let Some(name) = call_name.filter(|_| call_ends) {
                        call_name = None;
                        macros.push((pattern.len(), name));
                        pattern.push_str(MACRO_PLACEHOLDER);
                    }
                }
                // The <cinttypes> macros, like "%" PRIu64, finish a conversion specification.
                "identifier" if call_name.is_none() && is_inttypes_macro(text) => {
                    pattern.push('d');
                }
                // Other macros can too, like "%" G_GINT64_FORMAT, but their type is unknown.
                "identifier" if call_name.is_none() && ends_in_open_conversion(&pattern) => {
                    pattern.push('s');
                }
                // A Linux kernel level in front of the message, like `printk(KERN_INFO "...")`,
                // is taken out by printk(), so it prints nothing.  As a placeholder, it would
                // match any text in front of the message, like the timestamp from dmesg.
                "identifier"
                    if call_name.is_none()
                        && pattern.is_empty()
                        && wrappers::is_kernel_log_level(text) => {}
                "identifier" if call_name.is_none() => {
                    if self.source[piece.end_byte()..]
                        .trim_start()
                        .starts_with('(')
                    {
                        call_name = Some(text);
                    }
                    macros.push((pattern.len(), text));
                    pattern.push_str(MACRO_PLACEHOLDER);
                }
                _ => return None,
            }
        }
        if call_name.is_some() {
            // A macro call at the end that was not rewritten, like `"x" A("y", "z")`.
            return None;
        }
        if macros.is_empty() {
            // The placeholders will be found when building the matcher.
            return Some((pattern, vec![]));
        }
        let language = self.source_language;
        let mut counter = ArgCounter::default();
        let mut args = Vec::new();
        for cap in language
            .placeholder_regex_for(&pattern)
            .captures_iter(&pattern)
        {
            let start = cap.get(0).unwrap().start();
            if let Some((_, name)) = macros.iter().find(|(offset, _)| *offset == start) {
                args.push((FormatArgument::Named(name.to_string()), ValueKind::Any));
                continue;
            }
            if let Substitution::Value(arg) = counter.substitution(language, &cap) {
                args.push((arg, ValueKind::Any));
            }
        }
        let named = args
            .iter()
            .filter(|(arg, _)| matches!(arg, FormatArgument::Named(_)))
            .count();
        // A macro that was swallowed by a conversion would match its placeholder as text.
        (named >= macros.len()).then_some((pattern, args))
    }

    /// The C++ grammar cannot parse a concatenation where a macro follows the first
    /// string-literal, like `"unknown " SOME_MACRO " text"`, so it wraps the leading
    /// string-literals in an ERROR node just before the rest of the concatenation.  Returns
    /// that node, if there is one.
    pub(crate) fn concat_error_prefix(node: Node) -> Option<Node> {
        if node.kind() != "concatenated_string" {
            return None;
        }
        let prefix = node.prev_sibling().filter(|prev| prev.is_error())?;
        let mut cursor = prefix.walk();
        let only_literals = prefix.child_count() > 0
            && prefix
                .children(&mut cursor)
                .all(|piece| piece.kind() == "string_literal");
        only_literals.then_some(prefix)
    }

    /// If a concatenation ends with a macro call that `rewrite_literal_macro_calls()` made
    /// parsable, like `"x " ANSI_BOLD("%d")`, returns the offset of the call's `)`, which the
    /// tree does not include.  Only spaces are expected before it, like in the rewrite.
    fn trailing_macro_call_paren(&self, node: Node) -> Option<usize> {
        if node.kind() != "concatenated_string" {
            return None;
        }
        let literal = node.named_child(node.named_child_count().checked_sub(1)?)?;
        // The argument can be several adjacent string-literals, like `A("abc" "def")`.
        let mut first = literal;
        while let Some(prev) = first.prev_named_sibling().filter(|prev| {
            prev.kind() == "string_literal"
                && self.source[prev.end_byte()..first.start_byte()]
                    .trim()
                    .is_empty()
        }) {
            first = prev;
        }
        let name = first.prev_named_sibling()?;
        let after_name = &self.source[name.end_byte()..first.start_byte()];
        let after_literal = &self.source[literal.end_byte()..];
        let spaces = after_literal.len() - after_literal.trim_start_matches(' ').len();
        (literal.kind() == "string_literal"
            && matches!(name.kind(), "identifier" | "ERROR")
            && after_name.trim() == "("
            && after_literal[spaces..].starts_with(')'))
        .then(|| literal.end_byte() + spaces)
    }

    /// Check if a Python log message is followed by positional arguments.  The `logging` module
    /// only applies %-formatting to the message when there are arguments, and the `%` operator
    /// always has an argument.
    fn has_python_format_args(message: Node) -> bool {
        let mut next = message.next_named_sibling();
        while let Some(node) = next {
            if !matches!(
                node.kind(),
                "keyword_argument" | "dictionary_splat" | "comment"
            ) {
                return true;
            }
            next = node.next_named_sibling();
        }
        false
    }

    /// Convert a Python string, or adjacent strings like `"abc " f"{x}"`, into the contents of a
    /// single non-raw string-literal.  Interpolations are replaced with placeholders and, if
    /// there are any, the returned arguments list every placeholder in order.  If there are no
    /// `format_args`, a `%` in the string is literal text.
    fn python_pattern(&self, node: Node, format_args: bool) -> (String, Vec<Arg>) {
        let (pattern, mut args, interpolated) = self.python_template(node, format_args);
        if !interpolated {
            // The placeholders will be found when building the matcher.
            args.clear();
        }
        (pattern, args)
    }

    /// Convert a Python string into a pattern and the arguments for all of its placeholders.
    /// Also returns whether the string has any interpolations.
    fn python_template(&self, node: Node, format_args: bool) -> (String, Vec<Arg>, bool) {
        let mut pattern = String::new();
        let mut args = Vec::new();
        let mut counter = ArgCounter::default();
        let mut interpolated = false;
        let mut cursor = node.walk();
        let strings: Vec<Node> = if node.kind() == "concatenated_string" {
            node.named_children(&mut cursor)
                .filter(|n| n.kind() == "string")
                .collect()
        } else {
            vec![node]
        };
        for string in strings {
            let mut raw = false;
            let mut fstring = false;
            let mut string_cursor = string.walk();
            for string_child in string.children(&mut string_cursor) {
                let text = &self.source[string_child.start_byte()..string_child.end_byte()];
                match string_child.kind() {
                    "string_start" => {
                        let prefix = text.trim_end_matches(['"', '\'']).to_ascii_lowercase();
                        raw = prefix.contains('r');
                        fstring = prefix.contains('f');
                    }
                    "string_content" => {
                        let mut content = String::new();
                        let mut last_end = string_child.start_byte();
                        let mut content_cursor = string_child.walk();
                        for esc in string_child.children(&mut content_cursor) {
                            if fstring && esc.kind() == "escape_interpolation" {
                                // A "{{" or "}}" in an f-string is a single brace.
                                content.push_str(&self.source[last_end..esc.start_byte()]);
                                content
                                    .push_str(&self.source[esc.start_byte()..esc.start_byte() + 1]);
                                last_end = esc.end_byte();
                            }
                        }
                        content.push_str(&self.source[last_end..string_child.end_byte()]);
                        if raw {
                            // The pieces are combined into a single non-raw string, so the
                            // backslashes in a raw string need to be escaped.
                            content = content.replace('\\', "\\\\");
                        }
                        if format_args {
                            for cap in self
                                .source_language
                                .get_placeholder_regex()
                                .captures_iter(&content)
                            {
                                if let Substitution::Value(arg) =
                                    counter.substitution(self.source_language, &cap)
                                {
                                    args.push((arg, ValueKind::Any));
                                }
                            }
                        } else {
                            content = content.replace('%', "%%");
                        }
                        pattern.push_str(&content);
                    }
                    "interpolation" => {
                        // Swap in a Python placeholder for the interpolation expression.  The
                        // kind of value comes from the format spec, if there is one, and
                        // otherwise from the expression.
                        pattern.push_str("%s");
                        interpolated = true;
                        let mut spec_cursor = string_child.walk();
                        let spec_kind = string_child
                            .children(&mut spec_cursor)
                            .find(|node| node.kind() == "format_specifier")
                            .map_or(ValueKind::Any, |spec| {
                                let spec = &self.source[spec.byte_range()];
                                ValueKind::from_format_spec(spec.strip_prefix(':').unwrap_or(spec))
                            });
                        if let Some(expr) = string_child.child_by_field_name("expression") {
                            let kind = match spec_kind {
                                ValueKind::Any => self.value_kind(expr),
                                _ => spec_kind,
                            };
                            args.push((
                                FormatArgument::Named(normalize_expr(
                                    &self.source[expr.start_byte()..expr.end_byte()],
                                )),
                                kind,
                            ));
                        }
                    }
                    _ => {}
                }
            }
        }
        (pattern, args, interpolated)
    }

    /// Convert a Python message that is formatted before being logged into a pattern, like
    /// `"user %s" % name`, `"user " + name`, or `"user {}".format(name)`.  The expressions
    /// are the arguments of the placeholders.  Returns None for anything else, like arithmetic.
    fn python_expr_pattern(&self, node: Node, format_args: bool) -> Option<(String, Vec<Arg>)> {
        self.python_followed_pattern(node, format_args, 0)
    }

    /// [`Self::python_expr_pattern()`] for the value of a variable that was found by following
    /// `depth` of them, see [`Self::MAX_FOLLOWED`].
    fn python_followed_pattern(
        &self,
        node: Node,
        format_args: bool,
        depth: usize,
    ) -> Option<(String, Vec<Arg>)> {
        match node.kind() {
            "binary_operator" => match node.child_by_field_name("operator")?.kind() {
                "%" => self.python_percent_pattern(node, format_args),
                "+" => self.python_concat_pattern(node, format_args, depth),
                _ => None,
            },
            "call" => self.python_format_pattern(node, format_args),
            _ => None,
        }
    }

    fn is_python_string(node: Node) -> bool {
        matches!(node.kind(), "string" | "concatenated_string")
    }

    /// Convert `"user %s has %d items" % (name, count)` into a pattern.  If the logging call
    /// has its own `format_args`, the result is formatted again, so a `%%` would become a
    /// placeholder.  That is not supported.
    fn python_percent_pattern(&self, node: Node, format_args: bool) -> Option<(String, Vec<Arg>)> {
        let left = node.child_by_field_name("left")?;
        let right = node.child_by_field_name("right")?;
        self.python_percent_parts(left, right, format_args)
    }

    /// [`Self::python_percent_pattern`] for the string on the `left` of the `%` and the
    /// values on the `right`.  The string can be from somewhere else, like the assignment to
    /// the variable in `msg % (name, count)`.
    fn python_percent_parts(
        &self,
        left: Node,
        right: Node,
        format_args: bool,
    ) -> Option<(String, Vec<Arg>)> {
        let right = Self::unparenthesize(right);
        let left_text = &self.source[left.byte_range()];
        if !Self::is_python_string(left) || (format_args && left_text.contains("%%")) {
            return None;
        }
        let (pattern, placeholders, interpolated) = self.python_template(left, true);
        if interpolated {
            return None;
        }
        if pattern.contains("%(") {
            // Python does not allow mixing mapping keys with other placeholders.
            if !placeholders.is_empty() {
                return None;
            }
            return self.python_mapping_pattern(&pattern, right);
        }
        let values: Vec<Node> = if right.kind() == "tuple" {
            let mut cursor = right.walk();
            right
                .named_children(&mut cursor)
                .filter(|n| n.kind() != "comment")
                .collect()
        } else {
            vec![right]
        };
        if values
            .iter()
            .any(|v| matches!(v.kind(), "dictionary" | "list_splat"))
        {
            return None;
        }
        // A single value for several placeholders is a tuple, like `"(%s, %s)" % pair`.
        let tuple_var = (values.len() == 1 && right.kind() != "tuple" && placeholders.len() > 1)
            .then(|| self.source[right.byte_range()].trim());
        let mut next = 0;
        let mut args = Vec::new();
        for (arg, _) in placeholders {
            let index = match arg {
                FormatArgument::Placeholder => {
                    next += 1;
                    next - 1
                }
                FormatArgument::Positional(index) => index,
                FormatArgument::Named(_) => return None,
            };
            if let Some(var) = tuple_var {
                args.push((
                    FormatArgument::Named(format!("{var}[{index}]")),
                    ValueKind::Any,
                ));
                continue;
            }
            let value = values.get(index)?;
            args.push((self.python_arg(*value), self.value_kind(*value)));
        }
        Some((pattern, args))
    }

    /// Convert the mapping keys of a `%` format, like `"%(user)s has %(count)d items" % info`,
    /// into placeholders.  The argument for a key is the value in a dictionary literal, the
    /// variable itself for `locals()` or `vars()`, and otherwise the subscript of the mapping,
    /// like `info['user']`.
    fn python_mapping_pattern(&self, template: &str, mapping: Node) -> Option<(String, Vec<Arg>)> {
        static KEY_REGEX: LazyLock<Regex> = LazyLock::new(|| {
            Regex::new(r"%%|%\(([^)]*)\)([-+ #0]*(?:\d+)?(?:\.\d+)?[hlL]?[diouxXeEfFgGcrsa])|%")
                .unwrap()
        });
        let mapping_text = self.source[mapping.byte_range()].trim();
        let mut entries: Vec<(String, Node)> = vec![];
        if mapping.kind() == "dictionary" {
            let mut cursor = mapping.walk();
            for entry in mapping.named_children(&mut cursor) {
                match entry.kind() {
                    "comment" => {}
                    "pair" => {
                        let key = entry.child_by_field_name("key")?;
                        if key.kind() != "string" {
                            return None;
                        }
                        let (key, _, interpolated) = self.python_template(key, false);
                        if interpolated {
                            return None;
                        }
                        entries.push((key.replace("%%", "%"), entry.child_by_field_name("value")?));
                    }
                    // A splat, like `{**base, 'x': 1}`, could hold any key.
                    _ => return None,
                }
            }
        } else if !matches!(
            mapping.kind(),
            "identifier" | "attribute" | "subscript" | "call"
        ) {
            // Something that is not a mapping, like a tuple.
            return None;
        }
        let is_scope = matches!(mapping_text, "locals()" | "vars()" | "globals()");
        let mut pattern = String::new();
        let mut args = Vec::new();
        let mut last_end = 0;
        for cap in KEY_REGEX.captures_iter(template) {
            let whole = cap.get(0).unwrap();
            pattern.push_str(&template[last_end..whole.start()]);
            last_end = whole.end();
            let (Some(key), Some(spec)) = (cap.get(1), cap.get(2)) else {
                if whole.as_str() == "%%" {
                    pattern.push_str("%%");
                    continue;
                }
                // A `%` that is not a valid mapping placeholder is an error at runtime.
                return None;
            };
            let key = key.as_str();
            let spec = spec.as_str();
            pattern.push('%');
            pattern.push_str(spec);
            let conversion = spec.chars().last().unwrap_or('s');
            let arg = if mapping.kind() == "dictionary" {
                let value = entries.iter().find(|(name, _)| name == key)?.1;
                let kind = if matches!(conversion, 's' | 'r' | 'a') {
                    self.value_kind(value)
                } else {
                    ValueKind::Any
                };
                (self.python_arg(value), kind)
            } else if is_scope {
                (FormatArgument::Named(key.to_string()), ValueKind::Any)
            } else {
                let quoted = if key.contains('\'') {
                    format!("\"{key}\"")
                } else {
                    format!("'{key}'")
                };
                (
                    FormatArgument::Named(format!("{mapping_text}[{quoted}]")),
                    ValueKind::Any,
                )
            };
            args.push(arg);
        }
        pattern.push_str(&template[last_end..]);
        Some((pattern, args))
    }

    /// What a Python local variable is set to when `var` reads it, like the `msg` in
    /// `log.error(msg + ": %s", x)` after `msg = "limit is %d" % limit`.  This is the closest
    /// assignment in front of it that always runs, so a variable that is set again in each `if`
    /// can be followed.  Returns None if some code in between only sets it sometimes.
    fn python_local_value<'t>(&self, var: Node<'t>) -> Option<Node<'t>> {
        if var.kind() != "identifier" {
            return None;
        }
        let name = &self.source[var.byte_range()];
        let sets_var = |node: Node| {
            let mut found = false;
            Self::visit(node, &mut |node| {
                found |= node.kind() == "identifier"
                    && &self.source[node.byte_range()] == name
                    && self.is_python_target(node);
            });
            found
        };
        let mut curr = var;
        while let Some(parent) = curr.parent() {
            if matches!(
                parent.kind(),
                "function_definition" | "lambda" | "class_definition"
            ) {
                return None;
            }
            let mut prev = curr.prev_named_sibling();
            while let Some(node) = prev {
                let assignment = node
                    .named_child(0)
                    .filter(|_| node.kind() == "expression_statement")
                    .filter(|child| {
                        child.kind() == "assignment"
                            && self.field_text(*child, "left") == Some(name)
                    });
                if let Some(assignment) = assignment {
                    return assignment.child_by_field_name("right");
                }
                if sets_var(node) {
                    return None;
                }
                prev = node.prev_named_sibling();
            }
            // The rest of a loop's body can set it for the next time around.
            if matches!(parent.kind(), "for_statement" | "while_statement") && sets_var(parent) {
                return None;
            }
            curr = parent;
        }
        None
    }

    /// Check if a Python name is being set, by an assignment, a loop, `with ... as`, etc.
    fn is_python_target(&self, node: Node) -> bool {
        let mut curr = node;
        while let Some(parent) = curr.parent() {
            match parent.kind() {
                "assignment" | "augmented_assignment" | "for_statement" | "for_in_clause" => {
                    return parent.child_by_field_name("left") == Some(curr);
                }
                "named_expression" => return parent.child_by_field_name("name") == Some(curr),
                "as_pattern_target" | "delete_statement" | "global_statement"
                | "nonlocal_statement" => return true,
                // The names in `a, (b, *c) = ...`.
                "pattern_list" | "tuple_pattern" | "list_pattern" | "list_splat_pattern" => {
                    curr = parent;
                }
                _ => return false,
            }
        }
        false
    }

    /// Convert `"user " + name + " logged in"` into a pattern.  A local variable that is set to
    /// a message, see [`Self::python_local_value()`], is replaced by it.
    fn python_concat_pattern(
        &self,
        node: Node,
        format_args: bool,
        depth: usize,
    ) -> Option<(String, Vec<Arg>)> {
        let mut pattern = String::new();
        let mut args = Vec::new();
        let mut has_text = false;
        let mut interpolated = false;
        // The operands are popped from left to right.
        let mut pending = vec![node];
        while let Some(curr) = pending.pop() {
            let is_plus = curr.kind() == "binary_operator"
                && curr
                    .child_by_field_name("operator")
                    .is_some_and(|op| op.kind() == "+");
            if is_plus {
                pending.push(curr.child_by_field_name("right")?);
                pending.push(curr.child_by_field_name("left")?);
                continue;
            }
            // The pattern of a string, or of something formatted, like the `"b %s" % x` in
            // `"a " + "b %s" % x`, and whether it has any formatting.
            let text_pattern = |operand: Node, depth: usize| {
                if Self::is_python_string(operand) {
                    Some(self.python_template(operand, format_args))
                } else {
                    self.python_followed_pattern(operand, format_args, depth)
                        .map(|(piece, piece_args)| (piece, piece_args, true))
                }
            };
            // The value's pattern is only made once, since it can have variables to follow too.
            let followed = (depth < Self::MAX_FOLLOWED)
                .then(|| self.python_local_value(curr))
                .flatten()
                .and_then(|value| text_pattern(Self::unparenthesize(value), depth + 1));
            has_text |= followed.is_some() || Self::is_python_string(curr);
            if let Some((piece, piece_args, piece_interpolated)) =
                followed.or_else(|| text_pattern(curr, depth))
            {
                pattern.push_str(&piece);
                args.extend(piece_args);
                interpolated |= piece_interpolated;
            } else {
                pattern.push_str("%s");
                args.push((self.python_arg(curr), self.value_kind(curr)));
                interpolated = true;
            }
        }
        if !has_text {
            return None;
        }
        if !interpolated {
            args.clear();
        }
        Some((pattern, args))
    }

    /// Convert `"user {} has {count} items".format(name, count=n)` into a pattern.
    fn python_format_pattern(&self, node: Node, format_args: bool) -> Option<(String, Vec<Arg>)> {
        let function = node.child_by_field_name("function")?;
        let string = function.child_by_field_name("object")?;
        let method = function.child_by_field_name("attribute")?;
        if &self.source[method.byte_range()] != "format" {
            return None;
        }
        self.python_format_parts(string, node.child_by_field_name("arguments")?, format_args)
    }

    /// [`Self::python_format_pattern`] for the `string` that `format()` is called on and the
    /// `arguments` of the call.  The string can be from somewhere else, like the assignment to
    /// the variable in `msg.format(name)`.
    fn python_format_parts(
        &self,
        string: Node,
        arguments: Node,
        format_args: bool,
    ) -> Option<(String, Vec<Arg>)> {
        // Backslash escapes are skipped so the braces in a `\N{NAME}` are not a field.
        static FIELD_REGEX: LazyLock<Regex> =
            LazyLock::new(|| Regex::new(r"\\N\{[^{}]*\}|\\.|\{\{|\}\}|\{([^{}]*)\}|[{}]").unwrap());
        if !Self::is_python_string(string) {
            return None;
        }
        let (text, placeholders, interpolated) = self.python_template(string, format_args);
        if interpolated || (format_args && !placeholders.is_empty()) {
            return None;
        }
        let mut positional = vec![];
        let mut keywords = vec![];
        let mut cursor = arguments.walk();
        for arg in arguments.named_children(&mut cursor) {
            match arg.kind() {
                "comment" => {}
                "keyword_argument" => {
                    let name = arg.child_by_field_name("name")?;
                    keywords.push((
                        &self.source[name.byte_range()],
                        arg.child_by_field_name("value")?,
                    ));
                }
                "list_splat" | "dictionary_splat" => return None,
                _ => positional.push(arg),
            }
        }
        let mut pattern = String::new();
        let mut args = Vec::new();
        let mut next = 0;
        let mut last_end = 0;
        for cap in FIELD_REGEX.captures_iter(&text) {
            let whole = cap.get(0).unwrap();
            pattern.push_str(&text[last_end..whole.start()]);
            last_end = whole.end();
            let Some(field) = cap.get(1) else {
                match whole.as_str() {
                    "{{" => pattern.push('{'),
                    "}}" => pattern.push('}'),
                    // A lone brace is a nested format spec or an error.
                    "{" | "}" => return None,
                    escape => pattern.push_str(escape),
                }
                continue;
            };
            // Split off the conversion and format spec, like the `!r` and `:>10` in `{0!r:>10}`.
            let field = field.as_str();
            let (field, spec) = field.split_once(':').unwrap_or((field, ""));
            let (field, conversion) = field
                .split_once('!')
                .map_or((field, false), |(f, _)| (f, true));
            let split = field.find(['.', '[']).unwrap_or(field.len());
            let (name, rest) = field.split_at(split);
            let value = if name.is_empty() {
                next += 1;
                positional.get(next - 1).copied()
            } else if let Ok(index) = name.parse::<usize>() {
                positional.get(index).copied()
            } else {
                keywords.iter().find(|(kw, _)| *kw == name).map(|(_, v)| *v)
            }?;
            pattern.push_str("%s");
            let FormatArgument::Named(base) = self.python_arg(value) else {
                unreachable!()
            };
            let expr = format!("{base}{}", Self::python_field_accessors(rest));
            // The spec decides how the value is printed, like `{:x}` for an integer, and a
            // conversion like `!r` prints its repr().
            let kind = if conversion {
                ValueKind::Any
            } else if !spec.is_empty() {
                ValueKind::from_format_spec(spec)
            } else if !rest.is_empty() {
                ValueKind::Any
            } else {
                self.value_kind(value)
            };
            args.push((FormatArgument::Named(expr), kind));
        }
        pattern.push_str(&text[last_end..]);
        Some((pattern, args))
    }

    fn python_arg(&self, node: Node) -> FormatArgument {
        let node = Self::unparenthesize(node);
        FormatArgument::Named(normalize_expr(&self.source[node.byte_range()]))
    }

    /// The messages in the argument of a call that wraps them: the branches of a conditional,
    /// like `ok ? "started {}" : "failed {}"`, or, in Python, the one in its own parentheses,
    /// like `("a long " "message")`.  The branches that are not text, like a variable, are left
    /// out.  Returns `None` if `arg` is not one of these.
    fn wrapped_messages(&self, arg: Node<'a>) -> Option<Vec<Node<'a>>> {
        if !Self::is_conditional(arg) && arg.kind() != "parenthesized_expression" {
            return None;
        }
        let mut messages = vec![];
        self.add_branch_messages(arg, &mut messages);
        Some(messages)
    }

    /// Whether a Python call, given the arguments before the message, logs it or makes an
    /// exception with it.
    fn is_python_logging(call_name: Option<&str>, leading_args: &[String]) -> bool {
        Self::has_level(call_name, leading_args)
            || call_name.is_some_and(MessageCategory::is_exception_call)
    }

    fn is_conditional(node: Node) -> bool {
        matches!(
            node.kind(),
            // Java, then C, C++, and Python, and then Kotlin
            "ternary_expression" | "conditional_expression" | "if_expression"
        )
    }

    fn add_branch_messages(&self, node: Node<'a>, messages: &mut Vec<Node<'a>>) {
        let node = Self::unparenthesize(node);
        if Self::is_conditional(node) {
            let children = Self::non_comments(node);
            let branches = if self.source_language == SourceLanguage::Python {
                // `consequence if condition else alternative`, without field names.
                children.into_iter().step_by(2).collect()
            } else {
                let condition = node.child_by_field_name("condition");
                children
                    .into_iter()
                    .filter(|child| Some(*child) != condition)
                    .collect::<Vec<_>>()
            };
            for branch in branches {
                self.add_branch_messages(branch, messages);
            }
            return;
        }
        if node.kind() == "block" {
            // The branch of a Kotlin `if`, which has the value of the last expression.
            if let Some(last) = Self::non_comments(node).last() {
                self.add_branch_messages(*last, messages);
            }
            return;
        }
        let is_message = match node.kind() {
            "string" | "string_literal" | "concatenated_string" => true,
            "raw_string_literal" | "user_defined_literal" => {
                self.source_language == SourceLanguage::Cpp
            }
            "binary_expression" => self.source_language != SourceLanguage::C,
            "binary_operator" | "call" => self.source_language == SourceLanguage::Python,
            _ => false,
        };
        if is_message {
            messages.push(node);
        }
    }

    /// Strip the parentheses around an expression, like `(x)`.
    fn unparenthesize(mut node: Node) -> Node {
        while node.kind() == "parenthesized_expression" {
            let mut cursor = node.walk();
            let Some(inner) = node
                .named_children(&mut cursor)
                .find(|n| n.kind() != "comment")
            else {
                break;
            };
            node = inner;
        }
        node
    }

    /// Convert the accessors of a `str.format()` field, like the `.name[key][0]` in
    /// `{0.name[key][0]}`, into Python.  An index that is not a number is a string key.
    fn python_field_accessors(accessors: &str) -> String {
        let mut retval = String::new();
        let mut rest = accessors;
        while let Some(start) = rest.find('[') {
            let Some(len) = rest[start..].find(']') else {
                break;
            };
            let key = &rest[start + 1..start + len];
            retval.push_str(&rest[..=start]);
            if key.parse::<usize>().is_ok() {
                retval.push_str(key);
            } else {
                retval.push_str(&format!("'{key}'"));
            }
            retval.push(']');
            rest = &rest[start + len + 1..];
        }
        retval.push_str(rest);
        retval
    }

    /// Convert a Kotlin string-literal, like `"Hello $name, {}"`, into the contents of a single
    /// string-literal with SLF4J placeholders.  Templates are replaced with placeholders and, if
    /// there are any, the returned arguments list every placeholder in order.  Returns None for
    /// raw strings since they are usually trimmed with `trimIndent()`.
    fn kotlin_pattern(&self, node: Node) -> Option<(String, Vec<Arg>)> {
        let (pattern, mut args, interpolated) = self.kotlin_template(node)?;
        if !interpolated {
            // The placeholders will be found when building the matcher.
            args.clear();
        }
        Some((pattern, args))
    }

    /// Convert a Kotlin string-literal into a pattern and the arguments for all of its
    /// placeholders.  Also returns whether the string has any templates.
    fn kotlin_template(&self, node: Node) -> Option<(String, Vec<Arg>, bool)> {
        static TEMPLATE_REGEX: LazyLock<Regex> =
            LazyLock::new(|| Regex::new(r#"\$([a-zA-Z_][a-zA-Z0-9_]*)|\{[^{}]*}"#).unwrap());

        if self.source[node.byte_range()].starts_with("\"\"\"") {
            return None;
        }
        let mut pattern = String::new();
        let mut args = Vec::new();
        let mut interpolated = false;
        // The grammar splits the text of a `$name` template from the name, so the adjacent
        // pieces of content are joined before looking for templates.
        let mut content = String::new();
        let flush = |content: &mut String,
                     pattern: &mut String,
                     args: &mut Vec<Arg>,
                     interpolated: &mut bool| {
            let mut last_end = 0;
            for cap in TEMPLATE_REGEX.captures_iter(content) {
                let whole = cap.get(0).unwrap();
                pattern.push_str(&content[last_end..whole.start()]);
                match cap.get(1) {
                    Some(name) => {
                        pattern.push_str("{}");
                        args.push((
                            FormatArgument::Named(name.as_str().to_string()),
                            ValueKind::Any,
                        ));
                        *interpolated = true;
                    }
                    None => {
                        pattern.push_str(whole.as_str());
                        args.push((FormatArgument::Placeholder, ValueKind::Any));
                    }
                }
                last_end = whole.end();
            }
            pattern.push_str(&content[last_end..]);
            content.clear();
        };
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            let text = &self.source[child.byte_range()];
            match child.kind() {
                "string_content" => content.push_str(text),
                "escape_sequence" => {
                    flush(&mut content, &mut pattern, &mut args, &mut interpolated);
                    // The escapes are decoded when building the matcher.
                    pattern.push_str(text);
                }
                "interpolation" => {
                    flush(&mut content, &mut pattern, &mut args, &mut interpolated);
                    pattern.push_str("{}");
                    interpolated = true;
                    let expr = child.named_child(0).unwrap_or(child);
                    args.push((
                        FormatArgument::Named(self.normalized_text(expr)),
                        self.value_kind(expr),
                    ));
                }
                _ => {}
            }
        }
        flush(&mut content, &mut pattern, &mut args, &mut interpolated);
        Some((pattern, args, interpolated))
    }

    /// Convert a Kotlin string concatenation, like `"count=$count " + "size=" + size`, into
    /// the contents of a single string-literal.  Kotlin has no `+` that takes a number on the
    /// left and a string on the right, so a concatenation always starts with a string.
    /// Returns None if the expression is not a concatenation starting with a string-literal.
    fn kotlin_concat_pattern(&self, node: Node) -> Option<(String, Vec<Arg>)> {
        let mut operands = vec![];
        let mut curr = node;
        while curr.kind() == "binary_expression"
            && curr
                .child_by_field_name("operator")
                .is_some_and(|op| op.kind() == "+")
        {
            operands.push(curr.child_by_field_name("right")?);
            curr = curr.child_by_field_name("left")?;
        }
        if curr.kind() != "string_literal" {
            return None;
        }
        operands.push(curr);
        let mut pattern = String::new();
        let mut args = vec![];
        let mut interpolated = false;
        for operand in operands.into_iter().rev() {
            if operand.kind() == "string_literal" {
                let (piece, piece_args, piece_interpolated) = self.kotlin_template(operand)?;
                pattern.push_str(&piece);
                args.extend(piece_args);
                interpolated |= piece_interpolated;
            } else {
                pattern.push_str("{}");
                args.push((
                    FormatArgument::Named(self.normalized_text(operand)),
                    self.value_kind(operand),
                ));
                interpolated = true;
            }
        }
        if !interpolated {
            args.clear();
        }
        Some((pattern, args))
    }

    /// Get the node that stands in for the log statement when finding its function and block.
    /// The message in a Kotlin lambda, like `logger.info { "..." }`, is inside a block of its
    /// own, so the lambda is used instead.
    fn statement_anchor(node: Node) -> Node {
        match node.parent() {
            Some(parent) if parent.kind() == "lambda_literal" => parent.parent().unwrap_or(parent),
            _ => node,
        }
    }

    /// Convert a Java or C++ string concatenation, like `"user " + name + " logged in"`, into
    /// the contents of a single string-literal.  The non-literal operands are replaced with
    /// placeholders whose argument is the operand's expression.  Returns None if the expression
    /// is not a concatenation involving a string-literal.
    fn concat_pattern(&self, node: Node) -> Option<(String, Vec<Arg>)> {
        // In C, adding to a string-literal is always pointer arithmetic.
        if self.source_language == SourceLanguage::C {
            return None;
        }
        let mut pieces = Vec::new();
        if !self.flatten_concat(node, &mut pieces) {
            return None;
        }
        // In C++, adding a number to a string-literal is pointer arithmetic, like `"abc" + 1`.
        if self.source_language == SourceLanguage::Cpp
            && pieces.iter().any(|piece| {
                matches!(piece, ConcatPiece::Expr(expr)
                    if matches!(expr.kind(), "number_literal" | "char_literal"))
            })
        {
            return None;
        }
        let parts = self.concat_parts(pieces);
        Some(concat_parts_pattern(self.source_language, &parts))
    }

    /// The pieces of a concatenation, see [`ConcatPart`].
    fn concat_parts(&self, pieces: Vec<ConcatPiece>) -> Vec<ConcatPart> {
        pieces
            .into_iter()
            .map(|piece| match piece {
                ConcatPiece::Literal(text) => ConcatPart::Literal(text.into_owned()),
                ConcatPiece::Expr(expr) => ConcatPart::Expr {
                    text: normalize_expr(&self.source[expr.byte_range()]),
                    kind: self.value_kind(expr),
                    candidates: vec![],
                    // A name, like `PREFIX`, or a field, like `Messages.PREFIX`, but not a call,
                    // like `node.toString()`, that is named like a constant, so the locals and
                    // parameters, which are most of the names, are left as they are.
                    constant_at: (matches!(expr.kind(), "identifier" | "field_access")
                        && is_constant_name(&self.source[expr.byte_range()]))
                    .then(|| expr.start_byte()),
                },
            })
            .collect()
    }

    /// The pieces of a Java concatenation that is a message, if any of them could be a constant,
    /// see [`ConcatPart`], or else nothing.
    fn constant_concat_parts(&self, node: Node<'a>) -> Vec<ConcatPart> {
        if self.source_language != SourceLanguage::Java {
            return vec![];
        }
        let mut pieces = Vec::new();
        if !self.flatten_concat(node, &mut pieces) {
            return vec![];
        }
        Self::with_constant(self.concat_parts(pieces))
    }

    /// The `parts` of a message if any of them could be a constant, or else nothing.
    fn with_constant(parts: Vec<ConcatPart>) -> Vec<ConcatPart> {
        if parts.iter().any(|part| {
            matches!(
                part,
                ConcatPart::Expr {
                    constant_at: Some(_),
                    ..
                }
            )
        }) {
            parts
        } else {
            vec![]
        }
    }

    /// Split a tree of `+` expressions into its pieces.  Returns true if any piece is a
    /// string-literal.
    fn flatten_concat(&self, node: Node<'a>, pieces: &mut Vec<ConcatPiece<'a>>) -> bool {
        if let Some(text) = self.string_contents(node) {
            pieces.push(ConcatPiece::Literal(text));
            return true;
        }
        let is_plus = node.kind() == "binary_expression"
            && node
                .child_by_field_name("operator")
                .is_some_and(|op| op.kind() == "+");
        if !is_plus {
            pieces.push(ConcatPiece::Expr(node));
            return false;
        }
        let (Some(left), Some(right)) = (
            node.child_by_field_name("left"),
            node.child_by_field_name("right"),
        ) else {
            pieces.push(ConcatPiece::Expr(node));
            return false;
        };
        // The '+' operator is left-associative, so anything before the first string-literal
        // could be numeric addition, like `a + b + " total"`.  In that case, the left side has
        // to be treated as a single value.
        let mut left_pieces = Vec::new();
        if self.flatten_concat(left, &mut left_pieces) {
            pieces.append(&mut left_pieces);
        } else {
            pieces.push(ConcatPiece::Expr(left));
            if self.string_contents(right).is_none() {
                // Neither side is a string, so this is just addition.
                pieces.pop();
                pieces.push(ConcatPiece::Expr(node));
                return false;
            }
        }
        match self.string_contents(right) {
            Some(text) => pieces.push(ConcatPiece::Literal(text)),
            None => pieces.push(ConcatPiece::Expr(right)),
        }
        true
    }

    /// The contents of a regular Java string-literal, without the quotes.  Text blocks are not
    /// supported since their indentation is stripped by the compiler.  For C++, this is a
    /// string-literal without its prefix, like `u8`, or adjacent string-literals.
    fn string_contents(&self, node: Node) -> Option<Cow<'a, str>> {
        let text = &self.source[node.start_byte()..node.end_byte()];
        match (self.source_language, node.kind()) {
            (SourceLanguage::Cpp, "user_defined_literal") => {
                self.string_contents(Self::user_defined_string(node)?)
            }
            (SourceLanguage::C | SourceLanguage::Cpp, "string_literal") => {
                let start = text.find('"')? + 1;
                let end = text.rfind('"')?;
                text.get(start..end).map(Cow::Borrowed)
            }
            (SourceLanguage::C | SourceLanguage::Cpp, "concatenated_string") => {
                // Only the contents are returned, so the arguments for any macros would be
                // lost.
                match self.concatenated_pattern(node)? {
                    (pattern, args) if args.is_empty() => Some(Cow::Owned(pattern)),
                    _ => None,
                }
            }
            (_, "string_literal") if !text.starts_with("\"\"\"") && text.len() >= 2 => {
                Some(Cow::Borrowed(&text[1..text.len() - 1]))
            }
            _ => None,
        }
    }

    /// The string-literal of a C++ user-defined literal, like the `"error"` in lnav's
    /// `"error"_error`, which makes styled text, or None if it is a number, like `10_ms`.
    fn user_defined_string(node: Node) -> Option<Node> {
        node.named_child(0)
            .filter(|_| node.kind() == "user_defined_literal")
            .filter(|inner| matches!(inner.kind(), "string_literal" | "raw_string_literal"))
    }

    /// Check if an argument of a log call looks like a message, so that only the first one is
    /// used.
    fn is_message_like(&self, node: Node<'a>) -> bool {
        matches!(
            node.kind(),
            "string_literal" | "concatenated_string" | "raw_string_literal"
        ) || Self::user_defined_string(node).is_some()
            || (node.kind() == "binary_expression" && self.concat_pattern(node).is_some())
            || self.unwrap_message_call(node).is_some()
    }

    /// Check if a C or C++ argument that is a conditional can be the message of its call, going
    /// by the arguments before it.  The message can be a variable, like in
    /// `log_info(fmt, on ? "on" : "off")`, which makes the conditional a value, so the arguments
    /// before it have to be ones that are known to not be a message.
    fn is_c_message_position(&self, arg: Node<'a>, call_name: Option<&str>) -> bool {
        if self.follows_message(arg, |_| true) {
            return false;
        }
        if let Some(position) = call_name.and_then(MessageCategory::c_format_position) {
            return self.arg_position(arg) == Some(position);
        }
        let mut prev = arg.prev_named_sibling();
        while let Some(node) = prev {
            if !node.kind().contains("comment") && !self.is_c_log_context(node) {
                return false;
            }
            prev = node.prev_named_sibling();
        }
        true
    }

    /// Check if a C or C++ argument is one that comes before the message in a logging call, like
    /// a level, the `LOG_CTX` in `log_warn(LOG_CTX, "...")`, or the `&pdev->dev` in
    /// `dev_info(&pdev->dev, "...")`, and cannot be the message itself.
    fn is_c_log_context(&self, node: Node) -> bool {
        let text = &self.source[node.byte_range()];
        match node.kind() {
            "number_literal" | "true" | "false" | "null" | "this" => true,
            "pointer_expression" => text.starts_with('&'),
            "identifier" | "qualified_identifier" | "field_expression" => {
                let name = text
                    .rsplit(|c: char| !(c.is_alphanumeric() || c == '_'))
                    .next()
                    .unwrap_or(text);
                LogLevel::from_level_arg(text).is_some()
                    || matches!(
                        name,
                        "stderr"
                            | "stdout"
                            | "dev"
                            | "netdev"
                            | "ctx"
                            | "context"
                            | "log"
                            | "logger"
                    )
                    || (is_constant_name(name)
                        && !name
                            .split('_')
                            .any(|word| matches!(word, "FMT" | "FORMAT" | "MSG" | "MESSAGE")))
            }
            _ => false,
        }
    }

    /// Check if a Java argument that is a conditional can be the message of its call.  The
    /// argument before it can be the message, like in `log.info(MSG, on ? "on" : "off")`, unless
    /// the method is `log()`, which takes a level first, or it is named like a level or marker.
    fn is_java_message_position(&self, arg: Node) -> bool {
        let Some(args) = arg.parent().filter(|p| p.kind() == "argument_list") else {
            return true;
        };
        let first = match Self::non_comments(args).first() {
            Some(first) if *first != arg => *first,
            _ => return true,
        };
        let text = &self.source[first.byte_range()];
        text.starts_with("Level.")
            || text.to_ascii_lowercase().contains("marker")
            || args
                .parent()
                .is_some_and(|call| self.field_text(call, "name") == Some("log"))
    }

    /// Check if an argument before `arg` is a message that matches `predicate`.
    fn follows_message(&self, arg: Node<'a>, predicate: impl Fn(Node<'a>) -> bool) -> bool {
        let mut prev = arg.prev_named_sibling();
        while let Some(node) = prev {
            if self.is_message_like(node) && predicate(node) {
                return true;
            }
            prev = node.prev_named_sibling();
        }
        false
    }

    /// Find the string-literal in a message that is built by another call, like
    /// `String.format("...", x)` in Java, or `fmt::format("...", x)` and gettext's `_("...")` in
    /// C++.  Returns None if the call is not one of those or its message is not a literal.
    fn unwrap_message_call(&self, call: Node<'a>) -> Option<WrappedMessage<'a>> {
        let (kind, args) = match (self.source_language, call.kind()) {
            (SourceLanguage::Java, "method_invocation") => {
                let object = call.child_by_field_name("object")?;
                let name = &self.source[call.child_by_field_name("name")?.byte_range()];
                let kind = match (&self.source[object.byte_range()], name) {
                    ("String" | "java.lang.String", "format") => MessageCall::Printf,
                    ("MessageFormat" | "java.text.MessageFormat", "format") => MessageCall::Format,
                    _ => return None,
                };
                (kind, call.child_by_field_name("arguments")?)
            }
            (SourceLanguage::C | SourceLanguage::Cpp, "call_expression") => {
                let function = &self.source[call.child_by_field_name("function")?.byte_range()];
                let kind = match function {
                    "format" | "fmt::format" | "std::format" => MessageCall::Format,
                    "_" | "N_" | "gettext" | "tr" | "fmt::runtime" | "FMT_STRING"
                    | "FMT_COMPILE" => MessageCall::Passthrough,
                    _ => return None,
                };
                (kind, call.child_by_field_name("arguments")?)
            }
            _ => return None,
        };
        let mut cursor = args.walk();
        let mut named = args
            .named_children(&mut cursor)
            .filter(|arg| !arg.kind().contains("comment"));
        let mut first = named.next()?;
        if kind == MessageCall::Printf
            && matches!(
                first.kind(),
                "identifier" | "field_access" | "method_invocation"
            )
            && self.source[first.byte_range()]
                .to_ascii_lowercase()
                .contains("locale")
        {
            // The Locale, like `String.format(Locale.ROOT, "...", x)`.  Otherwise, the format
            // string is not a literal, like `String.format(FORMAT, x)`.
            first = named.next()?;
        }
        let literal_kinds: &[&str] = match self.source_language {
            SourceLanguage::C | SourceLanguage::Cpp => &[
                "string_literal",
                "concatenated_string",
                "raw_string_literal",
                "binary_expression",
            ],
            _ => &["string_literal", "binary_expression"],
        };
        let literal = if literal_kinds.contains(&first.kind()) {
            first
        } else if kind == MessageCall::Printf
            && matches!(first.kind(), "identifier" | "field_access")
            && is_constant_name(&self.source[first.byte_range()])
        {
            // A format that is a constant, like `String.format(FORMAT, x)`, which is resolved
            // with the other constants.
            first
        } else {
            // A translated format string, like `fmt::format(_("..."), x)`.
            let inner = self.unwrap_message_call(first)?;
            if inner.args_anchor != first {
                return None;
            }
            inner.literal
        };
        Some(WrappedMessage {
            literal,
            // A translation does not do any formatting, so the arguments for the placeholders
            // follow the call itself.
            args_anchor: if kind == MessageCall::Passthrough {
                call
            } else {
                first
            },
            printf: kind == MessageCall::Printf,
            message_format: kind == MessageCall::Format
                && self.source_language == SourceLanguage::Java,
        })
    }

    /// Check if a call has a log level, either from the name of the call or from one of the
    /// `leading_args` before the message.
    fn has_level(call_name: Option<&str>, leading_args: &[String]) -> bool {
        leading_args
            .iter()
            .any(|arg| LogLevel::from_level_arg(arg).is_some())
            || call_name.and_then(LogLevel::from_name).is_some()
    }

    /// Check if a C or C++ call is known to use its argument as a message, like a `throw` or
    /// `snprintf()`, although it is not logging.
    fn is_c_message_call(call_name: Option<&str>) -> bool {
        call_name.is_some_and(|name| MessageCategory::from_c_call(name).is_some())
    }

    /// Check if a C++ node is an argument of a method call, like `x.with_description("...")`.
    fn is_method_arg(node: Node) -> bool {
        node.parent()
            .filter(|args| args.kind() == "argument_list")
            .and_then(|args| args.parent())
            .filter(|call| call.kind() == "call_expression")
            .and_then(|call| call.child_by_field_name("function"))
            .is_some_and(|function| function.kind() == "field_expression")
    }

    fn in_function_body(node: Node) -> bool {
        let mut curr = node.parent();
        while let Some(parent) = curr {
            if parent.kind() == "compound_statement" {
                return true;
            }
            curr = parent.parent();
        }
        false
    }

    /// Collect the arguments before the format string that might be a log level, like the
    /// `LOG_ERR` in `syslog(LOG_ERR, "...")` or the `Level::Warn` in `log!(Level::Warn, "...")`.
    /// The C and C++ macros that pass a message on, like
    /// `#define ohci_dbg(ohci, fmt, args...) dev_dbg(..., fmt, ## args)`.  They are found in
    /// the text, not the syntax tree, since preprocessor directives are lines of their own and
    /// headers with a lot of them often do not parse.
    pub(crate) fn macro_wrappers(&self) -> Vec<MacroWrapper> {
        if !self.source_language.is_c_family() {
            return vec![];
        }
        crate::wrappers::scan_defines(self.source)
    }

    /// The position of a C or C++ argument in the call it is passed to, not counting comments.
    fn arg_position(&self, node: Node) -> Option<usize> {
        if !self.source_language.is_c_family()
            || node.parent().map(|p| p.kind()) != Some("argument_list")
        {
            return None;
        }
        let mut position = 0;
        let mut prev = node.prev_named_sibling();
        while let Some(arg) = prev {
            if !arg.kind().contains("comment") {
                position += 1;
            }
            prev = arg.prev_named_sibling();
        }
        Some(position)
    }

    fn leading_args(&self, node: Node) -> Vec<String> {
        let mut args = Vec::new();
        match node.parent().map(|p| p.kind()) {
            Some("argument_list") => {
                let mut prev = node.prev_named_sibling();
                while let Some(arg) = prev {
                    // Only names can be level constants, other arguments like string literals
                    // could contain level words that aren't relevant.
                    if matches!(
                        arg.kind(),
                        "identifier"
                            | "qualified_identifier"
                            | "field_expression"
                            | "field_access"
                            | "attribute"
                    ) {
                        args.push(self.source[arg.byte_range()].to_string());
                    }
                    prev = arg.prev_named_sibling();
                }
                args.reverse();
            }
            Some("token_tree") => {
                // Macro arguments are a flat list of tokens, so split the text before the
                // format string on commas.
                let parent = node.parent().unwrap();
                let start = parent.start_byte() + 1;
                if start < node.start_byte() {
                    args.extend(
                        self.source[start..node.start_byte()]
                            .split(',')
                            .map(str::trim)
                            .filter(|arg| !arg.is_empty() && !arg.contains('"'))
                            .map(str::to_string),
                    );
                }
            }
            _ => {}
        }
        // A level macro in front of a C string, like `printk(KERN_INFO "...")` or
        // `syslog_like(LOG_ERR "...")`, is a level argument too.
        if node.kind() == "concatenated_string" {
            if let Some(first) = node
                .named_child(0)
                .filter(|first| first.kind() == "identifier")
            {
                let name = &self.source[first.byte_range()];
                let is_level_macro = ["KERN_", "LOG_"].iter().any(|prefix| {
                    name.strip_prefix(prefix).is_some_and(|level| {
                        !level.is_empty() && level.chars().all(|c| c.is_ascii_uppercase())
                    })
                });
                if is_level_macro {
                    args.push(name.to_string());
                }
            }
        }
        args
    }

    /// Get an ID for the innermost lexical block enclosing the given node, which is the block's
    /// start byte.  A statement that is the body of an `if`, loop, etc. without braces is
    /// treated as its own block.  A `finally` block gets the ID of its `try` body.  A node that
    /// is not in a block gets the root's ID of zero.
    fn block_id(&self, node: Node) -> u32 {
        let block_kinds: &[&str] = match self.source_language {
            SourceLanguage::Rust => &["block", "match_arm"],
            SourceLanguage::Java => &[
                "block",
                "constructor_body",
                "switch_block_statement_group",
                "switch_rule",
                "lambda_expression",
            ],
            SourceLanguage::C | SourceLanguage::Cpp => &["compound_statement", "case_statement"],
            SourceLanguage::Python => &["block"],
            SourceLanguage::Kotlin => &["block", "lambda_literal", "when_entry"],
        };
        let mut curr = node.parent();
        while let Some(candidate) = curr {
            if block_kinds.contains(&candidate.kind()) {
                // A `finally` runs whenever the `try` body does, so it shares the body's ID.
                let try_body = candidate
                    .parent()
                    .filter(|parent| {
                        matches!(
                            parent.kind(),
                            "finally_clause" | "seh_finally_clause" | "finally_block"
                        )
                    })
                    .and_then(|finally| finally.parent())
                    .and_then(|try_stmt| {
                        // Kotlin's grammar has no field for the body.
                        try_stmt.child_by_field_name("body").or_else(|| {
                            let mut cursor = try_stmt.walk();
                            let body = try_stmt
                                .named_children(&mut cursor)
                                .find(|child| child.kind() == "block");
                            body
                        })
                    });
                return try_body.unwrap_or(candidate).start_byte() as u32;
            }
            let parent = candidate.parent();
            // The branches of `#if`/`#else` are not blocks, so a statement in either one
            // belongs to the enclosing block.
            let is_unbraced_body = parent.is_some_and(|parent| {
                if self.source_language == SourceLanguage::Kotlin {
                    // Kotlin's grammar has no fields for the bodies, just the condition.
                    return matches!(
                        parent.kind(),
                        "if_expression"
                            | "for_statement"
                            | "while_statement"
                            | "do_while_statement"
                    ) && parent.child_by_field_name("condition") != Some(candidate);
                }
                !parent.kind().starts_with("preproc_")
                    && ["consequence", "alternative", "body"]
                        .iter()
                        .any(|field| parent.child_by_field_name(field) == Some(candidate))
            });
            if is_unbraced_body {
                return candidate.start_byte() as u32;
            }
            curr = parent;
        }
        0
    }

    /// Get the name of the function, or other item, that contains the given node, along with
    /// its name qualified by the namespaces, classes, and modules that contain it, like
    /// `net::Server::handle` in C++ or `com.example.Server.handle` in Java.  The name is the
    /// innermost component of the qualified name, except for C++ functions, which are named by
    /// their whole declarator.
    fn names(&self, node: Node) -> (String, String) {
        let field = |node: Node, name: &str| {
            node.child_by_field_name(name)
                .map(|child| self.normalized_text(child))
        };
        // The components from the innermost outward.
        let mut components = Vec::new();
        let mut name = None;
        let mut in_class = false;
        let mut curr = node.parent();
        while let Some(parent) = curr {
            if parent.kind() == "attribute_item" {
                // An attribute is a sibling of the item it is attached to.
                let mut item = parent.next_named_sibling();
                while let Some(next) = item.filter(|next| {
                    matches!(
                        next.kind(),
                        "attribute_item" | "line_comment" | "block_comment"
                    )
                }) {
                    item = next.next_named_sibling();
                }
                if item.is_some() {
                    curr = item;
                    continue;
                }
            }
            let component = match (self.source_language, parent.kind()) {
                (
                    SourceLanguage::Rust,
                    "function_item" | "mod_item" | "trait_item" | "static_item" | "const_item",
                ) => field(parent, "name"),
                (SourceLanguage::Rust, "impl_item") => {
                    let ty = field(parent, "type");
                    match (ty, field(parent, "trait")) {
                        (Some(ty), Some(tr)) => Some(format!("<{} as {}>", ty, tr)),
                        (ty, _) => ty,
                    }
                }
                (
                    SourceLanguage::Java,
                    "method_declaration"
                    | "constructor_declaration"
                    | "compact_constructor_declaration",
                ) => field(parent, "name"),
                (
                    SourceLanguage::Java,
                    "class_declaration"
                    | "interface_declaration"
                    | "enum_declaration"
                    | "record_declaration"
                    | "annotation_type_declaration",
                ) => {
                    in_class = true;
                    field(parent, "name")
                }
                (SourceLanguage::C | SourceLanguage::Cpp, "function_definition") => {
                    self.cpp_function_name(parent)
                }
                // A variable at namespace scope, like one initialized by a lambda.
                (SourceLanguage::C | SourceLanguage::Cpp, "declaration")
                    if parent.parent().is_some_and(|scope| {
                        matches!(scope.kind(), "translation_unit" | "declaration_list")
                    }) =>
                {
                    self.cpp_declaration_name(parent)
                }
                (SourceLanguage::Cpp, "namespace_definition") => Some(
                    field(parent, "name").unwrap_or_else(|| "(anonymous namespace)".to_string()),
                ),
                (
                    SourceLanguage::Cpp,
                    "class_specifier" | "struct_specifier" | "union_specifier",
                ) => field(parent, "name"),
                (SourceLanguage::Python, "function_definition") => {
                    // Follow __qualname__, which marks names defined inside a function.
                    if !components.is_empty() {
                        components.push("<locals>".to_string());
                    }
                    field(parent, "name")
                }
                (SourceLanguage::Python, "class_definition") => field(parent, "name"),
                (SourceLanguage::Kotlin, "function_declaration") => field(parent, "name"),
                (SourceLanguage::Kotlin, "class_declaration" | "object_declaration") => {
                    in_class = true;
                    field(parent, "name")
                }
                (SourceLanguage::Kotlin, "companion_object") => {
                    Some(field(parent, "name").unwrap_or_else(|| "Companion".to_string()))
                }
                (SourceLanguage::Kotlin, "secondary_constructor" | "anonymous_initializer") => {
                    // Named after the class, like a Java constructor.
                    parent
                        .parent()
                        .and_then(|body| body.parent())
                        .and_then(|class| field(class, "name"))
                }
                _ => None,
            };
            if name.is_none() {
                name = match (self.source_language, parent.kind()) {
                    // Named by the function declarator, without the pointer or reference for the
                    // return type, like the `*` in `struct node *insert(...)`.
                    (SourceLanguage::C | SourceLanguage::Cpp, "function_definition") => {
                        let decl = parent.child_by_field_name("declarator");
                        decl.map(|decl| {
                            self.normalized_text(
                                Self::cpp_function_declarator(decl).unwrap_or(decl),
                            )
                        })
                    }
                    _ => component.clone(),
                };
            }
            components.extend(component);
            curr = parent.parent();
        }
        match self.source_language {
            SourceLanguage::Java => {
                if !in_class && !components.is_empty() {
                    // A method in an implicitly declared class, which is named after the file.
                    components.extend(
                        Path::new(self.filename)
                            .file_stem()
                            .map(|stem| stem.to_string_lossy().to_string()),
                    );
                }
                components.extend(self.java_package());
            }
            SourceLanguage::Kotlin => {
                if !in_class && !components.is_empty() {
                    // A top-level function is in the class generated for the file.
                    components.push(self.kotlin_file_class());
                }
                components.extend(self.java_package());
            }
            SourceLanguage::Python if components.is_empty() => {
                components.push("<module>".to_string())
            }
            _ => {}
        }
        components.reverse();
        let separator = match self.source_language {
            SourceLanguage::Rust | SourceLanguage::C | SourceLanguage::Cpp => "::",
            SourceLanguage::Java | SourceLanguage::Python | SourceLanguage::Kotlin => ".",
        };
        let name = name.unwrap_or_else(|| match self.source_language {
            SourceLanguage::Python => "<module>".to_string(),
            // Nothing encloses the statement, so name it after the file.
            _ => Path::new(self.filename)
                .file_stem()
                .map_or(String::new(), |stem| stem.to_string_lossy().to_string()),
        });
        (name, components.join(separator))
    }

    /// Get the name of the variable declared by a C++ declaration, like `init` in
    /// `auto init = [] { ... };`.
    fn cpp_declaration_name(&self, node: Node) -> Option<String> {
        let mut curr = node.child_by_field_name("declarator")?;
        while let Some(next) = curr.child_by_field_name("declarator") {
            curr = next;
        }
        Some(self.normalized_text(curr))
    }

    /// The name to use for a call whose name is not the name in the source, see
    /// `rust_call_name()` and `exception_call_name()`.
    fn special_call_name(&self, name: Node) -> Option<String> {
        match self.source_language {
            SourceLanguage::Rust => self.rust_call_name(name),
            SourceLanguage::Cpp => self
                .exception_call_name(name)
                .or_else(|| self.cpp_chain_call_name(name)),
            SourceLanguage::Java | SourceLanguage::Python => self.exception_call_name(name),
            _ => None,
        }
    }

    /// The name of a C++ method called on the result of another call, without the arguments
    /// of the calls before it, like `sql.append().append` for the last call in
    /// `sql.append(" OR (").append(clause).append(")")`.  Returns None if the method is not
    /// called on the result of a call.
    fn cpp_chain_call_name(&self, name: Node) -> Option<String> {
        fn strip(source: &str, node: Node, out: &mut String) {
            match node.kind() {
                "call_expression" => match node.child_by_field_name("function") {
                    Some(function) => {
                        strip(source, function, out);
                        out.push_str("()");
                    }
                    None => out.push_str(&source[node.byte_range()]),
                },
                "field_expression" => match (
                    node.child_by_field_name("argument"),
                    node.child_by_field_name("field"),
                ) {
                    (Some(argument), Some(field)) => {
                        strip(source, argument, out);
                        // The operator, like `.` or `->`.
                        out.push_str(source[argument.end_byte()..field.start_byte()].trim());
                        out.push_str(&source[field.byte_range()]);
                    }
                    _ => out.push_str(&source[node.byte_range()]),
                },
                _ => out.push_str(&source[node.byte_range()]),
            }
        }
        let receiver = name
            .child_by_field_name("argument")
            .filter(|_| name.kind() == "field_expression")?;
        if receiver.kind() != "call_expression" {
            return None;
        }
        let mut retval = String::new();
        strip(self.source, name, &mut retval);
        Some(retval)
    }

    /// The name to use for a call whose message is used for an exception, like
    /// `throw std::runtime_error("...")` in C++, `throw new IllegalStateException("...")` in
    /// Java, or `raise ValueError("...")` in Python, which are named `throw std::runtime_error`,
    /// `throw IllegalStateException`, and `raise ValueError`, so they are not mistaken for a
    /// logging call with an error level.
    fn exception_call_name(&self, name: Node) -> Option<String> {
        let (call_kind, field, statement, keyword) = match self.source_language {
            SourceLanguage::Cpp => ("call_expression", "function", "throw_statement", "throw"),
            SourceLanguage::Java => (
                "object_creation_expression",
                "type",
                "throw_statement",
                "throw",
            ),
            SourceLanguage::Python => ("call", "function", "raise_statement", "raise"),
            _ => return None,
        };
        let call = name.parent().filter(|call| call.kind() == call_kind)?;
        if call.child_by_field_name(field)? != name || call.parent()?.kind() != statement {
            return None;
        }
        Some(format!("{keyword} {}", &self.source[name.byte_range()]))
    }

    /// The name to use for a Rust call whose name is not the name in the source.  An attribute,
    /// like thiserror's `#[error("...")]`, is named `#[error]` so it is not mistaken for the
    /// `error!` macro.  A `format!` that is the first argument of an error call, like
    /// `.context(format!("..."))` or `.with_context(|| format!("..."))`, is named after the call
    /// that consumes the message.  Any other `format!`, like the one in
    /// `names.push(format!("..."))`, keeps its name, since the message is only formatted.
    fn rust_call_name(&self, name: Node) -> Option<String> {
        let text = &self.source[name.byte_range()];
        let parent = name.parent()?;
        if parent.kind() == "attribute" {
            return Some(format!("#[{text}]"));
        }
        if text != "format" || parent.kind() != "macro_invocation" {
            return None;
        }
        let mut node = parent;
        let mut outer = node.parent()?;
        if outer.kind() == "block" && outer.parent()?.kind() == "closure_expression" {
            node = outer;
            outer = node.parent()?;
        }
        if outer.kind() == "closure_expression" {
            node = outer;
            outer = node.parent()?;
        }
        if outer.kind() != "arguments" || outer.named_child(0)? != node {
            return None;
        }
        let function = outer.parent()?.child_by_field_name("function")?;
        let consumer = match function.kind() {
            "field_expression" => function.child_by_field_name("field")?,
            "scoped_identifier" => function.child_by_field_name("name")?,
            "identifier" => function,
            _ => return None,
        };
        let consumer = &self.source[consumer.byte_range()];
        MessageCategory::is_rust_error_call(consumer).then(|| consumer.to_string())
    }

    /// Combine the string literals passed to `concat!`, like `("a ", "{}")`, into the contents
    /// of a single string literal.  Returns None if there is anything other than literals.
    fn rust_concat_pattern(&self, token_tree: Node) -> Option<String> {
        let mut retval = String::new();
        let mut cursor = token_tree.walk();
        for token in token_tree.children(&mut cursor) {
            match token.kind() {
                "(" | ")" | "," => {}
                "string_literal" => {
                    let text = &self.source[token.byte_range()];
                    retval.push_str(text.strip_prefix('"')?.strip_suffix('"')?);
                }
                _ => return None,
            }
        }
        Some(retval)
    }

    /// Get the name of a C++ function from its declarator, without the parameters or
    /// qualifiers, like `Foo::bar` from `*Foo::bar(int x) const`.
    fn cpp_function_name(&self, node: Node) -> Option<String> {
        let decl = node.child_by_field_name("declarator")?;
        if let Some(func) = Self::cpp_function_declarator(decl) {
            return func
                .child_by_field_name("declarator")
                .map(|name| self.normalized_text(name));
        }
        // Something unusual, like a conversion operator, so use everything before the parameters.
        let text = self.normalized_text(decl);
        Some(text.split('(').next().unwrap_or(&text).trim().to_string())
    }

    /// Find the function declarator in the declarator of a function definition.  Pointer and
    /// reference declarators for the return type wrap it.
    fn cpp_function_declarator(decl: Node) -> Option<Node> {
        let mut curr = decl;
        loop {
            if curr.kind() == "function_declarator" {
                return Some(curr);
            }
            curr = curr
                .child_by_field_name("declarator")
                .or_else(|| curr.named_child(curr.named_child_count().checked_sub(1)?))?;
        }
    }

    /// Get the package declared in a Java or Kotlin file, like `com.example`.
    fn java_package(&self) -> Option<String> {
        let root = self.tree.root_node();
        let mut cursor = root.walk();
        let package = root
            .named_children(&mut cursor)
            .find(|child| matches!(child.kind(), "package_declaration" | "package_header"))?;
        let mut cursor = package.walk();
        let name = package.named_children(&mut cursor).find(|child| {
            matches!(
                child.kind(),
                "scoped_identifier" | "identifier" | "qualified_identifier"
            )
        })?;
        Some(self.source[name.byte_range()].split_whitespace().collect())
    }

    /// Get the name of the class that holds the top-level functions in a Kotlin file, which is
    /// set by `@file:JvmName("...")` or is derived from the file name, like `MainKt` for
    /// `main.kt`.
    fn kotlin_file_class(&self) -> String {
        let root = self.tree.root_node();
        let mut cursor = root.walk();
        let jvm_name = root
            .named_children(&mut cursor)
            .filter(|child| child.kind() == "file_annotation")
            .find_map(|annotation| {
                let text = &self.source[annotation.byte_range()];
                let args = text
                    .split_once("JvmName")?
                    .1
                    .trim_start()
                    .strip_prefix('(')?;
                let name = args.trim_start().strip_prefix('"')?;
                Some(name.split('"').next()?.to_string())
            });
        if let Some(name) = jvm_name {
            return name;
        }
        let stem = Path::new(self.filename)
            .file_stem()
            .map(|stem| stem.to_string_lossy().to_string())
            .unwrap_or_default();
        let mut retval: String = stem
            .chars()
            .enumerate()
            .map(|(index, c)| match c {
                _ if index == 0 => c.to_ascii_uppercase(),
                _ if c.is_alphanumeric() || c == '_' => c,
                _ => '_',
            })
            .collect();
        retval.push_str("Kt");
        retval
    }

    /// Get the text of a node with runs of whitespace collapsed into a single space, since a
    /// name can be split across lines.
    fn value_kind(&self, node: Node) -> ValueKind {
        ValueKind::from_node(self.source_language, node, self.source)
    }

    fn normalized_text(&self, node: Node) -> String {
        self.source[node.byte_range()]
            .split_whitespace()
            .collect::<Vec<_>>()
            .join(" ")
    }
}

#[derive(Copy, Clone, PartialEq)]
enum MessageCall {
    /// `String.format()`, which uses printf-style conversions.
    Printf,
    /// A call that formats with the language's usual placeholders, like `fmt::format()`.
    Format,
    /// A call that returns the message as-is for formatting elsewhere, like gettext's `_()` or
    /// `fmt::runtime()`.
    Passthrough,
}

/// A message that is built by another call, like `String.format("...", x)`.
struct WrappedMessage<'a> {
    /// The format string.
    literal: Node<'a>,
    /// The node whose following siblings are the arguments for the placeholders.
    args_anchor: Node<'a>,
    /// True if the placeholders are printf-style conversions in a Java message.
    printf: bool,
    /// True if the message is a Java `MessageFormat` pattern, which has its own quotes, see
    /// `unquote_message_format()`.
    message_format: bool,
}

/// Remove the quotes from the text of a Java `MessageFormat` pattern: `''` is an apostrophe,
/// and the text between single apostrophes is literal, like `'{0}'`.  `quoted` is whether the
/// text starts between two of them, and is updated for the text that follows it in a
/// concatenation.
fn unquote_message_format(text: &str, quoted: &mut bool) -> String {
    let mut retval = String::with_capacity(text.len());
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            // The apostrophe can be escaped in the source.
            '\\' if chars.peek() != Some(&'\'') => {
                retval.push(c);
                retval.extend(chars.next());
            }
            '\\' | '\'' => {
                if c == '\\' {
                    chars.next();
                }
                let mut rest = chars.clone();
                if rest.peek() == Some(&'\\') {
                    rest.next();
                }
                if rest.next() == Some('\'') {
                    chars = rest;
                    retval.push('\'');
                } else {
                    *quoted = !*quoted;
                }
            }
            // A literal brace would otherwise look like a placeholder, so use an escape.
            '{' if *quoted => retval.push_str("\\u007b"),
            '}' if *quoted => retval.push_str("\\u007d"),
            _ => retval.push(c),
        }
    }
    retval
}

/// Convert the printf-style conversions in a Java `String.format()` message, like `%s` or
/// `%.2f`, into the `{}` placeholders that are used for the other Java messages.  The returned
/// arguments give the index of the value for each placeholder, since conversions can refer to
/// them out of order, like `%2$s` or `%<s`.
pub(crate) fn printf_to_placeholders(text: &str) -> (String, Vec<Arg>) {
    static CONVERSION_REGEX: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(r"%(?:(\d+)\$)?([-#+ 0,(<]*)\d*(?:\.\d+)?(?:[tT][a-zA-Z]|[a-zA-Z%])|[{}]")
            .unwrap()
    });
    let mut args = Vec::new();
    // The index of the next ordinary conversion and of the last value used.
    let mut next = 0;
    let mut last = None;
    let pattern = CONVERSION_REGEX.replace_all(text, |caps: &regex::Captures| {
        let index = match &caps[0] {
            "%%" => return "%".to_string(),
            "%n" => return "\\n".to_string(),
            // A literal brace would otherwise look like a placeholder, so use an escape.
            "{" => return "\\u007b".to_string(),
            "}" => return "\\u007d".to_string(),
            _ if caps[2].contains('<') => last,
            _ => match caps.get(1) {
                Some(index) => index
                    .as_str()
                    .parse::<usize>()
                    .ok()
                    .and_then(|i| i.checked_sub(1)),
                None => {
                    next += 1;
                    Some(next - 1)
                }
            },
        };
        last = index;
        args.push((
            index.map_or(FormatArgument::Placeholder, FormatArgument::Positional),
            ValueKind::Any,
        ));
        "{}".to_string()
    });
    (pattern.into_owned(), args)
}

#[derive(Clone)]
enum ConcatPiece<'a> {
    Literal(Cow<'a, str>),
    Expr(Node<'a>),
}

/// Check for a format macro from <cinttypes>, like PRIu64 or SCNd32.
pub(crate) fn is_inttypes_macro(text: &str) -> bool {
    (text.starts_with("PRI") || text.starts_with("SCN")) && is_identifier(text)
}

/// Check if a printf-style format ends in a conversion specification that is not finished,
/// like the `%-10` in `"%-10" G_GINT64_FORMAT`.
pub(crate) fn ends_in_open_conversion(format: &str) -> bool {
    let mut open = false;
    for c in format.chars() {
        if open {
            open = matches!(c, '-' | '+' | ' ' | '#' | '0'..='9' | '\'' | '.' | '*');
        } else if c == '%' {
            open = true;
        }
    }
    open
}

pub(crate) fn is_identifier(text: &str) -> bool {
    text.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
        && text.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

#[cfg(test)]
mod test {
    use super::SourceQuery;
    use tree_sitter::Parser;

    fn mask(source: &str) -> Option<String> {
        let mut parser = Parser::new();
        parser
            .set_language(&tree_sitter_cpp::LANGUAGE.into())
            .unwrap();
        let tree = parser.parse(source, None).unwrap();
        SourceQuery::mask_preproc_conditionals(source, &tree).map(|(masked, _)| masked)
    }

    #[test]
    fn test_mask_preproc_conditionals() {
        let source = "int f() {\n#ifdef A\n  return 1;\n#endif\n}\n";
        assert_eq!(
            mask(source).as_deref(),
            Some("int f() {\n        \n  return 1;\n      \n}\n")
        );
        assert_eq!(mask("int f() { return 1; }\n"), None);
    }

    #[test]
    fn test_rewrite_double_paren_calls() {
        let rewrite = |source: &str| SourceQuery::rewrite_double_paren_calls(source);
        // An ACPICA message, whose list of arguments is passed to a function by the macro.
        assert_eq!(
            rewrite("ACPI_WARNING((AE_INFO, \"bad %u\", x));").as_deref(),
            Some("ACPI_WARNING( AE_INFO, \"bad %u\", x );")
        );
        assert_eq!(
            rewrite("ACPI_DEBUG_PRINT ((ACPI_DB_INFO,\n    \"f(%s)\", g(a, b)) );").as_deref(),
            Some("ACPI_DEBUG_PRINT ( ACPI_DB_INFO,\n    \"f(%s)\", g(a, b)  );")
        );
        // Not calls, or not a list with a string-literal in it.
        assert_eq!(rewrite("if ((x = f(\"a\", 1))) {}"), None);
        assert_eq!(rewrite("while ((n = read(fd, \"x\", 1)) > 0) {}"), None);
        assert_eq!(
            rewrite("void f(void) __attribute__((format(printf, 1, 2)));"),
            None
        );
        assert_eq!(rewrite("y = f((a, b));"), None);
        assert_eq!(rewrite("y = f((int)x, \"s\");"), None);
        assert_eq!(rewrite("y = f((a, \"s\"), c);"), None);
        // A `((` in a comment or a string-literal.
        assert_eq!(rewrite("/* f((a, \"s\")) */ g(\"f((a, b))\");"), None);
        // The `"` of a character is not a string-literal.
        assert_eq!(rewrite("y = f((a, '\"'));"), None);
    }

    #[test]
    fn test_rewrite_literal_macro_calls() {
        let rewrite = SourceQuery::rewrite_literal_macro_calls;
        assert_eq!(
            rewrite(r#"f(A("%d") " rows " B( "x" ) "y");"#).as_deref(),
            Some(r#"f(A "%d"  " rows " B  "x"   "y");"#)
        );
        // Chains of calls next to a string-literal.
        assert_eq!(
            rewrite(r#"f(A("a") B("b") "c");"#).as_deref(),
            Some(r#"f(A "a"  B "b"  "c");"#)
        );
        assert_eq!(
            rewrite(r#"f("a" A("b") B("c"));"#).as_deref(),
            Some(r#"f("a" A "b"  B "c" );"#)
        );
        // Calls that are valid as-is, or that are in a comment or literal.
        assert_eq!(rewrite(r#"f(_("a"), "b");"#), None);
        assert_eq!(
            rewrite("#include \"a.h\"\nTEST(\"a\")\nTEST(\"b\")\n"),
            None
        );
        assert_eq!(rewrite(r#"f("x A(\"a\") y"); // "a" B("b")"#), None);
        assert_eq!(
            rewrite(r#"/* "a" A("b") */ f('"', 1'000, R"(" B("c"))");"#),
            None
        );
        // An identifier that ends with an `R` is not the prefix of a raw string.
        assert_eq!(
            rewrite(r#"f(ANSI_CLEAR"x", c); g("a" A("b"));"#).as_deref(),
            Some(r#"f(ANSI_CLEAR"x", c); g("a" A "b" );"#)
        );
    }

    #[test]
    fn test_mask_preproc_conditionals_skips_literals() {
        let source = r#"/* note
#if FOO
*/
const char *s = R"(
#else
)";
"#;
        assert_eq!(mask(source), None);
    }
}
