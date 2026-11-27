use crate::ast::{
    Block, ElseClause, Expr, If, Literal, Parameter, Stmt, TableItem, TemplatePart, Type,
    TypePrecedence, Typed,
};
use crate::common::{ByteString, escape_bytes};
use crate::operator::{BinOp, UnOp};

pub fn print(block: &Block) -> String {
    let mut buf = String::new();

    let mut printer = AstPrinter::new();
    printer.walk_block(block);
    buf.push_str(&printer.finish());
    buf.push('\n');
    buf
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Assoc {
    Left,
    Right,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Side {
    Left,
    Right,
    None,
}

struct AstPrinter {
    out: String,
    indent: usize,
    line_start: bool,
}

impl AstPrinter {
    fn new() -> Self {
        Self {
            out: String::new(),
            indent: 0,
            line_start: true,
        }
    }

    fn finish(mut self) -> String {
        while self.out.ends_with('\n') {
            self.out.pop();
        }
        self.out
    }

    fn walk_block(&mut self, block: &Block) {
        let stmts = &block.stmts;
        for (i, stmt) in stmts.iter().enumerate() {
            self.walk_stmt(stmt);
            if !matches!(stmt, Stmt::Comment { .. }) {
                let next = stmts[i + 1..]
                    .iter()
                    .find(|s| !matches!(s, Stmt::Comment { .. }));
                if next.is_some_and(Stmt::starts_with_paren) {
                    self.write(";");
                }
            }
            self.newline();
        }
    }

    fn walk_stmt(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Assignment { lhs, rhs } => {
                self.write("");
                self.write_punctuated(lhs, ", ", |p, lv| p.walk_expr(lv, 0, Side::None));
                self.write(" = ");
                self.write_punctuated(rhs, ", ", |p, rv| p.walk_expr(rv, 0, Side::None));
            }
            Stmt::Comment { text } => {
                self.write("-- ");
                self.write(text);
            }
            Stmt::CompoundAssignment { lhs, op, rhs } => {
                self.walk_expr(lhs, 0, Side::None);
                self.write(" ");
                self.write(op.as_str());
                self.write(" ");
                self.walk_expr(rhs, 0, Side::None);
            }
            Stmt::Break => {
                self.write("break");
            }
            Stmt::Continue => {
                self.write("continue");
            }
            Stmt::Do { body } => {
                self.write("do");
                self.newline();
                self.indent += 1;
                self.walk_block(body);
                self.indent -= 1;
                self.write("end");
            }
            Stmt::Expression { expr } => {
                self.write("");
                self.walk_expr(expr, 0, Side::None);
            }
            Stmt::GenericFor { vars, exprs, body } => {
                self.write("for ");
                self.write_punctuated(vars, ", ", |p, var| p.write(var.as_str()));
                self.write(" in ");
                self.write_punctuated(exprs, ", ", |p, expr| p.walk_expr(expr, 0, Side::None));
                self.write(" do");
                self.newline();
                self.indent += 1;
                self.walk_block(body);
                self.indent -= 1;
                self.write("end");
            }
            Stmt::If(if_stmt) => {
                self.walk_if_stmt(if_stmt, true);
            }
            Stmt::LocalFunction { name, params, body } => {
                self.write("local function ");
                self.write(name.as_str());
                self.write("(");
                self.write_params(params);
                self.write(")");
                self.newline();
                self.indent += 1;
                self.walk_block(body);
                self.indent -= 1;
                self.write("end");
            }
            Stmt::LocalDeclaration { names, values } => {
                self.write("local ");
                self.write_punctuated(names, ", ", |p, decl| {
                    p.write(decl.as_ref().as_str());
                    p.write_type_annotation(decl.ty());
                });
                if !values.is_empty() {
                    self.write(" = ");
                    self.write_punctuated(values, ", ", |p, value| {
                        p.walk_expr(value, 0, Side::None)
                    });
                }
            }
            Stmt::NumericFor {
                var,
                start,
                end,
                step,
                body,
            } => {
                self.write("for ");
                self.write(var.as_str());
                self.write(" = ");
                self.walk_expr(start, 0, Side::None);
                self.write(", ");
                self.walk_expr(end, 0, Side::None);
                if let Some(step) = step
                    && !matches!(step, Expr::Literal(Literal::Float(1.0)))
                {
                    self.write(", ");
                    self.walk_expr(step, 0, Side::None);
                }
                self.write(" do");
                self.newline();
                self.indent += 1;
                self.walk_block(body);
                self.indent -= 1;
                self.write("end");
            }
            Stmt::Return { values } => {
                self.write("return");
                if !values.is_empty() {
                    self.write(" ");
                    self.write_punctuated(values, ", ", |p, value| {
                        p.walk_expr(value, 0, Side::None)
                    });
                }
            }
            Stmt::While { condition, body } => {
                self.write("while ");
                self.walk_expr(condition, 0, Side::None);
                self.write(" do");
                self.newline();
                self.indent += 1;
                self.walk_block(body);
                self.indent -= 1;
                self.write("end");
            }
            Stmt::RepeatUntil { condition, body } => {
                self.write("repeat");
                self.newline();
                self.indent += 1;
                self.walk_block(body);
                self.indent -= 1;
                self.write("until ");
                self.walk_expr(condition, 0, Side::None);
            }
        }
    }

    fn walk_if_stmt(&mut self, if_stmt: &If, emit_end: bool) {
        self.write("if ");
        self.walk_expr(&if_stmt.condition, 0, Side::None);
        self.write(" then");
        self.newline();
        self.indent += 1;
        self.walk_block(&if_stmt.then_body);
        self.indent -= 1;
        match &if_stmt.else_clause {
            Some(ElseClause::If(else_if)) => {
                self.write("else");
                self.walk_if_stmt(else_if, false);
            }
            Some(ElseClause::Else(block)) => {
                self.write("else");
                self.newline();
                self.indent += 1;
                self.walk_block(block);
                self.indent -= 1;
            }
            None => {}
        }
        if emit_end {
            self.write("end");
        }
    }

    fn walk_expr(&mut self, expr: &Expr, parent_prec: u8, side: Side) {
        match expr {
            Expr::Named(name) => self.write(name.as_str()),
            Expr::Binary { lhs, op, rhs } => {
                let prec = op.precedence();
                let assoc = binary_assoc(op);
                let needs_parens = needs_parens(prec, parent_prec, assoc, side);

                if needs_parens {
                    self.write("(");
                }
                self.walk_expr(lhs, prec, Side::Left);
                self.write(" ");
                self.write(op.as_str());
                self.write(" ");
                self.walk_expr(rhs, prec, Side::Right);
                if needs_parens {
                    self.write(")");
                }
            }
            Expr::Unary { op, expr } => {
                let prec = UNARY_PRECEDENCE;
                let needs_parens = prec < parent_prec;
                if needs_parens {
                    self.write("(");
                }
                self.write(op.as_str());
                if op == &UnOp::Not {
                    self.write(" ");
                }
                // `-` followed by an operand that starts with `-` would print
                // as the comment `--`.
                let wrap_operand = op == &UnOp::Minus && prints_with_leading_minus(expr);
                if wrap_operand {
                    self.write("(");
                }
                self.walk_expr(expr, prec, Side::Right);
                if wrap_operand {
                    self.write(")");
                }
                if needs_parens {
                    self.write(")");
                }
            }
            Expr::Parenthesized(expr) => {
                self.write("(");
                self.walk_expr(expr, 0, Side::None);
                self.write(")");
            }
            Expr::FunctionCall { func, args } => {
                let prec = 9;
                let needs_parens = prec < parent_prec;
                if needs_parens {
                    self.write("(");
                }
                let func_needs_parens = needs_prefix_wrap(func);
                if func_needs_parens {
                    self.write("(");
                }
                self.walk_expr(func, prec, Side::Left);
                if func_needs_parens {
                    self.write(")");
                }
                self.write("(");
                self.write_punctuated(args, ", ", |p, arg| p.walk_expr(arg, 0, Side::None));
                self.write(")");
                if needs_parens {
                    self.write(")");
                }
            }
            Expr::MethodCall {
                object,
                method,
                args,
            } => {
                let prec = 9;
                let needs_parens = prec < parent_prec;
                if needs_parens {
                    self.write("(");
                }
                let object_needs_parens = needs_prefix_wrap(object);
                if object_needs_parens {
                    self.write("(");
                }
                self.walk_expr(object, prec, Side::Left);
                if object_needs_parens {
                    self.write(")");
                }
                self.write(":");
                self.write(method.as_str());
                self.write("(");
                self.write_punctuated(args, ", ", |p, arg| p.walk_expr(arg, 0, Side::None));
                self.write(")");
                if needs_parens {
                    self.write(")");
                }
            }
            Expr::IfElse {
                condition,
                then_expr,
                else_expr,
            } => {
                let prec = 0;
                let needs_parens = prec < parent_prec;
                if needs_parens {
                    self.write("(");
                }
                self.write("if ");
                self.walk_expr(condition, 0, Side::None);
                self.write(" then ");
                self.walk_expr(then_expr, 0, Side::None);
                self.write(" else ");
                self.walk_expr(else_expr, 0, Side::None);
                if needs_parens {
                    self.write(")");
                }
            }
            Expr::AnonymousFunction { params, body } => {
                let prec = 1;
                let needs_parens = prec < parent_prec;
                if needs_parens {
                    self.write("(");
                }
                self.write("function");
                self.write("(");
                self.write_params(params);
                self.write(")");
                self.newline();
                self.indent += 1;
                self.walk_block(body);
                self.indent -= 1;
                self.write("end");
                if needs_parens {
                    self.write(")");
                }
            }
            Expr::Field { base, field } => {
                let prec = 9;
                let needs_parens = prec < parent_prec;
                if needs_parens {
                    self.write("(");
                }
                let base_needs_parens = needs_prefix_wrap(base);
                if base_needs_parens {
                    self.write("(");
                }
                self.walk_expr(base, prec, Side::Left);
                if base_needs_parens {
                    self.write(")");
                }
                self.write(".");
                self.write(field.as_str());
                if needs_parens {
                    self.write(")");
                }
            }
            Expr::Index { base, index } => {
                let prec = 9;
                let needs_parens = prec < parent_prec;
                if needs_parens {
                    self.write("(");
                }
                let base_needs_parens = needs_prefix_wrap(base);
                if base_needs_parens {
                    self.write("(");
                }
                self.walk_expr(base, prec, Side::Left);
                if base_needs_parens {
                    self.write(")");
                }
                self.write("[");
                self.walk_expr(index, 0, Side::None);
                self.write("]");
                if needs_parens {
                    self.write(")");
                }
            }
            Expr::Table { items } => self.write_table(items),
            Expr::Vararg => self.write("..."),
            Expr::Literal(lit) => {
                // A negative number reads as a unary minus, so it binds like
                // one. For example, `(-2) ^ x` keeps its parentheses.
                let needs_parens =
                    prints_with_leading_minus(expr) && UNARY_PRECEDENCE < parent_prec;
                if needs_parens {
                    self.write("(");
                }
                self.write_literal(lit);
                if needs_parens {
                    self.write(")");
                }
            }
            Expr::Interpolation(parts) => self.write_interpolation(parts),
        }
    }

    fn write_interpolation(&mut self, parts: &[TemplatePart]) {
        self.write("`");
        for part in parts {
            match part {
                TemplatePart::Text(text) => self.write(&escape_template_text(text)),
                TemplatePart::Value(value) => {
                    self.write("{");
                    let start = self.out.len();
                    self.walk_expr(value, 0, Side::None);
                    // Luau rejects `{{` inside interpolated strings, so a value
                    // that starts with a table constructor gets a space first.
                    if self.out[start..].starts_with('{') {
                        self.out.insert(start, ' ');
                    }
                    self.write("}");
                }
            }
        }
        self.write("`");
    }

    fn write_params(&mut self, params: &[Typed<Parameter>]) {
        self.write_punctuated(params, ", ", |p, param| match param.as_ref() {
            Parameter::Regular(ident) => {
                p.write(ident.as_str());
                p.write_type_annotation(param.ty());
            }
            Parameter::Vararg => {
                p.write("...");
                p.write_type_annotation(param.ty());
            }
        });
    }

    fn write_type(&mut self, ty: &Type, parent_prec: TypePrecedence) {
        let prec = ty.precedence();
        let needs_parens = prec < parent_prec;

        if needs_parens {
            self.write("(");
        }

        match ty {
            Type::Nil => self.write("nil"),
            Type::String => self.write("string"),
            Type::Number => self.write("number"),
            Type::Boolean => self.write("boolean"),
            Type::Table => self.write("{ [any]: any }"),
            Type::Function => self.write("(...any) -> ...any"),
            Type::Thread => self.write("thread"),
            Type::Userdata => self.write("userdata"),
            Type::Vector => self.write("vector"),
            Type::Integer => self.write("integer"),
            Type::Buffer => self.write("buffer"),
            Type::Unknown => self.write("unknown"),
            Type::Any => self.write("any"),
            Type::Named(name) => self.write(name.as_str()),
            Type::Union(types) => {
                self.write_punctuated(types, " | ", |p, ty| {
                    p.write_type(ty, TypePrecedence::Union);
                });
            }
        }

        if needs_parens {
            self.write(")");
        }
    }

    fn write_type_annotation(&mut self, ty: Option<&Type>) {
        if let Some(ty) = ty {
            self.write(": ");
            self.write_type(ty, TypePrecedence::Lowest);
        }
    }

    fn write_literal(&mut self, lit: &Literal) {
        match lit {
            Literal::Nil => self.write("nil"),
            Literal::Integer(num) => {
                if *num == i64::MIN {
                    // Luau reads `-9223372036854775808i` as the negation of a
                    // literal that overflows. The hex form wraps to the
                    // minimum instead.
                    self.write("0x8000000000000000i");
                } else {
                    self.write(&format!("{num}i"));
                }
            }
            Literal::Float(num) => {
                let rendered = if num.is_nan() {
                    "(0/0)".to_string()
                } else if num.is_infinite() {
                    if num.is_sign_positive() {
                        "math.huge".to_string()
                    } else {
                        "-math.huge".to_string()
                    }
                } else {
                    num.to_string()
                };
                self.write(&rendered);
            }
            Literal::String(value) => match choose_string_style(value) {
                StringStyle::Quoted => {
                    self.write("\"");
                    self.write(&escape_bytes(value.as_ref()));
                    self.write("\"");
                }
                StringStyle::Long { level } => {
                    let text = value
                        .as_utf8()
                        .expect("long string style requires valid UTF-8");
                    self.write_long_string(text, level);
                }
            },
            Literal::Bool(value) => self.write(if *value { "true" } else { "false" }),
        }
    }

    fn write_long_string(&mut self, value: &str, level: usize) {
        let eq = "=".repeat(level);
        self.write(&format!("[{eq}["));
        if value.starts_with('\n') {
            self.out.push('\n');
        }
        self.out.push_str(value);
        self.out.push_str(&format!("]{}]", eq));
        self.line_start = false;
    }

    fn write_table(&mut self, items: &[TableItem]) {
        if items.is_empty() {
            self.write("{}");
            return;
        }

        self.write("{");
        self.newline();
        self.indent += 1;
        for (i, item) in items.iter().enumerate() {
            self.write("");
            match item {
                TableItem::Named { name, value } => {
                    self.write(name.as_str());
                    self.write(" = ");
                    self.walk_expr(value, 0, Side::None);
                }
                TableItem::Indexed { index, value } => {
                    self.write("[");
                    self.walk_expr(index, 0, Side::None);
                    self.write("] = ");
                    self.walk_expr(value, 0, Side::None);
                }
                TableItem::Implicit { value } => {
                    self.walk_expr(value, 0, Side::None);
                }
            }
            if i + 1 < items.len() {
                self.write(",");
            }
            self.newline();
        }
        self.indent -= 1;
        self.write("}");
    }

    fn write(&mut self, s: &str) {
        if self.line_start {
            for _ in 0..self.indent {
                self.out.push_str("    ");
            }
            self.line_start = false;
        }
        self.out.push_str(s);
    }

    fn write_punctuated<T>(&mut self, items: &[T], sep: &str, mut f: impl FnMut(&mut Self, &T)) {
        for (i, item) in items.iter().enumerate() {
            if i > 0 {
                self.write(sep);
            }
            f(self, item);
        }
    }

    fn newline(&mut self) {
        self.out.push('\n');
        self.line_start = true;
    }
}

/// Returns whether `expr` prints with `-` as its first character.
///
/// Negative literals print that way, except the minimum integer, which prints
/// in hex, and `nan`, which prints as `(0/0)`.
fn prints_with_leading_minus(expr: &Expr) -> bool {
    match expr {
        Expr::Unary {
            op: UnOp::Minus, ..
        } => true,
        Expr::Literal(Literal::Float(value)) => value.is_sign_negative() && !value.is_nan(),
        Expr::Literal(Literal::Integer(value)) => *value < 0 && *value != i64::MIN,
        _ => false,
    }
}

const fn needs_parens(prec: u8, parent_prec: u8, assoc: Assoc, side: Side) -> bool {
    prec < parent_prec
        || (prec == parent_prec
            && matches!(
                (assoc, side),
                (Assoc::Left, Side::Right) | (Assoc::Right, Side::Left)
            ))
}

const fn needs_prefix_wrap(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Literal(_)
            | Expr::Interpolation(_)
            | Expr::Table { .. }
            | Expr::AnonymousFunction { .. }
            | Expr::IfElse { .. }
    )
}

/// Escapes text for the inside of an interpolated string.
///
/// Backticks and opening braces get a backslash. Double quotes stay as they
/// are. Printable non-ASCII characters stay as they are when the text is
/// valid UTF-8. Every other byte uses the quoted string escapes.
fn escape_template_text(text: &ByteString) -> String {
    let Some(text) = text.as_utf8() else {
        return text
            .as_ref()
            .iter()
            .map(|&byte| escape_template_byte(byte))
            .collect();
    };

    let mut out = String::with_capacity(text.len());
    for ch in text.chars() {
        if ch.is_ascii() {
            out.push_str(&escape_template_byte(ch as u8));
        } else if ch.is_control() {
            out.push_str(&escape_bytes(ch.to_string()));
        } else {
            out.push(ch);
        }
    }
    out
}

/// Escapes one byte for the inside of an interpolated string.
fn escape_template_byte(byte: u8) -> String {
    match byte {
        b'`' => "\\`".to_string(),
        b'{' => "\\{".to_string(),
        b'"' => "\"".to_string(),
        _ => escape_bytes([byte]),
    }
}

/// Binding strength of unary operators. Only `^` binds tighter.
const UNARY_PRECEDENCE: u8 = 7;

const fn binary_assoc(op: &BinOp) -> Assoc {
    match op {
        BinOp::Concat | BinOp::Pow => Assoc::Right,
        _ => Assoc::Left,
    }
}

/// Extra style cost for the brackets around a long string.
const LONG_STRING_STYLE_COST: usize = 8;

/// Extra style cost for each escaped newline in a quoted string.
const QUOTED_NEWLINE_STYLE_COST: usize = 8;

/// Source form selected for one runtime string literal.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum StringStyle {
    /// A quoted string with byte escapes.
    Quoted,
    /// A long string using the given bracket level.
    Long { level: usize },
}

/// Returns the quoted contents length without allocating the escaped string.
fn escaped_len(bytes: &[u8]) -> usize {
    bytes
        .iter()
        .map(|byte| match byte {
            b'\\' | b'\n' | b'\r' | b'\t' | b'"' => 2,
            0x20..=0x7E => 1,
            _ => 4,
        })
        .sum()
}

/// Returns text when a byte string can be emitted verbatim as a long string.
fn long_string_text(value: &ByteString) -> Option<&str> {
    let text = value.as_utf8()?;
    let safe_controls = value
        .as_ref()
        .iter()
        .all(|byte| matches!(byte, b'\n' | b'\t' | 0x20..=0x7E) || *byte >= 0x80);
    safe_controls.then_some(text)
}

/// Returns the minimum bracket level whose closing delimiter first appears
/// right after `text`.
///
/// Text that ends in `]` joins with the closing delimiter, so the check runs on
/// the whole literal.
fn long_string_level(text: &str) -> usize {
    for level in 0..=text.len() {
        let closing = format!("]{}]", "=".repeat(level));
        let literal = format!("{text}{closing}");
        if literal.find(&closing) == Some(text.len()) {
            return level;
        }
    }

    unreachable!("a delimiter longer than the string cannot occur in it")
}

/// Returns the source length of one long string literal.
fn long_string_len(text: &str, level: usize) -> usize {
    let delimiters = 4 + level * 2;
    let leading_newline = usize::from(text.starts_with('\n'));
    delimiters + leading_newline + text.len()
}

/// Selects the clearer byte-preserving source form for one string.
fn choose_string_style(value: &ByteString) -> StringStyle {
    let Some(text) = long_string_text(value) else {
        return StringStyle::Quoted;
    };

    let level = long_string_level(text);
    let newline_count = value.as_ref().iter().filter(|byte| **byte == b'\n').count();
    let quoted_cost = 2 + escaped_len(value.as_ref()) + newline_count * QUOTED_NEWLINE_STYLE_COST;
    let long_cost = long_string_len(text, level) + LONG_STRING_STYLE_COST;

    if long_cost < quoted_cost {
        StringStyle::Long { level }
    } else {
        StringStyle::Quoted
    }
}

#[cfg(test)]
mod tests {
    use indoc::indoc;

    use super::{
        AstPrinter, StringStyle, choose_string_style, escape_bytes, escaped_len, long_string_level,
        long_string_text, print,
    };
    use crate::ast::{Block, Expr, Identifier, Literal, Stmt, Type, TypePrecedence, Typed};
    use crate::common::ByteString;
    use crate::operator::{BinOp, UnOp};

    fn render_type(ty: &Type) -> String {
        let mut printer = AstPrinter::new();
        printer.write_type(ty, TypePrecedence::Lowest);
        printer.finish()
    }

    /// Broad table metadata prints as a legal Luau table annotation.
    #[test]
    fn prints_broad_table_type() {
        assert_eq!(render_type(&Type::Table), "{ [any]: any }");
    }

    #[test]
    fn prints_luau_integer_literals_with_suffix() {
        let block = Block::with_stmts(vec![Stmt::Return {
            values: vec![
                Expr::Literal(Literal::Float(42.0)),
                Expr::Literal(Literal::Integer(42)),
                Expr::Literal(Literal::Integer(-42)),
            ],
        }]);

        assert_eq!(print(&block), "return 42, 42i, -42i\n");
    }

    /// Prints one expression as a return value.
    fn render_expr(expr: Expr) -> String {
        print(&Block::with_stmts(vec![Stmt::Return {
            values: vec![expr],
        }]))
    }

    /// Luau integers have no arithmetic operators, so the minimum prints as a
    /// single hex literal.
    #[test]
    fn prints_min_luau_integer_as_hex_literal() {
        assert_eq!(
            render_expr(Expr::integer(i64::MIN)),
            "return 0x8000000000000000i\n"
        );
    }

    /// Negating a negative literal keeps the operand apart from the minus.
    #[test]
    fn negated_negative_literals_do_not_emit_comment() {
        assert_eq!(
            render_expr(Expr::unary(UnOp::Minus, Expr::float(-1.0))),
            "return -(-1)\n"
        );
        assert_eq!(
            render_expr(Expr::unary(UnOp::Minus, Expr::float(-0.0))),
            "return -(-0)\n"
        );
        assert_eq!(
            render_expr(Expr::unary(UnOp::Minus, Expr::float(f64::NEG_INFINITY))),
            "return -(-math.huge)\n"
        );
        assert_eq!(
            render_expr(Expr::unary(UnOp::Minus, Expr::integer(-4))),
            "return -(-4i)\n"
        );
    }

    /// Literals that print without a leading minus need no parentheses.
    #[test]
    fn negated_literals_without_leading_minus_stay_bare() {
        assert_eq!(
            render_expr(Expr::unary(UnOp::Minus, Expr::float(1.0))),
            "return -1\n"
        );
        assert_eq!(
            render_expr(Expr::unary(UnOp::Minus, Expr::float(f64::NAN))),
            "return -(0/0)\n"
        );
        assert_eq!(
            render_expr(Expr::unary(UnOp::Minus, Expr::integer(i64::MIN))),
            "return -0x8000000000000000i\n"
        );
    }

    /// A negative literal as a `^` base keeps its parentheses.
    #[test]
    fn negative_pow_base_is_parenthesized() {
        let y = || Expr::named("y");
        assert_eq!(
            render_expr(Expr::binary(Expr::float(-2.0), BinOp::Pow, y())),
            "return (-2) ^ y\n"
        );
        assert_eq!(
            render_expr(Expr::binary(
                Expr::float(f64::NEG_INFINITY),
                BinOp::Pow,
                y()
            )),
            "return (-math.huge) ^ y\n"
        );
        assert_eq!(
            render_expr(Expr::binary(y(), BinOp::Pow, Expr::float(-2.0))),
            "return y ^ (-2)\n"
        );
        assert_eq!(
            render_expr(Expr::binary(Expr::float(2.0), BinOp::Pow, y())),
            "return 2 ^ y\n"
        );
    }

    /// Negative literals in looser operators need no parentheses.
    #[test]
    fn negative_literal_in_sum_stays_bare() {
        let sum = Expr::binary(Expr::float(-2.0), BinOp::Sub, Expr::float(-3.0));
        assert_eq!(render_expr(sum), "return -2 - -3\n");
    }

    #[test]
    fn double_unary_minus_does_not_emit_comment() {
        let block = Block::with_stmts(vec![Stmt::Return {
            values: vec![Expr::Unary {
                op: UnOp::Minus,
                expr: Box::new(Expr::Unary {
                    op: UnOp::Minus,
                    expr: Box::new(Expr::Named("x".into())),
                }),
            }],
        }]);

        assert_eq!(print(&block), "return -(-x)\n");
    }

    /// Optional broad function metadata keeps the function type parenthesized.
    #[test]
    fn prints_optional_function_type_with_function_parenthesized() {
        let ty = Type::Union(vec![Type::Function, Type::Nil]);

        assert_eq!(render_type(&ty), "((...any) -> ...any) | nil");
    }

    /// Prints one byte string as a return value.
    fn render_string(value: ByteString) -> String {
        let block = Block::with_stmts(vec![Stmt::Return {
            values: vec![Expr::Literal(Literal::String(value))],
        }]);
        print(&block)
    }

    #[test]
    fn escape_preserves_high_byte_values() {
        assert_eq!(escape_bytes(&[b'A', 0x80, 0xFF]), "A\\128\\255");
    }

    /// Numeric escapes use fixed widths before literal digits.
    #[test]
    fn numeric_escapes_cannot_consume_following_digits() {
        assert_eq!(escape_bytes(&[1, b'2', 0, b'3', 0x80]), "\\0012\\0003\\128");
    }

    #[test]
    fn escaped_len_plain_ascii() {
        assert_eq!(escaped_len(b"hello"), 5);
    }

    #[test]
    fn escaped_len_special_chars() {
        assert_eq!(escaped_len(b"\n"), 2);
        assert_eq!(escaped_len(b"\\"), 2);
        assert_eq!(escaped_len(b"\""), 2);
    }

    #[test]
    fn escaped_len_high_bytes() {
        assert_eq!(escaped_len(&[0x80, 0xFF]), 8);
    }

    #[test]
    fn long_string_level_plain() {
        assert_eq!(long_string_level("hello world"), 0);
    }

    /// A trailing `]` would join `]]` and close the string one byte early.
    #[test]
    fn long_string_level_avoids_trailing_bracket() {
        assert_eq!(long_string_level("end]"), 1);
        assert_eq!(long_string_level("end]="), 0);
        assert_eq!(long_string_level("end]=]"), 2);
    }

    #[test]
    fn long_string_ending_in_bracket_closes_after_text() {
        let printed = render_string(ByteString::from("line one\nline two\nline three\nend]"));

        assert_eq!(
            printed,
            "return [=[line one\nline two\nline three\nend]]=]\n"
        );
    }

    #[test]
    fn long_string_level_skips_used_delimiters() {
        assert_eq!(long_string_level("a]]b]=]c"), 2);
    }

    /// Delimiter selection does not decide whether long syntax is safe.
    #[test]
    fn long_string_level_only_selects_the_delimiter() {
        assert_eq!(long_string_level("line1\r\nline2\0"), 0);
    }

    /// Unsafe source bytes cannot use long syntax.
    #[test]
    fn long_string_text_rejects_changed_or_unsafe_bytes() {
        assert!(long_string_text(&ByteString::from("line1\r\nline2")).is_none());
        assert!(long_string_text(&ByteString::from("has\0null")).is_none());
        assert!(long_string_text(&ByteString::from(vec![0xFF])).is_none());
        assert!(long_string_text(&ByteString::from(vec![1])).is_none());
    }

    /// One short newline does not justify long syntax.
    #[test]
    fn short_single_newline_uses_quoted_style() {
        let value = ByteString::from("x\ny");

        assert_eq!(choose_string_style(&value), StringStyle::Quoted);
        assert_eq!(render_string(value), "return \"x\\ny\"\n");
    }

    /// Text describing escaped source remains quoted.
    #[test]
    fn escaped_source_text_uses_quoted_style() {
        let value = ByteString::from("\"x\\ny\"");

        assert_eq!(choose_string_style(&value), StringStyle::Quoted);
        assert_eq!(render_string(value), "return \"\\\"x\\\\ny\\\"\"\n");
    }

    /// Several lines justify long syntax.
    #[test]
    fn multiline_text_uses_long_style() {
        let value = ByteString::from("alpha\nbeta\ngamma");

        assert_eq!(choose_string_style(&value), StringStyle::Long { level: 0 });
        assert_eq!(render_string(value), "return [[alpha\nbeta\ngamma]]\n");
    }

    /// An extra source newline protects a leading value newline.
    #[test]
    fn leading_newline_is_preserved_in_long_style() {
        let value = ByteString::from("\nalpha\nbeta");

        assert_eq!(choose_string_style(&value), StringStyle::Long { level: 0 });
        assert_eq!(render_string(value), "return [[\n\nalpha\nbeta]]\n");
    }

    /// Short UTF-8 text remains byte-exact when quoted.
    #[test]
    fn short_utf8_text_uses_byte_preserving_quotes() {
        let value = ByteString::from("☺");

        assert_eq!(choose_string_style(&value), StringStyle::Quoted);
        assert_eq!(render_string(value), "return \"\\226\\152\\186\"\n");
    }

    /// Invalid UTF-8 always uses numeric byte escapes.
    #[test]
    fn invalid_utf8_uses_byte_preserving_quotes() {
        let value = ByteString::from(vec![0x80, 0xFF]);

        assert_eq!(choose_string_style(&value), StringStyle::Quoted);
        assert_eq!(render_string(value), "return \"\\128\\255\"\n");
    }

    /// Long text with many escapes benefits from long syntax.
    #[test]
    fn heavily_escaped_text_uses_long_style() {
        let value = ByteString::from("\t".repeat(90));

        assert_eq!(choose_string_style(&value), StringStyle::Long { level: 0 });
    }

    /// Does not print ambiguous '(a)(b)' syntax.
    #[test]
    fn does_not_print_ambiguous_syntax() {
        let block = Block::with_stmts(vec![
            Stmt::LocalDeclaration {
                names: vec![Typed::untyped(Identifier::new("x"))],
                values: vec![Expr::named("f")],
            },
            Stmt::Expression {
                expr: Expr::call(Expr::parenthesized(Expr::named("g")), Vec::new()),
            },
        ]);

        // notice the semicolon after `x = f`
        assert_eq!(
            print(&block),
            indoc! {"
                local x = f;
                (g)()
            "}
        );
    }
}
