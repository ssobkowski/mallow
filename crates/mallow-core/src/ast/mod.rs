#[cfg(feature = "ai")]
pub(crate) mod visitor;

use smol_str::SmolStr;

use crate::common::ByteString;
use crate::operator::{BinOp, CompoundBinOp, UnOp};

/// A source-level type recovered from bytecode metadata.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Type {
    /// The `nil` type.
    Nil,
    /// The `string` type.
    String,
    /// The `number` type.
    Number,
    /// The `boolean` type.
    Boolean,
    /// The broad table type.
    Table,
    /// The broad function type.
    Function,
    /// The `thread` type.
    Thread,
    /// The `userdata` type.
    Userdata,
    /// The `vector` type.
    Vector,
    /// The `integer` type.
    Integer,
    /// The `buffer` type.
    Buffer,
    /// The `unknown` type.
    Unknown,
    /// The `any` type.
    Any,
    /// A named userdata type.
    Named(SmolStr),
    /// An optional bytecode type represented as a union with `nil`.
    Union(Vec<Type>),
}

/// Binding strength used when printing a type inside another type.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum TypePrecedence {
    /// Allows every type form without parentheses.
    Lowest = 0,
    /// Parenthesizes surrounding function types.
    Function = 1,
    /// Parenthesizes surrounding union and function types.
    Union = 2,
    /// Atomic type that never needs parentheses.
    Primary = 3,
}

impl Type {
    /// Returns the binding strength used when emitting a nested type.
    pub const fn precedence(&self) -> TypePrecedence {
        match self {
            Self::Function => TypePrecedence::Function,
            Self::Union(_) => TypePrecedence::Union,
            _ => TypePrecedence::Primary,
        }
    }
}

/// An identifier such as `foo`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Identifier(pub SmolStr);

impl Identifier {
    /// Creates a new identifier from any string-like input.
    pub fn new(name: impl Into<SmolStr>) -> Self {
        Self(name.into())
    }

    /// Returns the identifier as `&str`.
    pub fn as_str(&self) -> &str {
        self.0.as_str()
    }
}

impl<T> From<T> for Identifier
where
    T: Into<SmolStr>,
{
    fn from(value: T) -> Self {
        Identifier::new(value)
    }
}

/// Represents a block of statements.
#[derive(Debug, Clone, PartialEq)]
pub struct Block {
    /// Statements in lexical order.
    pub stmts: Vec<Stmt>,
}

impl Block {
    /// Creates a block with pre-populated statements.
    pub fn with_stmts(stmts: Vec<Stmt>) -> Self {
        Self { stmts }
    }

    /// Returns an iterator over statements in this block.
    pub fn stmts(&self) -> impl Iterator<Item = &Stmt> {
        self.stmts.iter()
    }
}

/// A standalone statement.
#[derive(Debug, Clone, PartialEq)]
pub enum Stmt {
    /// Assignment, e.g. `a, b = 1, 2`.
    Assignment {
        /// Left-hand side expressions.
        lhs: Vec<Expr>,
        /// Right-hand side expressions.
        rhs: Vec<Expr>,
    },
    /// `break`.
    Break,
    /// A single line comment.
    Comment {
        /// The comment text.
        text: String,
    },
    /// Compount assignment statement, e.g. `a += 5`
    CompoundAssignment {
        /// Left-hand side expression.
        lhs: Expr,
        /// Operator.
        op: CompoundBinOp,
        /// Right-hand side expression.
        rhs: Expr,
    },
    /// `continue`.
    Continue,
    /// `do ... end`.
    Do {
        /// Body of the do-block.
        body: Block,
    },
    /// Standalone expression statement.
    Expression {
        /// Expression being evaluated.
        expr: Expr,
    },
    /// Generic `for ... in ... do`.
    GenericFor {
        /// Iteration variables.
        vars: Vec<Identifier>,
        /// Iterator/source expressions.
        exprs: Vec<Expr>,
        /// Loop body.
        body: Block,
    },
    /// `if ... then ... [else ...] end`.
    If(If),
    /// `local function name(params) body end`.
    LocalFunction {
        /// Function name.
        name: Identifier,
        /// Function parameters.
        params: Vec<Typed<Parameter>>,
        /// Function body.
        body: Block,
    },
    /// `local a, b = ...`.
    LocalDeclaration {
        /// Declared local names with optional types.
        names: Vec<Typed<Identifier>>,
        /// Optional initial values.
        values: Vec<Expr>,
    },
    /// Numeric `for`.
    NumericFor {
        /// Loop variable.
        var: Identifier,
        /// Start expression.
        start: Expr,
        /// End expression.
        end: Expr,
        /// Optional step expression.
        step: Option<Expr>,
        /// Loop body.
        body: Block,
    },
    /// `return ...`.
    Return {
        /// Returned values.
        values: Vec<Expr>,
    },
    /// `while ... do ... end`.
    While {
        /// Loop condition.
        condition: Expr,
        /// Loop body.
        body: Block,
    },
    /// `repeat ... until ...` loop.
    RepeatUntil {
        /// Loop condition.
        condition: Expr,
        /// Loop body.
        body: Block,
    },
}

impl Stmt {
    /// Returns whether the statement begins with a '('
    pub fn starts_with_paren(&self) -> bool {
        match self {
            Stmt::Expression { expr } => expr.starts_with_paren(),
            Stmt::Assignment { lhs, .. } => lhs.first().is_some_and(Expr::starts_with_paren),
            Stmt::CompoundAssignment { lhs, .. } => lhs.starts_with_paren(),
            _ => false,
        }
    }
}

/// An if statement.
#[derive(Debug, Clone, PartialEq)]
pub struct If {
    /// Condition expression.
    pub condition: Expr,
    /// Then branch body.
    pub then_body: Block,
    /// Optional else clause.
    pub else_clause: Option<ElseClause>,
}

/// An else clause.
#[derive(Debug, Clone, PartialEq)]
pub enum ElseClause {
    /// Elseif clause.
    If(Box<If>),
    /// Else clause.
    Else(Block),
}

/// An expression node.
#[derive(Debug, Clone, PartialEq)]
pub enum Expr {
    /// Identifier reference.
    Named(Identifier),
    /// Binary expression.
    Binary {
        /// Left operand.
        lhs: Box<Expr>,
        /// Binary operator.
        op: BinOp,
        /// Right operand.
        rhs: Box<Expr>,
    },
    /// Unary expression.
    Unary {
        /// Unary operator.
        op: UnOp,
        /// Operand expression.
        expr: Box<Expr>,
    },
    /// An explicitly parenthesized expression.
    Parenthesized(Box<Expr>),
    /// Function call expression.
    FunctionCall {
        /// Callee expression.
        func: Box<Expr>,
        /// Call arguments.
        args: Vec<Expr>,
    },
    /// Method call expression (`obj:method(...)`).
    MethodCall {
        /// Method receiver/object.
        object: Box<Expr>,
        /// Method name.
        method: Identifier,
        /// Method arguments.
        args: Vec<Expr>,
    },
    /// Luau if-expression (`if cond then a else b`).
    IfElse {
        /// Condition expression.
        condition: Box<Expr>,
        /// Then branch value.
        then_expr: Box<Expr>,
        /// Else branch value.
        else_expr: Box<Expr>,
    },
    /// Anonymous function expression.
    AnonymousFunction {
        /// Function parameters.
        params: Vec<Typed<Parameter>>,
        /// Function body.
        body: Block,
    },
    /// Field access (`base.field`).
    Field {
        /// Base expression.
        base: Box<Expr>,
        /// Field identifier.
        field: Identifier,
    },
    /// Index access (`base[index]`).
    Index {
        /// Base expression.
        base: Box<Expr>,
        /// Index expression.
        index: Box<Expr>,
    },
    /// Table constructor expression.
    Table {
        /// Table items.
        items: Vec<TableItem>,
    },
    /// Vararg expression (`...`).
    Vararg,
    /// Literal expression.
    Literal(Literal),
    /// Interpolated string (`` `a{x}b` ``).
    Interpolation(Vec<TemplatePart>),
}

impl Expr {
    pub const fn nil() -> Self {
        Self::Literal(Literal::Nil)
    }

    pub const fn boolean(value: bool) -> Self {
        Self::Literal(Literal::Bool(value))
    }

    pub const fn float(value: f64) -> Self {
        Self::Literal(Literal::Float(value))
    }

    pub const fn integer(value: i64) -> Self {
        Self::Literal(Literal::Integer(value))
    }

    pub fn string(value: impl Into<ByteString>) -> Self {
        Self::Literal(Literal::String(value.into()))
    }

    pub fn named(name: impl Into<Identifier>) -> Self {
        Self::Named(name.into())
    }

    pub fn binary(lhs: Expr, op: BinOp, rhs: Expr) -> Self {
        Self::Binary {
            lhs: Box::new(lhs),
            op,
            rhs: Box::new(rhs),
        }
    }

    pub fn unary(op: UnOp, expr: Expr) -> Self {
        Self::Unary {
            op,
            expr: Box::new(expr),
        }
    }

    pub fn parenthesized(expr: Expr) -> Self {
        Self::Parenthesized(Box::new(expr))
    }

    pub fn call(func: Expr, args: Vec<Expr>) -> Self {
        Self::FunctionCall {
            func: Box::new(func),
            args,
        }
    }

    /// Returns whether this expression begins with '('
    pub fn starts_with_paren(&self) -> bool {
        match self {
            Expr::Parenthesized(_) => true,
            Expr::FunctionCall { func: base, .. }
            | Expr::MethodCall { object: base, .. }
            | Expr::Index { base, .. }
            | Expr::Field { base, .. } => base.needs_parens_as_prefix() || base.starts_with_paren(),
            _ => false,
        }
    }

    /// Returns whether this expression needs parentheses as prefix.
    pub fn needs_parens_as_prefix(&self) -> bool {
        !matches!(
            self,
            Expr::Named(_)
                | Expr::Parenthesized(_)
                | Expr::FunctionCall { .. }
                | Expr::MethodCall { .. }
                | Expr::Index { .. }
                | Expr::Field { .. }
        )
    }
}

/// One piece of an interpolated string.
#[derive(Debug, Clone, PartialEq)]
pub enum TemplatePart {
    /// Raw text, printed with escapes.
    Text(ByteString),
    /// A value printed inside braces.
    Value(Expr),
}

/// Literal values.
#[derive(Debug, Clone, PartialEq)]
pub enum Literal {
    /// `nil`.
    Nil,
    /// Luau integer literal.
    Integer(i64),
    /// Float literal.
    Float(f64),
    /// Byte-exact string literal.
    String(ByteString),
    /// Boolean literal.
    Bool(bool),
}

/// A field in a table constructor.
#[derive(Debug, Clone, PartialEq)]
pub enum TableItem {
    /// Named field (`foo = value`).
    Named { name: Identifier, value: Expr },
    /// Indexed field (`[key] = value`).
    Indexed { index: Expr, value: Expr },
    /// Implicit array-style field (`value`).
    Implicit { value: Expr },
}

/// Function parameter.
#[derive(Debug, Clone, PartialEq)]
pub enum Parameter {
    /// Regular parameter name with an optional type.
    Regular(Identifier),
    /// Typed vararg parameter (`...`).
    Vararg,
}

/// A wrapper for a node with an optional type annotation.
#[derive(Debug, Clone, PartialEq)]
pub struct Typed<T> {
    node: T,
    ty: Option<Type>,
}

impl<T> Typed<T> {
    pub const fn new(node: T, ty: Type) -> Self {
        Self { node, ty: Some(ty) }
    }

    pub fn maybe(node: T, ty: Option<Type>) -> Self {
        match ty {
            Some(ty) => Self::new(node, ty),
            None => Self::untyped(node),
        }
    }

    pub const fn untyped(node: T) -> Self {
        Self { node, ty: None }
    }

    pub const fn as_ref(&self) -> &T {
        &self.node
    }

    pub const fn as_mut(&mut self) -> &mut T {
        &mut self.node
    }

    pub const fn ty(&self) -> Option<&Type> {
        self.ty.as_ref()
    }
}
