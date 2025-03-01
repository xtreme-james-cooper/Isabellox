theory Syntax
  imports Main
begin

class Name(val name: String, val line: Int)

sealed class Decl {
    data class Class(
        val name: Name, 
        val superclass: Name?, 
        val methods: List<Function>
    ) : Decl()
    data class Function(
        val name: Name, 
        val params: List<Name>, 
        val body: List<Decl>
    ) : Decl()
    data class Var(val name: Name, val initializer: Expr) : Decl()
    data class Statement(val stmt: Stmt) : Decl()
}

sealed class Stmt {
    data class Block(val statements: List<Decl>) : Stmt()
    data class Expression(val expression: Expr) : Stmt()
    data class If(
        val condition: Expr, 
        val thenBranch: Stmt, 
        val elseBranch: Stmt
    ) : Stmt()
    data class Print(val expression: Expr) : Stmt()
    data class Return(val line: Int, val value: Expr?) : Stmt()
    data class While(val condition: Expr, val body: Stmt) : Stmt()
}

sealed class Expr {
    data class Assign(val name: Name, val value: Expr) : Expr()
    data class Binary(
        val left: Expr, 
        val operator: Binop, 
        val line: Int, 
        val right: Expr
    ) : Expr()
    data class Call(
        val callee: Expr, 
        val line: Int, 
        val arguments: List<Expr>
    ) : Expr()
    data class Get(val obj: Expr, val name: Name) : Expr()
    data class Grouping(val expression: Expr) : Expr()
    data class Literal(val value: LiteralValue) : Expr()
    data class Logical(
        val left: Expr, 
        val operator: LogicalOp, 
        val right: Expr
    ) : Expr()
    data class Set(
        val obj: Expr, 
        val name: Name, 
        val value: Expr
    ) : Expr()
    data class Super(val name: Name, val method: Name) : Expr()
    data class This(val name: Name) : Expr()
    data class Unary(
        val operator: Unop, 
        val line: Int, 
        val right: Expr
    ) : Expr()
    data class Variable(val name: Name) : Expr()
}

sealed class LiteralValue {
    data object NIL: LiteralValue()
    data class BOOLEAN(val value: Boolean): LiteralValue()
    data class NUMBER(val value: Double): LiteralValue()
    data class STRING(val value: String): LiteralValue()
}

sealed class Binop {
    data object Plus : Binop()
    data object Minus : Binop()
    data object Times : Binop()
    data object Div : Binop()
    data object GT : Binop()
    data object GTE : Binop()
    data object LT : Binop()
    data object LTE : Binop()
    data object Eq : Binop()
    data object Neq : Binop()
}

sealed class LogicalOp {
    data object And : LogicalOp()
    data object Or : LogicalOp()
}

sealed class Unop {
    data object Not : Unop()
    data object Neg : Unop()
}

end