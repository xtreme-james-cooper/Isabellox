package com.craftinginterpreters.lox

class Name(val name: String, val line: Int)

sealed class Decl<Binder> {
    data class Class<Binder>(
        val name: Binder, 
        val superclass: Name?, 
        val methods: List<Function<Binder>>
    ) : Decl<Binder>()
    data class Function<Binder>(
        val name: Binder, 
        val params: List<Binder>, 
        val body: List<Decl<Binder>>
    ) : Decl<Binder>()
    data class Var<Binder>(val name: Binder, val initializer: Expr<Binder>) : Decl<Binder>()
    data class Statement<Binder>(val stmt: Stmt<Binder>) : Decl<Binder>()
}

sealed class Stmt<Binder> {
    data class Block<Binder>(val statements: List<Decl<Binder>>) : Stmt<Binder>()
    data class Expression<Binder>(val expression: Expr<Binder>) : Stmt<Binder>()
    data class If<Binder>(
        val condition: Expr<Binder>, 
        val thenBranch: Stmt<Binder>, 
        val elseBranch: Stmt<Binder>
    ) : Stmt<Binder>()
    data class Print<Binder>(val expression: Expr<Binder>) : Stmt<Binder>()
    data class Return<Binder>(val line: Int, val value: Expr<Binder>?) : Stmt<Binder>()
    data class While<Binder>(val condition: Expr<Binder>, val body: Stmt<Binder>) : Stmt<Binder>()
}

sealed class Expr<Binder> {
    data class Assign<Binder>(val name: Binder, val value: Expr<Binder>) : Expr<Binder>()
    data class Binary<Binder>(
        val left: Expr<Binder>, 
        val operator: Binop, 
        val line: Int, 
        val right: Expr<Binder>
    ) : Expr<Binder>()
    data class Call<Binder>(
        val callee: Expr<Binder>, 
        val line: Int, 
        val arguments: List<Expr<Binder>>
    ) : Expr<Binder>()
    data class Get<Binder>(val obj: Expr<Binder>, val name: Name) : Expr<Binder>()
    data class Grouping<Binder>(val expression: Expr<Binder>) : Expr<Binder>()
    data class Literal<Binder>(val value: LiteralValue) : Expr<Binder>()
    data class Logical<Binder>(
        val left: Expr<Binder>, 
        val operator: LogicalOp, 
        val right: Expr<Binder>
    ) : Expr<Binder>()
    data class Set<Binder>(
        val obj: Expr<Binder>, 
        val name: Name, 
        val value: Expr<Binder>
    ) : Expr<Binder>()
    data class Super<Binder>(val name: Name, val method: Name) : Expr<Binder>()
    data class This<Binder>(val name: Name) : Expr<Binder>()
    data class Unary<Binder>(
        val operator: Unop, 
        val line: Int, 
        val right: Expr<Binder>
    ) : Expr<Binder>()
    data class Variable<Binder>(val name: Binder) : Expr<Binder>()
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