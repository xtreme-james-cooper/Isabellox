package com.craftinginterpreters.lox

import java.util.*

sealed class Decl {
    class Class(val name: Token, val superclass: Optional<Expr.Variable>, val methods: List<Function>) : Decl()
    class Function(val name: Token, val params: List<Token>, val body: List<Decl>) : Decl()
    class Var(val name: Token, val initializer: Optional<Expr>) : Decl()
    class Statement(val stmt: Stmt) : Decl()
}