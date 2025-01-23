package com.craftinginterpreters.lox

import java.util.*

sealed class Decl {
    data class Class(val name: Token, val superclass: Optional<Expr.Variable>, val methods: List<Function>) : Decl()
    data class Function(val name: Token, val params: List<Token>, val body: List<Decl>) : Decl()
    data class Var(val name: Token, val initializer: Optional<Expr>) : Decl()
    data class Statement(val stmt: Stmt) : Decl()
}