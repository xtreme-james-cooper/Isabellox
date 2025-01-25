package com.craftinginterpreters.lox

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