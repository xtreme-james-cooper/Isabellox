package com.craftinginterpreters.lox

sealed class Value {
    data class BOOLEAN(val value: Boolean): Value()
    data class NUMBER(val value: Double): Value()
    data class STRING(val value: String): Value()
    data object NILV: Value()
}