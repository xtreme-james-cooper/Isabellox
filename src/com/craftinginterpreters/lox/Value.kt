package com.craftinginterpreters.lox

sealed class Value {
    data class BOOLEAN(val value: Boolean): Value()
    data class NUMBER(val value: Double): Value()
    data class STRING(val value: String): Value()
    data object NIL: Value()
    data class FUNCTION(
        override val arity: Int,
        private val name: String,
        override val call: (interpreter: Interpreter, arguments: List<Value>) -> Value
    ): Value(), LoxCallable {
        override fun toString(): String = name
    }
}