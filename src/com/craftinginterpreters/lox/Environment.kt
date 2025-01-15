package com.craftinginterpreters.lox

class Environment(private val enclosing: Environment? = null) {
    private val values: MutableMap<String, Value> = HashMap()

    fun define(name: String, value: Value) {
        values[name] = value
    }

    fun get(name: Token): Value {
        val value = values[name.lexeme]
        if (value != null) return value

        if (enclosing != null) return enclosing.get(name)

        throw RuntimeError(name, "Undefined variable '" + name.lexeme + "'.")
    }

    fun assign(name: Token, value: Value) {
        if (values.containsKey(name.lexeme)) {
            values[name.lexeme] = value
            return
        }

        if (enclosing != null) {
            enclosing.assign(name, value)
            return
        }

        throw RuntimeError(name, "Undefined variable '" + name.lexeme + "'.")
    }

}
