package com.craftinginterpreters.lox

import java.util.Optional

class Environment(val enclosing: Optional<Environment> = Optional.empty()) {
    private val values: MutableMap<String, Value> = HashMap()

    constructor(enclosing: Environment) : this(Optional.of(enclosing))

    fun define(name: String, value: Value) {
        values[name] = value
    }

    fun get(name: Token): Value {
        val value = values[name.lexeme]
        if (value != null) return value

        if (enclosing.isPresent) return enclosing.get().get(name)

        throw RuntimeError(name, "Undefined variable '" + name.lexeme + "'.")
    }

    fun getAt(distance: Int, name: String): Value {
        return ancestor(distance).values[name]!!
    }

    private fun ancestor(distance: Int): Environment {
        var environment: Environment = this
        for (i in 0..<distance) {
            environment = environment.enclosing.get()
        }

        return environment
    }

    fun assign(name: Token, value: Value) {
        if (values.containsKey(name.lexeme)) {
            values[name.lexeme] = value
            return
        }

        if (enclosing.isPresent) {
            enclosing.get().assign(name, value)
            return
        }

        throw RuntimeError(name, "Undefined variable '" + name.lexeme + "'.")
    }

    fun assignAt(distance: Int, name: Token, value: Value) {
        ancestor(distance).values[name.lexeme] = value
    }

}
