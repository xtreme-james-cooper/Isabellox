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

    fun getAt(distance: Int, name: String): Value {
        return ancestor(distance).values[name]!!
    }

    private fun ancestor(distance: Int): Environment {
        var environment: Environment = this
        for (i in 0..<distance) {
            environment = environment.enclosing!!
        }

        return environment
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

    fun assignAt(distance: Int, name: Token, value: Value) {
        ancestor(distance).values[name.lexeme] = value
    }

}
