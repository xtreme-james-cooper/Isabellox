package com.craftinginterpreters.lox

import java.util.Optional

sealed class Value {

    abstract fun call(line: Int, terp: Interpreter, args: List<Value>): Result<Value>

    data class BOOLEAN(val value: Boolean): Value() {
        override fun toString(): String = value.toString()
        override fun call(line: Int, terp: Interpreter, args: List<Value>): Result<Value> =
            Result.RuntimeError(line, "Can only call functions and classes.")
    }
    data class NUMBER(val value: Double): Value() {
        override fun toString(): String {
            val text = value.toString()
            return if (text.endsWith(".0")) {
                text.substring(0, text.length - 2)
            } else {
                text
            }
        }
        override fun call(line: Int, terp: Interpreter, args: List<Value>): Result<Value> =
            Result.RuntimeError(line, "Can only call functions and classes.")
    }
    data class STRING(val value: String): Value() {
        override fun toString(): String = value
        override fun call(line: Int, terp: Interpreter, args: List<Value>): Result<Value> =
            Result.RuntimeError(line, "Can only call functions and classes.")
    }
    data object NIL: Value() {
        override fun toString(): String = "nil"
        override fun call(line: Int, terp: Interpreter, args: List<Value>): Result<Value> =
            Result.RuntimeError(line, "Can only call functions and classes.")
    }
    data class FUNCTION(
        val arity: Int,
        private val name: String,
        private val closure: Environment,
        private val isInitializer: Boolean,
        private val callp: (Environment, Interpreter, List<Value>) -> Result<Value>
    ): Value() {
        override fun toString(): String = name

        override fun call(line: Int, terp: Interpreter, args: List<Value>): Result<Value> =
            if (args.size != arity)
                Result.RuntimeError(line, "Expected ${arity} arguments but got ${args.size}.")
            else
                callp(closure, terp, args)

        fun bind(instance: INSTANCE): FUNCTION =
            FUNCTION(arity, name, closure.extend("this", instance), isInitializer, callp)
    }
    data class CLASS(
        val name: String,
        val superclass : Optional<CLASS>,
        val methods: Map<String, FUNCTION>
    ) : Value() {
        override fun toString(): String = name

        override fun call(line: Int, terp: Interpreter, args: List<Value>): Result<Value> {
            if (args.size != arity)
                return Result.RuntimeError(line, "Expected ${arity} arguments but got ${args.size}.")
            else {
                val instance = INSTANCE(this)

                val initializer: FUNCTION? = findMethod("init")
                initializer?.bind(instance)?.call(line, terp, args)

                return Result.Return(instance)
            }
        }

        private val arity: Int = findMethod("init")?.arity ?: 0

        fun findMethod(name: String): FUNCTION? {
            if (methods.containsKey(name)) {
                return methods[name]
            }

            if (superclass.isPresent) {
                return superclass.get().findMethod(name)
            }

            return null
        }

    }
    data class INSTANCE(private val klass: CLASS): Value() {

        private val fields: MutableMap<String, Value> = HashMap()

        fun get(name: String, line: Int): Result<Value> {
            if (fields[name] != null) return Result.Return(fields[name]!!)

            val method = klass.findMethod(name)
            if (method != null) return Result.Return(method.bind(this))

            return Result.RuntimeError(line, "Undefined property '${name}'.")
        }

        fun set(name: String, value: Value) {
            fields[name] = value
        }

        override fun toString(): String = klass.name + " instance"

        override fun call(line: Int, terp: Interpreter, args: List<Value>): Result<Value> =
            Result.RuntimeError(line, "Can only call functions and classes.")
    }

    companion object {
        fun fromLiteral(literal: LiteralValue): Value =
            when (literal) {
                LiteralValue.NIL -> NIL
                is LiteralValue.BOOLEAN -> BOOLEAN(literal.value)
                is LiteralValue.STRING -> STRING(literal.value)
                is LiteralValue.NUMBER -> NUMBER(literal.value)
            }
    }

}
