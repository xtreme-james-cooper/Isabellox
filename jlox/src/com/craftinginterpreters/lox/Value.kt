package com.craftinginterpreters.lox

import java.util.Optional

sealed class Value {
    data class BOOLEAN(val value: Boolean): Value() {
        override fun toString(): String = value.toString()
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
    }
    data class STRING(val value: String): Value() {
        override fun toString(): String = value
    }
    data object NIL: Value() {
        override fun toString(): String = "nil"
    }
    data class FUNCTION(
        override val arity: Int,
        private val name: String,
        private val closure: Environment,
        private val isInitializer: Boolean,
        private val callp: (Environment) -> 
            (interpreter: Interpreter, arguments: List<Value>) -> Result<Value>
    ): Value(), LoxCallable {
        override fun toString(): String = name

        override val call: (interpreter: Interpreter, arguments: List<Value>) -> Result<Value> = 
            callp(closure)

        fun bind(instance: INSTANCE): FUNCTION =
            FUNCTION(arity, name, closure.extend("this", instance), isInitializer, callp)
    }
    data class CLASS(
        val name: String,
        val superclass : Optional<CLASS>,
        val methods: Map<String, FUNCTION>
    ) : Value(), LoxCallable {
        override fun toString(): String = name

        override val call : (Interpreter, List<Value>) -> Result<Value> = { interpreter, arguments ->
            val instance = INSTANCE(this)

            val initializer: FUNCTION? = findMethod("init")
            initializer?.bind(instance)?.call?.invoke(interpreter, arguments)

            Result.Return(instance)
        }

        override val arity: Int = findMethod("init")?.arity ?: 0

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

        fun get(name: Token): Result<Value> {
            if (fields[name.lexeme] != null) return Result.Return(fields[name.lexeme]!!)

            val method = klass.findMethod(name.lexeme)
            if (method != null) return Result.Return(method.bind(this))

            return Result.RuntimeError(name.line, "Undefined property '${name.lexeme}'.")
        }

        fun set(name: Token, value: Value) {
            fields[name.lexeme] = value
        }

        override fun toString(): String = klass.name + " instance"
    }

}