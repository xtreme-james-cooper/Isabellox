package com.craftinginterpreters.lox

sealed class Value {

    abstract fun printed(terp: Interpreter): String
    
    open fun call(line: Int, terp: Interpreter, args: List<Value>): Result<Value> =
        Result.RuntimeError(line, "Can only call functions and classes.")
    open fun copy(): Value = this
    open fun rootValue(terp: Interpreter): Value = this
    open fun get(name: String, line: Int, terp: Interpreter): Result<Value> = 
        Result.RuntimeError(line, "Only instances have properties.")
    open fun set(name: String, value: Value, line: Int, terp: Interpreter): Result<Value> = 
        Result.RuntimeError(line, "Only instances have fields.")

    data class BOOLEAN(val value: Boolean): Value() {
        override fun printed(terp: Interpreter): String = value.toString()
    }
    data class NUMBER(val value: Double): Value() {
        override fun printed(terp: Interpreter): String {
            val text = value.toString()
            return if (text.endsWith(".0")) {
                text.substring(0, text.length - 2)
            } else {
                text
            }
        }
    }
    data class STRING(val value: String): Value() {
        override fun printed(terp: Interpreter): String = value
    }
    data object NIL: Value() {
        override fun printed(terp: Interpreter): String = "nil"
    }
    data class FUNCTION(
        val arity: Int,
        private val name: String,
        private val closure: Environment,
        private val isInitializer: Boolean,
        private val callp: (Environment, Interpreter, List<Value>) -> Result<Value>
    ): Value() {
        override fun printed(terp: Interpreter): String = name

        override fun call(line: Int, terp: Interpreter, args: List<Value>): Result<Value> =
            if (args.size != arity)
                Result.RuntimeError(line, "Expected ${arity} arguments but got ${args.size}.")
            else
                callp(closure, terp, args)

        fun bind(instance: Addr): FUNCTION =
            FUNCTION(arity, name, closure.extend("this", instance), isInitializer, callp)
    }
    data class CLASS(
        val name: String,
        val superclass : CLASS?,
        val methods: Map<String, FUNCTION>
    ) : Value() {
        override fun printed(terp: Interpreter): String = name

        override fun call(line: Int, terp: Interpreter, args: List<Value>): Result<Value> {
            if (args.size != arity)
                return Result.RuntimeError(line, "Expected ${arity} arguments but got ${args.size}.")
            else {
                val instanceAddr = terp.alloc(NIL)
                terp.assign(instanceAddr, INSTANCE(this, instanceAddr))

                findMethod("init")?.bind(instanceAddr)?.call(line, terp, args)

                return Result.Return(POINTER(instanceAddr))
            }
        }

        private val arity: Int = findMethod("init")?.arity ?: 0

        fun findMethod(name2: String): FUNCTION? = 
            methods[name2] ?: superclass?.findMethod(name2)
    }
    data class INSTANCE(val klass: CLASS, val thisAddr: Addr): Value() {

        private val fields: MutableMap<String, Value> = HashMap()

        override fun get(name: String, line: Int, terp: Interpreter): Result<Value> {
            if (fields[name] != null) return Result.Return(fields[name]!!)

            val method = klass.findMethod(name)
            if (method != null) return Result.Return(method.bind(thisAddr))

            return Result.RuntimeError(line, "Undefined property '${name}'.")
        }

        override fun set(name: String, value: Value, line: Int, terp: Interpreter): Result<Value> {
            fields[name] = value
            return Result.Return(value)
        }

        override fun printed(terp: Interpreter): String = klass.name + " instance"

        override fun copy(): Value = POINTER(thisAddr)
    }
    data class POINTER(val value: Addr): Value() {
        override fun printed(terp: Interpreter): String = rootValue(terp).printed(terp)
        override fun call(line: Int, terp: Interpreter, args: List<Value>): Result<Value> =
            rootValue(terp).call(line, terp, args)
        override fun rootValue(terp: Interpreter): Value = terp.getValue(value).rootValue(terp)
        override fun get(name: String, line: Int, terp: Interpreter): Result<Value> = 
            rootValue(terp).get(name, line, terp)
        override fun set(name: String, value: Value, line: Int, terp: Interpreter): Result<Value> = 
            rootValue(terp).set(name, value, line, terp)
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
