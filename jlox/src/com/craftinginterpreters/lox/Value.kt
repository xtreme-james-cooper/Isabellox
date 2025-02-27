package com.craftinginterpreters.lox

sealed class Value {

    abstract fun printed(terp: Interpreter): String
    
    open fun call(line: Int, terp: Interpreter, args: List<Value>): Result<Value> =
        Interpreter.error(line, "Can only call functions and classes.")
    open fun copy(): Value = this
    open fun rootValue(terp: Interpreter): Value = this
    open fun get(name: String, line: Int, terp: Interpreter): Result<Value> = 
        Interpreter.error(line, "Only instances have properties.")
    open fun set(name: String, value: Addr, line: Int, terp: Interpreter): Result<Value.INSTANCE> = 
        Interpreter.error(line, "Only instances have fields.")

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
                Interpreter.error(line, "Expected ${arity} arguments but got ${args.size}.")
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
                return Interpreter.error(line, "Expected ${arity} arguments but got ${args.size}.")
            else {
                val instanceAddr = terp.alloc(NIL)
                terp.assign(instanceAddr, INSTANCE(this, instanceAddr, HashMap()))

                findMethod("init")?.bind(instanceAddr)?.call(line, terp, args)

                return Result.Success(POINTER(instanceAddr))
            }
        }

        private val arity: Int = findMethod("init")?.arity ?: 0

        fun findMethod(name2: String): FUNCTION? = 
            methods[name2] ?: superclass?.findMethod(name2)
    }
    data class INSTANCE(
        val klass: CLASS, 
        val thisAddr: Addr, 
        val fields: Map<String, Addr>
    ): Value() {

        override fun get(name: String, line: Int, terp: Interpreter): Result<Value> {
            val field = fields[name]?.let { terp.getValue(it) }
            if (field != null) return Result.Success(field)

            val method = klass.findMethod(name)
            if (method != null) return Result.Success(method.bind(thisAddr))

            return Interpreter.error(line, "Undefined property '${name}'.")
        }

        override fun set(
            name: String, 
            value: Addr, 
            line: Int, 
            terp: Interpreter
        ): Result<Value.INSTANCE> =
            Result.Success(INSTANCE(klass, thisAddr, fields + (name to value)))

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
        override fun set(
            name: String, 
            value: Addr, 
            line: Int, 
            terp: Interpreter
        ): Result<Value.INSTANCE> = rootValue(terp).set(name, value, line, terp)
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
