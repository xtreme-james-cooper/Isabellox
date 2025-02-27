package com.craftinginterpreters.lox

sealed class Value(val printed: String) {
    open fun copy(): Value = this
    open fun call(line: Int, terp: Interpreter, args: List<Value>): Result<Value> =
        Interpreter.error(line, "Can only call functions and classes.")
    open fun get(name: String, line: Int): Result<Value> = 
        Interpreter.error(line, "Only instances have properties.")
    open fun set(name: String, value: Addr, line: Int): Result<Value.INSTANCE> = 
        Interpreter.error(line, "Only instances have fields.")

    data class BOOLEAN(val value: Boolean): Value(value.toString())
    data class NUMBER(val value: Double): Value(value.printed())
    data class STRING(val value: String): Value(value)
    data object NIL: Value("nil")
    data class FUNCTION(
        val arity: Int,
        private val name: String,
        private val closure: Environment,
        private val isInitializer: Boolean,
        private val callp: (Environment, List<Value>) -> Result<Value>
    ): Value(name) {
        override fun call(line: Int, terp: Interpreter, args: List<Value>): Result<Value> =
            if (args.size != arity)
                Interpreter.error(line, "Expected ${arity} arguments but got ${args.size}.")
            else
                callp(closure, args)

        fun bind(instance: Addr): FUNCTION =
            FUNCTION(arity, name, closure.extend("this", instance), isInitializer, callp)
    }
    data class CLASS(
        val name: String,
        val superclass : CLASS?,
        val methods: Map<String, FUNCTION>
    ) : Value(name) {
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
    ): Value(klass.name + " instance") {

        override fun get(name: String, line: Int): Result<Value> =
            fields[name]?.let { Result.Success(POINTER(it)) }
                ?: klass.findMethod(name)?.let { Result.Success(it.bind(thisAddr)) }
                ?: Interpreter.error(line, "Undefined property '${name}'.")

        override fun set(name: String, value: Addr, line: Int): Result<Value.INSTANCE> =
            Result.Success(INSTANCE(klass, thisAddr, fields + (name to value)))

        override fun copy(): Value = POINTER(thisAddr)
    }
    data class POINTER(val value: Addr): Value("*${value.rawAddr}")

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

fun Double.printed(): String {
    val text = this.toString()
    return if (text.endsWith(".0")) {
        text.substring(0, text.length - 2)
    } else {
        text
    }
}

