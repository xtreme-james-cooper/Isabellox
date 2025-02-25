package com.craftinginterpreters.lox

internal interface LoxCallable {
    val arity: Int
    val call: (interpreter: Interpreter, arguments: List<Value>) -> Result<Value>
}
