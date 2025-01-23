package com.craftinginterpreters.lox

class RuntimeError(val token: String, val line: Int, message: String) : RuntimeException(message)
