package com.craftinginterpreters.lox

class RuntimeError(val line: Int, message: String) : RuntimeException(message)
