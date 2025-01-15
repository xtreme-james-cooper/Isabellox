package com.craftinginterpreters.lox

class Return(val value: Value) : RuntimeException(null, null, false, false)
