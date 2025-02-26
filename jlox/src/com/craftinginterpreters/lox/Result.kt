package com.craftinginterpreters.lox

import java.util.*

sealed class Result<out V> {

    abstract fun <U> flatMap(f: (V) -> Result<U>): Result<U>

    fun <U> map(f: (V) -> U): Result<U> = this.flatMap { v -> Result.Success(f(v)) }

    data class Success<V>(val value: V) : Result<V>() {
        override fun <U> flatMap(f: (V) -> Result<U>): Result<U> = f(value)
    }

    data class Error(val line: Int, val message: String) : Result<Nothing>() {
        override fun <U> flatMap(f: (Nothing) -> Result<U>): Result<U> = this
    }

}

fun <T> List<Result<T>>.these(): Result<List<T>> = 
    this.fold(Result.Success(listOf())) { acc, t -> 
        acc.flatMap { accv -> t.map { accv + listOf(it) }  }
    }
