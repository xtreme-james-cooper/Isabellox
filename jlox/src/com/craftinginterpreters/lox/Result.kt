package com.craftinginterpreters.lox

import java.util.*

sealed class Result<out V> {

    abstract fun <U> flatMap(f: (V) -> Result<U>): Result<U>

    fun <U> map(f: (V) -> U): Result<U> = this.flatMap { v -> Result.Return(f(v)) }

    data class Return<V>(val value: V) : Result<V>() {
        override fun <U> flatMap(f: (V) -> Result<U>): Result<U> = f(value)
    }

    data class RuntimeError(val line: Int, val message: String) : Result<Nothing>() {
        override fun <U> flatMap(f: (Nothing) -> Result<U>): Result<U> = this
    }

}

fun <T> Optional<Result<T & Any>>.these(): Result<Optional<T & Any>> =
    this.map { it.map { Optional.of(it) } }
        .orElse(Result.Return(Optional.empty())) 

fun <T> List<Result<T>>.these(): Result<List<T>> = 
    this.fold(Result.Return(listOf())) { acc, t -> 
        acc.flatMap { accv -> t.map { accv + listOf(it) }  }
    }
