package com.craftinginterpreters.lox

import java.io.BufferedReader
import java.io.IOException
import java.io.InputStreamReader
import java.nio.charset.Charset
import java.nio.file.Files
import java.nio.file.Paths
import java.util.*
import kotlin.system.exitProcess

object Lox {

    private val interpreter: Interpreter = Interpreter()
    private var hadError: Boolean = false
    private var hadRuntimeError: Boolean = false

    @Throws(IOException::class)
    @JvmStatic
    fun main(args: Array<String>) {
        if (args.size > 1) {
            println("Usage: jlox [script]")
            exitProcess(64)
        } else if (args.size == 1) {
            runFile(args[0])
        } else {
            runPrompt()
        }
    }

    @Throws(IOException::class)
    private fun runFile(path: String) {
        val bytes = Files.readAllBytes(Paths.get(path))
        run(String(bytes, Charset.defaultCharset()))

        // Indicate an error in the exit code.
        if (hadError) exitProcess(65)
        if (hadRuntimeError) exitProcess(70)
    }

    @Throws(IOException::class)
    private fun runPrompt() {
        val input = InputStreamReader(System.`in`)
        val reader = BufferedReader(input)

        while (true) {
            print("> ")
            val line = reader.readLine() ?: break
            run(line)
            hadError = false
        }
    }

    private fun run(source: String) {
        val scanner = Scanner(source)
        val tokens: List<Token> = scanner.scanTokens()
        val parser = Parser(tokens)
        val statements = parser.parse()

        // Stop if there was a syntax error.
        if (hadError) return

        val resolver = Resolver(interpreter)
        val resolved = resolver.resolve(statements, Resolver.Context(Stack(), null, null))

        when (resolved) {
            is Result.Success -> {}
            is Result.Error -> {
                System.err.println(resolved.message)
                hadError = true
            }
        }

        // Stop if there was a resolution error.
        if (hadError) return

        val result = interpreter.interpret(statements)
        when (result) {
            is Result.Success -> {}
            is Result.Error -> {
                System.err.println(result.message)
                hadRuntimeError = true
            }
        }
    }

    fun error(line: Int, message: String) {
        report(line, "", message)
    }

    fun error(token: Token, message: String) {
        val lexeme = if (token.type == TokenType.EOF) "end" else "'${token.type.printed}'"
        report(token.line, " at $lexeme", message)
    }

    fun error(name: Name, message: String) = report(name.line, " at '${name.name}'", message)

    fun error(lexeme: String, line: Int, message: String) = report(line, " at $lexeme", message)

    private fun report(line: Int, where: String, message: String) = 
        report("[line $line] Error$where: $message")

    private fun report(message: String) {
        System.err.println(message)
        hadError = true
    }

}


