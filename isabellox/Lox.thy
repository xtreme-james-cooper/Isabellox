theory Lox
  imports Interpreter
begin

(*

        val resolved = Resolver.resolve(statements)

        when (resolved) {
            is Result.Success -> {
                Interpreter.interpret(statements, { s, line, message ->
                    print(s)
                    System.err.println("$message\n[line $line]")
                    hadRuntimeError = true
                }, {
                    s -> print(s)
                })
            }
            is Result.Error -> {
                System.err.println(resolved.message)
                hadError = true
            }
        }
    }

    fun error(line: Int, message: String) {
        report("[line $line] Error: $message")
    }

    private fun report(message: String) {
        System.err.println(message)
        hadError = true
    }

*)

end