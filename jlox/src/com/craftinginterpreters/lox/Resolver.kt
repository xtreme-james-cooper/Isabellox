package com.craftinginterpreters.lox

import java.util.*

sealed class Index(val name: String, val depth: Int, val line: Int) {
    data class Local(val n: String, val d: Int, val l: Int): Index(n, d, l)
    data class Global(val n: String, val l: Int): Index(n, 0, l)
}

object Resolver {

    public enum class FunctionType {
        FUNCTION,
        INITIALIZER,
        METHOD
    }

    public enum class ClassType {
        CLASS,
        SUBCLASS
    }

    public data class Context(
        val scopes: Stack<MutableMap<String, Boolean>>,
        val currentClass: ClassType?,
        val currentFunction: FunctionType?
    ) {
        fun withClass(cls: ClassType): Context = Context(scopes, cls, currentFunction)
        fun withFunction(func: FunctionType): Context = Context(scopes, currentClass, func)
    }

    private fun resolve(stmt: Stmt<Name>, context: Context): Result<Stmt<Index>> =
        when (stmt) {
            is Stmt.If -> visitIfStmt(stmt, context)
            is Stmt.While -> visitWhileStmt(stmt, context)
            is Stmt.Block -> withNewScope<Result<Stmt<Index>>>(context) ({ 
                resolve(stmt.statements, context).map { Stmt.Block(it) }
            })
            is Stmt.Expression -> resolve(stmt.expression, context).map { Stmt.Expression(it) } 
            is Stmt.Print -> resolve(stmt.expression, context).map { Stmt.Print(it) }
            is Stmt.Return -> visitReturnStmt(stmt, context)
        }

    private fun visitIfStmt(stmt: Stmt.If<Name>, context: Context): Result<Stmt<Index>> =
        resolve(stmt.condition, context).flatMap { condition -> 
            resolve(stmt.thenBranch, context).flatMap { thenBranch -> 
                resolve(stmt.elseBranch, context).map { elseBranch -> 
                    Stmt.If(condition, thenBranch, elseBranch)
                }
            }
        }

    private fun visitReturnStmt(stmt: Stmt.Return<Name>, context: Context): Result<Stmt<Index>> =
        if (context.currentFunction != null)
            if (context.currentFunction == FunctionType.INITIALIZER && stmt.value != null)
                error("'return'", stmt.line, "Can't return a value from an initializer.")
            else
                (stmt.value?.let { resolve(it, context) } ?: Result.Success(null)).map { value ->
                    Stmt.Return(stmt.line, value)
                }
        else
            error("'return'", stmt.line, "Can't return from top-level code.")

    private fun visitWhileStmt(stmt: Stmt.While<Name>, context: Context): Result<Stmt<Index>> =
        resolve(stmt.condition, context).flatMap { condition ->
            resolve(stmt.body, context).map { body -> 
                Stmt.While(condition, body)
            }
        }

    private fun visitClassStmt(stmt: Decl.Class<Name>, context: Context): Result<Decl<Index>> =
        declare(stmt.name, context).flatMap { _ ->
            define(stmt.name, context)

            if (stmt.superclass != null && stmt.name.name == stmt.superclass.name)
                error(
                    "'${stmt.superclass.name}'",
                    stmt.superclass.line,
                    "A class can't inherit from itself."
                )
            else {

                val enclosedContext = context.withClass(
                    if (stmt.superclass != null) ClassType.SUBCLASS else ClassType.CLASS
                )

                (stmt.superclass?.let { visitVariableExpr(it, enclosedContext) } 
                    ?: Result.Success(null))
                    .flatMap { superclass ->
                    (if (superclass != null) withNewScope<Result<Decl<Index>>>(enclosedContext) 
                    else withoutScope()) ({
                        if (superclass != null) {
                            enclosedContext.scopes.peek()["super"] = true
                        }
                        withNewScope<Result<Decl<Index>>>(enclosedContext) ({
                            enclosedContext.scopes.peek()["this"] = true

                            stmt.methods.map {
                                    val declaration = 
                                        if (it.name.name == "init") FunctionType.INITIALIZER else FunctionType.METHOD
                                    resolveFunction(it, enclosedContext.withFunction(declaration))
                                }.these()
                                .map { methods ->
                                    Decl.Class(stmt.name, superclass, methods)
                                }
                        })
                    })
                }

            }
        }

    private fun resolveFunction(
        function: Decl.Function<Name>, 
        context: Context
    ): Result<Decl.Function<Index>> =
        withNewScope<Result<Decl.Function<Index>>>(context) ({
            function.params.map { param -> 
                    declare(param, context).map { _ -> define(param, context) }
                }
                .these()
                .flatMap { _ -> 
                    resolve(function.body, context).map { body ->
                        Decl.Function(function.name, function.params, body)
                    }
                }
        })

    fun resolve(decls: List<Decl<Name>>, context: Context): Result<List<Decl<Index>>> = 
        decls.map { resolve(it, context) }.these()

    private fun resolve(decl: Decl<Name>, context: Context): Result<Decl<Index>> =
        when (decl) {
            is Decl.Class -> visitClassStmt(decl, context)
            is Decl.Var -> visitVarStmt(decl, context)
            is Decl.Function -> visitFunctionStmt(decl, context)
            is Decl.Statement -> resolve(decl.stmt, context).map { Decl.Statement(it) }
        }

    private fun visitVarStmt(stmt: Decl.Var<Name>, context: Context): Result<Decl<Index>> =
        declare(stmt.name, context).flatMap { _ -> 
            resolve(stmt.initializer, context).map { initializer -> 
                define(stmt.name, context)
                Decl.Var(stmt.name, initializer)
            }
        }

    private fun visitFunctionStmt(stmt: Decl.Function<Name>, context: Context): Result<Decl<Index>> =
        declare(stmt.name, context).flatMap { _ -> 
            define(stmt.name, context)
            resolveFunction(stmt, context.withFunction(FunctionType.FUNCTION))
        }

    private fun resolve(expr: Expr<Name>, context: Context): Result<Expr<Index>> =
        when (expr) {
            is Expr.Variable -> visitVariableExpr(expr.name, context).map { Expr.Variable(it) }
            is Expr.Get -> resolve(expr.obj, context).map { obj -> Expr.Get(obj, expr.name) }
            is Expr.Set -> visitSetExpr(expr, context)
            is Expr.This -> visitThisExpr(expr, context)
            is Expr.Super -> visitSuperExpr(expr, context)
            is Expr.Assign -> visitAssignExpr(expr, context)
            is Expr.Binary -> visitBinaryExpr(expr, context)
            is Expr.Call -> visitCallExpr(expr, context)
            is Expr.Grouping -> resolve(expr.expression, context).map { Expr.Grouping(it) }
            is Expr.Literal -> Result.Success(Expr.Literal(expr.value))
            is Expr.Logical -> visitLogicalExpr(expr, context)
            is Expr.Unary -> 
                resolve(expr.right, context).map { right -> 
                    Expr.Unary(expr.operator, expr.line, right) 
                }
        }

    private fun visitVariableExpr(expr: Name, context: Context): Result<Index> =
        if (!context.scopes.isEmpty() && context.scopes.peek()[expr.name] == false)
            error(
                "'${expr.name}'", 
                expr.line, 
                "Can't read local variable in its own initializer."
            )
        else
            Result.Success(resolveLocal(expr, context))
    

    private fun visitAssignExpr(expr: Expr.Assign<Name>, context: Context): Result<Expr<Index>> =
        resolve(expr.value, context).map { value -> 
            Expr.Assign(resolveLocal(expr.name, context), value)
        }

    private fun visitBinaryExpr(expr: Expr.Binary<Name>, context: Context): Result<Expr<Index>> =
        resolve(expr.left, context).flatMap { left -> 
            resolve(expr.right, context).map { right ->
                Expr.Binary(left, expr.operator, expr.line, right)
            }
        }

    private fun visitCallExpr(expr: Expr.Call<Name>, context: Context): Result<Expr<Index>> =
        resolve(expr.callee, context).flatMap { callee -> 
            expr.arguments.map { resolve(it, context) }.these().map { arguments ->
                Expr.Call(callee, expr.line, arguments)
            }
        }

    private fun visitLogicalExpr(expr: Expr.Logical<Name>, context: Context): Result<Expr<Index>> =
        resolve(expr.left, context).flatMap { left -> 
            resolve(expr.right, context).map { right ->
                Expr.Logical(left, expr.operator, right)
            }
        }

    private fun visitSetExpr(expr: Expr.Set<Name>, context: Context): Result<Expr<Index>> =
        resolve(expr.value, context).flatMap { value -> 
            resolve(expr.obj, context).map { obj -> 
                Expr.Set(obj, expr.name, value)
            }
        }

    private fun visitThisExpr(expr: Expr.This<Name>, context: Context): Result<Expr<Index>> =
        if (context.currentClass != null) 
            Result.Success(Expr.This(resolveLocal(expr.name, context)))
        else
            error("'${expr.name.name}'", expr.name.line, "Can't use 'this' outside of a class.")

    private fun visitSuperExpr(expr: Expr.Super<Name>, context: Context): Result<Expr<Index>> =
        if (context.currentClass != null)
            if (context.currentClass == ClassType.SUBCLASS)
                Result.Success(Expr.Super(resolveLocal(expr.name, context), expr.method))
            else
                error(
                    "'${expr.name.name}'", 
                    expr.name.line, 
                    "Can't use 'super' in a class with no superclass."
                )
        else 
            error("'${expr.name.name}'", expr.name.line, "Can't use 'super' outside of a class.")

    private fun <T> withNewScope(context: Context): (() -> T) -> T = { action ->
        context.scopes.push(mutableMapOf())
        val t = action()
        context.scopes.pop()
        t
    }

    private fun <T> withoutScope() : (() -> T) -> T = { action -> action() }

    private fun declare(name: Name, context: Context): Result<Unit> {
        if (context.scopes.isEmpty()) return Result.Success(Unit)
        else {

            val scope: MutableMap<String, Boolean> = context.scopes.peek()
            return if (scope.containsKey(name.name)) {
                error(
                    "'${name.name}'", 
                    name.line, 
                    "Already a variable with this name in this scope."
                )
            } else {
                scope[name.name] = false
                Result.Success(Unit)
            }
        }
    }

    private fun define(name: Name, context: Context) = 
        if (!context.scopes.isEmpty()) context.scopes.peek()[name.name] = true else Unit

    private fun resolveLocal(name: Name, context: Context): Index {
        for (i in context.scopes.indices.reversed()) {
            if (context.scopes[i].containsKey(name.name)) {
                return Index.Local(name.name, context.scopes.size - 1 - i, name.line)
            }
        }
        return Index.Global(name.name, name.line)
    }

    private fun error(name: String, line: Int, message: String): Result<Nothing> = 
        Result.Error("[line $line] Error at $name: $message")
}
