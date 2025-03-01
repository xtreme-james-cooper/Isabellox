package com.craftinginterpreters.lox

import java.util.Stack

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

    fun resolve(decls: List<Decl>, context: Context): Result<Unit> = 
        decls.map { resolve(it, context) }.these().map { _ -> Unit}

    private fun resolve(decl: Decl, context: Context): Result<Unit> =
        when (decl) {
            is Decl.Class -> visitClassStmt(decl, context)
            is Decl.Var -> visitVarStmt(decl, context)
            is Decl.Function -> visitFunctionStmt(decl, context)
            is Decl.Statement -> resolve(decl.stmt, context)
        }

    private fun visitVarStmt(stmt: Decl.Var, context: Context): Result<Unit> =
        declare(stmt.name, context).flatMap { _ -> 
            resolve(stmt.initializer, context).map { initializer -> 
                define(stmt.name, context)
            }
        }

    private fun visitFunctionStmt(stmt: Decl.Function, context: Context): Result<Unit> =
        declare(stmt.name, context).flatMap { _ -> 
            define(stmt.name, context)
            resolveFunction(stmt, context.withFunction(FunctionType.FUNCTION))
        }

    private fun visitClassStmt(stmt: Decl.Class, context: Context): Result<Unit> =
        declare(stmt.name, context).flatMap { _ ->
            define(stmt.name, context)

            if (stmt.superclass != null) {
                if (stmt.name.name == stmt.superclass.name)
                    error(
                        "'${stmt.superclass.name}'",
                        stmt.superclass.line,
                        "A class can't inherit from itself."
                    )
                else {

                    val enclosedContext = context.withClass(ClassType.SUBCLASS)

                    visitVariableExpr(stmt.superclass, enclosedContext).flatMap { superclass ->
                        withNewScope(enclosedContext) {
                            enclosedContext.scopes.peek()["super"] = true
                            withNewScope(enclosedContext) {
                                enclosedContext.scopes.peek()["this"] = true

                                stmt.methods
                                    .map {
                                        val declaration = 
                                            if (it.name.name == "init") FunctionType.INITIALIZER else FunctionType.METHOD
                                        resolveFunction(it, enclosedContext.withFunction(declaration))
                                    }.these()
                                    .map { _ -> Unit}
                            }
                        }
                    }
                }
            } else {
                val enclosedContext = context.withClass(ClassType.CLASS )
                withNewScope(enclosedContext) {
                    enclosedContext.scopes.peek()["this"] = true

                    stmt.methods
                        .map {
                            val declaration = 
                                if (it.name.name == "init") FunctionType.INITIALIZER else FunctionType.METHOD
                            resolveFunction(it, enclosedContext.withFunction(declaration))
                        }.these()
                        .map { _ -> Unit}
                }
            }
        }

    private fun resolveFunction(
        function: Decl.Function, 
        context: Context
    ): Result<Unit> =
        withNewScope(context) {
            function.params.map { param -> 
                    declare(param, context).map { _ -> define(param, context) }
                }
                .these()
                .flatMap { _ -> 
                    resolve(function.body, context)
                }
        }

    private fun resolve(stmt: Stmt, context: Context): Result<Unit> =
        when (stmt) {
            is Stmt.If -> visitIfStmt(stmt, context)
            is Stmt.While -> visitWhileStmt(stmt, context)
            is Stmt.Block -> withNewScope(context) { 
                resolve(stmt.statements, context)
            }
            is Stmt.Expression -> resolve(stmt.expression, context)
            is Stmt.Print -> resolve(stmt.expression, context)
            is Stmt.Return -> visitReturnStmt(stmt, context)
        }

    private fun visitIfStmt(stmt: Stmt.If, context: Context): Result<Unit> =
        resolve(stmt.condition, context).flatMap { _ -> 
            resolve(stmt.thenBranch, context).flatMap { _ -> 
                resolve(stmt.elseBranch, context)
            }
        }

    private fun visitReturnStmt(stmt: Stmt.Return, context: Context): Result<Unit> =
        if (context.currentFunction != null)
            if (context.currentFunction == FunctionType.INITIALIZER && stmt.value != null)
                error("'return'", stmt.line, "Can't return a value from an initializer.")
            else
                stmt.value?.let { resolve(it, context) } ?: Result.Success(Unit)
        else
            error("'return'", stmt.line, "Can't return from top-level code.")

    private fun visitWhileStmt(stmt: Stmt.While, context: Context): Result<Unit> =
        resolve(stmt.condition, context).flatMap { _ ->
            resolve(stmt.body, context)
        }

    private fun resolve(expr: Expr, context: Context): Result<Unit> =
        when (expr) {
            is Expr.Variable -> visitVariableExpr(expr.name, context)
            is Expr.Get -> resolve(expr.obj, context)
            is Expr.Set -> visitSetExpr(expr, context)
            is Expr.This -> visitThisExpr(expr, context)
            is Expr.Super -> visitSuperExpr(expr, context)
            is Expr.Assign -> visitAssignExpr(expr, context)
            is Expr.Binary -> visitBinaryExpr(expr, context)
            is Expr.Call -> visitCallExpr(expr, context)
            is Expr.Grouping -> resolve(expr.expression, context)
            is Expr.Literal -> Result.Success(Unit)
            is Expr.Logical -> visitLogicalExpr(expr, context)
            is Expr.Unary -> resolve(expr.right, context)
        }

    private fun visitVariableExpr(expr: Name, context: Context): Result<Unit> =
        if (!context.scopes.isEmpty() && context.scopes.peek()[expr.name] == false)
            error(
                "'${expr.name}'", 
                expr.line, 
                "Can't read local variable in its own initializer."
            )
        else
            Result.Success(Unit)
    

    private fun visitAssignExpr(expr: Expr.Assign, context: Context): Result<Unit> =
        resolve(expr.value, context)

    private fun visitBinaryExpr(expr: Expr.Binary, context: Context): Result<Unit> =
        resolve(expr.left, context).flatMap { left -> 
            resolve(expr.right, context)
        }

    private fun visitCallExpr(expr: Expr.Call, context: Context): Result<Unit> =
        resolve(expr.callee, context).flatMap { callee -> 
            expr.arguments.map { resolve(it, context) }.these().map { _ -> Unit }
        }

    private fun visitLogicalExpr(expr: Expr.Logical, context: Context): Result<Unit> =
        resolve(expr.left, context).flatMap { left -> 
            resolve(expr.right, context)
        }

    private fun visitSetExpr(expr: Expr.Set, context: Context): Result<Unit> =
        resolve(expr.value, context).flatMap { _ -> 
            resolve(expr.obj, context)
        }

    private fun visitThisExpr(expr: Expr.This, context: Context): Result<Unit> =
        if (context.currentClass != null) 
            Result.Success(Unit)
        else
            error("'${expr.name.name}'", expr.name.line, "Can't use 'this' outside of a class.")

    private fun visitSuperExpr(expr: Expr.Super, context: Context): Result<Unit> =
        if (context.currentClass != null)
            if (context.currentClass == ClassType.SUBCLASS)
                Result.Success(Unit)
            else
                error(
                    "'${expr.name.name}'", 
                    expr.name.line, 
                    "Can't use 'super' in a class with no superclass."
                )
        else 
            error("'${expr.name.name}'", expr.name.line, "Can't use 'super' outside of a class.")

    private fun withNewScope(context: Context, action: () -> Result<Unit>): Result<Unit> { 
        context.scopes.push(mutableMapOf())
        val t = action()
        context.scopes.pop()
        return t
    }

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

    private fun error(name: String, line: Int, message: String): Result<Nothing> = 
        Result.Error("[line $line] Error at $name: $message")
}
