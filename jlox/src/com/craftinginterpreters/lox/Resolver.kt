package com.craftinginterpreters.lox

import java.util.*

data class Index(val name: String, val depth: Int, val line: Int)

class Resolver(private val interpreter: Interpreter) {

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

    private fun resolve(stmt: Stmt<Name>, context: Context) {
        when (stmt) {
            is Stmt.If -> visitIfStmt(stmt, context)
            is Stmt.While -> visitWhileStmt(stmt, context)
            is Stmt.Block -> withNewScope(context) ({ resolve(stmt.statements, context) })
            is Stmt.Expression -> resolve(stmt.expression, context)
            is Stmt.Print -> resolve(stmt.expression, context)
            is Stmt.Return -> visitReturnStmt(stmt, context)
        }
    }

    private fun visitIfStmt(stmt: Stmt.If<Name>, context: Context) {
        resolve(stmt.condition, context)
        resolve(stmt.thenBranch, context)
        resolve(stmt.elseBranch, context)
    }

    private fun visitReturnStmt(stmt: Stmt.Return<Name>, context: Context) {
        if (context.currentFunction != null) {
            if (context.currentFunction == FunctionType.INITIALIZER && stmt.value != null) {
                Lox.error("'return'", stmt.line, "Can't return a value from an initializer.")
            } else {
                stmt.value?.let { resolve(it, context) }
            }
        } else {
            Lox.error("'return'", stmt.line, "Can't return from top-level code.")
        }
    }

    private fun visitWhileStmt(stmt: Stmt.While<Name>, context: Context) {
        resolve(stmt.condition, context)
        resolve(stmt.body, context)
    }

    private fun visitClassStmt(stmt: Decl.Class<Name>, context: Context) {
        declare(stmt.name, context)
        define(stmt.name, context)

        if (stmt.superclass != null && stmt.name.name == stmt.superclass.name) {
            Lox.error(
                "'${stmt.superclass.name}'",
                stmt.superclass.line,
                "A class can't inherit from itself."
            )
        }

        val enclosedContext = context.withClass(
            if (stmt.superclass != null) ClassType.SUBCLASS else ClassType.CLASS
        )

        if (stmt.superclass != null) {
            visitVariableExpr(stmt.superclass, enclosedContext)
        }

        (if (stmt.superclass != null) withNewScope(enclosedContext) else withoutScope) ({
            if (stmt.superclass != null) {
                enclosedContext.scopes.peek()["super"] = true
            }
            withNewScope(enclosedContext) ({
                enclosedContext.scopes.peek()["this"] = true

                stmt.methods.forEach {
                    val declaration = 
                        if (it.name.name == "init") FunctionType.INITIALIZER else FunctionType.METHOD
                    resolveFunction(it, enclosedContext.withFunction(declaration))
                }
            })
        })
    }

    private fun resolveFunction(
        function: Decl.Function<Name>, 
        context: Context
    ) {
        withNewScope(context) ({
            for (param in function.params) {
                declare(param, context)
                define(param, context)
            }
            resolve(function.body, context)
        })
    }

    fun resolve(statements: List<Decl<Name>>, context: Context) = 
        statements.forEach { resolve(it, context) }

    private fun resolve(decl: Decl<Name>, context: Context) {
        when (decl) {
            is Decl.Class -> visitClassStmt(decl, context)
            is Decl.Var -> visitVarStmt(decl, context)
            is Decl.Function -> visitFunctionStmt(decl, context)
            is Decl.Statement -> resolve(decl.stmt, context)
        }
    }

    private fun visitVarStmt(stmt: Decl.Var<Name>, context: Context) {
        declare(stmt.name, context)
        resolve(stmt.initializer, context)
        define(stmt.name, context)
    }

    private fun visitFunctionStmt(stmt: Decl.Function<Name>, context: Context) {
        declare(stmt.name, context)
        define(stmt.name, context)

        resolveFunction(stmt, context.withFunction(FunctionType.FUNCTION))
    }

    private fun resolve(expr: Expr<Name>, context: Context) {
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
            is Expr.Literal -> {}
            is Expr.Logical -> visitLogicalExpr(expr, context)
            is Expr.Unary -> resolve(expr.right, context)
        }
    }

    private fun visitVariableExpr(expr: Name, context: Context) {
        if (!context.scopes.isEmpty() && context.scopes.peek()[expr.name] == false) {
            Lox.error(
                "'${expr.name}'", 
                expr.line, 
                "Can't read local variable in its own initializer."
            )
        } else {
            resolveLocal(expr, context)
        }
    }

    private fun visitAssignExpr(expr: Expr.Assign<Name>, context: Context) {
        resolve(expr.value, context)
        resolveLocal(expr.name, context)
    }

    private fun visitBinaryExpr(expr: Expr.Binary<Name>, context: Context) {
        resolve(expr.left, context)
        resolve(expr.right, context)
    }

    private fun visitCallExpr(expr: Expr.Call<Name>, context: Context) {
        resolve(expr.callee, context)
        expr.arguments.map { resolve(it, context) }
    }

    private fun visitLogicalExpr(expr: Expr.Logical<Name>, context: Context) {
        resolve(expr.left, context)
        resolve(expr.right, context)
    }

    private fun visitSetExpr(expr: Expr.Set<Name>, context: Context) {
        resolve(expr.value, context)
        resolve(expr.obj, context)
    }

    private fun visitThisExpr(expr: Expr.This<Name>, context: Context) {
        if (context.currentClass != null) {
            resolveLocal(expr.name, context)
        } else {
            Lox.error("'${expr.name.name}'", expr.name.line, "Can't use 'this' outside of a class.")
        }
    }

    private fun visitSuperExpr(expr: Expr.Super<Name>, context: Context) {
        if (context.currentClass != null) {
            if (context.currentClass == ClassType.SUBCLASS) {
                resolveLocal(expr.name, context)
            } else {
                Lox.error(
                    "'${expr.name.name}'", 
                    expr.name.line, 
                    "Can't use 'super' in a class with no superclass."
                )
            }
        } else {
            Lox.error("'${expr.name.name}'", expr.name.line, "Can't use 'super' outside of a class.")
        } 
    }

    private val withNewScope: (Context) -> (() -> Unit) -> Unit = { context -> { action ->
        context.scopes.push(HashMap<String, Boolean>())
        action()
        context.scopes.pop()
    }}

    private val withoutScope : (() -> Unit) -> Unit = { action ->
        action()
    }

    private fun declare(name: Name, context: Context) {
        if (context.scopes.isEmpty()) return

        val scope: MutableMap<String, Boolean> = context.scopes.peek()
        if (scope.containsKey(name.name)) {
            Lox.error("'${name.name}'", name.line, "Already a variable with this name in this scope.")
        }
        scope[name.name] = false
    }

    private fun define(name: Name, context: Context) = 
        if (!context.scopes.isEmpty()) context.scopes.peek()[name.name] = true else Unit

    private fun resolveLocal(name: Name, context: Context) {
        for (i in context.scopes.indices.reversed()) {
            if (context.scopes[i].containsKey(name.name)) {
                interpreter.resolve(name, context.scopes.size - 1 - i)
                return
            }
        }
    }

}
