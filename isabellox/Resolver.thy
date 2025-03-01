theory Resolver
  imports Main
begin


package com.craftinginterpreters.lox

typealias Scope = List<Map<String, Boolean>>

object Resolver {

    private enum class FunctionType {
        FUNCTION,
        INITIALIZER,
        METHOD
    }

    private enum class ClassType {
        CLASS,
        SUBCLASS
    }

    private data class Context(
        val scopes: Scope,
        val currentClass: ClassType?,
        val currentFunction: FunctionType?
    ) {
        fun withScope(scope: Scope): Context = Context(scope, currentClass, currentFunction)
        fun withClass(cls: ClassType): Context = Context(scopes, cls, currentFunction)
        fun withFunction(func: FunctionType): Context = Context(scopes, currentClass, func)

        fun update(name: String, flag: Boolean): Scope = 
            listOf(scopes.first() + (name to flag)) + scopes.drop(1)
    }

    fun resolve(decls: List<Decl>): Result<Unit> =
        visitDecls(decls, Context(listOf(), null, null)).map { _ -> Unit }

    private fun visitDecls(decls: List<Decl>, context: Context): Result<Scope> =
        if (decls.size == 0) 
            Result.Success(context.scopes)
        else
            visitDecl(decls.first(), context).flatMap { scp ->
                visitDecls(decls.drop(1), context.withScope(scp))
        }

    private fun visitDecl(decl: Decl, context: Context): Result<Scope> =
        when (decl) {
            is Decl.Class -> visitClassStmt(decl, context)
            is Decl.Var -> visitVarStmt(decl, context)
            is Decl.Function -> visitFunctionStmt(decl, context)
            is Decl.Statement -> visitStatement(decl.stmt, context).map { _ -> context.scopes }
        }

    private fun visitVarStmt(stmt: Decl.Var, context: Context): Result<Scope> =
        declare(stmt.name, context).flatMap { scp -> 
            visitExpression(stmt.initializer, context.withScope(scp)).map { _ -> 
                define(stmt.name, context.withScope(scp))
            }
        }

    private fun visitFunctionStmt(stmt: Decl.Function, context: Context): Result<Scope> =
        declare(stmt.name, context).flatMap { scp -> 
            val scp1 = define(stmt.name, context.withScope(scp))
            resolveFunction(stmt, context.withScope(scp1).withFunction(FunctionType.FUNCTION))
                .map { _ -> scp1 }
        }

    private fun visitClassStmt(stmt: Decl.Class, ctx: Context): Result<Scope> =
        declare(stmt.name, ctx).flatMap { scp ->
            val ctx1 = ctx.withScope(scp)
            val scp1 = define(stmt.name, ctx1)
            val context = ctx1.withScope(scp1)

            if (stmt.superclass != null) {
                if (stmt.name.name == stmt.superclass.name)
                    error(
                        "'${stmt.superclass.name}'",
                        stmt.superclass.line,
                        "A class can't inherit from itself."
                    )
                else {

                    visitVariableExpr(stmt.superclass, context).flatMap { superclass ->
                        val ctx = 
                            context.withScope(
                                listOf(mapOf("this" to true, "super" to true)) + 
                                context.scopes
                            ).withClass(ClassType.SUBCLASS)
                        visitMethods(stmt.methods, ctx).map { context.scopes }
                    }
                }
            } else {
                val ctx = context
                            .withScope(listOf(mapOf("this" to true)) + context.scopes)
                            .withClass(ClassType.CLASS)
                visitMethods(stmt.methods, ctx)
                    .map { context.scopes }
            }
        }

    private fun visitMethods(meths: List<Decl.Function>, context: Context): Result<Unit> =
        if (meths.size == 0) 
            Result.Success(Unit)
        else {
            val declaration = 
                if (meths.first().name.name == "init") FunctionType.INITIALIZER 
                else FunctionType.METHOD
            resolveFunction(meths.first(), context.withFunction(declaration)).flatMap { _ ->
                visitMethods(meths.drop(1), context)
            } 
        }

    private fun resolveFunction(
        function: Decl.Function, 
        context: Context
    ): Result<Unit> {
        val ctx = context.withScope(listOf(mapOf<String, Boolean>()) + context.scopes)
        return visitParams(function.params, ctx).flatMap { scp -> 
            visitDecls(function.body, ctx.withScope(scp)).map { _ -> Unit }
        }
    }

    private fun visitParams(params: List<Name>, context: Context): Result<Scope> =
        if (params.size == 0) 
            Result.Success(context.scopes)
        else
            declare(params.first(), context).flatMap { scp ->
                val scp1 = define(params.first(), context.withScope(scp))
                visitParams(params.drop(1), context.withScope(scp1))
            }

    private fun visitStatement(stmt: Stmt, context: Context): Result<Unit> =
        when (stmt) {
            is Stmt.If -> visitIfStmt(stmt, context)
            is Stmt.While -> visitWhileStmt(stmt, context)
            is Stmt.Block -> {
                val ctx = context.withScope(listOf(mapOf<String, Boolean>()) + context.scopes)
                visitDecls(stmt.statements, ctx).map { _ -> Unit }
            }
            is Stmt.Expression -> visitExpression(stmt.expression, context)
            is Stmt.Print -> visitExpression(stmt.expression, context)
            is Stmt.Return -> visitReturnStmt(stmt, context)
        }

    private fun visitIfStmt(stmt: Stmt.If, context: Context): Result<Unit> =
        visitExpression(stmt.condition, context).flatMap { _ -> 
            visitStatement(stmt.thenBranch, context).flatMap { _ -> 
                visitStatement(stmt.elseBranch, context)
            }
        }

    private fun visitReturnStmt(stmt: Stmt.Return, context: Context): Result<Unit> =
        if (context.currentFunction != null)
            if (context.currentFunction == FunctionType.INITIALIZER && stmt.value != null)
                error("'return'", stmt.line, "Can't return a value from an initializer.")
            else
                stmt.value
                    ?.let { visitExpression(it, context) } 
                    ?: Result.Success(Unit)
        else
            error("'return'", stmt.line, "Can't return from top-level code.")

    private fun visitWhileStmt(stmt: Stmt.While, context: Context): Result<Unit> =
        visitExpression(stmt.condition, context).flatMap { _ ->
            visitStatement(stmt.body, context).map { _ -> Unit }
        }

    private fun visitExpression(expr: Expr, context: Context): Result<Unit> =
        when (expr) {
            is Expr.Variable -> visitVariableExpr(expr.name, context)
            is Expr.Get -> visitExpression(expr.obj, context)
            is Expr.Set -> visitSetExpr(expr, context)
            is Expr.This -> visitThisExpr(expr, context)
            is Expr.Super -> visitSuperExpr(expr, context)
            is Expr.Assign -> visitExpression(expr.value, context)
            is Expr.Binary -> visitBinaryExpr(expr, context)
            is Expr.Call -> visitCallExpr(expr, context)
            is Expr.Grouping -> visitExpression(expr.expression, context)
            is Expr.Literal -> Result.Success(Unit)
            is Expr.Logical -> visitLogicalExpr(expr, context)
            is Expr.Unary -> visitExpression(expr.right, context)
        }

    private fun visitVariableExpr(expr: Name, context: Context): Result<Unit> =
        if (!context.scopes.isEmpty() && context.scopes.first()[expr.name] == false)
            error(
                "'${expr.name}'", 
                expr.line, 
                "Can't read local variable in its own initializer."
            )
        else
            Result.Success(Unit)
    
    private fun visitBinaryExpr(expr: Expr.Binary, context: Context): Result<Unit> =
        visitExpression(expr.left, context).flatMap { _ -> 
            visitExpression(expr.right, context)
        }

    private fun visitCallExpr(expr: Expr.Call, context: Context): Result<Unit> =
        visitExpression(expr.callee, context).flatMap { _ -> 
            visitArguments(expr.arguments, context)
        }

    private fun visitArguments(args: List<Expr>, context: Context): Result<Unit> =
        if (args.size == 0) 
            Result.Success(Unit)
        else
            visitExpression(args.first(), context).flatMap { _ ->
                visitArguments(args.drop(1), context)
            } 

    private fun visitLogicalExpr(expr: Expr.Logical, context: Context): Result<Unit> =
        visitExpression(expr.left, context).flatMap { _ -> 
            visitExpression(expr.right, context)
        }

    private fun visitSetExpr(expr: Expr.Set, context: Context): Result<Unit> =
        visitExpression(expr.value, context).flatMap { _ -> 
            visitExpression(expr.obj, context)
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

    private fun declare(name: Name, context: Context): Result<Scope> =
        if (context.scopes.isEmpty()) Result.Success(context.scopes)
        else {
            val scope: Map<String, Boolean> = context.scopes.first()
            if (scope.containsKey(name.name))
                error(
                    "'${name.name}'", 
                    name.line, 
                    "Already a variable with this name in this scope."
                )
            else
                Result.Success(context.update(name.name, false))
        }

    private fun define(name: Name, context: Context): Scope = 
        if (context.scopes.isEmpty()) context.scopes
        else context.update(name.name, true)

    private fun error(name: String, line: Int, message: String): Result<Nothing> = 
        Result.Error("[line $line] Error at $name: $message")
}



end