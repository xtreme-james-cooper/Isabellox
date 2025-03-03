theory Resolver
  imports AbstractSyntax
begin

section \<open>Resolver\<close>

text \<open>At this point, it seems like we could simply begin defining the meaning of program execution. 
However, Lox has a variable-resolution step (separate in jlox; part of the compilation process in 
clox) that statically eliminates certain programs _before_ interpretation begins: 
\<open>print 3; fun foo() { var x = x; }\<close>, for example, immediately prints "[line 3] Error at 'x': Can't 
read local variable in its own initializer." to stderr without printing anything to stdout. (Indeed, 
if run, the dynamic flow of the program would never even enter the body of the function \<open>foo\<close>; the 
resolver flags \<open>x\<close>'s initialization as invalid anyways.) Likewise, the program 
\<open>print nil.y; fun foo() { var x = x; }\<close> prints the same error even though execution would have 
aborted before the function definition was reached. So we need one initial pass to gather up these 
errors.\<close>

text \<open>The resolver also, as its name suggests, gives every (lexically-bound) variable an index into 
the runtime environment stack, speeding variable lookup. This is purely an optimization, though, and 
does not observably affect the semantics. Our semantic definition will use strings as its names all 
the way through.\<close>

text \<open>We define a function context for the resolver to work with: at top-level, in a block but not 
in a function or class, in a function, in a class constructor, or in a method; and for the last two,
whether there's a superclass or not.\<close>

datatype superclass = HasSuperclass | NoSuperclass
datatype function_context = 
  TopLevel | TopLevelBlock | TopLevelFunction | Constructor superclass | Method superclass 

text \<open>We also define some error messaging helpers: the types of errors the resolver can throw, and 
their representations as strings, plus a function to print out the full error message.\<close>

datatype error = 
  VarInOwnInit | ThisOutOfClass | SuperOutOfClass | SuperNotSubclass | TopLevelReturn 
  | ReturnFromCtor | RedeclareVar | SubclassOfSelf

primrec error_message :: "error \<Rightarrow> string" where
  "error_message VarInOwnInit = ''Can't read local variable in its own initializer.''"
| "error_message ThisOutOfClass = ''Can't use '' @ sq @ ''this'' @ sq @ '' outside of a class.''"
| "error_message SuperOutOfClass = ''Can't use '' @ sq @ ''super'' @ sq @ '' outside of a class.''"
| "error_message SuperNotSubclass = 
    ''Can't use '' @ sq @ ''super'' @ sq @ '' in a class with no superclass.''"
| "error_message TopLevelReturn = ''Can't return from top-level code.''"
| "error_message ReturnFromCtor = ''Can't return a value from an initializer.''"
| "error_message RedeclareVar = ''Already a variable with this name in this scope.''"
| "error_message SubclassOfSelf = ''A class can't inherit from itself.''"

primrec print_error :: "error \<times> identifier \<Rightarrow> string" where
  "print_error (e, x) = 
    ''[line '' @ nat_to_string (id_line x) @ ''] Error at '' @ sq @ id_name x @ sq @ '': '' @ 
      error_message e @ nl"

text \<open>Now, the resolver itself. Resolving an expression is mostly walking the tree down to where 
errors can occur: that is to say variables, including the special "variables" \<open>this\<close> and \<open>super\<close>. 
For this purpose we need our function context, and also an indicator of which, if any, variable 
we're initializing.\<close>

primrec resolve\<^sub>e :: "string option \<Rightarrow> function_context \<Rightarrow> expr \<Rightarrow> (error \<times> identifier) list" 
    where
  "resolve\<^sub>e y fc (Literal l) = []"
| "resolve\<^sub>e y fc (Variable x) = (if y = Some (id_name x) then [(VarInOwnInit, x)] else [])"
| "resolve\<^sub>e y fc (Operation _ _ e\<^sub>1 _ e\<^sub>2) = resolve\<^sub>e y fc e\<^sub>1 @ resolve\<^sub>e y fc e\<^sub>2"
| "resolve\<^sub>e y fc (Assign _ e) = resolve\<^sub>e y fc e"
| "resolve\<^sub>e y fc (Call _ e es) = resolve\<^sub>e y fc e @ concat (map (resolve\<^sub>e y fc) es)"
| "resolve\<^sub>e y fc (Get _ e _) = resolve\<^sub>e y fc e"
| "resolve\<^sub>e y fc (Set e\<^sub>1 _ e\<^sub>2) = resolve\<^sub>e y fc e\<^sub>1 @ resolve\<^sub>e y fc e\<^sub>2"
| "resolve\<^sub>e y fc (This l) = (case fc of
      TopLevel \<Rightarrow> [(ThisOutOfClass, Name ''this'' l)] 
    | TopLevelBlock \<Rightarrow> [(ThisOutOfClass, Name ''this'' l)] 
    | TopLevelFunction \<Rightarrow> [(ThisOutOfClass, Name ''this'' l)] 
    | Constructor _ \<Rightarrow> []
    | Method _ \<Rightarrow> [])"
| "resolve\<^sub>e y fc (Super x) = (case fc of
      TopLevel \<Rightarrow> [(SuperOutOfClass, x)]
    | TopLevelBlock \<Rightarrow> [(SuperOutOfClass, x)]
    | TopLevelFunction \<Rightarrow> [(SuperOutOfClass, x)]
    | Constructor HasSuperclass \<Rightarrow> []
    | Constructor NoSuperclass \<Rightarrow> [(SuperNotSubclass, x)]
    | Method HasSuperclass \<Rightarrow> []
    | Method NoSuperclass \<Rightarrow> [(SuperNotSubclass, x)])"

text \<open>Statements are similarly simple, although \<open>return\<close> provides one point of interest: the 
resolver considers \<open>class Foo { init() { return; } }\<close> and \<open>class Foo { init() { return nil; } }\<close> to 
be distinct, the former fine and the latter illegal, so we must too, hence our flag for the \<open>Return\<close>
constructor in the previous section.\<close>

text \<open>Compared to expressions and statements, resolving a declaration is quite complex. We have to 
keep track of which names have already been declared in the current scope, and if a variable is 
redeclared _and_ we are not at the top level, report an error. (This distinct treatment of the 
topmost scope will be a feature of the main semantics as well.) This also means we can't just gather 
up the errors, but must return a set of most-recent-scope variables as well. Similarly, when passing 
into a function or class definition, we must determine the correct function context for the body. 
All this bookkeeping means we have separate resolution functions for parameter lists, declaration 
lists, and method lists, as well as a a helper (\<open>ctorize\<close>) to determine if a method is a 
constructor.\<close>

fun ctorize :: "function_context \<Rightarrow> func \<Rightarrow> function_context" where
  "ctorize (Method hasSc) (Function x as ds) = 
    (if id_name x = ''init'' then Constructor else Method) hasSc"
| "ctorize fc f = fc"

primrec resolve\<^sub>p\<^sub>s :: "string set \<Rightarrow> identifier list \<Rightarrow> (error \<times> identifier) list" where
  "resolve\<^sub>p\<^sub>s xs [] = []"
| "resolve\<^sub>p\<^sub>s xs (y # ys) = (if id_name y \<in> xs then [(RedeclareVar, y)] else []) @ resolve\<^sub>p\<^sub>s xs ys"

primrec resolve\<^sub>s :: "function_context \<Rightarrow> stmt \<Rightarrow> (error \<times> identifier) list"
and resolve\<^sub>d :: "function_context \<Rightarrow> string set \<Rightarrow> decl \<Rightarrow> string set \<times> (error \<times> identifier) list" 
and resolve\<^sub>d\<^sub>s :: "function_context \<Rightarrow> string set \<Rightarrow> decl list \<Rightarrow> (error \<times> identifier) list" 
and resolve\<^sub>f :: "function_context \<Rightarrow> func \<Rightarrow> (error \<times> identifier) list" 
and resolve\<^sub>m\<^sub>s :: "function_context \<Rightarrow> string set \<Rightarrow> func list \<Rightarrow> (error \<times> identifier) list" where
  "resolve\<^sub>s fc (Expression e) = resolve\<^sub>e None fc e"
| "resolve\<^sub>s fc (Print e) = resolve\<^sub>e None fc e"
| "resolve\<^sub>s fc (Return l f e) = (case fc of
      TopLevel \<Rightarrow> [(TopLevelReturn, Name ''return'' l)] 
    | TopLevelBlock \<Rightarrow> [(TopLevelReturn, Name ''return'' l)] 
    | TopLevelFunction \<Rightarrow> []
    | Constructor _ \<Rightarrow> if f then [(ReturnFromCtor, Name ''return'' l)] else []
    | Method _ \<Rightarrow> []) @ resolve\<^sub>e None fc e"
| "resolve\<^sub>s fc (If e s\<^sub>1 s\<^sub>2) = resolve\<^sub>e None fc e @ resolve\<^sub>s fc s\<^sub>1 @ resolve\<^sub>s fc s\<^sub>2"
| "resolve\<^sub>s fc (While e s) = resolve\<^sub>e None fc e @ resolve\<^sub>s fc s"
| "resolve\<^sub>s fc (Block ds) = resolve\<^sub>d\<^sub>s (if fc = TopLevel then TopLevelBlock else fc) {} ds"

| "resolve\<^sub>d fc xs (Statement s) = (xs, resolve\<^sub>s fc s)"
| "resolve\<^sub>d fc xs (VarDecl x e) = 
    (insert (id_name x) xs, (if fc \<noteq> TopLevel \<and> id_name x \<in> xs then [(RedeclareVar, x)] else []) @ 
      resolve\<^sub>e (Some (id_name x)) fc e)"
| "resolve\<^sub>d fc xs (ClassDecl x y fs) = 
    (insert (id_name x) xs, (if fc \<noteq> TopLevel \<and> id_name x \<in> xs then [(RedeclareVar, x)] else []) @ 
      (case y of 
        Some sc \<Rightarrow> if id_name sc = id_name x then [(SubclassOfSelf, sc)] else [] 
      | None \<Rightarrow> []) @ resolve\<^sub>m\<^sub>s (Method (if y = None then NoSuperclass else HasSuperclass)) {} fs)"
| "resolve\<^sub>d fc xs (FunDecl f) =     
    (insert (id_name (fun_name f)) xs, 
      (if fc \<noteq> TopLevel \<and> id_name (fun_name f) \<in> xs then [(RedeclareVar, fun_name f)] else []) @ 
        resolve\<^sub>f TopLevelFunction f)"

| "resolve\<^sub>d\<^sub>s fc xs [] = []"
| "resolve\<^sub>d\<^sub>s fc xs (d # ds) = (let (xs', errs) = resolve\<^sub>d fc xs d in errs @ resolve\<^sub>d\<^sub>s fc xs' ds)"

| "resolve\<^sub>f fc (Function x ps ds) = resolve\<^sub>p\<^sub>s {} ps @ resolve\<^sub>d\<^sub>s fc {} ds"

| "resolve\<^sub>m\<^sub>s fc xs [] = []"
| "resolve\<^sub>m\<^sub>s fc xs (m # ms) = 
    (if id_name (fun_name m) \<in> xs then [(RedeclareVar, fun_name m)] else []) @ 
      resolve\<^sub>f (ctorize fc m) m @ resolve\<^sub>m\<^sub>s fc (insert (id_name (fun_name m)) xs) ms"

text \<open>Now that the hard part of resolution is done, we resolve the top-level program and assemble 
the errors (if any) into a single report message.\<close>

primrec resolve\<^sub>p :: "prog \<Rightarrow> string" where
  "resolve\<^sub>p (Program ds) = concat (map print_error (resolve\<^sub>d\<^sub>s TopLevel {} ds))"

end