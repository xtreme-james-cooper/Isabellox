theory Isabellox_07_Semantics
  imports Isabellox_06_Denotations
begin

section \<open>Semantics\<close>

text \<open>And now, finally, the meaning of a Lox program. (It is not greatly important, but cute, that 
by using \<open>primrec\<close> everywhere in our denotational definition, Isabelle's termination checker will 
ensure our definition is compositional for us.)\<close>

text \<open>The meaning of a literal is just the obvious associated value.\<close>

primrec denote\<^sub>l :: "literal \<Rightarrow> value" ("\<lbrakk> _ \<rbrakk>\<^sub>l") where
  "\<lbrakk> NIL \<rbrakk>\<^sub>l = VNil"
| "\<lbrakk> BOOLEAN b \<rbrakk>\<^sub>l = VBool b"
| "\<lbrakk> NUMBER d \<rbrakk>\<^sub>l = VNum d"
| "\<lbrakk> STRING d \<rbrakk>\<^sub>l = VStr d"

text \<open>The meaning of a unary operation is just the operation applied to a value, or an error if the 
value is the wrong sort.\<close>

primrec denote\<^sub>u :: "unop \<Rightarrow> nat \<Rightarrow> value \<Rightarrow> value + runtime_error \<times> nat" ("\<lbrakk> _ \<rbrakk>\<^sub>u") where
  "\<lbrakk> NEG \<rbrakk>\<^sub>u line v = (case v of
      VNum n \<Rightarrow> Inl (VNum (0\<^sub>d -\<^sub>d n))
    | _ \<Rightarrow> Inr (BadNumberArg, line))"
| "\<lbrakk> NOT \<rbrakk>\<^sub>u line v = Inl (VBool (\<not> value_to_bool v))"

text \<open>The meaning of a binary operation is longer, with many more cases, but is nearly as 
straightforward. We just must remember to define + for both numbers and strings.\<close>

primrec denote\<^sub>b :: "binop \<Rightarrow> nat \<Rightarrow> value \<Rightarrow> value \<Rightarrow> value + runtime_error \<times> nat" ("\<lbrakk> _ \<rbrakk>\<^sub>b") where
  "\<lbrakk> Plus \<rbrakk>\<^sub>b line l r = (case l of
      VNum n \<Rightarrow> (case l of
        VNum m \<Rightarrow> Inl (VNum (n +\<^sub>d m))
      | _ \<Rightarrow> Inr (BadAddArgs, line))
    | VStr s \<Rightarrow> (case l of
        VStr t \<Rightarrow> Inl (VStr (s @ t))
      | _ \<Rightarrow> Inr (BadAddArgs, line))
    | _ \<Rightarrow> Inr (BadAddArgs, line))"
| "\<lbrakk> Minus \<rbrakk>\<^sub>b line l r = (case l of
      VNum n \<Rightarrow> (case l of
        VNum m \<Rightarrow> Inl (VNum (n -\<^sub>d m))
      | _ \<Rightarrow> Inr (BadNumberArgs, line))
    | _ \<Rightarrow> Inr (BadNumberArgs, line))"
| "\<lbrakk> Times \<rbrakk>\<^sub>b line l r = (case l of
      VNum n \<Rightarrow> (case l of
        VNum m \<Rightarrow> Inl (VNum (n *\<^sub>d m))
      | _ \<Rightarrow> Inr (BadNumberArgs, line))
    | _ \<Rightarrow> Inr (BadNumberArgs, line))"
| "\<lbrakk> Div \<rbrakk>\<^sub>b line l r = (case l of
      VNum n \<Rightarrow> (case l of
        VNum m \<Rightarrow> Inl (VNum (n div\<^sub>d m))
      | _ \<Rightarrow> Inr (BadNumberArgs, line))
    | _ \<Rightarrow> Inr (BadNumberArgs, line))"
| "\<lbrakk> GT \<rbrakk>\<^sub>b line l r = (case l of
      VNum n \<Rightarrow> (case l of
        VNum m \<Rightarrow> Inl (VBool (n >\<^sub>d m))
      | _ \<Rightarrow> Inr (BadNumberArgs, line))
    | _ \<Rightarrow> Inr (BadNumberArgs, line))"
| "\<lbrakk> GTE \<rbrakk>\<^sub>b line l r = (case l of
      VNum n \<Rightarrow> (case l of
        VNum m \<Rightarrow> Inl (VBool (n >\<^sub>d m \<or> n = m))
      | _ \<Rightarrow> Inr (BadNumberArgs, line))
    | _ \<Rightarrow> Inr (BadNumberArgs, line))"
| "\<lbrakk> LT \<rbrakk>\<^sub>b line l r = (case l of
      VNum n \<Rightarrow> (case l of
        VNum m \<Rightarrow> Inl (VBool (m >\<^sub>d n))
      | _ \<Rightarrow> Inr (BadNumberArgs, line))
    | _ \<Rightarrow> Inr (BadNumberArgs, line))"
| "\<lbrakk> LTE \<rbrakk>\<^sub>b line l r = (case l of
      VNum n \<Rightarrow> (case l of
        VNum m \<Rightarrow> Inl (VBool (m >\<^sub>d n \<or> n = m))
      | _ \<Rightarrow> Inr (BadNumberArgs, line))
    | _ \<Rightarrow> Inr (BadNumberArgs, line))"
| "\<lbrakk> EQ \<rbrakk>\<^sub>b line l r = Inl (VBool (l =\<^sub>v r))"
| "\<lbrakk> NEQ \<rbrakk>\<^sub>b line l r = Inl (VBool (\<not>(l =\<^sub>v r)))"

text \<open>The two control flow operators be expected to be more complex, but in fact are the simplest 
yet: we just return a flag indicating whether the left or the right argument should be returned. We 
take advantage of the mathematical nature of our denotation here: jlox or clox, implemented by 
"updating the world in place", must be careful not to evaluate the right side unless necessary for 
fear of triggering unnecessary observable effects. We can immediately evaluate both arguments and 
then throw away the right's side effects if so indicated.\<close>

datatype side = Left | Right

primrec denote\<^sub>c :: "flow_binop \<Rightarrow> value \<Rightarrow> side" ("\<lbrakk> _ \<rbrakk>\<^sub>c") where
  "\<lbrakk> And \<rbrakk>\<^sub>c l = (if value_to_bool l then Right else Left)"
| "\<lbrakk> Or \<rbrakk>\<^sub>c l = (if value_to_bool l then Left else Right)"

text \<open>Expressions are where the complexity of our semantics suddenly jumps. Because expressions 
include function calls, which can cause arbitrary memory effects, output, and even nontermination, 
we now need to move to the full state domain. The meaning of an expression, in some environment and 
with a memory state, is a tuple: the value the expression evaluates to, an updated memory, and an 
output (possibly empty, possibly failed) showing any output that occurred during the evaluation of 
the expression. Well, actually, it's a _set_ of tuples - our Elementary Denotational Semantics 
approach makes the value domain _expressible_, but at the cost of returning a set whose members 
represent possible outcomes of greater or lesser definedness. Strings and outputs are completely 
flat domains, though, so eventually the program will have a denotation that is either empty 
(nonterminating) or a singleton (_the_ single possible result). (We will prove this result below.) 
So it's not a worry in practice.\<close>

text \<open>From here, the exact meaning of an expression is complicated but reads mostly as one would 
expect it to. The fact that we're drawing members from a set rather than simply using a 
subexpression is a bit notationally awkward, but not unmanageably so. We make use of Isabelle's 
monadic do-syntax to keep our code flowing - using set-builders explicitly quickly becomes 
unreadable. We evaluate operator arguments and then apply them, always making sure to thread the 
state from one subexpression to the next and to combine the outputs afterwards (except in the case 
of the short-circuiting operators). We evaluate the callee of a function before the arguments, but 
the arguments before we check that the callee really is a function or class constructor. Class 
constructors allocate an instance; field gets and sets and method calls are treated much like 
variables and function calls.\<close>

text \<open>Amongst all the other things, one of Lox's more unusual semantic features also first shows up 
here: we have _two_ environments being used to define the meaning of an expression. One, \<rho>, is the 
regular lexical environment defined in the usual way, with all its names having statically-locatable 
declarations preceding them in the code; it is indexes into this that the book's resolver finds. The 
other, \<gamma> (for Global), is a _dynamic_ environment. We will not justify it here yet, but notice how 
it is prioritized below the lexical environment in variable lookup and how it is passed into 
function calls along with the other dynamic state (the argument values and the memory). We also use 
it to late-bind \<open>this\<close> in method calls. \<open>super\<close> still requires a special lookup.\<close>

primrec denote\<^sub>e :: "expr \<Rightarrow> env \<Rightarrow> env \<Rightarrow> value memory \<Rightarrow> value state set" ("\<lbrakk> _ \<rbrakk>\<^sub>e")
and denote\<^sub>e\<^sub>s :: "expr list \<Rightarrow> env \<Rightarrow> env \<Rightarrow> value memory \<Rightarrow> value list state set" ("\<lbrakk> _ \<rbrakk>\<^sub>e\<^sub>s") where
  "\<lbrakk> Literal l \<rbrakk>\<^sub>e \<rho> = pure\<^sub>d \<lbrakk> l \<rbrakk>\<^sub>l"
| "\<lbrakk> Variable x \<rbrakk>\<^sub>e \<rho> = lookup_var x \<rho>"
| "\<lbrakk> Unop line op e \<rbrakk>\<^sub>e \<rho> =
    do {
      \<nu> \<leftarrow> \<lbrakk> e \<rbrakk>\<^sub>e \<rho> ;
      case \<lbrakk> op \<rbrakk>\<^sub>u line \<nu> of
        Inl \<nu>' \<Rightarrow> pure\<^sub>d \<nu>'
      | Inr \<epsilon> \<Rightarrow> fail \<epsilon>
    }"
| "\<lbrakk> Binop line e\<^sub>1 op e\<^sub>2 \<rbrakk>\<^sub>e \<rho> = 
    do {
      \<nu>\<^sub>1 \<leftarrow> \<lbrakk> e\<^sub>1 \<rbrakk>\<^sub>e \<rho> ;
      \<nu>\<^sub>2 \<leftarrow> \<lbrakk> e\<^sub>2 \<rbrakk>\<^sub>e \<rho> ; 
      case \<lbrakk> op \<rbrakk>\<^sub>b line \<nu>\<^sub>1 \<nu>\<^sub>2 of
        Inl \<nu> \<Rightarrow> pure\<^sub>d \<nu>
      | Inr \<epsilon> \<Rightarrow> fail \<epsilon>
    }"
| "\<lbrakk> FlowBinop line e\<^sub>1 op e\<^sub>2 \<rbrakk>\<^sub>e \<rho> = 
    do {
      \<nu>\<^sub>1 \<leftarrow> \<lbrakk> e\<^sub>1 \<rbrakk>\<^sub>e \<rho> ;
      case \<lbrakk> op \<rbrakk>\<^sub>c \<nu>\<^sub>1 of
        Left \<Rightarrow> pure\<^sub>d \<nu>\<^sub>1
      | Right \<Rightarrow> \<lbrakk> e\<^sub>2 \<rbrakk>\<^sub>e \<rho>
    }"
| "\<lbrakk> Assign x e \<rbrakk>\<^sub>e \<rho> = 
    do {
      \<alpha> \<leftarrow> lookup_var_addr x \<rho> ;
      \<nu> \<leftarrow> \<lbrakk> e \<rbrakk>\<^sub>e \<rho> ;
      update_mem\<^sub>\<Sigma> \<alpha> \<nu> ;
      pure\<^sub>d \<nu>
    }"
| "\<lbrakk> Call line e es \<rbrakk>\<^sub>e \<rho> = 
    do {
      \<nu> \<leftarrow> \<lbrakk> e \<rbrakk>\<^sub>e \<rho> ;
      \<nu>s \<leftarrow> \<lbrakk> es \<rbrakk>\<^sub>e\<^sub>s \<rho> ;
      f \<leftarrow> case \<nu> of
              VFunc f \<alpha> \<Rightarrow> pure\<^sub>d f
            | VClass c \<alpha> \<Rightarrow> 
                do {
                  \<nu>' \<leftarrow> lookup_mem\<^sub>\<Sigma> (the (methods c ''init'')) ;
                  \<alpha>' \<leftarrow> allocate_mem\<^sub>\<Sigma> (VInstance c Map.empty) ;
                  update_env\<^sub>\<Sigma> ''this'' \<alpha>' ;
                  pure\<^sub>d (as_function \<nu>')
                }
            | _ \<Rightarrow> fail (CallNotFun, line) ;
      if arity f = length \<nu>s 
      then apply f \<nu>s
      else fail (ArityMismatch (arity f) (length \<nu>s), line)
    }"
| "\<lbrakk> Get e x \<rbrakk>\<^sub>e \<rho> = 
    do {
      \<nu> \<leftarrow> \<lbrakk> e \<rbrakk>\<^sub>e \<rho> ;
      case \<nu> of
      VInstance c f \<alpha> \<Rightarrow> (case (f ++ find_method c) (id_name x) of
          Some \<alpha>' \<Rightarrow> 
            do {
              \<nu>' \<leftarrow> lookup_mem\<^sub>\<Sigma> \<alpha>' ;
              downward_closure \<nu>'
            }
        | None \<Rightarrow> fail (UndefinedProp (id_name x), id_line x))
      | _ \<Rightarrow> fail (PropNotInstance, id_line x)
    }"
| "\<lbrakk> Set e\<^sub>1 x e\<^sub>2 \<rbrakk>\<^sub>e \<rho> = 
    do {
      \<nu>\<^sub>1 \<leftarrow> \<lbrakk> e\<^sub>1 \<rbrakk>\<^sub>e \<rho> ;
      \<nu>\<^sub>2 \<leftarrow> \<lbrakk> e\<^sub>2 \<rbrakk>\<^sub>e \<rho> ;
      case \<nu>\<^sub>1 of
        VInstance c f \<alpha> \<Rightarrow> 
          do {
            \<alpha> \<leftarrow> case value_cc \<nu>\<^sub>2 of
                ByValue \<Rightarrow> allocate_mem\<^sub>\<Sigma> (\<lambda>_. \<nu>\<^sub>2)
              | ByReference \<alpha>' \<Rightarrow> pure\<^sub>d \<alpha>' ;
            update_mem\<^sub>\<Sigma> \<alpha> (VInstance c (f(id_name x \<mapsto> \<alpha>)) \<alpha>) ;
            pure\<^sub>d \<nu>\<^sub>2
          }
      | _ \<Rightarrow> fail (FieldNotInstance, id_line x)
    }"
| "\<lbrakk> This line \<rbrakk>\<^sub>e \<rho> = lookup_var (Name ''this'' line) \<rho>"
| "\<lbrakk> Super x \<rbrakk>\<^sub>e \<rho> = 
    do {
      c \<leftarrow> lookup_var (Name ''super'' (id_line x)) \<rho> ;
      \<nu> \<leftarrow> lookup_mem\<^sub>\<Sigma> (the (methods (as_class c) (id_name x))) ;
      downward_closure \<nu>
    }"

| "\<lbrakk> [] \<rbrakk>\<^sub>e\<^sub>s \<rho> = 
    pure\<^sub>d []"
| "\<lbrakk> e # es \<rbrakk>\<^sub>e\<^sub>s \<rho> = 
    do {
      \<nu> \<leftarrow> \<lbrakk> e \<rbrakk>\<^sub>e \<rho> ;
      \<nu>s \<leftarrow> \<lbrakk> es \<rbrakk>\<^sub>e\<^sub>s \<rho> ;
      pure\<^sub>d (\<nu> # \<nu>s)
    }"

text \<open>The denotation of statements is also fairly simple, with the notable exception of \<open>while\<close>.




TODO As
usual in imperative denotational semantics, this is where much of the interest lies. Complicating 
matters for us specifically is that our statement denotations aren't simply \<open>state \<Rightarrow> state\<close> 
functions, so naively applying the standard denotational fixpoint construction doesn't work. 
Instead, we have an \<open>env \<Rightarrow> env \<Rightarrow> value memory \<Rightarrow> value option state set\<close>, like with expressions
(except that the value returned is optional, since statements don't usually evaluate to values but 
can early \<open>return\<close> one). Making a fixpoint out of this isn't impossible, but does require a helper 
method, \<open>iterate_statement\<close>, to handle shuffling the components of the state around.\<close>

primrec iterate_statement :: "value option denotation \<Rightarrow> nat \<Rightarrow> value option denotation" where
  "iterate_statement f 0 = pure\<^sub>d None"
| "iterate_statement f (Suc n) = 
    do {
      \<nu> \<leftarrow> iterate_statement f n ;
      case \<nu> of
        Some \<nu> \<Rightarrow> pure\<^sub>d (Some \<nu>)
      | None \<Rightarrow> f
    }"

text \<open>This approach to denoting \<open>while\<close>s does have its disadvantages, however. In particular, 
\<open>while (true) {}\<close> and \<open>while (true) { print 1; }\<close> both receive the same denotation, \<open>\<emptyset>\<close>, even though 
a user would likely find them quite distinguishable. A more complicated semantics (a trace 
semantics, maybe) could resolve this, but for now we just throw up our hands and declare all 
nonterminating programs identically undefined.\<close>

text \<open>Denotations of declarations are not much more complicated than statements. We accumulate new 
variable bindings in the lexical environment; we don't need to bother returning them from 
declaration _lists_ because every time we finish a declaration list, we close the scope. Function
declarations have to use explicit set-builder notation in order to convert our infinite sets back to 
the fset representation within the value. Classes are the most complex. We bind the class name to 
the class address and "super" to the superclass address. We denote each of the methods, allocating a
new function value each time, and then allocate the class itself.\<close>

text \<open>Declarations have one final subtlety, to do with variable scope. As noted above, Lox has a 
second, global and dynamic, environment. The reason for this is to enable mutual recursion at the 
top level: the static lexical scoping of the rest of the language means that \<open>
fun odd(n) { if (n == 0) return false; else return !even(n-1); };
fun even(n) { if (n == 0) return true; else return !odd(n-1); };
print odd(5);
\<close> would fail with an unbound variable in the body of odd if we didn't have some way around it. The 
solution is to create a second environment, which contains all the top-level variables, even those 
defined later than the currently-executing function, and pass it around dynamically. This means that 
we need a flag on \<open>denote\<^sub>d\<close> and \<open>denote\<^sub>d\<^sub>s\<close> telling us what environment to place the new definition 
in.\<close>

primrec denote\<^sub>s :: "stmt \<Rightarrow> env \<Rightarrow> value option denotation" ("\<lbrakk> _ \<rbrakk>\<^sub>s")
and denote\<^sub>d :: "decl \<Rightarrow> env \<Rightarrow> (value option \<times> env) denotation" ("\<lbrakk> _ \<rbrakk>\<^sub>d")
and denote\<^sub>d\<^sub>s :: "decl list \<Rightarrow> bool \<Rightarrow> env \<Rightarrow> value option denotation" ("\<lbrakk> _ \<rbrakk>\<^sub>d\<^sub>s")
and denote\<^sub>m :: "identifier \<times> func \<Rightarrow> env \<Rightarrow> (identifier \<times> (addr \<Rightarrow> value)) denotation" ("\<lbrakk> _ \<rbrakk>\<^sub>m")
and denote\<^sub>m\<^sub>s :: "(identifier \<times> func) list \<Rightarrow> env \<Rightarrow> env denotation" ("\<lbrakk> _ \<rbrakk>\<^sub>m\<^sub>s")
and denote\<^sub>f :: "func \<Rightarrow> identifier \<Rightarrow> env \<Rightarrow> (addr \<Rightarrow> value) denotation" ("\<lbrakk> _ \<rbrakk>\<^sub>f") where
  "\<lbrakk> Expression e \<rbrakk>\<^sub>s \<rho> = 
    do {
      \<lbrakk> e \<rbrakk>\<^sub>e \<rho> ;
      pure\<^sub>d None
    }"
| "\<lbrakk> Print e \<rbrakk>\<^sub>s \<rho> = 
    do {
      \<nu> \<leftarrow> \<lbrakk> e \<rbrakk>\<^sub>e \<rho> ;
      output\<^sub>\<Sigma> (value_to_string \<nu> @ ''\<newline>'') ;
      pure\<^sub>d None
    }"
| "\<lbrakk> Return line b e \<rbrakk>\<^sub>s \<rho> = 
    do {
      \<nu> \<leftarrow> \<lbrakk> e \<rbrakk>\<^sub>e \<rho> ;
      pure\<^sub>d (Some \<nu>)
    }"
| "\<lbrakk> If e s\<^sub>1 s\<^sub>2 \<rbrakk>\<^sub>s \<rho> = 
    do {
      \<nu> \<leftarrow> \<lbrakk> e \<rbrakk>\<^sub>e \<rho> ;
      if value_to_bool \<nu>
      then \<lbrakk> s\<^sub>1 \<rbrakk>\<^sub>s \<rho>
      else \<lbrakk> s\<^sub>2 \<rbrakk>\<^sub>s \<rho>
    }"
| "\<lbrakk> While e s \<rbrakk>\<^sub>s \<rho> \<gamma> \<sigma> =
    \<Union> (range (\<lambda>n. iterate_statement (do {
        \<nu> \<leftarrow> \<lbrakk> e \<rbrakk>\<^sub>e \<rho> ;
        if value_to_bool \<nu>
        then \<lbrakk> s \<rbrakk>\<^sub>s \<rho>
        else pure\<^sub>d None
      }) n \<gamma> \<sigma>))"
| "\<lbrakk> Block ds \<rbrakk>\<^sub>s \<rho> = \<lbrakk> ds \<rbrakk>\<^sub>d\<^sub>s False \<rho>"

| "\<lbrakk> Statement s \<rbrakk>\<^sub>d \<rho> = 
    do {
      \<nu> \<leftarrow> \<lbrakk> s \<rbrakk>\<^sub>s \<rho> ;
      pure\<^sub>d (\<nu>, Map.empty)
    }"
| "\<lbrakk> VarDecl x e \<rbrakk>\<^sub>d \<rho> = 
    do {
      \<nu> \<leftarrow> \<lbrakk> e \<rbrakk>\<^sub>e \<rho> ;
      \<alpha> \<leftarrow> case value_cc \<nu> of
          ByValue \<Rightarrow> allocate_mem\<^sub>\<Sigma> (\<lambda>_. \<nu>)
        | ByReference \<alpha>' \<Rightarrow> allocate_ptr_mem\<^sub>\<Sigma> \<alpha>' ;
      pure\<^sub>d (None, [id_name x \<mapsto> \<alpha>])
    }"
| "\<lbrakk> FunDecl x f \<rbrakk>\<^sub>d \<rho> = 
    do {
      \<nu> \<leftarrow> \<lbrakk> f \<rbrakk>\<^sub>f x \<rho> ;
      \<alpha> \<leftarrow> allocate_mem\<^sub>\<Sigma> \<nu> ;
      pure\<^sub>d (None, [id_name x \<mapsto> \<alpha>])
    }"
| "\<lbrakk> ClassDecl x sc ms \<rbrakk>\<^sub>d \<rho> = (case sc of
    Some sc \<Rightarrow> 
      do {
        \<alpha>\<^sub>s \<leftarrow> lookup_var_addr sc \<rho> ;
        \<nu> \<leftarrow> lookup_var sc \<rho> ;
        case \<nu> of
        VClass sk _ \<Rightarrow> 
          do {
            update_env\<^sub>\<Sigma> ''super'' \<alpha>\<^sub>s ;
            \<rho>\<^sub>m \<leftarrow> \<lbrakk> ms \<rbrakk>\<^sub>m\<^sub>s \<rho> ;
            \<alpha> \<leftarrow> allocate_mem\<^sub>\<Sigma> (VClass (VCClass (id_name x) (id_line x) (Some sk) \<rho>\<^sub>m)) ;
            pure\<^sub>d (None, [id_name x \<mapsto> \<alpha>])
          }
        | _ \<Rightarrow> fail (SuperclassNotClass, id_line sc)
      }
  | None \<Rightarrow> 
    do {
      \<rho>\<^sub>m \<leftarrow> \<lbrakk> ms \<rbrakk>\<^sub>m\<^sub>s \<rho> ;
      \<alpha> \<leftarrow> allocate_mem\<^sub>\<Sigma> (VClass (VCClass (id_name x) (id_line x) None \<rho>\<^sub>m)) ;
      pure\<^sub>d (None, [id_name x \<mapsto> \<alpha>])
    })"

| "\<lbrakk> [] \<rbrakk>\<^sub>d\<^sub>s isG \<rho> = pure\<^sub>d None"
| "\<lbrakk> d # ds \<rbrakk>\<^sub>d\<^sub>s isG \<rho> =
    do {
      (\<nu>, \<rho>') \<leftarrow> \<lbrakk> d \<rbrakk>\<^sub>d \<rho> ;
      case \<nu> of
        Some \<nu>' \<Rightarrow> pure\<^sub>d (Some \<nu>')
      | None \<Rightarrow> \<lbrakk> ds \<rbrakk>\<^sub>d\<^sub>s isG (if isG then \<rho> else \<rho> ++ \<rho>')
    }"

| "\<lbrakk> (x, f) \<rbrakk>\<^sub>m \<rho> = 
    do {
      \<nu> \<leftarrow> \<lbrakk> f \<rbrakk>\<^sub>f x \<rho> ;
      pure\<^sub>d (x, \<nu>)
    }"

| "\<lbrakk> [] \<rbrakk>\<^sub>m\<^sub>s \<rho> = pure\<^sub>d Map.empty"
| "\<lbrakk> m # ms \<rbrakk>\<^sub>m\<^sub>s \<rho> =
    do {
      (x, \<nu>) \<leftarrow> \<lbrakk> m \<rbrakk>\<^sub>m \<rho> ;
      \<alpha> \<leftarrow> allocate_mem\<^sub>\<Sigma> \<nu> ;
      \<rho>\<^sub>m \<leftarrow> \<lbrakk> ms \<rbrakk>\<^sub>m\<^sub>s \<rho> ;
      pure\<^sub>d (\<rho>\<^sub>m(id_name x \<mapsto> \<alpha>))
    }"

| "\<lbrakk> Function args ds \<rbrakk>\<^sub>f x \<rho> \<gamma>0 \<sigma>0 = 
    { SuccessState (VFunc (VFFunc (id_name x) (length args) f)) \<gamma>0 \<sigma>0 empty_output | f. 
      \<exists>\<gamma> \<gamma>''' \<sigma> \<nu>s \<nu> \<sigma>' \<omega>. 
        ((\<gamma>, \<sigma>, \<nu>s), Inl (\<nu>, \<sigma>', \<omega>)) \<in> fset f \<and> 
        (let (\<rho>', \<sigma>\<^sub>1) = bind_args args \<nu>s \<rho> \<sigma>
        in SuccessState (Some \<nu>) \<gamma>''' \<sigma>' \<omega> \<in> \<lbrakk> ds \<rbrakk>\<^sub>d\<^sub>s False \<rho>' \<gamma> \<sigma>\<^sub>1) } \<union>
    { FailureState (\<omega>' \<oplus> \<omega>) | \<omega>' \<omega>. 
      \<exists>(f::func_behaviour) \<gamma> \<sigma> \<nu>s \<nu> \<sigma>'. 
        ((\<gamma>, \<sigma>, \<nu>s), Inl (\<nu>, \<sigma>', \<omega>')) \<in> fset f \<and> 
        (let (\<rho>', \<sigma>\<^sub>1) = bind_args args \<nu>s \<rho> \<sigma>
        in FailureState \<omega> \<in> \<lbrakk> ds \<rbrakk>\<^sub>d\<^sub>s False \<rho>' \<gamma> \<sigma>\<^sub>1) }"

text \<open>Now, we can define the denotation of an entire program. We can't quite just extract the 
definition list from a \<open>Program\<close> constructor and call \<open>denote\<^sub>d\<^sub>s\<close> in an empty initial state, though:
Lox has one built-in function, a clock. Rather than try to denote actual behaviour of the clock 
function, we underspecify it: it returns _some_ double representing the current time. (We cannot 
have it return the set of all possible \<open>VNum\<close>s, because it would break some of our properties below: 
the denotation sets represent definedness approximations, not nondeterminism.)\<close>

consts get_time :: "unit \<Rightarrow> double"

definition clock_fun :: "func_behaviour set" where
  "clock_fun \<equiv> 
    { fs. \<forall>\<rho> \<sigma> \<nu>s \<Sigma>. ((\<rho>, \<sigma>, \<nu>s), \<Sigma>) \<in> fset fs \<longrightarrow> \<Sigma> = Inl (VNum (get_time ()), \<sigma>, empty_output) }"

primrec denote\<^sub>p :: "prog \<Rightarrow> (output + failure) set" ("\<lbrakk> _ \<rbrakk>\<^sub>p") where
  "\<lbrakk> Program ds \<rbrakk>\<^sub>p = do {
      \<nu>\<^sub>c \<leftarrow> clock_fun ;
      let \<sigma>\<^sub>0 = empty_mem ;
      let (\<alpha>, \<sigma>) = alloc \<sigma>\<^sub>0 (VFunc (VFFunc ''<native fn>'' 0 \<nu>\<^sub>c) (next_addr \<sigma>\<^sub>0)) ;
      \<Sigma> \<leftarrow> \<lbrakk> ds \<rbrakk>\<^sub>d\<^sub>s True [''clock'' \<mapsto> \<alpha>] Map.empty \<sigma> ;
      { state_output \<Sigma> }
    }"

subsection \<open>Semantic Properties\<close>

text \<open>Having built our denotation, we now need to prove that it follows the rules we laid out at the
beginning. Compositionality is assured by Isabelle, as mentioned above; but we need to prove 
something else about the denotation sets we return. Specifically, we need to show that they are 
downwardly closed - for every value in the set, all less-defined values are also in the set - and
_closed under joins_: that is, that for any two values in the set, there is a third value more 
defined than either of them, and it is also in the set. Since non-function values are "flat" - that 
is, have no nontrivial definedness relation - this shows that, say, an expression that evaluates to 
a number can evaluate to no more than one number under our denotational semantics. (Nontermination 
means it could still evaluate to no numbers.) For functions, the closure properties show that the 
semantics do actually approximate a single function, rather than spinning off in all directions. And 
because outputs are flat - they only contain strings, not elements of the full value domain - a 
program can have only two possible outcomes: \<emptyset>, or \<open>{\<omega>}\<close> for some specific \<omega>.\<close>

lemma denote\<^sub>l_unique [simp]: "(\<nu> \<sqsubseteq>\<^sub>\<nu> \<lbrakk> l \<rbrakk>\<^sub>l) = (\<nu> = \<lbrakk> l \<rbrakk>\<^sub>l)"
  by (induction l) simp_all

lemma denote\<^sub>l_unique2 [simp]: "(\<lbrakk> l \<rbrakk>\<^sub>l \<sqsubseteq>\<^sub>\<nu> \<nu>) = (\<nu> = \<lbrakk> l \<rbrakk>\<^sub>l)"
  by (induction l) simp_all

lemma denote\<^sub>u_unique [simp]: "\<lbrakk> u \<rbrakk>\<^sub>u line \<nu> = Inl \<nu>' \<Longrightarrow> (\<nu>'' \<sqsubseteq>\<^sub>\<nu> \<nu>') = (\<nu>'' = \<nu>')"
  by (induction u) (auto split: value.splits)

lemma denote\<^sub>b_unique [simp]: "\<lbrakk> b \<rbrakk>\<^sub>b line \<nu>\<^sub>1 \<nu>\<^sub>2 = Inl \<nu>' \<Longrightarrow> (\<nu>'' \<sqsubseteq>\<^sub>\<nu> \<nu>') = (\<nu>'' = \<nu>')"
  by (induction b) (auto split: value.splits)

lemma denote\<^sub>e_downward_closed [elim]: "\<Sigma> \<in> \<lbrakk> e \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma> \<Longrightarrow> \<Sigma>' \<sqsubseteq>\<^sub>\<Sigma> \<Sigma> \<Longrightarrow> \<Sigma>' \<in> \<lbrakk> e \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma>"
and denote\<^sub>e\<^sub>s_downward_closed [elim]: "\<Sigma>\<^sub>s \<in> \<lbrakk> es \<rbrakk>\<^sub>e\<^sub>s \<rho> \<gamma> \<sigma> \<Longrightarrow> \<Sigma>\<^sub>s' \<sqsubseteq>\<^sub>\<Sigma>\<^sub>s \<Sigma>\<^sub>s \<Longrightarrow> \<Sigma>\<^sub>s' \<in> \<lbrakk> es \<rbrakk>\<^sub>e\<^sub>s \<rho> \<gamma> \<sigma>"
proof (induction e and es arbitrary: \<Sigma> \<Sigma>' \<gamma> \<sigma> and \<Sigma>\<^sub>s \<Sigma>\<^sub>s' \<gamma> \<sigma> rule: denote\<^sub>e.induct denote\<^sub>e\<^sub>s.induct)
  case (Unop line op e)
  thus ?case
  proof (cases \<Sigma>)
    case (SuccessState \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>1)
    with Unop obtain \<nu>\<^sub>2 \<sigma>\<^sub>2 where S: "\<Sigma>' = SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>1 \<sigma>\<^sub>2 \<omega>\<^sub>1 \<and> \<nu>\<^sub>2 \<sqsubseteq>\<^sub>\<nu> \<nu>\<^sub>1 \<and> \<sigma>\<^sub>2 \<sqsubseteq>\<^sub>\<sigma> \<sigma>\<^sub>1" by auto
    from Unop SuccessState obtain \<nu>\<^sub>3 \<gamma>\<^sub>2 \<sigma>\<^sub>3 \<omega>\<^sub>2 \<omega>\<^sub>3 where "SuccessState \<nu>\<^sub>3 \<gamma>\<^sub>2 \<sigma>\<^sub>3 \<omega>\<^sub>2 \<in> \<lbrakk> e \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma> \<and>
      SuccessState \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>3 \<in> (case \<lbrakk> op \<rbrakk>\<^sub>u line \<nu>\<^sub>3 of Inl x \<Rightarrow> pure\<^sub>d x | Inr x \<Rightarrow> fail x) \<gamma>\<^sub>2 \<sigma>\<^sub>3 \<and>
        \<omega>\<^sub>1 = \<omega>\<^sub>2 @ \<omega>\<^sub>3" by auto
    with Unop S have "SuccessState \<nu>\<^sub>3 \<gamma>\<^sub>1 \<sigma>\<^sub>3 \<omega>\<^sub>1 \<in> \<lbrakk> e \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma> \<and> SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>1 \<sigma>\<^sub>2 empty_output \<in> 
      (case \<lbrakk> op \<rbrakk>\<^sub>u line \<nu>\<^sub>3 of Inl x \<Rightarrow> pure\<^sub>d x | Inr x \<Rightarrow> fail x) \<gamma>\<^sub>1 \<sigma>\<^sub>3 \<and> \<omega>\<^sub>1 = \<omega>\<^sub>1 @ empty_output" 
        by (auto split: sum.splits)
    with S show ?thesis by fastforce
  qed simp_all
next
  case (Binop line e\<^sub>1 op e\<^sub>2)
  thus ?case
  proof (cases \<Sigma>)
    case (SuccessState \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>1)
    with Binop obtain \<nu>' \<sigma>' where S': "\<Sigma>' = SuccessState \<nu>' \<gamma>\<^sub>1 \<sigma>' \<omega>\<^sub>1 \<and> \<nu>' \<sqsubseteq>\<^sub>\<nu> \<nu>\<^sub>1 \<and> \<sigma>' \<sqsubseteq>\<^sub>\<sigma> \<sigma>\<^sub>1"
      by fastforce
    from Binop SuccessState obtain \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<omega>\<^sub>5 where V2: 
      "SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<in> \<lbrakk> e\<^sub>1 \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma> \<and>
        ((\<exists>\<nu>\<^sub>2' \<gamma>\<^sub>2' \<sigma>\<^sub>2' \<omega>\<^sub>2. SuccessState \<nu>\<^sub>2' \<gamma>\<^sub>2' \<sigma>\<^sub>2' \<omega>\<^sub>2 \<in> \<lbrakk> e\<^sub>2 \<rbrakk>\<^sub>e \<rho> \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<and> (\<exists>\<omega>\<^sub>3'.
        SuccessState \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>3' \<in> 
          (case \<lbrakk> op \<rbrakk>\<^sub>b line \<nu>\<^sub>2 \<nu>\<^sub>2' of Inl x \<Rightarrow> pure\<^sub>d x | Inr x \<Rightarrow> fail x) \<gamma>\<^sub>2' \<sigma>\<^sub>2' \<and> \<omega>\<^sub>5 = \<omega>\<^sub>2 @ \<omega>\<^sub>3')) \<and>
          \<omega>\<^sub>1 = \<omega>\<^sub>2 @ \<omega>\<^sub>5)" by fastforce
    then obtain \<nu>\<^sub>3 \<gamma>\<^sub>3 \<sigma>\<^sub>3 \<omega>\<^sub>3 \<omega>\<^sub>4 where V3: "SuccessState \<nu>\<^sub>3 \<gamma>\<^sub>3 \<sigma>\<^sub>3 \<omega>\<^sub>3 \<in> \<lbrakk> e\<^sub>2 \<rbrakk>\<^sub>e \<rho> \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<and> 
      SuccessState \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>4 \<in> 
        (case \<lbrakk> op \<rbrakk>\<^sub>b line \<nu>\<^sub>2 \<nu>\<^sub>3 of Inl x \<Rightarrow> pure\<^sub>d x | Inr x \<Rightarrow> fail x) \<gamma>\<^sub>3 \<sigma>\<^sub>3 \<and> \<omega>\<^sub>1 = \<omega>\<^sub>2 @ \<omega>\<^sub>3 @ \<omega>\<^sub>4" 
      by fastforce
    hence V1: "\<lbrakk> op \<rbrakk>\<^sub>b line \<nu>\<^sub>2 \<nu>\<^sub>3 = Inl \<nu>\<^sub>1 \<and> \<gamma>\<^sub>1 = \<gamma>\<^sub>3 \<and> \<omega>\<^sub>4 = empty_output \<and> \<sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<sigma> \<sigma>\<^sub>3" 
      by (cases "\<lbrakk> op \<rbrakk>\<^sub>b line \<nu>\<^sub>2 \<nu>\<^sub>3") simp_all
    from Binop S' V3 V1 have "SuccessState \<nu>\<^sub>3 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>3 \<in> \<lbrakk> e\<^sub>2 \<rbrakk>\<^sub>e \<rho> \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<and> \<sigma>' \<sqsubseteq>\<^sub>\<sigma> \<sigma>\<^sub>1" by fastforce
    with Binop V2 have "SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<in> \<lbrakk> e\<^sub>1 \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma> \<and> 
      SuccessState \<nu>\<^sub>3 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>3 \<in> \<lbrakk> e\<^sub>2 \<rbrakk>\<^sub>e \<rho> \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<and> \<sigma>' \<sqsubseteq>\<^sub>\<sigma> \<sigma>\<^sub>1 \<and> \<omega>\<^sub>3 = \<omega>\<^sub>3 @ empty_output" by auto
    with S' V1 have "\<exists>\<sigma>\<^sub>2 \<nu>\<^sub>3 \<omega>\<^sub>3'. SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<in> \<lbrakk> e\<^sub>1 \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma> \<and> 
      SuccessState \<nu>\<^sub>3 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>3 \<in> \<lbrakk> e\<^sub>2 \<rbrakk>\<^sub>e \<rho> \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<and> SuccessState \<nu>' \<gamma>\<^sub>1 \<sigma>' \<omega>\<^sub>3' \<in> 
        (case \<lbrakk> op \<rbrakk>\<^sub>b line \<nu>\<^sub>2 \<nu>\<^sub>3 of Inl x \<Rightarrow> pure\<^sub>d x | Inr x \<Rightarrow> fail x) \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<and> \<omega>\<^sub>3 = \<omega>\<^sub>3 @ \<omega>\<^sub>3'" 
      by fastforce
    with S' V3 V1 show ?thesis by fastforce
  qed simp_all
next
  case (FlowBinop line e\<^sub>1 op e\<^sub>2)

  have "\<Sigma>' \<in> \<lbrakk> FlowBinop line e\<^sub>1 op e\<^sub>2 \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma>" by simp
  then show ?case by simp
next
  case (Assign x1 x2)
  then show ?case by simp
next
  case (Call x1 x2 x3)
  then show ?case by simp
next
  case (Get x1 x2)
  then show ?case by simp
next
  case (Set x1 x2 x3)
  then show ?case by simp
next
  case (Super x)
  then show ?case by simp
next
  case (Cons_expr x1 x2)
  then show ?case by simp
qed (auto simp add: map_add_def split: option.splits, auto)

lemma denote\<^sub>e_closed_under_joins [simp]: "\<Sigma>\<^sub>1 \<in> \<lbrakk> e \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma> \<Longrightarrow> \<Sigma>\<^sub>2 \<in> \<lbrakk> e \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma> \<Longrightarrow> 
  \<exists>\<Sigma> \<in> \<lbrakk> e \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma>. \<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma> \<and> \<Sigma>\<^sub>2 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma>"
and denote\<^sub>e\<^sub>s_closed_under_joins [simp]: "\<Sigma>\<^sub>1\<^sub>s \<in> \<lbrakk> es \<rbrakk>\<^sub>e\<^sub>s \<rho> \<gamma> \<sigma> \<Longrightarrow> \<Sigma>\<^sub>2\<^sub>s \<in> \<lbrakk> es \<rbrakk>\<^sub>e\<^sub>s \<rho> \<gamma> \<sigma> \<Longrightarrow> 
  \<exists>\<Sigma> \<in> \<lbrakk> es \<rbrakk>\<^sub>e\<^sub>s \<rho> \<gamma> \<sigma>. \<Sigma>\<^sub>1\<^sub>s \<sqsubseteq>\<^sub>\<Sigma>\<^sub>s \<Sigma> \<and> \<Sigma>\<^sub>1\<^sub>s \<sqsubseteq>\<^sub>\<Sigma>\<^sub>s \<Sigma>"
proof (induction e and es arbitrary: \<gamma> \<sigma> and \<gamma> \<sigma> rule: denote\<^sub>e.induct denote\<^sub>e\<^sub>s.induct)
  case (Unop line op e)
  from Unop have "\<Sigma>\<^sub>1 \<in> \<lbrakk> e \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma> \<Longrightarrow> \<Sigma>\<^sub>2 \<in> \<lbrakk> e \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma> \<Longrightarrow> \<exists>\<Sigma>\<in>\<lbrakk> e \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma>. \<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma> \<and> \<Sigma>\<^sub>2 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma>" by simp
  from Unop have "case \<Sigma>\<^sub>1 of
    SuccessState \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>1 \<Rightarrow>
      \<exists>\<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<omega>\<^sub>3.
         SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<in> \<lbrakk> e \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma> \<and>
         SuccessState \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>3
         \<in> (case \<lbrakk> op \<rbrakk>\<^sub>u line \<nu>\<^sub>2 of Inl x \<Rightarrow> pure\<^sub>d x | Inr x \<Rightarrow> fail x) \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<and>
         \<omega>\<^sub>1 = \<omega>\<^sub>2 @ \<omega>\<^sub>3
    | FailureState \<omega>\<^sub>1 \<Rightarrow>
        (\<exists>\<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<omega>\<^sub>3.
            SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<in> \<lbrakk> e \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma> \<and>
            FailureState \<omega>\<^sub>3
            \<in> (case \<lbrakk> op \<rbrakk>\<^sub>u line \<nu>\<^sub>2 of Inl x \<Rightarrow> pure\<^sub>d x | Inr x \<Rightarrow> fail x) \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<and>
            \<omega>\<^sub>1 = \<omega>\<^sub>2 \<oplus> \<omega>\<^sub>3) \<or>
        FailureState \<omega>\<^sub>1 \<in> \<lbrakk> e \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma>" by simp
  from Unop have "case \<Sigma>\<^sub>2 of
    SuccessState \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>1 \<Rightarrow>
      \<exists>\<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<omega>\<^sub>3.
         SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<in> \<lbrakk> e \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma> \<and>
         SuccessState \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>3
         \<in> (case \<lbrakk> op \<rbrakk>\<^sub>u line \<nu>\<^sub>2 of Inl x \<Rightarrow> pure\<^sub>d x | Inr x \<Rightarrow> fail x) \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<and>
         \<omega>\<^sub>1 = \<omega>\<^sub>2 @ \<omega>\<^sub>3
    | FailureState \<omega>\<^sub>1 \<Rightarrow>
        (\<exists>\<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<omega>\<^sub>3.
            SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<in> \<lbrakk> e \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma> \<and>
            FailureState \<omega>\<^sub>3
            \<in> (case \<lbrakk> op \<rbrakk>\<^sub>u line \<nu>\<^sub>2 of Inl x \<Rightarrow> pure\<^sub>d x | Inr x \<Rightarrow> fail x) \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<and>
            \<omega>\<^sub>1 = \<omega>\<^sub>2 \<oplus> \<omega>\<^sub>3) \<or>
        FailureState \<omega>\<^sub>1 \<in> \<lbrakk> e \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma>" by simp


  have "(case \<Sigma> of
     SuccessState \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>1 \<Rightarrow>
       \<exists>\<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<omega>\<^sub>3.
          SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<in> \<lbrakk> e \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma> \<and>
          SuccessState \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>3
          \<in> (case \<lbrakk> op \<rbrakk>\<^sub>u line \<nu>\<^sub>2 of Inl x \<Rightarrow> pure\<^sub>d x | Inr x \<Rightarrow> fail x) \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<and>
          \<omega>\<^sub>1 = \<omega>\<^sub>2 @ \<omega>\<^sub>3
     | FailureState \<omega>\<^sub>1 \<Rightarrow>
         (\<exists>\<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<omega>\<^sub>3.
             SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<in> \<lbrakk> e \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma> \<and>
             FailureState \<omega>\<^sub>3
             \<in> (case \<lbrakk> op \<rbrakk>\<^sub>u line \<nu>\<^sub>2 of Inl x \<Rightarrow> pure\<^sub>d x | Inr x \<Rightarrow> fail x) \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<and>
             \<omega>\<^sub>1 = \<omega>\<^sub>2 \<oplus> \<omega>\<^sub>3) \<or>
         FailureState \<omega>\<^sub>1 \<in> \<lbrakk> e \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma>) \<and>
    \<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma> \<and> \<Sigma>\<^sub>2 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma>" by simp
  then show ?case by auto
next
  case (Binop x1 x2 x3 x4)
  then show ?case by simp
next
  case (FlowBinop x1 x2 x3 x4)
  then show ?case by simp
next
  case (Assign x1 x2)
  then show ?case by simp
next
  case (Call x1 x2 x3)
  then show ?case by simp
next
  case (Get x1 x2)
  then show ?case by simp
next
  case (Set x1 x2 x3)
  then show ?case by simp
next
  case (This x)
  then show ?case by (simp add: map_add_def split: option.splits)
next
  case (Super x)
  then show ?case by simp
next
  case (Cons_expr x1 x2)
  then show ?case by simp
qed force+

lemma denote\<^sub>s_downward_closed [elim]: "\<Sigma>\<^sub>1 \<in> \<lbrakk> s \<rbrakk>\<^sub>s \<gamma> \<rho> \<sigma> \<Longrightarrow> \<Sigma>\<^sub>2 \<sqsubseteq>\<^sub>\<Sigma>\<^sub>o \<Sigma>\<^sub>1 \<Longrightarrow> \<Sigma>\<^sub>2 \<in> \<lbrakk> s \<rbrakk>\<^sub>s \<gamma> \<rho> \<sigma>"
and denote\<^sub>d_downward_closed [elim]: "\<Sigma>\<^sub>1\<^sub>d \<in> \<lbrakk> d \<rbrakk>\<^sub>d \<gamma> \<rho> \<sigma> \<Longrightarrow> xxxx \<Sigma>\<^sub>2\<^sub>d \<Sigma>\<^sub>1\<^sub>d \<Longrightarrow> \<Sigma>\<^sub>2\<^sub>d \<in> \<lbrakk> d \<rbrakk>\<^sub>d \<gamma> \<rho> \<sigma>"
and denote\<^sub>d\<^sub>s_downward_closed [elim]: "\<Sigma>\<^sub>1 \<in> \<lbrakk> ds \<rbrakk>\<^sub>d\<^sub>s b \<gamma> \<rho> \<sigma> \<Longrightarrow> \<Sigma>\<^sub>2 \<sqsubseteq>\<^sub>\<Sigma>\<^sub>o \<Sigma>\<^sub>1 \<Longrightarrow> \<Sigma>\<^sub>2 \<in> \<lbrakk> ds \<rbrakk>\<^sub>d\<^sub>s b \<gamma> \<rho> \<sigma>"
and denote\<^sub>m_downward_closed [elim]: "\<Sigma>\<^sub>1\<^sub>m \<in> \<lbrakk> m \<rbrakk>\<^sub>m \<gamma> \<rho> \<sigma> \<Longrightarrow> yyyy \<Sigma>\<^sub>2\<^sub>m \<Sigma>\<^sub>1\<^sub>m \<Longrightarrow> \<Sigma>\<^sub>2\<^sub>m \<in> \<lbrakk> m \<rbrakk>\<^sub>m \<gamma> \<rho> \<sigma>"
and denote\<^sub>m\<^sub>s_downward_closed [elim]: "\<Sigma>\<^sub>1\<^sub>a \<in> \<lbrakk> ms \<rbrakk>\<^sub>m\<^sub>s \<gamma> \<rho> \<sigma> \<Longrightarrow> zzzz \<Sigma>\<^sub>2\<^sub>a \<Sigma>\<^sub>1\<^sub>a \<Longrightarrow> \<Sigma>\<^sub>2\<^sub>a \<in> \<lbrakk> ms \<rbrakk>\<^sub>m\<^sub>s \<gamma> \<rho> \<sigma>"
  by simp

lemma denote\<^sub>s_closed_under_joins [simp]: "\<Sigma>\<^sub>1 \<in> \<lbrakk> s \<rbrakk>\<^sub>s \<gamma> \<rho> \<sigma> \<Longrightarrow> \<Sigma>\<^sub>2 \<in> \<lbrakk> s \<rbrakk>\<^sub>s \<gamma> \<rho> \<sigma> \<Longrightarrow> 
  \<exists>\<Sigma> \<in> \<lbrakk> s \<rbrakk>\<^sub>s \<gamma> \<rho> \<sigma>. \<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma>\<^sub>o \<Sigma> \<and> \<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma>\<^sub>o \<Sigma>"
and denote\<^sub>d_closed_under_joins [simp]: "\<Sigma>\<^sub>1\<^sub>d \<in> \<lbrakk> d \<rbrakk>\<^sub>d \<gamma> \<rho> \<sigma> \<Longrightarrow> \<Sigma>\<^sub>2\<^sub>d \<in> \<lbrakk> d \<rbrakk>\<^sub>d \<gamma> \<rho> \<sigma> \<Longrightarrow> 
  \<exists>\<Sigma> \<in> \<lbrakk> d \<rbrakk>\<^sub>d \<gamma> \<rho> \<sigma>. xxxx \<Sigma>\<^sub>1\<^sub>d \<Sigma> \<and> xxxx \<Sigma>\<^sub>2\<^sub>d \<Sigma>"
and denote\<^sub>d\<^sub>s_closed_under_joins [simp]: "\<Sigma>\<^sub>1 \<in> \<lbrakk> ds \<rbrakk>\<^sub>d\<^sub>s b \<gamma> \<rho> \<sigma> \<Longrightarrow> \<Sigma>\<^sub>2 \<in> \<lbrakk> ds \<rbrakk>\<^sub>d\<^sub>s b \<gamma> \<rho> \<sigma> \<Longrightarrow> 
  \<exists>\<Sigma> \<in> \<lbrakk> ds \<rbrakk>\<^sub>d\<^sub>s b \<gamma> \<rho> \<sigma>. \<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma>\<^sub>o \<Sigma> \<and> \<Sigma>\<^sub>2 \<sqsubseteq>\<^sub>\<Sigma>\<^sub>o \<Sigma>"
and denote\<^sub>m_closed_under_joins [simp]: "\<Sigma>\<^sub>1\<^sub>m \<in> \<lbrakk> m \<rbrakk>\<^sub>m \<gamma> \<rho> \<sigma> \<Longrightarrow> \<Sigma>\<^sub>2\<^sub>m \<in> \<lbrakk> m \<rbrakk>\<^sub>m \<gamma> \<rho> \<sigma> \<Longrightarrow> 
  \<exists>\<Sigma> \<in> \<lbrakk> m \<rbrakk>\<^sub>m \<gamma> \<rho> \<sigma>. yyyy \<Sigma>\<^sub>1\<^sub>m \<Sigma> \<and> yyyy \<Sigma>\<^sub>2\<^sub>m \<Sigma>"
and denote\<^sub>m\<^sub>s_closed_under_joins [simp]: "\<Sigma>\<^sub>1\<^sub>a \<in> \<lbrakk> ms \<rbrakk>\<^sub>m\<^sub>s \<gamma> \<rho> \<sigma> \<Longrightarrow> \<Sigma>\<^sub>2\<^sub>a \<in> \<lbrakk> ms \<rbrakk>\<^sub>m\<^sub>s \<gamma> \<rho> \<sigma> \<Longrightarrow> 
  \<exists>\<Sigma> \<in> \<lbrakk> ms \<rbrakk>\<^sub>m\<^sub>s \<gamma> \<rho> \<sigma>. zzzz \<Sigma>\<^sub>1\<^sub>a \<Sigma> \<and> zzzz \<Sigma>\<^sub>2\<^sub>a \<Sigma>"
  by simp

lemma denote\<^sub>p_unique [simp]: "\<Sigma>\<^sub>1 \<in> \<lbrakk> p \<rbrakk>\<^sub>p \<Longrightarrow> \<Sigma>\<^sub>2 \<in> \<lbrakk> p \<rbrakk>\<^sub>p \<Longrightarrow> \<Sigma>\<^sub>1 = \<Sigma>\<^sub>2"
  by simp

theorem denote\<^sub>p_single_value [simp]: "\<lbrakk> p \<rbrakk>\<^sub>p = {} \<or> (\<exists>\<omega>. \<lbrakk> p \<rbrakk>\<^sub>p = {\<omega>})"
  by force

text \<open>Finally, we'll run one of the test suites "by hand" to show how the semantics works in 
practice. We pick \<open>test/class/reference_self.lox\<close>, as a fairly small example.\<close>

text \<open>\<open>class Foo { 
  returnSelf() {
    return Foo;
  }
}

print Foo().returnSelf(); // expect: Foo\<close>\<close>

abbreviation reference_self_lox :: prog where
  "reference_self_lox \<equiv> Program [
    ClassDecl (Name ''Foo'' 1) None
      [(Name ''returnSelf'' 2, 
        Function [] [Statement (Return 3 True (Variable (Name ''Foo'' 3)))])], 
    Statement (Print 
      (Call 7 (Get (Call 7 (Variable (Name ''Foo'' 7)) []) (Name ''returnSelf'' 7)) []))
  ]"

theorem inherited_method_lox_meaning: "\<lbrakk> reference_self_lox \<rbrakk>\<^sub>p = {Inl ''Foo\<newline>''}"
proof -

  let ?is_clock = "\<lambda>fs. \<forall>\<rho> \<sigma> \<nu>s \<Sigma>. ((\<rho>, \<sigma>, \<nu>s), \<Sigma>) \<in> fset fs \<longrightarrow> \<Sigma> = Inl (VNum (get_time ()), \<sigma>, empty_output)"
  let ?\<sigma> = "\<lambda>\<nu>\<^sub>c. Mem (Suc 0) ((\<lambda>x. undefined) (Addr 0 := Inl (VFunc (VFFunc ''<native fn>'' 0 \<nu>\<^sub>c) (Addr 0))))"
  let ?f = "(\<lbrakk> Function [] [Statement (Return 3 True (Variable (Name ''Foo'' 3)))] \<rbrakk>\<^sub>f
                     (Name ''returnSelf'' 2) [''clock'' \<mapsto> Addr 0] \<bind>
                    (\<lambda>\<nu>. pure\<^sub>d (Name ''returnSelf'' 2, \<nu>)) \<bind>
                    (\<lambda>(x, \<nu>).
                        allocate_mem\<^sub>\<Sigma> \<nu> \<bind>
                        (\<lambda>\<alpha>. pure\<^sub>d Map.empty \<bind> (\<lambda>\<rho>\<^sub>m. pure\<^sub>d (\<rho>\<^sub>m(id_name x \<mapsto> \<alpha>))))) \<bind>
                    (\<lambda>\<rho>\<^sub>m. allocate_mem\<^sub>\<Sigma> (VClass (VCClass ''Foo'' (Suc 0) None \<rho>\<^sub>m)) \<bind>
                           (\<lambda>\<alpha>. pure\<^sub>d (None, [''Foo'' \<mapsto> \<alpha>]))) \<bind>
                    (\<lambda>(\<nu>, \<rho>').
                        case \<nu> of
                        None \<Rightarrow>
                          \<lbrakk> [Statement
                              (Print
                                (Call 7
                                  (Get (Call 7 (Variable (Name ''Foo'' 7)) [])
                                    (Name ''returnSelf'' 7))
                                  []))] \<rbrakk>\<^sub>d\<^sub>s
                           True (if True then [''clock'' \<mapsto> Addr 0] else [''clock'' \<mapsto> Addr 0] ++ \<rho>')
                        | Some \<nu>' \<Rightarrow> pure\<^sub>d (Some \<nu>')))"


  have "\<And>\<nu>\<^sub>c \<Sigma>. ?is_clock \<nu>\<^sub>c \<Longrightarrow> \<Sigma> \<in> ?f Map.empty (?\<sigma> \<nu>\<^sub>c) \<Longrightarrow> state_output \<Sigma> = Inl ''Foo\<newline>''" 
  proof -
    fix \<nu>\<^sub>c \<Sigma>
    assume X: "\<Sigma> \<in> ?f Map.empty (?\<sigma> \<nu>\<^sub>c)"
    thus "state_output \<Sigma> = Inl ''Foo\<newline>''" 
    proof (cases \<Sigma>)
      case (SuccessState \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>1)
      let ?f2 = "\<lbrakk> Function [] [Statement (Return 3 True (Variable (Name ''Foo'' 3)))] \<rbrakk>\<^sub>f
                       (Name ''returnSelf'' 2) [''clock'' \<mapsto> Addr 0] \<bind>
                      (\<lambda>\<nu>. pure\<^sub>d (Name ''returnSelf'' 2, \<nu>)) \<bind>
                      (\<lambda>(x, \<nu>).
                          allocate_mem\<^sub>\<Sigma> \<nu> \<bind>
                          (\<lambda>\<alpha>. pure\<^sub>d Map.empty \<bind> (\<lambda>\<rho>\<^sub>m. pure\<^sub>d (\<rho>\<^sub>m(id_name x \<mapsto> \<alpha>))))) \<bind>
                      (\<lambda>\<rho>\<^sub>m. allocate_mem\<^sub>\<Sigma> (VClass (VCClass ''Foo'' (Suc 0) None \<rho>\<^sub>m)) \<bind>
                             (\<lambda>\<alpha>. pure\<^sub>d (None, [''Foo'' \<mapsto> \<alpha>])))"
      let ?f1 = "\<lambda>(\<nu>, \<rho>').
                          case \<nu> of
                          None \<Rightarrow>
                            \<lbrakk> [Statement
                                (Print
                                  (Call 7
                                    (Get (Call 7 (Variable (Name ''Foo'' 7)) [])
                                      (Name ''returnSelf'' 7))
                                    []))] \<rbrakk>\<^sub>d\<^sub>s
                             True (if True then [''clock'' \<mapsto> Addr 0] else [''clock'' \<mapsto> Addr 0] ++ \<rho>')
                          | Some \<nu>' \<Rightarrow> pure\<^sub>d (Some \<nu>')"
  
      from X have "\<Sigma> \<in> (?f2 \<bind> ?f1) Map.empty (?\<sigma> \<nu>\<^sub>c)" by simp
  
  
      have "(\<Sigma> \<in> (?f2 \<bind> ?f1) Map.empty (?\<sigma> \<nu>\<^sub>c)) = (case \<Sigma> of 
      SuccessState \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>1 \<Rightarrow> 
        \<exists>\<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<omega>\<^sub>3. SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<in> ?f2 Map.empty (?\<sigma> \<nu>\<^sub>c) \<and> SuccessState \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>3 \<in> ?f1 \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<and> 
          \<omega>\<^sub>1 = \<omega>\<^sub>2 @ \<omega>\<^sub>3
    | FailureState \<omega>\<^sub>1 \<Rightarrow> 
        (\<exists>\<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<omega>\<^sub>3. SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<in> ?f2 Map.empty (?\<sigma> \<nu>\<^sub>c) \<and> FailureState \<omega>\<^sub>3 \<in> ?f1 \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<and> 
          \<omega>\<^sub>1 = \<omega>\<^sub>2 \<oplus> \<omega>\<^sub>3) \<or> FailureState \<omega>\<^sub>1 \<in> ?f2 Map.empty (?\<sigma> \<nu>\<^sub>c))" by simp


      have "\<omega>\<^sub>1 = ''Foo\<newline>''" by simp
      with SuccessState show ?thesis by simp
    next
      case (FailureState \<omega>\<^sub>1)
      let ?f5 = "\<lambda>\<nu>. pure\<^sub>d (Name ''returnSelf'' 2, \<nu>)"
      let ?f4 = "\<lambda>(x, \<nu>).
                          allocate_mem\<^sub>\<Sigma> \<nu> \<bind>
                          (\<lambda>\<alpha>. pure\<^sub>d Map.empty \<bind> (\<lambda>\<rho>\<^sub>m. pure\<^sub>d (\<rho>\<^sub>m(id_name x \<mapsto> \<alpha>))))"
      let ?f3 = "\<lambda>\<rho>\<^sub>m. allocate_mem\<^sub>\<Sigma> (VClass (VCClass ''Foo'' (Suc 0) None \<rho>\<^sub>m)) \<bind>
                             (\<lambda>\<alpha>. pure\<^sub>d (None, [''Foo'' \<mapsto> \<alpha>]))"
      let ?f1 = "\<lambda>(\<nu>, \<rho>').
                          case \<nu> of
                          None \<Rightarrow>
                            \<lbrakk> [Statement
                                (Print
                                  (Call 7
                                    (Get (Call 7 (Variable (Name ''Foo'' 7)) [])
                                      (Name ''returnSelf'' 7))
                                    []))] \<rbrakk>\<^sub>d\<^sub>s
                             True (if True then [''clock'' \<mapsto> Addr 0] else [''clock'' \<mapsto> Addr 0] ++ \<rho>')
                          | Some \<nu>' \<Rightarrow> pure\<^sub>d (Some \<nu>')"

      let ?f2 = "\<lbrakk> Function [] [Statement (Return 3 True (Variable (Name ''Foo'' 3)))] \<rbrakk>\<^sub>f
                       (Name ''returnSelf'' 2) [''clock'' \<mapsto> Addr 0]"

      from X FailureState have "(\<exists>\<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<omega>\<^sub>3. (\<exists>\<nu>\<^sub>3 \<gamma>\<^sub>3 \<sigma>\<^sub>3 \<omega>\<^sub>3 \<omega>\<^sub>4. (\<exists>\<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2.
       (\<exists>\<nu>\<^sub>2' \<sigma>\<^sub>2'.
           SuccessState \<nu>\<^sub>2' \<gamma>\<^sub>2 \<sigma>\<^sub>2' \<omega>\<^sub>2 \<in> ?f2 Map.empty (?\<sigma> \<nu>\<^sub>c) \<and>
           \<nu>\<^sub>2 = (Name ''returnSelf'' 2, \<nu>\<^sub>2') \<and> \<sigma>\<^sub>2 \<sqsubseteq>\<^sub>\<sigma> \<sigma>\<^sub>2') \<and>
       (\<exists>\<omega>\<^sub>3'. SuccessState \<nu>\<^sub>3 \<gamma>\<^sub>3 \<sigma>\<^sub>3 \<omega>\<^sub>3' \<in> ?f4 \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<and> \<omega>\<^sub>3 = \<omega>\<^sub>2 @ \<omega>\<^sub>3')) \<and> 
        (\<exists>\<nu>\<^sub>2' \<sigma>\<^sub>2'.
       alloc \<sigma>\<^sub>3 (VClass (VCClass ''Foo'' (Suc 0) None \<nu>\<^sub>3) (next_addr \<sigma>\<^sub>3)) = (\<nu>\<^sub>2', \<sigma>\<^sub>2') \<and>
       \<nu>\<^sub>2 = (None, [''Foo'' \<mapsto> \<nu>\<^sub>2']) \<and> \<gamma>\<^sub>2 = \<gamma>\<^sub>3 \<and> \<sigma>\<^sub>2 \<sqsubseteq>\<^sub>\<sigma> \<sigma>\<^sub>2' \<and> \<omega>\<^sub>4 = empty_output) \<and> \<omega>\<^sub>2 = \<omega>\<^sub>3 @ \<omega>\<^sub>4) \<and> 
        FailureState \<omega>\<^sub>3 \<in> ?f1 \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<and> \<omega>\<^sub>1 = \<omega>\<^sub>2 \<oplus> \<omega>\<^sub>3) \<or> 

        (\<exists>\<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<omega>\<^sub>3 \<nu>\<^sub>3 \<gamma>\<^sub>3 \<sigma>\<^sub>3. SuccessState \<nu>\<^sub>3 \<gamma>\<^sub>3 \<sigma>\<^sub>3 \<omega>\<^sub>2 \<in> ?f2 Map.empty (?\<sigma> \<nu>\<^sub>c) \<and>
        \<nu>\<^sub>2 = (Name ''returnSelf'' 2, \<nu>\<^sub>3) \<and> \<gamma>\<^sub>2 = \<gamma>\<^sub>3 \<and> \<sigma>\<^sub>2 \<sqsubseteq>\<^sub>\<sigma> \<sigma>\<^sub>3 \<and> FailureState \<omega>\<^sub>3 \<in> ?f4 \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<and> 
        \<omega>\<^sub>1 = \<omega>\<^sub>2 \<oplus> \<omega>\<^sub>3) \<or> 

      (FailureState \<omega>\<^sub>1 \<in> ?f2 Map.empty (?\<sigma> \<nu>\<^sub>c))" by simp


      have "False" by simp
      with FailureState show ?thesis by simp
    qed
  qed
  hence X: "{x. \<exists>\<nu>\<^sub>c. ?is_clock \<nu>\<^sub>c \<and> (\<exists>\<Sigma> \<in> ?f Map.empty (?\<sigma> \<nu>\<^sub>c). x = state_output \<Sigma>)} \<subseteq>
    {Inl ''Foo\<newline>''}" by auto


  have "?is_clock \<nu>\<^sub>c \<and> \<Sigma> \<in> ?f Map.empty (?\<sigma> \<nu>\<^sub>c) \<and> Inl ''Foo\<newline>'' = state_output \<Sigma>" by simp
  hence "\<exists>\<nu>\<^sub>c. ?is_clock \<nu>\<^sub>c \<and> (\<exists>\<Sigma> \<in> ?f Map.empty (?\<sigma> \<nu>\<^sub>c). Inl ''Foo\<newline>'' = state_output \<Sigma>)" by blast
  with X show ?thesis by (auto simp add: empty_mem_def Set.bind_def clock_fun_def)
qed

end