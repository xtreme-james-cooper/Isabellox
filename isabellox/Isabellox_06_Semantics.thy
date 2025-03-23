theory Isabellox_06_Semantics
  imports Isabellox_05_Values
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
(nonterminating) or a singleton (_the_ single possible result). We will prove this result below. So 
it's not a worry in practice.\<close>

text \<open>We use the output as a proxy for success or failure of the expression (and later, statement, 
declaration, or program) as a whole; since, ultimately, the state and values are discarded and the 
overall meaning of a program is just its output, we can allow the other parts of the dynamic state 
to become anything after the first error, so long as we ignore all further output. In particular, 
and similar to how we evaluated both halves of the short circuit operator before sometimes 
discarding one, we can "continue" evaluating the program, with the output unchanged. This justifies 
our use of the much simpler \<open>'a \<times> value memory \<times> output\<close> rather than, say 
\<open>'a \<times> value memory \<times> string + string \<times> string\<close> (more accurate to what is "really" happening in a 
real implementation, but much more tedious to work with in Isabelle). The left-to-right aborting 
combine operation on states implements this behaviour.\<close>

type_synonym 'a state = "'a \<times> value memory \<times> output"

definition combine_state :: "output \<Rightarrow> 'a state \<Rightarrow> 'a state" (infixr "\<Oplus>" 65) where
  "\<omega> \<Oplus> \<Sigma> \<equiv> (case \<Sigma> of (\<nu>, \<sigma>, \<omega>') \<Rightarrow> (\<nu>, \<sigma>, \<omega> \<oplus> \<omega>'))"

text \<open>We also make a generic failed state. Since, as noted, the other parts of a failed state cannot 
further affect the output, there is no need to give them meaningful values.\<close>

definition fail :: "runtime_error \<times> nat \<Rightarrow> 'a state" where
  "fail err \<equiv> (undefined, undefined, FailureOut '''' err)"

text \<open>We also define an argument-binding utility. It of course respects our calling conventions, but
it doesn't check that the arities match - we save that for the main semantic definitions.\<close>

primrec bind_args :: "identifier list \<Rightarrow> value list \<Rightarrow> env \<Rightarrow> value memory \<Rightarrow> env \<times> value memory"
    where
  "bind_args [] \<nu>s \<rho> \<sigma> = (\<rho>, \<sigma>)"
| "bind_args (x # xs) \<nu>s \<rho> \<sigma> = (
      let (\<alpha>, \<sigma>') = case value_cc (hd \<nu>s) of
          ByValue \<Rightarrow> alloc \<sigma> (hd \<nu>s)
        | ByReference \<alpha>' \<Rightarrow> (\<alpha>', \<sigma>)
      in bind_args xs (tl \<nu>s) (\<rho>(id_name x \<mapsto> \<alpha>)) \<sigma>')"

text \<open>When the denotation looks up variables, it then takes the set of all values no more defined 
than the one it has - that is, the _downward closure_.\<close>

primrec lookup_var :: "identifier \<Rightarrow> env \<Rightarrow> value memory \<Rightarrow> value state set" where
  "lookup_var (Name x line) \<rho> \<sigma> = (case \<rho> x of
      Some \<alpha> \<Rightarrow> { (\<nu>, \<sigma>, empty_output) | \<nu>. \<nu> \<sqsubseteq>\<^sub>\<nu> lookup \<sigma> \<alpha> }
    | None \<Rightarrow> { fail (UndefinedVariable x, line) })"

text \<open>From here, the exact meaning of an expression is complicated but reads mostly as one would 
expect it to. The fact that we're drawing members from a set rather than simply using a 
subexpression is a bit notationally awkward, but not unmanageably so. We make heavy use of 
\<open>Set.bind\<close> to keep our code flowing - using set-builders explicitly quickly becomes unreadable. We 
evaluate operator arguments and then apply them, always making sure to thread the state from one 
subexpression to the next and to combine the outputs afterwards (except in the case of the 
short-circuiting operators). We evaluate the callee of a function before the arguments, but the 
arguments before we check that the callee really is a function or class constructor. Class 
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
and denote\<^sub>e\<^sub>s :: "expr list \<Rightarrow> env \<Rightarrow> env \<Rightarrow> value memory \<Rightarrow> 
    (value list \<times> value memory \<times> output) set" ("\<lbrakk> _ \<rbrakk>\<^sub>e\<^sub>s") where
  "\<lbrakk> Literal l \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma> = 
    { (\<lbrakk> l \<rbrakk>\<^sub>l, \<sigma>, empty_output) }"
| "\<lbrakk> Variable x \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma> = lookup_var x (\<gamma> ++ \<rho>) \<sigma>"
| "\<lbrakk> Unop line op e \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma> = 
    Set.bind (\<lbrakk> e \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma>) (\<lambda>(\<nu>, \<sigma>', \<omega>). 
        case \<lbrakk> op \<rbrakk>\<^sub>u line \<nu> of
        Inl \<nu>' \<Rightarrow> { (\<nu>', \<sigma>', \<omega>) }
      | Inr \<epsilon> \<Rightarrow> { \<omega> \<Oplus> fail \<epsilon> })"
| "\<lbrakk> Binop line e\<^sub>1 op e\<^sub>2 \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma> = 
    Set.bind (\<lbrakk> e\<^sub>1 \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma>) (\<lambda>(\<nu>\<^sub>1, \<sigma>\<^sub>1, \<omega>\<^sub>1). 
      Set.bind (\<lbrakk> e\<^sub>2 \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma>\<^sub>1) (\<lambda>(\<nu>\<^sub>2, \<sigma>\<^sub>2, \<omega>\<^sub>2). 
        case \<lbrakk> op \<rbrakk>\<^sub>b line \<nu>\<^sub>1 \<nu>\<^sub>2 of
          Inl \<nu> \<Rightarrow> { (\<nu>, \<sigma>\<^sub>2, \<omega>\<^sub>1 \<oplus> \<omega>\<^sub>2) }
        | Inr \<epsilon> \<Rightarrow> { \<omega>\<^sub>1 \<Oplus> \<omega>\<^sub>2 \<Oplus> fail \<epsilon> }))"
| "\<lbrakk> FlowBinop line e\<^sub>1 op e\<^sub>2 \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma> = 
    Set.bind (\<lbrakk> e\<^sub>1 \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma>) (\<lambda>(\<nu>\<^sub>1, \<sigma>\<^sub>1, \<omega>\<^sub>1).
      Set.bind (\<lbrakk> e\<^sub>2 \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma>\<^sub>1) (\<lambda>(\<nu>\<^sub>2, \<sigma>\<^sub>2, \<omega>\<^sub>2).
        case \<lbrakk> op \<rbrakk>\<^sub>c \<nu>\<^sub>1 of
          Left \<Rightarrow> { (\<nu>\<^sub>1, \<sigma>\<^sub>1, \<omega>\<^sub>1) }
        | Right \<Rightarrow> { (\<nu>\<^sub>2, \<sigma>\<^sub>2, \<omega>\<^sub>2) }))"
| "\<lbrakk> Assign x e \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma> = 
    (case (\<gamma> ++ \<rho>) (id_name x) of
      Some \<alpha> \<Rightarrow> Set.bind (\<lbrakk> e \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma>) (\<lambda>(\<nu>, \<sigma>', \<omega>). 
        { (\<nu>, update \<sigma>' \<alpha> \<nu>, \<omega>) })
    | None \<Rightarrow> { fail (UndefinedVariable (id_name x), id_line x) })"
| "\<lbrakk> Call line e es \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma> = 
    Set.bind (\<lbrakk> e \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma>) (\<lambda>(\<nu>, \<sigma>\<^sub>1, \<omega>\<^sub>1).
      Set.bind (\<lbrakk> es \<rbrakk>\<^sub>e\<^sub>s \<rho> \<gamma> \<sigma>\<^sub>1) (\<lambda>(\<nu>s, \<sigma>\<^sub>2, \<omega>\<^sub>2). case \<nu> of
          VFunc f \<alpha> \<Rightarrow> 
            if arity f = length \<nu>s 
            then Set.bind (apply f (\<gamma>, \<sigma>\<^sub>2, \<nu>s)) (\<lambda>\<Sigma>. 
              { \<omega>\<^sub>1 \<Oplus> \<omega>\<^sub>2 \<Oplus> \<Sigma> })
            else { fail (ArityMismatch (arity f) (length \<nu>s), line) }
        | VClass c \<alpha> \<Rightarrow> 
            let f = as_function (lookup \<sigma>\<^sub>2 (the (methods c ''init'')))
            in let (\<alpha>', \<sigma>\<^sub>3) = alloc \<sigma>\<^sub>2 (VInstance c Map.empty (next_addr \<sigma>\<^sub>2))
            in if arity f = length \<nu>s 
               then Set.bind (apply f (\<gamma>(''this'' \<mapsto> \<alpha>'), \<sigma>\<^sub>3, \<nu>s)) (\<lambda>\<Sigma>. 
                  { \<omega>\<^sub>1 \<Oplus> \<omega>\<^sub>2 \<Oplus> \<Sigma> })
               else { fail (ArityMismatch (arity f) (length \<nu>s), line) }
        | _ \<Rightarrow> { fail (CallNotFun, line) }))"
| "\<lbrakk> Get e x \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma> = 
    Set.bind (\<lbrakk> e \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma>) (\<lambda>(\<nu>, \<sigma>\<^sub>1, \<omega>). case \<nu> of
      VInstance c f \<alpha> \<Rightarrow> (case f (id_name x) of
          Some \<alpha>' \<Rightarrow> { (\<nu>, \<sigma>\<^sub>1, \<omega>) | \<nu>. \<nu> \<sqsubseteq>\<^sub>\<nu> lookup \<sigma>\<^sub>1 \<alpha>' }
        | None \<Rightarrow> (case find_method (id_name x) c of 
            Some \<alpha>' \<Rightarrow> { (\<nu>, \<sigma>\<^sub>1, \<omega>) | \<nu>. \<nu> \<sqsubseteq>\<^sub>\<nu> lookup \<sigma>\<^sub>1 \<alpha>' }
          | None \<Rightarrow> { fail (UndefinedProp (id_name x), id_line x) }))
    | _ \<Rightarrow> { fail (PropNotInstance, id_line x) })"
| "\<lbrakk> Set e\<^sub>1 x e\<^sub>2 \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma> = 
    Set.bind (\<lbrakk> e\<^sub>1 \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma>) (\<lambda>(\<nu>\<^sub>1, \<sigma>\<^sub>1, \<omega>\<^sub>1). 
      Set.bind (\<lbrakk> e\<^sub>2 \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma>\<^sub>1) (\<lambda>(\<nu>\<^sub>2, \<sigma>\<^sub>2, \<omega>\<^sub>2). case \<nu>\<^sub>1 of
          VInstance c f \<alpha> \<Rightarrow> 
            let (f', \<sigma>\<^sub>3) = bind_args [x] [\<nu>\<^sub>2] f \<sigma>\<^sub>2
            in { (\<nu>\<^sub>2, update \<sigma>\<^sub>2 \<alpha> (VInstance c (f') \<alpha>), \<omega>\<^sub>1 \<oplus> \<omega>\<^sub>2) }
        | _ \<Rightarrow> { fail (FieldNotInstance, id_line x) }))"
| "\<lbrakk> This line \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma> = lookup_var (Name ''this'' line) (\<gamma> ++ \<rho>) \<sigma>"
| "\<lbrakk> Super x \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma> = 
    Set.bind (lookup_var (Name ''super'' (id_line x)) (\<gamma> ++ \<rho>) \<sigma>) (\<lambda>(c, \<sigma>', \<omega>).
      { (lookup \<sigma>' (the (methods (as_class c) (id_name x))), \<sigma>', \<omega>) })"

| "\<lbrakk> [] \<rbrakk>\<^sub>e\<^sub>s \<rho> \<gamma> \<sigma> = 
    { ([], \<sigma>, empty_output) }"
| "\<lbrakk> e # es \<rbrakk>\<^sub>e\<^sub>s \<rho> \<gamma> \<sigma> = 
    Set.bind (\<lbrakk> e \<rbrakk>\<^sub>e \<rho> \<gamma> \<sigma>) (\<lambda>(\<nu>, \<sigma>\<^sub>1, \<omega>\<^sub>1).
      Set.bind (\<lbrakk> es \<rbrakk>\<^sub>e\<^sub>s \<rho> \<gamma> \<sigma>\<^sub>1) (\<lambda>(\<nu>s, \<sigma>\<^sub>2, \<omega>\<^sub>2).
        { (\<nu> # \<nu>s, \<sigma>\<^sub>2, \<omega>\<^sub>1 \<oplus> \<omega>\<^sub>2) }))"

text \<open>The denotation of statements is also fairly simple, with the notable exception of \<open>while\<close>.




TODO As
usual in imperative denotational semantics, this is where much of the interest lies. Complicating 
matters for us specifically is that our statement denotations aren't simply \<open>state \<Rightarrow> state\<close> 
functions, so naively applying the standard denotational fixpoint construction doesn't work. 
Instead, we have an \<open>env \<Rightarrow> env \<Rightarrow> value memory \<Rightarrow> value option state set\<close>, like with expressions
(except that the value returned is optional, since statements don't usually evaluate to values but 
can early \<open>return\<close> one). Making a fixpoint out of this isn't impossible, but does require a helper 
method, \<open>iterate_statement\<close>, to handle shuffling the components of the state around.\<close>

primrec iterate_statement :: "(value memory \<Rightarrow> value option state set) \<Rightarrow> value memory \<Rightarrow> nat \<Rightarrow> 
    value option state set" where
  "iterate_statement f \<sigma> 0 = { (None, \<sigma>, empty_output) }"
| "iterate_statement f \<sigma> (Suc n) = 
    Set.bind (iterate_statement f \<sigma> n) (\<lambda>(\<nu>, \<sigma>', \<omega>). case \<nu> of
      Some \<nu> \<Rightarrow> { (Some \<nu>, \<sigma>', \<omega>) }
    | None \<Rightarrow> f \<sigma>')"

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

primrec denote\<^sub>s :: "stmt \<Rightarrow> env \<Rightarrow> env \<Rightarrow> value memory \<Rightarrow> value option state set" ("\<lbrakk> _ \<rbrakk>\<^sub>s")
and denote\<^sub>d :: "decl \<Rightarrow> bool \<Rightarrow> env \<Rightarrow> env \<Rightarrow> value memory \<Rightarrow> (value option \<times> env) state set" 
  ("\<lbrakk> _ \<rbrakk>\<^sub>d")
and denote\<^sub>d\<^sub>s :: "decl list \<Rightarrow> bool \<Rightarrow> env \<Rightarrow> env \<Rightarrow> value memory \<Rightarrow> value option state set"  
  ("\<lbrakk> _ \<rbrakk>\<^sub>d\<^sub>s")
and denote\<^sub>m :: "identifier \<times> func \<Rightarrow> env \<Rightarrow> identifier \<times> (addr \<Rightarrow> value set)" ("\<lbrakk> _ \<rbrakk>\<^sub>m")
and denote\<^sub>m\<^sub>s :: "(identifier \<times> func) list \<Rightarrow> env \<Rightarrow> value memory \<Rightarrow> (env \<times> value memory) set" 
  ("\<lbrakk> _ \<rbrakk>\<^sub>m\<^sub>s")
and denote\<^sub>f :: "func \<Rightarrow> string \<Rightarrow> env \<Rightarrow> addr \<Rightarrow> value set" ("\<lbrakk> _ \<rbrakk>\<^sub>f") where
  "\<lbrakk> Expression e \<rbrakk>\<^sub>s \<gamma> \<rho> \<sigma> = 
    Set.bind (\<lbrakk> e \<rbrakk>\<^sub>e \<gamma> \<rho> \<sigma>) (\<lambda>(\<nu>, \<sigma>', \<omega>). 
      { (None, \<sigma>', \<omega>) })"
| "\<lbrakk> Print e \<rbrakk>\<^sub>s \<gamma> \<rho> \<sigma> = 
    Set.bind (\<lbrakk> e \<rbrakk>\<^sub>e \<gamma> \<rho> \<sigma>) (\<lambda>(\<nu>, \<sigma>', \<omega>). 
      { (None, \<sigma>', SuccessOut (value_to_string \<nu> @ ''\<newline>'') \<oplus> \<omega>) })"
| "\<lbrakk> Return line b e \<rbrakk>\<^sub>s \<gamma> \<rho> \<sigma> = 
    Set.bind (\<lbrakk> e \<rbrakk>\<^sub>e \<gamma> \<rho> \<sigma>) (\<lambda>(\<nu>, \<sigma>', \<omega>). 
      { (Some \<nu>, \<sigma>', \<omega>) })"
| "\<lbrakk> If e s\<^sub>1 s\<^sub>2 \<rbrakk>\<^sub>s \<gamma> \<rho> \<sigma> = 
    Set.bind (\<lbrakk> e \<rbrakk>\<^sub>e \<gamma> \<rho> \<sigma>) (\<lambda>(\<nu>, \<sigma>\<^sub>2, \<omega>). 
      if value_to_bool \<nu>
      then Set.bind (\<lbrakk> s\<^sub>1 \<rbrakk>\<^sub>s \<gamma> \<rho> \<sigma>\<^sub>2) (\<lambda>(\<nu>', \<sigma>\<^sub>3, \<omega>'). 
        { (\<nu>', \<sigma>\<^sub>3, \<omega> \<oplus> \<omega>) })
      else Set.bind (\<lbrakk> s\<^sub>2 \<rbrakk>\<^sub>s \<gamma> \<rho> \<sigma>\<^sub>2) (\<lambda>(\<nu>', \<sigma>\<^sub>3, \<omega>'). 
        { (\<nu>', \<sigma>\<^sub>3, \<omega> \<oplus> \<omega>') }))"
| "\<lbrakk> While e s \<rbrakk>\<^sub>s \<gamma> \<rho> \<sigma> = (
    let f = \<lambda>\<gamma> \<rho> \<sigma>.
      Set.bind (\<lbrakk> e \<rbrakk>\<^sub>e \<gamma> \<rho> \<sigma>) (\<lambda>(\<nu>, \<sigma>\<^sub>2, \<omega>). 
        if value_to_bool \<nu>
        then Set.bind (\<lbrakk> s \<rbrakk>\<^sub>s \<gamma> \<rho> \<sigma>\<^sub>2) (\<lambda>(\<nu>', \<sigma>\<^sub>3, \<omega>'). { (\<nu>', \<sigma>\<^sub>3, \<omega> \<oplus> \<omega>) })
        else { (None, \<sigma>\<^sub>2, \<omega>) })
    in \<Union> (range (iterate_statement (f \<gamma> \<rho>) \<sigma>)))"
| "\<lbrakk> Block ds \<rbrakk>\<^sub>s \<gamma> \<rho> \<sigma> = \<lbrakk> ds \<rbrakk>\<^sub>d\<^sub>s False \<gamma> \<rho> \<sigma>"

| "\<lbrakk> Statement s \<rbrakk>\<^sub>d isG \<gamma> \<rho> \<sigma> = 
    Set.bind (\<lbrakk> s \<rbrakk>\<^sub>s \<gamma> \<rho> \<sigma>) (\<lambda>(\<nu>, \<sigma>', \<omega>). 
      { ((\<nu>, \<rho>), \<sigma>', \<omega>) })"
| "\<lbrakk> VarDecl x e \<rbrakk>\<^sub>d isG \<gamma> \<rho> \<sigma> = 
    Set.bind (\<lbrakk> e \<rbrakk>\<^sub>e \<gamma> \<rho> \<sigma>) (\<lambda>(\<nu>, \<sigma>\<^sub>2, \<omega>). 
      let (\<alpha>, \<sigma>\<^sub>3) = case value_cc \<nu> of
          ByValue \<Rightarrow> alloc \<sigma>\<^sub>2 \<nu>
        | ByReference \<alpha>' \<Rightarrow> alloc_ptr \<sigma>\<^sub>2 \<alpha>'
      in { ((None, (if isG then \<gamma> else \<rho>)(id_name x \<mapsto> \<alpha>)), \<sigma>\<^sub>3, \<omega>) })"
| "\<lbrakk> FunDecl x f \<rbrakk>\<^sub>d isG \<gamma> \<rho> \<sigma> = 
    Set.bind (\<lbrakk> f \<rbrakk>\<^sub>f (id_name x) \<rho> (next_addr \<sigma>)) (\<lambda>f. 
      let (\<alpha>, \<sigma>') = alloc \<sigma> f
      in { ((None, (if isG then \<gamma> else \<rho>)(id_name x \<mapsto> \<alpha>)), \<sigma>', empty_output ) })"
| "\<lbrakk> ClassDecl x sc ms \<rbrakk>\<^sub>d isG \<gamma> \<rho> \<sigma> = (case sc of
    Some sc \<Rightarrow> (case (\<rho> ++ \<gamma>) (id_name sc) of
      Some \<alpha>\<^sub>s \<Rightarrow> (case lookup \<sigma> \<alpha>\<^sub>s of
        VClass sk _ \<Rightarrow> 
          Set.bind (\<lbrakk> ms \<rbrakk>\<^sub>m\<^sub>s (\<rho>(''super'' \<mapsto> \<alpha>\<^sub>s)) \<sigma>) (\<lambda>(\<rho>\<^sub>m, \<sigma>1).
            let k = VClass (VCClass (id_name x) (id_line x) (Some sk) \<rho>\<^sub>m) (next_addr \<sigma>1)
            in let (\<alpha>, \<sigma>2) = alloc \<sigma>1 k
            in { ((None, (if isG then \<gamma> else \<rho>)(id_name x \<mapsto> \<alpha>)), \<sigma>2, empty_output) })
      | _ \<Rightarrow> { fail (SuperclassNotClass, id_line sc) } )
    | None \<Rightarrow> { fail (UndefinedVariable (id_name sc), id_line sc) })
  | None \<Rightarrow> 
      Set.bind (\<lbrakk> ms \<rbrakk>\<^sub>m\<^sub>s \<rho> \<sigma>) (\<lambda>(\<rho>\<^sub>m, \<sigma>1).
        let (\<alpha>, \<sigma>2) = alloc \<sigma>1 (VClass (VCClass (id_name x) (id_line x) None \<rho>\<^sub>m) (next_addr \<sigma>1))
        in { ((None, (if isG then \<gamma> else \<rho>)(id_name x \<mapsto> \<alpha>)), \<sigma>2, empty_output) }))"

| "\<lbrakk> [] \<rbrakk>\<^sub>d\<^sub>s isG \<gamma> \<rho> \<sigma> = 
    { (None, \<sigma>, empty_output) }"
| "\<lbrakk> d # ds \<rbrakk>\<^sub>d\<^sub>s isG \<gamma> \<rho> \<sigma> = 
    Set.bind (\<lbrakk> d \<rbrakk>\<^sub>d isG \<gamma> \<rho> \<sigma>) (\<lambda>((\<nu>, \<rho>'), \<sigma>\<^sub>1, \<omega>\<^sub>1). case \<nu> of
        Some \<nu>' \<Rightarrow> { (Some \<nu>', \<sigma>\<^sub>1, \<omega>\<^sub>1) }
      | None \<Rightarrow> Set.bind (\<lbrakk> ds \<rbrakk>\<^sub>d\<^sub>s isG (if isG then \<rho>' else \<gamma>) (if isG then \<rho> else \<rho>') \<sigma>\<^sub>1) 
          (\<lambda>(\<nu>, \<sigma>\<^sub>2, \<omega>\<^sub>2).
            { (\<nu>, \<sigma>\<^sub>2, \<omega>\<^sub>1 \<oplus> \<omega>\<^sub>2) }))"

| "\<lbrakk> (x, f) \<rbrakk>\<^sub>m \<rho> = (x, \<lbrakk> f \<rbrakk>\<^sub>f (id_name x) \<rho>)"

| "\<lbrakk> [] \<rbrakk>\<^sub>m\<^sub>s \<rho> \<sigma> = { (Map.empty, \<sigma>) }"
| "\<lbrakk> m # ms \<rbrakk>\<^sub>m\<^sub>s \<rho> \<sigma> = (
    let (x, \<nu>s) = \<lbrakk> m \<rbrakk>\<^sub>m \<rho>
    in Set.bind (\<nu>s (next_addr \<sigma>)) (\<lambda>\<nu>.
      let (\<alpha>, \<sigma>') = alloc \<sigma> \<nu>
      in Set.bind (\<lbrakk> ms \<rbrakk>\<^sub>m\<^sub>s \<rho> \<sigma>') (\<lambda>(\<rho>\<^sub>m, \<sigma>'').
        { (\<rho>\<^sub>m(id_name x \<mapsto> \<alpha>), \<sigma>'') })))"

| "\<lbrakk> Function args ds \<rbrakk>\<^sub>f x \<rho> \<alpha> = 
    { VFunc (VFFunc x (length args) f) \<alpha> | f. 
      \<forall>((\<gamma>, \<sigma>, \<nu>s), (\<nu>, \<sigma>', \<omega>)) \<in> fset f. 
        let (\<rho>', \<sigma>\<^sub>1) = bind_args args \<nu>s \<rho> \<sigma>
        in (Some \<nu>, \<sigma>', \<omega>) \<in> \<lbrakk> ds \<rbrakk>\<^sub>d\<^sub>s False \<gamma> \<rho>' \<sigma>\<^sub>1 }"

text \<open>Now, we can define the denotation of an entire program. We can't quite just extract the 
definition list from a \<open>Program\<close> constructor and call \<open>denote\<^sub>d\<^sub>s\<close> in an empty initial state, though:
Lox has one built-in function, a clock. Rather than try to denote actual behaviour of the clock 
function, we underspecify it: it returns _some_ double representing the current time. (We cannot 
have it return the set of all possible \<open>VNum\<close>s, because it would break some of our properties below: 
the denotation sets represent definedness approximations, not nondeterminism.)\<close>

consts get_time :: "unit \<Rightarrow> double"

definition clock_fun :: 
    "((env \<times> value memory \<times> value list) \<times> (value \<times> value memory \<times> output)) fset set" where
  "clock_fun \<equiv> 
    { fs. \<forall>((\<rho>, \<sigma>, \<nu>s), (\<nu>, \<sigma>', \<omega>)) \<in> fset fs. 
      \<sigma>' = \<sigma> \<and> \<omega> = empty_output \<and> \<nu> = VNum (get_time ()) }"

primrec denote\<^sub>p :: "prog \<Rightarrow> output set" ("\<lbrakk> _ \<rbrakk>\<^sub>p") where
  "\<lbrakk> Program ds \<rbrakk>\<^sub>p = 
    Set.bind clock_fun (\<lambda>\<nu>\<^sub>c.
      let \<sigma>\<^sub>0 = empty_mem
      in let (\<alpha>, \<sigma>) = alloc \<sigma>\<^sub>0 (VFunc (VFFunc ''<native fn>'' 0 \<nu>\<^sub>c) (next_addr \<sigma>\<^sub>0))
      in Set.bind (\<lbrakk> ds \<rbrakk>\<^sub>d\<^sub>s True [''clock'' \<mapsto> \<alpha>] Map.empty \<sigma>) (\<lambda>(\<sigma>, \<nu>, \<omega>). { \<omega> }))"

subsection \<open>Properties\<close>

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

text \<open>To state it properly, we have to extend our definedness ordering one more time, to cover 
program states. As with memories, we define a generic ordering first and instantiate it on the cases 
we need.\<close>

fun lift_rel_state :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a state \<Rightarrow> 'a state \<Rightarrow> bool" where
  "lift_rel_state ord (\<nu>, \<sigma>, \<omega>) (\<nu>', \<sigma>', \<omega>') = (ord \<nu> \<nu>' \<and> \<sigma> \<sqsubseteq>\<^sub>\<sigma> \<sigma>' \<and> \<omega> = \<omega>')"

lemma lift_rel_state_refl [simp]: "(\<And>x. R x x) \<Longrightarrow> lift_rel_state R \<Sigma> \<Sigma>"
  by (induction \<Sigma>) simp_all

lemma lift_rel_state_antisym [dest, consumes 2]: "lift_rel_state R \<Sigma>\<^sub>1 \<Sigma>\<^sub>2 \<Longrightarrow> 
    lift_rel_state R \<Sigma>\<^sub>2 \<Sigma>\<^sub>1 \<Longrightarrow> (\<And>x y. R x y \<Longrightarrow> R y x \<Longrightarrow> x = y) \<Longrightarrow> \<Sigma>\<^sub>1 = \<Sigma>\<^sub>2"
  by (induction R \<Sigma>\<^sub>1 \<Sigma>\<^sub>2 rule: lift_rel_state.induct) auto

lemma lift_re_memory_trans [elim]: "lift_rel_state R \<Sigma>\<^sub>1 \<Sigma>\<^sub>2 \<Longrightarrow> lift_rel_state R \<Sigma>\<^sub>2 \<Sigma>\<^sub>3 \<Longrightarrow> 
    (\<And>x y z. R x y \<Longrightarrow> R y z \<Longrightarrow> R x z) \<Longrightarrow>  lift_rel_state R \<Sigma>\<^sub>1 \<Sigma>\<^sub>3"
  by (induction R \<Sigma>\<^sub>1 \<Sigma>\<^sub>2 rule: lift_rel_state.induct, induction \<Sigma>\<^sub>3) auto

abbreviation lte_value_state :: "value state \<Rightarrow> value state \<Rightarrow> bool" (infix "\<sqsubseteq>\<^sub>\<Sigma>" 50) where
  "\<Sigma> \<sqsubseteq>\<^sub>\<Sigma> \<Sigma>' \<equiv> lift_rel_state (\<sqsubseteq>\<^sub>\<nu>) \<Sigma> \<Sigma>'"

lemma lte_value_state_refl [simp]: "\<Sigma> \<sqsubseteq>\<^sub>\<Sigma> \<Sigma>"
  by simp

lemma lte_value_state_antisym [dest, consumes 2]: "\<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma>\<^sub>2 \<Longrightarrow> \<Sigma>\<^sub>2 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma>\<^sub>1 \<Longrightarrow> \<Sigma>\<^sub>1 = \<Sigma>\<^sub>2"
  by auto

lemma lte_value_state_trans [elim]: "\<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma>\<^sub>2 \<Longrightarrow> \<Sigma>\<^sub>2 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma>\<^sub>3 \<Longrightarrow> \<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma>\<^sub>3"
  by auto

abbreviation lte_values_state :: "value list state \<Rightarrow> value list state \<Rightarrow> bool" (infix "\<sqsubseteq>\<^sub>\<Sigma>\<^sub>s" 50) 
    where
  "\<Sigma> \<sqsubseteq>\<^sub>\<Sigma>\<^sub>s \<Sigma>' \<equiv> lift_rel_state (list_all2 (\<sqsubseteq>\<^sub>\<nu>)) \<Sigma> \<Sigma>'"

lemma lte_values_state_refl [simp]: "\<Sigma> \<sqsubseteq>\<^sub>\<Sigma>\<^sub>s \<Sigma>"
  by simp

lemma lte_values_state_antisym [dest, consumes 2]: "\<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma>\<^sub>s \<Sigma>\<^sub>2 \<Longrightarrow> \<Sigma>\<^sub>2 \<sqsubseteq>\<^sub>\<Sigma>\<^sub>s \<Sigma>\<^sub>1 \<Longrightarrow> \<Sigma>\<^sub>1 = \<Sigma>\<^sub>2"
  by auto

lemma lte_values_state_trans [elim]: "\<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma>\<^sub>s \<Sigma>\<^sub>2 \<Longrightarrow> \<Sigma>\<^sub>2 \<sqsubseteq>\<^sub>\<Sigma>\<^sub>s \<Sigma>\<^sub>3 \<Longrightarrow> \<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma>\<^sub>s \<Sigma>\<^sub>3"
  by auto

(* TODO downward closure *)

lemma lookup_var_closed_under_joins [simp]: "\<Sigma>\<^sub>1 \<in> lookup_var x \<rho> \<sigma> \<Longrightarrow> \<Sigma>\<^sub>2 \<in> lookup_var x \<rho> \<sigma> \<Longrightarrow> 
    \<exists>\<Sigma>\<in>lookup_var x \<rho> \<sigma>. \<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma> \<and> \<Sigma>\<^sub>2 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma>"
  by simp

lemma denote\<^sub>e_closed_under_joins [simp]: "\<Sigma>\<^sub>1 \<in> \<lbrakk> e \<rbrakk>\<^sub>e \<gamma> \<rho> \<sigma> \<Longrightarrow> \<Sigma>\<^sub>2 \<in> \<lbrakk> e \<rbrakk>\<^sub>e \<gamma> \<rho> \<sigma> \<Longrightarrow> 
  \<exists>\<Sigma> \<in> \<lbrakk> e \<rbrakk>\<^sub>e \<gamma> \<rho> \<sigma>. \<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma> \<and> \<Sigma>\<^sub>2 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma>"
and denote\<^sub>e\<^sub>s_closed_under_joins [simp]: "\<Sigma>\<^sub>1\<^sub>s \<in> \<lbrakk> es \<rbrakk>\<^sub>e\<^sub>s \<gamma> \<rho> \<sigma> \<Longrightarrow> \<Sigma>\<^sub>2\<^sub>s \<in> \<lbrakk> es \<rbrakk>\<^sub>e\<^sub>s \<gamma> \<rho> \<sigma> \<Longrightarrow> 
  \<exists>\<Sigma> \<in> \<lbrakk> es \<rbrakk>\<^sub>e\<^sub>s \<gamma> \<rho> \<sigma>. \<Sigma>\<^sub>1\<^sub>s \<sqsubseteq>\<^sub>\<Sigma>\<^sub>s \<Sigma> \<and> \<Sigma>\<^sub>1\<^sub>s \<sqsubseteq>\<^sub>\<Sigma>\<^sub>s \<Sigma>"
proof (induction e and es rule: denote\<^sub>e.induct denote\<^sub>e\<^sub>s.induct)
  case (Unop x1 x2 x3)
  then show ?case by simp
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
case (Super x)
  then show ?case by simp
next
  case (Cons_expr x1 x2)
  then show ?case by simp
qed simp_all

lemma denote\<^sub>s_closed_under_joins [simp]: "\<Sigma>\<^sub>1 \<in> \<lbrakk> s \<rbrakk>\<^sub>s \<gamma> \<rho> \<sigma> \<Longrightarrow> \<Sigma>\<^sub>2 \<in> \<lbrakk> s \<rbrakk>\<^sub>s \<gamma> \<rho> \<sigma> \<Longrightarrow> 
  \<exists>\<Sigma> \<in> \<lbrakk> s \<rbrakk>\<^sub>s \<gamma> \<rho> \<sigma>. \<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma> \<and> \<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma>"
and denote\<^sub>d_closed_under_joins [simp]: "\<Sigma>\<^sub>1 \<in> \<lbrakk> d \<rbrakk>\<^sub>d \<gamma> \<rho> \<sigma> \<Longrightarrow> \<Sigma>\<^sub>2 \<in> \<lbrakk> d \<rbrakk>\<^sub>d \<gamma> \<rho> \<sigma> \<Longrightarrow> 
  \<exists>\<Sigma> \<in> \<lbrakk> d \<rbrakk>\<^sub>d \<gamma> \<rho> \<sigma>. \<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma> \<and> \<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma>"
and denote\<^sub>d\<^sub>s_closed_under_joins [simp]: "\<Sigma>\<^sub>1 \<in> \<lbrakk> ds \<rbrakk>\<^sub>d\<^sub>s \<gamma> \<rho> \<sigma> \<Longrightarrow> \<Sigma>\<^sub>2 \<in> \<lbrakk> ds \<rbrakk>\<^sub>d\<^sub>s \<gamma> \<rho> \<sigma> \<Longrightarrow> 
  \<exists>\<Sigma> \<in> \<lbrakk> ds \<rbrakk>\<^sub>d\<^sub>s \<gamma> \<rho> \<sigma>. \<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma> \<and> \<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma>"
and denote\<^sub>m_closed_under_joins [simp]: "\<Sigma>\<^sub>1 \<in> \<lbrakk> m \<rbrakk>\<^sub>m \<gamma> \<rho> \<sigma> \<Longrightarrow> \<Sigma>\<^sub>2 \<in> \<lbrakk> m \<rbrakk>\<^sub>m \<gamma> \<rho> \<sigma> \<Longrightarrow> 
  \<exists>\<Sigma> \<in> \<lbrakk> m \<rbrakk>\<^sub>m \<gamma> \<rho> \<sigma>. \<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma> \<and> \<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma>"
and denote\<^sub>m\<^sub>s_closed_under_joins [simp]: "\<Sigma>\<^sub>1 \<in> \<lbrakk> ms \<rbrakk>\<^sub>m\<^sub>s \<gamma> \<rho> \<sigma> \<Longrightarrow> \<Sigma>\<^sub>2 \<in> \<lbrakk> ms \<rbrakk>\<^sub>m\<^sub>s \<gamma> \<rho> \<sigma> \<Longrightarrow> 
  \<exists>\<Sigma> \<in> \<lbrakk> ms \<rbrakk>\<^sub>m\<^sub>s \<gamma> \<rho> \<sigma>. \<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma> \<and> \<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma>"

theorem denote\<^sub>p_single_value [simp]: "\<lbrakk> Program ds \<rbrakk>\<^sub>p = {} \<or> \<lbrakk> Program ds \<rbrakk>\<^sub>p = {\<omega>}"
  by simp

end