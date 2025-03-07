theory Semantics
  imports Values
begin

section \<open>Semantics\<close>

text \<open>And now, finally, the meaning of a Lox program. (It is not greatly important, but cute, that 
by using \<open>primrec\<close> everywhere in our denotational definition, Isabelle's termination checker will 
ensure our definition is compositional for us.)\<close>

text \<open>The meaning of a literal is just the obvious associated value.\<close>

primrec denote\<^sub>l :: "literal \<Rightarrow> value" where
  "denote\<^sub>l NIL = VNil"
| "denote\<^sub>l (BOOLEAN b) = VBool b"
| "denote\<^sub>l (NUMBER d) = VNum d"
| "denote\<^sub>l (STRING d) = VStr d"

text \<open>The meaning of a unary operation is just the operation applied to a value, or an error if the 
value is the wrong sort.\<close>

primrec denote\<^sub>u :: "unary_op \<Rightarrow> nat \<Rightarrow> value \<Rightarrow> value + runtime_error \<times> nat" where
  "denote\<^sub>u NEG line v = (case v of
      VNum n \<Rightarrow> Inl (VNum (0\<^sub>d -\<^sub>d n))
    | _ \<Rightarrow> Inr (BadNumberArg, line))"
| "denote\<^sub>u NOT line v = Inl (VBool (\<not> value_to_bool v))"

text \<open>The meaning of a binary operation is longer, with many more cases, but is nearly as 
straightforward. We just must remember to define + for both numbers and strings.\<close>

primrec denote\<^sub>b :: "binop \<Rightarrow> nat \<Rightarrow> value \<Rightarrow> value \<Rightarrow> value + runtime_error \<times> nat" where
  "denote\<^sub>b Plus line l r = (case l of
      VNum n \<Rightarrow> (case l of
        VNum m \<Rightarrow> Inl (VNum (n +\<^sub>d m))
      | _ \<Rightarrow> Inr (BadAddArgs, line))
    | VStr s \<Rightarrow> (case l of
        VStr t \<Rightarrow> Inl (VStr (s @ t))
      | _ \<Rightarrow> Inr (BadAddArgs, line))
    | _ \<Rightarrow> Inr (BadAddArgs, line))"
| "denote\<^sub>b Minus line l r = (case l of
      VNum n \<Rightarrow> (case l of
        VNum m \<Rightarrow> Inl (VNum (n -\<^sub>d m))
      | _ \<Rightarrow> Inr (BadNumberArgs, line))
    | _ \<Rightarrow> Inr (BadNumberArgs, line))"
| "denote\<^sub>b Times line l r = (case l of
      VNum n \<Rightarrow> (case l of
        VNum m \<Rightarrow> Inl (VNum (n *\<^sub>d m))
      | _ \<Rightarrow> Inr (BadNumberArgs, line))
    | _ \<Rightarrow> Inr (BadNumberArgs, line))"
| "denote\<^sub>b Div line l r = (case l of
      VNum n \<Rightarrow> (case l of
        VNum m \<Rightarrow> Inl (VNum (n div\<^sub>d m))
      | _ \<Rightarrow> Inr (BadNumberArgs, line))
    | _ \<Rightarrow> Inr (BadNumberArgs, line))"
| "denote\<^sub>b GT line l r = (case l of
      VNum n \<Rightarrow> (case l of
        VNum m \<Rightarrow> Inl (VBool (n >\<^sub>d m))
      | _ \<Rightarrow> Inr (BadNumberArgs, line))
    | _ \<Rightarrow> Inr (BadNumberArgs, line))"
| "denote\<^sub>b GTE line l r = (case l of
      VNum n \<Rightarrow> (case l of
        VNum m \<Rightarrow> Inl (VBool (n >\<^sub>d m \<or> n = m))
      | _ \<Rightarrow> Inr (BadNumberArgs, line))
    | _ \<Rightarrow> Inr (BadNumberArgs, line))"
| "denote\<^sub>b LT line l r = (case l of
      VNum n \<Rightarrow> (case l of
        VNum m \<Rightarrow> Inl (VBool (m >\<^sub>d n))
      | _ \<Rightarrow> Inr (BadNumberArgs, line))
    | _ \<Rightarrow> Inr (BadNumberArgs, line))"
| "denote\<^sub>b LTE line l r = (case l of
      VNum n \<Rightarrow> (case l of
        VNum m \<Rightarrow> Inl (VBool (m >\<^sub>d n \<or> n = m))
      | _ \<Rightarrow> Inr (BadNumberArgs, line))
    | _ \<Rightarrow> Inr (BadNumberArgs, line))"
| "denote\<^sub>b EQ line l r = Inl (VBool (l =\<^sub>v r))"
| "denote\<^sub>b NEQ line l r = Inl (VBool (\<not>(l =\<^sub>v r)))"

text \<open>The two control flow operators be expected to be more complex, but in fact are the simplest 
yet: we just return a flag indicating whether the left or the right argument should be returned. We 
take advantage of the mathematical nature of our denotation here: jlox or clox, implemented by 
"updating the world in place", must be careful not to evaluate the right side unless necessary for 
fear of triggering unnecessary observable effects. We can immediately evaluate both arguments and 
then throw away the right's side effects if so indicated.\<close>

datatype side = Left | Right

primrec denote\<^sub>c :: "flow_binop \<Rightarrow> value \<Rightarrow> side" where
  "denote\<^sub>c And l = (if value_to_bool l then Right else Left)"
| "denote\<^sub>c Or l = (if value_to_bool l then Left else Right)"

text \<open>Expressions are where the complexity of our semantics suddenly jumps. Because expressions 
include function calls, which can cause arbitrary memory effects, output, and even nontermination, 
we now need to move to the full state domain. The meaning of an expression, in some environment and 
with a memory state, is a tuple: the value the expression evaluates to, an updated memory, and an 
output (possibly empty, possibly failed) showing any output that occurred during the evaluation of 
the expression. Well, actually, it's a _set_ of tuples - our Elementary Denotational Semantics 
approach makes the value domain _expressible_, but at the cost of returning a set whose members 
represent possible outcomes of greater or lesser definedness. Strings and outputs are completely 
flat domains, though, so eventually the program will have a denotation that is either empty 
(nonterminating) or a singleton (_the_ single possible result). So it's not a worry in practice.\<close>

text \<open>We use the output as a proxy for success or failure of the expression (and later, statement, 
declaration, or program) as a whole; since, ultimately, the state and values are discarded and the 
overall meaning of a program is just its output, we can allow the other parts of the dynamic state 
to become anything after the first error, so long as we ignore all further output. In particular, 
and similar to how we evaluated both halves of the short circuit operator before sometimes 
discarding one, we can "continue" evaluating the program, with the output unchanged. This justifies 
our use of the much simpler \<open>value \<times> value memory \<times> output\<close> rather than, say 
\<open>value \<times> value memory \<times> string + output\<close> (more accurate to what is "really" happening in a real 
implementation, but much more tedious to work with in Isabelle). The left-to-right aborting combine 
operation on states implements this behaviour.\<close>

definition combine_state :: "output \<Rightarrow> 'v \<times> 'v memory \<times> output \<Rightarrow> 'v \<times> 'v memory \<times> output" 
    (infixr "\<Oplus>" 65) where
  "\<omega> \<Oplus> \<Sigma> \<equiv> (case \<Sigma> of (\<nu>, \<sigma>, \<omega>') \<Rightarrow> (\<nu>, \<sigma>, \<omega> \<oplus> \<omega>'))"

text \<open>We also make a generic failed state. Since, as noted, the other parts of a failed state cannot 
further affect the output, there is no need to give them meaningful values.\<close>

definition fail :: "runtime_error \<times> nat \<Rightarrow> 'v \<times> 'v memory \<times> output" where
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

text \<open>From here, the exact meaning of an expression is complicated but reads mostly as one would 
expect it to. The fact that we're drawing members from a set rather than simply using a 
subexpression is a bit notationally awkward, but not unmanageably so. We make heavy use of \<open>Set.bind\<close> 
to keep our code flowing - using set-builders explicitly quickly becomes unreadable. When the 
denotation looks up variables, it then takes the set of all values no more defined than the one it 
has. We evaluate operator arguments and then apply them, always making sure to thread the state from 
one subexpression to the next and to combine the outputs afterwards (except in the case of the 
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

primrec denote\<^sub>e :: "expr \<Rightarrow> env \<Rightarrow> env \<Rightarrow> value memory \<Rightarrow> (value \<times> value memory \<times> output) set" 
and denote\<^sub>e\<^sub>s :: "expr list \<Rightarrow> env \<Rightarrow> env \<Rightarrow> value memory \<Rightarrow> 
    (value list \<times> value memory \<times> output) set" where
  "denote\<^sub>e (Literal l) \<rho> \<gamma> \<sigma> = 
    { (denote\<^sub>l l, \<sigma>, empty_output) }"
| "denote\<^sub>e (Variable x) \<rho> \<gamma> \<sigma> = 
    (case (\<gamma> ++ \<rho>) (id_name x) of
      Some \<alpha> \<Rightarrow> { (\<nu>, \<sigma>, empty_output) | \<nu>. \<nu> \<sqsubseteq>\<^sub>v lookup \<sigma> \<alpha> }
    | None \<Rightarrow> { fail (UndefinedVariable (id_name x), id_line x) })"
| "denote\<^sub>e (Unop line op e) \<rho> \<gamma> \<sigma> = 
    Set.bind (denote\<^sub>e e \<rho> \<gamma> \<sigma>) (\<lambda>(\<nu>, \<sigma>', \<omega>). 
        case denote\<^sub>u op line \<nu> of
        Inl \<nu>' \<Rightarrow> { (\<nu>', \<sigma>', \<omega>) }
      | Inr \<epsilon> \<Rightarrow> { \<omega> \<Oplus> fail \<epsilon> })"
| "denote\<^sub>e (Binop line e\<^sub>1 op e\<^sub>2) \<rho> \<gamma> \<sigma> = 
    Set.bind (denote\<^sub>e e\<^sub>1 \<rho> \<gamma> \<sigma>) (\<lambda>(\<nu>\<^sub>1, \<sigma>\<^sub>1, \<omega>\<^sub>1). 
      Set.bind (denote\<^sub>e e\<^sub>2 \<rho> \<gamma> \<sigma>\<^sub>1) (\<lambda>(\<nu>\<^sub>2, \<sigma>\<^sub>2, \<omega>\<^sub>2). 
        case denote\<^sub>b op line \<nu>\<^sub>1 \<nu>\<^sub>2 of
          Inl \<nu> \<Rightarrow> { (\<nu>, \<sigma>\<^sub>2, \<omega>\<^sub>1 \<oplus> \<omega>\<^sub>2) }
        | Inr \<epsilon> \<Rightarrow> { \<omega>\<^sub>1 \<Oplus> \<omega>\<^sub>2 \<Oplus> fail \<epsilon> }))"
| "denote\<^sub>e (FlowBinop line e\<^sub>1 op e\<^sub>2) \<rho> \<gamma> \<sigma> = 
    Set.bind (denote\<^sub>e e\<^sub>1 \<rho> \<gamma> \<sigma>) (\<lambda>(\<nu>\<^sub>1, \<sigma>\<^sub>1, \<omega>\<^sub>1).
      Set.bind (denote\<^sub>e e\<^sub>2 \<rho> \<gamma> \<sigma>\<^sub>1) (\<lambda>(\<nu>\<^sub>2, \<sigma>\<^sub>2, \<omega>\<^sub>2).
        case denote\<^sub>c op \<nu>\<^sub>1 of
          Left \<Rightarrow> { (\<nu>\<^sub>1, \<sigma>\<^sub>1, \<omega>\<^sub>1) }
        | Right \<Rightarrow> { (\<nu>\<^sub>2, \<sigma>\<^sub>2, \<omega>\<^sub>2) }))"
| "denote\<^sub>e (Assign x e) \<rho> \<gamma> \<sigma> = 
    (case (\<gamma> ++ \<rho>) (id_name x) of
      Some \<alpha> \<Rightarrow> Set.bind (denote\<^sub>e e \<rho> \<gamma> \<sigma>) (\<lambda>(\<nu>, \<sigma>', \<omega>). 
        { (\<nu>, update \<sigma>' \<alpha> \<nu>, \<omega>) })
    | None \<Rightarrow> { fail (UndefinedVariable (id_name x), id_line x) })"
| "denote\<^sub>e (Call line e es) \<rho> \<gamma> \<sigma> = 
    Set.bind (denote\<^sub>e e \<rho> \<gamma> \<sigma>) (\<lambda>(\<nu>, \<sigma>\<^sub>1, \<omega>\<^sub>1).
      Set.bind (denote\<^sub>e\<^sub>s es \<rho> \<gamma> \<sigma>\<^sub>1) (\<lambda>(\<nu>s, \<sigma>\<^sub>2, \<omega>\<^sub>2). case \<nu> of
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
| "denote\<^sub>e (Get line e x) \<rho> \<gamma> \<sigma> = 
    Set.bind (denote\<^sub>e e \<rho> \<gamma> \<sigma>) (\<lambda>(\<nu>, \<sigma>\<^sub>1, \<omega>). case \<nu> of
      VInstance c f \<alpha> \<Rightarrow> (case f (id_name x) of
          Some \<alpha>' \<Rightarrow> { (\<nu>, \<sigma>\<^sub>1, \<omega>) | \<nu>. \<nu> \<sqsubseteq>\<^sub>v lookup \<sigma>\<^sub>1 \<alpha>' }
        | None \<Rightarrow> (case find_method (id_name x) c of 
            Some \<alpha>' \<Rightarrow> { (\<nu>, \<sigma>\<^sub>1, \<omega>) | \<nu>. \<nu> \<sqsubseteq>\<^sub>v lookup \<sigma>\<^sub>1 \<alpha>' }
          | None \<Rightarrow> { fail (UndefinedProp (id_name x), line) }))
    | _ \<Rightarrow> { fail (PropNotInstance, line) })"
| "denote\<^sub>e (Set e\<^sub>1 x e\<^sub>2) \<rho> \<gamma> \<sigma> = 
    Set.bind (denote\<^sub>e e\<^sub>1 \<rho> \<gamma> \<sigma>) (\<lambda>(\<nu>\<^sub>1, \<sigma>\<^sub>1, \<omega>\<^sub>1). 
      Set.bind (denote\<^sub>e e\<^sub>2 \<rho> \<gamma> \<sigma>\<^sub>1) (\<lambda>(\<nu>\<^sub>2, \<sigma>\<^sub>2, \<omega>\<^sub>2). case \<nu>\<^sub>1 of
          VInstance c f \<alpha> \<Rightarrow> 
            let (f', \<sigma>\<^sub>3) = bind_args [x] [\<nu>\<^sub>2] f \<sigma>\<^sub>2
            in { (\<nu>\<^sub>2, update \<sigma>\<^sub>2 \<alpha> (VInstance c (f') \<alpha>), \<omega>\<^sub>1 \<oplus> \<omega>\<^sub>2) }
        | _ \<Rightarrow> { fail (FieldNotInstance, id_line x) }))"
| "denote\<^sub>e (This line) \<rho> \<gamma> \<sigma> = (case (\<gamma> ++ \<rho>) ''this'' of
      Some \<alpha> \<Rightarrow> { (\<nu>, \<sigma>, empty_output) | \<nu>. \<nu> \<sqsubseteq>\<^sub>v lookup \<sigma> \<alpha> }
    | None \<Rightarrow> { fail (UndefinedVariable ''this'', line) })"
| "denote\<^sub>e (Super x) \<rho> \<gamma> \<sigma> = (case (\<gamma> ++ \<rho>) ''super'' of
      Some \<alpha> \<Rightarrow> Set.bind { \<nu>. \<nu> \<sqsubseteq>\<^sub>v lookup \<sigma> \<alpha> } (\<lambda>c.
        { (lookup \<sigma> (the (methods (as_class c) (id_name x))), \<sigma>, empty_output) })
    | None \<Rightarrow> { fail (UndefinedVariable ''super'', id_line x) })"

| "denote\<^sub>e\<^sub>s [] \<rho> \<gamma> \<sigma> = 
    { ([], \<sigma>, empty_output) }"
| "denote\<^sub>e\<^sub>s (e # es) \<rho> \<gamma> \<sigma> = 
    Set.bind (denote\<^sub>e e \<rho> \<gamma> \<sigma>) (\<lambda>(\<nu>, \<sigma>\<^sub>1, \<omega>\<^sub>1).
      Set.bind (denote\<^sub>e\<^sub>s es \<rho> \<gamma> \<sigma>\<^sub>1) (\<lambda>(\<nu>s, \<sigma>\<^sub>2, \<omega>\<^sub>2).
        { (\<nu> # \<nu>s, \<sigma>\<^sub>2, \<omega>\<^sub>1 \<oplus> \<omega>\<^sub>2) }))"

text \<open>The denotation of statements is also fairly simple, with the notable exception of \<open>while\<close>. As 
usual in imperative denotational semantics, this is where much of the challenge lies. Complicating 
matters for us specifically is that our statement denotations aren't simply \<open>state \<Rightarrow> state\<close> 
functions, so naively applying the fixpoint construction doesn't work. Instead, we have an
\<open>env \<Rightarrow> env \<Rightarrow> value memory \<Rightarrow> (value option \<times> value memory \<times> output) set\<close>, like with expressions
(except that the value returned is optional, since statements don't usually evaluate to values but 
can early \<open>return\<close> one). Making a fixpoint out of this isn't impossible, but does require a helper 
method, \<open>iterate_statement\<close>, to handle shuffling the components of the state around.\<close>

primrec iterate_statement :: "(value memory \<Rightarrow> (value option \<times> value memory \<times> output) set) \<Rightarrow> 
    value memory \<Rightarrow> nat \<Rightarrow> (value option \<times> value memory \<times> output) set" where
  "iterate_statement f \<sigma> 0 = { (None, \<sigma>, empty_output) }"
| "iterate_statement f \<sigma> (Suc n) = 
    Set.bind (iterate_statement f \<sigma> n) (\<lambda>(\<nu>, \<sigma>', \<omega>). case \<nu> of
      Some \<nu> \<Rightarrow> { (Some \<nu>, \<sigma>', \<omega>) }
    | None \<Rightarrow> f \<sigma>')"

text \<open>This approach to denoting \<open>while\<close>s does have its disadvantages, however. In particular, 
\<open>while (true) {}\<close> and \<open>while (true) { print 1; }\<close> both receive the same denotation, \<emptyset>, even though a
user would likely find them quite distinguishable. A more complicated semantics (a trace semantics, 
maybe) could resolve this, but for now we just throw up our hands and declare all nonterminating 
programs identically undefined.\<close>

text \<open>Denotations of declarations are not much more complicated than statements. We accumulate new 
variable bindings in the lexical environment; we don't need to bother returning them from 
declaration _lists_ because every time we finish a declaration list, we close the scope. Function
declarations have to use explicit setbuilder notation in order to convert our infinite sets back to 
the fset representation within the value.\<close>

text \<open>Declaration lists \<close>

primrec denote\<^sub>s :: "stmt \<Rightarrow> env \<Rightarrow> env \<Rightarrow> value memory \<Rightarrow> 
    (value option \<times> value memory \<times> output) set"
and denote\<^sub>d :: "decl \<Rightarrow> env \<Rightarrow> env \<Rightarrow> value memory \<Rightarrow> 
    (value option \<times> env \<times> value memory \<times> output) set"
and denote\<^sub>d\<^sub>s :: "decl list \<Rightarrow> env \<Rightarrow> env \<Rightarrow> value memory \<Rightarrow> 
    (value option \<times> value memory \<times> output) set" 
and denote\<^sub>f :: "func \<Rightarrow> string \<Rightarrow> env \<Rightarrow> addr \<Rightarrow> value set" where
  "denote\<^sub>s (Expression e) \<gamma> \<rho> \<sigma> = 
    Set.bind (denote\<^sub>e e \<gamma> \<rho> \<sigma>) (\<lambda>(\<nu>, \<sigma>', \<omega>). 
      { (None, \<sigma>', \<omega>) })"
| "denote\<^sub>s (Print e) \<gamma> \<rho> \<sigma> = 
    Set.bind (denote\<^sub>e e \<gamma> \<rho> \<sigma>) (\<lambda>(\<nu>, \<sigma>', \<omega>). 
      { (None, \<sigma>', SuccessOut (value_to_string \<nu> @ ''\<newline>'') \<oplus> \<omega>) })"
| "denote\<^sub>s (Return line b e) \<gamma> \<rho> \<sigma> = 
    Set.bind (denote\<^sub>e e \<gamma> \<rho> \<sigma>) (\<lambda>(\<nu>, \<sigma>', \<omega>). 
      { (Some \<nu>, \<sigma>', \<omega>) })"
| "denote\<^sub>s (If e s\<^sub>1 s\<^sub>2) \<gamma> \<rho> \<sigma> = 
    Set.bind (denote\<^sub>e e \<gamma> \<rho> \<sigma>) (\<lambda>(\<nu>, \<sigma>\<^sub>2, \<omega>). 
      if value_to_bool \<nu>
      then Set.bind (denote\<^sub>s s\<^sub>1 \<gamma> \<rho> \<sigma>\<^sub>2) (\<lambda>(\<nu>', \<sigma>\<^sub>3, \<omega>'). 
        { (\<nu>', \<sigma>\<^sub>3, \<omega> \<oplus> \<omega>) })
      else Set.bind (denote\<^sub>s s\<^sub>2 \<gamma> \<rho> \<sigma>\<^sub>2) (\<lambda>(\<nu>', \<sigma>\<^sub>3, \<omega>'). 
        { (\<nu>', \<sigma>\<^sub>3, \<omega> \<oplus> \<omega>') }))"
| "denote\<^sub>s (While e s) \<gamma> \<rho> \<sigma> = (
    let f = \<lambda>\<gamma> \<rho> \<sigma>.
      Set.bind (denote\<^sub>e e \<gamma> \<rho> \<sigma>) (\<lambda>(\<nu>, \<sigma>\<^sub>2, \<omega>). 
        if value_to_bool \<nu>
        then Set.bind (denote\<^sub>s s \<gamma> \<rho> \<sigma>\<^sub>2) (\<lambda>(\<nu>', \<sigma>\<^sub>3, \<omega>'). { (\<nu>', \<sigma>\<^sub>3, \<omega> \<oplus> \<omega>) })
        else { (None, \<sigma>\<^sub>2, \<omega>) })
    in \<Union> (range (iterate_statement (f \<gamma> \<rho>) \<sigma>)))"
| "denote\<^sub>s (Block ds) \<gamma> \<rho> \<sigma> = denote\<^sub>d\<^sub>s ds \<gamma> \<rho> \<sigma>"

| "denote\<^sub>d (Statement s) \<gamma> \<rho> \<sigma> = 
    Set.bind (denote\<^sub>s s \<gamma> \<rho> \<sigma>) (\<lambda>(\<nu>, \<sigma>', \<omega>). 
      { (\<nu>, \<rho>, \<sigma>', \<omega>) })"
| "denote\<^sub>d (VarDecl x e) \<gamma> \<rho> \<sigma> = 
    Set.bind (denote\<^sub>e e \<gamma> \<rho> \<sigma>) (\<lambda>(\<nu>, \<sigma>\<^sub>2, \<omega>). 
      let (\<alpha>, \<sigma>\<^sub>3) = case value_cc \<nu> of
          ByValue \<Rightarrow> alloc \<sigma>\<^sub>2 \<nu>
        | ByReference \<alpha>' \<Rightarrow> alloc_ptr \<sigma>\<^sub>2 \<alpha>'
      in { (None, \<rho>(id_name x \<mapsto> \<alpha>), \<sigma>\<^sub>3, \<omega>) })"
| "denote\<^sub>d (FunDecl x f) \<gamma> \<rho> \<sigma> = 
    Set.bind (denote\<^sub>f f (id_name x) \<rho> (next_addr \<sigma>)) (\<lambda>f. 
      let (\<alpha>, \<sigma>') = alloc \<sigma> f
      in { (None, \<rho>(id_name x \<mapsto> \<alpha>), \<sigma>', empty_output ) })"

| "denote\<^sub>d\<^sub>s [] \<gamma> \<rho> \<sigma> = 
    { (None, \<sigma>, empty_output) }"
| "denote\<^sub>d\<^sub>s (d # ds) \<gamma> \<rho> \<sigma> = 
    Set.bind (denote\<^sub>d d \<gamma> \<rho> \<sigma>) (\<lambda>(\<nu>, \<rho>\<^sub>1, \<sigma>\<^sub>1, \<omega>\<^sub>1). case \<nu> of
        Some \<nu>' \<Rightarrow> { (Some \<nu>', \<sigma>\<^sub>1, \<omega>\<^sub>1) }
      | None \<Rightarrow> Set.bind (denote\<^sub>d\<^sub>s ds \<gamma> \<rho>\<^sub>1 \<sigma>\<^sub>1) (\<lambda>(\<nu>, \<sigma>\<^sub>2, \<omega>\<^sub>2).
          { (\<nu>, \<sigma>\<^sub>2, \<omega>\<^sub>1 \<oplus> \<omega>\<^sub>2) }))"

| "denote\<^sub>f (Function args ds) x \<rho> \<alpha> = 
    { VFunc (VFFunc x (length args) f) \<alpha> | f. 
      \<forall>((\<gamma>, \<sigma>, \<nu>s), (\<nu>, \<sigma>', \<omega>)) \<in> fset f. 
        let (\<rho>', \<sigma>\<^sub>1) = bind_args args \<nu>s \<rho> \<sigma>
        in (Some \<nu>, \<sigma>', \<omega>) \<in> denote\<^sub>d\<^sub>s ds \<gamma> \<rho>' \<sigma>\<^sub>1 }"

primrec denote\<^sub>p :: "prog \<Rightarrow> output set" where
  "denote\<^sub>p (Program ds) = 
    Set.bind (denote\<^sub>d\<^sub>s ds Map.empty Map.empty empty_mem) (\<lambda>(\<sigma>, \<nu>, \<omega>). { \<omega> })"

definition lox_denotation :: "program \<Rightarrow> string \<times> string" where
  "lox_denotation p \<equiv> (
    let p' = abstract\<^sub>p p
    in let res_err = resolve\<^sub>p p'
    in let \<omega>s = denote\<^sub>p p'  
    in if res_err \<noteq> '''' then ('''', res_err) 
       else if \<omega>s = {} then ('''', ''Failure: nontermination'')
       else case the_elem \<omega>s of
          SuccessOut s \<Rightarrow> (s, '''')
        | FailureOut s (err, line) \<Rightarrow> (s, runtime_error err line))"

(*

package com.craftinginterpreters.lox

object Interpreter {
    private val clockFun = Value.FUNCTION("<native fn>") { line, _, memory, args, econt, cont ->
        checkArgs(line, args, listOf(), econt) { _ ->
            cont(memory, Value.NUMBER(System.currentTimeMillis().toDouble() / 1000.0), "")
        }
    }

    fun interpret(decls: List<Decl>, econt: (String, Int, String) -> Unit, cont: (String) -> Unit): Unit =
        executeGlobalBlock(
            decls, 
            mapOf("clock" to Addr(0)), 
            mapOf(), 
            Memory(1, mapOf(Addr(0) to clockFun)),
            econt,
            cont
        )

    private fun executeGlobalBlock(
        decls: List<Decl>, 
        globals: Environment,
        environment: Environment,
        memory: Memory,
        econt: (String, Int, String) -> Unit,
        cont: (String) -> Unit
    ): Unit = 
        if (decls.size == 0) 
            cont("")
        else
            executeGlobalDeclaration(
                decls.first(), globals, environment, memory, econt
            ) { glbs, mem2, s1 ->
                executeGlobalBlock(
                    decls.drop(1), glbs, environment, mem2, extendEcont(s1, econt)
                ) { s2 -> 
                    cont(s1 + s2)
                }
            } 

    private fun executeGlobalDeclaration(
        decl: Decl, 
        globals: Environment,
        environment: Environment,
        memory: Memory,
        econt: (String, Int, String) -> Unit,
        cont: (Environment, Memory, String) -> Unit
    ): Unit =
        when (decl) {
            is Decl.Var ->         
                evaluate(decl.initializer, globals, environment, memory, econt) { mem2, value, s ->
                    val (addr, mem3) = mem2.alloc(value.copy())
                    cont(globals + (decl.name.name to addr), mem3, s)
                }
            is Decl.Class -> 
                visitClassDecl(
                    decl, globals, environment, memory, true, econt
                ) { glbs, _, mem2, s -> 
                    cont(glbs, mem2, s) 
                }
            is Decl.Function -> {
                val (addr, mem2) = memory.alloc(makeFunction(decl, environment))
                cont(globals + (decl.name.name to addr), mem2, "")
            }
            is Decl.Statement -> 
                executeStatement(decl.stmt, globals, environment, memory, econt) { _, mem2, _, s -> 
                    cont(globals, mem2, s) 
                }
        }
        }

    private fun executeDeclaration(
        decl: Decl, 
        globals: Environment,
        environment: Environment,
        memory: Memory,
        econt: (String, Int, String) -> Unit,
        cont: (Environment, Memory, Value?, String) -> Unit
    ): Unit =
        when (decl) {
            is Decl.Class -> 
                visitClassDecl(
                    decl, globals, environment, memory, false, econt
                ) { _, env, mem2, s -> 
                    cont(env, mem2, null, s) 
                } 
            is Decl.Statement -> 
                executeStatement(decl.stmt, globals, environment, memory, econt, cont)
        }
            
    private fun visitClassDecl(
        stmt: Decl.Class, 
        globals: Environment,
        environment: Environment,
        memory: Memory, 
        isGlobal: Boolean,
        econt: (String, Int, String) -> Unit,
        cont: (Environment, Environment, Memory, String) -> Unit
    ): Unit {
        val classAddr = memory.next()
        val environment1 = 
            if (isGlobal) environment else environment + (stmt.name.name to classAddr)
        val globals1 = 
            if (isGlobal) globals + (stmt.name.name to classAddr) else globals

        //"super" is actually this class
        val environment2 = 
            if (stmt.superclass != null) environment1 + ("super" to classAddr) 
            else environment1

        val methods = 
            stmt.methods.associate { method -> 
                (method.name.name to makeMethod(method, environment2)) 
            }
        val arity: Int? = methods["init"]?.arity

        return if (stmt.superclass != null)
            lookUpVariable(stmt.superclass, globals, environment, memory, econt) { superclass ->
                if (superclass is Value.CLASS) {
                    val klass = Value.CLASS(
                        stmt.name.name, 
                        arity ?: superclass?.arity ?: 0, 
                        superclass, 
                        methods
                    )
                    val (_, mem2) = memory.alloc(klass)
                    cont(globals1, environment1, mem2, "")
                } else
                    econt stmt.superclass.line SuperclassNotClass
            }
        else {
            val klass = Value.CLASS(
                stmt.name.name, 
                arity ?: 0, 
                null, 
                methods
            )
            val (_, mem2) = memory.alloc(klass)
            cont(globals1, environment1, mem2, "")
        }
    }

    private fun checkArgs(
        line: Int, 
        args: List<Value>, 
        params: List<Name>,
        econt: (String, Int, String) -> Unit,
        cont: (Unit) -> Unit
    ): Unit = 
        if (args.size != params.size)
      
            econt line, ArityMismatch ${params.size} {args.size}
        else 
            cont(Unit)

    private fun bindArgs(
        environment: Environment, 
        memory: Memory,
        arguments: List<Value>, 
        params: List<Name>
    ): Pair<Environment, Memory> = 
        params.zip(arguments).fold(Pair(environment, memory)) { envMem, pa -> 
            val (addr, mem2) = envMem.second.alloc(pa.second.copy())
            Pair(envMem.first + (pa.first.name to addr), mem2)
        }


    private fun makeMethod(
        declaration: Decl.Function, 
        closure: Environment
    ): Value.CLASS.METHOD =
        Value.CLASS.METHOD(
            "<fn ${declaration.name.name}>", 
            declaration.params.size
        ) { instance, line, globals, memory, arguments, econt, cont ->
            checkArgs(line, arguments, declaration.params, econt) { _ ->
                val closure2 = closure + ("this" to instance)
                val (environment, mem2) = bindArgs(closure2, memory, arguments, declaration.params)

                executeBlock(
                    declaration.body, globals, environment, mem2, econt
                ) { env, mem3, value, s ->
                    if (declaration.name.name == "init") 
                        lookUpVariable(
                            Name("this", 0), globals, closure2, mem3, extendEcont(s, econt)
                        ) {
                            cont(mem3, it, s)
                        }
                    else 
                        cont(mem3, value ?: Value.NIL, s)
                }
            }
        }

*)

end