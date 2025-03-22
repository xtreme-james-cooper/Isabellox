theory Isabellox_01_DenotationalSemantics
  imports Isabellox_00_Introduction
begin

section \<open>Denotational Semantics\<close>

text \<open>What, then, is denotational semantics? The basic principle is straightforward and attractive: 
rather than defining the meaning of a program indirectly via a set of transition rules (as in 
operational semantics), or skipping meaning entirely by defining directly what properties can be 
proven about various language constructs (as in axiomatic semantics), denotational semantics assigns 
to each program a mathematical object _as_ its meaning. This permits proofs about programs to be
performed directly "in mathematics", where there is already a centuries-deep body of understanding 
and technique. Optimizing \<open>x := y + 5 + y + 4;\<close> to \<open>x := 2 * y + 9;\<close>, for instance, in operational 
semantics requires a proof about machine transitions or rewrite sequences; in axiomatic semantics it 
requires showing that every fact provable about the one is provable about the other. In denotational 
semantics there is almost nothing to be proved: the denotation of each term is simply identical. 
This ease of use is enhanced by a principle called "compositionality": that the meaning of a 
program be expressible _purely_ in terms of the meanings of its parts*. This principle may seem 
clearly desirable or even necessary; but it imposes some significant theoretical challenges in defining 
a denotation, which will become clear as we go along.\<close> 

text \<open>*Axiomatic semantics usually are also compositional; operational semantics rarely are. It's 
possible that not needing to conform to this restriction is part of the reason operational semantics 
are more popular nowadays - at the very least, it definitely does lower the bar to entry, as we 
shall see.\<close>

text \<open>We will introduce denotational semantics with three small case studies: a simple expression 
language, a simple statement language, and the untyped lambda-calculus. Lox has expressions, 
statements, and first-class functions, so much of the effort will able to be reused in the full 
language semantics. We will, however, subscript all the definitions specific to these languages to 
avoid polluting the theory namespace.\<close>

subsection \<open>Expressions\<close>

text \<open>We define an abstract syntax for a small expression language, over integers, booleans, and 
pairs. We can add or compare numbers; there's an if-then-else for using booleans; and pairs can be 
assembled and deconstructed. There are also variables, represented by strings, although we can't as 
yet change them in any way.\<close>

datatype expr\<^sub>E = 
  NumConst\<^sub>E int
  | Plus\<^sub>E expr\<^sub>E expr\<^sub>E
  | Eq\<^sub>E expr\<^sub>E expr\<^sub>E
  | BoolConst\<^sub>E bool
  | IfThenElse\<^sub>E expr\<^sub>E expr\<^sub>E expr\<^sub>E
  | Pair\<^sub>E expr\<^sub>E expr\<^sub>E
  | Fst\<^sub>E expr\<^sub>E
  | Snd\<^sub>E expr\<^sub>E
  | Var\<^sub>E string

text \<open>The next step is defining a mathematical _domain_ which our expressions represent. (The word 
domain here is standard, but a little awkward, since the denotation function takes _expressions_ as 
its domain (in the function sense) and domains (in the semantics sense) as its range. We will avoid 
the function terminology as much as possible to reduce confusion, instead preferring the more 
computational "input" and "output".) For our language, the domain is small and simple: just exactly 
the possible values of an expression.\<close>

datatype value\<^sub>V = Num\<^sub>V int | Bool\<^sub>V bool | Pair\<^sub>V value\<^sub>V value\<^sub>V

text \<open>In defining our semantic equations, We have the slight complication of determining what, say, 
\<open>Fst\<^sub>E (NumConst\<^sub>E 0)\<close> means; in most languages this would produce an error of some sort. In 
denotational semantics we represent that error by an extra sort of value, usually written \<bottom> (and 
pronounced "bottom", not "error"). In our full semantics we will make a whole separate error domain 
to cover all the different sorts of errors we can get (since they produce observable different 
messages); for now, we simply represent the possibility of errors through the built-in option* type 
(and some pretty syntax).\<close>

text \<open>*Option is defined as \<open>datatype 'a option = Some 'a | None\<close>, the same as ML/OCaml and the same 
(except for names) as Haskell's Maybe type. Isabelle also provides an abbreviation \<open>a \<rightharpoonup> b\<close> for 
\<open>a \<Rightarrow> b option\<close>.\<close>

abbreviation some_value\<^sub>V :: "value\<^sub>V \<Rightarrow> value\<^sub>V option" ("\<langle> _ \<rangle>\<^sub>V") where "\<langle> a \<rangle>\<^sub>V \<equiv> Some a"
abbreviation bottom_value\<^sub>V :: "value\<^sub>V option" ("\<bottom>\<^sub>V") where "\<bottom>\<^sub>V \<equiv> None"

text \<open>We also need a state (traditionally written \<sigma>, for state) to tell us the values of variables. 
Since this never changes in evaluation of the expression, we can just pass it down directly to each 
subexpression. We write values as \<nu> (a Greek "nu", but resembling a v for value).\<close>

type_synonym state\<^sub>V = "string \<Rightarrow> value\<^sub>V"

abbreviation some_state\<^sub>V :: "state\<^sub>V \<Rightarrow> state\<^sub>V option" ("\<langle> _ \<rangle>\<^sub>S") where "\<langle> a \<rangle>\<^sub>S \<equiv> Some a"
abbreviation bottom_state\<^sub>V :: "state\<^sub>V option" ("\<bottom>\<^sub>S") where "\<bottom>\<^sub>S \<equiv> None"

text \<open>(If you wonder why we're defining syntax for each type option separately, it's because 
Isabelle provides no way of _un_doing an abbreviation, so we don't want other kinds of options after 
we're done this section to continue to use our domain syntax.)\<close>

text \<open>Now, the domain equations themselves.\<close>

primrec denote\<^sub>E :: "expr\<^sub>E \<Rightarrow> state\<^sub>V \<rightharpoonup> value\<^sub>V" where
  "denote\<^sub>E (NumConst\<^sub>E k) \<sigma> = \<langle> Num\<^sub>V k \<rangle>\<^sub>V"
| "denote\<^sub>E (Plus\<^sub>E e\<^sub>1 e\<^sub>2) \<sigma> = (case denote\<^sub>E e\<^sub>1 \<sigma> of
    \<langle> Num\<^sub>V k\<^sub>1 \<rangle>\<^sub>V \<Rightarrow> (case denote\<^sub>E e\<^sub>2 \<sigma> of
      \<langle> Num\<^sub>V k\<^sub>2 \<rangle>\<^sub>V \<Rightarrow> \<langle> Num\<^sub>V (k\<^sub>1 + k\<^sub>2) \<rangle>\<^sub>V
      | _ \<Rightarrow> \<bottom>\<^sub>V)
    | _ \<Rightarrow> \<bottom>\<^sub>V)"
| "denote\<^sub>E (Eq\<^sub>E e\<^sub>1 e\<^sub>2) \<sigma> = (case denote\<^sub>E e\<^sub>1 \<sigma> of
    \<langle> Num\<^sub>V k\<^sub>1 \<rangle>\<^sub>V \<Rightarrow> (case denote\<^sub>E e\<^sub>2 \<sigma> of
      \<langle> Num\<^sub>V k\<^sub>2 \<rangle>\<^sub>V \<Rightarrow> \<langle> Bool\<^sub>V (k\<^sub>1 = k\<^sub>2) \<rangle>\<^sub>V
      | _ \<Rightarrow> \<bottom>\<^sub>V)
    | _ \<Rightarrow> \<bottom>\<^sub>V)"
| "denote\<^sub>E (BoolConst\<^sub>E b) \<sigma> = \<langle> Bool\<^sub>V b \<rangle>\<^sub>V"
| "denote\<^sub>E (IfThenElse\<^sub>E e\<^sub>1 e\<^sub>2 e\<^sub>3) \<sigma> = (case denote\<^sub>E e\<^sub>1 \<sigma> of
    \<langle> Bool\<^sub>V b \<rangle>\<^sub>V \<Rightarrow> if b then denote\<^sub>E e\<^sub>2 \<sigma> else denote\<^sub>E e\<^sub>3 \<sigma>
    | _ \<Rightarrow> \<bottom>\<^sub>V)"
| "denote\<^sub>E (Pair\<^sub>E e\<^sub>1 e\<^sub>2) \<sigma> = (case denote\<^sub>E e\<^sub>1 \<sigma> of
    \<langle> \<nu>\<^sub>1 \<rangle>\<^sub>V \<Rightarrow> (case denote\<^sub>E e\<^sub>2 \<sigma> of
      \<langle> \<nu>\<^sub>2 \<rangle>\<^sub>V \<Rightarrow> \<langle> Pair\<^sub>V \<nu>\<^sub>1 \<nu>\<^sub>2 \<rangle>\<^sub>V
      | \<bottom>\<^sub>V \<Rightarrow> \<bottom>\<^sub>V)
    | \<bottom>\<^sub>V \<Rightarrow> \<bottom>\<^sub>V)"
| "denote\<^sub>E (Fst\<^sub>E e) \<sigma> = (case denote\<^sub>E e \<sigma> of
    \<langle> Pair\<^sub>V \<nu>\<^sub>1 \<nu>\<^sub>2 \<rangle>\<^sub>V \<Rightarrow> \<langle> \<nu>\<^sub>1 \<rangle>\<^sub>V
    | \<bottom>\<^sub>V \<Rightarrow> \<bottom>\<^sub>V)"
| "denote\<^sub>E (Snd\<^sub>E e) \<sigma> = (case denote\<^sub>E e \<sigma> of
    \<langle> Pair\<^sub>V \<nu>\<^sub>1 \<nu>\<^sub>2 \<rangle>\<^sub>V \<Rightarrow> \<langle> \<nu>\<^sub>2 \<rangle>\<^sub>V
    | \<bottom>\<^sub>V \<Rightarrow> \<bottom>\<^sub>V)"
| "denote\<^sub>E (Var\<^sub>E x) \<sigma> = \<langle> \<sigma> x \<rangle>\<^sub>V"

text \<open>So far, so straightforward. Our denotation looks almost exactly like a conventional 
interpreter. (In a denotation in an actual computer-science paper, where space is at a premium, we 
would probably represent the function with denotation brackets, and make the domain constructors 
implicit, like so: \<open>"\<lbrakk> NumConst\<^sub>E k \<rbrakk>\<^sub>E \<rho> = k"\<close>; but that's just notation.) Things get more 
interesting - and complicated - when we move to a Turing-complete language of statements.\<close>

subsection \<open>Statements\<close>

text \<open>Out minimal statement language has just five kinds of statements: assignment, skip, 
sequencing, statement-level if-then-else, and while loops. We reuse our expressions from before as a 
sublanguage.\<close>

datatype stmt\<^sub>S = 
  Assign\<^sub>S string expr\<^sub>E
  | Skip\<^sub>S
  | Seq\<^sub>S stmt\<^sub>S stmt\<^sub>S
  | IfThenElse\<^sub>S expr\<^sub>E stmt\<^sub>S stmt\<^sub>S
  | While\<^sub>S expr\<^sub>E stmt\<^sub>S

text \<open>We don't need a new base value domain for statements - the same values we used for expressions 
will do just fine - but the meaning of a statement isn't a \<open>value\<^sub>V\<close>. Rather, a statement takes a 
state and then produces a new state, updated by the process of running the statement on it. So our 
\<open>denote\<^sub>S\<close> function might be expected to have type \<open>stmt\<^sub>S \<Rightarrow> state\<^sub>V \<rightharpoonup> state\<^sub>V\<close>, with errors in 
expressions (or non-booleans in statement conditionals) being represented by \<bottom>. If we recall that 
\<open>state\<^sub>V\<close> is, itself, a function from strings to \<open>value\<^sub>V options\<close>s, then the denotation of a statement 
is a function from functions to functions: a _higher-order_ function or sometimes (for brevity) a 
"functional". Higher-order functions will be used throughout our denotational semantics and, indeed, 
the Lox source language: we will mostly reserve the word "functional" for describing higher-order 
denotation functions specifically.\<close>

text \<open>We push ahead with our "interpreter-style" denotation for statements. (\<open>f(x := y)\<close> is 
Isabelle's syntax for function update: updating the state function, of course, being exactly what we
need to do for assignments.)\<close>

text \<open>\<open>primrec denote\<^sub>S :: stmt\<^sub>S \<Rightarrow> state\<^sub>V \<rightharpoonup> state\<^sub>V where
  denote\<^sub>S (Assign\<^sub>S x e) \<sigma> = (case denote\<^sub>E e \<sigma> of 
    \<langle> \<nu> \<rangle>\<^sub>V \<Rightarrow> \<langle> \<sigma>(x := \<nu>) \<rangle>\<^sub>S
    | \<bottom>\<^sub>V \<Rightarrow> \<bottom>\<^sub>S)
| denote\<^sub>S Skip\<^sub>S \<sigma> = \<langle> \<sigma> \<rangle>\<^sub>S
| denote\<^sub>S (Seq\<^sub>S s\<^sub>1 s\<^sub>2) \<sigma> = (case denote\<^sub>S s\<^sub>1 \<sigma> of 
    \<langle> \<sigma>' \<rangle>\<^sub>S \<Rightarrow> denote\<^sub>S s\<^sub>2 \<sigma>'
    | \<bottom>\<^sub>S \<Rightarrow> \<bottom>\<^sub>S)
| denote\<^sub>S (IfThenElse\<^sub>S e s\<^sub>1 s\<^sub>2) \<sigma> = (case denote\<^sub>E e \<sigma> of 
    \<langle> Bool\<^sub>V b \<rangle>\<^sub>V \<Rightarrow> if b then denote\<^sub>S s\<^sub>1 \<sigma> else denote\<^sub>S s\<^sub>2 \<sigma>
    | _ \<Rightarrow> \<bottom>\<^sub>S)
| denote\<^sub>S (While\<^sub>S e s) \<sigma> = (case denote\<^sub>E e \<sigma> of 
    \<langle> Bool\<^sub>V b \<rangle>\<^sub>V \<Rightarrow> (case denote\<^sub>S s \<sigma> of
      \<langle> \<sigma>' \<rangle>\<^sub>S \<Rightarrow> denote\<^sub>S (While\<^sub>S e s) \<sigma>
      | \<bottom>\<^sub>S \<Rightarrow> \<bottom>\<^sub>S)
    | _ \<Rightarrow> \<bottom>\<^sub>S)\<close>\<close>

text \<open>This "definition" works just fine for four out of the five cases. Unfortunately, the final 
equation, for \<open>While\<^sub>S\<close>, isn't compositional: \<open>denote\<^sub>S (While\<^sub>S e s)\<close> isn't defined purely in terms of 
\<open>denote\<^sub>E e\<close> and \<open>denote\<^sub>S s\<close>; it is also defined in terms of \<open>denote\<^sub>S (While\<^sub>S e s)\<close> itself. The 
"obvious" equation for \<open>While\<^sub>S\<close> is non-compositional, which is where compositionality starts to 
become a challenge. Isabelle won't even accept this definition; the potentially unbounded recursion 
would make its logic inconsistent, so it throws an error ("Could not find lexicographic termination 
order"). Building a Turing-complete interpreter in Isabelle requires either an explicit termination 
bound or more advanced, non-executable features like \<open>inductive\<close> relation definitions.\<close>

text \<open>Producing a compositional definition for \<open>While\<^sub>S\<close> will solve both problems: it would be a 
legitimate denotation, and Isabelle would accept it without trouble, since "compositional" recursion
(more properly called "structural recursion") is obviously terminating*. But how to denote an 
arbitrarily-long computation? We can represent non-termination by \<bottom> again, but what about ones that
terminate - and so should have a non-\<bottom> meaning - but require multiple loops to calculate?\<close>

text \<open>*It is unimportant in the grand scheme of things, but nevertheless cute, that by always using
\<open>primrec\<close> (structural recursion on one argument) in our denotational definitions rather than the 
more powerful \<open>fun\<close> (structural recursion on any number of arguments) or \<open>function\<close> (termination by 
a user-supplied custom variant), Isabelle's termination checker will ensure _for us_ that the 
definition is compositional. We will use the more powerful methods where necessary in our helper 
functions, but the denotational equations themselves will always use \<open>primrec\<close>.\<close>

text \<open>We can unfold while once, thus:\<close>
text \<open>\<open>\<lbrakk> WHILE e DO s \<rbrakk>\<^sub>S \<sigma> \<equiv> \<lbrakk> IF e THEN s ; WHILE e DO s ELSE SKIP \<rbrakk>\<^sub>S \<sigma>\<close>\<close>
text \<open>But we already know how to denote if, seqencing, and skip, so\<close>
text \<open>\<open>\<lbrakk> WHILE e DO s \<rbrakk>\<^sub>S \<sigma> \<equiv> 
  \<lbrakk> IF e THEN s ; WHILE e DO s ELSE SKIP \<rbrakk>\<^sub>S \<sigma> \<equiv> 
  (case \<lbrakk> e \<rbrakk>\<^sub>E \<sigma> of 
    \<langle> Bool\<^sub>V b \<rangle>\<^sub>V \<Rightarrow> (if b then (case \<lbrakk> s \<rbrakk>\<^sub>S \<sigma> of 
      \<langle> \<sigma>' \<rangle>\<^sub>S \<Rightarrow> \<lbrakk> WHILE e DO s \<rbrakk>\<^sub>S \<sigma>'
    | \<bottom>\<^sub>S \<Rightarrow> \<bottom>\<^sub>S) else \<langle> \<sigma> \<rangle>\<^sub>S)
  | _ \<Rightarrow> \<bottom>\<^sub>S)\<close>\<close>
text \<open>If we can somehow "solve for \<open>\<lbrakk> WHILE e DO s \<rbrakk>\<^sub>S\<close>" in terms of the single-step unfolding we can 
compositionally denote while statements. We can't simply, eg, subtract from both sides like we might
in real-number algebra; but there is still a way of creating a denotation value from this. The key 
insight is that, looking at the equation as \<open>\<lbrakk> WHILE e DO s \<rbrakk>\<^sub>S = F (\<lbrakk> WHILE e DO s \<rbrakk>\<^sub>S)\<close>, we see that 
any solution must be a fixed point of F. (It's worth keeping in mind, incidentally, that F isn't a 
denotation, a \<open>state\<^sub>V \<rightharpoonup> state\<^sub>V\<close>; rather, it is a \<open>(state\<^sub>V \<rightharpoonup> state\<^sub>V) \<Rightarrow> (state\<^sub>V \<rightharpoonup> state\<^sub>V)\<close> 
functional. This is a bit abstract, and hopefully will become clearer as we go.) So we have a goal, 
now; but defining precisely what we mean by "fixed point" will take a bit more work.\<close>

subsubsection \<open>Domain Theory\<close>

text \<open>We begin by formalizing the idea of one value being at least as defined as another*. 
Specifically, \<bottom> is less defined than any \<langle> \<nu> \<rangle>, but with two distinct defined values neither is more 
or less defined than the other. (In domain theory this is referred to as a "flat" domain, because 
there is no interesting structure to the underlying values.)\<close>

text \<open>*One of Isabelle's marquee uses being programming language semantics [TODO concrete semantics 
book], everything we will do in this section is already formalized in the standard library. We do it 
ourselves anyways for tutorial purposes.\<close>

text \<open>We don't just want any sort of half-baked ordering on the domain, though. We want to be sure
that it is at least a  _partial order_: that is, the relation is reflexive, transitive, and 
antisymmetric, as defined below. Most regular orderings you may have encountered (\<le> on real numbers, 
for instance) have these properties and so are also partial orders. \<le> is also a _total_ ordering, 
where any two members are either equal, or one is greater than the other. Our ordering will not be: 
for instance, we treat the values \<open>\<langle> 3 \<rangle>\<close> and \<open>\<langle> 5 \<rangle>\<close> as simply incomparable, because their defined 
values are different.\<close>

definition is_partial_order :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> bool" where 
  "is_partial_order ord \<equiv> 
    (\<forall>a. ord a a \<and> (\<forall>b. ord a b \<longrightarrow> ord b a \<longrightarrow> a = b) \<and> (\<forall>b c. ord a b \<longrightarrow> ord b c \<longrightarrow> ord a c))"

text \<open>Next, we define a partial order over flat domains, like values or memory states. Rather than 
specifically choosing our partial order on values here, we leave it generic so it can be reused much 
later.\<close>

fun lte_partial :: "'a option \<Rightarrow> 'a option \<Rightarrow> bool" (infix "\<sqsubseteq>\<^sub>p" 50) where
  "None \<sqsubseteq>\<^sub>p a\<^sub>2 = True"
| "Some a\<^sub>1 \<sqsubseteq>\<^sub>p None = False"
| "Some a\<^sub>1 \<sqsubseteq>\<^sub>p Some a\<^sub>2 = (a\<^sub>1 = a\<^sub>2)"

lemma value_below_bottom [simp]: "a \<sqsubseteq>\<^sub>p None = (a = None)"
  by (induction a) simp_all

lemma defined_below_value [simp]: "Some a \<sqsubseteq>\<^sub>p b = (b = Some a)"
  by (induction b) auto

lemma value_below_defined [simp]: "a \<sqsubseteq>\<^sub>p Some b = (a = None \<or> a = Some b)"
  by (induction a) auto

text \<open>We can straightforwardly prove this is a partial order.\<close>

lemma lte_partial_reflexive [simp]: "a \<sqsubseteq>\<^sub>p a"
  by (induction a) simp_all

lemma lte_partial_antisymmetric [dest, consumes 2]: "a\<^sub>1 \<sqsubseteq>\<^sub>p a\<^sub>2 \<Longrightarrow> a\<^sub>2 \<sqsubseteq>\<^sub>p a\<^sub>1 \<Longrightarrow> a\<^sub>1 = a\<^sub>2"
  by (induction a\<^sub>1 a\<^sub>2 rule: lte_partial.induct) simp_all

lemma lte_partial_transitive [elim]: "a\<^sub>1 \<sqsubseteq>\<^sub>p a\<^sub>2 \<Longrightarrow> a\<^sub>2 \<sqsubseteq>\<^sub>p a\<^sub>3 \<Longrightarrow> a\<^sub>1 \<sqsubseteq>\<^sub>p a\<^sub>3"
  by (induction a\<^sub>1 a\<^sub>2 rule: lte_partial.induct) (simp_all add: is_partial_order_def)

lemma lte_partial_is_partial_order [simp]: "is_partial_order (\<sqsubseteq>\<^sub>p)"
  by (auto simp add: is_partial_order_def)

text \<open>Because it is merely a partial order, there's no guarantee that any given set of values are 
all mutually comparable. Sets that _do_ have this property are called "chains" (because, using 
antisymmetry and transitivity, they can be arranged into a single ordered chain of values). We 
write this definition with respect to a generic ordering, so we can reuse it later.\<close>

definition is_chain :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a set \<Rightarrow> bool" where
  "is_chain ord as \<equiv> (\<forall>a \<in> as. \<forall>b \<in> as. ord a b \<or> ord b a)"

text \<open>Since a chain is totally-ordered, we can also define the least upper bound of a chain. This is 
analogous to the least upper bound on real numbers (indeed, using the ordering \<open>\<le>\<close>, it's the same 
property): it is the least value at least as great as every member of the set. Just as with real 
numbers, it may or may not actually be a member of the set. (Well, for our partial values, it always 
will be, because the domain is flat and so a chain can contain at most two members, \<open>\<bottom>\<^sub>v\<close> and \<open>\<langle> \<nu> \<rangle>\<close> 
for some \<nu>; but in general it might not be a member. We will see an explicit example where it isn't 
a little later in this section.)\<close>

definition is_upper_bound :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a set \<Rightarrow> 'a \<Rightarrow> bool" where
  "is_upper_bound ord as a \<equiv> (\<forall>b \<in> as. ord b a)"

definition is_least_upper_bound :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a set \<Rightarrow> 'a \<Rightarrow> bool" where
  "is_least_upper_bound ord as a \<equiv> 
    (is_upper_bound ord as a \<and> (\<forall>b. is_upper_bound ord as b \<longrightarrow> ord a b))"

lemma is_least_upper_bound_unique [simp]: "is_partial_order ord \<Longrightarrow> 
    \<exists>a. is_least_upper_bound ord as a \<Longrightarrow> \<exists>!a. is_least_upper_bound ord as a"
  by (auto simp add: is_least_upper_bound_def is_partial_order_def)

text \<open>If every chain has a least upper bound, then an ordering has a stronger property than merely 
being a partial order: it is a _chain-complete_ partial order ("ccpo"). The discrete ordering is not
chain-complete (what would the least upper bound of \<emptyset> be?) but our definedness ordering is.\<close>

definition is_ccpo :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> bool" where
  "is_ccpo ord \<equiv> 
    (is_partial_order ord \<and> (\<forall>as. is_chain ord as \<longrightarrow> (\<exists>a. is_least_upper_bound ord as a)))"

text \<open>Proving that our ordering on partially-defined objects is chain-complete is the first theorem 
we've had that doesn't follow more or less immediately from the definitions. We have to actually 
find the least upper bound: once we've done that, proving it has the required properties is a
relatively simple calculation. The operation to get the least upper bound of a chain in a ccpo is 
usually called "join" and is written \<squnion>. Fortunately, we can define a join where the join of \<emptyset> or {\<bottom>} 
is \<bottom>, and for nonempty sets, just takes any defined value. This works since, as mentioned above, a 
chain in a flat domain can be at most two objects long; so the "least upper bound" is just the 
most-defined element, and _any_ defined value will work, because there can be at most one of them.
(The \<open>SOME x. p x\<close> binder is Isabelle's notation for "any item that satisfies p". We are then 
obliged to replicate our reasoning above to show that there really is such an element, and it 
doesn't matter which, when we prove facts about the partial join.)\<close>

definition join_partial :: "'a option set \<Rightarrow> 'a option" ("\<Squnion>\<^sub>p") where
  "\<Squnion>\<^sub>p as \<equiv> (if \<exists>a. Some a \<in> as then Some (SOME a. Some a \<in> as) else None)"

lemma join_partial_is_upper_bound [simp]: "is_chain (\<sqsubseteq>\<^sub>p) as \<Longrightarrow> 
  is_upper_bound (\<sqsubseteq>\<^sub>p) as (\<Squnion>\<^sub>p as)"
proof (cases "\<exists>a. Some a \<in> as")
  case True
  let ?a = "SOME a. Some a \<in> as"
  from True have V: "Some ?a \<in> as" by (metis some_eq_ex)
  assume "is_chain (\<sqsubseteq>\<^sub>p) as" 
  with V have "\<And>a'. a' \<in> as \<Longrightarrow> Some ?a \<sqsubseteq>\<^sub>p a' \<or> a' \<sqsubseteq>\<^sub>p Some ?a" by (unfold is_chain_def) fastforce
  hence "\<And>a'. a' \<in> as \<Longrightarrow> a' \<sqsubseteq>\<^sub>p Some ?a" by fastforce
  with True V show ?thesis by (simp add: is_upper_bound_def join_partial_def)
next
  case False
  moreover hence "\<And>a. a \<in> as \<Longrightarrow> a = None" by (metis image_iff notin_range_Some)
  ultimately show ?thesis by (simp add: is_upper_bound_def join_partial_def)
qed

lemma join_partial_is_least_upper_bound [simp]: "is_chain (\<sqsubseteq>\<^sub>p) as \<Longrightarrow> 
  is_least_upper_bound (\<sqsubseteq>\<^sub>p) as (\<Squnion>\<^sub>p as)"
proof (cases "\<exists>a. Some a \<in> as")
  case True
  let ?a = "SOME a. Some a \<in> as"
  from True have V: "Some ?a \<in> as" by (metis some_eq_ex)
  moreover hence "\<And>b. (\<And>c. c \<in> as \<Longrightarrow> c \<sqsubseteq>\<^sub>p b) \<Longrightarrow> b = Some ?a" by fastforce
  ultimately have "\<And>b. is_upper_bound (\<sqsubseteq>\<^sub>p) as b \<Longrightarrow> (\<sqsubseteq>\<^sub>p) (\<Squnion>\<^sub>p as) b" 
    by (simp add: join_partial_def is_upper_bound_def)
  moreover assume "is_chain (\<sqsubseteq>\<^sub>p) as" 
  ultimately show ?thesis by (simp add: is_least_upper_bound_def)
next
  case False
  moreover hence "is_upper_bound (\<sqsubseteq>\<^sub>p) as None" using is_upper_bound_def not_None_eq by fastforce
  ultimately show ?thesis by (simp add: is_least_upper_bound_def join_partial_def)
qed

lemma chain_complete_partial_value [simp]: "is_ccpo (\<sqsubseteq>\<^sub>p)"
  by (metis is_ccpo_def join_partial_is_least_upper_bound lte_partial_is_partial_order)

text \<open>We then extend the definedness ordering to partial functions. A function g is at least as 
defined as a function f in exactly the case that for each possible input, g's output is at least as 
defined as f's.\<close>

definition lte_func :: "('a \<rightharpoonup> 'b) \<Rightarrow> ('a \<rightharpoonup> 'b) \<Rightarrow> bool" (infix "\<sqsubseteq>\<^sub>f" 50) where
  "lte_func f g \<equiv> (\<forall>a. f a \<sqsubseteq>\<^sub>p g a)"

text \<open>Similar to the ordering on values, our ordering on functions has a unique least element, \<open>\<bottom>\<^sub>f\<close>, 
which is simply the function undefined everywhere.\<close>

definition bottom_fun :: "'a \<rightharpoonup> 'b" ("\<bottom>\<^sub>f") where
  "\<bottom>\<^sub>f \<equiv> (\<lambda>a. None)"

lemma bottom_is_least_element [simp]: "\<bottom>\<^sub>f \<sqsubseteq>\<^sub>f f"
  by (simp add: bottom_fun_def lte_func_def)

lemma bottom_is_unique [simp]: "(\<forall>g. f \<sqsubseteq>\<^sub>f g) \<Longrightarrow> f = \<bottom>\<^sub>f"
  by (simp add: bottom_fun_def lte_func_def) force

text \<open>This ordering is also a partial order: the properties carry over nicely from the underlying 
values.\<close>

lemma lte_func_reflexive [simp]: "f \<sqsubseteq>\<^sub>f f"
  by (simp add: lte_func_def)

lemma lte_func_antisymmetric [dest, consumes 2]: "f \<sqsubseteq>\<^sub>f g \<Longrightarrow> g \<sqsubseteq>\<^sub>f f \<Longrightarrow> f = g"
  by (auto simp add: lte_func_def)

lemma lte_func_transitive [elim]: "f \<sqsubseteq>\<^sub>f g \<Longrightarrow> g \<sqsubseteq>\<^sub>f h \<Longrightarrow> f \<sqsubseteq>\<^sub>f h"
  by (simp add: lte_func_def) fastforce

lemma lte_func_is_partial_order [simp]: "is_partial_order (\<sqsubseteq>\<^sub>f)"
  by (auto simp add: is_partial_order_def)

text \<open>We also want to prove that it's a ccpo. This is a little trickier than the last time, because 
the structure of the domain is more complex. Consider the set 
\<open>FS \<equiv> { \<lambda>x. if x < n then Some x else None | n. True }\<close>, for instance; that is, the set of functions 
that behave as the identity function below some n and are undefined above it. This is a chain, 
because for any two members \<open>f\<^sub>n\<close> and \<open>f\<^sub>m\<close> of FS, the one is less defined than the other in exactly 
the case that n \<le> m; and since \<le> is a total ordering, so is \<open>\<sqsubseteq>\<^sub>f\<close> restricted to FS. But the least 
upper bound is not within FS: it should be easy to satisfy yourself that \<open>\<lambda>x. x\<close> is the least upper 
bound, but each member is defined only on a finite number of inputs, so it cannot be a member of 
FS. But for any _given_ input n, there is a member \<open>f\<^sub>n\<^sub>+\<^sub>1\<close> of FS for which that input is defined. 
(Actually, many such members, but one is enough, since they all must agree on the output.)\<close>

text \<open>Generalizing, the way we produce a join on function sets, then, is to work pointwise over all 
the possible inputs and, in each case, map all the functions over it and then take the join of the 
results. This is always more defined than any given set member; but it invents no values for inputs 
that have _no_ definition in the set, so it is minimal.\<close>

definition join_func :: "('a \<rightharpoonup> 'b) set \<Rightarrow> ('a \<rightharpoonup> 'b)" ("\<Squnion>\<^sub>f") where
  "\<Squnion>\<^sub>f fs \<equiv> (\<lambda>a. \<Squnion>\<^sub>p ((\<lambda>f. f a) ` fs))"

lemma join_func_is_upper_bound [simp]: "is_chain (\<sqsubseteq>\<^sub>f) fs \<Longrightarrow> is_upper_bound (\<sqsubseteq>\<^sub>f) fs (\<Squnion>\<^sub>f fs)"
proof (unfold is_chain_def is_upper_bound_def join_func_def lte_func_def)
  assume "\<forall>f \<in> fs. \<forall>g \<in> fs. (\<forall>a. f a \<sqsubseteq>\<^sub>p g a) \<or> (\<forall>a. g a \<sqsubseteq>\<^sub>p f a)"
  hence "\<And>a b c. b \<in> ((\<lambda>f. f a) ` fs) \<Longrightarrow> c \<in> ((\<lambda>f. f a) ` fs) \<Longrightarrow> b \<sqsubseteq>\<^sub>p c \<or> c \<sqsubseteq>\<^sub>p b" 
    by (auto simp add: image_iff)
  hence "\<And>a. is_upper_bound (\<sqsubseteq>\<^sub>p) ((\<lambda>f. f a) ` fs) (\<Squnion>\<^sub>p ((\<lambda>f. f a) ` fs))" 
    by (simp add: is_chain_def)
  thus "\<forall>f \<in> fs. \<forall>a. f a \<sqsubseteq>\<^sub>p \<Squnion>\<^sub>p ((\<lambda>f. f a) ` fs)" by (simp add: is_upper_bound_def)
qed

lemma join_func_is_least_upper_bound [simp]: "is_chain (\<sqsubseteq>\<^sub>f) fs \<Longrightarrow> 
  is_least_upper_bound (\<sqsubseteq>\<^sub>f) fs (\<Squnion>\<^sub>f fs)"
proof -
  assume C: "is_chain (\<sqsubseteq>\<^sub>f) fs"
  hence "\<And>a. is_chain (\<sqsubseteq>\<^sub>p) ((\<lambda>f. f a) ` fs)" by (auto simp add: is_chain_def lte_func_def)
  hence "\<And>a. is_least_upper_bound (\<sqsubseteq>\<^sub>p) ((\<lambda>f. f a) ` fs) (\<Squnion>\<^sub>p ((\<lambda>f. f a) ` fs))" by simp
  hence "\<And>f. is_upper_bound (\<sqsubseteq>\<^sub>f) fs f \<Longrightarrow> \<Squnion>\<^sub>f fs \<sqsubseteq>\<^sub>f f" 
    by (simp add: is_least_upper_bound_def is_upper_bound_def join_func_def lte_func_def)
  with C show ?thesis by (simp add: is_least_upper_bound_def)
qed

lemma lte_func_chain_complete\<^sub>F [simp]: "is_ccpo (\<sqsubseteq>\<^sub>f)" 
  by (metis is_ccpo_def join_func_is_least_upper_bound lte_func_is_partial_order)

text \<open>We need two more properties of functionals: monotonicity and continuity. Monotonicity means 
that, if one input is more defined than another, then the output must also be more defined.\<close>

definition is_monotone :: "(('a \<rightharpoonup> 'b) \<Rightarrow> ('a \<rightharpoonup> 'b)) \<Rightarrow> bool" where
  "is_monotone f \<equiv> (\<forall>g h. g \<sqsubseteq>\<^sub>f h \<longrightarrow> f g \<sqsubseteq>\<^sub>f f h)"

lemma iterated_monotone [simp]: "is_monotone f \<Longrightarrow> g \<sqsubseteq>\<^sub>f h \<longrightarrow> (f ^^ n) g \<sqsubseteq>\<^sub>f (f ^^ n) h"
  by (induction n) (simp_all add: is_monotone_def)

lemma monotone_more_iterations [simp]: "is_monotone f \<Longrightarrow> (f ^^ n) \<bottom>\<^sub>f \<sqsubseteq>\<^sub>f (f ^^ (n + m)) \<bottom>\<^sub>f"
  by (induction m) (auto simp add: funpow_Suc_right simp del: funpow.simps(2))

text \<open>Continuity is not quite the same thing as function continuity in calculus, but there's a 
definite analogy. In calculus, a function is continuous at a point if performing the function 
commutes with taking a limit: \<open>lim\<^sub>x\<^sub>\<rightarrow>\<^sub>a f(x) = f (lim\<^sub>x\<^sub>\<rightarrow>\<^sub>a x) = f a\<close>. In domain theory, a function is 
continuous on a chain if performing the function commutes with taking the least upper bound: 
\<open>\<Squnion> (f ` as) = f (\<Squnion> as)\<close>. Just as with calculus, we immediately extend this to calling the function 
"continuous" in general if it is continuous on all chains.\<close>

definition is_continuous :: "(('a \<rightharpoonup> 'b) \<Rightarrow> ('a \<rightharpoonup> 'b)) \<Rightarrow> bool" where
  "is_continuous f = (is_monotone f \<and> (\<forall>as. \<Squnion>\<^sub>f (f ` as) = f (\<Squnion>\<^sub>f as)))"

subsubsection \<open>While, continued\<close>

text \<open>We can now be a more precise about our fixed point - we want the _least_ fixed point of the 
loop. To see why, consider \<open>WHILE TRUE DO SKIP\<close>. Any denotation at all works - \<open>\<sigma> \<mapsto> \<sigma>\<close>, 
\<open>\<sigma> \<mapsto> (\<lambda>x. None)\<close>, \<open>\<sigma> \<mapsto> [x \<mapsto> 3, y \<mapsto> 17, z \<mapsto> (True, 5)]\<close>, whatever. But we don't want _any_ of 
those - we want the one that doesn't return any state at all for any input state, \<open>\<bottom>\<^sub>f\<close>, because the 
loop is non-terminating; and that is exactly what we have defined as the _least_ element, under 
\<open>\<sqsubseteq>\<^sub>f\<close>, of the set of possible \<open>state\<^sub>E \<rightharpoonup> state\<^sub>E\<close> denotations. To take another example, 
\<open>WHILE x \<noteq> 0 DO x := x - 1\<close> is slightly more defined - any fixed point _must_ set x to 0 if x was 
initially positive, and leave other variable unchanged. But if x was negative, any output state 
again works. We again want the least-defined of all these (slightly restricted) denotations; that 
is, \<open>\<sigma> \<mapsto> if \<sigma> x \<ge> 0 then \<langle> \<sigma>(x \<mapsto> 0) \<rangle> else \<bottom>\<close>. So we want the functional that produces the least
possible fixed point for any input.\<close>

text \<open>The domain theory work we've done means we can now define exactly the fixed point we want. The 
least fixed point of a \<open>(state\<^sub>V \<rightharpoonup> state\<^sub>V) \<Rightarrow> (state\<^sub>V \<rightharpoonup> state\<^sub>V)\<close> functional F is the exactly the 
join of all possible n-fold iterations of F over \<open>\<bottom>\<^sub>f\<close>.\<close>

definition lfp\<^sub>S :: "((state\<^sub>V \<rightharpoonup> state\<^sub>V) \<Rightarrow> (state\<^sub>V \<rightharpoonup> state\<^sub>V)) \<Rightarrow> state\<^sub>V \<rightharpoonup> state\<^sub>V" where
  "lfp\<^sub>S f \<equiv> \<Squnion>\<^sub>f { (f ^^ n) \<bottom>\<^sub>f | n. True }"

text \<open>Join is only meaningful over chains, so we need to prove that \<open>{ (f ^^ n) \<bottom>\<^sub>f | n. True }\<close> is a 
chain. Unfortunately, it isn't, at least not generally speaking. But monotonicity turns out to be 
exactly what we need: as long as f is monotone, then the n-fold iterations form a chain.\<close>

lemma iterate_is_chain [simp]: "is_monotone f \<Longrightarrow> is_chain (\<sqsubseteq>\<^sub>f) { (f ^^ n) \<bottom>\<^sub>f | n. True }"
proof (unfold is_chain_def)
  assume M: "is_monotone f"
  have "\<And>n m. (f ^^ n) \<bottom>\<^sub>f \<sqsubseteq>\<^sub>f (f ^^ m) \<bottom>\<^sub>f \<or> (f ^^ m) \<bottom>\<^sub>f \<sqsubseteq>\<^sub>f (f ^^ n) \<bottom>\<^sub>f" 
  proof -
    fix n m :: nat
    have "\<exists>k. n = m + k \<or> m = n + k" by presburger
    with M show "?thesis n m" by auto
  qed
  thus "\<forall>a \<in> {(f ^^ n) \<bottom>\<^sub>f | n. True}. \<forall>b \<in> {(f ^^ n) \<bottom>\<^sub>f | n. True}. a \<sqsubseteq>\<^sub>f b \<or> b \<sqsubseteq>\<^sub>f a" by auto
qed

text \<open>Continuity makes it possible to prove that the \<open>lfp\<^sub>S\<close> function really defines the least fixed 
point.\<close>

lemma lfp_is_fixed_point: "is_continuous f \<Longrightarrow> lfp\<^sub>S f = f (lfp\<^sub>S f)"
proof (unfold lfp\<^sub>S_def join_func_def is_continuous_def, rule)
  fix \<sigma>
  assume "is_monotone f \<and> (\<forall>as. (\<lambda>a. \<Squnion>\<^sub>p ((\<lambda>f. f a) ` f ` as)) = f (\<lambda>a. \<Squnion>\<^sub>p ((\<lambda>f. f a) ` as)))"
  hence F: "f (\<lambda>a. \<Squnion>\<^sub>p ((\<lambda>f. f a) ` range (\<lambda>n. (f ^^ n) \<bottom>\<^sub>f))) = 
    (\<lambda>a. \<Squnion>\<^sub>p ((\<lambda>f. f a) ` f ` range (\<lambda>n. (f ^^ n) \<bottom>\<^sub>f)))" by simp



  have "\<Squnion>\<^sub>p ((\<lambda>f. f \<sigma>) ` range (\<lambda>n. (f ^^ n) \<bottom>\<^sub>f)) = 
    \<Squnion>\<^sub>p ((\<lambda>f. f \<sigma>) ` f ` range (\<lambda>n. (f ^^ n) \<bottom>\<^sub>f))" by simp
  with F have "\<Squnion>\<^sub>p ((\<lambda>f. f \<sigma>) ` range (\<lambda>n. (f ^^ n) \<bottom>\<^sub>f)) = 
    f (\<lambda>a. \<Squnion>\<^sub>p ((\<lambda>f. f a) ` range (\<lambda>n. (f ^^ n) \<bottom>\<^sub>f))) \<sigma>" by simp
  thus "\<Squnion>\<^sub>p ((\<lambda>f. f \<sigma>) ` {(f ^^ n) \<bottom>\<^sub>f |n. True}) = 
    f (\<lambda>a. \<Squnion>\<^sub>p ((\<lambda>f. f a) ` {(f ^^ n) \<bottom>\<^sub>f |n. True})) \<sigma>" by (metis full_SetCompr_eq)
qed

lemma lfp_is_least_fixed_point: "is_continuous f \<Longrightarrow> g f = f (g f) \<Longrightarrow> lfp\<^sub>S f \<sqsubseteq>\<^sub>f g f"
  by simp

text \<open>And this, in turn, lets us define an unfolding of \<open>lfp\<^sub>S\<close> that's more useful for actual 
calculation.\<close>

lemma least_fixed_point_terminating [elim]: "is_monotone f \<Longrightarrow> (f ^^ n) \<bottom>\<^sub>f \<sigma> = \<langle> \<sigma>' \<rangle>\<^sub>S \<Longrightarrow> 
    lfp\<^sub>S f \<sigma> = \<langle> \<sigma>' \<rangle>\<^sub>S"
  by simp

lemma least_fixed_point_nonterminating [simp]: "is_monotone f \<Longrightarrow> \<forall>n. (f ^^ n) \<bottom>\<^sub>f \<sigma> = \<bottom>\<^sub>S \<Longrightarrow> 
    lfp\<^sub>S f \<sigma> = \<bottom>\<^sub>S"
  by simp

lemma least_fixed_point_abort [simp]: "is_monotone f \<Longrightarrow> f \<bottom>\<^sub>f \<sigma> = \<bottom>\<^sub>S \<Longrightarrow> lfp\<^sub>S f \<sigma> = \<bottom>\<^sub>S"
proof -
  assume S: "f \<bottom>\<^sub>f \<sigma> = \<bottom>\<^sub>S"
  have "\<forall>n. (f ^^ n) \<bottom>\<^sub>f \<sigma> = \<bottom>\<^sub>S" 
  proof 
    fix n 
    from S show "(f ^^ n) \<bottom>\<^sub>f \<sigma> = \<bottom>\<^sub>S" 
      by (induction n) (simp_all add: funpow_Suc_right bottom_fun_def del: funpow.simps(2))
  qed
  thus ?thesis by simp
qed

text \<open>Our denotational equations are now fully compositional.\<close>

primrec denote\<^sub>S :: "stmt\<^sub>S \<Rightarrow> state\<^sub>V \<rightharpoonup> state\<^sub>V" where
  "denote\<^sub>S (Assign\<^sub>S x e) \<sigma> = (case denote\<^sub>E e \<sigma> of 
    \<langle> \<nu> \<rangle>\<^sub>V \<Rightarrow> \<langle> \<sigma>(x := \<nu>) \<rangle>\<^sub>S
    | \<bottom>\<^sub>V \<Rightarrow> \<bottom>\<^sub>S)"
| "denote\<^sub>S Skip\<^sub>S \<sigma> = \<langle> \<sigma> \<rangle>\<^sub>S"
| "denote\<^sub>S (Seq\<^sub>S s\<^sub>1 s\<^sub>2) \<sigma> = (case denote\<^sub>S s\<^sub>1 \<sigma> of 
    \<langle> \<sigma>' \<rangle>\<^sub>S \<Rightarrow> denote\<^sub>S s\<^sub>2 \<sigma>'
    | \<bottom>\<^sub>S \<Rightarrow> \<bottom>\<^sub>S)"
| "denote\<^sub>S (IfThenElse\<^sub>S e s\<^sub>1 s\<^sub>2) \<sigma> = (case denote\<^sub>E e \<sigma> of 
    \<langle> Bool\<^sub>V b \<rangle>\<^sub>V \<Rightarrow> (if b then denote\<^sub>S s\<^sub>1 \<sigma> else denote\<^sub>S s\<^sub>2 \<sigma>)
    | _ \<Rightarrow> \<bottom>\<^sub>S)"
| "denote\<^sub>S (While\<^sub>S e s) \<sigma> = 
    lfp\<^sub>S (\<lambda>f \<sigma>'. case denote\<^sub>E e \<sigma>' of 
    \<langle> Bool\<^sub>V b \<rangle>\<^sub>V \<Rightarrow> if b then case denote\<^sub>S s \<sigma>' of
      \<langle> \<sigma>'' \<rangle>\<^sub>S \<Rightarrow> f \<sigma>''
      | \<bottom>\<^sub>S \<Rightarrow> \<bottom>\<^sub>S else \<langle> \<sigma>' \<rangle>\<^sub>S
    | _ \<Rightarrow> \<bottom>\<^sub>S) \<sigma>"

text \<open>We have a proof obligation now, though: we have to prove that the while-denotation functional 
really _is_ monotone and continuous, so that the least fixed point construction in the while case is 
valid.\<close>

theorem denote\<^sub>S_is_monotone [simp]: "is_monotone (\<lambda>f \<sigma>'. case denote\<^sub>E e \<sigma>' of 
    \<langle> Bool\<^sub>V b \<rangle>\<^sub>V \<Rightarrow> (case denote\<^sub>S s \<sigma>' of
      \<langle> \<sigma>'' \<rangle>\<^sub>S \<Rightarrow> f \<sigma>''
      | \<bottom>\<^sub>S \<Rightarrow> \<bottom>\<^sub>S)
    | _ \<Rightarrow> \<bottom>\<^sub>S)"
  by (auto simp add: is_monotone_def lte_func_def split: option.splits value\<^sub>V.splits)

theorem denote\<^sub>S_is_continuous [simp]: "is_continuous (\<lambda>f \<sigma>'. case denote\<^sub>E e \<sigma>' of 
    \<langle> Bool\<^sub>V b \<rangle>\<^sub>V \<Rightarrow> (case denote\<^sub>S s \<sigma>' of
      \<langle> \<sigma>'' \<rangle>\<^sub>S \<Rightarrow> f \<sigma>''
      | \<bottom>\<^sub>S \<Rightarrow> \<bottom>\<^sub>S)
    | _ \<Rightarrow> \<bottom>\<^sub>S)"
  by (auto simp add: is_continuous_def join_func_def join_partial_def image_iff 
      split: option.splits value\<^sub>V.splits)

text \<open>We can now show that our tiny example program from above has the intended semantics: 
\<open>"\<lbrakk> WHILE x \<noteq> 0 DO x := x - 1 \<rbrakk>\<^sub>S \<sigma> = \<langle> \<sigma>(x := 0) \<rangle>\<^sub>S, if \<sigma> x = Num\<^sub>V k and k \<ge> 0
                                    \<bottom>\<^sub>S, otherwise"\<close>.\<close>

abbreviation Neq\<^sub>E :: "expr\<^sub>E \<Rightarrow> expr\<^sub>E \<Rightarrow> expr\<^sub>E" where
  "Neq\<^sub>E e\<^sub>1 e\<^sub>2 \<equiv> IfThenElse\<^sub>E (Eq\<^sub>E e\<^sub>1 e\<^sub>2) (BoolConst\<^sub>E False) (BoolConst\<^sub>E True)"

lemma example_denotation_simp [simp]: "(\<lambda>f \<sigma>'. case (case (case \<sigma>' x of
           Num\<^sub>V k\<^sub>1 \<Rightarrow> (case denote\<^sub>E (NumConst\<^sub>E 0) \<sigma>' of
             \<langle> Num\<^sub>V k\<^sub>2 \<rangle>\<^sub>V \<Rightarrow> \<langle> Bool\<^sub>V (k\<^sub>1 = k\<^sub>2) \<rangle>\<^sub>V 
             | _ \<Rightarrow> \<bottom>\<^sub>V)
           | _ \<Rightarrow> \<bottom>\<^sub>V) of
        \<langle> Bool\<^sub>V b \<rangle>\<^sub>V \<Rightarrow>
            if b then denote\<^sub>E (BoolConst\<^sub>E False) \<sigma>' else denote\<^sub>E (BoolConst\<^sub>E True) \<sigma>'
        | _ \<Rightarrow> \<bottom>\<^sub>V) of
      \<langle> Bool\<^sub>V b \<rangle>\<^sub>V \<Rightarrow>
        if b then case denote\<^sub>S (Assign\<^sub>S x (Plus\<^sub>E (Var\<^sub>E x) (NumConst\<^sub>E (- 1)))) \<sigma>' of 
          \<bottom>\<^sub>S \<Rightarrow> \<bottom>\<^sub>S
          | \<langle> \<sigma>'' \<rangle>\<^sub>S \<Rightarrow> f \<sigma>''
        else \<langle> \<sigma>' \<rangle>\<^sub>S
      | _ \<Rightarrow> \<bottom>\<^sub>S) = (\<lambda>f \<sigma>'. case \<sigma>' x of 
    Num\<^sub>V k \<Rightarrow> if k = 0 then \<langle> \<sigma>' \<rangle>\<^sub>S else f (\<sigma>'(x := Num\<^sub>V (k - 1))) 
    | _ \<Rightarrow> \<bottom>\<^sub>S)"
  by rule (auto split: value\<^sub>V.splits)

lemma while_language_example: 
  "denote\<^sub>S (While\<^sub>S (Neq\<^sub>E (Var\<^sub>E x) (NumConst\<^sub>E 0)) (Assign\<^sub>S x (Plus\<^sub>E (Var\<^sub>E x) (NumConst\<^sub>E (-1))))) \<sigma> =
    (case \<sigma> x of Num\<^sub>V k \<Rightarrow> if k \<ge> 0 then \<langle> \<sigma>(x := Num\<^sub>V 0) \<rangle>\<^sub>S else \<bottom>\<^sub>S | _ \<Rightarrow> \<bottom>\<^sub>S)"
proof -
  let ?f = "\<lambda>f \<sigma>'. case \<sigma>' x of 
    Num\<^sub>V k \<Rightarrow> if k = 0 then \<langle> \<sigma>' \<rangle>\<^sub>S else f (\<sigma>'(x := Num\<^sub>V (k - 1))) 
    | _ \<Rightarrow> \<bottom>\<^sub>S"
  have M: "is_monotone ?f" by (auto simp add: is_monotone_def lte_func_def split: value\<^sub>V.splits)
  thus ?thesis 
  proof (cases "\<sigma> x")
    case (Num\<^sub>V k)
    with M show ?thesis
    proof (cases "0 \<le> k")
      case True
      with Num\<^sub>V have "(?f ^^ Suc (nat k)) \<bottom>\<^sub>f \<sigma> = \<langle> \<sigma>(x := Num\<^sub>V 0) \<rangle>\<^sub>S" 
      proof (induction "nat k" arbitrary: \<sigma> k)
        case (Suc m)
        from True Suc have A: "m = nat (k - 1)" by simp
        have B: "(\<sigma>(x := Num\<^sub>V (k - 1))) x = Num\<^sub>V (k - 1)" by simp
        from True Suc have "0 \<le> (k - 1)" by simp
        with Suc A B have C: "(?f ^^ Suc (nat (k - 1))) \<bottom>\<^sub>f (\<sigma>(x := Num\<^sub>V (k - 1))) = 
          \<langle> \<sigma>(x := Num\<^sub>V (k - 1), x := Num\<^sub>V 0) \<rangle>\<^sub>S" by blast
        from True Suc have "Suc (nat (k - 1)) = nat k" by simp
        with Num\<^sub>V Suc C show ?case by auto
      qed auto
      with M Num\<^sub>V True show ?thesis using least_fixed_point_terminating by fastforce
    qed (simp_all add: bottom_fun_def)
  qed simp_all
qed

text \<open>The proof isn't so bad: we have to explicitly find the termination variant, of course - in our 
case, \<open>\<sigma> x + 1\<close> - and we have to re-prove monotonicity for our specific functional, but the rest is 
just computation Isabelle can do for us.\<close>

end