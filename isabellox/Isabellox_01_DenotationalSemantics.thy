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
statements, and first-class functions, so some of the effort will able to be reused in the full 
language semantics. We will, however, subscript all our definitions with E, S, or \<Lambda>, to avoid
polluting the theory namespace.\<close>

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

datatype value\<^sub>E = NumV\<^sub>E int | BoolV\<^sub>E bool | PairV\<^sub>E value\<^sub>E value\<^sub>E

text \<open>In defining our semantic equations, We have the slight complication of determining what, say, 
\<open>Fst\<^sub>E (NumConst\<^sub>E 0)\<close> means; in most languages this would produce an error of some sort. In 
denotational semantics we represent that error by an extra sort of value, usually written \<bottom> (and 
pronounced "bottom", not "error"). In our full semantics we will make a whole separate error domain 
to cover all the different sorts of errors we can get (since they produce observable different 
messages); for now, we simply represent the possibility of errors through a single extra constructor 
added to the domain (and some pretty syntax).\<close>

datatype 'a partial = Defined (extract_val: 'a) ("\<langle> _ \<rangle>") | Undefined ("\<bottom>")

text \<open>We also need a state (traditionally written \<sigma>, for state) to tell us the values of variables. 
Since this never changes in evaluation of the expression, we can just pass it down directly to each 
subexpression. We write values as \<nu> (a Greek "nu", but resembling a v for value). For brevity, we 
also define some syntax for partial functions.\<close>

type_synonym ('a, 'b) partial_fun = "'a \<Rightarrow> 'b partial" (infixr "\<hookrightarrow>" 0) 

type_synonym state\<^sub>E = "string \<hookrightarrow> value\<^sub>E"

text \<open>Now, the domain equations themselves.\<close>

primrec denote\<^sub>E :: "expr\<^sub>E \<Rightarrow> state\<^sub>E \<hookrightarrow> value\<^sub>E" where
  "denote\<^sub>E (NumConst\<^sub>E k) \<sigma> = \<langle> NumV\<^sub>E k \<rangle>"
| "denote\<^sub>E (Plus\<^sub>E e\<^sub>1 e\<^sub>2) \<sigma> = (case denote\<^sub>E e\<^sub>1 \<sigma> of
    \<langle> NumV\<^sub>E k\<^sub>1 \<rangle> \<Rightarrow> (case denote\<^sub>E e\<^sub>2 \<sigma> of
      \<langle> NumV\<^sub>E k\<^sub>2 \<rangle> \<Rightarrow> \<langle> NumV\<^sub>E (k\<^sub>1 + k\<^sub>2) \<rangle>
      | _ \<Rightarrow> \<bottom>)
    | _ \<Rightarrow> \<bottom>)"
| "denote\<^sub>E (Eq\<^sub>E e\<^sub>1 e\<^sub>2) \<sigma> = (case denote\<^sub>E e\<^sub>1 \<sigma> of
    \<langle> NumV\<^sub>E k\<^sub>1 \<rangle> \<Rightarrow> (case denote\<^sub>E e\<^sub>2 \<sigma> of
      \<langle> NumV\<^sub>E k\<^sub>2 \<rangle> \<Rightarrow> \<langle> BoolV\<^sub>E (k\<^sub>1 = k\<^sub>2) \<rangle>
      | _ \<Rightarrow> \<bottom>)
    | _ \<Rightarrow> \<bottom>)"
| "denote\<^sub>E (BoolConst\<^sub>E b) \<sigma> = \<langle> BoolV\<^sub>E b \<rangle>"
| "denote\<^sub>E (IfThenElse\<^sub>E e\<^sub>1 e\<^sub>2 e\<^sub>3) \<sigma> = (case denote\<^sub>E e\<^sub>1 \<sigma> of
    \<langle> BoolV\<^sub>E b \<rangle> \<Rightarrow> if b then denote\<^sub>E e\<^sub>2 \<sigma> else denote\<^sub>E e\<^sub>3 \<sigma>
    | _ \<Rightarrow> \<bottom>)"
| "denote\<^sub>E (Pair\<^sub>E e\<^sub>1 e\<^sub>2) \<sigma> = (case denote\<^sub>E e\<^sub>1 \<sigma> of
    \<langle> \<nu>\<^sub>1 \<rangle> \<Rightarrow> (case denote\<^sub>E e\<^sub>2 \<sigma> of
      \<langle> \<nu>\<^sub>2 \<rangle> \<Rightarrow> \<langle> PairV\<^sub>E \<nu>\<^sub>1 \<nu>\<^sub>2 \<rangle>
      | \<bottom> \<Rightarrow> \<bottom>)
    | \<bottom> \<Rightarrow> \<bottom>)"
| "denote\<^sub>E (Fst\<^sub>E e) \<sigma> = (case denote\<^sub>E e \<sigma> of
    \<langle> PairV\<^sub>E \<nu>\<^sub>1 \<nu>\<^sub>2 \<rangle> \<Rightarrow> \<langle> \<nu>\<^sub>1 \<rangle>
    | \<bottom> \<Rightarrow> \<bottom>)"
| "denote\<^sub>E (Snd\<^sub>E e) \<sigma> = (case denote\<^sub>E e \<sigma> of
    \<langle> PairV\<^sub>E \<nu>\<^sub>1 \<nu>\<^sub>2 \<rangle> \<Rightarrow> \<langle> \<nu>\<^sub>2 \<rangle>
    | \<bottom> \<Rightarrow> \<bottom>)"
| "denote\<^sub>E (Var\<^sub>E x) \<sigma> = \<sigma> x"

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

text \<open>We don't need a new base value domain for statements - our expression domain will do just 
fine - but the meaning of a statement isn't a \<open>value\<^sub>E\<close>. Rather, a statement takes a state and then 
produces a new state, updated by the process of running the statement on it. So our \<open>denote\<^sub>S\<close> 
function might be expected to have type \<open>stmt\<^sub>S \<Rightarrow> state\<^sub>E \<hookrightarrow> state\<^sub>E\<close>, with errors in 
expressions (or non-booleans in statement conditionals) being represented by \<bottom>. If we recall that 
\<open>state\<^sub>E\<close> is, itself, a function from strings to \<open>value\<^sub>E partial\<close>s, then the denotation of a statement 
is a function from functions to functions: a _higher-order_ function or sometimes (for brevity) a 
"functional". Higher-order functions will be used throughout our denotational semantics and, indeed, 
the Lox source language: we will mostly reserve the word "functional" for describing higher-order 
function _domains_ specifically.\<close>

text \<open>We push ahead with our "interpreter-style" denotation for statements.\<close>

text \<open>\<open>primrec denote\<^sub>S :: stmt\<^sub>S \<Rightarrow> state\<^sub>E \<hookrightarrow> state\<^sub>E where
  denote\<^sub>S (Assign\<^sub>S x e) \<sigma> = (case denote\<^sub>E e \<sigma> of 
    \<langle> \<nu> \<rangle> \<Rightarrow> \<langle> \<sigma>(x \<mapsto> \<nu>) \<rangle>
    | \<bottom> \<Rightarrow> \<bottom>)
| denote\<^sub>S Skip\<^sub>S \<sigma> = \<langle> \<sigma> \<rangle>
| denote\<^sub>S (Seq\<^sub>S s\<^sub>1 s\<^sub>2) \<sigma> = (case denote\<^sub>S s\<^sub>1 \<sigma> of 
    \<langle> \<sigma>' \<rangle> \<Rightarrow> denote\<^sub>S s\<^sub>2 \<sigma>'
    | \<bottom> \<Rightarrow> \<bottom>)
| denote\<^sub>S (IfThenElse\<^sub>S e s\<^sub>1 s\<^sub>2) \<sigma> = (case denote\<^sub>E e \<sigma> of 
    \<langle> BoolV\<^sub>E b \<rangle> \<Rightarrow> if b then denote\<^sub>S s\<^sub>1 \<sigma> else denote\<^sub>S s\<^sub>2 \<sigma>
    | _ \<Rightarrow> \<bottom>)
| denote\<^sub>S (While\<^sub>S e s) \<sigma> = (case denote\<^sub>E e \<sigma> of 
    \<langle> BoolV\<^sub>E b \<rangle> \<Rightarrow> (case denote\<^sub>S s \<sigma> of
      \<langle> \<sigma>' \<rangle> \<Rightarrow> denote\<^sub>S (While\<^sub>S e s) \<sigma>
      | \<bottom> \<Rightarrow> \<bottom>)
    | _ \<Rightarrow> \<bottom>)\<close>\<close>

text \<open>Our "interpreter-style" definition works just fine for four out of the five cases. 
Unfortunately, the final equation, for \<open>While\<^sub>S\<close>, isn't compositional: \<open>denote\<^sub>S (While\<^sub>S e s)\<close> isn't 
defined purely in terms of \<open>denote\<^sub>E e\<close> and \<open>denote\<^sub>S s\<close>; it is also defined in terms of 
\<open>denote\<^sub>S (While\<^sub>S e s)\<close> itself. The "obvious" equation for \<open>While\<^sub>S\<close> is non-compositional, which is 
where compositionality starts to become a challenge. Isabelle won't even accept this definition; the
potentially unbounded recursion would make its logic inconsistent, so it throws an error ("Could not 
find lexicographic termination order"). Building a Turing-complete interpreter in Isabelle requires 
either an explicit termination bound or more advanced, non-executable features like \<open>inductive\<close> 
relation definitions.\<close>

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
    \<langle> BoolV\<^sub>E b \<rangle> \<Rightarrow> (if b then (case \<lbrakk> s \<rbrakk>\<^sub>S \<sigma> of 
      \<langle> \<sigma>' \<rangle> \<Rightarrow> \<lbrakk> WHILE e DO s \<rbrakk>\<^sub>S \<sigma>'
    | \<bottom> \<Rightarrow> \<bottom>) else \<langle> \<sigma> \<rangle>)
  | _ \<Rightarrow> \<bottom>)\<close>\<close>
text \<open>If we can somehow "solve for \<open>\<lbrakk> WHILE e DO s \<rbrakk>\<^sub>S\<close>" in terms of the single-step unfolding, 
\<open>(case \<lbrakk> e \<rbrakk>\<^sub>E \<sigma> of Some (BoolV\<^sub>E b) \<Rightarrow> (if b then \<lbrakk> s \<rbrakk>\<^sub>S \<sigma> else Some \<sigma>) | None \<Rightarrow> None)\<close>, we can 
compositionally denote while statements. The trick is recognizing that any given terminating run of 
the loop will only go through it a finite number of times before making \<open>\<lbrakk> e \<rbrakk>\<^sub>E \<sigma>\<close> false, after which 
the single-step unfolding can't change the state anymore, even if we apply it more times. So the 
loop is a fixed point of the single-step unfolding. But defining precisely what we mean by "fixed 
point" will take a bit more work.\<close>

text \<open>We begin by formalizing the idea of one value being at least as defined as another*. 
Specifically, \<bottom> is less defined than any \<langle> \<nu> \<rangle>, but with two distinct defined values neither is more 
or less defined than the other. (In domain theory this is referred to as a "flat" domain, because 
there is no interesting structure to the underlying values.)\<close>

text \<open>*One of Isabelle's marquee uses being programming language semantics, everything we will do 
here is already formalized in the standard library. We do it ourselves anyways for tutorial 
purposes.\<close>

fun lte_partial :: "'a partial \<Rightarrow> 'a partial \<Rightarrow> bool" (infix "\<sqsubseteq>\<^sub>p" 50) where
  "\<bottom> \<sqsubseteq>\<^sub>p \<nu>\<^sub>2 = True"
| "\<langle> \<nu>\<^sub>1 \<rangle> \<sqsubseteq>\<^sub>p \<bottom> = False"
| "\<langle> \<nu>\<^sub>1 \<rangle> \<sqsubseteq>\<^sub>p \<langle> \<nu>\<^sub>2 \<rangle> = (\<nu>\<^sub>1 = \<nu>\<^sub>2)"

lemma value_below_bottom [simp]: "\<nu> \<sqsubseteq>\<^sub>p \<bottom> = (\<nu> = \<bottom>)"
  by (induction \<nu>) simp_all

text \<open>This ordering is a _partial_ order: that is, the relation is reflexive, transitive, and 
antisymmetric, as proven below. Most regular orderings you may have encountered (\<le> on numbers, for 
instance) have these properties and so are also partial orders. \<le> is also a _total_ ordering, where 
any two members are either equal, or one is greater than the other. Our ordering is not: for 
instance, we treat the values \<open>\<langle> 3 \<rangle>\<close> and \<open>\<langle> 5 \<rangle>\<close> as simply incomparable, because their defined 
values are different.\<close>

lemma lte_partial_reflexive [simp]: "\<nu> \<sqsubseteq>\<^sub>p \<nu>"
  by (induction \<nu>) simp_all

lemma lte_partial_antisymmetric [dest, consumes 2]: "\<nu>\<^sub>1 \<sqsubseteq>\<^sub>p \<nu>\<^sub>2 \<Longrightarrow> \<nu>\<^sub>2 \<sqsubseteq>\<^sub>p \<nu>\<^sub>1 \<Longrightarrow> \<nu>\<^sub>1 = \<nu>\<^sub>2"
  by (induction \<nu>\<^sub>1 \<nu>\<^sub>2 rule: lte_partial.induct) simp_all

lemma lte_partial_transitive [elim]: "\<nu>\<^sub>1 \<sqsubseteq>\<^sub>p \<nu>\<^sub>2 \<Longrightarrow> \<nu>\<^sub>2 \<sqsubseteq>\<^sub>p \<nu>\<^sub>3 \<Longrightarrow> \<nu>\<^sub>1 \<sqsubseteq>\<^sub>p \<nu>\<^sub>3"
  by (induction \<nu>\<^sub>1 \<nu>\<^sub>2 rule: lte_partial.induct) simp_all

text \<open>We then extend the definedness ordering to partial functions. A function g is at least as 
defined as a function f in exactly the case that for each possible input, g's output is at least as 
defined as f's. We define the ordering generically over any 'a and 'b because we will make use of it 
both on \<open>state\<^sub>E\<close>s and \<open>state\<^sub>E \<Rightarrow> state\<^sub>E partial\<close> denotations.\<close>

definition lte_func :: "('a \<hookrightarrow> 'b) \<Rightarrow> ('a \<hookrightarrow> 'b) \<Rightarrow> bool" (infix "\<sqsubseteq>\<^sub>f" 50) where
  "f \<sqsubseteq>\<^sub>f g \<equiv> (\<forall>a. f a \<sqsubseteq>\<^sub>p g a)"

text \<open>This ordering is also a partial order: the properties carry over nicely from the underlying 
values.\<close>

lemma lte_func_reflexive [simp]: "f \<sqsubseteq>\<^sub>f f"
  by (simp add: lte_func_def)

lemma lte_func_antisymmetric [dest, consumes 2]: "f \<sqsubseteq>\<^sub>f g \<Longrightarrow> g \<sqsubseteq>\<^sub>f f \<Longrightarrow> f = g"
  by (auto simp add: lte_func_def)

lemma lte_func_transitive [elim]: "f \<sqsubseteq>\<^sub>f g \<Longrightarrow> g \<sqsubseteq>\<^sub>f h \<Longrightarrow> f \<sqsubseteq>\<^sub>f h"
  by (simp add: lte_func_def) fastforce

text \<open>Our ordering has a unique least element, \<open>\<bottom>\<^sub>f\<close>, which is simply the function undefined 
everywhere. (Any partial order that has _a_ least element has a _unique_ least element, in fact; we
shall not prove that in its full generality here.)\<close>

definition bottom_fun :: "'a \<hookrightarrow> 'b" ("\<bottom>\<^sub>f") where
  "\<bottom>\<^sub>f \<equiv> (\<lambda>a. \<bottom>)"

lemma bottom_is_least_element [simp]: "\<bottom>\<^sub>f \<sqsubseteq>\<^sub>f f"
  by (simp add: bottom_fun_def lte_func_def)

lemma bottom_is_unique [simp]: "(\<forall>g. f \<sqsubseteq>\<^sub>f g) \<Longrightarrow> f = \<bottom>\<^sub>f"
  by (simp add: bottom_fun_def lte_func_def) force

text \<open>We can now be a little more precise about our fixed point - we want the _least_ fixed point of 
the loop. To see why, consider \<open>WHILE TRUE DO SKIP\<close>. Any functional at all works - \<open>\<sigma> \<mapsto> \<sigma>\<close>, 
\<open>\<sigma> \<mapsto> (\<lambda>x. None)\<close>, \<open>\<sigma> \<mapsto> [x \<mapsto> 3, y \<mapsto> 17, z \<mapsto> (True, 5)]\<close>, whatever. But we don't want _any_ of 
those - we want the one that doesn't return any state at all for any input state, \<open>\<bottom>\<^sub>f\<close>, because the 
loop is non-terminating; and that is exactly what we have defined as the _least_ element, under 
\<open>\<sqsubseteq>\<^sub>f\<close>, of the set of possible \<open>state\<^sub>E \<rightharpoonup> state\<^sub>E\<close> functionals. To take another example, 
\<open>WHILE x \<noteq> 0 DO x := x - 1\<close> is slightly more defined - any fixed point _must_ set x to 0 if x was 
initially positive. But if x was negative, any output state works. We again want the least-defined 
of all these (slightly restricted) functionals; that is, 
\<open>\<sigma> \<mapsto> if \<sigma> x \<ge> 0 then \<langle> \<sigma>(x \<mapsto> 0) \<rangle> else \<bottom>\<close>.\<close>

text \<open>We now define the join of two partial functions: the least-defined function that is more 
defined than either of them. This is itself a partial operation, because (for instance) 
\<open>\<sigma> \<mapsto> \<sigma>(x \<mapsto> 3)\<close> and \<open>\<sigma> \<mapsto> \<sigma>(x \<mapsto> True)\<close> are incomparable; the two must agree on all 
mutually-defined inputs to have a join.\<close>

definition join_func :: "('a \<hookrightarrow> 'b) \<Rightarrow> ('a \<hookrightarrow> 'b) \<hookrightarrow> ('a \<hookrightarrow> 'b)" (infix "\<squnion>\<^sub>f" 60) where
  "f \<squnion>\<^sub>f g \<equiv> (
    if \<forall>a. f a \<sqsubseteq>\<^sub>p g a \<or> g a \<sqsubseteq>\<^sub>p f a 
    then \<langle> \<lambda>a. case f a of \<langle> \<nu> \<rangle> \<Rightarrow> \<langle> \<nu> \<rangle> | \<bottom> \<Rightarrow> g a \<rangle> 
    else \<bottom>)"

lemma join_is_join [simp]: "f \<squnion>\<^sub>f g = \<langle> h \<rangle> \<Longrightarrow> f \<sqsubseteq>\<^sub>f h \<and> g \<sqsubseteq>\<^sub>f h"
  by (auto simp add: join_func_def lte_func_def map_add_def split: if_splits partial.splits) 
     (metis lte_partial.simps(1) lte_partial.simps(3) partial.exhaust)

lemma join_is_least_join [simp]: "f \<squnion>\<^sub>f g = \<langle> h \<rangle> \<Longrightarrow> f \<sqsubseteq>\<^sub>f k \<Longrightarrow> g \<sqsubseteq>\<^sub>f k \<Longrightarrow> h \<sqsubseteq>\<^sub>f k"
  by (auto simp add: join_func_def lte_func_def split: if_splits partial.splits) metis

text \<open>We can extend this binary join to a join over _sets_ of functions. If, for every possible 
input a, there is some output b, so that every f in the set either is undefined on a or has output b 
for a - that is, the fs may have different defined inputs but any two agree on any commonly-defined 
inputs - then the join exists and is the same as the union of all the function graphs.\<close>

definition join_set_func :: "('a \<hookrightarrow> 'b) set \<hookrightarrow> ('a \<hookrightarrow> 'b)" ("\<Squnion>\<^sub>f") where
  "\<Squnion>\<^sub>f fs \<equiv> (
    if \<forall>a. \<exists>b. \<forall>f \<in> fs. f a \<sqsubseteq>\<^sub>p b
    then \<langle> \<lambda>a. if \<exists>f b. f \<in> fs \<and> f a = \<langle> b \<rangle> then \<langle> SOME b. \<exists>f \<in> fs. f a = \<langle> b \<rangle> \<rangle> else \<bottom> \<rangle>
    else \<bottom>)"

lemma join_set_is_join [simp]: "\<Squnion>\<^sub>f fs = \<langle> f \<rangle> \<Longrightarrow> \<forall>g \<in> fs. g \<sqsubseteq>\<^sub>f f"
  by simp

lemma join_set_is_least_join [simp]: "\<Squnion>\<^sub>f fs = \<langle> f \<rangle> \<Longrightarrow> \<forall>g \<in> fs. g \<sqsubseteq>\<^sub>f h \<Longrightarrow> f \<sqsubseteq>\<^sub>f h"
  by simp

definition join_set_func' :: "('a \<hookrightarrow> 'b) partial set \<hookrightarrow> ('a \<hookrightarrow> 'b)" ("\<Squnion>\<^sub>f\<^sub>p") where
  "\<Squnion>\<^sub>f\<^sub>p fs \<equiv> \<Squnion>\<^sub>f (extract_val ` (fs - {\<bottom>}))"

text \<open>The n-fold iteration of a partial functional is just the functional applied n times, aborting 
on \<bottom>.\<close>

primrec iterate :: "('a \<hookrightarrow> 'a) \<Rightarrow> nat \<Rightarrow> 'a \<hookrightarrow> 'a" where
  "iterate f 0 a = \<langle> a \<rangle>"
| "iterate f (Suc n) a = (case f a of
    \<langle> b \<rangle> \<Rightarrow> iterate f n b
    | \<bottom> \<Rightarrow> \<bottom>)"

text \<open>We need one more property of functionals: monotonicity. This means that, if one input is more
defined than another, than the output must also be more defined.\<close>

definition monotone :: "(('a \<hookrightarrow> 'b) \<hookrightarrow> ('a \<hookrightarrow> 'b)) \<Rightarrow> bool" where
  "monotone f \<equiv> (\<forall>g h. g \<sqsubseteq>\<^sub>f h \<longrightarrow> (case f g of \<bottom> \<Rightarrow> True | \<langle> k \<rangle> \<Rightarrow> \<exists>m. f h = \<langle> m \<rangle> \<and> k \<sqsubseteq>\<^sub>f m))"

text \<open>The key property about monotonicity is that, if the functional f is monotone, than the set of 
n-fold iterations of f on \<open>\<bottom>\<^sub>f\<close> has a join. Because f is monotone, if \<open>f\<^sup>n \<bottom>\<^sub>f a = \<langle> b \<rangle>\<close> for any a, 
n, and b, it will remain b for all m > n too, so the join is well-defined.\<close>

theorem monotone_functional_has_join [simp]: "monotone f \<Longrightarrow> 
    \<exists>f'. \<Squnion>\<^sub>f\<^sub>p { iterate f n \<bottom>\<^sub>f | n. True } = \<langle> f' \<rangle>"
  by simp

text \<open>With these utilities we can now define the fixed point we want. The least fixed point of a 
monotone \<open>state\<^sub>E \<hookrightarrow> state\<^sub>E\<close> functional f is the exactly the join of all possible n-fold iterations 
of f over \<open>\<bottom>\<^sub>f\<close>.\<close>

definition lfp\<^sub>S :: "(state\<^sub>E \<hookrightarrow> state\<^sub>E) \<Rightarrow> state\<^sub>E \<hookrightarrow> state\<^sub>E" where
  "lfp\<^sub>S f \<equiv> extract_val (\<Squnion>\<^sub>f\<^sub>p { iterate f n \<bottom>\<^sub>f | n. True })"

primrec denote\<^sub>S :: "stmt\<^sub>S \<Rightarrow> state\<^sub>E \<hookrightarrow> state\<^sub>E" where
  "denote\<^sub>S (Assign\<^sub>S x e) \<sigma> = (case denote\<^sub>E e \<sigma> of 
      Some \<nu> \<Rightarrow> Some (\<sigma>(x \<mapsto> \<nu>))
    | None \<Rightarrow> None)"
| "denote\<^sub>S Skip\<^sub>S \<sigma> = Some \<sigma>"
| "denote\<^sub>S (Seq\<^sub>S s\<^sub>1 s\<^sub>2) \<sigma> = (case denote\<^sub>S s\<^sub>1 \<sigma> of 
      Some \<sigma>' \<Rightarrow> denote\<^sub>S s\<^sub>2 \<sigma>'
    | None \<Rightarrow> None)"
| "denote\<^sub>S (IfThenElse\<^sub>S e s\<^sub>1 s\<^sub>2) \<sigma> = (case denote\<^sub>E e \<sigma> of 
      Some (BoolV\<^sub>E b) \<Rightarrow> (if b then denote\<^sub>S s\<^sub>1 \<sigma> else denote\<^sub>S s\<^sub>2 \<sigma>)
    | None \<Rightarrow> None)"
| "denote\<^sub>S (While\<^sub>S e s) \<sigma> = 
    lfp\<^sub>S (\<lambda>\<sigma>'. case denote\<^sub>E e \<sigma>' of Some (BoolV\<^sub>E b) \<Rightarrow> denote\<^sub>S s \<sigma>' | _ \<Rightarrow> None) \<sigma>"

text \<open>We can now show that our tiny example program from above has the intended semantics.\<close>

lemma while_language_example: 
  "denote\<^sub>S (While\<^sub>S (Eq\<^sub>E (Var\<^sub>E x) (NumConst\<^sub>E 0)) (Assign\<^sub>S x (Plus\<^sub>E (Var\<^sub>E x) (NumConst\<^sub>E (-1))))) \<sigma> =
    (case \<sigma> x of NumV\<^sub>E k \<Rightarrow> if k \<ge> 0 then \<langle> \<sigma>(x \<mapsto> 0) \<rangle> else \<bottom> | _ \<Rightarrow> \<bottom>)"
  by simp

end