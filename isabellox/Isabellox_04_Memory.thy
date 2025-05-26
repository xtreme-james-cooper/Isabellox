theory Isabellox_04_Memory
  imports Isabellox_03_Errors
begin

section \<open>Memory\<close>

text \<open>We need one significant abstraction before we can define the semantics for the language. Lox 
is an imperative language, with variables that can change their value over the course of execution, 
and objects assigned and passed as arguments with by-reference semantics. Thus, when we build our 
semantics for Lox, we will need not just an environment mapping names to values, like a 
purely-functional language might have, but two separate parts: an environment mapping names to 
addresses, and a memory, a map from addresses to values. The environment can (and will) be 
represented just by a simple function; the memory has some fairly sophisticated behaviours attached
and needs a proper definition, which we now provide.\<close>

text \<open>Addresses are just \<open>nat\<close>s. A memory consists of a heap marker, showing the point above which 
new addresses can be allocated, and a map from addresses to data values or pointers. Similar to the 
implementation-level use of pointers in Java or Python - or Lox - the user of the memory does not 
need to be aware of the existence of the latter. Our memory \<open>lookup\<close> operation will automatically 
follow the pointers down to the root value. But they _will_ be necessary for implementing the 
behaviour of Lox object instances, which have a persistent, by-reference, identity.\<close>

text \<open>Incidentally, we'll introduce our notation here: following the traditional notation 
for denotational semantics, memories are represented by \<sigma>, addresses by \<alpha>, environments by \<rho>, 
outputs by \<omega>, and errors by \<epsilon>. Values and full evaluation states have not been defined yet, but they 
will be represented by \<nu> and \<Sigma> respectively.\<close>

datatype addr = Addr nat

type_synonym env = "string \<rightharpoonup> addr"

datatype 'v memory = Mem nat "addr \<Rightarrow> 'v + addr"

definition empty_mem :: "'v memory" where
  "empty_mem \<equiv> Mem 0 (\<lambda>x. undefined)"

text \<open>We provide the three basic memory operations: allocate a new value into the memory, returning 
the allocated address and an updated memory; update the value associated with a particular address 
and again return the altered memory; and lookup the value at an address. The first two are quite 
simple.\<close>

primrec alloc :: "'v memory \<Rightarrow> 'v \<Rightarrow> addr \<times> 'v memory" where
  "alloc (Mem hm mem) \<nu> = (Addr hm, Mem (Suc hm) (mem(Addr hm := Inl \<nu>)))"

primrec update :: "'v memory \<Rightarrow> addr \<Rightarrow> 'v \<Rightarrow> 'v memory" where
  "update (Mem hm mem) \<alpha> \<nu> = Mem hm (mem(\<alpha> := Inl \<nu>))"

text \<open>The existence of pointers makes \<open>lookup\<close> nontrivial. We must chase the pointers down to the 
root value; but in general this process may not ever ever end. (Consider the memory 
\<open>Mem 2 [0 \<mapsto> Inr (Addr 1), 1 \<mapsto> Inr (Addr 0)]\<close>, for instance.) Rather, we must make sure that we 
have constructed our memories so that the process terminates automatically. Fortunately, since the 
Lox language provides no way for a program to manipulate the underlying pointers directly, we can 
arrange so that no pointer _ever_ points to another pointer, giving us a trivial proof of 
termination.\<close>

primrec lookup :: "'v memory \<Rightarrow> addr \<Rightarrow> 'v" where
  "lookup (Mem hm mem) \<alpha> = (case mem \<alpha> of
      Inl \<nu> \<Rightarrow> \<nu>
    | Inr \<alpha>' \<Rightarrow> projl (mem \<alpha>'))"

text \<open>This does impose a new obligation on us, though: we must now ensure that memory-validity is 
preserved by all operations. (We also take the opportunity to ensure that no pointer ever points 
out of allocated memory.)\<close>

primrec valid_pointer' :: "nat \<Rightarrow> addr \<Rightarrow> bool" where
  "valid_pointer' hm (Addr a) = (a < hm)"

primrec valid_pointer :: "'v memory \<Rightarrow> addr \<Rightarrow> bool" where
  "valid_pointer (Mem hm mem) \<alpha> = valid_pointer' hm \<alpha>"

primrec points_to_value :: "'v memory \<Rightarrow> addr \<Rightarrow> bool" where
  "points_to_value (Mem hm mem) \<alpha> = (valid_pointer' hm \<alpha> \<and> isl (mem \<alpha>))"

primrec valid_memory :: "'v memory \<Rightarrow> bool" where
  "valid_memory (Mem hm mem) = (\<forall>\<alpha>. valid_pointer' hm \<alpha> \<longrightarrow> (case mem \<alpha> of
      Inl \<nu> \<Rightarrow> True
    | Inr \<alpha>' \<Rightarrow> valid_pointer' hm \<alpha>' \<and> isl (mem \<alpha>')))"

lemma valid_pointer'_empty [simp]: "valid_pointer' 0 \<alpha> = False"
  by (induction \<alpha>) simp_all

lemma valid_pointer'_alloc [simp]: "valid_pointer' (Suc hm) \<alpha> = (\<alpha> = Addr hm \<or> valid_pointer' hm \<alpha>)"
  by (induction \<alpha>) auto

lemma empty_mem_valid [simp]: "valid_memory empty_mem"
  by (simp add: empty_mem_def)

lemma pointer_to_extended_memory [simp]: "valid_pointer' hm \<alpha> \<Longrightarrow> valid_pointer' (Suc hm) \<alpha>"
  by (induction \<alpha>) simp_all

lemma alloc_valid [simp]: "alloc \<sigma> \<nu> = (\<alpha>, \<sigma>') \<Longrightarrow> valid_memory \<sigma> \<Longrightarrow> valid_memory \<sigma>'"
  by (induction \<sigma>) (auto split: sum.splits)

lemma alloc_valid_pointer [simp]: "alloc \<sigma> \<nu> = (\<alpha>, \<sigma>') \<Longrightarrow> valid_pointer \<sigma>' \<alpha>"
  by (induction \<sigma>) (auto split: sum.splits)

lemma update_valid [simp]: "valid_memory \<sigma> \<Longrightarrow> valid_pointer \<sigma> \<alpha> \<Longrightarrow> valid_memory (update \<sigma> \<alpha> \<nu>)"
  by (induction \<sigma>) (simp_all split: sum.splits addr.splits)

text \<open>We're not quite done: we need a function that tells us what the next address allocated will 
be, for use in allocating reference types that know their own location, and a way of allocating a 
pointer, for passing by-reference types.\<close>

primrec next_addr :: "'v memory \<Rightarrow> addr" where
  "next_addr (Mem hm mem) = Addr hm"

lemma next_addr_valid_pointer [elim]: "alloc \<sigma> f = (\<alpha>, \<sigma>') \<Longrightarrow> next_addr \<sigma> = \<alpha>"
  by (induction \<sigma>) (auto split: sum.splits)

primrec alloc_ptr :: "'v memory \<Rightarrow> addr \<Rightarrow> addr \<times> 'v memory" where
  "alloc_ptr (Mem hm mem) \<alpha> = (Addr hm, Mem (Suc hm) (mem(Addr hm := Inr \<alpha>)))"

lemma alloc_ptr_valid [elim]: "alloc_ptr \<sigma> \<alpha> = (\<alpha>', \<sigma>') \<Longrightarrow> valid_memory \<sigma> \<Longrightarrow> 
    points_to_value \<sigma> \<alpha> \<Longrightarrow> valid_memory \<sigma>'"
  by (induction \<sigma>) (auto split: sum.splits, auto)

lemma alloc_ptr_valid_ptr [elim]: "alloc_ptr \<sigma> \<alpha> = (\<alpha>', \<sigma>') \<Longrightarrow> valid_pointer \<sigma>' \<alpha>'"
  by (induction \<sigma>) auto

text \<open>We also define a way of extending relations on values to relations on memories, and and show 
that some basic ordering properties - reflexivity, antisymmetry, and transivity - carry over from 
the underlying relation. In the next section we'll explain why we need this.\<close>

fun lift_rel_memory :: "('v \<Rightarrow> 'v \<Rightarrow> bool) \<Rightarrow> 'v memory \<Rightarrow> 'v memory \<Rightarrow> bool" where
  "lift_rel_memory R (Mem hm mem) (Mem hm' mem') = (hm = hm' \<and> (\<forall>\<alpha>. case (mem \<alpha>, mem' \<alpha>) of
      (Inl \<nu>, Inl \<nu>') \<Rightarrow> R \<nu> \<nu>'
    | (Inr \<alpha>', Inr \<alpha>'') \<Rightarrow> \<alpha>' = \<alpha>''
    | _ \<Rightarrow> False))"

lemma lift_rel_memory_refl [simp]: "(\<And>x. R x x) \<Longrightarrow> lift_rel_memory R \<sigma> \<sigma>"
  by (induction \<sigma>) (simp_all split: sum.splits)

lemma lift_rel_memory_antisym [dest, consumes 2]: "lift_rel_memory R \<sigma>\<^sub>1 \<sigma>\<^sub>2 \<Longrightarrow> 
  lift_rel_memory R \<sigma>\<^sub>2 \<sigma>\<^sub>1 \<Longrightarrow> (\<And>x y. R x y \<Longrightarrow> R y x \<Longrightarrow> x = y) \<Longrightarrow> \<sigma>\<^sub>1 = \<sigma>\<^sub>2"
proof (induction R \<sigma>\<^sub>1 \<sigma>\<^sub>2 rule: lift_rel_memory.induct)
  case (1 R hm mem hm' mem')
  have "mem = mem'" 
  proof 
    fix \<alpha>
    show "mem \<alpha> = mem' \<alpha>" 
    proof (cases "mem \<alpha>")
      case (Inl \<nu>)
      with 1 have "case mem' \<alpha> of
          Inl \<nu>' \<Rightarrow> \<nu> = \<nu>'
        | _ \<Rightarrow> False" by (auto split: sum.splits)
      with Inl show ?thesis by (simp split: sum.splits)
    next
      case (Inr \<alpha>')
      with 1 have "case mem' \<alpha> of
          Inr \<alpha>'' \<Rightarrow> \<alpha>' = \<alpha>''
        | Inl \<nu> \<Rightarrow> False" by (simp split: sum.splits) blast
      with Inr show ?thesis by (simp split: sum.splits)
    qed
  qed
  with 1 show ?case by simp
qed

lemma lift_re_memory_trans [elim]: "lift_rel_memory R \<sigma>\<^sub>1 \<sigma>\<^sub>2 \<Longrightarrow> lift_rel_memory R \<sigma>\<^sub>2 \<sigma>\<^sub>3 \<Longrightarrow> 
    (\<And>x y z. R x y \<Longrightarrow> R y z \<Longrightarrow> R x z) \<Longrightarrow>  lift_rel_memory R \<sigma>\<^sub>1 \<sigma>\<^sub>3"
proof (induction R \<sigma>\<^sub>1 \<sigma>\<^sub>2 rule: lift_rel_memory.induct)
  case (1 R hm\<^sub>1 mem\<^sub>1 hm\<^sub>2 mem\<^sub>2)
  thus ?case
  proof (cases \<sigma>\<^sub>3)
    case (Mem hm\<^sub>3 mem\<^sub>3)  
    have "\<And>\<alpha>. case mem\<^sub>1 \<alpha> of 
        Inl \<nu> \<Rightarrow> (case mem\<^sub>3 \<alpha> of Inl \<nu>' \<Rightarrow> R \<nu> \<nu>' | Inr \<alpha>' \<Rightarrow> False)
      | Inr \<alpha>' \<Rightarrow> (case mem\<^sub>3 \<alpha> of Inl \<nu> \<Rightarrow> False | Inr \<alpha>'' \<Rightarrow> \<alpha>' = \<alpha>'')" 
    proof -
      fix \<alpha>
      from 1 have "case mem\<^sub>1 \<alpha> of 
          Inl \<nu> \<Rightarrow> (case mem\<^sub>2 \<alpha> of Inl \<nu>' \<Rightarrow> R \<nu> \<nu>' | Inr \<alpha>' \<Rightarrow> False)
        | Inr \<alpha>' \<Rightarrow> (case mem\<^sub>2 \<alpha> of Inl \<nu> \<Rightarrow> False | Inr \<alpha>'' \<Rightarrow> \<alpha>' = \<alpha>'')" by simp
      moreover from 1 Mem have "case mem\<^sub>2 \<alpha> of 
          Inl \<nu> \<Rightarrow> (case mem\<^sub>3 \<alpha> of Inl \<nu>' \<Rightarrow> R \<nu> \<nu>' | Inr \<alpha>' \<Rightarrow> False)
        | Inr \<alpha>' \<Rightarrow> (case mem\<^sub>3 \<alpha> of Inl \<nu> \<Rightarrow> False | Inr \<alpha>'' \<Rightarrow> \<alpha>' = \<alpha>'')" by simp
      moreover from 1 have "\<And>\<nu> \<nu>' \<nu>''. R \<nu> \<nu>' \<Longrightarrow> R \<nu>' \<nu>'' \<Longrightarrow> R \<nu> \<nu>''" by blast
      ultimately show "case mem\<^sub>1 \<alpha> of Inl \<nu> \<Rightarrow> (case mem\<^sub>3 \<alpha> of Inl \<nu>' \<Rightarrow> R \<nu> \<nu>' | Inr \<alpha>' \<Rightarrow> False)
        | Inr \<alpha>' \<Rightarrow> (case mem\<^sub>3 \<alpha> of Inl \<nu> \<Rightarrow> False | Inr \<alpha>'' \<Rightarrow> \<alpha>' = \<alpha>'')"
        by (simp split: sum.splits)
    qed
    with 1 Mem show ?thesis by simp
  qed
qed

lemma lookup_lift_rel_memory [simp]: "(\<And>\<nu>. R \<nu> \<nu>) \<Longrightarrow> lift_rel_memory R \<sigma>\<^sub>1 \<sigma>\<^sub>2 \<Longrightarrow> 
  R (lookup \<sigma>\<^sub>1 x) (lookup \<sigma>\<^sub>2 x)"
proof (induction R \<sigma>\<^sub>1 \<sigma>\<^sub>2 rule: lift_rel_memory.induct)
  case (1 R hm mem hm' mem')
  hence X: "case mem x of Inl \<nu> \<Rightarrow> (case mem' x of Inl \<nu>' \<Rightarrow> R \<nu> \<nu>' | Inr ba \<Rightarrow> False)
    | Inr \<alpha>' \<Rightarrow> (case mem' x of Inl a \<Rightarrow> False | Inr x \<Rightarrow> \<alpha>' = x)" by simp
  thus ?case
  proof (cases "mem x")
    case (Inr \<alpha>)
    from 1 have A: "case mem \<alpha> of Inl \<nu> \<Rightarrow> (case mem' \<alpha> of Inl \<nu>' \<Rightarrow> R \<nu> \<nu>' | Inr ba \<Rightarrow> False)
      | Inr \<alpha>' \<Rightarrow> (case mem' \<alpha> of Inl a \<Rightarrow> False | Inr x \<Rightarrow> \<alpha>' = x)" by simp
    from 1 have "\<And>\<nu>. R (projl (Inr \<nu>)) (projl (Inr \<nu>))" by simp
    with Inr X A show ?thesis by (simp split: sum.splits)
  qed (simp_all split: sum.splits)
qed

end