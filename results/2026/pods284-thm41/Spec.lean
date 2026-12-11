import Problem
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Counting.Encoding
import DescriptiveComplexity.Counting.Restrict
import DescriptiveComplexity.Counting.Class

/-!
# The Shapley value of a fact for `α ∘ τ ∘ Q`, as a counting problem on finite structures

Statement of Theorem 4.1 (2) of Standke and Kimelfeld, *Tractability Frontiers of the
Shapley Value for Aggregate Conjunctive Queries*, over the concrete problems of
`Problem.lean`.

An instance `(Dⁿ, Dˣ, f)` is encoded as a finite structure of the vocabulary
`Language.shapleyDb`:

* a set of *positions* (`pos`), strictly and linearly ordered by `lt`; the position of rank
  `k` stands for the number `k`, and serves as the bit of weight `2 ^ k`, as an argument
  index, and as a unary counter;
* one *fact element* for each fact of `Dⁿ ∪ Dˣ`, marked by `endo` when it is in `Dⁿ` and by
  `exo` when it is in `Dˣ`; the fact `R(a₀, …, a_{m-1})` of the element `a` is written by
  `relBit a p` (bit `p` of the relation name `R`), `arity a p` (the arity `m`, in unary: the
  positions of rank `< m`), and `argBit a i p` (bit `p` of the argument `aᵢ`, `i` being the
  position of rank `i`);
* the fact `f` itself, written in the same way by the relations `tRelBit`, `tArity`,
  `tArgBit`, which have no fact argument.

The well-formedness sentence says that `lt` is a strict linear order of the positions.
-/

namespace FirstOrder.Language

/-- The vocabulary of encoded Shapley instances: positions with their order, fact elements
with their membership in `Dⁿ` and `Dˣ`, and the bits, arities and argument bits of the facts
and of the target fact. -/
fo_language shapleyDb with sd where
  /-- `pos p`: `p` is a position. -/
  pos : 1
  /-- `lt p p'`: the position `p` comes strictly before the position `p'`. -/
  lt : 2
  /-- `endo a`: the fact of the element `a` is endogenous (in `Dⁿ`). -/
  endo : 1
  /-- `exo a`: the fact of the element `a` is exogenous (in `Dˣ`). -/
  exo : 1
  /-- `relBit a p`: the bit of weight `2 ^ rank(p)` of the relation name of the fact of
  `a` is `1`. -/
  relBit : 2
  /-- `arity a p`: `rank(p)` is less than the arity of the fact of `a`. -/
  arity : 2
  /-- `argBit a i p`: the bit of weight `2 ^ rank(p)` of the argument of index `rank(i)`
  of the fact of `a` is `1`. -/
  argBit : 3
  /-- `tRelBit p`: the bit of weight `2 ^ rank(p)` of the relation name of the target
  fact `f` is `1`. -/
  tRelBit : 1
  /-- `tArity p`: `rank(p)` is less than the arity of the target fact `f`. -/
  tArity : 1
  /-- `tArgBit i p`: the bit of weight `2 ^ rank(p)` of the argument of index `rank(i)` of
  the target fact `f` is `1`. -/
  tArgBit : 2

end FirstOrder.Language

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity Problem

/-! ## Reading an instance off a structure -/

/-- The relations of a structure of `Language.shapleyDb` on a type `α`, as Boolean
functions. -/
structure Raw (α : Type) where
  /-- `pos`. -/
  pos : α → Bool
  /-- `lt`. -/
  lt : α → α → Bool
  /-- `endo`. -/
  endo : α → Bool
  /-- `exo`. -/
  exo : α → Bool
  /-- `relBit`. -/
  relBit : α → α → Bool
  /-- `arity`. -/
  arity : α → α → Bool
  /-- `argBit`. -/
  argBit : α → α → α → Bool
  /-- `tRelBit`. -/
  tRelBit : α → Bool
  /-- `tArity`. -/
  tArity : α → Bool
  /-- `tArgBit`. -/
  tArgBit : α → α → Bool

namespace Raw

variable {α β : Type}

/-- The relations read along a bijection `e : α ≃ β`. -/
def comap (e : α ≃ β) (R : Raw β) : Raw α where
  pos a := R.pos (e a)
  lt a b := R.lt (e a) (e b)
  endo a := R.endo (e a)
  exo a := R.exo (e a)
  relBit a p := R.relBit (e a) (e p)
  arity a p := R.arity (e a) (e p)
  argBit a i p := R.argBit (e a) (e i) (e p)
  tRelBit p := R.tRelBit (e p)
  tArity p := R.tArity (e p)
  tArgBit i p := R.tArgBit (e i) (e p)

variable [Fintype α] (R : Raw α)

/-- The rank of an element: the number of positions strictly before it. -/
def rank (a : α) : ℕ := ∑ b, if R.pos b && R.lt b a then 1 else 0

/-- The number written in binary by a set of positions: the position `p` stands for the
bit of weight `2 ^ rank(p)`. -/
def num (bit : α → Bool) : ℕ := ∑ p, if R.pos p && bit p then 2 ^ R.rank p else 0

/-- The number written in unary by a set of positions: its number of positions. -/
def cnt (m : α → Bool) : ℕ := ∑ p, if R.pos p && m p then 1 else 0

/-- The argument of index `j`, written in binary by `bit i` for the position `i` of
rank `j`. -/
def arg (bit : α → α → Bool) (j : ℕ) : ℕ :=
  ∑ i, if R.pos i && decide (R.rank i = j) then R.num (bit i) else 0

/-- The fact with the relation name written by `rb`, the arity written by `ar`, and the
arguments written by `ab`. -/
def fact (rb ar : α → Bool) (ab : α → α → Bool) : Fact :=
  ⟨R.num rb, (List.range (R.cnt ar)).map (R.arg ab)⟩

/-- The fact of the element `a`. -/
def factAt (a : α) : Fact := R.fact (R.relBit a) (R.arity a) (R.argBit a)

/-- The instance read off the relations: the facts of the elements marked `endo`, the facts
of the elements marked `exo`, and the target fact. -/
def decode : Instance where
  endo := (Finset.univ.filter fun a => R.endo a = true).image R.factAt
  exo := (Finset.univ.filter fun a => R.exo a = true).image R.factAt
  fact := R.fact R.tRelBit R.tArity R.tArgBit

omit [Fintype α] in
/-- The instance read off does not depend on the `Fintype` instance. -/
theorem decode_fintype_irrel (i₁ i₂ : Fintype α) (R : Raw α) :
    @decode α i₁ R = @decode α i₂ R := by
  cases Subsingleton.elim i₁ i₂; rfl

variable [Fintype β]

theorem rank_comap (e : α ≃ β) (R : Raw β) (a : α) : (R.comap e).rank a = R.rank (e a) :=
  Equiv.sum_comp e fun b => if R.pos b && R.lt b (e a) then 1 else 0

theorem num_comap (e : α ≃ β) (R : Raw β) (bit : β → Bool) :
    (R.comap e).num (fun p => bit (e p)) = R.num bit := by
  simp only [num, rank_comap]
  exact Equiv.sum_comp e fun p => if R.pos p && bit p then 2 ^ R.rank p else 0

theorem cnt_comap (e : α ≃ β) (R : Raw β) (m : β → Bool) :
    (R.comap e).cnt (fun p => m (e p)) = R.cnt m :=
  Equiv.sum_comp e fun p => if R.pos p && m p then 1 else 0

theorem arg_comap (e : α ≃ β) (R : Raw β) (bit : β → β → Bool) (j : ℕ) :
    (R.comap e).arg (fun i p => bit (e i) (e p)) j = R.arg bit j := by
  simp only [arg, rank_comap]
  have h : ∀ i, (R.comap e).num (fun p => bit (e i) (e p)) = R.num (bit (e i)) :=
    fun i => num_comap e R (bit (e i))
  simp only [h]
  exact Equiv.sum_comp e fun i => if R.pos i && decide (R.rank i = j) then R.num (bit i) else 0

theorem fact_comap (e : α ≃ β) (R : Raw β) (rb ar : β → Bool) (ab : β → β → Bool) :
    (R.comap e).fact (fun p => rb (e p)) (fun p => ar (e p)) (fun i p => ab (e i) (e p)) =
      R.fact rb ar ab := by
  simp only [fact, num_comap, cnt_comap]
  congr 1
  exact List.map_congr_left fun j _ => arg_comap e R ab j

theorem factAt_comap (e : α ≃ β) (R : Raw β) (a : α) :
    (R.comap e).factAt a = R.factAt (e a) :=
  fact_comap e R _ _ _

/-- The instance read off is invariant under bijections. -/
theorem decode_comap (e : α ≃ β) (R : Raw β) : (R.comap e).decode = R.decode := by
  have himg : ∀ (m : β → Bool),
      (Finset.univ.filter fun a => m (e a) = true).image (R.comap e).factAt =
        (Finset.univ.filter fun b => m b = true).image R.factAt := by
    intro m
    ext g
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, factAt_comap]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨e a, ha, rfl⟩
    · rintro ⟨b, hb, rfl⟩; exact ⟨e.symm b, by simpa using hb, by simp⟩
  simp only [decode]
  congr 1
  · exact himg R.endo
  · exact himg R.exo
  · exact fact_comap e R _ _ _

end Raw

/-! ## Size certificates

The numbers that the reading uses as exponents and as iteration bounds (ranks of positions,
and numbers written in unary) are at most the cardinality of the universe. -/

namespace Bound

/-- The rank of an element is at most the cardinality of the universe. -/
theorem rank_le {α : Type} [Fintype α] (R : Raw α) (a : α) : R.rank a ≤ Fintype.card α := by
  unfold Raw.rank
  calc (∑ b, if R.pos b && R.lt b a then 1 else 0) ≤ ∑ _b : α, 1 :=
        Finset.sum_le_sum fun b _ => by split_ifs <;> omega
    _ = Fintype.card α := by simp

/-- A number written in unary is at most the cardinality of the universe. -/
theorem cnt_le {α : Type} [Fintype α] (R : Raw α) (m : α → Bool) :
    R.cnt m ≤ Fintype.card α := by
  unfold Raw.cnt
  calc (∑ p, if R.pos p && m p then 1 else 0) ≤ ∑ _p : α, 1 :=
        Finset.sum_le_sum fun b _ => by split_ifs <;> omega
    _ = Fintype.card α := by simp

end Bound

/-! ## The vocabulary, and the problem on structures -/

/-- The vocabulary, the same for every value of the fixed part. -/
abbrev L (_q : Param) : Language := Language.shapleyDb

instance (q : Param) : (L q).IsRelational := by
  unfold L; infer_instance

open Classical in
/-- The relations of a structure, as Boolean functions. -/
noncomputable def rawOf (A : Type) [Language.shapleyDb.Structure A] : Raw A where
  pos a := decide (RelMap sdPos ![a])
  lt a b := decide (RelMap sdLt ![a, b])
  endo a := decide (RelMap sdEndo ![a])
  exo a := decide (RelMap sdExo ![a])
  relBit a p := decide (RelMap sdRelBit ![a, p])
  arity a p := decide (RelMap sdArity ![a, p])
  argBit a i p := decide (RelMap sdArgBit ![a, i, p])
  tRelBit p := decide (RelMap sdTRelBit ![p])
  tArity p := decide (RelMap sdTArity ![p])
  tArgBit i p := decide (RelMap sdTArgBit ![i, p])

theorem comp_vec1 {A B : Type} (e : A → B) (a : A) : (e ∘ ![a]) = ![e a] := by
  funext i; fin_cases i; rfl

theorem comp_vec2 {A B : Type} (e : A → B) (a b : A) : (e ∘ ![a, b]) = ![e a, e b] := by
  funext i; fin_cases i <;> rfl

theorem comp_vec3 {A B : Type} (e : A → B) (a b c : A) :
    (e ∘ ![a, b, c]) = ![e a, e b, e c] := by
  funext i; fin_cases i <;> rfl

/-- Isomorphic structures have the same relations, read along the isomorphism. -/
theorem rawOf_equiv {A B : Type} [Language.shapleyDb.Structure A]
    [Language.shapleyDb.Structure B] (e : A ≃[Language.shapleyDb] B) :
    rawOf A = (rawOf B).comap e.toEquiv := by
  have h1 : ∀ (r : Language.shapleyDb.Relations 1) (a : A),
      RelMap r ![a] ↔ RelMap r ![e.toEquiv a] := fun r a => by
    rw [← comp_vec1]; exact (e.map_rel r ![a]).symm
  have h2 : ∀ (r : Language.shapleyDb.Relations 2) (a b : A),
      RelMap r ![a, b] ↔ RelMap r ![e.toEquiv a, e.toEquiv b] := fun r a b => by
    rw [← comp_vec2]; exact (e.map_rel r ![a, b]).symm
  have h3 : ∀ (r : Language.shapleyDb.Relations 3) (a b c : A),
      RelMap r ![a, b, c] ↔ RelMap r ![e.toEquiv a, e.toEquiv b, e.toEquiv c] :=
    fun r a b c => by
      rw [← comp_vec3]; exact (e.map_rel r ![a, b, c]).symm
  simp only [rawOf, Raw.comap]
  congr 1 <;> funext <;> apply decide_eq_decide.mpr <;>
    first | exact h1 _ _ | exact h2 _ _ _ | exact h3 _ _ _ _

open Classical in
/-- **The problem on finite structures**: the number `Problem.count q` of the instance read
off the structure (and `0` on infinite structures). -/
noncomputable def problem (q : Param) : CountingProblem (L q) where
  Count A _ :=
    if _ : Finite A then
      Problem.count q (@Raw.decode A (Fintype.ofFinite A) (rawOf A))
    else 0
  iso_invariant := fun {A B} _ _ e => by
    by_cases hA : Finite A
    · have hB : Finite B := Finite.of_equiv A e.toEquiv
      simp only [hA, hB, ↓reduceDIte]
      rw [ rawOf_equiv e,
        @Raw.decode_comap A B (Fintype.ofFinite A) (Fintype.ofFinite B)]
    · have hB : ¬ Finite B := fun hB => hA (Finite.of_equiv B e.toEquiv.symm)
      simp only [hA, hB, ↓reduceDIte]

/-! ## Well-formedness -/

/-- **Well-formedness**: `lt` relates positions only, and is a strict linear order of the
positions. -/
noncomputable def wfSentence (_q : Param) : (L _q).Sentence :=
  fo% (∀ x y, sdLt(x, y) → sdPos(x) ∧ sdPos(y)) ∧
    (∀ x, ¬ sdLt(x, x)) ∧
    (∀ x y z, sdLt(x, y) ∧ sdLt(y, z) → sdLt(x, z)) ∧
    (∀ x y, sdPos(x) ∧ sdPos(y) → sdLt(x, y) ∨ x ≐ y ∨ sdLt(y, x))

/-- Well-formedness, as a decision problem. -/
noncomputable def wellFormed (q : Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

theorem realize_wfSentence (q : Param) {A : Type} [Language.shapleyDb.Structure A] :
    A ⊨ wfSentence q ↔
      (∀ x y : A, RelMap sdLt ![x, y] → RelMap sdPos ![x] ∧ RelMap sdPos ![y]) ∧
      (∀ x : A, ¬ RelMap sdLt ![x, x]) ∧
      (∀ x y z : A, RelMap sdLt ![x, y] ∧ RelMap sdLt ![y, z] → RelMap sdLt ![x, z]) ∧
      (∀ x y : A, RelMap sdPos ![x] ∧ RelMap sdPos ![y] →
        RelMap sdLt ![x, y] ∨ x = y ∨ RelMap sdLt ![y, x]) := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_iAlls, Formula.realize_inf,
    Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_equal,
    Formula.realize_not, Formula.realize_sup, Term.realize_var, Sum.elim_inr]
  refine and_congr ⟨fun h x y => h ![x, y], fun h i => h (i 0) (i 1)⟩
    (and_congr ⟨fun h x => h ![x], fun h i => h (i 0)⟩
      (and_congr ⟨fun h x y z => h ![x, y, z], fun h i => h (i 0) (i 1) (i 2)⟩
        ⟨fun h x y => h ![x, y], fun h i => h (i 0) (i 1)⟩))

/-! ## Bits, counters and sums -/

theorem sum_range_testBit (N n : ℕ) (h : n < 2 ^ N) :
    ∑ k ∈ Finset.range N, (if n.testBit k then 2 ^ k else 0) = n := by
  induction N generalizing n with
  | zero => simp at h; simp [h]
  | succ N ih =>
    rw [Finset.sum_range_succ']
    have h2 : n / 2 < 2 ^ N := by rw [pow_succ] at h; omega
    have hk : ∀ k, (if n.testBit (k + 1) then 2 ^ (k + 1) else 0) =
        2 * (if (n / 2).testBit k then 2 ^ k else 0) := by
      intro k
      rw [Nat.testBit_add_one]
      split_ifs <;> simp [pow_succ, mul_comm]
    simp only [hk, ← Finset.mul_sum, ih _ h2, Nat.testBit_zero, pow_zero]
    simp only [decide_eq_true_eq]
    split_ifs with h0 <;> omega

theorem sum_range_lt (N m : ℕ) :
    ∑ i ∈ Finset.range N, (if i < m then 1 else 0) = min m N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs <;> omega

/-! ## The encoding -/

/-- The universe of the encoding of an instance `I`: the positions `0, …, size(I) - 1`, and
one fact element for each fact of `Dⁿ ∪ Dˣ`. -/
abbrev Univ (I : Instance) : Type := Fin (Problem.size I) ⊕ {f // f ∈ I.endo ∪ I.exo}

section Enc

variable {N : ℕ} {β : Type}

/-- The positions: the elements of `Fin N`. -/
def posAt : Fin N ⊕ β → Bool
  | .inl _ => true
  | .inr _ => false

/-- The order of the positions: the order of `Fin N`. -/
def ltAt : Fin N ⊕ β → Fin N ⊕ β → Bool
  | .inl a, .inl b => decide (a < b)
  | _, _ => false

/-- The binary digits of `n`: the position `k` is marked when bit `k` of `n` is `1`. -/
def bitAt (n : ℕ) : Fin N ⊕ β → Bool
  | .inl k => n.testBit k
  | .inr _ => false

/-- The number `m` in unary: the positions `k < m` are marked. -/
def belowAt (m : ℕ) : Fin N ⊕ β → Bool
  | .inl k => decide (k.val < m)
  | .inr _ => false

/-- The arguments of the fact `g`: at the position `j`, the binary digits of its
argument of index `j`. -/
def argAt (g : Fact) : Fin N ⊕ β → Fin N ⊕ β → Bool
  | .inl j, p => bitAt (g.args.getD j 0) p
  | .inr _, _ => false

@[simp] theorem argAt_inl (g : Fact) (j : Fin N) :
    argAt (β := β) g (.inl j) = bitAt (g.args.getD j 0) := rfl

end Enc

/-- The relations of the encoding of `I`, as Boolean functions. -/
def encRaw (I : Instance) : Raw (Univ I) where
  pos := posAt
  lt := ltAt
  endo
    | .inr f => decide (f.1 ∈ I.endo)
    | .inl _ => false
  exo
    | .inr f => decide (f.1 ∈ I.exo)
    | .inl _ => false
  relBit
    | .inr f => bitAt f.1.rel
    | .inl _ => fun _ => false
  arity
    | .inr f => belowAt f.1.args.length
    | .inl _ => fun _ => false
  argBit
    | .inr f => argAt f.1
    | .inl _ => fun _ _ => false
  tRelBit := bitAt I.fact.rel
  tArity := belowAt I.fact.args.length
  tArgBit := argAt I.fact

/-- The relations of a `Language.shapleyDb`-structure given by Boolean functions. -/
def relBoolOfRaw {α : Type} (R : Raw α) :
    ∀ {n}, Language.shapleyDb.Relations n → (Fin n → α) → Bool
  | _, .pos, x => R.pos (x 0)
  | _, .lt, x => R.lt (x 0) (x 1)
  | _, .endo, x => R.endo (x 0)
  | _, .exo, x => R.exo (x 0)
  | _, .relBit, x => R.relBit (x 0) (x 1)
  | _, .arity, x => R.arity (x 0) (x 1)
  | _, .argBit, x => R.argBit (x 0) (x 1) (x 2)
  | _, .tRelBit, x => R.tRelBit (x 0)
  | _, .tArity, x => R.tArity (x 0)
  | _, .tArgBit, x => R.tArgBit (x 0) (x 1)

/-! ## Decoding the encoding gives back the instance -/

section Sizes

theorem binLen_rel_le (g : Fact) : binLen g.rel ≤ factSize g := by
  unfold factSize; omega

theorem length_args_le (g : Fact) : g.args.length ≤ factSize g := by
  have h := List.length_le_sum_of_one_le (g.args.map binLen)
    (fun i hi => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hi
      unfold binLen; omega)
  rw [List.length_map] at h
  unfold factSize; omega

theorem binLen_arg_le (g : Fact) {a : ℕ} (ha : a ∈ g.args) : binLen a ≤ factSize g := by
  have h := List.le_sum_of_mem (List.mem_map_of_mem (f := binLen) ha)
  unfold factSize; omega

theorem lt_two_pow_of_binLen {n N : ℕ} (h : binLen n ≤ N) : n < 2 ^ N :=
  lt_of_lt_of_le (Nat.lt_pow_succ_log_self one_lt_two n) (Nat.pow_le_pow_right two_pos h)

theorem factSize_le_of_endo {I : Instance} {g : Fact} (hg : g ∈ I.endo) :
    factSize g ≤ Problem.size I := by
  have h : factSize g ≤ ∑ f ∈ I.endo, factSize f :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hg
  change factSize g ≤ (∑ f ∈ I.endo, factSize f) + (I.exo.val.map factSize).sum + factSize I.fact
  omega

theorem factSize_le_of_exo {I : Instance} {g : Fact} (hg : g ∈ I.exo) :
    factSize g ≤ Problem.size I := by
  have h : factSize g ≤ ∑ f ∈ I.exo, factSize f :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hg
  change factSize g ≤ (I.endo.val.map factSize).sum + (∑ f ∈ I.exo, factSize f) + factSize I.fact
  omega

theorem factSize_le_of_fact (I : Instance) : factSize I.fact ≤ Problem.size I := by
  unfold Problem.size; omega

end Sizes

section Decode

variable (I : Instance)

@[simp] theorem encRaw_pos : (encRaw I).pos = posAt := rfl
@[simp] theorem encRaw_lt : (encRaw I).lt = ltAt := rfl

@[simp]
theorem rank_inl (k : Fin (Problem.size I)) : (encRaw I).rank (.inl k) = k := by
  simp only [Raw.rank, Fintype.sum_sum_type, encRaw_pos, encRaw_lt, posAt, ltAt, Bool.true_and,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, add_zero,
    decide_eq_true_eq, Fin.lt_def]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k.val then 1 else 0), sum_range_lt]
  exact min_eq_left k.isLt.le

theorem num_bitAt {n : ℕ} (hn : n < 2 ^ Problem.size I) : (encRaw I).num (bitAt n) = n := by
  simp only [Raw.num, Fintype.sum_sum_type, encRaw_pos, posAt, bitAt, rank_inl, Bool.true_and,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, add_zero]
  rw [Fin.sum_univ_eq_sum_range (fun k => if n.testBit k then 2 ^ k else 0),
    sum_range_testBit _ _ hn]

theorem cnt_belowAt {m : ℕ} (hm : m ≤ Problem.size I) : (encRaw I).cnt (belowAt m) = m := by
  simp only [Raw.cnt, Fintype.sum_sum_type, encRaw_pos, posAt, belowAt, Bool.true_and,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, add_zero,
    decide_eq_true_eq]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < m then 1 else 0), sum_range_lt]
  exact min_eq_left hm

theorem arg_argAt (g : Fact) {j : ℕ} (hj : j < Problem.size I)
    (hb : g.args.getD j 0 < 2 ^ Problem.size I) :
    (encRaw I).arg (argAt g) j = g.args.getD j 0 := by
  simp only [Raw.arg, Fintype.sum_sum_type, encRaw_pos, posAt, argAt_inl, rank_inl, Bool.true_and,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, add_zero,
    decide_eq_true_eq]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i = j then (encRaw I).num (bitAt (g.args.getD i 0))
    else 0), Finset.sum_ite_eq']
  simp only [Finset.mem_range, hj, ↓reduceIte]
  exact num_bitAt I hb

theorem fact_encRaw (g : Fact) (hg : factSize g ≤ Problem.size I) :
    (encRaw I).fact (bitAt g.rel) (belowAt g.args.length) (argAt g) = g := by
  have hlen : g.args.length ≤ Problem.size I := (length_args_le g).trans hg
  obtain ⟨r, as⟩ := g
  change as.length ≤ Problem.size I at hlen
  simp only [Raw.fact]
  rw [num_bitAt I (lt_two_pow_of_binLen ((binLen_rel_le _).trans hg)), cnt_belowAt I hlen]
  congr 1
  apply List.ext_getElem (by simp)
  intro j hj _
  simp only [List.getElem_map, List.getElem_range]
  have hj' : j < as.length := by simpa using hj
  have hmem : as[j] ∈ as := List.getElem_mem hj'
  have hget : as.getD j 0 = as[j] := by simp [List.getD_eq_getElem?_getD, hj']
  rw [arg_argAt I _ (by omega), hget]
  rw [hget]
  exact lt_two_pow_of_binLen ((binLen_arg_le ⟨r, as⟩ hmem).trans hg)

/-- Decoding the encoding of `I` gives back `I`. -/
theorem decode_encRaw : (encRaw I).decode = I := by
  have himg : ∀ (s : Finset Fact) (hs : s ⊆ I.endo ∪ I.exo),
      (Finset.univ.filter fun x : Univ I =>
          (match x with
            | .inr f => decide (f.1 ∈ s)
            | .inl _ => false) = true).image (encRaw I).factAt = s := by
    intro s hs
    ext g
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases x with k | ⟨f, hf⟩
      · simp at hx
      · simp only [decide_eq_true_eq] at hx
        have hsz : factSize f ≤ Problem.size I := by
          rcases Finset.mem_union.mp hf with h | h
          · exact factSize_le_of_endo h
          · exact factSize_le_of_exo h
        change (encRaw I).fact (bitAt f.rel) (belowAt f.args.length) (argAt f) ∈ s
        rw [fact_encRaw I f hsz]
        exact hx
    · intro hg
      refine ⟨.inr ⟨g, hs hg⟩, by simpa using hg, ?_⟩
      have hsz : factSize g ≤ Problem.size I := by
        rcases Finset.mem_union.mp (hs hg) with h | h
        · exact factSize_le_of_endo h
        · exact factSize_le_of_exo h
      exact fact_encRaw I g hsz
  obtain ⟨en, ex, f⟩ := I
  simp only [Raw.decode]
  congr 1
  · exact himg en Finset.subset_union_left
  · exact himg ex Finset.subset_union_right
  · exact fact_encRaw _ f (factSize_le_of_fact ⟨en, ex, f⟩)

end Decode

/-! ## The encoding, its faithfulness, and the decoder -/

theorem card_univ (I : Instance) :
    Nat.card (Univ I) = Problem.size I + (I.endo ∪ I.exo).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]

theorem card_facts_le (I : Instance) : (I.endo ∪ I.exo).card ≤ Problem.size I := by
  have h1 : I.endo.card ≤ ∑ f ∈ I.endo, factSize f := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun f _ => by unfold factSize; omega
  have h2 : I.exo.card ≤ ∑ f ∈ I.exo, factSize f := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun f _ => by unfold factSize; omega
  have h3 := Finset.card_union_le I.endo I.exo
  change _ ≤ (∑ f ∈ I.endo, factSize f) + (∑ f ∈ I.exo, factSize f) + factSize I.fact
  omega

/-- **The encoding** of an instance `(Dⁿ, Dˣ, f)`: the universe `Univ I`, with the relations
`encRaw I`. -/
def encoding (q : Param) : Encoding (L q) Instance where
  size := Problem.size
  Univ := Univ
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool I := relBoolOfRaw (encRaw I)
  card_le := ⟨2, 1, fun I => by
    rw [card_univ, pow_one]; have := card_facts_le I; omega⟩
  le_card := ⟨1, 1, fun I => by rw [card_univ, pow_one]; omega⟩

theorem encoding_size (q : Param) : (encoding q).size = Problem.size := rfl

theorem decide_bool_eq (b : Bool) (h : Decidable (b = true)) : @decide (b = true) h = b := by
  cases b
  · exact decide_eq_false (by simp)
  · exact decide_eq_true rfl

/-- The relations of an encoded structure are those of `encRaw`. -/
theorem rawOf_encoding (q : Param) (I : Instance) :
    rawOf ((encoding q).Univ I) = encRaw I := by
  simp only [rawOf]
  congr 1 <;> funext <;> exact decide_bool_eq _ _

/-- The encoded structures are well-formed. -/
theorem wf_encoding (q : Param) (I : Instance) : (encoding q).Univ I ⊨ wfSentence q := by
  have hlt : ∀ x y : (encoding q).Univ I, (RelMap sdLt ![x, y] : Prop) ↔ ltAt x y = true :=
    fun _ _ => Iff.rfl
  have hpos : ∀ x : (encoding q).Univ I, (RelMap sdPos ![x] : Prop) ↔ posAt x = true :=
    fun _ => Iff.rfl
  rw [realize_wfSentence]
  simp only [hlt, hpos]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (a | a) (b | b) h <;> simp_all [ltAt, posAt]
  · rintro (a | a) h <;> simp_all [ltAt]
  · rintro (a | a) (b | b) (c | c) ⟨h1, h2⟩ <;> simp_all [ltAt]
    exact h1.trans h2
  · rintro (a | a) (b | b) ⟨h1, h2⟩ <;> simp_all [ltAt, posAt]
    rcases lt_trichotomy a b with h | rfl | h
    · exact Or.inl h
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h)

/-- **Faithfulness**: on the encoding of every instance, the problem restricted to the
well-formed structures returns `Problem.count`. -/
theorem faithful (q : Param) :
    (encoding q).CountFaithful (Problem.count q) ((problem q).restrict (wfSentence q)) := by
  intro I
  rw [CountingProblem.restrict_of_realize _ _ _ (wf_encoding q I)]
  show _ = (problem q).Count ((encoding q).Univ I)
  have hfin : Finite ((encoding q).Univ I) := Finite.of_fintype _
  simp only [problem, hfin, ↓reduceDIte]
  rw [rawOf_encoding]
  exact congrArg _ ((Raw.decode_fintype_irrel _ _ (encRaw I)).trans (decode_encRaw I)).symm

/-- The relations of a presented structure, as Boolean functions. -/
def rawOfPres (S : FinPresentation Language.shapleyDb) : Raw (Fin S.card) where
  pos a := S.relBool sdPos ![a]
  lt a b := S.relBool sdLt ![a, b]
  endo a := S.relBool sdEndo ![a]
  exo a := S.relBool sdExo ![a]
  relBit a p := S.relBool sdRelBit ![a, p]
  arity a p := S.relBool sdArity ![a, p]
  argBit a i p := S.relBool sdArgBit ![a, i, p]
  tRelBit p := S.relBool sdTRelBit ![p]
  tArity p := S.relBool sdTArity ![p]
  tArgBit i p := S.relBool sdTArgBit ![i, p]

theorem rawOf_pres (S : FinPresentation Language.shapleyDb) :
    rawOf (Fin S.card) = rawOfPres S := by
  simp only [rawOf, rawOfPres]
  congr 1 <;> funext <;> exact decide_bool_eq _ _

/-- **The decoder**: the instance read off a presented structure. -/
def decoding (q : Param) : CountDecoding (L q) (wellFormed q) (Problem.count q) (problem q) where
  dec S := some (rawOfPres S).decode
  sound S I hI := by
    obtain rfl : (rawOfPres S).decode = I := Option.some_injective _ hI
    show _ = (problem q).Count (Fin S.card)
    have hfin : Finite (Fin S.card) := Finite.of_fintype _
    simp only [problem, hfin, ↓reduceDIte]
    rw [rawOf_pres]
    exact congrArg _ (Raw.decode_fintype_irrel _ _ (rawOfPres S))
  total _ _ _ := rfl

end Spec

/-- **Theorem 4.1 (2)**: for every CQ `Q` without self-joins that is not all-hierarchical
and every `α ∈ {Min, Max, CDist}`, there is a value of the fixed part (a schema, and a
localized value function `τ` computable in polynomial time) with query `Q` and aggregate
function `α` for which computing the Shapley value, on well-formed structures, is hard for
`#P` under one-call reductions. -/
def MainStatement : Prop :=
  ∀ c, ∃ q, Problem.caseOf q = c ∧
    DescriptiveComplexity.SharpP.OneCallHard ((Spec.problem q).restrict (Spec.wfSentence q))
