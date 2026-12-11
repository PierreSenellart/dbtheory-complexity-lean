import Problem
import Coding
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.RecursivelyEnumerable
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Syntax

/-!
# `MA^RA_dec` on finite structures

Comer and Tannen, *The Complexity of Finding Missing Answer Repairs*, Corollary 4.3,
item 3: the missing answer repair decision problem for relational algebra queries.

An input `⟨Σ, Q, I, a⟩` (`Problem.Instance`) is represented by a finite structure over
the vocabulary `Language.maRA`. The universe is linearly ordered by `lt`; the order
lists the bit positions, the schema symbols and the entries of each list in their
order, and is otherwise immaterial.

* Bit positions (`bit`), ordered by `lt`: the `k`-th one carries the place value `2 ^ k`.
* Schema symbols (`sym`), ordered by `lt`: the `R`-th one is relation symbol `R`. Its
  arity is written in binary: `numA(s, b)` holds when bit `b` of the arity is set.
* Constants: one element per constant occurring in the input; an occurrence of a
  constant is a `val` link to that element.
* Query nodes, one per node of the syntax tree of `Q`: `root` marks the root, the
  unary relations `kRel`, …, `kDiff` give the operator, `child₁` and `child₂` the
  first and second argument. A relation symbol `R` (in a node `R` or in a fact) is
  written in unary, as the number of schema symbols `s` with `symBelow(x, s)`. A
  position is written in binary with `numA` (and `numB` for the second position of
  `σ_{i=j}`); a constant is a `val` link.
* Facts of `I` (`fact`), each with its relation symbol (`symBelow`) and the entries of
  its tuple.
* Entries of lists: `entry(e, o)` makes `e` an entry of the list owned by `o` (a fact,
  whose entries are constants, or a projection node, whose entries are positions),
  in the order `lt`; `ans` marks the entries of the tuple `a`.

Any finite structure is read as an instance by `Spec.read`, which numbers the elements by
their rank in `lt` and reads the query from the root on a budget of one node per element
of the structure; `Spec.problem` holds when that instance is a yes-instance of
`Problem.IsYes`.
-/

namespace FirstOrder.Language

/-- The relational vocabulary of `MA^RA_dec` inputs. -/
fo_language maRA with ma where
  /-- `lt(x, y)`: `x` comes before `y` in the linear order. -/
  lt : 2
  /-- `bit(x)`: `x` is a bit position. -/
  bit : 1
  /-- `sym(x)`: `x` is a relation symbol of the schema. -/
  sym : 1
  /-- `fact(x)`: `x` is a fact of the database instance. -/
  fact : 1
  /-- `ans(x)`: `x` is an entry of the tuple `a`. -/
  ans : 1
  /-- `root(x)`: `x` is the root node of the query. -/
  root : 1
  /-- `kRel(x)`: `x` is a query node `R`. -/
  kRel : 1
  /-- `kConst(x)`: `x` is a query node `{⟨c⟩}`. -/
  kConst : 1
  /-- `kSelEq(x)`: `x` is a query node `σ_{i=j}`. -/
  kSelEq : 1
  /-- `kSelConst(x)`: `x` is a query node `σ_{i=c}`. -/
  kSelConst : 1
  /-- `kProj(x)`: `x` is a query node `π_{i₁,…,iₖ}`. -/
  kProj : 1
  /-- `kProd(x)`: `x` is a query node `×`. -/
  kProd : 1
  /-- `kUnion(x)`: `x` is a query node `∪`. -/
  kUnion : 1
  /-- `kDiff(x)`: `x` is a query node `−`. -/
  kDiff : 1
  /-- `numA(x, b)`: bit `b` of the (first) number carried by `x` is set. -/
  numA : 2
  /-- `numB(x, b)`: bit `b` of the second number carried by `x` is set. -/
  numB : 2
  /-- `symBelow(x, s)`: the schema symbol `s` counts towards the relation symbol of
  `x`, which is the number of such `s`. -/
  symBelow : 2
  /-- `val(x, c)`: the constant carried by `x` is the element `c`. -/
  val : 2
  /-- `child₁(x, y)`: `y` is the first (or only) argument of the query node `x`. -/
  child₁ : 2
  /-- `child₂(x, y)`: `y` is the second argument of the query node `x`. -/
  child₂ : 2
  /-- `entry(e, o)`: `e` is an entry of the list owned by `o`. -/
  entry : 2

end FirstOrder.Language

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity Problem

/-- The vocabulary of `MA^RA_dec` inputs. -/
abbrev L : Language := Language.maRA

/-! ### Reading an instance off a structure whose elements are numbered -/

/-- A relation table over the elements `0, 1, …`: the unary and the binary relations of
a structure (the vocabulary has no others), transported along a numbering of its
elements. -/
structure Table where
  /-- The unary relations. -/
  u : L.Relations 1 → ℕ → Bool
  /-- The binary relations. -/
  b : L.Relations 2 → ℕ → ℕ → Bool

/-- Little-endian reading of a list of bits. -/
def binRead : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * binRead bs

section Read

variable (N : ℕ) (t : Table)

/-- A unary relation of the table. -/
def r1 (R : L.Relations 1) (x : ℕ) : Bool := t.u R x

/-- A binary relation of the table. -/
def r2 (R : L.Relations 2) (x y : ℕ) : Bool := t.b R x y

/-- The elements `< N` satisfying `p`, in increasing order. -/
def sel (p : ℕ → Bool) : List ℕ := (List.range N).filter p

/-- The first element `< N` satisfying `p` (`0` if there is none). -/
def pick (p : ℕ → Bool) : ℕ := ((sel N p).head?).getD 0

theorem pick_lt_succ (p : ℕ → Bool) : pick N p < N + 1 := by
  unfold pick
  cases h : (sel N p).head? with
  | none => simp
  | some a =>
    have ha := List.mem_of_mem_head? h
    simp only [sel, List.mem_filter, List.mem_range] at ha
    simp only [Option.getD_some]
    omega

/-- The bit positions, in increasing order. -/
def bits : List ℕ := sel N (r1 t maBit)

/-- The number written in binary by `R` on `x`: the sum of `2 ^ k` over the `k`-th bit
positions `b` with `R(x, b)`. -/
def numOf (R : L.Relations 2) (x : ℕ) : ℕ := binRead ((bits N t).map (r2 t R x))

/-- The schema symbols, in increasing order. -/
def syms : List ℕ := sel N (r1 t maSym)

/-- The relation symbol of `x`, in unary: the number of schema symbols `s` with
`symBelow(x, s)`. -/
def symOf (x : ℕ) : ℕ := ((syms N t).filter (r2 t maSymBelow x)).length

/-- The constant carried by `x`: the element it is linked to by `val`. -/
def cstOf (x : ℕ) : ℕ := pick N (r2 t maVal x)

/-- The entries of the list owned by `o`, in increasing order. -/
def entries (o : ℕ) : List ℕ := sel N (fun e => r2 t maEntry e o)

/-- The argument of the node `x` given by `R` (`child₁` or `child₂`): the first element
`y` with `R(x, y)` (`0` if there is none), as an element of `Fin (N + 1)`. -/
def child (R : L.Relations 2) (x : ℕ) : Fin (N + 1) := ⟨pick N (r2 t R x), pick_lt_succ N _⟩

open Coding in
/-- The subquery rooted at the node `x`, read on a budget: every node read spends one
unit of the budget, and the reading fails when the budget runs out. -/
def readNode : Fin (N + 1) → Budget RAExpr := Budget.fix fun rec x =>
  if r1 t maKRel x then pure (.rel (symOf N t x))
  else if r1 t maKConst x then pure (.const (cstOf N t x))
  else if r1 t maKSelEq x then do
    let q ← rec (child N t maChild₁ x)
    pure (.selEq (numOf N t maNumA x) (numOf N t maNumB x) q)
  else if r1 t maKSelConst x then do
    let q ← rec (child N t maChild₁ x)
    pure (.selConst (numOf N t maNumA x) (cstOf N t x) q)
  else if r1 t maKProj x then do
    let q ← rec (child N t maChild₁ x)
    pure (.proj ((entries N t x).map (numOf N t maNumA)) q)
  else if r1 t maKProd x then do
    let q₁ ← rec (child N t maChild₁ x)
    let q₂ ← rec (child N t maChild₂ x)
    pure (.prod q₁ q₂)
  else if r1 t maKUnion x then do
    let q₁ ← rec (child N t maChild₁ x)
    let q₂ ← rec (child N t maChild₂ x)
    pure (.union q₁ q₂)
  else if r1 t maKDiff x then do
    let q₁ ← rec (child N t maChild₁ x)
    let q₂ ← rec (child N t maChild₂ x)
    pure (.diff q₁ q₂)
  else pure (.const 0)

open Coding in
/-- The step of `Spec.readNode`, as a function of the recursive call (the same body). -/
def readStep (rec : Fin (N + 1) → Budget RAExpr) (x : Fin (N + 1)) : Budget RAExpr :=
  if r1 t maKRel x then pure (.rel (symOf N t x))
  else if r1 t maKConst x then pure (.const (cstOf N t x))
  else if r1 t maKSelEq x then do
    let q ← rec (child N t maChild₁ x)
    pure (.selEq (numOf N t maNumA x) (numOf N t maNumB x) q)
  else if r1 t maKSelConst x then do
    let q ← rec (child N t maChild₁ x)
    pure (.selConst (numOf N t maNumA x) (cstOf N t x) q)
  else if r1 t maKProj x then do
    let q ← rec (child N t maChild₁ x)
    pure (.proj ((entries N t x).map (numOf N t maNumA)) q)
  else if r1 t maKProd x then do
    let q₁ ← rec (child N t maChild₁ x)
    let q₂ ← rec (child N t maChild₂ x)
    pure (.prod q₁ q₂)
  else if r1 t maKUnion x then do
    let q₁ ← rec (child N t maChild₁ x)
    let q₂ ← rec (child N t maChild₂ x)
    pure (.union q₁ q₂)
  else if r1 t maKDiff x then do
    let q₁ ← rec (child N t maChild₁ x)
    let q₂ ← rec (child N t maChild₂ x)
    pure (.diff q₁ q₂)
  else pure (.const 0)

theorem readNode_eq_fix : readNode N t = Coding.Budget.fix (readStep N t) := rfl

/-- The instance read off a table on the elements `0, …, N - 1`: constants are element
numbers; the query is read from the root on the budget `N` (the query `{⟨0⟩}` when the
budget runs out). -/
def read : Problem.Instance where
  schema := (syms N t).map (numOf N t maNumA)
  query := ((readNode N t ⟨pick N (r1 t maRoot), pick_lt_succ N _⟩).run N).getD (.const 0)
  db := ((sel N (r1 t maFact)).map fun f =>
    ((symOf N t f, (entries N t f).map (cstOf N t)) : Problem.Fact)).toFinset
  tuple := (sel N (r1 t maAns)).map (cstOf N t)

end Read

/-! ### The problem on structures -/

section Abstract

variable (A : Type) [L.Structure A]

/-- The rank of `x` in the order `lt`: the number of elements before it. -/
noncomputable def rankOf (x : A) : ℕ := Nat.card {y : A // RelMap maLt ![y, x]}

open Classical in
/-- The table of `A`, its elements numbered by their rank: a number, or a pair of
numbers, is in relation `R` when some element, or pair of elements, with these ranks
is. -/
noncomputable def tableOf : Table where
  u R m := decide (∃ a : A, rankOf A a = m ∧ RelMap R ![a])
  b R m₁ m₂ := decide (∃ a₁ a₂ : A, rankOf A a₁ = m₁ ∧ rankOf A a₂ = m₂ ∧ RelMap R ![a₁, a₂])

/-- The instance a structure represents: its table read on `0, …, |A| - 1`. -/
noncomputable def instOf : Problem.Instance := read (Nat.card A) (tableOf A)

end Abstract

theorem rankOf_iso {A B : Type} [L.Structure A] [L.Structure B] (e : A ≃[L] B) (x : A) :
    rankOf B (e x) = rankOf A x := by
  symm
  exact Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun y => relMap_equiv₂ e maLt y x)

theorem tableOf_iso {A B : Type} [L.Structure A] [L.Structure B] (e : A ≃[L] B) :
    tableOf A = tableOf B := by
  unfold tableOf
  congr 1
  · funext R m
    rw [decide_eq_decide]
    constructor
    · rintro ⟨a, ha, hR⟩
      exact ⟨e a, by rw [rankOf_iso, ha], (relMap_equiv₁ e R a).mp hR⟩
    · rintro ⟨b, hb, hR⟩
      refine ⟨e.symm b, by rw [← rankOf_iso e, e.apply_symm_apply, hb], ?_⟩
      rw [relMap_equiv₁ e, e.apply_symm_apply]
      exact hR
  · funext R m₁ m₂
    rw [decide_eq_decide]
    constructor
    · rintro ⟨a₁, a₂, h₁, h₂, hR⟩
      exact ⟨e a₁, e a₂, by rw [rankOf_iso, h₁], by rw [rankOf_iso, h₂],
        (relMap_equiv₂ e R a₁ a₂).mp hR⟩
    · rintro ⟨b₁, b₂, h₁, h₂, hR⟩
      refine ⟨e.symm b₁, e.symm b₂, by rw [← rankOf_iso e, e.apply_symm_apply, h₁],
        by rw [← rankOf_iso e, e.apply_symm_apply, h₂], ?_⟩
      rw [relMap_equiv₂ e, e.apply_symm_apply, e.apply_symm_apply]
      exact hR

theorem instOf_iso {A B : Type} [L.Structure A] [L.Structure B] (e : A ≃[L] B) :
    instOf A = instOf B := by
  unfold instOf
  rw [tableOf_iso e, Nat.card_congr e.toEquiv]

/-- **`MA^RA_dec` on finite structures**: the instance the structure represents
(`Spec.instOf`) has a repair. -/
def problem : DecisionProblem L where
  Holds A _ := Problem.IsYes (instOf A)
  iso_invariant e := by rw [instOf_iso e]

/-- Well-formedness: `lt` is a strict linear order. -/
noncomputable def wfSentence : L.Sentence :=
  fo% (∀ x, ¬ maLt(x, x)) ∧ (∀ x y z, maLt(x, y) ∧ maLt(y, z) → maLt(x, z)) ∧
    (∀ x y, (maLt(x, y) ∨ x ≐ y) ∨ maLt(y, x))

/-- The well-formed structures. -/
noncomputable def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence

theorem realize_wfSentence {A : Type} [L.Structure A] :
    A ⊨ wfSentence ↔ (∀ x : A, ¬ RelMap maLt ![x, x]) ∧
      (∀ x y z : A, RelMap maLt ![x, y] → RelMap maLt ![y, z] → RelMap maLt ![x, z]) ∧
      (∀ x y : A, RelMap maLt ![x, y] ∨ x = y ∨ RelMap maLt ![y, x]) := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_not, Formula.realize_rel₂, Formula.realize_imp, Formula.realize_sup,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr]
  refine and_congr ⟨fun h x => h ![x], fun h v => h (v 0)⟩
    (and_congr ⟨fun h x y z hxy hyz => h ![x, y, z] ⟨hxy, hyz⟩,
      fun h v hv => h (v 0) (v 1) (v 2) hv.1 hv.2⟩
      ⟨fun h x y => ?_, fun h v => ?_⟩)
  · rcases h ![x, y] with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rcases h (v 0) (v 1) with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

/-! ### The decoder -/

section Decoder

variable (S : FinPresentation L)

/-- The rank of `x` in the order `lt` of a presented structure. -/
def rankC (x : Fin S.card) : ℕ := (Finset.univ.filter fun y => S.relBool maLt ![y, x]).card

/-- The ranks of the elements of a presented structure. -/
def ranks : Array ℕ := Array.ofFn (rankC S)

/-- The first element whose rank in `rk` is `m`, if any. -/
def elemOf (rk : Array ℕ) (m : ℕ) : Option (Fin S.card) :=
  (List.finRange S.card).find? fun y => rk[y.1]?.getD 0 == m

/-- The table of a presented structure whose elements have the ranks `rk`: a number, or
a pair of numbers, is in relation `R` when the element, or the pair of elements, of these
ranks is. -/
def tableC (rk : Array ℕ) : Table where
  u R m :=
    match elemOf S rk m with
    | some y => S.relBool R ![y]
    | none => false
  b R m₁ m₂ :=
    match elemOf S rk m₁, elemOf S rk m₂ with
    | some y₁, some y₂ => S.relBool R ![y₁, y₂]
    | _, _ => false

/-- Whether distinct elements have distinct ranks in `rk`. -/
def ranksInjective (rk : Array ℕ) : Bool :=
  (List.finRange S.card).all fun x => (List.finRange S.card).all fun y =>
    !(rk[x.1]?.getD 0 == rk[y.1]?.getD 0) || x == y

/-- The decoder: when distinct elements have distinct ranks, the instance a presented
structure represents, its elements numbered by their rank; `none` otherwise. -/
def decode : Option Problem.Instance :=
  if ranksInjective S (ranks S) then some (read S.card (tableC S (ranks S))) else none

theorem rankOf_pres (x : Fin S.card) : rankOf (Fin S.card) x = rankC S x := by
  unfold rankOf rankC
  change Nat.card {y : Fin S.card // S.relBool maLt ![y, x] = true} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem ranks_getD (y : Fin S.card) : (ranks S)[y.1]?.getD 0 = rankC S y := by
  simp [ranks]

theorem ranksInjective_iff :
    ranksInjective S (ranks S) = true ↔ Function.Injective (rankC S) := by
  simp only [ranksInjective, List.all_eq_true, List.mem_finRange, true_implies, ranks_getD,
    Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq, ne_eq]
  constructor
  · intro h x y hxy
    rcases h x y with h | h
    · exact absurd hxy h
    · exact h
  · intro h x y
    by_cases hxy : rankC S x = rankC S y
    · exact Or.inr (h hxy)
    · exact Or.inl hxy

variable {S}

theorem elemOf_eq_some (hinj : Function.Injective (rankC S)) (m : ℕ) (y : Fin S.card) :
    elemOf S (ranks S) m = some y ↔ rankC S y = m := by
  constructor
  · intro h
    have := List.find?_some h
    simpa [ranks_getD] using this
  · intro h
    obtain ⟨y', hy'⟩ : ∃ y', elemOf S (ranks S) m = some y' := by
      apply Option.isSome_iff_exists.mp
      rw [elemOf, List.find?_isSome]
      exact ⟨y, List.mem_finRange y, by simp [ranks_getD, h]⟩
    have := List.find?_some hy'
    simp only [ranks_getD, beq_iff_eq] at this
    rw [hy', hinj (this.trans h.symm)]

theorem elemOf_eq_none (hinj : Function.Injective (rankC S)) (m : ℕ) :
    elemOf S (ranks S) m = none ↔ ∀ y, rankC S y ≠ m := by
  constructor
  · intro h y hy
    rw [← elemOf_eq_some hinj] at hy
    rw [h] at hy
    cases hy
  · intro h
    cases h' : elemOf S (ranks S) m with
    | none => rfl
    | some y => exact absurd ((elemOf_eq_some hinj m y).mp h') (h y)

theorem tableOf_pres (hinj : Function.Injective (rankC S)) :
    tableOf (Fin S.card) = tableC S (ranks S) := by
  unfold tableOf tableC
  congr 1
  · funext R m
    simp only [rankOf_pres, FinPresentation.relMap_iff]
    cases h : elemOf S (ranks S) m with
    | none =>
      rw [elemOf_eq_none hinj] at h
      simp only [decide_eq_false_iff_not, not_exists, not_and]
      exact fun a ha => absurd ha (h a)
    | some y =>
      rw [elemOf_eq_some hinj] at h
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      constructor
      · rintro ⟨a, ha, hR⟩
        rwa [← hinj (ha.trans h.symm)]
      · exact fun hR => ⟨y, h, hR⟩
  · funext R m₁ m₂
    simp only [rankOf_pres, FinPresentation.relMap_iff]
    cases h₁ : elemOf S (ranks S) m₁ with
    | none =>
      rw [elemOf_eq_none hinj] at h₁
      simp only [decide_eq_false_iff_not, not_exists, not_and]
      exact fun a _ ha => absurd ha (h₁ a)
    | some y₁ =>
      cases h₂ : elemOf S (ranks S) m₂ with
      | none =>
        rw [elemOf_eq_none hinj] at h₂
        simp only [decide_eq_false_iff_not, not_exists, not_and]
        exact fun _ a _ ha => absurd ha (h₂ a)
      | some y₂ =>
        rw [elemOf_eq_some hinj] at h₁ h₂
        rw [Bool.eq_iff_iff, decide_eq_true_iff]
        constructor
        · rintro ⟨a₁, a₂, ha₁, ha₂, hR⟩
          rwa [← hinj (ha₁.trans h₁.symm), ← hinj (ha₂.trans h₂.symm)]
        · exact fun hR => ⟨y₁, y₂, h₁, h₂, hR⟩

theorem instOf_pres (hinj : Function.Injective (rankC S)) :
    instOf (Fin S.card) = read S.card (tableC S (ranks S)) := by
  unfold instOf
  rw [tableOf_pres hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem rankC_lt (htr : ∀ x y z : Fin S.card, S.relBool maLt ![x, y] = true →
      S.relBool maLt ![y, z] = true → S.relBool maLt ![x, z] = true)
    (hirr : ∀ x : Fin S.card, S.relBool maLt ![x, x] ≠ true)
    {x y : Fin S.card} (h : S.relBool maLt ![x, y] = true) : rankC S x < rankC S y := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨x, by simp [h], by simpa using hirr x⟩
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact htr z x y hz h

theorem rankC_injective (hW : wellFormed (Fin S.card)) : Function.Injective (rankC S) := by
  have hW' : Fin S.card ⊨ wfSentence := hW
  rw [realize_wfSentence] at hW'
  obtain ⟨hirr, htr, htot⟩ := hW'
  simp only [FinPresentation.relMap_iff] at hirr htr htot
  intro x y hxy
  rcases htot x y with h | h | h
  · exact absurd hxy (rankC_lt htr hirr h).ne
  · exact h
  · exact absurd hxy (rankC_lt htr hirr h).ne'

end Decoder

/-- The decoding of presented structures into inputs of `MA^RA_dec`. -/
def decoding : Decoding L wellFormed Problem.IsYes problem where
  dec := decode
  sound S i hi := by
    unfold decode at hi
    split at hi
    · next h =>
      simp only [Option.mem_def, Option.some.injEq] at hi
      subst hi
      change _ ↔ Problem.IsYes (instOf (Fin S.card))
      rw [instOf_pres ((ranksInjective_iff S).mp h)]
    · simp at hi
  total S _ hW := by
    unfold decode
    simp [(ranksInjective_iff S).mpr (rankC_injective hW)]


/-! ### The encoding -/

/-- The argument `b` of a query node (`false`: the first or only one, `true`: the
second one). -/
def childAt : RAExpr → Bool → Option RAExpr
  | .selEq _ _ q, false => some q
  | .selConst _ _ q, false => some q
  | .proj _ q, false => some q
  | .prod q _, false => some q
  | .prod _ q, true => some q
  | .union q _, false => some q
  | .union _ q, true => some q
  | .diff q _, false => some q
  | .diff _ q, true => some q
  | _, _ => none

/-- The node of `q` at a path, the path listing the arguments taken, from the node up
to the root. -/
def sub (q : RAExpr) : List Bool → Option RAExpr
  | [] => some q
  | b :: p => (sub q p).bind fun r => childAt r b

/-- The paths of the nodes of a query. -/
def paths : RAExpr → Finset (List Bool)
  | .rel _ => {[]}
  | .const _ => {[]}
  | .selEq _ _ q => insert [] ((paths q).image (· ++ [false]))
  | .selConst _ _ q => insert [] ((paths q).image (· ++ [false]))
  | .proj _ q => insert [] ((paths q).image (· ++ [false]))
  | .prod q₁ q₂ => insert [] ((paths q₁).image (· ++ [false]) ∪ (paths q₂).image (· ++ [true]))
  | .union q₁ q₂ => insert [] ((paths q₁).image (· ++ [false]) ∪ (paths q₂).image (· ++ [true]))
  | .diff q₁ q₂ => insert [] ((paths q₁).image (· ++ [false]) ∪ (paths q₂).image (· ++ [true]))

/-- The constants occurring in a query. -/
def qConsts : RAExpr → Finset ℕ
  | .rel _ => ∅
  | .const c => {c}
  | .selEq _ _ q => qConsts q
  | .selConst _ c q => insert c (qConsts q)
  | .proj _ q => qConsts q
  | .prod q₁ q₂ => qConsts q₁ ∪ qConsts q₂
  | .union q₁ q₂ => qConsts q₁ ∪ qConsts q₂
  | .diff q₁ q₂ => qConsts q₁ ∪ qConsts q₂

/-- The constants occurring in an input: in the query, the database and the tuple. -/
def consts (i : Problem.Instance) : Finset ℕ :=
  qConsts i.query ∪ i.db.biUnion (fun f => f.2.toFinset) ∪ i.tuple.toFinset

/-- The length of the projection list of the node at path `p` (`0` if it is not a
projection). -/
def projLen (q : RAExpr) (p : List Bool) : ℕ :=
  match sub q p with
  | some (.proj is _) => is.length
  | _ => 0

/-- The elements of an encoded input. -/
inductive Elt where
  /-- The bit position `k`. -/
  | bit (k : ℕ)
  /-- The schema symbol `k`. -/
  | sym (k : ℕ)
  /-- The constant `c`. -/
  | cst (c : ℕ)
  /-- The query node at path `p`. -/
  | node (p : List Bool)
  /-- The fact `f`. -/
  | fact (f : Problem.Fact)
  /-- The `j`-th entry of the tuple of the fact `f`. -/
  | fent (f : Problem.Fact) (j : ℕ)
  /-- The `j`-th entry of the projection list of the node at path `p`. -/
  | pent (p : List Bool) (j : ℕ)
  /-- The `j`-th entry of the tuple `a`. -/
  | ans (j : ℕ)
  deriving DecidableEq

/-- The sort key of an element, a list of numbers: the order `lt` compares keys
lexicographically. The first number is the sort of the element. -/
def key : Elt → List ℕ
  | .bit k => [0, k]
  | .sym k => [1, k]
  | .cst c => [2, c]
  | .node p => 3 :: p.map Bool.toNat
  | .fact f => 4 :: f.1 :: f.2
  | .fent f j => 5 :: j :: f.1 :: f.2
  | .pent p j => 6 :: j :: p.map Bool.toNat
  | .ans j => [7, j]

/-- The universe of the encoding of an input: its bit positions `0, …, size - 1`, its
schema symbols, its constants, its query nodes, its facts, and the entries of its
lists. -/
def elts (i : Problem.Instance) : Finset Elt :=
  (Finset.range (Problem.size i)).image .bit ∪ (Finset.range i.schema.length).image .sym ∪
    (consts i).image .cst ∪ (paths i.query).image .node ∪ i.db.image .fact ∪
    i.db.biUnion (fun f => (Finset.range f.2.length).image (.fent f)) ∪
    (paths i.query).biUnion (fun p => (Finset.range (projLen i.query p)).image (.pent p)) ∪
    (Finset.range i.tuple.length).image .ans

/-- The query node an element is (if any). -/
def nodeQ (i : Problem.Instance) : Elt → Option RAExpr
  | .node p => sub i.query p
  | _ => none

/-- The operator of a query node, as a number (`0` for elements that are not nodes). -/
def kindOf (i : Problem.Instance) (e : Elt) : ℕ :=
  match nodeQ i e with
  | some (.rel _) => 1
  | some (.const _) => 2
  | some (.selEq _ _ _) => 3
  | some (.selConst _ _ _) => 4
  | some (.proj _ _) => 5
  | some (.prod _ _) => 6
  | some (.union _ _) => 7
  | some (.diff _ _) => 8
  | none => 0

/-- The number written by `numA` on an element: the arity of a schema symbol, the
(first) position of a selection, or a position of a projection list. -/
def numAOf (i : Problem.Instance) : Elt → ℕ
  | .node p =>
    match sub i.query p with
    | some (.selEq a _ _) => a
    | some (.selConst a _ _) => a
    | _ => 0
  | .pent p j =>
    match sub i.query p with
    | some (.proj is _) => is.getD j 0
    | _ => 0
  | .sym s => i.schema.getD s 0
  | _ => 0

/-- The number written by `numB` on an element: the second position of `σ_{i=j}`. -/
def numBOf (i : Problem.Instance) : Elt → ℕ
  | .node p =>
    match sub i.query p with
    | some (.selEq _ b _) => b
    | _ => 0
  | _ => 0

/-- The relation symbol of a node `R` or of a fact. -/
def symNumOf (i : Problem.Instance) : Elt → ℕ
  | .node p =>
    match sub i.query p with
    | some (.rel R) => R
    | _ => 0
  | .fact f => f.1
  | _ => 0

/-- The constant carried by an element: by a node `{⟨c⟩}` or `σ_{i=c}`, or by an
entry of a fact or of the tuple `a`. -/
def valOf (i : Problem.Instance) : Elt → Option ℕ
  | .node p =>
    match sub i.query p with
    | some (.const c) => some c
    | some (.selConst _ c _) => some c
    | _ => none
  | .fent f j => some (f.2.getD j 0)
  | .ans j => some (i.tuple.getD j 0)
  | _ => none

/-- The owner of a list entry. -/
def ownerOf : Elt → Option Elt
  | .fent f _ => some (.fact f)
  | .pent p _ => some (.node p)
  | _ => none

/-- The sort of an element, as a number. -/
def sortOf : Elt → ℕ
  | .bit _ => 0
  | .sym _ => 1
  | .cst _ => 2
  | .node _ => 3
  | .fact _ => 4
  | .fent _ _ => 5
  | .pent _ _ => 6
  | .ans _ => 7

/-- The relations of the encoding of an input, on element descriptors. -/
def encRel (i : Problem.Instance) : ∀ {n}, L.Relations n → (Fin n → Elt) → Bool
  | _, .lt, x => decide (key (x 0) < key (x 1))
  | _, .bit, x => sortOf (x 0) == 0
  | _, .sym, x => sortOf (x 0) == 1
  | _, .fact, x => sortOf (x 0) == 4
  | _, .ans, x => sortOf (x 0) == 7
  | _, .root, x => x 0 == .node []
  | _, .kRel, x => kindOf i (x 0) == 1
  | _, .kConst, x => kindOf i (x 0) == 2
  | _, .kSelEq, x => kindOf i (x 0) == 3
  | _, .kSelConst, x => kindOf i (x 0) == 4
  | _, .kProj, x => kindOf i (x 0) == 5
  | _, .kProd, x => kindOf i (x 0) == 6
  | _, .kUnion, x => kindOf i (x 0) == 7
  | _, .kDiff, x => kindOf i (x 0) == 8
  | _, .numA, x =>
    match x 1 with
    | .bit k => (numAOf i (x 0)).testBit k
    | _ => false
  | _, .numB, x =>
    match x 1 with
    | .bit k => (numBOf i (x 0)).testBit k
    | _ => false
  | _, .symBelow, x =>
    match x 1 with
    | .sym s => decide (s < symNumOf i (x 0))
    | _ => false
  | _, .val, x =>
    match x 1 with
    | .cst c => valOf i (x 0) == some c
    | _ => false
  | _, .child₁, x =>
    match x 0, x 1 with
    | .node p, .node p' => p' == false :: p
    | _, _ => false
  | _, .child₂, x =>
    match x 0, x 1 with
    | .node p, .node p' => p' == true :: p
    | _, _ => false
  | _, .entry, x => ownerOf (x 0) == some (x 1)

/-! ### Size bounds -/

theorem sub_append (q : RAExpr) (p : List Bool) (b : Bool) :
    sub q (p ++ [b]) = (childAt q b).bind fun r => sub r p := by
  induction p with
  | nil => simp [sub]
  | cons c p ih => simp [sub, ih, Option.bind_assoc]

theorem mem_paths (q : RAExpr) (p : List Bool) : p ∈ paths q ↔ (sub q p).isSome := by
  induction q generalizing p with
  | rel R =>
    rcases List.eq_nil_or_concat p with rfl | ⟨p', b, rfl⟩
    · simp [paths, sub]
    · simp [paths, sub_append, childAt]
  | const c =>
    rcases List.eq_nil_or_concat p with rfl | ⟨p', b, rfl⟩
    · simp [paths, sub]
    · simp [paths, sub_append, childAt]
  | selEq a b q ih =>
    rcases List.eq_nil_or_concat p with rfl | ⟨p', c, rfl⟩
    · simp [paths, sub]
    · cases c <;> simp [paths, sub_append, childAt, ih]
  | selConst a c q ih =>
    rcases List.eq_nil_or_concat p with rfl | ⟨p', d, rfl⟩
    · simp [paths, sub]
    · cases d <;> simp [paths, sub_append, childAt, ih]
  | proj is q ih =>
    rcases List.eq_nil_or_concat p with rfl | ⟨p', d, rfl⟩
    · simp [paths, sub]
    · cases d <;> simp [paths, sub_append, childAt, ih]
  | prod q₁ q₂ ih₁ ih₂ =>
    rcases List.eq_nil_or_concat p with rfl | ⟨p', d, rfl⟩
    · simp [paths, sub]
    · cases d <;> simp [paths, sub_append, childAt, ih₁, ih₂]
  | union q₁ q₂ ih₁ ih₂ =>
    rcases List.eq_nil_or_concat p with rfl | ⟨p', d, rfl⟩
    · simp [paths, sub]
    · cases d <;> simp [paths, sub_append, childAt, ih₁, ih₂]
  | diff q₁ q₂ ih₁ ih₂ =>
    rcases List.eq_nil_or_concat p with rfl | ⟨p', d, rfl⟩
    · simp [paths, sub]
    · cases d <;> simp [paths, sub_append, childAt, ih₁, ih₂]

theorem one_le_bitLength (n : ℕ) : 1 ≤ bitLength n := by
  simp [bitLength]

theorem length_le_listSize (l : List ℕ) : l.length ≤ listSize l := by
  induction l with
  | nil => simp [listSize]
  | cons a l ih =>
    have := one_le_bitLength a
    simp only [listSize, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

theorem bitLength_le_listSize {l : List ℕ} {a : ℕ} (h : a ∈ l) : bitLength a ≤ listSize l := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := bitLength) h)
  simp only [listSize]
  omega

theorem card_paths_le (q : RAExpr) : (paths q).card ≤ q.size := by
  induction q with
  | rel R => simp [paths, RAExpr.size]
  | const c => simp [paths, RAExpr.size]
  | selEq a b q ih =>
    simp only [paths, RAExpr.size]
    have := Finset.card_insert_le [] ((paths q).image (· ++ [false]))
    have := Finset.card_image_le (s := paths q) (f := (· ++ [false]))
    omega
  | selConst a c q ih =>
    simp only [paths, RAExpr.size]
    have := Finset.card_insert_le [] ((paths q).image (· ++ [false]))
    have := Finset.card_image_le (s := paths q) (f := (· ++ [false]))
    omega
  | proj is q ih =>
    simp only [paths, RAExpr.size]
    have := Finset.card_insert_le [] ((paths q).image (· ++ [false]))
    have := Finset.card_image_le (s := paths q) (f := (· ++ [false]))
    omega
  | prod q₁ q₂ ih₁ ih₂ =>
    simp only [paths, RAExpr.size]
    have := Finset.card_insert_le []
      ((paths q₁).image (· ++ [false]) ∪ (paths q₂).image (· ++ [true]))
    have := Finset.card_union_le ((paths q₁).image (· ++ [false])) ((paths q₂).image (· ++ [true]))
    have := Finset.card_image_le (s := paths q₁) (f := (· ++ [false]))
    have := Finset.card_image_le (s := paths q₂) (f := (· ++ [true]))
    omega
  | union q₁ q₂ ih₁ ih₂ =>
    simp only [paths, RAExpr.size]
    have := Finset.card_insert_le []
      ((paths q₁).image (· ++ [false]) ∪ (paths q₂).image (· ++ [true]))
    have := Finset.card_union_le ((paths q₁).image (· ++ [false])) ((paths q₂).image (· ++ [true]))
    have := Finset.card_image_le (s := paths q₁) (f := (· ++ [false]))
    have := Finset.card_image_le (s := paths q₂) (f := (· ++ [true]))
    omega
  | diff q₁ q₂ ih₁ ih₂ =>
    simp only [paths, RAExpr.size]
    have := Finset.card_insert_le []
      ((paths q₁).image (· ++ [false]) ∪ (paths q₂).image (· ++ [true]))
    have := Finset.card_union_le ((paths q₁).image (· ++ [false])) ((paths q₂).image (· ++ [true]))
    have := Finset.card_image_le (s := paths q₁) (f := (· ++ [false]))
    have := Finset.card_image_le (s := paths q₂) (f := (· ++ [true]))
    omega

theorem card_qConsts_le (q : RAExpr) : (qConsts q).card ≤ q.size := by
  induction q with
  | rel R => simp [qConsts, RAExpr.size]
  | const c => simp [qConsts, RAExpr.size]
  | selEq a b q ih => simp only [qConsts, RAExpr.size]; omega
  | selConst a c q ih =>
    simp only [qConsts, RAExpr.size]
    have := Finset.card_insert_le c (qConsts q)
    have := one_le_bitLength c
    omega
  | proj is q ih => simp only [qConsts, RAExpr.size]; omega
  | prod q₁ q₂ ih₁ ih₂ =>
    simp only [qConsts, RAExpr.size]
    have := Finset.card_union_le (qConsts q₁) (qConsts q₂)
    omega
  | union q₁ q₂ ih₁ ih₂ =>
    simp only [qConsts, RAExpr.size]
    have := Finset.card_union_le (qConsts q₁) (qConsts q₂)
    omega
  | diff q₁ q₂ ih₁ ih₂ =>
    simp only [qConsts, RAExpr.size]
    have := Finset.card_union_le (qConsts q₁) (qConsts q₂)
    omega

theorem childAt_size {q r : RAExpr} {b : Bool} (h : childAt q b = some r) :
    r.size < q.size := by
  cases q <;> cases b <;> simp only [childAt, reduceCtorEq, Option.some.injEq] at h <;>
    subst h <;> simp only [RAExpr.size] <;> omega

theorem sub_size {q r : RAExpr} {p : List Bool} (h : sub q p = some r) : r.size ≤ q.size := by
  induction p generalizing r with
  | nil => simp only [sub, Option.some.injEq] at h; subst h; exact le_rfl
  | cons b p ih =>
    simp only [sub, Option.bind_eq_some_iff] at h
    obtain ⟨r', h₁, h₂⟩ := h
    exact (childAt_size h₂).le.trans (ih h₁)

theorem projLen_le (q : RAExpr) (p : List Bool) : projLen q p ≤ q.size := by
  unfold projLen
  split
  · next is r h =>
    have h1 := sub_size h
    have h2 := length_le_listSize is
    simp only [RAExpr.size] at h1
    omega
  · omega

theorem term_le_databaseSize {I : Database} {f : Problem.Fact} (hf : f ∈ I) :
    bitLength f.1 + listSize f.2 ≤ databaseSize I := by
  have := Finset.single_le_sum (f := fun f : Problem.Fact => bitLength f.1 + listSize f.2)
    (fun _ _ => Nat.zero_le _) hf
  simp only [databaseSize]
  omega

theorem card_db_le (I : Database) : I.card ≤ databaseSize I := by
  have : ∑ f ∈ I, 1 ≤ ∑ f ∈ I, (bitLength f.1 + listSize f.2) :=
    Finset.sum_le_sum fun f _ => by have := one_le_bitLength f.1; omega
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at this
  simp only [databaseSize]
  omega

theorem sum_length_le (I : Database) : ∑ f ∈ I, f.2.length ≤ databaseSize I := by
  have : ∑ f ∈ I, f.2.length ≤ ∑ f ∈ I, (bitLength f.1 + listSize f.2) :=
    Finset.sum_le_sum fun f _ => by have := length_le_listSize f.2; omega
  simp only [databaseSize]
  omega

theorem card_consts_le (i : Problem.Instance) : (consts i).card ≤ Problem.size i := by
  unfold consts
  have h1 := Finset.card_union_le (qConsts i.query ∪ i.db.biUnion (fun f => f.2.toFinset))
    i.tuple.toFinset
  have h2 := Finset.card_union_le (qConsts i.query) (i.db.biUnion (fun f => f.2.toFinset))
  have h3 := Finset.card_biUnion_le (s := i.db) (t := fun f => f.2.toFinset)
  have h4 : ∑ f ∈ i.db, f.2.toFinset.card ≤ ∑ f ∈ i.db, f.2.length :=
    Finset.sum_le_sum fun f _ => List.toFinset_card_le f.2
  have h5 := sum_length_le i.db
  have h6 := card_qConsts_le i.query
  have h7 := List.toFinset_card_le i.tuple
  have h8 := length_le_listSize i.tuple
  simp only [Problem.size]
  omega

theorem card_elts_le (i : Problem.Instance) :
    (elts i).card ≤ 8 * (Problem.size i + 1) ^ 2 := by
  set s := Problem.size i with hs
  have hQ : i.query.size ≤ s := by simp only [hs, Problem.size]; omega
  have hD : databaseSize i.db ≤ s := by simp only [hs, Problem.size]; omega
  have hS : listSize i.schema ≤ s := by simp only [hs, Problem.size]; omega
  have hT : listSize i.tuple ≤ s := by simp only [hs, Problem.size]; omega
  have c1 : ((Finset.range s).image Elt.bit).card ≤ s :=
    Finset.card_image_le.trans (by simp)
  have c2 : ((Finset.range i.schema.length).image Elt.sym).card ≤ s :=
    Finset.card_image_le.trans (by simpa using (length_le_listSize i.schema).trans hS)
  have c3 : ((consts i).image Elt.cst).card ≤ s :=
    Finset.card_image_le.trans (card_consts_le i)
  have c4 : ((paths i.query).image Elt.node).card ≤ s :=
    Finset.card_image_le.trans ((card_paths_le _).trans hQ)
  have c5 : (i.db.image Elt.fact).card ≤ s :=
    Finset.card_image_le.trans ((card_db_le _).trans hD)
  have c6 : (i.db.biUnion (fun f => (Finset.range f.2.length).image (Elt.fent f))).card ≤ s := by
    refine Finset.card_biUnion_le.trans ?_
    refine le_trans ?_ ((sum_length_le i.db).trans hD)
    exact Finset.sum_le_sum fun f _ => Finset.card_image_le.trans (by simp)
  have c7 : ((paths i.query).biUnion
      (fun p => (Finset.range (projLen i.query p)).image (Elt.pent p))).card ≤ s * s := by
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ s fun p _ =>
      Finset.card_image_le.trans (by simpa using (projLen_le _ _).trans hQ)).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_paths_le _).trans hQ)
  have c8 : ((Finset.range i.tuple.length).image Elt.ans).card ≤ s :=
    Finset.card_image_le.trans (by simpa using (length_le_listSize i.tuple).trans hT)
  unfold elts
  rw [← hs]
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _).trans ?_
  have e1 := Finset.card_union_le
    ((Finset.range s).image Elt.bit ∪ (Finset.range i.schema.length).image Elt.sym ∪
      (consts i).image Elt.cst ∪ (paths i.query).image Elt.node)
    (i.db.image Elt.fact)
  have e2 := Finset.card_union_le
    ((Finset.range s).image Elt.bit ∪ (Finset.range i.schema.length).image Elt.sym ∪
      (consts i).image Elt.cst) ((paths i.query).image Elt.node)
  have e3 := Finset.card_union_le
    ((Finset.range s).image Elt.bit ∪ (Finset.range i.schema.length).image Elt.sym)
      ((consts i).image Elt.cst)
  have e4 := Finset.card_union_le
    ((Finset.range s).image Elt.bit) ((Finset.range i.schema.length).image Elt.sym)
  nlinarith

theorem size_le_card_elts (i : Problem.Instance) : Problem.size i ≤ (elts i).card := by
  have h : (Finset.range (Problem.size i)).image Elt.bit ⊆ elts i := by
    intro e he
    unfold elts
    simp only [Finset.mem_union]
    tauto
  have := Finset.card_le_card h
  rwa [Finset.card_image_of_injective _ (fun a b h => by cases h; rfl), Finset.card_range]
    at this

/-- **The encoding of `MA^RA_dec` inputs.** The universe is `Spec.elts`, ordered by
`Spec.key`; the relations are `Spec.encRel`. -/
def encoding : Encoding L Problem.Instance where
  size := Problem.size
  Univ i := {e : Elt // e ∈ elts i}
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool i {_} R x := encRel i R (fun j => (x j).1)
  card_le := ⟨8, 2, fun i => by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact card_elts_le i⟩
  le_card := ⟨1, 1, fun i => by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    have := size_le_card_elts i
    rw [pow_one]
    omega⟩

theorem encoding_size : encoding.size = Problem.size := rfl

/-! ### Well-formedness of encoded inputs -/

theorem key_injective : Function.Injective key := by
  intro a b h
  have hb : Function.Injective (List.map Bool.toNat) := List.map_injective_iff.mpr (fun a b h => by cases a <;> cases b <;> simp_all)
  cases a <;> cases b <;> simp_all [key, hb.eq_iff, Prod.ext_iff]

theorem relMap_lt_enc (i : Problem.Instance) (a b : encoding.Univ i) :
    RelMap maLt ![a, b] ↔ key a.1 < key b.1 := by
  change decide (key a.1 < key b.1) = true ↔ _
  simp

theorem wellFormed_enc (i : Problem.Instance) : wellFormed (encoding.Univ i) := by
  change encoding.Univ i ⊨ wfSentence
  rw [realize_wfSentence]
  simp only [relMap_lt_enc]
  refine ⟨fun x => lt_irrefl _, fun x y z => lt_trans, fun x y => ?_⟩
  rcases lt_trichotomy (key x.1) (key y.1) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (Subtype.ext (key_injective h)))
  · exact Or.inr (Or.inr h)

/-! ### Ranks in an encoded input -/

section Rank

variable (i : Problem.Instance)

/-- The rank of an element in the encoding of `i`. -/
def idx (e : Elt) : ℕ := ((elts i).filter fun y => key y < key e).card

variable {i}

theorem idx_lt_idx {e e' : Elt} (he : e ∈ elts i) (h : key e < key e') : idx i e < idx i e' := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨e, by simp [he, h], by simp⟩
  · intro y hy
    simp only [Finset.mem_filter] at hy ⊢
    exact ⟨hy.1, hy.2.trans h⟩

theorem idx_lt_card {e : Elt} (he : e ∈ elts i) : idx i e < (elts i).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
  exact ⟨e, he, by simp⟩

theorem idx_lt_iff {e e' : Elt} (he : e ∈ elts i) (he' : e' ∈ elts i) :
    idx i e < idx i e' ↔ key e < key e' := by
  refine ⟨fun h => ?_, idx_lt_idx he⟩
  rcases lt_trichotomy (key e) (key e') with h' | h' | h'
  · exact h'
  · rw [key_injective h'] at h
    exact absurd h (lt_irrefl _)
  · exact absurd (idx_lt_idx he' h') (not_lt.mpr h.le)

theorem idx_inj {e e' : Elt} (he : e ∈ elts i) (he' : e' ∈ elts i) (h : idx i e = idx i e') :
    e = e' := by
  rcases lt_trichotomy (key e) (key e') with h' | h' | h'
  · exact absurd h (idx_lt_idx he h').ne
  · exact key_injective h'
  · exact absurd h (idx_lt_idx he' h').ne'

theorem idx_surj {m : ℕ} (hm : m < (elts i).card) : ∃ e ∈ elts i, idx i e = m := by
  obtain ⟨e, he, h⟩ := Finset.surj_on_of_inj_on_of_card_le (s := elts i)
    (t := Finset.range (elts i).card) (fun e _ => idx i e)
    (fun e he => Finset.mem_range.mpr (idx_lt_card he))
    (fun e e' he he' h => idx_inj he he' h) (by simp) m (Finset.mem_range.mpr hm)
  exact ⟨e, he, h.symm⟩

theorem card_univ_enc : Nat.card (encoding.Univ i) = (elts i).card := by
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_coe _

theorem rankOf_enc (a : encoding.Univ i) : rankOf (encoding.Univ i) a = idx i a.1 := by
  unfold rankOf idx
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr ((Equiv.subtypeEquivRight fun y => relMap_lt_enc i y a).trans
    ((Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ elts i) (fun y => key y < key a.1)).trans
      (Equiv.subtypeEquivRight fun y => ?_)))
  simp

/-- The table of the encoding of `i`. -/
noncomputable abbrev T (i : Problem.Instance) : Table := tableOf (encoding.Univ i)

/-- The number of elements of the encoding of `i`. -/
abbrev NN (i : Problem.Instance) : ℕ := (elts i).card

theorem relMap_enc₁ (R : L.Relations 1) (a : encoding.Univ i) :
    RelMap R ![a] ↔ encRel i R ![a.1] = true := by
  change encRel i R (fun j => ((![a] : Fin 1 → encoding.Univ i) j).1) = true ↔ _
  have h : (fun j => ((![a] : Fin 1 → encoding.Univ i) j).1) = ![a.1] := by
    funext j; fin_cases j; rfl
  rw [h]

theorem relMap_enc₂ (R : L.Relations 2) (a b : encoding.Univ i) :
    RelMap R ![a, b] ↔ encRel i R ![a.1, b.1] = true := by
  change encRel i R (fun j => ((![a, b] : Fin 2 → encoding.Univ i) j).1) = true ↔ _
  have h : (fun j => ((![a, b] : Fin 2 → encoding.Univ i) j).1) = ![a.1, b.1] := by
    funext j; fin_cases j <;> rfl
  rw [h]

theorem r1_iff (R : L.Relations 1) (m : ℕ) :
    r1 (T i) R m = true ↔ ∃ e ∈ elts i, idx i e = m ∧ encRel i R ![e] = true := by
  unfold r1 T tableOf
  simp only [decide_eq_true_eq, relMap_enc₁, rankOf_enc]
  constructor
  · rintro ⟨a, ha, hR⟩
    exact ⟨a.1, a.2, ha, hR⟩
  · rintro ⟨e, he, h, hR⟩
    exact ⟨⟨e, he⟩, h, hR⟩

theorem r2_iff (R : L.Relations 2) (m₁ m₂ : ℕ) :
    r2 (T i) R m₁ m₂ = true ↔ ∃ e₁ ∈ elts i, ∃ e₂ ∈ elts i, idx i e₁ = m₁ ∧ idx i e₂ = m₂ ∧
      encRel i R ![e₁, e₂] = true := by
  unfold r2 T tableOf
  simp only [decide_eq_true_eq, relMap_enc₂, rankOf_enc]
  constructor
  · rintro ⟨a, b, ha, hb, hR⟩
    exact ⟨a.1, a.2, b.1, b.2, ha, hb, hR⟩
  · rintro ⟨e₁, he₁, e₂, he₂, h₁, h₂, hR⟩
    exact ⟨⟨e₁, he₁⟩, ⟨e₂, he₂⟩, h₁, h₂, hR⟩

theorem r1_idx (R : L.Relations 1) {e : Elt} (he : e ∈ elts i) :
    r1 (T i) R (idx i e) = encRel i R ![e] := by
  rw [Bool.eq_iff_iff, r1_iff]
  constructor
  · rintro ⟨e', he', h, hR⟩
    rwa [← idx_inj he' he h]
  · exact fun h => ⟨e, he, rfl, h⟩

theorem r2_idx_left (R : L.Relations 2) {e₁ : Elt} (he₁ : e₁ ∈ elts i) (m : ℕ) :
    r2 (T i) R (idx i e₁) m = true ↔ ∃ e ∈ elts i, idx i e = m ∧ encRel i R ![e₁, e] = true := by
  rw [r2_iff]
  constructor
  · rintro ⟨e', he', e, he, h, rfl, hR⟩
    rw [idx_inj he' he₁ h] at hR
    exact ⟨e, he, rfl, hR⟩
  · rintro ⟨e, he, rfl, hR⟩
    exact ⟨e₁, he₁, e, he, rfl, rfl, hR⟩

theorem r2_idx_right (R : L.Relations 2) {e₂ : Elt} (he₂ : e₂ ∈ elts i) (m : ℕ) :
    r2 (T i) R m (idx i e₂) = true ↔ ∃ e ∈ elts i, idx i e = m ∧ encRel i R ![e, e₂] = true := by
  rw [r2_iff]
  constructor
  · rintro ⟨e, he, e', he', rfl, h, hR⟩
    rw [idx_inj he' he₂ h] at hR
    exact ⟨e, he, rfl, hR⟩
  · rintro ⟨e, he, rfl, hR⟩
    exact ⟨e, he, e₂, he₂, rfl, rfl, hR⟩

theorem r2_idx (R : L.Relations 2) {e₁ e₂ : Elt} (he₁ : e₁ ∈ elts i) (he₂ : e₂ ∈ elts i) :
    r2 (T i) R (idx i e₁) (idx i e₂) = encRel i R ![e₁, e₂] := by
  rw [Bool.eq_iff_iff, r2_idx_left R he₁]
  constructor
  · rintro ⟨e, he, h, hR⟩
    rwa [← idx_inj he he₂ h]
  · exact fun h => ⟨e₂, he₂, rfl, h⟩

theorem mem_sel {N : ℕ} {p : ℕ → Bool} {m : ℕ} : m ∈ sel N p ↔ m < N ∧ p m = true := by
  simp [sel]

theorem sel_eq (p : ℕ → Bool) (P : Elt → Prop)
    (hp : ∀ m, p m = true ↔ ∃ e ∈ elts i, idx i e = m ∧ P e) (g : ℕ → Elt) (n : ℕ)
    (hg : ∀ j < n, g j ∈ elts i) (hmono : ∀ j j', j < j' → j' < n → key (g j) < key (g j'))
    (hP : ∀ e ∈ elts i, P e ↔ ∃ j < n, g j = e) :
    sel (NN i) p = (List.range n).map (fun j => idx i (g j)) := by
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · exact (List.pairwise_lt_range).filter _
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro a b ha hb hab
    rw [List.mem_range] at ha hb
    exact idx_lt_idx (hg a ha) (hmono a b hab hb)
  · intro m
    rw [mem_sel, hp, List.mem_map]
    constructor
    · rintro ⟨_, e, he, rfl, hPe⟩
      obtain ⟨j, hj, rfl⟩ := (hP e he).mp hPe
      exact ⟨j, List.mem_range.mpr hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      exact ⟨idx_lt_card (hg j hj), g j, hg j hj, rfl, (hP _ (hg j hj)).mpr ⟨j, hj, rfl⟩⟩

theorem pick_eq (p : ℕ → Bool) {e₀ : Elt} (he₀ : e₀ ∈ elts i)
    (hp : ∀ m, p m = true ↔ ∃ e ∈ elts i, idx i e = m ∧ e = e₀) :
    pick (NN i) p = idx i e₀ := by
  unfold pick
  rw [sel_eq p (· = e₀) hp (fun _ => e₀) 1 (fun _ _ => he₀) (fun j j' h h' => by omega)
    (fun e _ => ⟨fun h => ⟨0, by omega, h.symm⟩, fun ⟨_, _, h⟩ => h.symm⟩)]
  rfl

end Rank

/-! ### Reading an encoded input back -/

/-- Caps the relation symbols of a query at `n`. -/
def capQ (n : ℕ) : RAExpr → RAExpr
  | .rel R => .rel (min R n)
  | .const c => .const c
  | .selEq a b q => .selEq a b (capQ n q)
  | .selConst a c q => .selConst a c (capQ n q)
  | .proj is q => .proj is (capQ n q)
  | .prod q₁ q₂ => .prod (capQ n q₁) (capQ n q₂)
  | .union q₁ q₂ => .union (capQ n q₁) (capQ n q₂)
  | .diff q₁ q₂ => .diff (capQ n q₁) (capQ n q₂)

/-- Renames the constants of a query by `g`. -/
def renQ (g : ℕ → ℕ) : RAExpr → RAExpr
  | .rel R => .rel R
  | .const c => .const (g c)
  | .selEq a b q => .selEq a b (renQ g q)
  | .selConst a c q => .selConst a (g c) (renQ g q)
  | .proj is q => .proj is (renQ g q)
  | .prod q₁ q₂ => .prod (renQ g q₁) (renQ g q₂)
  | .union q₁ q₂ => .union (renQ g q₁) (renQ g q₂)
  | .diff q₁ q₂ => .diff (renQ g q₁) (renQ g q₂)

/-- The number of nodes of a query. -/
def ncount : RAExpr → ℕ
  | .rel _ => 1
  | .const _ => 1
  | .selEq _ _ q => ncount q + 1
  | .selConst _ _ q => ncount q + 1
  | .proj _ q => ncount q + 1
  | .prod q₁ q₂ => ncount q₁ + ncount q₂ + 1
  | .union q₁ q₂ => ncount q₁ + ncount q₂ + 1
  | .diff q₁ q₂ => ncount q₁ + ncount q₂ + 1

theorem ncount_le_size (q : RAExpr) : ncount q ≤ q.size := by
  induction q <;> simp only [ncount, RAExpr.size] <;> omega

section RoundTrip

variable {i : Problem.Instance}

@[simp] theorem bit_mem {k : ℕ} : Elt.bit k ∈ elts i ↔ k < Problem.size i := by simp [elts]
@[simp] theorem sym_mem {k : ℕ} : Elt.sym k ∈ elts i ↔ k < i.schema.length := by simp [elts]
@[simp] theorem cst_mem {c : ℕ} : Elt.cst c ∈ elts i ↔ c ∈ consts i := by simp [elts]
@[simp] theorem node_mem {p : List Bool} : Elt.node p ∈ elts i ↔ p ∈ paths i.query := by
  simp [elts]
@[simp] theorem fact_mem {f : Problem.Fact} : Elt.fact f ∈ elts i ↔ f ∈ i.db := by simp [elts]
@[simp] theorem fent_mem {f : Problem.Fact} {j : ℕ} :
    Elt.fent f j ∈ elts i ↔ f ∈ i.db ∧ j < f.2.length := by simp [elts]
@[simp] theorem pent_mem {p : List Bool} {j : ℕ} :
    Elt.pent p j ∈ elts i ↔ p ∈ paths i.query ∧ j < projLen i.query p := by simp [elts]
@[simp] theorem ans_mem {j : ℕ} : Elt.ans j ∈ elts i ↔ j < i.tuple.length := by simp [elts]

theorem binRead_testBit (B n : ℕ) : binRead ((List.range B).map n.testBit) = n % 2 ^ B := by
  induction B generalizing n with
  | zero => simp [binRead, Nat.mod_one]
  | succ B ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have h : (n.testBit ∘ Nat.succ) = (n / 2).testBit := by
      funext k; simp [Nat.testBit_succ]
    rw [h, binRead, ih, pow_succ', Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;> simp [h2]

theorem mod_two_pow_eq {a s : ℕ} (h : bitLength a ≤ s) : a % 2 ^ s = a := by
  apply Nat.mod_eq_of_lt
  exact (Nat.lt_pow_succ_log_self one_lt_two a).trans_le
    (Nat.pow_le_pow_right (by norm_num) h)

theorem bits_eq :
    bits (NN i) (T i) = (List.range (Problem.size i)).map (fun k => idx i (.bit k)) := by
  refine sel_eq _ (fun e => sortOf e = 0) (fun m => by rw [r1_iff]; simp [encRel]) Elt.bit _
    (fun j hj => by simpa using hj) (fun j j' h _ => by simp [key, List.cons_lt_cons_iff, h])
    (fun e he => ?_)
  cases e <;> simp_all [sortOf]

theorem numOf_eq (R : L.Relations 2) {x : Elt} (hx : x ∈ elts i) :
    numOf (NN i) (T i) R (idx i x) =
      binRead ((List.range (Problem.size i)).map fun k => encRel i R ![x, .bit k]) := by
  unfold numOf
  rw [bits_eq, List.map_map]
  congr 1
  refine List.map_congr_left fun k hk => ?_
  rw [List.mem_range] at hk
  exact r2_idx R hx (by simpa using hk)

theorem numA_eq {x : Elt} (hx : x ∈ elts i) (h : bitLength (numAOf i x) ≤ Problem.size i) :
    numOf (NN i) (T i) maNumA (idx i x) = numAOf i x := by
  rw [numOf_eq _ hx]
  have : (fun k => encRel i maNumA ![x, .bit k]) = (numAOf i x).testBit := rfl
  rw [this, binRead_testBit, mod_two_pow_eq h]

theorem numB_eq {x : Elt} (hx : x ∈ elts i) (h : bitLength (numBOf i x) ≤ Problem.size i) :
    numOf (NN i) (T i) maNumB (idx i x) = numBOf i x := by
  rw [numOf_eq _ hx]
  have : (fun k => encRel i maNumB ![x, .bit k]) = (numBOf i x).testBit := rfl
  rw [this, binRead_testBit, mod_two_pow_eq h]

theorem syms_eq :
    syms (NN i) (T i) = (List.range i.schema.length).map (fun k => idx i (.sym k)) := by
  refine sel_eq _ (fun e => sortOf e = 1) (fun m => by rw [r1_iff]; simp [encRel]) Elt.sym _
    (fun j hj => by simpa using hj) (fun j j' h _ => by simp [key, List.cons_lt_cons_iff, h])
    (fun e he => ?_)
  cases e <;> simp_all [sortOf]

theorem length_filter_range_lt (R n : ℕ) :
    ((List.range n).filter fun k => decide (k < R)).length = min R n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : n < R <;> simp [h] <;> omega

theorem symOf_eq {x : Elt} (hx : x ∈ elts i) :
    symOf (NN i) (T i) (idx i x) = min (symNumOf i x) i.schema.length := by
  unfold symOf
  rw [syms_eq, List.filter_map, List.length_map, ← length_filter_range_lt]
  congr 1
  refine List.filter_congr fun k hk => ?_
  rw [List.mem_range] at hk
  rw [Function.comp_apply, r2_idx _ hx (by simpa using hk)]
  rfl

theorem cstOf_eq {x : Elt} (hx : x ∈ elts i) {c : ℕ} (hv : valOf i x = some c)
    (hc : c ∈ consts i) : cstOf (NN i) (T i) (idx i x) = idx i (.cst c) := by
  refine pick_eq _ (by simpa using hc) fun m => ?_
  rw [r2_idx_left _ hx]
  refine exists_congr fun e => and_congr_right fun _ => and_congr_right fun _ => ?_
  cases e <;> simp [encRel, hv]
  exact eq_comm

theorem child₁_eq {p : List Bool} (hp : p ∈ paths i.query) (hc : false :: p ∈ paths i.query) :
    pick (NN i) (r2 (T i) maChild₁ (idx i (.node p))) = idx i (.node (false :: p)) := by
  refine pick_eq _ (by simpa using hc) fun m => ?_
  rw [r2_idx_left _ (by simpa using hp)]
  refine exists_congr fun e => and_congr_right fun _ => and_congr_right fun _ => ?_
  cases e <;> simp [encRel]

theorem child₂_eq {p : List Bool} (hp : p ∈ paths i.query) (hc : true :: p ∈ paths i.query) :
    pick (NN i) (r2 (T i) maChild₂ (idx i (.node p))) = idx i (.node (true :: p)) := by
  refine pick_eq _ (by simpa using hc) fun m => ?_
  rw [r2_idx_left _ (by simpa using hp)]
  refine exists_congr fun e => and_congr_right fun _ => and_congr_right fun _ => ?_
  cases e <;> simp [encRel]

theorem root_eq : pick (NN i) (r1 (T i) maRoot) = idx i (.node []) := by
  have h0 : [] ∈ paths i.query := by simp [mem_paths, sub]
  refine pick_eq _ (by simpa using h0) fun m => ?_
  rw [r1_iff]
  refine exists_congr fun e => and_congr_right fun _ => and_congr_right fun _ => ?_
  simp [encRel]

theorem entries_fact {f : Problem.Fact} (hf : f ∈ i.db) :
    entries (NN i) (T i) (idx i (.fact f)) =
      (List.range f.2.length).map (fun j => idx i (.fent f j)) := by
  refine sel_eq _ (fun e => encRel i maEntry ![e, .fact f] = true)
    (fun m => r2_idx_right _ (by simpa using hf) m) (Elt.fent f) _
    (fun j hj => by simpa using ⟨hf, hj⟩)
    (fun j j' h _ => by simp [key, List.cons_lt_cons_iff, h])
    (fun e he => ?_)
  cases e <;> simp_all [encRel, ownerOf]
  next f' j => constructor <;> intro h <;> simp_all

theorem entries_proj {p : List Bool} {is : List ℕ} {q : RAExpr}
    (hq : sub i.query p = some (.proj is q)) :
    entries (NN i) (T i) (idx i (.node p)) =
      (List.range is.length).map (fun j => idx i (.pent p j)) := by
  have hp : p ∈ paths i.query := by simp [mem_paths, hq]
  have hl : projLen i.query p = is.length := by simp [projLen, hq]
  refine sel_eq _ (fun e => encRel i maEntry ![e, .node p] = true)
    (fun m => r2_idx_right _ (by simpa using hp) m) (Elt.pent p) _
    (fun j hj => by simpa [hl] using ⟨hp, hj⟩)
    (fun j j' h _ => by simp [key, List.cons_lt_cons_iff, h])
    (fun e he => ?_)
  cases e <;> simp_all [encRel, ownerOf]
  next p' j => constructor <;> intro h <;> simp_all

theorem childAt_qConsts {q r : RAExpr} {b : Bool} (h : childAt q b = some r) :
    qConsts r ⊆ qConsts q := by
  cases q <;> cases b <;> simp only [childAt, reduceCtorEq, Option.some.injEq] at h <;>
    subst h <;> intro c hc <;> simp_all [qConsts]

theorem sub_qConsts {q r : RAExpr} {p : List Bool} (h : sub q p = some r) :
    qConsts r ⊆ qConsts q := by
  induction p generalizing r with
  | nil => simp only [sub, Option.some.injEq] at h; subst h; exact le_rfl
  | cons b p ih =>
    simp only [sub, Option.bind_eq_some_iff] at h
    obtain ⟨r', h₁, h₂⟩ := h
    exact (childAt_qConsts h₂).trans (ih h₁)

theorem qConsts_sub_consts : qConsts i.query ⊆ consts i := by
  intro c hc
  simp [consts, hc]

theorem query_size_le : i.query.size ≤ Problem.size i := by
  simp only [Problem.size]; omega

theorem sub_cons {q r : RAExpr} {p : List Bool} {b : Bool} (h : sub q p = some r) :
    sub q (b :: p) = childAt r b := by
  simp [sub, h]

theorem child₁_val {p : List Bool} (hp : p ∈ paths i.query) (hc : false :: p ∈ paths i.query) :
    ((child (NN i) (T i) maChild₁ (idx i (.node p)) : Fin _) : ℕ) = idx i (.node (false :: p)) :=
  child₁_eq hp hc

theorem child₂_val {p : List Bool} (hp : p ∈ paths i.query) (hc : true :: p ∈ paths i.query) :
    ((child (NN i) (T i) maChild₂ (idx i (.node p)) : Fin _) : ℕ) = idx i (.node (true :: p)) :=
  child₂_eq hp hc

/-- Reading the node at path `p` with a budget `n` of at least the number of nodes of the
subquery `q` at `p` gives `q`, with its constants numbered by their elements and its
relation symbols capped at the number of schema symbols, and spends exactly the number of
nodes of `q`. -/
theorem readNode_eq (q : RAExpr) : ∀ (p : List Bool), sub i.query p = some q → ∀ k n,
    ncount q ≤ n → n ≤ k → ∀ x : Fin (NN i + 1), (x : ℕ) = idx i (.node p) →
    (Coding.Budget.fixAux (readStep (NN i) (T i)) k x).raw n =
      some (renQ (fun c => idx i (.cst c)) (capQ i.schema.length q), n - ncount q) := by
  induction q with
  | rel R =>
    intro p hq k n hn hk x hx
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp only [ncount] at hn; omega⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hpe : Elt.node p ∈ elts i := by simp [mem_paths, hq]
    rw [Coding.Budget.raw_fixAux_succ]
    simp only [readStep, hx, r1_idx _ hpe, encRel, kindOf, nodeQ, hq, Matrix.cons_val_zero]
    simp only [beq_self_eq_true, ite_true, renQ, capQ, Coding.Budget.raw_pure, ncount]
    rw [symOf_eq hpe]
    simp [symNumOf, hq]
  | const c =>
    intro p hq k n hn hk x hx
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp only [ncount] at hn; omega⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hpe : Elt.node p ∈ elts i := by simp [mem_paths, hq]
    have hc : c ∈ consts i := qConsts_sub_consts (sub_qConsts hq (by simp [qConsts]))
    rw [Coding.Budget.raw_fixAux_succ]
    simp only [readStep, hx, r1_idx _ hpe, encRel, kindOf, nodeQ, hq, Matrix.cons_val_zero]
    simp only [Nat.reduceBEq, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true, renQ,
      capQ, Coding.Budget.raw_pure, ncount]
    rw [cstOf_eq hpe (by simp [valOf, hq]) hc]
    simp
  | selEq a b q ih =>
    intro p hq k n hn hk x hx
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp only [ncount] at hn; omega⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [ncount] at hn
    have hp : p ∈ paths i.query := by simp [mem_paths, hq]
    have hpe : Elt.node p ∈ elts i := by simpa using hp
    have hsz := (sub_size hq).trans query_size_le
    simp only [RAExpr.size] at hsz
    have hq' : sub i.query (false :: p) = some q := by simp [sub_cons hq, childAt]
    rw [Coding.Budget.raw_fixAux_succ]
    simp only [readStep, hx, r1_idx _ hpe, encRel, kindOf, nodeQ, hq, Matrix.cons_val_zero]
    simp only [Nat.reduceBEq, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true, renQ,
      capQ, Coding.Budget.raw_bind]
    rw [ih _ hq' k n (by omega) (by omega) _ (child₁_val hp (by simp [mem_paths, hq']))]
    simp only [Coding.Budget.raw_pure, ncount]
    rw [numA_eq hpe (by simp only [numAOf, hq]; omega),
      numB_eq hpe (by simp only [numBOf, hq]; omega)]
    simp only [numAOf, numBOf, hq, Option.some.injEq, Prod.mk.injEq, true_and]
    omega
  | selConst a c q ih =>
    intro p hq k n hn hk x hx
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp only [ncount] at hn; omega⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [ncount] at hn
    have hp : p ∈ paths i.query := by simp [mem_paths, hq]
    have hpe : Elt.node p ∈ elts i := by simpa using hp
    have hsz := (sub_size hq).trans query_size_le
    simp only [RAExpr.size] at hsz
    have hc : c ∈ consts i := qConsts_sub_consts (sub_qConsts hq (by simp [qConsts]))
    have hq' : sub i.query (false :: p) = some q := by simp [sub_cons hq, childAt]
    rw [Coding.Budget.raw_fixAux_succ]
    simp only [readStep, hx, r1_idx _ hpe, encRel, kindOf, nodeQ, hq, Matrix.cons_val_zero]
    simp only [Nat.reduceBEq, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true, renQ,
      capQ, Coding.Budget.raw_bind]
    rw [ih _ hq' k n (by omega) (by omega) _ (child₁_val hp (by simp [mem_paths, hq']))]
    simp only [Coding.Budget.raw_pure, ncount]
    rw [numA_eq hpe (by simp only [numAOf, hq]; omega), cstOf_eq hpe (by simp [valOf, hq]) hc]
    simp only [numAOf, hq, Option.some.injEq, Prod.mk.injEq, true_and]
    omega
  | proj is q ih =>
    intro p hq k n hn hk x hx
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp only [ncount] at hn; omega⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [ncount] at hn
    have hp : p ∈ paths i.query := by simp [mem_paths, hq]
    have hpe : Elt.node p ∈ elts i := by simpa using hp
    have hsz := (sub_size hq).trans query_size_le
    simp only [RAExpr.size] at hsz
    have hq' : sub i.query (false :: p) = some q := by simp [sub_cons hq, childAt]
    have hl : projLen i.query p = is.length := by simp [projLen, hq]
    rw [Coding.Budget.raw_fixAux_succ]
    simp only [readStep, hx, r1_idx _ hpe, encRel, kindOf, nodeQ, hq, Matrix.cons_val_zero]
    simp only [Nat.reduceBEq, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true, renQ,
      capQ, Coding.Budget.raw_bind]
    rw [ih _ hq' k n (by omega) (by omega) _ (child₁_val hp (by simp [mem_paths, hq']))]
    simp only [Coding.Budget.raw_pure, ncount, Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, by omega⟩
    rw [entries_proj hq, List.map_map]
    congr 1
    refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
    simp only [List.length_map, List.length_range] at h₁
    have hj : Elt.pent p j ∈ elts i := by simpa [hl] using ⟨hp, h₁⟩
    have hmem : is[j] ∈ is := List.getElem_mem h₁
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
    rw [numA_eq hj]
    · simp [numAOf, hq, h₁]
    · simp only [numAOf, hq, List.getD_eq_getElem _ _ h₁]
      have := bitLength_le_listSize hmem
      omega
  | prod q₁ q₂ ih₁ ih₂ =>
    intro p hq k n hn hk x hx
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp only [ncount] at hn; omega⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [ncount] at hn
    have hp : p ∈ paths i.query := by simp [mem_paths, hq]
    have hpe : Elt.node p ∈ elts i := by simpa using hp
    have hq₁ : sub i.query (false :: p) = some q₁ := by simp [sub_cons hq, childAt]
    have hq₂ : sub i.query (true :: p) = some q₂ := by simp [sub_cons hq, childAt]
    rw [Coding.Budget.raw_fixAux_succ]
    simp only [readStep, hx, r1_idx _ hpe, encRel, kindOf, nodeQ, hq, Matrix.cons_val_zero]
    simp only [Nat.reduceBEq, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true, renQ,
      capQ, Coding.Budget.raw_bind]
    rw [ih₁ _ hq₁ k n (by omega) (by omega) _ (child₁_val hp (by simp [mem_paths, hq₁]))]
    simp only
    rw [ih₂ _ hq₂ k _ (by omega) (by omega) _ (child₂_val hp (by simp [mem_paths, hq₂]))]
    simp only [Coding.Budget.raw_pure, ncount, Option.some.injEq, Prod.mk.injEq, true_and]
    omega
  | union q₁ q₂ ih₁ ih₂ =>
    intro p hq k n hn hk x hx
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp only [ncount] at hn; omega⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [ncount] at hn
    have hp : p ∈ paths i.query := by simp [mem_paths, hq]
    have hpe : Elt.node p ∈ elts i := by simpa using hp
    have hq₁ : sub i.query (false :: p) = some q₁ := by simp [sub_cons hq, childAt]
    have hq₂ : sub i.query (true :: p) = some q₂ := by simp [sub_cons hq, childAt]
    rw [Coding.Budget.raw_fixAux_succ]
    simp only [readStep, hx, r1_idx _ hpe, encRel, kindOf, nodeQ, hq, Matrix.cons_val_zero]
    simp only [Nat.reduceBEq, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true, renQ,
      capQ, Coding.Budget.raw_bind]
    rw [ih₁ _ hq₁ k n (by omega) (by omega) _ (child₁_val hp (by simp [mem_paths, hq₁]))]
    simp only
    rw [ih₂ _ hq₂ k _ (by omega) (by omega) _ (child₂_val hp (by simp [mem_paths, hq₂]))]
    simp only [Coding.Budget.raw_pure, ncount, Option.some.injEq, Prod.mk.injEq, true_and]
    omega
  | diff q₁ q₂ ih₁ ih₂ =>
    intro p hq k n hn hk x hx
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp only [ncount] at hn; omega⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [ncount] at hn
    have hp : p ∈ paths i.query := by simp [mem_paths, hq]
    have hpe : Elt.node p ∈ elts i := by simpa using hp
    have hq₁ : sub i.query (false :: p) = some q₁ := by simp [sub_cons hq, childAt]
    have hq₂ : sub i.query (true :: p) = some q₂ := by simp [sub_cons hq, childAt]
    rw [Coding.Budget.raw_fixAux_succ]
    simp only [readStep, hx, r1_idx _ hpe, encRel, kindOf, nodeQ, hq, Matrix.cons_val_zero]
    simp only [Nat.reduceBEq, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true, renQ,
      capQ, Coding.Budget.raw_bind]
    rw [ih₁ _ hq₁ k n (by omega) (by omega) _ (child₁_val hp (by simp [mem_paths, hq₁]))]
    simp only
    rw [ih₂ _ hq₂ k _ (by omega) (by omega) _ (child₂_val hp (by simp [mem_paths, hq₂]))]
    simp only [Coding.Budget.raw_pure, ncount, Option.some.injEq, Prod.mk.injEq, true_and]
    omega

theorem map_getD_range (l : List ℕ) (g : ℕ → ℕ) :
    (List.range l.length).map (fun j => g (l.getD j 0)) = l.map g := by
  refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
  simp only [List.length_map, List.length_range] at h₁
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h₁]

theorem fact_entry_mem {f : Problem.Fact} (hf : f ∈ i.db) {j : ℕ} (hj : j < f.2.length) :
    f.2.getD j 0 ∈ consts i := by
  rw [List.getD_eq_getElem _ _ hj]
  simp only [consts, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset]
  exact Or.inl (Or.inr ⟨f, hf, List.getElem_mem hj⟩)

theorem tuple_entry_mem {j : ℕ} (hj : j < i.tuple.length) : i.tuple.getD j 0 ∈ consts i := by
  rw [List.getD_eq_getElem _ _ hj]
  simp only [consts, Finset.mem_union, List.mem_toFinset]
  exact Or.inr (List.getElem_mem hj)

theorem readFact_eq {f : Problem.Fact} (hf : f ∈ i.db) :
    (symOf (NN i) (T i) (idx i (.fact f)),
      (entries (NN i) (T i) (idx i (.fact f))).map (cstOf (NN i) (T i))) =
      (min f.1 i.schema.length, f.2.map fun c => idx i (.cst c)) := by
  have hfe : Elt.fact f ∈ elts i := by simpa using hf
  rw [symOf_eq hfe, entries_fact hf, List.map_map]
  simp only [symNumOf, Prod.mk.injEq, true_and]
  refine (List.map_congr_left fun j hj => ?_).trans (map_getD_range f.2 _)
  rw [List.mem_range] at hj
  exact cstOf_eq (by simpa using ⟨hf, hj⟩) rfl (fact_entry_mem hf hj)

/-- **Reading an encoded input back**: the encoding of `i` represents `i` with its
constants numbered by their elements and its relation symbols capped at the number of
schema symbols. -/
theorem instOf_enc (i : Problem.Instance) :
    instOf (encoding.Univ i) =
      { schema := i.schema
        query := renQ (fun c => idx i (.cst c)) (capQ i.schema.length i.query)
        db := i.db.image fun f => (min f.1 i.schema.length, f.2.map fun c => idx i (.cst c))
        tuple := i.tuple.map fun c => idx i (.cst c) } := by
  unfold instOf
  rw [card_univ_enc]
  change read (NN i) (T i) = _
  unfold read
  congr 1
  · rw [syms_eq, List.map_map]
    refine (List.map_congr_left fun k hk => ?_).trans
      ((map_getD_range i.schema id).trans (List.map_id _))
    rw [List.mem_range] at hk
    rw [Function.comp_apply, numA_eq (by simpa using hk)]
    · simp [numAOf]
    · simp only [numAOf, List.getD_eq_getElem _ _ hk]
      have := bitLength_le_listSize (List.getElem_mem hk)
      simp only [Problem.size]
      omega
  · have hn : ncount i.query ≤ NN i := by
      have := ncount_le_size i.query
      have := size_le_card_elts i
      have := query_size_le (i := i)
      show ncount i.query ≤ (elts i).card
      omega
    rw [readNode_eq_fix, Coding.Budget.run, Coding.Budget.raw_fix,
      readNode_eq _ [] rfl _ _ hn le_rfl _ root_eq]
    rfl
  · ext x
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨m, hm, rfl⟩
      rw [mem_sel, r1_iff] at hm
      obtain ⟨_, e, he, rfl, hR⟩ := hm
      rcases e with _ | _ | _ | _ | f | _ | _ | _ <;> simp [encRel, sortOf] at hR
      have hf : f ∈ i.db := by simpa using he
      exact ⟨f, hf, (readFact_eq hf).symm⟩
    · rintro ⟨f, hf, rfl⟩
      have hfe : Elt.fact f ∈ elts i := by simpa using hf
      refine ⟨idx i (.fact f), ?_, readFact_eq hf⟩
      rw [mem_sel, r1_iff]
      exact ⟨idx_lt_card hfe, _, hfe, rfl, by simp [encRel, sortOf]⟩
  · have hs : sel (NN i) (r1 (T i) maAns) =
        (List.range i.tuple.length).map (fun j => idx i (.ans j)) := by
      refine sel_eq _ (fun e => sortOf e = 7) (fun m => by rw [r1_iff]; simp [encRel]) Elt.ans _
        (fun j hj => by simpa using hj)
        (fun j j' h _ => by simp [key, List.cons_lt_cons_iff, h]) (fun e he => ?_)
      cases e <;> simp_all [sortOf]
    rw [hs, List.map_map]
    refine (List.map_congr_left fun j hj => ?_).trans (map_getD_range i.tuple _)
    rw [List.mem_range] at hj
    exact cstOf_eq (by simpa using hj) rfl (tuple_entry_mem hj)

end RoundTrip

/-! ### Capping relation symbols does not change the answer -/

section Cap

/-- Caps the relation symbol of a fact at `n`. -/
def capF (n : ℕ) (f : Problem.Fact) : Problem.Fact := (min f.1 n, f.2)

/-- Caps the relation symbols of an input at the number of schema symbols. -/
def capI (x : Problem.Instance) : Problem.Instance where
  schema := x.schema
  query := capQ x.schema.length x.query
  db := x.db.image (capF x.schema.length)
  tuple := x.tuple

variable (S : Schema)

theorem getD_min (R : ℕ) : S.getD (min R S.length) 0 = S.getD R 0 := by
  rcases le_or_gt S.length R with h | h
  · rw [min_eq_right h, List.getD_eq_default _ _ le_rfl, List.getD_eq_default _ _ h]
  · rw [min_eq_left h.le]

theorem min_lt_length_iff (R : ℕ) : min R S.length < S.length ↔ R < S.length := by
  rw [min_lt_iff]
  simp

theorem arity_capQ (q : RAExpr) : RAExpr.arity S (capQ S.length q) = RAExpr.arity S q := by
  induction q <;> simp only [capQ, RAExpr.arity, getD_min, *]

theorem wt_capQ (q : RAExpr) : RAExpr.WellTyped S (capQ S.length q) ↔ RAExpr.WellTyped S q := by
  induction q <;> simp [capQ, RAExpr.WellTyped, arity_capQ, *]

theorem capQ_of_wt {q : RAExpr} (h : RAExpr.WellTyped S q) : capQ S.length q = q := by
  induction q <;> simp_all [capQ, RAExpr.WellTyped]
  omega

theorem isFact_capF (f : Problem.Fact) : IsFact S (capF S.length f) ↔ IsFact S f := by
  simp only [IsFact, capF, getD_min, min_lt_length_iff]

theorem isDatabase_cap (I : Database) :
    IsDatabase S (I.image (capF S.length)) ↔ IsDatabase S I := by
  constructor
  · intro h f hf
    exact (isFact_capF S f).mp (h _ (Finset.mem_image_of_mem _ hf))
  · intro h f' hf'
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hf'
    exact (isFact_capF S f).mpr (h f hf)

theorem cap_of_isDatabase {I : Database} (h : IsDatabase S I) : I.image (capF S.length) = I := by
  conv_rhs => rw [← Finset.image_id (s := I)]
  refine Finset.image_congr fun f hf => ?_
  have := (h f hf).1
  simp [capF, min_eq_left this.le]

theorem capI_of_isYes {x : Problem.Instance} (hwt : RAExpr.WellTyped x.schema x.query)
    (hdb : IsDatabase x.schema x.db) : capI x = x := by
  cases x
  simp only [capI] at hwt hdb ⊢
  rw [capQ_of_wt _ hwt, cap_of_isDatabase _ hdb]

theorem isYes_capI (x : Problem.Instance) : IsYes (capI x) ↔ IsYes x := by
  constructor
  · intro h
    have hwt := (wt_capQ _ _).mp h.1
    have hdb := (isDatabase_cap _ _).mp h.2.1
    rwa [capI_of_isYes hwt hdb] at h
  · intro h
    rwa [capI_of_isYes h.1 h.2.1]

end Cap

/-! ### Renaming constants injectively does not change the answer -/

section Rename

/-- Renames the constants of a fact by `g`. -/
def renF (g : ℕ → ℕ) (f : Problem.Fact) : Problem.Fact := (f.1, f.2.map g)

/-- Renames the constants of an input by `g`. -/
def renI (g : ℕ → ℕ) (x : Problem.Instance) : Problem.Instance where
  schema := x.schema
  query := renQ g x.query
  db := x.db.image (renF g)
  tuple := x.tuple.map g

variable (S : Schema) {g : ℕ → ℕ}

theorem arity_renQ (q : RAExpr) : RAExpr.arity S (renQ g q) = RAExpr.arity S q := by
  induction q <;> simp [renQ, RAExpr.arity, *]

theorem wt_renQ (q : RAExpr) : RAExpr.WellTyped S (renQ g q) ↔ RAExpr.WellTyped S q := by
  induction q <;> simp [renQ, RAExpr.WellTyped, arity_renQ, *]

theorem renF_injective (hg : Function.Injective g) : Function.Injective (renF g) := by
  rintro ⟨a, l⟩ ⟨b, l'⟩ h
  simp only [renF, Prod.mk.injEq] at h
  rw [h.1, (List.map_injective_iff.mpr hg) h.2]

theorem isFact_renF (f : Problem.Fact) : IsFact S (renF g f) ↔ IsFact S f := by
  simp [IsFact, renF]

theorem eval_length {I : Database} (hI : IsDatabase S I) (q : RAExpr) (hq : RAExpr.WellTyped S q) :
    ∀ t ∈ RAExpr.eval I q, t.length = RAExpr.arity S q := by
  induction q with
  | rel R =>
    intro t ht
    simp only [RAExpr.eval, Finset.mem_image, Finset.mem_filter] at ht
    obtain ⟨f, ⟨hf, rfl⟩, rfl⟩ := ht
    exact (hI f hf).2
  | const c =>
    intro t ht
    simp only [RAExpr.eval, Finset.mem_singleton] at ht
    simp [ht, RAExpr.arity]
  | selEq a b q ih =>
    intro t ht
    simp only [RAExpr.eval, Finset.mem_filter] at ht
    exact ih hq.1 t ht.1
  | selConst a c q ih =>
    intro t ht
    simp only [RAExpr.eval, Finset.mem_filter] at ht
    exact ih hq.1 t ht.1
  | proj is q ih =>
    intro t ht
    simp only [RAExpr.eval, Finset.mem_image] at ht
    obtain ⟨t', _, rfl⟩ := ht
    simp [RAExpr.arity]
  | prod q₁ q₂ ih₁ ih₂ =>
    intro t ht
    simp only [RAExpr.eval, Finset.mem_image, Finset.mem_product] at ht
    obtain ⟨⟨t₁, t₂⟩, ⟨h₁, h₂⟩, rfl⟩ := ht
    simp [RAExpr.arity, ih₁ hq.1 t₁ h₁, ih₂ hq.2 t₂ h₂]
  | union q₁ q₂ ih₁ ih₂ =>
    intro t ht
    simp only [RAExpr.eval, Finset.mem_union] at ht
    rcases ht with h | h
    · exact ih₁ hq.1 t h
    · rw [ih₂ hq.2.1 t h, ← hq.2.2]
      rfl
  | diff q₁ q₂ ih₁ ih₂ =>
    intro t ht
    simp only [RAExpr.eval, Finset.mem_sdiff] at ht
    exact ih₁ hq.1 t ht.1

theorem getD_map_of_lt {t : List ℕ} {a : ℕ} (h : a < t.length) :
    (t.map g).getD a 0 = g (t.getD a 0) := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h,
    List.getElem_map]

theorem eval_renQ (hg : Function.Injective g) {I : Database} (hI : IsDatabase S I) (q : RAExpr)
    (hq : RAExpr.WellTyped S q) :
    RAExpr.eval (I.image (renF g)) (renQ g q) = (RAExpr.eval I q).image (List.map g) := by
  induction q with
  | rel R =>
    ext t
    simp only [renQ, RAExpr.eval, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨_, ⟨⟨f, hf, rfl⟩, hR⟩, rfl⟩
      exact ⟨f.2, ⟨f, ⟨hf, hR⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨f, ⟨hf, hR⟩, rfl⟩, rfl⟩
      exact ⟨renF g f, ⟨⟨f, hf, rfl⟩, hR⟩, rfl⟩
  | const c => simp [renQ, RAExpr.eval]
  | selEq a b q ih =>
    simp only [renQ, RAExpr.eval]
    rw [ih hq.1, Finset.filter_image]
    congr 1
    refine Finset.filter_congr fun t ht => ?_
    have hl := eval_length S hI q hq.1 t ht
    rw [getD_map_of_lt (hl ▸ hq.2.1), getD_map_of_lt (hl ▸ hq.2.2)]
    exact hg.eq_iff
  | selConst a c q ih =>
    simp only [renQ, RAExpr.eval]
    rw [ih hq.1, Finset.filter_image]
    congr 1
    refine Finset.filter_congr fun t ht => ?_
    have hl := eval_length S hI q hq.1 t ht
    rw [getD_map_of_lt (hl ▸ hq.2)]
    exact hg.eq_iff
  | proj is q ih =>
    simp only [renQ, RAExpr.eval]
    rw [ih hq.1, Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun t ht => ?_
    have hl := eval_length S hI q hq.1 t ht
    simp only [Function.comp_apply, List.map_map]
    refine List.map_congr_left fun j hj => ?_
    exact getD_map_of_lt (hl ▸ hq.2 j hj)
  | prod q₁ q₂ ih₁ ih₂ =>
    simp only [renQ, RAExpr.eval]
    rw [ih₁ hq.1, ih₂ hq.2]
    ext t
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨_, _, ⟨⟨t₁, h₁, rfl⟩, ⟨t₂, h₂, rfl⟩⟩, rfl⟩
      exact ⟨t₁ ++ t₂, ⟨t₁, t₂, ⟨h₁, h₂⟩, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨t₁, t₂, ⟨h₁, h₂⟩, rfl⟩, rfl⟩
      exact ⟨t₁.map g, t₂.map g, ⟨⟨t₁, h₁, rfl⟩, ⟨t₂, h₂, rfl⟩⟩, by simp⟩
  | union q₁ q₂ ih₁ ih₂ =>
    simp only [renQ, RAExpr.eval]
    rw [ih₁ hq.1, ih₂ hq.2.1, Finset.image_union]
  | diff q₁ q₂ ih₁ ih₂ =>
    simp only [renQ, RAExpr.eval]
    rw [ih₁ hq.1, ih₂ hq.2.1, Finset.image_sdiff _ _ (List.map_injective_iff.mpr hg)]

theorem isYes_renI (hg : Function.Injective g) {x : Problem.Instance} (h : IsYes x) :
    IsYes (renI g x) := by
  obtain ⟨hwt, hdb, hlen, U, ⟨hins, hdel⟩, ha⟩ := h
  have hinj := renF_injective hg
  have hUdb : IsDatabase x.schema (U.apply x.db) := by
    intro f hf
    simp only [Update.apply, Finset.mem_sdiff, Finset.mem_union] at hf
    rcases hf.1 with h | h
    · exact hdb f h
    · exact (hins f h).1
  refine ⟨(wt_renQ _ _).mpr hwt, ?_, ?_, ⟨U.ins.image (renF g), U.del.image (renF g)⟩, ⟨?_, ?_⟩, ?_⟩
  · intro f hf
    simp only [renI, Finset.mem_image] at hf
    obtain ⟨f, hf, rfl⟩ := hf
    exact (isFact_renF _ f).mpr (hdb f hf)
  · simp [renI, arity_renQ, hlen]
  · intro f hf
    simp only [Finset.mem_image] at hf
    obtain ⟨f, hf, rfl⟩ := hf
    refine ⟨(isFact_renF _ f).mpr (hins f hf).1, ?_⟩
    simp only [renI, Finset.mem_image, not_exists, not_and]
    intro f' hf' h
    exact (hins f hf).2 (hinj h ▸ hf')
  · exact Finset.image_subset_image hdel
  · have happly : Update.apply ⟨U.ins.image (renF g), U.del.image (renF g)⟩ (renI g x).db =
        (U.apply x.db).image (renF g) := by
      simp only [Update.apply, renI]
      rw [Finset.image_sdiff _ _ hinj, Finset.image_union]
    simp only [happly]
    change x.tuple.map g ∈ RAExpr.eval _ (renQ g x.query)
    rw [eval_renQ _ hg hUdb _ hwt]
    exact Finset.mem_image_of_mem _ ha

theorem renQ_comp (g' : ℕ → ℕ) (q : RAExpr) : renQ g' (renQ g q) = renQ (g' ∘ g) q := by
  induction q <;> simp [renQ, *]

theorem renQ_id (q : RAExpr) : renQ id q = q := by
  induction q <;> simp [renQ, *]

theorem renI_comp (g' : ℕ → ℕ) (x : Problem.Instance) : renI g' (renI g x) = renI (g' ∘ g) x := by
  simp only [renI, renQ_comp, Finset.image_image, List.map_map]
  congr 2
  funext f
  simp [renF]

theorem renI_id (x : Problem.Instance) : renI id x = x := by
  have h : renF id = id := by funext f; simp [renF]
  simp [renI, renQ_id, h]

theorem isYes_renI_perm (σ : Equiv.Perm ℕ) (x : Problem.Instance) :
    IsYes (renI σ x) ↔ IsYes x := by
  refine ⟨fun h => ?_, isYes_renI σ.injective⟩
  have := isYes_renI σ.symm.injective h
  rwa [renI_comp, show (σ.symm ∘ σ : ℕ → ℕ) = id from funext fun c => by simp, renI_id] at this

theorem renQ_congr {g' : ℕ → ℕ} (q : RAExpr) (h : ∀ c ∈ qConsts q, g c = g' c) :
    renQ g q = renQ g' q := by
  induction q <;> simp_all [renQ, qConsts]

theorem renI_congr {g' : ℕ → ℕ} (x : Problem.Instance) (h : ∀ c ∈ consts x, g c = g' c) :
    renI g x = renI g' x := by
  simp only [consts, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset] at h
  simp only [renI]
  congr 1
  · exact renQ_congr _ fun c hc => h c (Or.inl (Or.inl hc))
  · refine Finset.image_congr fun f hf => ?_
    simp only [renF, Prod.mk.injEq, true_and]
    exact List.map_congr_left fun c hc => h c (Or.inl (Or.inr ⟨f, hf, hc⟩))
  · exact List.map_congr_left fun c hc => h c (Or.inr hc)

theorem exists_perm (C : Finset ℕ) (π : ℕ → ℕ) (h : Set.InjOn π C) :
    ∃ σ : Equiv.Perm ℕ, ∀ c ∈ C, σ c = π c := by
  let e : {x // x ∈ C} ≃ {y // y ∈ C.image π} :=
    Equiv.ofBijective (fun x => ⟨π x, Finset.mem_image_of_mem π x.2⟩)
      ⟨fun a b hab => Subtype.ext (h a.2 b.2 (congrArg Subtype.val hab)), fun y => by
        obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.2
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  have : Finite {x | x ∈ C} := (Set.finite_mem_finset C).to_subtype
  refine ⟨e.extendSubtype, fun c hc => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e c hc]
  rfl

end Rename

/-! ### Faithfulness -/

theorem qConsts_capQ (n : ℕ) (q : RAExpr) : qConsts (capQ n q) = qConsts q := by
  induction q <;> simp [capQ, qConsts, *]

theorem consts_capI (x : Problem.Instance) : consts (capI x) = consts x := by
  simp only [consts, capI, qConsts_capQ, Finset.image_biUnion]
  rfl

theorem instOf_enc_eq (i : Problem.Instance) :
    instOf (encoding.Univ i) = renI (fun c => idx i (.cst c)) (capI i) := by
  rw [instOf_enc]
  simp only [renI, capI, Finset.image_image]
  rfl

theorem isYes_enc (i : Problem.Instance) : IsYes (instOf (encoding.Univ i)) ↔ IsYes i := by
  obtain ⟨σ, hσ⟩ := exists_perm (consts i) (fun c => idx i (.cst c)) fun a ha b hb h => by
    have := idx_inj (cst_mem.mpr ha) (cst_mem.mpr hb) h
    simpa using this
  rw [instOf_enc_eq, renI_congr (g' := σ) (capI i) fun c hc => (hσ c (by rwa [consts_capI] at hc)).symm,
    isYes_renI_perm, isYes_capI]

/-- **The encoding is faithful**: an input is a yes-instance of `MA^RA_dec` exactly when
its encoding is a well-formed yes-instance of `Spec.problem`. -/
theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := fun i => by
  rw [DecisionProblem.min_holds]
  exact ⟨fun h => ⟨wellFormed_enc i, (isYes_enc i).mpr h⟩, fun h => (isYes_enc i).mp h.2⟩

end Spec

/-- **Corollary 4.3, item 3** (Comer and Tannen): `MA^RA_dec` is undecidable, stated as
RE-hardness of the problem on well-formed structures. -/
def MainStatement : Prop := DescriptiveComplexity.RE.Hard (Spec.wellFormed ⊓ Spec.problem)
