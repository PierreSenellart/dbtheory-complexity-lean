import Proof.Member
import DescriptiveComplexity.Problems.Hamilton
import DescriptiveComplexity.Problems.Hamilton.Cycle

/-!
# NP-hardness: a reduction from Directed Hamilton Circuit

The fixed linear query `q0` has predicates `Goal` (0, nullary), `P` (1), `G` (2), `E` (3) and
`N` (4), and the rules (variables `s = 0`, `x = 1`, `y = 2`, `x' = 3`, `y' = 4`):

* `r0 : Goal() :- P(s, x), E(x, s)`
* `r1 : P(s, y) :- P(s, x), E(x, y), N(y)`
* `r2 : P(s, s) :- N(s)`
* `r3 : P(s, s) :- N(s), G(x, y)`
* `r4 : G(x', y') :- G(x, y), E(x', y')`
* `r5 : G(x, y) :- E(x, y)`

A digraph is mapped to the database with `E(u, v)` for each arc and `N(v)` for each vertex,
every fact with multiplicity one.  The spine `Goal, P(s, ·), …, P(s, s)` walks a Hamilton
circuit backwards (each `N(v)` is used exactly once), and the chain of `G` facts consumes the
arcs that the circuit does not use, each exactly once.  Like the paper's reduction
(Lemma 5.4), it goes from Hamilton cycles; unlike it, it needs no order on the arcs, so it is a
first-order reduction without order.
-/

namespace WM

open Spec Problem FirstOrder Language Structure DescriptiveComplexity

/-- The rules of `q0`. -/
def prog0 : List Rule :=
  [⟨⟨0, []⟩, [⟨1, [0, 1]⟩, ⟨3, [1, 0]⟩]⟩,
   ⟨⟨1, [0, 2]⟩, [⟨1, [0, 1]⟩, ⟨3, [1, 2]⟩, ⟨4, [2]⟩]⟩,
   ⟨⟨1, [0, 0]⟩, [⟨4, [0]⟩]⟩,
   ⟨⟨1, [0, 0]⟩, [⟨4, [0]⟩, ⟨2, [1, 2]⟩]⟩,
   ⟨⟨2, [3, 4]⟩, [⟨2, [1, 2]⟩, ⟨3, [3, 4]⟩]⟩,
   ⟨⟨2, [1, 2]⟩, [⟨3, [1, 2]⟩]⟩]

/-- Arities of `q0`. -/
def ar0 (p : ℕ) : ℕ := if p = 0 then 0 else if p = 4 then 1 else 2

/-- The query `q0`. -/
def q0 : Param where
  program := prog0
  ar := ar0
  answer := 0
  rules_wellFormed := by unfold Rule.WellFormed; decide
  arity_consistent := by decide
  answer_intensional := ⟨_, List.mem_cons_self .., rfl⟩
  linear := by unfold IsLinear isIntensionalB; decide

theorem nv_q0 : NV q0 = 5 := by decide

example : edbF q0 = {3, 4} := by decide


theorem edbF_q0 : edbF q0 = {3, 4} := by decide

/-! ### The interpretation -/

/-- The defining formula of `fact p`: an arc for `E`, true for `N`. -/
def factFm (p : ℕ) : Language.digraph.Formula (Fin (q0.ar p) × Fin 1) :=
  if h : p = 3 then
    Relations.formula₂ dgArc (Term.var (⟨0, by subst h; decide⟩, 0))
      (Term.var (⟨1, by subst h; decide⟩, 0))
  else ⊤

/-- The defining formula of `mult p`: the counter of `E(x, y)` is `x`, that of `N(v)` is `v`. -/
def multFm (p : ℕ) : Language.digraph.Formula (Fin (q0.ar p + 1) × Fin 1) :=
  if h : p = 3 then
    (Term.equal (Term.var (⟨0, by subst h; decide⟩, 0)) (Term.var (⟨1, by subst h; decide⟩, 0))) ⊓
      Relations.formula₂ dgArc (Term.var (⟨1, by subst h; decide⟩, 0))
        (Term.var (⟨2, by subst h; decide⟩, 0))
  else if h : p = 4 then
    Term.equal (Term.var (⟨0, by subst h; decide⟩, 0)) (Term.var (⟨1, by subst h; decide⟩, 0))
  else ⊥

/-- The interpretation of an instance of `WhyMultiplicity_NR[q0]` in a digraph. -/
def hamInterp : FOInterpretation Language.digraph (L q0) Unit 1 where
  relFormula {n} R _ := match n, R with
    | _, .fact p _ => factFm p
    | _, .mult p _ => multFm p
    | _, .tuple => ⊤

section Map

variable {A : Type} [Language.digraph.Structure A]

/-- The universe of the interpreted structure. -/
abbrev MM (A : Type) := hamInterp.Map A

/-- The vertex of an element of the interpreted structure. -/
def pt (x : MM A) : A := x.2 0

theorem pt_inj {x y : MM A} (h : pt x = pt y) : x = y := by
  obtain ⟨⟨⟩, fx⟩ := x
  obtain ⟨⟨⟩, fy⟩ := y
  have : fx = fy := funext fun j => by rw [Subsingleton.elim j 0]; exact h
  rw [this]

/-- The element over a vertex. -/
def ofPt (a : A) : MM A := ((), fun _ => a)

@[simp] theorem pt_ofPt (a : A) : pt (ofPt a) = a := rfl

/-- Arcs of the interpreted structure. -/
def arcM (x y : MM A) : Prop := DGArc (pt x) (pt y)

/-- Fact `E(x, y)`. -/
abbrev Ef (x y : MM A) : GFact (MM A) := ⟨3, [x, y]⟩
/-- Fact `N(v)`. -/
abbrev Nf (v : MM A) : GFact (MM A) := ⟨4, [v]⟩
/-- Fact `P(s, y)`. -/
abbrev Pf (s y : MM A) : GFact (MM A) := ⟨1, [s, y]⟩
/-- Fact `G(x, y)`. -/
abbrev Gf (x y : MM A) : GFact (MM A) := ⟨2, [x, y]⟩

theorem relMap_fact3 (h : 3 ∈ edbF q0) (xs : Fin (q0.ar 3) → MM A) :
    RelMap (factR q0 3 h) xs ↔ arcM (xs ⟨0, by decide⟩) (xs ⟨1, by decide⟩) := by
  rw [FOInterpretation.relMap_map]
  show (factFm 3).Realize _ ↔ _
  simp only [factFm, ↓reduceDIte]
  rw [Formula.realize_rel₂]
  rfl

theorem relMap_mult3 (h : 3 ∈ edbF q0) (xs : Fin (q0.ar 3 + 1) → MM A) :
    RelMap (multR q0 3 h) xs ↔ pt (xs ⟨0, by decide⟩) = pt (xs ⟨1, by decide⟩) ∧
      arcM (xs ⟨1, by decide⟩) (xs ⟨2, by decide⟩) := by
  rw [FOInterpretation.relMap_map]
  show (multFm 3).Realize _ ↔ _
  simp only [multFm, ↓reduceDIte]
  rw [Formula.realize_inf, Formula.realize_rel₂, Formula.realize_equal]
  rfl

theorem relMap_mult4 (h : 4 ∈ edbF q0) (xs : Fin (q0.ar 4 + 1) → MM A) :
    RelMap (multR q0 4 h) xs ↔ pt (xs ⟨0, by decide⟩) = pt (xs ⟨1, by decide⟩) := by
  rw [FOInterpretation.relMap_map]
  show (multFm 4).Realize _ ↔ _
  simp only [multFm, show (4 : ℕ) ≠ 3 by decide, ↓reduceDIte]
  rw [Formula.realize_equal]
  rfl

theorem relMap_fact4 (h : 4 ∈ edbF q0) (xs : Fin (q0.ar 4) → MM A) :
    RelMap (factR q0 4 h) xs := by
  rw [FOInterpretation.relMap_map]
  show (factFm 4).Realize _
  simp only [factFm, show (4 : ℕ) ≠ 3 by decide, ↓reduceDIte]
  exact Formula.realize_top.mpr trivial

theorem relMap_tuple (xs : Fin (q0.ar q0.answer) → MM A) : RelMap (tupleR q0) xs := by
  rw [FOInterpretation.relMap_map]
  exact Formula.realize_top.mpr trivial

theorem dbOf_M (α : GFact (MM A)) : DBOf q0 (MM A) α ↔
    (∃ x y, α = Ef x y ∧ arcM x y) ∨ (∃ v, α = Nf v) := by
  obtain ⟨p, l⟩ := α
  rw [dbOf_mk_iff]
  constructor
  · rintro ⟨⟨hp, hl⟩, hR⟩
    have hp' : p ∈ ({3, 4} : Finset ℕ) := edbF_q0 ▸ hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
    rcases hp' with rfl | rfl
    · match l, hl with
      | [x, y], _ =>
        left; refine ⟨x, y, rfl, ?_⟩
        rw [relMap_fact3] at hR; exact hR
    · match l, hl with
      | [v], _ => right; exact ⟨v, rfl⟩
  · rintro (⟨x, y, he, harc⟩ | ⟨v, he⟩)
    · simp only [GFact.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      exact ⟨⟨by decide, rfl⟩, (relMap_fact3 _ _).mpr harc⟩
    · simp only [GFact.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      exact ⟨⟨by decide, rfl⟩, relMap_fact4 _ _⟩

theorem multOf_M (α : GFact (MM A)) (u : MM A) : MultOf q0 (MM A) α u ↔
    (∃ x y, α = Ef x y ∧ arcM x y ∧ u = x) ∨ (∃ v, α = Nf v ∧ u = v) := by
  obtain ⟨p, l⟩ := α
  rw [multOf_mk_iff]
  constructor
  · rintro ⟨⟨hp, hl⟩, hR⟩
    have hp' : p ∈ ({3, 4} : Finset ℕ) := edbF_q0 ▸ hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
    rcases hp' with rfl | rfl
    · match l, hl with
      | [x, y], _ =>
        left; rw [relMap_mult3] at hR
        exact ⟨x, y, rfl, hR.2, pt_inj hR.1⟩
    · match l, hl with
      | [v], _ =>
        right; rw [relMap_mult4] at hR
        exact ⟨v, rfl, pt_inj hR⟩
  · rintro (⟨x, y, he, harc, rfl⟩ | ⟨v, he, rfl⟩)
    · simp only [GFact.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      exact ⟨⟨by decide, rfl⟩, (relMap_mult3 _ _).mpr ⟨rfl, harc⟩⟩
    · simp only [GFact.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      exact ⟨⟨by decide, rfl⟩, (relMap_mult4 _ _).mpr rfl⟩

open Classical in
theorem card_mult_M (α : GFact (MM A)) :
    Nat.card {u // MultOf q0 (MM A) α u} = if DBOf q0 (MM A) α then 1 else 0 := by
  rw [dbOf_M]
  split_ifs with h
  · rcases h with ⟨x, y, rfl, harc⟩ | ⟨v, rfl⟩
    · rw [Nat.card_eq_one_iff_exists]
      refine ⟨⟨x, (multOf_M _ _).mpr (Or.inl ⟨x, y, rfl, harc, rfl⟩)⟩, ?_⟩
      rintro ⟨u, hu⟩
      rcases (multOf_M _ _).mp hu with ⟨x', y', he, -, rfl⟩ | ⟨v, he, -⟩
      · simp only [GFact.mk.injEq, List.cons.injEq] at he
        exact Subtype.ext he.2.1.symm
      · simp at he
    · rw [Nat.card_eq_one_iff_exists]
      refine ⟨⟨v, (multOf_M _ _).mpr (Or.inr ⟨v, rfl, rfl⟩)⟩, ?_⟩
      rintro ⟨u, hu⟩
      rcases (multOf_M _ _).mp hu with ⟨x', y', he, -, -⟩ | ⟨v', he, rfl⟩
      · simp at he
      · simp only [GFact.mk.injEq, List.cons.injEq] at he
        exact Subtype.ext he.2.1.symm
  · rw [Nat.card_eq_zero]
    left
    refine ⟨fun ⟨u, hu⟩ => h ?_⟩
    rcases (multOf_M _ _).mp hu with ⟨x, y, he, harc, -⟩ | ⟨v, he, -⟩
    · exact Or.inl ⟨x, y, he, harc⟩
    · exact Or.inr ⟨v, he⟩

end Map


/-! ### Chains of `q0` -/

section Chains

variable {M : Type}

theorem node_cases (n : Node q0 M) :
    (∃ s x, hd q0 n = ⟨0, []⟩ ∧ idbL q0 n = [⟨1, [s, x]⟩] ∧ edbL q0 n = [⟨3, [x, s]⟩]) ∨
    (∃ s x y, hd q0 n = ⟨1, [s, y]⟩ ∧ idbL q0 n = [⟨1, [s, x]⟩] ∧
      edbL q0 n = [⟨3, [x, y]⟩, ⟨4, [y]⟩]) ∨
    (∃ s, hd q0 n = ⟨1, [s, s]⟩ ∧ idbL q0 n = [] ∧ edbL q0 n = [⟨4, [s]⟩]) ∨
    (∃ s x y, hd q0 n = ⟨1, [s, s]⟩ ∧ idbL q0 n = [⟨2, [x, y]⟩] ∧ edbL q0 n = [⟨4, [s]⟩]) ∨
    (∃ x y x' y', hd q0 n = ⟨2, [x', y']⟩ ∧ idbL q0 n = [⟨2, [x, y]⟩] ∧
      edbL q0 n = [⟨3, [x', y']⟩]) ∨
    (∃ x y, hd q0 n = ⟨2, [x, y]⟩ ∧ idbL q0 n = [] ∧ edbL q0 n = [⟨3, [x, y]⟩]) := by
  obtain ⟨i, a⟩ := n
  match i with
  | ⟨0, _⟩ => exact Or.inl ⟨ext q0 a 0, ext q0 a 1, rfl, rfl, rfl⟩
  | ⟨1, _⟩ => exact Or.inr (Or.inl ⟨ext q0 a 0, ext q0 a 1, ext q0 a 2, rfl, rfl, rfl⟩)
  | ⟨2, _⟩ => exact Or.inr (Or.inr (Or.inl ⟨ext q0 a 0, rfl, rfl, rfl⟩))
  | ⟨3, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ext q0 a 0, ext q0 a 1, ext q0 a 2, rfl, rfl,
      rfl⟩)))
  | ⟨4, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ext q0 a 1, ext q0 a 2, ext q0 a 3,
      ext q0 a 4, rfl, rfl, rfl⟩))))
  | ⟨5, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ext q0 a 1, ext q0 a 2, rfl, rfl,
      rfl⟩))))
  | ⟨k + 6, h⟩ => exact absurd h (by simp [q0, prog0])

theorem linked_cons {q : Param} {n : Node q M} {rest : List (Node q M)}
    (h : Linked q (n :: rest)) :
    (rest = [] ∧ idbL q n = []) ∨
      ∃ m rest', rest = m :: rest' ∧ idbL q n = [hd q m] ∧ Linked q (m :: rest') := by
  cases rest with
  | nil => exact Or.inl ⟨rfl, h⟩
  | cons m rest' => exact Or.inr ⟨m, rest', rfl, h.1, h.2⟩

open Classical in
theorem gseg : ∀ (c : List (Node q0 M)), Linked q0 c → (∀ n ∈ c.head?, (hd q0 n).pred = 2) →
    ∀ v : M, (c.flatMap (edbL q0)).count ⟨4, [v]⟩ = 0 := by
  intro c
  induction c with
  | nil => intros; rfl
  | cons n rest ih =>
    intro hL hp v
    have hp' := hp n rfl
    rw [List.flatMap_cons, List.count_append]
    rcases node_cases n with ⟨s, x, h1, -, -⟩ | ⟨s, x, y, h1, -, -⟩ | ⟨s, h1, -, -⟩ |
      ⟨s, x, y, h1, -, -⟩ | ⟨x, y, x', y', h1, h2, h3⟩ | ⟨x, y, h1, h2, h3⟩ <;>
      rw [h1] at hp' <;> try (simp at hp'; done)
    · rw [h3]
      rcases linked_cons hL with ⟨-, h⟩ | ⟨m, rest', rfl, h, hL'⟩
      · rw [h2] at h; simp at h
      · rw [h2] at h
        have hm : (hd q0 m).pred = 2 := by
          have := congrArg (fun l => (List.head? l).map GFact.pred) h; simpa using this.symm
        rw [ih hL' (fun n' hn' => by simp at hn'; rw [← hn']; exact hm) v]
        simp
    · rw [h3]
      rcases linked_cons hL with ⟨rfl, -⟩ | ⟨m, rest', rfl, h, -⟩
      · simp
      · rw [h2] at h; simp at h

open Classical in
theorem pseg (R : M → M → Prop) : ∀ (c : List (Node q0 M)) (s y : M), Linked q0 c →
    (∃ n rest, c = n :: rest ∧ hd q0 n = ⟨1, [s, y]⟩) →
    (∀ m ∈ c, ∀ α ∈ edbL q0 m, α.pred = 3 → ∃ x y, α = ⟨3, [x, y]⟩ ∧ R x y) →
    ∃ ys : List M, ys.head? = some y ∧ ys.getLast? = some s ∧
      List.IsChain (fun a b => R b a) ys ∧
      ∀ v, (c.flatMap (edbL q0)).count ⟨4, [v]⟩ = ys.count v := by
  intro c
  induction c with
  | nil => rintro s y - ⟨n, rest, h, -⟩ -; simp at h
  | cons n rest ih =>
    rintro s y hL ⟨n', rest', heq, hhd⟩ hD
    obtain ⟨rfl, rfl⟩ := List.cons.inj heq
    rcases node_cases n with ⟨s', x, h1, h2, h3⟩ | ⟨s', x, y', h1, h2, h3⟩ | ⟨s', h1, h2, h3⟩ |
      ⟨s', x, y', h1, h2, h3⟩ | ⟨x, y', x', y'', h1, h2, h3⟩ | ⟨x, y', h1, h2, h3⟩ <;>
      rw [h1] at hhd <;> simp only [GFact.mk.injEq, List.cons.injEq] at hhd <;>
      try (simp at hhd; done)
    · obtain ⟨-, rfl, rfl, -⟩ := hhd
      rcases linked_cons hL with ⟨-, h⟩ | ⟨m, rest', rfl, h, hL'⟩
      · rw [h2] at h; simp at h
      · rw [h2] at h
        have hm : hd q0 m = ⟨1, [s', x]⟩ := (List.cons.inj h).1.symm
        obtain ⟨ys, hh, hl, hc, hcnt⟩ := ih s' x hL' ⟨m, rest', rfl, hm⟩
          (fun m' hm' => hD m' (List.mem_cons_of_mem _ hm'))
        obtain ⟨x1, y1, he, hR⟩ := hD n (List.mem_cons_self ..) ⟨3, [x, y']⟩ (by rw [h3]; simp) rfl
        simp only [GFact.mk.injEq, List.cons.injEq, true_and, and_true] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hh
        refine ⟨y' :: x :: t, rfl, ?_, List.isChain_cons_cons.mpr ⟨hR, hc⟩, ?_⟩
        · rw [List.getLast?_cons_cons]; exact hl
        · intro v
          rw [List.flatMap_cons, List.count_append, h3, hcnt v]
          simp [List.count_cons]
          omega
    · obtain ⟨-, rfl, rfl, -⟩ := hhd
      rcases linked_cons hL with ⟨rfl, -⟩ | ⟨m, rest', rfl, h, -⟩
      · refine ⟨[s'], rfl, rfl, List.isChain_singleton _, fun v => ?_⟩
        rw [List.flatMap_cons, List.count_append, h3]
        simp [List.count_cons]
      · rw [h2] at h; simp at h
    · obtain ⟨-, rfl, rfl, -⟩ := hhd
      rcases linked_cons hL with ⟨-, h⟩ | ⟨m, rest', rfl, h, hL'⟩
      · rw [h2] at h; simp at h
      · rw [h2] at h
        have hm : hd q0 m = ⟨2, [x, y']⟩ := (List.cons.inj h).1.symm
        refine ⟨[s'], rfl, rfl, List.isChain_singleton _, fun v => ?_⟩
        rw [List.flatMap_cons, List.count_append, h3,
          gseg _ hL' (fun n' hn' => by simp at hn'; rw [← hn', hm]) v]
        simp [List.count_cons]

end Chains


/-! ### Hamilton sequences -/

section Seq

variable {A : Type} [Language.digraph.Structure A]

/-- A Hamilton circuit, listed backwards: every element once, each element reached by an arc
from the next one, and an arc from the first element to the last. -/
def GoodSeq (ys : List (MM A)) : Prop :=
  ys.Nodup ∧ (∀ x, x ∈ ys) ∧ List.IsChain (fun a b => arcM b a) ys ∧
    ∃ x s, ys.head? = some x ∧ ys.getLast? = some s ∧ arcM x s

theorem ofPt_pt (x : MM A) : ofPt (A := A) (pt x) = x := pt_inj rfl

open Classical in
theorem goodSeq_of_holds (h : HoldsChain q0 (MM A)) : ∃ ys : List (MM A), GoodSeq ys := by
  obtain ⟨x, -, n, rest, hn, hL, hD, -, hC⟩ := h
  have hn' : hd q0 n = ⟨0, []⟩ := by
    rw [hn]; simp only [GFact.mk.injEq]; exact ⟨rfl, List.ofFn_eq_nil_iff.mpr rfl⟩
  rcases node_cases n with ⟨s, x0, h1, h2, h3⟩ | ⟨_, _, _, h1, -, -⟩ | ⟨_, h1, -, -⟩ |
      ⟨_, _, _, h1, -, -⟩ | ⟨_, _, _, _, h1, -, -⟩ | ⟨_, _, h1, -, -⟩ <;>
    rw [h1] at hn' <;> try (simp at hn'; done)
  rcases linked_cons hL with ⟨-, h⟩ | ⟨m, rest', rfl, h, hL'⟩
  · rw [h2] at h; simp at h
  rw [h2] at h
  have hm : hd q0 m = ⟨1, [s, x0]⟩ := (List.cons.inj h).1.symm
  have hDE : ∀ m' ∈ m :: rest', ∀ α ∈ edbL q0 m', α.pred = 3 →
      ∃ x y, α = ⟨3, [x, y]⟩ ∧ arcM x y := by
    intro m' hm' α hα hp
    rcases (dbOf_M α).mp (hD m' (List.mem_cons_of_mem _ hm') α hα) with h' | ⟨v, rfl⟩
    · exact h'
    · simp at hp
  obtain ⟨ys, hh, hl, hc, hcnt⟩ := pseg arcM (m :: rest') s x0 hL' ⟨m, rest', rfl, hm⟩ hDE
  have harc : arcM x0 s := by
    rcases (dbOf_M _).mp (hD n (List.mem_cons_self ..) ⟨3, [x0, s]⟩ (by rw [h3]; simp)) with
      ⟨x1, y1, he, harc⟩ | ⟨v, he⟩
    · simp only [GFact.mk.injEq, List.cons.injEq, true_and, and_true] at he
      rw [he.1, he.2]; exact harc
    · simp at he
  have hone : ∀ v, ys.count v = 1 := by
    intro v
    have := hC ⟨4, [v]⟩
    rw [card_mult_M, if_pos ((dbOf_M _).mpr (Or.inr ⟨v, rfl⟩)), List.flatMap_cons,
      List.count_append, h3, hcnt v] at this
    simpa using this
  refine ⟨ys, List.nodup_iff_count_le_one.mpr fun v => (hone v).le,
    fun v => List.count_pos_iff.mp (by rw [hone v]; exact Nat.one_pos), hc, x0, s, hh, hl, harc⟩

theorem nextIdx_val {n : ℕ} (i : Fin n) :
    (nextIdx i : ℕ) = if (i : ℕ) + 1 < n then (i : ℕ) + 1 else 0 := by
  simp only [nextIdx]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : (i : ℕ) + 1 = n := by omega
    rw [this, Nat.mod_self]

open Classical in
theorem tour_of_goodSeq {ys : List (MM A)} (h : GoodSeq ys) : TourOn (DGArc (A := A)) := by
  obtain ⟨hnd, hall, hc, x, s, hh, hl, harc⟩ := h
  set zs := (ys.map pt).reverse with hzs
  have znd : zs.Nodup := List.nodup_reverse.mpr (hnd.map fun a b h => pt_inj h)
  have zall : ∀ a, a ∈ zs := fun a => by
    rw [hzs, List.mem_reverse]; exact List.mem_map.mpr ⟨ofPt a, hall _, rfl⟩
  have zc : List.IsChain DGArc zs := by
    rw [hzs, List.isChain_reverse, List.isChain_map]; exact hc
  have zhead : zs.head? = some (pt s) := by
    rw [hzs, List.head?_reverse, List.getLast?_map, hl]; rfl
  have zlast : zs.getLast? = some (pt x) := by
    rw [hzs, List.getLast?_reverse, List.head?_map, hh]; rfl
  refine tourOn_of_enum (List.Nodup.getEquivOfForallMemList zs znd zall) fun i => ?_
  simp only [List.Nodup.getEquivOfForallMemList_apply]
  have hlen : 0 < zs.length := i.pos
  by_cases hi : (i : ℕ) + 1 < zs.length
  · have hv : nextIdx i = ⟨(i : ℕ) + 1, hi⟩ := Fin.ext (by rw [nextIdx_val, if_pos hi])
    rw [hv]
    exact List.isChain_iff_getElem.mp zc i hi
  · have hv : nextIdx i = ⟨0, hlen⟩ := Fin.ext (by rw [nextIdx_val, if_neg hi])
    rw [hv]
    have hi' : (i : ℕ) = zs.length - 1 := by omega
    have e1 : zs.get i = pt x := by
      rw [List.getLast?_eq_getElem?] at zlast
      simp only [List.get_eq_getElem, hi']
      exact Option.some_injective _ ((List.getElem?_eq_getElem _).symm.trans zlast)
    have e2 : zs.get ⟨0, hlen⟩ = pt s := by
      rw [List.head?_eq_getElem?] at zhead
      exact Option.some_injective _ ((List.getElem?_eq_getElem _).symm.trans zhead)
    rw [e1, e2]; exact harc

open Classical in
theorem goodSeq_of_tour [Finite A] [Nonempty A] (h : TourOn (DGArc (A := A))) : ∃ ys : List (MM A), GoodSeq ys := by
  obtain ⟨n, f, hf⟩ := enum_of_tourOn h
  have hn : 0 < n := by
    obtain ⟨a⟩ := ‹Nonempty A›
    exact (f.symm a).pos
  set zs := List.ofFn f with hzs
  refine ⟨(zs.map ofPt).reverse, ?_, ?_, ?_, ofPt (f ⟨n - 1, by omega⟩), ofPt (f ⟨0, hn⟩),
    ?_, ?_, ?_⟩
  · exact List.nodup_reverse.mpr ((List.nodup_ofFn.mpr f.injective).map
      fun a b h => by simpa using congrArg pt h)
  · intro x
    rw [List.mem_reverse, List.mem_map]
    exact ⟨pt x, List.mem_ofFn.mpr ⟨f.symm (pt x), by simp⟩, ofPt_pt x⟩
  · rw [List.isChain_reverse, List.isChain_map, hzs, List.isChain_ofFn]
    intro i hi
    have := hf ⟨i, by omega⟩
    have hv : nextIdx (⟨i, by omega⟩ : Fin n) = ⟨i + 1, hi⟩ := Fin.ext (by
      rw [nextIdx_val, if_pos hi])
    rw [hv] at this
    exact this
  · rw [List.head?_reverse, List.getLast?_map, hzs, List.getLast?_eq_getElem?]
    simp [List.getElem?_ofFn, hn]
  · rw [List.getLast?_reverse, List.head?_map, hzs, List.head?_eq_getElem?]
    simp [List.getElem?_ofFn, hn]
  · have := hf ⟨n - 1, by omega⟩
    have hv : nextIdx (⟨n - 1, by omega⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext (by
      rw [nextIdx_val, if_neg (by simp; omega)])
    rw [hv] at this
    exact this

end Seq


/-! ### Building the chain of a Hamilton circuit -/

section Build

variable {M : Type}

/-- An assignment of the five variables. -/
def mkA (s x y x' y' : M) : Fin (NV q0) → M := fun k => [s, x, y, x', y'].getD k.val s

/-- `r0` with `s`, `x`. -/
def nR0 (s x : M) : Node q0 M := (⟨0, by decide⟩, mkA s x s s s)
/-- `r1` with `s`, `x`, `y`. -/
def nR1 (s x y : M) : Node q0 M := (⟨1, by decide⟩, mkA s x y s s)
/-- `r2` with `s`. -/
def nR2 (s : M) : Node q0 M := (⟨2, by decide⟩, mkA s s s s s)
/-- `r3` with `s`, `x`, `y`. -/
def nR3 (s x y : M) : Node q0 M := (⟨3, by decide⟩, mkA s x y s s)
/-- `r4` with `x`, `y`, `x'`, `y'`. -/
def nR4 (s x y x' y' : M) : Node q0 M := (⟨4, by decide⟩, mkA s x y x' y')
/-- `r5` with `x`, `y`. -/
def nR5 (s x y : M) : Node q0 M := (⟨5, by decide⟩, mkA s x y s s)

@[simp] theorem hd_nR0 (s x : M) : hd q0 (nR0 s x) = ⟨0, []⟩ := rfl
@[simp] theorem idbL_nR0 (s x : M) : idbL q0 (nR0 s x) = [⟨1, [s, x]⟩] := rfl
@[simp] theorem edbL_nR0 (s x : M) : edbL q0 (nR0 s x) = [⟨3, [x, s]⟩] := rfl
@[simp] theorem hd_nR1 (s x y : M) : hd q0 (nR1 s x y) = ⟨1, [s, y]⟩ := rfl
@[simp] theorem idbL_nR1 (s x y : M) : idbL q0 (nR1 s x y) = [⟨1, [s, x]⟩] := rfl
@[simp] theorem edbL_nR1 (s x y : M) : edbL q0 (nR1 s x y) = [⟨3, [x, y]⟩, ⟨4, [y]⟩] := rfl
@[simp] theorem hd_nR2 (s : M) : hd q0 (nR2 s) = ⟨1, [s, s]⟩ := rfl
@[simp] theorem idbL_nR2 (s : M) : idbL q0 (nR2 s) = [] := rfl
@[simp] theorem edbL_nR2 (s : M) : edbL q0 (nR2 s) = [⟨4, [s]⟩] := rfl
@[simp] theorem hd_nR3 (s x y : M) : hd q0 (nR3 s x y) = ⟨1, [s, s]⟩ := rfl
@[simp] theorem idbL_nR3 (s x y : M) : idbL q0 (nR3 s x y) = [⟨2, [x, y]⟩] := rfl
@[simp] theorem edbL_nR3 (s x y : M) : edbL q0 (nR3 s x y) = [⟨4, [s]⟩] := rfl
@[simp] theorem hd_nR4 (s x y x' y' : M) : hd q0 (nR4 s x y x' y') = ⟨2, [x', y']⟩ := rfl
@[simp] theorem idbL_nR4 (s x y x' y' : M) : idbL q0 (nR4 s x y x' y') = [⟨2, [x, y]⟩] := rfl
@[simp] theorem edbL_nR4 (s x y x' y' : M) : edbL q0 (nR4 s x y x' y') = [⟨3, [x', y']⟩] := rfl
@[simp] theorem hd_nR5 (s x y : M) : hd q0 (nR5 s x y) = ⟨2, [x, y]⟩ := rfl
@[simp] theorem idbL_nR5 (s x y : M) : idbL q0 (nR5 s x y) = [] := rfl
@[simp] theorem edbL_nR5 (s x y : M) : edbL q0 (nR5 s x y) = [⟨3, [x, y]⟩] := rfl

/-- The `P` steps along a list `w₀, w₁, …` (each `wᵢ` reached from `wᵢ₊₁`). -/
def psteps (s : M) : List M → List (Node q0 M)
  | w :: w' :: rest => nR1 s w' w :: psteps s (w' :: rest)
  | _ => []

/-- The consecutive pairs `(wᵢ₊₁, wᵢ)`. -/
def pairsR : List M → List (M × M)
  | w :: w' :: rest => (w', w) :: pairsR (w' :: rest)
  | _ => []

/-- The `G` steps consuming a list of arcs. -/
def gsteps (s : M) : List (M × M) → List (Node q0 M)
  | [] => []
  | [g] => [nR5 s g.1 g.2]
  | g :: g' :: rest => nR4 s g'.1 g'.2 g.1 g.2 :: gsteps s (g' :: rest)

/-- The bottom `P` step. -/
def baseN (s : M) : List (M × M) → Node q0 M
  | [] => nR2 s
  | g :: _ => nR3 s g.1 g.2

theorem gsteps_spec (s : M) : ∀ (g : M × M) (rest : List (M × M)),
    ∃ n tl, gsteps s (g :: rest) = n :: tl ∧ hd q0 n = ⟨2, [g.1, g.2]⟩ ∧ Linked q0 (n :: tl)
  | g, [] => ⟨_, [], rfl, rfl, rfl⟩
  | g, g' :: rest => by
    obtain ⟨n, tl, h1, h2, h3⟩ := gsteps_spec s g' rest
    refine ⟨nR4 s g'.1 g'.2 g.1 g.2, n :: tl, by rw [gsteps, h1], rfl, ?_, h3⟩
    rw [idbL_nR4, h2]

theorem linked_base (s : M) (gs : List (M × M)) : Linked q0 (baseN s gs :: gsteps s gs) := by
  cases gs with
  | nil => rfl
  | cons g rest =>
    obtain ⟨n, tl, h1, h2, h3⟩ := gsteps_spec s g rest
    rw [h1]
    exact ⟨by rw [baseN, idbL_nR3, h2], h3⟩

theorem psteps_spec (s : M) (b : Node q0 M) (tl : List (Node q0 M)) (hb : hd q0 b = ⟨1, [s, s]⟩)
    (hL : Linked q0 (b :: tl)) : ∀ (ws : List M) (w : M), ws.head? = some w →
    ws.getLast? = some s →
    ∃ n tl', psteps s ws ++ b :: tl = n :: tl' ∧ hd q0 n = ⟨1, [s, w]⟩ ∧ Linked q0 (n :: tl')
  | [], w, h, _ => by simp at h
  | [w0], w, h, hl => by
    simp only [List.head?_cons, Option.some.injEq] at h
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst h; subst hl
    exact ⟨b, tl, rfl, hb, hL⟩
  | w0 :: w' :: rest, w, h, hl => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    rw [List.getLast?_cons_cons] at hl
    obtain ⟨n, tl', h1, h2, h3⟩ := psteps_spec s b tl hb hL (w' :: rest) w' rfl hl
    refine ⟨nR1 s w' w0, n :: tl', by rw [psteps, List.cons_append, h1], rfl, ?_, h3⟩
    rw [idbL_nR1, h2]

theorem hd_psteps (s : M) : ∀ ws : List M, (psteps s ws).map (hd q0) = ws.dropLast.map
    fun w => (⟨1, [s, w]⟩ : GFact M)
  | [] => rfl
  | [_] => rfl
  | w :: w' :: rest => by
    rw [psteps, List.map_cons, hd_psteps s (w' :: rest), List.dropLast_cons₂, List.map_cons,
      hd_nR1]

theorem hd_gsteps (s : M) : ∀ gs : List (M × M), (gsteps s gs).map (hd q0) = gs.map
    fun g => (⟨2, [g.1, g.2]⟩ : GFact M)
  | [] => rfl
  | [_] => rfl
  | g :: g' :: rest => by
    rw [gsteps, List.map_cons, hd_gsteps s (g' :: rest), List.map_cons (a := g), hd_nR4]

theorem flat_gsteps (s : M) : ∀ gs : List (M × M), (gsteps s gs).flatMap (edbL q0) = gs.map
    fun g => (⟨3, [g.1, g.2]⟩ : GFact M)
  | [] => rfl
  | [_] => rfl
  | g :: g' :: rest => by
    rw [gsteps, List.flatMap_cons, flat_gsteps s (g' :: rest), edbL_nR4]; rfl

theorem flat_psteps (s : M) : ∀ ws : List M, ((psteps s ws).flatMap (edbL q0)).Perm
    ((pairsR ws).map (fun g => (⟨3, [g.1, g.2]⟩ : GFact M)) ++
      ws.dropLast.map fun w => (⟨4, [w]⟩ : GFact M))
  | [] => by simp [psteps, pairsR]
  | [_] => by simp [psteps, pairsR]
  | w :: w' :: rest => by
    rw [psteps, List.flatMap_cons, edbL_nR1, pairsR, List.dropLast_cons₂, List.map_cons,
      List.map_cons]
    have ih := flat_psteps s (w' :: rest)
    refine ((ih.append_left _).trans ?_)
    simp only [List.cons_append, List.nil_append]
    refine List.Perm.cons _ ?_
    exact List.perm_middle.symm

theorem fst_pairsR : ∀ ws : List M, (pairsR ws).map Prod.fst = ws.tail
  | [] => rfl
  | [_] => rfl
  | w :: w' :: rest => by rw [pairsR, List.map_cons, fst_pairsR (w' :: rest)]; rfl

theorem mem_pairsR (R : M → M → Prop) : ∀ ws : List M, List.IsChain (fun a b => R b a) ws →
    ∀ g ∈ pairsR ws, R g.1 g.2
  | [], _ => by simp [pairsR]
  | [_], _ => by simp [pairsR]
  | w :: w' :: rest, h => by
    rw [List.isChain_cons_cons] at h
    intro g hg
    rw [pairsR, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact h.1
    · exact mem_pairsR R (w' :: rest) h.2 g hg

theorem mem_psteps_edb (R : M → M → Prop) : ∀ ws : List M, List.IsChain (fun a b => R b a) ws →
    ∀ m ∈ psteps (M := M) s ws, ∀ α ∈ edbL q0 m,
      (∃ x y, α = ⟨3, [x, y]⟩ ∧ R x y) ∨ ∃ v, α = ⟨4, [v]⟩
  | [], _ => by simp [psteps]
  | [_], _ => by simp [psteps]
  | w :: w' :: rest, h => by
    rw [List.isChain_cons_cons] at h
    intro m hm α hα
    rw [psteps, List.mem_cons] at hm
    rcases hm with rfl | hm
    · rw [edbL_nR1] at hα
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hα
      rcases hα with rfl | rfl
      · exact Or.inl ⟨_, _, rfl, h.1⟩
      · exact Or.inr ⟨_, rfl⟩
    · exact mem_psteps_edb R (w' :: rest) h.2 m hm α hα

end Build


section Construct

variable {A : Type} [Language.digraph.Structure A]

theorem hd_baseN (s : MM A) (gs : List (MM A × MM A)) : hd q0 (baseN s gs) = ⟨1, [s, s]⟩ := by
  cases gs <;> rfl

theorem edbL_baseN (s : MM A) (gs : List (MM A × MM A)) : edbL q0 (baseN s gs) = [⟨4, [s]⟩] := by
  cases gs <;> rfl

open Classical in
theorem chain_of_goodSeq [Finite A] {ys : List (MM A)} (h : GoodSeq ys) : HoldsChain q0 (MM A) := by
  obtain ⟨hnd, hall, hc, x0, s, hh, hl, harc⟩ := h
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hh
  have : Finite (MM A) := hamInterp.map_finite A
  let _ : Fintype (MM A) := Fintype.ofFinite _
  set arcsL : List (MM A × MM A) :=
    (Finset.univ.filter fun p : MM A × MM A => arcM p.1 p.2).toList with harcsL
  set cyc : List (MM A × MM A) := (x0, s) :: pairsR (x0 :: t) with hcyc
  set gs : List (MM A × MM A) := arcsL.filter fun p => p ∉ cyc with hgs
  have mem_arcsL : ∀ p, p ∈ arcsL ↔ arcM p.1 p.2 := fun p => by simp [harcsL]
  have cyc_arc : ∀ p ∈ cyc, arcM p.1 p.2 := by
    intro p hp
    rw [hcyc, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact harc
    · exact mem_pairsR arcM _ hc p hp
  have gs_arc : ∀ p ∈ gs, arcM p.1 p.2 := fun p hp =>
    (mem_arcsL p).mp (List.mem_filter.mp hp).1
  have cyc_nd : cyc.Nodup := by
    apply List.Nodup.of_map Prod.fst
    rw [hcyc, List.map_cons, fst_pairsR]
    exact hnd
  have gs_nd : gs.Nodup := (Finset.nodup_toList _).filter _
  have cg_nd : (cyc ++ gs).Nodup := List.nodup_append.mpr ⟨cyc_nd, gs_nd, fun a ha b hb hab => by
    subst hab; exact (by simpa using (List.mem_filter.mp hb).2 : a ∉ cyc) ha⟩
  have hs : (x0 :: t).getLast (List.cons_ne_nil x0 t) = s :=
    Option.some_injective _ ((List.getLast?_eq_some_getLast (List.cons_ne_nil x0 t)).symm.trans hl)
  have hlast : (x0 :: t).dropLast ++ [s] = x0 :: t := by
    rw [← hs]; exact List.dropLast_append_getLast _
  -- the chain
  obtain ⟨n, tl', hpe, hn, hLn⟩ := psteps_spec s (baseN s gs) (gsteps s gs) (hd_baseN s gs)
    (linked_base s gs) (x0 :: t) x0 rfl hl
  refine ⟨fun _ => s, relMap_tuple _, nR0 s x0, psteps s (x0 :: t) ++ baseN s gs :: gsteps s gs,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd_nR0]; simp only [GFact.mk.injEq]; exact ⟨rfl, (List.ofFn_eq_nil_iff.mpr rfl).symm⟩
  · rw [hpe]; exact ⟨by rw [idbL_nR0, hn], hLn⟩
  · intro m hm α hα
    rw [dbOf_M]
    rcases List.mem_cons.mp hm with rfl | hm
    · rw [edbL_nR0, List.mem_singleton] at hα
      exact Or.inl ⟨x0, s, hα, harc⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact mem_psteps_edb arcM _ hc m hm α hα
    rcases List.mem_cons.mp hm with rfl | hm
    · rw [edbL_baseN, List.mem_singleton] at hα
      exact Or.inr ⟨s, hα⟩
    · have : α ∈ (gsteps s gs).flatMap (edbL q0) := List.mem_flatMap.mpr ⟨m, hm, hα⟩
      rw [flat_gsteps, List.mem_map] at this
      obtain ⟨g, hg, rfl⟩ := this
      exact Or.inl ⟨g.1, g.2, rfl, gs_arc g hg⟩
  · have hheads : (nR0 s x0 :: (psteps s (x0 :: t) ++ baseN s gs :: gsteps s gs)).map (hd q0) =
        (⟨0, []⟩ : GFact (MM A)) :: ((x0 :: t).map (fun w => (⟨1, [s, w]⟩ : GFact (MM A))) ++
          gs.map fun g => (⟨2, [g.1, g.2]⟩ : GFact (MM A))) := by
      rw [List.map_cons, List.map_append, List.map_cons, hd_psteps, hd_gsteps, hd_baseN, hd_nR0]
      congr 1
      conv_rhs => rw [← hlast]
      simp
    rw [hheads]
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨by simp, (hnd.map fun a b h => by simpa using h),
      gs_nd.map fun a b h => by
        simp only [GFact.mk.injEq, List.cons.injEq, and_true, true_and] at h
        exact Prod.ext h.1 h.2, ?_⟩
    intro a ha b hb hab
    simp only [List.mem_map] at ha hb
    obtain ⟨_, -, rfl⟩ := ha
    obtain ⟨_, -, rfl⟩ := hb
    simp at hab
  · intro α
    set L' : List (GFact (MM A)) := (cyc ++ gs).map (fun g => (⟨3, [g.1, g.2]⟩ : GFact (MM A))) ++
      (x0 :: t).map fun w => (⟨4, [w]⟩ : GFact (MM A)) with hL'
    have hperm : ((nR0 s x0 :: (psteps s (x0 :: t) ++ baseN s gs :: gsteps s gs)).flatMap
        (edbL q0)).Perm L' := by
      rw [List.flatMap_cons, List.flatMap_append, List.flatMap_cons, edbL_nR0, edbL_baseN,
        flat_gsteps]
      have hp := flat_psteps s (x0 :: t)
      rw [List.perm_iff_count] at hp ⊢
      intro β
      have := hp β
      have hN : (x0 :: t).map (fun w => (⟨4, [w]⟩ : GFact (MM A))) =
          (x0 :: t).dropLast.map (fun w => (⟨4, [w]⟩ : GFact (MM A))) ++ [⟨4, [s]⟩] := by
        conv_lhs => rw [← hlast]
        simp
      rw [hL', hN]
      simp only [List.count_append, List.map_append, List.map_cons, List.map_nil, hcyc] at this ⊢
      simp only [List.count_cons, List.count_nil] at this ⊢
      omega
    have hnd' : L'.Nodup := by
      rw [hL', List.nodup_append]
      refine ⟨cg_nd.map fun a b h => by
          simp only [GFact.mk.injEq, List.cons.injEq, and_true, true_and] at h
          exact Prod.ext h.1 h.2,
        hnd.map fun a b h => by simpa using h, ?_⟩
      intro a ha b hb hab
      simp only [List.mem_map] at ha hb
      obtain ⟨_, -, rfl⟩ := ha
      obtain ⟨_, -, rfl⟩ := hb
      simp at hab
    have hmem : α ∈ L' ↔ DBOf q0 (MM A) α := by
      rw [dbOf_M, hL', List.mem_append, List.mem_map, List.mem_map]
      constructor
      · rintro (⟨g, hg, rfl⟩ | ⟨w, -, rfl⟩)
        · rcases List.mem_append.mp hg with hg | hg
          · exact Or.inl ⟨g.1, g.2, rfl, cyc_arc g hg⟩
          · exact Or.inl ⟨g.1, g.2, rfl, gs_arc g hg⟩
        · exact Or.inr ⟨w, rfl⟩
      · rintro (⟨x, y, rfl, hxy⟩ | ⟨v, rfl⟩)
        · refine Or.inl ⟨(x, y), ?_, rfl⟩
          by_cases hin : (x, y) ∈ cyc
          · exact List.mem_append_left _ hin
          · exact List.mem_append_right _ (List.mem_filter.mpr ⟨(mem_arcsL _).mpr hxy,
              by simpa using hin⟩)
        · exact Or.inr ⟨v, hall v, rfl⟩
    rw [card_mult_M, hperm.count_eq, hnd'.count]
    simp only [hmem]

end Construct


/-! ### The reduction -/

theorem correct_red (A : Type) [Language.digraph.Structure A] [Finite A] [Nonempty A] :
    HasDirHamCircuit A ↔ wellFormed q0 (MM A) ∧ Holds q0 (MM A) := by
  have hwf : wellFormed q0 (MM A) := by
    rw [wellFormed_iff]
    refine ⟨fun i => Fin.elim0 (i : Fin 0), relMap_tuple _, fun y _ => funext fun i => ?_⟩
    exact Fin.elim0 (i : Fin 0)
  rw [holds_iff_chain]
  constructor
  · rintro ⟨-, htour⟩
    obtain ⟨ys, hys⟩ := goodSeq_of_tour htour
    exact ⟨hwf, chain_of_goodSeq hys⟩
  · rintro ⟨-, h⟩
    obtain ⟨ys, hys⟩ := goodSeq_of_holds h
    exact ⟨‹Finite A›, tour_of_goodSeq hys⟩

/-- **Directed Hamilton Circuit FO-reduces to `WhyMultiplicity_NR[q0]`.** -/
def dirHam_fo_reduction : DirHamCircuit ≤ᶠᵒ (wellFormed q0 ⊓ problem q0) where
  Tag := Unit
  dim := 1
  toInterpretation := hamInterp
  correct A _ _ _ := correct_red A

theorem hard_q0 : NP.Hard (wellFormed q0 ⊓ problem q0) :=
  NP.hard_of_foReduction dirHam_fo_reduction dirHamCircuit_NP_hard

end WM
