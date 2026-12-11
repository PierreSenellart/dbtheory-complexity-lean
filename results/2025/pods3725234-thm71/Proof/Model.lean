import Proof.Classif
import DescriptiveComplexity.Problems.CliqueFamily.Defs

/-!
# The structure built by the hardness reduction, as plain predicates

Fix `p` (so that `k = 2p + 1`). From a finite linearly ordered graph `(A, Adj)` with a
marked set `Mk`, we build relations on `Tg p × (Fin 2 → A)`:

* a coordinate `ν a` per vertex `a` (tag `vtx`, on the diagonal), and constant
  coordinates `w i`, `g j` (`i, j ≤ p`), `h`, `h'` (on the minimum `m₀`);
* positive vectors: for every edge `{a, b}` (`a < b`) and `i ≤ p`, the vector with
  ones at `ν a`, `ν b` and every `w i'` with `i' ≠ i`; and for every `i ≤ p`, the vector
  with ones at `h`, `h'` and every `w i'` with `i' ≠ i` (an extra edge `{h, h'}`);
* negative vectors: for every `j ≤ p`, ones at all `w i` and at `g j`;
* `x̄` is the all-one vector, and the bound is `|Mk| + 1` (`ell` marks `ν a` for `a`
  marked, and `h`).

This is the construction of the paper (Prop. 9.1 and Thm. 7.1, via `p`-BMCF), with
`p + 1` copies of every edge vector instead of `p` extra isolated edges.
-/

set_option linter.unusedSectionVars false

namespace Proof

open Spec DescriptiveComplexity

/-- The tags of the reduction. -/
inductive Tg (p : ℕ) : Type
  | vtx
  | edge (i : Fin (p + 1))
  | w (i : Fin (p + 1))
  | g (j : Fin (p + 1))
  | h
  | h'
  | star (i : Fin (p + 1))
  | neg (j : Fin (p + 1))
  deriving DecidableEq

namespace Tg

/-- An injective code of the tags. -/
def code {p : ℕ} : Tg p → Fin 8 × Fin (p + 1)
  | vtx => (0, 0)
  | edge i => (1, i)
  | w i => (2, i)
  | g j => (3, j)
  | h => (4, 0)
  | h' => (5, 0)
  | star i => (6, i)
  | neg j => (7, j)

theorem code_injective {p : ℕ} : Function.Injective (code (p := p)) := by
  intro a b hab
  cases a <;> cases b <;> simp_all [code]

instance {p : ℕ} : Finite (Tg p) := Finite.of_injective _ code_injective

instance {p : ℕ} : Nonempty (Tg p) := ⟨vtx⟩

end Tg

section Model

variable {p : ℕ} {A : Type} [LinearOrder A] (Adj : A → A → Prop) (Mk : A → Prop)

/-- Being the minimum. -/
def IsMn (a : A) : Prop := ∀ c, a ≤ c

/-- Positive vector elements. -/
def plusP : Tg p → A → A → Prop
  | .edge _, a, b => a < b ∧ (Adj a b ∨ Adj b a)
  | .star _, a, b => IsMn a ∧ IsMn b
  | _, _, _ => False

/-- Negative vector elements. -/
def minusP : Tg p → A → A → Prop
  | .neg _, a, b => IsMn a ∧ IsMn b
  | _, _, _ => False

/-- Coordinate elements. -/
def posP : Tg p → A → A → Prop
  | .vtx, a, b => a = b
  | .w _, a, b => IsMn a ∧ IsMn b
  | .g _, a, b => IsMn a ∧ IsMn b
  | .h, a, b => IsMn a ∧ IsMn b
  | .h', a, b => IsMn a ∧ IsMn b
  | _, _, _ => False

/-- The shape of the `one` relation, read on tags. -/
def linkP : Tg p → Tg p → A → A → A → Prop
  | .edge _, .vtx, a, b, c => c = a ∨ c = b
  | .edge i, .w i', _, _, _ => i' ≠ i
  | .star _, .h, _, _, _ => True
  | .star _, .h', _, _, _ => True
  | .star i, .w i', _, _, _ => i' ≠ i
  | .neg _, .w _, _, _, _ => True
  | .neg j, .g j', _, _, _ => j' = j
  | _, _, _, _, _ => False

/-- The `ell` marks. -/
def ellP : Tg p → A → A → Prop
  | .vtx, a, b => a = b ∧ Mk a
  | .h, a, b => IsMn a ∧ IsMn b
  | _, _, _ => False

/-- The universe of the reduction. -/
abbrev U (p : ℕ) (A : Type) : Type := Tg p × (Fin 2 → A)

/-- The relations of the reduction. -/
def R0 : Rels (U p A) where
  plus e := plusP Adj e.1 (e.2 0) (e.2 1)
  minus e := minusP e.1 (e.2 0) (e.2 1)
  pos e := posP e.1 (e.2 0) (e.2 1)
  one e e' := (plusP Adj e.1 (e.2 0) (e.2 1) ∨ minusP e.1 (e.2 0) (e.2 1)) ∧
    posP e'.1 (e'.2 0) (e'.2 1) ∧ linkP e.1 e'.1 (e.2 0) (e.2 1) (e'.2 0)
  coord e e' := (plusP Adj e.1 (e.2 0) (e.2 1) ∨ minusP e.1 (e.2 0) (e.2 1)) ∧
    posP e'.1 (e'.2 0) (e'.2 1)
  xone e := posP e.1 (e.2 0) (e.2 1)
  xcoord e := posP e.1 (e.2 0) (e.2 1)
  ell e := ellP Mk e.1 (e.2 0) (e.2 1)

/-! ### Named elements -/

/-- The element of tag `t` on the constant tuple `a`. -/
def cst (t : Tg p) (a : A) : U p A := (t, fun _ => a)

/-- The edge vector `(i, a, b)`. -/
def edgeE (i : Fin (p + 1)) (a b : A) : U p A := (.edge i, ![a, b])

theorem fin2_eta (v : Fin 2 → A) : v = ![v 0, v 1] := by
  funext i; fin_cases i <;> rfl

theorem fun_eq_const_iff (v : Fin 2 → A) (a : A) : v = (fun _ => a) ↔ v 0 = a ∧ v 1 = a := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> assumption

theorem const_eq_fun_iff (v : Fin 2 → A) (a : A) : (fun _ => a) = v ↔ v 0 = a ∧ v 1 = a := by
  rw [eq_comm, fun_eq_const_iff]

@[simp] theorem cst_inj (t t' : Tg p) (a a' : A) : cst t a = cst t' a' ↔ t = t' ∧ a = a' := by
  simp only [cst, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, h⟩; exact ⟨rfl, congrFun h 0⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

@[simp] theorem edgeE_inj (i i' : Fin (p + 1)) (a b a' b' : A) :
    edgeE i a b = edgeE i' a' b' ↔ i = i' ∧ a = a' ∧ b = b' := by
  simp only [edgeE, Prod.mk.injEq, Tg.edge.injEq]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, by simpa using congrFun h 0, by simpa using congrFun h 1⟩
  · rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩

@[simp] theorem edgeE_ne_cst (i : Fin (p + 1)) (a b : A) (t : Tg p) (c : A) :
    edgeE i a b ≠ cst t c ∨ t = .edge i := by
  by_cases ht : t = .edge i
  · exact Or.inr ht
  · left
    intro heq
    exact ht (congrArg Prod.fst heq).symm

theorem edgeE_eq_cst_iff (i : Fin (p + 1)) (a b : A) (t : Tg p) (c : A) :
    edgeE i a b = cst t c ↔ t = .edge i ∧ a = c ∧ b = c := by
  simp only [edgeE, cst, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, by simpa using congrFun h 0, by simpa using congrFun h 1⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨rfl, ?_⟩
    funext j; fin_cases j <;> rfl

variable (m₀ : A) (hm : ∀ a, m₀ ≤ a)
include hm

theorem isMn_iff (a : A) : IsMn a ↔ a = m₀ :=
  ⟨fun h => le_antisymm (h m₀) (hm a), fun h c => h ▸ hm c⟩

omit hm in
/-- The vertex coordinates. -/
abbrev ν (a : A) : U p A := cst .vtx a

omit hm in
theorem ν_injective : Function.Injective (ν (p := p) (A := A)) := by
  intro a b h; simpa using h

omit hm in
theorem w_injective (m : A) : Function.Injective fun i : Fin (p + 1) => cst (.w i) m := by
  intro a b h; simpa using h

/-! ### Characterizations of the relations -/

theorem plus_iff (e : U p A) : (R0 Adj Mk).plus e ↔
    (∃ i a b, a < b ∧ (Adj a b ∨ Adj b a) ∧ e = edgeE i a b) ∨ ∃ i, e = cst (.star i) m₀ := by
  rcases e with ⟨t, v⟩
  cases t <;> simp only [R0, plusP, isMn_iff m₀ hm, false_iff, not_or, not_exists, not_and]
  all_goals try (refine ⟨fun _ _ _ _ _ h => ?_, fun _ h => ?_⟩ <;> cases h)
  · constructor
    · rintro ⟨h1, h2⟩
      exact Or.inl ⟨‹Fin (p + 1)›, v 0, v 1, h1, h2, by rw [edgeE, ← fin2_eta]⟩
    · rintro (⟨i, a, b, h1, h2, h⟩ | ⟨i, h⟩)
      · simp only [edgeE, Prod.mk.injEq, Tg.edge.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨h1, h2⟩
      · cases h
  · constructor
    · rintro ⟨h1, h2⟩
      refine Or.inr ⟨‹Fin (p + 1)›, ?_⟩
      simp only [cst, Prod.mk.injEq, true_and]
      exact (fun_eq_const_iff v m₀).mpr ⟨h1, h2⟩
    · rintro (⟨i, a, b, h1, h2, h⟩ | ⟨i, h⟩)
      · cases h
      · simp only [cst, Prod.mk.injEq, Tg.star.injEq] at h
        exact (fun_eq_const_iff v m₀).mp h.2

theorem minus_iff (e : U p A) : (R0 Adj Mk).minus e ↔ ∃ j, e = cst (.neg j) m₀ := by
  rcases e with ⟨t, v⟩
  cases t <;> simp only [R0, minusP, isMn_iff m₀ hm, false_iff, not_exists]
  all_goals try (intro _ h; cases h)
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨‹Fin (p + 1)›, ?_⟩
    simp only [cst, Prod.mk.injEq, true_and]
    exact (fun_eq_const_iff v m₀).mpr ⟨h1, h2⟩
  · rintro ⟨j, h⟩
    simp only [cst, Prod.mk.injEq, Tg.neg.injEq] at h
    exact (fun_eq_const_iff v m₀).mp h.2

theorem pos_cst_vtx (a : A) : (R0 Adj Mk).pos (ν a : U p A) := by
  simp [R0, posP, cst]

theorem pos_cst (t : Tg p) (ht : t = .h ∨ t = .h' ∨ (∃ i, t = .w i) ∨ ∃ j, t = .g j) :
    (R0 Adj Mk).pos (cst t m₀) := by
  rcases ht with rfl | rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩ <;>
    simp [R0, posP, cst, isMn_iff m₀ hm]

/-- The ones of a vector. -/
def Oset (s : U p A) : Set (U p A) := {q | (R0 Adj Mk).pos q ∧ (R0 Adj Mk).one s q}

/-- The `w` coordinates. -/
def wE (i : Fin (p + 1)) : U p A := cst (.w i) m₀

theorem O_edge (i : Fin (p + 1)) (a b : A) (hab : a < b) (had : Adj a b ∨ Adj b a) :
    Oset Adj Mk (edgeE i a b) = {ν a, ν b} ∪ wE m₀ '' {i' | i' ≠ i} := by
  ext ⟨t, v⟩
  simp only [Oset, Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_image, wE]
  cases t <;> simp [R0, plusP, minusP, posP, linkP, edgeE, cst, isMn_iff m₀ hm, hab, had,
    fun_eq_const_iff, const_eq_fun_iff]
  · constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact Or.inl ⟨h2, h1 ▸ h2⟩
      · exact Or.inr ⟨h2, h1 ▸ h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1.trans h2.symm, Or.inl h1⟩
      · exact ⟨h1.trans h2.symm, Or.inr h1⟩
  · tauto

theorem O_star (i : Fin (p + 1)) :
    Oset Adj Mk (cst (.star i) m₀) = {cst .h m₀, cst .h' m₀} ∪ wE m₀ '' {i' | i' ≠ i} := by
  ext ⟨t, v⟩
  simp only [Oset, Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_image, wE]
  cases t <;> simp [R0, plusP, minusP, posP, linkP, cst, isMn_iff m₀ hm, fun_eq_const_iff, const_eq_fun_iff]
  tauto

theorem O_neg (j : Fin (p + 1)) :
    Oset Adj Mk (cst (.neg j) m₀) = Set.range (wE m₀) ∪ {cst (.g j) m₀} := by
  ext ⟨t, v⟩
  simp only [Oset, Set.mem_ofPred_eq, Set.mem_union, Set.mem_range,
    Set.mem_singleton_iff, wE]
  cases t <;> simp [R0, plusP, minusP, posP, linkP, cst, isMn_iff m₀ hm, fun_eq_const_iff, const_eq_fun_iff]
  tauto

end Model

end Proof
