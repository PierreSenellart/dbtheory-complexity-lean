import Spec

/-!
# A certificate form of the repair semantics

On a finite nonempty structure, `Spec.Holds q A` (a repair of size at most the
number of marked elements exists) is equivalent to the existence of

* a valuation `g : A → A` of the variables into the elements of `A` themselves
  (no fresh constant is ever needed: collapsing all fresh constants onto one
  element of `A` keeps every head constraint and never creates a new missing
  fact), satisfying the head constraints, and
* a relation `Φ R y b` assigning to every body atom `R(y)` whose image `R(g ∘ y)`
  is missing from the database a marked element `b`, in such a way that two
  atoms sharing a marked element have the same image.

The second item says that the missing facts inject into the marked elements:
it is the threshold `|Ins| ≤ k`, since (as in the paper, deletions never help a
monotone query) the minimal repair inserts exactly the missing facts.
-/

open FirstOrder Language Structure

namespace Proof

open Spec Problem

variable (q : Param) (A : Type) [(L q).Structure A]

/-- The certificate: a valuation `g` and the assignment `Φ` of missing atoms to
marked elements. -/
def Cert (g : A → A) (Φ : (R : Fin q.arities.length) → (Fin (arity q R) → A) → A → Prop) :
    Prop :=
  (∀ x c : A, RelMap (ansSym (q := q)) ![x, c] → g x = c) ∧
  (∀ R (y : Fin (arity q R) → A), RelMap (atomSym R) y → ¬ RelMap (factSym R) (g ∘ y) →
    ∃ b, RelMap (boundSym (q := q)) ![b] ∧ Φ R y b) ∧
  (∀ R R' (y : Fin (arity q R) → A) (y' : Fin (arity q R') → A) (b : A),
    Φ R y b → Φ R' y' b → R = R' ∧ ∀ (i : Fin (arity q R)) (j : Fin (arity q R')), (i : ℕ) = j → g (y i) = g (y' j))

variable {q A}

private theorem fact_of_mem_facts {g0 : A → A ⊕ ℕ} {g : A → A}
    (hg : ∀ x, ∀ c, g0 x = Sum.inl c → g x = c)
    (R : Fin q.arities.length) (y : Fin (arity q R) → A)
    (h : (R.1, List.ofFn (g0 ∘ y)) ∈ Facts q A) : RelMap (factSym R) (g ∘ y) := by
  obtain ⟨R', c, hc, heq⟩ := h
  simp only [Prod.mk.injEq] at heq
  obtain ⟨h1, h2⟩ := heq
  obtain rfl : R = R' := Fin.ext h1
  have h3 := List.ofFn_injective h2
  have : g ∘ y = c := by
    funext i
    exact hg _ _ (congrFun h3 i)
  rw [this]
  exact hc

private theorem not_mem_facts {g : A → A} (R : Fin q.arities.length) (y : Fin (arity q R) → A)
    (h : ¬ RelMap (factSym R) (g ∘ y)) :
    (R.1, List.ofFn fun i => (Sum.inl (g (y i)) : A ⊕ ℕ)) ∉ Facts q A := by
  rintro ⟨R', c, hc, heq⟩
  simp only [Prod.mk.injEq] at heq
  obtain ⟨h1, h2⟩ := heq
  obtain rfl : R = R' := Fin.ext h1
  have h3 := List.ofFn_injective h2
  have : g ∘ y = c := by
    funext i
    exact Sum.inl_injective (congrFun h3 i)
  exact h (this ▸ hc)

theorem holds_iff_cert [Finite A] [Nonempty A] :
    Holds q A ↔ ∃ g Φ, Cert q A g Φ := by
  classical
  constructor
  · rintro ⟨g0, Ins, Del, h1, h2, h3, h4, h5⟩
    obtain ⟨a0⟩ := ‹Nonempty A›
    let g : A → A := fun x => Sum.elim id (fun _ => a0) (g0 x)
    have hg : ∀ x c, g0 x = Sum.inl c → g x = c := by
      intro x c h
      simp [g, h]
    have memIns : ∀ R (y : Fin (arity q R) → A), RelMap (atomSym R) y →
        ¬ RelMap (factSym R) (g ∘ y) → (R.1, List.ofFn (g0 ∘ y)) ∈ Ins := by
      intro R y ha hf
      have := (h4 (R.1, List.ofFn y) ⟨R, y, ha, rfl⟩).1
      simp only [List.map_ofFn] at this
      rcases this with h | h
      · exact absurd (fact_of_mem_facts hg R y h) hf
      · exact h
    have := Fintype.ofFinite A
    have hcard : Fintype.card Ins ≤ Fintype.card {b : A // RelMap (boundSym (q := q)) ![b]} := by
      rw [Fintype.card_coe, ← Nat.card_eq_fintype_card]
      exact le_trans (Nat.le_add_right _ _) h5
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    refine ⟨g, fun R y b => ∃ h : RelMap (atomSym R) y ∧ ¬ RelMap (factSym R) (g ∘ y),
      b = (e ⟨_, memIns R y h.1 h.2⟩).1, ?_, ?_, ?_⟩
    · intro x c hr
      exact hg _ _ (h3 (x, Sum.inl c) ⟨x, c, hr, rfl⟩)
    · intro R y ha hf
      exact ⟨_, (e ⟨_, memIns R y ha hf⟩).2, ⟨ha, hf⟩, rfl⟩
    · rintro R R' y y' b ⟨hh, rfl⟩ ⟨hh', hb⟩
      have he := e.injective (Subtype.ext hb)
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at he
      obtain ⟨he1, he2⟩ := he
      obtain rfl : R = R' := Fin.ext he1
      have he3 := List.ofFn_injective he2
      refine ⟨rfl, fun i j hij => ?_⟩
      obtain rfl : i = j := Fin.ext hij
      simp only [g]
      rw [show g0 (y i) = g0 (y' i) from congrFun he3 i]
  · rintro ⟨g, Φ, hhead, hmiss, hinj⟩
    obtain ⟨a0⟩ := ‹Nonempty A›
    let Ms : Set (ℕ × List (A ⊕ ℕ)) := {f | ∃ (R : Fin q.arities.length) (y : Fin (arity q R) → A),
      RelMap (atomSym R) y ∧ ¬ RelMap (factSym R) (g ∘ y) ∧
        f = (R.1, List.ofFn fun i => Sum.inl (g (y i)))}
    have hfin : Ms.Finite := by
      refine (Set.finite_range (fun p : ((R : Fin q.arities.length) × (Fin (arity q R) → A)) =>
        ((p.1.1, List.ofFn fun i => Sum.inl (g (p.2 i))) : ℕ × List (A ⊕ ℕ)))).subset ?_
      rintro f ⟨R, y, -, -, rfl⟩
      exact ⟨⟨R, y⟩, rfl⟩
    refine ⟨fun x => Sum.inl (g x), hfin.toFinset, ∅, ?_, by simp, ?_, ?_, ?_⟩
    · intro f hf
      rw [Set.Finite.mem_toFinset] at hf
      obtain ⟨R, y, -, hf', rfl⟩ := hf
      exact ⟨⟨R.2, by simp⟩, not_mem_facts R y hf'⟩
    · rintro p ⟨x, c, hr, rfl⟩
      simp [hhead x c hr]
    · rintro α ⟨R, y, hr, rfl⟩
      refine ⟨?_, by simp⟩
      simp only [List.map_ofFn, Function.comp_def]
      by_cases hf : RelMap (factSym R) (g ∘ y)
      · exact Or.inl ⟨R, g ∘ y, hf, rfl⟩
      · exact Or.inr ((Set.Finite.mem_toFinset _).mpr ⟨R, y, hr, hf, rfl⟩)
    · rw [Finset.card_empty, add_zero, ← Set.ncard_eq_toFinset_card Ms hfin]
      unfold boundCard
      rw [show Nat.card {a : A // RelMap (boundSym (q := q)) ![a]} =
        Set.ncard {a : A | RelMap (boundSym (q := q)) ![a]} from
          Nat.card_coe_set_eq {a : A | RelMap (boundSym (q := q)) ![a]}]
      let P : ℕ × List (A ⊕ ℕ) → A → Prop := fun f b => RelMap (boundSym (q := q)) ![b] ∧
        ∃ (R : Fin q.arities.length) (y : Fin (arity q R) → A),
          f = (R.1, List.ofFn fun i => Sum.inl (g (y i))) ∧ Φ R y b
      let ψ : ℕ × List (A ⊕ ℕ) → A := fun f => if h : ∃ b, P f b then h.choose else a0
      have hψ : ∀ f ∈ Ms, P f (ψ f) := by
        rintro f ⟨R, y, ha, hf, rfl⟩
        obtain ⟨b, hb, hΦ⟩ := hmiss R y ha hf
        have h : ∃ b, P (R.1, List.ofFn fun i => Sum.inl (g (y i))) b := ⟨b, hb, R, y, rfl, hΦ⟩
        simp only [ψ, h, ↓reduceDIte]
        exact h.choose_spec
      refine Set.ncard_le_ncard_of_injOn ψ (fun f hf => (hψ f hf).1) ?_ (Set.toFinite _)
      intro f hf f' hf' hff
      obtain ⟨-, R, y, rfl, hΦ⟩ := hψ f hf
      obtain ⟨-, R', y', rfl, hΦ'⟩ := hψ f' hf'
      rw [← hff] at hΦ'
      obtain ⟨rfl, hyy⟩ := hinj R R' y y' _ hΦ hΦ'
      congr 2
      funext i
      rw [hyy i i rfl]
end Proof
