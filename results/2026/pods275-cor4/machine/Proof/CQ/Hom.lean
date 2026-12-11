import Mathlib
import Problem

/-! # General facts on homomorphism counts of the CQs of `Problem` -/

open Problem Function

namespace CQRed

theorem mem_foldr_union {x : ℕ} : ∀ l : List (Finset ℕ),
    x ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ l, x ∈ s
  | [] => by simp
  | s :: l => by simp [mem_foldr_union l]

theorem term_mem_vars (t : Term) (x : ℕ) : x ∈ t.vars ↔ t = .var x := by
  cases t <;> simp [Term.vars, eq_comm]

theorem mem_vars (φ : CQ) (x : ℕ) : x ∈ φ.vars ↔ ∃ a ∈ φ, Term.var x ∈ a.args := by
  unfold CQ.vars
  rw [mem_foldr_union]
  constructor
  · rintro ⟨s, hs, hx⟩
    rw [List.mem_map] at hs
    obtain ⟨a, ha, rfl⟩ := hs
    rw [mem_foldr_union] at hx
    obtain ⟨s', hs', hx'⟩ := hx
    rw [List.mem_map] at hs'
    obtain ⟨t, ht, rfl⟩ := hs'
    rw [term_mem_vars] at hx'
    exact ⟨a, ha, hx' ▸ ht⟩
  · rintro ⟨a, ha, hx⟩
    refine ⟨_, List.mem_map_of_mem ha, ?_⟩
    rw [mem_foldr_union]
    exact ⟨_, List.mem_map_of_mem hx, by simp [Term.vars]⟩

variable {V : Type} (D : Structure V)

theorem sat_congr (φ : CQ) (g g' : ℕ → V) (h : ∀ x ∈ φ.vars, g x = g' x) :
    Satisfies D g φ → Satisfies D g' φ := by
  intro hs a ha
  have e : a.args.map (Term.eval D g') = a.args.map (Term.eval D g) := by
    apply List.map_congr_left
    intro t ht
    cases t with
    | var x => exact (h x ((mem_vars φ x).mpr ⟨a, ha, ht⟩)).symm
    | _ => rfl
  rw [e]; exact hs a ha

@[simp] theorem sat_nil (g : ℕ → V) : Satisfies D g [] := by simp [Satisfies]

@[simp] theorem sat_cons (g : ℕ → V) (a : Atom) (φ : CQ) :
    Satisfies D g (a :: φ) ↔ (a.rel, a.args.map (Term.eval D g)) ∈ D.facts ∧ Satisfies D g φ := by
  simp [Satisfies]

@[simp] theorem sat_append (g : ℕ → V) (φ ψ : CQ) :
    Satisfies D g (φ ++ ψ) ↔ Satisfies D g φ ∧ Satisfies D g ψ := by
  simp [Satisfies, or_imp, forall_and]

@[simp] theorem sat_flatMap {β : Type} (g : ℕ → V) (l : List β) (f : β → CQ) :
    Satisfies D g (l.flatMap f) ↔ ∀ x ∈ l, Satisfies D g (f x) := by
  simp only [Satisfies, List.mem_flatMap]
  constructor
  · intro h x hx a ha; exact h a ⟨x, hx, ha⟩
  · rintro h a ⟨x, hx, ha⟩; exact h x hx a ha

@[simp] theorem sat_map {β : Type} (g : ℕ → V) (l : List β) (f : β → Atom) :
    Satisfies D g (l.map f) ↔ ∀ x ∈ l, ((f x).rel, (f x).args.map (Term.eval D g)) ∈ D.facts := by
  simp [Satisfies]

/-- Extension of an assignment of the index type to all variables. -/
noncomputable def extOf {ι : Type} (e : ι → ℕ) (σ : ι → V) (d : V) (n : ℕ) : V :=
  open Classical in if h : ∃ i, e i = n then σ h.choose else d

theorem extOf_apply {ι : Type} {e : ι → ℕ} (he : Injective e) (σ : ι → V) (d : V) (i : ι) :
    extOf e σ d (e i) = σ i := by
  have h : ∃ i', e i' = e i := ⟨i, rfl⟩
  simp only [extOf, dif_pos h]
  rw [he h.choose_spec]

/-- Counting homomorphisms as assignments of an index type in bijection with the variables. -/
theorem apply_eq_card [Fintype V] [DecidableEq V] (φ : CQ) {ι : Type} [Fintype ι]
    (e : ι → ℕ) (he : Injective e) (hvars : ∀ x, x ∈ φ.vars ↔ ∃ i, e i = x) (d : V) :
    φ.apply D = Nat.card {σ : ι → V // Satisfies D (extOf e σ d) φ} := by
  classical
  unfold CQ.apply
  apply Nat.card_congr
  refine
    { toFun := fun h => ⟨fun i => h.1 ⟨e i, (hvars _).mpr ⟨i, rfl⟩⟩, ?_⟩
      invFun := fun σ => ⟨fun x => extOf e σ.1 d x, ⟨extOf e σ.1 d, fun x => rfl, σ.2⟩⟩
      left_inv := ?_
      right_inv := ?_ }
  · obtain ⟨g, hg, hsat⟩ := h.2
    apply sat_congr D φ g _ _ hsat
    intro x hx
    obtain ⟨i, rfl⟩ := (hvars x).mp hx
    rw [extOf_apply he]
    exact hg ⟨e i, hx⟩
  · intro h
    apply Subtype.ext
    funext x
    obtain ⟨i, hi⟩ := (hvars x.1).mp x.2
    have : x = ⟨e i, (hvars _).mpr ⟨i, rfl⟩⟩ := Subtype.ext hi.symm
    subst this
    simp only
    rw [extOf_apply he]
  · intro σ
    apply Subtype.ext
    funext i
    simp only
    rw [extOf_apply he]

theorem eval_var_extOf {ι : Type} {e : ι → ℕ} (he : Injective e) (σ : ι → V) (d : V) (i : ι) :
    Term.eval D (extOf e σ d) (.var (e i)) = σ i := by
  simp [Term.eval, extOf_apply he]

end CQRed
