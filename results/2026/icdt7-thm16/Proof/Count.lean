import Proof.Uniform

/-!
# The count of the interpreted structure
-/

namespace Thm16

open FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

variable {q : Problem.Param} {A : Type} [Language.graph.Structure A] [LinearOrder A]
  [Finite A] [Nonempty A]

/-- The weight vector with vertex part `x` and fresh part `y`. -/
def mkU (x : A → Bool) (y : Fin 3 × A × A → Bool) (b : B q A) : Bool :=
  match b.1.1 with
  | .vx => x (b.1.2 0)
  | .fy i => y (i, b.1.2 0, b.1.2 1)
  | _ => false

/-- The fresh part of a weight vector. -/
def yOf (u : B q A → Bool) (t : Fin 3 × A × A) : Bool := u (fyCol t.1 t.2.1 t.2.2)

theorem xOf_mkU (x : A → Bool) (y : Fin 3 × A × A → Bool) : xOf (mkU (q := q) x y) = x := rfl
theorem yOf_mkU (x : A → Bool) (y : Fin 3 × A × A → Bool) : yOf (mkU (q := q) x y) = y := rfl

theorem mkU_row (x : A → Bool) (y : Fin 3 × A × A → Bool) (b : B q A) (hb : Spec.IsRow q b) :
    mkU x y b = false := by
  rw [isRow_iff] at hb
  unfold mkU
  obtain ⟨⟨tg, w⟩, h⟩ := b
  cases tg <;> simp_all [isRowTag]

theorem mkU_of (u : B q A → Bool) (hu : ∀ b, Spec.IsRow q b → u b = false) :
    mkU (xOf u) (yOf u) = u := by
  funext b
  by_cases hb : Spec.IsRow q b
  · rw [mkU_row _ _ b hb, hu b hb]
  · rw [isRow_iff] at hb
    rcases col_cases b (by simpa using hb) with ⟨a, rfl⟩ | ⟨i, a, a', rfl⟩ <;> rfl

theorem ynz_mkU (x : A → Bool) (y : Fin 3 × A × A → Bool) :
    Ynz (mkU (q := q) x y) ↔ y ≠ fun _ => false := by
  unfold Ynz
  constructor
  · rintro ⟨i, a, a', h⟩ hy
    change y (i, a, a') = true at h
    rw [hy] at h; exact Bool.false_ne_true h
  · intro hy
    by_contra hc
    push Not at hc
    exact hy (funext fun t => by
      have h := hc t.1 t.2.1 t.2.2
      simp only [ne_eq, Bool.not_eq_true] at h
      exact h)

theorem unc_mkU (x : A → Bool) (y : Fin 3 × A × A → Bool) (e : Edge A) :
    Unc (mkU (q := q) x y) e ↔ x e.hi = false ∧ x e.lo = false := Iff.rfl

/-- The number of vertex covers, as Boolean vectors. -/
noncomputable def nVC (A : Type) [Language.graph.Structure A] [LinearOrder A] : ℕ :=
  Nat.card {x : A → Bool // ∀ e : Edge A, x e.hi = true ∨ x e.lo = true}

/-- The effect at `y = 0`, summed. -/
noncomputable def E0 (q : Problem.Param) (A : Type) [Language.graph.Structure A] [LinearOrder A] : ℕ :=
  (if tFull q = true then nE A else 0) * nVC A + (2 * nE A + 1) * (2 ^ Nat.card A - nVC A)

theorem nVC_le : nVC A ≤ 2 ^ Nat.card A := by
  unfold nVC
  calc _ ≤ Nat.card (A → Bool) := (card_mono (Q := fun _ => True) fun _ _ => trivial).trans_eq
          card_true'
    _ = 2 ^ Nat.card A := by rw [Nat.card_fun]; simp

theorem countFin_eq [Fintype (B q A)] :
    ∃ E1 : ℕ, Spec.countFin q (A := B q A) =
      E0 q A + (2 ^ Nat.card (Fin 3 × A × A) - 1) * E1 := by
  classical
  have : Fintype A := Fintype.ofFinite A
  set f : (A → Bool) → (Fin 3 × A × A → Bool) → ℕ := fun x y => Spec.effect q (mkU (q := q) x y)
    with hf
  have hsum : Spec.countFin q (A := B q A) = ∑ x : A → Bool, ∑ y : Fin 3 × A × A → Bool, f x y := by
    unfold Spec.countFin
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_nbij' (fun u => (xOf u, yOf u)) (fun xy => mkU xy.1 xy.2)
      (fun _ _ => Finset.mem_univ _) (fun xy _ => ?_) (fun u hu => ?_) (fun xy _ => rfl)
      (fun u hu => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun b hb => mkU_row _ _ b hb
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact mkU_of u hu
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      simp only [hf]
      rw [mkU_of u hu]
  have hy : ∀ x, ∑ y : Fin 3 × A × A → Bool, f x y =
      f x (fun _ => false) + (2 ^ Nat.card (Fin 3 × A × A) - 1) * f x (fun _ => true) := by
    intro x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ => false))]
    congr 1
    rw [Finset.sum_congr rfl (g := fun _ => f x (fun _ => true)), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, smul_eq_mul, Nat.card_eq_fintype_card]
    intro y hy
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hy
    simp only [hf]
    have hx : xOf (mkU (q := q) x y) = xOf (mkU (q := q) x fun _ => true) := rfl
    exact effect_congr _ _ hx ((ynz_mkU x y).mpr hy)
      ((ynz_mkU x _).mpr (fun h => Bool.false_ne_true (congrFun h (0, Classical.arbitrary A,
        Classical.arbitrary A)).symm))
  refine ⟨∑ x : A → Bool, f x (fun _ => true), ?_⟩
  rw [hsum, Finset.sum_congr rfl (fun x _ => hy x), Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  -- the sum at `y = 0`
  have h0 : ∀ x : A → Bool, f x (fun _ => false) =
      if (∀ e : Edge A, x e.hi = true ∨ x e.lo = true) then (if tFull q = true then nE A else 0)
      else 2 * nE A + 1 := by
    intro x
    simp only [hf]
    rw [effect0 _ (by rw [ynz_mkU]; simp)]
    congr 1
    unfold nU
    apply propext
    constructor
    · intro h e
      by_contra hc
      push Not at hc
      have : 0 < Nat.card {e : Edge A // Unc (mkU (q := q) x fun _ => false) e} :=
        Nat.card_pos_iff.mpr ⟨⟨⟨e, by simpa [unc_mkU] using hc⟩⟩, inferInstance⟩
      omega
    · intro h
      exact card_false fun e he => by
        rw [unc_mkU] at he
        rcases h e with h' | h' <;> simp_all
  rw [Finset.sum_congr rfl (fun x _ => h0 x), Finset.sum_ite, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul]
  have hc : (Finset.univ.filter fun x : A → Bool => ∀ e : Edge A, x e.hi = true ∨ x e.lo = true).card
      = nVC A := by
    unfold nVC; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hc' := Finset.card_filter_add_card_filter_not
    (s := Finset.univ) (fun x : A → Bool => ∀ e : Edge A, x e.hi = true ∨ x e.lo = true)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool] at hc'
  rw [hc] at hc' ⊢
  unfold E0
  rw [Nat.card_eq_fintype_card]
  have : (Finset.univ.filter fun x : A → Bool => ¬∀ e : Edge A, x e.hi = true ∨ x e.lo = true).card
      = 2 ^ Fintype.card A - nVC A := by omega
  rw [this]
  ring

end Thm16
