import Mathlib
import Proof.CQ.Query

/-! # Homomorphism counts of `β_s` and `β_b` -/

open Problem Finset Function

namespace CQRed

variable {V : Type} [Fintype V] [DecidableEq V] (D : Structure V)

/-- The planets of `D`: vertices `p` with `R(♀, p) ∧ R(p, ♀)`. -/
def planets : Finset V := univ.filter fun p => Rr D D.venusVal p ∧ Rr D p D.venusVal

/-- `Ξ_p(x_i)`: the number of vertices satisfying `X_i` visible from `p`. -/
def fD (p : V) (i : ℕ) : ℕ := (univ.filter fun v => Xr D i v ∧ Vr D p v).card

/-- `M(Ξ_p) = (p ↠ rep(M)) ➋ D`. -/
def wD (p : V) (M : List ℕ) : ℕ := (M.map (fD D p)).prod

theorem card_condCQ (P : List (List ℕ)) :
    Nat.card {τ : Idx P → V // CondCQ D P τ} = funSum (Rr D) (wD D) (planets D) P := by
  classical
  let T : (Fin P.length → V) → Prop := fun a =>
    (∀ j, a j ∈ planets D) ∧ ∀ j j', j ≠ j' → Rr D (a j) (a j')
  let Q : (Fin P.length → V) → (Σ j : Fin P.length, Fin P[j].length) → V → Prop :=
    fun a x v => Xr D P[x.1][x.2] v ∧ Vr D (a x.1) v
  let e : {τ : Idx P → V // CondCQ D P τ} ≃ Σ a : {a // T a}, ∀ x, {v // Q a.1 x v} :=
    { toFun := fun τ => ⟨⟨fun j => τ.1 (.inl j), fun j => by
          simpa [planets] using τ.2.1 j, τ.2.2.1⟩,
        fun x => ⟨τ.1 (.inr x), τ.2.2.2 x.1 x.2⟩⟩
      invFun := fun p => ⟨Sum.elim p.1.1 (fun x => (p.2 x).1), fun j => by
          simpa [planets] using p.1.2.1 j, p.1.2.2, fun j l => (p.2 ⟨j, l⟩).2⟩
      left_inv := by
        intro τ
        apply Subtype.ext
        funext i
        rcases i with j | x <;> rfl
      right_inv := by
        intro p
        rfl }
  rw [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_pi]
  unfold funSum
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (univ.filter fun a : Fin P.length → V =>
    (∀ j, a j ∈ planets D) ∧ ∀ j j', j ≠ j' → Rr D (a j) (a j')) (p := T) (by simp [T])]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold wD
  rw [← Fin.prod_univ_fun_getElem]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [fD, Fintype.card_subtype]
  simp only [Q, Fin.getElem_fin]

/-- `Good` holds in `D`. -/
def GoodD (Ps Pb : List (List ℕ)) : Prop :=
  Vr D D.venusVal D.venusVal ∧ Rr D D.venusVal D.venusVal ∧ ∀ i ∈ (Ps ++ Pb).flatten, Xr D i D.venusVal

/-- `Planet(♂)` holds in `D`. -/
def MarsD : Prop := Rr D D.venusVal D.marsVal ∧ Rr D D.marsVal D.venusVal

instance (Ps Pb : List (List ℕ)) : Decidable (GoodD D Ps Pb) := by unfold GoodD; infer_instance
instance : Decidable (MarsD D) := by unfold MarsD; infer_instance

theorem vars_phiS (Ps Pb : List (List ℕ)) (x : ℕ) :
    x ∈ CQ.vars (phiS Ps Pb) ↔ ∃ i, eIdx Ps i = x := by
  rw [← vars_cqAtoms, mem_vars, mem_vars]
  simp only [phiS, List.mem_append, goodAtoms, marsAtoms, List.mem_cons, List.mem_map,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨a, ((((rfl | rfl) | ⟨i, -, rfl⟩) | (rfl | rfl)) | ha), hx⟩ <;>
      first
      | exact ⟨a, ha, hx⟩
      | simp [atomV, atomR, atomX] at hx
  · rintro ⟨a, ha, hx⟩; exact ⟨a, Or.inr ha, hx⟩

theorem apply_phiS (Ps Pb : List (List ℕ)) :
    (phiS Ps Pb).apply D =
      if GoodD D Ps Pb ∧ MarsD D then funSum (Rr D) (wD D) (planets D) Ps else 0 := by
  classical
  rw [apply_eq_card D _ (eIdx Ps) (eIdx_injective Ps) (vars_phiS Ps Pb) D.venusVal]
  have hsat : ∀ σ : Idx Ps → V, Satisfies D (extOf (eIdx Ps) σ D.venusVal) (phiS Ps Pb) ↔
      (GoodD D Ps Pb ∧ MarsD D) ∧ CondCQ D Ps σ := by
    intro σ
    rw [phiS, sat_append, sat_append, sat_cqAtoms]
    have : (fun i => extOf (eIdx Ps) σ D.venusVal (eIdx Ps i)) = σ :=
      funext fun i => extOf_apply (eIdx_injective Ps) σ _ i
    rw [this]
    simp only [goodAtoms, marsAtoms, sat_append, sat_cons, sat_nil, sat_map, fact_atomV,
      fact_atomR, fact_atomX, Term.eval, GoodD, MarsD, and_true]
    tauto
  simp only [hsat]
  split_ifs with h
  · rw [← card_condCQ]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun σ => by simp [h])
  · rw [Nat.card_eq_zero]
    left
    exact ⟨fun σ => h σ.2.1⟩

/-- Index type for `β_b`: the two variables of `η₁` and those of `cq(rep(P_b))`. -/
def eB (Pb : List (List ℕ)) : Fin 2 ⊕ Idx Pb → ℕ
  | .inl i => i
  | .inr x => eIdx Pb x

theorem eB_injective (Pb : List (List ℕ)) : Injective (eB Pb) := by
  rintro (i | x) (i' | x') h <;> simp only [eB] at h
  · rw [Fin.ext h]
  · have := eIdx_ge Pb x'; omega
  · have := eIdx_ge Pb x; omega
  · rw [eIdx_injective Pb h]

theorem vars_phiB (Pb : List (List ℕ)) (x : ℕ) :
    x ∈ CQ.vars (phiB Pb) ↔ ∃ i, eB Pb i = x := by
  rw [mem_vars]
  simp only [phiB, List.mem_append, etaAtoms, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨a, ((rfl | rfl) | ha), hx⟩
    · simp only [atomV, List.mem_cons, reduceCtorEq, Term.var.injEq, List.not_mem_nil,
        or_false, false_or] at hx
      exact ⟨.inl 0, hx.symm⟩
    · simp only [atomR, List.mem_cons, Term.var.injEq, List.not_mem_nil, or_false,
        or_self] at hx
      exact ⟨.inl 1, hx.symm⟩
    · obtain ⟨i, hi⟩ := (vars_cqAtoms Pb x).mp ((mem_vars _ x).mpr ⟨a, ha, hx⟩)
      exact ⟨.inr i, hi⟩
  · rintro ⟨i | i, rfl⟩
    · fin_cases i
      · exact ⟨atomV .venus (.var 0), Or.inl (Or.inl rfl), by simp [atomV, eB]⟩
      · exact ⟨atomR (.var 1) (.var 1), Or.inl (Or.inr rfl), by simp [atomR, eB]⟩
    · obtain ⟨a, ha, hx⟩ := (mem_vars _ _).mp ((vars_cqAtoms Pb _).mpr ⟨i, rfl⟩)
      exact ⟨a, Or.inr ha, hx⟩

theorem apply_phiB (Pb : List (List ℕ)) :
    (phiB Pb).apply D = (univ.filter fun v => Vr D D.venusVal v).card *
      (univ.filter fun v => Rr D v v).card * funSum (Rr D) (wD D) (planets D) Pb := by
  classical
  rw [apply_eq_card D _ (eB Pb) (eB_injective Pb) (vars_phiB Pb) D.venusVal]
  have hsat : ∀ σ : Fin 2 ⊕ Idx Pb → V,
      Satisfies D (extOf (eB Pb) σ D.venusVal) (phiB Pb) ↔
      (Vr D D.venusVal (σ (.inl 0)) ∧ Rr D (σ (.inl 1)) (σ (.inl 1))) ∧
        CondCQ D Pb (fun i => σ (.inr i)) := by
    intro σ
    rw [phiB, sat_append, sat_cqAtoms]
    have : (fun i => extOf (eB Pb) σ D.venusVal (eIdx Pb i)) = fun i => σ (.inr i) :=
      funext fun i => extOf_apply (eB_injective Pb) σ _ (.inr i)
    rw [this]
    have h0 := extOf_apply (eB_injective Pb) σ D.venusVal (.inl 0)
    have h1 := extOf_apply (eB_injective Pb) σ D.venusVal (.inl 1)
    simp only [eB, Fin.val_zero, Fin.val_one] at h0 h1
    simp only [etaAtoms, sat_cons, sat_nil, fact_atomV, fact_atomR, Term.eval, h0, h1, and_true]
  simp only [hsat]
  let e1 : {σ : Fin 2 ⊕ Idx Pb → V // (Vr D D.venusVal (σ (.inl 0)) ∧
      Rr D (σ (.inl 1)) (σ (.inl 1))) ∧ CondCQ D Pb (fun i => σ (.inr i))} ≃
      {v : V // Vr D D.venusVal v} × {v : V // Rr D v v} × {τ : Idx Pb → V // CondCQ D Pb τ} :=
    { toFun := fun σ => (⟨σ.1 (.inl 0), σ.2.1.1⟩, ⟨σ.1 (.inl 1), σ.2.1.2⟩,
        ⟨fun i => σ.1 (.inr i), σ.2.2⟩)
      invFun := fun p => ⟨Sum.elim ![p.1.1, p.2.1.1] p.2.2.1, ⟨p.1.2, p.2.1.2⟩, p.2.2.2⟩
      left_inv := by
        intro σ
        apply Subtype.ext
        funext i
        rcases i with i | i
        · fin_cases i <;> rfl
        · rfl
      right_inv := by intro p; rfl }
  rw [Nat.card_congr e1, Nat.card_prod, Nat.card_prod, card_condCQ, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype, mul_assoc]

end CQRed
