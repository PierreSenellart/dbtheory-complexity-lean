import Proof.Defs

namespace RAProof

open Problem Cslib.Logic.FO RawFormula

section WF

variable (S : List ℕ) (A : List ExtPred)

theorem pow_wf (hS0 : S.getD 0 0 = 1) (hS : 0 < S.length) :
    ∀ k, (pow k).WellFormed S A ∧ (pow k).arity S A = k
  | 0 => by simp [pow, Expr.WellFormed, Expr.arity]
  | k + 1 => by
    have ih := pow_wf hS0 hS k
    simp only [pow, Expr.WellFormed, Expr.arity, hS0, ih.1, ih.2, hS, and_self, true_and]
    omega

theorem selAll_arity (ps : List (ℕ × ℕ)) (e : Expr) :
    (selAll ps e).arity S A = e.arity S A := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simpa [selAll, Expr.arity] using ih

theorem selAll_wf (ps : List (ℕ × ℕ)) (e : Expr) :
    (selAll ps e).WellFormed S A ↔ e.WellFormed S A ∧
      ∀ p ∈ ps, 1 ≤ p.1 ∧ p.1 ≤ e.arity S A ∧ 1 ≤ p.2 ∧ p.2 ≤ e.arity S A := by
  induction ps with
  | nil => simp [selAll]
  | cons p ps ih =>
    have ha := selAll_arity S A ps e
    simp only [selAll, List.foldr_cons] at ih ha ⊢
    simp only [Expr.WellFormed, ih, ha, List.mem_cons, forall_eq_or_imp]
    tauto

theorem tr_wf (hS0 : S.getD 0 0 = 1) (hS : 0 < S.length) (N : ℕ) :
    ∀ φ : RawFormula, φ.varBound ≤ N →
      (∀ p ∈ φ.atoms, relIdx p.1 p.2 < S.length ∧ S.getD (relIdx p.1 p.2) 0 = p.2) →
      (tr N φ).WellFormed S A ∧ (tr N φ).arity S A = N
  | falsum, _, _ => by
    have := pow_wf S A hS0 hS N
    simp [tr, Expr.WellFormed, Expr.arity, this.1, this.2]
  | equal x y, hb, _ => by
    have := pow_wf S A hS0 hS N
    simp only [varBound] at hb
    simp only [tr, Expr.WellFormed, Expr.arity, this.1, this.2, true_and]
    exact ⟨by omega, trivial⟩
  | imp φ ψ, hb, ha => by
    simp only [varBound, max_le_iff] at hb
    simp only [atoms, List.mem_append] at ha
    have h1 := tr_wf hS0 hS N φ hb.1 (fun p hp => ha p (Or.inl hp))
    have h2 := tr_wf hS0 hS N ψ hb.2 (fun p hp => ha p (Or.inr hp))
    have := pow_wf S A hS0 hS N
    simp [tr, Expr.WellFormed, Expr.arity, this.1, this.2, h1.1, h1.2, h2.1, h2.2]
  | all x φ, hb, ha => by
    simp only [varBound, max_le_iff] at hb
    simp only [atoms] at ha
    have h1 := tr_wf hS0 hS N φ hb.2 ha
    have := pow_wf S A hS0 hS N
    simp only [tr, exProj, Expr.WellFormed, Expr.arity, this.1, this.2, h1.1, h1.2,
      selAll_wf, selAll_arity, true_and, and_true]
    refine ⟨⟨fun p hp => ?_, fun i hi => ?_⟩, by simp [idProj]⟩
    · simp only [exPairs, List.mem_map, List.mem_range] at hp
      obtain ⟨i, hi, rfl⟩ := hp
      split_ifs <;> simp <;> omega
    · simp only [idProj, List.mem_map, List.mem_range] at hi
      obtain ⟨i, hi, rfl⟩ := hi
      omega
  | rel r args, hb, ha => by
    simp only [atoms, List.mem_singleton, forall_eq] at ha
    have hargs : ∀ a ∈ args, a < N := fun a h => lt_of_lt_of_le (lt_varBound_of_mem h) hb
    have := pow_wf S A hS0 hS N
    simp only [tr, trRel, Expr.WellFormed, Expr.arity, this.1, this.2, ha.1, ha.2,
      selAll_wf, selAll_arity, true_and, and_true]
    refine ⟨⟨fun p hp => ?_, fun i hi => ?_⟩, by simp [idProj]⟩
    · simp only [relPairs, List.mem_map, List.mem_range] at hp
      obtain ⟨j, hj, rfl⟩ := hp
      have hlt := hargs (args.getD j 0) (by
        rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _)
      simp only
      omega
    · simp only [idProj, List.mem_map, List.mem_range] at hi
      obtain ⟨i, hi, rfl⟩ := hi
      omega

end WF

theorem le_foldr_max (l : List ℕ) : ∀ x ∈ l, x ≤ l.foldr max 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro x hx
    simp only [List.mem_cons] at hx
    simp only [List.foldr_cons]
    rcases hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (ih x hx) (le_max_right _ _)

theorem one_le_foldr_max (l : List ℕ) : 1 ≤ l.foldr max 1 := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.foldr_cons]; omega

theorem bnd_pos (φ : RawFormula) : 1 ≤ bnd φ := one_le_foldr_max _

theorem relIdx_lt_bnd (φ : RawFormula) {p : ℕ × ℕ} (hp : p ∈ φ.atoms) :
    relIdx p.1 p.2 < bnd φ := by
  have := le_foldr_max _ (Nat.pair p.1 p.2 + 2)
    (List.mem_map_of_mem (f := fun p : ℕ × ℕ => Nat.pair p.1 p.2 + 2) hp)
  unfold bnd relIdx
  omega

theorem length_schema (φ : RawFormula) : (schema φ).length = bnd φ := by simp [schema]

theorem schema_getElem? (φ : RawFormula) (i : ℕ) (hi : i < bnd φ) :
    (schema φ)[i]? = some (if i = 0 then 1 else (Nat.unpair (i - 1)).2) := by
  simp [schema, hi]

theorem schema_getD (φ : RawFormula) (i : ℕ) (hi : i < bnd φ) :
    (schema φ).getD i 0 = if i = 0 then 1 else (Nat.unpair (i - 1)).2 := by
  rw [List.getD_eq_getElem?_getD, schema_getElem? φ i hi]; rfl

theorem schema_getD_zero (φ : RawFormula) : (schema φ).getD 0 0 = 1 := by
  rw [schema_getD φ 0 (bnd_pos φ)]; rfl

theorem schema_getD_relIdx (φ : RawFormula) (r k : ℕ) (h : relIdx r k < bnd φ) :
    (schema φ).getD (relIdx r k) 0 = k := by
  rw [schema_getD φ _ h]; simp [relIdx]

theorem inst_wf (φ : RawFormula) : (inst φ).expr.WellFormed (inst φ).dbSchema (inst φ).accSchema := by
  have h := tr_wf (schema φ) accS (schema_getD_zero φ)
    (by rw [length_schema]; exact bnd_pos φ) (φ.varBound + 1) φ (by omega)
    (fun p hp => ⟨by rw [length_schema]; exact relIdx_lt_bnd φ hp,
      schema_getD_relIdx φ _ _ (relIdx_lt_bnd φ hp)⟩)
  simp only [inst, Expr.WellFormed, h.1, and_true]
  simp [accS]

end RAProof
