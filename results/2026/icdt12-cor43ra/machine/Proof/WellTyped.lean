import Proof.Semantics

/-!
# Well-typedness of the translation
-/

namespace Proof

open Problem Problem.RAExpr
open Cslib.Logic.FO

variable {A : List (ℕ × ℕ)}

theorem wt_proj (is : List ℕ) (q : RAExpr) {S : Schema} :
    WellTyped S (RAExpr.proj is q) ↔ WellTyped S q ∧ ∀ i ∈ is, i < arity S q := Iff.rfl

theorem wt_prod (q₁ q₂ : RAExpr) {S : Schema} :
    WellTyped S (RAExpr.prod q₁ q₂) ↔ WellTyped S q₁ ∧ WellTyped S q₂ := Iff.rfl

theorem wt_diff (q₁ q₂ : RAExpr) {S : Schema} :
    WellTyped S (RAExpr.diff q₁ q₂) ↔
      WellTyped S q₁ ∧ WellTyped S q₂ ∧ arity S q₁ = arity S q₂ := Iff.rfl

theorem dom_typed (V : ℕ) :
    WellTyped (schemaOf A) (dom V) ∧ arity (schemaOf A) (dom V) = V := by
  induction V with
  | zero => simp [dom_zero, WellTyped, arity]
  | succ V ih =>
    rw [dom_succ]
    simp only [WellTyped, arity, ih, schemaOf_getD_zero, schemaOf_length]
    refine ⟨⟨by omega, trivial⟩, by omega⟩

theorem sels_typed {q : RAExpr} :
    ∀ L : List (ℕ × ℕ), (WellTyped (schemaOf A) q ∧
      ∀ p ∈ L, p.1 < arity (schemaOf A) q ∧ p.2 < arity (schemaOf A) q) →
      WellTyped (schemaOf A) (sels L q) ∧ arity (schemaOf A) (sels L q) = arity (schemaOf A) q
  | [], h => by simp [sels, h.1]
  | p :: L, ⟨hq, hL⟩ => by
    have ih := sels_typed L ⟨hq, fun p hp => hL p (by simp [hp])⟩
    simp only [sels, List.foldr_cons] at ih ⊢
    simp only [WellTyped, arity, ih]
    have := hL p (by simp)
    exact ⟨⟨trivial, this⟩, trivial⟩

theorem T_typed : ∀ (ψ : RawFormula) {V : ℕ}, ψ.varBound ≤ V → (∀ a ∈ ψ.atoms, a ∈ A) →
    WellTyped (schemaOf A) (T A V ψ) ∧ arity (schemaOf A) (T A V ψ) = V
  | .falsum, V, _, _ => by
    simp only [T, WellTyped, arity, (dom_typed V).1, (dom_typed V).2]; simp
  | .equal x y, V, hV, _ => by
    simp only [RawFormula.varBound] at hV
    simp only [T, WellTyped, arity, (dom_typed V).1, (dom_typed V).2]
    exact ⟨⟨trivial, by omega, by omega⟩, trivial⟩
  | .rel r args, V, hV, hA => by
    have hargs : ∀ x ∈ args, x < V :=
      fun _ hx => lt_of_lt_of_le (RawFormula.lt_varBound_of_mem hx) hV
    have hmem : (r, args.length) ∈ A := hA _ (by simp [RawFormula.atoms])
    have hprod : WellTyped (schemaOf A)
        (RAExpr.prod (dom V) (RAExpr.rel (symOf A r args.length))) ∧
        arity (schemaOf A) (RAExpr.prod (dom V) (RAExpr.rel (symOf A r args.length))) =
          V + args.length := by
      simp only [WellTyped, arity, (dom_typed V).1, (dom_typed V).2, sym_lt_iff.2 hmem]
      exact ⟨⟨trivial, trivial⟩, by rw [schemaOf_getD_sym hmem]⟩
    have hs := sels_typed (relPairs V args) ⟨hprod.1, fun p hp => by
      obtain ⟨i, hi, rfl⟩ := mem_relPairs.1 hp
      rw [hprod.2]
      simp only [List.getElem?_eq_getElem hi, Option.getD_some]
      exact ⟨by have := hargs _ (List.getElem_mem hi); omega, by omega⟩⟩
    simp only [T, relQ]
    refine ⟨(wt_proj _ _).2 ⟨hs.1, fun i hi => ?_⟩, by simp [arity]⟩
    rw [hs.2, hprod.2]
    simp only [List.mem_range] at hi
    omega
  | .imp φ ψ, V, hV, hA => by
    simp only [RawFormula.varBound, max_le_iff] at hV
    simp only [RawFormula.atoms, List.mem_append] at hA
    have h1 := T_typed φ hV.1 fun a ha => hA a (Or.inl ha)
    have h2 := T_typed ψ hV.2 fun a ha => hA a (Or.inr ha)
    simp only [T, WellTyped, arity, (dom_typed V).1, (dom_typed V).2, h1.1, h1.2, h2.1, h2.2]
    simp
  | .all x φ, V, hV, hA => by
    simp only [RawFormula.varBound, max_le_iff] at hV
    have h1 := T_typed φ hV.2 hA
    have hN : WellTyped (schemaOf A) (RAExpr.diff (dom V) (T A V φ)) ∧
        arity (schemaOf A) (RAExpr.diff (dom V) (T A V φ)) = V := by
      rw [wt_diff, arity, (dom_typed V).2, h1.2]
      exact ⟨⟨(dom_typed V).1, h1.1, rfl⟩, rfl⟩
    have hprod : WellTyped (schemaOf A) (RAExpr.prod (dom V) (RAExpr.diff (dom V) (T A V φ))) ∧
        arity (schemaOf A) (RAExpr.prod (dom V) (RAExpr.diff (dom V) (T A V φ))) = V + V := by
      rw [wt_prod, arity, (dom_typed V).2, hN.2]
      exact ⟨⟨(dom_typed V).1, hN.1⟩, rfl⟩
    have hs := sels_typed (exPairs V x) ⟨hprod.1, fun p hp => by
      obtain ⟨j, hj, rfl⟩ := mem_exPairs.1 hp
      rw [hprod.2]
      split_ifs <;> exact ⟨by omega, by omega⟩⟩
    have hex : WellTyped (schemaOf A) (exQ V x (RAExpr.diff (dom V) (T A V φ))) ∧
        arity (schemaOf A) (exQ V x (RAExpr.diff (dom V) (T A V φ))) = V := by
      refine ⟨(wt_proj _ _).2 ⟨hs.1, fun i hi => ?_⟩, by simp [exQ, arity]⟩
      rw [hs.2, hprod.2]
      simp only [List.mem_range] at hi
      omega
    simp only [T]
    rw [wt_diff, arity, (dom_typed V).2, hex.2]
    exact ⟨⟨(dom_typed V).1, hex.1, rfl⟩, rfl⟩

end Proof
