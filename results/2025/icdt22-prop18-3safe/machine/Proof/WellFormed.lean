import Proof.Reduction

/-! # The instances of the reduction are well formed -/

namespace Proof

open Problem Cslib.Logic.FO RawFormula

section Arity

variable (S : List ℕ) (E : List (ℕ × Finset AccessPattern))

omit S E in
theorem ar_diff {S E} {e₁ e₂ : Expr} {a : ℕ} (h₁ : arity S E e₁ = some a)
    (h₂ : arity S E e₂ = some a) : arity S E (.diff e₁ e₂) = some a := by
  simp [arity, h₁, h₂]

omit S E in
theorem ar_prod {S E} {e₁ e₂ : Expr} {a b : ℕ} (h₁ : arity S E e₁ = some a)
    (h₂ : arity S E e₂ = some b) : arity S E (.prod e₁ e₂) = some (a + b) := by
  simp [arity, h₁, h₂]

omit S E in
theorem ar_proj {S E} {e : Expr} {a : ℕ} {s : List ℕ} (h : arity S E e = some a)
    (hs : ∀ k ∈ s, 1 ≤ k ∧ k ≤ a) : arity S E (.proj s e) = some s.length := by
  simp only [arity, h, Option.bind_eq_bind, Option.bind_some]
  rw [ite_eq_left_iff.2 (fun h => absurd hs h)]

omit S E in
theorem ar_db {S E} {R : ℕ} {a : ℕ} (h : S[R]? = some a) : arity S E (.db R) = some a := by
  simp [arity, h]

theorem arity_domPow (hS : S[0]? = some 1) : ∀ n, arity S E (domPow n) = some n
  | 0 => by simp [domPow_zero, arity]
  | n + 1 => by
    rw [domPow_succ]
    simp [arity, hS, arity_domPow hS n, Nat.add_comm]

theorem arity_selAll (e : Expr) (n : ℕ) (he : arity S E e = some n) :
    ∀ ps : List (ℕ × ℕ), (∀ p ∈ ps, 1 ≤ p.1 ∧ p.1 ≤ n ∧ 1 ≤ p.2 ∧ p.2 ≤ n) →
      arity S E (selAll ps e) = some n
  | [], _ => by simpa [selAll] using he
  | p :: ps, h => by
    have ih := arity_selAll e n he ps (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [selAll, List.foldr_cons] at ih ⊢
    simp [arity, ih, h p List.mem_cons_self]

theorem arity_trans (A : List (ℕ × ℕ)) (hS : S = 1 :: A.map Prod.snd) (V : ℕ) :
    ∀ ψ : RawFormula, ψ.varBound ≤ V → (∀ p ∈ ψ.atoms, p ∈ A) →
      arity S E (trans A V ψ) = some V
  | falsum, _, _ => by
    simp [trans, arity, arity_domPow S E (by simp [hS])]
  | equal x y, hV, _ => by
    simp only [varBound] at hV
    simp only [trans, arity, arity_domPow S E (by simp [hS]), Option.bind_eq_bind,
      Option.bind_some]
    split_ifs with h
    · rfl
    · exact absurd (by omega) h
  | rel r args, hV, hA => by
    have hargs := lt_of_varBound_rel hV
    have hmem : (r, args.length) ∈ A := hA _ (by simp [atoms])
    have hj := List.idxOf_lt_length_iff.2 hmem
    have hR : S[relIdx A r args.length]? = some args.length := by
      simp [hS, relIdx, hj, List.getElem_idxOf hj]
    have hprod : arity S E (.prod (domPow V) (.db (relIdx A r args.length))) =
        some (V + args.length) := by
      simp [arity, arity_domPow S E (by simp [hS]), hR]
    have hsel := arity_selAll S E _ _ hprod (relPairs V args) (by
      intro p hp
      simp only [relPairs, List.mem_map, List.mem_range] at hp
      obtain ⟨i, hi, rfl⟩ := hp
      have := hargs _ (List.getElem_mem hi)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      omega)
    simp only [trans, arity, hsel, Option.bind_eq_bind, Option.bind_some]
    split_ifs with h
    · simp [firstPos]
    · exact absurd (by simp [firstPos]; omega) h
  | imp φ ψ, hV, hA => by
    simp only [varBound] at hV
    simp only [atoms, List.mem_append] at hA
    have h1 := arity_trans A hS V φ (le_trans (le_max_left _ _) hV)
      (fun p hp => hA p (Or.inl hp))
    have h2 := arity_trans A hS V ψ (le_trans (le_max_right _ _) hV)
      (fun p hp => hA p (Or.inr hp))
    simp [trans, arity, arity_domPow S E (by simp [hS]), h1, h2]
  | all x φ, hV, hA => by
    simp only [varBound] at hV
    simp only [atoms] at hA
    have h1 := arity_trans A hS V φ (le_trans (le_max_right _ _) hV) hA
    have hd := arity_domPow S E (by simp [hS]) V
    have hprod := ar_prod (ar_diff hd h1) (ar_db (S := S) (E := E) (R := 0) (a := 1) (by simp [hS]))
    have hproj := ar_proj hprod (s := setPos V x) (by
      intro k hk; simp [setPos] at hk; obtain ⟨j, hj, rfl⟩ := hk; split_ifs <;> omega)
    rw [show (setPos V x).length = V by simp [setPos]] at hproj
    exact ar_diff hd hproj

end Arity

theorem wellFormed_inst (φ : RawFormula) : WellFormed (inst φ) := by
  refine ⟨by simp [AccessSchemaWF, inst, accSchema], ?_⟩
  have h := arity_trans (schema φ) accSchema φ.atoms rfl φ.varBound φ le_rfl (fun _ h => h)
  have hd := arity_domPow (schema φ) accSchema (by simp [schema]) φ.varBound
  have h0 : arity (schema φ) accSchema (.db 0) = some 1 := ar_db (by simp [schema])
  have hL : arity (schema φ) accSchema (.ext 0) = some 1 := by simp [arity, accSchema]
  have := ar_prod hL (ar_prod (ar_diff hd (ar_diff hd h)) h0)
  simp only [inst, safetyExpr, formExpr, inter, this, Option.isSome_some]

end Proof
