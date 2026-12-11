import Proof.Interp

/-!
# What the formulas of the interpretation say
-/

namespace Proof

open Problem Classical FirstOrder Language Structure DescriptiveComplexity.SatOcc

variable {A : Type} [Language.sat.Structure A] [LinearOrder A]

/-- The CNF formula of a `Language.sat`-structure. -/
def cnfOf (A : Type) [Language.sat.Structure A] : CNF A :=
  ⟨fun c => IsCl c, fun c x => PosIn c x, fun c x => NegIn c x⟩

theorem sat_iff_cnf (A : Type) [Language.sat.Structure A] :
    DescriptiveComplexity.SAT A ↔ (cnfOf A).Sat := Iff.rfl

/-- Partial triples that are full embeddings. -/
def EmbV (φ : CNF A) : Val A → Prop
  | (some X, some ℓ, some Z) => Emb φ (X, ℓ, Z)
  | _ => False

theorem embV_iff (φ : CNF A) (v : Val A) : EmbV φ v ↔ ∃ τ, v = full τ ∧ Emb φ τ := by
  obtain ⟨a, b, c⟩ := v
  constructor
  · intro h
    rcases a with _ | X <;> rcases b with _ | ℓ <;> rcases c with _ | Z <;>
      simp only [EmbV] at h
    exact ⟨(X, ℓ, Z), rfl, h⟩
  · rintro ⟨τ, h, hτ⟩
    simp only [full, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact hτ

section Builders

variable {β : Type} {v : β → A}

theorem realize_lex3F (x y : Fin 3 → β) :
    (lex3F x y).Realize v ↔
      toLex (v (x 0), toLex (v (x 1), v (x 2))) ≤ toLex (v (y 0), toLex (v (y 1), v (y 2))) := by
  simp only [lex3F, Formula.realize_sup, Formula.realize_inf, realize_ltF, realize_eqF,
    realize_leF, Prod.Lex.toLex_le_toLex] <;> tauto

/-- Absent components are at the bottom (semantic form). -/
def CanonB (k : Kind) (w : Fin 3 → A) : Prop :=
  (k.1 = .none → IsBot (w 0)) ∧ (k.2.1 = .none → IsBot (w 1)) ∧ (k.2.2 = .none → IsBot (w 2))

theorem realize_canonKF (k : Kind) (x : Fin 3 → β) :
    (canonKF k x).Realize v ↔ CanonB k (fun c => v (x c)) := by
  unfold canonKF CanonB
  simp only [Formula.realize_inf]
  refine and_congr ?_ (and_congr ?_ ?_) <;> split_ifs with h <;>
    simp [h, DescriptiveComplexity.realize_botF]

theorem realize_embKF (K : Kind) (y : Fin 3 → β) :
    (embKF K y).Realize v ↔ EmbV (cnfOf A) (decode K (fun c => v (y c))) := by
  obtain ⟨kX, sL, kZ⟩ := K
  unfold embKF
  simp only [Formula.realize_inf]
  cases kX <;> cases sL <;> cases kZ <;>
    simp [occKF, xcondKF, decode, decN, decL, EmbV, Emb, Occ, cnfOf, eq_comm]

/-- Agreement of two partial triples on a pattern (semantic form). -/
def AgreeK (S : Pat) (k K : Kind) (w y : Fin 3 → A) : Prop :=
  (S.1 → k.1 = K.1 ∧ w 0 = y 0) ∧ (S.2.1 → k.2.1 = K.2.1 ∧ w 1 = y 1) ∧
    (S.2.2 → k.2.2 = K.2.2 ∧ w 2 = y 2)

theorem realize_agreeKF (S : Pat) (k K : Kind) (x y : Fin 3 → β) :
    (agreeKF S k K x y).Realize v ↔ AgreeK S k K (fun c => v (x c)) (fun c => v (y c)) := by
  unfold agreeKF AgreeK
  simp only [Formula.realize_inf]
  refine and_congr ?_ (and_congr ?_ ?_) <;> split_ifs <;> simp [*]

theorem realize_projExF' (S : Pat) (k : Kind) (x : Fin 3 → β) :
    (projExF S k x).Realize v ↔ ∃ (K : Kind) (y : Fin 3 → A),
      EmbV (cnfOf A) (decode K y) ∧ AgreeK S k K (fun c => v (x c)) y := by
  unfold projExF
  simp only [Formula.realize_iSup, Formula.realize_iExs, Formula.realize_inf, realize_embKF,
    realize_agreeKF, Sum.elim_inr, Sum.elim_inl]

theorem exists_agree_iff (φ : CNF A) {S : Pat} {k : Kind} (hk : patK k = S) (w : Fin 3 → A) :
    (∃ (K : Kind) (y : Fin 3 → A), EmbV φ (decode K y) ∧ AgreeK S k K w y) ↔
      ∃ τ, Emb φ τ ∧ projV S (full τ) = decode k w := by
  obtain ⟨k1, k2, k3⟩ := k
  obtain ⟨s1, s2, s3⟩ := S
  simp only [patK, Prod.mk.injEq] at hk
  obtain ⟨h1, h2, h3⟩ := hk
  constructor
  · rintro ⟨K, y, hE, hA⟩
    obtain ⟨τ, hτ, hEmb⟩ := (embV_iff φ _).mp hE
    refine ⟨τ, hEmb, ?_⟩
    obtain ⟨a1, a2, a3⟩ := hA
    simp only [decode, full, Prod.mk.injEq] at hτ
    obtain ⟨e1, e2, e3⟩ := hτ
    simp only [projV, decode, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · cases s1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have : k1 = .none := by simpa using h1.symm
        rw [this]; rfl
      · obtain ⟨hk, hw⟩ := a1 rfl
        simp only at hk
        simp only [↓reduceIte]
        rw [hw, hk, e1]; rfl
    · cases s2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have : k2 = .none := by simpa using h2.symm
        rw [this]; rfl
      · obtain ⟨hk, hw⟩ := a2 rfl
        simp only at hk
        simp only [↓reduceIte]
        rw [hw, hk, e2]; rfl
    · cases s3
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have : k3 = .none := by simpa using h3.symm
        rw [this]; rfl
      · obtain ⟨hk, hw⟩ := a3 rfl
        simp only at hk
        simp only [↓reduceIte]
        rw [hw, hk, e3]; rfl
  · rintro ⟨τ, hEmb, he⟩
    let b0 := w 0
    refine ⟨kindOf (full τ), coordsOf b0 (full τ), ?_, ?_, ?_, ?_⟩
    · rw [decode_kindOf]
      exact (embV_iff φ _).mpr ⟨τ, rfl, hEmb⟩
    · intro hs
      simp only at hs
      subst hs
      simp only [projV, decode, ↓reduceIte, Prod.mk.injEq] at he
      have hk1 : k1 ≠ .none := by simpa using h1
      simp only [full] at he
      refine ⟨?_, ?_⟩
      · simp only [kindOf, full]; rw [he.1, nkOf_decN]
      · simp only [coordsOf, full, Matrix.cons_val_zero]; rw [he.1, eltN_decN hk1]
    · intro hs
      simp only at hs
      subst hs
      simp only [projV, decode, ↓reduceIte, Prod.mk.injEq] at he
      have hk2 : k2 ≠ .none := by simpa using h2
      simp only [full] at he
      refine ⟨?_, ?_⟩
      · simp only [kindOf, full]; rw [he.2.1, lkOf_decL]
      · simp only [coordsOf, full, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [he.2.1, eltL_decL hk2]
    · intro hs
      simp only at hs
      subst hs
      simp only [projV, decode, ↓reduceIte, Prod.mk.injEq] at he
      have hk3 : k3 ≠ .none := by simpa using h3
      simp only [full] at he
      refine ⟨?_, ?_⟩
      · simp only [kindOf, full]; rw [he.2.2, nkOf_decN]
      · simp only [coordsOf, full, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        rw [he.2.2, eltN_decN hk3]

theorem realize_projExF {S : Pat} {k : Kind} (hk : patK k = S) (x : Fin 3 → β) :
    (projExF S k x).Realize v ↔ ∃ τ, Emb (cnfOf A) τ ∧ projV S (full τ) = decode k (fun c => v (x c)) := by
  rw [realize_projExF', exists_agree_iff _ hk]

theorem realize_noEmptyF : (noEmptyF (β := β)).Realize v ↔ (cnfOf A).NoEmpty := by
  unfold noEmptyF CNF.NoEmpty cnfOf
  simp only [Formula.realize_iAlls, Formula.realize_imp, Formula.realize_iExs,
    Formula.realize_sup, realize_clF, realize_posF, realize_negF, Sum.elim_inr, Sum.elim_inl]
  constructor
  · intro h c hc
    obtain ⟨x, hx⟩ := h (fun _ => c) hc
    exact ⟨x 0, hx⟩
  · intro h c hc
    obtain ⟨x, hx⟩ := h (c 0) hc
    exact ⟨fun _ => x, hx⟩

end Builders

end Proof
