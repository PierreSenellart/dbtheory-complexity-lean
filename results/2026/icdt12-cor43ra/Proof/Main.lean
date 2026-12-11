import Proof.Decode

/-!
# The reduction, and RE-hardness

For a problem `P` defined by an `∃SO[new]` sentence with block `B` and kernel `φ`, the
interpretation of `MAProof.Cfg.interp` with the template `MAProof.final B enc φ` is an
ordered first-order reduction from `P` to `Spec.wellFormed ⊓ Spec.problem`
(`MAProof.reduction`). Cofinal hardness then gives `MainStatement`.

This is the proof of Comer and Tannen (Corollary 4.3, item 3, through Theorem 4.2):
finite satisfiability of a first-order sentence (Trakhtenbrot), in the form of the
kernel of an `∃SO[new]` definition, is reduced to the satisfiability of a relational
algebra query, which is the missing answer problem for the empty instance and the
empty tuple.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace MAProof

open FirstOrder Language Structure Problem DescriptiveComplexity Spec

variable {L : FirstOrder.Language.{0, 0}}

/-! ### Bounds on templates -/

namespace Tm

/-- The largest number written in a template. -/
def maxNum : Tm (HD L) → ℕ
  | .rel _ => 0
  | .cst => 0
  | .selEq i j t => max i (max j (maxNum t))
  | .selC i t => max i (maxNum t)
  | .proj is t => max is.sum (maxNum t)
  | .prod t₁ t₂ => max (maxNum t₁) (maxNum t₂)
  | .union t₁ t₂ => max (maxNum t₁) (maxNum t₂)
  | .diff t₁ t₂ => max (maxNum t₁) (maxNum t₂)
  | .hole _ => 0

/-- The longest projection list of a template. -/
def maxProj : Tm (HD L) → ℕ
  | .rel _ => 0
  | .cst => 0
  | .selEq _ _ t => maxProj t
  | .selC _ t => maxProj t
  | .proj is t => max is.length (maxProj t)
  | .prod t₁ t₂ => max (maxProj t₁) (maxProj t₂)
  | .union t₁ t₂ => max (maxProj t₁) (maxProj t₂)
  | .diff t₁ t₂ => max (maxProj t₁) (maxProj t₂)
  | .hole _ => 0

/-- Relation symbols below `ns` and holes of arity at most `dim`. -/
def RH (ns dim : ℕ) : Tm (HD L) → Prop
  | .rel R => R < ns
  | .cst => True
  | .selEq _ _ t => RH ns dim t
  | .selC _ t => RH ns dim t
  | .proj _ t => RH ns dim t
  | .prod t₁ t₂ => RH ns dim t₁ ∧ RH ns dim t₂
  | .union t₁ t₂ => RH ns dim t₁ ∧ RH ns dim t₂
  | .diff t₁ t₂ => RH ns dim t₁ ∧ RH ns dim t₂
  | .hole h => h.1 ≤ dim

theorem lt_two_pow_of_lt {x nb : ℕ} (h : x < nb) : x < 2 ^ nb :=
  h.trans (Nat.lt_two_pow_self)

theorem ok_of {ns nb W dim : ℕ} : ∀ (t : Tm (HD L)), RH ns dim t → maxNum t < nb →
    maxProj t ≤ W → Ok ns nb W dim t
  | .rel R, h, _, _ => h
  | .cst, _, _, _ => trivial
  | .selEq i j t, h, h1, h2 => by
    simp only [maxNum, max_lt_iff] at h1
    exact ⟨lt_two_pow_of_lt h1.1, lt_two_pow_of_lt h1.2.1, ok_of t h h1.2.2 h2⟩
  | .selC i t, h, h1, h2 => by
    simp only [maxNum, max_lt_iff] at h1
    exact ⟨lt_two_pow_of_lt h1.1, ok_of t h h1.2 h2⟩
  | .proj is t, h, h1, h2 => by
    simp only [maxNum, max_lt_iff] at h1
    simp only [maxProj, max_le_iff] at h2
    refine ⟨h2.1, fun i hi => lt_two_pow_of_lt ?_, ok_of t h h1.2 h2.2⟩
    exact lt_of_le_of_lt (List.le_sum_of_mem hi) h1.1
  | .prod t₁ t₂, h, h1, h2 => by
    simp only [maxNum, max_lt_iff] at h1
    simp only [maxProj, max_le_iff] at h2
    exact ⟨ok_of t₁ h.1 h1.1 h2.1, ok_of t₂ h.2 h1.2 h2.2⟩
  | .union t₁ t₂, h, h1, h2 => by
    simp only [maxNum, max_lt_iff] at h1
    simp only [maxProj, max_le_iff] at h2
    exact ⟨ok_of t₁ h.1 h1.1 h2.1, ok_of t₂ h.2 h1.2 h2.2⟩
  | .diff t₁ t₂, h, h1, h2 => by
    simp only [maxNum, max_lt_iff] at h1
    simp only [maxProj, max_le_iff] at h2
    exact ⟨ok_of t₁ h.1 h1.1 h2.1, ok_of t₂ h.2 h1.2 h2.2⟩
  | .hole _, h, _, _ => h

theorem rh_selEqs {ns dim : ℕ} (l : List (ℕ × ℕ)) (t : Tm (HD L)) (h : RH ns dim t) :
    RH ns dim (selEqs l t) := by
  induction l with
  | nil => exact h
  | cons p l ih => exact ih

theorem rh_un {ns dim : ℕ} (hns : 0 < ns) : ∀ n, RH ns dim (un n : Tm (HD L))
  | 0 => trivial
  | n + 1 => ⟨rh_un hns n, hns⟩

end Tm

variable [L.IsRelational] (B : SOBlock) {r : ℕ} (eqv : B.ι ≃ Fin r)

theorem rh_tr (dim : ℕ) : ∀ {n : ℕ} (φ : (Lk L B).BoundedFormula Empty n), maxAr B φ ≤ dim →
    Tm.RH (r + 1) dim (tr B (enc' B eqv) φ) := by
  intro n φ
  induction φ with
  | falsum => intro _; simp only [tr, Tm.RH]; exact ⟨Tm.rh_un (by omega) _, Tm.rh_un (by omega) _⟩
  | equal t₁ t₂ => intro _; simp only [tr, Tm.RH]; exact Tm.rh_un (by omega) _
  | @rel n k R ts =>
    intro hmax
    simp only [maxAr] at hmax
    rcases R with rr | X
    · simp only [tr, Tm.RH]
      exact Tm.rh_selEqs _ _ ⟨Tm.rh_un (by omega) _, hmax⟩
    · simp only [tr, Tm.RH]
      refine Tm.rh_selEqs _ _ ⟨Tm.rh_un (by omega) _, ?_⟩
      simp only [Tm.RH, enc']
      have := (eqv X.1).2
      omega
  | imp φ ψ ihφ ihψ =>
    intro hmax
    simp only [maxAr, max_le_iff] at hmax
    simp only [tr, Tm.RH]
    exact ⟨⟨Tm.rh_un (by omega) _, ihφ hmax.1⟩, ihψ hmax.2⟩
  | all φ ih =>
    intro hmax
    simp only [maxAr] at hmax
    simp only [tr, Tm.RH]
    exact ⟨Tm.rh_un (by omega) _, Tm.rh_un (by omega) _, ih hmax⟩

/-! ### The configuration of the reduction -/

/-- The configuration built from the kernel `φ`. -/
noncomputable def cfgOf (φ : (Lk L B).Sentence) : Cfg L where
  T := final B (enc' B eqv) φ
  S := S0 B eqv
  dim := maxAr B φ + 1
  nb := Tm.maxNum (final B (enc' B eqv) φ) + (S0 B eqv).sum + 1
  W := Tm.maxProj (final B (enc' B eqv) φ)
  K := Tm.tb (maxAr B φ + 1) (final B (enc' B eqv) φ)

variable (φ : (Lk L B).Sentence)

theorem length_S0 : (S0 B eqv).length = r + 1 := by simp [S0]

theorem cfgOf_ok : (cfgOf B eqv φ).T.Ok (cfgOf B eqv φ).S.length (cfgOf B eqv φ).nb
    (cfgOf B eqv φ).W (cfgOf B eqv φ).dim := by
  refine Tm.ok_of _ ?_ (by simp only [cfgOf]; omega) le_rfl
  simp only [cfgOf, length_S0]
  refine ⟨rh_tr B eqv _ φ (by omega), Tm.rh_un (by omega) _, by simp [oldT, Tm.RH],
    by simp [Tm.RH]⟩

theorem cfgOf_S : ∀ x ∈ (cfgOf B eqv φ).S, x < 2 ^ (cfgOf B eqv φ).nb := by
  intro x hx
  apply Tm.lt_two_pow_of_lt
  have := List.le_sum_of_mem hx
  simp only [cfgOf] at this ⊢
  omega

/-! ### Correctness -/

section Correct

variable (A : Type) [L.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

theorem wellFormed_MM (c : Cfg L) : wellFormed (MM c A) := by
  rw [wellFormed, DecisionProblem.ofSentence_holds, realize_wfSentence]
  simp only [hlt]
  refine ⟨fun x => lt_irrefl x, fun x y z => lt_trans, fun x y => ?_⟩
  rcases lt_trichotomy x y with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem wt_hqA (c : Cfg L) {k : ℕ} (rr : L.Relations k ⊕ Language.oldMark.Relations k)
    (hk : k ≤ c.dim) (S : Schema) :
    RAExpr.WellTyped S (hqA c A ⟨k, rr⟩) ∧ RAExpr.arity S (hqA c A ⟨k, rr⟩) = k + 1 := by
  have hpos := lexList_pos (c := c) (A := A)
  refine wt_chainQ S (k + 1) _ ?_ ?_
  · intro h
    rw [List.map_eq_nil_iff] at h
    exact List.ne_nil_of_length_pos hpos h
  · intro q hq
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hq
    have := wt_itemQ S (vals (yesV c A) (noV c A) (kap c A) ⟨k, rr⟩ a) (by simp [vals])
    rw [length_vals _ _ _ rr hk] at this
    exact this

theorem exists_repair_iff (S : Schema) (Q : RAExpr) :
    (∃ U : Update, IsRepair S Q ∅ [] U) ↔ ∃ D : Database, IsDatabase S D ∧ [] ∈ RAExpr.eval D Q := by
  constructor
  · rintro ⟨U, ⟨hins, hdel⟩, hmem⟩
    have hdel' : U.del = ∅ := Finset.subset_empty.mp hdel
    refine ⟨U.ins, fun f hf => (hins f hf).1, ?_⟩
    simpa [Update.apply, hdel'] using hmem
  · rintro ⟨D, hD, hmem⟩
    refine ⟨⟨D, ∅⟩, ⟨fun f hf => ⟨hD f hf, by simp⟩, by simp⟩, ?_⟩
    simpa [Update.apply] using hmem

theorem correct_of (P : DecisionProblem L)
    (hP : ∀ (A : Type) [L.Structure A] [Finite A] [Nonempty A],
      P A ↔ ∃ m : ℕ, SORealize (newLang L) (A ⊕ Fin m) [B] φ true) :
    P A ↔ (wellFormed ⊓ problem) (MM (cfgOf B eqv φ) A) := by
  set c := cfgOf B eqv φ with hc
  have hdim : 0 < c.dim := by simp [hc, cfgOf]
  rw [DecisionProblem.min_holds]
  refine (hP A).trans ?_
  rw [← sem B eqv (fun a => mem_lexList (c := c) (A := A) a) (kap_injective (A := A) hdim)
    (yesV_ne_noV (c := c) (A := A))
    (by simp [hc, cfgOf]) φ (by simp [hc, cfgOf])]
  change _ ↔ _ ∧ IsYes (instOf (MM c A))
  rw [instOf_eq (cfgOf_ok B eqv φ) (cfgOf_S B eqv φ) le_rfl]
  have hwt := wt_final B (enc' B eqv) (yesV c A) (hqA c A) (S0 B eqv) c.dim (S0_zero B eqv)
    (S0_X B eqv) (fun rr hk => wt_hqA A c rr hk _) (by simp [hc, cfgOf]) φ
    (by simp [hc, cfgOf])
  simp only [IsYes]
  rw [exists_repair_iff]
  constructor
  · intro h
    exact ⟨wellFormed_MM A c, hwt.1, fun f hf => by simp at hf, hwt.2.symm, h⟩
  · rintro ⟨-, -, -, -, h⟩
    exact h

end Correct

/-! ### The reduction -/

theorem reduction (P : DecisionProblem L) (hP : SigmaSONewDefinable P) :
    Nonempty (P ≤ʳᶠᵒ[≤] (wellFormed ⊓ problem)) := by
  obtain ⟨B, φ, hφ⟩ := hP
  letI := Fintype.ofFinite B.ι
  let eqv := Fintype.equivFin B.ι
  let c := cfgOf B eqv φ
  haveI : Nonempty c.Tg := ⟨⟨TgR.yes, c.mem_yes⟩⟩
  refine ⟨OrderedFOReduction.toRel
    { Tag := c.Tg
      dim := c.dim
      toInterpretation := c.interp
      correct := fun A _ _ _ _ => ?_ }⟩
  letI := Fintype.ofFinite A
  exact correct_of B eqv φ A P hφ

end MAProof
