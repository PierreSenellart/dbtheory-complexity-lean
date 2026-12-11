import Proof.CompConst

/-!
# Completeness of the walk: general facts
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {A : Type} [L.Structure A] [Fintype A] (h : WFP A)

open Classical

/-- The bits of a number, as a predicate on triples. -/
def nb (m : ℕ) (p : Fin 3 → A) : Prop := m.testBit (r3 h p) = true

theorem num3_nb {m : ℕ} (hm : m < 2 ^ (nA A ^ 3)) : num3 (nb h m) = m := by
  simp only [num3]
  have : bv (nA A ^ 3) (bits3 (nb h m)) = bv (nA A ^ 3) (bitsOf m) := by
    apply bv_congr
    intro i hi
    rw [bits3_unr3 h _ hi]
    simp only [nb, r3_unr3 h hi, bitsOf]
    simp
  rw [this, bv_bitsOf hm]

theorem nb_r3 (m : ℕ) (p : Fin 3 → A) : nb h m p ↔ m.testBit (r3 h p) = true := Iff.rfl

/-! ### Room -/

include h in
theorem room_of_trans (t : A) (ht : Kd .trans t) :
    4 ≤ nA A ∧ (TA A).numClocks + 3 ≤ nA A := by
  obtain ⟨-, -, hp, hg⟩ := h.fields t ht
  set r := uq sPRoot t
  set g := uq sGRoot t
  have hr : IsPN r := pn_root h (uq_spec hp).1
  have hgg : IsGN g := gn_root h (uq_spec hg).1
  have hi := (initE_spec h).1
  have hidx : Kd .idx (initE h) := (h.index _).1 ((h.index _).2.2.2.1 hi)
  have nidx : ∀ x : A, IsPN x ∨ IsGN x ∨ Kd .trans x → ¬ Kd .idx x := by
    intro x hx hix
    rcases hx with hx | hx | hx
    · rcases hx with hx | hx | hx | hx | hx <;> exact absurd (kd_unique h hx hix) (by decide)
    · rcases hx with hx | hx | hx | hx <;> exact absurd (kd_unique h hx hix) (by decide)
    · exact absurd (kd_unique h hx hix) (by decide)
  have rg : r ≠ g := by
    intro e
    rw [e] at hr
    rcases hr with hx | hx | hx | hx | hx <;> rcases hgg with hy | hy | hy | hy <;>
      exact absurd (kd_unique h hx hy) (by decide)
  have rt : r ≠ t := by
    intro e; rw [e] at hr
    rcases hr with hx | hx | hx | hx | hx <;> exact absurd (kd_unique h hx ht) (by decide)
  have gt : g ≠ t := by
    intro e; rw [e] at hgg
    rcases hgg with hx | hx | hx | hx <;> exact absurd (kd_unique h hx ht) (by decide)
  -- the clocks are index elements
  have hcl : (TA A).numClocks ≤ (Finset.univ.filter fun x : A => Kd .idx x).card := by
    have : (TA A).numClocks = (Finset.univ.filter fun k => r1 (CP A) sClock k).card := rfl
    rw [this]
    calc (Finset.univ.filter fun k => r1 (CP A) sClock k).card
        = (Finset.univ.filter fun x : A => R1 sClock x).card := by
          apply Finset.card_bij (fun k _ => el A k)
          · intro k hk; simpa [r1_CP_iff] using hk
          · intro a _ b _ hab; exact el_injective h hab
          · intro x hx; exact ⟨pos h x, by simpa [r1_CP_iff, el_pos] using hx, el_pos h x⟩
      _ ≤ _ := Finset.card_le_card fun x hx => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact (h.index x).2.2.1 hx
  have hsub : (Finset.univ.filter fun x : A => Kd .idx x) ⊆ Finset.univ \ {t, r, g} := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    refine ⟨fun e => nidx x (Or.inr (Or.inr (e ▸ ht))) hx, fun e => nidx x (Or.inl (e ▸ hr)) hx,
      fun e => nidx x (Or.inr (Or.inl (e ▸ hgg))) hx⟩
  have hc3 : ({t, r, g} : Finset A).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair rg]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm rt, Ne.symm gt⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_sdiff, Finset.inter_univ, hc3, Finset.card_univ] at hle
  have hidxpos : 1 ≤ (Finset.univ.filter fun x : A => Kd .idx x).card :=
    Finset.card_pos.mpr ⟨initE h, by simpa using hidx⟩
  have hn : nA A = Fintype.card A := rfl
  constructor <;> omega

theorem two_mul_le_pow (n : ℕ) : 2 * (n + 1) ≤ 2 ^ (n + 3) := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

/-! ### Domains of grid valuations -/

include h in
theorem gridPath_dom {D : ℚ} {G M : ℕ} {m : ℕ} {ν : ℕ → Valuation} {τ : ℕ → Transition}
    {j : ℕ → ℕ} (hν0 : ν 0 = Valuation.empty)
    (hτ : ∀ k ≤ m, τ k ∈ (TA A).trans)
    (hlt : ∀ k < m, RegEq D M (Valuation.reset (τ k).resets ((ν k).add (j k / (G * D))))
      (ν (k + 1))) :
    ∀ k ≤ m, ∀ z, (ν k z).isSome → z < nA A := by
  intro k
  induction k with
  | zero => intro _ z hz; simp [hν0, Valuation.empty] at hz
  | succ k ih =>
    intro hk z hz
    rw [← (hlt k (by omega)).1 z] at hz
    simp only [Valuation.reset, Valuation.add] at hz
    split_ifs at hz with hzr
    · obtain ⟨t, -, ht⟩ := (mem_trans_iff h (τ k)).mp (hτ k (by omega))
      rw [ht] at hzr
      exact resets_lt h t hzr
    · exact ih (by omega) z (by simpa using hz)

/-! ### The constants as an assignment -/

/-- The persistent relations, with the constants of the completeness proof. -/
noncomputable def Pc0 : wB.Assignment A := fun i =>
  match i with
  | .QB => fun (x : Fin 3 → A) => nb h (Qst h) ![x 0, x 1, x 2]
  | .QA => fun (x : Fin 4 → A) => nb h (qst h (x 0)) ![x 1, x 2, x 3]
  | .CA => fun (x : Fin 4 → A) => nb h (Cst h (x 0)) ![x 1, x 2, x 3]
  | _ => fun _ => False

theorem N0_QB (σ : wB.Assignment A) (hσ : ∀ x : Fin 3 → A, σ .QB x ↔ Pc0 h .QB x) :
    N0 σ .QB = nb h (Qst h) := by
  funext p
  have e : (![p 0, p 1, p 2] : Fin 3 → A) = p := by funext j; fin_cases j <;> rfl
  show σ .QB ![p 0, p 1, p 2] = nb h (Qst h) p
  rw [propext (hσ _)]
  show nb h (Qst h) ![p 0, p 1, p 2] = nb h (Qst h) p
  rw [e]

theorem N1_QA (σ : wB.Assignment A) (hσ : ∀ x : Fin 4 → A, σ .QA x ↔ Pc0 h .QA x) (a : A) :
    N1 σ .QA a = nb h (qst h a) := by
  funext p
  have e : (![p 0, p 1, p 2] : Fin 3 → A) = p := by funext j; fin_cases j <;> rfl
  show σ .QA ![a, p 0, p 1, p 2] = nb h (qst h a) p
  rw [propext (hσ _)]
  show nb h (qst h a) ![p 0, p 1, p 2] = nb h (qst h a) p
  rw [e]

theorem N1_CA (σ : wB.Assignment A) (hσ : ∀ x : Fin 4 → A, σ .CA x ↔ Pc0 h .CA x) (a : A) :
    N1 σ .CA a = nb h (Cst h a) := by
  funext p
  have e : (![p 0, p 1, p 2] : Fin 3 → A) = p := by funext j; fin_cases j <;> rfl
  show σ .CA ![a, p 0, p 1, p 2] = nb h (Cst h a) p
  rw [propext (hσ _)]
  show nb h (Cst h a) ![p 0, p 1, p 2] = nb h (Cst h a) p
  rw [e]

end Proof
