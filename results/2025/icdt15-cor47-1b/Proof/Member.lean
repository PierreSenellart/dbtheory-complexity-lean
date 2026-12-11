import Proof.Bridge

/-!
# The kernel of the `Σ₁` definition of the complement, on words
-/

set_option linter.style.haveILetI false

noncomputable section

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Spec Classical

variable {b : ℕ}

/-- For `m` positive examples: representatives, and a failure of safety or a homomorphism into
a negative example. -/
def partF (m : Fin (b + 1)) : (Lk b).Formula Empty :=
  Formula.iExs (Fin m.val) (repsF (fun j => Sum.inr j) ⊓
    (∼(safeF (fun j => Sum.inr j)) ⊔
      exF (negCloseF (Sum.inr ()) ⊓ homOKF m (fun j => Sum.inl (Sum.inr j)) (Sum.inr ()))))

/-- The alignment relations are correct. -/
def alOK (b : ℕ) : (Lk b).Formula Empty :=
  alOKF 0 (fun y => isDF y) (fun y => sepF y) ⊓
    alOKF 1 (fun y => isSF y) (fun y => factCloseF y) ⊓
    alOKF 2 (fun y => sepF y) (fun y => closeF y)

/-- The kernel. -/
def kernel (b : ℕ) : (Lk b).Sentence :=
  alOK b ⊓ (cardBadF b ⊔ ∼(wfF b) ⊔ Formula.iSup (fun m : Fin (b + 1) => partF m))

variable {w : List Letter}

theorem lt_of_isD {y : ℕ} (h : IsD w y) : y < w.length :=
  lt_of_ne_stop (by rcases h with h | h <;> rw [h] <;> decide)

theorem lt_of_isS {y : ℕ} (h : IsS w y) : y < w.length :=
  lt_of_ne_stop (by rcases h with h | h <;> rw [h] <;> decide)

theorem lt_of_isSep {y : ℕ} (h : IsSep w y) : y < w.length :=
  lt_of_ne_stop (by unfold IsSep at h; rw [h]; decide)

theorem lt_of_factClose {y : ℕ} (h : FactClose w y) : y < w.length :=
  lt_of_ne_stop (by rw [h.1]; decide)

theorem sat_alOK (ρ : (blockB b).Assignment (Fin w.length)) (v : Empty → Fin w.length) :
    Sat b w ρ (alOK b) v ↔ AlCorrect ρ := by
  unfold alOK AlCorrect
  rw [sat_inf, sat_inf, sat_alOKF 0 hD0 hSep (disj_D w) (fun y h => lt_of_isD h),
    sat_alOKF 1 hS0 hFC (disj_S w) (fun y h => lt_of_isS h),
    sat_alOKF 2 hSep hCl (disj_T w) (fun y h => lt_of_isSep h), and_assoc]

/-- The true alignment relations (and empty homomorphism relations). -/
def rho0 (b : ℕ) (w : List Letter) : (blockB b).Assignment (Fin w.length) := fun i =>
  match i with
  | .inl k => fun x =>
    if k = 0 then IsD w (x 0) ∧ IsD w (x 1) ∧ bidx (IsD w) (IsSep w) (x 0) = bidx (IsD w) (IsSep w) (x 1)
    else if k = 1 then IsS w (x 0) ∧ IsS w (x 1) ∧
      bidx (IsS w) (FactClose w) (x 0) = bidx (IsS w) (FactClose w) (x 1)
    else IsSep w (x 0) ∧ IsSep w (x 1) ∧ bT w (x 0) = bT w (x 1)
  | .inr _ => fun _ => False

theorem alCorrect_rho0 : AlCorrect (rho0 b w) := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩ <;> simp [rho0]

/-- Replace the homomorphism relation for `m` positive examples. -/
def updH (ρ : (blockB b).Assignment (Fin w.length)) (m : Fin (b + 1))
    (Hr : (Fin (m.val + 2) → Fin w.length) → Prop) : (blockB b).Assignment (Fin w.length) :=
  fun i => match i with
  | .inl k => ρ (.inl k)
  | .inr m' => if h : m' = m then by subst h; exact Hr else ρ (.inr m')

theorem updH_self (ρ : (blockB b).Assignment (Fin w.length)) (m : Fin (b + 1))
    (Hr : (Fin (m.val + 2) → Fin w.length) → Prop) : updH ρ m Hr (Sum.inr m) = Hr := by
  simp [updH]

theorem alCorrect_update {ρ : (blockB b).Assignment (Fin w.length)} (h : AlCorrect ρ)
    (m : Fin (b + 1)) (Hr : (Fin (m.val + 2) → Fin w.length) → Prop) :
    AlCorrect (updH ρ m Hr) :=
  ⟨fun x y => h.1 x y, fun x y => h.2.1 x y, fun x y => h.2.2 x y⟩

theorem sat_partF {ρ : (blockB b).Assignment (Fin w.length)} (hal : AlCorrect ρ)
    (m : Fin (b + 1)) (v : Empty → Fin w.length) :
    Sat b w ρ (partF m) v ↔ ∃ c : Fin m.val → Fin w.length,
      ((∀ j, PosClose w (c j)) ∧ ∀ c' : Fin w.length, PosClose w c' → ∃ j, exm w c' = exm w (c j)) ∧
      (¬ SafeN w c ∨ ∃ cn : Fin w.length, NegClose w cn ∧ HomN w (ρ (Sum.inr m)) c cn) := by
  simp only [partF, sat_iExs, sat_inf, sat_repsF hal, sat_sup, sat_not, sat_safeF hal, sat_exF,
    sat_negCloseF, sat_homOKF hal, Sum.elim_inr, Sum.elim_inl, Function.comp_def]

/-- **The kernel defines the complement, on words.** -/
theorem kernel_iff (w : List Letter) (v : Empty → Fin w.length) :
    (∃ ρ, Sat b w ρ (kernel b) v) ↔ ¬ Problem.IsYes b (parse w) := by
  constructor
  · rintro ⟨ρ, hρ⟩
    simp only [kernel, sat_inf, sat_sup, sat_not, sat_iSup] at hρ
    obtain ⟨hal, hrest⟩ := hρ
    rw [sat_alOK] at hal
    rw [sat_cardBadF hal, sat_wfF hal] at hrest
    rintro ⟨hb, hwf, hgen⟩
    have hy : Problem.IsYes b (inp w) := ⟨hb, hwf, hgen⟩
    rcases hrest with (h | h) | ⟨m, h⟩
    · have h' : b + 1 ≤ (parse w).pos.card + (parse w).neg.card := h
      omega
    · exact h hwf
    · rw [sat_partF hal] at h
      obtain ⟨c, ⟨hc1, hc2⟩, h⟩ := h
      have hS : Setting w c := ⟨hwf, hc1, hc2⟩
      have := (isYes_iff b (inp w) (psOf c) hS.mem_ps).mp hy
      rcases h with h | ⟨cn, hcn, hH⟩
      · exact h ((safeN_iff hS).mpr this.2.2.1)
      · apply this.2.2.2 (exm w cn) (by rw [inp_neg, mem_neg_iff]; exact ⟨cn, cn.2, hcn, rfl⟩)
        exact (homN_iff hS hcn).mp ⟨_, hH⟩
  · intro hno
    have hal0 := alCorrect_rho0 (b := b) (w := w)
    have hsat0 : ∀ ρ, AlCorrect ρ → (Sat b w ρ (kernel b) v ↔
        (b + 1 ≤ (inp w).pos.card + (inp w).neg.card ∨ ¬ (inp w).WellFormed) ∨
          ∃ m, Sat b w ρ (partF m) v) := by
      intro ρ hal
      simp only [kernel, sat_inf, sat_sup, sat_not, sat_iSup, sat_alOK, sat_cardBadF hal,
        sat_wfF hal]
      exact ⟨fun h => h.2, fun h => ⟨hal, h⟩⟩
    by_cases hb : (inp w).pos.card + (inp w).neg.card ≤ b
    swap
    · exact ⟨rho0 b w, (hsat0 _ hal0).mpr (Or.inl (Or.inl (by omega)))⟩
    by_cases hwf : (inp w).WellFormed
    swap
    · exact ⟨rho0 b w, (hsat0 _ hal0).mpr (Or.inl (Or.inr hwf))⟩
    -- representatives of the positive examples
    have hpre : ∀ e ∈ (inp w).pos, ∃ c : Fin w.length, PosClose w c ∧ exm w c = e := by
      intro e he
      rw [inp_pos, mem_pos_iff] at he
      obtain ⟨c, hc, h1, h2⟩ := he
      exact ⟨⟨c, hc⟩, h1, h2⟩
    choose g hg1 hg2 using hpre
    let c : Fin (inp w).pos.card → Fin w.length := fun j => g _ ((inp w).pos.equivFin.symm j).2
    have hS : Setting w c := by
      refine ⟨hwf, fun j => hg1 _ _, fun c' hc' => ?_⟩
      have he : exm w c' ∈ (inp w).pos := by
        rw [inp_pos, mem_pos_iff]; exact ⟨c', c'.2, hc', rfl⟩
      refine ⟨(inp w).pos.equivFin ⟨_, he⟩, ?_⟩
      simp only [c, Equiv.symm_apply_apply, hg2]
    let mF : Fin (b + 1) := ⟨(inp w).pos.card, by omega⟩
    have hyes := isYes_iff b (inp w) (psOf c) hS.mem_ps
    have hnot : ¬ SafeQ (qstar (inp w).query (psOf c)) ∨ ∃ e ∈ (inp w).neg,
        Problem.Answers (qstar (inp w).query (psOf c)) e.1 e.2 := by
      by_contra hc
      simp only [not_or, not_not, not_exists, not_and] at hc
      exact hno (hyes.mpr ⟨hb, hwf, hc.1, fun e he => hc.2 e he⟩)
    rcases hnot with hsafe | ⟨e, he, hans⟩
    · refine ⟨rho0 b w, (hsat0 _ hal0).mpr (Or.inr ⟨mF, ?_⟩)⟩
      rw [sat_partF hal0]
      exact ⟨c, ⟨hS.pos, hS.cover⟩, Or.inl fun h => hsafe ((safeN_iff hS).mp h)⟩
    · rw [inp_neg, mem_neg_iff] at he
      obtain ⟨cn, hcn, h1, rfl⟩ := he
      obtain ⟨Hr, hHr⟩ := (homN_iff hS (cn := ⟨cn, hcn⟩) h1).mpr hans
      have hal1 := alCorrect_update hal0 mF Hr
      refine ⟨_, (hsat0 _ hal1).mpr (Or.inr ⟨mF, ?_⟩)⟩
      rw [sat_partF hal1]
      refine ⟨c, ⟨hS.pos, hS.cover⟩, Or.inr ⟨⟨cn, hcn⟩, h1, ?_⟩⟩
      rw [updH_self]
      exact hHr

end Proof

end
