import Proof.Blocks
import Proof.Gadget
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.Prenex

/-!
# The reduction from `TQBFCNF` and its correctness
-/

namespace CRPQMin

open Problem Cslib.Logic.PL Cslib.Complexity GeneralizedGeography

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! ### The yes-instances of the gadget -/

theorem isYes_gadget (q : Param) {A : Finset ℕ} {H D C : ℕ} {R1 R2 : RegularExpression ℕ}
    (hHD : H ≠ D) (hCH : C ≠ H) (hCD : C ≠ D) (hH : H ∈ A) (hD : D ∈ A) (hC : C ∈ A)
    (hA1 : ∀ a ∈ regLetters R1, a ∈ A) (hA2 : ∀ a ∈ regLetters R2, a ∈ A)
    (hR1 : ∀ w ∈ R1.matches', H ∉ w ∧ D ∉ w ∧ C ∉ w) (hR2 : ∀ w ∈ R2.matches', H ∉ w ∧ D ∉ w) :
    IsYes q ⟨A, [gadgetQuery H D C R1 R2], 1⟩ ↔ R1.matches' ≤ R2.matches' := by
  cases q with
  | crpq =>
    constructor
    · rintro ⟨γ, hq, -, -, δ, -, hδk, hδout, heq⟩
      simp only [List.cons.injEq, and_true] at hq
      subst hq
      refine gadget_sub hHD hH hD hC hA1 hR1 hR2 hCH hCD (Δ := [δ]) ?_ heq
      intro δ' hδ'
      rw [List.mem_singleton] at hδ'
      subst hδ'
      exact ⟨hδk, List.eq_nil_of_length_eq_zero (by simpa [gadgetQuery] using hδout)⟩
    · intro hsub
      exact ⟨_, rfl, overAlphabet_gadgetQuery hH hD hC hA1 hA2, gadgetQuery_forest _ _ _ _ _,
        gadgetSmall H D R1, overAlphabet_gadgetSmall hH hD hA1, by simp [gadgetSmall, CRPQ.numAtoms],
        rfl, gadget_equiv hsub⟩
  | ucrpq =>
    constructor
    · rintro ⟨-, -, Δ, hΔ, -, hAM, heq⟩
      refine gadget_sub hHD hH hD hC hA1 hR1 hR2 hCH hCD ?_ heq
      intro δ hδ
      refine ⟨(hΔ δ hδ).2, List.eq_nil_of_length_eq_zero ?_⟩
      have := hAM _ (List.mem_singleton_self _) δ hδ
      simpa [gadgetQuery] using this.symm
    · intro hsub
      refine ⟨?_, ?_, [gadgetSmall H D R1], ?_, ?_, ?_, gadget_equiv hsub⟩
      · intro γ hγ
        rw [List.mem_singleton] at hγ; subst hγ
        exact ⟨overAlphabet_gadgetQuery hH hD hC hA1 hA2, gadgetQuery_forest _ _ _ _ _⟩
      · intro γ hγ γ' hγ'
        rw [List.mem_singleton] at hγ hγ'; subst hγ hγ'; rfl
      · intro δ hδ
        rw [List.mem_singleton] at hδ; subst hδ
        exact ⟨overAlphabet_gadgetSmall hH hD hA1, by simp [gadgetSmall, CRPQ.numAtoms]⟩
      · intro δ hδ δ' hδ'
        rw [List.mem_singleton] at hδ hδ'; subst hδ hδ'; rfl
      · intro γ hγ δ hδ
        rw [List.mem_singleton] at hγ hδ; subst hγ hδ; rfl

/-! ### Letters of the languages -/

theorem letters_anySp {n m p : ℕ} : ∀ a ∈ anySp n m p, a < m + 2 := by
  intro a ha
  unfold anySp bitsL marksL at ha
  split_ifs at ha
  · simp at ha; omega
  · simp only [List.mem_map, List.mem_range] at ha; omega

theorem letters_single {m a b : ℕ} (hb : b < m + 2) (h : a ∈ [b]) : a < m + 2 := by
  simp at h; omega

theorem letters_L1RE (n m : ℕ) : ∀ a ∈ regLetters (L1RE n m), a < m + 2 := by
  intro a ha
  simp only [L1RE, regLetters, List.mem_append] at ha
  rcases ha with ha | ha
  · exact regLetters_patRE (fun p _ => letters_anySp) a ha
  · refine regLetters_patRE (fun p _ a ha => ?_) a ha
    unfold lastSp at ha
    split_ifs at ha
    · exact letters_single (by omega) ha
    · exact letters_anySp a ha

theorem letters_sigmaStar (m : ℕ) : ∀ a ∈ regLetters (sigmaStar m), a < m + 2 := by
  intro a ha
  simp only [sigmaStar, regLetters] at ha
  refine regLetters_charsRE (fun a ha => ?_) a ha
  simp only [alphaL, bitsL, marksL, List.mem_append, List.mem_cons, List.mem_map,
    List.mem_range, List.not_mem_nil, or_false] at ha
  omega

theorem letters_ite {m : ℕ} {c : Prop} [Decidable c] {S T : List ℕ} (hS : ∀ a ∈ S, a < m + 2)
    (hT : ∀ a ∈ T, a < m + 2) : ∀ a ∈ (if c then S else T), a < m + 2 := by
  split_ifs
  · exact hS
  · exact hT

theorem letters_twoSp {n m : ℕ} {sp1 sp2 : ℕ → List ℕ} (h1 : ∀ p, ∀ a ∈ sp1 p, a < m + 2)
    (h2 : ∀ p, ∀ a ∈ sp2 p, a < m + 2) (p : ℕ) : ∀ a ∈ twoSp n sp1 sp2 p, a < m + 2 := by
  unfold twoSp
  exact letters_ite (h1 p) (h2 _)

theorem letters_sgl {m b : ℕ} (hb : b < m + 2) : ∀ a ∈ [b], a < m + 2 :=
  fun a ha => letters_single hb ha

theorem letters_ErrRE (n m : ℕ) (xs : List ℕ) (ψ : CNF ℕ) :
    ∀ a ∈ regLetters (ErrRE n m xs ψ), a < m + 2 := by
  apply regLetters_sumRE
  intro r hr
  simp only [List.mem_append, List.mem_map] at hr
  rcases hr with ⟨r', hr', rfl⟩ | ⟨r', hr', rfl⟩
  · intro a ha
    simp only [regLetters, List.mem_append] at ha
    rcases ha with ha | ha
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr'
      refine regLetters_patRE (fun p _ => ?_) a ha
      exact letters_ite (letters_sgl (by omega)) letters_anySp
    · exact letters_sigmaStar m a ha
  · intro a ha
    simp only [regLetters, List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · exact regLetters_patRE (fun p _ => letters_anySp) a ha
    · rcases mem_midErrs.1 hr' with ⟨i, j, b, -, -, hb, rfl | rfl⟩ | ⟨i, b, -, hb, rfl⟩ |
          ⟨j, hj, l, -, rfl⟩
      all_goals
        try simp only [bitsL, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hb
      · refine regLetters_patRE (fun p _ => letters_twoSp (fun p => ?_) (fun p => ?_) p) a ha
        · exact letters_ite (letters_sgl (by omega))
            (letters_ite (letters_sgl (by omega)) letters_anySp)
        · exact letters_ite (letters_sgl (by omega)) letters_anySp
      · refine regLetters_patRE (fun p _ => letters_twoSp (fun p => ?_) (fun p => ?_) p) a ha
        · exact letters_ite (letters_sgl (by omega))
            (letters_ite (letters_sgl (by omega)) letters_anySp)
        · exact letters_ite (letters_sgl (by omega)) letters_anySp
      · refine regLetters_patRE (fun p _ => letters_twoSp (fun p => ?_) (fun p => ?_) p) a ha
        · exact letters_ite (letters_sgl (by omega))
            (letters_ite (letters_sgl (by omega)) letters_anySp)
        · exact letters_ite (letters_sgl (by omega)) letters_anySp
      · refine regLetters_patRE (fun p _ => ?_) a ha
        exact letters_ite (letters_sgl (by omega))
          (letters_ite (letters_sgl (by cases l.2 <;> simp)) letters_anySp)
    · exact letters_sigmaStar m a ha

/-! ### The reduction -/

/-- The instance built from `∃ x₀ ∀ y₀ ⋯, ψ`. -/
def reduceInst (x : List (ℕ × ℕ) × CNF ℕ) : Instance :=
  ⟨Finset.range (x.2.length + 5),
    [gadgetQuery (x.2.length + 2) (x.2.length + 3) (x.2.length + 4)
      (L1RE x.1.length x.2.length) (ErrRE x.1.length x.2.length (QBF.roundVars x.1) x.2)], 1⟩

/-- The closedness test. -/
def closedTest (x : List (ℕ × ℕ) × CNF ℕ) : Bool :=
  x.2.all (fun c => c.all fun l => decide (l.1 ∈ QBF.roundVars x.1))

/-- A fixed no-instance: a query with a letter outside the alphabet. -/
def noInst : Instance := ⟨∅, [⟨[], [⟨0, .char 0, 1⟩]⟩], 0⟩

theorem noInst_not_yes (q : Param) : ¬ IsYes q noInst := by
  have hbad : ¬ CRPQ.OverAlphabet ∅ ⟨[], [⟨0, .char 0, 1⟩]⟩ := fun h => by
    have := h ⟨0, .char 0, 1⟩ (by simp) 0 (by simp [regLetters])
    simp at this
  cases q with
  | crpq =>
    rintro ⟨γ, hq, hA, -⟩
    simp only [noInst, List.cons.injEq, and_true] at hq
    subst hq
    exact hbad hA
  | ucrpq =>
    rintro ⟨h, -⟩
    exact hbad (h _ (by simp [noInst])).1

theorem mem_TQBFCNF_iff_alternation {ps : List (ℕ × ℕ)} {ψ : CNF ℕ}
    (hvars : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ QBF.roundVars ps) :
    (ps, ψ) ∈ TQBFCNF ↔
      Alternation true (List.replicate (2 * ps.length) 1) (Pψ (QBF.roundVars ps) ψ) := by
  have hclosed := (QBF.closed_rounds_ofCNF_iff ps ψ).2 hvars
  rw [TQBFCNF, Set.mem_setOf_eq, mem_TQBF_iff_of_closed hclosed (fun _ => false),
    QBF.eval_rounds_eq_true_iff]
  refine alternation_congr_of_length fun z hz => ?_
  rw [sum_replicate_one, ← QBF.length_roundVars] at hz
  rw [QBF.eval_ofCNF, Pψ]
  refine Eq.congr_left (CNF.eval_congr fun v hv => ?_)
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hv
  obtain ⟨c, hc, hlc⟩ := List.mem_flatten.1 hl
  exact updates_eq_getD_lastIdx _ _ z hz l.1 (hvars c hc l hlc)

/-- **Correctness of the reduction.** -/
theorem reduce_correct (q : Param) (x : List (ℕ × ℕ) × CNF ℕ) :
    x ∈ TQBFCNF ↔ closedTest x = true ∧ IsYes q (reduceInst x) := by
  obtain ⟨ps, ψ⟩ := x
  by_cases hg : closedTest (ps, ψ) = true
  · have hvars : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ QBF.roundVars ps := by
      simpa [closedTest] using hg
    rw [and_iff_right hg, mem_TQBFCNF_iff_alternation hvars,
      ← not_not (a := Alternation true _ _), ← exists_goodZ_iff,
      ← exists_word_iff (QBF.length_roundVars ps) hvars, reduceInst]
    set m := ψ.length
    rw [isYes_gadget q (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
      (fun a ha => by have := letters_L1RE _ _ a ha; simp; omega)
      (fun a ha => by have := letters_ErrRE _ _ _ _ a ha; simp; omega)
      (fun w hw => ?_) (fun w hw => ?_)]
    · constructor
      · intro h w hw1; by_contra hw2; exact h ⟨w, hw1, hw2⟩
      · intro h ⟨w, hw1, hw2⟩; exact hw2 (h hw1)
    · have := fun a ha => letters_L1RE _ _ a (mem_regLetters_of_mem _ w hw a ha)
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> have := this _ h <;> omega
    · have := fun a ha => letters_ErrRE _ _ _ _ a (mem_regLetters_of_mem _ w hw a ha)
      refine ⟨fun h => ?_, fun h => ?_⟩ <;> have := this _ h <;> omega
  · rw [Bool.not_eq_true] at hg
    simp only [hg, Bool.false_eq_true, false_and, iff_false]
    intro h
    have h2 := (QBF.closed_rounds_ofCNF_iff ps ψ).1 h.1
    rw [← Bool.not_eq_true] at hg
    exact hg (by simpa [closedTest] using h2)

end CRPQMin
