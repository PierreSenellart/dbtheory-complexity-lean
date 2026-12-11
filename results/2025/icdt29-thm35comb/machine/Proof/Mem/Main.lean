import Proof.Mem.Check
import Proof.Mem.Complete
import Proof.Mem.Replay

/-!
# Combined complexity of linear FC-Datalog is in `PSPACE`
-/

open Turing.MultiTapeTM Problem ProofBasic Cslib.Complexity

namespace Mem

/-! ### Sizes of the instance -/

theorem patternVars_length_le (α : Pattern) : (patternVars α).length ≤ α.length := by
  induction α with
  | nil => simp [patternVars]
  | cons s α ih =>
    cases s with
    | term a =>
      have h : patternVars (.term a :: α) = patternVars α := rfl
      rw [h, List.length_cons]; omega
    | var x =>
      have h : patternVars (.var x :: α) = x :: patternVars α := rfl
      rw [h, List.length_cons, List.length_cons]; omega

theorem atomVars_le (a : Atom) : a.vars.length ≤ (Spec.encAtom a).length := by
  cases a with
  | eq x α =>
    have h1 := patternVars_length_le α
    have h2 := length_le_encList Spec.encSym α
    simp only [Atom.vars, List.length_cons, Spec.encAtom_apply, Spec.atomBits, length_encPair]
    omega
  | rel R ys =>
    have h2 := length_le_encList encNat ys
    simp only [Atom.vars, Spec.encAtom_apply, Spec.atomBits, List.length_cons, length_encPair]
    omega

theorem bodyVars_le (r : Rule) : r.bodyVars.length ≤ (Spec.encRule r).length := by
  have h1 : r.bodyVars.length ≤ (r.body.map fun a => (Spec.encAtom a).length).sum := by
    unfold Rule.bodyVars
    rw [List.length_flatMap]
    exact List.sum_le_sum fun a _ => atomVars_le a
  have h2 := sum_length_le_length_encList Spec.encAtom r.body
  rw [Spec.encRule_apply]; simp only [length_encPair]; omega

theorem fits (I : Instance) : Fits (encLen I) I := by
  rw [encLen_eq]
  refine ⟨(length_le_encList encNat I.word).trans (word_le I),
    (length_le_encList Spec.encRule _).trans (rules_le I), fun r hr => ?_, fun r hr => ?_,
    fun r hr => ?_⟩
  · have := rule_size_le r; have := rule_le I hr; omega
  · exact (bodyVars_le r).trans (rule_le I hr)
  · have h := rule_le I hr
    have h2 := length_le_encList encNat r.headArgs
    rw [Spec.encRule_apply] at h; simp only [length_encPair] at h; omega

theorem syms_le (I : Instance) : (syms I.program).length ≤ encLen I := by
  rw [encLen_eq]; exact syms_length_le.trans (program_le I)

theorem sideFacts_length_le (w : Word) (u : ℕ) (bv ns : List ℕ) (body : List Atom) (d : ℕ) :
    (sideFacts w u bv ns body d).length ≤ body.length := by
  unfold sideFacts
  rw [List.length_flatMap]
  refine (List.sum_le_card_nsmul _ 1 fun m hm => ?_).trans (by simp)
  obtain ⟨⟨a, k⟩, -, rfl⟩ := List.mem_map.1 hm
  dsimp only
  split_ifs
  · simp
  · cases a <;> simp [relFact, atomView]

theorem stepSide_length_le (I : Instance) (x : List Bool) :
    (stepSide (encLen I) I x).length ≤ encLen I := by
  refine (sideFacts_length_le _ _ _ _ _ _).trans ?_
  rcases moveRule_mem I (encLen I) x with h | h
  · exact (fits I).body _ h
  · rw [h]; simp [dfltRule]

/-! ### The game decides model checking -/

theorem winB_iff (I : Instance) (hWF : I.program.WellFormedBoolean) (hLin : I.program.Linear) :
    WinB (encLen I) I (fuel (encLen I)) (initGoal (encLen I) I) ↔ Accepts I.program I.word := by
  constructor
  · intro h
    exact winB_sound (encLen I) I (fun s hs => by unfold width; omega) _ _ h
      ((fits I).rules) (stepSide_length_le I) trivial
  · intro h
    have hr := (rank_le (P := I.program) I.program.ans).trans (syms_le I)
    have := winB_of_derives hWF hLin (fits I) (encLen I) h hr
    exact winB_mono this (by unfold fuel; exact Nat.mul_le_mul_right _ (by omega))

/-- **The verifier**: well-formedness, linearity and the game. -/
def verifier (p : Instance × List Bool) : Bool :=
  wfCheck p.1.program && linCheck p.1.program && gameValue p

open Polynomial in
/-- The number of single-bit moves is `2 * p`. -/
noncomputable def pPoly : Polynomial ℕ :=
  2 * ((X + 1) * (2 * X + 4)) * ((X + 2) * ((X + 1) * (2 * X + 4) + 2))

theorem two_mul_pPoly (N : ℕ) : 2 * pPoly.eval N = 4 * blockLen N * fuel N := by
  simp only [pPoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat, blockLen, fuel, levels, width, slots]
  ring

theorem isGameVerifier : IsGameVerifier Spec.enc pPoly verifier {i | IsYes i} := by
  intro I
  rw [two_mul_pPoly, ← encLen_eq]
  simp only [Set.mem_ofPred_eq, IsYes, verifier]
  by_cases hc : (wfCheck I.program && linCheck I.program) = true
  · simp only [hc, Bool.true_and]
    rw [Bool.and_eq_true, wfCheck_iff, linCheck_iff] at hc
    rw [and_iff_right hc.1, and_iff_right hc.2, ← winB_iff I hc.1 hc.2,
      ← alternation_rounds]
    rfl
  · simp only [Bool.not_eq_true] at hc
    simp only [hc, Bool.false_and, Bool.false_eq_true, alternation_const, iff_false]
    rw [Bool.and_eq_false_iff, ← Bool.not_eq_true, ← Bool.not_eq_true, wfCheck_iff,
      linCheck_iff] at hc
    rintro ⟨h1, h2, -⟩
    rcases hc with h | h
    · exact h h1
    · exact h h2

theorem polyTime_verifier : ComputableInPolyTime verifier encInput encBool := by
  have hP : ComputableInPolyTime (fun p : Instance × List Bool => p.1.program) encInput
      Spec.encProgram := polyTime_program (ComputableInPolyTime.fst _ _)
  unfold verifier
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' (polyTime_wfCheck hP)
    (polyTime_linCheck hP)) polyTime_gameValue

/-- **Combined complexity of linear FC-Datalog is in `PSPACE`.** -/
theorem mem_PSPACE : {i | IsYes i} ∈ PSPACE Spec.enc :=
  isGameVerifier.mem_PSPACE polyTime_verifier

end Mem
