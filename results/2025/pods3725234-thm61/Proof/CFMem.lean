import Proof.CFComp3
import Proof.IPGenMain

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# Membership in NP

The ordered first-order reduction to 0-1 INTEGER PROGRAMMING given by the interpretation of
the linear system `sys` (`CF.Mem.red`): a solution of the program is a solution of the system
(`IPGen.hasSol_iff`), which certifies a well-formed yes-instance (`Snd.Sol.sound`), and every
well-formed yes-instance has a certificate (`Cmp.exists_cert`), hence a solution (`Cmp.Cert.sol`).
-/

namespace CF.Mem

open FirstOrder Language Structure DescriptiveComplexity Spec Sys IPGen Snd Cmp
open Classical

/-- A positive bound has a nonnegative sign and a nonzero numerator. -/
theorem ell_facts {A : Type} [Spec.cfLang.Structure A] (h : 0 < ellVal A) :
    ¬ CFEllSgn A ∧ ∃ b : A, CFEllNum b := by
  constructor
  · intro hs
    rw [ellVal, ratVal, if_pos hs] at h
    have : (0 : ℚ) ≤ (natVal (CFEllNum (A := A)) : ℚ) / natVal (CFEllDen (A := A)) := by
      positivity
    rw [neg_one_mul, neg_div] at h
    linarith
  · by_contra hno
    simp only [not_exists] at hno
    have h0 : natVal (CFEllNum (A := A)) = 0 := by
      rw [natVal, binNum_congr_on (b' := fun _ => False) (fun p _ => iff_false_intro (hno p)),
        binNum_bot]
    rw [ellVal, ratVal, h0] at h
    simp at h

theorem hk (q : Problem.Param) : q.val + 1 = 2 * ((q.val + 1) / 2) := by
  obtain ⟨m, hm⟩ := q.2
  omega

theorem hr (q : Problem.Param) : 1 ≤ (q.val + 1) / 2 := by
  obtain ⟨m, hm⟩ := q.2
  omega

/-- The system of the parameter. -/
noncomputable abbrev Sq (q : Problem.Param) : Sys Spec.cfLang :=
  sys (wfcF q.val) (mNk q.val) (two_le_mNk q.val)

instance {NF BF RF : Type} [Nonempty BF] {m : ℕ} : Nonempty (Tg NF BF RF m) :=
  ⟨Tg.bit (Classical.arbitrary BF)⟩

instance : Nonempty BF := ⟨BF.s⟩

/-- **Correctness of the reduction.** -/
theorem correct (q : Problem.Param) (A : Type) [Spec.cfLang.Structure A] [LinearOrder A]
    [Finite A] [Nonempty A] :
    (Spec.wellFormed q ⊓ Spec.problem q) A ↔ HasZeroOneSolution (Out (Sq q) A) := by
  rw [DecisionProblem.min_holds, Spec.wellFormed_iff, hasSol_iff]
  constructor
  · rintro ⟨⟨hc, hs⟩, h⟩
    have h' : CFHolds q.val A := h
    obtain ⟨hp, hn, -, -, -, hell, -⟩ := id h'
    obtain ⟨hsg, hnum⟩ := ell_facts hell
    obtain ⟨C⟩ := exists_cert (hk q) (hr q) hc hs hp hn hsg hnum h'
    let X := C.sol (two_le_mNk q.val)
    exact ⟨X.val, X.bt, X.hval, X.hrows⟩
  · rintro ⟨val, bt, hval, hrows⟩
    let X : Snd.Sol q.val (mNk q.val) (two_le_mNk q.val) A := ⟨val, bt, hval, hrows⟩
    exact X.sound (hk q)

/-- **The reduction to 0-1 INTEGER PROGRAMMING.** -/
noncomputable def red (q : Problem.Param) :
    (Spec.wellFormed q ⊓ Spec.problem q) ≤ᶠᵒ[≤] ZeroOneIP where
  Tag := Tg (Sq q).NF (Sq q).BF (Sq q).RF (Sq q).mN
  dim := 5
  toInterpretation := ipI (Sq q)
  correct A _ _ _ _ := correct q A

/-- **Membership in NP.** -/
theorem mem (q : Problem.Param) : (Spec.wellFormed q ⊓ Spec.problem q) ∈ NP :=
  NP.mem_of_orderedReduction (red q) zeroOneIP_mem_NP

end CF.Mem
