import Proof.Hard.Complete
import Proof.Hard.PolyTime

/-!
# `WhyMultiplicity_NR[Hard.query]` is PSPACE-hard
-/

namespace Hard

open Problem Cslib.Complexity

theorem red_iff (x : List (ℕ × ℕ) × Cslib.Logic.PL.CNF ℕ) : x ∈ TQBFCNF ↔ red x ∈ {i | IsYes query i} :=
  ⟨complete x, sound x⟩

theorem pspaceHard : PSPACEHard Spec.enc {i | IsYes query i} :=
  TQBFCNF_pspaceHard.trans ⟨red, red_polytime, red_iff⟩

end Hard
