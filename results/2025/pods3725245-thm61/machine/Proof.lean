import Spec
import Proof.Words
import Proof.Hard
import Proof.NP

/-!
# Proof of Theorem 6.1

`RES_set(L)` is in NP (`Res.mem_NP`), and NP-hard: by the case analysis of Section 6
(`Res.comb`), the language or its reversal has a hardness gadget, verified symbolically
(`Res.MG.valid`), and a gadget gives a reduction from vertex cover (`Res.npHard_of_gadget`).
-/

theorem main : MainStatement := by
  intro q
  refine ⟨Res.mem_NP q, ?_⟩
  rcases Res.comb q with ⟨G, hG⟩ | ⟨G, hG⟩
  · exact Res.npHard_of_gadget q G false (by simpa using hG)
  · exact Res.npHard_of_gadget q G true (by simpa using hG)
