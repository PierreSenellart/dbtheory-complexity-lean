import Spec
import Proof.Reduction
import Proof.Correctness

/-!
Proposition 11 (2-Orientability is NP-hard). Following the paper, it follows from the
Gallai–Roy–Vitaver theorem: a graph is 2-orientable exactly when it is 3-colorable
(`Proof.mem_iff`), so 3-colorability, which is NP-hard, reduces to 2-orientability through a
polynomial-time renaming of the vertices (`Proof.reduce`).
-/

open Cslib.Complexity

theorem main : MainStatement :=
  ThreeColoring_npHard.trans ⟨Proof.reduce, Proof.computableInPolyTime_reduce, Proof.mem_iff⟩
