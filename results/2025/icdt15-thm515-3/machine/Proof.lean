import Spec
import Proof.Up
import Proof.Hard

/-!
# Theorem 5.15(3) of ten Cate, Kolaitis, Lutz, *Query Repairs* (ICDT 2025)

`⪯^edit-dist`-repair verification is in `Σ^p_3` (`Problem.Up.mem_SigmaP_three`, proved by
showing that the complement is in `Σ^p_2`, as in Theorem 5.17(4) of the full version) and is
`Π^p_2`-hard (`Problem.Hard.piPHard`, by a direct reduction from `Π₂SAT`).
-/

theorem main : MainStatement := ⟨Problem.Up.mem_SigmaP_three, Problem.Hard.piPHard⟩
