import Spec
import Proof.Hard
import Proof.Mem.Main

/-!
# Theorem 3.5 (combined complexity): model checking of linear FC-Datalog is `PSPACE`-complete

* Membership (`Mem.mem_PSPACE`): the nondeterministic polynomial-space algorithm of Lemmas 3.8 and
  3.13 of the paper, which follows a derivation top down, is played as a game of polynomially many
  rounds: chains of facts of one strongly connected component are split at midpoints, as in
  Savitch's theorem, and the universal player chooses which fact of a lower component to verify.
  The library's characterization of `PSPACE` by games with a polynomial-time winning condition
  (`Cslib.Complexity.IsGameVerifier.mem_PSPACE`) concludes.
* Hardness (`Hard.pspaceHard`): true quantified Boolean formulas in alternating prenex conjunctive
  normal form, which the library proves `PSPACE`-hard, reduce to model checking of a
  non-recursive, hence linear, program on the one-letter word.
-/

theorem main : MainStatement := ⟨Mem.mem_PSPACE, Hard.pspaceHard⟩
