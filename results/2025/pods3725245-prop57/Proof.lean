import Spec
import Proof.FL

/-!
# Proof of Proposition 5.7 (hardness part)

Let `L` be a language with a neutral letter `e` such that `reduce(L)` is not local. By
Claim 3.9 (`Proof.isLocal_of_letterCartesian`), `reduce(L)` is not letter-Cartesian. By
Lemma 5.9, Lemma 5.5 and Claim 5.10 (`Proof.witness`), either `xx ∈ reduce(L)` for some
letter `x`, or there are stable legs `A = aA₁, B, C, D` with body `e`
(`A eee B, C eee D ∈ reduce(L)`, no infix of `A eee D` in `L`). In the first case the gadget
of Proposition 4.1 (`Proof.xxGadget`), in the second a gadget for four-legged languages
(`Proof.flGadget`) is good (`Proof.Gadget.Good`), and a good gadget gives a first-order
reduction from Vertex Cover (`Proof.vertexCover_reduction`, Proposition 4.11).
-/

open Proof

theorem main : MainStatement := by
  intro q
  obtain ⟨e, hn⟩ := q.hasNeutral
  have hlc : ¬ LetterCartesian (Problem.reduce q.L) :=
    fun h => q.notLocal (isLocal_of_letterCartesian h)
  rcases witness hn hlc with ⟨x, hx⟩ | ⟨a, A₁, B, C, D, hB, hC, hD, hAB, hCD, hAD⟩
  · exact @hard_of_good q (xxGadget x).toGadget 2 (xxGadget_good x hx)
  · exact @hard_of_good q (flGadget a e A₁ B C D hC hB hD).toGadget 4
      (flGadget_good a e A₁ B C D hB hC hD hAB hCD hAD)
