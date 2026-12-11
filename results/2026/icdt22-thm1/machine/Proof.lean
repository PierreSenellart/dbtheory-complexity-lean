import Spec
import Proof.Poly
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.Prenex
import CslibFrontier.Computability.Complexity.Classes.Alternation.Savitch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm

/-!
# Theorem 1: determinacy is PSpace-hard under walk, trail and shortest-walk semantics

Following the paper, we reduce from the emptiness of an intersection of deterministic automata,
here produced directly from a quantified Boolean formula (`Proof.reduce`): the query is
`start · Σ* · end`, and the views are `start · (Σ* \ L(Bᵢ)) · end` for automata `Bᵢ` whose common
language is nonempty exactly when the formula is true. By the characterization of determinacy
(`Proof.determines_iff`, which follows Proposition 20 of the paper), the views determine the query
exactly when `⋃ (Σ* \ L(Bᵢ)) = Σ*`, that is, when the formula is false. Since `PSPACE` is closed
under complement, every problem of `PSPACE` reduces to determinacy.
-/

open Cslib.Complexity Cslib.Logic.PL

theorem main : MainStatement := by
  intro q α enc A hA
  have hAc : Aᶜ ∈ PSPACE enc := compl_mem_PSPACE hA
  obtain ⟨p, V, hV, h⟩ := exists_isGameVerifier_of_mem_PSPACE hAc
  obtain ⟨cV, dV, kV, StateV, hfiniteV, tmV, htmV⟩ :=
    Turing.MultiTapeTM.Internal.NormalForm.polyTime hV
  have := Fintype.ofFinite StateV
  classical
  refine ⟨fun a => Proof.reduce (TQBF.prenexReduce enc p tmV cV dV a),
    Proof.reduce_polyTime.comp (TQBF.computableInPolyTime_prenexReduce tmV cV dV), fun a => ?_⟩
  have h1 : a ∈ Aᶜ ↔ TQBF.prenexReduce enc p tmV cV dV a ∈ TQBFCNF :=
    (h a).trans ((TQBF.gameReduce_mem_TQBF_iff htmV a).symm.trans
      (TQBF.prenexReduce_mem_TQBFCNF_iff tmV cV dV a).symm)
  have h2 : TQBF.prenexReduce enc p tmV cV dV a ∈ TQBFCNF ↔
      (QBF.rounds (TQBF.prenexReduce enc p tmV cV dV a).1
        (QBF.ofCNF (TQBF.prenexReduce enc p tmV cV dV a).2)).eval (fun _ => false) = true := by
    simp only [TQBFCNF, TQBF, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h' => ⟨TQBF.closed_prenex _ _, h'⟩⟩
  change a ∈ A ↔ Problem.IsYes q (Proof.reduce (TQBF.prenexReduce enc p tmV cV dV a))
  have h3 := Proof.reduce_isYes_iff q (TQBF.prenexReduce enc p tmV cV dV a)
  rw [h3, ← h2, ← h1]
  simp
