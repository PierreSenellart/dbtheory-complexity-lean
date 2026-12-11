import Spec
import Proof.Library

/-!
# Lemma 17: deciding boundedness of connected linear monadic plain datalog queries is
`PSPACE`-hard

Every problem `A` in `PSPACE` reduces in polynomial time to boundedness. Its complement is in
`PSPACE` (`Cslib.Complexity.compl_mem_PSPACE`), so it is decided by a machine within polynomial
space. As in the paper, the query of an instance `a` has a goal `G` and a finger that slides along
an encoding of a computation until it finds an error; the query is bounded exactly when that
machine does not accept `a`, that is, when `a ∈ A`.

The files of the proof:

* `Proof.Datalog`: generic facts on stages and certain answers;
* `Proof.Program`, `Proof.WellFormed`: the program and its syntactic well-formedness;
* `Proof.Semantics`: how its atoms are derived;
* `Proof.Counter`: the binary counter of the blocks;
* `Proof.Bounded`, `Proof.Unbounded`: the two directions of the correctness of the reduction;
* `Proof.PolyTime`: the construction is polynomial-time;
* `Proof.Library`: the link with the library's Savitch characterization of acceptance and the
  Cook–Levin tableau.
-/

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity

theorem main : MainStatement := by
  intro α enc A hA
  obtain ⟨k, State, hfinite, ntm, s, hs, hAc⟩ := PSPACE_subset_NPSPACE (compl_mem_PSPACE hA)
  obtain ⟨c, d, hcd⟩ := hs.exists_le
  obtain ⟨cV, dV, kV, StateV, hfiniteV, tmV, htmV⟩ :=
    Turing.MultiTapeTM.Internal.NormalForm.polyTime
      (TQBF.computableInPolyTime_edgeTest (enc := enc) (ntm := ntm) (c := c) (d := d))
  have := Fintype.ofFinite StateV
  classical
  refine ⟨Proof.reduce enc ntm c d tmV cV dV, Proof.computableInPolyTime_reduce enc ntm c d tmV cV dV,
    fun a => ?_⟩
  rw [Proof.reduce_mem_iff htmV (hAc.recognizesInSpace a).1 (hcd a),
    ← (hAc.recognizesInSpace a).2]
  simp
