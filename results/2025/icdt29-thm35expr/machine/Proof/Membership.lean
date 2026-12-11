import Proof.Complete
import Proof.SearchPT

/-!
# Expression complexity of linear FC-Datalog is in `PSPACE`

For a fixed word `w`, a program `P` is a yes-instance exactly when it passes the polynomial-time
tests of well-formedness and linearity (`Proof.wfC`, `Proof.linC`) and the final state of the
search is reachable from the initial one through states of polynomial width, which Savitch's
algorithm decides in polynomial space (`Proof.reach_wrapper`). This follows Lemma 3.13 of the
paper (the nondeterministic algorithm of Lemma 3.8 with polynomially many pointers, made
deterministic by Savitch's theorem).
-/

open Turing.MultiTapeTM Problem Cslib.Complexity

namespace Proof

theorem initSt_pt : ComputableInPolyTime Search.initSt Spec.enc Search.encSt := by
  unfold Search.initSt
  polytime

theorem finalSt_pt : ComputableInPolyTime (fun _ : Program => Search.finalSt) Spec.enc
    Search.encSt := by
  unfold Search.finalSt
  polytime

/-- **Membership in `PSPACE`.** -/
theorem pspace_mem (q : Param) : {i | IsYes q i} ∈ PSPACE Spec.enc := by
  obtain ⟨f, hf, hsound, hcomplete⟩ := reach_wrapper Search.decSt (Search.step_pt q.w)
    (par := id) ComputableInPolyTime.id' (Search.Wb_pt (w := q.w)) initSt_pt finalSt_pt
    (fun P => Search.st_width (Search.goodSt_init P)) (fun P => Search.st_width
      (Search.goodSt_final _))
  have h1 : {P : Program | (wfC q.alphabetSize P && linC P) = true} ∈ PSPACE Spec.enc :=
    P_subset_PSPACE ⟨_, by
      have := wfC_pt q.alphabetSize
      have := linC_pt
      polytime, fun _ => Iff.rfl⟩
  have := inter_mem_PSPACE h1 hf
  convert this using 1
  ext P
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Bool.and_eq_true, wfC_iff, linC_iff, IsYes]
  constructor
  · rintro ⟨hwf, hlin, hacc⟩
    exact ⟨⟨hwf, hlin⟩, hcomplete P (Search.reach_of_accepts hlin hacc)⟩
  · rintro ⟨⟨hwf, hlin⟩, hP⟩
    refine ⟨hwf, hlin, ?_⟩
    have := Search.sound (hsound P hP) (P.ans, []) (by simp [Search.initSt])
    exact this

end Proof
