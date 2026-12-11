import Proof.GameCert
import CslibFrontier.Computability.Complexity.Classes.Alternation.SpaceGame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Basic

/-!
# Membership: `MA^L_dec ∈ EXP`

The problem is decided by the satisfiability game, which is played in alternating polynomial
space, and `APSPACE ⊆ EXP`.
-/

namespace ProofDL

open Problem Turing.MultiTapeTM Turing.MultiTapeATM Spec

theorem isYes_iff_wins (q : Param) (x : Problem.Instance) :
    IsYes q x ↔ WordGame.Wins (Uw q.schema) (initPos q x) := by
  classical
  have hwf := wfB_iff q x
  unfold initPos
  by_cases hw : wfB q x = true
  · obtain ⟨h1, h2, h3⟩ := hwf.mp hw
    simp only [hw, ↓reduceIte]
    rw [winsE_iff]
    have hI : ∀ f ∈ x.inst.toFinset, FactWellFormed q.schema f := fun f hf =>
      h2 f (List.mem_toFinset.mp hf)
    have e1 := repair_iff q.schema x.query x.inst.toFinset hI x.tuple
    have e2 := exists_iff_absDer (sch := q.schema) (constsIn_cstList x) (cst_sub_dom x)
      (fresh_sub_dom x) (fresh_disjoint x) (rule_vars_card x) x.query.ans x.tuple
      (fun c hc => List.mem_toFinset.mpr (tuple_sub_cstList x c hc))
    have e3 := exists_absDerG_iff q.schema x x.query.ans x.tuple none
    simp only [Option.map_none] at e3
    unfold IsYes
    rw [e1, e2, ← e3]
    constructor
    · rintro ⟨-, -, -, n, hn⟩
      exact (absDerG_collapse q.schema x hn).mono (by omega)
    · intro h
      exact ⟨h1, h2, h3, _, h⟩
  · simp only [hw, Bool.false_eq_true, ↓reduceIte, WordGame.wins_singleton_iff, iff_false]
    intro h
    exact hw (hwf.mpr ⟨h.1, h.2.1, h.2.2.1⟩)

theorem mem_EXP (q : Param) : {i | IsYes q i} ∈ Cslib.Complexity.EXP Spec.enc := by
  apply Cslib.Complexity.APSPACE_subset_EXP
  refine Cslib.Complexity.mem_APSPACE_of_wins_polySpace (π := Pos) (encPos := encPos)
    (I := initPos q) (U := Uw q.schema) (F := Fpos q.schema) (ℓ := ellPos q.schema)
    (ComputableInPolySpace.of_polyTime (cert_initPos q))
    (ComputableInPolySpace.of_polyTime (cert_Fpos q.schema))
    (cert_ellPos q.schema).polyBounded ?_ (fun a w h => reach_len q a h) (fun a => ends q a)
    (fun a => isYes_iff_wins q a)
  intro a u x rr b hreach
  rcases reach_inv q a hreach with h | h | ⟨r, h, -⟩
  · simp at h
  · simp at h
  · simp only [posWord, List.cons.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨(b, r), rfl, (Uw_posWord q.schema b r).symm⟩

end ProofDL
