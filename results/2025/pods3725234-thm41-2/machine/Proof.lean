import Spec
import Proof.Construction
import Proof.Core
import Proof.Lists
import Proof.Bridge
import Proof.Correct

/-!
# Theorem 4.1 (2): `k`-Minimum Sufficient Reason({0,1}, D_H) is NP-hard for every odd `k`

We reduce from Vertex Cover, following the reduction of the paper for `k = 1` (Section 9.1):
`x = 0`, one negative example per edge (the indicator of the edge) and one positive example per
endpoint of an edge (the edge with the other endpoint removed). To make the same argument work
for every odd `k = 2r + 1` (and with a positive threshold `ℓ`), every edge is given `r + 1` fresh
"slot" coordinates; the examples of an edge are tagged with one of its slots, so that each edge
yields `r + 1` negative examples and each negative example has its own strictly closer positive
partner. An extra edge on two fresh vertices makes the threshold `ℓ = K + 1` positive and the
instance nonempty. See `Proof.Slots.isSufficientReason_iff` for the core statement: a set of
coordinates is a sufficient reason for `0` exactly when it meets every edge.
-/

open Cslib.Complexity Turing.MultiTapeTM

/-- Polynomial-time computability only depends on the encoded outputs. -/
theorem computableInPolyTime_of_enc_eq {α β γ : Type} {f : α → β} {g : α → γ}
    {encIn : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    (h : ComputableInPolyTime g encIn encC) (heq : ∀ a, encB (f a) = encC (g a)) :
    ComputableInPolyTime f encIn encB := by
  obtain ⟨t, s, ht, hs, k, S, hS, tm, htm⟩ := h
  exact ⟨t, s, ht, hs, k, S, hS, tm, fun a => by rw [heq]; exact htm a⟩

theorem main : MainStatement := by
  intro q
  obtain ⟨k, hk⟩ := q
  obtain ⟨r, rfl⟩ := hk
  exact VertexCover_npHard.trans ⟨Proof.inst r,
    computableInPolyTime_of_enc_eq (Proof.poly_rawOf r) (Proof.enc_inst r),
    fun x => (Proof.isYes_iff r x _).symm⟩
