import Spec
import Proof.PolyTime

/-!
# Proof of Proposition 5.7 (hardness part)

For a language `L` with a neutral letter such that `reduce(L)` is not local:

* `Proof.gadgetData_nonempty` (Lemma 5.9, Claim 5.10, Lemma 5.5 and one direction of
  Proposition 3.7) extracts either a word `xx ∈ reduce(L)` or stable four legs with body the
  neutral letter, packaged as the words of a hardness gadget;
* `Proof.redInst` reduces `VertexCover` to `RES_set(L)` (`Proof.redInst_correct`);
* `Proof.sortedNat_pt` and the lemmas of `Proof.PolyTime` show that it is computable in
  polynomial time with respect to `Spec.enc`.
-/

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

namespace Proof

theorem computable_of_enc_eq {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {f : α → β} {g : α → γ} (hg : ComputableInPolyTime g encA encC)
    (h : ∀ a, encB (f a) = encC (g a)) : ComputableInPolyTime f encA encB := by
  obtain ⟨t, s, ht, hs, k, St, hfin, tm, htm⟩ := hg
  exact ⟨t, s, ht, hs, k, St, hfin, tm, fun a => by rw [h a]; exact htm a⟩

/-- The encoded output of the reduction. -/
def gNat (P : Problem.Param) (D : GadgetData P.L) (x : VertexCoverInstance) :
    List (ℕ × ℕ × ℕ) × ℕ :=
  if decide (x.k ≤ n0 x) then (sortedNat D x, x.k + mE x) else ([(0, P.n, 0)], 0)

theorem gNat_pt (P : Problem.Param) (D : GadgetData P.L) :
    ComputableInPolyTime (gNat P D) encV (encPair (encList encNat3) encNat) := by
  unfold gNat
  have hk : ComputableInPolyTime (fun x : VertexCoverInstance => x.k) encV encNat := by
    fun_prop
  exact ite' (binary_le' hk (unary_to_binary.comp n0_pt))
    ((sortedNat_pt D).prod (binary_add' hk (unary_to_binary.comp mE_pt))) (const _)

theorem enc_redInst (P : Problem.Param) (D : GadgetData P.L) (x : VertexCoverInstance) :
    Spec.enc (redInst D x) = encPair (encList encNat3) encNat (gNat P D x) := by
  change encPair (encList encNat3) encNat (Spec.factList (redInst D x).db, (redInst D x).k) = _
  unfold redInst gNat
  split_ifs with h h' h'
  · rw [factList_dbOf]; rfl
  · exact absurd (decide_eq_true h) h'
  · exact absurd (of_decide_eq_true h') h
  · have : Spec.factList ({(0, P.n, 0)} : Problem.Database) = [(0, P.n, 0)] := by
      have := factList_of_sorted [(0, P.n, 0)] (by simp)
      simpa using this
    simp only [this]

theorem redInst_pt (P : Problem.Param) (D : GadgetData P.L) :
    ComputableInPolyTime (redInst D) encVertexCoverInstance Spec.enc :=
  computable_of_enc_eq (gNat_pt P D) (enc_redInst P D)

end Proof

open Proof in
theorem main : MainStatement := by
  intro P
  obtain ⟨D⟩ := gadgetData_nonempty P
  exact VertexCover_npHard.trans ⟨redInst D, redInst_pt P D, fun x => redInst_correct x⟩
