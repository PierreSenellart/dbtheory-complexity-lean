import Proof.SortDedup

/-!
# The encoding of the reduction instances as raw tuples
-/

namespace Proof

open Turing.MultiTapeTM CDFA

abbrev RawAut : Type := ℕ × List (List Bool) × List (List Bool) × List (List Bool)

/-- The layout of `Spec.encAut`, with finite sets given by their sorted encoded elements. -/
abbrev rawAutEnc : RawAut ↪ List Bool :=
  encPair encUnary (encPair (encList encBits) (encPair (encList encBits) (encList encBits)))

/-- The layout of `Spec.enc`. -/
abbrev rawInstEnc : ℕ × List RawAut × RawAut ↪ List Bool :=
  encPair encUnary (encPair (encList rawAutEnc) rawAutEnc)

/-- The raw tuple of a view automaton. -/
def viewRaw (K : ℕ) (B : CDFA) : RawAut :=
  (B.size + 2, sortDedup ((viewTrans K B).map Spec.encTriple), [encNat 0], [encNat 1])

theorem encPair_apply' {α β : Type} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool) (a : α) (b : β) :
    encPair e₁ e₂ (a, b) = frame (e₁ a) ++ e₂ b := rfl

theorem encFinset_apply {α : Type} (e : α ↪ List Bool) (s : Finset α) :
    Spec.encFinset e s = encList encBits ((s.map e).sort (· ≤ ·)) := rfl

theorem encList_apply' {α : Type} (e : α ↪ List Bool) (l : List α) :
    encList e l = l.flatMap (fun a => frame (e a)) := rfl

theorem encAut_view (K : ℕ) (B : CDFA) : Spec.encAut (view K B) = rawAutEnc (viewRaw K B) := by
  have h1 : ((view K B).trans.map Spec.encTriple).sort (· ≤ ·) =
      sortDedup ((viewTrans K B).map Spec.encTriple) :=
    sort_eq_sortDedup _ _ (fun x => by simp [view])
  have h2 : (({0} : Finset ℕ).map encNat).sort (· ≤ ·) = [encNat 0] := by simp
  have h3 : (({1} : Finset ℕ).map encNat).sort (· ≤ ·) = [encNat 1] := by simp
  change encPair encUnary (encPair (Spec.encFinset Spec.encTriple) (encPair (Spec.encFinset encNat)
    (Spec.encFinset encNat))) ((view K B).numStates, (view K B).trans, (view K B).initial,
      (view K B).final) = encPair encUnary (encPair (encList encBits) (encPair (encList encBits)
        (encList encBits))) (B.size + 2, sortDedup ((viewTrans K B).map Spec.encTriple),
          [encNat 0], [encNat 1])
  simp only [encPair_apply', encFinset_apply, h1]
  have hi : (view K B).initial = {0} := rfl
  have hf : (view K B).final = {1} := rfl
  have hn : (view K B).numStates = B.size + 2 := rfl
  rw [hi, hf, hn, h2, h3]

/-- The raw tuple of the reduction instance. -/
def rawReduce (x : List (ℕ × ℕ) × Cslib.Logic.PL.CNF ℕ) : ℕ × List RawAut × RawAut :=
  (4 * x.1.length + 1 + 2,
    (checks x.1.length (Cslib.Logic.PL.QBF.roundVars x.1) x.2).map (viewRaw (4 * x.1.length + 1)),
    viewRaw (4 * x.1.length + 1) triv)

theorem enc_reduce (x : List (ℕ × ℕ) × Cslib.Logic.PL.CNF ℕ) :
    Spec.enc (reduce x) = rawInstEnc (rawReduce x) := by
  change encPair encUnary (encPair (encList Spec.encAut) Spec.encAut)
    ((reduce x).numSymbols, (reduce x).view, (reduce x).query) =
      encPair encUnary (encPair (encList rawAutEnc) rawAutEnc)
        ((rawReduce x).1, (rawReduce x).2.1, (rawReduce x).2.2)
  simp only [encPair_apply', encList_apply', reduce, rawReduce, List.flatMap_map, encAut_view]

end Proof
