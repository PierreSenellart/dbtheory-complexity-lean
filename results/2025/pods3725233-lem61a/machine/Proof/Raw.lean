import Spec
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Problems.VertexCover
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime

/-!
# A list-based view of instances

The encoding `Spec.enc` writes every finite set as its sorted list of elements. We introduce
the type `Raw` of "raw" instances, in which these sets are plain lists, with the evident
encoding `encRaw`, and show `Spec.enc I = encRaw (toRaw I)`. Polynomial-time certificates are
then transferred along this identity (`transfer`).
-/

namespace Proof

open Turing.MultiTapeTM Cslib.Complexity

/-- A raw degree constraint: the lists of elements of `X` and of `Y`. -/
abbrev RawDC := List ℕ × List ℕ

abbrev encRawDC : RawDC ↪ List Bool := encPair (encList encNat) (encList encNat)

/-- A raw instance `(n, dc, delta)`. -/
abbrev Raw := ℕ × List RawDC × List (ℕ × ℕ)

abbrev encRaw : Raw ↪ List Bool :=
  encPair encNat (encPair (encList encRawDC) (encList (encPair encNat encNat)))

def toRawDC (c : Problem.DegreeConstraint) : RawDC :=
  (Spec.finsetToList c.X, Spec.finsetToList c.Y)

def toRaw (I : Problem.Instance) : Raw := (I.n, I.dc.map toRawDC, I.delta)

theorem encList_eq_map {α β : Type} (e : α ↪ List Bool) (e' : β ↪ List Bool) (g : α → β)
    (h : ∀ a, e a = e' (g a)) (l : List α) : encList e l = encList e' (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [encList_cons, h a, ih]

theorem encDC_eq (c : Problem.DegreeConstraint) : Spec.encDC c = encRawDC (toRawDC c) := rfl

theorem enc_eq (I : Problem.Instance) : Spec.enc I = encRaw (toRaw I) := by
  change encPair encNat (encPair (encList Spec.encDC) (encList Spec.encEntry))
    (I.n, I.dc, I.delta) = _
  simp only [encPair_apply, toRaw]
  rw [encList_eq_map Spec.encDC encRawDC toRawDC encDC_eq]
  rfl

/-- Transfer of a polynomial-time certificate along identities of encoded words. -/
theorem transfer {α β α' β' : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {encIn' : α' ↪ List Bool} {encOut' : β' ↪ List Bool} {f : α → β} {g : α' → β'}
    (h : α → α') (hin : ∀ a, encIn' (h a) = encIn a)
    (hout : ∀ a, encOut' (g (h a)) = encOut (f a))
    (hg : ComputableInPolyTime g encIn' encOut') : ComputableInPolyTime f encIn encOut := by
  obtain ⟨t, s, ht, hs, k, St, hfin, tm, htm⟩ := hg
  refine ⟨t, s, ht, hs, k, St, hfin, tm, fun a => ?_⟩
  have := htm (h a)
  dsimp only at this ⊢
  rw [hin, hout] at this
  exact this

end Proof
