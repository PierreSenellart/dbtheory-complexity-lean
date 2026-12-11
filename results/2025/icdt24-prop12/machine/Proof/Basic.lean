import Spec
import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT.Signed
import CslibFrontier.Computability.Complexity.Reduction.Guard
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Tactic.PolyTime

/-!
# Token-list view of instances

The encoding `Spec.enc` of an instance is, bit for bit, the library encoding of the four
preorder token lists of its trees, where the labels of the patterns are written as raw bit
strings (`Spec.plabelBits`) and the labels of the trees as natural numbers.
-/

namespace Proof

open Problem Spec Turing.MultiTapeTM

/-- Pattern tokens: label bits and number of children. -/
abbrev PTok := List Bool × ℕ
/-- Tree tokens: label and number of children. -/
abbrev TTok := ℕ × ℕ

/-- The token-list view of an instance. -/
abbrev X := List PTok × List PTok × List TTok × List TTok

/-- Encoding of pattern tokens. -/
abbrev encPTok : PTok ↪ List Bool := encPair encBits encNat
/-- Encoding of tree tokens. -/
abbrev encTTok : TTok ↪ List Bool := encPair encNat encNat

/-- Encoding of the token-list view. -/
abbrev encX : X ↪ List Bool :=
  encPair (encList encPTok) (encPair (encList encPTok) (encPair (encList encTTok) (encList encTTok)))

/-- Serialisation of a pattern with labels as bits. -/
def pser (σ : Pattern) : List PTok := (ser σ).map fun p => (plabelBits p.1, p.2)

/-- The token-list view of an instance. -/
def toX (i : Instance) : X := (pser i.body, pser i.head, ser i.source, ser i.target)

theorem encList_map_eq {α β : Type} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool) (g : α → β)
    (h : ∀ a, e₂ (g a) = e₁ a) (l : List α) : encList e₂ (l.map g) = encList e₁ l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih, h]

theorem encTree_pattern (σ : Pattern) : encTree encPLabel σ = encList encPTok (pser σ) := by
  rw [encTree_apply, pser, encList_map_eq (encPair encPLabel encNat) encPTok]
  intro a; rfl

theorem encTree_tree (t : OTree ℕ) : encTree encNat t = encList encTTok (ser t) := rfl

theorem enc_eq_encX (i : Instance) : enc i = encX (toX i) := by
  show encFun i = _
  rw [encFun_eq]
  simp only [toTuple, encPair_apply, encTree_pattern, encTree_tree, toX]

theorem toX_injective : Function.Injective toX := by
  intro a b h
  apply enc.injective
  rw [enc_eq_encX, enc_eq_encX, h]

end Proof
