import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair

/-!
# Statement of Theorem 6.3 (decision variant of `DiversityImplicit[δ_sum-min]`)

An instance `(I, k, th = thNum / thDen)` is encoded as the right-nested framed tuple
`encPair encBits (encPair encNat (encPair encIntBin encNat))` of its four fields, in the
order of declaration of `Problem.Instance`:

* `I` as its own bits (`encBits`);
* `k` in binary, least significant bit first (`encNat`);
* `thNum` as a sign bit followed by the binary magnitude (`encIntBin`);
* `thDen` in binary (`encNat`).

Every component except the last is framed (`Turing.MultiTapeTM.frame`), which doubles its
length and adds one bit.
-/

namespace Spec

open Turing.MultiTapeTM

/-- The encoding of the tuple of fields of an instance. -/
def encFields : List Bool × ℕ × ℤ × ℕ ↪ List Bool :=
  encPair encBits (encPair encNat (encPair encIntBin encNat))

/-- The tuple of fields of an instance, in declaration order. -/
def fields (i : Problem.Instance) : List Bool × ℕ × ℤ × ℕ :=
  (i.repr, i.k, i.thNum, i.thDen)

theorem fields_injective : Function.Injective fields := by
  rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
  simp only [fields, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- The encoding of instances as bit strings: the framed tuple of the encodings of `I`
(its bits), `k` (binary), `thNum` (sign and binary magnitude) and `thDen` (binary). -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun i => encFields (fields i), fun _ _ h => fields_injective (encFields.injective h)⟩

theorem length_enc (i : Problem.Instance) :
    (enc i).length =
      2 * i.repr.length + 1 + (2 * Nat.size i.k + 1 +
        (2 * (Nat.size i.thNum.natAbs + 1) + 1 + Nat.size i.thDen)) := by
  simp only [enc, Function.Embedding.coeFn_mk, encFields, fields, length_encPair,
    length_encIntBin, encBits_apply, encNat_apply, Nat.size_eq_bits_len]

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨3, 1, fun i => ?_⟩
  rw [length_enc]
  simp only [Problem.size, pow_one]
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun i => ?_⟩
  rw [length_enc]
  simp only [Problem.size, pow_one]
  omega

end Spec

/-- Theorem 6.3, decision variant: for some implicit schema `(ℐ, ⟦·⟧)` and ultrametric `u`
over a common universe that admit an implicit ultrametric tree, the decision variant of
`DiversityImplicit[δ_sum-min]` is NP-hard under polynomial-time many-one reductions, with
instances encoded by `Spec.enc`. -/
def MainStatement : Prop :=
  ∃ q, Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes q i}
