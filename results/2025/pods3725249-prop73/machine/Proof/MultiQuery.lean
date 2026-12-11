import CslibFrontier.Computability.Complexity.Classes.SharpP.MetricOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomially many queries to the bits of a counting function

A generalization of `Cslib.Complexity.MetricReducible.computableInPolyTimeWithOracle` to
polynomially many queries: if `f a = post (a, [g (r (a, 0)), …, g (r (a, K a - 1))])`, with the
values `g (r (a, i))` having fewer than `W a` bits, then `f` is computable in polynomial time
relative to the bit graph of `g`.
-/

namespace Proof

open Cslib Cslib.Complexity Probability Turing.MultiTapeTM

variable {α β Y : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encY : Y ↪ List Bool}

/-- Decoding of the bits read: the `i`-th block of `W` bits gives the `i`-th value. -/
def decodeBlocks (K W : ℕ) (bits : List Bool) : List ℕ :=
  (List.range K).map fun i => ofBits ((bits.drop (i * W)).take W)

theorem decodeBlocks_ofFn (K W : ℕ) (v : ℕ → ℕ) (hv : ∀ i < K, v i < 2 ^ W) :
    decodeBlocks K W (List.ofFn fun k : Fin (K * W) => (v (k / W)).testBit (k % W)) =
      (List.range K).map v := by
  unfold decodeBlocks
  refine List.map_congr_left fun i hi => ?_
  have hi : i < K := List.mem_range.mp hi
  have hbits : ((List.ofFn fun k : Fin (K * W) => (v (k / W)).testBit (k % W)).drop
      (i * W)).take W = Cslib.BitString.lowBits W (v i) := by
    refine List.ext_getElem ?_ fun j h₁ h₂ => ?_
    · simp only [List.length_take, List.length_drop, List.length_ofFn,
        Cslib.BitString.lowBits, List.length_map, List.length_range]
      have : i * W + W ≤ K * W := by
        have := Nat.mul_le_mul_right W (Nat.succ_le_of_lt hi)
        rw [Nat.succ_mul] at this; exact this
      omega
    · have hj : j < W := by
        simp only [Cslib.BitString.lowBits, List.length_map, List.length_range] at h₂; exact h₂
      have hpos : 0 < W := by omega
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn,
        Cslib.BitString.lowBits, List.getElem_map, List.getElem_range]
      have h1 : (i * W + j) / W = i := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hj, Nat.zero_add]
      have h2 : (i * W + j) % W = j := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
      rw [h1, h2]
  rw [hbits, ofBits_lowBits (hv i hi)]

theorem computableInPolyTimeWithOracle_of_multiQuery {f : α → Y} {g : β → ℕ}
    (r : α × ℕ → β) (K W : α → ℕ) (post : α × List ℕ → Y)
    (hr : ComputableInPolyTime r (encPair encA encUnary) encB)
    (hK : ComputableInPolyTime K encA encUnary) (hW : ComputableInPolyTime W encA encUnary)
    (hpost : ComputableInPolyTime post (encPair encA (encList encNat)) encY)
    (hbound : ∀ a, ∀ i < K a, g (r (a, i)) < 2 ^ W a)
    (hf : ∀ a, f a = post (a, (List.range (K a)).map fun i => g (r (a, i)))) :
    ComputableInPolyTimeWithOracle (bitGraph encB g) f encA encY := by
  classical
  let req : α → ℕ → List Bool := fun a k => encPair encB encNat (r (a, k / W a), k % W a)
  let count : α → ℕ := fun a => K a * W a
  have hreq : ComputableInPolyTime (fun q : α × ℕ => req q.1 q.2) (encPair encA encUnary)
      encBits := by
    have hWq : ComputableInPolyTime (fun q : α × ℕ => W q.1) (encPair encA encUnary) encUnary :=
      hW.comp (ComputableInPolyTime.fst _ _)
    have hdiv : ComputableInPolyTime (fun q : α × ℕ => q.2 / W q.1) (encPair encA encUnary)
        encUnary := ComputableInPolyTime.unary_div' (ComputableInPolyTime.snd _ _) hWq
    have hmod : ComputableInPolyTime (fun q : α × ℕ => q.2 % W q.1) (encPair encA encUnary)
        encUnary := ComputableInPolyTime.unary_mod' (ComputableInPolyTime.snd _ _) hWq
    exact ComputableInPolyTime.encoding_comp
      (f := fun q : α × ℕ => (r (q.1, q.2 / W q.1), q.2 % W q.1))
      ((hr.comp ((ComputableInPolyTime.fst _ _).prod hdiv)).prod
        (ComputableInPolyTime.unary_to_binary.comp hmod))
  have hcount : ComputableInPolyTime count encA encUnary :=
    ComputableInPolyTime.unary_mul' hK hW
  have hread := isOraclePPTOn_readBitsProgram hreq hcount
  have hdecode : ComputableInPolyTime (fun q : α × List Bool => decodeBlocks (K q.1) (W q.1) q.2)
      (encPair encA encBits) (encList encNat) := by
    unfold decodeBlocks
    have hKq : ComputableInPolyTime (fun q : α × List Bool => K q.1) (encPair encA encBits)
        encUnary := hK.comp (ComputableInPolyTime.fst _ _)
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hKq) ?_
    have hWq : ComputableInPolyTime (fun p : (α × List Bool) × ℕ => W p.1.1)
        (encPair (encPair encA encBits) encUnary) encUnary :=
      hW.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hbits : ComputableInPolyTime (fun p : (α × List Bool) × ℕ => p.1.2)
        (encPair (encPair encA encBits) encUnary) encBits :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hmul : ComputableInPolyTime (fun p : (α × List Bool) × ℕ => p.2 * W p.1.1)
        (encPair (encPair encA encBits) encUnary) encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.snd _ _) hWq
    exact ComputableInPolyTime.bitsToNat.comp
      (ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput hbits hmul) hWq)
  have hpost' : ComputableInPolyTime
      (fun q : α × List Bool => post (q.1, decodeBlocks (K q.1) (W q.1) q.2))
      (encPair encA encBits) encY :=
    hpost.comp ((ComputableInPolyTime.fst _ _).prod hdecode)
  refine ⟨fun a => (fun bits => post (a, decodeBlocks (K a) (W a) bits)) <$>
    readBitsProgram req count a, ?_, fun a => ?_⟩
  · simpa only [OracleComp.interpret_map] using hread.map_with hpost'
  · rw [OracleComp.interpret_map, interpret_readBitsProgram, hf a]
    have hbits : (List.ofFn fun k : Fin (count a) => decide (req a k ∈ bitGraph encB g)) =
        List.ofFn fun k : Fin (K a * W a) =>
          ((fun i => g (r (a, i))) (k / W a)).testBit (k % W a) := by
      refine List.ext_getElem (by simp [count]) fun k h₁ h₂ => ?_
      simp only [List.getElem_ofFn, req]
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact answersBits_bitGraph encB g _ _
    change post (a, decodeBlocks (K a) (W a) (List.ofFn _)) = _
    rw [hbits, decodeBlocks_ofFn _ _ _ (hbound a)]

end Proof
