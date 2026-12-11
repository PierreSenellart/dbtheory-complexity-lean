import CslibFrontier.Computability.Complexity.Classes.SharpP.MetricOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends

/-!
# Reading polynomially many values of an oracle function

A function computed by a polynomial-time post-processing of the values of `g` at polynomially many
polynomial-time computable points, each with polynomially many bits, is computable in polynomial
time relative to the bit graph of `g`.
-/

namespace Proof

open Cslib Cslib.Complexity Cslib.Probability Turing.MultiTapeTM

variable {α β Y : Type}

/-- The bits `lo, …, lo + w - 1` of a list of bits, read as a number. -/
def sliceNat (bits : List Bool) (lo w : ℕ) : ℕ := ofBits ((bits.drop lo).take w)

theorem multiQuery {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encY : Y ↪ List Bool}
    {f : α → Y} {g : β → ℕ} (r : α × ℕ → β) (cnt bd : α → ℕ) (post : α × List ℕ → Y)
    (hr : ComputableInPolyTime r (encPair encA encUnary) encB)
    (hcnt : ComputableInPolyTime cnt encA encUnary)
    (hbd : ComputableInPolyTime bd encA encUnary)
    (hpost : ComputableInPolyTime post (encPair encA (encList encNat)) encY)
    (hbound : ∀ a, ∀ j < cnt a, g (r (a, j)) < 2 ^ bd a)
    (hf : ∀ a, f a = post (a, (List.range (cnt a)).map fun j => g (r (a, j)))) :
    ComputableInPolyTimeWithOracle (bitGraph encB g) f encA encY := by
  classical
  let req : α → ℕ → List Bool := fun a i => encPair encB encNat (r (a, i / bd a), i % bd a)
  let count : α → ℕ := fun a => cnt a * bd a
  have hreq : ComputableInPolyTime (fun q : α × ℕ => req q.1 q.2) (encPair encA encUnary)
      encBits := by
    have h1 : ComputableInPolyTime (fun q : α × ℕ => q.2 / bd q.1) (encPair encA encUnary)
        encUnary := by
      have := hbd.comp (ComputableInPolyTime.fst encA encUnary)
      fun_prop
    have h2 : ComputableInPolyTime (fun q : α × ℕ => q.2 % bd q.1) (encPair encA encUnary)
        encUnary := by
      have := hbd.comp (ComputableInPolyTime.fst encA encUnary)
      fun_prop
    have h3 : ComputableInPolyTime (fun q : α × ℕ => r (q.1, q.2 / bd q.1))
        (encPair encA encUnary) encB :=
      hr.comp ((ComputableInPolyTime.fst encA encUnary).prod h1)
    exact ComputableInPolyTime.encoding_comp
      (f := fun q : α × ℕ => (r (q.1, q.2 / bd q.1), q.2 % bd q.1))
      (h3.prod (ComputableInPolyTime.unary_to_binary.comp h2))
  have hcount : ComputableInPolyTime count encA encUnary := by
    have := hcnt; have := hbd
    fun_prop
  have hread := isOraclePPTOn_readBitsProgram hreq hcount
  let decode : α × List Bool → List ℕ := fun q =>
    (List.range (cnt q.1)).map fun j => sliceNat q.2 (j * bd q.1) (bd q.1)
  have hdecode : ComputableInPolyTime decode (encPair encA encBits) (encList encNat) := by
    have hc := hcnt.comp (ComputableInPolyTime.fst encA encBits)
    have hb := hbd.comp (ComputableInPolyTime.fst encA encBits)
    have hb2 := hbd.comp ((ComputableInPolyTime.fst encA encBits).comp
      (ComputableInPolyTime.fst (encPair encA encBits) encUnary))
    have hbits := (ComputableInPolyTime.snd encA encBits).comp
      (ComputableInPolyTime.fst (encPair encA encBits) encUnary)
    have hj := ComputableInPolyTime.snd (encPair encA encBits) encUnary
    have hslice : ComputableInPolyTime
        (fun p : (α × List Bool) × ℕ => sliceNat p.1.2 (p.2 * bd p.1.1) (bd p.1.1))
        (encPair (encPair encA encBits) encUnary) encNat := by
      unfold sliceNat
      have hm : ComputableInPolyTime (fun p : (α × List Bool) × ℕ => p.2 * bd p.1.1)
          (encPair (encPair encA encBits) encUnary) encUnary := by fun_prop
      have hd := ComputableInPolyTime.bitsDropWithInput hbits hm
      have ht := ComputableInPolyTime.bitsTakeWithInput hd hb2
      exact ComputableInPolyTime.bitsToNat.comp ht
    have hrange : ComputableInPolyTime (fun q : α × List Bool => List.range (cnt q.1))
        (encPair encA encBits) (encList encUnary) :=
      ComputableInPolyTime.range.comp hc
    exact ComputableInPolyTime.mapWithInput hrange hslice
  have hpost' : ComputableInPolyTime (fun q : α × List Bool => post (q.1, decode q))
      (encPair encA encBits) encY :=
    hpost.comp ((ComputableInPolyTime.fst encA encBits).prod hdecode)
  refine ⟨fun a => (fun bits => post (a, decode (a, bits))) <$> readBitsProgram req count a,
    ?_, fun a => ?_⟩
  · simpa only [OracleComp.interpret_map] using
      hread.map_with (f := fun a bits => post (a, decode (a, bits))) hpost'
  · rw [OracleComp.interpret_map, interpret_readBitsProgram, hf a]
    change post (a, decode (a, List.ofFn _)) = _
    congr 2
    simp only [decode]
    refine List.map_congr_left fun j hj => ?_
    rw [List.mem_range] at hj
    unfold sliceNat
    have hbits : ((List.ofFn fun i : Fin (count a) => decide (req a i ∈ bitGraph encB g)).drop
        (j * bd a)).take (bd a) = Cslib.BitString.lowBits (bd a) (g (r (a, j))) := by
      have hlen : j * bd a + bd a ≤ count a := by
        simp only [count]
        nlinarith
      refine List.ext_getElem ?_ fun i h₁ h₂ => ?_
      · simp [Cslib.BitString.lowBits]
        omega
      · simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn,
          Cslib.BitString.lowBits, List.getElem_map, List.getElem_range]
        have hi : i < bd a := by simpa [Cslib.BitString.lowBits] using h₂
        rw [Bool.eq_iff_iff, decide_eq_true_iff]
        have hdiv : (j * bd a + i) / bd a = j := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi]
          simp
        have hmod : (j * bd a + i) % bd a = i := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
        simp only [req, hdiv, hmod]
        exact answersBits_bitGraph encB g _ _
    rw [hbits, ofBits_lowBits (hbound a j hj)]

end Proof
