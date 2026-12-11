import CslibFrontier.Computability.Complexity.Classes.SharpP.MetricOracle
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomially many queries to the bit graph of a function

If `g (r (a, j))` has fewer than `B a` bits for every `j < K a`, the list of the values
`g (r (a, 0)), …, g (r (a, K a - 1))` is computable in polynomial time relative to the bit graph
of `g`: read the `K a * B a` bits one by one (`readBitsProgram`), cut them into `K a` rows of
width `B a` and decode each row.
-/

namespace Lemma21

open Cslib Cslib.Complexity Cslib.Probability Turing.MultiTapeTM

variable {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}

theorem multiQuery {g : β → ℕ} (r : α × ℕ → β) (K B : α → ℕ)
    (hr : ComputableInPolyTime r (encPair encA encUnary) encB)
    (hK : ComputableInPolyTime K encA encUnary)
    (hB : ComputableInPolyTime B encA encUnary)
    (hbound : ∀ a, ∀ j < K a, g (r (a, j)) < 2 ^ B a) :
    ComputableInPolyTimeWithOracle (bitGraph encB g)
      (fun a => (List.range (K a)).map (fun j => g (r (a, j)))) encA (encList encNat) := by
  classical
  let req : α → ℕ → List Bool := fun a i => encPair encB encNat (r (a, i / B a), i % B a)
  let cnt : α → ℕ := fun a => K a * B a
  have hreq : ComputableInPolyTime (fun q : α × ℕ => req q.1 q.2) (encPair encA encUnary)
      encBits := by
    have h1 : ComputableInPolyTime (fun q : α × ℕ => (q.1, q.2 / B q.1))
        (encPair encA encUnary) (encPair encA encUnary) :=
      (ComputableInPolyTime.fst _ _).prod
        (ComputableInPolyTime.unary_div' (ComputableInPolyTime.snd _ _)
          (hB.comp (ComputableInPolyTime.fst _ _)))
    have h2 : ComputableInPolyTime (fun q : α × ℕ => q.2 % B q.1)
        (encPair encA encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_mod' (ComputableInPolyTime.snd _ _)
          (hB.comp (ComputableInPolyTime.fst _ _)))
    exact ComputableInPolyTime.encoding_comp
      (f := fun q : α × ℕ => (r (q.1, q.2 / B q.1), q.2 % B q.1)) ((hr.comp h1).prod h2)
  have hcnt : ComputableInPolyTime cnt encA encUnary :=
    ComputableInPolyTime.unary_mul' hK hB
  have hread := isOraclePPTOn_readBitsProgram hreq hcnt
  let post : α × List Bool → List ℕ := fun q =>
    (Cslib.BitString.listRows (K q.1) (B q.1) q.2).map ofBits
  have hpost : ComputableInPolyTime post (encPair encA encBits) (encList encNat) := by
    have hrows : ComputableInPolyTime
        (fun q : α × List Bool => Cslib.BitString.listRows (K q.1) (B q.1) q.2)
        (encPair encA encBits) (encList encBits) :=
      ComputableInPolyTime.bitsRowsWithInput (hK.comp (ComputableInPolyTime.fst _ _))
        (hB.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _)
    have hmap : ComputableInPolyTime (fun l : List (List Bool) => l.map ofBits)
        (encList encBits) (encList encNat) := by
      fun_prop
    exact hmap.comp hrows
  refine ⟨fun a => (fun bits => post (a, bits)) <$> readBitsProgram req cnt a, ?_, fun a => ?_⟩
  · simpa only [OracleComp.interpret_map] using
      hread.map_with (f := fun a bits => post (a, bits)) hpost
  · rw [OracleComp.interpret_map, interpret_readBitsProgram]
    change (Cslib.BitString.listRows (K a) (B a) _).map ofBits = _
    simp only [Cslib.BitString.listRows, List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have hj : j < K a := List.mem_range.1 hj
    simp only [Function.comp_apply]
    have hrow : Cslib.BitString.listRow (B a) j
        (List.ofFn fun i : Fin (cnt a) => decide (req a i ∈ bitGraph encB g)) =
        Cslib.BitString.lowBits (B a) (g (r (a, j))) := by
      refine List.ext_getElem (by simp [Cslib.BitString.lowBits]) fun i h₁ h₂ => ?_
      rw [Cslib.BitString.getElem_listRow (by simpa using h₁)]
      have hi : i < B a := by simpa using h₁
      have hlt : j * B a + i < cnt a := by
        have : (j + 1) * B a ≤ K a * B a := Nat.mul_le_mul_right _ hj
        simp only [cnt]; nlinarith
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp only [Cslib.BitString.lowBits, List.getElem_map,
        List.getElem_range, req]
      have hpos : 0 < B a := by omega
      have hdiv : (j * B a + i) / B a = j := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hi, zero_add]
      have hmod : (j * B a + i) % B a = i := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
      simp only [hlt, dite_true, Option.getD_some, hdiv, hmod]
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact answersBits_bitGraph encB g _ _
    rw [hrow, ofBits_lowBits (hbound a j hj)]

end Lemma21
