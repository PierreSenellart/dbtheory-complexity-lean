import Proof.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
namespace Thm12
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

theorem pt_vs : ComputableInPolyTime vs encCNF (encList encNat) :=
  SAT.computableInPolyTime_distinctVars

theorem pt_nv : ComputableInPolyTime nv encCNF encUnary := by
  have := pt_vs
  unfold nv
  fun_prop

theorem pt_tt : ComputableInPolyTime tt encCNF encUnary := by
  have := pt_nv
  unfold tt
  fun_prop

theorem pt_mcols : ComputableInPolyTime mcols encCNF encUnary := by
  have := pt_nv
  have := pt_tt
  unfold mcols
  fun_prop

theorem pt_litCol : ComputableInPolyTime (fun p : CNF ℕ × Literal ℕ => litCol p.1 p.2)
    (encPair encCNF (encPair encNat encBool)) encUnary := by
  have := pt_vs
  unfold litCol
  fun_prop


theorem pt_clauseSupps : ComputableInPolyTime (fun φ : CNF ℕ => φ.map (clauseSupp φ))
    encCNF (encList (encList encUnary)) := by
  have := pt_litCol
  unfold clauseSupp encCNF
  fun_prop

theorem pt_pairSupps : ComputableInPolyTime pairSupps encUnary (encList (encList encUnary)) := by
  unfold pairSupps
  fun_prop

theorem pt_auxSupps : ComputableInPolyTime auxSupps encUnary (encList (encList encUnary)) := by
  unfold auxSupps
  fun_prop

theorem pt_supps : ComputableInPolyTime supps encCNF (encList (encList encUnary)) := by
  have := pt_clauseSupps
  have := pt_pairSupps
  have := pt_auxSupps
  have := pt_nv
  unfold supps
  fun_prop

theorem pt_rowOf : ComputableInPolyTime (fun p : ℕ × List ℕ => rowOf p.1 p.2)
    (encPair encUnary (encList encUnary)) (encList encBool) := by
  unfold rowOf
  fun_prop

theorem pt_posRows : ComputableInPolyTime posRows encCNF (encList (encList encBool)) := by
  have := pt_supps
  have := pt_mcols
  have := pt_rowOf
  unfold posRows
  fun_prop


theorem pt_rowsBits : ComputableInPolyTime (fun rows : List (List Bool) => rows)
    (encList (encList encBool)) (encList encBits) := by
  have h := (bits_encList_polyTime encBool).2
  have := ComputableInPolyTime.mapWith (encP := encUnary) (par := fun _ => 0) (f := fun p : ℕ × List Bool => p.2)
    (h.comp (ComputableInPolyTime.snd _ _)) (ComputableInPolyTime.const _) ComputableInPolyTime.id'
  simpa using this

theorem pt_ofTuple : ComputableInPolyTime Spec.toTuple.symm Spec.encTuple Spec.enc :=
  ComputableInPolyTime.of_eq fun _ => rfl

open ComputableInPolyTime in
theorem pt_instAsc : ComputableInPolyTime instAsc encCNF Spec.enc := by
  have h1 := pt_posRows
  have h2 := pt_mcols
  have hrows : ComputableInPolyTime (fun φ => posRows φ ++ [List.replicate (mcols φ) false])
      encCNF (encList (encList encBool)) := by fun_prop
  have hlen : ComputableInPolyTime (fun φ => (posRows φ).length + 1) encCNF encNat :=
    unary_to_binary.comp (by fun_prop)
  have := pt_ofTuple.comp (h2.prod ((pt_rowsBits.comp hrows).prod (hlen.prod (const 1))))
  have e : instAsc = fun φ => Spec.toTuple.symm (mcols φ, posRows φ ++ [List.replicate (mcols φ) false], (posRows φ).length + 1, 1) := rfl
  rw [e]; exact this

open ComputableInPolyTime in
theorem pt_instDsc : ComputableInPolyTime instDsc encCNF Spec.enc := by
  have h1 := pt_posRows
  have h2 := pt_mcols
  have hrows : ComputableInPolyTime (fun φ => List.replicate (mcols φ) false :: posRows φ)
      encCNF (encList (encList encBool)) := by fun_prop
  have hlen : ComputableInPolyTime (fun φ => (posRows φ).length) encCNF encNat :=
    unary_to_binary.comp (by fun_prop)
  have := pt_ofTuple.comp (h2.prod ((pt_rowsBits.comp hrows).prod ((const 1).prod hlen)))
  have e : instDsc = fun φ => Spec.toTuple.symm (mcols φ, List.replicate (mcols φ) false :: posRows φ, 1, (posRows φ).length) := rfl
  rw [e]; exact this

open ComputableInPolyTime in
theorem pt_postAsc : ComputableInPolyTime postAsc (encPair encCNF encNat) encNat :=
  binary_mod' (snd _ _) (binary_two_pow.comp (pt_tt.comp (fst _ _)))

open ComputableInPolyTime in
theorem pt_postDsc : ComputableInPolyTime postDsc (encPair encCNF encNat) encNat :=
  binary_mod' (binary_sub' (binary_two_pow.comp (pt_mcols.comp (fst _ _))) (snd _ _))
    (binary_two_pow.comp (pt_tt.comp (fst _ _)))

end Thm12
