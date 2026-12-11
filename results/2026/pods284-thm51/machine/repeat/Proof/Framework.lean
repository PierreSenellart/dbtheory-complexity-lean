import Proof.Codec
import CslibFrontier.Computability.Complexity.Reduction.Turing
import CslibFrontier.Computability.Complexity.Classes.Oracle.Counting
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Function
import CslibFrontier.Computability.Complexity.Classes.SharpP.MetricOracle
import CslibFrontier.Computability.Complexity.Problems.Permanent.Valiant

/-!
# The generic oracle reduction
-/

open Turing.MultiTapeTM Cslib.Complexity

namespace Problem

theorem drop_take_flatMap {α β : Type*} (W : ℕ) (f : α → List β) (hf : ∀ a, (f a).length = W)
    (L : List α) (i : ℕ) (hi : i < L.length) :
    ((L.flatMap f).drop (i * W)).take W = f (L[i]) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a L ih =>
    cases i with
    | zero =>
      simp only [zero_mul, List.drop_zero, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.take_append_of_le_length (by rw [hf]), ← hf a, List.take_length]
    | succ i =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [show (i + 1) * W = (f a).length + i * W by rw [hf]; ring, ← List.drop_drop,
        List.drop_left]
      exact ih i (by simpa using hi)

/-- Decoding of the answers: the `m` values, each written with `W` bits. -/
@[irreducible] def decodeAll (W m : ℕ) (ans : List Bool) : List ℚ :=
  (List.range m).map fun i => decodeRat (ofBits ((ans.drop (i * W)).take W))

theorem decodeAll_eq (W m : ℕ) (ans : List Bool) : decodeAll W m ans =
    (List.range m).map fun i => decodeRat (ofBits ((ans.drop (i * W)).take W)) := by
  unfold decodeAll; rfl

theorem decodeAll_poly : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => decodeAll p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encUnary) encBits) (encList encRat) := by
  simp only [decodeAll_eq]
  have := decodeRat_poly
  have := ComputableInPolyTime.bitsToNat
  polytime

/-- **The generic reduction.** -/
theorem reduction (q : Param) (insts : List (List Bool) → List Instance)
    (W : List (List Bool) → ℕ) (post : List (List Bool) × List ℚ → ℕ)
    (hinsts : ComputableInPolyTime insts encBoolTable (encList Spec.enc))
    (hW : ComputableInPolyTime W encBoolTable encUnary)
    (hpost : ComputableInPolyTime post (encPair encBoolTable (encList encRat)) encNat)
    (hvalid : ∀ A, ∀ I ∈ insts A, Valid q I)
    (hbound : ∀ A, ∀ I ∈ insts A, ratCode (shapley q I) < 2 ^ W A)
    (hcorrect : ∀ A, post (A, (insts A).map (shapley q)) = ZeroOnePermanent A) :
    ComputableInPolyTimeWithOracle (bitGraph Spec.enc (count q)) ZeroOnePermanent
      encBoolTable encNat := by
  classical
  let O := bitGraph Spec.enc (count q)
  let wf : List (List Bool) → Instance → List (List Bool) := fun A I =>
    (List.range (W A)).map fun b => encPair Spec.enc encNat (I, b)
  let words : List (List Bool) → List (List Bool) := fun A => (insts A).flatMap (wf A)
  have h1 : ComputableInPolyTime (fun p : List (List Bool) × Instance => wf p.1 p.2)
      (encPair encBoolTable Spec.enc) (encList encBits) := by
    have hpair : ComputableInPolyTime (fun p : Instance × ℕ => encPair Spec.enc encNat p)
        (encPair Spec.enc encNat) encBits := ComputableInPolyTime.id'.encoding_comp
    have hW' : ComputableInPolyTime (fun p : List (List Bool) × Instance => W p.1)
        (encPair encBoolTable Spec.enc) encUnary := hW.comp (ComputableInPolyTime.fst _ _)
    have hr : ComputableInPolyTime (fun p : List (List Bool) × Instance => List.range (W p.1))
        (encPair encBoolTable Spec.enc) (encList encUnary) :=
      ComputableInPolyTime.range.comp hW'
    have hb : ComputableInPolyTime (fun p : (List (List Bool) × Instance) × ℕ =>
        encPair Spec.enc encNat (p.1.2, p.2))
        (encPair (encPair encBoolTable Spec.enc) encUnary) encBits :=
      hpair.comp ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _) |>.prod
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)))
    exact ComputableInPolyTime.mapWithInput hr hb
  have hwords : ComputableInPolyTime words encBoolTable (encList encBits) :=
    ComputableInPolyTime.flatMapWithInput (f := wf) hinsts h1
  have hans := (computableInPolyTimeWithOracle_map_mem O).preprocess hwords
  let g : List (List Bool) × List Bool → ℕ := fun p =>
    post (p.1, decodeAll (W p.1) (insts p.1).length p.2)
  have hfst : ComputableInPolyTime (fun p : List (List Bool) × List Bool => p.1)
      (encPair encBoolTable encBits) encBoolTable := ComputableInPolyTime.fst encBoolTable encBits
  have hsnd : ComputableInPolyTime (fun p : List (List Bool) × List Bool => p.2)
      (encPair encBoolTable encBits) encBits := ComputableInPolyTime.snd encBoolTable encBits
  have hl : ComputableInPolyTime (fun p : List (List Bool) × List Bool => (insts p.1).length)
      (encPair encBoolTable encBits) encUnary :=
    (ComputableInPolyTime.length_list Spec.enc).comp (hinsts.comp hfst)
  have hWp : ComputableInPolyTime (fun p : List (List Bool) × List Bool => W p.1)
      (encPair encBoolTable encBits) encUnary := hW.comp hfst
  have hargs : ComputableInPolyTime (fun p : List (List Bool) × List Bool =>
      ((W p.1, (insts p.1).length), p.2))
      (encPair encBoolTable encBits) (encPair (encPair encUnary encUnary) encBits) :=
    (hWp.prod hl).prod hsnd
  have hdec : ComputableInPolyTime (fun p : List (List Bool) × List Bool =>
      decodeAll (W p.1) (insts p.1).length p.2) (encPair encBoolTable encBits) (encList encRat) :=
    decodeAll_poly.comp hargs
  have hg : ComputableInPolyTime g (encPair encBoolTable encBits) encNat :=
    hpost.comp (hfst.prod hdec)
  have hfinal := hans.map_with (g := fun A ans => g (A, ans)) hg
  convert hfinal using 1
  funext A
  show _ = post (A, decodeAll (W A) (insts A).length ((words A).map fun w => decide (w ∈ O)))
  rw [← hcorrect A]
  congr 2
  rw [decodeAll_eq]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  rw [List.getElem_map, List.getElem_map, List.getElem_range]
  have hw : (words A).map (fun w => decide (w ∈ O)) =
      (insts A).flatMap fun I => (List.range (W A)).map fun b => (count q I).testBit b := by
    simp only [words, wf, List.map_flatMap, List.map_map]
    congr 1; funext I; congr 1; funext b
    simp only [Function.comp]
    exact Bool.eq_iff_iff.2 (by
      rw [decide_eq_true_iff]; exact answersBits_bitGraph Spec.enc (count q) I b)
  have hi : i < (insts A).length := by simpa using h1
  rw [hw, drop_take_flatMap (W A) (fun I => (List.range (W A)).map fun b => (count q I).testBit b)
    (fun I => by simp) (insts A) i hi]
  have hI : (insts A)[i] ∈ insts A := List.getElem_mem hi
  have hc : count q (insts A)[i] = ratCode (shapley q (insts A)[i]) := by
    unfold count; rw [if_pos (hvalid A _ hI)]
  rw [hc, ofBits_testBits _ _ (hbound A _ hI), decodeRat_ratCode]

/-- **From the permanent to all of `#P`** (Valiant's theorem). -/
theorem hard_of_perm (q : Param)
    (h : ComputableInPolyTimeWithOracle (bitGraph Spec.enc (count q)) ZeroOnePermanent
      encBoolTable encNat) :
    HardUnder (fun enc f g => ComputableInPolyTimeWithOracle (bitGraph Spec.enc g) f enc encNat)
      @SharpP (count q) := by
  intro α enc f hf
  obtain ⟨r, post, hr, hpost, hfr⟩ := zeroOnePermanent_sharpPMetricComplete.2 enc f hf
  have h1 := h.preprocess hr
  have h2 := h1.map_with (g := fun a v => post (a, v)) hpost
  convert h2 using 1
  funext a
  exact hfr a

end Problem
