import Proof.FO.Walk
import Spec

/-!
# The layout of an encoded instance, and formulas locating its parts
-/

namespace WM.FO
open FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Operator
open Turing.MultiTapeTM Problem

/-! ### Codes of fact sets -/

theorem mem_factCodes {s : Finset Fact} {c : List Bool} :
    c ∈ Spec.factCodes s ↔ ∃ f ∈ s, Spec.encFact f = c := by
  unfold Spec.factCodes
  rw [Multiset.mem_sort, Multiset.mem_map]
  simp

theorem nodup_factCodes (s : Finset Fact) : (Spec.factCodes s).Nodup := by
  rw [← Multiset.coe_nodup, Spec.factCodes_coe]
  exact (Multiset.nodup_map_iff_of_injective Spec.encFact.injective).mpr s.nodup

theorem encFactSet_eq (s : Finset Fact) :
    Spec.encFactSet s = (Spec.factCodes s).flatMap frame := by
  change List.flatMap (frame ∘ encBits) _ = _
  rfl

/-- The frames of the code of a fact: name, arity, arguments. -/
def factFrames (f : Fact) : List (List Bool) :=
  encNat f.pred.name :: encNat f.pred.arity :: f.args.map encNat

theorem encFact_eq_frames (f : Fact) : Spec.encFact f = (factFrames f).flatMap frame := by
  simp only [Spec.encFact, factFrames, List.flatMap_cons]
  change frame _ ++ (frame _ ++ List.flatMap (frame ∘ encNat) _) = _
  rw [List.flatMap_map]
  rfl

theorem encList_encNat_eq (t : List ℕ) : encList encNat t = (t.map encNat).flatMap frame := by
  change List.flatMap (frame ∘ encNat) _ = _
  rw [List.flatMap_map]; rfl

/-! ### Layout of an instance -/

variable (i : Instance)

abbrev Dw := Spec.encFactSet i.database
abbrev Tw := encList encNat i.tuple
abbrev Cw := Spec.encFactSet i.candidate
abbrev T0 := 2 * (Dw i).length + 1
abbrev C0 := T0 i + 2 * (Tw i).length + 1

theorem enc_eq : Spec.enc i = frame (Dw i) ++ (frame (Tw i) ++ Cw i) := rfl

theorem length_frame (X : List Bool) : (frame X).length = 2 * X.length + 1 := by
  simp [frame, List.length_flatMap]; ring

theorem length_enc : (Spec.enc i).length = C0 i + (Cw i).length := by
  rw [enc_eq]; simp [length_frame]; ring

theorem two_le_length_enc : 2 ≤ (Spec.enc i).length := by
  rw [length_enc]; simp only [C0, T0]; omega

theorem at_self (w : List Bool) : At w 0 1 w := fun k _ => by simp

theorem layoutD : FrameAt (Spec.enc i) 0 1 ((Spec.factCodes i.database).flatMap frame) := by
  have := at_self (Spec.enc i)
  rw [enc_eq, at_append] at this
  rw [← encFactSet_eq]; exact this.1

theorem layoutT : FrameAt (Spec.enc i) (T0 i) 1 ((i.tuple.map encNat).flatMap frame) := by
  have := at_self (Spec.enc i)
  rw [enc_eq, at_append, at_append] at this
  rw [← encList_encNat_eq]
  have h := this.2.1
  unfold FrameAt; rw [enc_eq]
  have e : T0 i = 0 + 1 * (frame (Dw i)).length := by simp [length_frame]
  rw [e]; exact h

theorem layoutC : FramesAt (Spec.enc i) (C0 i) 1 (Spec.factCodes i.candidate) := by
  have := at_self (Spec.enc i)
  rw [enc_eq, at_append, at_append] at this
  have h := this.2.2
  unfold FramesAt; rw [← encFactSet_eq, enc_eq]
  have e : C0 i = 0 + 1 * (frame (Dw i)).length + 1 * (frame (Tw i)).length := by
    simp only [length_frame, C0, T0]; ring
  rw [e]; exact h

theorem endC : off (C0 i) 1 (Spec.factCodes i.candidate) (Spec.factCodes i.candidate).length =
    (Spec.enc i).length := by
  rw [off_length, length_enc, ← encFactSet_eq]; ring

end WM.FO
