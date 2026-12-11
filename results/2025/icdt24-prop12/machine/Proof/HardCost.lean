import Proof.HardDef

/-!
# The reduction is polynomial-time
-/

namespace Proof

open Problem Spec Turing.MultiTapeTM Cslib.Logic.PL Cslib.Complexity

theorem serF_eq_flatMap {α : Type} (cs : List (OTree α)) : serF cs = cs.flatMap ser := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [serF, ih]

theorem ser_node {α : Type} (a : α) (cs : List (OTree α)) :
    ser (.node a cs) = (a, cs.length) :: cs.flatMap ser := by
  rw [ser, serF_eq_flatMap]

/-- The tokens of a literal gadget. -/
def varToks (l : ℕ × Bool) : List PTok :=
  [([false, false] ++ encNat 1, 2), ([true, true] ++ encNat (2 * l.1), 0),
    ([true, true] ++ encNat (2 * l.1 + 1), 0)]

/-- The tokens of a clause gadget. -/
def clauseToks (c : List (ℕ × Bool)) : List PTok :=
  ([false, false] ++ encNat 2, c.length) ::
    c.map fun l => ([true, true] ++ encNat (2 * l.1 + if l.2 then 0 else 1), 0)

theorem intToks_eq (c : List (ℕ × Bool)) :
    (c.flatMap fun a => [(PLabel.intVar (2 * a.1 + if a.2 = true then 0 else 1), 0)]).map
        (fun p => (plabelBits p.1, p.2)) =
      c.map fun l => ([true, true] ++ encNat (2 * l.1 + if l.2 = true then 0 else 1), 0) := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    simp only [List.flatMap_cons, List.map_append, ih, List.map_cons, List.map_nil]
    rfl

theorem pser_redBody (φ : CNF ℕ) :
    pser (redBody φ) = ([false, false], φ.flatten.length + φ.length) ::
      (φ.flatten.flatMap varToks ++ φ.flatMap clauseToks) := by
  simp only [pser, redBody, ser_node, List.map_cons, List.length_append, List.length_map,
    List.flatMap_append, List.map_append, List.flatMap_map, List.map_flatMap]
  refine congrArg₂ _ rfl (congrArg₂ _ ?_ ?_)
  · apply List.flatMap_congr; intro l _
    simp [varGadget, intLeaf, ser_node, plabelBits, varToks]
  · apply List.flatMap_congr; intro c _
    simp only [clauseGadget, intLeaf, ser_node, clauseToks, litName, List.flatMap_map,
      List.map_cons, List.length_map, List.flatMap_nil, List.length_nil]
    refine congrArg₂ _ rfl (intToks_eq c)

theorem ser_redSource (φ : CNF ℕ) :
    ser (redSource φ) = (0, φ.flatten.length + φ.length) ::
      (φ.flatten.flatMap (fun _ => [(1, 1), (0, 0)]) ++ φ.flatMap (fun _ => [(2, 1), (0, 0)])) := by
  simp only [redSource, ser_node, List.length_append, List.length_map, List.flatMap_append,
    List.flatMap_map]
  refine congrArg₂ _ rfl (congrArg₂ _ ?_ ?_) <;>
  · apply List.flatMap_congr; intro l _
    simp [ser_node, leaf0]

/-- The CNF encoding, unfolded. -/
abbrev encC : CNF ℕ ↪ List Bool := encList (encList (encPair encNat encBool))

theorem toX_red (φ : CNF ℕ) : toX (red φ) =
    (([false, false], φ.flatten.length + φ.length) ::
      (φ.flatten.flatMap varToks ++ φ.flatMap clauseToks),
     pser redHead,
     (0, φ.flatten.length + φ.length) ::
      (φ.flatten.flatMap (fun _ => [(1, 1), (0, 0)]) ++ φ.flatMap (fun _ => [(2, 1), (0, 0)])),
     ser redTarget) := by
  simp only [toX, red, pser_redBody, ser_redSource]

theorem varToks_polyTime :
    ComputableInPolyTime varToks (encPair encNat encBool) (encList encPTok) := by
  unfold varToks
  apply ComputableInPolyTime.cons'
  · fun_prop
  apply ComputableInPolyTime.cons'
  · fun_prop
  apply ComputableInPolyTime.cons'
  · fun_prop
  · exact ComputableInPolyTime.const _

theorem clauseToks_polyTime :
    ComputableInPolyTime clauseToks (encList (encPair encNat encBool)) (encList encPTok) := by
  unfold clauseToks
  apply ComputableInPolyTime.cons'
  · fun_prop
  · fun_prop

theorem toXred_polyTime : ComputableInPolyTime (fun φ => toX (red φ)) encC encX := by
  simp only [toX_red]
  have h1 : ComputableInPolyTime (fun φ : CNF ℕ => φ.flatten.length + φ.length) encC encNat := by
    fun_prop
  have h2 : ComputableInPolyTime (fun φ : CNF ℕ => φ.flatten.flatMap varToks) encC
      (encList encPTok) :=
    ComputableInPolyTime.flatMapWithInput (by fun_prop)
      (varToks_polyTime.comp (ComputableInPolyTime.snd _ _))
  have h3 : ComputableInPolyTime (fun φ : CNF ℕ => φ.flatMap clauseToks) encC
      (encList encPTok) :=
    ComputableInPolyTime.flatMapWithInput (by fun_prop)
      (clauseToks_polyTime.comp (ComputableInPolyTime.snd _ _))
  have h4 : ComputableInPolyTime (fun φ : CNF ℕ =>
      φ.flatten.flatMap (fun _ => [((1 : ℕ), (1 : ℕ)), (0, 0)]) ++
        φ.flatMap (fun _ => [((2 : ℕ), (1 : ℕ)), (0, 0)])) encC (encList encTTok) := by
    apply ComputableInPolyTime.listAppend'
    · exact ComputableInPolyTime.flatMapWithInput (by fun_prop) (ComputableInPolyTime.const _)
    · exact ComputableInPolyTime.flatMapWithInput (by fun_prop) (ComputableInPolyTime.const _)
  apply ComputableInPolyTime.prod
  · exact ComputableInPolyTime.cons' (by fun_prop) (ComputableInPolyTime.listAppend' h2 h3)
  apply ComputableInPolyTime.prod
  · exact ComputableInPolyTime.const _
  apply ComputableInPolyTime.prod
  · exact ComputableInPolyTime.cons' (by fun_prop) h4
  · exact ComputableInPolyTime.const _

theorem red_polyTime : ComputableInPolyTime red encCNF enc :=
  toXred_polyTime.of_enc_eq fun φ => enc_eq_encX (red φ)

theorem red_not_nil : red [[]] ∉ {i | IsYes i} := by
  simp only [Set.mem_ofPred_eq, red_isYes_iff]
  rintro ⟨τ, h⟩
  simp [CNF.evalOne] at h

theorem isYes_npHard : NPHard enc {i | IsYes i} := by
  refine OneInThreeSAT_npHard.trans ?_
  refine PolyTimeReducible.of_guard (red [[]]) OneInThreeSAT.computableInPolyTime_syntaxCheck
    red_polyTime red_not_nil fun φ => ?_
  rw [OneInThreeSAT.mem_iff_syntaxCheck]
  simp only [Set.mem_ofPred_eq, red_isYes_iff, OneSAT]

end Proof
