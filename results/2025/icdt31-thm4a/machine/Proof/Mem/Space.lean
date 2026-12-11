import Proof.Mem.Decide
import Proof.Mem.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.Reachability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain

/-! # The decider in polynomial space -/

namespace Proof.Mem
open Problem Turing.MultiTapeTM Cslib

variable (q : Query)

theorem ps_of_timeAndSpace {γ : Type} {encIn : γ ↪ List Bool} {f : γ → Bool}
    (h : ∃ t s, PolyBounded (fun x => (encIn x).length) s ∧ ComputableInTimeAndSpace f encIn encBool t s) :
    ComputableInPolySpace f encIn encBool := by
  obtain ⟨t, s, hs, hf⟩ := h
  exact .of_inSpace hs ⟨t, 1, hf.mono (fun _ => le_rfl) fun _ => by omega, fun _ => by simp⟩

theorem ps_and {γ : Type} {encIn : γ ↪ List Bool} {A B : γ → Bool}
    (hA : ComputableInPolySpace A encIn encBool) (hB : ComputableInPolySpace B encIn encBool) :
    ComputableInPolySpace (fun x => A x && B x) encIn encBool :=
  (ComputableInPolySpace.of_polyTime (f := fun p : Bool × Bool => p.1 && p.2) (by polytime)).comp
    (hA.prod hB)

theorem ps_or {γ : Type} {encIn : γ ↪ List Bool} {A B : γ → Bool}
    (hA : ComputableInPolySpace A encIn encBool) (hB : ComputableInPolySpace B encIn encBool) :
    ComputableInPolySpace (fun x => A x || B x) encIn encBool :=
  (ComputableInPolySpace.of_polyTime (f := fun p : Bool × Bool => p.1 || p.2)
    (encOut := encBool) (by polytime)).comp (hA.prod hB)

theorem ps_not {γ : Type} {encIn : γ ↪ List Bool} {A : γ → Bool}
    (hA : ComputableInPolySpace A encIn encBool) :
    ComputableInPolySpace (fun x => !A x) encIn encBool :=
  (ComputableInPolySpace.of_polyTime (f := fun b : Bool => !b) (encOut := encBool)
    (by polytime)).comp hA

instance : Inhabited Instance := ⟨⟨0, [], [], 0⟩⟩

abbrev encIW : Instance × List Bool ↪ List Bool := encPair Spec.enc encBits

theorem pt_part (k : ℕ) : ComputableInPolyTime (fun p : Instance × List Bool =>
    part (width q p.1) p.2 k) encIW encBits := by
  unfold part
  have hw := pt_width q (ComputableInPolyTime.fst Spec.enc encBits)
  have hx := ComputableInPolyTime.snd Spec.enc encBits
  have hd := ComputableInPolyTime.bitsDropWithInput hx
    (count := fun p : Instance × List Bool => k * width q p.1) (by polytime)
  have hr : ComputableInPolyTime (fun p : Instance × List Bool => List.replicate (width q p.1) false)
      encIW encBits := by polytime
  exact ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.bitsAppend hd hr) hw

theorem ps_savitch (k k' : ℕ) : ComputableInPolySpace (fun p : Instance × List Bool =>
    Reachability.savitch (edge q p.1) (width q p.1) (width q p.1) (part (width q p.1) p.2 k)
      (part (width q p.1) p.2 k')) encIW encBool := by
  apply ps_of_timeAndSpace
  have hI := ComputableInPolyTime.fst Spec.enc encBits
  have hw := pt_width q hI
  refine Reachability.exists_polyBounded_space_savitch (encP := Spec.enc) (pt_edge q)
    (hI.prod (hw.prod (hw.prod ((pt_part q k).prod (pt_part q k'))))) ?_ ?_
  all_goals exact fun _ => length_part _ _ _

theorem ps_lassoTest : ComputableInPolySpace (lassoTest q) encIW encBool := by
  have hI := ComputableInPolyTime.fst Spec.enc encBits
  have h0 := pt_part q 0
  have h1 := pt_part q 1
  have h2 := pt_part q 2
  have h3 := pt_part q 3
  have hc0 := pt_code q hI h0
  have hc1 := pt_code q hI h1
  have hL := pt_L q hI
  have he1 := (pt_edge q).comp (hI.prod (h0.prod h2))
  have he2 := (pt_edge q).comp (hI.prod (h1.prod h3))
  have hpt : ComputableInPolyTime (fun p : Instance × List Bool =>
      (code q p.1 (part (width q p.1) p.2 0) == 0 &&
        code q p.1 (part (width q p.1) p.2 1) == L q p.1 + 1 &&
        edge q p.1 (part (width q p.1) p.2 0) (part (width q p.1) p.2 2) &&
        edge q p.1 (part (width q p.1) p.2 1) (part (width q p.1) p.2 3))) encIW encBool := by
    polytime
  unfold lassoTest
  exact ps_and (.of_polyTime hpt) (ps_and (ps_and (ps_savitch q 2 0) (ps_savitch q 0 1))
    (ps_savitch q 3 1))

abbrev encSt : Instance × List Bool × Bool ↪ List Bool := encPair Spec.enc (encPair encBits encBool)

theorem ps_anyStep : ComputableInPolySpace (anyStep (lassoTest q)) encSt encSt := by
  unfold anyStep
  have hI := ComputableInPolyTime.fst Spec.enc (encPair encBits encBool)
  have hw := (ComputableInPolyTime.fst encBits encBool).comp
    (ComputableInPolyTime.snd Spec.enc (encPair encBits encBool))
  have hb := (ComputableInPolyTime.snd encBits encBool).comp
    (ComputableInPolyTime.snd Spec.enc (encPair encBits encBool))
  have hinc := ComputableInPolyTime.increment.comp hw
  have hP : ComputableInPolySpace (fun s : Instance × List Bool × Bool => lassoTest q (s.1, s.2.1))
      encSt encBool := (ps_lassoTest q).comp (.of_polyTime (hI.prod hw))
  have hor' : ComputableInPolySpace (fun s : Instance × List Bool × Bool =>
      s.2.2 || lassoTest q (s.1, s.2.1)) encSt encBool :=
    ps_or (A := fun s : Instance × List Bool × Bool => s.2.2) (.of_polyTime hb) hP
  exact (ComputableInPolySpace.of_polyTime hI).prod
    ((ComputableInPolySpace.of_polyTime hinc).prod hor')

theorem ps_lassoCheck : ComputableInPolySpace (lassoCheck q) Spec.enc encBool := by
  have hw := pt_width q ComputableInPolyTime.id'
  have hn : ComputableInPolyTime (fun I => 2 ^ (4 * width q I)) Spec.enc encNat :=
    ComputableInPolyTime.binary_two_pow.comp (by polytime)
  have hinit : ComputableInPolyTime (fun I : Instance => (I, List.replicate (4 * width q I) false, false))
      Spec.enc encSt := by polytime
  have hwb := (ComputableInPolySpace.of_polyTime hw).polyBounded_length
  have hB : PolyBounded (fun I => (Spec.enc I).length)
      (fun I => 2 * (Spec.enc I).length + 8 * (encUnary (width q I)).length + 3) :=
    (((PolyBounded.const 2).mul .self).add ((PolyBounded.const 8).mul hwb)).add (.const 3)
  have hit := ComputableInPolySpace.iterate hn (.of_polyTime hinit) (ps_anyStep q) hB (by
    intro I k _
    rw [anyStep_iterate]
    simp [encUnary_apply]
    omega)
  have := (ComputableInPolySpace.of_polyTime ((ComputableInPolyTime.snd encBits encBool).comp
    (ComputableInPolyTime.snd Spec.enc (encPair encBits encBool)))).comp hit
  exact this

theorem pt_isEDBb {γ : Type} {encIn : γ ↪ List Bool} {R : γ → ℕ}
    (hR : ComputableInPolyTime R encIn encNat) :
    ComputableInPolyTime (fun z => isEDBb q (R z)) encIn encBool := by
  unfold isEDBb
  have h1 := ComputableInPolyTime.anyConst (encIn := encIn) q.atoms
    (test := fun z a => decide (a.rel = R z)) fun a _ =>
      ComputableInPolyTime.decide_eq' (ComputableInPolyTime.const a.rel) hR
  have h2 := ComputableInPolyTime.anyConst (encIn := encIn) q.idb
    (test := fun z S => decide (S = R z)) fun S _ =>
      ComputableInPolyTime.decide_eq' (ComputableInPolyTime.const S) hR
  polytime

theorem pt_hasArityb {γ : Type} {encIn : γ ↪ List Bool} {R n : γ → ℕ}
    (hR : ComputableInPolyTime R encIn encNat) (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun z => hasArityb q (R z) (n z)) encIn encBool := by
  unfold hasArityb
  exact ComputableInPolyTime.anyConst q.atoms fun a _ => by
    have := ComputableInPolyTime.decide_eq' (ComputableInPolyTime.const a.rel) hR
    have := ComputableInPolyTime.decide_eq' (ComputableInPolyTime.const a.args.length) hn
    polytime

theorem pt_simpleOK : ComputableInPolyTime (simpleOK q) Spec.enc encBool := by
  unfold simpleOK
  have hid := ComputableInPolyTime.id' (encIn := Spec.enc)
  have hs := pt_slices
  have hd := pt_dom' hid
  have hlen : ComputableInPolyTime (fun I : Instance => ((I.slices.length : ℕ) : ℤ)) Spec.enc
      encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.unary_to_binary.comp (by polytime))
  have hlast := ComputableInPolyTime.intBin_sub' (ComputableInPolyTime.intBin_add' pt_start hlen)
    (ComputableInPolyTime.const (1 : ℤ) (encOut := encIntBin))
  have h3 := ComputableInPolyTime.intBin_le' pt_start pt_time
  have h4 := ComputableInPolyTime.intBin_le' pt_time hlast
  have h5 := pt_hasArityb q (R := fun _ : Instance => q.goal) (ComputableInPolyTime.const _)
    (by polytime : ComputableInPolyTime (fun I : Instance => I.tuple.length) Spec.enc encUnary)
  have hatom : ComputableInPolyTime (fun p : (Instance × List GroundAtom) × GroundAtom =>
      isEDBb q p.2.rel && hasArityb q p.2.rel p.2.args.length)
      (encPair (encPair Spec.enc (encList Spec.encAtom)) Spec.encAtom) encBool := by
    have hr := pt_atom_rel.comp
      (ComputableInPolyTime.snd (encPair Spec.enc (encList Spec.encAtom)) Spec.encAtom)
    have := pt_isEDBb q hr
    have := pt_hasArityb q hr ((ComputableInPolyTime.length_list encNat).comp
      (pt_atom_args.comp
        (ComputableInPolyTime.snd (encPair Spec.enc (encList Spec.encAtom)) Spec.encAtom)))
    polytime
  have hslice : ComputableInPolyTime (fun p : Instance × List GroundAtom =>
      p.2.all fun a => isEDBb q a.rel && hasArityb q a.rel a.args.length)
      (encPair Spec.enc (encList Spec.encAtom)) encBool :=
    ComputableInPolyTime.allWithInput (test := fun (p : Instance × List GroundAtom) a =>
      isEDBb q a.rel && hasArityb q a.rel a.args.length) (ComputableInPolyTime.snd _ _) hatom
  have h2 := ComputableInPolyTime.allWithInput (test := fun (I : Instance) (s : List GroundAtom) =>
      s.all fun a => isEDBb q a.rel && hasArityb q a.rel a.args.length) hs hslice
  have h6 : ComputableInPolyTime (fun I : Instance => I.tuple.all fun d => (dom I).contains d)
      Spec.enc encBool :=
    ComputableInPolyTime.allWithInput (test := fun (I : Instance) d => (dom I).contains d) pt_tuple
      (ComputableInPolyTime.contains ((pt_dom' hid).comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _))
  polytime

theorem ps_decider : ComputableInPolySpace (decider q) Spec.enc encBool := by
  unfold decider
  exact ps_and (.of_polyTime (pt_simpleOK q)) (ps_not (ps_lassoCheck q))

end Proof.Mem
