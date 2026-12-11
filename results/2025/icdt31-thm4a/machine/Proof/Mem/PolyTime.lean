import Proof.Mem.Defs
import Spec
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends

/-! # The edge test in polynomial time -/

namespace Proof.Mem
open Problem Turing.MultiTapeTM

section Encodings

theorem pt_atom_fields : ComputableInPolyTime (fun a : GroundAtom => (a.rel, a.args))
    Spec.encAtom (encPair encNat (encList encNat)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop] theorem pt_atom_args : ComputableInPolyTime GroundAtom.args
    Spec.encAtom (encList encNat) :=
  (ComputableInPolyTime.snd encNat (encList encNat)).comp pt_atom_fields

@[fun_prop] theorem pt_atom_rel : ComputableInPolyTime GroundAtom.rel Spec.encAtom encNat :=
  (ComputableInPolyTime.fst encNat (encList encNat)).comp pt_atom_fields

theorem pt_atom_mk : ComputableInPolyTime (fun p : ℕ × List ℕ => (⟨p.1, p.2⟩ : GroundAtom))
    (encPair encNat (encList encNat)) Spec.encAtom :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem pt_inst_fields : ComputableInPolyTime Spec.toTuple Spec.enc Spec.encTuple :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop] theorem pt_start : ComputableInPolyTime Instance.start Spec.enc encIntBin :=
  (ComputableInPolyTime.fst _ _).comp pt_inst_fields

@[fun_prop] theorem pt_slices :
    ComputableInPolyTime Instance.slices Spec.enc (encList (encList Spec.encAtom)) :=
  ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp pt_inst_fields

@[fun_prop] theorem pt_tuple : ComputableInPolyTime Instance.tuple Spec.enc (encList encNat) :=
  (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp
    (ComputableInPolyTime.snd _ _)).comp pt_inst_fields

@[fun_prop] theorem pt_time : ComputableInPolyTime Instance.time Spec.enc encIntBin :=
  (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)).comp
    (ComputableInPolyTime.snd _ _)).comp pt_inst_fields

/-- Unary to binary. -/
theorem pt_unary_nat : ComputableInPolyTime (fun n : ℕ => n) encUnary encNat := by
  have h : ComputableInPolyTime (fun n : ℕ => (List.replicate n 1).sum) encUnary encNat := by
    have := ComputableInPolyTime.binary_sum.comp
      (ComputableInPolyTime.replicate (count := fun n : ℕ => n) (value := fun _ => 1) (encA := encNat)
        ComputableInPolyTime.id' (ComputableInPolyTime.const 1))
    exact this
  convert h using 1; funext n; simp

end Encodings

variable (q : Query)

theorem pt_dom : ComputableInPolyTime (dom) Spec.enc (encList encNat) := by
  unfold dom; polytime

theorem pt_tuples (k : ℕ) : ComputableInPolyTime (fun D => tuples D k) (encList encNat)
    (encList (encList encNat)) := by
  induction k with
  | zero => unfold tuples; polytime
  | succ k ih => unfold tuples; polytime

theorem pt_GA : ComputableInPolyTime (GA q) Spec.enc (encList (encPair encNat (encList encNat))) := by
  unfold GA
  have := pt_dom
  have := pt_tuples
  polytime


section Comp

variable {γ : Type} {encIn : γ ↪ List Bool}

@[fun_prop] theorem pt_GA' {I : γ → Instance} (hI : ComputableInPolyTime I encIn Spec.enc) :
    ComputableInPolyTime (fun z => GA q (I z)) encIn (encList (encPair encNat (encList encNat))) :=
  (pt_GA q).comp hI

@[fun_prop] theorem pt_dom' {I : γ → Instance} (hI : ComputableInPolyTime I encIn Spec.enc) :
    ComputableInPolyTime (fun z => dom (I z)) encIn (encList encNat) :=
  pt_dom.comp hI

@[fun_prop] theorem pt_m {I : γ → Instance} (hI : ComputableInPolyTime I encIn Spec.enc) :
    ComputableInPolyTime (fun z => m q (I z)) encIn encUnary := by
  unfold m; polytime

@[fun_prop] theorem pt_L {I : γ → Instance} (hI : ComputableInPolyTime I encIn Spec.enc) :
    ComputableInPolyTime (fun z => L q (I z)) encIn encUnary := by
  unfold L; polytime

@[fun_prop] theorem pt_C {I : γ → Instance} (hI : ComputableInPolyTime I encIn Spec.enc) :
    ComputableInPolyTime (fun z => C q (I z)) encIn encUnary := by
  unfold C; polytime

@[fun_prop] theorem pt_width {I : γ → Instance} (hI : ComputableInPolyTime I encIn Spec.enc) :
    ComputableInPolyTime (fun z => width q (I z)) encIn encUnary := by
  unfold width; polytime

@[fun_prop] theorem pt_code {I : γ → Instance} {u : γ → List Bool}
    (hI : ComputableInPolyTime I encIn Spec.enc) (hu : ComputableInPolyTime u encIn encBits) :
    ComputableInPolyTime (fun z => code q (I z) (u z)) encIn encUnary := by
  unfold code; polytime

@[fun_prop] theorem pt_bit {I : γ → Instance} {u : γ → List Bool} {b x : γ → ℕ}
    (hI : ComputableInPolyTime I encIn Spec.enc) (hu : ComputableInPolyTime u encIn encBits)
    (hb : ComputableInPolyTime b encIn encUnary) (hx : ComputableInPolyTime x encIn encUnary) :
    ComputableInPolyTime (fun z => bit q (I z) (u z) (b z) (x z)) encIn encBool := by
  unfold bit
  have := pt_C q hI
  have := pt_m q hI
  exact ComputableInPolyTime.bitsGetDWithInput hu (by polytime) false

@[fun_prop] theorem pt_atomBit {I : γ → Instance} {u : γ → List Bool} {b : γ → ℕ}
    {a : γ → ℕ × List ℕ}
    (hI : ComputableInPolyTime I encIn Spec.enc) (hu : ComputableInPolyTime u encIn encBits)
    (hb : ComputableInPolyTime b encIn encUnary)
    (ha : ComputableInPolyTime a encIn (encPair encNat (encList encNat))) :
    ComputableInPolyTime (fun z => atomBit q (I z) (u z) (b z) (a z)) encIn encBool := by
  unfold atomBit
  have := pt_GA' q hI
  have hidx : ComputableInPolyTime (fun z => (GA q (I z)).idxOf (a z)) encIn encUnary := by
    convert ComputableInPolyTime.idxOfWithInput this ha using 3
    exact lawful_beq_subsingleton _ _
  have := pt_bit q hI hu hb hidx
  polytime

@[fun_prop] theorem pt_edbEval (lo hi : ℕ) {I : γ → Instance} {i : γ → ℕ}
    {a : γ → ℕ × List ℕ}
    (hI : ComputableInPolyTime I encIn Spec.enc) (hi' : ComputableInPolyTime i encIn encUnary)
    (ha : ComputableInPolyTime a encIn (encPair encNat (encList encNat))) :
    ComputableInPolyTime (fun z => edbEval q (I z) (i z) lo hi (a z)) encIn encBool := by
  unfold edbEval
  have hs : ComputableInPolyTime (fun z => (I z).slices) encIn (encList (encList Spec.encAtom)) :=
    pt_slices.comp hI
  have hga : ComputableInPolyTime (fun p : γ × ℕ => (⟨(a p.1).1, (a p.1).2⟩ : GroundAtom))
      (encPair encIn encUnary) Spec.encAtom :=
    pt_atom_mk.comp (ha.comp (ComputableInPolyTime.fst _ _))
  have hsl : ComputableInPolyTime (fun p : γ × ℕ => (I p.1).slices.getD p.2 [])
      (encPair encIn encUnary) (encList Spec.encAtom) :=
    ComputableInPolyTime.listGetDWithInput (hs.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _) []
  have hc : ComputableInPolyTime
      (fun p : γ × ℕ => ((I p.1).slices.getD p.2 []).contains ⟨(a p.1).1, (a p.1).2⟩)
      (encPair encIn encUnary) encBool := by
    convert ComputableInPolyTime.contains hsl hga using 3 <;> exact lawful_beq_subsingleton _ _
  apply ComputableInPolyTime.anyWithInput (by polytime)
  polytime

@[fun_prop] theorem pt_idbEval (lo hi : ℕ) {I : γ → Instance} {u : γ → List Bool}
    {a : γ → ℕ × List ℕ}
    (hI : ComputableInPolyTime I encIn Spec.enc) (hu : ComputableInPolyTime u encIn encBits)
    (ha : ComputableInPolyTime a encIn (encPair encNat (encList encNat))) :
    ComputableInPolyTime (fun z => idbEval q (I z) (u z) lo hi (a z)) encIn encBool := by
  unfold idbEval
  exact ComputableInPolyTime.anyConst _ fun d _ =>
    pt_atomBit q hI hu (ComputableInPolyTime.const _) ha

/-- The argument tuple of an atom under the assignment read from a tuple. -/
theorem pt_args (vs args : List ℕ) {tup : γ → List ℕ}
    (ht : ComputableInPolyTime tup encIn (encList encNat)) :
    ComputableInPolyTime (fun z => args.map (asg vs (tup z))) encIn (encList encNat) := by
  unfold asg
  exact ComputableInPolyTime.mapConst args fun x _ =>
    ComputableInPolyTime.listGetDWithInput ht (ComputableInPolyTime.const _) 0

theorem pt_litEval (lit : Literal) (vs : List ℕ) {I : γ → Instance} {u : γ → List Bool}
    {i : γ → ℕ} {tup : γ → List ℕ}
    (hI : ComputableInPolyTime I encIn Spec.enc) (hu : ComputableInPolyTime u encIn encBits)
    (hi' : ComputableInPolyTime i encIn encUnary)
    (ht : ComputableInPolyTime tup encIn (encList encNat)) :
    ComputableInPolyTime (fun z => litEval q (I z) (u z) (i z) lit (asg vs (tup z))) encIn
      encBool := by
  unfold litEval
  have ha : ComputableInPolyTime (fun z => (lit.atom.rel, lit.atom.args.map (asg vs (tup z))))
      encIn (encPair encNat (encList encNat)) :=
    (ComputableInPolyTime.const _).prod (pt_args vs _ ht)
  by_cases h : lit.atom.rel ∈ q.idb
  · simp only [h, if_true]
    exact pt_idbEval q _ _ hI hu ha
  · simp only [h, if_false]
    exact pt_edbEval q _ _ hI hi' ha

theorem pt_ruleOK (r : Rule) {I : γ → Instance} {u : γ → List Bool} {i : γ → ℕ}
    (hI : ComputableInPolyTime I encIn Spec.enc) (hu : ComputableInPolyTime u encIn encBits)
    (hi' : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun z => ruleOK q (I z) (u z) (i z) r) encIn encBool := by
  unfold ruleOK
  have hl : ComputableInPolyTime (fun z => tuples (dom (I z)) r.vars.dedup.length) encIn
      (encList (encList encNat)) := (pt_tuples _).comp (pt_dom.comp hI)
  apply ComputableInPolyTime.allWithInput hl
  have hI' := hI.comp (ComputableInPolyTime.fst encIn (encList encNat))
  have hu' := hu.comp (ComputableInPolyTime.fst encIn (encList encNat))
  have hi'' := hi'.comp (ComputableInPolyTime.fst encIn (encList encNat))
  have ht := ComputableInPolyTime.snd encIn (encList encNat)
  have hbody : ComputableInPolyTime (fun p : γ × List ℕ =>
      r.body.all fun lit => litEval q (I p.1) (u p.1) (i p.1) lit (asg r.vars.dedup p.2))
      (encPair encIn (encList encNat)) encBool :=
    ComputableInPolyTime.allConst _ fun lit _ => pt_litEval q lit _ hI' hu' hi'' ht
  have hhead := pt_atomBit q hI' hu' (ComputableInPolyTime.const (K q + 1))
    ((ComputableInPolyTime.const r.head.rel).prod (pt_args r.vars.dedup r.head.args ht))
  polytime

theorem pt_rulesOK {I : γ → Instance} {u : γ → List Bool} {i : γ → ℕ}
    (hI : ComputableInPolyTime I encIn Spec.enc) (hu : ComputableInPolyTime u encIn encBits)
    (hi' : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun z => rulesOK q (I z) (u z) (i z)) encIn encBool := by
  unfold rulesOK
  exact ComputableInPolyTime.allConst _ fun r _ => pt_ruleOK q r hI hu hi'

theorem pt_goalCode {I : γ → Instance} (hI : ComputableInPolyTime I encIn Spec.enc) :
    ComputableInPolyTime (fun z => goalCode q (I z)) encIn encUnary := by
  unfold goalCode
  have hs := pt_slices.comp hI
  have hst := pt_start.comp (hI.comp (ComputableInPolyTime.fst encIn encUnary))
  have htm := pt_time.comp (hI.comp (ComputableInPolyTime.fst encIn encUnary))
  have hj : ComputableInPolyTime (fun p : γ × ℕ => ((p.2 : ℕ) : ℤ)) (encPair encIn encUnary)
      encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
  have hadd := ComputableInPolyTime.intBin_add' hst hj
  have htest : ComputableInPolyTime (fun p : γ × ℕ => decide ((I p.1).start + (p.2 : ℤ) = (I p.1).time))
      (encPair encIn encUnary) encBool := ComputableInPolyTime.decide_eq' hadd htm
  have hfind := ComputableInPolyTime.findIdxWithInput
    (xs := fun z => List.range (I z).slices.length)
    (pred := fun z (j : ℕ) => decide ((I z).start + (j : ℤ) = (I z).time)) (by polytime) htest
  polytime

theorem pt_goalOK {I : γ → Instance} {u : γ → List Bool} {i : γ → ℕ}
    (hI : ComputableInPolyTime I encIn Spec.enc) (hu : ComputableInPolyTime u encIn encBits)
    (hi' : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun z => goalOK q (I z) (u z) (i z)) encIn encBool := by
  unfold goalOK
  have := pt_goalCode q hI
  have := pt_atomBit q hI hu (ComputableInPolyTime.const (K q + 1))
    ((ComputableInPolyTime.const q.goal).prod (pt_tuple.comp hI))
  polytime

theorem pt_codeOK {I : γ → Instance} {i i' : γ → ℕ}
    (hI : ComputableInPolyTime I encIn Spec.enc) (hi' : ComputableInPolyTime i encIn encUnary)
    (hi'' : ComputableInPolyTime i' encIn encUnary) :
    ComputableInPolyTime (fun z => codeOK q (I z) (i z) (i' z)) encIn encBool := by
  unfold codeOK
  have := pt_L q hI
  polytime

theorem pt_overlapOK {I : γ → Instance} {u v : γ → List Bool}
    (hI : ComputableInPolyTime I encIn Spec.enc) (hu : ComputableInPolyTime u encIn encBits)
    (hv : ComputableInPolyTime v encIn encBits) :
    ComputableInPolyTime (fun z => overlapOK q (I z) (u z) (v z)) encIn encBool := by
  unfold overlapOK
  have := pt_m q hI
  have := pt_C q hI
  apply ComputableInPolyTime.allWithInput (by polytime)
  have hC := (pt_C q hI).comp (ComputableInPolyTime.fst encIn encUnary)
  have hm := (pt_m q hI).comp (ComputableInPolyTime.fst encIn encUnary)
  have hu' := hu.comp (ComputableInPolyTime.fst encIn encUnary)
  have hv' := hv.comp (ComputableInPolyTime.fst encIn encUnary)
  have hp := ComputableInPolyTime.snd encIn encUnary
  have h1 := ComputableInPolyTime.bitsGetDWithInput hv' (by polytime) false
    (index := fun p : γ × ℕ => C q (I p.1) + m q (I p.1) + p.2)
  have h2 := ComputableInPolyTime.bitsGetDWithInput hu' (by polytime) false
    (index := fun p : γ × ℕ => C q (I p.1) + 2 * m q (I p.1) + p.2)
  polytime

theorem pt_summaryOK {I : γ → Instance} {u v : γ → List Bool}
    (hI : ComputableInPolyTime I encIn Spec.enc) (hu : ComputableInPolyTime u encIn encBits)
    (hv : ComputableInPolyTime v encIn encBits) :
    ComputableInPolyTime (fun z => summaryOK q (I z) (u z) (v z)) encIn encBool := by
  unfold summaryOK
  apply ComputableInPolyTime.allWithInput (pt_m q hI |> fun h => by polytime)
  have hI' := hI.comp (ComputableInPolyTime.fst encIn encUnary)
  have hu' := hu.comp (ComputableInPolyTime.fst encIn encUnary)
  have hv' := hv.comp (ComputableInPolyTime.fst encIn encUnary)
  have hp := ComputableInPolyTime.snd encIn encUnary
  have b1 := pt_bit q hI' hu' (ComputableInPolyTime.const 0) hp
  have b2 := pt_bit q hI' hu' (ComputableInPolyTime.const 1) hp
  have b3 := pt_bit q hI' hv' (ComputableInPolyTime.const 0) hp
  have b4 := pt_bit q hI' hv' (ComputableInPolyTime.const (2 * K q + 1)) hp
  have b5 := pt_bit q hI' hv' (ComputableInPolyTime.const (2 * K q + 2)) hp
  have b6 := pt_bit q hI' hu' (ComputableInPolyTime.const (2 * K q + 2)) hp
  polytime

theorem pt_edge : ComputableInPolyTime (fun p : Instance × List Bool × List Bool =>
    edge q p.1 p.2.1 p.2.2) (encPair Spec.enc (encPair encBits encBits)) encBool := by
  unfold edge
  have hI := ComputableInPolyTime.fst Spec.enc (encPair encBits encBits)
  have hu := (ComputableInPolyTime.fst encBits encBits).comp
    (ComputableInPolyTime.snd Spec.enc (encPair encBits encBits))
  have hv := (ComputableInPolyTime.snd encBits encBits).comp
    (ComputableInPolyTime.snd Spec.enc (encPair encBits encBits))
  have hcu := pt_code q hI hu
  have hcv := pt_code q hI hv
  have := pt_codeOK q hI hcu hcv
  have := pt_overlapOK q hI hu hv
  have := pt_summaryOK q hI hu hv
  have := pt_rulesOK q hI hu hcu
  have := pt_goalOK q hI hu hcu
  polytime

end Comp

end Proof.Mem
