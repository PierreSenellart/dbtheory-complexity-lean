import Proof.Hard.Correct
import Proof.Mem.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! # The reduction in polynomial time -/

namespace Proof.Hard
open Problem Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM Proof.Mem

abbrev X := List (ℕ × ℕ) × CNF ℕ

theorem pt_inst_mk : ComputableInPolyTime
    (fun p : ℤ × List (List GroundAtom) × List ℕ × ℤ => (⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ : Instance))
    Spec.encTuple Spec.enc :=
  ComputableInPolyTime.of_eq fun _ => rfl

section
variable {γ : Type} {encIn : γ ↪ List Bool}

theorem pt_mkAtom (R : ℕ) {args : γ → List ℕ} (h : ComputableInPolyTime args encIn (encList encNat)) :
    ComputableInPolyTime (fun z => (⟨R, args z⟩ : GroundAtom)) encIn Spec.encAtom :=
  pt_atom_mk.comp ((ComputableInPolyTime.const R).prod h)

theorem pt_mkAtom' {R : γ → ℕ} {args : γ → List ℕ} (hR : ComputableInPolyTime R encIn encNat)
    (h : ComputableInPolyTime args encIn (encList encNat)) :
    ComputableInPolyTime (fun z => (⟨R z, args z⟩ : GroundAtom)) encIn Spec.encAtom :=
  pt_atom_mk.comp (hR.prod h)

theorem pt_u2b {n : γ → ℕ} (h : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime n encIn encNat := ComputableInPolyTime.unary_to_binary.comp h

end

theorem pt_ps : ComputableInPolyTime (fun x : X => x.1) encPrenexCNF (encList (encPair encNat encNat)) :=
  ComputableInPolyTime.fst _ _

theorem pt_psi : ComputableInPolyTime (fun x : X => x.2) encPrenexCNF encCNF :=
  ComputableInPolyTime.snd _ _

theorem pt_vs : ComputableInPolyTime (fun x : X => vs x.1) encPrenexCNF (encList encNat) := by
  unfold vs QBF.roundVars
  have := pt_ps
  polytime

theorem pt_NN : ComputableInPolyTime (fun x : X => NN x.1) encPrenexCNF encUnary := by
  unfold NN
  have := pt_ps
  polytime

abbrev encLit : (ℕ × Bool) ↪ List Bool := encPair encNat encBool
abbrev encCl : Clause ℕ ↪ List Bool := encList encLit

theorem pt_closedb : ComputableInPolyTime (fun x : X => closedb x.1 x.2) encPrenexCNF encBool := by
  unfold closedb
  have hin : ComputableInPolyTime (fun q : (X × Clause ℕ) × (ℕ × Bool) => (vs q.1.1.1).contains q.2.1)
      (encPair (encPair encPrenexCNF encCl) encLit) encBool :=
    ComputableInPolyTime.contains (pt_vs.comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst _ _))) ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hc : ComputableInPolyTime (fun p : X × Clause ℕ => p.2.all fun l => (vs p.1.1).contains l.1)
      (encPair encPrenexCNF encCl) encBool :=
    ComputableInPolyTime.allWithInput (test := fun (p : X × Clause ℕ) l => (vs p.1.1).contains l.1)
      (ComputableInPolyTime.snd _ _) hin
  exact ComputableInPolyTime.allWithInput (test := fun (x : X) (c : Clause ℕ) =>
    c.all fun l => (vs x.1).contains l.1) pt_psi hc

section Parts
open ComputableInPolyTime

abbrev encXU : X × ℕ ↪ List Bool := encPair encPrenexCNF encUnary

theorem pt_j3 (f : ℕ → ℕ) (hf : ComputableInPolyTime f encUnary encUnary) :
    ComputableInPolyTime (fun p : X × ℕ => f p.2) encXU encNat :=
  pt_u2b (hf.comp (snd _ _))

theorem pt_part1 : ComputableInPolyTime (fun x : X =>
    (List.range (NN x.1)).map (fun j => (⟨rBit, [3 * (j + 1)]⟩ : GroundAtom)))
    encPrenexCNF (encList Spec.encAtom) := by
  have h := pt_mkAtom (encIn := encXU) rBit (args := fun p : X × ℕ => [3 * (p.2 + 1)])
    (by have := pt_j3 (fun j => 3 * (j + 1)) (by polytime); polytime)
  exact mapWithInput (f := fun (_ : X) j => (⟨rBit, [3 * (j + 1)]⟩ : GroundAtom))
    (by have := pt_NN; polytime) h

theorem pt_part2 : ComputableInPolyTime (fun x : X =>
    (List.range (NN x.1)).map (fun j => (⟨rSucc, [3 * j, 3 * (j + 1)]⟩ : GroundAtom)))
    encPrenexCNF (encList Spec.encAtom) := by
  have h := pt_mkAtom (encIn := encXU) rSucc (args := fun p : X × ℕ => [3 * p.2, 3 * (p.2 + 1)])
    (by have := pt_j3 (fun j => 3 * (j + 1)) (by polytime)
        have := pt_j3 (fun j => 3 * j) (by polytime); polytime)
  exact mapWithInput (f := fun (_ : X) j => (⟨rSucc, [3 * j, 3 * (j + 1)]⟩ : GroundAtom))
    (by have := pt_NN; polytime) h

theorem pt_part3 : ComputableInPolyTime (fun x : X =>
    ([⟨rLast, [3 * NN x.1]⟩, ⟨rRoot, [0]⟩] : List GroundAtom)) encPrenexCNF (encList Spec.encAtom) := by
  have h1 := pt_mkAtom (encIn := encPrenexCNF) rLast (args := fun x : X => [3 * NN x.1])
    (by have := pt_u2b (show ComputableInPolyTime (fun x : X => 3 * NN x.1) encPrenexCNF encUnary by
          have := pt_NN; polytime); polytime)
  have h2 := pt_mkAtom (encIn := encPrenexCNF) rRoot (args := fun _ : X => [0]) (by polytime)
  polytime

theorem pt_part4 : ComputableInPolyTime (fun x : X =>
    (List.range (NN x.1)).map (fun j => (⟨if j % 2 = 0 then rQEx else rQAll, [3 * j]⟩ : GroundAtom)))
    encPrenexCNF (encList Spec.encAtom) := by
  have hmod : ComputableInPolyTime (fun p : X × ℕ => decide (p.2 % 2 = 0)) encXU encBool := by
    have := unary_mod' (input := encXU) (left := fun p : X × ℕ => p.2) (right := fun _ => 2)
      (snd encPrenexCNF encUnary) (const 2)
    exact decide_eq' this (const 0)
  have hR : ComputableInPolyTime (fun p : X × ℕ => if p.2 % 2 = 0 then rQEx else rQAll) encXU encNat := by
    exact ite_decide (condition := fun p : X × ℕ => p.2 % 2 = 0) hmod (const (encIn := encXU) rQEx)
      (const rQAll)
  have h := pt_mkAtom' (encIn := encXU) hR (args := fun p : X × ℕ => [3 * p.2])
    (by have := pt_j3 (fun j => 3 * j) (by polytime); polytime)
  exact mapWithInput (f := fun (_ : X) j =>
    (⟨if j % 2 = 0 then rQEx else rQAll, [3 * j]⟩ : GroundAtom)) (by have := pt_NN; polytime) h

theorem pt_len : ComputableInPolyTime (fun x : X => x.2.length) encPrenexCNF encUnary := by
  have := pt_psi; polytime

theorem pt_part6 : ComputableInPolyTime (fun x : X =>
    (List.range x.2.length).map (fun i => (⟨rCNext, [3 * i + 1, 3 * (i + 1) + 1]⟩ : GroundAtom)))
    encPrenexCNF (encList Spec.encAtom) := by
  have h := pt_mkAtom (encIn := encXU) rCNext
    (args := fun p : X × ℕ => [3 * p.2 + 1, 3 * (p.2 + 1) + 1])
    (by have := pt_j3 (fun j => 3 * j + 1) (by polytime)
        have := pt_j3 (fun j => 3 * (j + 1) + 1) (by polytime); polytime)
  exact mapWithInput (f := fun (_ : X) i => (⟨rCNext, [3 * i + 1, 3 * (i + 1) + 1]⟩ : GroundAtom))
    (by have := pt_len; polytime) h

theorem pt_part57 : ComputableInPolyTime (fun x : X =>
    (([⟨rCStart, [1]⟩] : List GroundAtom), ([⟨rCLast, [3 * x.2.length + 1]⟩] : List GroundAtom)))
    encPrenexCNF (encPair (encList Spec.encAtom) (encList Spec.encAtom)) := by
  have h1 := pt_mkAtom (encIn := encPrenexCNF) rCStart (args := fun _ : X => [1]) (by polytime)
  have h2 := pt_mkAtom (encIn := encPrenexCNF) rCLast (args := fun x : X => [3 * x.2.length + 1])
    (by have := pt_u2b (show ComputableInPolyTime (fun x : X => 3 * x.2.length + 1) encPrenexCNF
          encUnary by have := pt_len; polytime); polytime)
  polytime

abbrev encCI : Clause ℕ × ℕ ↪ List Bool := encPair encCl encUnary

theorem pt_litAtoms : ComputableInPolyTime (fun p : X × (Clause ℕ × ℕ) => litAtoms p.2)
    (encPair encPrenexCNF encCI) (encList Spec.encAtom) := by
  unfold litAtoms
  have hR : ComputableInPolyTime (fun q : (X × (Clause ℕ × ℕ)) × (ℕ × Bool) =>
      if q.2.2 then rPos else rNeg) (encPair (encPair encPrenexCNF encCI) encLit) encNat := by
    have hb := (snd encNat encBool).comp (snd (encPair encPrenexCNF encCI) encLit)
    exact ite_decide (condition := fun q : (X × (Clause ℕ × ℕ)) × (ℕ × Bool) => q.2.2 = true)
      (by simpa [Function.comp_def] using hb) (const rPos) (const rNeg)
  have hi : ComputableInPolyTime (fun q : (X × (Clause ℕ × ℕ)) × (ℕ × Bool) => 3 * (q.1.2.2 + 1) + 1)
      (encPair (encPair encPrenexCNF encCI) encLit) encNat := by
    have h0 := (snd encCl encUnary).comp ((snd encPrenexCNF encCI).comp
      (fst (encPair encPrenexCNF encCI) encLit))
    exact pt_u2b (by polytime)
  have hv : ComputableInPolyTime (fun q : (X × (Clause ℕ × ℕ)) × (ℕ × Bool) => 3 * q.2.1 + 2)
      (encPair (encPair encPrenexCNF encCI) encLit) encNat := by
    have h0 := (fst encNat encBool).comp (snd (encPair encPrenexCNF encCI) encLit)
    have := binary_mul.comp ((const (encIn := encPair (encPair encPrenexCNF encCI) encLit) 3).prod h0)
    exact binary_add' this (const 2)
  have h := pt_mkAtom' hR (args := fun q : (X × (Clause ℕ × ℕ)) × (ℕ × Bool) =>
    [3 * (q.1.2.2 + 1) + 1, 3 * q.2.1 + 2]) (by polytime)
  exact mapWithInput (f := fun (p : X × (Clause ℕ × ℕ)) (l : ℕ × Bool) =>
    (⟨if l.2 then rPos else rNeg, [3 * (p.2.2 + 1) + 1, 3 * l.1 + 2]⟩ : GroundAtom))
    ((fst encCl encUnary).comp (snd encPrenexCNF encCI)) h

theorem pt_part8 : ComputableInPolyTime (fun x : X => x.2.zipIdx.flatMap litAtoms)
    encPrenexCNF (encList Spec.encAtom) := by
  have hz : ComputableInPolyTime (fun x : X => x.2.zipIdx) encPrenexCNF (encList encCI) :=
    (zipIdx encCl).comp pt_psi
  exact flatMapWithInput (f := fun (_ : X) ci => litAtoms ci) hz pt_litAtoms

theorem pt_lastOcc : ComputableInPolyTime (fun p : X × ℕ => lastOcc p.1.1 p.2) encXU encBool := by
  unfold lastOcc
  have hv := pt_vs.comp (fst encPrenexCNF encUnary)
  have hd := listDropWithInput (list := fun p : X × ℕ => vs p.1.1) (count := fun p => p.2 + 1) hv
    (by polytime)
  have hg := listGetDWithInput (list := fun p : X × ℕ => vs p.1.1) (index := fun p => p.2) hv
    (snd _ _) 0
  have := contains hd hg
  polytime

theorem pt_part9 : ComputableInPolyTime (fun x : X =>
    ((List.range (NN x.1)).filter (lastOcc x.1)).map
      (fun j => (⟨rVar, [3 * (j + 1), 3 * (vs x.1).getD j 0 + 2]⟩ : GroundAtom)))
    encPrenexCNF (encList Spec.encAtom) := by
  have hf : ComputableInPolyTime (fun x : X => (List.range (NN x.1)).filter (lastOcc x.1))
      encPrenexCNF (encList encUnary) :=
    filterWithInput (test := fun (x : X) j => lastOcc x.1 j) (by have := pt_NN; polytime) pt_lastOcc
  have hv := pt_vs.comp (fst encPrenexCNF encUnary)
  have hg := listGetDWithInput (list := fun p : X × ℕ => vs p.1.1) (index := fun p => p.2) hv
    (snd _ _) 0
  have hg3 := binary_add' (binary_mul.comp ((const (encIn := encXU) 3).prod hg)) (const 2)
  have h := pt_mkAtom (encIn := encXU) rVar
    (args := fun p : X × ℕ => [3 * (p.2 + 1), 3 * (vs p.1.1).getD p.2 0 + 2])
    (by have := pt_j3 (fun j => 3 * (j + 1)) (by polytime); polytime)
  exact mapWithInput (f := fun (x : X) j =>
    (⟨rVar, [3 * (j + 1), 3 * (vs x.1).getD j 0 + 2]⟩ : GroundAtom)) hf h

theorem pt_app {A B : X → List GroundAtom}
    (hA : ComputableInPolyTime A encPrenexCNF (encList Spec.encAtom))
    (hB : ComputableInPolyTime B encPrenexCNF (encList Spec.encAtom)) :
    ComputableInPolyTime (fun x => A x ++ B x) encPrenexCNF (encList Spec.encAtom) :=
  (listAppend Spec.encAtom).comp (hA.prod hB)

theorem pt_facts : ComputableInPolyTime (fun x : X => facts x.1 x.2) encPrenexCNF
    (encList Spec.encAtom) := by
  unfold facts
  have h5 := (fst _ _).comp pt_part57
  have h7 := (snd _ _).comp pt_part57
  simp only [Function.comp_def] at h5 h7
  exact pt_app (pt_app (pt_app (pt_app (pt_app (pt_app (pt_app (pt_app pt_part1 pt_part2) pt_part3)
    pt_part4) h5) pt_part6) h7) pt_part8) pt_part9

theorem pt_inst : ComputableInPolyTime (fun x : X => inst x.1 x.2) encPrenexCNF Spec.enc := by
  have hf := pt_facts
  have : ComputableInPolyTime (fun x : X =>
      ((0 : ℤ), [facts x.1 x.2, ([] : List GroundAtom)], ([] : List ℕ), (0 : ℤ)))
      encPrenexCNF Spec.encTuple := by polytime
  exact pt_inst_mk.comp this

theorem pt_reduce : ComputableInPolyTime reduce encPrenexCNF Spec.enc := by
  unfold reduce
  exact ite_decide (condition := fun x : X => closedb x.1 x.2 = true) (by simpa using pt_closedb)
    pt_inst (const noInst)

end Parts

end Proof.Hard
