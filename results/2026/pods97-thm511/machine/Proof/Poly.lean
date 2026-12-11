import Spec
import Proof.Defs
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-! # The reduction is polynomial-time -/

open Turing.MultiTapeTM Cslib.Logic.PL Cslib.Complexity

namespace Reduction.Raw

abbrev RTerm := Bool × ℕ
abbrev RAtom := ℕ × List RTerm
abbrev RRule := RAtom × List RAtom
abbrev RInst := List RRule × ℕ

def eT : RTerm ↪ List Bool := encPair encBool encNat
def eA : RAtom ↪ List Bool := encPair encNat (encList eT)
def eR : RRule ↪ List Bool := encPair eA (encList eA)
def eI : RInst ↪ List Bool := encPair (encList eR) encNat

def clauseAtom (j : ℕ) (c : Clause ℕ) : RAtom := (j + 3, c.map fun l => (false, l.1))

def litHead (c : Clause ℕ) (l : Literal ℕ) : List RTerm :=
  c.map fun l' => if l' = l then (true, if l.2 then 1 else 0) else (false, l'.1)

def litRule (j : ℕ) (c : Clause ℕ) (l : Literal ℕ) : RRule :=
  ((j + 3, litHead c l), (litHead c l).map fun t => (0, [t]))

def clauseRules (j : ℕ) (c : Clause ℕ) : List RRule :=
  (clauseAtom j c, [clauseAtom j c]) :: c.map (litRule j c)

def bRule (c : ℕ) : RRule := ((0, [(true, c)]), [(1, [])])

def qRule (φ : CNF ℕ) : RRule := ((2, φ.vars.map fun v => (false, v)),
      (0, [(true, 0)]) :: φ.zipIdx.map fun p => clauseAtom p.2 p.1)

def rest (φ : CNF ℕ) : List RRule := φ.zipIdx.flatMap (fun p => clauseRules p.2 p.1)

def rawReduce (φ : CNF ℕ) : RInst := ([bRule 0, bRule 1, qRule φ] ++ rest φ, 2)

theorem litHead_poly : ComputableInPolyTime (fun p : Clause ℕ × Literal ℕ => litHead p.1 p.2)
    (encPair (encList (encPair encNat encBool)) (encPair encNat encBool)) (encList eT) := by
  unfold litHead eT
  fun_prop

theorem litRule_poly : ComputableInPolyTime
    (fun p : (Clause ℕ × ℕ) × Literal ℕ => litRule p.1.2 p.1.1 p.2)
    (encPair (encPair (encList (encPair encNat encBool)) encUnary) (encPair encNat encBool)) eR := by
  unfold litRule eR eA
  have := litHead_poly
  fun_prop

theorem clauseAtom_poly : ComputableInPolyTime (fun p : Clause ℕ × ℕ => clauseAtom p.2 p.1)
    (encPair (encList (encPair encNat encBool)) encUnary) eA := by
  unfold clauseAtom eA eT
  fun_prop

theorem clauseRules_poly : ComputableInPolyTime (fun p : Clause ℕ × ℕ => clauseRules p.2 p.1)
    (encPair (encList (encPair encNat encBool)) encUnary) (encList eR) := by
  unfold clauseRules
  have := litRule_poly
  have h2 := clauseAtom_poly
  unfold eR
  fun_prop

theorem qRule_poly : ComputableInPolyTime qRule encCNF eR := by
  have h2 := clauseAtom_poly
  have hv : ComputableInPolyTime (fun φ : CNF ℕ => φ.vars) encCNF (encList encNat) :=
    CNF.computableInPolyTime_vars encNat
  unfold qRule eR eA eT encCNF at *
  fun_prop

theorem c1 : ComputableInPolyTime (fun φ : CNF ℕ => [qRule φ]) encCNF (encList eR) := by
  have h0 := ComputableInPolyTime.const (α := CNF ℕ) (encIn := encCNF) (encOut := encList eR) []
  have h1 := qRule_poly.prod h0
  have h2 := (ComputableInPolyTime.cons eR).comp h1
  exact h2

theorem rest_poly : ComputableInPolyTime rest encCNF (encList eR) := by
  have hz : ComputableInPolyTime (fun φ : CNF ℕ => φ.zipIdx) encCNF
      (encList (encPair (encList (encPair encNat encBool)) encUnary)) :=
    ComputableInPolyTime.zipIdx (encList (encPair encNat encBool))
  have hf : ComputableInPolyTime (fun p : CNF ℕ × (Clause ℕ × ℕ) => clauseRules p.2.2 p.2.1)
      (encPair encCNF (encPair (encList (encPair encNat encBool)) encUnary)) (encList eR) :=
    clauseRules_poly.comp (ComputableInPolyTime.snd encCNF _)
  have h := ComputableInPolyTime.flatMapWith (par := fun φ : CNF ℕ => φ) hf
    ComputableInPolyTime.id' hz
  exact h

theorem rawReduce_poly : ComputableInPolyTime rawReduce encCNF eI := by
  have hb0 := ComputableInPolyTime.const (α := CNF ℕ) (encIn := encCNF) (encOut := eR) (bRule 0)
  have hb1 := ComputableInPolyTime.const (α := CNF ℕ) (encIn := encCNF) (encOut := eR) (bRule 1)
  have h2 := (ComputableInPolyTime.cons eR).comp (hb1.prod c1)
  have h3 := (ComputableInPolyTime.cons eR).comp (hb0.prod h2)
  have h4 := (ComputableInPolyTime.listAppend eR).comp (h3.prod rest_poly)
  have h5 := h4.prod (ComputableInPolyTime.const (α := CNF ℕ) (encIn := encCNF) (encOut := encNat) 2)
  exact h5

/-! ## From raw values to instances -/

def tT : RTerm → Problem.Term
  | (false, v) => .var v
  | (true, c) => .const c

def tA (a : RAtom) : Problem.Atom := ⟨a.1, a.2.map tT⟩
def tR (r : RRule) : Problem.Rule := ⟨tA r.1, r.2.map tA⟩
def tI (i : RInst) : Problem.Instance := ⟨i.1.map tR, i.2⟩

theorem encList_map {α β : Type} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool) (g : β → α)
    (h : ∀ x, e₁ (g x) = e₂ x) (l : List β) : encList e₁ (l.map g) = encList e₂ l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [encList_cons, h, ih]

theorem enc_tT (t : RTerm) : Spec.encTerm (tT t) = eT t := by
  obtain ⟨b, n⟩ := t
  cases b <;> rfl

theorem enc_tA (a : RAtom) : Spec.encAtom (tA a) = eA a := by
  change encPair encNat (encList Spec.encTerm) (a.1, a.2.map tT) = encPair encNat (encList eT) a
  rw [encPair_apply, encPair_apply, encList_map _ _ _ enc_tT]

theorem enc_tR (r : RRule) : Spec.encRule (tR r) = eR r := by
  change encPair Spec.encAtom (encList Spec.encAtom) (tA r.1, r.2.map tA) = encPair eA (encList eA) r
  rw [encPair_apply, encPair_apply, encList_map _ _ _ enc_tA, enc_tA]

theorem enc_tI (i : RInst) : Spec.enc (tI i) = eI i := by
  change encPair (encList Spec.encRule) encNat (i.1.map tR, i.2) = encPair (encList eR) encNat i
  rw [encPair_apply, encPair_apply, encList_map _ _ _ enc_tR]

theorem tI_rawReduce (φ : CNF ℕ) : tI (rawReduce φ) = Reduction.reduce φ := by
  simp only [tI, rawReduce, Reduction.reduce, Reduction.program, List.map_append, List.map_cons,
    List.map_nil, rest, List.map_flatMap]
  have hc (j : ℕ) (c : Clause ℕ) : tA (clauseAtom j c) = Reduction.clAtom j c := by
    simp [tA, clauseAtom, Reduction.clAtom, List.map_map, Function.comp_def, tT]
  have hl (c : Clause ℕ) (l : Literal ℕ) : (litHead c l).map tT = Reduction.litHeadP c l := by
    simp only [litHead, Reduction.litHeadP, List.map_map]
    refine List.map_congr_left fun l' _ => ?_
    simp only [Function.comp_apply, Reduction.litTerm, Reduction.b2n]
    split_ifs <;> rfl
  have hr (j : ℕ) (c : Clause ℕ) : (clauseRules j c).map tR = Reduction.clauseRulesP j c := by
    simp only [clauseRules, Reduction.clauseRulesP, List.map_cons, List.map_map]
    refine congrArg₂ _ ?_ (List.map_congr_left fun l _ => ?_)
    · simp [tR, hc, Reduction.recRuleP]
    · simp only [Function.comp_apply, tR, litRule, Reduction.litRuleP, tA, hl, List.map_map]
      rw [← hl, List.map_map]
      rfl
  have hq : tR (qRule φ) = Reduction.qRuleP φ := by
    simp only [tR, qRule, Reduction.qRuleP, List.map_cons, List.map_map]
    congr 1
    · simp [tA, List.map_map, Function.comp_def, tT]
    · congr 1
      refine List.map_congr_left fun p _ => ?_
      exact hc p.2 p.1
  rw [hq]
  congr 1
  exact congrArg₂ _ rfl (List.flatMap_congr fun (p : Clause ℕ × ℕ) _ => hr p.2 p.1)

theorem reduce_poly : ComputableInPolyTime Reduction.reduce encCNF Spec.enc := by
  have h := ComputableInPolyTime.of_enc_eq (g := fun φ => tI (rawReduce φ)) rawReduce_poly
    (fun φ => enc_tI _)
  simpa only [tI_rawReduce] using h

end Reduction.Raw
