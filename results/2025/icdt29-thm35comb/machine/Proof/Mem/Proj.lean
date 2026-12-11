import Proof.Enc
import Proof.Mem.Defs
import CslibFrontier.Computability.PolyTime.CSP.Edge.Solver.Cases

/-!
# Polynomial-time projections out of the encodings of `Spec`
-/

open Turing.MultiTapeTM Problem

namespace Mem

open ComputableInPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- The sum encoding of a symbol. -/
abbrev encSymView : ℕ ⊕ ℕ ↪ List Bool := encSum encNat encNat

/-- The sum encoding of an atom. -/
abbrev encAtomView : (ℕ × Pattern) ⊕ (ℕ × List ℕ) ↪ List Bool :=
  encSum (encPair encNat (encList Spec.encSym)) (encPair encNat (encList encNat))

theorem polyTime_symView' : ComputableInPolyTime symView Spec.encSym encSymView :=
  of_eq fun s => by cases s <;> rfl

theorem polyTime_atomView' : ComputableInPolyTime atomView Spec.encAtom encAtomView :=
  of_eq fun s => by cases s <;> rfl

@[fun_prop]
theorem polyTime_symView {s : γ → Sym} (hs : ComputableInPolyTime s encIn Spec.encSym) :
    ComputableInPolyTime (fun x => symView (s x)) encIn encSymView :=
  polyTime_symView'.comp hs

@[fun_prop]
theorem polyTime_atomView {a : γ → Atom} (ha : ComputableInPolyTime a encIn Spec.encAtom) :
    ComputableInPolyTime (fun x => atomView (a x)) encIn encAtomView :=
  polyTime_atomView'.comp ha

theorem polyTime_ruleTuple : ComputableInPolyTime (fun r : Rule => (r.headRel, r.headArgs, r.body))
    Spec.encRule (encPair encNat (encPair (encList encNat) (encList Spec.encAtom))) :=
  of_eq fun _ => rfl

@[fun_prop]
theorem polyTime_headRel {r : γ → Rule} (hr : ComputableInPolyTime r encIn Spec.encRule) :
    ComputableInPolyTime (fun x => (r x).headRel) encIn encNat :=
  (fst _ _).comp (polyTime_ruleTuple.comp hr)

@[fun_prop]
theorem polyTime_headArgs {r : γ → Rule} (hr : ComputableInPolyTime r encIn Spec.encRule) :
    ComputableInPolyTime (fun x => (r x).headArgs) encIn (encList encNat) :=
  (fst _ _).comp ((snd _ _).comp (polyTime_ruleTuple.comp hr))

@[fun_prop]
theorem polyTime_body {r : γ → Rule} (hr : ComputableInPolyTime r encIn Spec.encRule) :
    ComputableInPolyTime (fun x => (r x).body) encIn (encList Spec.encAtom) :=
  (snd _ _).comp ((snd _ _).comp (polyTime_ruleTuple.comp hr))

theorem polyTime_programTuple : ComputableInPolyTime
    (fun P : Program => (P.univ, P.relations, P.ans, P.rules)) Spec.encProgram
    (encPair encNat (encPair (encList (encPair encNat encNat))
      (encPair encNat (encList Spec.encRule)))) :=
  of_eq fun _ => rfl

@[fun_prop]
theorem polyTime_univ {P : γ → Program} (hP : ComputableInPolyTime P encIn Spec.encProgram) :
    ComputableInPolyTime (fun x => (P x).univ) encIn encNat :=
  (fst _ _).comp (polyTime_programTuple.comp hP)

@[fun_prop]
theorem polyTime_relations {P : γ → Program} (hP : ComputableInPolyTime P encIn Spec.encProgram) :
    ComputableInPolyTime (fun x => (P x).relations) encIn (encList (encPair encNat encNat)) :=
  (fst _ _).comp ((snd _ _).comp (polyTime_programTuple.comp hP))

@[fun_prop]
theorem polyTime_ans {P : γ → Program} (hP : ComputableInPolyTime P encIn Spec.encProgram) :
    ComputableInPolyTime (fun x => (P x).ans) encIn encNat :=
  (fst _ _).comp ((snd _ _).comp ((snd _ _).comp (polyTime_programTuple.comp hP)))

@[fun_prop]
theorem polyTime_rules {P : γ → Program} (hP : ComputableInPolyTime P encIn Spec.encProgram) :
    ComputableInPolyTime (fun x => (P x).rules) encIn (encList Spec.encRule) :=
  (snd _ _).comp ((snd _ _).comp ((snd _ _).comp (polyTime_programTuple.comp hP)))

theorem polyTime_instanceTuple : ComputableInPolyTime (fun I : Instance => (I.program, I.word))
    Spec.enc (encPair Spec.encProgram (encList encNat)) :=
  of_eq fun _ => rfl

@[fun_prop]
theorem polyTime_program {I : γ → Instance} (hI : ComputableInPolyTime I encIn Spec.enc) :
    ComputableInPolyTime (fun x => (I x).program) encIn Spec.encProgram :=
  (fst _ _).comp (polyTime_instanceTuple.comp hI)

@[fun_prop]
theorem polyTime_word {I : γ → Instance} (hI : ComputableInPolyTime I encIn Spec.enc) :
    ComputableInPolyTime (fun x => (I x).word) encIn (encList encNat) :=
  (snd _ _).comp (polyTime_instanceTuple.comp hI)

/-- Case analysis on a computed sum (`Sum.elim`), as a `fun_prop` rule. -/
theorem polyTime_sumElim {α β δ : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {ed : δ ↪ List Bool} [Inhabited δ]
    {value : γ → α ⊕ β} {left : γ → α → δ} {right : γ → β → δ}
    (hv : ComputableInPolyTime value encIn (encSum ea eb))
    (hl : ComputableInPolyTime (fun p : γ × α => left p.1 p.2) (encPair encIn ea) ed)
    (hr : ComputableInPolyTime (fun p : γ × β => right p.1 p.2) (encPair encIn eb) ed) :
    ComputableInPolyTime (fun p => (value p).elim (left p) (right p)) encIn ed :=
  Cslib.Complexity.CSP.EdgeSolver.NativeCases.sumElimWithInput default hv hl hr

/-! ### Variables -/

theorem patternVars_eq (α : Pattern) :
    patternVars α = α.flatMap fun s => (symView s).elim (fun _ => []) (fun x => [x]) := by
  unfold patternVars
  congr 1; funext s; cases s <;> rfl

theorem atomVars_eq (a : Atom) :
    a.vars = (atomView a).elim (fun p => p.1 :: patternVars p.2) (fun p => p.2) := by
  cases a <;> rfl

@[fun_prop]
theorem polyTime_patternVars {α : γ → Pattern}
    (hα : ComputableInPolyTime α encIn (encList Spec.encSym)) :
    ComputableInPolyTime (fun x => patternVars (α x)) encIn (encList encNat) := by
  simp only [patternVars_eq]
  refine flatMapWithInput hα (polyTime_sumElim (polyTime_symView (snd _ _)) (const []) ?_)
  exact cons' (snd _ _) (const [])

@[fun_prop]
theorem polyTime_atomVars {a : γ → Atom} (ha : ComputableInPolyTime a encIn Spec.encAtom) :
    ComputableInPolyTime (fun x => (a x).vars) encIn (encList encNat) := by
  simp only [atomVars_eq]
  refine polyTime_sumElim (polyTime_atomView ha) ?_ ?_
  · exact cons' ((fst _ _).comp (snd _ _)) (polyTime_patternVars ((snd _ _).comp (snd _ _)))
  · exact (snd _ _).comp (snd _ _)

@[fun_prop]
theorem polyTime_bodyVars {r : γ → Rule} (hr : ComputableInPolyTime r encIn Spec.encRule) :
    ComputableInPolyTime (fun x => (r x).bodyVars) encIn (encList encNat) := by
  unfold Rule.bodyVars
  exact flatMapWithInput (polyTime_body hr) (polyTime_atomVars (snd _ _))

end Mem
