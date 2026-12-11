import Spec
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

/-!
# Polynomial-time access to the syntax of FC-Datalog programs

Certificates for the fields and constructors of `Problem.Program`, `Problem.Rule`,
`Problem.Atom` and `Problem.Sym`, with respect to the encodings of `Spec`.
-/

open Turing.MultiTapeTM Problem

namespace Proof

/-! ### Sums -/

@[fun_prop] theorem getLeft_pt {α β : Type} (l : α ↪ List Bool) (r : β ↪ List Bool) :
    ComputableInPolyTime (Sum.getLeft? : α ⊕ β → Option α) (encSum l r) (encOption l) :=
  (ComputableInO.getLeft?_deg l r).computableInPolyTime

@[fun_prop] theorem getRight_pt {α β : Type} (l : α ↪ List Bool) (r : β ↪ List Bool) :
    ComputableInPolyTime (Sum.getRight? : α ⊕ β → Option β) (encSum l r) (encOption r) :=
  (ComputableInO.getRight?_deg l r).computableInPolyTime

/-! ### Encodings as tuples -/

abbrev encSymT : ℕ ⊕ ℕ ↪ List Bool := encSum encNat encNat

abbrev encAtomT : (ℕ × List Sym) ⊕ (ℕ × List ℕ) ↪ List Bool :=
  encSum (encPair encNat (encList Spec.encSym)) (encPair encNat (encList encNat))

abbrev encRuleT : ℕ × (List ℕ × List Atom) ↪ List Bool :=
  encPair encNat (encPair (encList encNat) (encList Spec.encAtom))

abbrev encProgT : ℕ × (List (ℕ × ℕ) × (ℕ × List Rule)) ↪ List Bool :=
  encPair encNat (encPair (encList (encPair encNat encNat)) (encPair encNat (encList Spec.encRule)))

@[fun_prop] theorem symToSum_pt : ComputableInPolyTime Spec.symToSum Spec.encSym encSymT :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop] theorem atomToSum_pt : ComputableInPolyTime Spec.atomToSum Spec.encAtom encAtomT :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop] theorem ruleToTuple_pt : ComputableInPolyTime Spec.ruleToTuple Spec.encRule encRuleT :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop] theorem programToTuple_pt :
    ComputableInPolyTime Spec.programToTuple Spec.enc encProgT :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-! ### Fields -/

@[fun_prop] theorem univVar_pt : ComputableInPolyTime Program.univVar Spec.enc encNat :=
  programToTuple_pt.fst'

@[fun_prop] theorem relations_pt :
    ComputableInPolyTime Program.relations Spec.enc (encList (encPair encNat encNat)) :=
  programToTuple_pt.snd'.fst'

@[fun_prop] theorem ans_pt : ComputableInPolyTime Program.ans Spec.enc encNat :=
  programToTuple_pt.snd'.snd'.fst'

@[fun_prop] theorem rules_pt : ComputableInPolyTime Program.rules Spec.enc (encList Spec.encRule) :=
  programToTuple_pt.snd'.snd'.snd'

@[fun_prop] theorem headRel_pt : ComputableInPolyTime Rule.headRel Spec.encRule encNat :=
  ruleToTuple_pt.fst'

@[fun_prop] theorem headArgs_pt : ComputableInPolyTime Rule.headArgs Spec.encRule (encList encNat) :=
  ruleToTuple_pt.snd'.fst'

@[fun_prop] theorem body_pt : ComputableInPolyTime Rule.body Spec.encRule (encList Spec.encAtom) :=
  ruleToTuple_pt.snd'.snd'

/-! ### Constructors -/

/-- A program from its tuple. -/
def progOfTuple (p : ℕ × (List (ℕ × ℕ) × (ℕ × List Rule))) : Program :=
  ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩

@[fun_prop] theorem progOfTuple_pt : ComputableInPolyTime progOfTuple encProgT Spec.enc :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- A rule from its tuple. -/
def ruleOfTuple (p : ℕ × (List ℕ × List Atom)) : Rule := ⟨p.1, p.2.1, p.2.2⟩

@[fun_prop] theorem ruleOfTuple_pt : ComputableInPolyTime ruleOfTuple encRuleT Spec.encRule :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- An atom from its sum. -/
def atomOfSum : (ℕ × List Sym) ⊕ (ℕ × List ℕ) → Atom
  | .inl p => .eq p.1 p.2
  | .inr p => .rel p.1 p.2

@[fun_prop] theorem atomOfSum_pt : ComputableInPolyTime atomOfSum encAtomT Spec.encAtom :=
  ComputableInPolyTime.of_eq fun s => by cases s <;> rfl

/-- A symbol from its sum. -/
def symOfSum : ℕ ⊕ ℕ → Sym
  | .inl a => .term a
  | .inr x => .var x

@[fun_prop] theorem symOfSum_pt : ComputableInPolyTime symOfSum encSymT Spec.encSym :=
  ComputableInPolyTime.of_eq fun s => by cases s <;> rfl

/-! ### Constructors as functions -/

@[fun_prop] theorem atomEq_pt {α : Type} {enc : α ↪ List Bool} {x : α → ℕ}
    {pat : α → List Sym}
    (hx : ComputableInPolyTime x enc encNat)
    (hpat : ComputableInPolyTime pat enc (encList Spec.encSym)) :
    ComputableInPolyTime (fun a => Atom.eq (x a) (pat a)) enc Spec.encAtom := by
  have : ComputableInPolyTime (fun a => atomOfSum (.inl (x a, pat a))) enc Spec.encAtom := by
    fun_prop
  exact this

@[fun_prop] theorem atomRel_pt {α : Type} {enc : α ↪ List Bool} {R : α → ℕ}
    {ys : α → List ℕ}
    (hR : ComputableInPolyTime R enc encNat)
    (hys : ComputableInPolyTime ys enc (encList encNat)) :
    ComputableInPolyTime (fun a => Atom.rel (R a) (ys a)) enc Spec.encAtom := by
  have : ComputableInPolyTime (fun a => atomOfSum (.inr (R a, ys a))) enc Spec.encAtom := by
    fun_prop
  exact this

@[fun_prop] theorem symTerm_pt {α : Type} {enc : α ↪ List Bool} {t : α → ℕ}
    (ht : ComputableInPolyTime t enc encNat) :
    ComputableInPolyTime (fun a => Sym.term (t a)) enc Spec.encSym := by
  have : ComputableInPolyTime (fun a => symOfSum (.inl (t a))) enc Spec.encSym := by
    fun_prop
  exact this

@[fun_prop] theorem symVar_pt {α : Type} {enc : α ↪ List Bool} {t : α → ℕ}
    (ht : ComputableInPolyTime t enc encNat) :
    ComputableInPolyTime (fun a => Sym.var (t a)) enc Spec.encSym := by
  have : ComputableInPolyTime (fun a => symOfSum (.inr (t a))) enc Spec.encSym := by
    fun_prop
  exact this

end Proof
