import Spec
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.PolyTime.CSP.Edge.Solver.Cases

/-!
# Polynomial-time certificates for the syntax of `Problem`

Projections, constructors and case analysis for the types of `Problem`, relative to the
encodings of `Spec`.
-/

namespace ProofDL

open Turing.MultiTapeTM Problem Spec

variable {γ δ : Type} {eg : γ ↪ List Bool} {ed : δ ↪ List Bool}

/-! ### Instances -/

theorem cert_instToTuple : ComputableInPolyTime instanceToTuple Spec.enc
    (encPair encProgram (encPair (encList encFact) (encList encNat))) := .of_eq fun _ => rfl

@[fun_prop]
theorem cert_query {f : γ → Problem.Instance} (hf : ComputableInPolyTime f eg Spec.enc) :
    ComputableInPolyTime (fun a => (f a).query) eg encProgram :=
  ((ComputableInPolyTime.fst _ _).comp (cert_instToTuple.comp hf) :)

@[fun_prop]
theorem cert_inst {f : γ → Problem.Instance} (hf : ComputableInPolyTime f eg Spec.enc) :
    ComputableInPolyTime (fun a => (f a).inst) eg (encList encFact) :=
  ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    (cert_instToTuple.comp hf)) :)

@[fun_prop]
theorem cert_tuple {f : γ → Problem.Instance} (hf : ComputableInPolyTime f eg Spec.enc) :
    ComputableInPolyTime (fun a => (f a).tuple) eg (encList encNat) :=
  ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
    (cert_instToTuple.comp hf)) :)

@[fun_prop]
theorem cert_instMk {q : γ → Program} {i : γ → List Fact} {t : γ → List ℕ}
    (hq : ComputableInPolyTime q eg encProgram) (hi : ComputableInPolyTime i eg (encList encFact))
    (ht : ComputableInPolyTime t eg (encList encNat)) :
    ComputableInPolyTime (fun a => (⟨q a, i a, t a⟩ : Problem.Instance)) eg Spec.enc :=
  ComputableInPolyTime.of_enc_eq (f := fun a => (q a, i a, t a))
    (by fun_prop) (fun _ => rfl)

/-! ### Programs -/

theorem cert_programToPair : ComputableInPolyTime programToPair encProgram
    (encPair (encList encRule) encIdb) := .of_eq fun _ => rfl

@[fun_prop]
theorem cert_rules {f : γ → Program} (hf : ComputableInPolyTime f eg encProgram) :
    ComputableInPolyTime (fun a => (f a).rules) eg (encList encRule) :=
  ((ComputableInPolyTime.fst _ _).comp (cert_programToPair.comp hf) :)

@[fun_prop]
theorem cert_ans {f : γ → Program} (hf : ComputableInPolyTime f eg encProgram) :
    ComputableInPolyTime (fun a => (f a).ans) eg encIdb :=
  ((ComputableInPolyTime.snd _ _).comp (cert_programToPair.comp hf) :)

@[fun_prop]
theorem cert_programMk {rs : γ → List Rule} {s : γ → IdbSym}
    (hr : ComputableInPolyTime rs eg (encList encRule)) (hs : ComputableInPolyTime s eg encIdb) :
    ComputableInPolyTime (fun a => (⟨rs a, s a⟩ : Program)) eg encProgram :=
  ComputableInPolyTime.of_enc_eq (f := fun a => (rs a, s a)) (by fun_prop) (fun _ => rfl)

/-! ### Rules -/

theorem cert_ruleToTuple : ComputableInPolyTime ruleToTuple encRule
    (encPair encIdb (encPair (encList encNat) (encList encLiteral))) := .of_eq fun _ => rfl

@[fun_prop]
theorem cert_headSym {f : γ → Rule} (hf : ComputableInPolyTime f eg encRule) :
    ComputableInPolyTime (fun a => (f a).headSym) eg encIdb :=
  ((ComputableInPolyTime.fst _ _).comp (cert_ruleToTuple.comp hf) :)

@[fun_prop]
theorem cert_headVars {f : γ → Rule} (hf : ComputableInPolyTime f eg encRule) :
    ComputableInPolyTime (fun a => (f a).headVars) eg (encList encNat) :=
  ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    (cert_ruleToTuple.comp hf)) :)

@[fun_prop]
theorem cert_body {f : γ → Rule} (hf : ComputableInPolyTime f eg encRule) :
    ComputableInPolyTime (fun a => (f a).body) eg (encList encLiteral) :=
  ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
    (cert_ruleToTuple.comp hf)) :)

@[fun_prop]
theorem cert_ruleMk {s : γ → IdbSym} {v : γ → List ℕ} {b : γ → List Literal}
    (hs : ComputableInPolyTime s eg encIdb) (hv : ComputableInPolyTime v eg (encList encNat))
    (hb : ComputableInPolyTime b eg (encList encLiteral)) :
    ComputableInPolyTime (fun a => (⟨s a, v a, b a⟩ : Rule)) eg encRule :=
  ComputableInPolyTime.of_enc_eq (f := fun a => (s a, v a, b a)) (by fun_prop) (fun _ => rfl)

/-! ### IDB symbols -/

theorem cert_idbToPair : ComputableInPolyTime idbToPair encIdb (encPair encNat encNat) :=
  .of_eq fun _ => rfl

@[fun_prop]
theorem cert_idbName {f : γ → IdbSym} (hf : ComputableInPolyTime f eg encIdb) :
    ComputableInPolyTime (fun a => (f a).name) eg encNat :=
  ((ComputableInPolyTime.fst _ _).comp (cert_idbToPair.comp hf) :)

@[fun_prop]
theorem cert_idbArity {f : γ → IdbSym} (hf : ComputableInPolyTime f eg encIdb) :
    ComputableInPolyTime (fun a => (f a).arity) eg encNat :=
  ((ComputableInPolyTime.snd _ _).comp (cert_idbToPair.comp hf) :)

@[fun_prop]
theorem cert_idbMk {n k : γ → ℕ} (hn : ComputableInPolyTime n eg encNat)
    (hk : ComputableInPolyTime k eg encNat) :
    ComputableInPolyTime (fun a => (⟨n a, k a⟩ : IdbSym)) eg encIdb :=
  ComputableInPolyTime.of_enc_eq (f := fun a => (n a, k a)) (by fun_prop) (fun _ => rfl)

/-! ### Terms -/

@[fun_prop]
theorem cert_termVar {f : γ → ℕ} (hf : ComputableInPolyTime f eg encNat) :
    ComputableInPolyTime (fun a => Term.var (f a)) eg encTerm :=
  ComputableInPolyTime.of_enc_eq (encMid := encSum encNat encNat)
    (f := fun a => (Sum.inl (f a) : ℕ ⊕ ℕ)) ((ComputableInPolyTime.sumInl _ _).comp hf)
    (fun _ => rfl)

@[fun_prop]
theorem cert_termConst {f : γ → ℕ} (hf : ComputableInPolyTime f eg encNat) :
    ComputableInPolyTime (fun a => Term.const (f a)) eg encTerm :=
  ComputableInPolyTime.of_enc_eq (encMid := encSum encNat encNat)
    (f := fun a => (Sum.inr (f a) : ℕ ⊕ ℕ)) ((ComputableInPolyTime.sumInr _ _).comp hf)
    (fun _ => rfl)

theorem cert_termToSum : ComputableInPolyTime termToSum encTerm (encSum encNat encNat) :=
  .of_eq fun _ => rfl

/-- Case analysis on a term. -/
def Term.elim {α : Type} (t : Term) (fv fc : ℕ → α) : α :=
  match t with
  | .var x => fv x
  | .const c => fc c

theorem cert_termElim (fallback : δ) {t : γ → Term} {fv fc : γ → ℕ → δ}
    (ht : ComputableInPolyTime t eg encTerm)
    (hv : ComputableInPolyTime (fun p : γ × ℕ => fv p.1 p.2) (encPair eg encNat) ed)
    (hc : ComputableInPolyTime (fun p : γ × ℕ => fc p.1 p.2) (encPair eg encNat) ed) :
    ComputableInPolyTime (fun a => Term.elim (t a) (fv a) (fc a)) eg ed := by
  have := Cslib.Complexity.CSP.EdgeSolver.NativeCases.sumElimWithInput fallback
    (cert_termToSum.comp ht) hv hc
  refine ComputableInPolyTime.of_enc_eq this fun a => ?_
  simp only [Function.comp_apply]
  cases t a <;> rfl

/-! ### Literals -/

@[fun_prop]
theorem cert_litEdb {R : γ → ℕ} {ts : γ → List Term} (hR : ComputableInPolyTime R eg encNat)
    (hts : ComputableInPolyTime ts eg (encList encTerm)) :
    ComputableInPolyTime (fun a => Literal.edb (R a) (ts a)) eg encLiteral :=
  ComputableInPolyTime.of_enc_eq (encMid := encLiteralSum)
    (f := fun a => (Sum.inl (R a, ts a) : LiteralSum)) (by unfold encLiteralSum; fun_prop)
    (fun _ => rfl)

@[fun_prop]
theorem cert_litIdb {S : γ → IdbSym} {ts : γ → List Term} (hS : ComputableInPolyTime S eg encIdb)
    (hts : ComputableInPolyTime ts eg (encList encTerm)) :
    ComputableInPolyTime (fun a => Literal.idb (S a) (ts a)) eg encLiteral :=
  ComputableInPolyTime.of_enc_eq (encMid := encLiteralSum)
    (f := fun a => (Sum.inr (Sum.inl (S a, ts a)) : LiteralSum))
    (by unfold encLiteralSum; fun_prop) (fun _ => rfl)

@[fun_prop]
theorem cert_litEq {s t : γ → Term} (hs : ComputableInPolyTime s eg encTerm)
    (ht : ComputableInPolyTime t eg encTerm) :
    ComputableInPolyTime (fun a => Literal.eq (s a) (t a)) eg encLiteral :=
  ComputableInPolyTime.of_enc_eq (encMid := encLiteralSum)
    (f := fun a => (Sum.inr (Sum.inr (Sum.inl (s a, t a))) : LiteralSum))
    (by unfold encLiteralSum; fun_prop) (fun _ => rfl)

theorem cert_literalToSum : ComputableInPolyTime literalToSum encLiteral encLiteralSum :=
  .of_eq fun _ => rfl

/-- Case analysis on a literal. -/
def Literal.elim {α : Type} (l : Literal) (fedb : ℕ → List Term → α)
    (fidb : IdbSym → List Term → α) (feq : Term → Term → α) (fneg : ℕ → List Term → α)
    (fneq : Term → Term → α) : α :=
  match l with
  | .edb R ts => fedb R ts
  | .idb S ts => fidb S ts
  | .eq s t => feq s t
  | .negEdb R ts => fneg R ts
  | .neq s t => fneq s t

theorem cert_liftFst {α : Type} {ea : α ↪ List Bool} {γ₂ : Type}
    {e₂ : γ₂ ↪ List Bool} {F : γ × α → δ} (hF : ComputableInPolyTime F (encPair eg ea) ed) :
    ComputableInPolyTime (fun p : (γ × γ₂) × α => F (p.1.1, p.2))
      (encPair (encPair eg e₂) ea) ed :=
  hF.comp (g := fun p : (γ × γ₂) × α => (p.1.1, p.2)) (by fun_prop)

theorem cert_litElim (fallback : δ) {l : γ → Literal}
    {fedb : γ → ℕ → List Term → δ} {fidb : γ → IdbSym → List Term → δ}
    {feq : γ → Term → Term → δ} {fneg : γ → ℕ → List Term → δ} {fneq : γ → Term → Term → δ}
    (hl : ComputableInPolyTime l eg encLiteral)
    (hedb : ComputableInPolyTime (fun p : γ × (ℕ × List Term) => fedb p.1 p.2.1 p.2.2)
      (encPair eg (encPair encNat (encList encTerm))) ed)
    (hidb : ComputableInPolyTime (fun p : γ × (IdbSym × List Term) => fidb p.1 p.2.1 p.2.2)
      (encPair eg (encPair encIdb (encList encTerm))) ed)
    (heq : ComputableInPolyTime (fun p : γ × (Term × Term) => feq p.1 p.2.1 p.2.2)
      (encPair eg (encPair encTerm encTerm)) ed)
    (hneg : ComputableInPolyTime (fun p : γ × (ℕ × List Term) => fneg p.1 p.2.1 p.2.2)
      (encPair eg (encPair encNat (encList encTerm))) ed)
    (hneq : ComputableInPolyTime (fun p : γ × (Term × Term) => fneq p.1 p.2.1 p.2.2)
      (encPair eg (encPair encTerm encTerm)) ed) :
    ComputableInPolyTime (fun a => Literal.elim (l a) (fedb a) (fidb a) (feq a) (fneg a)
      (fneq a)) eg ed := by
  open Cslib.Complexity.CSP.EdgeSolver.NativeCases in
  have h4 := sumElimWithInput fallback
    (eg := encPair eg (encSum (encPair encNat (encList encTerm)) (encPair encTerm encTerm)))
    (value := fun p : γ × ((ℕ × List Term) ⊕ (Term × Term)) => p.2)
    (left := fun p q => fneg p.1 q.1 q.2) (right := fun p q => fneq p.1 q.1 q.2)
    (by fun_prop) (cert_liftFst hneg)
    (cert_liftFst hneq)
  open Cslib.Complexity.CSP.EdgeSolver.NativeCases in
  have h3 := sumElimWithInput fallback
    (eg := encPair eg (encSum (encPair encTerm encTerm)
      (encSum (encPair encNat (encList encTerm)) (encPair encTerm encTerm))))
    (value := fun p : γ × ((Term × Term) ⊕ ((ℕ × List Term) ⊕ (Term × Term))) => p.2)
    (left := fun p q => feq p.1 q.1 q.2)
    (right := fun p q => q.elim (fun q => fneg p.1 q.1 q.2) (fun q => fneq p.1 q.1 q.2))
    (by fun_prop) (cert_liftFst heq)
    (cert_liftFst h4)
  open Cslib.Complexity.CSP.EdgeSolver.NativeCases in
  have h2 := sumElimWithInput fallback
    (eg := encPair eg (encSum (encPair encIdb (encList encTerm)) (encSum (encPair encTerm encTerm)
      (encSum (encPair encNat (encList encTerm)) (encPair encTerm encTerm)))))
    (value := fun p : γ × ((IdbSym × List Term) ⊕ ((Term × Term) ⊕
      ((ℕ × List Term) ⊕ (Term × Term)))) => p.2)
    (left := fun p q => fidb p.1 q.1 q.2)
    (right := fun p q => q.elim (fun q => feq p.1 q.1 q.2)
      (fun q => q.elim (fun q => fneg p.1 q.1 q.2) (fun q => fneq p.1 q.1 q.2)))
    (by fun_prop) (cert_liftFst hidb)
    (cert_liftFst h3)
  open Cslib.Complexity.CSP.EdgeSolver.NativeCases in
  have h1 := sumElimWithInput fallback (value := fun a => literalToSum (l a))
    (left := fun a q => fedb a q.1 q.2)
    (right := fun a q => q.elim (fun q => fidb a q.1 q.2) (fun q => q.elim (fun q => feq a q.1 q.2)
      (fun q => q.elim (fun q => fneg a q.1 q.2) (fun q => fneq a q.1 q.2))))
    (cert_literalToSum.comp hl) hedb h2
  refine ComputableInPolyTime.of_enc_eq h1 fun a => ?_
  cases l a <;> rfl

end ProofDL
