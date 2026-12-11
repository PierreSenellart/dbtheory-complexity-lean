import Proof.SearchDefs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

/-!
# Sizes of the syntax inside an encoded program
-/

open Turing.MultiTapeTM Problem

namespace Proof

theorem length_enc (P : Program) : (Spec.enc P).length =
    2 * P.univVar.bits.length + 1 + (2 * (encList (encPair encNat encNat) P.relations).length + 1 +
      (2 * P.ans.bits.length + 1 + (encList Spec.encRule P.rules).length)) := by
  simp [Spec.enc, Spec.programToTuple]

theorem length_encRule (ρ : Rule) : (Spec.encRule ρ).length =
    2 * ρ.headRel.bits.length + 1 + (2 * (encList encNat ρ.headArgs).length + 1 +
      (encList Spec.encAtom ρ.body).length) := by
  simp [Spec.encRule, Spec.ruleToTuple]

theorem length_encAtom_rel (R : ℕ) (ys : List ℕ) :
    (Spec.encAtom (.rel R ys)).length = 1 + (2 * R.bits.length + 1 + (encList encNat ys).length) := by
  simp [Spec.encAtom, Spec.atomToSum]; omega

theorem length_encAtom_eq (x : ℕ) (α : List Sym) :
    (Spec.encAtom (.eq x α)).length =
      1 + (2 * x.bits.length + 1 + (encList Spec.encSym α).length) := by
  simp [Spec.encAtom, Spec.atomToSum]; omega

theorem length_le_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList e l).length := SizedListEncoding.length_le (encA := e) l

theorem length_elem_le_encList {α : Type} (e : α ↪ List Bool) {l : List α} {a : α} (h : a ∈ l) :
    (e a).length ≤ (encList e l).length := SizedListEncoding.length_elem_le (encA := e) l a h

theorem encRule_le {P : Program} {ρ : Rule} (h : ρ ∈ P.rules) :
    (Spec.encRule ρ).length ≤ (Spec.enc P).length := by
  have := length_elem_le_encList Spec.encRule h
  rw [length_enc]; omega

theorem rules_length_le (P : Program) : P.rules.length ≤ (Spec.enc P).length := by
  have := length_le_encList Spec.encRule P.rules
  rw [length_enc]; omega

theorem ans_bits_le (P : Program) : P.ans.bits.length ≤ (Spec.enc P).length := by
  rw [length_enc]; omega

theorem encAtom_le {ρ : Rule} {φ : Atom} (h : φ ∈ ρ.body) :
    (Spec.encAtom φ).length ≤ (Spec.encRule ρ).length := by
  have := length_elem_le_encList Spec.encAtom h
  rw [length_encRule]; omega

theorem body_length_le (ρ : Rule) : ρ.body.length ≤ (Spec.encRule ρ).length := by
  have := length_le_encList Spec.encAtom ρ.body
  rw [length_encRule]; omega

theorem headRel_bits_le (ρ : Rule) : ρ.headRel.bits.length ≤ (Spec.encRule ρ).length := by
  rw [length_encRule]; omega

theorem headArgs_length_le (ρ : Rule) : ρ.headArgs.length ≤ (Spec.encRule ρ).length := by
  have := length_le_encList encNat ρ.headArgs
  rw [length_encRule]; omega

theorem rel_le {R : ℕ} {ys : List ℕ} :
    R.bits.length ≤ (Spec.encAtom (.rel R ys)).length ∧
      ys.length ≤ (Spec.encAtom (.rel R ys)).length := by
  have := length_le_encList encNat ys
  rw [length_encAtom_rel]; omega

theorem patVars_length_le (α : List Sym) : (patVars α).length ≤ α.length := by
  unfold patVars
  exact List.length_filterMap_le _ _

theorem vars_length_le (φ : Atom) : φ.vars.length ≤ (Spec.encAtom φ).length := by
  cases φ with
  | eq x α =>
    have := patVars_length_le α
    have := length_le_encList Spec.encSym α
    simp only [Atom.vars, List.length_cons, length_encAtom_eq]; omega
  | rel R ys =>
    have := (rel_le (R := R) (ys := ys)).2
    simpa [Atom.vars] using this

theorem bits_le_of_mem_vars {φ : Atom} {y : ℕ} (h : y ∈ φ.vars) :
    y.bits.length ≤ (Spec.encAtom φ).length := by
  cases φ with
  | eq x α =>
    simp only [Atom.vars, List.mem_cons] at h
    rw [length_encAtom_eq]
    rcases h with rfl | h
    · omega
    · simp only [patVars, List.mem_filterMap] at h
      obtain ⟨s, hs, hsy⟩ := h
      cases s with
      | term a => simp at hsy
      | var z =>
        simp only [Option.some.injEq] at hsy
        subst hsy
        have := length_elem_le_encList Spec.encSym hs
        have h2 : (Spec.encSym (.var z)).length = 1 + z.bits.length := by
          simp [Spec.encSym, Spec.symToSum]; omega
        omega
  | rel R ys =>
    simp only [Atom.vars] at h
    have := length_elem_le_encList encNat h
    rw [length_encAtom_rel]
    simp at this; omega

/-- The variables of a rule. -/
def ruleVars (ρ : Rule) : List ℕ := ρ.headArgs ++ ρ.body.flatMap Atom.vars

theorem ruleVars_length_le (ρ : Rule) : (ruleVars ρ).length ≤ (Spec.encRule ρ).length := by
  have h1 := length_le_encList encNat ρ.headArgs
  have h2 : (ρ.body.flatMap Atom.vars).length ≤ (encList Spec.encAtom ρ.body).length := by
    rw [List.length_flatMap]
    refine le_trans ?_ (sum_length_le_length_encList Spec.encAtom ρ.body)
    exact List.sum_le_sum fun φ _ => vars_length_le φ
  simp only [ruleVars, List.length_append, length_encRule]
  omega

theorem bits_le_of_mem_ruleVars {ρ : Rule} {y : ℕ} (h : y ∈ ruleVars ρ) :
    y.bits.length ≤ (Spec.encRule ρ).length := by
  simp only [ruleVars, List.mem_append, List.mem_flatMap] at h
  rcases h with h | ⟨φ, hφ, hy⟩
  · have := length_elem_le_encList encNat h
    rw [length_encRule]; simp at this; omega
  · exact (bits_le_of_mem_vars hy).trans (encAtom_le hφ)

end Proof
