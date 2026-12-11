import Proof.Enc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

open Turing.MultiTapeTM Problem Cslib.Complexity Cslib.Logic.PL

namespace Hard

/-- The Datalog variables `1, …, j` (position `k` of the quantifier prefix is variable `k + 1`). -/
def vars (j : ℕ) : List ℕ := (List.range j).map (· + 1)

/-- The rule of quantifier `j`, existential for even `j` and universal for odd `j`. -/
def quantRule (N j : ℕ) : Rule :=
  if j % 2 = 0 then ⟨j, vars j, [.rel (j + 1) (vars (j + 1))]⟩
  else ⟨j, vars j, [.rel (j + 1) (vars (j + 1)), .rel (j + 1) (vars j ++ [N + 1]),
    .eq (j + 1) [], .eq (N + 1) [.term 0]]⟩

/-- Trivial equations `u ≐ u` and `z ≐ z` for the variables `1, …, N`. -/
def domAtoms (N : ℕ) : List Atom := Atom.eq 0 [.var 0] :: (vars N).map fun v => .eq v [.var v]

/-- The rule of the matrix: the conjunction of the clause relations. -/
def matrixRule (N m : ℕ) : Rule :=
  ⟨N, vars N, domAtoms N ++ (List.range m).map fun i => .rel (N + 1 + i) (vars N)⟩

/-- The equation making a literal true. -/
def litAtom (xs : List ℕ) (l : ℕ × Bool) : Atom :=
  .eq (GeneralizedGeography.lastIdx xs l.1 + 1) (if l.2 then [.term 0] else [])

/-- The rule of literal `l` of clause `i`. -/
def litRule (xs : List ℕ) (i : ℕ) (l : ℕ × Bool) : Rule :=
  ⟨xs.length + 1 + i, vars xs.length, domAtoms xs.length ++ [litAtom xs l]⟩

/-- The rules of clause `i`, one per literal. -/
def clauseRulesOf (xs : List ℕ) (i : ℕ) (c : Clause ℕ) : List Rule := c.map (litRule xs i)

/-- The rules of the clause relations. -/
def clauseRules (xs : List ℕ) (ψ : CNF ℕ) : List Rule :=
  ψ.zipIdx.flatMap fun c => clauseRulesOf xs c.2 c.1

/-- The declared relations. -/
def relDecls (N m : ℕ) : List (ℕ × ℕ) :=
  (List.range (N + 1)).map (fun j => (j, j)) ++ (List.range m).map fun i => (N + 1 + i, N)

/-- The program of a formula with quantified variables `xs` and matrix `ψ`. -/
def program (xs : List ℕ) (ψ : CNF ℕ) : Program :=
  ⟨0, relDecls xs.length ψ.length, 0,
    (List.range xs.length).map (quantRule xs.length) ++
      matrixRule xs.length ψ.length :: clauseRules xs ψ⟩

/-- The reduction from `TQBFCNF`. -/
def reduce (x : List (ℕ × ℕ) × CNF ℕ) : Instance :=
  if x.2.all (fun c => c.all fun l => decide (l.1 ∈ QBF.roundVars x.1)) then
    ⟨program (QBF.roundVars x.1) x.2, [0]⟩
  else ⟨⟨0, [(0, 0)], 0, []⟩, [0]⟩

section PolyTime
open ComputableInPolyTime
variable {γ : Type} {encIn : γ ↪ List Bool}

@[fun_prop]
theorem polyTime_vars {j : γ → ℕ} (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => vars (j x)) encIn (encList encNat) := by
  unfold vars
  fun_prop

@[fun_prop]
theorem polyTime_quantRule {N j : γ → ℕ} (hN : ComputableInPolyTime N encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => quantRule (N x) (j x)) encIn Spec.encRule := by
  have hpar : ComputableInPolyTime (fun x => decide (j x % 2 = 0)) encIn encBool :=
    decide_eq' (binary_mod' (unary_to_binary.comp hj) (const 2)) (const 0)
  unfold quantRule
  fun_prop

@[fun_prop]
theorem polyTime_domAtoms {N : γ → ℕ} (hN : ComputableInPolyTime N encIn encUnary) :
    ComputableInPolyTime (fun x => domAtoms (N x)) encIn (encList Spec.encAtom) := by
  unfold domAtoms
  fun_prop

@[fun_prop]
theorem polyTime_matrixRule {N m : γ → ℕ} (hN : ComputableInPolyTime N encIn encUnary)
    (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun x => matrixRule (N x) (m x)) encIn Spec.encRule := by
  unfold matrixRule
  fun_prop

@[fun_prop]
theorem polyTime_litAtom {xs : γ → List ℕ} {l : γ → ℕ × Bool}
    (hxs : ComputableInPolyTime xs encIn (encList encNat))
    (hl : ComputableInPolyTime l encIn (encPair encNat encBool)) :
    ComputableInPolyTime (fun x => litAtom (xs x) (l x)) encIn Spec.encAtom := by
  unfold litAtom
  fun_prop

@[fun_prop]
theorem polyTime_litRule {xs : γ → List ℕ} {i : γ → ℕ} {l : γ → ℕ × Bool}
    (hxs : ComputableInPolyTime xs encIn (encList encNat))
    (hi : ComputableInPolyTime i encIn encUnary)
    (hl : ComputableInPolyTime l encIn (encPair encNat encBool)) :
    ComputableInPolyTime (fun x => litRule (xs x) (i x) (l x)) encIn Spec.encRule := by
  unfold litRule
  fun_prop

@[fun_prop]
theorem polyTime_clauseRulesOf {xs : γ → List ℕ} {i : γ → ℕ} {c : γ → Clause ℕ}
    (hxs : ComputableInPolyTime xs encIn (encList encNat))
    (hi : ComputableInPolyTime i encIn encUnary)
    (hc : ComputableInPolyTime c encIn (encList (encPair encNat encBool))) :
    ComputableInPolyTime (fun x => clauseRulesOf (xs x) (i x) (c x)) encIn
      (encList Spec.encRule) := by
  unfold clauseRulesOf
  fun_prop

@[fun_prop]
theorem polyTime_clauseRules {xs : γ → List ℕ} {ψ : γ → CNF ℕ}
    (hxs : ComputableInPolyTime xs encIn (encList encNat))
    (hψ : ComputableInPolyTime ψ encIn encCNF) :
    ComputableInPolyTime (fun x => clauseRules (xs x) (ψ x)) encIn (encList Spec.encRule) := by
  unfold clauseRules
  unfold encCNF at hψ
  refine flatMapWithInput ((zipIdx _).comp hψ) ?_
  exact polyTime_clauseRulesOf (hxs.comp (fst _ _)) ((snd _ _).comp (snd _ _))
    ((fst _ _).comp (snd _ _))

@[fun_prop]
theorem polyTime_relDecls {N m : γ → ℕ} (hN : ComputableInPolyTime N encIn encUnary)
    (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun x => relDecls (N x) (m x)) encIn
      (encList (encPair encNat encNat)) := by
  unfold relDecls
  have h2 : ComputableInPolyTime (fun p : γ × ℕ => p.2) (encPair encIn encUnary) encNat :=
    unary_to_binary.comp (snd _ _)
  have hN' : ComputableInPolyTime (fun p : γ × ℕ => N p.1) (encPair encIn encUnary) encUnary :=
    hN.comp (fst _ _)
  refine listAppend' (mapWithInput (range.comp (unary_succ.comp hN)) (h2.prod h2))
    (mapWithInput (range.comp hm) (?_ : ComputableInPolyTime (fun p : γ × ℕ => (N p.1 + 1 + p.2, N p.1)) _ _))
  exact (unary_to_binary.comp (unary_add.comp ((unary_succ.comp hN').prod (snd _ _)))).prod
    (unary_to_binary.comp hN')

@[fun_prop]
theorem polyTime_program {xs : γ → List ℕ} {ψ : γ → CNF ℕ}
    (hxs : ComputableInPolyTime xs encIn (encList encNat))
    (hψ : ComputableInPolyTime ψ encIn encCNF) :
    ComputableInPolyTime (fun x => program (xs x) (ψ x)) encIn Spec.encProgram := by
  unfold program
  fun_prop

theorem polyTime_reduce : ComputableInPolyTime reduce encPrenexCNF Spec.enc := by
  unfold reduce QBF.roundVars encPrenexCNF
  simp only [List.decide_mem_eq_any]
  fun_prop

end PolyTime

end Hard
