import Spec
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Tactic.PolyTime

/-!
# The reduction from SAT (paper, full version, Appendix D, Proposition 16 case 2)

For a formula `φ` with `m` clauses and distinct variables `W = φ.distinctVars` (`n` of them),
the points are, in order, the clauses `f_0, …, f_{m-1}` (indices `0 … m-1`) and, for every
`k < n`, the triple `x_k, x_k^T, x_k^F` (indices `m + 3k, m + 3k + 1, m + 3k + 2`).
Adjacent points are at distance `1`, other distinct points at distance `2`, and `τ = 1`.
-/

namespace Proof

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime Problem

/-- Adjacency between point descriptors (directed; `entry` symmetrises it). A descriptor
`(kind, index)` has kind `0` is a clause `f_j` (index `j`), kind `1` the variable point
`x_k`, kind `2` the point `x_k^T`, kind `3` the point `x_k^F` (index `k`). -/
def adjD (φ : CNF ℕ) (p q : ℕ × ℕ) : Bool :=
  (decide (p.1 = 1) && (decide (q.1 = 2) || decide (q.1 = 3)) && decide (p.2 = q.2)) ||
  (decide (p.1 = 0) && (decide (q.1 = 2) || decide (q.1 = 3)) &&
    decide ((φ.distinctVars.getD q.2 0, decide (q.1 = 2)) ∈ φ.getD p.2 []))

/-- Distance between two point descriptors. -/
def entry (φ : CNF ℕ) (p q : ℕ × ℕ) : ℚ :=
  if p = q then 0 else if adjD φ p q || adjD φ q p then 1 else 2

/-- The list of point descriptors. -/
def points (φ : CNF ℕ) : List (ℕ × ℕ) :=
  (List.range φ.length).map (fun j => (0, j)) ++
    (List.range φ.distinctVars.length).flatMap (fun k => [(1, k), (2, k), (3, k)])

/-- The instance built from a formula: one `A₁`-cell on every clause point, one `A₂`-cell on
every variable point `x_k`. -/
def mainInst (φ : CNF ℕ) : Problem.Instance where
  numPoints := φ.length + 3 * φ.distinctVars.length
  dist := (points φ).map fun p => (points φ).map fun q => entry φ p q
  cells := (List.range φ.length).map (fun j => (Attr.A1, j)) ++
    (List.range φ.distinctVars.length).map (fun k => (Attr.A2, φ.length + 3 * k))
  tau := 1

/-- The fixed yes-instance used for formulas without clauses: the instance built from the
satisfiable formula `x₀`. -/
def yesInst : Problem.Instance := mainInst [[(0, true)]]

/-- The reduction. Formulas without clauses are satisfiable but would give a consistent
database, so they are sent to a fixed yes-instance. -/
def red (φ : CNF ℕ) : Problem.Instance :=
  if φ.length < 1 then yesInst else mainInst φ

/-! ### Polynomial time -/

theorem hW : ComputableInPolyTime (fun φ : CNF ℕ => φ.distinctVars) encCNF (encList encNat) :=
  SAT.computableInPolyTime_distinctVars

theorem hm : ComputableInPolyTime (fun φ : CNF ℕ => φ.length) encCNF encUnary :=
  SAT.computableInPolyTime_length id'

theorem hn : ComputableInPolyTime (fun φ : CNF ℕ => φ.distinctVars.length) encCNF encUnary :=
  (length_list _).comp hW

theorem hpoints : ComputableInPolyTime points encCNF (encList (encPair encUnary encUnary)) := by
  unfold points
  exact listAppend' (mapWithInput (range.comp hm) ((const 0).prod (snd _ _)))
    (flatMapWithInput (range.comp hn) (cons' ((const 1).prod (snd _ _))
      (cons' ((const 2).prod (snd _ _)) (cons' ((const 3).prod (snd _ _)) (const [])))))

abbrev encPt : ℕ × ℕ ↪ List Bool := encPair encUnary encUnary

theorem hadjD : ComputableInPolyTime (fun x : (CNF ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => adjD x.1.1 x.1.2 x.2)
    (encPair (encPair encCNF encPt) encPt) encBool := by
  unfold adjD
  fun_prop

theorem hentry : ComputableInPolyTime (fun x : (CNF ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => entry x.1.1 x.1.2 x.2)
    (encPair (encPair encCNF encPt) encPt) encRat := by
  unfold entry
  have hswap : ComputableInPolyTime (fun x : (CNF ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => adjD x.1.1 x.2 x.1.2)
      (encPair (encPair encCNF encPt) encPt) encBool :=
    hadjD.comp (((fst _ _).fst'.prod (snd _ _)).prod (fst _ _).snd')
  exact ite_decide (decide_eq' (fst _ _).snd' (snd _ _)) (const _)
    (ite (bool_or.comp (hadjD.prod hswap)) (const _) (const _))

theorem hdist : ComputableInPolyTime (fun φ => (points φ).map fun p => (points φ).map fun q => entry φ p q)
    encCNF (encList (encList encRat)) :=
  mapWithInput hpoints (mapWithInput (hpoints.comp (fst _ _)) hentry)

theorem hcells : ComputableInPolyTime (fun φ : CNF ℕ => (List.range φ.length).map (fun j => (Attr.A1, j)) ++
    (List.range φ.distinctVars.length).map (fun k => (Attr.A2, φ.length + 3 * k)))
    encCNF (encList (encPair Spec.encAttr encNat)) := by
  refine listAppend' (mapWithInput (range.comp hm) ((const _).prod (unary_to_binary.comp (snd _ _))))
    (mapWithInput (range.comp hn) ((const _).prod (unary_to_binary.comp ?_)))
  exact unary_add' (hm.comp (fst _ _)) (unary_mul' (const 3) (snd _ _))

theorem hmain : ComputableInPolyTime mainInst encCNF Spec.enc := by
  have h : ComputableInPolyTime (fun φ => Spec.toTuple (mainInst φ)) encCNF Spec.encTuple := by
    refine (unary_to_binary.comp (unary_add' hm (unary_mul' (const 3) hn))).prod
      (hdist.prod (hcells.prod (const _)))
  exact h.of_enc_eq fun _ => rfl

theorem hred : ComputableInPolyTime red encCNF Spec.enc := by
  unfold red
  exact ite_decide (unary_lt' hm (const 1)) (const _) hmain

end Proof
