import Proof.Sort
import CslibFrontier.Computability.Complexity.Problems.MaxCut.Simple
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Tactic.PolyTime

/-!
# The reduction from SIMPLE MAX CUT (Appendix K of the paper) and its cost

Vertices `v` of the graph become constants `v + 1`; the fresh constant `⊥` is `0`; the constant
`d` (distinct from `c₁` and `c₂`) is `c₁ + c₂ + 1`. The values are `s = 0`, `t = -1` and
`m = (number of edge facts) + 1`.
-/

open Cslib.Complexity Turing.MultiTapeTM

namespace ProofRed

/-- The constant `d`, distinct from `c₁` and `c₂`. -/
def dC (q : Problem.Param) : ℕ := q.c₁ + q.c₂ + 1

/-- `S(⊥, c)` and `S(v, c)`, `S(v, d)` for every vertex `v`. -/
def sL (c d : ℕ) (x : SimpleMaxCutInstance) : List (ℕ × ℕ) :=
  (0, c) :: (x.graph.vertices.map (fun v => (v+1, c)) ++ x.graph.vertices.map (fun v => (v+1, d)))

/-- `T(u, v, -1)` for adjacent declared vertices `u`, `v` (both orientations). -/
def edgeL (x : SimpleMaxCutInstance) : List (ℕ × ℕ × ℤ) :=
  x.graph.vertices.flatMap (fun u =>
    (x.graph.vertices.filter (fun v => x.graph.adjBool u v)).map (fun v => (u+1, v+1, (-1:ℤ))))

/-- The large value `m`. -/
def mVal (x : SimpleMaxCutInstance) : ℕ := (edgeL x).length + 1

/-- `T(v, v, m)` for every vertex `v`. -/
def diagL (x : SimpleMaxCutInstance) : List (ℕ × ℕ × ℤ) :=
  x.graph.vertices.map (fun v => (v+1, v+1, ((mVal x : ℕ) : ℤ)))

/-- All `T`-facts, including `T(⊥, ⊥, 0)`. -/
def tL (x : SimpleMaxCutInstance) : List (ℕ × ℕ × ℤ) :=
  (0, 0, 0) :: (edgeL x ++ diagL x)

/-- The reduction. -/
def red (q : Problem.Param) (x : SimpleMaxCutInstance) : Problem.Instance :=
  ⟨⟨(sL q.c₁ (dC q) x).toFinset, (sL q.c₂ (dC q) x).toFinset, (tL x).toFinset⟩,
    -((x.bound : ℕ) : ℤ)⟩

theorem sL_poly (c d : ℕ) :
    ComputableInPolyTime (sL c d) encSimpleMaxCut (encList (encPair encNat encNat)) :=
  ComputableInPolyTime.cons' (ComputableInPolyTime.const _)
    (ComputableInPolyTime.listAppend' (by fun_prop) (by fun_prop))

@[fun_prop] theorem edgeL_poly :
    ComputableInPolyTime edgeL encSimpleMaxCut (encList (encPair encNat (encPair encNat encIntBin))) := by
  unfold edgeL; fun_prop

@[fun_prop] theorem diagL_poly :
    ComputableInPolyTime diagL encSimpleMaxCut (encList (encPair encNat (encPair encNat encIntBin))) := by
  unfold diagL mVal; fun_prop

theorem tL_poly :
    ComputableInPolyTime tL encSimpleMaxCut (encList (encPair encNat (encPair encNat encIntBin))) :=
  ComputableInPolyTime.cons' (ComputableInPolyTime.const _)
    (ComputableInPolyTime.listAppend' edgeL_poly diagL_poly)

theorem bound_poly :
    ComputableInPolyTime (fun x : SimpleMaxCutInstance => -((x.bound : ℕ) : ℤ)) encSimpleMaxCut
      encIntBin := by
  fun_prop

theorem encList_map {α : Type} (e : α ↪ List Bool) (l : List α) :
    encList encBits (l.map e) = encList e l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, encList_cons, ih]; rfl

theorem map_poly {α : Type} {e : α ↪ List Bool} {L : SimpleMaxCutInstance → List α}
    (h : ComputableInPolyTime L encSimpleMaxCut (encList e)) :
    ComputableInPolyTime (fun x => (L x).map e) encSimpleMaxCut (encList encBits) :=
  h.of_enc_eq fun x => encList_map e (L x)

/-- The intermediate representation: the sorted code lists and the bound. -/
def mid (q : Problem.Param) (x : SimpleMaxCutInstance) :
    List (List Bool) × List (List Bool) × List (List Bool) × ℤ :=
  (ProofSort.sortCodes ((sL q.c₁ (dC q) x).map Spec.encSFact),
    ProofSort.sortCodes ((sL q.c₂ (dC q) x).map Spec.encSFact),
    ProofSort.sortCodes ((tL x).map Spec.encTFact), -((x.bound : ℕ) : ℤ))

theorem mid_poly (q : Problem.Param) :
    ComputableInPolyTime (mid q) encSimpleMaxCut
      (encPair (encList encBits) (encPair (encList encBits) (encPair (encList encBits) encIntBin))) := by
  have h1 := ProofSort.sortCodes_poly.comp (map_poly (e := Spec.encSFact) (sL_poly q.c₁ (dC q)))
  have h2 := ProofSort.sortCodes_poly.comp (map_poly (e := Spec.encSFact) (sL_poly q.c₂ (dC q)))
  have h3 := ProofSort.sortCodes_poly.comp (map_poly (e := Spec.encTFact) tL_poly)
  exact h1.prod (h2.prod (h3.prod bound_poly))

theorem encFinset_toFinset {α : Type} [DecidableEq α] (e : α ↪ List Bool) (l : List α) :
    Spec.encFinset e l.toFinset = encList encBits (ProofSort.sortCodes (l.map e)) := by
  rw [ProofSort.sortCodes_eq]
  change encList encBits ((l.toFinset.map e).sort (· ≤ ·)) = _
  congr 2
  rw [Finset.map_eq_image]
  ext y
  simp

theorem red_poly (q : Problem.Param) :
    ComputableInPolyTime (red q) encSimpleMaxCut Spec.enc :=
  (mid_poly q).of_enc_eq fun x => by
    change Spec.encTuple _ = _
    simp only [Spec.encTuple, Spec.toTuple, red, mid, encPair_apply, encFinset_toFinset]

end ProofRed
