import Proof.Hard.Program
import Proof.Hard.Counter

/-! # The database built from a formula -/

namespace Proof.Hard
open Problem Cslib Cslib.Logic.PL

variable (ps : List (ℕ × ℕ)) (ψ : CNF ℕ)

/-- The variables of the rounds. -/
def vs : List ℕ := QBF.roundVars ps

/-- The number of quantified variables. -/
def NN : ℕ := 2 * ps.length

def lastOcc (j : ℕ) : Bool := !((vs ps).drop (j + 1)).contains ((vs ps).getD j 0)

def litAtoms (ci : List (ℕ × Bool) × ℕ) : List GroundAtom :=
  ci.1.map fun l => ⟨if l.2 then rPos else rNeg, [3 * (ci.2 + 1) + 1, 3 * l.1 + 2]⟩

def facts : List GroundAtom :=
  (List.range (NN ps)).map (fun j => ⟨rBit, [3 * (j + 1)]⟩) ++
  (List.range (NN ps)).map (fun j => ⟨rSucc, [3 * j, 3 * (j + 1)]⟩) ++
  [⟨rLast, [3 * NN ps]⟩, ⟨rRoot, [0]⟩] ++
  (List.range (NN ps)).map (fun j => ⟨if j % 2 = 0 then rQEx else rQAll, [3 * j]⟩) ++
  [⟨rCStart, [1]⟩] ++
  (List.range ψ.length).map (fun i => ⟨rCNext, [3 * i + 1, 3 * (i + 1) + 1]⟩) ++
  [⟨rCLast, [3 * ψ.length + 1]⟩] ++
  ψ.zipIdx.flatMap litAtoms ++
  ((List.range (NN ps)).filter (lastOcc ps)).map
    (fun j => ⟨rVar, [3 * (j + 1), 3 * (vs ps).getD j 0 + 2]⟩)

def inst : Instance := ⟨0, [facts ps ψ, []], [], 0⟩

/-! ### Facts -/

theorem fact_inst (t : ℤ) (R : ℕ) (args : List ℕ) :
    (inst ps ψ).Fact t R args ↔ t = 0 ∧ (⟨R, args⟩ : GroundAtom) ∈ facts ps ψ := by
  simp only [Instance.Fact, inst]
  constructor
  · rintro ⟨i, hi, s, hs, ha⟩
    rcases i with _ | _ | i
    · simp at hs; subst hs; exact ⟨by simpa using hi.symm, ha⟩
    · simp at hs; subst hs; simp at ha
    · simp at hs
  · rintro ⟨rfl, ha⟩
    exact ⟨0, by simp, _, rfl, ha⟩

theorem mem_litAtoms_flat (R : ℕ) (args : List ℕ) :
    (⟨R, args⟩ : GroundAtom) ∈ ψ.zipIdx.flatMap litAtoms ↔
      ∃ i < ψ.length, ∃ l ∈ ψ.getD i [], R = (if l.2 then rPos else rNeg) ∧
        args = [3 * (i + 1) + 1, 3 * l.1 + 2] := by
  simp only [List.mem_flatMap, litAtoms, List.mem_map, GroundAtom.mk.injEq]
  constructor
  · rintro ⟨⟨c, i⟩, hci, l, hl, h1, h2⟩
    rw [List.mem_zipIdx_iff_getElem?] at hci
    have hi : i < ψ.length := by
      by_contra h; rw [List.getElem?_eq_none (by omega)] at hci; cases hci
    refine ⟨i, hi, l, ?_, h1.symm, h2.symm⟩
    rw [List.getD_eq_getElem?_getD, hci]; exact hl
  · rintro ⟨i, hi, l, hl, h1, h2⟩
    refine ⟨(ψ[i], i), ?_, l, ?_, h1.symm, h2.symm⟩
    · rw [List.mem_zipIdx_iff_getElem?]; simp [hi]
    · rwa [List.getD_eq_getElem _ _ hi] at hl

section Mem

variable {ps ψ}

/-- Unfold the names of the relation symbols. -/
macro "unfold_rels" : tactic => `(tactic| simp only [rBit, rSucc, rLast, rRoot, rQEx, rQAll,
  rCStart, rCNext, rCLast, rPos, rNeg, rVar, rOne, rZero, rBE, rNBE, rSat, rSatUpTo, rFin, rAcc,
  rDone, rG] at *)

theorem mem_facts_ne (R : ℕ) (args : List ℕ) (h : 11 < R) :
    (⟨R, args⟩ : GroundAtom) ∉ facts ps ψ := by
  intro hm
  simp only [facts, List.mem_append, List.mem_map, List.mem_range, GroundAtom.mk.injEq,
    List.mem_cons, List.not_mem_nil, or_false, mem_litAtoms_flat, List.mem_filter, or_assoc] at hm
  rcases hm with ⟨j, _, h1, _⟩ | ⟨j, _, h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨j, _, h1, _⟩ |
    ⟨h1, _⟩ | ⟨i, _, h1, _⟩ | ⟨h1, _⟩ | ⟨i, _, l, _, h1, _⟩ | ⟨j, _, h1, _⟩ <;>
    (try split_ifs at h1) <;> unfold_rels <;> omega

macro "facts_simp" : tactic => `(tactic| (
  simp only [facts, List.mem_append, List.mem_map, List.mem_range, GroundAtom.mk.injEq,
    List.mem_cons, List.not_mem_nil, or_false, mem_litAtoms_flat, List.mem_filter, or_assoc];
  constructor;
  · intro hm
    rcases hm with ⟨j, hj, h1, h2⟩ | ⟨j, hj, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨j, hj, h1, h2⟩ | ⟨h1, h2⟩ | ⟨j, hj, h1, h2⟩ | ⟨h1, h2⟩ | ⟨j, hj, l, hl, h1, h2⟩ |
      ⟨j, hj, h1, h2⟩ <;> (try split_ifs at h1) <;> (try unfold_rels) <;> (try omega) <;> aesop
  · intro hm; aesop))

theorem mem_facts_bit (args : List ℕ) :
    (⟨rBit, args⟩ : GroundAtom) ∈ facts ps ψ ↔ ∃ j < NN ps, args = [3 * (j + 1)] := by
  facts_simp

theorem mem_facts_succ (args : List ℕ) :
    (⟨rSucc, args⟩ : GroundAtom) ∈ facts ps ψ ↔ ∃ j < NN ps, args = [3 * j, 3 * (j + 1)] := by
  facts_simp

theorem mem_facts_last (args : List ℕ) :
    (⟨rLast, args⟩ : GroundAtom) ∈ facts ps ψ ↔ args = [3 * NN ps] := by
  facts_simp

theorem mem_facts_root (args : List ℕ) :
    (⟨rRoot, args⟩ : GroundAtom) ∈ facts ps ψ ↔ args = [0] := by
  facts_simp

theorem mem_facts_qex (args : List ℕ) :
    (⟨rQEx, args⟩ : GroundAtom) ∈ facts ps ψ ↔ ∃ j < NN ps, j % 2 = 0 ∧ args = [3 * j] := by
  facts_simp

theorem mem_facts_qall (args : List ℕ) :
    (⟨rQAll, args⟩ : GroundAtom) ∈ facts ps ψ ↔ ∃ j < NN ps, j % 2 ≠ 0 ∧ args = [3 * j] := by
  facts_simp

theorem mem_facts_cstart (args : List ℕ) :
    (⟨rCStart, args⟩ : GroundAtom) ∈ facts ps ψ ↔ args = [1] := by
  facts_simp

theorem mem_facts_cnext (args : List ℕ) :
    (⟨rCNext, args⟩ : GroundAtom) ∈ facts ps ψ ↔
      ∃ i < ψ.length, args = [3 * i + 1, 3 * (i + 1) + 1] := by
  facts_simp

theorem mem_facts_clast (args : List ℕ) :
    (⟨rCLast, args⟩ : GroundAtom) ∈ facts ps ψ ↔ args = [3 * ψ.length + 1] := by
  facts_simp

theorem mem_facts_pos (args : List ℕ) :
    (⟨rPos, args⟩ : GroundAtom) ∈ facts ps ψ ↔
      ∃ i < ψ.length, ∃ v, (v, true) ∈ ψ.getD i [] ∧ args = [3 * (i + 1) + 1, 3 * v + 2] := by
  facts_simp

theorem mem_facts_neg (args : List ℕ) :
    (⟨rNeg, args⟩ : GroundAtom) ∈ facts ps ψ ↔
      ∃ i < ψ.length, ∃ v, (v, false) ∈ ψ.getD i [] ∧ args = [3 * (i + 1) + 1, 3 * v + 2] := by
  facts_simp

theorem mem_facts_var (args : List ℕ) :
    (⟨rVar, args⟩ : GroundAtom) ∈ facts ps ψ ↔
      ∃ j < NN ps, lastOcc ps j = true ∧ args = [3 * (j + 1), 3 * (vs ps).getD j 0 + 2] := by
  facts_simp

end Mem

end Proof.Hard
