import Proof.GadgetCount
import Proof.Membership
import CslibFrontier.Computability.Complexity.CookLevin.Counting
import CslibFrontier.Logics.Propositional.CNF.ModelCount.DenseRelabel
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

/-!
# The metric reduction from #SAT to MCS Counting on binary strings

A formula `φ` is first renamed densely (`ψ = φ.denseRelabel`, with variables `0, …, m-1`,
`m = numVars φ`). The gadget hypergraph `PK m ψ` is paired (`PH`), and the strings `S(H)` of the
paper (Section 4) are built for the paired hypergraph. Then

`#MCS(S(H)) = #MIS(pairing) + 1 = #IS(PK m ψ) + 1 ≡ #SAT(φ) + 1 (mod 2^(m+1))`,

and `#SAT(φ) < 2^(m+1)`, so `#SAT(φ) = (#MCS(S(H)) - 1) mod 2^(m+1)`.
-/

namespace MCSProof

open Turing.MultiTapeTM Cslib.Complexity Cslib.Logic.PL Problem

/-- The instance `S(H)` for the formula `ψ` over the variables `0, …, m-1`. -/
def redStrings (m : ℕ) (ψ : CNF ℕ) : Instance :=
  inst (2 * nK m) ((PH (PK m ψ) (nK m)).map (mask (2 * nK m)))

theorem count_redStrings {m : ℕ} {ψ : CNF ℕ} (hψ : ∀ v ∈ ψ.vars, v < m)
    (hψ' : ∀ v < m, v ∈ ψ.vars) :
    (Problem.count (redStrings m ψ) - 1) % 2 ^ (m + 1) = ψ.modelCount := by
  have hnK : 2 ≤ nK m := by unfold nK; omega
  rw [redStrings, count_inst (by omega)]
  · rw [Nat.add_sub_cancel, ncard_maxIndep_eq, card_maxIndep_PH]
    exact card_indep_mod (s := bsz m) rfl hψ hψ'
  · intro e he
    obtain ⟨E, -, rfl⟩ := List.mem_map.1 he
    exact length_mask _ _
  · intro h
    have : mask (2 * nK m) (pairH 0) ∈ (PH (PK m ψ) (nK m)).map (mask (2 * nK m)) :=
      List.mem_map.2 ⟨pairH 0, List.mem_append_right _
        (List.mem_map.2 ⟨0, List.mem_range.2 (by omega), rfl⟩), rfl⟩
    rw [h] at this
    simp at this
  · intro i hi
    refine ⟨mask (2 * nK m) (pairH (if i / 2 = 0 then 1 else 0)),
      List.mem_map.2 ⟨_, List.mem_append_right _
        (List.mem_map.2 ⟨_, List.mem_range.2 (by split_ifs <;> omega), rfl⟩), rfl⟩, ?_⟩
    rw [getElem?_mask, if_pos hi]
    simp only [pairH, Option.some.injEq, beq_eq_false_iff_ne]
    split_ifs <;> omega

/-! ### A form of the construction for the polynomial-time calculus -/

/-- The blocks `01 D(c)` of `S_E`. -/
def gE (c : Bool) : List Bool := false :: true :: dz c

/-- `S_E`, without pattern matching: drop the leading `01` of `01 D(e₀) 01 D(e₁) ⋯`. -/
def sE' (e : List Bool) : List Bool := (e.flatMap gE).drop 2

theorem sE'_eq (e : List Bool) : sE' e = sE e := by
  cases e with
  | nil => rfl
  | cons b rest => simp [sE', sE, gE, tailE]; rfl

/-- The masks of the paired gadget hypergraph, for `p = (m, ψ)`. -/
def redMasks (p : ℕ × CNF ℕ) : List (List Bool) :=
  ((List.range p.1).map fun i => (List.range (2 * (p.1 * (p.1 + 3) + 2))).map fun q =>
      (q % 2 == 0 && (q / 2 / (p.1 + 3) == i && decide (q / 2 % (p.1 + 3) < 2)))) ++
  ((List.range p.1).flatMap fun i => (List.range (p.1 + 1)).flatMap fun j =>
    [(List.range (2 * (p.1 * (p.1 + 3) + 2))).map fun q =>
      (q % 2 == 0 && (q / 2 / (p.1 + 3) == i &&
        (q / 2 % (p.1 + 3) == 0 || q / 2 % (p.1 + 3) == j + 2))),
     (List.range (2 * (p.1 * (p.1 + 3) + 2))).map fun q =>
      (q % 2 == 0 && (q / 2 / (p.1 + 3) == i &&
        (q / 2 % (p.1 + 3) == 1 || q / 2 % (p.1 + 3) == j + 2)))]) ++
  (p.2.map fun C => (List.range (2 * (p.1 * (p.1 + 3) + 2))).map fun q =>
      (q % 2 == 0 && (decide (q / 2 % (p.1 + 3) < 2) &&
        C.contains (q / 2 / (p.1 + 3), q / 2 % (p.1 + 3) == 1)))) ++
  [(List.range (2 * (p.1 * (p.1 + 3) + 2))).map fun q =>
      (q % 2 == 0 && q / 2 == p.1 * (p.1 + 3)),
   (List.range (2 * (p.1 * (p.1 + 3) + 2))).map fun q =>
      (q % 2 == 0 && q / 2 == p.1 * (p.1 + 3) + 1)] ++
  ((List.range (p.1 * (p.1 + 3) + 2)).map fun k =>
    (List.range (2 * (p.1 * (p.1 + 3) + 2))).map fun q => q / 2 == k)

/-- The instance `S(H)`, for `p = (m, ψ)`. -/
def redTM (p : ℕ × CNF ℕ) : Instance :=
  blk (List.replicate (2 * (p.1 * (p.1 + 3) + 2)) true) :: (redMasks p).map sE'

theorem redTM_eq (m : ℕ) (ψ : CNF ℕ) : redTM (m, ψ) = redStrings m ψ := by
  have hm : redMasks (m, ψ) = (PH (PK m ψ) (nK m)).map (mask (2 * nK m)) := by
    simp only [redMasks, PH, PK, PKs, List.map_append, List.map_map, List.map_flatMap,
      List.map_cons, List.map_nil, Function.comp_def]
    rfl
  rw [redTM, redStrings, inst, S0, hm]
  simp only [List.map_map, Function.comp_def, sE'_eq]
  rfl

abbrev encU : CNF ℕ ↪ List Bool := encList (encList (encPair encUnary encBool))

theorem computableInPolyTime_redMasks :
    ComputableInPolyTime redMasks (encPair encUnary encU) (encList encBits) := by
  unfold redMasks
  fun_prop

theorem computableInPolyTime_flatMap_bits (g : Bool → List Bool) :
    ComputableInPolyTime (fun u : List Bool => u.flatMap g) encBits encBits :=
  ComputableInPolyTime.flatMapToBitsWithInput (list := fun u => u) (f := fun _ b => g b)
    ComputableInPolyTime.bitsToList
    ((ComputableInPolyTime.of_finite g).comp (ComputableInPolyTime.snd _ _))

theorem computableInPolyTime_sE' : ComputableInPolyTime sE' encBits encBits := by
  unfold sE'
  exact ComputableInPolyTime.bitsDropWithInput (computableInPolyTime_flatMap_bits gE)
    (ComputableInPolyTime.const _)

theorem computableInPolyTime_S0 :
    ComputableInPolyTime (fun p : ℕ × CNF ℕ => blk (List.replicate (2 * (p.1 * (p.1 + 3) + 2)) true))
      (encPair encUnary encU) encBits := by
  have hn : ComputableInPolyTime (fun p : ℕ × CNF ℕ => 2 * (p.1 * (p.1 + 3) + 2))
      (encPair encUnary encU) encUnary := by fun_prop
  exact (computableInPolyTime_flatMap_bits _).comp ((ComputableInPolyTime.bitsReplicate true).comp hn)

theorem computableInPolyTime_redTM :
    ComputableInPolyTime redTM (encPair encUnary encU) (encList encBits) := by
  have h1 := computableInPolyTime_redMasks
  have h2 := computableInPolyTime_sE'
  have h3 := computableInPolyTime_S0
  have h4 : ComputableInPolyTime (fun p : ℕ × CNF ℕ => (redMasks p).map sE')
      (encPair encUnary encU) (encList encBits) := ComputableInPolyTime.map h2 |>.comp h1
  unfold redTM
  exact ComputableInPolyTime.cons' h3 h4

/-! ### The reduction -/

/-- The query map. -/
def query (φ : CNF ℕ) : Instance := redTM (φ.vars.toFinset.card, φ.denseRelabel)

/-- The recovery map. -/
def recover (p : CNF ℕ × ℕ) : ℕ := (p.2 - 1) % 2 ^ (p.1.vars.toFinset.card + 1)

theorem computableInPolyTime_query : ComputableInPolyTime query encCNF Spec.enc := by
  have h1 := SharpSAT.computableInPolyTime_card_vars
  have h2 := CNF.computableInPolyTime_denseRelabel_unary (W := ℕ) encNat
  have h3 : ComputableInPolyTime (fun φ : CNF ℕ => (φ.vars.toFinset.card, φ.denseRelabel))
      encCNF (encPair encUnary encU) := h1.prod h2
  exact computableInPolyTime_redTM.comp h3

theorem computableInPolyTime_recover :
    ComputableInPolyTime recover (encPair encCNF encNat) encNat := by
  have h1 := SharpSAT.computableInPolyTime_card_vars
  have hm : ComputableInPolyTime (fun p : CNF ℕ × ℕ => 2 ^ (p.1.vars.toFinset.card + 1))
      (encPair encCNF encNat) encNat :=
    ComputableInPolyTime.binary_two_pow.comp
      (ComputableInPolyTime.unary_succ.comp (h1.comp (ComputableInPolyTime.fst _ _)))
  have hs : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.2 - 1) (encPair encCNF encNat) encNat :=
    ComputableInPolyTime.binary_sub' (ComputableInPolyTime.snd _ _)
      (ComputableInPolyTime.const _)
  exact ComputableInPolyTime.binary_mod' hs hm

theorem sharpSAT_eq_recover (φ : CNF ℕ) : SharpSAT φ = recover (φ, Problem.count (query φ)) := by
  have hm : φ.denseRelabel.vars.toFinset = Finset.range φ.numVars := CNF.vars_denseRelabel_toFinset φ
  have hψ : ∀ v ∈ φ.denseRelabel.vars, v < φ.numVars := fun v hv => CNF.mem_vars_denseRelabel_lt φ hv
  have hψ' : ∀ v < φ.numVars, v ∈ φ.denseRelabel.vars := by
    intro v hv
    have : v ∈ φ.denseRelabel.vars.toFinset := by rw [hm]; exact Finset.mem_range.2 hv
    exact List.mem_toFinset.1 this
  have hc : φ.vars.toFinset.card = φ.numVars := rfl
  simp only [recover, query, hc, redTM_eq]
  rw [count_redStrings hψ hψ', CNF.modelCount_denseRelabel]
  rfl

/-- **#SAT reduces to MCS Counting on binary strings by a metric reduction.** -/
theorem metricReducible_SharpSAT_count :
    MetricReducible encCNF Spec.enc encNat encNat SharpSAT Problem.count :=
  ⟨query, recover, computableInPolyTime_query, computableInPolyTime_recover, sharpSAT_eq_recover⟩

end MCSProof
