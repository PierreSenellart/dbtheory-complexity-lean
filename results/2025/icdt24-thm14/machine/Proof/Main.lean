import Proof.Correct

/-! # Side conditions and the main theorem -/

open Problem Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

namespace Thm14

theorem labels_node {α : Type} (a : α) (cs : List (OTree α)) :
    (OTree.node a cs).labels = a :: OTree.labelsList cs := by
  simp [OTree.labels]

theorem labelsList_eq {α : Type} (cs : List (OTree α)) :
    OTree.labelsList cs = cs.flatMap OTree.labels := by
  induction cs with
  | nil => simp [OTree.labelsList]
  | cons c cs ih => simp [OTree.labelsList, ih]

theorem leavesOnlyList_iff {α : Type} (P : α → Prop) (cs : List (OTree α)) :
    OTree.LeavesOnlyList P cs ↔ ∀ c ∈ cs, OTree.LeavesOnly P c := by
  induction cs with
  | nil => simp [OTree.LeavesOnlyList]
  | cons c cs ih => simp [OTree.LeavesOnlyList, ih]

theorem leavesOnly_node {α : Type} (P : α → Prop) (a : α) (cs : List (OTree α)) :
    OTree.LeavesOnly P (.node a cs) ↔ (P a → cs = []) ∧ ∀ c ∈ cs, OTree.LeavesOnly P c := by
  simp [OTree.LeavesOnly, leavesOnlyList_iff]

theorem leavesOnly_leafP (P : PLabel → Prop) (l : PLabel) : OTree.LeavesOnly P (leafP l) := by
  simp [leafP, leavesOnly_node]

abbrev WFP : PLabel → Prop := fun l => (∃ X, l = .tvar X) ∨ (∃ Z, l = .ivar Z)

theorem wf_body (φ : CNF ℕ) : (body φ).WellFormed := by
  unfold Pattern.WellFormed body
  rw [leavesOnly_node]
  refine ⟨fun h => by simp at h, ?_⟩
  intro c hc
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hc
  rw [clausePat, leavesOnly_node]
  refine ⟨fun h => by simp at h, ?_⟩
  intro d hd
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | ⟨l, -, rfl⟩ | rfl <;> exact leavesOnly_leafP _ _

theorem wf_head : head.WellFormed := by
  simp [Pattern.WellFormed, head, leavesOnly_node]

theorem ivarCount_eq (p : Pattern) (Z : ℕ) :
    p.ivarCount Z = p.labels.countP (fun l => decide (l = .ivar Z)) := by
  simp [Pattern.ivarCount, List.countP_eq_length_filter]

theorem count_clausePat (c : Clause ℕ) (j Z : ℕ) :
    (clausePat c j).labels.countP (fun l => decide (l = .ivar Z)) =
      (if Z = 2 * j + 2 then 1 else 0) + (if Z = 2 * j + 3 then 1 else 0) := by
  have hmap : (c.map fun l => (leafP (.nvar l.1) : Pattern)).flatMap OTree.labels =
      c.map fun l => PLabel.nvar l.1 := by
    induction c with
    | nil => rfl
    | cons l c ih =>
      simp only [List.map_cons, List.flatMap_cons, leafP, labels_node, labelsList_eq,
        List.flatMap_nil, List.cons_append, List.nil_append] at ih ⊢
      rw [ih]
  have hn : (c.map fun l => PLabel.nvar l.1).countP (fun l => decide (l = .ivar Z)) = 0 := by
    simp
  rw [clausePat, labels_node, labelsList_eq, List.flatMap_cons, List.flatMap_append, hmap]
  simp only [leafP, labels_node, labelsList_eq, List.flatMap_cons, List.flatMap_nil,
    List.countP_cons, List.countP_append, hn, List.countP_nil, List.append_nil]
  by_cases h1 : Z = 2 * j + 2 <;> by_cases h2 : Z = 2 * j + 3 <;> simp [h1, h2]
  omega

theorem count_clauses (Z : ℕ) (φ : CNF ℕ) (k : ℕ) :
    let n := (((φ.zipIdx k).map fun p => clausePat p.1 p.2).flatMap OTree.labels).countP
      (fun l => decide (l = .ivar Z))
    n ≤ 1 ∧ (Z < 2 * k + 2 → n = 0) := by
  induction φ generalizing k with
  | nil => simp
  | cons c φ ih =>
    obtain ⟨h1, h2⟩ := ih (k + 1)
    simp only [List.zipIdx_cons, List.map_cons, List.flatMap_cons, List.countP_append,
      count_clausePat] at h1 h2 ⊢
    constructor
    · by_cases ha : Z < 2 * (k + 1) + 2
      · have := h2 ha
        split_ifs <;> omega
      · split_ifs <;> omega
    · intro hZ
      have := h2 (by omega)
      split_ifs <;> omega

theorem ivarCount_body (φ : CNF ℕ) (Z : ℕ) : (body φ).ivarCount Z ≤ 1 := by
  rw [ivarCount_eq, body, labels_node, labelsList_eq, List.countP_cons]
  have := (count_clauses Z φ 0).1
  simpa using this

theorem isYes_good_iff (φ : CNF ℕ) (hlen : ∀ c ∈ φ, c.length = 3)
    (hpos : ∀ c ∈ φ, ∀ l ∈ c, l.2 = true) :
    IsYes (good φ) ↔ φ.OneSatisfiable := by
  rw [oneSat_iff φ hlen hpos, ← transforms_good_iff]
  simp only [IsYes, good]
  refine ⟨fun h => h.2.2.2.2, fun h => ⟨wf_body φ, wf_head, ?_, ?_, h⟩⟩
  · intro l hl hv
    simp [head, labels_node, labelsList_eq] at hl
    subst hl
    exact hv.elim
  · intro Z
    refine ⟨ivarCount_body φ Z, ?_⟩
    simp [ivarCount_eq, head, labels_node, labelsList_eq]

theorem not_isYes_bad : ¬ IsYes bad := by
  rintro ⟨-, -, -, -, θ, h⟩
  rcases h with ⟨h, -⟩ | h
  · rw [bad, head, matchTree_lab_iff] at h
    obtain ⟨cs, h, -⟩ := h
    simp at h
  · exact not_inContext_leaf _ _ _ h

theorem reduce_correct (φ : CNF ℕ) :
    φ ∈ PositiveOneInExactThreeSAT ↔ reduce φ ∈ {i | IsYes i} := by
  change _ ↔ IsYes (reduce φ)
  rw [PositiveOneInExactThreeSAT.mem_iff_syntaxCheck, reduce]
  split
  · next hs =>
    obtain ⟨hc, hp⟩ := (PositiveOneInExactThreeSAT.syntaxCheck_iff φ).1 hs
    rw [OneSAT.positiveCheck_iff] at hp
    rw [isYes_good_iff φ (fun c h => (hc c h).1) hp]
    simp [OneSAT, hs]
  · next hs =>
    simp only [Bool.not_eq_true] at hs
    simp only [hs, Bool.false_eq_true, false_and, false_iff]
    exact not_isYes_bad

end Thm14

theorem Thm14.mainStatement : MainStatement :=
  PositiveOneInExactThreeSAT_npHard.trans ⟨reduce, reduce_poly, reduce_correct⟩
