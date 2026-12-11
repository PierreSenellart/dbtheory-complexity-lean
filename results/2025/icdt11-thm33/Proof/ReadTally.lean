import Proof.ReadSym

/-!
# Reading the interpreted structure: symbol indices of nodes
-/

set_option linter.unusedSectionVars false

noncomputable section

open Classical

namespace Red

open FirstOrder Language Structure DescriptiveComplexity Pcp Spec

variable {A : Type} [Language.pcp.Structure A] [LinearOrder A]

instance [Finite A] : Finite (B A) := interp.mapRel_finite A

/-- The letter at `p` in the word of `d`. -/
def letterAt (b : Bool) (d p : A) : A := if h : ∃ c, At b d p c then Classical.choose h else d

theorem letterAt_spec {b : Bool} {d p : A} (h : Used b d p) : At b d p (letterAt b d p) := by
  have h' : ∃ c, At b d p c := h
  unfold letterAt
  rw [dif_pos h']
  exact Classical.choose_spec h'

theorem at_fun (hG : Global A) {b : Bool} {d p c c' : A} (h : At b d p c) (h' : At b d p c') :
    c = c' := by
  cases b
  · exact hG.1.uAt_fun d p c c' h h'
  · exact hG.1.vAt_fun d p c c' h h'

/-- The symbol kind of a tag. -/
def Tag.symKind : Tag → SK
  | .mark _ _ _ t => t
  | .sym t => t
  | _ => .eps

section Tally

variable {mn : A} (hmn : IsMin mn)

/-- The symbol element of a node with label `lab` at `(d, p)`. -/
def sigmaOf : Label → A → A → B A
  | .sym s, d, _ => symE hmn s d
  | .letter b, d, p => symE hmn .u (letterAt b d p)
  | .var _, _, _ => symE hmn .eps mn

variable (hG : Global A)
include hmn hG

theorem markLt_iff {lab : Label} {d p : A} (hld : LabDom lab d p) (hv : lab.isVar = false)
    {t : SK} {a : A} (ha : t ≠ .u → IsMin a) :
    MarkLt lab t d p a ↔ Lt (symE hmn t a) (sigmaOf hmn lab d p) := by
  cases lab with
  | var y => simp [Label.isVar] at hv
  | sym s' =>
    simp only [MarkLt, sigmaOf]
    rw [lt_symE hmn hG]
    by_cases hs : s' = .u
    · subst hs
      by_cases ht : t = .u
      · subst ht; simp
      · simp only [ite_true, ht, ite_false, true_iff]
        left
        cases t <;> simp_all [SK.rank]
    · simp only [hs, ite_false]
      constructor
      · exact Or.inl
      · rintro (h | ⟨rfl, rfl, _⟩)
        · exact h
        · exact absurd rfl hs
  | letter b =>
    simp only [MarkLt, sigmaOf]
    rw [lt_symE hmn hG]
    have hc := letterAt_spec (b := b) (d := d) (p := p) hld
    by_cases ht : t = .u
    · subst ht
      simp only [ite_true, lt_irrefl, true_and, false_or]
      constructor
      · rintro ⟨c, hc', h⟩
        rw [at_fun hG hc hc']
        exact h
      · intro h
        exact ⟨_, hc, h⟩
    · simp only [ht, ite_false, true_iff]
      left
      cases t <;> simp_all [SK.rank]

variable [Finite A] {l : List (B A)} (hl : Spec.Enumerates l)
include hl

theorem markOf_iff {m n : B A} {k : RK} {s : Bool} {i : NId} (hn : tg n = .node k s i) :
    TRWMarkOf m n ↔ tg m = .mark k s i (tg m).symKind ∧ co m 0 = co n 0 ∧ co m 1 = co n 1 := by
  rw [rel_markOf, hn]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨k', s', i', u, hm, hn'⟩ := markOfB_cases h1
    simp only [Tag.node.injEq] at hn'
    obtain ⟨rfl, rfl, rfl⟩ := hn'
    exact ⟨by rw [hm]; rfl, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rw [h1]
    simp [markOfB]

/-- **The number of tally elements of a node is the index of its symbol.** -/
theorem tally_eq {n : B A} {k : RK} {s : Bool} {i : NId} (hn : tg n = .node k s i)
    {lab : Label} (hlab : labelOf k s i = some lab) (hv : lab.isVar = false) :
    tallyOf (relOf (B A)) l n = idx l (sigmaOf hmn lab (co n 0) (co n 1)) := by
  have := Fintype.ofFinite (B A)
  have hd := dom_of n
  rw [hn] at hd
  obtain ⟨lab', hl', hrk, hld⟩ := nodeDom_lab hd.1
  rw [hlab] at hl'
  cases hl'
  rw [idx_eq_count hmn hG hl (by cases lab <;> exact symE_sym hmn hG hl _ _)]
  unfold tallyOf
  rw [length_filter hG hl, length_filter hG hl]
  apply Finset.card_nbij (fun m => symE hmn (tg m).symKind (co m 2))
  · intro m hm
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      relOf_iff, Finset.mem_filter] at hm ⊢
    obtain ⟨h1, h0, h1'⟩ := (markOf_iff hmn hG hl hn).mp hm
    have dm := dom_of m
    rw [h1] at dm
    obtain ⟨_, ha, hlt⟩ := dm
    rw [hlab] at hlt
    refine decide_eq_true ⟨symE_sym hmn hG hl _ _, ?_⟩
    rw [← markLt_iff hmn hG hld hv (fun h => by simpa [h] using ha), h0.symm, h1'.symm]
    exact hlt
  · intro m hm m' hm' heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, relOf_iff] at hm hm'
    obtain ⟨h1, h0, h1'⟩ := (markOf_iff hmn hG hl hn).mp hm
    obtain ⟨g1, g0, g1'⟩ := (markOf_iff hmn hG hl hn).mp hm'
    obtain ⟨ht, hu⟩ := (symE_eq_iff hmn).mp heq
    refine ext' (h1.trans (ht ▸ g1.symm)) ?_
    funext j
    fin_cases j
    · exact h0.trans g0.symm
    · exact h1'.trans g1'.symm
    · by_cases htu : (tg m).symKind = .u
      · exact hu htu
      · have dm := dom_of m
        have dm' := dom_of m'
        rw [h1] at dm
        rw [g1] at dm'
        have a1 := dm.2.1
        have a2 := dm'.2.1
        simp only [htu, ite_false] at a1
        simp only [← ht, htu, ite_false] at a2
        exact isMin_eq a1 a2
  · intro y hy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      decide_eq_true_eq] at hy
    obtain ⟨hsy, hlt⟩ := hy
    obtain ⟨t, htg⟩ : ∃ t, tg y = .sym t := by
      rw [rel_sym] at hsy
      cases e : tg y <;> rw [e] at hsy <;> simp_all [Tag.symB]
    have hy' := symE_of_tg hmn htg
    set a' := if t = .u then co y 0 else mn with ha'
    have hy2 : y = symE hmn t a' := by
      rw [hy', symE_eq_iff]
      exact ⟨rfl, fun h => by simp [ha', h]⟩
    have ha2 : t ≠ .u → IsMin a' := fun h => by simp [ha', h, hmn]
    rw [hy2] at hlt
    have hmk := (markLt_iff hmn hG hld hv ha2).mpr hlt
    refine ⟨mk (.mark k s i t) ![co n 0, co n 1, a'] ⟨hd.1, ?_, ?_⟩, ?_, ?_⟩
    · by_cases h : t = .u
      · simp [h]
      · simp only [h, ite_false]; exact ha2 h
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons]
      rw [hlab]
      exact hmk
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, relOf_iff]
      exact (markOf_iff hmn hG hl hn).mpr ⟨rfl, rfl, rfl⟩
    · rw [hy2]
      rfl

end Tally

end Red

end
