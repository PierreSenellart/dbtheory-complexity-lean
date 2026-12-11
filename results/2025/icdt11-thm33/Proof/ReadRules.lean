import Proof.ReadPat

/-!
# Reading the interpreted structure: the instance read is the TRS of the reduction
-/

set_option linter.unusedSectionVars false

noncomputable section

open Classical

namespace Red

open FirstOrder Language Structure DescriptiveComplexity Pcp Spec Problem

variable {A : Type} [Language.pcp.Structure A] [LinearOrder A]

section Rules

variable {mn : A} (hmn : IsMin mn) (hG : Global A) [Finite A] {l : List (B A)}
  (hl : Spec.Enumerates l)

/-- The rule read off a rule element of family `k` at `d`. -/
def ruleAt (k : RK) (d : A) : Rule :=
  ⟨nodePat hmn hG l (tmpl k false) .root d mn, nodePat hmn hG l (tmpl k true) .root d mn⟩

include hmn hG hl

theorem find_root (side : Bool) {r : B A} {k : RK} (hr : tg r = .rule k) :
    ∃ h, l.find? (fun n => relOf (B A) (if side then trwRhs else trwLhs) ![r, n]) =
      some (nodeE hmn k side .root (co r 0) mn h) := by
  have hd := dom_of r
  rw [hr] at hd
  obtain ⟨s', hs'⟩ := root_label k side
  have hN : NodeDom k side .root (co r 0) mn := nodeDom_of_lab hs' hd.1 hmn
  refine ⟨hN, ?_⟩
  set x := nodeE hmn k side .root (co r 0) mn hN
  have hpx : ∀ y, relOf (B A) (if side then trwRhs else trwLhs) ![r, y] = true ↔ y = x := by
    intro y
    rw [relOf_iff]
    have key : RelMap (if side then trwRhs else trwLhs) ![r, y] ↔
        rootB side (tg r) (tg y) = true ∧ co r 0 = co y 0 := by
      cases side
      · exact rel_lhs r y
      · exact rel_rhs r y
    rw [key, eq_nodeE_iff hmn hG hl, hr]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨k', hk, hy⟩ := rootB_cases h1
      simp only [Tag.rule.injEq] at hk
      subst hk
      refine ⟨hy, h2.symm, ?_⟩
      have dy := dom_of y
      rw [hy] at dy
      obtain ⟨lab, hl', _, hld⟩ := nodeDom_lab dy.1
      rw [hs'] at hl'
      cases hl'
      exact isMin_eq hld hmn
    · rintro ⟨h1, h2, _⟩
      rw [h1]
      exact ⟨by simp [rootB], h2.symm⟩
  cases hf : l.find? (fun n => relOf (B A) (if side then trwRhs else trwLhs) ![r, n]) with
  | none =>
    have := List.find?_eq_none.mp hf x (mem_l hG hl x)
    simp [(hpx x).mpr rfl] at this
  | some y =>
    have := List.find?_some hf
    rw [(hpx y).mp this]

theorem readRoot_eq (side : Bool) {r : B A} {k : RK} (hr : tg r = .rule k) :
    readRoot (relOf (B A)) l (if side then trwRhs else trwLhs) r =
      nodePat hmn hG l (tmpl k side) .root (co r 0) mn := by
  obtain ⟨h, hf⟩ := find_root hmn hG hl side hr
  unfold readRoot
  rw [hf]
  simp only
  rw [readPat_eq hmn hG hl l.length _ k side .root rfl (cntAfter_lt_length hG hl _)]
  rfl

theorem mem_rules_iff (ρ : Rule) :
    ρ ∈ (readInstance (relOf (B A)) l).rules ↔ ∃ k d, RkDom k d ∧ ρ = ruleAt hmn hG (l := l) k d := by
  change ρ ∈ (l.filter fun r => relOf (B A) trwRule ![r]).map
    (fun r => (⟨readRoot (relOf (B A)) l trwLhs r, readRoot (relOf (B A)) l trwRhs r⟩ : Rule)) ↔ _
  simp only [List.mem_map, List.mem_filter, relOf_iff]
  constructor
  · rintro ⟨r, ⟨_, hr⟩, rfl⟩
    have hr' := (rel_rule r).mp hr
    obtain ⟨k, hk⟩ : ∃ k, tg r = .rule k := by
      cases e : tg r <;> rw [e] at hr' <;> simp_all [Tag.ruleB]
    have hd := dom_of r
    rw [hk] at hd
    refine ⟨k, co r 0, hd.1, ?_⟩
    have h1 := readRoot_eq hmn hG hl false hk
    have h2 := readRoot_eq hmn hG hl true hk
    simp only [Bool.false_eq_true, ite_false, ite_true] at h1 h2
    rw [h1, h2]
    rfl
  · rintro ⟨k, d, hd, rfl⟩
    let r : B A := mk (.rule k) ![d, mn, mn] ⟨hd, hmn, hmn⟩
    refine ⟨r, ⟨mem_l hG hl r, (rel_rule r).mpr rfl⟩, ?_⟩
    have h1 := readRoot_eq hmn hG hl false (r := r) rfl
    have h2 := readRoot_eq hmn hG hl true (r := r) rfl
    simp only [Bool.false_eq_true, ite_false, ite_true] at h1 h2
    rw [h1, h2]
    rfl

end Rules

end Red

end
