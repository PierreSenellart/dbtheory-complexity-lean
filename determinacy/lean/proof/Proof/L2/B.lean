import Proof.L2.FinB

/-!
# (B): a halting rainworm gives a no-instance
-/

set_option linter.unusedSectionVars false
set_option maxRecDepth 10000

namespace L2

open Green Rainworm RSym RW Relation

/-- The green graph rules of a rainworm given by a list of instructions. -/
def TList (Δl : List Instr) : List GRule := initRule :: (Δl.map ruleOf ++ gridRules)

theorem goodT_grid : ∀ r ∈ gridRules,
    r.l1 ≠ r.l3 ∧ r.l2 ≠ r.l4 ∧ r.l2 ≠ some 3 ∧ r.l4 ≠ some 3 := by
  decide

theorem goodT_ruleOf (i : Instr) : (ruleOf i).l1 ≠ (ruleOf i).l3 ∧ (ruleOf i).l2 ≠ (ruleOf i).l4 ∧
    (ruleOf i).l2 ≠ some 3 ∧ (ruleOf i).l4 ≠ some 3 := by
  have h3 : ∀ x, rlab x ≠ 3 := fun x => by have := rlab_ge x; omega
  cases i <;> simp [ruleOf, tw, rlab_inj.eq_iff, h3]

theorem goodT_TList (Δl : List Instr) : GoodT (TList Δl) := by
  intro r hr
  simp only [TList, List.mem_cons, List.mem_append, List.mem_map] at hr
  rcases hr with rfl | ⟨i, -, rfl⟩ | hr
  · have := rlab_ge eta11
    simp [initRule]; omega
  · exact goodT_ruleOf i
  · exact goodT_grid r hr

theorem nonGrid_ruleOf (i : Instr) : NonGrid (ruleOf i).l1 ∧ NonGrid (ruleOf i).l2 ∧
    NonGrid (ruleOf i).l3 ∧ NonGrid (ruleOf i).l4 := by
  cases i <;> simp [NonGrid, ruleOf, tw]

theorem nonGrid_init : NonGrid initRule.l1 ∧ NonGrid initRule.l2 ∧ NonGrid initRule.l3 ∧
    NonGrid initRule.l4 := by
  simp [NonGrid, initRule]

theorem ed_mem {Z : Type} {b : Bool} {x y s v : Z} (h : (s, v) = ed b x y) :
    (s = x ∨ s = y) ∧ (v = x ∨ v = y) := by
  cases b <;> simp only [ed, Bool.false_eq_true, if_false, if_true, Prod.mk.injEq] at h <;>
    simp [h]

section

variable {Δ : Instance} {u : List RSym} (H : Halt Δ u)
include H

/-- **(B)** -/
theorem not_isYes_of_halt {Δl : List Instr} (hΔ : ∀ i, i ∈ Δl ↔ i ∈ Δ) :
    ¬ CQ3.IsYes (instOf (TList Δl)) := by
  obtain ⟨-, n, r, hu, hr, -, -⟩ := trailOK_reach H.reach
  have hB := base_GM H hu hr
  let G := G1 (pv Δ u u) (n + 1) (GM Δ u)
  let S : Set (GY Vtx) := {y | ∃ l y', G l y y' ∨ G l y' y}
  have hS : ∀ l s v, G l s v → s ∈ S ∧ v ∈ S :=
    fun l s v h => ⟨⟨l, v, Or.inl h⟩, ⟨l, s, Or.inr h⟩⟩
  -- finiteness of the vertex set
  let Vf : Set Vtx := {Vtx.a, Vtx.b} ∪
    (fun wq : List RSym × ℕ => pv Δ u wq.1 wq.2) '' ({w | C Δ u w} ×ˢ Set.Iic u.length)
  have hVf : Vf.Finite :=
    (Set.toFinite _).union (((C_finite H).prod (Set.finite_Iic _)).image _)
  let Gf : Set (GY Vtx) := (fun tij : ℕ × ℕ × ℕ => gvx (pv Δ u u) tij.1 tij.2.1 tij.2.2) ''
    (Set.Iic (n + 1) ×ˢ (Set.Iic (2 * n + 3) ×ˢ Set.Iic (2 * n + 3)))
  have hGf : Gf.Finite :=
    ((Set.finite_Iic _).prod ((Set.finite_Iic _).prod (Set.finite_Iic _))).image _
  have hSF : S ⊆ (Sum.inl '' Vf) ∪ Gf := by
    have key : ∀ l s v, G l s v → (s ∈ (Sum.inl '' Vf) ∪ Gf ∧ v ∈ (Sum.inl '' Vf) ∪ Gf) := by
      intro l s v h
      rcases h with ⟨s0, v0, rfl, rfl, hg⟩ | ⟨t, i, j, ht, hi, hj1, hjm, -, he⟩ |
        ⟨t, i, j, ht, hi1, him, hj, -, he⟩
      · rcases l with _ | l
        · obtain ⟨rfl, rfl⟩ := hg
          exact ⟨Or.inl ⟨_, Or.inl (by simp), rfl⟩, Or.inl ⟨_, Or.inl (by simp), rfl⟩⟩
        · obtain ⟨x, -, s', v', ⟨w, hw, q, hq, -, hs', hv'⟩, he⟩ := hg
          have hl := (C_bound H hw).1
          have m1 : s' ∈ Vf := Or.inr ⟨(w, q), ⟨hw, by simp; omega⟩, hs'⟩
          have m2 : v' ∈ Vf := Or.inr ⟨(w, q + 1), ⟨hw, by simp; omega⟩, hv'⟩
          obtain ⟨e1, e2⟩ := ed_mem he
          refine ⟨Or.inl ⟨s0, ?_, rfl⟩, Or.inl ⟨v0, ?_, rfl⟩⟩
          · rcases e1 with rfl | rfl <;> assumption
          · rcases e2 with rfl | rfl <;> assumption
      · obtain ⟨-, hL⟩ := ht
        obtain ⟨e1, e2⟩ := ed_mem he
        have g1 : gvx (pv Δ u u) t i j ∈ Gf := ⟨(t, i, j), ⟨by simp; omega, by simp; omega,
          by simp; omega⟩, rfl⟩
        have g2 : gvx (pv Δ u u) t (i + 1) j ∈ Gf := ⟨(t, i + 1, j), ⟨by simp; omega,
          by simp; omega, by simp; omega⟩, rfl⟩
        refine ⟨Or.inr ?_, Or.inr ?_⟩
        · rcases e1 with rfl | rfl <;> assumption
        · rcases e2 with rfl | rfl <;> assumption
      · obtain ⟨-, hL⟩ := ht
        obtain ⟨e1, e2⟩ := ed_mem he
        have g1 : gvx (pv Δ u u) t i j ∈ Gf := ⟨(t, i, j), ⟨by simp; omega, by simp; omega,
          by simp; omega⟩, rfl⟩
        have g2 : gvx (pv Δ u u) t i (j + 1) ∈ Gf := ⟨(t, i, j + 1), ⟨by simp; omega,
          by simp; omega, by simp; omega⟩, rfl⟩
        refine ⟨Or.inr ?_, Or.inr ?_⟩
        · rcases e1 with rfl | rfl <;> assumption
        · rcases e2 with rfl | rfl <;> assumption
    rintro y ⟨l, y', h | h⟩
    · exact (key _ _ _ h).1
    · exact (key _ _ _ h).2
  have : Finite S := ((hVf.image _).union hGf).subset hSF |>.to_subtype
  refine not_isYes_instOf (goodT_TList Δl) (restr G S) ?_ ?_ ?_ ?_
  · intro r hr
    apply restr_sat hS
    simp only [TList, List.mem_cons, List.mem_append, List.mem_map] at hr
    rcases hr with rfl | ⟨i, hi, rfl⟩ | hr
    · exact G1_transfer nonGrid_init (sat_init H)
    · have hi' := (hΔ i).1 hi
      refine G1_transfer (nonGrid_ruleOf i) ?_
      cases h2 : two i
      · exact sat_one H hi' h2
      · exact sat_two H hi' h2
    · exact G1_sat hB hr
  · have h0 : G none (.inl .a) (.inl .b) := Or.inl ⟨.a, .b, rfl, rfl, rfl, rfl⟩
    exact ⟨⟨_, (hS _ _ _ h0).1⟩, ⟨_, (hS _ _ _ h0).2⟩, h0⟩
  · rintro ⟨x, x', y, h1, h2⟩
    exact G1_no12 hB ⟨x.1, x'.1, y.1, h1, h2⟩
  · intro x y h
    change G (some 3) x.1 y.1 at h
    rcases h with ⟨s0, v0, -, -, x0, hx0, -⟩ | h | h
    · have := rlab_ge x0; omega
    · exact glab_ne3 _ (Option.some_injective _
        h.choose_spec.choose_spec.choose_spec.2.2.2.2.1).symm
    · exact glab_ne3 _ (Option.some_injective _
        h.choose_spec.choose_spec.choose_spec.2.2.2.2.1).symm

end

end L2
