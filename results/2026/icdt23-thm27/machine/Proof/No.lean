import Proof.Shape

/-!
# A query satisfying the Homomorphism Theorem comes from a 3-colorable graph

The counterexample query is the unfolding of the tgd of `red G` with itself:

  `q₁() :- P(x') ∧ Γ' ∧ Γ ∧ ¬P(y)`

where `Γ'` is `Γ` with `x ↦ x'`, `y ↦ x` and every other variable renamed apart. It is always
contained in `red G`, it has no contradiction, and a homomorphism `red G ⇝ q₁` must send every
`z_v` to a constant, which yields a 3-coloring of `G`.
-/

namespace Proof

open Problem Cslib.Complexity

/-- The renaming of the first copy: `y = 2 ↦ x = 0`, any other `n ↦ n + 1`. -/
def ρ (n : ℕ) : QTerm := if n = 2 then .var 0 else .var (n + 1)

/-- The counterexample query. -/
def q1 (G : Graph) : Query :=
  ⟨(pAt X).subst ρ :: ((gamma G).map (Atom.subst ρ) ++ gamma G), [pAt Y]⟩

theorem subst_pAt_X : (pAt X).subst ρ = pAt (.var 1) := rfl

theorem mem_q1_pos {G : Graph} {b : Atom QTerm} :
    b ∈ (q1 G).pos ↔ b = pAt (.var 1) ∨ (∃ a ∈ gamma G, a.subst ρ = b) ∨ b ∈ gamma G := by
  simp [q1, subst_pAt_X]

theorem ρ_C (c : ℕ) : (C c).subst ρ = C c := rfl
theorem ρ_Z (v : ℕ) : (Z v).subst ρ = .var (zv v + 1) := by
  show ρ (zv v) = _
  simp only [ρ, zv, show 2 * v + 4 ≠ 2 by omega, ite_false]

theorem subst_fAt (σ : ℕ → QTerm) (t : QTerm) :
    (fAt t).subst σ = ⟨1, [σ 0, t.subst σ]⟩ := rfl
theorem subst_gAt (σ : ℕ → QTerm) (t : QTerm) :
    (gAt t).subst σ = ⟨2, [t.subst σ, σ 2]⟩ := rfl
theorem subst_eAt (σ : ℕ → QTerm) (s t : QTerm) :
    (eAt s t).subst σ = ⟨3, [s.subst σ, t.subst σ]⟩ := rfl
theorem subst_pAt (σ : ℕ → QTerm) (t : QTerm) :
    (pAt t).subst σ = ⟨0, [t.subst σ]⟩ := rfl

theorem pred_subst (σ : ℕ → QTerm) (a : Atom QTerm) : (a.subst σ).pred = a.pred := rfl

theorem pos_q1_pred_zero {G : Graph} {b : Atom QTerm} (hb : b ∈ (q1 G).pos) (h0 : b.pred = 0) :
    b = pAt (.var 1) := by
  rcases mem_q1_pos.1 hb with h | ⟨a, ha, rfl⟩ | h
  · exact h
  · exact (pred_ne_zero ha h0).elim
  · exact absurd h0 (pred_ne_zero h)

theorem F1 {G : Graph} {t : QTerm} (h : (⟨1, [.var 1, t]⟩ : Atom QTerm) ∈ (q1 G).pos) :
    (∃ c < 3, t = C c) ∨ ∃ v, t = .var (zv v + 1) := by
  rcases mem_q1_pos.1 h with h | ⟨a, ha, h⟩ | h
  · simp [pAt] at h
  · rcases shape_of_mem ha with
      ⟨t', ⟨c, hc, rfl⟩ | ⟨v, hv, rfl⟩, rfl | rfl⟩ | ⟨c, d, -, -, -, rfl⟩ | ⟨u, v, -, rfl⟩
    · rw [subst_fAt, ρ_C] at h
      simp only [Atom.mk.injEq, List.cons.injEq, and_true, true_and] at h
      exact Or.inl ⟨c, hc, h.2.symm⟩
    · simp [gAt, Atom.subst] at h
    · rw [subst_fAt, ρ_Z] at h
      simp only [Atom.mk.injEq, List.cons.injEq, and_true, true_and] at h
      exact Or.inr ⟨v, h.2.symm⟩
    · simp [gAt, Atom.subst] at h
    · simp [eAt, Atom.subst] at h
    · simp [eAt, Atom.subst] at h
  · rcases shape_of_mem h with
      ⟨t', -, h | h⟩ | ⟨c, d, -, -, -, h⟩ | ⟨u, v, -, h⟩ <;> simp [fAt, gAt, eAt] at h

theorem F2 {G : Graph} {t : QTerm} (h : (⟨2, [t, .var 2]⟩ : Atom QTerm) ∈ (q1 G).pos) :
    (∃ c < 3, t = C c) ∨ ∃ v, t = .var (zv v) := by
  rcases mem_q1_pos.1 h with h | ⟨a, ha, h⟩ | h
  · simp [pAt] at h
  · rcases shape_of_mem ha with
      ⟨t', -, rfl | rfl⟩ | ⟨c, d, -, -, -, rfl⟩ | ⟨u, v, -, rfl⟩ <;>
      simp [fAt, gAt, eAt, Atom.subst, QTerm.subst, ρ] at h
  · rcases shape_of_mem h with
      ⟨t', ⟨c, hc, rfl⟩ | ⟨v, hv, rfl⟩, h | h⟩ | ⟨c, d, -, -, -, h⟩ | ⟨u, v, -, h⟩
    · simp [fAt] at h
    · simp only [gAt, Atom.mk.injEq, List.cons.injEq, and_true, true_and] at h
      exact Or.inl ⟨c, hc, h⟩
    · simp [fAt] at h
    · simp only [gAt, Atom.mk.injEq, List.cons.injEq, and_true, true_and] at h
      exact Or.inr ⟨v, h⟩
    · simp [eAt] at h
    · simp [eAt] at h

theorem F3 {G : Graph} {c d : ℕ} (h : (⟨3, [.cst c, .cst d]⟩ : Atom QTerm) ∈ (q1 G).pos) :
    c ≠ d := by
  rcases mem_q1_pos.1 h with h | ⟨a, ha, h⟩ | h
  · simp [pAt] at h
  · rcases shape_of_mem ha with
      ⟨t', -, rfl | rfl⟩ | ⟨c', d', -, -, hcd, rfl⟩ | ⟨u, v, -, rfl⟩
    · simp [fAt, Atom.subst] at h
    · simp [gAt, Atom.subst] at h
    · simp only [subst_eAt, ρ_C, Atom.mk.injEq, List.cons.injEq, QTerm.cst.injEq, and_true,
        true_and] at h
      rw [← h.1, ← h.2]; exact hcd
    · simp [subst_eAt, ρ_Z] at h
  · rcases shape_of_mem h with
      ⟨t', -, h | h⟩ | ⟨c', d', -, -, hcd, h⟩ | ⟨u, v, -, h⟩
    · simp [fAt] at h
    · simp [gAt] at h
    · simp only [eAt, Atom.mk.injEq, List.cons.injEq, QTerm.cst.injEq, and_true,
        true_and] at h
      rw [h.1, h.2]; exact hcd
    · simp [eAt] at h

theorem q1_inCQ1Neg (G : Graph) : InCQ1Neg (q1 G) := by
  refine ⟨fun n hn v hv => ?_, by simp [q1]⟩
  simp only [q1, List.mem_singleton] at hn
  subst hn
  simp only [pAt, List.mem_singleton, QTerm.var.injEq] at hv
  subst hv
  exact ⟨gAt (C 0), mem_q1_pos.2 (Or.inr (Or.inr (gC_mem G (by norm_num)))), by simp [gAt]⟩

theorem q1_contained (G : Graph) : Contained (q1 G) (red G) := by
  rintro D ⟨τ, hp, hn⟩
  have hn' : (pAt Y).ground τ ∉ D := hn _ (List.mem_singleton_self _)
  by_cases hX : (pAt X).ground τ ∈ D
  · refine ⟨τ, fun p hp' => ?_, fun n hn'' => ?_⟩
    · rw [red_eq, List.mem_cons] at hp'
      rcases hp' with rfl | hp'
      · exact hX
      · exact hp _ (mem_q1_pos.2 (Or.inr (Or.inr hp')))
    · rw [red_eq, List.mem_singleton] at hn''
      subst hn''; exact hn'
  · refine ⟨fun n => (ρ n).ground τ, fun p hp' => ?_, fun n hn'' => ?_⟩
    · rw [← ground_subst]
      rw [red_eq, List.mem_cons] at hp'
      rcases hp' with rfl | hp'
      · exact hp _ List.mem_cons_self
      · exact hp _ (mem_q1_pos.2 (Or.inr (Or.inl ⟨p, hp', rfl⟩)))
    · rw [red_eq, List.mem_singleton] at hn''
      subst hn''
      exact hX

theorem q1_no_contra (G : Graph) : ¬∃ P k : ℕ, Hom (contradictionQuery P k) (q1 G) := by
  rintro ⟨P, k, σ, hσp, hσn⟩
  have h1 := hσp _ (List.mem_singleton_self _)
  have h2 := hσn _ (List.mem_singleton_self _)
  simp only [q1, List.mem_singleton] at h2
  rw [h2] at h1
  have := pos_q1_pred_zero h1 rfl
  simp [pAt] at this

theorem colorable_of_hom {G : Graph} (h : Hom (red G) (q1 G)) : G ∈ ThreeColoring := by
  obtain ⟨σ, hσp, hσn⟩ := h
  have hY : σ 2 = .var 2 := by
    have h' : (⟨0, [σ 2]⟩ : Atom QTerm) = pAt Y :=
      List.mem_singleton.1 (hσn (pAt Y) (by rw [red_eq]; exact List.mem_singleton_self _))
    simpa [pAt] using h'
  have hX : σ 0 = .var 1 := by
    have h' : (⟨0, [σ 0]⟩ : Atom QTerm) = pAt (.var 1) :=
      pos_q1_pred_zero (hσp (pAt X) (by rw [red_eq]; exact List.mem_cons_self)) rfl
    simpa [pAt] using h'
  have hpos : ∀ a ∈ gamma G, a.subst σ ∈ (q1 G).pos := fun a ha =>
    hσp a (by rw [red_eq]; exact List.mem_cons_of_mem _ ha)
  have hZ : ∀ v ∈ G.vertices, ∃ c < 3, σ (zv v) = .cst c := by
    intro v hv
    have h1 := hpos _ (fZ_mem hv)
    have h2 := hpos _ (gZ_mem hv)
    rw [subst_fAt, hX] at h1
    rw [subst_gAt, hY] at h2
    rcases F2 h2 with ⟨c, hc, h⟩ | ⟨w, h⟩
    · exact ⟨c, hc, h⟩
    · rcases F1 h1 with ⟨c, hc, h'⟩ | ⟨w', h'⟩
      · exact ⟨c, hc, h'⟩
      · change σ (zv v) = _ at h
        change σ (zv v) = _ at h'
        rw [h] at h'
        simp only [QTerm.var.injEq, zv] at h'
        omega
  let col : ℕ → ℕ := fun v => match σ (zv v) with
    | .cst c => c
    | .var _ => 0
  have hcol : ∀ v ∈ G.vertices, σ (zv v) = .cst (col v) ∧ col v < 3 := by
    intro v hv
    obtain ⟨c, hc, h⟩ := hZ v hv
    simp [col, h, hc]
  have hedge : ∀ u v, (u, v) ∈ goodEdges G → col u ≠ col v := by
    intro u v he
    obtain ⟨-, hu, hv, -⟩ := mem_goodEdges.1 he
    have := hpos _ (eZ_mem he)
    rw [subst_eAt] at this
    change (⟨3, [σ (zv u), σ (zv v)]⟩ : Atom QTerm) ∈ _ at this
    rw [(hcol u hu).1, (hcol v hv).1] at this
    exact F3 this
  refine mem_KColoring_iff.2 ⟨col, fun v hv => (hcol v hv).2, fun u hu v hv hadj => ?_⟩
  obtain ⟨huv, he | he⟩ := Cslib.Complexity.Graph.toSimpleGraph_adj.1 hadj
  · exact hedge u v (mem_goodEdges.2 ⟨he, hu, hv, huv⟩)
  · exact (hedge v u (mem_goodEdges.2 ⟨he, hv, hu, Ne.symm huv⟩)).symm

theorem mem_of_isYes {G : Graph} (h : IsYes (red G)) : G ∈ ThreeColoring := by
  rcases ((h.2 (q1 G) (q1_inCQ1Neg G)).1 (q1_contained G)) with h | h
  · exact colorable_of_hom h
  · exact absurd h (q1_no_contra G)

end Proof
