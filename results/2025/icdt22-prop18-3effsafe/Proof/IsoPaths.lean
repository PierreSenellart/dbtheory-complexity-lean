import Proof.Interp

/-!
# Paths of the tree of the instance
-/

open Problem Spec FirstOrder Language

namespace Proof

open HTree

theorem lexLt_append_of_not_prefix : ∀ (H p q : List ℕ), ¬H <+: p →
    (lexLt p (H ++ q) ↔ lexLt p H) ∧ (lexLt (H ++ q) p ↔ lexLt H p)
  | [], p, _, h => absurd (List.nil_prefix) h
  | a :: H, [], q, _ => by simp
  | a :: H, b :: p, q, h => by
    have ih := lexLt_append_of_not_prefix H p q
    simp only [List.cons_append, lexLt_cons_cons]
    by_cases hab : b = a
    · subst hab
      have : ¬H <+: p := fun h' => h (List.cons_prefix_cons.mpr ⟨rfl, h'⟩)
      rw [(ih this).1, (ih this).2]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · constructor
      · constructor
        · rintro (h | ⟨e, _⟩); exact Or.inl h; exact absurd e hab
        · rintro (h | ⟨e, _⟩); exact Or.inl h; exact absurd e hab
      · constructor
        · rintro (h | ⟨e, _⟩); exact Or.inl h; exact absurd e.symm hab
        · rintro (h | ⟨e, _⟩); exact Or.inl h; exact absurd e.symm hab

theorem lexLt_two_holes {H H' : List ℕ} (h1 : ¬H <+: H') (h2 : ¬H' <+: H) (q q' : List ℕ) :
    lexLt (H ++ q) (H' ++ q') ↔ lexLt H H' := by
  have : ¬H' <+: H ++ q := by
    intro h
    rcases List.prefix_or_prefix_of_prefix h (List.prefix_append H q) with h' | h'
    · exact h2 h'
    · exact h1 h'
  rw [(lexLt_append_of_not_prefix H' (H ++ q) q' this).1,
    (lexLt_append_of_not_prefix H H' q h1).2]

theorem prefix_of_append_eq {H q p : List ℕ} {k : ℕ} (hq : q ≠ []) (e : H ++ q = p ++ [k]) :
    H <+: p := by
  obtain ⟨q', k', rfl⟩ : ∃ q' k', q = q' ++ [k'] := ⟨q.dropLast, q.getLast hq,
    (List.dropLast_append_getLast hq).symm⟩
  rw [← List.append_assoc] at e
  have := List.append_inj_left' e rfl
  rw [← this]
  exact List.prefix_append H q'

/-! ### The holes -/

theorem holeAt_holeOf (h : Bool) : HoleAt C (holeOf h) := by
  rw [holeAt_C]; cases h <;> simp [holeOf]

theorem holes_not_prefix {h h' : Bool} (hne : h ≠ h') : ¬holeOf h <+: holeOf h' := by
  cases h <;> cases h' <;> simp_all [holeOf, h1, h2]

theorem node_not_hole_prefix {p : List ℕ} (hp : NodeAt C p) (h : Bool) : ¬holeOf h <+: p := by
  intro hpre
  obtain ⟨l, v, cs, hs⟩ := hp
  have := hole_prefix (holeAt_holeOf h) (by rw [hs]; rfl) hpre
  subst this
  have := holeAt_holeOf h
  rw [HoleAt, hs] at this
  cases this

theorem lexLt_h1_h2 : lexLt h1 h2 := by simp [h1, h2]
theorem not_lexLt_h2_h1 : ¬lexLt h2 h1 := lexLt_asymm _ _ lexLt_h1_h2

theorem holeOf_inj {h h' : Bool} (e : holeOf h = holeOf h') : h = h' := by
  cases h <;> cases h' <;> simp_all [holeOf, h1, h2]

/-- Two different holes are never prefixes of the same path. -/
theorem holes_eq_of_prefix {h h' : Bool} {q q' : List ℕ} (e : holeOf h ++ q = holeOf h' ++ q') :
    h = h' := by
  by_contra hne
  rcases List.prefix_or_prefix_of_prefix (List.prefix_append (holeOf h) q)
    (e ▸ List.prefix_append (holeOf h') q') with hp | hp
  · exact holes_not_prefix hne hp
  · exact holes_not_prefix (Ne.symm hne) hp

/-! ### The tree of the instance -/

section Tree

variable (A : Type) [Language.pcp.Structure A] [LinearOrder A] [Fintype A]
  [Nonempty A]

/-- The comb. -/
noncomputable abbrev sT : RTree := exprT (litE (lits A))

/-- The instance. -/
noncomputable abbrev xA : Instance := instOf (lits A)

theorem lits_length : (lits A).length = (items A).length := by simp [lits]

theorem valid_T (p : List ℕ) : Valid (instT (xA A)) p ↔ NodeAt C p ∨
    (∃ h : Bool, ∃ i < (items A).length, ∃ ρ : Fin 7, p = holeOf h ++ (rep i ++ trole ρ)) ∨
    (∃ h : Bool, ∃ β : Fin 6, p = holeOf h ++ (rep (items A).length ++ brole β)) := by
  rw [instT_eq, valid_fill]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨H, q, hH, rfl, hq⟩
    rw [holeAt_C] at hH
    obtain ⟨h, rfl⟩ : ∃ h, H = holeOf h := by
      rcases hH with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    rw [valid_comb _ lits_len, lits_length] at hq
    rcases hq with ⟨i, hi, ρ, rfl⟩ | ⟨β, rfl⟩
    · exact Or.inl ⟨h, i, hi, ρ, rfl⟩
    · exact Or.inr ⟨h, β, rfl⟩
  · rintro (⟨h, i, hi, ρ, rfl⟩ | ⟨h, β, rfl⟩)
    · refine ⟨holeOf h, _, holeAt_holeOf h, rfl, ?_⟩
      rw [valid_comb _ lits_len, lits_length]
      exact Or.inl ⟨i, hi, ρ, rfl⟩
    · refine ⟨holeOf h, _, holeAt_holeOf h, rfl, ?_⟩
      rw [valid_comb _ lits_len, lits_length]
      exact Or.inr ⟨β, rfl⟩

theorem sub_T_tm (p : TPath) : (sub (instT (xA A)) p.1).lab = tmLab p ∧
    (sub (instT (xA A)) p.1).val = tmVal p := by
  obtain ⟨l, v, cs, hs⟩ := p.2
  rw [instT_eq, sub_fill_node _ _ _ l v cs hs]
  simp [tmLab, tmVal, hs, RTree.lab, RTree.val]

theorem sub_T_cb (h : Bool) (k : Fin 5) (x : Fin 3 → A) (hv : ValidItem (k, x)) (ρ : Fin 7) :
    (sub (instT (xA A)) (holeOf h ++ (rep (idx (k, x)) ++ trole ρ))).lab = tlab ρ ∧
    (sub (instT (xA A)) (holeOf h ++ (rep (idx (k, x)) ++ trole ρ))).val =
      tval ρ (tupleOf (k, x)) := by
  rw [instT_eq, sub_fill_hole _ _ _ _ (holeAt_holeOf h)]
  have hi : idx (k, x) < (lits A).length := by rw [lits_length]; exact idx_lt hv
  have := sub_comb_t (lits A) lits_len (idx (k, x)) hi ρ
  refine ⟨this.1, ?_⟩
  rw [this.2]
  simp only [lits, List.getElem_map, items_idx hv]

theorem sub_T_bs (h : Bool) (β : Fin 6) :
    (sub (instT (xA A)) (holeOf h ++ (rep (items A).length ++ brole β))).lab = blab β ∧
    (sub (instT (xA A)) (holeOf h ++ (rep (items A).length ++ brole β))).val = 0 := by
  rw [instT_eq, sub_fill_hole _ _ _ _ (holeAt_holeOf h), ← lits_length]
  exact sub_comb_b (lits A) β

theorem tmVal_lt (p : TPath) : tmVal p < 32 := by
  obtain ⟨l, v, cs, hs⟩ := p.2
  have := tmpl_val_lt hs
  simpa [tmVal, hs] using this

end Tree

end Proof
