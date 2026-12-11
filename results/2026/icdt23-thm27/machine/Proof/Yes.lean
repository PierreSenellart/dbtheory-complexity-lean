import Proof.Shape

/-!
# A 3-colorable graph gives a query satisfying the Homomorphism Theorem

Let `q₁` be a query such that `red G ⇝ q₁` fails and `q₁` has no contradiction. We build a
database `D` with `D ⊨ q₁` and `D ⊭ red G`: `D` is the freeze `D₀` of the positive atoms of
`q₁`, together with the atoms `P(s(y))` for all triggers `s` of `red G` on `D₀` (one chase step).
The coloring shows that a second chase step adds nothing, so `D ⊭ red G`, and the absence of a
homomorphism and of a contradiction shows `D ⊨ q₁`.
-/

namespace Proof

open Problem Cslib.Complexity

/-- The freeze of the positive atoms of `q`. -/
noncomputable def D0 (q : Query) : Database := (q.pos.map (Atom.ground frz)).toFinset

theorem mem_D0 {q : Query} {b : Atom GTerm} : b ∈ D0 q ↔ ∃ p ∈ q.pos, p.ground frz = b := by
  simp [D0]

/-- `s` is a trigger of `red G` on `D0 q`. -/
def Trig (G : Graph) (q : Query) (s : ℕ → GTerm) : Prop :=
  ∀ p ∈ (red G).pos, p.ground s ∈ D0 q

open Classical in
/-- `D0 q` together with one chase step of the tgd of `red G`. -/
noncomputable def DD (G : Graph) (q : Query) : Database :=
  D0 q ∪ (((D0 q).biUnion (fun a => a.args.toFinset)).filter
    (fun t => ∃ s, Trig G q s ∧ s 2 = t)).image (fun t => (⟨0, [t]⟩ : Atom GTerm))

theorem mem_DD {G : Graph} {q : Query} {b : Atom GTerm} :
    b ∈ DD G q ↔ b ∈ D0 q ∨ ∃ s, Trig G q s ∧ b = ⟨0, [s 2]⟩ := by
  classical
  simp only [DD, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_biUnion,
    List.mem_toFinset]
  constructor
  · rintro (h | ⟨t, ⟨-, s, hs, rfl⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s, hs, rfl⟩
  · rintro (h | ⟨s, hs, rfl⟩)
    · exact Or.inl h
    · refine Or.inr ⟨s 2, ⟨⟨_, hs (gAt (C 0)) ?_, ?_⟩, s, hs, rfl⟩, rfl⟩
      · rw [red_eq]; exact List.mem_cons_of_mem _ (gC_mem G (by norm_num))
      · simp [gAt, Atom.ground, QTerm.ground]

theorem ground_pAt (t : QTerm) (s : ℕ → GTerm) : (pAt t).ground s = ⟨0, [t.ground s]⟩ := rfl
theorem ground_fAt (t : QTerm) (s : ℕ → GTerm) :
    (fAt t).ground s = ⟨1, [s 0, t.ground s]⟩ := rfl
theorem ground_gAt (t : QTerm) (s : ℕ → GTerm) :
    (gAt t).ground s = ⟨2, [t.ground s, s 2]⟩ := rfl
theorem ground_eAt (t u : QTerm) (s : ℕ → GTerm) :
    (eAt t u).ground s = ⟨3, [t.ground s, u.ground s]⟩ := rfl

/-- The database satisfies `q₁`. -/
theorem sat_q1 {G : Graph} {q : Query} (hhom : ¬Hom (red G) q)
    (hcon : ¬∃ P k : ℕ, Hom (contradictionQuery P k) q) : Satisfies (DD G q) q := by
  refine ⟨frz, fun p hp => mem_DD.2 (Or.inl (mem_D0.2 ⟨p, hp, rfl⟩)), fun n hn hnD => ?_⟩
  rcases mem_DD.1 hnD with h | ⟨s, hs, hns⟩
  · obtain ⟨p, hp, hpn⟩ := mem_D0.1 h
    rw [ground_frz_inj hpn] at hp
    exact hcon (contra_of_mem hp hn)
  · apply hhom
    refine ⟨fun n => unfr (s n), fun p hp => ?_, fun n' hn' => ?_⟩
    · obtain ⟨p', hp', hpe⟩ := mem_D0.1 (hs p hp)
      have := hpe.trans (ground_subst_unfr s p).symm
      rwa [← ground_frz_inj this]
    · rw [red_eq, List.mem_singleton] at hn'
      subst hn'
      have : (Atom.subst (fun n => unfr (s n)) (pAt Y)).ground frz = n.ground frz := by
        rw [ground_subst_unfr, hns]; rfl
      rwa [ground_frz_inj this]

/-- The database does not satisfy `red G`. -/
theorem not_sat_red {G : Graph} {q : Query} (col : ℕ → ℕ)
    (hcol : ∀ v ∈ G.vertices, col v < 3)
    (hadj : ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → col u ≠ col v) :
    ¬Satisfies (DD G q) (red G) := by
  rintro ⟨s, hs_pos, hs_neg⟩
  have hY : (⟨0, [s 2]⟩ : Atom GTerm) ∉ DD G q :=
    hs_neg (pAt Y) (by rw [red_eq]; exact List.mem_singleton_self _)
  have hΓ : ∀ p ∈ gamma G, p.ground s ∈ D0 q := by
    intro p hp
    rcases mem_DD.1 (hs_pos p (by rw [red_eq]; exact List.mem_cons_of_mem _ hp)) with h | ⟨r, -, h⟩
    · exact h
    · exact absurd (congrArg Atom.pred h) (pred_ne_zero hp)
  have hX := hs_pos (pAt X) (by rw [red_eq]; exact List.mem_cons_self)
  rcases mem_DD.1 hX with h | ⟨r, hr, hrs⟩
  · apply hY
    refine mem_DD.2 (Or.inr ⟨s, fun p hp => ?_, rfl⟩)
    rw [red_eq, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact h
    · exact hΓ p hp
  · have hs0 : s 0 = r 2 := by
      simp only [ground_pAt, Atom.mk.injEq, List.cons.injEq, and_true, true_and] at hrs
      exact hrs
    let μ : ℕ → GTerm := fun n =>
      if n = 0 then r 0 else if n = 2 then s 2 else .cst (col ((n - 4) / 2))
    have hμ0 : μ 0 = r 0 := rfl
    have hμ2 : μ 2 = s 2 := rfl
    have hμZ : ∀ v, (Z v).ground μ = .cst (col v) := by
      intro v
      show μ (2 * v + 4) = _
      simp only [μ, show 2 * v + 4 ≠ 0 by omega, show 2 * v + 4 ≠ 2 by omega, ite_false]
      congr 2
      omega
    have hrΓ : ∀ p ∈ gamma G, p.ground r ∈ D0 q := fun p hp =>
      hr p (by rw [red_eq]; exact List.mem_cons_of_mem _ hp)
    apply hY
    refine mem_DD.2 (Or.inr ⟨μ, fun p hp => ?_, rfl⟩)
    rw [red_eq, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hr (pAt X) (by rw [red_eq]; exact List.mem_cons_self)
    rcases shape_of_mem hp with
      ⟨t, ⟨c, hc, rfl⟩ | ⟨v, hv, rfl⟩, rfl | rfl⟩ | ⟨c, d, hc, hd, hcd, rfl⟩ | ⟨u, v, he, rfl⟩
    · have := hrΓ _ (fC_mem G hc)
      rw [ground_fAt] at this ⊢; exact this
    · have := hΓ _ (gC_mem G hc)
      rw [ground_gAt] at this ⊢; exact this
    · have := hrΓ _ (fC_mem G (hcol v hv))
      rw [ground_fAt] at this ⊢
      rwa [hμZ, hμ0]
    · have := hΓ _ (gC_mem G (hcol v hv))
      rw [ground_gAt] at this ⊢
      rwa [hμZ, hμ2]
    · have := hΓ _ (eC_mem G hc hd hcd)
      rw [ground_eAt] at this ⊢; exact this
    · obtain ⟨he', hu, hv, huv⟩ := mem_goodEdges.1 he
      have hne : col u ≠ col v :=
        hadj u hu v hv (Cslib.Complexity.Graph.toSimpleGraph_adj.2 ⟨huv, Or.inl he'⟩)
      have := hΓ _ (eC_mem G (hcol u hu) (hcol v hv) hne)
      rw [ground_eAt] at this ⊢
      rwa [hμZ, hμZ]

theorem isYes_of_mem {G : Graph} (hG : G ∈ ThreeColoring) : IsYes (red G) := by
  obtain ⟨col, hcol, hadj⟩ := mem_KColoring_iff.1 hG
  refine ⟨⟨fun n hn v hv => ?_, by rw [red_eq]; simp⟩, fun q hq => ⟨fun hc => ?_, ?_⟩⟩
  · rw [red_eq, List.mem_singleton] at hn
    subst hn
    simp only [pAt, List.mem_singleton, QTerm.var.injEq] at hv
    subst hv
    exact ⟨gAt (C 0), by rw [red_eq]; exact List.mem_cons_of_mem _ (gC_mem G (by norm_num)),
      by simp [gAt]⟩
  · by_contra hno
    simp only [not_or] at hno
    exact not_sat_red col hcol hadj (hc _ (sat_q1 hno.1 hno.2))
  · rintro (h | h)
    · exact contained_of_hom h
    · exact contained_of_contra h

end Proof
