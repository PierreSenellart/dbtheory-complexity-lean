import Proof.Trees

/-!
# Correctness of the reduction from VERTEX COVER

Following the proof of Proposition 5 (binary alphabet, Appendix A.1): a vertex cover `C`
gives the transformations `rhoOf c`, `c ∈ C` (body: the comb of tree variables; head: the tree
variable of the tooth `c`); conversely, by `common_vertex`, all the edges explained by one
transformation share a vertex, and these vertices form a vertex cover.
-/

namespace Prop5

open FirstOrder Language Structure DescriptiveComplexity Problem OTree Spec

variable {A : Type} [Language.markedGraph.Structure A] [LinearOrder A] [Finite A]

theorem edge_iff (a b : A) : Edge a b ↔ MGAdj a b ∧ a ≠ b := by
  rw [Edge, Ne, rk_inj]

theorem dummy_explains (Γ : Set Transformation) (t : STree) : ExplainsIn Γ Problem.s t t :=
  Or.inl rfl

/-- From a vertex cover to a set of transformations. -/
theorem solvable_of_cover (C : A → Prop) (hC : ∀ x y, x ≠ y → MGAdj x y → C x ∨ C y)
    (hcard : {x | C x}.ncard ≤ {x : A | MGMarked x}.ncard) : Solvable (OB A) := by
  refine ⟨interp.mapRel_finite A, tau, sig, consistent_tau, ?_,
    (fun c => rhoOf (KA A) (rk c)) '' {c | C c}, ?_, ?_, ?_⟩
  · intro x y h
    rcases pair_trees x y h with ⟨h1, h2⟩ | ⟨a, b, -, h1, h2⟩
    · rw [h1, h2]; exact ⟨isBinary_leaf _, isBinary_leaf _⟩
    · rw [h1, h2]; exact ⟨isBinary_S _ _ _, isBinary_T _ _ _⟩
  · rintro _ ⟨c, -, rfl⟩
    exact valid_rhoOf _ (rk_le_K c)
  · rw [card_bud_ob]
    refine (Set.encard_image_le _ _).trans ?_
    rw [← (Set.toFinite {c | C c}).cast_ncard_eq]
    exact_mod_cast hcard
  · intro x y h
    rcases pair_trees x y h with ⟨h1, h2⟩ | ⟨a, b, hab, h1, h2⟩
    · rw [h1, h2]; exact dummy_explains _ _
    · rw [h1, h2]
      rw [edge_iff] at hab
      refine (explainsIn_iff _ _ _ _).mpr ?_
      rcases hC a b hab.2 hab.1 with hc | hc
      · exact ⟨_, ⟨a, hc, rfl⟩, expl_rhoOf _ (Or.inl rfl)⟩
      · exact ⟨_, ⟨b, hc, rfl⟩, expl_rhoOf _ (Or.inr rfl)⟩

/-- Every transformation explains only edges sharing a vertex. -/
theorem exists_cover_vertex [Nonempty A] {ρ : Transformation} (hv : ρ.Valid) :
    ∃ v : A, ∀ a b : A, Edge a b → Expl (KA A) ρ (rk a) (rk b) → v = a ∨ v = b := by
  by_cases h : ∃ a b : A, Edge a b ∧ Expl (KA A) ρ (rk a) (rk b)
  · obtain ⟨a0, b0, -, h0⟩ := h
    obtain ⟨w, hw⟩ := common_vertex (KA A) hv (rk_le_K a0) (rk_le_K b0) h0
    have hw0 := hw _ _ h0
    have key : ∀ v : A, rk v = w → ∃ v : A, ∀ a b : A, Edge a b →
        Expl (KA A) ρ (rk a) (rk b) → v = a ∨ v = b := by
      intro v hv'
      refine ⟨v, fun a b _ he => ?_⟩
      rcases hw _ _ he with h1 | h1
      · exact Or.inl (rk_inj.mp (hv'.trans h1))
      · exact Or.inr (rk_inj.mp (hv'.trans h1))
    rcases hw0 with h1 | h1
    · exact key a0 h1.symm
    · exact key b0 h1.symm
  · push Not at h
    exact ⟨Classical.arbitrary A, fun a b hab he => absurd he (h a b hab)⟩

/-- From a set of transformations to a vertex cover. -/
theorem cover_of_solvable [Nonempty A] (h : Solvable (OB A)) :
    CoverOn (MGAdj (A := A)) (MGMarked (A := A)) := by
  obtain ⟨-, τ, σ, hc, -, Γ, hv, hcard, hex⟩ := h
  have hτ : τ = tau := funext fun x => (consistent_unique hc consistent_tau x).1
  subst hτ
  classical
  let cv : Transformation → A := fun ρ =>
    if h : ρ.Valid then Classical.choose (exists_cover_vertex h) else Classical.arbitrary A
  refine ⟨fun v => v ∈ cv '' Γ, fun x y hxy hadj => ?_, ?_⟩
  · have he : Edge x y := (edge_iff x y).mpr ⟨hadj, hxy⟩
    obtain ⟨px, py, hp, h1, h2⟩ := edge_pair he
    have := hex px py hp
    rw [h1, h2] at this
    obtain ⟨ρ, hρ, hexpl⟩ := (explainsIn_iff _ _ _ _).mp this
    have hcv : cv ρ = x ∨ cv ρ = y := by
      simp only [cv, dif_pos (hv ρ hρ)]
      exact Classical.choose_spec (exists_cover_vertex (hv ρ hρ)) x y he hexpl
    rcases hcv with h | h
    · exact Or.inl ⟨ρ, hρ, h⟩
    · exact Or.inr ⟨ρ, hρ, h⟩
  · rw [card_bud_ob] at hcard
    have h1 : (cv '' Γ).encard ≤ ({x : A | MGMarked x}.ncard : ℕ∞) :=
      (Set.encard_image_le _ _).trans hcard
    rw [← (Set.toFinite (cv '' Γ)).cast_ncard_eq] at h1
    exact_mod_cast h1

/-- **Correctness of the reduction.** -/
theorem reduction_correct [Nonempty A] :
    VertexCover A ↔ (wellFormed ⊓ problem) (OB A) := by
  change (Finite A ∧ CoverOn (MGAdj (A := A)) (MGMarked (A := A))) ↔
    (OB A) ⊨ wfSentence ∧ Solvable (OB A)
  rw [realize_wfSentence]
  constructor
  · rintro ⟨-, C, hC, hcard⟩
    exact ⟨wf_ob, solvable_of_cover C hC hcard⟩
  · rintro ⟨-, h⟩
    exact ⟨inferInstance, cover_of_solvable h⟩

/-- The reduction, as a relativized ordered first-order reduction. -/
noncomputable def vertexCover_reduction : VertexCover ≤ʳᶠᵒ[≤] (wellFormed ⊓ problem) where
  Tag := Tg
  dim := 3
  toRelInterpretation := interp
  dom_nonempty := fun A _ _ _ _ => by
    obtain ⟨m, hm⟩ := exists_rk_eq (A := A) (m := 0) Nat.card_pos
    exact ⟨.dS, fun _ => m, (dom_iff _ _).mpr ⟨hm, hm, hm⟩⟩
  correct := fun A _ _ _ _ => reduction_correct

end Prop5
