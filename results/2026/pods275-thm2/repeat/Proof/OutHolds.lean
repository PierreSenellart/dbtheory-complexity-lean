import Proof.OutAtoms2

/-!
# The output decides containment as the encoded sentence decides finite unsatisfiability
-/

namespace Proof

open Problem DescriptiveComplexity FinSat FirstOrder Language

section Holds

variable {A : Type} [Language.finsat.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

open Classical

/-- The output element of a small monomial. -/
noncomputable def cqE (i : SIdx (amin A)) : Out A :=
  ⟨(.cq i.1.1, tupI i.1.2 (amin A) (amin A)), i.2.1, by simpa using i.2.2, by simp⟩

/-- The output element of `φ_b`. -/
noncomputable def bigE : Out A := ⟨(.big, cTup (amin A)), rfl⟩

theorem atomsOf_cqE (i : SIdx (amin A)) :
    Spec.atomsOf (cqE i) = smallSet (amin A) (els A) rnO (rRO (A := A)) (rVO (A := A)) νvO i := by
  ext α
  rw [mem_smallSet_iff]
  simp only [Spec.atomsOf, Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, haq, rfl⟩
    rw [atomIn_iff] at haq
    obtain ⟨ha, hq⟩ := haq
    obtain ⟨⟨ta, w⟩, hd⟩ := a
    simp only [cqE] at hq
    cases ta <;> simp only [OT.isAtom] at ha
    case am t ak =>
      simp only [owner] at hq
      split_ifs at hq with hb
      · simp at hq
      · simp only [Prod.mk.injEq, OT.cq.injEq] at hq
        obtain ⟨ht, hii⟩ := hq
        have hii' := (tupI_inj hii).1
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ak, w 5, ?_, ?_⟩)))))
        · rw [ht, hii']; exact hd.2.1
        · rw [atomOf_am _ t ak rfl, ht, hii']
    case gd t sk =>
      obtain ⟨-, -, s, hs, hk, hw⟩ := hd
      subst hk
      exact Or.inl ⟨s, hs, atomOf_gd _ t s rfl hw⟩
    case gR t => exact Or.inr (Or.inl (atomOf_gR _ t rfl))
    case gV t => exact Or.inr (Or.inr (Or.inl (atomOf_gV _ t rfl)))
    case pS1 t => exact Or.inr (Or.inr (Or.inr (Or.inl (atomOf_pS1 _ t rfl))))
    case pS2 t => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (atomOf_pS2 _ t rfl)))))
    case vS t r =>
      simp only [owner, Prod.mk.injEq, OT.cq.injEq] at hq
      obtain ⟨ht, hii⟩ := hq
      have hii' := (tupI_inj hii).1
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(r, w 5), ?_, ?_⟩)))))
      · rw [ht, hii']; exact hd.2.2.1
      · rw [atomOf_vS _ t r rfl]
        have : ((t, ix w) : MT × (Fin 5 → A)) = i.1 := Prod.ext ht.symm hii'.symm
        simp only [this]
    all_goals simp [owner] at hq
  · have hown : ∀ (t : MT) (w : Tup A), t.isBig = false → ix w = i.1.2 → t = i.1.1 →
        (OT.cq t, tupI (ix w) (amin A) (amin A)) = (cqE i).1 := by
      intro t w _ h1 h2; rw [h1, h2]; rfl
    rintro (⟨s, hs, rfl⟩ | rfl | rfl | rfl | rfl | ⟨v, hv, rfl⟩ | ⟨ak, b, hb, rfl⟩)
    · refine ⟨⟨(.gd i.1.1 s.key, gdTup i.1.2 (amin A) s), i.2.1, by rw [gdTup_ix]; exact i.2.2,
        s, hs, rfl, by rw [gdTup_ix]⟩, (atomIn_iff _ _).mpr ⟨trivial, ?_⟩, ?_⟩
      · exact (hown _ _ i.2.1 (gdTup_ix _ _ _) rfl).symm
      · exact atomOf_gd _ _ s rfl (by simp only; rw [gdTup_ix])
    · refine ⟨⟨(.gR i.1.1, tupI i.1.2 (amin A) (amin A)), i.2.1, by simpa using i.2.2, by simp⟩,
        (atomIn_iff _ _).mpr ⟨trivial, (hown _ _ i.2.1 (by simp) rfl).symm⟩, ?_⟩
      exact atomOf_gR _ _ rfl
    · refine ⟨⟨(.gV i.1.1, tupI i.1.2 (amin A) (amin A)), i.2.1, by simpa using i.2.2, by simp⟩,
        (atomIn_iff _ _).mpr ⟨trivial, (hown _ _ i.2.1 (by simp) rfl).symm⟩, ?_⟩
      exact atomOf_gV _ _ rfl
    · refine ⟨⟨(.pS1 i.1.1, tupI i.1.2 (amin A) (amin A)), i.2.1, by simpa using i.2.2, by simp⟩,
        (atomIn_iff _ _).mpr ⟨trivial, (hown _ _ i.2.1 (by simp) rfl).symm⟩, ?_⟩
      exact atomOf_pS1 _ _ rfl
    · refine ⟨⟨(.pS2 i.1.1, tupI i.1.2 (amin A) (amin A)), i.2.1, by simpa using i.2.2, by simp⟩,
        (atomIn_iff _ _).mpr ⟨trivial, (hown _ _ i.2.1 (by simp) rfl).symm⟩, ?_⟩
      exact atomOf_pS2 _ _ rfl
    · refine ⟨⟨(.vS i.1.1 v.1, tupI i.1.2 v.2 (amin A)), i.2.1, by simpa using i.2.2,
        by simpa using hv, by simp⟩,
        (atomIn_iff _ _).mpr ⟨trivial, (hown _ _ i.2.1 (by simp) rfl).symm⟩, ?_⟩
      rw [atomOf_vS _ _ _ rfl]
      simp
    · refine ⟨⟨(.am i.1.1 ak, tupI i.1.2 b (amin A)), by simpa using i.2.2, by simpa using hb,
        by simp⟩, (atomIn_iff _ _).mpr ⟨trivial, ?_⟩, ?_⟩
      · simp only [owner, i.2.1, Bool.false_eq_true, if_false]
        exact (hown _ _ i.2.1 (by simp) rfl).symm
      · rw [atomOf_am _ _ _ rfl]; simp

theorem atomsOf_bigE :
    Spec.atomsOf (bigE : Out A) =
      bigSet (amin A) (els A) rnO (rRO (A := A)) (rVO (A := A)) νvO νaO := by
  ext α
  rw [mem_bigSet_iff]
  simp only [Spec.atomsOf, Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, haq, rfl⟩
    rw [atomIn_iff] at haq
    obtain ⟨ha, hq⟩ := haq
    obtain ⟨⟨ta, w⟩, hd⟩ := a
    simp only [bigE] at hq
    cases ta <;> simp only [OT.isAtom] at ha
    case am t ak =>
      simp only [owner] at hq
      split_ifs at hq with hb
      · refine Or.inr (Or.inr (Or.inr ⟨⟨(t, ix w), hb, hd.1⟩, ak, w 5, hd.2.1, ?_⟩))
        exact atomOf_am _ t ak rfl
      · simp at hq
    case cl t t' =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := hd
      refine Or.inl ⟨⟨(t, ix w), h1, h3⟩, ⟨(t', ix2 w), h2, h4⟩, ?_, atomOf_cl _ t t' rfl⟩
      intro h
      have := congrArg Subtype.val h
      simp only [Prod.mk.injEq] at this
      rcases h5 with h5 | h5
      · exact h5 this.1
      · exact h5 this.2
    case pB1 t => exact Or.inr (Or.inl ⟨⟨(t, ix w), hd.1, hd.2.1⟩, Or.inl (atomOf_pB1 _ t rfl)⟩)
    case pB2 t => exact Or.inr (Or.inl ⟨⟨(t, ix w), hd.1, hd.2.1⟩, Or.inr (atomOf_pB2 _ t rfl)⟩)
    case vB t r =>
      exact Or.inr (Or.inr (Or.inl ⟨⟨(t, ix w), hd.1, hd.2.1⟩, (r, w 5), hd.2.2.1,
        atomOf_vB _ t r rfl⟩))
    all_goals simp [owner] at hq
  · rintro (⟨i, j, hij, rfl⟩ | ⟨i, rfl | rfl⟩ | ⟨i, v, hv, rfl⟩ | ⟨i, ak, b, hb, rfl⟩)
    · have hne : i.1.1 ≠ j.1.1 ∨ ix (tup2 i.1.2 j.1.2) ≠ ix2 (tup2 i.1.2 j.1.2) := by
        rw [ix_tup2, ix2_tup2]
        by_contra h
        push_neg at h
        exact hij (Subtype.ext (Prod.ext h.1 h.2))
      refine ⟨⟨(.cl i.1.1 j.1.1, tup2 i.1.2 j.1.2), i.2.1, j.2.1, by simpa using i.2.2,
        by simpa using j.2.2, hne⟩, (atomIn_iff _ _).mpr ⟨trivial, rfl⟩, ?_⟩
      rw [atomOf_cl _ _ _ rfl]; simp
    · refine ⟨⟨(.pB1 i.1.1, tupI i.1.2 (amin A) (amin A)), i.2.1, by simpa using i.2.2,
        by simp⟩, (atomIn_iff _ _).mpr ⟨trivial, rfl⟩, ?_⟩
      rw [atomOf_pB1 _ _ rfl]; simp
    · refine ⟨⟨(.pB2 i.1.1, tupI i.1.2 (amin A) (amin A)), i.2.1, by simpa using i.2.2,
        by simp⟩, (atomIn_iff _ _).mpr ⟨trivial, rfl⟩, ?_⟩
      rw [atomOf_pB2 _ _ rfl]; simp
    · refine ⟨⟨(.vB i.1.1 v.1, tupI i.1.2 v.2 (amin A)), i.2.1, by simpa using i.2.2,
        by simpa using hv, by simp⟩, (atomIn_iff _ _).mpr ⟨trivial, rfl⟩, ?_⟩
      rw [atomOf_vB _ _ _ rfl]; simp
    · refine ⟨⟨(.am i.1.1 ak, tupI i.1.2 b (amin A)), by simpa using i.2.2, by simpa using hb,
        by simp⟩, (atomIn_iff _ _).mpr ⟨trivial, ?_⟩, ?_⟩
      · simp only [owner, i.2.1, if_true]; rfl
      · rw [atomOf_am _ _ _ rfl]; simp

theorem small_eq (q : Out A) (h : Spec.Small q) : ∃ i : SIdx (amin A), q = cqE i := by
  rw [small_iff] at h
  obtain ⟨t, ht⟩ := h
  obtain ⟨⟨t', w⟩, hd⟩ := q
  simp only at ht
  subst ht
  obtain ⟨h1, h2, h3⟩ := hd
  refine ⟨⟨(t, ix w), h1, h2⟩, Subtype.ext ?_⟩
  simp only [cqE]
  exact Prod.ext rfl h3

theorem cqE_inj : Function.Injective (cqE (A := A)) := by
  intro i j h
  have := congrArg Subtype.val h
  simp only [cqE, Prod.mk.injEq, OT.cq.injEq] at this
  exact Subtype.ext (Prod.ext this.1 (tupI_inj this.2).1)

theorem big_eq (q : Out A) (h : Spec.Big q) : q = bigE := by
  rw [big_iff] at h
  obtain ⟨⟨t, w⟩, hd⟩ := q
  simp only at h
  subst h
  exact Subtype.ext (Prod.ext rfl hd)

theorem finsum_small (F : Out A → ℕ) :
    (∑ᶠ q : Out A, if Spec.Small q then F q else 0) = ∑ i : SIdx (amin A), F (cqE i) := by
  classical
  have : Fintype (Out A) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_filter]
  have hset : (Finset.univ.filter fun q : Out A => Spec.Small q) =
      Finset.univ.image (cqE (A := A)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h; obtain ⟨i, rfl⟩ := small_eq q h; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact (small_iff _).mpr ⟨_, rfl⟩
  rw [hset, Finset.sum_image fun i _ j _ h => cqE_inj h]

theorem mAtomC_shape (t : MT) (ii : Fin 5 → A) (ak : AK) (b : A) (hb : aex (amin A) t ak ii b) :
    (mAtomC t ii ak b).rel = rnO (asym t ak ii) ∧
      (mAtomC t ii ak b).args.length = (asym t ak ii).arity (els A).length := by
  refine ⟨rfl, ?_⟩
  rw [arity_asym (amin A) (els A) rnO _ _ _ _ hb]
  simp [mAtomC, AAtom.conc]

theorem atom_shape (q : Out A) (hq : Spec.Small q ∨ Spec.Big q) (α : Atom)
    (hα : α ∈ Spec.atomsOf q) :
    (∃ s : Sym A, α.rel = rnO s ∧ α.args.length = s.arity (els A).length) ∨
      ((α.rel = rRO (A := A) ∨ α.rel = rVO (A := A)) ∧ α.args.length = (els A).length + 1) := by
  rcases hq with hq | hq
  · obtain ⟨i, rfl⟩ := small_eq q hq
    rw [atomsOf_cqE, mem_smallSet_iff] at hα
    rcases hα with ⟨s, -, rfl⟩ | rfl | rfl | rfl | rfl | ⟨v, -, rfl⟩ | ⟨ak, b, hb, rfl⟩
    · exact Or.inl ⟨s, rfl, by simp⟩
    all_goals first
      | exact Or.inr ⟨by simp, by simp⟩
      | exact Or.inl ⟨_, mAtomC_shape _ _ _ _ hb⟩
  · rw [big_eq q hq, atomsOf_bigE, mem_bigSet_iff] at hα
    rcases hα with ⟨i, j, -, rfl⟩ | ⟨i, rfl | rfl⟩ | ⟨i, v, -, rfl⟩ | ⟨i, ak, b, hb, rfl⟩
    all_goals first
      | exact Or.inr ⟨by simp, by simp⟩
      | exact Or.inl ⟨_, mAtomC_shape _ _ _ _ hb⟩

theorem consistent_out : Spec.Consistent (Out A) := by
  rintro α ⟨q, hq, hα⟩ β ⟨q', hq', hβ⟩ he
  rcases atom_shape q hq α hα with ⟨s, h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases atom_shape q' hq' β hβ with ⟨s', h1', h2'⟩ | ⟨h1', h2'⟩
  · rw [h1, h1'] at he; rw [h2, h2', rnO_inj he]
  · exfalso; rw [h1] at he
    rcases h1' with h | h <;> rw [h] at he
    · exact rnO_ne_rRO s he
    · exact rnO_ne_rVO s he
  · exfalso; rw [h1'] at he
    rcases h1 with h | h <;> rw [h] at he
    · exact rnO_ne_rRO s' he.symm
    · exact rnO_ne_rVO s' he.symm
  · rw [h2, h2']

/-- **The output decides the complement of FINSAT.** -/
theorem holds_out_iff : Spec.Holds (Out A) ↔ ¬ FinSatOn A := by
  rw [← glue (amin A) (els A) rnO (rRO (A := A)) (rVO (A := A)) νvO νaO mem_els rnO_inj
    rRO_ne_rVO rnO_ne_rRO rnO_ne_rVO νvO_inj νaO_inj νvO_ne_νaO]
  have hsum : ∀ D : Str, (∑ᶠ q : Out A, if Spec.Small q then Spec.setEval D (Spec.atomsOf q)
      else 0) = ∑ i : SIdx (amin A), Spec.setEval D
        (smallSet (amin A) (els A) rnO (rRO (A := A)) (rVO (A := A)) νvO i) := by
    intro D
    rw [finsum_small]
    simp only [atomsOf_cqE]
  unfold Spec.Holds
  simp only [hsum]
  constructor
  · rintro ⟨b, hb, -, -, -, h⟩ D hD
    rw [big_eq b hb, atomsOf_bigE] at h
    exact h D hD
  · intro h
    have hone : SIdx (amin A) := ⟨(.one, fun _ => amin A), rfl, fun _ _ => rfl⟩
    refine ⟨bigE, (big_iff _).mpr rfl, fun b' hb' => big_eq b' hb',
      ⟨cqE hone, (small_iff _).mpr ⟨_, rfl⟩⟩, consistent_out, fun D hD => ?_⟩
    rw [atomsOf_bigE]
    exact h D hD

end Holds

end Proof
