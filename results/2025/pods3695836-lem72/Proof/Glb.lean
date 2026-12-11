import Spec

/-!
# `GLB-CQA(g())` on the databases of the reduction (Appendix J)

For a bipartite graph `Mr ⊆ β × γ`, the database of Appendix J contains, for each edge
`(x, y)`, the facts `R(x, y, t)`, `S₁(y, x)`, `S₂(y, x)`, plus `R(⊥A, ⊥B, s)`, `S₁(⊥B, ⊥A)`,
`S₂(⊥B, ⊥A)`. We show that `GLB-CQA(g())` returns `F{{s, n#t}}` (with `n = |β|`) exactly when
`Mr` has a matching saturating `β`.
-/

namespace Proof

open Spec Spec.GDB

variable {α : Type}

theorem exists_repair_of_consistent [DecidableEq α] (D r0 : GDB α) (h0 : r0.Sub D)
    (hc : r0.Consistent) : ∃ r, IsRepair r D ∧ r0.Sub r := by
  classical
  let S : Finset (GDB α) :=
    (((D.R.powerset ×ˢ D.S1.powerset) ×ˢ D.S2.powerset).image
      fun p => (⟨p.1.1, p.1.2, p.2⟩ : GDB α)).filter fun r => r.Consistent ∧ r0.Sub r
  have hsub : ∀ r, r ∈ S ↔ r.Sub D ∧ r.Consistent ∧ r0.Sub r := by
    intro r
    simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_powerset,
      Prod.exists]
    constructor
    · rintro ⟨⟨a, b, c, ⟨⟨ha, hb⟩, hc⟩, rfl⟩, h⟩
      exact ⟨⟨ha, hb, hc⟩, h⟩
    · rintro ⟨⟨ha, hb, hc⟩, h⟩
      exact ⟨⟨r.R, r.S1, r.S2, ⟨⟨ha, hb⟩, hc⟩, rfl⟩, h⟩
  have hne : S.Nonempty := ⟨r0, (hsub r0).mpr ⟨h0, hc, fun _ h => h, fun _ h => h, fun _ h => h⟩⟩
  obtain ⟨r, hrS, hmax⟩ := S.exists_max_image (fun r => r.R.card + r.S1.card + r.S2.card) hne
  obtain ⟨hrD, hrc, hr0⟩ := (hsub r).mp hrS
  refine ⟨r, ⟨hrD, hrc, fun r' h1 h2 h3 => ?_⟩, hr0⟩
  have hr'S : r' ∈ S := (hsub r').mpr ⟨h2, h3, fun _ h => h1.1 (hr0.1 h), fun _ h => h1.2.1 (hr0.2.1 h),
    fun _ h => h1.2.2 (hr0.2.2 h)⟩
  have hle := hmax r' hr'S
  have c1 := Finset.card_le_card h1.1
  have c2 := Finset.card_le_card h1.2.1
  have c3 := Finset.card_le_card h1.2.2
  exact (GDB.ext (Finset.eq_of_subset_of_card_le h1.1 (by omega)).symm
    (Finset.eq_of_subset_of_card_le h1.2.1 (by omega)).symm
    (Finset.eq_of_subset_of_card_le h1.2.2 (by omega)).symm)

theorem mem_embeddings {d : GDB α} {e : α × α × ℚ≥0} :
    e ∈ embeddings d ↔ e ∈ d.R ∧ (e.2.1, e.1) ∈ d.S1 ∧ (e.2.1, e.1) ∈ d.S2 := by
  unfold embeddings
  rw [mem_filter_any]

section Matching

variable {β γ : Type} [DecidableEq α] [Fintype β]
  (ιL : β → α) (ιR : γ → α) (Mr : β → γ → Prop) (bA bB : α) (s t : ℚ≥0) (D : GDB α)

/-- The shape of the databases of the reduction. -/
structure Shape : Prop where
  injL : Function.Injective ιL
  injR : Function.Injective ιR
  neA : ∀ x, ιL x ≠ bA
  neB : ∀ y, ιR y ≠ bB
  memR : ∀ a b v, (a, b, v) ∈ D.R ↔
    (∃ x y, Mr x y ∧ a = ιL x ∧ b = ιR y ∧ v = t) ∨ (a = bA ∧ b = bB ∧ v = s)
  mem1 : ∀ b a, (b, a) ∈ D.S1 ↔ (∃ x y, Mr x y ∧ a = ιL x ∧ b = ιR y) ∨ (a = bA ∧ b = bB)
  mem2 : ∀ b a, (b, a) ∈ D.S2 ↔ (∃ x y, Mr x y ∧ a = ιL x ∧ b = ιR y) ∨ (a = bA ∧ b = bB)

variable {ιL ιR Mr bA bB s t D}

theorem Shape.bot_mem (h : Shape ιL ιR Mr bA bB s t D) {r : GDB α} (hr : IsRepair r D) :
    (bA, bB, s) ∈ r.R ∧ (bB, bA) ∈ r.S1 ∧ (bB, bA) ∈ r.S2 := by
  obtain ⟨hsub, hcons, hmax⟩ := hr
  let r' : GDB α := ⟨insert (bA, bB, s) r.R, insert (bB, bA) r.S1, insert (bB, bA) r.S2⟩
  have h1 : r.Sub r' := ⟨Finset.subset_insert _ _, Finset.subset_insert _ _,
    Finset.subset_insert _ _⟩
  have h2 : r'.Sub D := by
    refine ⟨Finset.insert_subset ?_ hsub.1, Finset.insert_subset ?_ hsub.2.1,
      Finset.insert_subset ?_ hsub.2.2⟩
    · exact (h.memR _ _ _).mpr (Or.inr ⟨rfl, rfl, rfl⟩)
    · exact (h.mem1 _ _).mpr (Or.inr ⟨rfl, rfl⟩)
    · exact (h.mem2 _ _).mpr (Or.inr ⟨rfl, rfl⟩)
  have hkR : ∀ f ∈ D.R, f.1 = bA → f = (bA, bB, s) := by
    rintro ⟨a, b, v⟩ hf (rfl : a = bA)
    rcases (h.memR _ _ _).mp hf with ⟨x, y, -, hx, -, -⟩ | ⟨-, rfl, rfl⟩
    · exact absurd hx.symm (h.neA x)
    · rfl
  have hk1 : ∀ f ∈ D.S1, f.1 = bB → f = (bB, bA) := by
    rintro ⟨b, a⟩ hf (rfl : b = bB)
    rcases (h.mem1 _ _).mp hf with ⟨x, y, -, -, hy⟩ | ⟨rfl, -⟩
    · exact absurd hy.symm (h.neB y)
    · rfl
  have hk2 : ∀ f ∈ D.S2, f.1 = bB → f = (bB, bA) := by
    rintro ⟨b, a⟩ hf (rfl : b = bB)
    rcases (h.mem2 _ _).mp hf with ⟨x, y, -, -, hy⟩ | ⟨rfl, -⟩
    · exact absurd hy.symm (h.neB y)
    · rfl
  have h3 : r'.Consistent := by
    refine ⟨?_, ?_, ?_⟩
    · intro f hf f' hf' hff'
      rcases Finset.mem_insert.mp hf with rfl | hf <;>
        rcases Finset.mem_insert.mp hf' with rfl | hf'
      · rfl
      · exact (hkR _ (hsub.1 hf') hff'.symm).symm
      · exact hkR _ (hsub.1 hf) hff'
      · exact hcons.1 f hf f' hf' hff'
    · intro f hf f' hf' hff'
      rcases Finset.mem_insert.mp hf with rfl | hf <;>
        rcases Finset.mem_insert.mp hf' with rfl | hf'
      · rfl
      · exact (hk1 _ (hsub.2.1 hf') hff'.symm).symm
      · exact hk1 _ (hsub.2.1 hf) hff'
      · exact hcons.2.1 f hf f' hf' hff'
    · intro f hf f' hf' hff'
      rcases Finset.mem_insert.mp hf with rfl | hf <;>
        rcases Finset.mem_insert.mp hf' with rfl | hf'
      · rfl
      · exact (hk2 _ (hsub.2.2 hf') hff'.symm).symm
      · exact hk2 _ (hsub.2.2 hf) hff'
      · exact hcons.2.2 f hf f' hf' hff'
  have := hmax r' h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · rw [← this]; exact Finset.mem_insert_self _ _
  · rw [← this]; exact Finset.mem_insert_self _ _
  · rw [← this]; exact Finset.mem_insert_self _ _

/-- The non-bottom embeddings of a sub-instance. -/
noncomputable def ebody (bA bB : α) (s : ℚ≥0) (r : GDB α) : Finset (α × α × ℚ≥0) :=
  (embeddings r).erase (bA, bB, s)

theorem Shape.mem_ebody (h : Shape ιL ιR Mr bA bB s t D) {r : GDB α} (hr : r.Sub D)
    {e : α × α × ℚ≥0} (he : e ∈ ebody bA bB s r) :
    ∃ x y, Mr x y ∧ e = (ιL x, ιR y, t) := by
  obtain ⟨hne, he⟩ := Finset.mem_erase.mp he
  obtain ⟨a, b, v⟩ := e
  have hR := hr.1 (mem_embeddings.mp he).1
  rcases (h.memR _ _ _).mp hR with ⟨x, y, hxy, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨x, y, hxy, rfl⟩
  · exact absurd rfl hne

theorem Shape.card_ebody_le (h : Shape ιL ιR Mr bA bB s t D) {r : GDB α} (hr : r.Sub D)
    (hc : r.Consistent) : (ebody bA bB s r).card ≤ Fintype.card β := by
  classical
  have hinj : Set.InjOn (fun e : α × α × ℚ≥0 => e.1) (ebody bA bB s r : Set _) := by
    intro e he e' he' hee
    have h1 := (mem_embeddings.mp (Finset.mem_erase.mp he).2).1
    have h2 := (mem_embeddings.mp (Finset.mem_erase.mp he').2).1
    exact hc.1 e h1 e' h2 hee
  rw [← Finset.card_image_of_injOn hinj]
  calc ((ebody bA bB s r).image fun e => e.1).card ≤ (Finset.univ.image ιL).card := by
        apply Finset.card_le_card
        intro a ha
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨x, y, -, rfl⟩ := h.mem_ebody hr he
        exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
    _ ≤ Fintype.card β := Finset.card_image_le

theorem Shape.values_eq (h : Shape ιL ιR Mr bA bB s t D) {r : GDB α} (hr : IsRepair r D) :
    values r = s ::ₘ Multiset.replicate (ebody bA bB s r).card t := by
  have hbot : (bA, bB, s) ∈ embeddings r := by
    obtain ⟨h1, h2, h3⟩ := h.bot_mem hr
    exact mem_embeddings.mpr ⟨h1, h2, h3⟩
  rw [values, ← Finset.insert_erase hbot, Finset.insert_val_of_notMem (Finset.notMem_erase _ _),
    Multiset.map_cons]
  congr 1
  rw [Multiset.eq_replicate]
  refine ⟨by rw [Multiset.card_map]; rfl, fun b hb => ?_⟩
  obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp hb
  obtain ⟨x, y, -, rfl⟩ := h.mem_ebody hr.1 he
  rfl

/-- The main combinatorial lemma: `GLB-CQA(g())` returns `F{{s, n#t}}` iff `Mr` has a
matching saturating `β`. -/
theorem Shape.glb_iff (h : Shape ιL ιR Mr bA bB s t D) (p : Problem.Param)
    (hchain : ∀ i : ℕ, p.F (s ::ₘ Multiset.replicate (i + 1) t) <
      p.F (s ::ₘ Multiset.replicate i t)) :
    GlbCqaEq p D (p.F (s ::ₘ Multiset.replicate (Fintype.card β) t)) ↔
      ∃ f : β → γ, Function.Injective f ∧ ∀ x, Mr x (f x) := by
  classical
  have hanti : StrictAnti fun i : ℕ => p.F (s ::ₘ Multiset.replicate i t) :=
    strictAnti_nat_of_succ_lt hchain
  have hval : ∀ r, IsRepair r D →
      p.F (s ::ₘ Multiset.replicate (Fintype.card β) t) ≤ p.F (values r) := by
    intro r hr
    rw [h.values_eq hr]
    exact hanti.antitone (h.card_ebody_le hr.1 hr.2.1)
  have hnonempty : ∀ r, IsRepair r D → (embeddings r).Nonempty := by
    intro r hr
    obtain ⟨h1, h2, h3⟩ := h.bot_mem hr
    exact ⟨_, mem_embeddings.mpr ⟨h1, h2, h3⟩⟩
  constructor
  · rintro ⟨-, ⟨r, hr, hrv⟩, -⟩
    rw [h.values_eq hr] at hrv
    have hcard : (ebody bA bB s r).card = Fintype.card β := hanti.injective hrv
    -- every `ιL x` is the first component of a body embedding
    have himg : (ebody bA bB s r).image (fun e => e.1) = Finset.univ.image ιL := by
      apply Finset.eq_of_subset_of_card_le
      · intro a ha
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨x, y, -, rfl⟩ := h.mem_ebody hr.1 he
        exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
      · rw [Finset.card_image_of_injective _ h.injL, Finset.card_univ, ← hcard]
        refine le_of_eq (Finset.card_image_of_injOn ?_).symm
        intro e he e' he' hee
        exact hr.2.1.1 e (mem_embeddings.mp (Finset.mem_erase.mp he).2).1 e'
          (mem_embeddings.mp (Finset.mem_erase.mp he').2).1 hee
    have hex : ∀ x, ∃ y, Mr x y ∧ (ιL x, ιR y, t) ∈ embeddings r := by
      intro x
      have : ιL x ∈ (ebody bA bB s r).image (fun e => e.1) := by
        rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
      obtain ⟨e, he, hex⟩ := Finset.mem_image.mp this
      obtain ⟨x', y, hxy, rfl⟩ := h.mem_ebody hr.1 he
      obtain rfl := h.injL hex
      exact ⟨y, hxy, (Finset.mem_erase.mp he).2⟩
    choose f hf1 hf2 using hex
    refine ⟨f, fun x x' hxx => ?_, hf1⟩
    have e1 := (mem_embeddings.mp (hf2 x)).2.1
    have e2 := (mem_embeddings.mp (hf2 x')).2.1
    have := hr.2.1.2.1 _ e1 _ e2 (by simp [hxx])
    exact h.injL (Prod.ext_iff.mp this).2
  · rintro ⟨f, hf, hM⟩
    let r0 : GDB α :=
      ⟨insert (bA, bB, s) (Finset.univ.image fun x => (ιL x, ιR (f x), t)),
        insert (bB, bA) (Finset.univ.image fun x => (ιR (f x), ιL x)),
        insert (bB, bA) (Finset.univ.image fun x => (ιR (f x), ιL x))⟩
    have h0 : r0.Sub D := by
      refine ⟨Finset.insert_subset ((h.memR _ _ _).mpr (Or.inr ⟨rfl, rfl, rfl⟩)) ?_,
        Finset.insert_subset ((h.mem1 _ _).mpr (Or.inr ⟨rfl, rfl⟩)) ?_,
        Finset.insert_subset ((h.mem2 _ _).mpr (Or.inr ⟨rfl, rfl⟩)) ?_⟩
      · intro e he
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp he
        exact (h.memR _ _ _).mpr (Or.inl ⟨x, f x, hM x, rfl, rfl, rfl⟩)
      · intro e he
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp he
        exact (h.mem1 _ _).mpr (Or.inl ⟨x, f x, hM x, rfl, rfl⟩)
      · intro e he
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp he
        exact (h.mem2 _ _).mpr (Or.inl ⟨x, f x, hM x, rfl, rfl⟩)
    have hSc : ∀ g ∈ insert (bB, bA) (Finset.univ.image fun x => (ιR (f x), ιL x)),
        ∀ g' ∈ insert (bB, bA) (Finset.univ.image fun x => (ιR (f x), ιL x)),
        g.1 = g'.1 → g = g' := by
      intro g hg g' hg' hgg
      rcases Finset.mem_insert.mp hg with rfl | hg <;>
        rcases Finset.mem_insert.mp hg' with rfl | hg'
      · rfl
      · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hg'
        exact absurd hgg.symm (h.neB _)
      · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hg
        exact absurd hgg (h.neB _)
      · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hg
        obtain ⟨x', -, rfl⟩ := Finset.mem_image.mp hg'
        obtain rfl := hf (h.injR hgg)
        rfl
    have hc0 : r0.Consistent := by
      refine ⟨?_, hSc, hSc⟩
      intro g hg g' hg' hgg
      rcases Finset.mem_insert.mp hg with rfl | hg <;>
        rcases Finset.mem_insert.mp hg' with rfl | hg'
      · rfl
      · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hg'
        exact absurd hgg.symm (h.neA _)
      · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hg
        exact absurd hgg (h.neA _)
      · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hg
        obtain ⟨x', -, rfl⟩ := Finset.mem_image.mp hg'
        obtain rfl := h.injL hgg
        rfl
    obtain ⟨r, hr, hr0⟩ := exists_repair_of_consistent D r0 h0 hc0
    have hge : Fintype.card β ≤ (ebody bA bB s r).card := by
      have hsub : (Finset.univ.image fun x => (ιL x, ιR (f x), t)) ⊆ ebody bA bB s r := by
        intro e he
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp he
        refine Finset.mem_erase.mpr ⟨fun heq => h.neA x (Prod.ext_iff.mp heq).1, ?_⟩
        refine mem_embeddings.mpr ⟨hr0.1 (Finset.mem_insert_of_mem he), ?_, ?_⟩
        · exact hr0.2.1 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
        · exact hr0.2.2 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
      have := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ (fun x x' hxx => h.injL (Prod.ext_iff.mp hxx).1),
        Finset.card_univ] at this
    have heq : (ebody bA bB s r).card = Fintype.card β :=
      le_antisymm (h.card_ebody_le hr.1 hr.2.1) hge
    refine ⟨hnonempty, ⟨r, hr, ?_⟩, ?_⟩
    · rw [h.values_eq hr, heq]
    · rintro w ⟨r', hr', rfl⟩
      exact hval r' hr'

end Matching

end Proof
