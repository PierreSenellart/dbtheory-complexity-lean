import Spec

/-!
# The database of the reduction, and its combinatorics

The database `gDB` built from a digraph `Adj` on a finite vertex type `V` (the reduction of the
proof of Lemma 7.3, Appendix K, specialized to `SUM` with `s = K`, `t = -1`, `m` large):

* `S₁(v, c₁)`, `S₁(v, d)`, `S₂(v, c₂)`, `S₂(v, d)` for every vertex `v`;
* `T(u, v, -1)` for every arc `u → v` with `u ≠ v`;
* `T(v, v, m)` for every vertex `v`;
* `S₁(⊥, c₁)`, `S₂(⊥, c₂)`, `T(⊥, ⊥, K)`.

GLB-CQA of this database is at most `0` iff some cut has at least `K` arcs.
-/

open Problem

namespace Proof79

open Classical

/-! ### Generic facts about repairs -/

section Generic

variable {db r : DB}

theorem s1_mem_of_unique (hr : IsRepair db r) {f : ℕ × ℕ} (hf : f ∈ db.s₁)
    (hu : ∀ g ∈ db.s₁, g.1 = f.1 → g = f) : f ∈ r.s₁ := by
  obtain ⟨hsub, ⟨c1, c2, c3⟩, hmax⟩ := hr
  let r' : DB := ⟨insert f r.s₁, r.s₂, r.t⟩
  have h := hmax r' ⟨Finset.subset_insert _ _, subset_refl _, subset_refl _⟩
    ⟨Finset.insert_subset hf hsub.1, hsub.2.1, hsub.2.2⟩ ⟨?_, c2, c3⟩
  · have : r'.s₁ = r.s₁ := by rw [h]
    rw [← this]; exact Finset.mem_insert_self _ _
  · intro g hg g' hg' he
    rw [Finset.mem_insert] at hg hg'
    rcases hg with rfl | hg <;> rcases hg' with rfl | hg'
    · rfl
    · exact (hu g' (hsub.1 hg') he.symm).symm
    · exact (hu g (hsub.1 hg) he)
    · exact c1 g hg g' hg' he

theorem s2_mem_of_unique (hr : IsRepair db r) {f : ℕ × ℕ} (hf : f ∈ db.s₂)
    (hu : ∀ g ∈ db.s₂, g.1 = f.1 → g = f) : f ∈ r.s₂ := by
  obtain ⟨hsub, ⟨c1, c2, c3⟩, hmax⟩ := hr
  let r' : DB := ⟨r.s₁, insert f r.s₂, r.t⟩
  have h := hmax r' ⟨subset_refl _, Finset.subset_insert _ _, subset_refl _⟩
    ⟨hsub.1, Finset.insert_subset hf hsub.2.1, hsub.2.2⟩ ⟨c1, ?_, c3⟩
  · have : r'.s₂ = r.s₂ := by rw [h]
    rw [← this]; exact Finset.mem_insert_self _ _
  · intro g hg g' hg' he
    rw [Finset.mem_insert] at hg hg'
    rcases hg with rfl | hg <;> rcases hg' with rfl | hg'
    · rfl
    · exact (hu g' (hsub.2.1 hg') he.symm).symm
    · exact (hu g (hsub.2.1 hg) he)
    · exact c2 g hg g' hg' he

theorem t_mem_of_unique (hr : IsRepair db r) {f : ℕ × ℕ × ℤ} (hf : f ∈ db.t)
    (hu : ∀ g ∈ db.t, g.1 = f.1 → g.2.1 = f.2.1 → g = f) : f ∈ r.t := by
  obtain ⟨hsub, ⟨c1, c2, c3⟩, hmax⟩ := hr
  let r' : DB := ⟨r.s₁, r.s₂, insert f r.t⟩
  have h := hmax r' ⟨subset_refl _, subset_refl _, Finset.subset_insert _ _⟩
    ⟨hsub.1, hsub.2.1, Finset.insert_subset hf hsub.2.2⟩ ⟨c1, c2, ?_⟩
  · have : r'.t = r.t := by rw [h]
    rw [← this]; exact Finset.mem_insert_self _ _
  · intro g hg g' hg' he he'
    rw [Finset.mem_insert] at hg hg'
    rcases hg with rfl | hg <;> rcases hg' with rfl | hg'
    · rfl
    · exact (hu g' (hsub.2.2 hg') he.symm he'.symm).symm
    · exact (hu g (hsub.2.2 hg) he he')
    · exact c3 g hg g' hg' he he'

/-- A consistent subset that meets every key of the database is a repair. -/
theorem isRepair_of (hsub : r.Sub db) (hc : r.Consistent)
    (h1 : ∀ f ∈ db.s₁, ∃ g ∈ r.s₁, g.1 = f.1) (h2 : ∀ f ∈ db.s₂, ∃ g ∈ r.s₂, g.1 = f.1)
    (h3 : ∀ f ∈ db.t, ∃ g ∈ r.t, g.1 = f.1 ∧ g.2.1 = f.2.1) : IsRepair db r := by
  refine ⟨hsub, hc, fun r' hrr' hr'db hc' => ?_⟩
  refine Spec.DB.ext' ?_ ?_ ?_
  · refine Finset.Subset.antisymm (fun f hf => ?_) hrr'.1
    obtain ⟨g, hg, he⟩ := h1 f (hr'db.1 hf)
    rw [hc'.1 f hf g (hrr'.1 hg) he.symm]; exact hg
  · refine Finset.Subset.antisymm (fun f hf => ?_) hrr'.2.1
    obtain ⟨g, hg, he⟩ := h2 f (hr'db.2.1 hf)
    rw [hc'.2.1 f hf g (hrr'.2.1 hg) he.symm]; exact hg
  · refine Finset.Subset.antisymm (fun f hf => ?_) hrr'.2.2
    obtain ⟨g, hg, he, he'⟩ := h3 f (hr'db.2.2 hf)
    rw [hc'.2.2 f hf g (hrr'.2.2 hg) he.symm he'.symm]; exact hg

theorem sumValue_ge (p : Param) (hn : NumericOK db) (hs : r.Sub db) :
    -(db.t.card : ℤ) ≤ sumValue p r := by
  unfold sumValue
  have h1 : (embeddingFacts p r).card ≤ db.t.card :=
    Finset.card_le_card ((Finset.filter_subset _ _).trans hs.2.2)
  have h2 : ∑ f ∈ embeddingFacts p r, (-1 : ℤ) ≤ ∑ f ∈ embeddingFacts p r, f.2.2 :=
    Finset.sum_le_sum fun f hf => hn f (hs.2.2 (Finset.filter_subset _ _ hf))
  simp only [Finset.sum_const, smul_neg, nsmul_eq_mul, mul_one] at h2
  have : ((embeddingFacts p r).card : ℤ) ≤ db.t.card := by exact_mod_cast h1
  linarith

end Generic

/-! ### The database -/

section Build

variable {V : Type} [Fintype V] (p : Param) (ν : V → ℕ) (dN bN : ℕ) (Adj : V → V → Prop)
  (m K : ℕ)

/-- The arcs `u → v` with `u ≠ v`. -/
noncomputable def edges : Finset (V × V) := Finset.univ.filter fun e => Adj e.1 e.2 ∧ e.1 ≠ e.2

noncomputable def gS1 : Finset (ℕ × ℕ) :=
  Finset.univ.image (fun v => (ν v, p.c₁)) ∪ Finset.univ.image (fun v => (ν v, dN)) ∪
    {(bN, p.c₁)}

noncomputable def gS2 : Finset (ℕ × ℕ) :=
  Finset.univ.image (fun v => (ν v, p.c₂)) ∪ Finset.univ.image (fun v => (ν v, dN)) ∪
    {(bN, p.c₂)}

noncomputable def gTe : Finset (ℕ × ℕ × ℤ) := (edges Adj).image fun e => (ν e.1, ν e.2, (-1 : ℤ))

noncomputable def gTd : Finset (ℕ × ℕ × ℤ) := Finset.univ.image fun v => (ν v, ν v, (m : ℤ))

noncomputable def gT : Finset (ℕ × ℕ × ℤ) := gTe ν Adj ∪ gTd ν m ∪ {(bN, bN, (K : ℤ))}

noncomputable def gDB : DB := ⟨gS1 p ν dN bN, gS2 p ν dN bN, gT ν bN Adj m K⟩

/-- The cut of `S`, as a finset of arcs. -/
noncomputable def cutF (S : V → Prop) : Finset (V × V) :=
  Finset.univ.filter fun e => Adj e.1 e.2 ∧ S e.1 ∧ ¬S e.2

/-- The repair chosen by a cut. -/
noncomputable def rS (S : V → Prop) : DB :=
  ⟨Finset.univ.image (fun v => (ν v, if S v then p.c₁ else dN)) ∪ {(bN, p.c₁)},
    Finset.univ.image (fun v => (ν v, if S v then dN else p.c₂)) ∪ {(bN, p.c₂)},
    gT ν bN Adj m K⟩

variable {p ν dN bN Adj m K}

theorem mem_rS1 {S : V → Prop} {f : ℕ × ℕ} :
    f ∈ (rS p ν dN bN Adj m K S).s₁ ↔ (∃ v, f = (ν v, if S v then p.c₁ else dN)) ∨
      f = (bN, p.c₁) := by
  simp only [rS, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · rintro (⟨v, rfl⟩ | rfl)
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr rfl
  · rintro (⟨v, rfl⟩ | rfl)
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr rfl

theorem mem_rS2 {S : V → Prop} {f : ℕ × ℕ} :
    f ∈ (rS p ν dN bN Adj m K S).s₂ ↔ (∃ v, f = (ν v, if S v then dN else p.c₂)) ∨
      f = (bN, p.c₂) := by
  simp only [rS, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · rintro (⟨v, rfl⟩ | rfl)
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr rfl
  · rintro (⟨v, rfl⟩ | rfl)
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr rfl

theorem mem_gS1 {f : ℕ × ℕ} : f ∈ gS1 p ν dN bN ↔
    (∃ v, f = (ν v, p.c₁)) ∨ (∃ v, f = (ν v, dN)) ∨ f = (bN, p.c₁) := by
  simp only [gS1, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · rintro ((⟨v, rfl⟩ | ⟨v, rfl⟩) | rfl)
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr (Or.inl ⟨v, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  · rintro (⟨v, rfl⟩ | ⟨v, rfl⟩ | rfl)
    · exact Or.inl (Or.inl ⟨v, rfl⟩)
    · exact Or.inl (Or.inr ⟨v, rfl⟩)
    · exact Or.inr rfl

theorem mem_gS2 {f : ℕ × ℕ} : f ∈ gS2 p ν dN bN ↔
    (∃ v, f = (ν v, p.c₂)) ∨ (∃ v, f = (ν v, dN)) ∨ f = (bN, p.c₂) := by
  simp only [gS2, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · rintro ((⟨v, rfl⟩ | ⟨v, rfl⟩) | rfl)
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr (Or.inl ⟨v, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  · rintro (⟨v, rfl⟩ | ⟨v, rfl⟩ | rfl)
    · exact Or.inl (Or.inl ⟨v, rfl⟩)
    · exact Or.inl (Or.inr ⟨v, rfl⟩)
    · exact Or.inr rfl

theorem mem_gT {f : ℕ × ℕ × ℤ} : f ∈ gT ν bN Adj m K ↔
    (∃ u v, Adj u v ∧ u ≠ v ∧ f = (ν u, ν v, -1)) ∨ (∃ v, f = (ν v, ν v, (m : ℤ))) ∨
      f = (bN, bN, (K : ℤ)) := by
  simp only [gT, gTe, gTd, edges, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and, Finset.mem_singleton, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ((⟨u, v, ⟨h1, h2⟩, rfl⟩ | ⟨v, rfl⟩) | rfl)
    · exact Or.inl ⟨u, v, h1, h2, rfl⟩
    · exact Or.inr (Or.inl ⟨v, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  · rintro (⟨u, v, h1, h2, rfl⟩ | ⟨v, rfl⟩ | rfl)
    · exact Or.inl (Or.inl ⟨u, v, ⟨h1, h2⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨v, rfl⟩)
    · exact Or.inr rfl

/-- The hypotheses on the names. -/
structure Hyp (p : Param) (ν : V → ℕ) (dN bN : ℕ) : Prop where
  inj : Function.Injective ν
  nb : ∀ v, ν v ≠ bN
  d1 : dN ≠ p.c₁
  d2 : dN ≠ p.c₂

variable (H : Hyp p ν dN bN)
include H

theorem gT_unique {f g : ℕ × ℕ × ℤ} (hf : f ∈ gT ν bN Adj m K) (hg : g ∈ gT ν bN Adj m K)
    (h1 : g.1 = f.1) (h2 : g.2.1 = f.2.1) : g = f := by
  rw [mem_gT] at hf hg
  rcases hf with ⟨u, v, -, huv, rfl⟩ | ⟨v, rfl⟩ | rfl <;>
    rcases hg with ⟨u', v', -, huv', rfl⟩ | ⟨v', rfl⟩ | rfl <;>
    simp only at h1 h2
  · rw [H.inj h1, H.inj h2]
  · exact absurd ((H.inj h1).symm.trans (H.inj h2)) huv
  · exact absurd (H.nb _ h1.symm) id
  · exact absurd ((H.inj h1).trans (H.inj h2).symm) huv'
  · rw [H.inj h1]
  · exact absurd (H.nb _ h1.symm) id
  · exact absurd (H.nb _ h1) id
  · exact absurd (H.nb _ h1) id
  · rfl

theorem repair_t {r : DB} (hr : IsRepair (gDB p ν dN bN Adj m K) r) : r.t = gT ν bN Adj m K :=
  Finset.Subset.antisymm hr.1.2.2 fun _ hf =>
    t_mem_of_unique hr hf fun _ hg h1 h2 => gT_unique H hf hg h1 h2

theorem repair_bot1 {r : DB} (hr : IsRepair (gDB p ν dN bN Adj m K) r) : (bN, p.c₁) ∈ r.s₁ := by
  refine s1_mem_of_unique hr (mem_gS1.mpr (Or.inr (Or.inr rfl))) fun g hg he => ?_
  rcases mem_gS1.mp hg with ⟨v, rfl⟩ | ⟨v, rfl⟩ | rfl
  · exact absurd he (H.nb v)
  · exact absurd he (H.nb v)
  · rfl

theorem repair_bot2 {r : DB} (hr : IsRepair (gDB p ν dN bN Adj m K) r) : (bN, p.c₂) ∈ r.s₂ := by
  refine s2_mem_of_unique hr (mem_gS2.mpr (Or.inr (Or.inr rfl))) fun g hg he => ?_
  rcases mem_gS2.mp hg with ⟨v, rfl⟩ | ⟨v, rfl⟩ | rfl
  · exact absurd he (H.nb v)
  · exact absurd he (H.nb v)
  · rfl

/-- The value of `g()` on a sub-instance that keeps all `T`-facts and the facts of `⊥`. -/
theorem sumValue_eq {r : DB} (ht : r.t = gT ν bN Adj m K) (h1 : (bN, p.c₁) ∈ r.s₁)
    (h2 : (bN, p.c₂) ∈ r.s₂) :
    sumValue p r = (K : ℤ) + (m : ℤ) *
        ((Finset.univ.filter fun v => (ν v, p.c₁) ∈ r.s₁ ∧ (ν v, p.c₂) ∈ r.s₂).card : ℤ) -
      (((edges Adj).filter fun e => (ν e.1, p.c₁) ∈ r.s₁ ∧ (ν e.2, p.c₂) ∈ r.s₂).card : ℤ) := by
  unfold sumValue embeddingFacts
  rw [ht, gT]
  have hd1 : Disjoint (gTe ν Adj) (gTd ν m) := by
    rw [Finset.disjoint_left]
    intro f hf hf'
    simp only [gTe, gTd, edges, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hf hf'
    obtain ⟨⟨u, v⟩, ⟨-, huv⟩, rfl⟩ := hf
    obtain ⟨w, hw⟩ := hf'
    simp only [Prod.mk.injEq] at hw
    exact huv ((H.inj hw.1).symm.trans (H.inj hw.2.1))
  have hd2 : Disjoint (gTe ν Adj ∪ gTd ν m) {(bN, bN, (K : ℤ))} := by
    rw [Finset.disjoint_singleton_right]
    intro hf
    rcases Finset.mem_union.mp hf with hf | hf
    · simp only [gTe, Finset.mem_image] at hf
      obtain ⟨e, -, he⟩ := hf
      exact H.nb e.1 (congrArg Prod.fst he)
    · simp only [gTd, Finset.mem_image] at hf
      obtain ⟨e, -, he⟩ := hf
      exact H.nb e (congrArg Prod.fst he)
  rw [Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hd2),
    Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hd1)]
  have e3 : ({(bN, bN, (K : ℤ))} : Finset (ℕ × ℕ × ℤ)).filter
      (fun f => (f.1, p.c₁) ∈ r.s₁ ∧ (f.2.1, p.c₂) ∈ r.s₂) = {(bN, bN, (K : ℤ))} := by
    rw [Finset.filter_singleton, if_pos ⟨h1, h2⟩]
  rw [e3, Finset.sum_singleton]
  unfold gTe gTd
  rw [Finset.filter_image, Finset.filter_image, Finset.sum_image, Finset.sum_image]
  · simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  · intro a _ b _ he
    exact H.inj (congrArg Prod.fst he)
  · intro a _ b _ he
    simp only [Prod.mk.injEq] at he
    exact Prod.ext (H.inj he.1) (H.inj he.2.1)

theorem isRepair_rS (S : V → Prop) : IsRepair (gDB p ν dN bN Adj m K) (rS p ν dN bN Adj m K S) := by
  refine isRepair_of ⟨?_, ?_, subset_refl _⟩ ⟨?_, ?_, ?_⟩ ?_ ?_ ?_
  · intro f hf
    rcases mem_rS1.mp hf with ⟨v, rfl⟩ | rfl
    · change _ ∈ gS1 p ν dN bN
      rw [mem_gS1]
      by_cases hv : S v
      · exact Or.inl ⟨v, by simp [hv]⟩
      · exact Or.inr (Or.inl ⟨v, by simp [hv]⟩)
    · exact mem_gS1.mpr (Or.inr (Or.inr rfl))
  · intro f hf
    rcases mem_rS2.mp hf with ⟨v, rfl⟩ | rfl
    · change _ ∈ gS2 p ν dN bN
      rw [mem_gS2]
      by_cases hv : S v
      · exact Or.inr (Or.inl ⟨v, by simp [hv]⟩)
      · exact Or.inl ⟨v, by simp [hv]⟩
    · exact mem_gS2.mpr (Or.inr (Or.inr rfl))
  · intro f hf g hg he
    rcases mem_rS1.mp hf with ⟨v, rfl⟩ | rfl <;> rcases mem_rS1.mp hg with ⟨w, rfl⟩ | rfl
    · rw [H.inj he]
    · exact absurd he (H.nb v)
    · exact absurd he.symm (H.nb w)
    · rfl
  · intro f hf g hg he
    rcases mem_rS2.mp hf with ⟨v, rfl⟩ | rfl <;> rcases mem_rS2.mp hg with ⟨w, rfl⟩ | rfl
    · rw [H.inj he]
    · exact absurd he (H.nb v)
    · exact absurd he.symm (H.nb w)
    · rfl
  · intro f hf g hg he he'
    exact gT_unique H hg hf he he'
  · intro f hf
    rcases mem_gS1.mp hf with ⟨v, rfl⟩ | ⟨v, rfl⟩ | rfl
    · exact ⟨_, mem_rS1.mpr (Or.inl ⟨v, rfl⟩), rfl⟩
    · exact ⟨_, mem_rS1.mpr (Or.inl ⟨v, rfl⟩), rfl⟩
    · exact ⟨_, mem_rS1.mpr (Or.inr rfl), rfl⟩
  · intro f hf
    rcases mem_gS2.mp hf with ⟨v, rfl⟩ | ⟨v, rfl⟩ | rfl
    · exact ⟨_, mem_rS2.mpr (Or.inl ⟨v, rfl⟩), rfl⟩
    · exact ⟨_, mem_rS2.mpr (Or.inl ⟨v, rfl⟩), rfl⟩
    · exact ⟨_, mem_rS2.mpr (Or.inr rfl), rfl⟩
  · intro f hf
    exact ⟨f, hf, rfl, rfl⟩

theorem sumValue_rS (S : V → Prop) :
    sumValue p (rS p ν dN bN Adj m K S) = (K : ℤ) - ((cutF Adj S).card : ℤ) := by
  have hA : ∀ v, (ν v, p.c₁) ∈ (rS p ν dN bN Adj m K S).s₁ ↔ S v := by
    intro v
    rw [mem_rS1]
    constructor
    · rintro (⟨w, hw⟩ | hw)
      · simp only [Prod.mk.injEq] at hw
        rw [← H.inj hw.1] at hw
        by_contra hS
        rw [if_neg hS] at hw
        exact H.d1 hw.2.symm
      · exact absurd (congrArg Prod.fst hw) (H.nb v)
    · intro hS
      exact Or.inl ⟨v, by simp [hS]⟩
  have hB : ∀ v, (ν v, p.c₂) ∈ (rS p ν dN bN Adj m K S).s₂ ↔ ¬S v := by
    intro v
    rw [mem_rS2]
    constructor
    · rintro (⟨w, hw⟩ | hw)
      · simp only [Prod.mk.injEq] at hw
        rw [← H.inj hw.1] at hw
        intro hS
        rw [if_pos hS] at hw
        exact H.d2 hw.2.symm
      · exact absurd (congrArg Prod.fst hw) (H.nb v)
    · intro hS
      exact Or.inl ⟨v, by simp [hS]⟩
  rw [sumValue_eq H rfl (mem_rS1.mpr (Or.inr rfl)) (mem_rS2.mpr (Or.inr rfl))]
  have e1 : (Finset.univ.filter fun v => (ν v, p.c₁) ∈ (rS p ν dN bN Adj m K S).s₁ ∧
      (ν v, p.c₂) ∈ (rS p ν dN bN Adj m K S).s₂) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro v _ h
    exact (hB v).mp h.2 ((hA v).mp h.1)
  have e2 : ((edges Adj).filter fun e => (ν e.1, p.c₁) ∈ (rS p ν dN bN Adj m K S).s₁ ∧
      (ν e.2, p.c₂) ∈ (rS p ν dN bN Adj m K S).s₂) = cutF Adj S := by
    ext e
    simp only [edges, cutF, Finset.mem_filter, Finset.mem_univ, true_and, hA, hB]
    constructor
    · rintro ⟨⟨h1, -⟩, h2, h3⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, fun h => h3 (h ▸ h2)⟩, h2, h3⟩
  rw [e1, e2]
  simp

/-! ### The main equivalence -/

omit H in
theorem numericOK_gDB : NumericOK (gDB p ν dN bN Adj m K) := by
  intro f hf
  rcases mem_gT.mp hf with ⟨u, v, -, -, rfl⟩ | ⟨v, rfl⟩ | rfl
  · exact le_refl _
  · simp only; omega
  · simp only; omega

theorem hasEmbedding_of_repair {r : DB} (hr : IsRepair (gDB p ν dN bN Adj m K) r) :
    HasEmbedding p r := by
  refine ⟨(bN, bN, (K : ℤ)), ?_⟩
  unfold embeddingFacts
  rw [Finset.mem_filter, repair_t H hr]
  exact ⟨mem_gT.mpr (Or.inr (Or.inr rfl)), repair_bot1 H hr, repair_bot2 H hr⟩

theorem glbCQA_gDB :
    glbCQA p (gDB p ν dN bN Adj m K) =
      some (sInf {v : ℤ | ∃ r : DB, IsRepair (gDB p ν dN bN Adj m K) r ∧ sumValue p r = v}) := by
  unfold glbCQA
  rw [if_pos fun r hr => hasEmbedding_of_repair H hr]

omit H in
theorem bdd_values :
    BddBelow {v : ℤ | ∃ r : DB, IsRepair (gDB p ν dN bN Adj m K) r ∧ sumValue p r = v} := by
  refine ⟨-((gDB p ν dN bN Adj m K).t.card : ℤ), ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  exact sumValue_ge p numericOK_gDB hr.1

omit H in
/-- The key counting step: arcs from `A` to `B` are cut arcs of `A \ B`, or touch `A ∩ B`. -/
theorem card_le_cut (hm : 2 * Fintype.card V ≤ m) (A B : V → Prop) [DecidablePred A]
    [DecidablePred B] :
    ((edges Adj).filter fun e => A e.1 ∧ B e.2).card ≤
      (cutF Adj fun v => A v ∧ ¬B v).card + m * (Finset.univ.filter fun v => A v ∧ B v).card := by
  set C := Finset.univ.filter fun v => A v ∧ B v
  have hsub : ((edges Adj).filter fun e => A e.1 ∧ B e.2) ⊆
      cutF Adj (fun v => A v ∧ ¬B v) ∪ (C ×ˢ Finset.univ ∪ Finset.univ ×ˢ C) := by
    intro e he
    simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨⟨hadj, -⟩, ha, hb⟩ := he
    simp only [cutF, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, and_true]
    by_cases h1 : B e.1
    · exact Or.inr (Or.inl ⟨ha, h1⟩)
    by_cases h2 : A e.2
    · exact Or.inr (Or.inr ⟨h2, hb⟩)
    · exact Or.inl ⟨hadj, ⟨ha, h1⟩, fun h => h2 h.1⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  refine Nat.add_le_add_left ((Finset.card_union_le _ _).trans ?_) _
  rw [Finset.card_product, Finset.card_product, Finset.card_univ]
  have : 2 * Fintype.card V * C.card ≤ m * C.card := Nat.mul_le_mul_right _ hm
  nlinarith

theorem isYes_gDB_iff (hm : 2 * Fintype.card V ≤ m) :
    IsYes p ⟨gDB p ν dN bN Adj m K, 0⟩ ↔ ∃ S : V → Prop, K ≤ (cutF Adj S).card := by
  constructor
  · rintro ⟨-, x, hx, hle⟩
    rw [glbCQA_gDB H, Option.some.injEq] at hx
    have hne : Set.Nonempty
        {v : ℤ | ∃ r : DB, IsRepair (gDB p ν dN bN Adj m K) r ∧ sumValue p r = v} :=
      ⟨_, rS p ν dN bN Adj m K (fun _ => False), isRepair_rS H _, rfl⟩
    obtain ⟨r, hr, hv⟩ := Int.csInf_mem hne bdd_values
    rw [hx] at hv
    rw [sumValue_eq H (repair_t H hr) (repair_bot1 H hr) (repair_bot2 H hr)] at hv
    refine ⟨fun v => (ν v, p.c₁) ∈ r.s₁ ∧ ¬(ν v, p.c₂) ∈ r.s₂, ?_⟩
    have hc := card_le_cut (Adj := Adj) hm (fun v => (ν v, p.c₁) ∈ r.s₁)
      (fun v => (ν v, p.c₂) ∈ r.s₂)
    have hc' : ((((edges Adj).filter fun e => (ν e.1, p.c₁) ∈ r.s₁ ∧ (ν e.2, p.c₂) ∈ r.s₂).card
        : ℕ) : ℤ) ≤ (((cutF Adj fun v => (ν v, p.c₁) ∈ r.s₁ ∧ ¬(ν v, p.c₂) ∈ r.s₂).card : ℕ) : ℤ)
          + (m : ℤ) * (((Finset.univ.filter fun v => (ν v, p.c₁) ∈ r.s₁ ∧
            (ν v, p.c₂) ∈ r.s₂).card : ℕ) : ℤ) := by exact_mod_cast hc
    have : (K : ℤ) ≤ (((cutF Adj fun v => (ν v, p.c₁) ∈ r.s₁ ∧ ¬(ν v, p.c₂) ∈ r.s₂).card : ℕ)
      : ℤ) := by linarith
    exact_mod_cast this
  · rintro ⟨S, hS⟩
    refine ⟨numericOK_gDB, _, glbCQA_gDB H, ?_⟩
    refine (csInf_le bdd_values ⟨_, isRepair_rS H S, rfl⟩).trans ?_
    rw [sumValue_rS H]
    have : (K : ℤ) ≤ ((cutF Adj S).card : ℤ) := by exact_mod_cast hS
    simp only [sub_nonpos]
    exact this

end Build

end Proof79
