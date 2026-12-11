import Proof.Model

/-!
# Correctness of the model of the reduction

`R0` (see `Proof.Model`) is well formed, and it is a yes-instance of
`k-Counterfactual Explanation` (`k = 2p + 1`) iff the graph has a vertex cover at most
as large as its marked set.
-/

set_option linter.unusedSectionVars false

namespace Proof

open Spec DescriptiveComplexity

/-- The distance identity: with `Z` the coordinates where `z` is `0` and `O` the ones
of `t`, `dist z t + |O| + |Z| = |P| + 2 |O ∩ Z|`. -/
theorem dist_identity {V : Type} [Finite V] (r : Rels V) (z : V → Prop) (t : V) :
    r.dist z t + {q | r.pos q ∧ r.one t q}.ncard + {q | r.pos q ∧ ¬z q}.ncard =
      {q | r.pos q}.ncard + 2 * {q | r.pos q ∧ r.one t q ∧ ¬z q}.ncard := by
  classical
  have := Fintype.ofFinite V
  simp only [Rels.dist, ncard_eq_filter_card, Finset.card_filter]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h1 : r.pos q <;> by_cases h2 : r.one t q <;> by_cases h3 : z q <;> simp [h1, h2, h3]

theorem ncard_ne (p : ℕ) (i : Fin (p + 1)) : {i' : Fin (p + 1) | i' ≠ i}.ncard = p := by
  classical
  rw [ncard_eq_filter_card]
  have : (Finset.univ.filter fun i' : Fin (p + 1) => i' ≠ i) = Finset.univ.erase i := by
    ext j; simp
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rfl

section Correct

variable {p : ℕ} {A : Type} [LinearOrder A] [Finite A] (Adj : A → A → Prop) (Mk : A → Prop)
  (m₀ : A) (hm : ∀ a, m₀ ≤ a)
include hm

omit hm in
theorem wE_injective : Function.Injective (wE (p := p) (A := A) m₀) := w_injective m₀

/-- The number of ones of `s` at which `z` is `0`. -/
noncomputable def cnt (z : U p A → Prop) (s : U p A) : ℕ :=
  {q | (R0 Adj Mk).pos q ∧ (R0 Adj Mk).one s q ∧ ¬z q}.ncard

theorem ncard_O_vec (s : U p A) (hs : (R0 Adj Mk).IsVec s) : (Oset Adj Mk s).ncard = p + 2 := by
  rcases hs with hs | hs
  · rcases (plus_iff Adj Mk m₀ hm s).mp hs with ⟨i, a, b, hab, had, rfl⟩ | ⟨i, rfl⟩
    · rw [O_edge Adj Mk m₀ hm i a b hab had, Set.ncard_union_eq, Set.ncard_pair,
        Set.ncard_image_of_injective _ (wE_injective m₀), ncard_ne]
      · omega
      · simpa using hab.ne
      · rw [Set.disjoint_left]
        rintro q hq ⟨i', -, rfl⟩
        simp [wE] at hq
    · rw [O_star Adj Mk m₀ hm i, Set.ncard_union_eq, Set.ncard_pair,
        Set.ncard_image_of_injective _ (wE_injective m₀), ncard_ne]
      · omega
      · simp
      · rw [Set.disjoint_left]
        rintro q hq ⟨i', -, rfl⟩
        simp [wE] at hq
  · obtain ⟨j, rfl⟩ := (minus_iff Adj Mk m₀ hm s).mp hs
    rw [O_neg Adj Mk m₀ hm j, Set.ncard_union_eq, Set.ncard_range_of_injective (wE_injective m₀),
      Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [Set.disjoint_left]
    rintro q ⟨i', rfl⟩
    simp [wE]

/-- On vectors, comparing distances is comparing `cnt`. -/
theorem dist_le_iff (z : U p A → Prop) (s t : U p A) (hs : (R0 Adj Mk).IsVec s)
    (ht : (R0 Adj Mk).IsVec t) :
    (R0 Adj Mk).dist z s ≤ (R0 Adj Mk).dist z t ↔ cnt Adj Mk z s ≤ cnt Adj Mk z t := by
  have h1 := dist_identity (R0 Adj Mk) z s
  have h2 := dist_identity (R0 Adj Mk) z t
  have e1 := ncard_O_vec Adj Mk m₀ hm s hs
  have e2 := ncard_O_vec Adj Mk m₀ hm t ht
  unfold Oset at e1 e2
  unfold cnt
  omega

theorem plus_disj (a : U p A) : (R0 Adj Mk).plus a → ¬(R0 Adj Mk).minus a := by
  rcases a with ⟨t, v⟩
  cases t <;> simp [R0, plusP, minusP]

theorem ncard_minus : {a : U p A | (R0 Adj Mk).minus a}.ncard = p + 1 := by
  have : {a : U p A | (R0 Adj Mk).minus a} = Set.range fun j => cst (.neg j) m₀ := by
    ext a
    rw [Set.mem_ofPred_eq, minus_iff Adj Mk m₀ hm, Set.mem_range]
    exact ⟨fun ⟨j, h⟩ => ⟨j, h.symm⟩, fun ⟨j, h⟩ => ⟨j, h.symm⟩⟩
  rw [this, Set.ncard_range_of_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  intro a b h; simpa using h

theorem classif_iff (z : U p A → Prop) :
    (R0 Adj Mk).Classif (2 * p + 1) z ↔ ∃ t, (R0 Adj Mk).minus t ∧
      p + 1 ≤ {s | (R0 Adj Mk).plus s ∧ (R0 Adj Mk).dist z s ≤ (R0 Adj Mk).dist z t}.ncard :=
  classifD_iff _ p (plus_disj Adj Mk m₀ hm) (ncard_minus Adj Mk m₀ hm) _

theorem plus_star (i : Fin (p + 1)) : (R0 Adj Mk).plus (cst (.star i) m₀) :=
  (plus_iff Adj Mk m₀ hm _).mpr (Or.inr ⟨i, rfl⟩)

theorem minus_neg (j : Fin (p + 1)) : (R0 Adj Mk).minus (cst (.neg j) m₀) :=
  (minus_iff Adj Mk m₀ hm _).mpr ⟨j, rfl⟩

theorem plus_edge (i : Fin (p + 1)) (a b : A) (hab : a < b) (had : Adj a b ∨ Adj b a) :
    (R0 Adj Mk).plus (edgeE i a b) :=
  (plus_iff Adj Mk m₀ hm _).mpr (Or.inl ⟨i, a, b, hab, had, rfl⟩)

omit hm in
/-- At least `p + 1` positive vectors among those of a family indexed by `Fin (p + 1)`. -/
theorem le_ncard_of_family (S : Set (U p A)) (f : Fin (p + 1) → U p A)
    (hf : Function.Injective f) (hS : ∀ i, f i ∈ S) : p + 1 ≤ S.ncard := by
  have := Set.ncard_le_ncard (Set.range_subset_iff.mpr hS)
  rwa [Set.ncard_range_of_injective hf, Nat.card_eq_fintype_card, Fintype.card_fin] at this

/-- The vector `x̄` is classified positively. -/
theorem classif_x : (R0 (p := p) Adj Mk).Classif (2 * p + 1) (R0 (p := p) Adj Mk).xone := by
  rw [classif_iff Adj Mk m₀ hm]
  refine ⟨cst (.neg 0) m₀, minus_neg Adj Mk m₀ hm 0, ?_⟩
  refine le_ncard_of_family _ (fun i => cst (.star i) m₀) (fun a b h => by simpa using h) ?_
  intro i
  refine ⟨plus_star Adj Mk m₀ hm i, ?_⟩
  rw [dist_le_iff Adj Mk m₀ hm _ _ _ (Or.inl (plus_star Adj Mk m₀ hm i))
    (Or.inr (minus_neg Adj Mk m₀ hm 0))]
  have : cnt Adj Mk (R0 Adj Mk).xone (cst (.star i) m₀) = 0 := by
    unfold cnt
    rw [Set.ncard_eq_zero]
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun h => h.2.2 h.1
  omega

theorem ell_set : {q : U p A | (R0 Adj Mk).pos q ∧ (R0 Adj Mk).ell q} =
    ν '' {a | Mk a} ∪ {cst .h m₀} := by
  ext ⟨t, v⟩
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Set.mem_singleton_iff]
  cases t <;> simp [R0, posP, ellP, cst, isMn_iff m₀ hm, const_eq_fun_iff, fun_eq_const_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    rw [← h1]; exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    rw [h2]; exact h1

theorem ncard_ν_h (C : Set A) (t : Tg p) (ht : t ≠ .vtx) :
    (ν '' C ∪ {cst t m₀} : Set (U p A)).ncard = C.ncard + 1 := by
  rw [Set.ncard_union_eq, Set.ncard_image_of_injective _ ν_injective, Set.ncard_singleton]
  rw [Set.disjoint_left]
  rintro q ⟨a, -, rfl⟩ hq
  simp only [Set.mem_singleton_iff, cst_inj] at hq
  exact ht hq.1.symm

theorem ncard_ell : {q : U p A | (R0 Adj Mk).pos q ∧ (R0 Adj Mk).ell q}.ncard =
    {a | Mk a}.ncard + 1 := by
  rw [ell_set Adj Mk m₀ hm, ncard_ν_h m₀ hm _ _ (by simp)]

theorem dist_set (y : U p A → Prop) :
    {q | (R0 Adj Mk).pos q ∧ ¬((R0 Adj Mk).xone q ↔ y q)} = {q | (R0 Adj Mk).pos q ∧ ¬y q} := by
  ext q
  simp only [Set.mem_ofPred_eq]
  change _ ∧ ¬((R0 Adj Mk).pos q ↔ _) ↔ _
  tauto

/-- **Correctness of the model.** -/
theorem yes_iff : (R0 Adj Mk : Rels (U p A)).Yes (2 * p + 1) ↔ CoverOn Adj Mk := by
  constructor
  · rintro ⟨-, y, hne, hle⟩
    have hx := classif_x (p := p) Adj Mk m₀ hm
    have hy : ¬(R0 Adj Mk).Classif (2 * p + 1) y := fun h => hne ⟨fun _ => h, fun _ => hx⟩
    rw [classif_iff Adj Mk m₀ hm] at hy
    push Not at hy
    set t0 : U p A := cst (.neg 0) m₀
    have ht0 := hy t0 (minus_neg Adj Mk m₀ hm 0)
    -- a positive vector whose `0`-ones all lie in `t0`'s ones is at most as far as `t0`
    have hclose : ∀ s, (R0 Adj Mk).plus s → (∀ q ∈ Oset Adj Mk s, ¬y q → q ∈ Oset Adj Mk t0) →
        (R0 Adj Mk).dist y s ≤ (R0 Adj Mk).dist y t0 := by
      intro s hs hsub
      rw [dist_le_iff Adj Mk m₀ hm _ _ _ (Or.inl hs) (Or.inr (minus_neg Adj Mk m₀ hm 0))]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro q ⟨h1, h2, h3⟩
      exact ⟨(hsub q ⟨h1, h2⟩ h3).1, (hsub q ⟨h1, h2⟩ h3).2, h3⟩
    have hw : ∀ i, wE m₀ i ∈ Oset Adj Mk t0 := by
      intro i
      rw [O_neg Adj Mk m₀ hm]
      exact Or.inl ⟨i, rfl⟩
    -- every edge is covered
    have hcovE : ∀ a b, a < b → (Adj a b ∨ Adj b a) → ¬y (ν a) ∨ ¬y (ν b) := by
      intro a b hab had
      by_contra hcon
      push Not at hcon
      apply absurd ht0 (not_lt.mpr _)
      refine le_ncard_of_family _ (fun i => edgeE i a b) (fun i j h => by simpa using h) ?_
      intro i
      refine ⟨plus_edge Adj Mk m₀ hm i a b hab had, hclose _ (plus_edge Adj Mk m₀ hm i a b hab had) ?_⟩
      intro q hq hyq
      rw [O_edge Adj Mk m₀ hm i a b hab had] at hq
      rcases hq with hq | ⟨i', -, rfl⟩
      · rcases hq with rfl | rfl
        · exact absurd hcon.1 hyq
        · exact absurd hcon.2 hyq
      · exact hw i'
    have hcovS : ¬y (cst .h m₀) ∨ ¬y (cst .h' m₀) := by
      by_contra hcon
      push Not at hcon
      apply absurd ht0 (not_lt.mpr _)
      refine le_ncard_of_family _ (fun i => cst (.star i) m₀) (fun i j h => by simpa using h) ?_
      intro i
      refine ⟨plus_star Adj Mk m₀ hm i, hclose _ (plus_star Adj Mk m₀ hm i) ?_⟩
      intro q hq hyq
      rw [O_star Adj Mk m₀ hm i] at hq
      rcases hq with hq | ⟨i', -, rfl⟩
      · rcases hq with rfl | rfl
        · exact absurd hcon.1 hyq
        · exact absurd hcon.2 hyq
      · exact hw i'
    refine ⟨fun a => ¬y (ν a), ?_, ?_⟩
    · intro a b hab had
      rcases lt_or_gt_of_ne hab with h | h
      · exact hcovE a b h (Or.inl had)
      · exact (hcovE b a h (Or.inr had)).symm
    · rw [dist_set Adj Mk m₀ hm, ncard_ell Adj Mk m₀ hm] at hle
      obtain ⟨t, ht, hyt⟩ : ∃ t : Tg p, (t = .h ∨ t = .h') ∧ ¬y (cst t m₀) := by
        rcases hcovS with h | h
        · exact ⟨_, Or.inl rfl, h⟩
        · exact ⟨_, Or.inr rfl, h⟩
      have hsub : ν '' {a | ¬y (ν a)} ∪ {cst t m₀} ⊆ {q | (R0 Adj Mk).pos q ∧ ¬y q} := by
        rintro q (⟨a, ha, rfl⟩ | hq)
        · exact ⟨pos_cst_vtx Adj Mk m₀ hm a, ha⟩
        · rw [Set.mem_singleton_iff] at hq
          subst hq
          refine ⟨pos_cst Adj Mk m₀ hm _ ?_, hyt⟩
          rcases ht with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
      have htv : t ≠ .vtx := by rcases ht with rfl | rfl <;> simp
      have := Set.ncard_le_ncard hsub
      rw [ncard_ν_h m₀ hm _ _ htv] at this
      beta_reduce
      omega
  · rintro ⟨C, hcov, hcard⟩
    set Z0 : Set (U p A) := ν '' {a | C a} ∪ {cst .h m₀} with hZ0
    have hZ0pos : ∀ q ∈ Z0, (R0 Adj Mk).pos q := by
      rintro q (⟨a, -, rfl⟩ | hq)
      · exact pos_cst_vtx Adj Mk m₀ hm a
      · rw [Set.mem_singleton_iff] at hq
        subst hq
        exact pos_cst Adj Mk m₀ hm _ (Or.inl rfl)
    refine ⟨inferInstance, fun q => q ∉ Z0, ?_, ?_⟩
    · have hx := classif_x (p := p) Adj Mk m₀ hm
      intro hiff
      have hy := hiff.mp hx
      rw [classif_iff Adj Mk m₀ hm] at hy
      obtain ⟨t, ht, hcount⟩ := hy
      obtain ⟨j, rfl⟩ := (minus_iff Adj Mk m₀ hm _).mp ht
      have hzero : cnt Adj Mk (fun q => q ∉ Z0) (cst (.neg j) m₀) = 0 := by
        unfold cnt
        rw [Set.ncard_eq_zero]
        ext q
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
        rintro ⟨hpos, hone, hz⟩
        have hmem : q ∈ Oset Adj Mk (cst (.neg j) m₀) := ⟨hpos, hone⟩
        rw [O_neg Adj Mk m₀ hm] at hmem
        rcases hmem with ⟨i, rfl⟩ | hmem
        · rcases hz with ⟨a, -, h⟩ | h <;> simp [wE] at h
        · rw [Set.mem_singleton_iff] at hmem
          subst hmem
          rcases hz with ⟨a, -, h⟩ | h <;> simp at h
      have hempty : {s | (R0 Adj Mk).plus s ∧ (R0 Adj Mk).dist (fun q => q ∉ Z0) s ≤
          (R0 Adj Mk).dist (fun q => q ∉ Z0) (cst (.neg j) m₀)} = ∅ := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hs hd
        rw [dist_le_iff Adj Mk m₀ hm _ _ _ (Or.inl hs) (Or.inr ht), hzero] at hd
        have hpos : 0 < cnt Adj Mk (fun q => q ∉ Z0) s := by
          unfold cnt
          refine (Set.ncard_pos (Set.toFinite _)).mpr ?_
          rcases (plus_iff Adj Mk m₀ hm s).mp hs with ⟨i, a, b, hab, had, rfl⟩ | ⟨i, rfl⟩
          · have hc : C a ∨ C b := by
              rcases had with h | h
              · exact hcov a b hab.ne h
              · exact (hcov b a hab.ne' h).symm
            rcases hc with hc | hc
            · have hmem : ν a ∈ Oset Adj Mk (edgeE i a b) := by
                rw [O_edge Adj Mk m₀ hm i a b hab had]; simp
              exact ⟨ν a, hmem.1, hmem.2, fun h => h (Or.inl ⟨a, hc, rfl⟩)⟩
            · have hmem : ν b ∈ Oset Adj Mk (edgeE i a b) := by
                rw [O_edge Adj Mk m₀ hm i a b hab had]; simp
              exact ⟨ν b, hmem.1, hmem.2, fun h => h (Or.inl ⟨b, hc, rfl⟩)⟩
          · have hmem : cst .h m₀ ∈ Oset Adj Mk (cst (.star i) m₀) := by
              rw [O_star Adj Mk m₀ hm i]; simp
            exact ⟨cst .h m₀, hmem.1, hmem.2, fun h => h (Or.inr rfl)⟩
        omega
      rw [hempty, Set.ncard_empty] at hcount
      omega
    · rw [dist_set Adj Mk m₀ hm, ncard_ell Adj Mk m₀ hm]
      have : {q | (R0 Adj Mk).pos q ∧ ¬(fun q => q ∉ Z0) q} = Z0 := by
        ext q
        simp only [Set.mem_ofPred_eq, not_not]
        exact ⟨fun h => h.2, fun h => ⟨hZ0pos q h, h⟩⟩
      rw [this, hZ0, ncard_ν_h m₀ hm _ _ (by simp)]
      omega

theorem Oset_eq_of_agree (s t : U p A)
    (h : ∀ q, (R0 Adj Mk).pos q → ((R0 Adj Mk).one s q ↔ (R0 Adj Mk).one t q)) :
    Oset Adj Mk s = Oset Adj Mk t := by
  ext q
  exact ⟨fun hq => ⟨hq.1, (h q hq.1).mp hq.2⟩, fun hq => ⟨hq.1, (h q hq.1).mpr hq.2⟩⟩

/-- Distinct vectors have distinct sets of ones. -/
theorem eq_of_Oset_eq (s t : U p A) (hs : (R0 Adj Mk).IsVec s) (ht : (R0 Adj Mk).IsVec t)
    (hO : Oset Adj Mk s = Oset Adj Mk t) : s = t := by
  have key : ∀ q, q ∈ Oset Adj Mk s ↔ q ∈ Oset Adj Mk t := fun q => by rw [hO]
  rcases hs with hs | hs <;> rcases ht with ht | ht
  · rcases (plus_iff Adj Mk m₀ hm s).mp hs with ⟨i, a, b, hab, had, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases (plus_iff Adj Mk m₀ hm t).mp ht with ⟨i', a', b', hab', had', rfl⟩ | ⟨i', rfl⟩
    · have hi : i = i' := by
        by_contra hii
        have := key (wE m₀ i)
        rw [O_edge Adj Mk m₀ hm i a b hab had, O_edge Adj Mk m₀ hm i' a' b' hab' had'] at this
        simp [wE, hii] at this
      subst hi
      have k1 := key (ν a)
      have k2 := key (ν b)
      have k3 := key (ν a')
      have k4 := key (ν b')
      rw [O_edge Adj Mk m₀ hm i a b hab had, O_edge Adj Mk m₀ hm i a' b' hab' had'] at k1 k2 k3 k4
      simp [wE] at k1 k2 k3 k4
      rw [edgeE_inj]
      refine ⟨rfl, ?_⟩
      rcases k1 with rfl | rfl <;> rcases k2 with h2 | h2 <;> rcases k3 with h3 | h3 <;>
        subst_vars <;> first | exact ⟨rfl, rfl⟩ | (exfalso; order)
    · have := key (cst .h m₀)
      rw [O_edge Adj Mk m₀ hm i a b hab had, O_star Adj Mk m₀ hm i'] at this
      simp [wE] at this
    · have := key (cst .h m₀)
      rw [O_star Adj Mk m₀ hm i, O_edge Adj Mk m₀ hm i' a' b' hab' had'] at this
      simp [wE] at this
    · by_contra hii
      have := key (wE m₀ i)
      rw [O_star Adj Mk m₀ hm i, O_star Adj Mk m₀ hm i'] at this
      simp only [cst_inj] at hii
      simp [wE] at this
      exact hii ⟨by rw [this], trivial⟩
  · obtain ⟨j, rfl⟩ := (minus_iff Adj Mk m₀ hm t).mp ht
    rcases (plus_iff Adj Mk m₀ hm s).mp hs with ⟨i, a, b, hab, had, rfl⟩ | ⟨i, rfl⟩
    · have := key (wE m₀ i)
      rw [O_edge Adj Mk m₀ hm i a b hab had, O_neg Adj Mk m₀ hm j] at this
      simp [wE] at this
    · have := key (wE m₀ i)
      rw [O_star Adj Mk m₀ hm i, O_neg Adj Mk m₀ hm j] at this
      simp [wE] at this
  · obtain ⟨j, rfl⟩ := (minus_iff Adj Mk m₀ hm s).mp hs
    rcases (plus_iff Adj Mk m₀ hm t).mp ht with ⟨i, a, b, hab, had, rfl⟩ | ⟨i, rfl⟩
    · have := key (wE m₀ i)
      rw [O_edge Adj Mk m₀ hm i a b hab had, O_neg Adj Mk m₀ hm j] at this
      simp [wE] at this
    · have := key (wE m₀ i)
      rw [O_star Adj Mk m₀ hm i, O_neg Adj Mk m₀ hm j] at this
      simp [wE] at this
  · obtain ⟨j, rfl⟩ := (minus_iff Adj Mk m₀ hm s).mp hs
    obtain ⟨j', rfl⟩ := (minus_iff Adj Mk m₀ hm t).mp ht
    by_contra hjj
    have := key (cst (.g j) m₀)
    rw [O_neg Adj Mk m₀ hm j, O_neg Adj Mk m₀ hm j'] at this
    simp only [cst_inj] at hjj
    simp [wE] at this
    exact hjj ⟨by rw [this], trivial⟩

/-- **The model is well formed.** -/
theorem wf : (R0 (p := p) Adj Mk).WF := by
  refine ⟨?_, ?_, fun _ _ => Iff.rfl, fun _ h => h, fun _ => Iff.rfl, ?_, ?_⟩
  · rintro ⟨t, v⟩ h
    cases t <;> simp_all [R0, posP, plusP, minusP]
  · intro a b h
    exact ⟨h.1, h.2.1⟩
  · rintro ⟨t, v⟩ h
    cases t <;> simp_all [R0, posP, ellP]
  · intro s t hs ht hne
    by_contra hall
    push Not at hall
    exact hne (eq_of_Oset_eq Adj Mk m₀ hm s t hs ht (Oset_eq_of_agree Adj Mk m₀ hm s t hall))

end Correct

end Proof
