import Proof.Signed

/-!
# The signed count of covers is the number of satisfying assignments

`∑_{A ⊆ X, A covers Y} (-1)^|A| = #SAT(φ)` (`sum_covers_eq_modelCount`). For each variable `v`,
the vertices `p_v, n_v, e_v` and `z_v, a_v, b_v` form a gadget: summing over `e_v` cancels every
configuration where both or none of `p_v, n_v` are chosen, so only the subsets choosing exactly
one literal per variable remain, with sign `+1`, and they cover the clause vertices exactly when
the corresponding assignment satisfies `φ`.
-/

namespace Problem

open Finset Cslib.Logic.PL

section Values

variable {v w : ℕ}

@[simp] theorem pv_inj : pv v = pv w ↔ v = w := by simp only [pv, Nat.cast_inj]; omega
@[simp] theorem nv_inj : nv v = nv w ↔ v = w := by simp only [nv, Nat.cast_inj]; omega
@[simp] theorem ev_inj : ev v = ev w ↔ v = w := by simp only [ev, Nat.cast_inj]; omega
@[simp] theorem zv_inj : zv v = zv w ↔ v = w := by simp only [zv, Nat.cast_inj]; omega
@[simp] theorem av_inj : av v = av w ↔ v = w := by simp only [av, Nat.cast_inj]; omega
@[simp] theorem bv_inj : bv v = bv w ↔ v = w := by simp only [bv, Nat.cast_inj]; omega
@[simp] theorem cv_inj : cv v = cv w ↔ v = w := by simp only [cv, Nat.cast_inj]; omega
@[simp] theorem pv_ne_nv : pv v ≠ nv w := by simp only [pv, nv, ne_eq, Nat.cast_inj]; omega
@[simp] theorem nv_ne_pv : nv v ≠ pv w := by simp only [pv, nv, ne_eq, Nat.cast_inj]; omega
@[simp] theorem pv_ne_ev : pv v ≠ ev w := by simp only [pv, ev, ne_eq, Nat.cast_inj]; omega
@[simp] theorem ev_ne_pv : ev v ≠ pv w := by simp only [pv, ev, ne_eq, Nat.cast_inj]; omega
@[simp] theorem nv_ne_ev : nv v ≠ ev w := by simp only [nv, ev, ne_eq, Nat.cast_inj]; omega
@[simp] theorem ev_ne_nv : ev v ≠ nv w := by simp only [nv, ev, ne_eq, Nat.cast_inj]; omega
@[simp] theorem zv_ne_av : zv v ≠ av w := by simp only [zv, av, ne_eq, Nat.cast_inj]; omega
@[simp] theorem av_ne_zv : av v ≠ zv w := by simp only [zv, av, ne_eq, Nat.cast_inj]; omega
@[simp] theorem zv_ne_bv : zv v ≠ bv w := by simp only [zv, bv, ne_eq, Nat.cast_inj]; omega
@[simp] theorem bv_ne_zv : bv v ≠ zv w := by simp only [zv, bv, ne_eq, Nat.cast_inj]; omega
@[simp] theorem av_ne_bv : av v ≠ bv w := by simp only [av, bv, ne_eq, Nat.cast_inj]; omega
@[simp] theorem bv_ne_av : bv v ≠ av w := by simp only [av, bv, ne_eq, Nat.cast_inj]; omega
@[simp] theorem cv_ne_zv : cv v ≠ zv w := by simp only [cv, zv, ne_eq, Nat.cast_inj]; omega
@[simp] theorem cv_ne_av : cv v ≠ av w := by simp only [cv, av, ne_eq, Nat.cast_inj]; omega
@[simp] theorem cv_ne_bv : cv v ≠ bv w := by simp only [cv, bv, ne_eq, Nat.cast_inj]; omega
@[simp] theorem zv_ne_cv : zv v ≠ cv w := fun h => cv_ne_zv h.symm
@[simp] theorem av_ne_cv : av v ≠ cv w := fun h => cv_ne_av h.symm
@[simp] theorem bv_ne_cv : bv v ≠ cv w := fun h => cv_ne_bv h.symm

end Values

variable (φ : CNF ℕ)

/-- The variables of `φ`. -/
def Vset : Finset ℕ := φ.vars.toFinset

/-- The literal vertices. -/
def L1 : Finset ℚ := (Vset φ).image pv ∪ (Vset φ).image nv

/-- The auxiliary vertices. -/
def Le : Finset ℚ := (Vset φ).image ev

theorem Xset_eq : Xset φ = L1 φ ∪ Le φ := by
  ext u
  simp only [Xset, xsOf, L1, Le, Vset, List.mem_toFinset, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨v, hv, h | h | h⟩ <;> subst h
    · exact Or.inl (Or.inl ⟨v, hv, rfl⟩)
    · exact Or.inl (Or.inr ⟨v, hv, rfl⟩)
    · exact Or.inr ⟨v, hv, rfl⟩
  · rintro ((⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩)
    · exact ⟨v, hv, Or.inl rfl⟩
    · exact ⟨v, hv, Or.inr (Or.inl rfl)⟩
    · exact ⟨v, hv, Or.inr (Or.inr rfl)⟩

theorem disjoint_L1_Le : Disjoint (L1 φ) (Le φ) := by
  rw [Finset.disjoint_left]
  intro u hu hu'
  simp only [L1, Le, Finset.mem_union, Finset.mem_image] at hu hu'
  obtain ⟨w, -, rfl⟩ := hu'
  rcases hu with ⟨v, -, h⟩ | ⟨v, -, h⟩
  · exact pv_ne_ev h
  · exact nv_ne_ev h

theorem mem_clause_zipIdx {c : Clause ℕ} : c ∈ φ ↔ ∃ j, (c, j) ∈ φ.zipIdx := by
  constructor
  · intro hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    exact ⟨j, List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hj)⟩
  · rintro ⟨j, hj⟩
    exact List.fst_mem_of_mem_zipIdx hj

theorem zipIdx_index_inj {c c' : Clause ℕ} {j : ℕ} (h : (c, j) ∈ φ.zipIdx)
    (h' : (c', j) ∈ φ.zipIdx) : c = c' := by
  rw [List.mk_mem_zipIdx_iff_getElem?] at h h'
  rw [h] at h'
  exact Option.some.inj h'

/-- **Covering, explicitly.** -/
theorem covers_iff (A : Finset ℚ) :
    Covers φ A ↔ (∀ v ∈ φ.vars, (pv v ∈ A ∨ nv v ∈ A) ∧ (pv v ∈ A ∨ ev v ∈ A) ∧
        (nv v ∈ A ∨ ev v ∈ A)) ∧ ∀ c ∈ φ, ∃ l ∈ c, litVal l ∈ A := by
  unfold Covers
  have hcl : ∀ (j : ℕ) (u : ℚ) (cj : Clause ℕ × ℕ) (l : Literal ℕ),
      ¬ ((litVal l, cv cj.2) = (u, zv j) ∨ False) := by simp
  constructor
  · intro h
    refine ⟨fun v hv => ⟨?_, ?_, ?_⟩, fun c hc => ?_⟩
    · obtain ⟨e, he, he1, he2⟩ := h (zv v) (by simp only [ybOf, List.mem_append, List.mem_flatMap, List.mem_cons]; exact Or.inl ⟨v, hv, Or.inl rfl⟩)
      simp only [gEdges, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
        or_false, List.mem_map] at he
      rcases he with ⟨v', hv', h' | h' | h' | h' | h' | h'⟩ | ⟨cj, hcj, l, hl, h'⟩ <;>
        subst h' <;> simp_all
    · obtain ⟨e, he, he1, he2⟩ := h (av v) (by simp only [ybOf, List.mem_append, List.mem_flatMap, List.mem_cons]; exact Or.inl ⟨v, hv, Or.inr (Or.inl rfl)⟩)
      simp only [gEdges, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
        or_false, List.mem_map] at he
      rcases he with ⟨v', hv', h' | h' | h' | h' | h' | h'⟩ | ⟨cj, hcj, l, hl, h'⟩ <;>
        subst h' <;> simp_all
    · obtain ⟨e, he, he1, he2⟩ := h (bv v) (by simp only [ybOf, List.mem_append, List.mem_flatMap, List.mem_cons]; exact Or.inl ⟨v, hv, Or.inr (Or.inr (Or.inl rfl))⟩)
      simp only [gEdges, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
        or_false, List.mem_map] at he
      rcases he with ⟨v', hv', h' | h' | h' | h' | h' | h'⟩ | ⟨cj, hcj, l, hl, h'⟩ <;>
        subst h' <;> simp_all
    · obtain ⟨j, hj⟩ := (mem_clause_zipIdx φ).1 hc
      obtain ⟨e, he, he1, he2⟩ := h (cv j) (by
        simp only [ybOf, List.mem_append, List.mem_map]; exact Or.inr ⟨(c, j), hj, rfl⟩)
      simp only [gEdges, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
        or_false, List.mem_map] at he
      rcases he with ⟨v', hv', h'⟩ | ⟨cj, hcj, l, hl, rfl⟩
      · exfalso
        rcases h' with h' | h' | h' | h' | h' | h' <;> subst h' <;> simp at he2
      simp only [cv_inj] at he2
      obtain ⟨c', j'⟩ := cj
      simp only at he2 hl he1
      subst he2
      rw [zipIdx_index_inj φ hj hcj]
      exact ⟨l, hl, he1⟩
  · rintro ⟨hv, hc⟩ w hw
    simp only [ybOf, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at hw
    have mk : ∀ e, e ∈ gEdges φ → e.1 ∈ A → ∃ e' ∈ gEdges φ, e'.1 ∈ A ∧ e'.2 = e.2 :=
      fun e he h1 => ⟨e, he, h1, rfl⟩
    have hloc : ∀ v ∈ φ.vars, ∀ e ∈ [(pv v, zv v), (nv v, zv v), (pv v, av v), (ev v, av v),
        (nv v, bv v), (ev v, bv v)], e ∈ gEdges φ := fun v hv e he => by
      simp only [gEdges, List.mem_append, List.mem_flatMap]
      exact Or.inl ⟨v, hv, he⟩
    rcases hw with ⟨v, hv', rfl | rfl | rfl⟩ | ⟨cj, hcj, rfl⟩
    · rcases (hv v hv').1 with h | h
      · exact mk _ (hloc v hv' (pv v, zv v) (by simp)) h
      · exact mk _ (hloc v hv' (nv v, zv v) (by simp)) h
    · rcases (hv v hv').2.1 with h | h
      · exact mk _ (hloc v hv' (pv v, av v) (by simp)) h
      · exact mk _ (hloc v hv' (ev v, av v) (by simp)) h
    · rcases (hv v hv').2.2 with h | h
      · exact mk _ (hloc v hv' (nv v, bv v) (by simp)) h
      · exact mk _ (hloc v hv' (ev v, bv v) (by simp)) h
    · obtain ⟨l, hl, hlA⟩ := hc cj.1 (List.fst_mem_of_mem_zipIdx hcj)
      refine ⟨(litVal l, cv cj.2), ?_, hlA, rfl⟩
      simp only [gEdges, List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inr ⟨cj, hcj, l, hl, rfl⟩

/-- Both literal vertices of `v` are chosen. -/
def Both (A : Finset ℚ) (v : ℕ) : Prop := pv v ∈ A ∧ nv v ∈ A

/-- Some literal vertex of every variable is chosen. -/
def Base (A : Finset ℚ) : Prop := ∀ v ∈ Vset φ, pv v ∈ A ∨ nv v ∈ A

/-- Every clause has a chosen literal vertex. -/
def Clauses (A : Finset ℚ) : Prop := ∀ c ∈ φ, ∃ l ∈ c, litVal l ∈ A

theorem ev_not_mem_L1 (v : ℕ) : ev v ∉ L1 φ := by
  simp only [L1, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
  exact ⟨fun w _ h => pv_ne_ev h, fun w _ h => nv_ne_ev h⟩

theorem litVal_ne_ev (l : Literal ℕ) (v : ℕ) : litVal l ≠ ev v := by
  unfold litVal; split_ifs <;> simp

theorem covers_split {A1 : Finset ℚ} (hA1 : A1 ⊆ L1 φ) (T : Finset ℕ) :
    Covers φ (A1 ∪ T.image ev) ↔
      Base φ A1 ∧ Clauses φ A1 ∧ ∀ v ∈ Vset φ, ¬ Both A1 v → v ∈ T := by
  have hp : ∀ v, pv v ∈ A1 ∪ T.image ev ↔ pv v ∈ A1 := fun v => by
    simp only [Finset.mem_union, Finset.mem_image]
    exact ⟨fun h => h.resolve_right (fun ⟨w, _, h⟩ => pv_ne_ev h.symm), Or.inl⟩
  have hn : ∀ v, nv v ∈ A1 ∪ T.image ev ↔ nv v ∈ A1 := fun v => by
    simp only [Finset.mem_union, Finset.mem_image]
    exact ⟨fun h => h.resolve_right (fun ⟨w, _, h⟩ => nv_ne_ev h.symm), Or.inl⟩
  have he : ∀ v, ev v ∈ A1 ∪ T.image ev ↔ v ∈ T := fun v => by
    simp only [Finset.mem_union, Finset.mem_image, ev_inj, exists_eq_right]
    exact ⟨fun h => h.resolve_left (fun h' => ev_not_mem_L1 φ v (hA1 h')), Or.inr⟩
  have hl : ∀ l, litVal l ∈ A1 ∪ T.image ev ↔ litVal l ∈ A1 := fun l => by
    unfold litVal; split_ifs
    · exact hp _
    · exact hn _
  rw [covers_iff]
  simp only [hp, hn, he, hl, Base, Clauses, Both, Vset, List.mem_toFinset]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun v hv => (h1 v hv).1, h2, fun v hv hb => ?_⟩
    rcases (h1 v hv).2.1 with h | h
    · rcases (h1 v hv).2.2 with h' | h'
      · exact absurd ⟨h, h'⟩ hb
      · exact h'
    · exact h
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun v hv => ⟨h1 v hv, ?_, ?_⟩, h2⟩
    · by_cases hb : pv v ∈ A1 ∧ nv v ∈ A1
      · exact Or.inl hb.1
      · exact Or.inr (h3 v hv hb)
    · by_cases hb : pv v ∈ A1 ∧ nv v ∈ A1
      · exact Or.inl hb.2
      · exact Or.inr (h3 v hv hb)

open Classical in
theorem sum_gadget (A1 : Finset ℚ) :
    ∑ T ∈ (Vset φ).powerset, (if ∀ v ∈ Vset φ, ¬ Both A1 v → v ∈ T then (-1 : ℚ) ^ T.card
        else 0) =
      if ∀ v ∈ Vset φ, ¬ Both A1 v then (-1 : ℚ) ^ (Vset φ).card else 0 := by
  have h := Finset.prod_add (fun _ => (-1 : ℚ)) (fun v => if Both A1 v then (1 : ℚ) else 0)
    (Vset φ)
  have hl : ∏ v ∈ Vset φ, ((-1 : ℚ) + if Both A1 v then 1 else 0) =
      if ∀ v ∈ Vset φ, ¬ Both A1 v then (-1 : ℚ) ^ (Vset φ).card else 0 := by
    split_ifs with hall
    · rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun v hv => ?_
      simp [hall v hv]
    · push_neg at hall
      obtain ⟨v, hv, hb⟩ := hall
      exact Finset.prod_eq_zero hv (by simp [hb])
  rw [← hl, h]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hT' := Finset.mem_powerset.1 hT
  rw [Finset.prod_const]
  split_ifs with hc
  · rw [Finset.prod_eq_one]
    · ring
    intro v hv
    have hv' := Finset.mem_sdiff.1 hv
    by_cases hb : Both A1 v
    · simp [hb]
    · exact absurd (hc v hv'.1 hb) hv'.2
  · push_neg at hc
    obtain ⟨v, hv, hb, hvT⟩ := hc
    rw [Finset.prod_eq_zero (Finset.mem_sdiff.2 ⟨hv, hvT⟩) (by simp [hb]), mul_zero]

/-- The literal subsets that choose exactly one literal per variable and satisfy every clause. -/
def Good (A1 : Finset ℚ) : Prop := Base φ A1 ∧ Clauses φ A1 ∧ ∀ v ∈ Vset φ, ¬ Both A1 v

theorem card_of_good {A1 : Finset ℚ} (hA1 : A1 ⊆ L1 φ) (hg : Good φ A1) :
    A1.card = (Vset φ).card := by
  have heq : A1 = (Vset φ).image (fun v => if pv v ∈ A1 then pv v else nv v) := by
    ext u
    constructor
    · intro hu
      have := hA1 hu
      simp only [L1, Finset.mem_union, Finset.mem_image] at this
      rcases this with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · exact Finset.mem_image.2 ⟨v, hv, by simp [hu]⟩
      · refine Finset.mem_image.2 ⟨v, hv, ?_⟩
        have : pv v ∉ A1 := fun h => hg.2.2 v hv ⟨h, hu⟩
        simp [this]
    · intro hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
      split_ifs with h
      · exact h
      · exact (hg.1 v hv).resolve_left h
  rw [heq, Finset.card_image_of_injOn]
  intro v _ w _ h
  simp only at h
  split_ifs at h
  · exact pv_inj.1 h
  · exact absurd h pv_ne_nv
  · exact absurd h nv_ne_pv
  · exact nv_inj.1 h

open Classical in
theorem sum_covers_eq_card :
    ∑ A ∈ (Xset φ).powerset, (if Covers φ A then (-1 : ℚ) ^ A.card else 0) =
      (((L1 φ).powerset.filter (Good φ)).card : ℚ) := by
  rw [Xset_eq, sum_powerset_union_of_disjoint (disjoint_L1_Le φ), Le, Finset.powerset_image]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun A1 hA1 => ?_
  have hA1' := Finset.mem_powerset.1 hA1
  rw [Finset.sum_image (fun T _ T' _ h => Finset.image_injective
    (fun v w h => ev_inj.1 h) h)]
  have hterm : ∀ T ∈ (Vset φ).powerset,
      (if Covers φ (A1 ∪ T.image ev) then (-1 : ℚ) ^ (A1 ∪ T.image ev).card else 0) =
        (if Base φ A1 ∧ Clauses φ A1 then (-1 : ℚ) ^ A1.card else 0) *
          (if ∀ v ∈ Vset φ, ¬ Both A1 v → v ∈ T then (-1 : ℚ) ^ T.card else 0) := by
    intro T _
    have hdis : Disjoint A1 (T.image ev) := by
      rw [Finset.disjoint_right]
      intro u hu hu'
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hu
      exact ev_not_mem_L1 φ v (hA1' hu')
    rw [covers_split φ hA1', Finset.card_union_of_disjoint hdis,
      Finset.card_image_of_injective _ (fun v w h => ev_inj.1 h), pow_add]
    by_cases h1 : Base φ A1 ∧ Clauses φ A1
    · by_cases h2 : ∀ v ∈ Vset φ, ¬ Both A1 v → v ∈ T
      · rw [if_pos ⟨h1.1, h1.2, h2⟩, if_pos h1, if_pos h2]
      · rw [if_neg (fun h => h2 h.2.2), if_neg h2, mul_zero]
    · rw [if_neg (fun h => h1 ⟨h.1, h.2.1⟩), if_neg h1, zero_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_gadget]
  by_cases hg : Good φ A1
  · rw [if_pos ⟨hg.1, hg.2.1⟩, if_pos hg.2.2, if_pos hg, card_of_good φ hA1' hg, ← pow_add,
      ← two_mul, pow_mul]
    norm_num
  · rw [if_neg hg]
    by_cases h1 : Base φ A1 ∧ Clauses φ A1
    · rw [if_neg (fun h => hg ⟨h1.1, h1.2, h⟩), mul_zero]
    · rw [if_neg h1, zero_mul]

/-- The literal set of an assignment. -/
def litSet (τ : Vset φ → Bool) : Finset ℚ :=
  (Vset φ).attach.image fun v => if τ v then pv v.1 else nv v.1

theorem pv_mem_litSet (τ : Vset φ → Bool) (v : ℕ) :
    pv v ∈ litSet φ τ ↔ ∃ h : v ∈ Vset φ, τ ⟨v, h⟩ = true := by
  simp only [litSet, Finset.mem_image, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨⟨w, hw⟩, h⟩
    split_ifs at h with ht
    · obtain rfl := pv_inj.1 h; exact ⟨hw, ht⟩
    · exact absurd h nv_ne_pv
  · rintro ⟨hv, ht⟩
    exact ⟨⟨v, hv⟩, by simp [ht]⟩

theorem nv_mem_litSet (τ : Vset φ → Bool) (v : ℕ) :
    nv v ∈ litSet φ τ ↔ ∃ h : v ∈ Vset φ, τ ⟨v, h⟩ = false := by
  simp only [litSet, Finset.mem_image, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨⟨w, hw⟩, h⟩
    split_ifs at h with ht
    · exact absurd h pv_ne_nv
    · obtain rfl := nv_inj.1 h; exact ⟨hw, by simpa using ht⟩
  · rintro ⟨hv, ht⟩
    exact ⟨⟨v, hv⟩, by simp [ht]⟩

theorem litVal_mem_litSet (τ : Vset φ → Bool) {l : Literal ℕ} (hl : l.1 ∈ Vset φ) :
    litVal l ∈ litSet φ τ ↔ τ ⟨l.1, hl⟩ = l.2 := by
  obtain ⟨v, b⟩ := l
  cases b
  · simp only [litVal, Bool.false_eq_true, if_false, nv_mem_litSet]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hl, h⟩⟩
  · simp only [litVal, if_true, pv_mem_litSet]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hl, h⟩⟩

open Classical in
theorem card_good_eq_modelCount :
    ((L1 φ).powerset.filter (Good φ)).card = φ.modelCount := by
  rw [CNF.modelCount]
  symm
  refine Finset.card_bij' (fun τ _ => litSet φ τ) (fun A1 _ => fun v => decide (pv v.1 ∈ A1))
    ?_ ?_ ?_ ?_
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u hu
      obtain ⟨⟨v, hv⟩, -, rfl⟩ := Finset.mem_image.1 hu
      split_ifs
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)
    · intro v hv
      cases ht : τ ⟨v, hv⟩
      · exact Or.inr ((nv_mem_litSet φ τ v).2 ⟨hv, ht⟩)
      · exact Or.inl ((pv_mem_litSet φ τ v).2 ⟨hv, ht⟩)
    · intro c hc
      have := (CNF.eval_eq_true_iff _ φ).1 hτ c hc
      obtain ⟨l, hl, hll⟩ := (Clause.eval_eq_true_iff _ c).1 this
      have hlv : l.1 ∈ Vset φ := List.mem_toFinset.2 (mem_vars_of_mem hc hl)
      refine ⟨l, hl, (litVal_mem_litSet φ τ hlv).2 ?_⟩
      rwa [CNF.extendAssignment_of_mem τ (mem_vars_of_mem hc hl)] at hll
    · intro v hv ⟨h1, h2⟩
      obtain ⟨_, h1⟩ := (pv_mem_litSet φ τ v).1 h1
      obtain ⟨_, h2⟩ := (nv_mem_litSet φ τ v).1 h2
      rw [h1] at h2
      exact Bool.true_eq_false.mp h2 |>.elim
  · intro A1 hA1
    simp only [Finset.mem_filter, Finset.mem_powerset] at hA1
    obtain ⟨hsub, hbase, hcl, hboth⟩ := hA1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [CNF.eval_eq_true_iff]
    intro c hc
    rw [Clause.eval_eq_true_iff]
    obtain ⟨l, hl, hlA⟩ := hcl c hc
    have hlv := mem_vars_of_mem hc hl
    refine ⟨l, hl, ?_⟩
    rw [CNF.extendAssignment_of_mem _ hlv]
    obtain ⟨v, b⟩ := l
    cases b
    · simp only [litVal, Bool.false_eq_true, if_false] at hlA
      have : pv v ∉ A1 := fun h => hboth v (List.mem_toFinset.2 hlv) ⟨h, hlA⟩
      simp [this]
    · simp only [litVal, if_true] at hlA
      simp [hlA]
  · intro τ _
    funext ⟨v, hv⟩
    have h := pv_mem_litSet φ τ v
    by_cases hp : pv v ∈ litSet φ τ
    · obtain ⟨_, ht⟩ := h.1 hp
      simp only [hp, decide_true]
      exact ht.symm
    · have ht : τ ⟨v, hv⟩ = false := by
        cases ht : τ ⟨v, hv⟩
        · rfl
        · exact absurd (h.2 ⟨hv, ht⟩) hp
      simp only [hp, decide_false]
      exact ht.symm
  · intro A1 hA1
    simp only [Finset.mem_filter, Finset.mem_powerset] at hA1
    obtain ⟨hsub, hbase, -, hboth⟩ := hA1
    ext u
    simp only [litSet, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨v, hv, rfl⟩
      by_cases h : pv v ∈ A1
      · simp [h]
      · simp only [h, decide_false, Bool.false_eq_true, if_false]
        exact (hbase v hv).resolve_left h
    · intro hu
      have := hsub hu
      simp only [L1, Finset.mem_union, Finset.mem_image] at this
      rcases this with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · exact ⟨v, hv, by simp [hu]⟩
      · refine ⟨v, hv, ?_⟩
        have : pv v ∉ A1 := fun h => hboth v hv ⟨h, hu⟩
        simp [this]

open Classical in
/-- **The signed count of covers is `#SAT`.** -/
theorem sum_covers_eq_modelCount :
    ∑ A ∈ (Xset φ).powerset, (if Covers φ A then (-1 : ℚ) ^ A.card else 0) =
      (φ.modelCount : ℚ) := by
  rw [sum_covers_eq_card, card_good_eq_modelCount]

theorem covers_empty_iff : Covers φ ∅ ↔ φ = [] := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨c, φ', rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨e, -, he, -⟩ := h (cv 0) (by simp [ybOf, List.zipIdx_cons])
    simp at he
  · rintro rfl w hw
    simp [ybOf, CNF.vars] at hw

open Classical in
/-- **The signed count of nonempty covers.** -/
theorem sum_nonempty_covers :
    ∑ A ∈ (Xset φ).powerset, (if A.Nonempty ∧ Covers φ A then (-1 : ℚ) ^ A.card else 0) =
      (φ.modelCount : ℚ) - if φ = [] then 1 else 0 := by
  rw [← sum_covers_eq_modelCount, ← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset _),
    ← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset (Xset φ))]
  have hrest : ∀ A ∈ (Xset φ).powerset.erase ∅,
      (if A.Nonempty ∧ Covers φ A then (-1 : ℚ) ^ A.card else 0) =
        if Covers φ A then (-1 : ℚ) ^ A.card else 0 := by
    intro A hA
    have : A.Nonempty := Finset.nonempty_iff_ne_empty.2 (Finset.ne_of_mem_erase hA)
    simp [this]
  rw [Finset.sum_congr rfl hrest]
  simp only [Finset.not_nonempty_empty, false_and, if_false, add_zero, covers_empty_iff,
    Finset.card_empty, pow_zero]
  split_ifs <;> ring

end Problem
