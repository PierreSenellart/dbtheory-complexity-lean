import Problem

/-!
# Facts about the Weitzman diversity function

General lemmas on `Problem.weitzman`, for an arbitrary `d : Fin n → Fin n → ℚ`:

* the recursion, as two inequalities and an attained maximum;
* `weitzman_union`: two clusters at a common distance `D`, at least as large
  as every distance inside each cluster, have diversity
  `δ_W(A) + δ_W(B) + D`;
* `weitzman_chain`: on a chain where the distance between two elements is
  `h` of the larger one, with `h` monotone, `δ_W(C) + h(min C) = ∑ h`;
* `le_weitzman_indep`, `exists_indep_weitzman_le`: the two halves of the
  paper's argument for the distances in `{1, 2}` (Theorem 3.1);
* `isMetric_of`: a metric criterion for the two-cluster shape used by the
  reduction.
-/

namespace WeitzmanLemmas

open Problem Finset

variable {n : ℕ} (d : Fin n → Fin n → ℚ)

/-- The distance from `x` to the set `T` (zero on the empty set). -/
noncomputable def dmin (x : Fin n) (T : Finset (Fin n)) : ℚ :=
  if h : T.Nonempty then T.inf' h (d x) else 0

variable {d}

theorem dmin_le {x y : Fin n} {T : Finset (Fin n)} (hy : y ∈ T) : dmin d x T ≤ d x y := by
  rw [dmin, dite_eq_left ⟨y, hy⟩]
  exact Finset.inf'_le _ hy

theorem le_dmin {x : Fin n} {T : Finset (Fin n)} (hT : T.Nonempty) {v : ℚ}
    (h : ∀ y ∈ T, v ≤ d x y) : v ≤ dmin d x T := by
  rw [dmin, dite_eq_left hT]
  exact Finset.le_inf' _ _ h

theorem exists_dmin_eq {x : Fin n} {T : Finset (Fin n)} (hT : T.Nonempty) :
    ∃ y ∈ T, dmin d x T = d x y := by
  rw [dmin, dite_eq_left hT]
  exact Finset.exists_mem_eq_inf' hT _

theorem weitzman_of_card_le_one {S : Finset (Fin n)} (h : S.card ≤ 1) : weitzman d S = 0 := by
  rw [weitzman, dite_eq_right (by omega)]

private theorem weitzman_eq_sup {S : Finset (Fin n)} (h : 2 ≤ S.card) :
    ∃ hne : S.attach.Nonempty, weitzman d S =
      S.attach.sup' hne (fun a => weitzman d (S.erase a.1) + dmin d a.1 (S.erase a.1)) := by
  rw [weitzman, dite_eq_left h]
  refine ⟨?_, ?_⟩
  · rw [Finset.attach_nonempty_iff, ← Finset.card_pos]
    omega
  · congr 1
    funext a
    have hne : (S.erase a.1).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem a.2]
      omega
    rw [dmin, dite_eq_left hne]

theorem le_weitzman {S : Finset (Fin n)} (h : 2 ≤ S.card) {x : Fin n} (hx : x ∈ S) :
    weitzman d (S.erase x) + dmin d x (S.erase x) ≤ weitzman d S := by
  obtain ⟨hne, heq⟩ := weitzman_eq_sup (d := d) h
  rw [heq]
  exact Finset.le_sup' (fun a : S => weitzman d (S.erase a.1) + dmin d a.1 (S.erase a.1))
    (Finset.mem_attach S ⟨x, hx⟩)

theorem weitzman_le {S : Finset (Fin n)} (h : 2 ≤ S.card) {v : ℚ}
    (hv : ∀ x ∈ S, weitzman d (S.erase x) + dmin d x (S.erase x) ≤ v) : weitzman d S ≤ v := by
  obtain ⟨hne, heq⟩ := weitzman_eq_sup (d := d) h
  rw [heq]
  exact Finset.sup'_le _ _ fun a _ => hv a.1 a.2

theorem exists_weitzman_eq {S : Finset (Fin n)} (h : 2 ≤ S.card) :
    ∃ x ∈ S, weitzman d S = weitzman d (S.erase x) + dmin d x (S.erase x) := by
  obtain ⟨hne, heq⟩ := weitzman_eq_sup (d := d) h
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' hne
    (fun a : S => weitzman d (S.erase a.1) + dmin d a.1 (S.erase a.1))
  exact ⟨a.1, a.2, heq.trans ha⟩

/-! ### Two clusters far apart -/

section Union

variable {A B : Finset (Fin n)} {D : ℚ}

/-- One side of the union lemma: the terms of the recursion for the elements of
`A` are at most `δ(A) + δ(B) + D`, and one of them attains it. -/
private theorem union_side (hA : A.Nonempty) (hB : B.Nonempty) (hdisj : Disjoint A B)
    (hcross : ∀ a ∈ A, ∀ b ∈ B, d a b = D)
    (hAin : ∀ a ∈ A, ∀ a' ∈ A, d a a' ≤ D)
    (hIH : ∀ A' ⊆ A, A'.card < A.card → A'.Nonempty →
      weitzman d (A' ∪ B) = weitzman d A' + weitzman d B + D) :
    (∀ x ∈ A, weitzman d ((A ∪ B).erase x) + dmin d x ((A ∪ B).erase x) ≤
      weitzman d A + weitzman d B + D) ∧
    (∃ x ∈ A, weitzman d ((A ∪ B).erase x) + dmin d x ((A ∪ B).erase x) =
      weitzman d A + weitzman d B + D) := by
  have herase : ∀ x ∈ A, (A ∪ B).erase x = A.erase x ∪ B := by
    intro x hx
    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem
      (Finset.disjoint_left.mp hdisj hx)]
  have hdminB : ∀ x ∈ A, dmin d x B = D := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := exists_dmin_eq (d := d) (x := x) hB
    rw [hxy, hcross x hx y hy]
  rcases Nat.lt_or_ge A.card 2 with hc | hc
  · -- `A` is a singleton
    have hc1 : A.card = 1 := by
      have := Finset.card_pos.mpr hA
      omega
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1
    have hAz : weitzman d {a} = 0 := weitzman_of_card_le_one (by simp)
    have hterm : weitzman d (({a} ∪ B).erase a) + dmin d a (({a} ∪ B).erase a) =
        weitzman d {a} + weitzman d B + D := by
      rw [herase a (Finset.mem_singleton_self a), Finset.erase_singleton,
        Finset.empty_union, hdminB a (Finset.mem_singleton_self a), hAz, zero_add]
    refine ⟨fun x hx => ?_, ⟨a, Finset.mem_singleton_self a, hterm⟩⟩
    rw [Finset.mem_singleton.mp hx]
    exact hterm.le
  · have hterm : ∀ x ∈ A, weitzman d ((A ∪ B).erase x) + dmin d x ((A ∪ B).erase x) =
        weitzman d (A.erase x) + dmin d x (A.erase x) + weitzman d B + D := by
      intro x hx
      have hne : (A.erase x).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hx]
        omega
      rw [herase x hx, hIH (A.erase x) (Finset.erase_subset x A)
        (Finset.card_erase_lt_of_mem hx) hne]
      have hd : dmin d x (A.erase x ∪ B) = dmin d x (A.erase x) := by
        refine le_antisymm ?_ ?_
        · obtain ⟨y, hy, hxy⟩ := exists_dmin_eq (d := d) (x := x) hne
          rw [hxy]
          exact dmin_le (Finset.mem_union_left _ hy)
        · refine le_dmin (hne.mono Finset.subset_union_left) fun y hy => ?_
          rcases Finset.mem_union.mp hy with hy | hy
          · exact dmin_le hy
          · obtain ⟨z, hz⟩ := hne
            calc dmin d x (A.erase x) ≤ d x z := dmin_le hz
              _ ≤ D := hAin x hx z (Finset.mem_of_mem_erase hz)
              _ = d x y := (hcross x hx y hy).symm
      rw [hd]
      ring
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [hterm x hx]
      have := le_weitzman (d := d) hc hx
      linarith
    · obtain ⟨x, hx, hxeq⟩ := exists_weitzman_eq (d := d) hc
      exact ⟨x, hx, by rw [hterm x hx, hxeq]⟩

/-- **Two clusters far apart.** If every distance between `A` and `B` is `D`,
and `D` bounds every distance inside `A` and inside `B`, then
`δ_W(A ∪ B) = δ_W(A) + δ_W(B) + D`. -/
theorem weitzman_union (hdisj : Disjoint A B)
    (hcross : ∀ a ∈ A, ∀ b ∈ B, d a b = D ∧ d b a = D)
    (hAin : ∀ a ∈ A, ∀ a' ∈ A, d a a' ≤ D)
    (hBin : ∀ b ∈ B, ∀ b' ∈ B, d b b' ≤ D)
    (hA : A.Nonempty) (hB : B.Nonempty) :
    weitzman d (A ∪ B) = weitzman d A + weitzman d B + D := by
  induction hm : A.card + B.card using Nat.strong_induction_on generalizing A B with
  | _ m ih =>
  have hIHA : ∀ A' ⊆ A, A'.card < A.card → A'.Nonempty →
      weitzman d (A' ∪ B) = weitzman d A' + weitzman d B + D := fun A' hA' hc hne =>
    ih (A'.card + B.card) (by omega) (Finset.disjoint_of_subset_left hA' hdisj)
      (fun a ha b hb => hcross a (hA' ha) b hb) (fun a ha a' ha' => hAin a (hA' ha) a' (hA' ha'))
      hBin hne hB rfl
  have hIHB : ∀ B' ⊆ B, B'.card < B.card → B'.Nonempty →
      weitzman d (B' ∪ A) = weitzman d B' + weitzman d A + D := fun B' hB' hc hne => by
    rw [Finset.union_comm, ih (A.card + B'.card) (by omega)
      (Finset.disjoint_of_subset_right hB' hdisj)
      (fun a ha b hb => hcross a ha b (hB' hb)) hAin
      (fun b hb b' hb' => hBin b (hB' hb) b' (hB' hb')) hA hne rfl]
    ring
  obtain ⟨hA1, ⟨x, hx, hxeq⟩⟩ := union_side hA hB hdisj (fun a ha b hb => (hcross a ha b hb).1)
    hAin hIHA
  obtain ⟨hB1, -⟩ := union_side hB hA hdisj.symm (fun b hb a ha => (hcross a ha b hb).2)
    hBin hIHB
  have hcard : 2 ≤ (A ∪ B).card := by
    rw [Finset.card_union_of_disjoint hdisj]
    have := Finset.card_pos.mpr hA
    have := Finset.card_pos.mpr hB
    omega
  refine le_antisymm (weitzman_le hcard fun y hy => ?_) ?_
  · rcases Finset.mem_union.mp hy with hy | hy
    · exact hA1 y hy
    · have := hB1 y hy
      rw [Finset.union_comm] at this
      linarith
  · rw [← hxeq]
    exact le_weitzman hcard (Finset.mem_union_left _ hx)

end Union

/-! ### Chains -/

/-- **Chains.** If the distance between two elements of `C` is the value of `h`
at the larger one, with `h` monotone and non-negative on `C`, then
`δ_W(C) + h(min C) = ∑_{c ∈ C} h(c)`. -/
theorem weitzman_chain (h : Fin n → ℚ) (hdiag : ∀ i, d i i = 0) :
    ∀ (C : Finset (Fin n)) (hC : C.Nonempty),
      (∀ i ∈ C, ∀ j ∈ C, i < j → d i j = h j ∧ d j i = h j) →
      (∀ i ∈ C, ∀ j ∈ C, i ≤ j → h i ≤ h j) →
      (∀ i ∈ C, 0 ≤ h i) →
      weitzman d C + h (C.min' hC) = ∑ i ∈ C, h i := by
  intro C
  induction C using Finset.induction_on_max with
  | empty => intro hC; exact absurd hC (by simp)
  | insert m C hlt ih =>
    intro _ hd hmono hnn
    have hmC : m ∉ C := fun hm => lt_irrefl m (hlt m hm)
    rcases C.eq_empty_or_nonempty with rfl | hCne
    · have h0 : weitzman d (insert m ∅) = 0 := weitzman_of_card_le_one (by simp)
      rw [h0, zero_add]
      simp
    · have hsub : C ⊆ insert m C := Finset.subset_insert m C
      have ih' := ih hCne (fun i hi j hj hij => hd i (hsub hi) j (hsub hj) hij)
        (fun i hi j hj hij => hmono i (hsub hi) j (hsub hj) hij)
        (fun i hi => hnn i (hsub hi))
      have hmin : (insert m C).min' (Finset.insert_nonempty m C) = C.min' hCne := by
        rw [Finset.min'_insert]
        exact min_eq_right (le_of_lt (hlt _ (Finset.min'_mem C hCne)))
      have hmm : m ∈ insert m C := Finset.mem_insert_self m C
      have hunion : weitzman d (insert m C) = weitzman d C + weitzman d {m} + h m := by
        rw [Finset.insert_eq, Finset.union_comm]
        refine weitzman_union (Finset.disjoint_singleton_right.mpr hmC) ?_ ?_ ?_ hCne
          (Finset.singleton_nonempty m)
        · intro a ha b hb
          rw [Finset.mem_singleton.mp hb]
          exact hd a (hsub ha) m hmm (hlt a ha)
        · intro a ha a' ha'
          rcases lt_trichotomy a a' with hl | rfl | hl
          · rw [(hd a (hsub ha) a' (hsub ha') hl).1]
            exact hmono a' (hsub ha') m hmm (le_of_lt (hlt a' ha'))
          · rw [hdiag]
            exact hnn m hmm
          · rw [(hd a' (hsub ha') a (hsub ha) hl).2]
            exact hmono a (hsub ha) m hmm (le_of_lt (hlt a ha))
        · intro b hb b' hb'
          rw [Finset.mem_singleton.mp hb, Finset.mem_singleton.mp hb', hdiag]
          exact hnn m hmm
      rw [hunion, hmin, Finset.sum_insert hmC, weitzman_of_card_le_one (S := {m}) (by simp)]
      linarith

/-! ### Distances in `{1, 2}` (the paper's metric) -/

section Indep

variable {ind : Fin n → Fin n → Prop}

/-- **The “only if” direction of the paper.** On a set `T` where distinct
elements are at distance `1` (non-`ind`) or `2` (`ind`), every nonempty
pairwise-`ind` subset `I` gives `δ_W(T) ≥ |T| + |I| - 2`. -/
theorem le_weitzman_indep :
    ∀ (T : Finset (Fin n)),
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j → (d i j = 1 ∧ ¬ind i j) ∨ (d i j = 2 ∧ ind i j)) →
      ∀ I ⊆ T, I.Nonempty → (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ind i j) →
      (T.card : ℚ) + I.card - 2 ≤ weitzman d T := by
  intro T
  induction hm : T.card using Nat.strong_induction_on generalizing T with
  | _ m ih =>
  intro hT I hIT hI hind
  have hIc := Finset.card_le_card hIT
  have hIpos := Finset.card_pos.mpr hI
  rcases Nat.lt_or_ge T.card 2 with hc | hc
  · rw [weitzman_of_card_le_one (by omega)]
    have : I.card = 1 := by omega
    have : T.card = 1 := by omega
    subst hm
    push_cast [*]
    norm_num
  · subst hm
    have hdist1 : ∀ x ∈ T, 1 ≤ dmin d x (T.erase x) := by
      intro x hx
      refine le_dmin ?_ fun y hy => ?_
      · rw [← Finset.card_pos, Finset.card_erase_of_mem hx]
        omega
      · rcases hT x hx y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm with
          ⟨h1, -⟩ | ⟨h2, -⟩ <;> linarith
    have hTe : ∀ x ∈ T, ∀ i ∈ T.erase x, ∀ j ∈ T.erase x, i ≠ j →
        (d i j = 1 ∧ ¬ind i j) ∨ (d i j = 2 ∧ ind i j) := fun x _ i hi j hj =>
      hT i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj)
    by_cases hsub : T ⊆ I
    · have hTI : I = T := Finset.Subset.antisymm hIT hsub
      subst hTI
      obtain ⟨x, hx⟩ := hI
      have hcx := Finset.card_erase_of_mem hx
      have hIH := ih (I.erase x).card (by omega) (I.erase x) rfl (hTe x hx) (I.erase x)
        le_rfl (by rw [← Finset.card_pos]; omega)
        (fun i hi j hj => hind i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj))
      have hd2 : 2 ≤ dmin d x (I.erase x) := by
        refine le_dmin (by rw [← Finset.card_pos]; omega) fun y hy => ?_
        have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
        rcases hT x hx y (Finset.mem_of_mem_erase hy) hxy with ⟨-, hn⟩ | ⟨h2, -⟩
        · exact absurd (hind x hx y (Finset.mem_of_mem_erase hy) hxy) hn
        · rw [h2]
      have := le_weitzman (d := d) hc hx
      rw [hcx] at hIH
      push_cast [Nat.cast_sub (show 1 ≤ I.card by omega)] at hIH
      linarith
    · obtain ⟨x, hxT, hxI⟩ := Finset.not_subset.mp hsub
      have hcx := Finset.card_erase_of_mem hxT
      have hIH := ih (T.erase x).card (by omega) (T.erase x) rfl (hTe x hxT) I
        (fun i hi => Finset.mem_erase.mpr ⟨fun h => hxI (h ▸ hi), hIT hi⟩) hI hind
      have := le_weitzman (d := d) hc hxT
      have := hdist1 x hxT
      rw [hcx] at hIH
      push_cast [Nat.cast_sub (show 1 ≤ T.card by omega)] at hIH
      linarith

/-- **The “if” direction of the paper.** On a nonempty set `T` where distinct
elements are at distance `1` (non-`ind`) or `2` (`ind`), with `ind`
symmetric, some nonempty pairwise-`ind` subset `I` has
`δ_W(T) ≤ |T| + |I| - 2`. -/
theorem exists_indep_weitzman_le (hsymm : ∀ i j, ind i j → ind j i) :
    ∀ (T : Finset (Fin n)), T.Nonempty →
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j → (d i j = 1 ∧ ¬ind i j) ∨ (d i j = 2 ∧ ind i j)) →
      ∃ I ⊆ T, I.Nonempty ∧ (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ind i j) ∧
        weitzman d T ≤ (T.card : ℚ) + I.card - 2 := by
  intro T
  induction hm : T.card using Nat.strong_induction_on generalizing T with
  | _ m ih =>
  intro hTne hT
  subst hm
  have hTpos := Finset.card_pos.mpr hTne
  rcases Nat.lt_or_ge T.card 2 with hc | hc
  · refine ⟨T, le_rfl, hTne, fun i hi j hj hij => ?_, ?_⟩
    · exact absurd (Finset.card_le_one.mp (by omega) i hi j hj) hij
    · rw [weitzman_of_card_le_one (by omega)]
      have : T.card = 1 := by omega
      rw [this]
      norm_num
  · obtain ⟨x, hx, hxeq⟩ := exists_weitzman_eq (d := d) hc
    have hcx := Finset.card_erase_of_mem hx
    have hne : (T.erase x).Nonempty := by rw [← Finset.card_pos]; omega
    obtain ⟨I', hI'T, hI'ne, hI'ind, hI'le⟩ := ih (T.erase x).card (by omega) (T.erase x) rfl hne
      (fun i hi j hj => hT i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj))
    rw [hcx] at hI'le
    push_cast [Nat.cast_sub (show 1 ≤ T.card by omega)] at hI'le
    by_cases hall : ∀ y ∈ T.erase x, ind x y
    · have hxI' : x ∉ I' := fun h => Finset.notMem_erase x T (hI'T h)
      refine ⟨insert x I', Finset.insert_subset hx (hI'T.trans (Finset.erase_subset x T)),
        Finset.insert_nonempty x I', fun i hi j hj hij => ?_, ?_⟩
      · rcases Finset.mem_insert.mp hi with hi' | hi' <;>
          rcases Finset.mem_insert.mp hj with hj' | hj'
        · exact absurd (hi'.trans hj'.symm) hij
        · rw [hi']; exact hall j (hI'T hj')
        · rw [hj']; exact hsymm _ _ (hall i (hI'T hi'))
        · exact hI'ind i hi' j hj' hij
      · have hd2 : dmin d x (T.erase x) ≤ 2 := by
          obtain ⟨y, hy⟩ := hne
          refine (dmin_le hy).trans ?_
          rcases hT x hx y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm with
            ⟨h1, -⟩ | ⟨h2, -⟩ <;> linarith
        rw [Finset.card_insert_of_notMem hxI', hxeq]
        push_cast
        linarith
    · push Not at hall
      obtain ⟨y, hy, hny⟩ := hall
      have hd1 : dmin d x (T.erase x) ≤ 1 := by
        refine (dmin_le hy).trans ?_
        rcases hT x hx y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm with
          ⟨h1, -⟩ | ⟨-, h2⟩
        · rw [h1]
        · exact absurd h2 hny
      refine ⟨I', hI'T.trans (Finset.erase_subset x T), hI'ne, hI'ind, ?_⟩
      rw [hxeq]
      linarith

end Indep

/-! ### A metric criterion -/

/-- A distance function made of a cluster `V` with distances in `{1, 2}` and a
chain outside `V` (distance `h` of the larger element, `h` monotone and
positive), the two at a common distance `D ≥ 2` bounding `h`, is a metric. -/
theorem isMetric_of (V : Finset (Fin n)) (D : ℚ) (h : Fin n → ℚ)
    (hdiag : ∀ i, d i i = 0) (hsym : ∀ i j, d i j = d j i)
    (hV : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → d i j = 1 ∨ d i j = 2)
    (hcross : ∀ i ∈ V, ∀ j ∉ V, d i j = D)
    (hC : ∀ i ∉ V, ∀ j ∉ V, i < j → d i j = h j)
    (hmono : ∀ i ∉ V, ∀ j ∉ V, i ≤ j → h i ≤ h j)
    (hpos : ∀ i ∉ V, ∀ j ∉ V, i < j → 0 < h j)
    (hD2 : 2 ≤ D) (hDh : ∀ j ∉ V, h j ≤ D) : IsMetric d := by
  -- distances between distinct elements
  have hCC : ∀ i ∉ V, ∀ j ∉ V, i ≠ j → d i j = h (max i j) := by
    intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with hl | hl
    · rw [hC i hi j hj hl, max_eq_right hl.le]
    · rw [hsym, hC j hj i hi hl, max_eq_left hl.le]
  have hmaxV : ∀ i ∉ V, ∀ j ∉ V, max i j ∉ V := by
    intro i hi j hj
    rcases max_choice i j with h | h <;> rw [h] <;> assumption
  have hposd : ∀ i j, i ≠ j → 0 < d i j := by
    intro i j hij
    by_cases hi : i ∈ V <;> by_cases hj : j ∈ V
    · rcases hV i hi j hj hij with h | h <;> rw [h] <;> norm_num
    · rw [hcross i hi j hj]; linarith
    · rw [hsym, hcross j hj i hi]; linarith
    · rw [hCC i hi j hj hij]
      rcases lt_or_gt_of_ne hij with hl | hl
      · rw [max_eq_right hl.le]; exact hpos i hi j hj hl
      · rw [max_eq_left hl.le]; exact hpos j hj i hi hl
  have hnn : ∀ i j, 0 ≤ d i j := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · rw [hdiag]
    · exact (hposd i j hij).le
  have hleD : ∀ i j, d i j ≤ D := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · rw [hdiag]; linarith
    by_cases hi : i ∈ V <;> by_cases hj : j ∈ V
    · rcases hV i hi j hj hij with h | h <;> rw [h] <;> linarith
    · rw [hcross i hi j hj]
    · rw [hsym, hcross j hj i hi]
    · rw [hCC i hi j hj hij]; exact hDh _ (hmaxV i hi j hj)
  refine ⟨hnn, fun a b => ⟨fun h0 => ?_, fun h => h ▸ hdiag a⟩, hsym, fun a b c => ?_⟩
  · by_contra hab
    exact absurd h0 (hposd a b hab).ne'
  · rcases eq_or_ne a b with rfl | hab
    · rw [hdiag]; linarith
    rcases eq_or_ne b c with rfl | hbc
    · rw [hdiag]; linarith
    rcases eq_or_ne a c with rfl | hac
    · rw [hdiag]; linarith [hnn a b, hnn b a]
    have hab' := hposd a b hab
    have hbc' := hposd b c hbc
    by_cases ha : a ∈ V <;> by_cases hb : b ∈ V <;> by_cases hc : c ∈ V
    · rcases hV a ha b hb hab with h1 | h1 <;> rcases hV b hb c hc hbc with h2 | h2 <;>
        rcases hV a ha c hc hac with h3 | h3 <;> linarith
    · rw [hcross a ha c hc, hcross b hb c hc]; linarith
    · rw [hcross a ha b hb]; linarith [hleD a c]
    · rw [hcross a ha c hc, hcross a ha b hb]; linarith
    · rw [hsym a b, hcross b hb a ha]; linarith [hleD a c]
    · rw [hsym a b, hcross b hb a ha]; linarith [hleD a c]
    · rw [hsym a c, hcross c hc a ha, hsym b c, hcross c hc b hb]; linarith
    · rw [hCC a ha c hc hac, hCC a ha b hb hab, hCC b hb c hc hbc]
      have hle : max a c ≤ max (max a b) (max b c) := by
        rcases le_total a c with h | h
        · rw [max_eq_right h]; exact le_max_of_le_right (le_max_right b c)
        · rw [max_eq_left h]; exact le_max_of_le_left (le_max_left a b)
      have h1 := hmaxV a ha b hb
      have h2 := hmaxV b hb c hc
      have hm := hmono (max a c) (hmaxV a ha c hc) _ (hmaxV _ h1 _ h2) hle
      rcases max_choice (max a b) (max b c) with hh | hh <;> rw [hh] at hm
      · have : 0 ≤ h (max b c) := by
          rw [← hCC b hb c hc hbc]; exact hbc'.le
        linarith
      · have : 0 ≤ h (max a b) := by
          rw [← hCC a ha b hb hab]; exact hab'.le
        linarith

end WeitzmanLemmas
