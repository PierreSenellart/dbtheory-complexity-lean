import Proof.Wf

/-!
# Correctness of the reduction
-/

set_option linter.unusedSectionVars false

namespace ProofRed

open FirstOrder Language Structure DescriptiveComplexity Spec ProofKnn

open Classical

variable (q : Problem.Param) (A : Type) [Language.markedGraph.Structure A] [LinearOrder A]

/-- The components of the interpreted structure. -/
abbrev CC : Type := {p : M q A // IsCoord q p}

/-- The examples of the interpreted structure. -/
abbrev EE : Type := {p : M q A // IsEx q p}

/-- The vectors of the examples. -/
noncomputable abbrev valE : EE q A → CC q A → Bool := fun e i => decide (IsBit q e.1 i.1)

/-- The positive examples. -/
abbrev posE : EE q A → Prop := fun e => IsPos q e.1

variable {q A}

instance [Finite A] : Finite (M q A) := (interp q).map_finite A

theorem valE_eq (e : EE q A) (i : CC q A) :
    valE q A e i = decide (bitS e.1.1 i.1.1 (e.1.2 0) (e.1.2 1) (i.1.2 0) (i.1.2 1)) := by
  simp only [valE, isBit_iff]

/-- The guard map: a negative copy of an edge `{u, v}` (`u < v`) goes to the positive copy
with `u` flipped when `P u`, and with `v` flipped otherwise; the dummy edge's negative copies
go to the copy with `D₁` flipped. -/
noncomputable def gRaw (P : A → Prop) (p : M q A) : M q A :=
  match p.1 with
  | .neg h => if P (p.2 0) then (.posL h, p.2) else (.posR h, p.2)
  | .dneg h => (.dposL h, p.2)
  | _ => p

theorem gRaw_ex (P : A → Prop) (p : M q A) (hp : IsEx q p) : IsEx q (gRaw P p) := by
  rw [isEx_iff] at hp ⊢
  rw [pt_eta p] at hp ⊢
  generalize p.1 = t at *
  generalize p.2 0 = u at *
  generalize p.2 1 = v at *
  cases t <;> simp [gRaw, negS, posS] at hp ⊢ <;> by_cases hP : P u <;> simp_all [pt]

/-- The guard map on examples. -/
noncomputable def gE (P : A → Prop) (e : EE q A) : EE q A := ⟨gRaw P e.1, gRaw_ex P e.1 e.2⟩

/-- The two components `i ≠ j` of the same element are distinct as components. -/
theorem cc_ne {i j : CC q A} (h : i.1 ≠ j.1) : i ≠ j := fun h' => h (congrArg Subtype.val h')

/-- If every edge of `G` has an endpoint satisfying `P`, and `z` is `0` on the components of
the vertices satisfying `P` and on `D₁`, then `z` is classified positively. -/
theorem knn_guard [Finite A] [Nonempty A] (P : A → Prop) (hP : ∀ u v, EdgeOK u v → P u ∨ P v)
    (z : CC q A → Bool)
    (hz : ∀ i : CC q A, (i.1.1 = .vx ∧ P (i.1.2 0)) ∨ i.1.1 = .d1 → z i = false) :
    GKnn q.val (valE q A) (posE q A) z := by
  have : Fintype (EE q A) := Fintype.ofFinite _
  have : Fintype (CC q A) := Fintype.ofFinite _
  obtain ⟨mn, hmn⟩ : ∃ m : A, ∀ a : A, m ≤ a := Finite.exists_min id
  refine gKnn_of_guard q.val q.2 _ _ z ?_ (gE P) ?_ ?_
  · -- there are at least `k` examples: the negative and one positive copy of the dummy edge
    let f : Fin (mq q) ⊕ Fin (mq q) → EE q A := fun s => match s with
      | .inl h => ⟨pt q (.dneg h) mn mn, by rw [isEx_iff]; simp [negS, Mn2, IsMn, hmn]⟩
      | .inr h => ⟨pt q (.dposL h) mn mn, by rw [isEx_iff]; simp [posS, Mn2, IsMn, hmn]⟩
    have hf : Function.Injective f := by
      rintro (h | h) (h' | h') e <;> simp [f, pt_inj] at e <;> simp [e]
    have := Fintype.card_le_of_injective f hf
    simp only [Fintype.card_sum, Fintype.card_fin, mq] at this
    have := Nat.lt_succ_iff.mpr (Nat.div_mul_le_self q.val 2)
    omega
  · rintro ⟨⟨t, w⟩, hn⟩ hnp
    simp only [posE] at hnp
    have hn' := (isEx_iff _).mp hn
    replace hnp := (not_congr (isPos_iff (q := q) (A := A) (t, w))).mp hnp
    simp only [hnp, or_false] at hn'
    cases t <;> simp only [negS] at hn'
    case neg h0 =>
      have huv : w 0 ≠ w 1 := ne_of_lt hn'.1
      by_cases hPu : P (w 0)
      · have hg : (gE P ⟨(.neg h0, w), hn⟩).1 = (.posL h0, w) := by
          simp only [gE, gRaw]; exact ite_eq_left hPu
        refine ⟨by simp only [posE]; rw [hg]; exact (isPos_iff (q := q) _).mpr (by simpa [posS] using hn'), ?_⟩
        refine gdist_lt z _ _ ⟨pt q .vx (w 0) (w 0), by rw [isCoord_iff]; simp [coordS]⟩
          ?_ ?_ ?_ ?_
        · simp [valE_eq, bitS, negS, coordS, hitS, hn']
        · simp [valE_eq, hg, bitS, hitS, huv]
        · exact hz _ (Or.inl ⟨rfl, hPu⟩)
        · rintro ⟨⟨t', w'⟩, hj⟩ hji
          rw [valE_eq, valE_eq, hg]
          congr 1
          replace hj := (isCoord_iff (q := q) (A := A) _).mp hj
          have hji' : ¬(t' = .vx ∧ w' 0 = w 0 ∧ w' 1 = w 0) := fun h => hji (by
            obtain ⟨rfl, h1, h2⟩ := h
            apply Subtype.ext
            exact (pt_eta (q := q) _).trans (pt_inj.mpr ⟨rfl, h1, h2⟩))
          cases t' <;> simp [coordS] at hj <;> simp [bitS, hitS, negS, posS, coordS, hn'] at hji' ⊢
          · simp only [hj] at hji' ⊢; tauto
      · have hPv : P (w 1) := (hP _ _ hn').resolve_left hPu
        have hg : (gE P ⟨(.neg h0, w), hn⟩).1 = (.posR h0, w) := by
          simp only [gE, gRaw]; exact ite_eq_right hPu
        refine ⟨by simp only [posE]; rw [hg]; exact (isPos_iff (q := q) _).mpr (by simpa [posS] using hn'), ?_⟩
        refine gdist_lt z _ _ ⟨pt q .vx (w 1) (w 1), by rw [isCoord_iff]; simp [coordS]⟩
          ?_ ?_ ?_ ?_
        · simp [valE_eq, bitS, negS, coordS, hitS, hn']
        · simp [valE_eq, hg, bitS, hitS, Ne.symm huv]
        · exact hz _ (Or.inl ⟨rfl, hPv⟩)
        · rintro ⟨⟨t', w'⟩, hj⟩ hji
          rw [valE_eq, valE_eq, hg]
          congr 1
          replace hj := (isCoord_iff (q := q) (A := A) _).mp hj
          have hji' : ¬(t' = .vx ∧ w' 0 = w 1 ∧ w' 1 = w 1) := fun h => hji (by
            obtain ⟨rfl, h1, h2⟩ := h
            apply Subtype.ext
            exact (pt_eta (q := q) _).trans (pt_inj.mpr ⟨rfl, h1, h2⟩))
          cases t' <;> simp [coordS] at hj <;> simp [bitS, hitS, negS, posS, coordS, hn'] at hji' ⊢
          · simp only [hj] at hji' ⊢; tauto
    case dneg h0 =>
      have hg : (gE P ⟨(.dneg h0, w), hn⟩).1 = (.dposL h0, w) := by simp only [gE, gRaw]; rfl
      refine ⟨by simp only [posE]; rw [hg]; exact (isPos_iff (q := q) _).mpr (by simpa [posS] using hn'), ?_⟩
      refine gdist_lt z _ _ ⟨pt q .d1 (w 0) (w 1), by rw [isCoord_iff]; simpa [coordS] using hn'⟩
        ?_ ?_ ?_ ?_
      · simp [valE_eq, bitS, negS, coordS, hitS, hn']
      · simp [valE_eq, hg, bitS, hitS]
      · exact hz _ (Or.inr rfl)
      · rintro ⟨⟨t', w'⟩, hj⟩ hji
        rw [valE_eq, valE_eq, hg]
        congr 1
        replace hj := (isCoord_iff (q := q) (A := A) _).mp hj
        have hji' : ¬(t' = .d1 ∧ w' 0 = w 0 ∧ w' 1 = w 1) := fun h => hji (by
          obtain ⟨rfl, h1, h2⟩ := h
          apply Subtype.ext
          exact (pt_eta (q := q) _).trans (pt_inj.mpr ⟨rfl, h1, h2⟩))
        cases t' <;> simp [coordS] at hj <;> simp [bitS, hitS, negS, posS, coordS, hn'] at hji' ⊢
        · exact fun _ => hji' (mn2_eq hj hn').1 (mn2_eq hj hn').2
  · rintro ⟨⟨t, w⟩, hn⟩ ⟨⟨t', w'⟩, hn'⟩ hnp hnp' hg
    simp only [posE] at hnp hnp'
    have h1 := (isEx_iff _).mp hn
    have h2 := (isEx_iff _).mp hn'
    replace hnp := (not_congr (isPos_iff (q := q) (A := A) (t, w))).mp hnp
    replace hnp' := (not_congr (isPos_iff (q := q) (A := A) (t', w'))).mp hnp'
    simp only [hnp, hnp', or_false] at h1 h2
    have hg' := congrArg Subtype.val hg
    simp only [gE] at hg'
    apply Subtype.ext
    cases t <;> simp only [negS] at h1 <;> cases t' <;> simp only [negS] at h2 <;>
      simp only [gRaw] at hg' <;>
      by_cases ha : P (w 0) <;> by_cases hb : P (w' 0) <;>
      (try simp only [ha, hb, ↓reduceIte] at hg') <;>
      (obtain ⟨e1, e2⟩ := Prod.ext_iff.mp hg'; cases e1 <;> cases e2 <;> rfl)

theorem exists_other {u v a b : A} (huv : EdgeOK u v) (hab : EdgeOK a b)
    (hne : ¬(a = u ∧ b = v)) : ∃ c, (c = u ∨ c = v) ∧ c ≠ a ∧ c ≠ b := by
  have h1 := huv.1
  have h2 := hab.1
  by_cases hua : u = a
  · subst hua
    exact ⟨v, Or.inr rfl, ne_of_gt h1, fun h => hne ⟨rfl, h.symm⟩⟩
  · by_cases hub : u = b
    · subst hub
      exact ⟨v, Or.inr rfl, ne_of_gt (h2.trans h1), ne_of_gt h1⟩
    · exact ⟨u, Or.inl rfl, hua, hub⟩

theorem exists_ne' {u v : A} (huv : u ≠ v) (b : A) : ∃ c, (c = u ∨ c = v) ∧ c ≠ b := by
  by_cases hub : u = b
  · subst hub
    exact ⟨v, Or.inr rfl, Ne.symm huv⟩
  · exact ⟨u, Or.inl rfl, hub⟩

/-- An element of `CC` from a tag and a pair satisfying `coordS`. -/
def mkC (t : Tg (mq q)) (a b : A) (h : coordS t a b) : CC q A :=
  ⟨pt q t a b, (isCoord_iff (q := q) _).mpr (by simpa using h)⟩

theorem mkC_ne {t t' : Tg (mq q)} {a b a' b' : A} {h : coordS t a b} {h' : coordS t' a' b'}
    (htt : t ≠ t') : mkC t a b h ≠ mkC t' a' b' h' := fun e =>
  htt (congrArg (fun i : CC q A => i.1.1) e)

/-- An element of `EE` from a tag and a pair satisfying `negS`. -/
def mkN (t : Tg (mq q)) (a b : A) (h : negS t a b) : EE q A :=
  ⟨pt q t a b, (isEx_iff (q := q) _).mpr (Or.inl (by simpa using h))⟩

/-- The vector `z` of an edge `{u, v}`: `1` exactly at the components of `u` and `v`. -/
theorem not_knn_edge [Finite A] [Nonempty A] (u v : A) (huv : EdgeOK u v) (z : CC q A → Bool)
    (hz : ∀ i : CC q A, z i = decide (i.1.1 = .vx ∧ (i.1.2 0 = u ∨ i.1.2 0 = v))) :
    ¬GKnn q.val (valE q A) (posE q A) z := by
  have : Fintype (EE q A) := Fintype.ofFinite _
  have : Fintype (CC q A) := Fintype.ofFinite _
  have hne : u ≠ v := ne_of_lt huv.1
  let N : Finset (EE q A) := Finset.univ.filter (fun e => ∃ h, e.1 = pt q (.neg h) u v)
  apply not_gKnn_of_block q.val _ _ z N
  · intro n hn hp
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hn
    obtain ⟨h, hh⟩ := hn
    have := (isPos_iff (q := q) _).mp hp
    rw [hh] at this
    simp [posS] at this
  · have hc : (Finset.univ : Finset (Fin (mq q))).card ≤ N.card := by
      apply Finset.card_le_card_of_injOn (fun h => mkN (.neg h) u v (by simpa [negS] using huv))
      · intro h _
        simp only [N, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        exact ⟨h, rfl⟩
      · intro h _ h' _ e
        have := congrArg (fun e : EE q A => e.1.1) e
        simpa [mkN] using this
    simp only [Finset.card_univ, Fintype.card_fin, mq] at hc
    have := Nat.lt_succ_iff.mpr (Nat.div_mul_le_self q.val 2)
    omega
  · intro n hn w hw
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and, not_exists] at hn hw
    obtain ⟨h, hh⟩ := hn
    have h1 : gdist z (valE q A n) ≤ 1 := by
      refine gdist_le_one z _ (mkC (.cc h) u v (by simpa [coordS] using huv)) ?_
      rintro ⟨⟨t', w'⟩, hjc⟩ hj
      rw [hz, valE_eq, hh] at hj
      replace hjc := (isCoord_iff (q := q) _).mp hjc
      apply Subtype.ext
      refine (pt_eta (q := q) _).trans (pt_inj.mpr ?_)
      cases t' <;> simp [coordS] at hjc <;> simp [bitS, hitS, negS, coordS, huv] at hj ⊢
      · simp [hjc] at hj
      · tauto
    have h2 : 2 ≤ gdist z (valE q A w) := by
      obtain ⟨⟨t', w'⟩, hwe⟩ := w
      have hw' := (isEx_iff (q := q) _).mp hwe
      simp only at hw hw'
      cases t' <;> simp only [negS, posS, or_false, false_or] at hw'
      case neg h' =>
        obtain ⟨c, hc, hca, hcb⟩ := exists_other huv hw' (fun e => hw h' (by
          rw [← e.1, ← e.2]; exact pt_eta (q := q) _))
        refine two_le_gdist z _ (mkC (.cc h') (w' 0) (w' 1) (by simpa [coordS] using hw'))
          (mkC .vx c c (by simp [coordS])) (mkC_ne (by simp)) ?_ ?_
        · simp [hz, valE_eq, mkC, bitS, hitS, negS, coordS, hw']
        · rcases hc with rfl | rfl <;> simp [hz, valE_eq, mkC, bitS, hitS, negS, coordS, hw', hca, hcb]
      case posL h' =>
        obtain ⟨c, hc, hcb⟩ := exists_ne' hne (w' 1)
        refine two_le_gdist z _ (mkC (.cc h') (w' 0) (w' 1) (by simpa [coordS] using hw'))
          (mkC .vx c c (by simp [coordS])) (mkC_ne (by simp)) ?_ ?_
        · simp [hz, valE_eq, mkC, bitS, hitS, posS, coordS, hw']
        · rcases hc with rfl | rfl <;> simp [hz, valE_eq, mkC, bitS, hitS, posS, coordS, hw', hcb]
      case posR h' =>
        obtain ⟨c, hc, hca⟩ := exists_ne' hne (w' 0)
        refine two_le_gdist z _ (mkC (.cc h') (w' 0) (w' 1) (by simpa [coordS] using hw'))
          (mkC .vx c c (by simp [coordS])) (mkC_ne (by simp)) ?_ ?_
        · simp [hz, valE_eq, mkC, bitS, hitS, posS, coordS, hw']
        · rcases hc with rfl | rfl <;> simp [hz, valE_eq, mkC, bitS, hitS, posS, coordS, hw', hca]
      case dneg h' | dposL h' | dposR h' =>
        refine two_le_gdist z _ (mkC (.dc h') (w' 0) (w' 1) (by simpa [coordS] using hw'))
          (mkC .vx u u (by simp [coordS])) (mkC_ne (by simp)) ?_ ?_
        · simp [hz, valE_eq, mkC, bitS, hitS, negS, posS, coordS, hw']
        · simp [hz, valE_eq, mkC, bitS, hitS, negS, posS, coordS, hw']
    omega

/-- The vector `z` that is `1` exactly at the dummy vertex components is classified
negatively. -/
theorem not_knn_dummy [Finite A] [Nonempty A] (z : CC q A → Bool)
    (hz : ∀ i : CC q A, z i = decide (i.1.1 = .d1 ∨ i.1.1 = .d2)) :
    ¬GKnn q.val (valE q A) (posE q A) z := by
  have : Fintype (EE q A) := Fintype.ofFinite _
  have : Fintype (CC q A) := Fintype.ofFinite _
  obtain ⟨mn, hmn⟩ : ∃ m : A, ∀ a : A, m ≤ a := Finite.exists_min id
  have hmn2 : Mn2 mn mn := ⟨hmn, hmn⟩
  let N : Finset (EE q A) := Finset.univ.filter (fun e => ∃ h, e.1.1 = .dneg h)
  apply not_gKnn_of_block q.val _ _ z N
  · intro n hn hp
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hn
    obtain ⟨h, hh⟩ := hn
    have := (isPos_iff (q := q) _).mp hp
    rw [hh] at this
    simp [posS] at this
  · have hc : (Finset.univ : Finset (Fin (mq q))).card ≤ N.card := by
      apply Finset.card_le_card_of_injOn
        (fun h => mkN (.dneg h) mn mn (by simpa [negS] using hmn2))
      · intro h _
        simp only [N, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        exact ⟨h, rfl⟩
      · intro h _ h' _ e
        have := congrArg (fun e : EE q A => e.1.1) e
        simpa [mkN] using this
    simp only [Finset.card_univ, Fintype.card_fin, mq] at hc
    have := Nat.lt_succ_iff.mpr (Nat.div_mul_le_self q.val 2)
    omega
  · rintro ⟨⟨t, w⟩, hne⟩ hn w₁ hw
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and, not_exists] at hn hw
    obtain ⟨h, hh⟩ := hn
    change t = Tg.dneg h at hh
    subst hh
    have hn2 : Mn2 (w 0) (w 1) := by
      have := (isEx_iff (q := q) _).mp hne
      simpa [negS, posS] using this
    have h1 : gdist z (valE q A ⟨(.dneg h, w), hne⟩) ≤ 1 := by
      refine gdist_le_one z _ (mkC (.dc h) (w 0) (w 1) (by simpa [coordS] using hn2)) ?_
      rintro ⟨⟨t', w'⟩, hjc⟩ hj
      rw [hz, valE_eq] at hj
      replace hjc := (isCoord_iff (q := q) _).mp hjc
      apply Subtype.ext
      refine (pt_eta (q := q) _).trans (pt_inj.mpr ?_)
      cases t' <;> simp [coordS] at hjc <;> simp [bitS, hitS, negS, coordS, hn2, hjc] at hj ⊢
      · exact ⟨hj.symm, (mn2_eq hjc hn2).1, (mn2_eq hjc hn2).2⟩
    have h2 : 2 ≤ gdist z (valE q A w₁) := by
      obtain ⟨⟨t', w'⟩, hwe⟩ := w₁
      have hw' := (isEx_iff (q := q) _).mp hwe
      simp only at hw hw'
      cases t' <;> simp only [negS, posS, or_false, false_or] at hw'
      case neg h' | posL h' | posR h' =>
        refine two_le_gdist z _ (mkC (.cc h') (w' 0) (w' 1) (by simpa [coordS] using hw'))
          (mkC .d1 mn mn (by simpa [coordS] using hmn2)) (mkC_ne (by simp)) ?_ ?_
        · simp [hz, valE_eq, mkC, bitS, hitS, negS, posS, coordS, hw']
        · simp [hz, valE_eq, mkC, bitS, hitS, negS, posS, coordS, hw']
      case dneg h' => exact absurd rfl (hw h')
      case dposL h' =>
        refine two_le_gdist z _ (mkC (.dc h') (w' 0) (w' 1) (by simpa [coordS] using hw'))
          (mkC .d1 mn mn (by simpa [coordS] using hmn2)) (mkC_ne (by simp)) ?_ ?_
        · simp [hz, valE_eq, mkC, bitS, hitS, negS, posS, coordS, hw']
        · simp [hz, valE_eq, mkC, bitS, hitS, negS, posS, coordS, hw']
      case dposR h' =>
        refine two_le_gdist z _ (mkC (.dc h') (w' 0) (w' 1) (by simpa [coordS] using hw'))
          (mkC .d2 mn mn (by simpa [coordS] using hmn2)) (mkC_ne (by simp)) ?_ ?_
        · simp [hz, valE_eq, mkC, bitS, hitS, negS, posS, coordS, hw']
        · simp [hz, valE_eq, mkC, bitS, hitS, negS, posS, coordS, hw']
    omega

end ProofRed
