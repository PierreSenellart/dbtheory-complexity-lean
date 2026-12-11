import Proof.Raw

/-!
# `IsYes` is in `NP`

"A violated constraint can be compactly represented by `V`; thus the problem is in NP"
(proof of Lemma 6.1). The certificate is (the restriction to the variables occurring in `DC`
of) a set `V ⊊ [n]` whose constraint of `Δ(DC)` is violated by `δ̂`. The verifier checks
well-formedness, that `V ≠ [n]`, and the strict inequality
`∑_{i : X_i ⊆ V, Y_i ⊈ V} num_i / den_i < 1`, which it decides over the naturals after
multiplying by the product `D` of all denominators.
-/

namespace Proof

open Turing.MultiTapeTM Cslib.Complexity

abbrev encIn : Raw × List ℕ ↪ List Bool := encPair encRaw (encList encNat)

/-- Product of all denominators. -/
def denProd (r : Raw) : ℕ := (r.2.2.map Prod.snd).prod

/-- The constraints (with their entries) selected by the set `x.2`: `X ⊆ V` and `Y ⊈ V`. -/
def selected (x : Raw × List ℕ) : List (RawDC × (ℕ × ℕ)) := (x.1.2.1.zip x.1.2.2).filter
   (fun q => q.1.1.all (fun v => decide (v ∈ x.2)) && !q.1.2.all (fun v => decide (v ∈ x.2)))

/-- `D` times the sum of the selected entries. -/
def sumNum (x : Raw × List ℕ) : ℕ :=
  ((selected x).map (fun q => q.2.1 * (denProd x.1 / q.2.2))).sum

/-- Well-formedness test on raw instances. -/
def wfRaw (r : Raw) : Bool :=
  r.2.1.all (fun c => c.1.all (fun x => decide (x ∈ c.2))) &&
  (r.2.1.flatMap (fun c => c.2)).all (fun y => decide (y < r.1)) &&
  decide (r.2.2.length = r.2.1.length) &&
  r.2.2.all (fun p => !decide (p.2 = 0))

def checkRaw (x : Raw × List ℕ) : Bool :=
  wfRaw x.1 && decide (x.2.length < x.1.1) && decide (sumNum x < denProd x.1)

/-- Candidate elements of the certificate: the variables occurring in some `Y_i`. -/
def vsRaw (r : Raw) : List ℕ := r.2.1.flatMap (fun c => c.2)

theorem selected_polyTime :
    ComputableInPolyTime selected encIn (encList (encPair encRawDC (encPair encNat encNat))) := by
  unfold selected; fun_prop

theorem denProd_polyTime : ComputableInPolyTime denProd encRaw encNat := by
  unfold denProd; fun_prop

theorem sumNum_polyTime : ComputableInPolyTime sumNum encIn encNat := by
  unfold sumNum
  have h1 := selected_polyTime
  have h2 := denProd_polyTime
  fun_prop

theorem wfRaw_polyTime : ComputableInPolyTime wfRaw encRaw encBool := by
  unfold wfRaw
  have h1 : ComputableInPolyTime
      (fun r : Raw => r.2.1.all (fun c => c.1.all (fun x => decide (x ∈ c.2)))) encRaw encBool := by
    fun_prop
  have h2 : ComputableInPolyTime
      (fun r : Raw => (r.2.1.flatMap (fun c => c.2)).all (fun y => decide (y < r.1)))
      encRaw encBool := by
    fun_prop
  have h3 : ComputableInPolyTime (fun r : Raw => decide (r.2.2.length = r.2.1.length))
      encRaw encBool := by
    fun_prop
  have h4 : ComputableInPolyTime (fun r : Raw => r.2.2.all (fun p => !decide (p.2 = 0)))
      encRaw encBool := by
    fun_prop
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' h1 h2) h3) h4

theorem checkRaw_polyTime : ComputableInPolyTime checkRaw encIn encBool := by
  unfold checkRaw
  have h1 : ComputableInPolyTime (fun x : Raw × List ℕ => wfRaw x.1) encIn encBool :=
    wfRaw_polyTime.comp (ComputableInPolyTime.fst _ _)
  have h2 : ComputableInPolyTime (fun x : Raw × List ℕ => decide (x.2.length < x.1.1))
      encIn encBool :=
    ComputableInPolyTime.binary_lt' (ComputableInPolyTime.length_list_binary' (by fun_prop))
      (by fun_prop)
  have h3 : ComputableInPolyTime (fun x : Raw × List ℕ => decide (sumNum x < denProd x.1))
      encIn encBool :=
    ComputableInPolyTime.binary_lt' sumNum_polyTime
      (denProd_polyTime.comp (ComputableInPolyTime.fst _ _))
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3

theorem vsRaw_polyTime : ComputableInPolyTime vsRaw encRaw (encList encNat) := by
  unfold vsRaw; fun_prop

/-! ### Transfer to instances -/

def vs (I : Problem.Instance) : List ℕ := vsRaw (toRaw I)

def check (x : Problem.Instance × List ℕ) : Bool := checkRaw (toRaw x.1, x.2)

theorem vs_polyTime : ComputableInPolyTime vs Spec.enc (encList encNat) :=
  transfer toRaw (fun I => (enc_eq I).symm) (fun _ => rfl) vsRaw_polyTime

theorem check_polyTime :
    ComputableInPolyTime check (encPair Spec.enc (encList encNat)) encBool :=
  transfer (fun x => (toRaw x.1, x.2)) (fun x => by simp [enc_eq]) (fun _ => rfl)
    checkRaw_polyTime

/-! ### Correctness -/

theorem mem_finsetToList {x : ℕ} {s : Finset ℕ} : x ∈ Spec.finsetToList s ↔ x ∈ s :=
  Finset.mem_sort _

theorem mem_vs {I : Problem.Instance} {v : ℕ} : v ∈ vs I ↔ ∃ c ∈ I.dc, v ∈ c.Y := by
  simp [vs, vsRaw, toRaw, toRawDC, List.mem_flatMap, mem_finsetToList]

theorem wfRaw_iff (I : Problem.Instance) : wfRaw (toRaw I) = true ↔ Problem.WellFormed I := by
  simp only [wfRaw, toRaw, toRawDC, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_map, List.mem_flatMap, Bool.not_eq_true', decide_eq_false_iff_not,
    List.length_map, Problem.WellFormed]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨fun c hc => ⟨fun x hx => ?_, fun y hy => ?_⟩, h3, h4⟩
    · have := h1 _ ⟨c, hc, rfl⟩ x (mem_finsetToList.2 hx)
      exact mem_finsetToList.1 this
    · exact Finset.mem_range.2 (of_decide_eq_true (h2 y ⟨_, ⟨c, hc, rfl⟩, mem_finsetToList.2 hy⟩))
  · rintro ⟨h1, h3, h4⟩
    refine ⟨⟨⟨?_, ?_⟩, h3⟩, h4⟩
    · rintro _ ⟨c, hc, rfl⟩ x hx
      exact mem_finsetToList.2 ((h1 c hc).1 (mem_finsetToList.1 hx))
    · rintro y ⟨_, ⟨c, hc, rfl⟩, hy⟩
      exact decide_eq_true (Finset.mem_range.1 ((h1 c hc).2 (mem_finsetToList.1 hy)))

theorem sum_filter_eq_list {α : Type} (P : α → Prop) [DecidablePred P] (g : ℕ × ℕ → ℝ) :
    ∀ (dc : List α) (delta : List (ℕ × ℕ)), delta.length = dc.length →
    ∑ i ∈ Finset.univ.filter (fun i : Fin dc.length => P dc[i]), g (delta.getD i (0, 1)) =
      (((dc.zip delta).filter (fun q => decide (P q.1))).map (fun q => g q.2)).sum
  | [], _, _ => by simp
  | a :: dc, [], h => by simp at h
  | a :: dc, b :: delta, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have ih := sum_filter_eq_list P g dc delta h
    rw [Finset.sum_filter] at ih ⊢
    change (∑ i : Fin (dc.length + 1), _) = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, List.getD_cons_zero,
      Fin.val_succ, List.getElem_cons_succ, List.getD_cons_succ] at ih ⊢
    rw [ih, List.zip_cons_cons]
    by_cases hP : P a <;> simp [hP]

theorem sum_div_mul (D : ℕ) : ∀ L : List (ℕ × ℕ), (∀ q ∈ L, q.2 ∣ D) →
    (L.map (fun q => (q.1 : ℝ) / (q.2 : ℝ))).sum * D =
      (((L.map (fun q => q.1 * (D / q.2))).sum : ℕ) : ℝ)
  | [], _ => by simp
  | q :: L, h => by
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
    rw [sum_div_mul D L (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    congr 1
    have hq : q.2 ∣ D := h q (List.mem_cons_self ..)
    rcases Nat.eq_zero_or_pos q.2 with h0 | h0
    · rw [h0] at hq ⊢
      obtain rfl := Nat.eq_zero_of_zero_dvd hq
      simp
    · rw [Nat.cast_mul, Nat.cast_div hq (by positivity : (q.2 : ℝ) ≠ 0)]
      field_simp


/-- The predicate of a selected constraint, for a set `S`. -/
def Sel (S : Finset ℕ) (c : Problem.DegreeConstraint) : Prop := c.X ⊆ S ∧ ¬ c.Y ⊆ S

instance (S : Finset ℕ) : DecidablePred (Sel S) := fun c => by unfold Sel; infer_instance

theorem selected_toRaw (I : Problem.Instance) (l : List ℕ) :
    selected (toRaw I, l) = ((I.dc.zip I.delta).filter (fun q => decide (Sel l.toFinset q.1))).map
      (fun q => (toRawDC q.1, q.2)) := by
  simp only [selected, toRaw]
  rw [List.zip_map_left, List.filter_map]
  congr 2
  funext q
  apply Bool.eq_iff_iff.2
  simp [Sel, toRawDC, mem_finsetToList, Finset.subset_iff, List.all_eq_true]

theorem sumNum_toRaw (I : Problem.Instance) (l : List ℕ) :
    sumNum (toRaw I, l) = ((((I.dc.zip I.delta).filter
      (fun q => decide (Sel l.toFinset q.1))).map Prod.snd).map
        (fun q => q.1 * (denProd (toRaw I) / q.2))).sum := by
  simp only [sumNum, selected_toRaw, List.map_map]
  rfl

theorem sum_lt_iff (I : Problem.Instance) (hI : Problem.WellFormed I) (l : List ℕ) :
    sumNum (toRaw I, l) < denProd (toRaw I) ↔
      ¬ 1 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin I.dc.length =>
        I.dc[i].X ⊆ l.toFinset ∧ ¬ I.dc[i].Y ⊆ l.toFinset), Problem.deltaHat I i := by
  obtain ⟨-, hlen, hden⟩ := hI
  set D := denProd (toRaw I) with hD
  have hDpos : 0 < D := by
    simp only [hD, denProd, toRaw]
    exact List.prod_pos fun a ha => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
      exact Nat.pos_of_ne_zero (hden q hq)
  have hsum := sum_filter_eq_list (Sel l.toFinset) (fun q => (q.1 : ℝ) / (q.2 : ℝ)) I.dc
    I.delta hlen
  set L := ((I.dc.zip I.delta).filter (fun q => decide (Sel l.toFinset q.1))).map Prod.snd
    with hL
  have hreal : ∑ i ∈ Finset.univ.filter (fun i : Fin I.dc.length =>
        I.dc[i].X ⊆ l.toFinset ∧ ¬ I.dc[i].Y ⊆ l.toFinset), Problem.deltaHat I i =
      (L.map (fun q => (q.1 : ℝ) / (q.2 : ℝ))).sum := by
    rw [hL, List.map_map]
    exact hsum
  have hdvd : ∀ q ∈ L, q.2 ∣ D := by
    intro q hq
    simp only [hL, List.mem_map, List.mem_filter] at hq
    obtain ⟨⟨c, q'⟩, ⟨hmem, -⟩, rfl⟩ := hq
    exact List.dvd_prod (List.mem_map.2 ⟨q', (List.of_mem_zip hmem).2, rfl⟩)
  have hkey := sum_div_mul D L hdvd
  rw [sumNum_toRaw, ← hL, hreal, not_le]
  have hDr : (0 : ℝ) < D := by exact_mod_cast hDpos
  rw [← mul_lt_mul_iff_of_pos_right hDr, one_mul, hkey]
  exact_mod_cast Iff.rfl

theorem deltaHat_nonneg (I : Problem.Instance) (i : Fin I.dc.length) :
    0 ≤ Problem.deltaHat I i := by
  unfold Problem.deltaHat
  positivity

/-- The predicate on certificates. -/
def P (I : Problem.Instance) (S : Finset ℕ) : Prop :=
  Problem.WellFormed I ∧ S.card < I.n ∧
    ¬ 1 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin I.dc.length =>
        I.dc[i].X ⊆ S ∧ ¬ I.dc[i].Y ⊆ S), Problem.deltaHat I i

theorem check_iff (I : Problem.Instance) (l : List ℕ) (hl : l.Nodup) :
    check (I, l) = true ↔ P I l.toFinset := by
  simp only [check, checkRaw, Bool.and_eq_true, decide_eq_true_eq, wfRaw_iff, P,
    List.toFinset_card_of_nodup hl]
  simp only [toRaw]
  constructor
  · rintro ⟨⟨hI, hn⟩, hs⟩
    exact ⟨hI, hn, (sum_lt_iff I hI l).1 hs⟩
  · rintro ⟨hI, hn, hs⟩
    exact ⟨⟨hI, hn⟩, (sum_lt_iff I hI l).2 hs⟩

theorem isYes_iff (I : Problem.Instance) :
    Problem.IsYes I ↔ ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ vs I) ∧ P I S := by
  constructor
  · rintro ⟨hI, hD⟩
    simp only [Problem.Delta, Set.mem_ofPred_eq, not_and, not_forall] at hD
    obtain ⟨V, hV, hlt⟩ := hD (deltaHat_nonneg I)
    refine ⟨V.filter (fun v => v ∈ vs I), fun v hv => (Finset.mem_filter.1 hv).2, hI,
      ?_, ?_⟩
    · calc (V.filter (fun v => v ∈ vs I)).card ≤ V.card := Finset.card_filter_le _ _
        _ < (Finset.range I.n).card := Finset.card_lt_card hV
        _ = I.n := Finset.card_range _
    · convert hlt using 3
      apply Finset.filter_congr
      intro i _
      have hc : I.dc[i] ∈ I.dc := List.getElem_mem _
      have hXY := (hI.1 _ hc).1
      have hY : ∀ y ∈ I.dc[i].Y, y ∈ vs I := fun y hy => mem_vs.2 ⟨_, hc, hy⟩
      have key : ∀ T : Finset ℕ, T ⊆ I.dc[i].Y →
          (T ⊆ V.filter (fun v => v ∈ vs I) ↔ T ⊆ V) := by
        intro T hT
        constructor
        · intro h x hx; exact (Finset.mem_filter.1 (h hx)).1
        · intro h x hx; exact Finset.mem_filter.2 ⟨h hx, hY x (hT hx)⟩
      rw [key _ hXY, key _ subset_rfl]
  · rintro ⟨S, hS, hI, hcard, hlt⟩
    refine ⟨hI, fun hD => hlt (hD.2 S ?_)⟩
    rw [Finset.ssubset_iff_subset_ne]
    constructor
    · intro v hv
      obtain ⟨c, hc, hvc⟩ := mem_vs.1 (hS v hv)
      exact (hI.1 c hc).2 hvc
    · rintro rfl
      simp at hcard

theorem mem_NP : {I | Problem.IsYes I} ∈ NP Spec.enc := by
  have h := mem_NP_of_subsetWitness (encγ := encNat) (P := P) vs_polyTime check_polyTime
    (fun I l hl _ => check_iff I l hl)
  have hEq : {I | Problem.IsYes I} = {I | ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ vs I) ∧ P I S} :=
    Set.ext fun I => isYes_iff I
  rw [hEq]
  exact h

end Proof
