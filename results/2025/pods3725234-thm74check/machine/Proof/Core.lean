import Proof.Vectors

open Finset

namespace ProofCore

/-- The positive examples: `(0̄, α₁, 1̄)` and `(1̄, α_i, 0̄)` for `i = 2, …, h`. -/
def posList (N h L : ℕ) : List (List Bool) :=
  (List.replicate N false ++ unitVec h 0 ++ List.replicate L true) ::
    (List.range' 1 (h - 1)).map fun i =>
      List.replicate N true ++ unitVec h i ++ List.replicate L false

/-- The negative examples: `(y, β, 1̄)` for each edge vector `y` and nonzero `β`. -/
def negList (Y : List (List Bool)) (h L : ℕ) : List (List Bool) :=
  Y.flatMap fun y => (betas h).map fun b => y ++ b ++ List.replicate L true

/-- The instance of the reduction, with empty `X`. -/
def mainInst (Y : List (List Bool)) (N Q h : ℕ) : Problem.Instance where
  pos := (posList N h (2 * Q - N)).toFinset
  neg := (negList Y h (2 * Q - N)).toFinset
  x := List.replicate (N + h + (2 * Q - N)) false
  X := ∅

theorem append3_inj {a b c a' b' c' : List Bool} (h : a ++ b ++ c = a' ++ b' ++ c')
    (ha : a.length = a'.length) (hb : b.length = b'.length) : a = a' ∧ b = b' ∧ c = c' := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp [ha, hb])
  obtain ⟨h3, h4⟩ := List.append_inj h1 ha
  exact ⟨h3, h4, h2⟩

theorem dist3 {w γ t a b c : List Bool} (hw : w.length = a.length) (hγ : γ.length = b.length) :
    Problem.hamming (w ++ γ ++ t) (a ++ b ++ c) =
      Problem.hamming w a + Problem.hamming γ b + Problem.hamming t c := by
  rw [hamming_append (by simp [hw, hγ]), hamming_append hw]

theorem mem_posList {N h L : ℕ} {v : List Bool} :
    v ∈ posList N h L ↔ v = List.replicate N false ++ unitVec h 0 ++ List.replicate L true ∨
      ∃ i, 1 ≤ i ∧ i < h ∧ v = List.replicate N true ++ unitVec h i ++ List.replicate L false := by
  simp only [posList, List.mem_cons, List.mem_map, List.mem_range']
  constructor
  · rintro (h | ⟨i, ⟨j, hj, rfl⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨1 + j, by omega, by omega, by simp⟩
  · rintro (h | ⟨i, h1, h2, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, ⟨i - 1, by omega, by omega⟩, rfl⟩

theorem mem_negList {Y : List (List Bool)} {h L : ℕ} {v : List Bool} :
    v ∈ negList Y h L ↔ ∃ y ∈ Y, ∃ b ∈ betas h, v = y ++ b ++ List.replicate L true := by
  simp only [negList, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨y, hy, b, hb, rfl⟩; exact ⟨y, hy, b, hb, rfl⟩
  · rintro ⟨y, hy, b, hb, rfl⟩; exact ⟨y, hy, b, hb, rfl⟩

theorem replicate_ne {N : ℕ} (hN : 1 ≤ N) : List.replicate N false ≠ List.replicate N true := by
  intro h
  have := congrArg (fun l => l.getD 0 false) h
  rw [getD_replicate' (by omega), getD_replicate' (by omega)] at this
  exact Bool.false_ne_true this

theorem card_pos {N h L : ℕ} (hN : 1 ≤ N) (hh : 1 ≤ h) :
    (posList N h L).toFinset.card = h := by
  rw [List.toFinset_card_of_nodup]
  · simp [posList]; omega
  · rw [posList, List.nodup_cons]
    constructor
    · rw [List.mem_map]
      rintro ⟨i, _, hi⟩
      exact replicate_ne hN (append3_inj hi (by simp) (by simp [unitVec])).1.symm
    · refine List.Nodup.map_on ?_ List.nodup_range'
      intro i hi j _ heq
      rw [List.mem_range'] at hi
      exact unitVec_inj (by omega) (append3_inj heq rfl (by simp [unitVec])).2.1

/-- Hypothesis on the list of edge vectors. -/
def EdgeVecs (N : ℕ) (Y : List (List Bool)) : Prop :=
  ∀ y ∈ Y, ∃ u v, u < N ∧ v < N ∧ u ≠ v ∧ y = edgeVec N u v

theorem getD_edgeVec_left {N u v : ℕ} (hu : u < N) : (edgeVec N u v).getD u false = true := by
  rw [edgeVec, getD_vecOf hu]; simp

theorem getD_edgeVec_right {N u v : ℕ} (hv : v < N) : (edgeVec N u v).getD v false = true := by
  rw [edgeVec, getD_vecOf hv]; simp

theorem getD_edgeVec_eq_true {N u v i : ℕ} (hi : i < N) (h : (edgeVec N u v).getD i false = true) :
    i = u ∨ i = v := by
  rw [edgeVec, getD_vecOf hi] at h; simpa using h

theorem disjoint_pos_neg {N h L : ℕ} {Y : List (List Bool)} (hY : EdgeVecs N Y) (hN : 3 ≤ N) :
    Disjoint (posList N h L).toFinset (negList Y h L).toFinset := by
  rw [Finset.disjoint_left]
  intro p hp hn
  rw [List.mem_toFinset, mem_posList] at hp
  rw [List.mem_toFinset, mem_negList] at hn
  obtain ⟨y, hy, b, hb, rfl⟩ := hn
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hY y hy
  have hbl := (mem_betas.1 hb).1
  rcases hp with hp | ⟨i, _, _, hp⟩
  · have := (append3_inj hp (by simp [edgeVec]) (by simp [hbl, unitVec])).1
    have h1 := getD_edgeVec_left (v := v) hu
    rw [this, getD_replicate' hu] at h1
    exact Bool.false_ne_true h1
  · have := (append3_inj hp (by simp [edgeVec]) (by simp [hbl, unitVec])).1
    obtain ⟨j, hj, hju, hjv⟩ : ∃ j, j < N ∧ j ≠ u ∧ j ≠ v := by
      by_cases h0 : 0 ≠ u ∧ 0 ≠ v
      · exact ⟨0, by omega, h0.1, h0.2⟩
      · by_cases h1 : 1 ≠ u ∧ 1 ≠ v
        · exact ⟨1, by omega, h1.1, h1.2⟩
        · exact ⟨2, by omega, by omega, by omega⟩
    have h1 : (edgeVec N u v).getD j false = false := by
      rw [edgeVec, getD_vecOf hj]; simp [hju, hjv]
    rw [this, getD_replicate' hj] at h1
    exact absurd h1 (by decide)

theorem zerosN_eq_card {N : ℕ} (w : List Bool) :
    zerosN N w = ((range N).filter fun i => w.getD i false = false).card := by
  rw [zerosN, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases w.getD i false <;> rfl

theorem zerosN_vecOf {N : ℕ} {C : Finset ℕ} (hC : C ⊆ range N) :
    zerosN N (vecOf N fun i => decide (i ∉ C)) = C.card := by
  rw [zerosN_eq_card]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hi, h⟩
    rw [getD_vecOf hi] at h
    simpa using h
  · intro hi
    have hi' := Finset.mem_range.1 (hC hi)
    refine ⟨hi', ?_⟩
    rw [getD_vecOf hi']; simpa using hi

theorem zerosN_replicate_false (N : ℕ) : zerosN N (List.replicate N false) = N := by
  rw [zerosN]
  rw [Finset.sum_congr rfl (g := fun _ => 1) (fun i hi => by
    rw [getD_replicate' (Finset.mem_range.1 hi)]; rfl)]
  simp

theorem hamming_zeros_ones (L : ℕ) :
    Problem.hamming (List.replicate L false) (List.replicate L true) = L := by
  rw [hamming_ones (by simp), zerosN_replicate_false]

section Main

variable {N Q h : ℕ} {Y : List (List Bool)}

/-- `h` negatives near a given edge vector. -/
theorem near_negs {L : ℕ} {y : List Bool} (hy : y ∈ Y) {w γ t : List Bool}
    (hw : w.length = y.length) (hγ : γ.length = h) :
    ∃ A ⊆ (negList Y h L).toFinset, A.card = h ∧ ∀ a ∈ A,
      Problem.hamming (w ++ γ ++ t) a ≤
        Problem.hamming w y + 1 + Problem.hamming t (List.replicate L true) := by
  obtain ⟨B, hBc, hB⟩ := exists_near γ hγ
  have hinj : Set.InjOn (fun b => y ++ b ++ List.replicate L true) (B : Set (List Bool)) := by
    intro b hb b' _ heq
    have hbl := (mem_betas.1 (hB b hb).1).1
    have hbl' := (mem_betas.1 (hB b' (by assumption)).1).1
    exact (append3_inj heq rfl (by rw [hbl, hbl'])).2.1
  refine ⟨B.image fun b => y ++ b ++ List.replicate L true, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    exact List.mem_toFinset.2 (mem_negList.2 ⟨y, hy, b, (hB b hb).1, rfl⟩)
  · rw [Finset.card_image_of_injOn hinj, hBc]
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    have hbl := (mem_betas.1 (hB b hb).1).1
    rw [dist3 hw (by rw [hγ, hbl])]
    have := (hB b hb).2
    omega

/-- Property (2) of the paper. -/
theorem prop2 (hh : 2 ≤ h) (hNQ : N ≤ 2 * Q) (hY : EdgeVecs N Y) (hN : 3 ≤ N) (hYne : Y ≠ [])
    {w γ t : List Bool} (hw : w.length = N) (hγ : γ.length = h) (ht : t.length = 2 * Q - N)
    (hk : Problem.knnPos (2 * h - 1) (posList N h (2 * Q - N)).toFinset
      (negList Y h (2 * Q - N)).toFinset (w ++ γ ++ t)) :
    (∀ u v, edgeVec N u v ∈ Y → u < N → v < N → u ≠ v →
        w.getD u false = false ∨ w.getD v false = false) ∧
      zerosN N w ≤ Q + 1 ∧
      (zerosN N w = Q + 1 → ∀ u v, edgeVec N u v ∈ Y → u < N → v < N → u ≠ v →
        w.getD u false = false ∧ w.getD v false = false) := by
  set L := 2 * Q - N with hL
  have hdisj := disjoint_pos_neg (h := h) (L := L) hY hN
  have hpc := card_pos (N := N) (L := L) (by omega) (by omega : 1 ≤ h)
  have hON := onesN_add_zerosN N w
  have hs : Problem.hamming t (List.replicate L true) ≤ L :=
    (hamming_le_length (by simp [ht])).trans (by omega)
  -- the positive `(0̄, α₁, 1̄)`
  have hP1 : List.replicate N false ++ unitVec h 0 ++ List.replicate L true ∈
      (posList N h L).toFinset := List.mem_toFinset.2 (mem_posList.2 (Or.inl rfl))
  have hdP1 : onesN N w + Problem.hamming t (List.replicate L true) ≤
      Problem.hamming (w ++ γ ++ t)
        (List.replicate N false ++ unitVec h 0 ++ List.replicate L true) := by
    rw [dist3 (by simp [hw]) (by simp [hγ, unitVec]), hamming_zeros hw]; omega
  -- the positive `(1̄, α₂, 0̄)`
  have hP2 : List.replicate N true ++ unitVec h 1 ++ List.replicate L false ∈
      (posList N h L).toFinset :=
    List.mem_toFinset.2 (mem_posList.2 (Or.inr ⟨1, le_rfl, by omega, rfl⟩))
  have hdP2 : zerosN N w ≤ Problem.hamming (w ++ γ ++ t)
        (List.replicate N true ++ unitVec h 1 ++ List.replicate L false) := by
    rw [dist3 (by simp [hw]) (by simp [hγ, unitVec]), hamming_ones hw]; omega
  have hedge : ∀ u v, u < N → v < N → u ≠ v →
      Problem.hamming w (edgeVec N u v) + 2 * (if w.getD u false = true then 1 else 0)
        + 2 * (if w.getD v false = true then 1 else 0) = onesN N w + 2 :=
    fun u v hu hv huv => hamming_edgeVec hw hu hv huv
  have hlenE : ∀ u v, (edgeVec N u v).length = N := fun u v => by simp [edgeVec]
  refine ⟨?_, ?_, ?_⟩
  · -- (a) every edge is covered
    intro u v hyY hu hv huv
    by_contra hcon
    rw [not_or, Bool.not_eq_false, Bool.not_eq_false] at hcon
    have he := hedge u v hu hv huv
    rw [ite_eq_left hcon.1, ite_eq_left hcon.2] at he
    obtain ⟨A, hA, hAc, hAd⟩ := near_negs (L := L) hyY (by rw [hw, hlenE]) (t := t) hγ
    refine not_knnPos hdisj hpc A hA hAc.ge _ hP1 (fun a ha => ?_) hk
    have := hAd a ha
    omega
  · -- (b) at most `Q + 1` zeros
    by_contra hcon
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil Y hYne
    obtain ⟨u, v, hu, hv, huv, rfl⟩ := hY y hy
    have he := hedge u v hu hv huv
    obtain ⟨A, hA, hAc, hAd⟩ := near_negs (L := L) hy (by rw [hw, hlenE]) (t := t) hγ
    refine not_knnPos hdisj hpc A hA hAc.ge _ hP2 (fun a ha => ?_) hk
    have := hAd a ha
    omega
  · -- (c) with `Q + 1` zeros, both endpoints of every edge are zeros
    intro hc u v hyY hu hv huv
    by_contra hcon
    have he := hedge u v hu hv huv
    have hle : Problem.hamming w (edgeVec N u v) ≤ onesN N w := by
      rw [Decidable.not_and_iff_not_or_not, Bool.not_eq_false, Bool.not_eq_false] at hcon
      rcases hcon with h1 | h1
      · rw [ite_eq_left h1] at he; omega
      · rw [ite_eq_left h1] at he; omega
    obtain ⟨A, hA, hAc, hAd⟩ := near_negs (L := L) hyY (by rw [hw, hlenE]) (t := t) hγ
    refine not_knnPos hdisj hpc A hA hAc.ge _ hP2 (fun a ha => ?_) hk
    have := hAd a ha
    omega

end Main

end ProofCore
