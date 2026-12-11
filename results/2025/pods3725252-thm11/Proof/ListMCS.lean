import Proof.MCS

/-!
# Checking maximality with leftmost and rightmost embeddings

An embedding of `X` into `W` is a strictly increasing map of indices preserving the
symbols. The leftmost (resp. rightmost) embedding is below (resp. above) every
other one, which is a local, first-order checkable property. With both at hand,
inserting `a` at the gap `g` of `X` gives a subsequence of `W` iff `a` occurs in `W`
strictly between the leftmost image of `X[g-1]` and the rightmost image of `X[g]`
(`insert_sublist_iff`). Hence maximality of a common subsequence is decided by
these windows (`isMCS_iff_windows`).
-/

namespace AMProof

open Problem List

/-- `f` embeds `X` into `W`. -/
def Emb (X W : List ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ i < X.length, W[f i]? = X[i]?) ∧ ∀ i j, i < j → j < X.length → f i < f j

/-- `f` is the leftmost embedding of `X` into `W`. -/
def Leftmost (X W : List ℕ) (f : ℕ → ℕ) : Prop :=
  Emb X W f ∧ ∀ i < X.length, ∀ j < f i, W[j]? = X[i]? → ∃ i' < i, j ≤ f i'

/-- `f` is the rightmost embedding of `X` into `W`. -/
def Rightmost (X W : List ℕ) (f : ℕ → ℕ) : Prop :=
  Emb X W f ∧ ∀ i < X.length, ∀ j, f i < j → W[j]? = X[i]? → ∃ i', i < i' ∧ i' < X.length ∧ f i' ≤ j

theorem emb_lt {X W : List ℕ} {f : ℕ → ℕ} (h : Emb X W f) {i : ℕ} (hi : i < X.length) :
    f i < W.length := by
  have := h.1 i hi
  rw [List.getElem?_eq_getElem hi] at this
  exact (List.getElem?_eq_some_iff.mp this).1

theorem sublist_iff_emb {X W : List ℕ} : X <+ W ↔ ∃ f, Emb X W f := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun i => if h : i < X.length then (f ⟨i, h⟩ : ℕ) else 0, fun i hi => ?_,
      fun i j hij hj => ?_⟩
    · simp only [dif_pos hi]
      rw [List.getElem?_eq_getElem (f ⟨i, hi⟩).isLt, List.getElem?_eq_getElem hi]
      have := hf ⟨i, hi⟩
      simp only [List.get_eq_getElem] at this
      rw [this]
    · simp only [dif_pos hj, dif_pos (lt_trans hij hj)]
      exact f.strictMono (show (⟨i, _⟩ : Fin X.length) < ⟨j, hj⟩ from hij)
  · rintro ⟨f, hf⟩
    have hlt : ∀ i : Fin X.length, f i < W.length := fun i => emb_lt hf i.isLt
    refine ⟨OrderEmbedding.ofStrictMono (fun i => ⟨f i, hlt i⟩) fun i j hij => hf.2 i j hij j.isLt,
      fun i => ?_⟩
    have := hf.1 i i.isLt
    rw [List.getElem?_eq_getElem (hlt i), List.getElem?_eq_getElem i.isLt] at this
    simp only [List.get_eq_getElem, OrderEmbedding.coe_ofStrictMono]
    exact (Option.some.inj this).symm

/-! ### Leftmost and rightmost embeddings -/

section Extremal

variable {X W : List ℕ}

/-- The leftmost embedding, as a pointwise infimum. -/
noncomputable def lmost (X W : List ℕ) (i : ℕ) : ℕ := sInf {j | ∃ f, Emb X W f ∧ f i = j}

/-- The rightmost embedding, as a pointwise supremum. -/
noncomputable def rmost (X W : List ℕ) (i : ℕ) : ℕ := sSup {j | ∃ f, Emb X W f ∧ f i = j}

theorem lmost_spec (h : X <+ W) (i : ℕ) : ∃ f, Emb X W f ∧ f i = lmost X W i := by
  obtain ⟨f, hf⟩ := sublist_iff_emb.mp h
  exact Nat.sInf_mem (s := {j | ∃ g, Emb X W g ∧ g i = j}) ⟨f i, f, hf, rfl⟩

theorem lmost_le {f : ℕ → ℕ} (hf : Emb X W f) (i : ℕ) : lmost X W i ≤ f i :=
  Nat.sInf_le ⟨f, hf, rfl⟩

theorem bdd_emb (i : ℕ) (hi : i < X.length) : BddAbove {j | ∃ f, Emb X W f ∧ f i = j} :=
  ⟨W.length, fun _ ⟨f, hf, he⟩ => he ▸ (emb_lt hf hi).le⟩

theorem rmost_spec (h : X <+ W) (i : ℕ) (hi : i < X.length) :
    ∃ f, Emb X W f ∧ f i = rmost X W i := by
  obtain ⟨f, hf⟩ := sublist_iff_emb.mp h
  exact Nat.sSup_mem (s := {j | ∃ g, Emb X W g ∧ g i = j}) ⟨f i, f, hf, rfl⟩ (bdd_emb i hi)

theorem le_rmost {f : ℕ → ℕ} (hf : Emb X W f) (i : ℕ) (hi : i < X.length) : f i ≤ rmost X W i :=
  le_csSup (bdd_emb i hi) ⟨f, hf, rfl⟩

theorem lmost_leftmost (h : X <+ W) : Leftmost X W (lmost X W) := by
  refine ⟨⟨fun i hi => ?_, fun i j hij hj => ?_⟩, fun i hi j hj hW => ?_⟩
  · obtain ⟨f, hf, he⟩ := lmost_spec h i
    rw [← he]; exact hf.1 i hi
  · obtain ⟨f, hf, he⟩ := lmost_spec h j
    rw [← he]
    exact lt_of_le_of_lt (lmost_le hf i) (hf.2 i j hij hj)
  · by_contra hno
    push Not at hno
    obtain ⟨f, hf, he⟩ := lmost_spec h i
    -- replace the image of `i` by `j`
    let g : ℕ → ℕ := fun k => if k < i then lmost X W k else if k = i then j else f k
    have hg : Emb X W g := by
      refine ⟨fun k hk => ?_, fun k l hkl hl => ?_⟩
      · simp only [g]
        split_ifs with h1 h2
        · obtain ⟨f', hf', he'⟩ := lmost_spec h k
          rw [← he']; exact hf'.1 k hk
        · subst h2; exact hW
        · exact hf.1 k hk
      · simp only [g]
        have hfi : lmost X W i < f l ∨ l ≤ i := by
          rcases Nat.lt_or_ge i l with h' | h'
          · exact Or.inl (he ▸ hf.2 i l h' hl)
          · exact Or.inr h'
        by_cases h1 : k < i
        · rw [if_pos h1]
          by_cases h2 : l < i
          · rw [if_pos h2]
            obtain ⟨f', hf', he'⟩ := lmost_spec h l
            rw [← he']
            exact lt_of_le_of_lt (lmost_le hf' k) (hf'.2 k l hkl hl)
          · rw [if_neg h2]
            by_cases h3 : l = i
            · rw [if_pos h3]; exact hno k h1
            · rw [if_neg h3]
              rcases hfi with hfi | hfi
              · exact lt_trans (hno k h1) (lt_trans hj hfi)
              · omega
        · rw [if_neg h1, if_neg (show ¬ l < i by omega)]
          by_cases h3 : k = i
          · rw [if_pos h3, if_neg (show ¬ l = i by omega)]
            rcases hfi with hfi | hfi
            · exact lt_trans hj hfi
            · omega
          · rw [if_neg h3, if_neg (show ¬ l = i by omega)]
            exact hf.2 k l hkl hl
    have := lmost_le hg i
    simp only [g, lt_irrefl, if_false, if_true] at this
    omega

theorem rmost_rightmost (h : X <+ W) : Rightmost X W (rmost X W) := by
  refine ⟨⟨fun i hi => ?_, fun i j hij hj => ?_⟩, fun i hi j hj hW => ?_⟩
  · obtain ⟨f, hf, he⟩ := rmost_spec h i hi
    rw [← he]; exact hf.1 i hi
  · obtain ⟨f, hf, he⟩ := rmost_spec h i (by omega)
    rw [← he]
    exact lt_of_lt_of_le (hf.2 i j hij hj) (le_rmost hf j hj)
  · by_contra hno
    push Not at hno
    obtain ⟨f, hf, he⟩ := rmost_spec h i hi
    let g : ℕ → ℕ := fun k => if k < i then f k else if k = i then j else rmost X W k
    have hg : Emb X W g := by
      refine ⟨fun k hk => ?_, fun k l hkl hl => ?_⟩
      · simp only [g]
        split_ifs with h1 h2
        · exact hf.1 k hk
        · subst h2; exact hW
        · obtain ⟨f', hf', he'⟩ := rmost_spec h k hk
          rw [← he']; exact hf'.1 k hk
      · simp only [g]
        by_cases h1 : k < i
        · rw [if_pos h1]
          have hfk : f k < rmost X W i := he ▸ hf.2 k i h1 hi
          by_cases h2 : l < i
          · rw [if_pos h2]; exact hf.2 k l hkl hl
          · rw [if_neg h2]
            by_cases h3 : l = i
            · rw [if_pos h3]; exact lt_trans hfk hj
            · rw [if_neg h3]
              exact lt_trans hfk (lt_trans hj (hno l (by omega) hl))
        · rw [if_neg h1, if_neg (show ¬ l < i by omega)]
          by_cases h3 : k = i
          · rw [if_pos h3, if_neg (show ¬ l = i by omega)]
            exact hno l (by omega) hl
          · rw [if_neg h3, if_neg (show ¬ l = i by omega)]
            obtain ⟨f', hf', he'⟩ := rmost_spec h k (by omega)
            rw [← he']
            exact lt_of_lt_of_le (hf'.2 k l hkl hl) (le_rmost hf' l hl)
    have := le_rmost hg i hi
    simp only [g, lt_irrefl, if_false, if_true] at this
    omega

/-- The leftmost embedding is below any embedding of a prefix. -/
theorem leftmost_le_prefix {lf : ℕ → ℕ} (hl : Leftmost X W lf) {k : ℕ} (hk : k ≤ X.length)
    {g : ℕ → ℕ} (hg1 : ∀ i < k, W[g i]? = X[i]?) (hg2 : ∀ i j, i < j → j < k → g i < g j) :
    ∀ i < k, lf i ≤ g i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    by_contra hlt
    push Not at hlt
    obtain ⟨i', hi', hle⟩ := hl.2 i (by omega) (g i) hlt (hg1 i hi)
    have := ih i' hi' (by omega)
    have := hg2 i' i hi' hi
    omega

/-- The rightmost embedding is above any embedding of a suffix. -/
theorem rightmost_ge_suffix {rt : ℕ → ℕ} (hr : Rightmost X W rt) {k : ℕ} {g : ℕ → ℕ}
    (hg1 : ∀ i, k ≤ i → i < X.length → W[g i]? = X[i]?)
    (hg2 : ∀ i j, k ≤ i → i < j → j < X.length → g i < g j) :
    ∀ i, k ≤ i → i < X.length → g i ≤ rt i := by
  intro i
  induction h : X.length - i using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    intro hki hi
    by_contra hlt
    push Not at hlt
    obtain ⟨i', hii', hi', hle⟩ := hr.2 i hi (g i) hlt (hg1 i hki hi)
    have := ih (X.length - i') (by omega) i' rfl (by omega) hi'
    have := hg2 i i' hki hii' hi'
    omega

end Extremal

/-! ### Insertion windows -/

section Window

variable {X W : List ℕ}

theorem ins_get_lt {g : ℕ} (hg : g ≤ X.length) (a : ℕ) {i : ℕ} (hi : i < g) :
    (X.take g ++ a :: X.drop g)[i]? = X[i]? := by
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hi]

theorem ins_get_eq {g : ℕ} (hg : g ≤ X.length) (a : ℕ) :
    (X.take g ++ a :: X.drop g)[g]? = some a := by
  rw [List.getElem?_append_right (by simp)]
  simp [Nat.min_eq_left hg]

theorem ins_get_gt {g : ℕ} (hg : g ≤ X.length) (a : ℕ) {i : ℕ} (hi : g ≤ i) :
    (X.take g ++ a :: X.drop g)[i + 1]? = X[i]? := by
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_take, Nat.min_eq_left hg]
  rw [show i + 1 - g = (i - g) + 1 by omega, List.getElem?_cons_succ, List.getElem?_drop]
  congr 1
  omega

theorem ins_length {g : ℕ} (hg : g ≤ X.length) (a : ℕ) :
    (X.take g ++ a :: X.drop g).length = X.length + 1 := by
  simp; omega

/-- **The window of an insertion.** -/
theorem insert_sublist_iff {lf rt : ℕ → ℕ} (hl : Leftmost X W lf) (hr : Rightmost X W rt)
    {g : ℕ} (hg : g ≤ X.length) (a : ℕ) :
    X.take g ++ a :: X.drop g <+ W ↔
      ∃ j, W[j]? = some a ∧ (∀ i < g, lf i < j) ∧ (g < X.length → j < rt g) := by
  rw [sublist_iff_emb]
  constructor
  · rintro ⟨h, hh⟩
    have hlen := ins_length hg a
    refine ⟨h g, ?_, fun i hi => ?_, fun hgX => ?_⟩
    · rw [hh.1 g (by omega), ins_get_eq hg a]
    · have := leftmost_le_prefix hl hg (g := h) (fun i hi => by
        rw [hh.1 i (by omega), ins_get_lt hg a hi]) (fun i j hij hj => hh.2 i j hij (by omega)) i hi
      exact lt_of_le_of_lt this (hh.2 i g hi (by omega))
    · have := rightmost_ge_suffix hr (k := g) (g := fun i => h (i + 1))
        (fun i hi1 hi2 => by rw [hh.1 (i + 1) (by omega), ins_get_gt hg a hi1])
        (fun i j hi hij hj => hh.2 (i + 1) (j + 1) (by omega) (by omega)) g le_rfl hgX
      exact lt_of_lt_of_le (hh.2 g (g + 1) (by omega) (by omega)) this
  · rintro ⟨j, hj, hlt, hrt⟩
    refine ⟨fun i => if i < g then lf i else if i = g then j else rt (i - 1), ?_, ?_⟩
    · intro i hi
      rw [ins_length hg a] at hi
      dsimp only
      split_ifs with h1 h2
      · rw [hl.1.1 i (by omega), ins_get_lt hg a h1]
      · subst h2; rw [hj, ins_get_eq hg a]
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        rw [ins_get_gt hg a (by omega), show i' + 1 - 1 = i' by omega]
        exact hr.1.1 i' (by omega)
    · intro i i' hii' hi'
      rw [ins_length hg a] at hi'
      have hrt_mono : ∀ k l, k ≤ l → l < X.length → rt k ≤ rt l := fun k l hkl hl' => by
        rcases Nat.lt_or_eq_of_le hkl with h | h
        · exact (hr.1.2 k l h hl').le
        · rw [h]
      dsimp only
      by_cases h1 : i < g
      · rw [if_pos h1]
        by_cases h2 : i' < g
        · rw [if_pos h2]; exact hl.1.2 i i' hii' (by omega)
        · rw [if_neg h2]
          by_cases h3 : i' = g
          · rw [if_pos h3]; exact hlt i h1
          · rw [if_neg h3]
            exact lt_trans (hlt i h1) (lt_of_lt_of_le (hrt (by omega)) (hrt_mono g (i' - 1)
              (by omega) (by omega)))
      · rw [if_neg h1, if_neg (show ¬ i' < g by omega), if_neg (show ¬ i' = g by omega)]
        by_cases h3 : i = g
        · rw [if_pos h3]
          exact lt_of_lt_of_le (hrt (by omega)) (hrt_mono g (i' - 1) (by omega) (by omega))
        · rw [if_neg h3]
          exact hr.1.2 (i - 1) (i' - 1) (by omega) (by omega)

end Window

/-! ### Maximality by windows -/

/-- **Maximality by windows**: a common subsequence `X` of `S`, with leftmost and
rightmost embeddings into every string of `S`, is maximal iff no symbol of a string
`W₀ ∈ S` occurs in the windows of every string of `S` at some gap. -/
theorem isMCS_iff_windows {S : Finset Str} {X W0 : Str} (hW0 : W0 ∈ S) (lf rt : Str → ℕ → ℕ)
    (hl : ∀ T ∈ S, Leftmost X T (lf T)) (hr : ∀ T ∈ S, Rightmost X T (rt T)) :
    IsMCS S X ↔ ∀ g ≤ X.length, ∀ j0 < W0.length, ∃ T ∈ S, ∀ j,
      ¬ (T[j]? = W0[j0]? ∧ (∀ i < g, lf T i < j) ∧ (g < X.length → j < rt T g)) := by
  have hcom : IsCommonSubseq S X := fun T hT => sublist_iff_emb.mpr ⟨_, (hl T hT).1⟩
  rw [isMCS_iff_insert]
  constructor
  · rintro ⟨-, hins⟩ g hg j0 hj0
    have := hins (X.take g) (X.drop g) W0[j0] (List.take_append_drop g X).symm
    simp only [IsCommonSubseq, IsSubseq, not_forall] at this
    obtain ⟨T, hT, hn⟩ := this
    refine ⟨T, hT, fun j hj => hn ((insert_sublist_iff (hl T hT) (hr T hT) hg _).mpr ⟨j, ?_⟩)⟩
    rw [hj.1, List.getElem?_eq_getElem hj0]
    exact ⟨rfl, hj.2⟩
  · intro hw
    refine ⟨hcom, fun P Q a hPQ hc => ?_⟩
    have hg : P.length ≤ X.length := by rw [hPQ]; simp
    have hP : P = X.take P.length := by rw [hPQ]; simp
    have hQ : Q = X.drop P.length := by rw [hPQ]; simp
    -- the symbol `a` occurs in `W₀`
    have haW0 : a ∈ W0 := (hc W0 hW0).subset (by simp)
    obtain ⟨j0, hj0, hj0a⟩ := List.mem_iff_getElem.mp haW0
    obtain ⟨T, hT, hno⟩ := hw P.length hg j0 hj0
    have hsub := hc T hT
    rw [hP, hQ] at hsub
    obtain ⟨j, hj, hj2⟩ := (insert_sublist_iff (hl T hT) (hr T hT) hg a).mp hsub
    exact hno j ⟨by rw [hj, List.getElem?_eq_getElem hj0, hj0a], hj2⟩

end AMProof
