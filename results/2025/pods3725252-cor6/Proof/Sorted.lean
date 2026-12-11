import Proof.Greedy

/-!
# Sorted enumerations, and greedy relations

A finite set `P` is enumerated in increasing order by a list (`exists_sorted`,
`sorted_unique`); predecessors and the first and last elements of `P` read off
it. `GreedyRel` is the first-order shape of "the relation `F` maps `P`, in
every string, along its leftmost embedding"; `greedyRel_iff` says it is that.
-/

namespace MCSProof

open List

section Sorted

variable {A : Type} {lt : A → A → Prop} (hlt : SLO lt)
include hlt

theorem exists_sorted_list [Finite A] (P : A → Prop) : ∃ l : List A, l.Pairwise lt ∧ ∀ x, x ∈ l ↔ P x := by
  classical
  let := Fintype.ofFinite A
  let l0 := (Finset.univ.filter P).toList
  let le : A → A → Bool := fun a b => decide (¬ lt b a)
  refine ⟨l0.mergeSort le, ?_, fun x => ?_⟩
  · have h1 := List.pairwise_mergeSort (le := le)
      (fun a b c hab hbc => by
        simp only [le, decide_eq_true_eq] at hab hbc ⊢
        intro hca
        rcases hlt.total b a with h | h | h
        · exact hab h
        · subst h; exact hbc hca
        · exact hbc (hlt.trans _ _ _ hca h))
      (fun a b => by
        simp only [le, Bool.or_eq_true, decide_eq_true_eq]
        by_contra h
        push Not at h
        exact hlt.asymm h.1 h.2) l0
    have h2 : (l0.mergeSort le).Nodup := (List.mergeSort_perm l0 le).nodup_iff.mpr
      (Finset.nodup_toList _)
    refine (h1.and h2).imp fun {a b} h => ?_
    obtain ⟨h1, h2⟩ := h
    simp only [le, decide_eq_true_eq] at h1
    rcases hlt.total a b with h | h | h
    · exact h
    · exact absurd h h2
    · exact absurd h h1
  · rw [(List.mergeSort_perm l0 le).mem_iff]
    simp [l0]

theorem sorted_unique {l l' : List A} (h : l.Pairwise lt) (h' : l'.Pairwise lt)
    (hm : ∀ x, x ∈ l ↔ x ∈ l') : l = l' := by
  have hs : ∀ {l l' : List A}, l.Pairwise lt → l'.Pairwise lt → (∀ x ∈ l, x ∈ l') → l <+ l' := by
    intro l l' h h' hm
    induction l generalizing l' with
    | nil => exact nil_sublist _
    | cons a l ih =>
      induction l' with
      | nil => exact absurd (hm a mem_cons_self) (not_mem_nil)
      | cons b l' ih' =>
        rw [pairwise_cons] at h h'
        by_cases hab : a = b
        · subst hab
          refine (ih h.2 h'.2 fun x hx => ?_).cons_cons a
          rcases mem_cons.mp (hm x (mem_cons_of_mem _ hx)) with rfl | hx'
          · exact absurd (h.1 x hx) (hlt.irrefl x)
          · exact hx'
        · have ha : a ∈ l' := (mem_cons.mp (hm a mem_cons_self)).resolve_left hab
          refine (ih' h'.2 fun x hx => ?_).cons b
          rcases mem_cons.mp (hm x hx) with rfl | hx'
          · exfalso
            rcases mem_cons.mp hx with rfl | hx''
            · exact hab rfl
            · exact hlt.asymm (h.1 _ hx'') (h'.1 _ ha)
          · exact hx'
  exact (hs h h' fun x hx => (hm x).mp hx).antisymm (hs h' h fun x hx => (hm x).mpr hx)

theorem lt_iff_index {l : List A} (h : l.Pairwise lt) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) : lt l[i] l[j] ↔ i < j := by
  constructor
  · intro hl
    rcases Nat.lt_trichotomy i j with hij | rfl | hij
    · exact hij
    · exact absurd hl (hlt.irrefl _)
    · exact absurd (pairwise_iff_getElem.mp h j i hj hi hij) fun h2 => hlt.asymm hl h2
  · exact fun hij => pairwise_iff_getElem.mp h i j hi hj hij

theorem nodup_of_pairwise {l : List A} (h : l.Pairwise lt) : l.Nodup :=
  h.imp fun {a b} hab (e : a = b) => by subst e; exact hlt.irrefl a hab

end Sorted

/-! ### Predecessors in a sorted enumeration -/

section Pred

variable {A : Type} (lt : A → A → Prop) (P : A → Prop)

/-- `p'` is the predecessor of `p` in `P`. -/
def PredR (p' p : A) : Prop := P p' ∧ lt p' p ∧ ∀ r, P r → lt p' r → ¬ lt r p

/-- `p` is the first element of `P`. -/
def FirstR (p : A) : Prop := ∀ r, P r → ¬ lt r p

/-- `p` is the last element of `P`. -/
def LastR (p : A) : Prop := P p ∧ ∀ r, P r → ¬ lt p r

variable {lt P} (hlt : SLO lt) {pl : List A} (hpl : pl.Pairwise lt) (hmem : ∀ x, x ∈ pl ↔ P x)
include hlt hpl hmem

theorem predR_getElem (i : ℕ) (hi : i < pl.length) (h0 : 0 < i) :
    PredR lt P (pl[i - 1]'(by omega)) pl[i] := by
  refine ⟨(hmem _).mp (getElem_mem _), (lt_iff_index hlt hpl _ _).mpr (by omega), fun r hr h1 h2 => ?_⟩
  obtain ⟨j, hj, rfl⟩ := getElem_of_mem ((hmem r).mpr hr)
  rw [lt_iff_index hlt hpl] at h1 h2
  omega

theorem eq_of_predR {i : ℕ} (hi : i < pl.length) {p' : A} (h : PredR lt P p' pl[i]) :
    ∃ h0 : 0 < i, p' = pl[i - 1]'(by omega) := by
  obtain ⟨hp, h1, h2⟩ := h
  obtain ⟨j, hj, rfl⟩ := getElem_of_mem ((hmem p').mpr hp)
  rw [lt_iff_index hlt hpl] at h1
  refine ⟨by omega, ?_⟩
  by_contra hne
  have hji : j < i - 1 := by
    rcases Nat.lt_or_ge j (i - 1) with h | h
    · exact h
    · exact absurd (by congr 1; omega) hne
  exact h2 pl[i - 1] ((hmem _).mp (getElem_mem _)) ((lt_iff_index hlt hpl _ _).mpr hji)
    ((lt_iff_index hlt hpl _ _).mpr (by omega))

theorem firstR_getElem (h : 0 < pl.length) : FirstR lt P pl[0] := by
  intro r hr h1
  obtain ⟨j, hj, rfl⟩ := getElem_of_mem ((hmem r).mpr hr)
  rw [lt_iff_index hlt hpl] at h1
  omega

theorem eq_zero_of_firstR {i : ℕ} (hi : i < pl.length) (h : FirstR lt P pl[i]) : i = 0 := by
  by_contra hne
  exact h pl[0] ((hmem _).mp (getElem_mem _)) ((lt_iff_index hlt hpl _ _).mpr (by omega))

theorem lastR_getElem (h : 0 < pl.length) : LastR lt P (pl[pl.length - 1]'(by omega)) := by
  refine ⟨(hmem _).mp (getElem_mem _), fun r hr h1 => ?_⟩
  obtain ⟨j, hj, rfl⟩ := getElem_of_mem ((hmem r).mpr hr)
  rw [lt_iff_index hlt hpl] at h1
  omega

theorem eq_of_lastR {p' : A} (h : LastR lt P p') :
    ∃ h0 : 0 < pl.length, p' = pl[pl.length - 1]'(by omega) := by
  obtain ⟨hp, h1⟩ := h
  obtain ⟨j, hj, rfl⟩ := getElem_of_mem ((hmem p').mpr hp)
  refine ⟨by omega, ?_⟩
  by_contra hne
  have hj' : j < pl.length - 1 := by
    rcases Nat.lt_or_ge j (pl.length - 1) with h | h
    · exact h
    · exact absurd (by congr 1; omega) hne
  exact h1 (pl[pl.length - 1]'(by omega)) ((hmem _).mp (getElem_mem _))
    ((lt_iff_index hlt hpl hj (by omega)).mpr hj')

end Pred

/-! ### Greedy relations -/

section GreedyRel

variable {A : Type} (lt : A → A → Prop) (IB : A → A → Prop) (Dl : A → Prop) (ltr : A → Bool)
  (P : A → Prop) (F : A → A → Prop)

/-- The first-order shape of a relation mapping `P` along the leftmost embedding of
its letters in every string. -/
def GreedyRel : Prop :=
  (∀ p q, F p q → P p ∧ ltr q = ltr p ∧ ∃ s, IB s q) ∧
  (∀ p s, P p → Dl s → ∃ q, IB s q ∧ F p q) ∧
  (∀ p s q q', IB s q → IB s q' → F p q → F p q' → q = q') ∧
  (∀ p s q, P p → IB s q → F p q →
    (FirstR lt P p → ∀ r, IB s r → lt r q → ltr r ≠ ltr p) ∧
    (∀ p' q', PredR lt P p' p → IB s q' → F p' q' →
      lt q' q ∧ ∀ r, IB s r → lt q' r → lt r q → ltr r ≠ ltr p))

variable {lt IB Dl ltr P F} (hlt : SLO lt) {pl : List A} (hpl : pl.Pairwise lt)
  (hmem : ∀ x, x ∈ pl ↔ P x) (hIB : ∀ s q, IB s q → Dl s)
include hlt hpl hmem hIB

/-- **A greedy relation is given, in each string, by the leftmost embedding.** -/
theorem greedyRel_iff : GreedyRel lt IB Dl ltr P F ↔
    (∀ p q, F p q → P p ∧ ltr q = ltr p ∧ ∃ s, IB s q) ∧
    ∀ s, Dl s → ∃ f : A → A, IsLG lt (IB s) ltr (pl.map f) (pl.map ltr) ∧
      ∀ p q, IB s q → (F p q ↔ P p ∧ q = f p) := by
  constructor
  · rintro ⟨h0, h2, h3, h4⟩
    refine ⟨h0, fun s hs => ?_⟩
    classical
    let f : A → A := fun p => if h : ∃ q, IB s q ∧ F p q then h.choose else p
    have hf : ∀ p, P p → IB s (f p) ∧ F p (f p) := by
      intro p hp
      have h := h2 p s hp hs
      simp only [f, dif_pos h]
      exact h.choose_spec
    have hagree : ∀ p q, IB s q → (F p q ↔ P p ∧ q = f p) := by
      intro p q hq
      constructor
      · intro hF
        have hp := (h0 p q hF).1
        exact ⟨hp, h3 p s q (f p) hq (hf p hp).1 hF (hf p hp).2⟩
      · rintro ⟨hp, rfl⟩
        exact (hf p hp).2
    refine ⟨f, ⟨by rw [map_map]; exact map_congr_left fun p hp =>
        (h0 p (f p) (hf p ((hmem p).mp hp)).2).2.1, fun i hi => ?_⟩, hagree⟩
    simp only [length_map] at hi
    simp only [getElem_map]
    have hp : P pl[i] := (hmem _).mp (getElem_mem _)
    have hfp := hf _ hp
    have hlet : ltr (f pl[i]) = ltr pl[i] := (h0 _ _ hfp.2).2.1
    obtain ⟨g1, g2⟩ := h4 pl[i] s (f pl[i]) hp hfp.1 hfp.2
    refine ⟨hfp.1, fun h0' => ?_, fun r hr hbelow hr' => ?_⟩
    · have hp' : P pl[i - 1] := (hmem _).mp (getElem_mem _)
      exact (g2 _ _ (predR_getElem hlt hpl hmem i hi h0') (hf _ hp').1 (hf _ hp').2).1
    · rw [hlet]
      rcases Nat.eq_zero_or_pos i with hi0 | hi0
      · subst hi0
        exact g1 (firstR_getElem hlt hpl hmem hi) r hr hr'
      · have hp' : P pl[i - 1] := (hmem _).mp (getElem_mem _)
        exact (g2 _ _ (predR_getElem hlt hpl hmem i hi hi0) (hf _ hp').1 (hf _ hp').2).2 r hr
          (hbelow hi0) hr'
  · rintro ⟨h0, hblk⟩
    refine ⟨h0, fun p s hp hs => ?_, fun p s q q' hq hq' hF hF' => ?_, fun p s q hp hq hF => ?_⟩
    · obtain ⟨f, hf, hag⟩ := hblk s hs
      obtain ⟨i, hi, rfl⟩ := getElem_of_mem ((hmem p).mpr hp)
      have hb := (hf.2 i (by simpa using hi)).1
      simp only [getElem_map] at hb
      exact ⟨f pl[i], hb, (hag _ _ hb).mpr ⟨hp, rfl⟩⟩
    · obtain ⟨f, _, hag⟩ := hblk s (hIB s q hq)
      rw [((hag p q hq).mp hF).2, ((hag p q' hq').mp hF').2]
    · obtain ⟨f, hf, hag⟩ := hblk s (hIB s q hq)
      obtain ⟨-, rfl⟩ := (hag p q hq).mp hF
      obtain ⟨i, hi, rfl⟩ := getElem_of_mem ((hmem p).mpr hp)
      have hlg := hf.2 i (by simpa using hi)
      simp only [getElem_map] at hlg
      have hlet : ltr (f pl[i]) = ltr pl[i] := by
        have := congrArg (fun l => l[i]?) hf.1
        simp only [getElem?_map, getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at this
        exact this
      refine ⟨fun hfirst r hr hr' => ?_, fun p' q' hpred hq' hF' => ?_⟩
      · have hi0 := eq_zero_of_firstR hlt hpl hmem hi hfirst
        subst hi0
        rw [← hlet]
        exact hlg.2.2 r hr (fun h => absurd h (lt_irrefl 0)) hr'
      · obtain ⟨hi0, rfl⟩ := eq_of_predR hlt hpl hmem hi hpred
        obtain ⟨-, rfl⟩ := (hag _ q' hq').mp hF'
        refine ⟨hlg.2.1 hi0, fun r hr h1 h2 => ?_⟩
        rw [← hlet]
        exact hlg.2.2 r hr (fun _ => h1) h2

end GreedyRel

end MCSProof
