import Proof.HardWf
import Proof.HardSem

/-!
# Hardness: the decoded database of the interpreted structure
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace PGQ.Hard

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

variable {A : Type} [Language.stGraph.Structure A] [LinearOrder A] {a₀ : A}
  (h0 : ∀ a : A, a₀ ≤ a)

theorem cols_length (τ : HTag) : (cols τ).length ≤ 4 := by
  cases τ <;> simp [cols]

section Ranks

variable [Fintype (HB A)]
include h0

theorem rk_PCe : ∀ (n : ℕ) (j : Fin 6), j.1 = n → rk (PCe h0 j) = n
  | 0, j, hj => by
    rw [rk_eq_zero_iff]
    intro b hb
    rw [lt_iff] at hb
    rcases hb with ⟨i, j', h1, h2, h⟩ | ⟨i, h1, h2⟩ | ⟨h1, h2, -⟩
    · simp only [tg_PCe, HTag.pc.injEq] at h2
      subst h2
      have : i.1 < j.1 := h
      omega
    · simp at h2
    · simp at h2
  | n + 1, j, hj => by
    have hF := wfFacts_HB h0
    rw [rk_eq_succ_iff hF]
    refine ⟨PCe h0 ⟨n, by omega⟩, ?_, rk_PCe n _ rfl, fun c hc => ?_⟩
    · rw [lt_iff]
      exact Or.inl ⟨_, _, rfl, rfl, by show n < j.1; omega⟩
    · rw [lt_iff] at hc
      rcases hc with ⟨i, j', h1, h2, h⟩ | ⟨i, h1, h2⟩ | ⟨h1, h2, -⟩
      · simp only [tg_PCe, HTag.pc.injEq] at h2
        subst h2
        have hi : i.1 < n + 1 := by have : i.1 < j.1 := h; omega
        rcases Nat.lt_or_ge i.1 n with h' | h'
        · have hlt : i < (⟨n, by omega⟩ : Fin 6) := Fin.lt_def.mpr h'
          exact Or.inr ((lt_iff _ _).mpr (Or.inl ⟨i, ⟨n, by omega⟩, h1, rfl, hlt⟩))
        · have : i = ⟨n, by omega⟩ := Fin.ext (by simp; omega)
          rw [this] at h1
          exact Or.inl (eq_of_const h0 h1 (by simp [h1, dom]) (by simp [h1, dom]))
      · simp at h2
      · simp at h2

theorem rk_pc (p : HB A) (j : Fin 6) (hp : tg p = .pc j) : rk p = j := by
  have : p = PCe h0 j := eq_of_const h0 hp (by simp [hp, dom]) (by simp [hp, dom])
  rw [this, rk_PCe h0 j.1 j rfl]

theorem pc_of_entry {t p v : HB A} (h : Entry t p v) :
    ∃ j : Fin 6, tg p = .pc j ∧ j.1 < (cols (tg t)).length := by
  rw [entry_iff] at h
  obtain ⟨j, hp, oc, hl, -⟩ := h
  exact ⟨j, hp, (List.getElem?_eq_some_iff.mp hl).1⟩


/-- The values of the columns of a tuple element. -/
noncomputable def colVals (t : HB A) : Fin (cols (tg t)).length → HB A :=
  fun j => colE h0 t ((cols (tg t))[j.1]).1 ((cols (tg t))[j.1]).2

open Classical in
theorem readList_tuple (t : HB A) :
    readList (rbA (HB A)) (fun p v => decide (Entry t p v)) =
      (cols (tg t)).map (fun c => vl (colE h0 t c.1 c.2)) := by
  have hF := wfFacts_HB h0
  have hl : ∀ j : Fin (cols (tg t)).length, j.1 < 6 := fun j => by
    have := cols_length (tg t); omega
  have hv : AllVal (colVals h0 t) := fun j => by
    have hE := entry_colE h0 t ⟨j.1, hl j⟩ (List.getElem?_eq_getElem j.2)
    exact (hF.entry_sort _ _ _ hE).2.2
  have key := (readList_eq_iff hF (listRel_entry hF t) (colVals h0 t) hv).mpr ⟨fun j => ?_, ?_⟩
  · rw [key]
    apply List.ext_getElem (by simp)
    intro j h1 h2
    simp [colVals]
  · refine ⟨PCe h0 ⟨j.1, hl j⟩, by rw [isPos_iff]; rfl, rk_PCe h0 j.1 _ rfl, ?_⟩
    exact entry_colE h0 t ⟨j.1, hl j⟩ (List.getElem?_eq_getElem j.2)
  · rintro ⟨p, v, hp, he⟩
    obtain ⟨j, hj, hlt⟩ := pc_of_entry h0 he
    rw [rk_pc h0 p j hj] at hp
    omega

open Classical in
theorem mem_db (r : Fin 6) (l : List ℕ) : l ∈ (decodeStr (HB A)).db.getD r ∅ ↔
    ∃ t : HB A, relIdx (tg t) = some r ∧ (cols (tg t)).map (fun c => vl (colE h0 t c.1 c.2)) = l := by
  have hF := wfFacts_HB h0
  rw [mem_db_iff hF]
  constructor
  · rintro ⟨t, p, hin, -, hr, hl⟩
    obtain ⟨j, hp, hj⟩ := (inRel_iff t p).mp hin
    rw [rk_pc h0 p j hp] at hr
    have : j = r := Fin.ext hr
    subst this
    exact ⟨t, hj, (readList_tuple h0 t).symm.trans hl⟩
  · rintro ⟨t, hr, hl⟩
    refine ⟨t, PCe h0 r, (inRel_iff _ _).mpr ⟨r, rfl, hr⟩, (isRel_iff _).mpr ⟨r, rfl⟩,
      rk_PCe h0 r.1 r rfl, (readList_tuple h0 t).trans hl⟩

open Classical in
theorem vl_VMe : vl (VMe h0) = 0 := by
  rw [vl_eq]
  refine Finset.sum_eq_zero fun p hp => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, bit_iff, tg_VMe] at hp
  simp at hp

open Classical in
theorem vl_VLe : vl (VLe h0) = 1 := by
  rw [vl_eq]
  have : (Finset.univ.filter fun p => Bit (VLe h0) p) = {PCe h0 0} := by
    ext p
    rw [Finset.mem_filter, Finset.mem_singleton, bit_iff]
    constructor
    · rintro ⟨-, h⟩
      have hp : tg p = .pc 0 := by
        rcases h with ⟨h, -⟩ | ⟨-, h⟩
        · exact absurd h (by simp)
        · exact h
      exact eq_of_const h0 hp (by simp [hp, dom]) (by simp [hp, dom])
    · rintro rfl; exact ⟨Finset.mem_univ _, Or.inr ⟨rfl, rfl⟩⟩
  rw [this, Finset.sum_singleton, rk_PCe h0 0 0 rfl]
  rfl

/-- The number of a vertex. -/
noncomputable def ν (a : A) : ℕ := vl (VNe h0 a)

theorem ν_inj : Function.Injective (ν h0 (A := A)) := fun a b h => by
  have hF := wfFacts_HB h0
  have := vl_inj hF ((isVal_iff _).mpr rfl) ((isVal_iff _).mpr rfl) h
  have := congrArg (fun x => cd x 0) this
  simpa using this

theorem ν_ne (a : A) : ν h0 a ≠ 0 := fun h => by
  have hF := wfFacts_HB h0
  have := vl_inj hF ((isVal_iff (VNe h0 a)).mpr rfl) ((isVal_iff (VMe h0)).mpr rfl)
    (h.trans (vl_VMe h0).symm)
  have := congrArg tg this
  simp at this

/-- The view of the graph. -/
noncomputable def theView : View := gView (ν h0) SGEdge SGSource SGTarget

theorem mem_db' (r : Fin 6) (l : List ℕ) : l ∈ (decodeStr (HB A)).db.getD r ∅ ↔
    l ∈ ![(theView h0).N, (theView h0).E, (theView h0).src, (theView h0).tgt,
      (theView h0).lab, (theView h0).prop] r := by
  rw [mem_db h0]
  have hVM := vl_VMe h0
  have hVL := vl_VLe h0
  have e1 : ∀ t : HB A, HAtom.min 1 ∈ dom (tg t) → cd t 1 = a₀ := fun t h => cd_one h0 t h
  fin_cases r
  · simp only [theView, gView, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, hr, rfl⟩
      cases ht : tg t <;> simp_all [relIdx]
      exact ⟨cd t 0, by simp [cols, colE, ht, hVM, ν]⟩
    · rintro ⟨a, rfl⟩
      refine ⟨mkE .tn ![a, a₀] (by simp [dom, HAtom.Holds, h0]), rfl, ?_⟩
      change [vl (VNe h0 a), vl (VMe h0)] = _
      rw [hVM]; rfl
  · change _ ↔ l ∈ (theView h0).E
    simp only [theView, gView, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, hr, rfl⟩
      have ht : tg t = .te := by cases ht : tg t <;> simp_all [relIdx]
      have he : SGEdge (cd t 0) (cd t 1) := dom_atom (a := HAtom.edge 0 1) (by simp [ht, dom])
      refine ⟨cd t 0, cd t 1, he, ?_⟩
      rw [ht]; rfl
    · rintro ⟨a, b, he, rfl⟩
      refine ⟨mkE .te ![a, b] (by simp [dom, HAtom.Holds, he]), rfl, rfl⟩
  · change _ ↔ l ∈ (theView h0).src
    simp only [theView, gView, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, hr, rfl⟩
      have ht : tg t = .ts := by cases ht : tg t <;> simp_all [relIdx]
      have he : SGEdge (cd t 0) (cd t 1) := dom_atom (a := HAtom.edge 0 1) (by simp [ht, dom])
      refine ⟨cd t 0, cd t 1, he, ?_⟩
      rw [ht]
      change [vl (VNe h0 (cd t 0)), vl (VNe h0 (cd t 1)), vl (VNe h0 (cd t 0)), vl (VMe h0)] = _
      rw [hVM]; rfl
    · rintro ⟨a, b, he, rfl⟩
      refine ⟨mkE .ts ![a, b] (by simp [dom, HAtom.Holds, he]), rfl, ?_⟩
      change [vl (VNe h0 a), vl (VNe h0 b), vl (VNe h0 a), vl (VMe h0)] = _
      rw [hVM]; rfl
  · change _ ↔ l ∈ (theView h0).tgt
    simp only [theView, gView, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, hr, rfl⟩
      have ht : tg t = .tt := by cases ht : tg t <;> simp_all [relIdx]
      have he : SGEdge (cd t 0) (cd t 1) := dom_atom (a := HAtom.edge 0 1) (by simp [ht, dom])
      refine ⟨cd t 0, cd t 1, he, ?_⟩
      rw [ht]
      change [vl (VNe h0 (cd t 0)), vl (VNe h0 (cd t 1)), vl (VNe h0 (cd t 1)), vl (VMe h0)] = _
      rw [hVM]; rfl
    · rintro ⟨a, b, he, rfl⟩
      refine ⟨mkE .tt ![a, b] (by simp [dom, HAtom.Holds, he]), rfl, ?_⟩
      change [vl (VNe h0 a), vl (VNe h0 b), vl (VNe h0 b), vl (VMe h0)] = _
      rw [hVM]; rfl
  · change _ ↔ l ∈ (theView h0).lab
    simp only [theView, gView, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, hr, rfl⟩
      have ht : tg t = .tl0 ∨ tg t = .tl1 := by cases ht : tg t <;> simp_all [relIdx]
      rcases ht with ht | ht
      · have hs : SGSource (cd t 0) := dom_atom (a := HAtom.src 0) (by simp [ht, dom])
        refine Or.inl ⟨cd t 0, hs, ?_⟩
        rw [ht]
        change [vl (VNe h0 (cd t 0)), vl (VMe h0), vl (VMe h0)] = _
        rw [hVM]; rfl
      · have hs : SGTarget (cd t 0) := dom_atom (a := HAtom.tgt 0) (by simp [ht, dom])
        refine Or.inr ⟨cd t 0, hs, ?_⟩
        rw [ht]
        change [vl (VNe h0 (cd t 0)), vl (VMe h0), vl (VLe h0)] = _
        rw [hVM, hVL]; rfl
    · rintro (⟨a, hs, rfl⟩ | ⟨a, hs, rfl⟩)
      · refine ⟨mkE .tl0 ![a, a₀] (by simp [dom, HAtom.Holds, hs, h0]), rfl, ?_⟩
        change [vl (VNe h0 a), vl (VMe h0), vl (VMe h0)] = _
        rw [hVM]; rfl
      · refine ⟨mkE .tl1 ![a, a₀] (by simp [dom, HAtom.Holds, hs, h0]), rfl, ?_⟩
        change [vl (VNe h0 a), vl (VMe h0), vl (VLe h0)] = _
        rw [hVM, hVL]; rfl
  · change _ ↔ l ∈ (theView h0).prop
    simp only [theView, gView, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro t hr
    cases ht : tg t <;> simp_all [relIdx]

end Ranks

theorem col0 (τ : HTag) (h : isTupTag τ = true) : (cols τ)[0]? = some (.vn, some 0) := by
  cases τ <;> simp_all [cols, isTupTag]

theorem col1 (τ : HTag) (h : isTupTag τ = true) (hm : HAtom.min 1 ∉ dom τ) :
    (cols τ)[1]? = some (.vn, some 1) := by
  cases τ <;> simp_all [cols, isTupTag, dom]

section Dist

include h0

theorem tg_colE {τ tv : HTag} {oc : Option (Fin 2)} (h : (tv, oc) ∈ cols τ) (t : HB A) :
    tg (colE h0 t tv oc) = tv := by
  obtain ⟨-, hs⟩ := mem_cols h
  rcases hs with ⟨rfl, -⟩ | ⟨rfl | rfl, -⟩ <;> rfl

theorem hdist_HB (t u : HB A) (ht : IsTup t) (hu : IsTup u) (hin : ∀ p, InRel t p ↔ InRel u p)
    (hent : ∀ p v, Entry t p v ↔ Entry u p v) : t = u := by
  have hcol : ∀ (j : Fin 6) tv oc, (cols (tg t))[j.1]? = some (tv, oc) →
      ∃ oc', (cols (tg u))[j.1]? = some (tv, oc') ∧
        ∀ c, oc' = some c → cd u c = cd (colE h0 t tv oc) 0 := by
    intro j tv oc h
    have e := (hent _ _).mp (entry_colE h0 t j h)
    rw [entry_iff] at e
    obtain ⟨j', hj', oc', hl, hc⟩ := e
    simp only [tg_PCe, HTag.pc.injEq] at hj'
    subst hj'
    rw [tg_colE h0 (List.mem_of_getElem? h)] at hl
    exact ⟨oc', hl, hc⟩
  rw [isTup_iff] at ht hu
  have hrel : relIdx (tg t) = relIdx (tg u) := by
    obtain ⟨j, hj⟩ : ∃ j, relIdx (tg t) = some j := by
      cases h : tg t <;> simp_all [isTupTag, relIdx]
    have := (hin (PCe h0 j)).mp ((inRel_iff _ _).mpr ⟨j, rfl, hj⟩)
    obtain ⟨j', hj', hr⟩ := (inRel_iff _ _).mp this
    simp only [tg_PCe, HTag.pc.injEq] at hj'
    rw [hj, hr, hj']
  have htu : tg t = tg u := by
    cases h1 : tg t <;> cases h2 : tg u <;> simp_all [isTupTag, relIdx]
    · obtain ⟨oc', hl, -⟩ := hcol 2 .vm none (by simp [h1, cols])
      simp [h2, cols] at hl
    · obtain ⟨oc', hl, -⟩ := hcol 2 .vl none (by simp [h1, cols])
      simp [h2, cols] at hl
  have hc0 : cd t 0 = cd u 0 := by
    have h : (cols (tg t))[(0 : Fin 6).1]? = some (.vn, some 0) := col0 _ ht
    obtain ⟨oc', hl, hc⟩ := hcol 0 .vn (some 0) h
    rw [← htu, h] at hl
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hl
    rw [hc 0 hl.symm]
    rfl
  have hc1 : cd t 1 = cd u 1 := by
    by_cases hm : HAtom.min 1 ∈ dom (tg t)
    · exact (cd_one h0 t hm).trans (cd_one h0 u (htu ▸ hm)).symm
    · have h : (cols (tg t))[(1 : Fin 6).1]? = some (.vn, some 1) := col1 _ ht hm
      obtain ⟨oc', hl, hc⟩ := hcol 1 .vn (some 1) h
      rw [← htu, h] at hl
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hl
      rw [hc 1 hl.symm]
      rfl
  exact ext2 htu hc0 hc1

end Dist

end PGQ.Hard
