import Proof.Member4

/-!
# Completeness, part 1: the relations `D` and `E` exist
-/

namespace FCD

open Spec Problem

attribute [local instance] Classical.propDecidable

variable {l : List Token}

theorem sib_symm {p q : ℕ} (h : Sib l p q) : Sib l q p := by
  obtain ⟨m, hm, h1, h2, h3⟩ := h; exact ⟨m, hm, h2, h1, h3.symm⟩

theorem sib_trans {p q r : ℕ} (h : Sib l p q) (h' : Sib l q r) : Sib l p r := by
  obtain ⟨m, hm, h1, h2, h3⟩ := h
  obtain ⟨m', -, h1', h2', h3'⟩ := h'
  have := item_unique h2 h1'
  subst this
  exact ⟨m, hm, h1, h2', h3.trans h3'⟩

theorem sib_refl {p : ℕ} (h : IsItem l p) : Sib l p p := by
  obtain ⟨m, hm, h1⟩ := h; exact ⟨m, hm, h1, h1, rfl⟩

theorem sib_isItem {p q : ℕ} (h : Sib l p q) : IsItem l p ∧ IsItem l q := by
  obtain ⟨m, hm, h1, h2, -⟩ := h; exact ⟨⟨m, hm, h1⟩, ⟨m, hm, h2⟩⟩

/-- The siblings of a position, in increasing order. -/
noncomputable def sibOf (l : List Token) (p : ℕ) : List ℕ :=
  (List.range l.length).filter fun z => decide (Sib l z p)

theorem mem_sibOf {p z : ℕ} : z ∈ sibOf l p ↔ Sib l z p := by
  unfold sibOf
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨isItem_lt (sib_isItem h).1, h⟩⟩

theorem sibList_sibOf {p : ℕ} (hp : IsItem l p) : SibList l (sibOf l p) where
  ne := List.ne_nil_of_mem (mem_sibOf.mpr (sib_refl hp))
  sorted := List.Pairwise.filter _ List.pairwise_lt_range
  item z hz := (sib_isItem (mem_sibOf.mp hz)).1
  sib z hz p' := by
    rw [mem_sibOf]
    have hz' := mem_sibOf.mp hz
    exact ⟨fun h => sib_trans h hz', fun h => sib_trans h (sib_symm hz')⟩

theorem sibOf_eq {p z : ℕ} (h : Sib l z p) : sibOf l z = sibOf l p := by
  unfold sibOf
  congr 1
  funext y
  simp only [decide_eq_decide]
  exact ⟨fun h' => sib_trans h' h, fun h' => sib_trans h' (sib_symm h)⟩

/-- The canonical index correspondence. -/
def D0 (l : List Token) (p q : ℕ) : Prop :=
  IsItem l p ∧ IsItem l q ∧ (sibOf l p).idxOf p = (sibOf l q).idxOf q

theorem dok_D0 : DOK l (D0 l) := by
  intro p _ q _
  constructor
  · rintro ⟨hp, hq, hidx⟩
    refine ⟨hp, hq, ?_⟩
    have s1 := sibList_sibOf hp
    have s2 := sibList_sibOf hq
    have hpm := mem_sibOf.mpr (sib_refl hp)
    have hqm := mem_sibOf.mpr (sib_refl hq)
    obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hpm
    obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hqm
    have hn1 : (sibOf l p).Nodup := s1.sorted.imp ne_of_lt
    have hn2 : (sibOf l q).Nodup := s2.sorted.imp ne_of_lt
    have hpi : (sibOf l p).idxOf p = i := by
      have := List.Nodup.idxOf_getElem hn1 i hi; rwa [hie] at this
    have hqj : (sibOf l q).idxOf q = j := by
      have := List.Nodup.idxOf_getElem hn2 j hj; rwa [hje] at this
    rw [hpi, hqj] at hidx
    subst hidx
    rcases i with _ | i
    · left
      refine ⟨(s1.first_iff hpm).mpr ?_, (s2.first_iff hqm).mpr ?_⟩
      · rw [List.head_eq_getElem]; exact hie.symm
      · rw [List.head_eq_getElem]; exact hje.symm
    · right
      refine ⟨(sibOf l p)[i], isItem_lt (s1.item _ (List.getElem_mem _)), (sibOf l q)[i],
        isItem_lt (s2.item _ (List.getElem_mem _)), ?_, ?_, ?_⟩
      · have := (s1.prev_iff i hi _).mpr rfl; rwa [hie] at this
      · have := (s2.prev_iff i hj _).mpr rfl; rwa [hje] at this
      · have h1 : Sib l (sibOf l p)[i] p := mem_sibOf.mp (List.getElem_mem _)
        have h2 : Sib l (sibOf l q)[i] q := mem_sibOf.mp (List.getElem_mem _)
        refine ⟨(sib_isItem h1).1, (sib_isItem h2).1, ?_⟩
        rw [sibOf_eq h1, sibOf_eq h2, List.Nodup.idxOf_getElem hn1, List.Nodup.idxOf_getElem hn2]
  · rintro ⟨hp, hq, h⟩
    refine ⟨hp, hq, ?_⟩
    have s1 := sibList_sibOf hp
    have s2 := sibList_sibOf hq
    have hpm := mem_sibOf.mpr (sib_refl hp)
    have hqm := mem_sibOf.mpr (sib_refl hq)
    obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hpm
    obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hqm
    have hn1 : (sibOf l p).Nodup := s1.sorted.imp ne_of_lt
    have hn2 : (sibOf l q).Nodup := s2.sorted.imp ne_of_lt
    have hpi : (sibOf l p).idxOf p = i := by
      have := List.Nodup.idxOf_getElem hn1 i hi; rwa [hie] at this
    have hqj : (sibOf l q).idxOf q = j := by
      have := List.Nodup.idxOf_getElem hn2 j hj; rwa [hje] at this
    rw [hpi, hqj]
    rcases h with ⟨hf1, hf2⟩ | ⟨p', -, q', -, hp', hq', hD⟩
    · have e1 := (s1.first_iff hpm).mp hf1
      have e2 := (s2.first_iff hqm).mp hf2
      rw [List.head_eq_getElem] at e1 e2
      have h0 := List.Nodup.idxOf_getElem hn1 0 (List.length_pos_of_ne_nil s1.ne)
      have h0' := List.Nodup.idxOf_getElem hn2 0 (List.length_pos_of_ne_nil s2.ne)
      rw [← e1] at h0; rw [← e2] at h0'
      omega
    · rcases i with _ | i
      · rw [← hie] at hp'; exact absurd hp' (s1.no_prev_head p')
      rcases j with _ | j
      · rw [← hje] at hq'; exact absurd hq' (s2.no_prev_head q')
      rw [← hie, s1.prev_iff i hi] at hp'
      rw [← hje, s2.prev_iff j hj] at hq'
      subst hp' hq'
      obtain ⟨h1, h2, h3⟩ := hD
      have k1 : Sib l (sibOf l p)[i] p := mem_sibOf.mp (List.getElem_mem _)
      have k2 : Sib l (sibOf l q)[j] q := mem_sibOf.mp (List.getElem_mem _)
      rw [sibOf_eq k1, sibOf_eq k2, List.Nodup.idxOf_getElem hn1, List.Nodup.idxOf_getElem hn2] at h3
      omega

theorem D0_lt {p q : ℕ} (h : D0 l p q) : p < l.length ∧ q < l.length :=
  ⟨isItem_lt h.1, isItem_lt h.2.1⟩

/-- The canonical distance relation. -/
def E0 (l : List Token) (b x c y : ℕ) : Prop :=
  ∃ i k j m, k < (bnds l).length ∧ m < (bnds l).length ∧ i ≤ k ∧ j ≤ m ∧ k - i = m - j ∧
    b = bd l i ∧ x = bd l k ∧ c = bd l j ∧ y = bd l m

section WithGrammar

variable (hg : GrammarOK l) (hn : 0 < l.length)
include hg hn

theorem bd_lt {i : ℕ} (h : i < (bnds l).length) : bd l i < l.length := by
  rw [bd_eq h]; exact bnds_lt hg hn h

theorem bd_get' {x : ℕ} (h : Bd l x) : ∃ i, i < (bnds l).length ∧ x = bd l i := by
  obtain ⟨i, hi, rfl⟩ := bd_get hg hn h
  exact ⟨i, hi, (bd_eq hi).symm⟩

theorem bd_inj {i j : ℕ} (hi : i < (bnds l).length) (hj : j < (bnds l).length)
    (h : bd l i = bd l j) : i = j := by
  rw [bd_eq hi, bd_eq hj] at h; exact bnds_get_inj hg hn hi hj h

theorem E0_lt {b x c y : ℕ} (h : E0 l b x c y) :
    b < l.length ∧ x < l.length ∧ c < l.length ∧ y < l.length := by
  obtain ⟨i, k, j, m, hk, hm, hik, hjm, -, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨bd_lt hg hn (by omega), bd_lt hg hn hk, bd_lt hg hn (by omega), bd_lt hg hn hm⟩

theorem bd_Bd {i : ℕ} (h : i < (bnds l).length) : Bd l (bd l i) := by
  rw [bd_eq h]; exact (bd_iff hg hn).mpr (List.getElem_mem _)

theorem bSucc_bd' {i j : ℕ} (hi : i < (bnds l).length) (hj : j < (bnds l).length) :
    BSucc l (bd l i) (bd l j) ↔ j = i + 1 := by
  rw [bd_eq hi, bd_eq hj]; exact bSucc_get hg hn hi hj

theorem eok_E0 : EOK l (E0 l) := by
  intro b hb x hx c hc y hy
  constructor
  · rintro ⟨i, k, j, m, hk, hm, hik, hjm, he, rfl, rfl, rfl, rfl⟩
    refine ⟨bd_Bd hg hn (by omega), bd_Bd hg hn (by omega), ?_⟩
    rcases Nat.eq_or_lt_of_le hik with h | h
    · left
      subst h
      have : m = j := by omega
      subst this
      exact ⟨rfl, rfl⟩
    · right
      refine ⟨bd l (k - 1), bd_lt hg hn (by omega), bd l (m - 1), bd_lt hg hn (by omega),
        (bSucc_bd' hg hn (by omega) hk).mpr (by omega),
        (bSucc_bd' hg hn (by omega) hm).mpr (by omega),
        ⟨i, k - 1, j, m - 1, by omega, by omega, by omega, by omega, by omega, rfl, rfl, rfl, rfl⟩⟩
  · rintro ⟨hbb, hcc, (⟨rfl, rfl⟩ | ⟨x', -, y', -, h1, h2, h3⟩)⟩
    · obtain ⟨i, hi, rfl⟩ := bd_get' hg hn hbb
      obtain ⟨j, hj, rfl⟩ := bd_get' hg hn hcc
      exact ⟨i, i, j, j, hi, hj, le_rfl, le_rfl, by omega, rfl, rfl, rfl, rfl⟩
    · obtain ⟨i, k, j, m, hk, hm, hik, hjm, he, rfl, rfl, rfl, rfl⟩ := h3
      obtain ⟨k', hk', rfl⟩ := bd_get' hg hn (bSucc_bd h1).2
      obtain ⟨m', hm', rfl⟩ := bd_get' hg hn (bSucc_bd h2).2
      rw [bSucc_bd' hg hn hk hk'] at h1
      rw [bSucc_bd' hg hn hm hm'] at h2
      exact ⟨i, k', j, m', hk', hm', by omega, by omega, by omega, rfl, rfl, rfl, rfl⟩

end WithGrammar

end FCD
