import Proof.Kernel2
import Proof.Core

/-!
# From positions to the product query

Under well-formedness, and for a family `c` of closes of positive examples covering all of
them, the position-level conditions `SafeN` and `HomN` express safety of the product query
and the existence of a homomorphism from it into a negative example.
-/

noncomputable section

namespace Proof

open Spec Classical

variable {w : List Letter}

theorem getD_tupCF {c p : ℕ} (hp : p ∈ blkT w c) : (tupCF w c).getD (bT w p) 0 = val w p := by
  rw [tupCF_eq, getD_map_blk (disj_T w)]
  have h : ∃ x ∈ blk (IsSep w) (IsClose w) c, bidx (IsSep w) (IsClose w) x = bT w p := ⟨p, hp, rfl⟩
  rw [dif_pos h]
  congr 1
  exact eq_of_bidx_eq (disj_T w) h.choose_spec.1 hp h.choose_spec.2

theorem exists_at_index {c i : ℕ} (hc : c ≤ w.length) (hi : i < len w c) :
    ∃ p : Fin w.length, (p : ℕ) ∈ blkT w c ∧ bT w p = i := by
  rw [len, tupCF_eq, List.length_map] at hi
  obtain ⟨p, hp, e⟩ := (exists_mem_blk_bidx (disj_T w)).mp hi
  exact ⟨⟨p, by have := (mem_blk.mp hp).1; omega⟩, hp, e⟩

theorem lt_len_of_mem {c p : ℕ} (hp : p ∈ blkT w c) : bT w p < len w c := by
  rw [len, tupCF_eq, List.length_map]
  exact (getElem_blk_bidx (disj_T w) hp).1

theorem isSep_of_mem {c p : ℕ} (hp : p ∈ blkT w c) : IsSep w p := (mem_blk.mp hp).2.1

theorem lt_of_inBody {a : ℕ} (ha : InBody w a) : a < w.length := by
  obtain ⟨r, hr, -, -, h⟩ := ha; have := (mem_blk.mp h).1; omega

section Reps

variable {m : ℕ} (c : Fin m → Fin w.length)

/-- The positive examples listed by `c`. -/
def psOf : List Problem.DataExample := List.ofFn fun j => exm w (c j)

theorem psOf_snd : (psOf c).map Prod.snd = List.ofFn fun j => tupCF w (c j) := by
  simp [psOf, List.map_ofFn, Function.comp_def, exm]

theorem col_fam (l : List ℕ) (p : Fin (m + 1) → Fin w.length) (i : ℕ)
    (hl : l.getD i 0 = val w (p 0))
    (hj : ∀ j : Fin m, (tupCF w (c j)).getD i 0 = val w (p j.succ)) :
    Proof.col (l :: (psOf c).map Prod.snd) i = List.ofFn fun j => val w (p j) := by
  rw [psOf_snd, col_ofFn, List.ofFn_succ, hl]
  congr 1
  exact List.ofFn_inj.mpr (funext hj)

theorem col_facts (a : ℕ) (f : Fin m → Fin w.length) (r : Fin (m + 1) → Fin w.length)
    (h0 : (r 0 : ℕ) ∈ blkT w a)
    (hj : ∀ j : Fin m, (r j.succ : ℕ) ∈ blkT w (f j) ∧ AlignT w (r 0) (r j.succ)) :
    Proof.col ((factAt w a).2 :: (List.ofFn fun j => factAt w (f j)).map Prod.snd) (bT w (r 0)) =
      List.ofFn fun j => val w (r j) := by
  rw [List.map_ofFn, col_ofFn, List.ofFn_succ]
  simp only [factAt, Function.comp_apply]
  rw [getD_tupCF h0]
  congr 1
  apply List.ofFn_inj.mpr
  funext j
  rw [(hj j).2.2.2, getD_tupCF (hj j).1]

end Reps

/-- The setting of the bridge: well-formedness and a covering family of positive closes. -/
structure Setting (w : List Letter) {m : ℕ} (c : Fin m → Fin w.length) : Prop where
  wf : (inp w).WellFormed
  pos : ∀ j, PosClose w (c j)
  cover : ∀ c' : Fin w.length, PosClose w c' → ∃ j, exm w c' = exm w (c j)

variable {m : ℕ} {c : Fin m → Fin w.length}

theorem Setting.mem_ps (hS : Setting w c) (e : Problem.DataExample) :
    e ∈ psOf c ↔ e ∈ (inp w).pos := by
  rw [inp_pos, mem_pos_iff, psOf, List.mem_ofFn]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨c j, (c j).2, hS.pos j, rfl⟩
  · rintro ⟨c', hc', h1, rfl⟩
    obtain ⟨j, e⟩ := hS.cover ⟨c', hc'⟩ h1
    exact ⟨j, e.symm⟩

/-- The arity of the query. -/
abbrev kk (w : List Letter) : ℕ := (inp w).query.head.length

theorem Setting.len_pos (hS : Setting w c) (j : Fin m) : len w (c j) = kk w := by
  have := hS.wf.2.2 (exm w (c j)) (Finset.mem_union_left _ ((hS.mem_ps _).mp
    (by rw [psOf, List.mem_ofFn]; exact ⟨j, rfl⟩)))
  exact this

theorem len_neg (hwf : (inp w).WellFormed) {cn : ℕ} (hcn : cn < w.length) (h : NegClose w cn) :
    len w cn = kk w :=
  hwf.2.2 (exm w cn) (Finset.mem_union_right _ (by rw [inp_neg, mem_neg_iff]; exact ⟨cn, hcn, h, rfl⟩))

theorem head_eq {h : ℕ} (hh : HeadClose w h) (hlt : h < w.length) :
    (inp w).query.head = tupCF w h := by
  rw [inp_query]
  rcases headCF_cases w with ⟨h', -, hh', he⟩ | ⟨hno, -⟩
  · rw [he, headClose_unique w hh hh']
  · exact absurd hh (hno h hlt)

theorem exists_head (hk : 0 < kk w) : ∃ h : Fin w.length, HeadClose w h := by
  rcases headCF_cases w with ⟨h', hlt, hh', -⟩ | ⟨-, he⟩
  · exact ⟨⟨h', hlt⟩, hh'⟩
  · rw [kk, inp_query] at hk; simp [he] at hk

/-- Aligned entries of the head and of the positive examples at an index. -/
theorem exists_head_fam (hS : Setting w c) {i : ℕ} (hi : i < kk w) :
    ∃ (h : Fin w.length) (p : Fin (m + 1) → Fin w.length), HeadClose w h ∧
      (p 0 : ℕ) ∈ blkT w h ∧ bT w (p 0) = i ∧
      ∀ j : Fin m, (p j.succ : ℕ) ∈ blkT w (c j) ∧ AlignT w (p 0) (p j.succ) := by
  obtain ⟨h, hh⟩ := exists_head (by omega : 0 < kk w)
  have hk : len w h = kk w := by rw [len, ← head_eq hh h.2]
  obtain ⟨p0, hp0, e0⟩ := exists_at_index (le_of_lt h.2) (hk ▸ hi)
  have hj : ∀ j : Fin m, ∃ p : Fin w.length, (p : ℕ) ∈ blkT w (c j) ∧ bT w p = i := fun j =>
    exists_at_index (le_of_lt (c j).2) ((hS.len_pos j).symm ▸ hi)
  choose pj hpj using hj
  refine ⟨h, Fin.cases p0 pj, hh, by simpa using hp0, by simpa using e0, fun j => ?_⟩
  simp only [Fin.cases_succ, Fin.cases_zero]
  exact ⟨(hpj j).1, isSep_of_mem hp0, isSep_of_mem (hpj j).1, by rw [e0, (hpj j).2]⟩

theorem col_head (hS : Setting w c) {h : Fin w.length} (hh : HeadClose w h)
    {p : Fin (m + 1) → Fin w.length} (hp0 : (p 0 : ℕ) ∈ blkT w h)
    (hp : ∀ j : Fin m, (p j.succ : ℕ) ∈ blkT w (c j) ∧ AlignT w (p 0) (p j.succ)) :
    Proof.col ((inp w).query.head :: (psOf c).map Prod.snd) (bT w (p 0)) =
      List.ofFn fun j => val w (p j) := by
  apply col_fam
  · rw [head_eq hh h.2, getD_tupCF hp0]
  · intro j
    rw [(hp j).2.2.2, getD_tupCF (hp j).1]

/-- Facts of the database of a close, as positions. -/
theorem exists_fact_pos {cc : ℕ} {f : Problem.Fact} (hf : f ∈ (exm w cc).1) (hcc : cc ≤ w.length) :
    ∃ g : Fin w.length, (g : ℕ) ∈ blkF w cc ∧ factAt w g = f := by
  obtain ⟨g, hg, rfl⟩ := (mem_db_iff w cc f).mp hf
  exact ⟨⟨g, by have := (mem_blk.mp hg).1; omega⟩, hg, rfl⟩

/-! ### Safety -/

theorem safeN_iff (hS : Setting w c) :
    SafeN w c ↔ SafeQ (qstar (inp w).query (psOf c)) := by
  rw [safeQ_qstar_iff]
  constructor
  · intro H i hi
    obtain ⟨h, p, hh, hp0, e0, hp⟩ := exists_head_fam hS hi
    obtain ⟨a, f, r, ha, hf, hr0, hr, hv⟩ := H h p ⟨hh, hp0, hp⟩
    refine ⟨factAt w a, ?_, List.ofFn fun j => factAt w (f j), ?_, bT w (r 0), ?_, ?_⟩
    · rw [inp_query, mem_body_iff]; exact ⟨a, ha, rfl⟩
    · rw [psOf, match_ofFn]
      refine ⟨fun j => factAt w (f j), rfl, fun j => ⟨?_, (hf j).1.2, (hf j).2⟩⟩
      exact (mem_db_iff w _ _).mpr ⟨f j, (hf j).1.1, rfl⟩
    · exact lt_len_of_mem hr0
    · rw [col_facts a f r hr0 hr, ← e0, col_head hS hh hp0 hp]
      exact List.ofFn_inj.mpr (funext hv)
  · rintro H h p ⟨hh, hp0, hp⟩
    have hi : bT w (p 0) < kk w := by
      rw [kk, head_eq hh h.2]; exact lt_len_of_mem hp0
    obtain ⟨α, hα, fs, hfs, t, ht, he⟩ := H _ hi
    rw [inp_query, mem_body_iff] at hα
    obtain ⟨a, ha, rfl⟩ := hα
    rw [psOf, match_ofFn] at hfs
    obtain ⟨F, rfl, hF⟩ := hfs
    have hfpos : ∀ j, ∃ g : Fin w.length, (g : ℕ) ∈ blkF w (c j) ∧ factAt w g = F j :=
      fun j => exists_fact_pos (hF j).1 (le_of_lt (c j).2)
    choose f hf1 hf2 using hfpos
    have hFf : F = fun j => factAt w (f j) := funext fun j => (hf2 j).symm
    subst hFf
    have hal : a < w.length := lt_of_inBody ha
    obtain ⟨r0, hr0, e0⟩ := exists_at_index (le_of_lt hal) (by simpa [factAt, len] using ht)
    have hrj : ∀ j, ∃ r : Fin w.length, (r : ℕ) ∈ blkT w (f j) ∧ bT w r = t := fun j =>
      exists_at_index (le_of_lt (f j).2) (by
        have := (hF j).2.2; simp only [factAt] at this; rw [len, this]; simpa [factAt] using ht)
    choose rj hrj using hrj
    let r : Fin (m + 1) → Fin w.length := Fin.cases r0 rj
    have hr : ∀ j : Fin m, (r j.succ : ℕ) ∈ blkT w (f j) ∧ AlignT w (r 0) (r j.succ) := by
      intro j
      simp only [r, Fin.cases_succ, Fin.cases_zero]
      exact ⟨(hrj j).1, isSep_of_mem hr0, isSep_of_mem (hrj j).1, by rw [e0, (hrj j).2]⟩
    refine ⟨⟨a, hal⟩, f, r, ha, fun j => ⟨⟨hf1 j, (hF j).2.1⟩, (hF j).2.2⟩,
      by simpa [r] using hr0, hr, ?_⟩
    have := col_facts a f r (by simpa [r] using hr0) hr
    have e0' : bT w (r 0) = t := by simpa [r] using e0
    rw [e0', he, col_head hS hh hp0 hp] at this
    intro j
    exact (congrFun (List.ofFn_inj.mp this) j).symm

/-! ### Homomorphisms -/

theorem homN_iff (hS : Setting w c) {cn : Fin w.length} (hcn : NegClose w cn) :
    (∃ Hr, HomN w Hr c cn) ↔ Problem.Answers (qstar (inp w).query (psOf c)) (exm w cn).1
      (exm w cn).2 := by
  rw [answers_qstar_iff]
  have hlen : (exm w cn).2.length = kk w := len_neg hS.wf cn.2 hcn
  constructor
  · rintro ⟨Hr, ⟨H1, H2⟩, H3⟩
    -- the value of the image of a tuple of values
    let H : List ℕ → ℕ := fun l =>
      if h : ∃ su : (Fin (m + 1) → Fin w.length) × Fin w.length,
          Hr (Fin.snoc su.1 su.2) ∧ (List.ofFn fun j => val w (su.1 j)) = l
      then val w h.choose.2 else 0
    have hH : ∀ (s : Fin (m + 1) → Fin w.length) (u : Fin w.length), Hr (Fin.snoc s u) →
        H (List.ofFn fun j => val w (s j)) = val w u := by
      intro s u hsu
      have h : ∃ su : (Fin (m + 1) → Fin w.length) × Fin w.length,
          Hr (Fin.snoc su.1 su.2) ∧ (List.ofFn fun j => val w (su.1 j)) =
            List.ofFn fun j => val w (s j) := ⟨(s, u), hsu, rfl⟩
      simp only [H, dif_pos h]
      obtain ⟨h1, h2⟩ := h.choose_spec
      exact H1 _ _ _ _ ⟨⟨h1, hsu⟩, fun j => congrFun (List.ofFn_inj.mp h2) j⟩
    have hImg : ∀ (r : Fin (m + 1) → Fin w.length) (u : ℕ), ImgN w Hr r u →
        H (List.ofFn fun j => val w (r j)) = val w u := by
      rintro r u ⟨⟨u', hu'⟩, h2⟩
      rw [hH r u' hu', h2 u' hu']
    refine ⟨hlen, H, fun i hi => ?_, fun α hα fs hfs => ?_⟩
    · obtain ⟨h, p, hh, hp0, e0, hp⟩ := exists_head_fam hS hi
      have hlc : len w cn = kk w := hlen
      obtain ⟨a', ha', ea⟩ := exists_at_index (le_of_lt cn.2) (by rw [hlc]; exact hi)
      have := hImg p a' (H3 h p a' ⟨⟨⟨⟨hh, hp0⟩, hp⟩, ha'⟩,
        isSep_of_mem hp0, isSep_of_mem ha', by rw [e0, ea]⟩)
      rw [← e0, col_head hS hh hp0 hp, this, e0, exm, ← ea, getD_tupCF ha']
    · rw [inp_query, mem_body_iff] at hα
      obtain ⟨a, ha, rfl⟩ := hα
      rw [psOf, match_ofFn] at hfs
      obtain ⟨F, rfl, hF⟩ := hfs
      have hfpos : ∀ j, ∃ g : Fin w.length, (g : ℕ) ∈ blkF w (c j) ∧ factAt w g = F j :=
        fun j => exists_fact_pos (hF j).1 (le_of_lt (c j).2)
      choose f hf1 hf2 using hfpos
      have hFf : F = fun j => factAt w (f j) := funext fun j => (hf2 j).symm
      subst hFf
      have hal : a < w.length := lt_of_inBody ha
      obtain ⟨g, ⟨⟨hg1, hg2⟩, hg3⟩, hg⟩ := H2 ⟨a, hal⟩ f
        ⟨ha, fun j => ⟨⟨hf1 j, (hF j).2.1⟩, (hF j).2.2⟩⟩
      rw [exm, List.mem_toFinset, factsCF_eq]
      refine List.mem_map.mpr ⟨g, hg1, ?_⟩
      simp only [factAt] at hg2 hg3 ⊢
      refine Prod.ext hg2 ?_
      apply List.ext_getElem
      · simpa using hg3
      · intro t h1 h2
        simp only [List.getElem_map, List.getElem_range]
        obtain ⟨u, hu, eu⟩ := exists_at_index (le_of_lt g.2) (by simpa [len] using h1)
        obtain ⟨r0, hr0, e0⟩ := exists_at_index (le_of_lt hal) (by simpa [len] using h2)
        have hrj : ∀ j, ∃ r : Fin w.length, (r : ℕ) ∈ blkT w (f j) ∧ bT w r = t := fun j =>
          exists_at_index (le_of_lt (f j).2) (by
            have := (hF j).2.2; simp only [factAt] at this; rw [len, this]; simpa using h2)
        choose rj hrj using hrj
        let r : Fin (m + 1) → Fin w.length := Fin.cases r0 rj
        have hr : ∀ j : Fin m, (r j.succ : ℕ) ∈ blkT w (f j) ∧ AlignT w (r 0) (r j.succ) := by
          intro j
          simp only [r, Fin.cases_succ, Fin.cases_zero]
          exact ⟨(hrj j).1, isSep_of_mem hr0, isSep_of_mem (hrj j).1, by rw [e0, (hrj j).2]⟩
        have hr0' : (r 0 : ℕ) ∈ blkT w a := by simpa [r] using hr0
        have e0' : bT w (r 0) = t := by simpa [r] using e0
        have himg := hImg r u (hg r u ⟨⟨⟨hr0', hr⟩, hu⟩, isSep_of_mem hr0', isSep_of_mem hu,
          by rw [e0', eu]⟩)
        have hc := col_facts a f r hr0' hr
        rw [e0'] at hc
        simp only [factAt] at hc
        rw [hc, himg, ← List.getD_eq_getElem _ 0, ← eu, getD_tupCF hu]
  · rintro ⟨-, H, Hh, Hb⟩
    refine ⟨fun x => val w (x (Fin.last _)) = H (List.ofFn fun j => val w (x j.castSucc)),
      ⟨?_, ?_⟩, ?_⟩
    · rintro s u s' u' ⟨⟨h1, h2⟩, h3⟩
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at h1 h2
      rw [h1, h2]
      congr 1
      exact List.ofFn_inj.mpr (funext h3)
    · rintro a f ⟨ha, hf⟩
      have hal : a.val < w.length := a.2
      have hmem := Hb (factAt w a) (by rw [inp_query, mem_body_iff]; exact ⟨a, ha, rfl⟩)
        (List.ofFn fun j => factAt w (f j)) (by
          rw [psOf, match_ofFn]
          refine ⟨fun j => factAt w (f j), rfl, fun j => ⟨?_, (hf j).1.2, (hf j).2⟩⟩
          exact (mem_db_iff w _ _).mpr ⟨f j, (hf j).1.1, rfl⟩)
      obtain ⟨g, hg, hge⟩ := exists_fact_pos hmem (le_of_lt cn.2)
      simp only [factAt] at hge
      have hg2 := congrArg Prod.fst hge
      have hg3 := congrArg Prod.snd hge
      simp only at hg2 hg3
      refine ⟨g, ⟨⟨hg, hg2⟩, by simp [len, hg3]⟩, ?_⟩
      rintro r u ⟨⟨⟨hr0, hr⟩, hu⟩, -, -, he⟩
      have hc := col_facts a f r hr0 hr
      have key : val w u = H (List.ofFn fun j => val w (r j)) := by
        rw [← hc, ← getD_tupCF hu, ← he, hg3]
        rw [List.getD_eq_getElem _ 0 (by simpa [len] using lt_len_of_mem hr0)]
        simp [factAt]
      refine ⟨⟨u, by simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact key⟩, fun u' hu' => ?_⟩
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at hu'
      rw [hu', key]
    · rintro h p a' ⟨⟨⟨⟨hh, hp0⟩, hp⟩, ha'⟩, -, -, he⟩
      have hi : bT w (p 0) < kk w := by rw [kk, head_eq hh h.2]; exact lt_len_of_mem hp0
      have key : val w a' = H (List.ofFn fun j => val w (p j)) := by
        rw [← col_head hS hh hp0 hp, Hh _ hi, he, exm, getD_tupCF ha']
      refine ⟨⟨a', by simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact key⟩, fun u' hu' => ?_⟩
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at hu'
      rw [hu', key]

end Proof

end
