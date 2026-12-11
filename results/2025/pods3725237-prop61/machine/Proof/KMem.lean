import Proof.KNFA

/-! # Valid histories are words of `K` -/

namespace Proof.Sys

open Problem

variable (S : Sys) (N : ℕ)

/-- The cells of a row starting at column `k`. -/
def addrRowFrom (k : ℕ) (r : List S.T) : List (S.T × List Bool) :=
  (r.zipIdx k).map fun p => (p.1, addrBits N p.2)

theorem addrRowFrom_append (k : ℕ) (l1 l2 : List S.T) :
    S.addrRowFrom N k (l1 ++ l2) = S.addrRowFrom N k l1 ++ S.addrRowFrom N (k + l1.length) l2 := by
  simp [addrRowFrom, List.zipIdx_append]

theorem addrRowFrom_cons (k : ℕ) (t : S.T) (l : List S.T) :
    S.addrRowFrom N k (t :: l) = (t, addrBits N k) :: S.addrRowFrom N (k + 1) l := by
  simp [addrRowFrom, List.zipIdx_cons]

theorem addrRowFrom_nil (k : ℕ) : S.addrRowFrom N k [] = [] := rfl

theorem map_fst_addrRowFrom (k : ℕ) (l : List S.T) : (S.addrRowFrom N k l).map Prod.fst = l := by
  induction l generalizing k with
  | nil => rfl
  | cons t l ih => rw [addrRowFrom_cons, List.map_cons, ih]

theorem mem_addrRowFrom {k : ℕ} {l : List S.T} {p : S.T × List Bool}
    (h : p ∈ S.addrRowFrom N k l) : p.1 ∈ l ∧ p.2.length = N := by
  simp only [addrRowFrom, List.mem_map] at h
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨(List.mem_zipIdx hq).2.2 ▸ List.getElem_mem _, by simp⟩

theorem addrRowFrom_ne_nil {k : ℕ} {l : List S.T} (h : l ≠ []) : S.addrRowFrom N k l ≠ [] := by
  obtain ⟨t, l, rfl⟩ := List.exists_cons_of_ne_nil h
  rw [addrRowFrom_cons]; simp

theorem histW_eq (rows : List (List S.T)) :
    S.histW N rows = S.preW (rows.map (S.addrRowFrom N 0)) := by
  simp only [histW, histToks, preW, List.flatMap_assoc, List.flatMap_map]
  congr 1
  funext r
  simp [rowToks, preRowW, addrRowFrom, tokW, List.flatMap_map]

theorem row_split (r : List S.T) (W : ℕ) (hW : 2 ≤ W) (hl : r.length = W)
    (h0 : r[0]? = some S.wall) (h1 : r[W - 1]? = some S.wall) :
    r = S.wall :: (r.drop 1).take (W - 2) ++ [S.wall] := by
  apply List.ext_getElem?
  intro i
  rcases Nat.lt_or_ge i W with hi | hi
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp [h0]
    · rcases Nat.lt_or_ge i (W - 1) with hi1 | hi1
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [List.cons_append, List.getElem?_cons_succ, List.getElem?_append_left (by simp; omega)]
        simp [List.getElem?_take, List.getElem?_drop, show j < W - 2 by omega, Nat.add_comm]
      · have : i = W - 1 := by omega
        subst this
        rw [h1, List.getElem?_append_right (by simp; omega)]
        simp only [List.length_cons, List.length_take, List.length_drop, hl]
        rw [show W - 1 - (min (W - 2) (W - 1) + 1) = 0 by omega]
        rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

theorem addr_split (r : List S.T) (hl : r.length = 2 ^ N) (hN : 1 ≤ N)
    (h0 : r[0]? = some S.wall) (h1 : r[2 ^ N - 1]? = some S.wall) :
    S.addrRowFrom N 0 r = (S.wall, List.replicate N false) ::
      S.addrRowFrom N 1 ((r.drop 1).take (2 ^ N - 2)) ++ [(S.wall, List.replicate N true)] := by
  have h2N : 2 ≤ 2 ^ N := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hN)
  conv_lhs => rw [S.row_split r (2 ^ N) h2N hl h0 h1]
  rw [List.cons_append, addrRowFrom_cons, addrRowFrom_append]
  simp only [addrBits_zero, List.length_take, List.length_drop, hl]
  rw [show 0 + 1 + min (2 ^ N - 2) (2 ^ N - 1) = 2 ^ N - 1 by omega]
  simp [addrRowFrom, addrBits_ones]

theorem mem_mid {r : List S.T} {t : S.T} (h : t ∈ (r.drop 1).take (2 ^ N - 2)) :
    ∃ c, 0 < c ∧ c < 2 ^ N - 1 ∧ r[c]? = some t := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 h
  refine ⟨i + 1, by omega, by simp at hi; omega, ?_⟩
  simp [List.getElem?_take, List.getElem?_drop, Nat.add_comm]

/-- The word of a valid history is a word of `K`. -/
theorem histW_mem_KNFA (M0 : ℕ) (p0 : S.T) (ps : List S.T) (rows : List (List S.T))
    (hN : 2 ≤ N) (hM : 2 ≤ M0) (hM' : M0 + ps.length + 3 ≤ 2 ^ N)
    (h : S.ValidHist N M0 (p0 :: ps) rows) :
    S.histW N rows ∈ (S.KNFA N M0 (S.codes (p0 :: ps))).lang 5 := by
  have h4 : 4 ≤ 2 ^ N := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hN)
  have hN1 : 1 ≤ N := by omega
  -- a row splits into its walls and its middle
  have hsplit : ∀ r ∈ rows, S.addrRowFrom N 0 r = (S.wall, List.replicate N false) ::
      S.addrRowFrom N 1 ((r.drop 1).take (2 ^ N - 2)) ++ [(S.wall, List.replicate N true)] :=
    fun r hr => S.addr_split N r (h.len r hr) hN1 (h.wall0 r hr) (h.wall1 r hr)
  have hmidok : ∀ r ∈ rows, ∀ p ∈ S.addrRowFrom N 1 ((r.drop 1).take (2 ^ N - 2)),
      p.1 ≠ S.wall ∧ p.2.length = N := by
    intro r hr p hp
    obtain ⟨h1, h2⟩ := S.mem_addrRowFrom N hp
    obtain ⟨c, hc0, hc1, hc⟩ := S.mem_mid N h1
    exact ⟨h.nonwall r hr c p.1 hc0 hc1 hc, h2⟩
  have hmidne : ∀ r ∈ rows, (r.drop 1).take (2 ^ N - 2) ≠ [] := by
    intro r hr hnil
    have := congrArg List.length hnil
    simp [h.len r hr] at this; omega
  have hrow : ∀ r ∈ rows, S.preRowW (S.addrRowFrom N 0 r) ∈ (S.rowNFA N).lang 5 := by
    intro r hr
    rw [mem_rowNFA, hsplit r hr]
    exact ⟨_, S.addrRowFrom_ne_nil N (hmidne r hr), hmidok r hr, rfl⟩
  -- the rows
  obtain ⟨r0, rest, rfl⟩ : ∃ r0 rest, rows = r0 :: rest := by
    cases rows with
    | nil => have := h.two; simp at this
    | cons r0 rest => exact ⟨r0, rest, rfl⟩
  have hr0 : r0 = S.initRow N M0 (p0 :: ps) := by
    have := h.init; simp at this; exact this
  obtain ⟨mids, rf, rfl⟩ : ∃ mids rf, rest = mids ++ [rf] := by
    have hne : rest ≠ [] := by intro h'; have := h.two; simp [h'] at this
    exact ⟨rest.dropLast, rest.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  rw [histW_eq]
  simp only [List.map_cons, List.map_append, List.map_singleton]
  -- the first row
  have hfirst : S.preRowW (S.addrRowFrom N 0 r0) ∈ (S.row0NFA N M0 (S.codes (p0 :: ps))).lang 5 := by
    rw [mem_row0NFA, hr0]
    set b := 2 ^ N - 1 - M0 - (p0 :: ps).length with hb
    have hb1 : 1 ≤ b := by simp [hb]; omega
    refine ⟨S.addrRowFrom N 1 (List.replicate (M0 - 1) S.tout),
      S.addrRowFrom N (M0 + 1 + ps.length) (List.replicate b S.tout),
      S.addrRowFrom N (M0 + 1) ps, S.addrRowFrom_ne_nil N (by simp; omega),
      S.addrRowFrom_ne_nil N (by simp; omega), ?_, ?_, S.map_fst_addrRowFrom N _ _,
      fun p hp => (S.mem_addrRowFrom N hp).2, ?_⟩
    · intro p hp
      obtain ⟨h1, h2⟩ := S.mem_addrRowFrom N hp
      exact ⟨List.eq_of_mem_replicate h1, h2⟩
    · intro p hp
      obtain ⟨h1, h2⟩ := S.mem_addrRowFrom N hp
      exact ⟨List.eq_of_mem_replicate h1, h2⟩
    · congr 1
      simp only [initRow, addrRowFrom_append, addrRowFrom_cons, addrRowFrom_nil,
        List.length_append, List.length_replicate, List.length_singleton, List.length_cons,
        List.length_nil, Nat.zero_add]
      have hb' : b = 2 ^ N - 1 - M0 - (ps.length + 1) := by simp [hb]
      rw [← hb', addrBits_zero, show 1 + (M0 - 1) = M0 by omega,
        show M0 + (ps.length + 1) = M0 + 1 + ps.length by omega,
        show M0 + 1 + ps.length + b = 2 ^ N - 1 by omega, addrBits_ones]
      simp
  -- the last row
  have hrfm : rf ∈ r0 :: (mids ++ [rf]) := by simp
  have hlast : S.preRowW (S.addrRowFrom N 0 rf) ∈ (S.rowfNFA N).lang 5 := by
    rw [mem_rowfNFA, hsplit rf hrfm]
    obtain ⟨pa, hpa, hacc⟩ := h.acc rf (by rw [← List.cons_append]; exact List.getLast?_concat)
    set m := (rf.drop 1).take (2 ^ N - 2) with hm
    have hm1 : m = pa :: m.drop 1 := by
      rw [List.drop_one]
      have : m[0]? = some pa := by
        rw [hm, List.getElem?_take, if_pos (by omega), List.getElem?_drop]; exact hpa
      cases hmm : m with
      | nil => rw [hmm] at this; cases this
      | cons x xs => rw [hmm] at this; simp at this; simp [this]
    have hlm : m.length = 2 ^ N - 2 := by simp [hm, h.len rf hrfm]; omega
    rw [hm1, addrRowFrom_cons]
    refine ⟨(pa, addrBits N 1), S.addrRowFrom N (1 + 1) (m.drop 1), hacc, ?_, by simp,
      S.addrRowFrom_ne_nil N (by intro h'; have := congrArg List.length h'; simp at this; omega),
      ?_, by simp⟩
    · exact h.nonwall rf hrfm 1 pa (by omega) (by omega) hpa
    · intro p hp
      apply hmidok rf hrfm p
      rw [← hm, hm1, addrRowFrom_cons]
      exact List.mem_cons_of_mem _ hp
  have h0 : [] ∉ (S.row0NFA N M0 (S.codes (p0 :: ps))).lang 5 :=
    nil_not_mem_concat _ _ (S.nil_not_mem_wall0NFA N)
  rw [KNFA, mem_union_lang]
  by_cases hmids : mids = []
  · subst hmids
    refine ⟨concat (S.row0NFA N M0 (S.codes (p0 :: ps))) (S.rowfNFA N), by simp, ?_⟩
    rw [mem_concat_lang _ _ h0]
    exact ⟨_, _, by simp [preW], hfirst, hlast⟩
  · refine ⟨concat (S.row0NFA N M0 (S.codes (p0 :: ps)))
      (concat (plus (S.rowNFA N)) (S.rowfNFA N)), by simp, ?_⟩
    rw [mem_concat_lang _ _ h0]
    refine ⟨_, S.preW (mids.map (S.addrRowFrom N 0)) ++ S.preRowW (S.addrRowFrom N 0 rf),
      by simp [preW], hfirst, ?_⟩
    rw [mem_concat_lang _ _ (nil_not_mem_plus _ (S.nil_not_mem_rowNFA N))]
    refine ⟨_, _, rfl, ?_, hlast⟩
    rw [mem_plus_lang _ (S.nil_not_mem_rowNFA N)]
    refine ⟨mids.map fun r => S.preRowW (S.addrRowFrom N 0 r), by simpa using hmids, ?_,
      by simp [preW, List.flatMap]; rfl⟩
    intro u hu
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hu
    exact hrow r (by simp [hr])

end Proof.Sys
