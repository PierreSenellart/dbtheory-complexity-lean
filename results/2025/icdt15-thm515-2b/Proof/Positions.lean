import Proof.Parse
import Proof.Tokens

/-!
# The instance described by a word, position by position
-/

namespace Spec

open Problem

variable (w : List Sym)

/-- The token positions after `p`. -/
def sfx (p : ℕ) : List ℕ := (tokPos w).filter fun x => decide (p < x)

/-- The numbers directly following the token at `p`. -/
def numsAfter (p : ℕ) : List ℕ := leadNums ((sfx w p).map (tokAt w))

/-- The atoms following the token at `p`, up to the next marker. -/
def atomsAfter (p : ℕ) : List Atom := leadAtoms ((sfx w p).map (tokAt w))

/-- The example of the marker at `m`. -/
def exAt (m : ℕ) : DataExample := ⟨(atomsAfter w m).toFinset, numsAfter w m⟩

/-- The query of the query marker at `m`. -/
def qAt (m : ℕ) : CQ := ⟨numsAfter w m, atomsAfter w m⟩

/-- Position `r` carries a marker. -/
def IsMarkL (r : ℕ) : Prop :=
  w[r]? = some .query ∨ w[r]? = some .pos ∨ w[r]? = some .neg

/-- `u` is a number token of the list directly following the token at `p`. -/
def NumAfter (p u : ℕ) : Prop :=
  p < u ∧ w[u]? = some .endNum ∧ ∀ r, p < r → r < u → tokAtP w r = true → w[r]? = some .endNum

/-- `r` is a relation token after `m`, with no marker in between. -/
def RelIn (m r : ℕ) : Prop :=
  m < r ∧ w[r]? = some .endRel ∧ ∀ r', m < r' → r' < r → ¬ IsMarkL w r'

/-- The index of the number token `u` in the list following `p`. -/
def ixAfter (p u : ℕ) : ℕ := ((sfx w p).filter fun x => decide (x < u)).length

theorem sfx_sorted (p : ℕ) : (sfx w p).Pairwise (· < ·) := (tokPos_sorted w).filter _

theorem mem_sfx (p r : ℕ) : r ∈ sfx w p ↔ p < r ∧ tokAtP w r = true := by
  simp [sfx, List.mem_filter, mem_tokPos, and_comm]

theorem tokAtP_of_letter {r : ℕ} {c : Sym} (h : w[r]? = some c) (hc : c.isDig = false) :
    tokAtP w r = true := by
  simp [tokAtP, h, hc]

theorem tokAt_isNum {r : ℕ} (hr : tokAtP w r = true) :
    (tokAt w r).isNum = true ↔ w[r]? = some .endNum := by
  unfold tokAtP at hr
  unfold tokAt
  cases h : w[r]? with
  | none => simp [h] at hr
  | some c => cases c <;> simp_all [Tok.isNum, Sym.isDig]

theorem tokAt_isMark {r : ℕ} (hr : tokAtP w r = true) :
    (tokAt w r).isMark = true ↔ IsMarkL w r := by
  unfold tokAtP at hr
  unfold tokAt IsMarkL
  cases h : w[r]? with
  | none => simp [h] at hr
  | some c => cases c <;> simp_all [Tok.isMark, Sym.isDig]

theorem tokAt_eq_rel {r : ℕ} (R : ℕ) :
    tokAt w r = .rel R ↔ w[r]? = some .endRel ∧ runVal w r = R := by
  unfold tokAt
  cases h : w[r]? with
  | none => simp
  | some c => cases c <;> simp

theorem tokAt_eq_marker {r : ℕ} (hr : tokAtP w r = true) (mk : Sym)
    (hmk : mk = .query ∨ mk = .pos ∨ mk = .neg) :
    tokAt w r = (match mk with | .pos => .pos | .neg => .neg | _ => .query) ↔
      w[r]? = some mk := by
  unfold tokAtP at hr
  unfold tokAt
  rcases hmk with rfl | rfl | rfl <;>
  cases h : w[r]? with
  | none => simp [h] at hr
  | some c => cases c <;> simp_all [Sym.isDig]

theorem numsAfter_getElem? (p j v : ℕ) :
    (numsAfter w p)[j]? = some v ↔ ∃ u, NumAfter w p u ∧ ixAfter w p u = j ∧ runVal w u = v := by
  rw [numsAfter, leadNums_map, getElem?_takeWhile_map _ (sfx_sorted w p)]
  constructor
  · rintro ⟨u, hu, h1, h2, h3⟩
    have hu' := (mem_sfx w p u).mp hu
    have hnum := (tokAt_isNum w hu'.2).mp (h1 u hu le_rfl)
    refine ⟨u, ⟨hu'.1, hnum, fun r hpr hru hr => ?_⟩, h2, ?_⟩
    · exact (tokAt_isNum w hr).mp (h1 r ((mem_sfx w p r).mpr ⟨hpr, hr⟩) hru.le)
    · rw [← h3]
      unfold tokAt
      simp [hnum, Tok.val]
  · rintro ⟨u, ⟨hpu, hnum, hr⟩, h2, h3⟩
    have hu : tokAtP w u = true := tokAtP_of_letter w hnum rfl
    refine ⟨u, (mem_sfx w p u).mpr ⟨hpu, hu⟩, fun r hr' hru => ?_, h2, ?_⟩
    · have hr'' := (mem_sfx w p r).mp hr'
      rcases hru.lt_or_eq with hru | rfl
      · exact (tokAt_isNum w hr''.2).mpr (hr r hr''.1 hru hr''.2)
      · exact (tokAt_isNum w hu).mpr hnum
    · rw [← h3]
      unfold tokAt
      simp [hnum, Tok.val]

theorem sfx_filter {p r : ℕ} (hpr : p < r) :
    (sfx w p).filter (fun x => decide (r < x)) = sfx w r := by
  unfold sfx
  rw [List.filter_filter]
  congr 1
  funext x
  by_cases h : r < x
  · simp [h, hpr.trans h]
  · simp [h]

theorem mem_atomsAfter (p : ℕ) (α : Atom) :
    α ∈ atomsAfter w p ↔ ∃ r, RelIn w p r ∧ runVal w r = α.rel ∧ α.args = numsAfter w r := by
  rw [atomsAfter, mem_leadAtoms_map _ _ (sfx_sorted w p)]
  constructor
  · rintro ⟨r, hr, h1, h2, h3⟩
    have hr' := (mem_sfx w p r).mp hr
    obtain ⟨hl, hv⟩ := (tokAt_eq_rel w α.rel).mp h1
    refine ⟨r, ⟨hr'.1, hl, fun r' h1' h2' hm => ?_⟩, hv, ?_⟩
    · have ht : tokAtP w r' = true := by
        rcases hm with h | h | h <;> exact tokAtP_of_letter w h rfl
      have := h2 r' ((mem_sfx w p r').mpr ⟨h1', ht⟩) h2'
      rw [(tokAt_isMark w ht).mpr hm] at this
      exact Bool.noConfusion this
    · rw [h3, numsAfter, sfx_filter w hr'.1]
  · rintro ⟨r, ⟨hpr, hl, hm⟩, hv, ha⟩
    refine ⟨r, (mem_sfx w p r).mpr ⟨hpr, tokAtP_of_letter w hl rfl⟩,
      (tokAt_eq_rel w α.rel).mpr ⟨hl, hv⟩, fun r' hr' hrr => ?_, ?_⟩
    · have hr'' := (mem_sfx w p r').mp hr'
      by_contra h
      exact hm r' hr''.1 hrr ((tokAt_isMark w hr''.2).mp (Bool.not_eq_false _ ▸ h))
    · rw [ha, numsAfter, sfx_filter w hpr]

theorem parse_eq : parse w = ⟨(qry ((tokPos w).map (tokAt w))).getD ⟨[], []⟩,
    (exs .pos ((tokPos w).map (tokAt w))).toFinset, (exs .neg ((tokPos w).map (tokAt w))).toFinset⟩ := by
  rw [parse, tokenize_eq, parseToks_eq]

theorem mem_parse_pos (e : DataExample) :
    e ∈ (parse w).pos ↔ ∃ m, w[m]? = some .pos ∧ e = exAt w m := by
  rw [parse_eq]
  simp only [List.mem_toFinset]
  rw [mem_exs_map _ _ _ (tokPos_sorted w)]
  constructor
  · rintro ⟨r, hr, h1, rfl⟩
    have hr' := (mem_tokPos w r).mp hr
    exact ⟨r, (tokAt_eq_marker w hr' .pos (by simp)).mp h1, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    have hm' := tokAtP_of_letter w hm rfl
    exact ⟨m, (mem_tokPos w m).mpr hm', (tokAt_eq_marker w hm' .pos (by simp)).mpr hm, rfl⟩

theorem mem_parse_neg (e : DataExample) :
    e ∈ (parse w).neg ↔ ∃ m, w[m]? = some .neg ∧ e = exAt w m := by
  rw [parse_eq]
  simp only [List.mem_toFinset]
  rw [mem_exs_map _ _ _ (tokPos_sorted w)]
  constructor
  · rintro ⟨r, hr, h1, rfl⟩
    have hr' := (mem_tokPos w r).mp hr
    exact ⟨r, (tokAt_eq_marker w hr' .neg (by simp)).mp h1, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    have hm' := tokAtP_of_letter w hm rfl
    exact ⟨m, (mem_tokPos w m).mpr hm', (tokAt_eq_marker w hm' .neg (by simp)).mpr hm, rfl⟩

theorem tokAt_eq_query_iff {r : ℕ} (hr : r ∈ tokPos w) : tokAt w r = .query ↔ w[r]? = some .query :=
  tokAt_eq_marker w ((mem_tokPos w r).mp hr) .query (by simp)

theorem parse_query_none (h : ∀ m : ℕ, w[m]? ≠ some .query) : (parse w).query = (⟨[], []⟩ : CQ) := by
  rw [parse_eq]
  simp only
  rw [qry_map _ _ (tokPos_sorted w)]
  have : (tokPos w).find? (fun r => decide (tokAt w r = .query)) = none := by
    rw [List.find?_eq_none]
    intro r hr
    simpa [tokAt_eq_query_iff w hr] using h r
  rw [this]
  rfl

theorem parse_query_min {m0 : ℕ} (h : w[m0]? = some .query)
    (hmin : ∀ m < m0, w[m]? ≠ some .query) : (parse w).query = qAt w m0 := by
  rw [parse_eq]
  simp only
  rw [qry_map _ _ (tokPos_sorted w)]
  have hm0 : m0 ∈ tokPos w := (mem_tokPos w m0).mpr (tokAtP_of_letter w h rfl)
  have : (tokPos w).find? (fun r => decide (tokAt w r = .query)) = some m0 := by
    rw [List.find?_eq_some_iff_append]
    refine ⟨by simpa using (tokAt_eq_query_iff w hm0).mpr h, ?_⟩
    obtain ⟨as, bs, hab⟩ := List.append_of_mem hm0
    refine ⟨as, bs, hab, fun r hr => ?_⟩
    have hsorted := tokPos_sorted w
    rw [hab] at hsorted
    have hrm : r < m0 := (List.pairwise_append.mp hsorted).2.2 r hr m0 List.mem_cons_self
    have hr' : r ∈ tokPos w := by rw [hab]; exact List.mem_append_left _ hr
    simpa [tokAt_eq_query_iff w hr'] using hmin r hrm
  rw [this]
  rfl

end Spec
