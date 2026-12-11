import Proof.Gadget

/-!
# Occurrence splitting (replacing Lemma 3.15 of the paper)
-/

open Cslib.Logic.PL

namespace Proof

theorem divmod_aux {k s B : ℕ} (h : s < B) : (k * B + s) / B = k ∧ (k * B + s) % B = s := by
  have hB : 0 < B := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt h, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

theorem cyc_lt {B s : ℕ} (h : s < B) : cyc B s < B := by
  unfold cyc; split_ifs <;> omega

/-- The cycle clause of copy `t`. -/
def cycCl (B t : ℕ) : Clause ℕ := [(t, false), (t / B * B + cyc B (t % B), true)]

theorem cycleClauses_eq (K B : ℕ) :
    cycleClauses K B = (List.range (K * B)).map (cycCl B) := by
  induction K with
  | zero => simp [cycleClauses]
  | succ K ih =>
    unfold cycleClauses at ih ⊢
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add, List.map_append]
    congr 1
    simp only [List.flatMap_singleton, List.map_map]
    apply List.map_congr_left
    intro s hs
    rw [List.mem_range] at hs
    obtain ⟨h1, h2⟩ := divmod_aux (k := K) hs
    simp [cycCl, Function.comp, h1, h2]

section Split

variable {K B : ℕ} {χ : CNF ℕ}

theorem length_splitClauses : (splitClauses B χ).length = χ.length := by
  simp [splitClauses]

theorem cl_splitClauses {j : ℕ} :
    cl (splitClauses B χ) j = (cl χ j).zipIdx.map (fun q => (q.1.1 * B + 3 * j + q.2, q.1.2)) := by
  by_cases hj : j < χ.length
  · simp only [cl, splitClauses, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_zipIdx, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some,
      Nat.zero_add]
  · rw [cl_eq_nil (by simpa [length_splitClauses] using hj), cl_eq_nil (by omega)]
    rfl

theorem cl_cycleClauses {t : ℕ} :
    cl (cycleClauses K B) t = if t < K * B then cycCl B t else [] := by
  rw [cycleClauses_eq]
  split_ifs with h
  · simp [cl, List.getElem?_map, h]
  · exact cl_eq_nil (by simpa using h)

theorem cl_split {j : ℕ} :
    cl (splitClauses B χ ++ cycleClauses K B) j =
      if j < χ.length then (cl χ j).zipIdx.map (fun q => (q.1.1 * B + 3 * j + q.2, q.1.2))
      else if j - χ.length < K * B then cycCl B (j - χ.length) else [] := by
  split_ifs with h1 h2
  · rw [cl, List.getD_append _ _ _ _ (by rwa [length_splitClauses])]
    exact cl_splitClauses
  · rw [cl, List.getD_append_right _ _ _ _ (by rw [length_splitClauses]; omega),
      length_splitClauses]
    rw [← cl, cl_cycleClauses, if_pos h2]
  · rw [cl, List.getD_append_right _ _ _ _ (by rw [length_splitClauses]; omega),
      length_splitClauses]
    rw [← cl, cl_cycleClauses, if_neg h2]

theorem mem_zipIdx_map {d : Clause ℕ} {j : ℕ} {l : ℕ × Bool} :
    l ∈ d.zipIdx.map (fun q => (q.1.1 * B + 3 * j + q.2, q.1.2)) ↔
      ∃ i v, d[i]? = some v ∧ l = (v.1 * B + 3 * j + i, v.2) := by
  simp only [List.mem_map, List.mem_zipIdx_iff_getElem?, Prod.exists]
  constructor
  · rintro ⟨a, b, i, hx, rfl⟩
    exact ⟨i, a, b, hx, rfl⟩
  · rintro ⟨i, a, b, hv, rfl⟩
    exact ⟨a, b, i, hv, rfl⟩

end Split

section Props

variable {K : ℕ} {χ : CNF ℕ}

theorem forall_of_eval {ψ : CNF ℕ} {σ : ℕ → Bool} (h : ψ.eval σ = true) :
    ∀ j < ψ.length, ∃ l ∈ cl ψ j, σ l.1 = l.2 := by
  intro j hj
  exact (Clause.eval_eq_true_iff σ _).1 ((CNF.eval_eq_true_iff σ ψ).1 h _ (cl_mem hj))

theorem length_split :
    (splitClauses (3 * χ.length) χ ++ cycleClauses K (3 * χ.length)).length =
      χ.length + K * (3 * χ.length) := by
  rw [List.length_append, length_splitClauses, cycleClauses_eq, List.length_map,
    List.length_range]

theorem getElem?_lt {d : Clause ℕ} {i : ℕ} {v : Literal ℕ} (h : d[i]? = some v) :
    i < d.length ∧ v ∈ d := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact ⟨hi, List.getElem_mem hi⟩

theorem split_varsLt (hw : ∀ j, (cl χ j).length ≤ 3) (hv : VarsLt K χ) :
    VarsLt (K * (3 * χ.length) + 1)
      (splitClauses (3 * χ.length) χ ++ cycleClauses K (3 * χ.length)) := by
  intro j l hl
  rw [cl_split] at hl
  split_ifs at hl with h1 h2
  · obtain ⟨i, v, hv', rfl⟩ := mem_zipIdx_map.1 hl
    obtain ⟨hi, hvm⟩ := getElem?_lt hv'
    have := hw j
    have hvK := hv j v hvm
    have hm : (v.1 + 1) * (3 * χ.length) ≤ K * (3 * χ.length) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm
    simp only
    omega
  · simp only [cycCl, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · simp only; omega
    · simp only
      set B := 3 * χ.length
      set t := j - χ.length
      have hB : 0 < B := by
        rcases Nat.eq_zero_or_pos B with h | h
        · rw [h, Nat.mul_zero] at h2; omega
        · exact h
      have hc := cyc_lt (B := B) (s := t % B) (Nat.mod_lt _ hB)
      have hq : t / B < K := (Nat.div_lt_iff_lt_mul hB).2 h2
      have hm : (t / B + 1) * B ≤ K * B := Nat.mul_le_mul_right _ hq
      rw [Nat.add_mul, Nat.one_mul] at hm
      omega
  · simp at hl

theorem split_width (hw : ∀ j, (cl χ j).length ≤ 3) (j : ℕ) :
    (cl (splitClauses (3 * χ.length) χ ++ cycleClauses K (3 * χ.length)) j).length ≤ 3 := by
  rw [cl_split]
  split_ifs
  · simpa using hw j
  · simp [cycCl]
  · simp

theorem split_litDeg (hw : ∀ j, (cl χ j).length ≤ 3) :
    LitDeg (splitClauses (3 * χ.length) χ ++ cycleClauses K (3 * χ.length)) := by
  intro t b
  set B := 3 * χ.length with hBdef
  set m := χ.length
  let j₂ := m + (if b then t / B * B + (if t % B = 0 then B - 1 else t % B - 1) else t)
  refine (Finset.card_le_card (t := {t % B / 3, j₂}) ?_).trans Finset.card_le_two
  intro j hj
  rw [Finset.mem_filter, Finset.mem_range] at hj
  obtain ⟨-, hj⟩ := hj
  rw [Finset.mem_insert, Finset.mem_singleton]
  rw [cl_split] at hj
  split_ifs at hj with h1 h2
  · left
    obtain ⟨i, v, hv', he⟩ := mem_zipIdx_map.1 hj
    obtain ⟨hi, -⟩ := getElem?_lt hv'
    have := hw j
    simp only [Prod.mk.injEq] at he
    have hs : 3 * j + i < B := by omega
    rw [he.1, Nat.add_assoc, (divmod_aux hs).2]
    omega
  · right
    set t' := j - m
    have hB : 0 < B := by
      rcases Nat.eq_zero_or_pos B with h | h
      · rw [h, Nat.mul_zero] at h2; omega
      · exact h
    have hdm := Nat.div_add_mod t' B
    simp only [cycCl, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hj
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [j₂, Bool.false_eq_true, ↓reduceIte]; omega
    · have hr := Nat.mod_lt t' hB
      have hc := cyc_lt (B := B) hr
      obtain ⟨e1, e2⟩ := divmod_aux (k := t' / B) hc
      have hcyc : cyc B (t' % B) = if t' % B + 1 = B then 0 else t' % B + 1 := rfl
      simp only [j₂, ↓reduceIte]
      rw [e1, e2]
      rw [Nat.mul_comm] at hdm
      generalize cyc B (t' % B) = u at *
      split_ifs at hcyc ⊢ <;> omega
  · simp at hj

end Props

section Sat

variable {K : ℕ} {χ : CNF ℕ}

theorem split_sat_of_sat (hw : ∀ j, (cl χ j).length ≤ 3) (hs : χ.Satisfiable) :
    (splitClauses (3 * χ.length) χ ++ cycleClauses K (3 * χ.length)).Satisfiable := by
  obtain ⟨σ, hσ⟩ := hs
  set B := 3 * χ.length with hB
  refine ⟨fun t => σ (t / B), eval_of_forall fun j hj => ?_⟩
  rw [length_split] at hj
  rw [cl_split]
  split_ifs with h1 h2
  · obtain ⟨l, hl, hσl⟩ := forall_of_eval hσ j h1
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    have := hw j
    refine ⟨((cl χ j)[i].1 * B + 3 * j + i, (cl χ j)[i].2),
      mem_zipIdx_map.2 ⟨i, _, List.getElem?_eq_getElem hi, rfl⟩, ?_⟩
    have hs : 3 * j + i < B := by omega
    simp only
    rw [Nat.add_assoc, (divmod_aux hs).1]
    exact hσl
  · set t := j - χ.length
    have hB0 : 0 < B := by
      rcases Nat.eq_zero_or_pos B with h | h
      · rw [h, Nat.mul_zero] at h2; omega
      · exact h
    have hc := cyc_lt (B := B) (Nat.mod_lt t hB0)
    cases hv : σ (t / B)
    · exact ⟨(t, false), by simp [cycCl], hv⟩
    · refine ⟨(t / B * B + cyc B (t % B), true), by simp [cycCl], ?_⟩
      simp only
      rw [(divmod_aux hc).1, hv]
  · rw [← hB] at hj; omega

theorem sat_of_split_sat (hw : ∀ j, (cl χ j).length ≤ 3) (hv : VarsLt K χ)
    (hs : (splitClauses (3 * χ.length) χ ++ cycleClauses K (3 * χ.length)).Satisfiable) :
    χ.Satisfiable := by
  obtain ⟨τ, hτ⟩ := hs
  have hτ' := forall_of_eval hτ
  rw [length_split] at hτ'
  set B := 3 * χ.length with hB
  -- the implication cycles
  have hcyc : ∀ t < K * B, τ t = true → τ (t / B * B + cyc B (t % B)) = true := by
    intro t ht htt
    have := hτ' (χ.length + t) (by omega)
    rw [cl_split, if_neg (by omega), if_pos (by omega)] at this
    simp only [Nat.add_sub_cancel_left, cycCl, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at this
    rcases this with ⟨l, rfl | rfl, hl⟩
    · simp only at hl; rw [htt] at hl; exact absurd hl (by decide)
    · exact hl
  have hblock : ∀ k < K, ∀ s < B, τ (k * B + s) = τ (k * B) := by
    intro k hk s hs
    have hkB : (k + 1) * B ≤ K * B := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hkB
    have hup : ∀ s₀ s', s₀ ≤ s' → s' < B → τ (k * B + s₀) = true →
        τ (k * B + s') = true := by
      intro s₀ s' hss' hs'
      induction s' with
      | zero => intro h; obtain rfl : s₀ = 0 := by omega
                exact h
      | succ n ih =>
        intro h
        rcases Nat.eq_or_lt_of_le hss' with e | e
        · rw [← e]; exact h
        · have := hcyc (k * B + n) (by omega) (ih (by omega) (by omega) h)
          obtain ⟨e1, e2⟩ := divmod_aux (k := k) (show n < B by omega)
          rw [e1, e2] at this
          have hc : cyc B n = n + 1 := by unfold cyc; rw [if_neg (by omega)]
          rwa [hc, ← Nat.add_assoc] at this
    rw [Bool.eq_iff_iff]
    constructor
    · intro h
      have h1 := hup s (B - 1) (by omega) (by omega) h
      have := hcyc (k * B + (B - 1)) (by omega) h1
      obtain ⟨e1, e2⟩ := divmod_aux (k := k) (show B - 1 < B by omega)
      rw [e1, e2] at this
      have hc : cyc B (B - 1) = 0 := by unfold cyc; rw [if_pos (by omega)]
      rwa [hc, Nat.add_zero] at this
    · intro h
      exact hup 0 s (by omega) hs (by rwa [Nat.add_zero])
  refine ⟨fun k => τ (k * B), eval_of_forall fun j hj => ?_⟩
  obtain ⟨l, hl, hτl⟩ := hτ' j (by omega)
  rw [cl_split, if_pos hj] at hl
  obtain ⟨i, v, hv', rfl⟩ := mem_zipIdx_map.1 hl
  obtain ⟨hi, hvm⟩ := getElem?_lt hv'
  refine ⟨v, hvm, ?_⟩
  have := hw j
  have hvK := hv j v hvm
  simp only at hτl ⊢
  rw [← hblock v.1 hvK (3 * j + i) (by omega), ← Nat.add_assoc]
  exact hτl

end Sat

end Proof
