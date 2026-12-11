import Proof.SymCheck

/-!
# Realizing a symbolic gadget

Given an interpretation `ρ` of the symbols, each macro-edge `i` becomes a path labeled by
`ev ρ (syms i)`; macro-node `m` is named `2 * m` and the internal node at offset `j` of edge
`i` is named `2 * Nat.pair i j + 1`.
-/

namespace Res

open Problem

namespace SG

variable (g : SG) (ρ : ℕ → List ℕ)

/-- The word of macro-edge `i`. -/
def wd (i : ℕ) : List ℕ := ev ρ (g.syms i)

/-- The length of the word of macro-edge `i`. -/
def len (i : ℕ) : ℕ := (g.wd ρ i).length

/-- The node at offset `j` of macro-edge `i`. -/
def rn (i j : ℕ) : ℕ :=
  if j = 0 then 2 * g.src i else if j = g.len ρ i then 2 * g.dst i else 2 * Nat.pair i j + 1

/-- The fact at offset `t` of macro-edge `i`. -/
def fact (i t : ℕ) : Fact := (g.rn ρ i t, (g.wd ρ i).getD t 0, g.rn ρ i (t + 1))

/-- The realized database. -/
def D : Finset Fact :=
  ((List.range g.n).flatMap fun i => (List.range (g.len ρ i)).map (g.fact ρ i)).toFinset

/-- The offset of symbol `k` of edge `i`. -/
def off (i k : ℕ) : ℕ := (ev ρ ((g.syms i).take k)).length

/-- The facts at the removal positions. -/
def remSet (rem : List (ℕ × ℕ)) : Finset Fact :=
  (rem.map fun p => g.fact ρ p.1 (g.off ρ p.1 p.2)).toFinset

/-- The facts of a symbol position. -/
def posFacts (p : ℕ × ℕ) : Finset Fact :=
  (Finset.Ico (g.off ρ p.1 p.2) (g.off ρ p.1 (p.2 + 1))).image (g.fact ρ p.1)

/-- The facts of a list of positions. -/
def packFacts (P : List (ℕ × ℕ)) : Finset Fact := P.toFinset.biUnion (g.posFacts ρ)

/-! ### Basic lemmas -/

variable {g ρ}

theorem mem_D {f : Fact} : f ∈ g.D ρ ↔ ∃ i < g.n, ∃ t < g.len ρ i, f = g.fact ρ i t := by
  simp only [D, List.mem_toFinset, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨i, hi, t, ht, rfl⟩
    exact ⟨i, hi, t, ht, rfl⟩
  · rintro ⟨i, hi, t, ht, rfl⟩
    exact ⟨i, hi, t, ht, rfl⟩

theorem fact_mem_D {i t : ℕ} (hi : i < g.n) (ht : t < g.len ρ i) : g.fact ρ i t ∈ g.D ρ :=
  mem_D.mpr ⟨i, hi, t, ht, rfl⟩

theorem rn_zero (i : ℕ) : g.rn ρ i 0 = 2 * g.src i := by simp [rn]

theorem rn_len {i : ℕ} (h : 0 < g.len ρ i) : g.rn ρ i (g.len ρ i) = 2 * g.dst i := by
  simp [rn, Nat.pos_iff_ne_zero.mp h]

theorem rn_mid {i j : ℕ} (h0 : 0 < j) (hj : j < g.len ρ i) :
    g.rn ρ i j = 2 * Nat.pair i j + 1 := by
  simp [rn, Nat.pos_iff_ne_zero.mp h0, Nat.ne_of_lt hj]

theorem rn_odd_iff {i j : ℕ} (hj : j ≤ g.len ρ i) :
    g.rn ρ i j % 2 = 1 ↔ 0 < j ∧ j < g.len ρ i := by
  unfold rn
  split_ifs with h1 h2
  · subst h1; simp
  · subst h2; omega
  · constructor
    · intro _; omega
    · intro _; omega

theorem fact_tail (i t : ℕ) : (g.fact ρ i t).1 = g.rn ρ i t := rfl
theorem fact_label (i t : ℕ) : (g.fact ρ i t).2.1 = (g.wd ρ i).getD t 0 := rfl
theorem fact_head (i t : ℕ) : (g.fact ρ i t).2.2 = g.rn ρ i (t + 1) := rfl

/-! ### Offsets -/

theorem off_zero (i : ℕ) : g.off ρ i 0 = 0 := by simp [off]

theorem off_len (i : ℕ) : g.off ρ i (g.syms i).length = g.len ρ i := by
  simp [off, len, wd]

theorem off_mono (i : ℕ) {k k' : ℕ} (h : k ≤ k') : g.off ρ i k ≤ g.off ρ i k' := by
  unfold off
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add, ev_append, List.length_append]
  omega

theorem wd_split (i k : ℕ) :
    g.wd ρ i = ev ρ ((g.syms i).take k) ++ ev ρ ((g.syms i).drop k) := by
  rw [wd, ← ev_append, List.take_append_drop]

theorem drop_split {S : List ℕ} {k : ℕ} (hk : k < S.length) :
    S.drop k = S.getD k 0 :: S.drop (k + 1) := by
  rw [List.getD_eq_getElem _ _ hk]
  exact List.drop_eq_getElem_cons hk

theorem off_succ {i k : ℕ} (hk : k < (g.syms i).length) :
    g.off ρ i (k + 1) = g.off ρ i k + (ρ ((g.syms i).getD k 0)).length := by
  unfold off
  rw [List.take_succ_eq_append_getElem hk, List.getD_eq_getElem _ _ hk, ev_append,
    List.length_append]
  simp [ev]

theorem off_le_len (i k : ℕ) : g.off ρ i k ≤ g.len ρ i := by
  unfold off len
  rw [wd_split i k]
  simp


/-! ### The check, unpacked -/

variable (g) in
/-- The pre-gadget conditions of a symbolic gadget, as propositions. -/
structure PreProp : Prop where
  fin_lt : g.fin < g.n
  fout_lt : g.fout < g.n
  fin_ne_fout : g.fin ≠ g.fout
  src_fin : g.src g.fin = g.sIn
  dst_fin : g.dst g.fin = g.tIn
  src_fout : g.src g.fout = g.sOut
  dst_fout : g.dst g.fout = g.tOut
  syms_end : ∃ x, g.syms g.fin = [x] ∧ g.syms g.fout = [x] ∧ x ∈ g.letters
  d1 : g.sIn ≠ g.tIn
  d2 : g.sIn ≠ g.sOut
  d3 : g.sIn ≠ g.tOut
  d4 : g.tIn ≠ g.sOut
  d5 : g.tIn ≠ g.tOut
  d6 : g.sOut ≠ g.tOut
  edges : ∀ i < g.n, (g.src i = g.sIn → i = g.fin) ∧ (g.src i = g.sOut → i = g.fout) ∧
    g.dst i ≠ g.sIn ∧ g.dst i ≠ g.sOut ∧ (g.dst i = g.tIn → i = g.fin) ∧
    (g.dst i = g.tOut → i = g.fout)

theorem preOK_sound (h : g.preOK = true) : PreProp g := by
  simp only [preOK, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, ne_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, h9, h10, h11, h12, h13, h14, ?_⟩
  · revert h8
    rcases hf : g.syms g.fin with _ | ⟨x, _ | _⟩ <;> rcases hg : g.syms g.fout with _ | ⟨y, _ | _⟩ <;>
      simp
    intro hxy hx
    exact ⟨hxy.symm, hx⟩
  · intro i hi
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h15 i hi
    refine ⟨fun e => ?_, fun e => ?_, a3, a4, fun e => ?_, fun e => ?_⟩
    · rcases a1 with a1 | a1
      · exact absurd e a1
      · exact a1
    · rcases a2 with a2 | a2
      · exact absurd e a2
      · exact a2
    · rcases a5 with a5 | a5
      · exact absurd e a5
      · exact a5
    · rcases a6 with a6 | a6
      · exact absurd e a6
      · exact a6

theorem neOK_sound (h : g.neOK = true) :
    ∀ i < g.n, ∃ s ∈ g.syms i, s ∈ g.letters ∨ s ∈ g.ne := by
  intro i hi
  simp only [neOK, List.all_eq_true, List.mem_range, List.any_eq_true, isNE,
    Bool.or_eq_true, List.contains_iff_mem] at h
  exact h i hi

theorem parOK_sound (h : g.parOK = true) :
    ∀ i < g.n, ∀ j < g.n, g.src i = g.src j → g.dst i = g.dst j → i = j := by
  intro i hi j hj hs hd
  have := nodupB_sound h
  refine List.inj_on_of_nodup_map this (List.mem_range.mpr hi) (List.mem_range.mpr hj) ?_
  simp [hs, hd]

theorem remValid_sound {rem : List (ℕ × ℕ)} (h : g.remValid rem = true) :
    (∀ p ∈ rem, p.1 < g.n ∧ p.2 < (g.syms p.1).length ∧ (g.syms p.1).getD p.2 0 ∈ g.letters) ∧
      (rem.map Prod.fst).Nodup := by
  simp only [remValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at h
  exact ⟨fun p hp => ⟨(h.1 p hp).1.1, (h.1 p hp).1.2, (h.1 p hp).2⟩, nodupB_sound h.2⟩

theorem futOK_sound {rem : List (ℕ × ℕ)} (h : g.futOK rem = true) :
    ∀ i < g.n, g.fut rem (g.dst i) ≠ [] ∧
      (∀ k, remAt rem i = some k → (g.syms i).take k ∈ g.fut rem (g.src i)) ∧
      (remAt rem i = none → ∀ f ∈ g.fut rem (g.dst i), g.syms i ++ f ∈ g.fut rem (g.src i)) := by
  intro i hi
  simp only [futOK, List.all_eq_true, List.mem_range] at h
  have h := h i hi
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun k hk => ?_, fun hk => ?_⟩
  · rw [hk] at h2
    exact memB_sound h2
  · rw [hk] at h2
    simp only [List.all_eq_true] at h2
    exact fun f hf => memB_sound (h2 f hf)

theorem coverOK_sound {rem : List (ℕ × ℕ)} (h : g.coverOK rem = true) :
    ∀ W ∈ g.words rem, g.covered W = true := by
  simpa [coverOK, List.all_eq_true] using h

/-! ### Hypotheses on the interpretation of the symbols -/

variable (g ρ) in
/-- The hypotheses under which a symbolic gadget realizes a gadget. -/
structure Hyp (Sg : Finset ℕ) (Lg : Finset (List ℕ)) : Prop where
  check : g.check = true
  letters : ∀ s ∈ g.letters, (ρ s).length = 1
  ne : ∀ s ∈ g.ne, ρ s ≠ []
  alpha : ∀ s, ∀ ℓ ∈ ρ s, ℓ ∈ Sg
  red : IsReduced Lg
  nil : ([] : List ℕ) ∉ Lg
  lws : ∀ w ∈ g.lws, ev ρ w ∈ Lg
  certs : ∀ w ∈ g.certs, NoInfix Lg (ev ρ w)
  mws : ∀ w ∈ g.mws, ∃ u ∈ Lg, u <:+: ev ρ w

section WithHyp

variable {Sg : Finset ℕ} {Lg : Finset (List ℕ)} (H : Hyp g ρ Sg Lg)
include H

theorem Hyp.parts : g.preOK = true ∧ g.neOK = true ∧ g.parOK = true ∧
    g.remValid g.rIn = true ∧ g.remValid g.rOut = true ∧
    g.remIn.all (fun p => p.1 != g.fin && p.1 != g.fout) = true ∧
    g.remOut.all (fun p => p.1 != g.fin && p.1 != g.fout) = true ∧
    g.futOK g.rIn = true ∧ g.futOK g.rOut = true ∧ g.coverOK g.rIn = true ∧
    g.coverOK g.rOut = true ∧ g.packOK = true := by
  have h := H.check
  simp only [SG.check, Bool.and_eq_true, and_assoc] at h
  exact h

theorem Hyp.pre : PreProp g := preOK_sound H.parts.1

theorem Hyp.len_pos {i : ℕ} (hi : i < g.n) : 0 < g.len ρ i := by
  obtain ⟨s, hs, hs'⟩ := neOK_sound H.parts.2.1 i hi
  have hρ : 0 < (ρ s).length := by
    rcases hs' with hs' | hs'
    · rw [H.letters s hs']; omega
    · exact List.length_pos_iff.mpr (H.ne s hs')
  unfold len wd ev
  rw [List.length_flatMap]
  exact hρ.trans_le (List.le_sum_of_mem (List.mem_map.mpr ⟨s, hs, rfl⟩))

theorem Hyp.par {i j : ℕ} (hi : i < g.n) (hj : j < g.n) (hs : g.src i = g.src j)
    (hd : g.dst i = g.dst j) : i = j :=
  parOK_sound H.parts.2.2.1 i hi j hj hs hd

/-- Facts at different positions are different. -/
theorem Hyp.fact_inj {i t i' t' : ℕ} (hi : i < g.n) (ht : t < g.len ρ i) (hi' : i' < g.n)
    (ht' : t' < g.len ρ i') (h : g.fact ρ i t = g.fact ρ i' t') : i = i' ∧ t = t' := by
  have htail : g.rn ρ i t = g.rn ρ i' t' := congrArg (·.1) h
  have hhead : g.rn ρ i (t + 1) = g.rn ρ i' (t' + 1) := congrArg (·.2.2) h
  have hp := H.len_pos hi
  have hp' := H.len_pos hi'
  by_cases h0 : 0 < t
  · have hodd : g.rn ρ i t % 2 = 1 := (rn_odd_iff ht.le).mpr ⟨h0, ht⟩
    rw [htail] at hodd
    obtain ⟨h0', ht''⟩ := (rn_odd_iff ht'.le).mp hodd
    rw [rn_mid h0 ht, rn_mid h0' ht'] at htail
    have := Nat.pair_eq_pair.mp (by omega : Nat.pair i t = Nat.pair i' t')
    exact this
  · have ht0 : t = 0 := by omega
    subst ht0
    simp only [zero_add] at hhead
    by_cases h1 : 1 < g.len ρ i
    · have hodd : g.rn ρ i 1 % 2 = 1 := (rn_odd_iff h1.le).mpr ⟨by omega, h1⟩
      rw [hhead] at hodd
      obtain ⟨-, ht''⟩ := (rn_odd_iff (by omega : t' + 1 ≤ g.len ρ i')).mp hodd
      rw [rn_mid (by omega) h1, rn_mid (by omega) ht''] at hhead
      have := Nat.pair_eq_pair.mp (by omega : Nat.pair i 1 = Nat.pair i' (t' + 1))
      exact ⟨this.1, by omega⟩
    · have hl : g.len ρ i = 1 := by omega
      have hev : g.rn ρ i 0 % 2 = 0 := by rw [rn_zero]; omega
      rw [htail] at hev
      have ht0' : t' = 0 := by
        by_contra hne
        have := (rn_odd_iff ht'.le).mpr ⟨by omega, ht'⟩
        omega
      subst ht0'
      simp only [zero_add] at hhead
      have e1 : g.rn ρ i 1 = 2 * g.dst i := by
        have := rn_len (g := g) (ρ := ρ) hp
        rwa [hl] at this
      have hl' : g.len ρ i' = 1 := by
        by_contra hne
        have := (rn_odd_iff (g := g) (ρ := ρ) (i := i') (j := 1) (by omega)).mpr
          ⟨by omega, by omega⟩
        omega
      have e2 : g.rn ρ i' 1 = 2 * g.dst i' := by
        have := rn_len (g := g) (ρ := ρ) hp'
        rwa [hl'] at this
      rw [rn_zero, rn_zero] at htail
      exact ⟨H.par hi hi' (by omega) (by omega), rfl⟩

end WithHyp

/-- A fact of the realized database whose tail is an internal node. -/
theorem tail_mid {f : Fact} (hf : f ∈ g.D ρ) {i j : ℕ} (hi : i < g.n) (h0 : 0 < j)
    (hj : j < g.len ρ i) (htail : f.1 = g.rn ρ i j) : f = g.fact ρ i j := by
  obtain ⟨i', hi', t', ht', rfl⟩ := mem_D.mp hf
  have hodd : g.rn ρ i j % 2 = 1 := (rn_odd_iff hj.le).mpr ⟨h0, hj⟩
  rw [fact_tail] at htail
  rw [← htail] at hodd
  obtain ⟨h0', -⟩ := (rn_odd_iff ht'.le).mp hodd
  rw [rn_mid h0' ht', rn_mid h0 hj] at htail
  obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp (by omega : Nat.pair i' t' = Nat.pair i j)
  rfl

/-- A fact of the realized database whose tail is a macro-node. -/
theorem tail_macro {f : Fact} (hf : f ∈ g.D ρ) {m : ℕ} (htail : f.1 = 2 * m) :
    ∃ i < g.n, g.src i = m ∧ f = g.fact ρ i 0 := by
  obtain ⟨i, hi, t, ht, rfl⟩ := mem_D.mp hf
  rw [fact_tail] at htail
  have ht0 : t = 0 := by
    by_contra hne
    have := (rn_odd_iff ht.le).mpr ⟨by omega, ht⟩
    omega
  subst ht0
  rw [rn_zero] at htail
  exact ⟨i, hi, by omega, rfl⟩

section WithHyp2

variable {Sg : Finset ℕ} {Lg : Finset (List ℕ)} (H : Hyp g ρ Sg Lg)
include H

/-- A fact of the realized database is a fact at a valid position. -/
theorem Hyp.label_mem {f : Fact} (hf : f ∈ g.D ρ) : f.2.1 ∈ Sg := by
  obtain ⟨i, hi, t, ht, rfl⟩ := mem_D.mp hf
  rw [fact_label, List.getD_eq_getElem _ _ ht]
  have hm := List.getElem_mem ht
  unfold wd ev at hm
  obtain ⟨s, -, hs⟩ := List.mem_flatMap.mp hm
  exact H.alpha s _ hs

end WithHyp2

/-! ### Offsets at letter positions -/

theorem take_off (i k : ℕ) : (g.wd ρ i).take (g.off ρ i k) = ev ρ ((g.syms i).take k) := by
  rw [wd_split i k, off]
  exact List.take_left' rfl

theorem drop_off (i k : ℕ) : (g.wd ρ i).drop (g.off ρ i k) = ev ρ ((g.syms i).drop k) := by
  rw [wd_split i k, off]
  exact List.drop_left' rfl

/-! ### Infix helpers -/

theorem infix_take_of_prefix_drop {u l : List ℕ} {t r : ℕ} (h : u <+: l.drop t)
    (hle : t + u.length ≤ r) : u <:+: l.take r := by
  have h1 : u <+: (l.drop t).take (r - t) := List.prefix_take_iff.mpr ⟨h, by omega⟩
  rw [← List.drop_take] at h1
  exact h1.isInfix.trans (List.drop_suffix _ _).isInfix

theorem suffix_drop_drop {l : List ℕ} {s t : ℕ} (h : s ≤ t) : l.drop t <:+ l.drop s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← List.drop_drop]
  exact List.drop_suffix _ _

/-! ### Walks inside a macro-edge -/

theorem walk_edge {F : Finset Fact} (hF : F ⊆ g.D ρ) {i : ℕ} (hi : i < g.n)
    (hp : 0 < g.len ρ i) :
    ∀ (w : List ℕ) (j : ℕ), 0 < j → j ≤ g.len ρ i → WalkFrom F (g.rn ρ i j) w →
      (w <+: (g.wd ρ i).drop j ∧ ∀ t, j ≤ t → t < j + w.length → g.fact ρ i t ∈ F) ∨
      (∃ w', w = (g.wd ρ i).drop j ++ w' ∧
        (∀ t, j ≤ t → t < g.len ρ i → g.fact ρ i t ∈ F) ∧ WalkFrom F (2 * g.dst i) w')
  | [], j, _, _, _ => Or.inl ⟨List.nil_prefix, fun t h1 h2 => by simp at h2; omega⟩
  | ℓ :: w, j, hj0, hjl, hw => by
    by_cases hjeq : j = g.len ρ i
    · right
      refine ⟨ℓ :: w, by simp [hjeq, len], fun t h1 h2 => by omega, ?_⟩
      rwa [hjeq, rn_len hp] at hw
    · have hjlt : j < g.len ρ i := lt_of_le_of_ne hjl hjeq
      obtain ⟨y, hy, hw'⟩ := hw
      have hf := tail_mid (hF hy) hi hj0 hjlt rfl
      have hℓ : ℓ = (g.wd ρ i).getD j 0 := congrArg (·.2.1) hf
      have hyeq : y = g.rn ρ i (j + 1) := congrArg (·.2.2) hf
      subst hℓ hyeq
      have hfj : g.fact ρ i j ∈ F := hy
      have hdrop : (g.wd ρ i).drop j = (g.wd ρ i).getD j 0 :: (g.wd ρ i).drop (j + 1) :=
        drop_split hjlt
      rcases walk_edge hF hi hp w (j + 1) (by omega) (by omega) hw' with
        ⟨hpre, hfacts⟩ | ⟨w', hw'eq, hfacts, hwalk⟩
      · left
        refine ⟨by rw [hdrop]; exact List.cons_prefix_cons.mpr ⟨rfl, hpre⟩, fun t h1 h2 => ?_⟩
        rcases Nat.eq_or_lt_of_le h1 with h | h
        · subst h
          exact hfj
        · exact hfacts t h (by simp at h2; omega)
      · right
        refine ⟨w', by rw [hdrop, hw'eq]; rfl, fun t h1 h2 => ?_, hwalk⟩
        rcases Nat.eq_or_lt_of_le h1 with h | h
        · subst h
          exact hfj
        · exact hfacts t h h2

section WithHyp3

variable {Sg : Finset ℕ} {Lg : Finset (List ℕ)} (H : Hyp g ρ Sg Lg)
include H

theorem Hyp.off_letter {rem : List (ℕ × ℕ)} (hrv : g.remValid rem = true) {i k : ℕ}
    (hmem : (i, k) ∈ rem) :
    i < g.n ∧ g.off ρ i (k + 1) = g.off ρ i k + 1 ∧ g.off ρ i k < g.len ρ i := by
  obtain ⟨hk1, hk2, hk3⟩ := (remValid_sound hrv).1 _ hmem
  have hoff : g.off ρ i (k + 1) = g.off ρ i k + 1 := by
    rw [off_succ hk2, H.letters _ hk3]
  exact ⟨hk1, hoff, by have := off_le_len (g := g) (ρ := ρ) i (k + 1); omega⟩

/-- Walks from a macro-node in a residual: their labels are prefixes of future words. -/
theorem Hyp.fut_walk {rem : List (ℕ × ℕ)} (hfut : g.futOK rem = true)
    (hrv : g.remValid rem = true) {F : Finset Fact} (hF : F ⊆ g.D ρ)
    (hrem : ∀ p ∈ rem, g.fact ρ p.1 (g.off ρ p.1 p.2) ∉ F) :
    ∀ (N : ℕ) (w : List ℕ) (m : ℕ), w.length ≤ N → WalkFrom F (2 * m) w → w ≠ [] →
      ∃ f ∈ g.fut rem m, w <+: ev ρ f := by
  intro N
  induction N with
  | zero =>
    intro w m hl _ hne
    exact absurd (List.length_eq_zero_iff.mp (by omega)) hne
  | succ N ih =>
    intro w m hl hw hne
    obtain ⟨ℓ, w0, rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨y, hy, hw0⟩ := hw
    obtain ⟨i, hi, hsrc, hfi⟩ := tail_macro (hF hy) rfl
    subst hsrc
    have hp := H.len_pos hi
    have hℓ : ℓ = (g.wd ρ i).getD 0 0 := congrArg (·.2.1) hfi
    have hyeq : y = g.rn ρ i (0 + 1) := congrArg (·.2.2) hfi
    subst hℓ hyeq
    have hf0 : g.fact ρ i 0 ∈ F := by rw [← hfi]; exact hy
    have hwd : g.wd ρ i = (g.wd ρ i).getD 0 0 :: (g.wd ρ i).drop 1 := by
      have := drop_split (S := g.wd ρ i) hp
      simpa using this
    obtain ⟨hne', hsome, hnone⟩ := futOK_sound hfut i hi
    obtain ⟨f0, hf0mem⟩ := List.exists_mem_of_ne_nil _ hne'
    have hwalk := walk_edge hF hi hp w0 1 one_pos hp hw0
    have hpre_wd : ∀ {u : List ℕ}, u <+: (g.wd ρ i).drop 1 →
        (g.wd ρ i).getD 0 0 :: u <+: g.wd ρ i := fun hu => by
      rw [hwd]
      exact List.cons_prefix_cons.mpr ⟨rfl, by simpa using hu⟩
    rcases hr : remAt rem i with _ | k
    · have hS := hnone hr
      rcases hwalk with ⟨hpre, -⟩ | ⟨w', hw'eq, -, hwalk'⟩
      · refine ⟨g.syms i ++ f0, hS f0 hf0mem, ?_⟩
        rw [ev_append]
        exact (hpre_wd hpre).trans (List.prefix_append _ _)
      · have heq : (g.wd ρ i).getD 0 0 :: w0 = g.wd ρ i ++ w' := by
          rw [hw'eq, ← List.cons_append, ← hwd]
        by_cases hw' : w' = []
        · subst hw'
          refine ⟨g.syms i ++ f0, hS f0 hf0mem, ?_⟩
          rw [heq, ev_append, List.append_nil]
          exact List.prefix_append _ _
        · have hlen : w'.length ≤ N := by
            have := congrArg List.length heq
            simp only [List.length_cons, List.length_append] at this hl
            have : g.len ρ i = (g.wd ρ i).length := rfl
            omega
          obtain ⟨f', hf', hpre'⟩ := ih w' (g.dst i) hlen hwalk' hw'
          refine ⟨g.syms i ++ f', hS f' hf', ?_⟩
          rw [heq, ev_append]
          exact (List.prefix_append_right_inj _).mpr hpre'
    · have hmem := remAt_some hr
      obtain ⟨-, hoff, hoffl⟩ := H.off_letter hrv hmem
      have hnot : g.fact ρ i (g.off ρ i k) ∉ F := hrem _ hmem
      rcases hwalk with ⟨hpre, hfacts⟩ | ⟨w', -, hfacts, -⟩
      · have hle : w0.length + 1 ≤ g.off ρ i k := by
          by_contra hlt
          rcases Nat.eq_zero_or_pos (g.off ρ i k) with h0 | h0
          · exact hnot (by rw [h0]; exact hf0)
          · exact hnot (hfacts _ h0 (by omega))
        refine ⟨(g.syms i).take k, hsome k hr, ?_⟩
        rw [← take_off]
        exact List.prefix_take_iff.mpr ⟨hpre_wd hpre, by simpa using hle⟩
      · exfalso
        rcases Nat.eq_zero_or_pos (g.off ρ i k) with h0 | h0
        · exact hnot (by rw [h0]; exact hf0)
        · exact hnot (hfacts _ h0 hoffl)

end WithHyp3

section WithHyp4

variable {Sg : Finset ℕ} {Lg : Finset (List ℕ)} (H : Hyp g ρ Sg Lg)
include H

omit H in
theorem mem_words_fut {rem : List (ℕ × ℕ)} {i : ℕ} (hi : i < g.n) {f : List ℕ}
    (hf : f ∈ g.fut rem (g.src i)) : f ∈ g.words rem :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hf⟩)

omit H in
theorem mem_words_rem {rem : List (ℕ × ℕ)} {i k : ℕ} (hmem : (i, k) ∈ rem) {f : List ℕ}
    (hf : f ∈ g.fut rem (g.dst i)) : (g.syms i).drop (k + 1) ++ f ∈ g.words rem :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨(i, k), hmem, List.mem_map.mpr ⟨f, hf, rfl⟩⟩)

/-- Every nonempty walk of a residual is labeled by an infix of a word of `words`. -/
theorem Hyp.residual_cover {rem : List (ℕ × ℕ)} (hfut : g.futOK rem = true)
    (hrv : g.remValid rem = true) {v : ℕ} {w : List ℕ}
    (hw : WalkFrom (g.D ρ \ g.remSet ρ rem) v w) (hne : w ≠ []) :
    ∃ W ∈ g.words rem, w <:+: ev ρ W := by
  set F := g.D ρ \ g.remSet ρ rem with hFdef
  have hF : F ⊆ g.D ρ := Finset.sdiff_subset
  have hrem : ∀ p ∈ rem, g.fact ρ p.1 (g.off ρ p.1 p.2) ∉ F := by
    intro p hp hpF
    refine (Finset.mem_sdiff.mp hpF).2 ?_
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
  obtain ⟨ℓ, w0, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hw' := hw
  obtain ⟨y, hy, -⟩ := hw'
  obtain ⟨i, hi, t, ht, hft⟩ := mem_D.mp (hF hy)
  have hv : v = g.rn ρ i t := congrArg (·.1) hft
  subst hv
  have hp := H.len_pos hi
  obtain ⟨hne', hsome, hnone⟩ := futOK_sound hfut i hi
  obtain ⟨f0, hf0mem⟩ := List.exists_mem_of_ne_nil _ hne'
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · subst h0
    rw [rn_zero] at hw
    obtain ⟨f, hf, hpre⟩ := H.fut_walk hfut hrv hF hrem _ _ _ le_rfl hw hne
    exact ⟨f, mem_words_fut hi hf, hpre.isInfix⟩
  · have hwalk := walk_edge hF hi hp _ t h0 ht.le hw
    -- a future of the destination, for any remaining walk
    have hdst : ∀ w' : List ℕ, WalkFrom F (2 * g.dst i) w' →
        ∃ f' ∈ g.fut rem (g.dst i), w' <+: ev ρ f' := by
      intro w' hw'
      by_cases hw'0 : w' = []
      · exact ⟨f0, hf0mem, by rw [hw'0]; exact List.nil_prefix⟩
      · exact H.fut_walk hfut hrv hF hrem _ _ _ le_rfl hw' hw'0
    rcases hr : remAt rem i with _ | k
    · have hS := hnone hr
      rcases hwalk with ⟨hpre, -⟩ | ⟨w', hw'eq, -, hwalk'⟩
      · refine ⟨g.syms i ++ f0, mem_words_fut hi (hS f0 hf0mem), ?_⟩
        rw [ev_append]
        exact hpre.isInfix.trans ((List.drop_suffix _ _).isInfix.trans
          (List.infix_append [] _ _))
      · obtain ⟨f', hf', hpre'⟩ := hdst w' hwalk'
        refine ⟨g.syms i ++ f', mem_words_fut hi (hS f' hf'), ?_⟩
        rw [hw'eq, ev_append]
        have h1 : (g.wd ρ i).drop t ++ w' <+: (g.wd ρ i).drop t ++ ev ρ f' :=
          (List.prefix_append_right_inj _).mpr hpre'
        refine h1.isInfix.trans ?_
        have h2 : (g.wd ρ i).drop t ++ ev ρ f' <:+ g.wd ρ i ++ ev ρ f' := by
          have := (List.drop_suffix t (g.wd ρ i ++ ev ρ f'))
          rwa [List.drop_append_of_le_length (by unfold len at ht; omega)] at this
        exact h2.isInfix
    · have hmem := remAt_some hr
      obtain ⟨-, hoff, hoffl⟩ := H.off_letter hrv hmem
      have hnot : g.fact ρ i (g.off ρ i k) ∉ F := hrem _ hmem
      have hdrop1 : (g.wd ρ i).drop (g.off ρ i k + 1) = ev ρ ((g.syms i).drop (k + 1)) := by
        rw [← hoff, drop_off]
      rcases hwalk with ⟨hpre, hfacts⟩ | ⟨w', hw'eq, hfacts, hwalk'⟩
      · by_cases hlt : t + (ℓ :: w0).length ≤ g.off ρ i k
        · refine ⟨(g.syms i).take k, mem_words_fut hi (hsome k hr), ?_⟩
          rw [← take_off]
          exact infix_take_of_prefix_drop hpre hlt
        · have hrt : g.off ρ i k < t := by
            by_contra hge
            exact hnot (hfacts _ (by omega) (by omega))
          refine ⟨(g.syms i).drop (k + 1) ++ f0, mem_words_rem hmem hf0mem, ?_⟩
          rw [ev_append, ← hdrop1]
          exact hpre.isInfix.trans ((suffix_drop_drop (by omega)).isInfix.trans
            (List.infix_append [] _ _))
      · have hrt : g.off ρ i k < t := by
          by_contra hge
          exact hnot (hfacts _ (by omega) hoffl)
        obtain ⟨f', hf', hpre'⟩ := hdst w' hwalk'
        refine ⟨(g.syms i).drop (k + 1) ++ f', mem_words_rem hmem hf', ?_⟩
        rw [hw'eq, ev_append, ← hdrop1]
        have h1 : (g.wd ρ i).drop t ++ w' <+: (g.wd ρ i).drop t ++ ev ρ f' :=
          (List.prefix_append_right_inj _).mpr hpre'
        refine h1.isInfix.trans ?_
        have h2 : (g.wd ρ i).drop t ++ ev ρ f' <:+ (g.wd ρ i).drop (g.off ρ i k + 1) ++ ev ρ f' := by
          have := (List.drop_suffix (t - (g.off ρ i k + 1))
            ((g.wd ρ i).drop (g.off ρ i k + 1) ++ ev ρ f'))
          rwa [List.drop_append_of_le_length (by simp; unfold len at ht; omega),
            List.drop_drop, show g.off ρ i k + 1 + (t - (g.off ρ i k + 1)) = t by omega] at this
        exact h2.isInfix

/-- A covered symbolic word evaluates to a word with no infix in the language. -/
theorem Hyp.covered_noInfix {W : List ℕ} (h : g.covered W = true) : NoInfix Lg (ev ρ W) := by
  simp only [covered, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨c, hc, hci⟩ | ⟨l, hl, hsc⟩
  · exact (H.certs c hc).mono (ev_infix ρ (isInfixB_sound hci))
  · simp only [strictCover, List.any_eq_true, List.mem_range, Bool.and_eq_true] at hsc
    obtain ⟨i, hi, hpre, hne⟩ := hsc
    have hpre := isPrefixB_sound hpre
    obtain ⟨rest, hrest⟩ := hpre
    have hrest' : rest = l.drop (i + W.length) := by
      have := congrArg (List.drop W.length) hrest
      rw [List.drop_left' rfl, List.drop_drop] at this
      rw [this, Nat.add_comm]
    have hl' : l = l.take i ++ W ++ l.drop (i + W.length) := by
      rw [List.append_assoc, ← hrest', hrest, List.take_append_drop]
    have hevl : ev ρ l = ev ρ (l.take i) ++ ev ρ W ++ ev ρ (l.drop (i + W.length)) := by
      conv_lhs => rw [hl']
      simp
    refine noInfix_of_strict H.red (H.lws l hl) hevl ?_
    rw [← ev_append]
    obtain ⟨s, hs, hsne⟩ := hne
    have hρ : ρ s ≠ [] := by
      have hsne' : s ∈ g.letters ∨ s ∈ g.ne := by simpa [isNE] using hsne
      rcases hsne' with hsne | hsne
      · intro h0
        have := H.letters s hsne
        rw [h0] at this
        simp at this
      · exact H.ne s hsne
    intro h0
    unfold ev at h0
    rw [List.flatMap_eq_nil_iff] at h0
    exact hρ (h0 s hs)

/-- A checked residual has no walk labeled by a word of the language. -/
theorem Hyp.residual_safe {rem : List (ℕ × ℕ)} (hfut : g.futOK rem = true)
    (hrv : g.remValid rem = true) (hcov : g.coverOK rem = true) :
    ¬ Satisfies (g.D ρ \ g.remSet ρ rem) Lg := by
  rintro ⟨w, hwL, v, hw⟩
  have hne : w ≠ [] := by
    rintro rfl
    exact H.nil hwL
  obtain ⟨W, hW, hinf⟩ := H.residual_cover hfut hrv hw hne
  exact H.covered_noInfix (coverOK_sound hcov W hW) w hinf hwL

end WithHyp4

/-! ### Packings -/

theorem walk_range (i : ℕ) :
    ∀ (d a : ℕ), a + d ≤ g.len ρ i →
      Walk ((Finset.Ico a (a + d)).image (g.fact ρ i)) (g.rn ρ i a)
        (((g.wd ρ i).drop a).take d) (g.rn ρ i (a + d))
  | 0, a, _ => by simp [Walk]
  | d + 1, a, h => by
    have ha : a < (g.wd ρ i).length := by unfold len at h; omega
    rw [drop_split ha, List.take_succ_cons]
    refine ⟨g.rn ρ i (a + 1), ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨a, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, rfl⟩
    · have := walk_range i d (a + 1) (by omega)
      rw [show a + 1 + d = a + (d + 1) by omega] at this
      refine walk_mono ?_ this
      intro f hf
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hf
      exact Finset.mem_image.mpr ⟨t, Finset.mem_Ico.mpr ⟨by
        have := (Finset.mem_Ico.mp ht).1; omega, (Finset.mem_Ico.mp ht).2⟩, rfl⟩

theorem walk_pos {i k : ℕ} (hk : k < (g.syms i).length) :
    Walk (g.posFacts ρ (i, k)) (g.rn ρ i (g.off ρ i k)) (ρ ((g.syms i).getD k 0))
      (g.rn ρ i (g.off ρ i (k + 1))) := by
  have hle := off_le_len (g := g) (ρ := ρ) i (k + 1)
  have hsucc := off_succ (g := g) (ρ := ρ) hk
  have := walk_range (g := g) (ρ := ρ) i (ρ ((g.syms i).getD k 0)).length (g.off ρ i k)
    (by omega)
  rw [← hsucc, drop_off, drop_split hk, ev_cons, List.take_left' rfl] at this
  exact this

theorem chainOK_posOK : ∀ {P : List (ℕ × ℕ)}, g.chainOK P = true → ∀ p ∈ P, g.posOK p = true
  | [], h => by simp [chainOK] at h
  | [p], h => by simpa [chainOK] using h
  | p :: q :: r, h => by
    simp only [chainOK, Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1.1
    · exact chainOK_posOK h.2 x hx

theorem posOK_sound {p : ℕ × ℕ} (h : g.posOK p = true) :
    p.1 < g.n ∧ p.2 < (g.syms p.1).length := by
  simpa [posOK] using h

theorem posFacts_sub_packFacts {P : List (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ P) :
    g.posFacts ρ p ⊆ g.packFacts ρ P := by
  intro f hf
  exact Finset.mem_biUnion.mpr ⟨p, List.mem_toFinset.mpr hp, hf⟩

theorem packFacts_mono {P Q : List (ℕ × ℕ)} (h : ∀ p ∈ P, p ∈ Q) :
    g.packFacts ρ P ⊆ g.packFacts ρ Q := by
  intro f hf
  obtain ⟨p, hp, hfp⟩ := Finset.mem_biUnion.mp hf
  exact posFacts_sub_packFacts (h p (List.mem_toFinset.mp hp)) hfp

section WithHyp5

variable {Sg : Finset ℕ} {Lg : Finset (List ℕ)} (H : Hyp g ρ Sg Lg)
include H

theorem Hyp.chain_walk : ∀ (p : ℕ × ℕ) (r : List (ℕ × ℕ)), g.chainOK (p :: r) = true →
    ∃ v, Walk (g.packFacts ρ (p :: r)) (g.rn ρ p.1 (g.off ρ p.1 p.2))
      (ev ρ (g.label (p :: r))) v
  | p, [], h => by
    have hp := posOK_sound (g := g) (by simpa [chainOK] using h)
    refine ⟨g.rn ρ p.1 (g.off ρ p.1 (p.2 + 1)), ?_⟩
    have := walk_pos (g := g) (ρ := ρ) hp.2
    simp only [label, List.map_cons, List.map_nil, ev_cons, ev_nil, List.append_nil]
    exact walk_mono (posFacts_sub_packFacts (by simp)) this
  | p, q :: r, h => by
    have h' := h
    simp only [chainOK, Bool.and_eq_true] at h'
    obtain ⟨⟨hpok, hnext⟩, hrest⟩ := h'
    have hp := posOK_sound (g := g) hpok
    have hq := posOK_sound (g := g) (chainOK_posOK hrest q (by simp))
    obtain ⟨v, hv⟩ := Hyp.chain_walk q r hrest
    refine ⟨v, ?_⟩
    have h1 := walk_pos (g := g) (ρ := ρ) hp.2
    have hjoin : g.rn ρ p.1 (g.off ρ p.1 (p.2 + 1)) = g.rn ρ q.1 (g.off ρ q.1 q.2) := by
      unfold nextOK at hnext
      split_ifs at hnext with hlt
      · rw [beq_iff_eq] at hnext
        rw [hnext]
      · simp only [Bool.and_eq_true, beq_iff_eq] at hnext
        obtain ⟨hq0, hsd⟩ := hnext
        have hpe : p.2 + 1 = (g.syms p.1).length := by have := hp.2; omega
        rw [hpe, off_len, rn_len (H.len_pos hp.1), hq0, off_zero, rn_zero, hsd]
    simp only [label, List.map_cons, ev_cons]
    have h1' := walk_mono (posFacts_sub_packFacts (P := p :: q :: r) (by simp)) h1
    have hv' := walk_mono (packFacts_mono (P := q :: r) (Q := p :: q :: r)
      (fun x hx => List.mem_cons_of_mem _ hx)) hv
    rw [hjoin] at h1'
    exact walk_append h1' (by simpa [label] using hv')

omit H in
theorem packFacts_sub {P : List (ℕ × ℕ)} (h : g.chainOK P = true) :
    g.packFacts ρ P ⊆ g.D ρ := by
  intro f hf
  obtain ⟨p, hp, hfp⟩ := Finset.mem_biUnion.mp hf
  have hpo := posOK_sound (g := g) (chainOK_posOK h p (List.mem_toFinset.mp hp))
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hfp
  have := off_le_len (g := g) (ρ := ρ) p.1 (p.2 + 1)
  exact fact_mem_D hpo.1 (by have := (Finset.mem_Ico.mp ht).2; omega)

theorem Hyp.pack_walk {P : List (ℕ × ℕ)} (h : g.chainOK P = true) (hm : g.label P ∈ g.mws) :
    ∃ v, ∃ w ∈ Lg, WalkFrom (g.packFacts ρ P) v w := by
  obtain ⟨u, hu, hinf⟩ := H.mws _ hm
  cases P with
  | nil => simp [chainOK] at h
  | cons p r =>
    obtain ⟨v, hv⟩ := H.chain_walk p r h
    obtain ⟨v', hv'⟩ := walkFrom_infix hinf (walkFrom_iff.mpr ⟨v, hv⟩)
    exact ⟨v', u, hu, hv'⟩

theorem Hyp.posFacts_disj {p q : ℕ × ℕ} (hp : g.posOK p = true) (hq : g.posOK q = true)
    (hpq : p ≠ q) : Disjoint (g.posFacts ρ p) (g.posFacts ρ q) := by
  rw [Finset.disjoint_left]
  intro f hfp hfq
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hfp
  obtain ⟨t', ht', heq⟩ := Finset.mem_image.mp hfq
  have hp' := posOK_sound (g := g) hp
  have hq' := posOK_sound (g := g) hq
  have hl1 := off_le_len (g := g) (ρ := ρ) p.1 (p.2 + 1)
  have hl2 := off_le_len (g := g) (ρ := ρ) q.1 (q.2 + 1)
  rw [Finset.mem_Ico] at ht ht'
  obtain ⟨h1, h2⟩ := H.fact_inj hq'.1 (by omega) hp'.1 (by omega) heq
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  simp only at h1 h2 ht ht' hp' hq'
  subst h1 h2
  apply hpq
  rcases lt_trichotomy p2 q2 with hlt | heq | hlt
  · have := off_mono (g := g) (ρ := ρ) q1 (show p2 + 1 ≤ q2 by omega)
    omega
  · rw [heq]
  · have := off_mono (g := g) (ρ := ρ) q1 (show q2 + 1 ≤ p2 by omega)
    omega

theorem Hyp.packFacts_disj {P Q : List (ℕ × ℕ)} (hP : g.chainOK P = true)
    (hQ : g.chainOK Q = true) (hd : SG.disjB P Q = true) :
    Disjoint (g.packFacts ρ P) (g.packFacts ρ Q) := by
  unfold packFacts
  rw [Finset.disjoint_biUnion_left]
  intro p hp
  rw [Finset.disjoint_biUnion_right]
  intro q hq
  have hp' := List.mem_toFinset.mp hp
  have hq' := List.mem_toFinset.mp hq
  refine H.posFacts_disj (chainOK_posOK hP p hp') (chainOK_posOK hQ q hq') ?_
  rintro rfl
  simp only [disjB, List.all_eq_true] at hd
  have := hd p hp'
  simp [hq'] at this

end WithHyp5

theorem pairDisjB_sound : ∀ {Ps : List (List (ℕ × ℕ))}, SG.pairDisjB Ps = true →
    ∀ i j, i < j → j < Ps.length → SG.disjB (Ps.getD i []) (Ps.getD j []) = true
  | [], _, _, _, _, hj => by simp at hj
  | P :: Ps, h, i, j, hij, hj => by
    simp only [pairDisjB, Bool.and_eq_true, List.all_eq_true] at h
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        simp only [List.length_cons] at hj
        exact h.1 _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
      | succ i =>
        simp only [List.getD_cons_succ]
        exact pairDisjB_sound h.2 i j (by omega) (by simpa using hj)

/-! ### Assembling the gadget -/

/-- The letter of the endpoint facts. -/
def letA (g : SG) (ρ : ℕ → List ℕ) : ℕ := (g.wd ρ g.fin).getD 0 0

theorem packOK_sound (h : g.packOK = true) :
    g.packA.length = g.remIn.length + 1 ∧ g.packB.length = g.remIn.length ∧
    g.remOut.length = g.remIn.length ∧
    (∀ P ∈ g.packA ++ g.packB, g.chainOK P = true ∧ g.label P ∈ g.mws) ∧
    SG.pairDisjB g.packA = true ∧ SG.pairDisjB g.packB = true ∧
    (∀ P ∈ g.packB, (g.fin, 0) ∉ P ∧ (g.fout, 0) ∉ P) := by
  simp only [packOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, h2, h3, fun P hP => ⟨(h4 P hP).1, memB_sound (h4 P hP).2⟩, h5, h6, ?_⟩
  intro P hP
  have := h7 P hP
  simp only [Bool.not_eq_true'] at this
  exact ⟨by simpa using this.1, by simpa using this.2⟩

section WithHyp6

variable {Sg : Finset ℕ} {Lg : Finset (List ℕ)} (H : Hyp g ρ Sg Lg)
include H

theorem Hyp.end_syms : ∃ x, g.syms g.fin = [x] ∧ g.syms g.fout = [x] ∧ (ρ x).length = 1 := by
  obtain ⟨x, h1, h2, h3⟩ := H.pre.syms_end
  exact ⟨x, h1, h2, H.letters x h3⟩

theorem Hyp.len_fin : g.len ρ g.fin = 1 := by
  obtain ⟨x, h1, -, h3⟩ := H.end_syms
  simp [len, wd, h1, h3]

theorem Hyp.len_fout : g.len ρ g.fout = 1 := by
  obtain ⟨x, -, h2, h3⟩ := H.end_syms
  simp [len, wd, h2, h3]

theorem Hyp.fact_fin : g.fact ρ g.fin 0 = (2 * g.sIn, g.letA ρ, 2 * g.tIn) := by
  have hl := H.len_fin
  simp only [fact, letA, rn_zero, H.pre.src_fin, Prod.mk.injEq, true_and]
  rw [zero_add, ← hl, rn_len (by omega), H.pre.dst_fin]

theorem Hyp.fact_fout : g.fact ρ g.fout 0 = (2 * g.sOut, g.letA ρ, 2 * g.tOut) := by
  have hl := H.len_fout
  obtain ⟨x, h1, h2, -⟩ := H.end_syms
  have hw : g.wd ρ g.fout = g.wd ρ g.fin := by simp [wd, h1, h2]
  simp only [fact, letA, rn_zero, H.pre.src_fout, Prod.mk.injEq, true_and, hw]
  rw [zero_add, ← hl, rn_len (by omega), H.pre.dst_fout]

theorem Hyp.remSet_sub {rem : List (ℕ × ℕ)} (hrv : ∀ p ∈ rem, p.1 < g.n ∧
    p.2 < (g.syms p.1).length ∧ (g.syms p.1).getD p.2 0 ∈ g.letters) :
    g.remSet ρ rem ⊆ g.D ρ := by
  intro f hf
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hf)
  obtain ⟨h1, h2, h3⟩ := hrv p hp
  have hoff := off_succ (g := g) (ρ := ρ) h2
  rw [H.letters _ h3] at hoff
  have := off_le_len (g := g) (ρ := ρ) p.1 (p.2 + 1)
  exact fact_mem_D h1 (by omega)

omit H in
theorem remSet_card (rem : List (ℕ × ℕ)) : (g.remSet ρ rem).card ≤ rem.length :=
  (List.toFinset_card_le _).trans (by simp)

theorem Hyp.fact_not_mem_remSet {rem : List (ℕ × ℕ)} (hrv : ∀ p ∈ rem, p.1 < g.n ∧
    p.2 < (g.syms p.1).length ∧ (g.syms p.1).getD p.2 0 ∈ g.letters) {i t : ℕ}
    (hi : i < g.n) (ht : t < g.len ρ i) (havoid : ∀ p ∈ rem, p.1 ≠ i) :
    g.fact ρ i t ∉ g.remSet ρ rem := by
  intro hf
  obtain ⟨p, hp, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hf)
  obtain ⟨h1, h2, h3⟩ := hrv p hp
  have hoff := off_succ (g := g) (ρ := ρ) h2
  rw [H.letters _ h3] at hoff
  have := off_le_len (g := g) (ρ := ρ) p.1 (p.2 + 1)
  exact havoid p hp (H.fact_inj h1 (by omega) hi ht heq).1

omit H in
theorem remSet_rIn : g.remSet ρ g.rIn = insert (g.fact ρ g.fin 0) (g.remSet ρ g.remIn) := by
  simp [remSet, rIn, off_zero]

omit H in
theorem remSet_rOut :
    g.remSet ρ g.rOut = insert (g.fact ρ g.fout 0) (g.remSet ρ g.remOut) := by
  simp [remSet, rOut, off_zero]

theorem Hyp.not_mem_pack {P : List (ℕ × ℕ)} (hP : g.chainOK P = true) {i : ℕ} (hi : i < g.n)
    (hl : g.len ρ i = 1) (hs : (g.syms i).length = 1) (hnot : (i, 0) ∉ P) :
    g.fact ρ i 0 ∉ g.packFacts ρ P := by
  intro hf
  obtain ⟨p, hp, hfp⟩ := Finset.mem_biUnion.mp hf
  have hp' := List.mem_toFinset.mp hp
  have hpo := posOK_sound (g := g) (chainOK_posOK hP p hp')
  obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hfp
  rw [Finset.mem_Ico] at ht
  have := off_le_len (g := g) (ρ := ρ) p.1 (p.2 + 1)
  obtain ⟨h1, h2⟩ := H.fact_inj hpo.1 (by omega) hi (by omega) heq
  obtain ⟨p1, p2⟩ := p
  simp only at h1 h2 ht hpo
  subst h1 h2
  have hp2 : p2 = 0 := by omega
  subst hp2
  exact hnot hp'

end WithHyp6

section WithHyp7

variable {Sg : Finset ℕ} {Lg : Finset (List ℕ)} (H : Hyp g ρ Sg Lg)
include H

theorem Hyp.head_even {f : Fact} (hf : f ∈ g.D ρ) {m : ℕ} (hm : f.2.2 = 2 * m) :
    ∃ i < g.n, g.dst i = m ∧ f = g.fact ρ i (g.len ρ i - 1) ∧ 0 < g.len ρ i := by
  obtain ⟨i, hi, t, ht, rfl⟩ := mem_D.mp hf
  rw [fact_head] at hm
  have hp := H.len_pos hi
  have ht1 : t + 1 = g.len ρ i := by
    by_contra hne
    have := (rn_odd_iff (g := g) (ρ := ρ) (i := i) (j := t + 1) (by omega)).mpr
      ⟨by omega, by omega⟩
    omega
  rw [ht1, rn_len hp] at hm
  exact ⟨i, hi, by omega, by rw [show g.len ρ i - 1 = t by omega], hp⟩

/-- **A checked symbolic gadget realizes a gadget.** -/
def Hyp.toGadget : Gadget Sg Lg where
  D := g.D ρ
  a := g.letA ρ
  sIn := 2 * g.sIn
  tIn := 2 * g.tIn
  sOut := 2 * g.sOut
  tOut := 2 * g.tOut
  c := g.remIn.length
  sIn_ne_tIn := by have := H.pre.d1; omega
  sIn_ne_sOut := by have := H.pre.d2; omega
  sIn_ne_tOut := by have := H.pre.d3; omega
  tIn_ne_sOut := by have := H.pre.d4; omega
  tIn_ne_tOut := by have := H.pre.d5; omega
  sOut_ne_tOut := by have := H.pre.d6; omega
  fin_mem := by
    rw [← H.fact_fin]
    exact fact_mem_D H.pre.fin_lt (by rw [H.len_fin]; omega)
  fout_mem := by
    rw [← H.fact_fout]
    exact fact_mem_D H.pre.fout_lt (by rw [H.len_fout]; omega)
  tail_sIn := by
    intro f hf htail
    obtain ⟨i, hi, hsrc, rfl⟩ := tail_macro hf htail
    obtain ⟨h1, -⟩ := H.pre.edges i hi
    rw [h1 hsrc, H.fact_fin]
  tail_sOut := by
    intro f hf htail
    obtain ⟨i, hi, hsrc, rfl⟩ := tail_macro hf htail
    obtain ⟨-, h2, -⟩ := H.pre.edges i hi
    rw [h2 hsrc, H.fact_fout]
  head_sIn := by
    intro f hf hh
    obtain ⟨i, hi, hd, -⟩ := H.head_even hf hh
    exact (H.pre.edges i hi).2.2.1 hd
  head_sOut := by
    intro f hf hh
    obtain ⟨i, hi, hd, -⟩ := H.head_even hf hh
    exact (H.pre.edges i hi).2.2.2.1 hd
  head_tIn := by
    intro f hf hh
    obtain ⟨i, hi, hd, rfl, -⟩ := H.head_even hf hh
    have := (H.pre.edges i hi).2.2.2.2.1 hd
    subst this
    rw [H.len_fin, H.fact_fin]
  head_tOut := by
    intro f hf hh
    obtain ⟨i, hi, hd, rfl, -⟩ := H.head_even hf hh
    have := (H.pre.edges i hi).2.2.2.2.2 hd
    subst this
    rw [H.len_fout, H.fact_fout]
  label_mem := fun f hf => H.label_mem hf
  packA i := g.packFacts ρ (g.packA.getD i [])
  packA_sub := by
    intro i
    have hpk := packOK_sound H.parts.2.2.2.2.2.2.2.2.2.2.2
    have hi : (i : ℕ) < g.packA.length := by rw [hpk.1]; exact i.2
    rw [List.getD_eq_getElem _ _ hi]
    exact packFacts_sub (hpk.2.2.2.1 _ (List.mem_append_left _ (List.getElem_mem hi))).1
  packA_walk := by
    intro i
    have hpk := packOK_sound H.parts.2.2.2.2.2.2.2.2.2.2.2
    have hi : (i : ℕ) < g.packA.length := by rw [hpk.1]; exact i.2
    rw [List.getD_eq_getElem _ _ hi]
    have := hpk.2.2.2.1 _ (List.mem_append_left _ (List.getElem_mem hi))
    exact H.pack_walk this.1 this.2
  packA_disj := by
    intro i j hij
    have hpk := packOK_sound H.parts.2.2.2.2.2.2.2.2.2.2.2
    have hi : (i : ℕ) < g.packA.length := by rw [hpk.1]; exact i.2
    have hj : (j : ℕ) < g.packA.length := by rw [hpk.1]; exact j.2
    have hci := (hpk.2.2.2.1 _ (List.mem_append_left _ (List.getElem_mem hi))).1
    have hcj := (hpk.2.2.2.1 _ (List.mem_append_left _ (List.getElem_mem hj))).1
    rw [← List.getD_eq_getElem _ [] hi] at hci
    rw [← List.getD_eq_getElem _ [] hj] at hcj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact H.packFacts_disj hci hcj (pairDisjB_sound hpk.2.2.2.2.1 _ _ h hj)
    · exact (H.packFacts_disj hcj hci (pairDisjB_sound hpk.2.2.2.2.1 _ _ h hi)).symm
  packB i := g.packFacts ρ (g.packB.getD i [])
  packB_sub := by
    intro i
    have hpk := packOK_sound H.parts.2.2.2.2.2.2.2.2.2.2.2
    have hi : (i : ℕ) < g.packB.length := by rw [hpk.2.1]; exact i.2
    rw [List.getD_eq_getElem _ _ hi]
    exact packFacts_sub (hpk.2.2.2.1 _ (List.mem_append_right _ (List.getElem_mem hi))).1
  packB_walk := by
    intro i
    have hpk := packOK_sound H.parts.2.2.2.2.2.2.2.2.2.2.2
    have hi : (i : ℕ) < g.packB.length := by rw [hpk.2.1]; exact i.2
    rw [List.getD_eq_getElem _ _ hi]
    have := hpk.2.2.2.1 _ (List.mem_append_right _ (List.getElem_mem hi))
    exact H.pack_walk this.1 this.2
  packB_disj := by
    intro i j hij
    have hpk := packOK_sound H.parts.2.2.2.2.2.2.2.2.2.2.2
    have hi : (i : ℕ) < g.packB.length := by rw [hpk.2.1]; exact i.2
    have hj : (j : ℕ) < g.packB.length := by rw [hpk.2.1]; exact j.2
    have hci := (hpk.2.2.2.1 _ (List.mem_append_right _ (List.getElem_mem hi))).1
    have hcj := (hpk.2.2.2.1 _ (List.mem_append_right _ (List.getElem_mem hj))).1
    rw [← List.getD_eq_getElem _ [] hi] at hci
    rw [← List.getD_eq_getElem _ [] hj] at hcj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact H.packFacts_disj hci hcj (pairDisjB_sound hpk.2.2.2.2.2.1 _ _ h hj)
    · exact (H.packFacts_disj hcj hci (pairDisjB_sound hpk.2.2.2.2.2.1 _ _ h hi)).symm
  packB_fin := by
    intro i
    have hpk := packOK_sound H.parts.2.2.2.2.2.2.2.2.2.2.2
    have hi : (i : ℕ) < g.packB.length := by rw [hpk.2.1]; exact i.2
    rw [List.getD_eq_getElem _ _ hi, ← H.fact_fin]
    obtain ⟨x, h1, -, -⟩ := H.end_syms
    exact H.not_mem_pack
      (hpk.2.2.2.1 _ (List.mem_append_right _ (List.getElem_mem hi))).1 H.pre.fin_lt
      H.len_fin (by rw [h1]; rfl) (hpk.2.2.2.2.2.2 _ (List.getElem_mem hi)).1
  packB_fout := by
    intro i
    have hpk := packOK_sound H.parts.2.2.2.2.2.2.2.2.2.2.2
    have hi : (i : ℕ) < g.packB.length := by rw [hpk.2.1]; exact i.2
    rw [List.getD_eq_getElem _ _ hi, ← H.fact_fout]
    obtain ⟨x, -, h2, -⟩ := H.end_syms
    exact H.not_mem_pack
      (hpk.2.2.2.1 _ (List.mem_append_right _ (List.getElem_mem hi))).1 H.pre.fout_lt
      H.len_fout (by rw [h2]; rfl) (hpk.2.2.2.2.2.2 _ (List.getElem_mem hi)).2
  Sin := g.remSet ρ g.remIn
  Sout := g.remSet ρ g.remOut
  Sin_sub := H.remSet_sub fun p hp =>
    (remValid_sound H.parts.2.2.2.1).1 p (List.mem_cons_of_mem _ hp)
  Sout_sub := H.remSet_sub fun p hp =>
    (remValid_sound H.parts.2.2.2.2.1).1 p (List.mem_cons_of_mem _ hp)
  Sin_card := remSet_card _
  Sout_card := by
    have hpk := packOK_sound H.parts.2.2.2.2.2.2.2.2.2.2.2
    exact (remSet_card _).trans hpk.2.2.1.le
  Sin_fin := by
    rw [← H.fact_fin]
    refine H.fact_not_mem_remSet (fun p hp =>
      (remValid_sound H.parts.2.2.2.1).1 p (List.mem_cons_of_mem _ hp)) H.pre.fin_lt
      (by rw [H.len_fin]; omega) fun p hp => ?_
    have := H.parts.2.2.2.2.2.1
    simp only [List.all_eq_true, Bool.and_eq_true, bne_iff_ne] at this
    exact (this p hp).1
  Sin_fout := by
    rw [← H.fact_fout]
    refine H.fact_not_mem_remSet (fun p hp =>
      (remValid_sound H.parts.2.2.2.1).1 p (List.mem_cons_of_mem _ hp)) H.pre.fout_lt
      (by rw [H.len_fout]; omega) fun p hp => ?_
    have := H.parts.2.2.2.2.2.1
    simp only [List.all_eq_true, Bool.and_eq_true, bne_iff_ne] at this
    exact (this p hp).2
  Sout_fin := by
    rw [← H.fact_fin]
    refine H.fact_not_mem_remSet (fun p hp =>
      (remValid_sound H.parts.2.2.2.2.1).1 p (List.mem_cons_of_mem _ hp)) H.pre.fin_lt
      (by rw [H.len_fin]; omega) fun p hp => ?_
    have := H.parts.2.2.2.2.2.2.1
    simp only [List.all_eq_true, Bool.and_eq_true, bne_iff_ne] at this
    exact (this p hp).1
  Sout_fout := by
    rw [← H.fact_fout]
    refine H.fact_not_mem_remSet (fun p hp =>
      (remValid_sound H.parts.2.2.2.2.1).1 p (List.mem_cons_of_mem _ hp)) H.pre.fout_lt
      (by rw [H.len_fout]; omega) fun p hp => ?_
    have := H.parts.2.2.2.2.2.2.1
    simp only [List.all_eq_true, Bool.and_eq_true, bne_iff_ne] at this
    exact (this p hp).2
  safeIn := by
    rw [← H.fact_fin, ← remSet_rIn]
    exact H.residual_safe H.parts.2.2.2.2.2.2.2.1 H.parts.2.2.2.1 H.parts.2.2.2.2.2.2.2.2.2.1
  safeOut := by
    rw [← H.fact_fout, ← remSet_rOut]
    exact H.residual_safe H.parts.2.2.2.2.2.2.2.2.1 H.parts.2.2.2.2.1
      H.parts.2.2.2.2.2.2.2.2.2.2.1

end WithHyp7

end SG

end Res
