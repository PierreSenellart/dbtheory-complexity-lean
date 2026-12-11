import Proof.Succinct.Soundness

/-!
# Completeness: parsing a word without local errors
-/

namespace Proof

namespace Sys

variable {S : Sys}

open Sym

/-- The facts about a word of `K` without local errors used by the parser. -/
structure KWord (S : Sys) (w : List (Sym S.C)) : Prop where
  start : ∃ w', w = .start :: w'
  stop : ∃ w0, w = w0 ++ [.stop] ∧ .stop ∉ w0
  alph : ∀ x ∈ w, x ∈ S.alph
  noF : ∀ f, f <:+: w → ∀ pat ∈ S.Fpats, ¬ PMatch pat f

variable {w : List (Sym S.C)}

theorem KWord.stop_suffix (hw : KWord S w) {s : List (Sym S.C)} (hs : .stop :: s <:+ w) :
    s = [] := by
  obtain ⟨w0, rfl, h0⟩ := hw.stop
  obtain ⟨p, hp⟩ := hs
  rcases List.append_eq_append_iff.1 hp with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
  · rcases as with _ | ⟨a, as⟩
    · simp only [List.nil_append, List.cons.injEq] at h2; exact h2.2
    · simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, -⟩ := h2
      exact absurd (by rw [h1]; simp) h0
  · rcases bs with _ | ⟨b, bs⟩
    · simp only [List.nil_append, List.cons.injEq] at h2; exact h2.2.symm
    · simp only [List.cons_append, List.cons.injEq] at h2
      have := congrArg List.length h2.2
      simp at this

theorem KWord.single_suffix (hw : KWord S w) {x : Sym S.C} (hs : [x] <:+ w) : x = .stop := by
  obtain ⟨w0, rfl, h0⟩ := hw.stop
  obtain ⟨p, hp⟩ := hs
  have := congrArg List.getLast? hp
  simpa using this

theorem KWord.next (hw : KWord S w) {x : Sym S.C} {s : List (Sym S.C)} (hs : x :: s <:+ w)
    (hx : x ≠ .stop) : ∃ y s', s = y :: s' := by
  rcases s with _ | ⟨y, s'⟩
  · exact absurd (hw.single_suffix hs) hx
  · exact ⟨y, s', rfl⟩

theorem KWord.mem_alph (hw : KWord S w) {s : List (Sym S.C)} (hs : s <:+ w) {x : Sym S.C}
    (hx : x ∈ s) : x ∈ S.alph :=
  hw.alph x (hs.subset hx)

theorem KWord.noF' (hw : KWord S w) {f s : List (Sym S.C)} (hf : f <+: s) (hs : s <:+ w) :
    ∀ pat ∈ S.Fpats, ¬ PMatch pat f :=
  hw.noF f (hf.isInfix.trans hs.isInfix)

theorem f1_mem_Fpats {pat : S.Pat} (h : pat ∈ S.f1Pats) : pat ∈ S.Fpats := by
  simp only [Fpats, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl h)))

theorem f2_mem_Fpats : S.f2Pat ∈ S.Fpats := by
  simp [Fpats]

theorem f3_mem_Fpats : S.f3Pat ∈ S.Fpats := by
  simp [Fpats]

theorem f4_mem_Fpats {pat : S.Pat} (h : pat ∈ S.f4Pats) : pat ∈ S.Fpats := by
  simp only [Fpats, List.mem_append]; exact Or.inl (Or.inl (Or.inr h))

theorem f5_mem_Fpats {x : S.C} (h : x ∈ S.cells) : S.f5Pat x ∈ S.Fpats := by
  simp only [Fpats, List.mem_append, List.mem_map]; exact Or.inl (Or.inr ⟨x, h, rfl⟩)

theorem f6_mem_Fpats {pat : S.Pat} (h : pat ∈ S.f6Pats) : pat ∈ S.Fpats := by
  simp only [Fpats, List.mem_append]; exact Or.inr h

/-- A bigram allowed after `x`. -/
theorem KWord.bigram (hw : KWord S w) {x y : Sym S.C} {s : List (Sym S.C)}
    (hs : x :: y :: s <:+ w) (A A' : List (Sym S.C)) (hpat : [(A, []), (S.notIn A', [])] ∈ S.Fpats)
    (hx : x ∈ A) : y ∈ A' := by
  by_contra hy
  apply hw.noF' (f := [x, y]) (s := x :: y :: s) (by simp) hs _ hpat
  exact pmatch_two_iff.2 ⟨x, hx, y, (S.mem_notIn).2 ⟨hw.mem_alph hs (by simp), hy⟩, rfl⟩

/-! ### Reading an address -/

theorem KWord.readBits (hw : KWord S w) {s : List (Sym S.C)} (hs : s <:+ w) {b : Bool}
    {s0 : List (Sym S.C)} (h0 : s = .bit 0 b :: s0) :
    ∀ j ≤ S.m, 0 < j → ∃ a < 2 ^ j, ∃ x r, s = (List.range (j - 1)).map
      (fun i => (Sym.bit i (a.testBit i) : Sym S.C)) ++ .bit (j - 1) x :: r ∧
      a.testBit (j - 1) = x := by
  intro j hj hj0
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · refine ⟨if b then 1 else 0, by cases b <;> simp, b, s0, by simp [h0], ?_⟩
      cases b <;> simp
    · obtain ⟨a, ha, x, r, hsr, hx⟩ := ih (by omega) hjpos
      -- the bit after `bit (j - 1) x`
      have hsuf : Sym.bit (j - 1) x :: r <:+ w := by
        rw [hsr] at hs; exact (List.suffix_append _ _).trans hs
      obtain ⟨y, r', rfl⟩ := hw.next hsuf (by simp)
      have hy : y ∈ S.bitPair j := by
        have := hw.bigram hsuf (S.bitPair (j - 1)) (S.bitPair (j - 1 + 1))
          (f1_mem_Fpats (by
            simp only [f1Pats, List.mem_append, List.mem_map, List.mem_range]
            exact Or.inr ⟨j - 1, by omega, rfl⟩)) (by simp [bitPair])
        rwa [show j - 1 + 1 = j by omega] at this
      obtain ⟨b', rfl⟩ := (S.mem_bitPair).1 hy
      refine ⟨if b' then 2 ^ j + a else a, ?_, b', r', ?_, ?_⟩
      · split_ifs <;> (rw [pow_succ]; omega)
      · rw [hsr]
        simp only [Nat.add_sub_cancel]
        rw [show j = (j - 1) + 1 by omega, List.range_succ, List.map_append, List.append_assoc]
        simp only [List.map_singleton, List.singleton_append, show j - 1 + 1 - 1 = j - 1 by omega]
        congr 1
        · apply List.map_congr_left
          intro i hi
          simp only [List.mem_range] at hi
          split_ifs
          · rw [Nat.testBit_two_pow_add_gt (by omega)]
          · rfl
        · congr 1
          split_ifs
          · rw [Nat.testBit_two_pow_add_gt (by omega), hx]
          · rw [hx]
      · simp only [Nat.add_sub_cancel]
        split_ifs with hb'
        · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow ha]; simp [hb']
        · rw [Nat.testBit_lt_two_pow ha]; simp [hb']

theorem KWord.readUnit (hw : KWord S w) (hm : 1 ≤ S.m) {s : List (Sym S.C)} (hs : s <:+ w)
    {b : Bool} {s0 : List (Sym S.C)} (h0 : s = .bit 0 b :: s0) :
    ∃ a < 2 ^ S.m, ∃ c ∈ S.cells, ∃ s', s = S.bitsOf a ++ .cell c :: s' := by
  obtain ⟨a, ha, x, r, hsr, hx⟩ := hw.readBits hs h0 S.m le_rfl hm
  have hbits : S.bitsOf a = (List.range (S.m - 1)).map
      (fun i => (Sym.bit i (a.testBit i) : Sym S.C)) ++ [.bit (S.m - 1) x] := by
    rw [bitsOf, show S.m = (S.m - 1) + 1 by omega, List.range_succ, List.map_append]
    simp [hx]
  have hsuf : Sym.bit (S.m - 1) x :: r <:+ w := by
    rw [hsr] at hs; exact (List.suffix_append _ _).trans hs
  obtain ⟨y, r', rfl⟩ := hw.next hsuf (by simp)
  have hy : y ∈ S.cellsL := hw.bigram hsuf (S.bitPair (S.m - 1)) S.cellsL
    (f1_mem_Fpats (by simp [f1Pats])) (by simp [bitPair])
  obtain ⟨c, hc, rfl⟩ := (S.mem_cellsL).1 hy
  exact ⟨a, ha, c, hc, r', by rw [hsr, hbits]; simp⟩

end Sys

end Proof
