import Proof.Succinct.Complete2

/-!
# Completeness: parsing rows
-/

namespace Proof

namespace Sys

variable {S : Sys}

open Sym

variable {w : List (Sym S.C)}

/-- A row ends with the address `2 ^ m - 1`. -/
theorem KWord.rowEnd (hw : KWord S w) {a : ℕ} (ha : a < 2 ^ S.m) {c : S.C} (hc : c ∈ S.cells)
    {z : Sym S.C} (hz : z ∈ [Sym.sep, Sym.stop]) {r : List (Sym S.C)}
    (h : S.bitsOf a ++ .cell c :: z :: r <:+ w) : a = 2 ^ S.m - 1 := by
  by_contra hne
  obtain ⟨j, hj, hbit⟩ : ∃ j < S.m, a.testBit j = false := by
    by_contra hcon
    push Not at hcon
    apply hne
    apply S.eq_of_testBit_eq_lt ha (by have := Nat.two_pow_pos S.m; omega)
    intro j hj
    rw [Nat.testBit_two_pow_sub_one]
    simpa [hj] using hcon j hj
  apply hw.noF ((S.bitsOf a).drop j ++ [.cell c, z]) ?_ S.f3Pat f3_mem_Fpats
  · rw [S.bitsOf_drop hj, hbit, f3Pat]
    have := PMatch.cons (S := S.zerosL) (T := S.bitsL) (a := .bit j false)
      (u := (S.bitsOf a).drop (j + 1)) (S.mem_zerosL.2 ⟨j, hj, rfl⟩)
      (S.mem_bitsL_of_mem_drop_bitsOf (List.prefix_refl _))
      (PMatch.cons (u := []) (v := [z]) (T := []) (S.mem_cellsL.2 ⟨c, hc, rfl⟩) (by simp)
        (PMatch.cons (u := []) (v := []) (T := []) hz (by simp) .nil))
    simpa using this
  · refine List.IsInfix.trans ⟨(S.bitsOf a).take j, r, ?_⟩ h.isInfix
    rw [← List.append_assoc, List.take_append_drop]; simp

/-- A row starts with the address `0`. -/
theorem KWord.rowStart (hw : KWord S w) {a : ℕ} {z : Sym S.C} (hz : z ∈ [Sym.start, Sym.sep])
    {r : List (Sym S.C)} (h : z :: (S.bitsOf a ++ r) <:+ w) (ha : a < 2 ^ S.m) : a = 0 := by
  by_contra hne
  obtain ⟨j, hj, hbit⟩ : ∃ j < S.m, a.testBit j = true := by
    by_contra hcon
    push Not at hcon
    apply hne
    apply S.eq_of_testBit_eq_lt ha (Nat.two_pow_pos _)
    intro j hj
    simpa using hcon j hj
  apply hw.noF (z :: ((List.range j).map (fun i => (Sym.bit i (a.testBit i) : Sym S.C)) ++
    [.bit j true])) ?_ S.f2Pat f2_mem_Fpats
  · rw [f2Pat]
    refine .cons hz ?_ ?_
    · intro y hy
      simp only [List.mem_map, List.mem_range] at hy
      obtain ⟨i, hi, rfl⟩ := hy
      exact S.bit_mem_bitsL (by omega)
    · exact PMatch.cons (u := []) (v := []) (S.mem_onesL.2 ⟨j, hj, rfl⟩) (by simp) .nil
  · refine List.IsPrefix.isInfix ⟨(S.bitsOf a).drop (j + 1) ++ r, ?_⟩ |>.trans h.isInfix
    conv_rhs => rw [S.bitsOf_split a hj, hbit]
    simp

/-- The rows of a word, from a cell on. -/
inductive Chain (S : Sys) : ℕ → List (Sym S.C) → Prop
  | next {a : ℕ} {c : S.C} {s : List (Sym S.C)} : a + 1 < 2 ^ S.m → c ∈ S.cells →
      Chain S (a + 1) s → Chain S a (S.bitsOf a ++ .cell c :: s)
  | blockEnd {a : ℕ} {c : S.C} {s : List (Sym S.C)} : a + 1 = 2 ^ S.m → c ∈ S.cells →
      Chain S 0 s → Chain S a (S.bitsOf a ++ .cell c :: .sep :: s)
  | finish {a : ℕ} {c : S.C} : a + 1 = 2 ^ S.m → c ∈ S.cells →
      Chain S a (S.bitsOf a ++ [.cell c, .stop])

theorem Chain.head {a : ℕ} {s : List (Sym S.C)} (h : Chain S a s) :
    ∃ c r, s = S.bitsOf a ++ .cell c :: r := by
  cases h with
  | next _ _ _ => exact ⟨_, _, rfl⟩
  | blockEnd _ _ _ => exact ⟨_, _, rfl⟩
  | finish _ _ => exact ⟨_, _, rfl⟩

theorem KWord.parse (hw : KWord S w) (hm : 1 ≤ S.m) :
    ∀ n (s : List (Sym S.C)), s.length ≤ n → s <:+ w → (∃ b s0, s = .bit 0 b :: s0) →
      ∃ a < 2 ^ S.m, Chain S a s := by
  intro n
  induction n with
  | zero => rintro s hs - ⟨b, s0, rfl⟩; simp at hs
  | succ n ih =>
    rintro s hs hsw ⟨b, s0, h0⟩
    obtain ⟨a, ha, c, hc, s1, rfl⟩ := hw.readUnit hm hsw h0
    have hsuf1 : Sym.cell c :: s1 <:+ w := (List.suffix_append _ _).trans hsw
    obtain ⟨y, s2, rfl⟩ := hw.next hsuf1 (by simp)
    have hy : y ∈ S.bitPair 0 ++ [.sep, .stop] := hw.bigram hsuf1 S.cellsL _
      (f1_mem_Fpats (by simp [f1Pats])) (S.mem_cellsL.2 ⟨c, hc, rfl⟩)
    have hlen : (y :: s2).length ≤ n := by simp at hs ⊢; omega
    have hsuf2 : y :: s2 <:+ w := (List.suffix_cons _ _).trans hsuf1
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with hy | rfl | rfl
    · obtain ⟨b', rfl⟩ := S.mem_bitPair.1 hy
      obtain ⟨a', ha', hch⟩ := ih _ hlen hsuf2 ⟨b', s2, rfl⟩
      obtain ⟨c', r, hr⟩ := hch.head
      rw [hr] at hsw
      obtain ⟨hlt, rfl⟩ := hw.counter hm ha ha' hc hsw
      exact ⟨a, ha, hr ▸ .next hlt hc (hr ▸ hch)⟩
    · have hsuf3 : s2 <:+ w := (List.suffix_cons _ _).trans hsuf2
      obtain ⟨y2, s3, rfl⟩ := hw.next hsuf2 (by simp)
      have hy2 : y2 ∈ S.bitPair 0 := hw.bigram hsuf2 [.sep] _
        (f1_mem_Fpats (by simp [f1Pats])) (by simp)
      obtain ⟨b2, rfl⟩ := S.mem_bitPair.1 hy2
      obtain ⟨a'', ha'', hch⟩ := ih _ (by simp at hlen ⊢; omega) hsuf3 ⟨b2, s3, rfl⟩
      obtain ⟨c'', r, hr⟩ := hch.head
      have h0' : a'' = 0 := hw.rowStart (z := .sep) (by simp) (r := .cell c'' :: r)
        (by rw [← hr]; exact hsuf2) ha''
      subst h0'
      have hend := hw.rowEnd ha hc (z := .sep) (by simp) hsw
      exact ⟨a, ha, .blockEnd (by omega) hc hch⟩
    · obtain rfl := hw.stop_suffix hsuf2
      have hend := hw.rowEnd ha hc (z := .stop) (by simp) hsw
      exact ⟨a, ha, .finish (by omega) hc⟩

theorem Chain.blocks {a : ℕ} {s : List (Sym S.C)} (h : Chain S a s) :
    ∃ cs bs, s = S.blockFrom cs a ++ S.after bs ∧ cs.length + a = 2 ^ S.m ∧
      (∀ b ∈ bs, b.length = 2 ^ S.m) ∧ (∀ c ∈ cs, c ∈ S.cells) ∧
      (∀ b ∈ bs, ∀ c ∈ b, c ∈ S.cells) := by
  induction h with
  | @next a c s hlt hc _ ih =>
    obtain ⟨cs, bs, rfl, hl, hbs, hcs, hbc⟩ := ih
    refine ⟨c :: cs, bs, by simp [blockFrom], by simp; omega, hbs, ?_, hbc⟩
    intro x hx; simp only [List.mem_cons] at hx; rcases hx with rfl | hx
    · exact hc
    · exact hcs x hx
  | @blockEnd a c s hlt hc _ ih =>
    obtain ⟨cs, bs, rfl, hl, hbs, hcs, hbc⟩ := ih
    refine ⟨[c], cs :: bs, by simp [blockFrom, after], by simp; omega, ?_, by simpa using hc, ?_⟩
    · intro b hb; simp only [List.mem_cons] at hb; rcases hb with rfl | hb
      · simpa using hl
      · exact hbs b hb
    · intro b hb; simp only [List.mem_cons] at hb; rcases hb with rfl | hb
      · exact hcs
      · exact hbc b hb
  | @finish a c hlt hc =>
    exact ⟨[c], [], by simp [blockFrom, after], by simp; omega, by simp, by simpa using hc,
      by simp⟩

/-- **Parsing.** A word of `K` without local errors is the word of a table of the right shape. -/
theorem KWord.exists_table (hw : KWord S w) (hm : 1 ≤ S.m) :
    ∃ B, w = S.wordOf B ∧ Shape S B := by
  obtain ⟨w', rfl⟩ := hw.start
  obtain ⟨y, w'', rfl⟩ := hw.next (List.suffix_refl _) (by simp)
  have hy : y ∈ S.bitPair 0 := hw.bigram (List.suffix_refl _) [.start] _
    (f1_mem_Fpats (by simp [f1Pats])) (by simp)
  obtain ⟨b, rfl⟩ := S.mem_bitPair.1 hy
  obtain ⟨a, ha, hch⟩ := hw.parse hm _ _ le_rfl (List.suffix_cons _ _) ⟨b, w'', rfl⟩
  obtain ⟨c, r, hr⟩ := hch.head
  have h0 : a = 0 := hw.rowStart (z := .start) (by simp) (r := .cell c :: r)
    (by rw [← hr]) ha
  subst h0
  obtain ⟨cs, bs, he, hl, hbs, hcs, hbc⟩ := hch.blocks
  refine ⟨cs :: bs, ?_, ⟨hm, by simp, ?_, ?_⟩⟩
  · rw [he]; simp [wordOf, tailFrom]
  · intro x hx; simp only [List.mem_cons] at hx; rcases hx with rfl | hx
    · simpa using hl
    · exact hbs x hx
  · intro x hx; simp only [List.mem_cons] at hx; rcases hx with rfl | hx
    · exact hcs
    · exact hbc x hx

end Sys

end Proof
