import Proof.Corr
import Proof.Align

/-! # Lists of blocks: ranges, factors and counts -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

variable {B : Type} [Language.wtile.Structure B] (es : List B)

/-- The encoded word. -/
def wd (blks : List (Blk B)) : List (Fin 8) := LDol :: (blksWord es blks ++ [LBang])

/-- The `k`-th block. -/
abbrev bk (blks : List (Blk B)) (k : ℕ) : Blk B := blks.getD k dblk

theorem blks_eq_range (blks : List (Blk B)) :
    blks = (List.range' 0 blks.length).map (bk blks) := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp [List.getElem?_eq_getElem h1]

theorem infix_range (blks : List (Blk B)) (i n : ℕ) (h : i + n ≤ blks.length) :
    blksWord es ((List.range' i n).map (bk blks)) <:+: wd es blks := by
  have e : List.range' 0 blks.length =
      List.range' 0 i ++ List.range' i n ++ List.range' (i + n) (blks.length - (i + n)) := by
    rw [List.append_assoc, List.range'_append_1 (s := i)]
    have := List.range'_append_1 (s := 0) (m := i) (n := n + (blks.length - (i + n)))
    simp only [zero_add] at this
    rw [this]
    congr 1
    omega
  refine ⟨LDol :: blksWord es ((List.range' 0 i).map (bk blks)),
    blksWord es ((List.range' (i + n) (blks.length - (i + n))).map (bk blks)) ++ [LBang], ?_⟩
  conv_rhs => rw [wd, blks_eq_range blks, e, List.map_append, List.map_append, blksWord_append,
    blksWord_append]
  simp only [List.cons_append, List.append_assoc]

theorem prefix_range (blks : List (Blk B)) (n : ℕ) (h : n ≤ blks.length) :
    LDol :: blksWord es ((List.range' 0 n).map (bk blks)) <:+: wd es blks := by
  have e : List.range' 0 blks.length = List.range' 0 n ++ List.range' n (blks.length - n) := by
    have := List.range'_append_1 (s := 0) (m := n) (n := blks.length - n)
    simp only [zero_add] at this
    rw [this]
    congr 1
    omega
  refine ⟨[], blksWord es ((List.range' n (blks.length - n)).map (bk blks)) ++ [LBang], ?_⟩
  conv_rhs => rw [wd, blks_eq_range blks, e, List.map_append, blksWord_append]
  simp only [List.nil_append, List.cons_append, List.append_assoc]

theorem count_H_cellWord (c : B → Bool × Bool) : (cellWord es c).count LH = 0 :=
  List.count_eq_zero.mpr fun h => by
    have := cellWord_noStart es c LH h
    simp [isStart] at this

theorem count_H_blkWord (b : Blk B) : (blkWord es b).count LH = if b.1 = true then 1 else 0 := by
  rw [blkWord, List.count_cons, count_H_cellWord]
  cases hb : b.1 <;> simp only [hb, startL_true, startL_false] <;> decide

theorem count_H_blksWord (l : List (Blk B)) :
    (blksWord es l).count LH = (l.filter fun b => b.1).length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [blksWord_cons, List.count_append, ih, count_H_blkWord]
    cases hb : b.1 <;> simp [hb, List.filter_cons] <;> omega

/-- `N` consecutive integers contain exactly one multiple of `N`. -/
theorem count_mult (N : ℕ) (hN : 0 < N) :
    ∀ a, ((List.range' a N).filter fun j => decide (j % N = 0)).length = 1 := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  intro a
  induction a with
  | zero =>
    rw [List.range'_succ, List.filter_cons_of_pos (by simp), List.length_cons]
    have : (List.range' (0 + 1) M).filter (fun j => decide (j % (M + 1) = 0)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro j hj
      rw [List.mem_range'_1] at hj
      rw [Nat.mod_eq_of_lt (by omega)]
      simp; omega
    rw [this]; rfl
  | succ a ih =>
    have h1 : List.range' a (M + 1 + 1) = a :: List.range' (a + 1) (M + 1) := List.range'_succ
    have h2 : List.range' a (M + 1 + 1) = List.range' a (M + 1) ++ [a + (M + 1)] := by
      rw [List.range'_concat]; simp
    have e : (a + (M + 1)) % (M + 1) = a % (M + 1) := Nat.add_mod_right _ _
    have := congrArg (fun l => (l.filter fun j => decide (j % (M + 1) = 0)).length) h2
    rw [h1] at this
    rw [List.filter_append, List.length_append, ih] at this
    by_cases ha : a % (M + 1) = 0
    · rw [List.filter_cons_of_pos (by simp [ha]), List.length_cons] at this
      rw [List.filter_singleton] at this
      simp [e, ha] at this
      omega
    · rw [List.filter_cons_of_neg (by simp [ha])] at this
      rw [List.filter_singleton] at this
      simp [e, ha] at this
      omega

theorem NoH.of {z : List (Fin 8)} (hl : ∀ ℓ ∈ z, isCell ℓ = true ∨ ℓ = LD ∨ ℓ = LH)
    (hc : z.count LH = 0) : NoH z := by
  intro ℓ hℓ
  rcases hl ℓ hℓ with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · subst h; exact absurd (List.count_pos_iff.mpr hℓ) (by omega)

theorem shapeV_of_count (v : List (Fin 8)) (hl : ∀ ℓ ∈ v, isCell ℓ = true ∨ ℓ = LD ∨ ℓ = LH)
    (hc : v.count LH = 1) (hh : ∃ ℓ v', v = ℓ :: v' ∧ isStart ℓ = true)
    (ht : ∃ v' ℓ, v = v' ++ [ℓ] ∧ isStart ℓ = true) : ShapeV v := by
  obtain ⟨x, z, rfl⟩ := List.append_of_mem (List.count_pos_iff.mp (by omega : 0 < v.count LH))
  have hc' := hc
  simp only [List.count_append, List.count_cons_self] at hc'
  have hx : LH ∉ x := fun h => by have := List.count_pos_iff.mpr h; omega
  have hcz : z.count LH = 0 := by omega
  have hz : NoH z := NoH.of (fun ℓ h => hl ℓ (by simp [h])) hcz
  have hxn : NoH x := NoH.of (fun ℓ h => hl ℓ (by simp [h])) (List.count_eq_zero_of_not_mem hx)
  -- the last letter
  have hzlast : z = [] ∨ ∃ z', z = z' ++ [LD] := by
    rcases List.eq_nil_or_concat z with rfl | ⟨z', ℓ, rfl⟩
    · exact Or.inl rfl
    · right
      obtain ⟨v', ℓ', hv, hs⟩ := ht
      rw [List.concat_eq_append] at hcz hv ⊢
      have : ℓ' = ℓ := by
        rw [show x ++ LH :: (z' ++ [ℓ]) = (x ++ LH :: z') ++ [ℓ] by simp] at hv
        have := (List.append_inj' hv rfl).2
        simp only [List.cons.injEq, and_true] at this
        exact this.symm
      subst this
      rcases (isStart_iff ℓ').mp hs with rfl | rfl
      · simp [List.count_append] at hcz
      · exact ⟨z', rfl⟩
  rcases x with _ | ⟨ℓ0, x'⟩
  · rcases hzlast with rfl | ⟨z', rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨z', fun ℓ h => hz ℓ (by simp [h]), by simp⟩)
  · obtain ⟨ℓ, v', hv, hs⟩ := hh
    simp only [List.cons_append, List.cons.injEq] at hv
    obtain ⟨rfl, -⟩ := hv
    have hℓ0 : ℓ0 = LD := by
      rcases (isStart_iff ℓ0).mp hs with rfl | rfl
      · exact absurd List.mem_cons_self hx
      · rfl
    subst hℓ0
    have hx' : NoH x' := fun ℓ h => hxn ℓ (List.mem_cons_of_mem _ h)
    rcases hzlast with rfl | ⟨z', rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨x', hx', by simp⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨x', z', hx', fun ℓ h => hz ℓ (by simp [h]), by simp⟩))

theorem count_of_shapeV {v : List (Fin 8)} (hv : ShapeV v) : v.count LH = 1 := by
  rcases hv with rfl | ⟨z, hz, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨x, z, hx, hz, rfl⟩
  · simp
  · simp [List.count_cons, List.count_append, hz.count, LH_ne_LD.symm]
  · simp [List.count_cons, List.count_append, hx.count, LH_ne_LD.symm]
  · simp [List.count_cons, List.count_append, hx.count, hz.count, LH_ne_LD.symm]

theorem shapeV_last {v : List (Fin 8)} (hv : ShapeV v) : ∃ v' ℓ, v = v' ++ [ℓ] ∧ isStart ℓ = true := by
  rcases hv with rfl | ⟨z, hz, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨x, z, hx, hz, rfl⟩
  · exact ⟨[], LH, rfl, rfl⟩
  · exact ⟨LH :: z, LD, by simp, rfl⟩
  · exact ⟨LD :: x, LH, by simp, rfl⟩
  · exact ⟨LD :: (x ++ LH :: z), LD, by simp, rfl⟩

end Proof
