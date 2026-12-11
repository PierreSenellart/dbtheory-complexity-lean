import Proof.Run

/-!
# What the machine computes
-/

namespace Proof.TM

open Turing Proof

/-! ### The accumulator -/

/-- Value of a list of symbols, least significant first. -/
def valO (l : List (Option Bool)) : ℕ := l.foldr (fun b n => 2 * n + if b = some true then 1 else 0) 0

theorem valO_nil : valO [] = 0 := rfl

theorem valO_cons (b : Option Bool) (l : List (Option Bool)) :
    valO (b :: l) = 2 * valO l + if b = some true then 1 else 0 := rfl

theorem valO_append (l1 l2 : List (Option Bool)) :
    valO (l1 ++ l2) = valO l1 + 2 ^ l1.length * valO l2 := by
  induction l1 with
  | nil => simp [valO_nil]
  | cons b l ih => rw [List.cons_append, valO_cons, valO_cons, ih, List.length_cons, pow_succ]; ring

theorem valO_rep_one (c : ℕ) : valO (List.replicate c MK) + 1 = 2 ^ c := by
  induction c with
  | zero => rfl
  | succ c ih => rw [List.replicate_succ, valO_cons, if_pos rfl, pow_succ]; omega

theorem valO_rep_zero (c : ℕ) : valO (List.replicate c (some false)) = 0 := by
  induction c with
  | zero => rfl
  | succ c ih => rw [List.replicate_succ, valO_cons, ih]; simp

theorem valO_head_tail (a : List (Option Bool)) :
    valO a = (if a.head? = some MK then 1 else 0) + 2 * valO a.tail := by
  cases a with
  | nil => rfl
  | cons b t => rw [valO_cons]; simp [MK]; omega

theorem incL_split (l : List (Option Bool)) :
    l = List.replicate (l.takeWhile (· == MK)).length MK ++ l.drop (l.takeWhile (· == MK)).length := by
  conv_lhs => rw [← List.takeWhile_append_dropWhile (p := (· == MK)) (l := l)]
  rw [dropWhile_eq_drop]
  congr 1
  rw [List.eq_replicate_iff]
  refine ⟨rfl, fun b hb => ?_⟩
  have := List.mem_takeWhile_imp hb; simpa using this

theorem valO_incL (l : List (Option Bool)) : valO (incL l) = valO l + 1 := by
  set c := (l.takeWhile (· == MK)).length
  have hs := incL_split l
  have hr : (l.drop c).head? ≠ some MK := by
    rw [← dropWhile_eq_drop]
    intro h
    have := List.head?_dropWhile_not (p := (· == MK)) (l := l)
    rw [h] at this; simp at this
  have h1 := valO_head_tail (l.drop c)
  rw [if_neg hr, zero_add] at h1
  have h2 : valO l = valO (List.replicate c MK) + 2 ^ c * valO (l.drop c) := by
    conv_lhs => rw [hs]
    rw [valO_append, List.length_replicate]
  have hi : incL l = List.replicate c (some false) ++ MK :: (l.drop c).tail := rfl
  rw [hi, valO_append, valO_rep_zero, List.length_replicate, valO_cons, if_pos rfl, h2, h1]
  have := valO_rep_one c
  rw [mul_add, mul_one]
  omega

theorem valO_incL_iter (n : ℕ) (l : List (Option Bool)) : valO (incL^[n] l) = valO l + n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih, valO_incL]; omega

theorem incL_none (l : List (Option Bool)) (h : none ∉ l) : none ∉ incL l := by
  unfold incL
  intro hm
  simp only [List.mem_append, List.mem_replicate, List.mem_cons] at hm
  rcases hm with ⟨-, h1⟩ | h1 | h1
  · simp at h1
  · simp [MK] at h1
  · exact h (List.mem_of_mem_drop (List.mem_of_mem_tail h1))

theorem incL_iter_none (n : ℕ) (l : List (Option Bool)) (h : none ∉ l) : none ∉ incL^[n] l := by
  induction n generalizing l with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih _ (incL_none l h)

theorem accIter_succ' (ds : List ℕ) (m : ℕ) : ∀ (j : ℕ) (p : List (Option Bool) × List (Option Bool)),
    accIter ds j (m + 1) p = accStep ds (j + m) (accIter ds j m p) := by
  induction m with
  | zero => intro j p; rfl
  | succ m ih =>
    intro j p
    rw [accIter, ih (j + 1), accIter, show j + 1 + m = j + (m + 1) by omega]

theorem acc_inv (ds : List ℕ) (j : ℕ) (hj : 1 ≤ j) :
    2 * valO (accIter ds 0 j ([], [])).2.reverse + 2 ^ j * valO (accIter ds 0 j ([], [])).1 =
      ∑ i ∈ Finset.Ico 1 j, ds.count i * 2 ^ i ∧
    (accIter ds 0 j ([], [])).2.length = j - 1 ∧
    none ∉ (accIter ds 0 j ([], [])).1 ∧ none ∉ (accIter ds 0 j ([], [])).2 := by
  induction j, hj using Nat.le_induction with
  | base => simp [accIter, accStep, shiftH, shiftL, valO_nil]
  | succ j hj ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    rw [accIter_succ', zero_add]
    set p := accIter ds 0 j ([], [])
    have hj0 : j ≠ 0 := by omega
    simp only [accStep, shiftH, shiftL, if_neg hj0]
    set a := incL^[ds.count j] p.1
    have ha : valO a = valO p.1 + ds.count j := valO_incL_iter _ _
    have hna : none ∉ a := incL_iter_none _ _ i3
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.reverse_cons, valO_append, Finset.sum_Ico_succ_top hj, ← i1]
      simp only [List.length_reverse, i2, valO_cons, valO_nil]
      have ht := valO_head_tail a
      have hh : (if a.head?.getD (some false) = some true then 1 else 0) =
          (if a.head? = some MK then 1 else 0) := by
        cases a.head? with
        | none => simp [MK]
        | some b => simp [MK]
      rw [hh]
      have e : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
      have e2 : 2 ^ j = 2 * 2 ^ (j - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [e]
      set H := (if a.head? = some MK then 1 else 0)
      have f1 : 2 ^ j * valO a = 2 ^ j * H + 2 * 2 ^ j * valO a.tail := by rw [ht]; ring
      have f2 : 2 ^ j * valO a = 2 ^ j * valO p.1 + ds.count j * 2 ^ j := by rw [ha]; ring
      have f3 : 2 * (2 ^ (j - 1) * H) = 2 ^ j * H := by rw [e2]; ring
      simp only [mul_zero, zero_add]
      linarith
    · simp [i2]; omega
    · exact fun h => hna (List.mem_of_mem_tail h)
    · intro h
      rw [List.mem_cons] at h
      rcases h with h | h
      · cases hh : a.head? with
        | none => rw [hh] at h; simp at h
        | some b =>
          rw [hh] at h; simp at h
          exact hna (by subst h; exact List.mem_of_mem_head? hh)
      · exact i4 h

end Proof.TM

namespace Proof.TM

open Turing Proof

/-! ### The automaton -/

/-- The automaton state of a core. -/
def bOf (c : Core) : BSt := ⟨c.bS, c.bC.val, c.bO⟩

/-- A core at the start of a level. -/
def clean (j : ℕ) (c : Core) : Prop :=
  c.j4.val = j % 4 ∧ c.hJ = false ∧ c.h0 = false ∧ c.occ = false ∧ c.sc = 0 ∧ c.more = false

theorem addb_val (m : Fin 3) (b : Bool) : (addb m b).val = min 2 (m.val + if b then 1 else 0) := by
  unfold addb inc3
  cases b <;> simp
  · omega
  · split_ifs with h <;> simp_all <;> omega

theorem add3_val (m n : Fin 3) : (add3 m n).val = min 2 (m.val + n.val) := by
  unfold add3; split_ifs with h <;> simp <;> omega

theorem fold_eCore (j : ℕ) (ds : List ℕ) : ∀ (c : Core) (st : Bool × Bool × ℕ),
    c.hJ = st.1 → c.h0 = st.2.1 → c.sc.val = min 2 st.2.2 →
    (ds.foldl (fun c d => eCore j d c) c).hJ = (ds.foldl (covStep j) st).1 ∧
    (ds.foldl (fun c d => eCore j d c) c).h0 = (ds.foldl (covStep j) st).2.1 ∧
    (ds.foldl (fun c d => eCore j d c) c).sc.val = min 2 (ds.foldl (covStep j) st).2.2 ∧
    (ds.foldl (fun c d => eCore j d c) c).j4 = c.j4 ∧
    (ds.foldl (fun c d => eCore j d c) c).occ = (c.occ || ds.any (fun d => decide (d = j))) ∧
    bOf (ds.foldl (fun c d => eCore j d c) c) = bOf c := by
  induction ds with
  | nil => intro c st h1 h2 h3; simp [h1, h2, h3]
  | cons d ds ih =>
    intro c st h1 h2 h3
    rw [List.foldl_cons, List.foldl_cons]
    by_cases hd : j < d
    · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ih (eCore j d c) (covStep j st d)
        (by rw [covStep_lt _ hd]; unfold eCore; rw [if_pos hd])
        (by rw [covStep_lt _ hd]; unfold eCore; rw [if_pos hd])
        (by rw [covStep_lt _ hd]; unfold eCore; rw [if_pos hd]; simp only; rw [addb_val, h3, h1, h2]
            split_ifs <;> omega)
      refine ⟨e1, e2, e3, ?_, ?_, ?_⟩
      · rw [e4]; unfold eCore; rw [if_pos hd]
      · rw [e5]; unfold eCore; rw [if_pos hd]; simp [show d ≠ j by omega]
      · rw [e6]; unfold eCore; rw [if_pos hd]; rfl
    · by_cases hdj : d = j
      · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ih (eCore j d c) (covStep j st d)
          (by rw [covStep_ge _ hd]; unfold eCore; rw [if_neg hd, if_pos hdj]; simp [hdj])
          (by rw [covStep_ge _ hd]; unfold eCore; rw [if_neg hd, if_pos hdj]; simp [h2])
          (by rw [covStep_ge _ hd]; unfold eCore; rw [if_neg hd, if_pos hdj]; exact h3)
        refine ⟨e1, e2, e3, ?_, ?_, ?_⟩
        · rw [e4]; unfold eCore; rw [if_neg hd, if_pos hdj]
        · rw [e5]; unfold eCore; rw [if_neg hd, if_pos hdj]; simp [hdj]
        · rw [e6]; unfold eCore; rw [if_neg hd, if_pos hdj]; rfl
      · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ih (eCore j d c) (covStep j st d)
          (by rw [covStep_ge _ hd]; unfold eCore; rw [if_neg hd, if_neg hdj]; simp [hdj, h1])
          (by rw [covStep_ge _ hd]; unfold eCore; rw [if_neg hd, if_neg hdj]; simp [h2])
          (by rw [covStep_ge _ hd]; unfold eCore; rw [if_neg hd, if_neg hdj]; exact h3)
        refine ⟨e1, e2, e3, ?_, ?_, ?_⟩
        · rw [e4]; unfold eCore; rw [if_neg hd, if_neg hdj]
        · rw [e5]; unfold eCore; rw [if_neg hd, if_neg hdj]; simp [hdj]
        · rw [e6]; unfold eCore; rw [if_neg hd, if_neg hdj]; rfl

theorem fin3_beq_one (b : Fin 3) : (b == 1) = (b.val == 1) := by fin_cases b <;> rfl

theorem level_clean (j : ℕ) (ds : List ℕ) (c : Core) (hc : clean j c) :
    clean (j + 1) (levelC j ds c) ∧
      bOf (levelC j ds c) = bstep (decide (0 < ds.count j)) (covCount j ds) j (bOf c) := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := fold_eCore j ds c (false, false, 0) c2 c3 (by rw [c5]; rfl)
  set f := ds.foldl (fun c d => eCore j d c) c
  have hsc : (closeSegC f).sc.val = min 2 (covCount j ds) := by
    unfold closeSegC covCount covFin
    simp only
    rw [addb_val, e3, e1, e2]
    split_ifs <;> omega
  have hocc : (closeSegC f).occ = decide (0 < ds.count j) := by
    unfold closeSegC; simp only; rw [e5, c4]
    rw [Bool.false_or, Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq, List.count_pos_iff]
    constructor
    · rintro ⟨d, hd, e⟩; simp only [decide_eq_true_eq] at e; subst e; exact hd
    · intro h; exact ⟨j, h, by simp⟩
  have hj4 : (closeSegC f).j4 = c.j4 := by unfold closeSegC; exact e4
  have hb : bOf (closeSegC f) = bOf c := by rw [← e6]; rfl
  refine ⟨⟨?_, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  · unfold levelC b7C
    simp only
    have : (bupdC (closeSegC f)).j4 = (closeSegC f).j4 := by unfold bupdC; split_ifs <;> rfl
    rw [this, hj4, Fin.val_add, c1]
    simp
  · unfold levelC
    have hb7 : bOf (b7C (bupdC (closeSegC f))) = bOf (bupdC (closeSegC f)) := rfl
    rw [hb7]
    set g := closeSegC f
    unfold bupdC bstep
    have hj41 : (g.j4 = 1) ↔ j % 4 = 1 := by rw [hj4, Fin.ext_iff, c1]; simp
    have hj42 : (g.j4 = 2) ↔ j % 4 = 2 := by rw [hj4, Fin.ext_iff, c1]; simp
    by_cases h1 : j % 4 = 1
    · rw [if_pos (hj41.mpr h1), if_pos h1, hocc]
      by_cases ho : 0 < ds.count j
      · simp only [ho, decide_true, if_true]
        rw [← hb]; simp [bOf, fin3_beq_one]
      · simp only [ho, decide_false, if_false, Bool.false_eq_true]; exact hb
    · rw [if_neg (fun h => h1 (hj41.mp h)), if_neg h1]
      by_cases h2 : j % 4 = 2
      · rw [if_pos (hj42.mpr h2), if_pos h2]
        have hsc' : g.sc ≠ 0 ↔ 0 < covCount j ds := by
          rw [Ne, Fin.ext_iff, hsc]; simp
        by_cases hcv : 0 < covCount j ds
        · rw [if_pos (hsc'.mpr hcv), if_pos hcv, ← hb]
          simp only [bOf, BSt.mk.injEq, add3_val, hsc, true_and]
          exact ⟨by omega, trivial⟩
        · rw [if_neg (fun h => hcv (hsc'.mp h)), if_neg hcv]; exact hb
      · rw [if_neg (fun h => h2 (hj42.mp h)), if_neg h2]; exact hb

theorem levelsC_spec (ds : List ℕ) (m : ℕ) : ∀ (j : ℕ) (c : Core), clean j c →
    bOf (levelsC ds j m c) =
      (List.range' j m).foldl (fun s i => bstep (decide (0 < ds.count i)) (covCount i ds) i s) (bOf c) := by
  induction m with
  | zero => intro j c _; rfl
  | succ m ih =>
    intro j c hc
    obtain ⟨h1, h2⟩ := level_clean j ds c hc
    rw [levelsC, ih (j + 1) _ h1, List.range'_succ, List.foldl_cons, h2]

theorem clean_c0 : clean 0 c0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem bOf_c0 : bOf c0 = binit := rfl

theorem bfinS_eq (v : St) : bfinS v = bfin (bOf v.core) := by
  unfold bfinS bfin bOf St.core
  simp only
  rw [fin3_beq_one]

end Proof.TM
