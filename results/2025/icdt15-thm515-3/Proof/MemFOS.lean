import Proof.MemSem

/-!
# First-order shaped predicates on positions

The predicates the kernel of the second-order definition expresses, stated over
positions with two guessed relations `off` (offsets of digits) and `ix`
(indices of numbers), and their meaning once these relations are verified.
-/

open Problem

namespace PF

namespace MF

open WPos MP MS

variable {w : List Spec.Tok}

section Shapes

variable (off ix : Pos w → Pos w → Prop)

/-- `i` is a digit one. -/
def D1 (i : Pos w) : Prop := τ w i = .digit1

/-- Equality of numbers, digit by digit. -/
def NumEqS (p p' : Pos w) : Prop :=
  (∀ i k, In w 1 i p → off i k → D1 i → ∃ i', In w 1 i' p' ∧ off i' k ∧ D1 i') ∧
  (∀ i k, In w 1 i p' → off i k → D1 i → ∃ i', In w 1 i' p ∧ off i' k ∧ D1 i')

/-- Equality of the names of terms. -/
def TEq (t u : Tm w) : Prop :=
  (t.1 = t.2 ∧ u.1 = u.2 ∧ NumEqS off t.1 u.1) ∨ (t.1 ≠ t.2 ∧ u.1 ≠ u.2 ∧ t = u)

/-- `p` is a number of the list `d`. -/
def NumIn (p d : Pos w) : Prop := IsD w 1 p ∧ In w 2 p d

/-- `j` is an argument of the list `d` (a number which is not the first one). -/
def ArgOf (j d : Pos w) : Prop := NumIn j d ∧ ∃ p, NumIn p d ∧ p < j

/-- `p` is the first number of the list `d`. -/
def FirstNum (p d : Pos w) : Prop := NumIn p d ∧ ∀ p', NumIn p' d → ¬ p' < p

/-- The relation name of `d` is zero. -/
def ZeroS (d : Pos w) : Prop := ∀ p, FirstNum p d → ∀ i, In w 1 i p → ¬ D1 i

/-- Equality of relation names. -/
def RelEqS (a b : Pos w) : Prop :=
  (∃ p p', FirstNum p a ∧ FirstNum p' b ∧ NumEqS off p p') ∨ (ZeroS a ∧ ZeroS b)

/-- Equality of arities. -/
def ArEqS (a b : Pos w) : Prop :=
  ∀ k, (∃ j, ArgOf j a ∧ ix j k) ↔ (∃ j', ArgOf j' b ∧ ix j' k)

/-- Equality of relation symbols. -/
def SymEqS (a b : Pos w) : Prop := RelEqS off a b ∧ ArEqS ix a b

/-- Arguments of the same index. -/
def ArgPairS (a j b j' : Pos w) : Prop := ArgOf j a ∧ ArgOf j' b ∧ ∃ k, ix j k ∧ ix j' k

end Shapes

/-! ### Meaning, once the index relations are verified -/

/-- The verified offset relation. -/
def OffR (w : List Spec.Tok) (i k : Pos w) : Prop := lv w i = 0 ∧ (k : ℕ) = offset w i

/-- The verified index relation. -/
def IxR (w : List Spec.Tok) (p k : Pos w) : Prop := IsD w 1 p ∧ (k : ℕ) = numIdx w p

theorem offset_lt (i : Pos w) : offset w i < w.length := idxG_lt _ _ i
theorem numIdx_lt (p : Pos w) : numIdx w p < w.length := idxG_lt _ _ p

theorem lv_of_In1 {i p : Pos w} (h : In w 1 i p) : lv w i = 0 := by
  have := h.2 i le_rfl h.1; omega

theorem bit_iff (p : Pos w) (k : ℕ) :
    Bit w p k ↔ ∃ i, ∃ kk : Pos w, In w 1 i p ∧ OffR w i kk ∧ D1 i ∧ (kk : ℕ) = k := by
  constructor
  · rintro ⟨i, hi, hk, hd⟩
    exact ⟨i, ⟨offset w i, offset_lt i⟩, hi, ⟨lv_of_In1 hi, rfl⟩, hd, hk⟩
  · rintro ⟨i, kk, hi, ⟨-, hkk⟩, hd, hk⟩
    exact ⟨i, hi, by omega, hd⟩

theorem numEqS_iff (p p' : Pos w) : NumEqS (OffR w) p p' ↔ val w p = val w p' := by
  rw [val_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩ k
    constructor
    · rintro ⟨i, hi, hk, hd⟩
      obtain ⟨i', hi', ⟨-, hk'⟩, hd'⟩ := h1 i ⟨offset w i, offset_lt i⟩ hi ⟨lv_of_In1 hi, rfl⟩ hd
      exact ⟨i', hi', by simp at hk'; omega, hd'⟩
    · rintro ⟨i, hi, hk, hd⟩
      obtain ⟨i', hi', ⟨-, hk'⟩, hd'⟩ := h2 i ⟨offset w i, offset_lt i⟩ hi ⟨lv_of_In1 hi, rfl⟩ hd
      exact ⟨i', hi', by simp at hk'; omega, hd'⟩
  · intro h
    refine ⟨fun i k hi ⟨_, hk⟩ hd => ?_, fun i k hi ⟨_, hk⟩ hd => ?_⟩
    · obtain ⟨i', hi', hk', hd'⟩ := (h (offset w i)).mp ⟨i, hi, rfl, hd⟩
      exact ⟨i', hi', ⟨lv_of_In1 hi', by omega⟩, hd'⟩
    · obtain ⟨i', hi', hk', hd'⟩ := (h (offset w i)).mpr ⟨i, hi, rfl, hd⟩
      exact ⟨i', hi', ⟨lv_of_In1 hi', by omega⟩, hd'⟩

theorem tEq_iff (t u : Tm w) : TEq (OffR w) t u ↔ name w t = name w u := by
  rw [name_eq_iff, TEq, numEqS_iff]

theorem argOf_iff (j d : Pos w) : ArgOf j d ↔ j ∈ args w d := by
  classical
  have hmem : ∀ x, x ∈ kids w 1 d ↔ NumIn x d := fun x => by simp [kids, NumIn]
  have hsorted : (kids w 1 d).Pairwise (· < ·) := (pairwise_finRange w).filter _
  rw [args]
  constructor
  · rintro ⟨hj, p, hp, hpj⟩
    rcases hk : kids w 1 d with _ | ⟨x, xs⟩
    · rw [← hmem, hk] at hj; simp at hj
    · rw [List.tail_cons]
      have hj' := (hmem j).mpr hj; rw [hk] at hj'
      rcases List.mem_cons.mp hj' with rfl | h
      · have hp' := (hmem p).mpr hp; rw [hk] at hp'
        rcases List.mem_cons.mp hp' with rfl | h'
        · exact absurd hpj (lt_irrefl _)
        · rw [hk, List.pairwise_cons] at hsorted
          exact absurd (hsorted.1 p h') (not_lt.mpr (le_of_lt hpj))
      · exact h
  · intro hj
    refine ⟨(hmem j).mp (List.mem_of_mem_tail hj), ?_⟩
    rcases hk : kids w 1 d with _ | ⟨x, xs⟩
    · rw [hk] at hj; simp at hj
    · rw [hk, List.tail_cons] at hj
      have hx : x ∈ kids w 1 d := by rw [hk]; exact List.mem_cons_self
      rw [hk, List.pairwise_cons] at hsorted
      exact ⟨x, (hmem x).mp hx, hsorted.1 j hj⟩

theorem argPairS_iff (a j b j' : Pos w) : ArgPairS (IxR w) a j b j' ↔ ArgPair w a j b j' := by
  rw [ArgPairS, ArgPair, argOf_iff, argOf_iff]
  refine and_congr_right fun hj => and_congr_right fun hj' => ?_
  have hd : ∀ x, x ∈ args w a → IsD w 1 x := fun x hx =>
    ((argOf_iff x a).mpr hx).1.1
  have hd' : ∀ x, x ∈ args w b → IsD w 1 x := fun x hx =>
    ((argOf_iff x b).mpr hx).1.1
  constructor
  · rintro ⟨k, ⟨-, hk⟩, ⟨-, hk'⟩⟩; omega
  · intro h; exact ⟨⟨numIdx w j, numIdx_lt j⟩, ⟨hd j hj, rfl⟩, ⟨hd' j' hj', by simp [h]⟩⟩

theorem idx_set (d : Pos w) (k : ℕ) :
    (∃ j, j ∈ args w d ∧ numIdx w j = k) ↔ 1 ≤ k ∧ k ≤ (args w d).length := by
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨m, hm, he⟩ := List.getElem_of_mem hj
    have := (args_getElem w d m j).mp (by rw [List.getElem?_eq_getElem hm, he])
    omega
  · rintro ⟨h1, h2⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm : m < (args w d).length := by omega
    have := (args_getElem w d m _).mp (List.getElem?_eq_getElem hm)
    exact ⟨_, this.1, this.2⟩

theorem length_args_lt (d : Pos w) : (args w d).length < w.length := by
  have h1 : (kids w 1 d).length ≤ w.length := by
    unfold kids
    exact (List.length_filter_le _ _).trans (by simp)
  unfold args
  rw [List.length_tail]
  have : 0 < w.length := lt_of_le_of_lt (Nat.zero_le _) d.2
  omega

theorem arEqS_iff (a b : Pos w) : ArEqS (IxR w) a b ↔ (args w a).length = (args w b).length := by
  have key : ∀ (d : Pos w) (k : Pos w), (∃ j, ArgOf j d ∧ IxR w j k) ↔
      1 ≤ (k : ℕ) ∧ (k : ℕ) ≤ (args w d).length := by
    intro d k
    rw [← idx_set]
    constructor
    · rintro ⟨j, hj, -, hk⟩; exact ⟨j, (argOf_iff j d).mp hj, hk.symm⟩
    · rintro ⟨j, hj, hk⟩; exact ⟨j, (argOf_iff j d).mpr hj, ((argOf_iff j d).mpr hj).1.1, hk.symm⟩
  rw [ArEqS]
  simp only [key]
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · obtain ⟨-, h2⟩ := (h ⟨(args w b).length, length_args_lt b⟩).mpr ⟨by simp; omega, le_rfl⟩
      simp only [Fin.val_mk] at h2; omega
    · obtain ⟨-, h2⟩ := (h ⟨(args w a).length, length_args_lt a⟩).mp ⟨by simp; omega, le_rfl⟩
      simp only [Fin.val_mk] at h2; omega
  · intro h k; rw [h]

theorem firstNum_iff (p d : Pos w) : FirstNum p d ↔ (kids w 1 d)[0]? = some p := by
  classical
  have hmem : ∀ x, x ∈ kids w 1 d ↔ NumIn x d := fun x => by simp [kids, NumIn]
  have hsorted : (kids w 1 d).Pairwise (· < ·) := (pairwise_finRange w).filter _
  constructor
  · rintro ⟨hp, hfirst⟩
    rw [getElem?_sorted _ hsorted p ((hmem p).mpr hp), List.length_eq_zero_iff,
      List.filter_eq_nil_iff]
    intro x hx hlt
    exact hfirst x ((hmem x).mp hx) (by simpa using hlt)
  · intro h
    have hp : p ∈ kids w 1 d := List.mem_of_getElem? h
    rw [getElem?_sorted _ hsorted p hp, List.length_eq_zero_iff, List.filter_eq_nil_iff] at h
    exact ⟨(hmem p).mp hp, fun x hx hlt => h x ((hmem x).mpr hx) (by simpa using hlt)⟩

theorem relV_eq (d : Pos w) : relV w d = ((kids w 1 d)[0]?.map (val w)).getD 0 := by
  rw [relV, List.headD_eq_head?_getD, List.head?_map, List.head?_eq_getElem?]

theorem val_eq_zero_iff (p : Pos w) : val w p = 0 ↔ ∀ i, In w 1 i p → ¬ D1 i := by
  rw [val_eq_ofDigits]
  constructor
  · intro h i hi hd
    have := congrArg (fun n => n.testBit (offset w i)) h
    simp only [testBit_ofDigits _ (digs_lt w p), Nat.zero_testBit] at this
    have hb : (digs w p).getD (offset w i) 0 = 1 := (digs_getD w p _).mpr ⟨i, hi, rfl, hd⟩
    rw [List.getD_eq_getElem?_getD] at hb
    simp [hb] at this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [testBit_ofDigits _ (digs_lt w p), Nat.zero_testBit]
    by_contra hc
    have hb : (digs w p).getD k 0 = 1 := by simpa using hc
    obtain ⟨i, hi, -, hd⟩ := (digs_getD w p k).mp hb
    exact h i hi hd

theorem zeroS_iff (d : Pos w) : ZeroS d ↔ relV w d = 0 := by
  rw [relV_eq, ZeroS]
  rcases h : (kids w 1 d)[0]? with _ | p
  · simp only [Option.map_none, Option.getD_none, iff_true]
    intro p hp; rw [firstNum_iff, h] at hp; simp at hp
  · simp only [Option.map_some, Option.getD_some, val_eq_zero_iff]
    constructor
    · intro hz; exact hz p ((firstNum_iff p d).mpr h)
    · intro hz p' hp'; rw [firstNum_iff, h] at hp'; cases hp'; exact hz

theorem relEqS_iff (a b : Pos w) : RelEqS (OffR w) a b ↔ relV w a = relV w b := by
  constructor
  · rintro (⟨p, p', hp, hp', he⟩ | ⟨ha, hb⟩)
    · rw [relV_eq, relV_eq, (firstNum_iff p a).mp hp, (firstNum_iff p' b).mp hp']
      simpa using (numEqS_iff p p').mp he
    · rw [(zeroS_iff a).mp ha, (zeroS_iff b).mp hb]
  · intro h
    rcases ha : (kids w 1 a)[0]? with _ | p <;> rcases hb : (kids w 1 b)[0]? with _ | p'
    · exact Or.inr ⟨(zeroS_iff a).mpr (by rw [relV_eq, ha]; rfl),
        (zeroS_iff b).mpr (by rw [relV_eq, hb]; rfl)⟩
    · refine Or.inr ⟨(zeroS_iff a).mpr (by rw [relV_eq, ha]; rfl), (zeroS_iff b).mpr ?_⟩
      rw [← h, relV_eq, ha]; rfl
    · refine Or.inr ⟨(zeroS_iff a).mpr ?_, (zeroS_iff b).mpr (by rw [relV_eq, hb]; rfl)⟩
      rw [h, relV_eq, hb]; rfl
    · refine Or.inl ⟨p, p', (firstNum_iff p a).mpr ha, (firstNum_iff p' b).mpr hb, ?_⟩
      rw [numEqS_iff]
      rw [relV_eq, relV_eq, ha, hb] at h; simpa using h

theorem symEqS_iff (a b : Pos w) : SymEqS (OffR w) (IxR w) a b ↔ SymEq w a b := by
  rw [SymEqS, SymEq, relEqS_iff, arEqS_iff]

/-! ### Lists of items -/

/-- `d` is a list of the item `e`. -/
def ListIn (d e : Pos w) : Prop := IsD w 2 d ∧ In w 3 d e

/-- `d` is the first list of the item `e`. -/
def FirstList (d e : Pos w) : Prop := ListIn d e ∧ ∀ d', ListIn d' e → ¬ d' < d

/-- `d` is an atom list of the item `e`. -/
def AtomList (d e : Pos w) : Prop := ListIn d e ∧ ∃ d', ListIn d' e ∧ d' < d

/-- `p` is a number of the first list of the item `e`. -/
def HeadOf (p e : Pos w) : Prop := ∃ d, FirstList d e ∧ NumIn p d

theorem firstList_iff (d e : Pos w) : FirstList d e ↔ (kids w 2 e)[0]? = some d := by
  classical
  have hmem : ∀ x, x ∈ kids w 2 e ↔ ListIn x e := fun x => by simp [kids, ListIn]
  have hsorted : (kids w 2 e).Pairwise (· < ·) := (pairwise_finRange w).filter _
  constructor
  · rintro ⟨hp, hfirst⟩
    rw [getElem?_sorted _ hsorted d ((hmem d).mpr hp), List.length_eq_zero_iff,
      List.filter_eq_nil_iff]
    intro x hx hlt
    exact hfirst x ((hmem x).mp hx) (by simpa using hlt)
  · intro h
    have hp : d ∈ kids w 2 e := List.mem_of_getElem? h
    rw [getElem?_sorted _ hsorted d hp, List.length_eq_zero_iff, List.filter_eq_nil_iff] at h
    exact ⟨(hmem d).mp hp, fun x hx hlt => h x ((hmem x).mpr hx) (by simpa using hlt)⟩

theorem atomList_iff (d e : Pos w) : AtomList d e ↔ d ∈ (kids w 2 e).tail := by
  classical
  have hmem : ∀ x, x ∈ kids w 2 e ↔ ListIn x e := fun x => by simp [kids, ListIn]
  have hsorted : (kids w 2 e).Pairwise (· < ·) := (pairwise_finRange w).filter _
  constructor
  · rintro ⟨hj, p, hp, hpj⟩
    rcases hk : kids w 2 e with _ | ⟨x, xs⟩
    · rw [← hmem, hk] at hj; simp at hj
    · rw [List.tail_cons]
      have hj' := (hmem d).mpr hj; rw [hk] at hj'
      rcases List.mem_cons.mp hj' with rfl | h
      · have hp' := (hmem p).mpr hp; rw [hk] at hp'
        rcases List.mem_cons.mp hp' with rfl | h'
        · exact absurd hpj (lt_irrefl _)
        · rw [hk, List.pairwise_cons] at hsorted
          exact absurd (hsorted.1 p h') (not_lt.mpr (le_of_lt hpj))
      · exact h
  · intro hj
    refine ⟨(hmem d).mp (List.mem_of_mem_tail hj), ?_⟩
    rcases hk : kids w 2 e with _ | ⟨x, xs⟩
    · rw [hk] at hj; simp at hj
    · rw [hk, List.tail_cons] at hj
      have hx : x ∈ kids w 2 e := by rw [hk]; exact List.mem_cons_self
      rw [hk, List.pairwise_cons] at hsorted
      exact ⟨x, (hmem x).mp hx, hsorted.1 d hj⟩

/-- The head of an item, as a list of terms. -/
noncomputable def headT (e : Pos w) : List (Tm w) :=
  ((kids w 2 e)[0]?.map fun d => (kids w 1 d).map fun p => (p, p)).getD []

theorem headT_getElem (e : Pos w) (k : ℕ) (t : Tm w) :
    (headT e)[k]? = some t ↔ ∃ p, t = (p, p) ∧ HeadOf p e ∧ numIdx w p = k := by
  classical
  unfold headT HeadOf
  rcases h : (kids w 2 e)[0]? with _ | d
  · simp only [Option.map_none, Option.getD_none, List.getElem?_nil]
    constructor
    · intro h'; simp at h'
    · rintro ⟨p, -, ⟨d', hd', -⟩, -⟩
      rw [firstList_iff, h] at hd'; simp at hd'
  · simp only [Option.map_some, Option.getD_some, List.getElem?_map]
    constructor
    · intro ht
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp ht
      obtain ⟨hpk, hidx⟩ := (nums_getElem w d k p).mp hp
      exact ⟨p, rfl, ⟨d, (firstList_iff d e).mpr h, by simpa [kids, NumIn] using hpk⟩, hidx⟩
    · rintro ⟨p, rfl, ⟨d', hd', hp⟩, hidx⟩
      rw [firstList_iff, h] at hd'; cases hd'
      rw [(nums_getElem w d k p).mpr ⟨by simpa [kids, NumIn] using hp, hidx⟩]; rfl

theorem itemHead_eq (e : Pos w) : itemHead w e = (headT e).map (name w) := by
  unfold itemHead headT
  rw [List.headD_eq_head?_getD, List.head?_map, List.head?_eq_getElem?]
  rcases (kids w 2 e)[0]? with _ | d
  · rfl
  · simp [numsV, name_diag]

theorem itemBody_eq (e : Pos w) :
    itemBody w e = (kids w 2 e).tail.map fun d => atomT w d fun j => (j, j) := by
  unfold itemBody
  rw [← List.map_tail, List.map_map]
  exact List.map_congr_left fun d _ => (atomT_diag w d).symm

/-! ### Items -/

open Classical in
/-- The number of group delimiters before `e`. -/
noncomputable def gcnt (e : Pos w) : ℕ := (Finset.univ.filter fun j => j < e ∧ IsD w 4 j).card

/-- There are exactly `k ≤ 3` group delimiters before `e`, first-order. -/
def GC (e : Pos w) : ℕ → Prop
  | 0 => ∀ j, j < e → ¬ IsD w 4 j
  | 1 => ∃ g₁, g₁ < e ∧ IsD w 4 g₁ ∧ ∀ j, j < e → IsD w 4 j → j = g₁
  | 2 => ∃ g₁ g₂, g₁ < e ∧ IsD w 4 g₁ ∧ g₂ < e ∧ IsD w 4 g₂ ∧ g₁ ≠ g₂ ∧
      ∀ j, j < e → IsD w 4 j → j = g₁ ∨ j = g₂
  | _ => ∃ g₁ g₂ g₃, g₁ < e ∧ IsD w 4 g₁ ∧ g₂ < e ∧ IsD w 4 g₂ ∧ g₃ < e ∧ IsD w 4 g₃ ∧
      g₁ ≠ g₂ ∧ g₁ ≠ g₃ ∧ g₂ ≠ g₃ ∧ ∀ j, j < e → IsD w 4 j → j = g₁ ∨ j = g₂ ∨ j = g₃

theorem GC_iff (e : Pos w) (k : ℕ) (hk : k ≤ 3) : GC e k ↔ gcnt e = k := by
  classical
  have hmem : ∀ j, j ∈ (Finset.univ.filter fun j => j < e ∧ IsD w 4 j) ↔ j < e ∧ IsD w 4 j :=
    fun j => by simp
  unfold gcnt
  interval_cases k
  · simp only [GC, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, hmem, not_and]
  · simp only [GC, Finset.card_eq_one, Finset.ext_iff, hmem, Finset.mem_singleton]
    constructor
    · rintro ⟨g, hg, hd, hall⟩; exact ⟨g, fun j => ⟨fun h => hall j h.1 h.2, by rintro rfl; exact ⟨hg, hd⟩⟩⟩
    · rintro ⟨g, hg⟩; exact ⟨g, ((hg g).mpr rfl).1, ((hg g).mpr rfl).2, fun j h1 h2 => (hg j).mp ⟨h1, h2⟩⟩
  · simp only [GC, Finset.card_eq_two, Finset.ext_iff, hmem, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨g₁, g₂, h1, d1, h2, d2, hne, hall⟩
      exact ⟨g₁, g₂, hne, fun j => ⟨fun h => hall j h.1 h.2, by rintro (rfl | rfl) <;> tauto⟩⟩
    · rintro ⟨g₁, g₂, hne, hg⟩
      exact ⟨g₁, g₂, ((hg g₁).mpr (Or.inl rfl)).1, ((hg g₁).mpr (Or.inl rfl)).2,
        ((hg g₂).mpr (Or.inr rfl)).1, ((hg g₂).mpr (Or.inr rfl)).2, hne,
        fun j h1 h2 => (hg j).mp ⟨h1, h2⟩⟩
  · simp only [GC, Finset.card_eq_three, Finset.ext_iff, hmem, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨g₁, g₂, g₃, h1, d1, h2, d2, h3, d3, n12, n13, n23, hall⟩
      exact ⟨g₁, g₂, g₃, n12, n13, n23,
        fun j => ⟨fun h => hall j h.1 h.2, by rintro (rfl | rfl | rfl) <;> tauto⟩⟩
    · rintro ⟨g₁, g₂, g₃, n12, n13, n23, hg⟩
      exact ⟨g₁, g₂, g₃, ((hg g₁).mpr (Or.inl rfl)).1, ((hg g₁).mpr (Or.inl rfl)).2,
        ((hg g₂).mpr (Or.inr (Or.inl rfl))).1, ((hg g₂).mpr (Or.inr (Or.inl rfl))).2,
        ((hg g₃).mpr (Or.inr (Or.inr rfl))).1, ((hg g₃).mpr (Or.inr (Or.inr rfl))).2,
        n12, n13, n23, fun j h1 h2 => (hg j).mp ⟨h1, h2⟩⟩

/-- `e` is an item of the group of index `k`. -/
def ItemOf (k : ℕ) (e : Pos w) : Prop := IsD w 3 e ∧ GC e k ∧ ∃ g, e < g ∧ IsD w 4 g

/-- `e` is the first item of the group of index `k`. -/
def FirstItemOf (k : ℕ) (e : Pos w) : Prop := ItemOf k e ∧ ∀ e', e' < e → IsD w 3 e' → ¬ GC e' k

theorem lv_le_four (j : Pos w) : lv w j ≤ 4 := by
  unfold lv; cases τ w j <;> simp [Spec.Tok.level]

theorem lv_eq_iff_isD {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (j : Pos w) : lv w j = k ↔ IsD w k j :=
  level_delim hk1 hk4 _

theorem filter_and_length {n : ℕ} (P Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q] :
    ((List.finRange n).filter fun a => decide (P a) && decide (Q a)).length =
      (Finset.univ.filter fun a => P a ∧ Q a).card := by
  rw [← filter_length_eq_card]
  congr 1

theorem groups_getElem (k : ℕ) (g : Pos w) : (groups w)[k]? = some g ↔ IsD w 4 g ∧ gcnt g = k := by
  classical
  have hsorted : (groups w).Pairwise (· < ·) := (pairwise_finRange w).filter _
  have hmem : ∀ x, x ∈ groups w ↔ IsD w 4 x := fun x => by simp [groups]
  constructor
  · intro h
    have hg : g ∈ groups w := List.mem_of_getElem? h
    refine ⟨(hmem g).mp hg, ?_⟩
    rw [getElem?_sorted _ hsorted g hg] at h
    rw [← h, groups, List.filter_filter, filter_and_length]
    rfl
  · rintro ⟨hg, hk⟩
    rw [getElem?_sorted _ hsorted g ((hmem g).mpr hg), ← hk, groups, List.filter_filter,
      filter_and_length]
    rfl

theorem gcnt_eq_of_no_group {e g : Pos w} (hle : e ≤ g) (h : ∀ j, e ≤ j → j < g → ¬ IsD w 4 j) :
    gcnt e = gcnt g := by
  classical
  unfold gcnt
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨lt_of_lt_of_le h1 hle, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    by_contra hc
    exact h j (not_lt.mp hc) h1 h2

theorem mem_kids3 (e g : Pos w) : e ∈ kids w 3 g ↔ IsD w 3 e ∧ In w 4 e g := by
  classical
  simp [kids]

theorem itemOf_iff (k : ℕ) (hk : k ≤ 3) (e : Pos w) : ItemOf k e ↔ e ∈ itemsOf w k := by
  classical
  unfold ItemOf itemsOf
  rw [GC_iff e k hk]
  constructor
  · rintro ⟨hd, hc, g₀, hg₀, hdg₀⟩
    -- the first group delimiter after `e`
    let S := Finset.univ.filter fun g : Pos w => e < g ∧ IsD w 4 g
    have hne : S.Nonempty := ⟨g₀, by simp [S, hg₀, hdg₀]⟩
    let g := S.min' hne
    have hgS := Finset.min'_mem S hne
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hgS
    have hIn : In w 4 e g := by
      refine ⟨hgS.1, fun j h1 h2 => ?_⟩
      have := lv_le_four j
      by_contra hc'
      have hj4 : IsD w 4 j := (lv_eq_iff_isD (by norm_num) le_rfl j).mp (by omega)
      rcases eq_or_lt_of_le h1 with rfl | h1'
      · unfold IsD at hd hj4; rw [hd] at hj4; simp [delim] at hj4
      · exact absurd (S.min'_le j (by simp [S, h1', hj4])) (not_le.mpr h2)
    have hgk : (groups w)[k]? = some g := by
      rw [groups_getElem]
      refine ⟨hgS.2, ?_⟩
      rw [← gcnt_eq_of_no_group (le_of_lt hgS.1) (fun j h1 h2 => ?_), hc]
      intro hj
      have := hIn.2 j h1 h2
      rw [← lv_eq_iff_isD (by norm_num) le_rfl] at hj; omega
    rw [hgk]
    simpa [mem_kids3] using And.intro hd hIn
  · intro h
    rcases hg : (groups w)[k]? with _ | g
    · rw [hg] at h; simp at h
    · rw [hg] at h
      simp only [Option.map_some, Option.getD_some, mem_kids3] at h
      obtain ⟨hgd, hgc⟩ := (groups_getElem k g).mp hg
      refine ⟨h.1, ?_, g, h.2.1, hgd⟩
      rw [gcnt_eq_of_no_group (le_of_lt h.2.1) fun j h1 h2 hj => ?_, hgc]
      have := h.2.2 j h1 h2
      rw [← lv_eq_iff_isD (by norm_num) le_rfl] at hj; omega

theorem firstItemOf_iff (k : ℕ) (hk : k ≤ 3) (e : Pos w) :
    FirstItemOf k e ↔ firstItem w k = some e := by
  classical
  unfold FirstItemOf firstItem
  rw [itemOf_iff k hk]
  unfold itemsOf
  rcases hg : (groups w)[k]? with _ | g
  · simp
  · simp only [Option.map_some, Option.getD_some, Option.bind_some]
    have hsorted : (kids w 3 g).Pairwise (· < ·) := (pairwise_finRange w).filter _
    obtain ⟨hgd, hgc⟩ := (groups_getElem k g).mp hg
    constructor
    · rintro ⟨he, hfirst⟩
      rw [getElem?_sorted _ hsorted e he, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro x hx hlt
      simp only [decide_eq_true_eq] at hlt
      rw [mem_kids3] at hx
      refine hfirst x hlt hx.1 ((GC_iff x k hk).mpr ?_)
      rw [gcnt_eq_of_no_group (le_of_lt hx.2.1) fun j h1 h2 hj => ?_, hgc]
      have := hx.2.2 j h1 h2
      rw [← lv_eq_iff_isD (by norm_num) le_rfl] at hj; omega
    · intro h
      have he : e ∈ kids w 3 g := List.mem_of_getElem? h
      refine ⟨he, fun e' hlt hd' hgc' => ?_⟩
      rw [getElem?_sorted _ hsorted e he, List.length_eq_zero_iff, List.filter_eq_nil_iff] at h
      refine h e' ?_ (by simpa using hlt)
      rw [mem_kids3] at he ⊢
      refine ⟨hd', lt_trans hlt he.2.1, fun j h1 h2 => ?_⟩
      by_cases hje : j < e
      · have := lv_le_four j
        by_contra hc
        have hj4 : IsD w 4 j := (lv_eq_iff_isD (by norm_num) le_rfl j).mp (by omega)
        -- a group delimiter between `e'` and `e` would change the count
        rw [GC_iff e' k hk] at hgc'
        have h1' : gcnt e' < gcnt e := by
          unfold gcnt
          apply Finset.card_lt_card
          refine ⟨fun x hx => ?_, fun hsub => ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact ⟨lt_trans hx.1 hlt, hx.2⟩
          · have := hsub (by simp [hje, hj4] : j ∈ Finset.univ.filter fun j => j < e ∧ IsD w 4 j)
            simp at this; exact absurd this.1 (not_lt.mpr h1)
        have h2' : gcnt e = k := by
          rw [gcnt_eq_of_no_group (le_of_lt he.2.1) fun j h1 h2 hj => ?_, hgc]
          have := he.2.2 j h1 h2
          rw [← lv_eq_iff_isD (by norm_num) le_rfl] at hj; omega
        omega
      · exact he.2.2 j (not_lt.mp hje) h2

/-! ### Families of atoms, and homomorphisms -/

/-- A family of atoms: indices, their symbol source, and their argument terms. -/
structure Fam (w : List Spec.Tok) where
  mem : Pos w → Prop
  src : Pos w → Pos w → Prop
  trm : Pos w → Pos w → Tm w → Prop

/-- A family is functional. -/
def Fam.OK (F : Fam w) : Prop :=
  ∀ s, F.mem s → (∃ a, F.src s a) ∧ (∀ a a', F.src s a → F.src s a' → a = a') ∧
    ∀ a j, F.src s a → j ∈ args w a → (∃ t, F.trm s j t) ∧ ∀ t t', F.trm s j t → F.trm s j t' → t = t'

section HomS

variable (off ix : Pos w → Pos w → Prop)

/-- **The homomorphism condition**, first-order shaped. -/
def HomS (Fs Gs : List (Fam w)) (hs ht : Pos w → Prop) (M : Tm w → Tm w → Prop) : Prop :=
  (∀ t u t' u', M t u → M t' u' → TEq off t t' → TEq off u u') ∧
  (∀ F ∈ Fs, ∀ s, F.mem s → ∀ a, F.src s a →
     ∃ G ∈ Gs, ∃ s' a', G.mem s' ∧ G.src s' a' ∧ SymEqS off ix a a' ∧
       ∀ j j', ArgPairS ix a j a' j' → ∀ t, F.trm s j t →
         ∃ t', G.trm s' j' t' ∧ ∃ u, M t u ∧ TEq off u t') ∧
  (∀ k, (∃ p, hs p ∧ ix p k) ↔ (∃ p', ht p' ∧ ix p' k)) ∧
  (∀ p p', hs p → ht p' → (∃ k, ix p k ∧ ix p' k) → ∃ u, M (p, p) u ∧ TEq off u (p', p'))

end HomS

open Classical in
/-- The positional query of a list of families and a head. -/
noncomputable def famPQ (Fs : List (Fam w)) (head : List (Tm w)) : PQ w where
  ι := Fin Fs.length × Pos w
  mem i := Fs[i.1].mem i.2
  src i := if h : ∃ a, Fs[i.1].src i.2 a then h.choose else i.2
  tm i j := if h : ∃ t, Fs[i.1].trm i.2 j t then h.choose else (j, j)
  head := head

/-- A list of terms represents a head predicate. -/
def Represents (hs : Pos w → Prop) (H : List (Tm w)) : Prop :=
  (∀ p, hs p → IsD w 1 p) ∧ H.length < w.length ∧
    ∀ (k : ℕ) (t : Tm w), H[k]? = some t ↔ ∃ p, t = (p, p) ∧ hs p ∧ numIdx w p = k

theorem represents_len {hs : Pos w → Prop} {H : List (Tm w)} (hH : Represents hs H) (k : ℕ) :
    (∃ p, hs p ∧ numIdx w p = k) ↔ k < H.length := by
  constructor
  · rintro ⟨p, hp, hk⟩
    have := (hH.2.2 k (p, p)).mpr ⟨p, rfl, hp, hk⟩
    exact (List.getElem?_eq_some_iff.mp this).1
  · intro hk
    obtain ⟨p, -, hp, hpk⟩ := (hH.2.2 k _).mp (List.getElem?_eq_getElem hk)
    exact ⟨p, hp, hpk⟩

theorem homS_iff (Fs Gs : List (Fam w)) (hFs : ∀ F ∈ Fs, F.OK) (hGs : ∀ G ∈ Gs, G.OK)
    (hs ht : Pos w → Prop) (HS HT : List (Tm w)) (hHS : Represents hs HS) (hHT : Represents ht HT)
    (M : Tm w → Tm w → Prop) :
    HomS (OffR w) (IxR w) Fs Gs hs ht M ↔ HomP (famPQ Fs HS) (famPQ Gs HT) M := by
  classical
  -- the source of an index, and its terms
  have hsrc : ∀ (Ks : List (Fam w)) (hK : ∀ K ∈ Ks, K.OK) (i : Fin Ks.length) (s a : Pos w),
      Ks[i].mem s → (Ks[i].src s a ↔ (famPQ Ks HS).src (i, s) = a) := by
    intro Ks hK i s a hm
    have hok := hK Ks[i] (List.getElem_mem _) s hm
    have hex : ∃ a, Ks[i].src s a := hok.1
    simp only [famPQ, dif_pos hex]
    constructor
    · intro ha; exact hok.2.1 _ _ hex.choose_spec ha
    · rintro rfl; exact hex.choose_spec
  have htm : ∀ (Ks : List (Fam w)) (hK : ∀ K ∈ Ks, K.OK) (i : Fin Ks.length) (s a j : Pos w) (t : Tm w),
      Ks[i].mem s → Ks[i].src s a → j ∈ args w a → (Ks[i].trm s j t ↔ (famPQ Ks HS).tm (i, s) j = t) := by
    intro Ks hK i s a j t hm ha hj
    have hok := (hK Ks[i] (List.getElem_mem _) s hm).2.2 a j ha hj
    have hex : ∃ t, Ks[i].trm s j t := hok.1
    simp only [famPQ, dif_pos hex]
    constructor
    · intro ht; exact hok.2 _ _ hex.choose_spec ht
    · rintro rfl; exact hex.choose_spec
  -- `famPQ` does not depend on the head for `src` and `tm`
  have hsrcT : ∀ (i : Fin Gs.length) (s : Pos w), (famPQ Gs HT).src (i, s) = (famPQ Gs HS).src (i, s) :=
    fun _ _ => rfl
  have htmT : ∀ (i : Fin Gs.length) (s j : Pos w), (famPQ Gs HT).tm (i, s) j = (famPQ Gs HS).tm (i, s) j :=
    fun _ _ _ => rfl
  have hnum : ∀ (hh : Pos w → Prop) (H : List (Tm w)), Represents hh H → ∀ k : Pos w,
      ((∃ p, hh p ∧ IxR w p k) ↔ (k : ℕ) < H.length) := by
    intro hh H hH k
    rw [← represents_len hH]
    constructor
    · rintro ⟨p, hp, -, hk⟩; exact ⟨p, hp, hk.symm⟩
    · rintro ⟨p, hp, hk⟩; exact ⟨p, hp, hH.1 p hp, hk.symm⟩
  unfold HomS HomP
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · simp only [tEq_iff]
  · constructor
    · intro h ⟨fi, s⟩ hm
      have hF := hFs Fs[fi] (List.getElem_mem _)
      obtain ⟨G, hG, s', a', hm', ha', hsym, harg⟩ := h Fs[fi] (List.getElem_mem _) s hm
        ((famPQ Fs HS).src (fi, s)) ((hsrc Fs hFs fi s _ hm).mpr rfl)
      obtain ⟨gi, hgi, rfl⟩ := List.getElem_of_mem hG
      have ha'' := (hsrc Gs hGs ⟨gi, hgi⟩ s' a' hm').mp ha'
      refine ⟨(⟨gi, hgi⟩, s'), hm', ?_, fun j j' hjj => ?_⟩
      · rw [hsrcT, ha'', ← symEqS_iff]; exact hsym
      · rw [hsrcT, ha''] at hjj
        obtain ⟨t', ht', u, hu, hue⟩ := harg j j' ((argPairS_iff _ _ _ _).mpr hjj) _
          ((htm Fs hFs fi s _ j _ hm ((hsrc Fs hFs fi s _ hm).mpr rfl) hjj.1).mpr rfl)
        refine ⟨u, hu, ?_⟩
        rw [(tEq_iff u t').mp hue, htmT, ← (htm Gs hGs ⟨gi, hgi⟩ s' a' j' t' hm' ha' hjj.2.1).mp ht']
    · intro h F hF s hm a ha
      obtain ⟨fi, hfi, rfl⟩ := List.getElem_of_mem hF
      have ha' := (hsrc Fs hFs ⟨fi, hfi⟩ s a hm).mp ha
      obtain ⟨⟨gi, s'⟩, hm', hsym, harg⟩ := h (⟨fi, hfi⟩, s) hm
      refine ⟨Gs[gi], List.getElem_mem _, s', (famPQ Gs HS).src (gi, s'), hm',
        (hsrc Gs hGs gi s' _ hm').mpr rfl, ?_, fun j j' hjj t ht => ?_⟩
      · rw [symEqS_iff, ← ha']; exact hsym
      · rw [argPairS_iff, ← ha'] at hjj
        have ht' := (htm Fs hFs ⟨fi, hfi⟩ s _ j t hm ((hsrc Fs hFs _ s _ hm).mpr rfl) hjj.1).mp ht
        obtain ⟨u, hu, hue⟩ := harg j j' hjj
        refine ⟨(famPQ Gs HS).tm (gi, s') j', (htm Gs hGs gi s' _ j' _ hm'
          ((hsrc Gs hGs gi s' _ hm').mpr rfl) hjj.2.1).mpr rfl, u, ?_, ?_⟩
        · rw [← ht']; exact hu
        · rw [tEq_iff]; exact hue
  · simp only [famPQ]
    constructor
    · intro h
      by_contra hne
      rcases lt_or_gt_of_ne hne with hl | hl
      · have := (h ⟨HS.length, hHS.2.1⟩)
        rw [hnum hs HS hHS, hnum ht HT hHT] at this
        simp at this; omega
      · have := (h ⟨HT.length, hHT.2.1⟩)
        rw [hnum hs HS hHS, hnum ht HT hHT] at this
        simp at this; omega
    · intro h k
      rw [hnum hs HS hHS, hnum ht HT hHT, h]
  · simp only [famPQ]
    constructor
    · intro h k t t' hk hk'
      obtain ⟨p, rfl, hp, hpk⟩ := (hHS.2.2 k t).mp hk
      obtain ⟨p', rfl, hp', hpk'⟩ := (hHT.2.2 k t').mp hk'
      obtain ⟨u, hu, hue⟩ := h p p' hp hp' ⟨⟨k, by rw [← hpk]; exact numIdx_lt p⟩,
        ⟨hHS.1 p hp, by simp [hpk]⟩, ⟨hHT.1 p' hp', by simp [hpk']⟩⟩
      exact ⟨u, hu, (tEq_iff _ _).mp hue⟩
    · rintro h p p' hp hp' ⟨k, ⟨-, hk⟩, ⟨-, hk'⟩⟩
      obtain ⟨u, hu, hue⟩ := h k (p, p) (p', p') ((hHS.2.2 k _).mpr ⟨p, rfl, hp, hk.symm⟩)
        ((hHT.2.2 k _).mpr ⟨p', rfl, hp', hk'.symm⟩)
      exact ⟨u, hu, (tEq_iff _ _).mpr hue⟩

end MF

end PF

