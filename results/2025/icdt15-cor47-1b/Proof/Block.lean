import Proof.Parse

/-!
# Blocks of positions

A block is the list of positions `y < p` satisfying `D` with no boundary (`B`) strictly
between `y` and `p`. The digits of an entry, the digits of a symbol, the entries of a
tuple and the facts of a database are all blocks.
-/

namespace Proof

open Classical

section Blocks

variable (D B : ℕ → Prop)

/-- The block before position `p`. -/
noncomputable def blk (p : ℕ) : List ℕ := (List.range p).filter fun x => D x ∧ noIn B x p

/-- The index of a position in its block. -/
noncomputable def bidx (x : ℕ) : ℕ := (blk D B x).length

variable {D B}

theorem mem_blk {p y : ℕ} : y ∈ blk D B p ↔ y < p ∧ D y ∧ noIn B y p := by
  simp [blk]

theorem blk_sorted (p : ℕ) : (blk D B p).Pairwise (· < ·) :=
  (List.pairwise_lt_range).filter _

theorem blk_nodup (p : ℕ) : (blk D B p).Nodup :=
  (blk_sorted p).imp (fun h => ne_of_lt h)

theorem filter_congr_lt {f g : ℕ → Bool} (n : ℕ) (h : ∀ y < n, f y = g y) :
    (List.range n).filter f = (List.range n).filter g := by
  apply List.filter_congr
  intro y hy
  simp only [List.mem_range] at hy
  exact h y hy

/-- The block of a member `x` of a block is a prefix of it, followed by `x`. -/
theorem blk_split (hDB : ∀ y, D y → ¬ B y) {p x : ℕ} (hx : x ∈ blk D B p) :
    ∃ r, blk D B p = blk D B x ++ x :: r := by
  rw [mem_blk] at hx
  obtain ⟨hxp, hDx, hn⟩ := hx
  have hp : p = x + 1 + (p - x - 1) := by omega
  refine ⟨((List.range (p - x - 1)).map (x + 1 + ·)).filter fun y => D y ∧ noIn B y p, ?_⟩
  unfold blk
  conv_lhs => rw [hp, List.range_add, List.range_succ]
  rw [List.filter_append, List.filter_append, ← hp]
  have h1 : (List.range x).filter (fun y => D y ∧ noIn B y p) =
      (List.range x).filter (fun y => D y ∧ noIn B y x) := by
    apply filter_congr_lt
    intro y hy
    simp only [decide_eq_decide]
    constructor
    · rintro ⟨hd, hb⟩
      exact ⟨hd, fun j h1 h2 => hb j h1 (by omega)⟩
    · rintro ⟨hd, hb⟩
      refine ⟨hd, fun j h1 h2 => ?_⟩
      rcases lt_trichotomy j x with h | rfl | h
      · exact hb j h1 h
      · exact hDB j hDx
      · exact hn j h h2
  rw [h1]
  simp [hDx, hn]

theorem blk_eq_nil_iff {x : ℕ} : blk D B x = [] ↔ ¬ ∃ y < x, D y ∧ noIn B y x := by
  rw [List.eq_nil_iff_forall_not_mem]
  simp only [mem_blk]
  constructor
  · rintro h ⟨y, hy, hd, hb⟩
    exact h y ⟨hy, hd, hb⟩
  · intro h y ⟨hy, hd, hb⟩
    exact h ⟨y, hy, hd, hb⟩

/-- The element of a block at the index of `x` is `x`. -/
theorem getElem_blk_bidx (hDB : ∀ y, D y → ¬ B y) {p x : ℕ} (hx : x ∈ blk D B p) :
    ∃ h : bidx D B x < (blk D B p).length, (blk D B p)[bidx D B x] = x := by
  obtain ⟨r, hr⟩ := blk_split hDB hx
  have hlt : bidx D B x < (blk D B p).length := by
    rw [hr]; simp [bidx]
  refine ⟨hlt, ?_⟩
  simp only [hr, bidx]
  simp

/-- The index of the element of a block at index `t` is `t`. -/
theorem bidx_getElem_blk (hDB : ∀ y, D y → ¬ B y) {p t : ℕ} (ht : t < (blk D B p).length) :
    bidx D B ((blk D B p)[t]) = t := by
  have hmem : (blk D B p)[t] ∈ blk D B p := List.getElem_mem ht
  obtain ⟨h, hx⟩ := getElem_blk_bidx hDB hmem
  exact (List.Nodup.getElem_inj_iff (blk_nodup p)).mp hx

/-- Two members of a block with the same index are equal. -/
theorem eq_of_bidx_eq (hDB : ∀ y, D y → ¬ B y) {p x y : ℕ} (hx : x ∈ blk D B p)
    (hy : y ∈ blk D B p) (h : bidx D B x = bidx D B y) : x = y := by
  obtain ⟨h1, e1⟩ := getElem_blk_bidx hDB hx
  obtain ⟨h2, e2⟩ := getElem_blk_bidx hDB hy
  rw [← e1, ← e2]
  simp only [h]

/-- The members of a block have indices below its length, and every index is taken. -/
theorem exists_mem_blk_bidx (hDB : ∀ y, D y → ¬ B y) {p t : ℕ} :
    t < (blk D B p).length ↔ ∃ x ∈ blk D B p, bidx D B x = t := by
  constructor
  · intro ht
    exact ⟨_, List.getElem_mem ht, bidx_getElem_blk hDB ht⟩
  · rintro ⟨x, hx, rfl⟩
    exact (getElem_blk_bidx hDB hx).1

/-- An element of a mapped block at index `t`. -/
theorem getD_map_blk (hDB : ∀ y, D y → ¬ B y) {α : Type} (g : ℕ → α) (d : α) (p t : ℕ) :
    ((blk D B p).map g).getD t d =
      if h : ∃ x ∈ blk D B p, bidx D B x = t then g h.choose else d := by
  split_ifs with h
  · obtain ⟨hx, hxt⟩ := h.choose_spec
    obtain ⟨hl, e⟩ := getElem_blk_bidx hDB hx
    generalize h.choose = x at hx hxt hl e ⊢
    subst hxt
    rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map, e]
  · have : ¬ t < (blk D B p).length := fun ht => h ((exists_mem_blk_bidx hDB).mp ht)
    rw [List.getD_eq_default _ _ (by simp; omega)]

/-- The predecessor of `x` in its block. -/
def Prev (D B : ℕ → Prop) (x' x : ℕ) : Prop :=
  x' < x ∧ D x' ∧ noIn B x' x ∧ ∀ z, x' < z → z < x → ¬ D z

theorem blk_succ_of_prev (hDB : ∀ y, D y → ¬ B y) {x' x : ℕ} (h : Prev D B x' x) :
    blk D B x = blk D B x' ++ [x'] := by
  obtain ⟨hlt, hD, hn, hz⟩ := h
  have hx' : x' ∈ blk D B x := mem_blk.mpr ⟨hlt, hD, hn⟩
  obtain ⟨r, hr⟩ := blk_split hDB hx'
  rw [hr]
  have : r = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro z hz'
    have hzm : z ∈ blk D B x := by rw [hr]; simp [hz']
    have hs := blk_sorted (D := D) (B := B) x
    rw [hr, List.pairwise_append] at hs
    have h1 : x' < z := (List.pairwise_cons.mp hs.2.1).1 z hz'
    obtain ⟨hzx, hDz, -⟩ := mem_blk.mp hzm
    exact hz z h1 hzx hDz
  simp [this]

theorem exists_prev {x : ℕ} (h : blk D B x ≠ []) : ∃ x', Prev D B x' x := by
  refine ⟨(blk D B x).getLast h, ?_⟩
  have hm := List.getLast_mem h
  obtain ⟨hlt, hD, hn⟩ := mem_blk.mp hm
  refine ⟨hlt, hD, hn, fun z hz1 hz2 hDz => ?_⟩
  have hzm : z ∈ blk D B x := by
    refine mem_blk.mpr ⟨hz2, hDz, fun j h1 h2 => hn j (by omega) h2⟩
  have hs := blk_sorted (D := D) (B := B) x
  -- the last element is the largest one
  have hle : z ≤ (blk D B x).getLast h := by
    have key : ∀ (l : List ℕ) (hl : l ≠ []), l.Pairwise (· < ·) → ∀ z ∈ l, z ≤ l.getLast hl := by
      intro l
      induction l with
      | nil => intro hl; exact absurd rfl hl
      | cons a l ih =>
        intro hl hp z hz
        rcases l with _ | ⟨b, l⟩
        · simp at hz; simp [hz]
        · rw [List.getLast_cons (by simp)]
          rcases List.mem_cons.mp hz with rfl | hz
          · have := (List.pairwise_cons.mp hp).1 ((b :: l).getLast (by simp)) (List.getLast_mem _)
            omega
          · exact ih (by simp) (List.pairwise_cons.mp hp).2 z hz
    exact key _ h hs z hzm
  omega

theorem prev_unique {x' x'' x : ℕ} (h1 : Prev D B x' x) (h2 : Prev D B x'' x) : x' = x'' := by
  obtain ⟨a1, b1, c1, d1⟩ := h1
  obtain ⟨a2, b2, c2, d2⟩ := h2
  rcases lt_trichotomy x' x'' with h | h | h
  · exact absurd b2 (d1 x'' h a2)
  · exact h
  · exact absurd b1 (d2 x' h a1)

/-- **Uniqueness of the alignment.** A relation satisfying the recursive characterization
of "same index in the block" is that relation. -/
theorem align_unique (hDB : ∀ y, D y → ¬ B y) (R : ℕ → ℕ → Prop)
    (hR : ∀ x y, D x → D y →
      (R x y ↔ (blk D B x = [] ∧ blk D B y = []) ∨
        ∃ x' y', Prev D B x' x ∧ Prev D B y' y ∧ R x' y')) :
    ∀ x y, D x → D y → (R x y ↔ bidx D B x = bidx D B y) := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro y hx hy
    rw [hR x y hx hy]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨x', y', hx', hy', hr⟩)
      · simp [bidx, h1, h2]
      · have := (ih x' hx'.1 y' hx'.2.1 hy'.2.1).mp hr
        simp only [bidx] at this ⊢
        rw [blk_succ_of_prev hDB hx', blk_succ_of_prev hDB hy']
        simp [this]
    · intro h
      by_cases hb : blk D B x = []
      · left
        refine ⟨hb, ?_⟩
        simp only [bidx, hb, List.length_nil] at h
        exact List.eq_nil_of_length_eq_zero h.symm
      · right
        obtain ⟨x', hx'⟩ := exists_prev hb
        have hby : blk D B y ≠ [] := by
          intro hy0
          simp only [bidx, hy0, List.length_nil] at h
          exact hb (List.eq_nil_of_length_eq_zero h)
        obtain ⟨y', hy'⟩ := exists_prev hby
        refine ⟨x', y', hx', hy', (ih x' hx'.1 y' hx'.2.1 hy'.2.1).mpr ?_⟩
        simp only [bidx] at h ⊢
        rw [blk_succ_of_prev hDB hx', blk_succ_of_prev hDB hy'] at h
        simpa using h

/-- The alignment relation satisfies its recursive characterization. -/
theorem align_spec (hDB : ∀ y, D y → ¬ B y) (x y : ℕ) :
    bidx D B x = bidx D B y ↔ (blk D B x = [] ∧ blk D B y = []) ∨
        ∃ x' y', Prev D B x' x ∧ Prev D B y' y ∧ bidx D B x' = bidx D B y' := by
  constructor
  · intro h
    by_cases hb : blk D B x = []
    · left
      refine ⟨hb, ?_⟩
      simp only [bidx, hb, List.length_nil] at h
      exact List.eq_nil_of_length_eq_zero h.symm
    · right
      obtain ⟨x', hx'⟩ := exists_prev hb
      have hby : blk D B y ≠ [] := by
        intro hy0
        simp only [bidx, hy0, List.length_nil] at h
        exact hb (List.eq_nil_of_length_eq_zero h)
      obtain ⟨y', hy'⟩ := exists_prev hby
      refine ⟨x', y', hx', hy', ?_⟩
      simp only [bidx] at h ⊢
      rw [blk_succ_of_prev hDB hx', blk_succ_of_prev hDB hy'] at h
      simpa using h
  · rintro (⟨h1, h2⟩ | ⟨x', y', hx', hy', hr⟩)
    · simp [bidx, h1, h2]
    · simp only [bidx] at hr ⊢
      rw [blk_succ_of_prev hDB hx', blk_succ_of_prev hDB hy']
      simp [hr]

end Blocks

/-! ### Binary numbers -/

theorem ofBits_cons (b : Bool) (l : List Bool) : Spec.ofBits (b :: l) = 2 * Spec.ofBits l + b.toNat :=
  rfl

theorem ofBits_nil : Spec.ofBits [] = 0 := rfl

theorem ofBits_eq_zero_iff (l : List Bool) : Spec.ofBits l = 0 ↔ ∀ t, l.getD t false = false := by
  induction l with
  | nil => simp [ofBits_nil]
  | cons b l ih =>
    rw [ofBits_cons]
    constructor
    · intro h t
      cases t with
      | zero => cases b <;> simp_all
      | succ t =>
        simp only [List.getD_cons_succ]
        exact ih.mp (by cases b <;> simp at h <;> omega) t
    · intro h
      have hb : b = false := by simpa using h 0
      have := ih.mpr (fun t => by simpa using h (t + 1))
      simp [hb, this]

theorem ofBits_eq_iff (l l' : List Bool) :
    Spec.ofBits l = Spec.ofBits l' ↔ ∀ t, l.getD t false = l'.getD t false := by
  induction l generalizing l' with
  | nil =>
    rw [ofBits_nil, eq_comm, ofBits_eq_zero_iff]
    simp only [List.getD_nil]
    exact forall_congr' fun t => eq_comm
  | cons b l ih =>
    cases l' with
    | nil =>
      rw [ofBits_nil, ofBits_eq_zero_iff]
      simp
    | cons b' l' =>
      rw [ofBits_cons, ofBits_cons]
      constructor
      · intro h
        have hb : b = b' := by
          cases b <;> cases b' <;> simp only [Bool.toNat_false, Bool.toNat_true] at h <;>
            first | rfl | (exfalso; omega)
        subst hb
        have : Spec.ofBits l = Spec.ofBits l' := by omega
        intro t
        cases t with
        | zero => rfl
        | succ t => simpa using (ih l').mp this t
      · intro h
        have hb : b = b' := by simpa using h 0
        subst hb
        have := (ih l').mpr (fun t => by simpa using h (t + 1))
        rw [this]

end Proof
