import Proof.Chain

/-!
# The instance built from a set system

The ground elements and the sets are indices `< n`.  Bit positions are
`pos g a b r = 4 ((g n + a) n + b) + r`.
-/

namespace Proof

open Finset

section Inst

variable (n : ℕ) (Elems Fams : Finset ℕ) (Mem : ℕ → ℕ → Prop) [DecidableRel Mem]

/-- Bit positions. -/
def pos (g a b r : ℕ) : ℕ := 4 * ((g * n + a) * n + b) + r

/-- Separator bit of a ground element. -/
def sepB (e : ℕ) : ℕ := pos n 1 e 0 1
/-- Value bit of an incidence. -/
def valB (e f : ℕ) : ℕ := pos n 1 e f 2
/-- Top bit of the item of a set. -/
def top1 (f : ℕ) : ℕ := pos n 2 f 0 3
/-- Top bit of the padding of a set. -/
def top2 (f : ℕ) : ℕ := pos n 3 f 0 3
/-- Anchor bits. -/
def zB1 : ℕ := pos n 4 0 0 3
/-- Anchor bits. -/
def zB2 : ℕ := pos n 5 0 0 3

/-- The ground elements of a set, sorted. -/
def innerEs (f : ℕ) : List ℕ := (Elems.filter (fun e => Mem e f)).sort (· ≤ ·)

/-- The inner chain of an item. -/
def innerL (f : ℕ) : List (Finset ℕ × ℕ) := (innerEs Elems Mem f).map (fun e => ({0}, valB n e f))

/-- The inner part of an item, with marker choice `B`. -/
def inner (f : ℕ) (B : Finset ℕ) : Finset ℕ := chain B (innerL n Elems Mem f)

/-- The top-level chain. -/
def topL (chI chP : ℕ → Finset ℕ) : List (Finset ℕ × ℕ) :=
  (Elems.sort (· ≤ ·)).map (fun e => ({0}, sepB n e)) ++
    (Fams.sort (· ≤ ·)).map (fun f => (inner n Elems Mem f (chI f), top1 n f)) ++
    (Fams.sort (· ≤ ·)).map (fun f => (chP f, top2 n f)) ++ [({0}, zB1 n), ({0}, zB2 n)]

/-- The instance, for marker choices `chI` (items) and `chP` (paddings). -/
def inst (chI chP : ℕ → Finset ℕ) : Finset ℕ := chain {0} (topL n Elems Fams Mem chI chP)

end Inst

/-! ### Validity -/

theorem Valid_append (L1 L2 : List (Finset ℕ × ℕ)) (b : ℕ) :
    Valid b (L1 ++ L2) ↔ Valid b L1 ∧ Valid (topB b L1) L2 := by
  induction L1 generalizing b with
  | nil => simp [Valid, topB]
  | cons p L ih => simp only [List.cons_append, Valid, topB, ih]; tauto

theorem topB_append (L1 L2 : List (Finset ℕ × ℕ)) (b : ℕ) :
    topB b (L1 ++ L2) = topB (topB b L1) L2 := by
  induction L1 generalizing b with
  | nil => rfl
  | cons p L ih => simp only [List.cons_append, topB, ih]

theorem valid_map (l : List ℕ) (hl : l.Pairwise (· < ·)) (C : ℕ → Finset ℕ) (H : ℕ → ℕ)
    (hH : ∀ a ∈ l, ∀ b ∈ l, a < b → H a < H b) (hC : ∀ e ∈ l, (C e).Nonempty ∧ ∀ x ∈ C e, x < 2 ^ H e)
    (h1 : ∀ e ∈ l, 1 ≤ H e) (B : ℕ) (hB : ∀ e ∈ l, H e + 1 ≤ B) :
    ∀ b, (∀ e ∈ l, b ≤ H e) → Valid b (l.map fun e => (C e, H e)) ∧ topB b (l.map fun e => (C e, H e)) ≤ max b B := by
  induction l with
  | nil => intro b _; simp [Valid, topB]
  | cons a l ih =>
    intro b hb
    rw [List.pairwise_cons] at hl
    obtain ⟨e1, e2⟩ := ih hl.2 (fun x hx y hy => hH x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
      (fun e he => hC e (List.mem_cons_of_mem _ he)) (fun e he => h1 e (List.mem_cons_of_mem _ he))
      (fun e he => hB e (List.mem_cons_of_mem _ he)) (H a + 1)
      (fun e he => hH a List.mem_cons_self e (List.mem_cons_of_mem _ he) (hl.1 e he))
    refine ⟨⟨hb a List.mem_cons_self, h1 a List.mem_cons_self, (hC a List.mem_cons_self).1,
      (hC a List.mem_cons_self).2, e1⟩, ?_⟩
    simp only [List.map_cons, topB]
    have := hB a List.mem_cons_self
    omega

theorem sort_pairwise_lt (s : Finset ℕ) : (s.sort (· ≤ ·)).Pairwise (· < ·) := by
  have h1 := s.pairwise_sort (· ≤ ·)
  have h2 := s.sort_nodup (· ≤ ·)
  exact (List.Pairwise.and h1 (List.nodup_iff_pairwise_ne.mp h2)).imp (fun h => lt_of_le_of_ne h.1 h.2)

section Props

variable {n : ℕ} {Elems Fams : Finset ℕ} {Mem : ℕ → ℕ → Prop} [DecidableRel Mem]

/-- Admissible marker choices. -/
def Choice (B : Finset ℕ) : Prop := B.Nonempty ∧ B ⊆ {0, 1}

theorem choice_lt {B : Finset ℕ} (h : Choice B) {H : ℕ} (hH : 1 ≤ H) : ∀ x ∈ B, x < 2 ^ H := by
  intro x hx
  have := h.2 hx
  simp at this
  have : 2 ≤ 2 ^ H := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ H := Nat.pow_le_pow_right (by norm_num) hH
  omega

theorem valB_lt_top1 (hn : 1 ≤ n) {e f : ℕ} (he : e < n) (hf : f < n) (f' : ℕ) :
    valB n e f + 1 ≤ top1 n f' := by
  unfold valB top1 pos
  have : e * n + f < n * n := by nlinarith
  nlinarith

theorem valid_inner (hn : 1 ≤ n) (hE : ∀ e ∈ Elems, e < n) {f : ℕ} (hf : f < n) {B : Finset ℕ}
    (hB : Choice B) :
    Valid 1 (innerL n Elems Mem f) ∧ (∀ x ∈ inner n Elems Mem f B, x < 2 ^ top1 n f) ∧
      (inner n Elems Mem f B).Nonempty := by
  have hv := valid_map (innerEs Elems Mem f) (sort_pairwise_lt _) (fun _ => {0}) (fun e => valB n e f)
    (by intro a _ b _ hab; unfold valB pos; nlinarith)
    (by intro e _; refine ⟨by simp, fun x hx => ?_⟩; simp at hx; subst hx; positivity)
    (by intro e _; unfold valB pos; omega) (top1 n f)
    (by intro e he; simp [innerEs] at he; exact valB_lt_top1 hn (hE e he.1) hf f) 1
    (by intro e _; unfold valB pos; omega)
  obtain ⟨p1, p2, p3⟩ := chain_props (innerL n Elems Mem f) 1 B hv.1 hB.1 (choice_lt hB le_rfl)
  refine ⟨hv.1, fun x hx => lt_pow_mono (p2 x hx) ?_, p1⟩
  have := hv.2
  have h1 : 1 ≤ top1 n f := by unfold top1 pos; omega
  unfold innerL
  omega

end Props

end Proof

namespace Proof

open Finset

section Props2

variable {n : ℕ} {Elems Fams : Finset ℕ} {Mem : ℕ → ℕ → Prop} [DecidableRel Mem]

theorem pos_mod (n g a b r : ℕ) (hr : r < 4) : pos n g a b r % 4 = r := by unfold pos; omega

theorem valid_top (hn : 1 ≤ n) (hE : ∀ e ∈ Elems, e < n) (hF : ∀ f ∈ Fams, f < n)
    {chI chP : ℕ → Finset ℕ} (hI : ∀ f, Choice (chI f)) (hP : ∀ f, Choice (chP f)) :
    Valid 1 (topL n Elems Fams Mem chI chP) := by
  unfold topL
  have hn2 : 1 ≤ n * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨v1, t1⟩ := valid_map (Elems.sort (· ≤ ·)) (sort_pairwise_lt _) (fun _ => {0}) (sepB n)
    (by intro a _ b _ hab; unfold sepB pos; nlinarith)
    (by intro e _; refine ⟨by simp, fun x hx => ?_⟩; simp at hx; subst hx; positivity)
    (by intro e _; unfold sepB pos; omega) (8 * (n * n))
    (by intro e he; rw [mem_sort] at he; have := hE e he; unfold sepB pos; nlinarith) 1
    (by intro e _; unfold sepB pos; omega)
  obtain ⟨v2, t2⟩ := valid_map (Fams.sort (· ≤ ·)) (sort_pairwise_lt _)
    (fun f => inner n Elems Mem f (chI f)) (top1 n)
    (by intro a _ b _ hab; unfold top1 pos; nlinarith)
    (by intro f hf; rw [mem_sort] at hf
        obtain ⟨-, h2, h3⟩ := valid_inner (Mem := Mem) hn hE (hF f hf) (hI f)
        exact ⟨h3, h2⟩)
    (by intro e _; unfold top1 pos; omega) (12 * (n * n))
    (by intro f hf; rw [mem_sort] at hf; have := hF f hf; unfold top1 pos; nlinarith)
    (topB 1 ((Elems.sort (· ≤ ·)).map (fun e => ({0}, sepB n e))))
    (by intro f _; unfold top1 pos; have := t1; have : 1 ≤ 8 * (n * n) := by omega
        rw [max_eq_right this] at t1; nlinarith)
  obtain ⟨v3, t3⟩ := valid_map (Fams.sort (· ≤ ·)) (sort_pairwise_lt _) chP (top2 n)
    (by intro a _ b _ hab; unfold top2 pos; nlinarith)
    (by intro f _; exact ⟨(hP f).1, choice_lt (hP f) (by unfold top2 pos; omega)⟩)
    (by intro e _; unfold top2 pos; omega) (16 * (n * n))
    (by intro f hf; rw [mem_sort] at hf; have := hF f hf; unfold top2 pos; nlinarith)
    (topB (topB 1 ((Elems.sort (· ≤ ·)).map (fun e => ({0}, sepB n e))))
      ((Fams.sort (· ≤ ·)).map (fun f => (inner n Elems Mem f (chI f), top1 n f))))
    (by intro f _
        have h1 : 1 ≤ 8 * (n * n) := by omega
        rw [max_eq_right h1] at t1
        have : max (topB 1 ((Elems.sort (· ≤ ·)).map (fun e => ({0}, sepB n e)))) (12 * (n * n)) ≤ 12 * (n * n) :=
          max_le (by omega) le_rfl
        unfold top2 pos; nlinarith)
  rw [Valid_append, Valid_append, Valid_append]
  refine ⟨⟨⟨v1, v2⟩, by rw [topB_append]; exact v3⟩, ?_⟩
  rw [topB_append, topB_append]
  set b3 := topB (topB (topB 1 ((Elems.sort (· ≤ ·)).map (fun e => ({0}, sepB n e))))
      ((Fams.sort (· ≤ ·)).map (fun f => (inner n Elems Mem f (chI f), top1 n f))))
      ((Fams.sort (· ≤ ·)).map (fun f => (chP f, top2 n f)))
  have hb3 : b3 ≤ 16 * (n * n) := by
    have h1 : 1 ≤ 8 * (n * n) := by omega
    rw [max_eq_right h1] at t1
    have := le_trans t2 (max_le (by omega) (by omega : 12 * (n * n) ≤ 16 * (n * n)))
    exact le_trans t3 (max_le (by omega) le_rfl)
  refine ⟨?_, ?_, by simp, ?_, ?_, ?_, by simp, ?_, trivial⟩
  · show b3 ≤ zB1 n; unfold zB1 pos; nlinarith
  · show 1 ≤ zB1 n; unfold zB1 pos; omega
  · intro x hx; simp at hx; subst hx; positivity
  · show zB1 n + 1 ≤ zB2 n; unfold zB1 zB2 pos; nlinarith
  · show 1 ≤ zB2 n; unfold zB2 pos; omega
  · intro x hx; simp at hx; subst hx; positivity

end Props2

end Proof

namespace Proof

open Finset

theorem bc_singleton (x h : ℕ) : bc {x} h = 1 := by unfold bc; simp

theorem nodes_singleton (x j : ℕ) : nodes {x} j = 0 := by unfold nodes; simp [bc_singleton]

theorem nodes_choice {B : Finset ℕ} (hB : Choice B) {j : ℕ} (hj : 1 ≤ j) : nodes B j = 0 :=
  nodes_of_lt hB.1 (choice_lt hB le_rfl) hj

theorem cov_choice {B : Finset ℕ} (hB : Choice B) {j : ℕ} (hj : 1 ≤ j) : cov B j = 0 :=
  cov_of_lt (choice_lt hB le_rfl) hj

theorem Pw_choice {B : Finset ℕ} (hB : Choice B) : Pw B = 0 := by
  rw [Pw_nodes hB.1]
  apply sum_eq_zero
  intro j hj
  rw [mem_Ico] at hj
  rw [nodes_choice hB hj.1]; simp

theorem choice_zero : Choice {0} := ⟨by simp, by simp⟩
theorem choice_full : Choice {0, 1} := ⟨by simp, by simp⟩

theorem sum_map_zero {α : Type} (l : List α) (g : α → ℕ) (h : ∀ a ∈ l, g a = 0) : (l.map g).sum = 0 := by
  apply List.sum_eq_zero; intro x hx; rw [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx; exact h a ha

section Profile

variable {n : ℕ} {Elems Fams : Finset ℕ} {Mem : ℕ → ℕ → Prop} [DecidableRel Mem]
  (hn : 1 ≤ n) (hE : ∀ e ∈ Elems, e < n) (hF : ∀ f ∈ Fams, f < n)
  {chI chP : ℕ → Finset ℕ} (hI : ∀ f, Choice (chI f)) (hP : ∀ f, Choice (chP f))
include hn hE hF hI hP

theorem nodes_inner {f : ℕ} (hf : f < n) {j : ℕ} (hj : 1 ≤ j) (hj4 : j % 4 ≠ 2) :
    nodes (inner n Elems Mem f (chI f)) j = 0 := by
  obtain ⟨v, -, -⟩ := valid_inner (Mem := Mem) hn hE hf (hI f)
  unfold inner
  rw [nodes_chain _ 1 _ v (hI f).1 (choice_lt (hI f) le_rfl), nodes_choice (hI f) hj, zero_add]
  apply sum_map_zero
  intro p hp
  unfold innerL at hp
  rw [List.mem_map] at hp
  obtain ⟨e, _, rfl⟩ := hp
  simp only [nodes_singleton, zero_add]
  rw [if_neg]; intro h; have := pos_mod n 1 e f 2 (by norm_num); unfold valB at h; omega

theorem nodes_inst_sep {j : ℕ} (hj : j % 4 = 1) :
    nodes (inst n Elems Fams Mem chI chP) j =
      ((Elems.sort (· ≤ ·)).map (fun e => if j = sepB n e then 1 else 0)).sum := by
  unfold inst
  rw [nodes_chain _ 1 _ (valid_top hn hE hF hI hP) (by simp) (by intro x hx; simp at hx; subst hx; positivity),
    nodes_singleton, zero_add]
  unfold topL
  simp only [List.map_append, List.sum_append]
  have h1 : (((Elems.sort (· ≤ ·)).map (fun e => ({0}, sepB n e))).map
      (fun p => nodes p.1 j + if j = p.2 then 1 else 0)).sum =
      ((Elems.sort (· ≤ ·)).map (fun e => if j = sepB n e then 1 else 0)).sum := by
    rw [List.map_map]; congr 1; apply List.map_congr_left; intro e _; simp [nodes_singleton]
  have h2 : (((Fams.sort (· ≤ ·)).map (fun f => (inner n Elems Mem f (chI f), top1 n f))).map
      (fun p => nodes p.1 j + if j = p.2 then 1 else 0)).sum = 0 := by
    rw [List.map_map]; apply sum_map_zero; intro f hf; rw [mem_sort] at hf
    simp only [Function.comp]
    rw [nodes_inner hn hE hF hI hP (hF f hf) (by omega) (by omega), if_neg]
    intro h; have := pos_mod n 2 f 0 3 (by norm_num); unfold top1 at h; omega
  have h3 : (((Fams.sort (· ≤ ·)).map (fun f => (chP f, top2 n f))).map
      (fun p => nodes p.1 j + if j = p.2 then 1 else 0)).sum = 0 := by
    rw [List.map_map]; apply sum_map_zero; intro f _
    simp only [Function.comp]
    rw [nodes_choice (hP f) (by omega), if_neg]
    intro h; have := pos_mod n 3 f 0 3 (by norm_num); unfold top2 at h; omega
  rw [h1, h2, h3]
  have h4 : j ≠ zB1 n := by intro h; have := pos_mod n 4 0 0 3 (by norm_num); unfold zB1 at h; omega
  have h5 : j ≠ zB2 n := by intro h; have := pos_mod n 5 0 0 3 (by norm_num); unfold zB2 at h; omega
  simp [nodes_singleton, h4, h5]

open Classical in
theorem cov_inst_val {j : ℕ} (hj : j % 4 = 2) :
    cov (inst n Elems Fams Mem chI chP) j =
      ((Fams.sort (· ≤ ·)).map (fun f => ((innerEs Elems Mem f).map
        (fun e => if j = valB n e f ∧ dbl (chI f) then 1 else 0)).sum)).sum := by
  unfold inst
  rw [cov_chain _ 1 _ (valid_top hn hE hF hI hP) (by simp) (by intro x hx; simp at hx; subst hx; positivity) j ?_,
    cov_singleton, zero_add]
  · unfold topL
    simp only [List.map_append, List.sum_append, List.map_map]
    have h1 : ((Elems.sort (· ≤ ·)).map ((fun p : Finset ℕ × ℕ => cov p.1 j) ∘ fun e => ({0}, sepB n e))).sum = 0 :=
      sum_map_zero _ _ (fun e _ => cov_singleton 0 j)
    have h3 : ((Fams.sort (· ≤ ·)).map ((fun p : Finset ℕ × ℕ => cov p.1 j) ∘ fun f => (chP f, top2 n f))).sum = 0 :=
      sum_map_zero _ _ (fun f _ => cov_choice (hP f) (by omega))
    rw [h1, h3]
    simp only [cov_singleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
    congr 1
    apply List.map_congr_left
    intro f hf
    rw [mem_sort] at hf
    simp only [Function.comp]
    obtain ⟨v, -, -⟩ := valid_inner (Mem := Mem) hn hE (hF f hf) (hI f)
    unfold inner
    have hL0 : ∀ p ∈ innerL n Elems Mem f, p.1 = {0} := by
      intro p hp; unfold innerL at hp; rw [List.mem_map] at hp
      obtain ⟨e, _, rfl⟩ := hp; rfl
    have hci := cov_chain_inner (innerL n Elems Mem f) hL0 1 (chI f) v (hI f).1 (choice_lt (hI f) le_rfl) j
    rw [hci.1, cov_choice (hI f) (by omega), zero_add]
    unfold innerL
    rw [List.map_map]
    rfl
  · intro p hp
    unfold topL at hp
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with ((⟨e, _, rfl⟩ | ⟨f, _, rfl⟩) | ⟨f, _, rfl⟩) | rfl | rfl
    · intro h; have := pos_mod n 1 e 0 1 (by norm_num); unfold sepB at h; simp at h; omega
    · intro h; have := pos_mod n 2 f 0 3 (by norm_num); unfold top1 at h; simp at h; omega
    · intro h; have := pos_mod n 3 f 0 3 (by norm_num); unfold top2 at h; simp at h; omega
    · intro h; have := pos_mod n 4 0 0 3 (by norm_num); unfold zB1 at h; simp at h; omega
    · intro h; have := pos_mod n 5 0 0 3 (by norm_num); unfold zB2 at h; simp at h; omega

end Profile

end Proof

namespace Proof

open Finset

theorem list_sum_sort (s : Finset ℕ) (g : ℕ → ℕ) : ((s.sort (· ≤ ·)).map g).sum = ∑ x ∈ s, g x := by
  rw [← List.sum_toFinset g (s.sort_nodup _), sort_toFinset]

theorem testBit_sum (s : Finset ℕ) (j : ℕ) : (∑ i ∈ s, 2 ^ i).testBit j ↔ j ∈ s := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]


end Proof
