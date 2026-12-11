import Proof.Instance

/-!
# Decoding bit positions, and the node/cover profile of the instance
-/

namespace Proof

open Finset

/-- Decoding of a bit index into `(g, a, b, r)`. -/
def dec (n j : ℕ) : ℕ × ℕ × ℕ × ℕ := (j / 4 / n / n, j / 4 / n % n, j / 4 % n, j % 4)

theorem dec_pos {n g a b r : ℕ} (ha : a < n) (hb : b < n) (hr : r < 4) :
    dec n (pos n g a b r) = (g, a, b, r) := by
  unfold dec pos
  have h4 : (4 * ((g * n + a) * n + b) + r) / 4 = (g * n + a) * n + b := by omega
  have hn : 0 < n := by omega
  rw [h4]
  have e1 : ((g * n + a) * n + b) / n = g * n + a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb, zero_add]
  have e2 : ((g * n + a) * n + b) % n = b := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  have e3 : (g * n + a) / n = g := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt ha, zero_add]
  have e4 : (g * n + a) % n = a := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  simp only [Prod.mk.injEq]
  refine ⟨by rw [e1, e3], by rw [e1, e4], e2, by omega⟩

theorem pos_dec {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    pos n (dec n j).1 (dec n j).2.1 (dec n j).2.2.1 (dec n j).2.2.2 = j := by
  unfold dec pos
  have h1 := Nat.div_add_mod (j / 4 / n) n
  have h2 := Nat.div_add_mod (j / 4) n
  have h3 := Nat.div_add_mod j 4
  nlinarith [Nat.div_add_mod (j / 4 / n) n, Nat.div_add_mod (j / 4) n, Nat.div_add_mod j 4]

theorem dec_lt {n : ℕ} (hn : 1 ≤ n) (j : ℕ) : (dec n j).2.1 < n ∧ (dec n j).2.2.1 < n ∧ (dec n j).2.2.2 < 4 := by
  unfold dec
  exact ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩

theorem eq_pos_iff {n g a b r : ℕ} (hn : 1 ≤ n) (ha : a < n) (hb : b < n) (hr : r < 4) (j : ℕ) :
    j = pos n g a b r ↔ dec n j = (g, a, b, r) := by
  constructor
  · rintro rfl; exact dec_pos ha hb hr
  · intro h
    rw [← pos_dec hn j, h]

/-- Sum of indicators over a nodup list with an injective map. -/
theorem ind_sum (l : List ℕ) (hl : l.Nodup) (h : ℕ → ℕ) (hinj : ∀ a ∈ l, ∀ b ∈ l, h a = h b → a = b) (j : ℕ) :
    (l.map (fun e => if j = h e then 1 else 0)).sum = if ∃ e ∈ l, j = h e then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons]
    rw [ih hl.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))]
    by_cases h1 : j = h a
    · have : ¬ ∃ e ∈ l, j = h e := by
        rintro ⟨e, he, rfl⟩
        have := hinj a List.mem_cons_self e (List.mem_cons_of_mem _ he) h1.symm
        subst this; exact hl.1 he
      rw [if_pos h1, if_neg this, if_pos ⟨a, List.mem_cons_self, h1⟩]
    · rw [if_neg h1, zero_add]
      congr 1
      apply propext
      constructor
      · rintro ⟨e, he, e'⟩; exact ⟨e, List.mem_cons_of_mem _ he, e'⟩
      · rintro ⟨e, he, e'⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact absurd e' h1
        · exact ⟨e, he, e'⟩

section Kind

variable (n : ℕ) (Elems Fams : Finset ℕ) (Mem : ℕ → ℕ → Prop) [DecidableRel Mem]

/-- The node bits, decoded. -/
def nodeKind (t : ℕ × ℕ × ℕ × ℕ) : Prop :=
  (t.1 = 1 ∧ t.2.2.1 = 0 ∧ t.2.2.2 = 1 ∧ t.2.1 ∈ Elems) ∨
  (t.1 = 1 ∧ t.2.2.2 = 2 ∧ t.2.1 ∈ Elems ∧ t.2.2.1 ∈ Fams ∧ Mem t.2.1 t.2.2.1) ∨
  (t.1 = 2 ∧ t.2.2.1 = 0 ∧ t.2.2.2 = 3 ∧ t.2.1 ∈ Fams) ∨
  (t.1 = 3 ∧ t.2.2.1 = 0 ∧ t.2.2.2 = 3 ∧ t.2.1 ∈ Fams) ∨
  (t.1 = 4 ∧ t.2.1 = 0 ∧ t.2.2.1 = 0 ∧ t.2.2.2 = 3) ∨
  (t.1 = 5 ∧ t.2.1 = 0 ∧ t.2.2.1 = 0 ∧ t.2.2.2 = 3)

end Kind

end Proof

namespace Proof

open Finset

theorem ind_add_disj (P Q : Prop) [Decidable P] [Decidable Q] (h : ¬(P ∧ Q)) :
    (if P then 1 else 0) + (if Q then 1 else 0) = if P ∨ Q then (1 : ℕ) else 0 := by
  by_cases hp : P <;> by_cases hq : Q <;> simp_all

theorem sum_ind_eq (s : Finset ℕ) (x : ℕ) (P : Prop) [Decidable P] (g : ℕ → ℕ)
    (hg : ∀ e ∈ s, g e = if x = e then (if P then 1 else 0) else 0) :
    ∑ e ∈ s, g e = if x ∈ s ∧ P then 1 else 0 := by
  rw [sum_congr rfl hg, sum_ite_eq]
  by_cases hx : x ∈ s <;> by_cases hp : P <;> simp [hx, hp]

section Prof

variable {n : ℕ} {Elems Fams : Finset ℕ} {Mem : ℕ → ℕ → Prop} [DecidableRel Mem]
  (hn : 1 ≤ n) (hE : ∀ e ∈ Elems, e < n) (hF : ∀ f ∈ Fams, f < n)
  {chI chP : ℕ → Finset ℕ} (hI : ∀ f, Choice (chI f)) (hP : ∀ f, Choice (chP f))
include hn hE hF hI hP

theorem nodes_inst_expand {j : ℕ} (hj : 1 ≤ j) :
    nodes (inst n Elems Fams Mem chI chP) j =
      (∑ e ∈ Elems, if j = sepB n e then 1 else 0) +
      (∑ f ∈ Fams, ((∑ e ∈ Elems.filter (fun e => Mem e f), if j = valB n e f then 1 else 0) +
        if j = top1 n f then 1 else 0)) +
      (∑ f ∈ Fams, if j = top2 n f then 1 else 0) +
      (if j = zB1 n then 1 else 0) + (if j = zB2 n then 1 else 0) := by
  unfold inst
  rw [nodes_chain _ 1 _ (valid_top hn hE hF hI hP) (by simp) (by intro x hx; simp at hx; subst hx; positivity),
    nodes_singleton, zero_add]
  unfold topL
  simp only [List.map_append, List.sum_append, List.map_map, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Function.comp, nodes_singleton, zero_add, add_zero]
  rw [list_sum_sort, list_sum_sort, list_sum_sort]
  have a1 : ∑ x ∈ Elems, ((fun p : Finset ℕ × ℕ => nodes p.1 j + if j = p.2 then 1 else 0) ∘ fun e => ({0}, sepB n e)) x =
      ∑ e ∈ Elems, if j = sepB n e then 1 else 0 := by
    apply sum_congr rfl; intro e _; simp [nodes_singleton]
  have a2 : ∑ x ∈ Fams, ((fun p : Finset ℕ × ℕ => nodes p.1 j + if j = p.2 then 1 else 0) ∘ fun f => (inner n Elems Mem f (chI f), top1 n f)) x =
      ∑ f ∈ Fams, ((∑ e ∈ Elems.filter (fun e => Mem e f), if j = valB n e f then 1 else 0) + if j = top1 n f then 1 else 0) := by
    apply sum_congr rfl
    intro f hf
    obtain ⟨v, -, -⟩ := valid_inner (Mem := Mem) hn hE (hF f hf) (hI f)
    simp only [Function.comp]
    unfold inner
    rw [nodes_chain _ 1 _ v (hI f).1 (choice_lt (hI f) le_rfl), nodes_choice (hI f) hj, zero_add]
    unfold innerL innerEs
    rw [List.map_map, list_sum_sort]
    simp only [Function.comp, nodes_singleton, zero_add]
  have a3 : ∑ x ∈ Fams, ((fun p : Finset ℕ × ℕ => nodes p.1 j + if j = p.2 then 1 else 0) ∘ fun f => (chP f, top2 n f)) x =
      ∑ f ∈ Fams, if j = top2 n f then 1 else 0 := by
    apply sum_congr rfl; intro f _; (try simp only [Function.comp]); rw [nodes_choice (hP f) hj, zero_add]
  rw [a1, a2, a3]
  ring

end Prof

end Proof

namespace Proof

open Finset

theorem pos_eq_iff' {n g a b r : ℕ} (hn : 1 ≤ n) (ha : a < n) (hb : b < n) (hr : r < 4) (j : ℕ) :
    j = pos n g a b r ↔ ((dec n j).1 = g ∧ (dec n j).2.1 = a ∧ (dec n j).2.2.1 = b ∧ (dec n j).2.2.2 = r) := by
  rw [eq_pos_iff hn ha hb hr]
  constructor
  · intro h; rw [h]; exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨h1, h2, h3, h4⟩; rw [← h1, ← h2, ← h3, ← h4]

section Prof2

variable {n : ℕ} {Elems Fams : Finset ℕ} {Mem : ℕ → ℕ → Prop} [DecidableRel Mem]
  (hn : 1 ≤ n) (hE : ∀ e ∈ Elems, e < n) (hF : ∀ f ∈ Fams, f < n)
  {chI chP : ℕ → Finset ℕ} (hI : ∀ f, Choice (chI f)) (hP : ∀ f, Choice (chP f))
include hn hE hF hI hP

set_option maxHeartbeats 1000000 in
open Classical in
theorem nodes_inst_dec {j : ℕ} (hj : 1 ≤ j) :
    nodes (inst n Elems Fams Mem chI chP) j = if nodeKind Elems Fams Mem (dec n j) then 1 else 0 := by
  rw [nodes_inst_expand hn hE hF hI hP hj]
  set t := dec n j with ht
  have hn0 : 0 < n := by omega
  have s1 : (∑ e ∈ Elems, if j = sepB n e then 1 else 0) =
      if t.2.1 ∈ Elems ∧ (t.1 = 1 ∧ t.2.2.1 = 0 ∧ t.2.2.2 = 1) then 1 else 0 := by
    apply sum_ind_eq
    intro e he
    unfold sepB
    have key := pos_eq_iff' (g := 1) (a := e) (b := 0) (r := 1) hn (hE e he) hn0 (by norm_num) j
    rw [← ht] at key
    simp only [key]
    by_cases h : t.2.1 = e <;> simp [h] <;> tauto
  have s2 : (∑ f ∈ Fams, ((∑ e ∈ Elems.filter (fun e => Mem e f), if j = valB n e f then 1 else 0) +
        if j = top1 n f then 1 else 0)) =
      (if t.2.2.1 ∈ Fams ∧ (t.2.1 ∈ Elems ∧ Mem t.2.1 t.2.2.1 ∧ t.1 = 1 ∧ t.2.2.2 = 2) then 1 else 0) +
      (if t.2.1 ∈ Fams ∧ (t.1 = 2 ∧ t.2.2.1 = 0 ∧ t.2.2.2 = 3) then 1 else 0) := by
    rw [sum_add_distrib]
    congr 1
    · apply sum_ind_eq
      intro f hf
      rw [sum_ind_eq (Elems.filter (fun e => Mem e f)) t.2.1 (t.1 = 1 ∧ t.2.2.1 = f ∧ t.2.2.2 = 2)]
      · by_cases h : t.2.2.1 = f
        · subst h; simp only [mem_filter, if_true]
          by_cases h1 : t.2.1 ∈ Elems <;> by_cases h2 : Mem t.2.1 t.2.2.1 <;> simp [h1, h2] <;> (try tauto)
        · simp only [h, and_false, false_and, if_false]
      · intro e he
        rw [mem_filter] at he
        unfold valB
        have key := pos_eq_iff' (g := 1) (a := e) (b := f) (r := 2) hn (hE e he.1) (hF f hf) (by norm_num) j
        rw [← ht] at key
        simp only [key]
        by_cases h : t.2.1 = e <;> simp [h] <;> tauto
    · apply sum_ind_eq
      intro f hf
      unfold top1
      have key := pos_eq_iff' (g := 2) (a := f) (b := 0) (r := 3) hn (hF f hf) hn0 (by norm_num) j
      rw [← ht] at key
      simp only [key]
      by_cases h : t.2.1 = f <;> simp [h] <;> tauto
  have s3 : (∑ f ∈ Fams, if j = top2 n f then 1 else 0) =
      if t.2.1 ∈ Fams ∧ (t.1 = 3 ∧ t.2.2.1 = 0 ∧ t.2.2.2 = 3) then 1 else 0 := by
    apply sum_ind_eq
    intro f hf
    unfold top2
    have key := pos_eq_iff' (g := 3) (a := f) (b := 0) (r := 3) hn (hF f hf) hn0 (by norm_num) j
    rw [← ht] at key
    simp only [key]
    by_cases h : t.2.1 = f <;> simp [h] <;> tauto
  have s4 : (if j = zB1 n then 1 else 0) = if (t.1 = 4 ∧ t.2.1 = 0 ∧ t.2.2.1 = 0 ∧ t.2.2.2 = 3) then 1 else 0 := by
    unfold zB1
    have key := pos_eq_iff' (g := 4) (a := 0) (b := 0) (r := 3) hn hn0 hn0 (by norm_num) j
    rw [← ht] at key
    simp only [key]
  have s5 : (if j = zB2 n then 1 else 0) = if (t.1 = 5 ∧ t.2.1 = 0 ∧ t.2.2.1 = 0 ∧ t.2.2.2 = 3) then 1 else 0 := by
    unfold zB2
    have key := pos_eq_iff' (g := 5) (a := 0) (b := 0) (r := 3) hn hn0 hn0 (by norm_num) j
    rw [← ht] at key
    simp only [key]
  rw [s1, s2, s3, s4, s5]
  unfold nodeKind
  rcases (show t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 ∨ t.1 = 5 ∨
      (t.1 ≠ 1 ∧ t.1 ≠ 2 ∧ t.1 ≠ 3 ∧ t.1 ≠ 4 ∧ t.1 ≠ 5) by omega) with h | h | h | h | h | h
  · simp only [h, true_and, show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 4 by decide,
      show (1 : ℕ) ≠ 5 by decide, false_and, and_false, if_false, add_zero, false_or, or_false]
    by_cases hr : t.2.2.2 = 1
    · simp only [hr]; split_ifs <;> first | rfl | (exfalso; tauto)
    · by_cases hr2 : t.2.2.2 = 2
      · simp only [hr2]; split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; tauto)
      · simp only [hr, hr2]; split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; tauto)
  all_goals (simp [h]; try (split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; tauto)))

end Prof2

end Proof

namespace Proof

open Finset

section Prof3

variable {n : ℕ} {Elems Fams : Finset ℕ} {Mem : ℕ → ℕ → Prop} [DecidableRel Mem]
  (hn : 1 ≤ n) (hE : ∀ e ∈ Elems, e < n) (hF : ∀ f ∈ Fams, f < n)
  {chI chP : ℕ → Finset ℕ} (hI : ∀ f, Choice (chI f)) (hP : ∀ f, Choice (chP f))
include hn hE hF hI hP

open Classical in
theorem cov_inst_dec {j : ℕ} (hj : j % 4 = 2) :
    cov (inst n Elems Fams Mem chI chP) j =
      if (dec n j).1 = 1 ∧ (dec n j).2.1 ∈ Elems ∧ (dec n j).2.2.1 ∈ Fams ∧
        Mem (dec n j).2.1 (dec n j).2.2.1 ∧ dbl (chI (dec n j).2.2.1) then 1 else 0 := by
  rw [cov_inst_val hn hE hF hI hP hj, list_sum_sort]
  set t := dec n j with ht
  have hr : t.2.2.2 = 2 := by rw [ht]; unfold dec; exact hj
  have h1 : ∀ f ∈ Fams, ((innerEs Elems Mem f).map (fun e => if j = valB n e f ∧ dbl (chI f) then 1 else 0)).sum =
      if t.2.2.1 = f then (if t.1 = 1 ∧ t.2.1 ∈ Elems ∧ Mem t.2.1 f ∧ dbl (chI f) then 1 else 0) else 0 := by
    intro f hf
    unfold innerEs
    rw [list_sum_sort]
    rw [sum_ind_eq (Elems.filter (fun e => Mem e f)) t.2.1 (t.1 = 1 ∧ t.2.2.1 = f ∧ dbl (chI f))]
    · by_cases h : t.2.2.1 = f
      · subst h; simp only [mem_filter, if_true]
        split_ifs <;> first | rfl | (exfalso; tauto)
      · simp only [h, if_false]; split_ifs <;> first | rfl | (exfalso; tauto)
    · intro e he
      rw [mem_filter] at he
      unfold valB
      have key := pos_eq_iff' (g := 1) (a := e) (b := f) (r := 2) hn (hE e he.1) (hF f hf) (by norm_num) j
      rw [← ht] at key
      simp only [key]
      by_cases h : t.2.1 = e
      · subst h; simp only [hr, true_and, and_true, if_true]; split_ifs <;> first | rfl | (exfalso; tauto)
      · simp only [h, false_and, and_false, if_false];
  rw [sum_congr rfl h1, sum_ite_eq]
  split_ifs <;> first | rfl | (exfalso; tauto)

end Prof3

end Proof
