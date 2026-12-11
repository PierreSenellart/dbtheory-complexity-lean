import Proof.Decode

/-!
# Running the automaton of `β` on the instance
-/

namespace Proof

open Finset

/-- One automaton step at level `j` of a set. -/
noncomputable def stp (S : Finset ℕ) (s : BSt) (j : ℕ) : BSt := bstep (decide (0 < nodes S j)) (cov S j) j s

theorem bstep_self {o : Bool} {c j : ℕ} (s : BSt) (h1 : j % 4 = 1 → o = false) (h2 : j % 4 = 2 → c = 0) :
    bstep o c j s = s := by
  unfold bstep
  split_ifs with a b c' d
  · exact absurd (h1 a) (by simp [b])
  · rfl
  · exact absurd (h2 c') (by omega)
  · rfl
  · rfl

theorem foldl_id (S : Finset ℕ) (l : List ℕ) (h : ∀ j ∈ l, (j % 4 = 1 → nodes S j = 0) ∧ (j % 4 = 2 → cov S j = 0))
    (s : BSt) : l.foldl (stp S) s = s := by
  induction l generalizing s with
  | nil => rfl
  | cons j l ih =>
    rw [List.foldl_cons]
    have e : stp S s j = s := by
      unfold stp
      apply bstep_self s
      · intro hj; simp [(h j List.mem_cons_self).1 hj]
      · exact (h j List.mem_cons_self).2
    rw [e]; exact ih (fun j' hj' => h j' (List.mem_cons_of_mem _ hj')) s

theorem range'_split (a b c : ℕ) : List.range' a (b + c) = List.range' a b ++ List.range' (a + b) c := by
  have := List.range'_append_1 (s := a) (m := b) (n := c)
  exact this.symm

theorem range'_chunks (a L : ℕ) : ∀ k : ℕ,
    List.range' a (L * k) = ((List.range k).map (fun i => List.range' (a + L * i) L)).flatten := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show L * (k + 1) = L * k + L by ring, range'_split, ih, List.range_succ, List.map_append,
      List.flatten_append]
    simp

theorem foldl_flatten_map (S : Finset ℕ) (g : ℕ → List ℕ) : ∀ (k : ℕ) (s : BSt),
    (((List.range k).map g).flatten).foldl (stp S) s =
      (List.range k).foldl (fun s i => (g i).foldl (stp S) s) s := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih =>
    intro s
    rw [List.range_succ, List.map_append, List.flatten_append, List.foldl_append, ih, List.foldl_append]
    simp

section Run

variable {n : ℕ} {Elems Fams : Finset ℕ} {Mem : ℕ → ℕ → Prop} [DecidableRel Mem]
  (hn : 1 ≤ n) (hE : ∀ e ∈ Elems, e < n) (hF : ∀ f ∈ Fams, f < n)
  {chI chP : ℕ → Finset ℕ} (hI : ∀ f, Choice (chI f)) (hP : ∀ f, Choice (chP f))
include hn hE hF hI hP

theorem nodes_class1 {j : ℕ} (hj : j % 4 = 1) :
    nodes (inst n Elems Fams Mem chI chP) j =
      if (dec n j).1 = 1 ∧ (dec n j).2.2.1 = 0 ∧ (dec n j).2.1 ∈ Elems then 1 else 0 := by
  rw [nodes_inst_dec hn hE hF hI hP (by omega)]
  have hr : (dec n j).2.2.2 = 1 := by unfold dec; exact hj
  unfold nodeKind
  simp only [hr]
  split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; tauto)

/-- Covered count of a ground element. -/
noncomputable def mcount (Fams : Finset ℕ) (Mem : ℕ → ℕ → Prop) (chI : ℕ → Finset ℕ) (e : ℕ) : ℕ := by
  classical exact (Fams.filter (fun f => Mem e f ∧ dbl (chI f))).card

open Classical in
theorem group_step (e b : ℕ) (he : e < n) (hb : b < n) (s : BSt) :
    (List.range' (pos n 1 e b 1) 4).foldl (stp (inst n Elems Fams Mem chI chP)) s =
      (let s1 := if b = 0 ∧ e ∈ Elems then (⟨true, 0, bfin s⟩ : BSt) else s
       let c := if e ∈ Elems ∧ b ∈ Fams ∧ Mem e b ∧ dbl (chI b) then 1 else 0
       if 0 < c then (⟨s1.started, min 2 (s1.cnt + c), s1.ok && s1.started⟩ : BSt) else s1) := by
  have hp1 : pos n 1 e b 1 % 4 = 1 := pos_mod n 1 e b 1 (by norm_num)
  have hd1 : dec n (pos n 1 e b 1) = (1, e, b, 1) := dec_pos he hb (by norm_num)
  have e2 : pos n 1 e b 1 + 1 = pos n 1 e b 2 := by unfold pos; ring
  have hd2 : dec n (pos n 1 e b 2) = (1, e, b, 2) := dec_pos he hb (by norm_num)
  have hp2 : pos n 1 e b 2 % 4 = 2 := pos_mod n 1 e b 2 (by norm_num)
  simp only [List.range'_succ, List.range'_zero, List.foldl_cons, List.foldl_nil]
  rw [e2]
  have s3 : ∀ s : BSt, stp (inst n Elems Fams Mem chI chP) s (pos n 1 e b 2 + 1) = s := by
    intro s; unfold stp; apply bstep_self s <;> intro h <;> omega
  have s4 : ∀ s : BSt, stp (inst n Elems Fams Mem chI chP) s (pos n 1 e b 2 + 1 + 1) = s := by
    intro s; unfold stp; apply bstep_self s <;> intro h <;> omega
  rw [s4, s3]
  unfold stp
  rw [nodes_class1 hn hE hF hI hP hp1, hd1, cov_inst_dec hn hE hF hI hP hp2, hd2]
  simp only [true_and]
  unfold bstep
  rw [if_pos hp1, if_neg (by omega), if_pos hp2]
  split_ifs <;> simp_all [bfin]

end Run

end Proof

namespace Proof

open Finset

theorem bfin_chain (Elems : Finset ℕ) (m : ℕ → ℕ) (k : ℕ) :
    bfin ((List.range k).foldl (fun s e => if e ∈ Elems then (⟨true, min 2 (m e), bfin s⟩ : BSt) else s) binit) = true ↔
      ∀ e ∈ Elems, e < k → m e = 1 := by
  induction k with
  | zero => simp [bfin, binit]
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hk : k ∈ Elems
    · rw [if_pos hk]
      have hb : ∀ (x : ℕ) (y : Bool), bfin ⟨true, x, y⟩ = true ↔ y = true ∧ x = 1 := by
        intro x y; simp [bfin]
      rw [hb, ih]
      constructor
      · rintro ⟨h1, h2⟩ e he hek
        rcases Nat.lt_or_ge e k with h | h
        · exact h1 e he h
        · have : e = k := by omega
          subst this; omega
      · intro h
        exact ⟨fun e he hek => h e he (by omega), by have := h k hk (by omega); omega⟩
    · rw [if_neg hk, ih]
      constructor
      · intro h e he hek
        rcases Nat.lt_or_ge e k with h' | h'
        · exact h e he h'
        · have : e = k := by omega
          subst this; exact absurd he hk
      · intro h e he hek; exact h e he (by omega)

section Run2

variable {n : ℕ} {Elems Fams : Finset ℕ} {Mem : ℕ → ℕ → Prop} [DecidableRel Mem]
  (hn : 1 ≤ n) (hE : ∀ e ∈ Elems, e < n) (hF : ∀ f ∈ Fams, f < n)
  {chI chP : ℕ → Finset ℕ} (hI : ∀ f, Choice (chI f)) (hP : ∀ f, Choice (chP f))
include hn hE hF hI hP

open Classical in
theorem chunk_aux (e : ℕ) (he : e < n) (s : BSt) : ∀ k, k ≤ n →
    (List.range k).foldl (fun s b => (List.range' (pos n 1 e b 1) 4).foldl (stp (inst n Elems Fams Mem chI chP)) s) s =
      if e ∈ Elems ∧ 0 < k then
        (⟨true, min 2 ((Finset.range k).filter (fun b => b ∈ Fams ∧ Mem e b ∧ dbl (chI b))).card, bfin s⟩ : BSt)
      else s := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil,
      group_step hn hE hF hI hP e k he (by omega)]
    have hcard : ((Finset.range (k + 1)).filter (fun b => b ∈ Fams ∧ Mem e b ∧ dbl (chI b))).card =
        ((Finset.range k).filter (fun b => b ∈ Fams ∧ Mem e b ∧ dbl (chI b))).card +
          if k ∈ Fams ∧ Mem e k ∧ dbl (chI k) then 1 else 0 := by
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [card_insert_of_notMem (by simp)]
      · rfl
    rw [hcard]
    by_cases hE' : e ∈ Elems
    · by_cases hk0 : k = 0
      · subst hk0
        simp only [hE', true_and, lt_irrefl, if_false, and_self, zero_lt_one, if_true, Finset.range_zero,
          Finset.filter_empty, Finset.card_empty, zero_add]
        split_ifs <;> simp_all [bfin]
      · simp only [hE', true_and, Nat.pos_of_ne_zero hk0, if_true, hk0, false_and, if_false,
          show 0 < k + 1 by omega]
        split_ifs <;> simp_all [bfin] <;> omega
    · simp [hE']

open Classical in
theorem chunk_step (e : ℕ) (he : e < n) (s : BSt) :
    (List.range' (pos n 1 e 0 1) (4 * n)).foldl (stp (inst n Elems Fams Mem chI chP)) s =
      if e ∈ Elems then (⟨true, min 2 (mcount Fams Mem chI e), bfin s⟩ : BSt) else s := by
  rw [range'_chunks (pos n 1 e 0 1) 4 n, foldl_flatten_map]
  have e1 : (fun s i => (List.range' (pos n 1 e 0 1 + 4 * i) 4).foldl (stp (inst n Elems Fams Mem chI chP)) s) =
      (fun s i => (List.range' (pos n 1 e i 1) 4).foldl (stp (inst n Elems Fams Mem chI chP)) s) := by
    funext s i; congr 2; unfold pos; ring
  rw [e1, chunk_aux hn hE hF hI hP e he s n le_rfl]
  have hm : ((Finset.range n).filter (fun b => b ∈ Fams ∧ Mem e b ∧ dbl (chI b))).card = mcount Fams Mem chI e := by
    unfold mcount
    congr 1
    ext b
    simp only [mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨hF b h1, h1, h2⟩
  rw [hm]
  simp [show 0 < n by omega]

theorem β_inst : β (inst n Elems Fams Mem chI chP) = true ↔ ∀ e ∈ Elems, mcount Fams Mem chI e = 1 := by
  set S := inst n Elems Fams Mem chI chP with hS
  have hne : S.Nonempty := (chain_props _ 1 {0} (valid_top hn hE hF hI hP) (by simp)
    (by intro x hx; simp at hx; subst hx; positivity)).1
  set M := max (bnd S) (8 * n * n + 1)
  unfold β
  rw [← bfold_stable hne (le_max_left _ _ : bnd S ≤ M)]
  have hfold : bfold S M = (List.range' 0 M).foldl (stp S) binit := by unfold bfold stp; rw [List.range_eq_range']
  rw [hfold]
  have h8 : 8 * n * n = 4 * n * n + 4 * n * n := by ring
  have hM : M = (4 * n * n + 1) + (4 * n * n) + (M - (8 * n * n + 1)) := by
    have : 8 * n * n + 1 ≤ M := le_max_right _ _
    omega
  rw [hM, range'_split, range'_split, List.foldl_append, List.foldl_append]
  have hpre : (List.range' 0 (4 * n * n + 1)).foldl (stp S) binit = binit := by
    apply foldl_id
    intro j hj
    rw [List.mem_range'_1] at hj
    have h4 : 4 * n * n = 4 * (n * n) := by ring
    rw [h4] at hj
    have hg : (dec n j).1 = 0 ∨ j = 4 * (n * n) := by
      unfold dec
      rcases Nat.lt_or_ge j (4 * (n * n)) with h | h
      · left
        have : j / 4 < n * n := by omega
        have : j / 4 / n < n := by rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith
        exact Nat.div_eq_of_lt this
      · right; omega
    constructor
    · intro h1
      rw [nodes_class1 hn hE hF hI hP h1]
      rcases hg with hg | hg
      · rw [if_neg (by rw [hg]; simp)]
      · omega
    · intro h2
      rw [cov_inst_dec hn hE hF hI hP h2]
      rcases hg with hg | hg
      · rw [if_neg (by rw [hg]; simp)]
      · omega
  have hsuf : ∀ s : BSt, (List.range' (0 + (4 * n * n + 1 + 4 * n * n)) (M - (8 * n * n + 1))).foldl (stp S) s = s := by
    intro s
    apply foldl_id
    intro j hj
    rw [List.mem_range'_1] at hj
    have h4 : 4 * n * n = 4 * (n * n) := by ring
    rw [h4] at hj
    have hg : 2 ≤ (dec n j).1 := by
      unfold dec
      have : 2 * (n * n) ≤ j / 4 := by omega
      have : 2 * n ≤ j / 4 / n := by rw [Nat.le_div_iff_mul_le (by omega)]; linarith
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    constructor
    · intro h1
      rw [nodes_class1 hn hE hF hI hP h1, if_neg (by omega)]
    · intro h2
      rw [cov_inst_dec hn hE hF hI hP h2, if_neg (by omega)]
  rw [hpre, hsuf]
  have hmid : List.range' (0 + (4 * n * n + 1)) (4 * n * n) = List.range' (4 * n * n + 1) (4 * n * n) := by
    rw [zero_add]
  rw [hmid, range'_chunks (4 * n * n + 1) (4 * n) n, foldl_flatten_map]
  rw [List.foldl_ext _ (fun s e => if e ∈ Elems then (⟨true, min 2 (mcount Fams Mem chI e), bfin s⟩ : BSt) else s)]
  · exact bfin_chain Elems (mcount Fams Mem chI) n |>.trans
      ⟨fun h e he => h e he (hE e he), fun h e he _ => h e he⟩
  · intro s e he
    rw [List.mem_range] at he
    rw [show 4 * n * n + 1 + 4 * n * e = pos n 1 e 0 1 by unfold pos; ring]
    exact chunk_step hn hE hF hI hP e he s

end Run2

end Proof
