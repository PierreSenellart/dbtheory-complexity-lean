import Proof.Subseq

/-! # Correctness of the reduction (Lemmas 1–3 of the paper) -/

open scoped List

namespace AMCS

/-! ### Basic strings -/

theorem S0_eq (N : ℕ) : S0 N = List.range (2 * N) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [S0, List.range_succ, List.flatMap_append, ← S0, ih, show 2 * (N + 1) = 2 * N + 1 + 1 by ring,
      List.range_succ, List.range_succ]
    simp [pair]

theorem mem_S0 {N a : ℕ} : a ∈ S0 N ↔ a < 2 * N := by simp [S0_eq]

theorem S0_nodup (N : ℕ) : (S0 N).Nodup := by rw [S0_eq]; exact List.nodup_range

theorem sublist_flatMap_of_mem {α β : Type*} {f : α → List β} {L : List α} {k : α}
    (hk : k ∈ L) : f k <+ L.flatMap f := by
  induction L with
  | nil => simp at hk
  | cons a L ih =>
    rw [List.flatMap_cons]
    rcases List.mem_cons.1 hk with rfl | hk
    · exact List.sublist_append_left _ _
    · exact (ih hk).trans (List.sublist_append_right _ _)

theorem pair_sublist_RR {N k : ℕ} (hk : k < N) : pair k <+ RR N :=
  sublist_flatMap_of_mem (by simpa using hk)

theorem mem_RR {N a : ℕ} (ha : a < 2 * N) : a ∈ RR N := by
  have : a / 2 < N := by omega
  refine (pair_sublist_RR this).subset ?_
  simp only [pair, List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- The literal of variable `k` chosen by the assignment `σ`. -/
def chosen (σ : ℕ → Bool) (k : ℕ) : ℕ := sym (k, σ k)

/-- The symbols chosen by `σ`. -/
def sel (σ : ℕ → Bool) (a : ℕ) : Bool := σ (a / 2) == decide (a % 2 = 0)

theorem chosen_div (σ : ℕ → Bool) (k : ℕ) : chosen σ k / 2 = k := by
  unfold chosen sym; split_ifs <;> omega

theorem sym_div (l : ℕ × Bool) : sym l / 2 = l.1 := by
  unfold sym; split_ifs <;> omega

theorem sel_sym (σ : ℕ → Bool) (l : ℕ × Bool) : sel σ (sym l) = true ↔ σ l.1 = l.2 := by
  obtain ⟨k, b⟩ := l
  cases b <;> cases h : σ k <;> simp [sel, sym, h, Nat.add_div]

theorem sel_iff (σ : ℕ → Bool) (a : ℕ) : sel σ a = true ↔ a = chosen σ (a / 2) := by
  unfold sel chosen sym
  cases h : σ (a / 2) <;> simp <;> omega

theorem sel_chosen (σ : ℕ → Bool) (k : ℕ) : sel σ (chosen σ k) = true := by
  rw [sel_iff, chosen_div]

theorem filter_pair (σ : ℕ → Bool) (k : ℕ) : (pair k).filter (sel σ) = [chosen σ k] := by
  have h1 : sel σ (2 * k) = σ k := by simp [sel]
  have h2 : sel σ (2 * k + 1) = !σ k := by
    simp only [sel, show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega]
    cases σ k <;> rfl
  cases h : σ k <;> simp [pair, List.filter, h1, h2, h, chosen, sym]

/-- The string of an assignment: one literal per variable. -/
def Xs (N : ℕ) (σ : ℕ → Bool) : List ℕ := (List.range N).map (chosen σ)

theorem Xs_eq_filter (N : ℕ) (σ : ℕ → Bool) : Xs N σ = (S0 N).filter (sel σ) := by
  rw [S0, List.filter_flatMap]
  simp only [filter_pair, Xs]
  rw [List.map_eq_flatMap]

theorem RR_filter (N : ℕ) (σ : ℕ → Bool) :
    (RR N).filter (sel σ) = (List.range N).reverse.map (chosen σ) := by
  rw [RR, List.filter_flatMap]
  simp only [filter_pair]
  rw [List.map_eq_flatMap]

theorem chosen_lt {σ : ℕ → Bool} {j k : ℕ} (h : j < k) : chosen σ j < chosen σ k := by
  unfold chosen sym; split_ifs <;> omega

theorem Xs_pairwise (N : ℕ) (σ : ℕ → Bool) : (Xs N σ).Pairwise (· < ·) := by
  unfold Xs
  rw [List.pairwise_map]
  exact List.pairwise_lt_range.imp chosen_lt

theorem RR_filter_pairwise (N : ℕ) (σ : ℕ → Bool) :
    ((RR N).filter (sel σ)).Pairwise (· > ·) := by
  rw [RR_filter, List.pairwise_map, List.pairwise_reverse]
  exact List.pairwise_lt_range.imp chosen_lt

theorem length_Xs (N : ℕ) (σ : ℕ → Bool) : (Xs N σ).length = N := by simp [Xs]

/-! ### Replications -/

/-- An increasing list inside `n` copies of a decreasing list has length at most `n`. -/
theorem length_le_of_sublist_replicate {L D : List ℕ} (hL : L.Pairwise (· < ·))
    (hD : D.Pairwise (· > ·)) {n : ℕ} (h : L <+ (List.replicate n D).flatten) : L.length ≤ n := by
  induction n generalizing L with
  | zero => simp at h; simp [h]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.sublist_append_iff] at h
    obtain ⟨L₁, L₂, rfl, h₁, h₂⟩ := h
    rw [List.pairwise_append] at hL
    have hL₁ : L₁.length ≤ 1 := by
      match L₁, hL.1, hD.sublist h₁ with
      | [], _, _ => simp
      | [_], _, _ => simp
      | a :: b :: _, h1, h2 =>
        have := List.rel_of_pairwise_cons h1 List.mem_cons_self
        have := List.rel_of_pairwise_cons h2 List.mem_cons_self
        omega
    have := ih hL.2.1 h₂
    simp only [List.length_append]
    omega

theorem flatMap_sublist_replicate {α : Type*} {L : List α} {g : α → List ℕ} {D : List ℕ}
    (h : ∀ x ∈ L, g x <+ D) : L.flatMap g <+ (List.replicate L.length D).flatten := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.flatMap_cons, List.length_cons, List.replicate_succ, List.flatten_cons]
    exact (h a List.mem_cons_self).append (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem sublist_replicate {L D : List ℕ} (h : ∀ x ∈ L, x ∈ D) :
    L <+ (List.replicate L.length D).flatten := by
  have := flatMap_sublist_replicate (L := L) (g := fun x => [x]) (D := D)
    (fun x hx => List.singleton_sublist.2 (h x hx))
  simpa using this

/-! ### Interleaving with a separator -/

theorem interR_cons_cons (sep b₀ b₁ : List ℕ) (r : List (List ℕ)) :
    interR sep (b₀ :: b₁ :: r) = b₀ ++ (sep ++ interR sep (b₁ :: r)) := by
  simp [interR]

theorem filter_interR (p : ℕ → Bool) (sep : List ℕ) (bs : List (List ℕ)) :
    (interR sep bs).filter p = interR (sep.filter p) (bs.map (·.filter p)) := by
  cases bs with
  | nil => simp [interR]
  | cons b bs =>
    simp only [interR, List.headD_cons, List.tail_cons, List.filter_append, List.filter_flatMap,
      List.map_cons, List.flatMap_map]

theorem interR_of_forall_nil (sep : List ℕ) (bs : List (List ℕ)) (h : ∀ b ∈ bs, b = []) :
    interR sep bs = (List.replicate (bs.length - 1) sep).flatten := by
  cases bs with
  | nil => simp [interR]
  | cons b bs =>
    simp only [interR, List.headD_cons, List.tail_cons, List.length_cons, Nat.add_sub_cancel]
    rw [h b List.mem_cons_self, List.nil_append]
    have : ∀ b ∈ bs, b = [] := fun b hb => h b (List.mem_cons_of_mem _ hb)
    clear h
    induction bs with
    | nil => simp
    | cons c bs ih =>
      simp only [List.flatMap_cons, List.length_cons, List.replicate_succ, List.flatten_cons]
      rw [this c List.mem_cons_self, List.append_nil,
        ih fun b hb => this b (List.mem_cons_of_mem _ hb)]

theorem replicate_sublist_flatMap (sep : List ℕ) (bs : List (List ℕ)) :
    (List.replicate bs.length sep).flatten <+ bs.flatMap (fun b => sep ++ b) := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.length_cons, List.replicate_succ, List.flatten_cons, List.flatMap_cons,
      List.append_assoc]
    exact ih.append_left _ |>.trans ((List.sublist_append_right b _).append_left sep)

theorem replicate_sublist_interR (sep : List ℕ) (bs : List (List ℕ)) :
    (List.replicate (bs.length - 1) sep).flatten <+ interR sep bs := by
  cases bs with
  | nil => simp [interR]
  | cons b bs =>
    simp only [interR, List.headD_cons, List.tail_cons, List.length_cons, Nat.add_sub_cancel]
    exact (replicate_sublist_flatMap sep bs).trans (List.sublist_append_right _ _)

theorem block_sublist_interR (sep : List ℕ) (bs : List (List ℕ)) (k : ℕ) (hk : k < bs.length) :
    (List.replicate k sep).flatten ++ bs[k] ++ (List.replicate (bs.length - 1 - k) sep).flatten
      <+ interR sep bs := by
  induction k generalizing bs with
  | zero =>
    cases bs with
    | nil => simp at hk
    | cons b bs =>
      simp only [List.replicate_zero, List.flatten_nil, List.nil_append, List.getElem_cons_zero,
        List.length_cons, Nat.add_sub_cancel, Nat.sub_zero, interR, List.headD_cons,
        List.tail_cons]
      exact (replicate_sublist_flatMap sep bs).append_left b
  | succ k ih =>
    match bs, hk with
    | b₀ :: b₁ :: r, hk =>
      have := ih (b₁ :: r) (by simp at hk ⊢; omega)
      rw [interR_cons_cons]
      simp only [List.replicate_succ, List.flatten_cons, List.getElem_cons_succ,
        List.length_cons] at this ⊢
      have e : r.length + 1 + 1 - 1 - (k + 1) = r.length + 1 - 1 - k := by omega
      rw [e, List.append_assoc, List.append_assoc]
      rw [List.append_assoc] at this
      exact (this.append_left sep).trans (List.sublist_append_right _ _)

/-! ### Sublists of `S0` are filters -/

theorem eq_filter_of_sublist {L X : List ℕ} (hL : L.Nodup) (h : X <+ L) :
    X = L.filter (fun a => decide (a ∈ X)) := by
  induction h with
  | slnil => rfl
  | @cons l₁ l₂ a h ih =>
    rw [List.nodup_cons] at hL
    have ha : a ∉ l₁ := fun ha => hL.1 (h.subset ha)
    rw [List.filter_cons_of_neg (by simpa using ha)]
    exact ih hL.2
  | @cons_cons l₁ l₂ a h ih =>
    rw [List.nodup_cons] at hL
    rw [List.filter_cons_of_pos (by simp)]
    congr 1
    conv_lhs => rw [ih hL.2]
    refine List.filter_congr fun b hb => ?_
    have : b ≠ a := fun e => hL.1 (e ▸ hb)
    simp [this]

theorem sublist_of_forall_mem {N : ℕ} {X Y : List ℕ} (hX : X <+ S0 N) (hY : Y <+ S0 N)
    (h : ∀ a ∈ X, a ∈ Y) : X <+ Y := by
  rw [eq_filter_of_sublist (S0_nodup N) hX, eq_filter_of_sublist (S0_nodup N) hY]
  exact List.monotone_filter_right _ fun a ha => by simpa using h a (by simpa using ha)

theorem filter_flatMap_eq {α : Type*} (L : List α) (q : α → Bool) (f : α → List ℕ) :
    (L.filter q).flatMap f = L.flatMap (fun a => if q a then f a else []) := by
  induction L with
  | nil => rfl
  | cons a L ih => by_cases h : q a <;> simp [h, ih]

theorem Zstr_eq_filter (N i : ℕ) : Zstr N i = (S0 N).filter (fun a => decide (a / 2 ≠ i)) := by
  rw [Zstr, S0, List.filter_flatMap, filter_flatMap_eq]
  congr 1
  funext k
  by_cases h : k = i
  · subst h; simp [pair]; omega
  · simp only [ne_eq, h, not_false_eq_true, decide_true, ite_true]
    symm; rw [List.filter_eq_self]
    intro a ha
    simp only [pair, List.mem_cons, List.not_mem_nil, or_false] at ha
    simp only [decide_eq_true_eq]; omega

theorem Zstr_sublist_S0 (N i : ℕ) : Zstr N i <+ S0 N := by
  rw [Zstr_eq_filter]; exact List.filter_sublist

theorem mem_Zstr {N i a : ℕ} : a ∈ Zstr N i ↔ a < 2 * N ∧ a / 2 ≠ i := by
  rw [Zstr_eq_filter]; simp [mem_S0]

theorem Xs_sublist_S0 (N : ℕ) (σ : ℕ → Bool) : Xs N σ <+ S0 N := by
  rw [Xs_eq_filter]; exact List.filter_sublist

theorem mem_Xs {N : ℕ} {σ : ℕ → Bool} {a : ℕ} : a ∈ Xs N σ ↔ a / 2 < N ∧ a = chosen σ (a / 2) := by
  simp only [Xs, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; rw [chosen_div]; exact ⟨hk, rfl⟩
  · rintro ⟨h, e⟩; exact ⟨_, h, e.symm⟩

/-! ### The clause strings -/

section Clause

variable {N : ℕ} {c : List (ℕ × Bool)}

theorem length_blocks : ((List.range N).map (block c)).length = N := by simp

/-- **Lemma 2, "only if".** A string choosing one literal per variable and falsifying `c` is not a
subsequence of the string of `c`. -/
theorem not_Xs_sublist_SC (hN : 1 ≤ N) {σ : ℕ → Bool} (hfalse : ∀ l ∈ c, σ l.1 ≠ l.2) :
    ¬ Xs N σ <+ SC N c := by
  intro h
  have h1 := h.filter (sel σ)
  rw [List.filter_eq_self.2 (fun a ha => by rw [sel_iff]; exact (mem_Xs.1 ha).2),
    SC, filter_interR, interR_of_forall_nil] at h1
  · have := length_le_of_sublist_replicate (Xs_pairwise N σ) (RR_filter_pairwise N σ) h1
    simp [length_Xs] at this; omega
  · intro b hb
    simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_apply] at hb
    obtain ⟨k, -, rfl⟩ := hb
    rw [List.filter_eq_nil_iff]
    intro a ha
    simp only [block, List.mem_map, List.mem_filter] at ha
    obtain ⟨l, ⟨hl, -⟩, rfl⟩ := ha
    rw [sel_sym]; exact hfalse l hl

/-- **Lemma 2, "if".** A string choosing one literal per variable and satisfying `c` is a
subsequence of the string of `c`. -/
theorem Xs_sublist_SC {σ : ℕ → Bool} {l : ℕ × Bool} (hl : l ∈ c) (hσ : σ l.1 = l.2)
    (hlt : l.1 < N) : Xs N σ <+ SC N c := by
  set k := l.1 with hk
  have hlen : k < (Xs N σ).length := by rw [length_Xs]; exact hlt
  have hsplit : Xs N σ = (Xs N σ).take k ++ [(Xs N σ)[k]] ++ (Xs N σ).drop (k + 1) := by
    rw [List.append_assoc, List.singleton_append, List.getElem_cons_drop,
      List.take_append_drop]
  have hmem : ∀ a ∈ Xs N σ, a ∈ RR N := fun a ha => by
    obtain ⟨h1, h2⟩ := mem_Xs.1 ha
    exact mem_RR (by have := chosen_div σ (a / 2); unfold chosen sym at h2; split_ifs at h2 <;> omega)
  have hb := block_sublist_interR (RR N) ((List.range N).map (block c)) k
    (by rw [length_blocks]; exact hlt)
  rw [show ((List.range N).map (block c)).length - 1 - k = N - 1 - k by simp] at hb
  rw [SC, hsplit]
  refine List.Sublist.trans ?_ hb
  refine List.Sublist.append (List.Sublist.append ?_ ?_) ?_
  · have := sublist_replicate (L := (Xs N σ).take k) (fun a ha => hmem a (List.mem_of_mem_take ha))
    rwa [List.length_take, min_eq_left hlen.le] at this
  · rw [List.singleton_sublist]
    simp only [Xs, List.getElem_map, List.getElem_range, List.getElem_map, block, List.mem_map,
      List.mem_filter, decide_eq_true_eq]
    exact ⟨l, ⟨hl, rfl⟩, by rw [chosen, hσ]⟩
  · have := sublist_replicate (L := (Xs N σ).drop (k + 1))
      (fun a ha => hmem a (List.mem_of_mem_drop ha))
    rwa [List.length_drop, length_Xs, show N - (k + 1) = N - 1 - k by omega] at this

theorem Zstr_sublist_SC {i : ℕ} (hi : i < N) : Zstr N i <+ SC N c := by
  have h := flatMap_sublist_replicate (L := (List.range N).filter (fun k => k ≠ i)) (g := pair)
    (D := RR N) (fun k hk => pair_sublist_RR (by simpa using (List.mem_filter.1 hk).1))
  have hl : ((List.range N).filter (fun k => k ≠ i)).length = N - 1 := by
    have := (List.nodup_range (n := N)).erase_eq_filter i
    have e : ((List.range N).filter (fun k => k ≠ i)) = (List.range N).filter (fun x => x != i) := by
      congr 1
    rw [e, ← this, List.length_erase_of_mem (by simpa using hi), List.length_range]
  rw [hl] at h
  have h2 := replicate_sublist_interR (RR N) ((List.range N).map (block c))
  rw [length_blocks] at h2
  exact h.trans h2

end Clause

/-! ### Maximal common subsequences of the constructed strings -/

section MCS

variable (N : ℕ) (ψ : List (List (ℕ × Bool)))

/-- Common subsequence of `S0 N` and of the clause strings. -/
def Common (X : List ℕ) : Prop := X <+ S0 N ∧ ∀ c ∈ ψ, X <+ SC N c

/-- Maximal common subsequence of `S0 N` and of the clause strings. -/
def IsMax (X : List ℕ) : Prop := Common N ψ X ∧ ∀ Y, X <+ Y → Common N ψ Y → Y = X

/-- The hypotheses on the formula: variables below `N`, no clause containing a variable with both
signs, and no variable occurring in every clause. -/
structure Good : Prop where
  pos : 1 ≤ N
  lt : ∀ c ∈ ψ, ∀ l ∈ c, l.1 < N
  noTaut : ∀ c ∈ ψ, ∀ k, ¬ ((k, true) ∈ c ∧ (k, false) ∈ c)
  miss : ∀ i < N, ∃ c ∈ ψ, ∀ l ∈ c, l.1 ≠ i

variable {N ψ}

/-- Every common subsequence extends to a maximal one. -/
theorem exists_isMax {X₀ : List ℕ} (h : Common N ψ X₀) : ∃ X, X₀ <+ X ∧ IsMax N ψ X := by
  suffices ∀ n, ∀ X₀, (S0 N).length - X₀.length = n → Common N ψ X₀ →
      ∃ X, X₀ <+ X ∧ IsMax N ψ X from this _ X₀ rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X₀ hn h
    by_cases hmax : ∀ Y, X₀ <+ Y → Common N ψ Y → Y = X₀
    · exact ⟨X₀, List.Sublist.refl _, h, hmax⟩
    · push Not at hmax
      obtain ⟨Y, hXY, hY, hne⟩ := hmax
      have hlt : X₀.length < Y.length := by
        rcases Nat.lt_or_ge X₀.length Y.length with h' | h'
        · exact h'
        · exact absurd (hXY.eq_of_length_le h').symm hne
      have hYS := hY.1.length_le
      obtain ⟨X, hYX, hX⟩ := ih _ (by omega) Y rfl hY
      exact ⟨X, hXY.trans hYX, hX⟩

/-- **Lemma 1.** Each `Z_i` is a maximal common subsequence. -/
theorem isMax_Zstr (hg : Good N ψ) {i : ℕ} (hi : i < N) : IsMax N ψ (Zstr N i) := by
  refine ⟨⟨Zstr_sublist_S0 N i, fun c _ => Zstr_sublist_SC hi⟩, fun Y hZY hY => ?_⟩
  by_cases hall : ∀ a ∈ Y, a / 2 ≠ i
  · refine (List.Sublist.antisymm ?_ hZY)
    exact sublist_of_forall_mem hY.1 (Zstr_sublist_S0 N i) fun a ha =>
      mem_Zstr.2 ⟨mem_S0.1 (hY.1.subset ha), hall a ha⟩
  · push Not at hall
    obtain ⟨a, haY, hai⟩ := hall
    obtain ⟨c, hc, hci⟩ := hg.miss i hi
    let σ : ℕ → Bool := fun k =>
      if k = i then decide (a % 2 = 0) else !(c.any fun l => l.1 == k && l.2)
    have hfalse : ∀ l ∈ c, σ l.1 ≠ l.2 := by
      intro l hl
      have hli := hci l hl
      simp only [σ, hli, ite_false]
      obtain ⟨k, b⟩ := l
      cases b
      · have : ¬ (k, true) ∈ c := fun h => hg.noTaut c hc k ⟨h, hl⟩
        simp only [ne_eq, Bool.not_eq_eq_eq_not, Bool.not_false, List.any_eq_true,
          Bool.and_eq_true, beq_iff_eq, not_exists, not_and]
        intro l hl' hlk hl2
        exact this (by rw [← hlk, ← hl2]; exact hl')
      · have : (c.any fun l => l.1 == k && l.2) = true := List.any_eq_true.2 ⟨(k, true), hl, by simp⟩
        simp [this]
    have hXY : Xs N σ <+ Y := by
      refine sublist_of_forall_mem (Xs_sublist_S0 N σ) hY.1 fun b hb => ?_
      obtain ⟨hbN, hbe⟩ := mem_Xs.1 hb
      by_cases hbi : b / 2 = i
      · have : b = a := by
          rw [hbe, hbi]
          simp only [chosen, sym, σ, ite_true]
          split_ifs with h <;> simp at h <;> omega
        exact this ▸ haY
      · exact hZY.subset (mem_Zstr.2 ⟨by omega, hbi⟩)
    exact absurd (hXY.trans (hY.2 c hc)) (not_Xs_sublist_SC hg.pos hfalse)

theorem Zstr_mem_Zlist {i : ℕ} (hi : i < N) : Zstr N i ∈ Zlist N := by
  simp only [Zlist, List.mem_map, List.mem_reverse, List.mem_range]
  exact ⟨i, hi, rfl⟩

theorem mem_Zlist {X : List ℕ} : X ∈ Zlist N ↔ ∃ i < N, Zstr N i = X := by
  simp [Zlist]

/-- **Lemma 3.** There is a maximal common subsequence outside `Z` exactly when the formula is
satisfiable. -/
theorem exists_isMax_not_mem_iff (hg : Good N ψ) :
    (∃ X, IsMax N ψ X ∧ X ∉ Zlist N) ↔ ∃ σ : ℕ → Bool, ∀ c ∈ ψ, ∃ l ∈ c, σ l.1 = l.2 := by
  constructor
  · rintro ⟨X, hX, hXZ⟩
    have hvar : ∀ i < N, ∃ a ∈ X, a / 2 = i := by
      intro i hi
      by_contra hno
      push Not at hno
      have hXZi : X <+ Zstr N i := sublist_of_forall_mem hX.1.1 (Zstr_sublist_S0 N i)
        fun a ha => mem_Zstr.2 ⟨mem_S0.1 (hX.1.1.subset ha), hno a ha⟩
      have := hX.2 _ hXZi (isMax_Zstr hg hi).1
      exact hXZ (this ▸ Zstr_mem_Zlist hi)
    let σ : ℕ → Bool := fun k => decide (2 * k ∈ X)
    have hXsX : Xs N σ <+ X := by
      refine sublist_of_forall_mem (Xs_sublist_S0 N σ) hX.1.1 fun b hb => ?_
      obtain ⟨hbN, hbe⟩ := mem_Xs.1 hb
      obtain ⟨a, haX, hai⟩ := hvar _ hbN
      rw [hbe]
      simp only [chosen, sym, σ]
      by_cases h2 : 2 * (b / 2) ∈ X
      · simp [h2]
      · have : a = 2 * (b / 2) + 1 := by
          rcases Nat.even_or_odd' a with ⟨j, rfl | rfl⟩
          · exfalso; apply h2; convert haX using 1; omega
          · omega
        simpa [h2, this] using haX
    refine ⟨σ, fun c hc => ?_⟩
    by_contra hno
    push Not at hno
    exact not_Xs_sublist_SC hg.pos hno (hXsX.trans (hX.1.2 c hc))
  · rintro ⟨σ, hσ⟩
    have hc : Common N ψ (Xs N σ) := ⟨Xs_sublist_S0 N σ, fun c hc => by
      obtain ⟨l, hl, hl'⟩ := hσ c hc
      exact Xs_sublist_SC hl hl' (hg.lt c hc l hl)⟩
    obtain ⟨X, hXsX, hX⟩ := exists_isMax hc
    refine ⟨X, hX, fun hXZ => ?_⟩
    obtain ⟨i, hi, rfl⟩ := mem_Zlist.1 hXZ
    have hmem : chosen σ i ∈ Xs N σ := mem_Xs.2 ⟨by rw [chosen_div]; exact hi, by rw [chosen_div]⟩
    have := (mem_Zstr.1 (hXsX.subset hmem)).2
    rw [chosen_div] at this
    exact this rfl

end MCS

end AMCS
