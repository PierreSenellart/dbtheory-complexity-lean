import Problem

/-!
# `Problem.count` as a threshold count over subsets

Row 1 precedes row 2 in `rSum(M ∘ u)` exactly when `∑ⱼ (M[1][j] - M[2][j]) uⱼ ≤ 0`. We express
`Problem.count` through the recursive count `ncount` and derive the algebra used by the reduction.
-/

namespace Thm9

open Finset

/-- Number of `u ∈ {0,1}^|L|` with `∑ⱼ L[j] uⱼ ≤ t`, by recursion on the list. -/
def ncount : List ℚ → ℚ → ℕ
  | [], t => if 0 ≤ t then 1 else 0
  | c :: L, t => ncount L t + ncount L (t - c)

/-- Number of `u ∈ {0,1}^|l|` with `∑ⱼ l[j] uⱼ = t`. -/
def ecount : List ℕ → ℤ → ℕ
  | [], t => if t = 0 then 1 else 0
  | c :: l, t => ecount l t + ecount l (t - c)

theorem rSum_lt_iff {m : ℕ} (M : Fin 2 → Fin m → ℚ) :
    Problem.rSum M 0 < Problem.rSum M 1 ↔ Problem.sumScore M 0 ≤ Problem.sumScore M 1 := by
  unfold Problem.rSum
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_two, Fin.sum_univ_two]
  have h01 : (0 : Fin 2) < 1 := by decide
  have h10 : ¬ (1 : Fin 2) < 0 := by decide
  simp only [lt_self_iff_false, and_false, h01, h10, and_true, or_false, ite_false]
  generalize Problem.sumScore M 0 = a
  generalize Problem.sumScore M 1 = b
  rcases lt_trichotomy a b with h | h | h
  · simp [h, h.ne, not_lt.2 h.le, h.le]
  · subst h; simp
  · simp [h, not_lt.2 h.le, not_le.2 h, h.ne']

theorem card_eq_ncount {α : Type*} (f : α → ℚ) (I : List α) (t : ℚ) :
    #{u : Fin I.length → Fin 2 | ∑ j, f (I.get j) * ((u j : ℕ) : ℚ) ≤ t} =
      ncount (I.map f) t := by
  induction I generalizing t with
  | nil =>
    simp only [List.map_nil, ncount, List.length_nil]
    split_ifs <;> simp [*]
  | cons a I ih =>
    rw [List.map_cons, ncount, ← ih, ← ih, Finset.card_filter, Finset.card_filter,
      Finset.card_filter]
    refine (Fintype.sum_equiv (Fin.consEquiv (n := I.length) fun _ => Fin 2).symm _
      (fun p => if ∑ j, f ((a :: I).get j) *
        (((Fin.consEquiv (n := I.length) fun _ => Fin 2) p j : ℕ) : ℚ) ≤ t then 1 else 0)
      (fun u => by simp)).trans ?_
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    congr 1
    · refine Finset.sum_congr rfl fun v _ => ?_
      simp [Fin.consEquiv, Fin.sum_univ_succ]
    · refine Finset.sum_congr rfl fun v _ => ?_
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        List.length_cons, List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero,
        Fin.val_succ, List.getElem_cons_succ, Fin.val_one, Nat.cast_one, mul_one]
      congr 1
      exact propext ⟨fun h => by linarith, fun h => by linarith⟩

theorem count_eq_ncount (I : Problem.Instance) :
    Problem.count I = ncount ((I : List (ℚ × ℚ)).map fun c => c.1 - c.2) 0 := by
  refine Eq.trans ?_ (card_eq_ncount _ _ _)
  unfold Problem.count
  change #(Finset.filter _ (Finset.univ : Finset (Fin (List.length I) → Fin 2))) = _
  congr 1
  apply Finset.filter_congr
  intro u _
  rw [rSum_lt_iff]
  simp only [Problem.sumScore, Problem.weighted, Problem.matrix, Problem.weightVector]
  simp only [Fin.isValue, ite_true, one_ne_zero, ite_false]
  rw [← sub_nonpos, ← Finset.sum_sub_distrib]
  simp only [sub_mul]
  exact Iff.rfl

theorem ncount_map_mul {B : ℚ} (hB : 0 < B) (L : List ℚ) (t : ℚ) :
    ncount (L.map (B * ·)) t = ncount L (t / B) := by
  induction L generalizing t with
  | nil =>
    simp only [List.map_nil, ncount]
    congr 1
    exact propext ⟨fun h => div_nonneg h hB.le, fun h => by
      have := mul_le_mul_of_nonneg_right h hB.le
      rwa [zero_mul, div_mul_cancel₀ _ hB.ne'] at this⟩
  | cons c L ih =>
    simp only [List.map_cons, ncount, ih]
    congr 2
    field_simp

theorem ncount_natCast_floor (l : List ℕ) (t : ℚ) :
    ncount (l.map (Nat.cast : ℕ → ℚ)) t = ncount (l.map (Nat.cast : ℕ → ℚ)) (⌊t⌋ : ℚ) := by
  induction l generalizing t with
  | nil =>
    simp only [List.map_nil, ncount]
    congr 1
    exact propext ⟨fun h => by exact_mod_cast Int.floor_nonneg.2 h,
      fun h => le_trans (by exact_mod_cast h) (Int.floor_le t)⟩
  | cons c l ih =>
    simp only [List.map_cons, ncount]
    rw [ih t, ih (t - c), ih (⌊t⌋ - c)]
    congr 2
    · rw [Int.floor_sub_natCast]
      push_cast
      rw [show ((⌊t⌋ : ℚ) - c) = ((⌊t⌋ - c : ℤ) : ℚ) by push_cast; ring, Int.floor_intCast]

theorem ncount_eq_add_ecount (l : List ℕ) (t : ℤ) :
    ncount (l.map (Nat.cast : ℕ → ℚ)) (t : ℚ) =
      ncount (l.map (Nat.cast : ℕ → ℚ)) ((t - 1 : ℤ) : ℚ) + ecount l t := by
  induction l generalizing t with
  | nil =>
    simp only [List.map_nil, ncount, ecount]
    rcases lt_trichotomy t 0 with h | h | h
    · have h1 : ¬ (0 : ℚ) ≤ t := by exact_mod_cast not_le.2 h
      have h2 : ¬ (0 : ℚ) ≤ ((t - 1 : ℤ) : ℚ) := by exact_mod_cast (by omega : ¬ (0 : ℤ) ≤ t - 1)
      have h3 : ¬ (1 : ℚ) ≤ t := by exact_mod_cast (by omega : ¬ (1 : ℤ) ≤ t)
      simp [h1, h.ne, h3]
    · subst h; norm_num
    · have h1 : (0 : ℚ) ≤ t := by exact_mod_cast h.le
      have h2 : (0 : ℚ) ≤ ((t - 1 : ℤ) : ℚ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ t - 1)
      have h3 : (1 : ℚ) ≤ t := by exact_mod_cast (by omega : (1 : ℤ) ≤ t)
      simp [h1, h.ne', h3]
  | cons c l ih =>
    simp only [List.map_cons, ncount, ecount]
    have e1 : (t : ℚ) - c = ((t - c : ℤ) : ℚ) := by push_cast; ring
    have e2 : ((t - 1 : ℤ) : ℚ) - c = ((t - c - 1 : ℤ) : ℚ) := by push_cast; ring
    rw [e1, e2, ih t, ih (t - c)]
    ring

theorem ncount_of_neg {L : List ℚ} (hL : ∀ c ∈ L, 0 ≤ c) {t : ℚ} (ht : t < 0) :
    ncount L t = 0 := by
  induction L generalizing t with
  | nil => simp [ncount, not_le.2 ht]
  | cons c L ih =>
    simp only [ncount]
    have hc := hL c (List.mem_cons_self ..)
    rw [ih (fun d hd => hL d (List.mem_cons_of_mem _ hd)) ht,
      ih (fun d hd => hL d (List.mem_cons_of_mem _ hd)) (by linarith)]

theorem ncount_zero_of_pos {L : List ℚ} (hL : ∀ c ∈ L, 0 < c) : ncount L 0 = 1 := by
  induction L with
  | nil => simp [ncount]
  | cons c L ih =>
    simp only [ncount]
    have hc := hL c (List.mem_cons_self ..)
    rw [ih (fun d hd => hL d (List.mem_cons_of_mem _ hd)),
      ncount_of_neg (fun d hd => (hL d (List.mem_cons_of_mem _ hd)).le) (by linarith)]

theorem ecount_le (l : List ℕ) (t : ℤ) : ecount l t ≤ 2 ^ l.length := by
  induction l generalizing t with
  | nil => simp only [ecount]; split_ifs <;> simp
  | cons c l ih =>
    simp only [ecount, List.length_cons, pow_succ]
    have := ih t; have := ih (t - c); omega

/-- The unit columns: with `B > K`, `K` unit columns multiply the count at threshold strictly
below `B * T` by `2 ^ K` and leave the exact count at `B * T` unchanged. -/
theorem ncount_units {L : List ℚ} {B T X Y : ℕ}
    (hX : ∀ j : ℕ, 1 ≤ j → j < B → ncount L ((B * T : ℚ) - j) = X)
    (hY : ncount L (B * T : ℚ) = Y) :
    ∀ K, K < B → ncount (List.replicate K 1 ++ L) (B * T : ℚ) = Y + (2 ^ K - 1) * X := by
  have hlow : ∀ K j : ℕ, 1 ≤ j → j + K < B →
      ncount (List.replicate K 1 ++ L) ((B * T : ℚ) - j) = 2 ^ K * X := by
    intro K
    induction K with
    | zero => intro j hj hjB; simpa using hX j hj (by omega)
    | succ K ih =>
      intro j hj hjB
      rw [List.replicate_succ, List.cons_append, ncount, ih j hj (by omega),
        show (B * T : ℚ) - j - 1 = (B * T : ℚ) - ((j + 1 : ℕ) : ℚ) by push_cast; ring,
        ih (j + 1) (by omega) (by omega), pow_succ]
      ring
  intro K
  induction K with
  | zero => intro _; simpa using hY
  | succ K ih =>
    intro hK
    rw [List.replicate_succ, List.cons_append, ncount, ih (by omega),
      show (B * T : ℚ) - 1 = (B * T : ℚ) - ((1 : ℕ) : ℚ) by push_cast; ring,
      hlow K 1 le_rfl (by omega)]
    have : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    rw [pow_succ]
    zify [this, (by omega : 1 ≤ 2 ^ K * 2)]
    ring

theorem ncount_shape (l : List ℕ) (hl : ∀ v ∈ l, 0 < v) (T K : ℕ) :
    ncount ((-((((K + 1) * T : ℕ)) : ℚ)) ::
        (List.replicate K 1 ++ l.map fun v => ((((K + 1) * v : ℕ)) : ℚ))) 0 =
      1 + ecount l T + 2 ^ K * ncount (l.map (Nat.cast : ℕ → ℚ)) (((T - 1 : ℤ)) : ℚ) := by
  set B : ℕ := K + 1 with hB
  have hBpos : (0 : ℚ) < B := by positivity
  have hL' : (l.map fun v => (((B * v : ℕ)) : ℚ)) =
      (l.map (Nat.cast : ℕ → ℚ)).map ((B : ℚ) * ·) := by
    simp [List.map_map, Function.comp_def]
  have hscale : ∀ s : ℚ, ncount (l.map fun v => (((B * v : ℕ)) : ℚ)) s =
      ncount (l.map (Nat.cast : ℕ → ℚ)) (⌊s / B⌋ : ℚ) := fun s => by
    rw [hL', ncount_map_mul hBpos, ncount_natCast_floor]
  rw [ncount]
  have hzero : ncount (List.replicate K 1 ++ l.map fun v => (((B * v : ℕ)) : ℚ)) 0 = 1 := by
    apply ncount_zero_of_pos
    intro c hc
    rcases List.mem_append.1 hc with h | h
    · rw [(List.eq_of_mem_replicate h)]; norm_num
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h
      have := hl v hv
      positivity
  rw [hzero, zero_sub, neg_neg]
  have hY : ncount (l.map fun v => (((B * v : ℕ)) : ℚ)) (B * T : ℚ) =
      ncount (l.map (Nat.cast : ℕ → ℚ)) (((T - 1 : ℤ)) : ℚ) + ecount l T := by
    rw [hscale, mul_div_cancel_left₀ _ hBpos.ne']
    have := ncount_eq_add_ecount l T
    simpa using this
  have hX : ∀ j : ℕ, 1 ≤ j → j < B → ncount (l.map fun v => (((B * v : ℕ)) : ℚ))
      ((B * T : ℚ) - j) = ncount (l.map (Nat.cast : ℕ → ℚ)) (((T - 1 : ℤ)) : ℚ) := by
    intro j hj hjB
    rw [hscale]
    congr 2
    rw [Int.floor_eq_iff]
    have hj' : (1 : ℚ) ≤ j := by exact_mod_cast hj
    have hjB' : (j : ℚ) < B := by exact_mod_cast hjB
    constructor
    · push_cast
      rw [le_div_iff₀ hBpos]
      nlinarith
    · push_cast
      rw [div_lt_iff₀ hBpos]
      nlinarith
  have := ncount_units (L := l.map fun v => (((B * v : ℕ)) : ℚ)) hX hY K (by omega)
  push_cast at this ⊢
  rw [this]
  have : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  zify [this]
  ring

theorem ecount_map_eq_card {ι : Type*} [DecidableEq ι] (val : ι → ℕ) (xs : List ι)
    (hxs : xs.Nodup) (t : ℤ) :
    ecount (xs.map val) t = #{F ∈ xs.toFinset.powerset | ((∑ x ∈ F, val x : ℕ) : ℤ) = t} := by
  induction xs generalizing t with
  | nil =>
    simp only [List.map_nil, ecount, List.toFinset_nil, Finset.powerset_empty]
    rw [Finset.filter_singleton]
    split_ifs with h1 h2 h2 <;> simp_all [eq_comm]
  | cons a xs ih =>
    have ha : a ∉ xs := (List.nodup_cons.1 hxs).1
    have hxs' := (List.nodup_cons.1 hxs).2
    rw [List.map_cons, ecount, ih hxs', ih hxs', List.toFinset_cons, Finset.card_filter,
      Finset.card_filter, Finset.card_filter,
      Finset.sum_powerset_insert (List.mem_toFinset.not.2 ha)]
    congr 1
    refine Finset.sum_congr rfl fun F hF => ?_
    have haF : a ∉ F := fun h => ha (List.mem_toFinset.1 (Finset.mem_powerset.1 hF h))
    rw [Finset.sum_insert haF]
    congr 1
    apply propext
    push_cast
    constructor <;> intro h <;> linarith

end Thm9
