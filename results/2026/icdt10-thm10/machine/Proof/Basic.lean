import Problem

/-!
# General facts about schedules

* operations, `IsOp`, and `span`;
* `serializable_of_rank`: a schedule whose order on every conflicting pair agrees with a ranking
  of the transactions is conflict serializable (the serial schedule executes the transactions
  in the order of their ranks, ties broken by index);
* `serial_lt_iff`: in a serial schedule, the order of two operations of different transactions
  is the order of the first operations of these transactions.
-/

namespace Problem

theorem opAt_eq_some {T : List Transaction} {i j : ℕ} {o : Operation} :
    opAt T (i, j) = some o ↔ ∃ h : i < T.length, ∃ h' : j < T[i].length, T[i][j] = o := by
  unfold opAt
  constructor
  · intro h
    rcases hi : T[i]? with _ | t
    · simp [hi] at h
    · rw [hi] at h
      obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hi
      obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 h
      exact ⟨hi', hj, rfl⟩
  · rintro ⟨hi, hj, rfl⟩
    simp [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]

theorem isOp_iff {T : List Transaction} {i j : ℕ} :
    IsOp T (i, j) ↔ ∃ h : i < T.length, j < T[i].length := by
  unfold IsOp
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨o, ho⟩
    obtain ⟨hi, hj, -⟩ := opAt_eq_some.1 ho
    exact ⟨hi, hj⟩
  · rintro ⟨hi, hj⟩
    exact ⟨_, opAt_eq_some.2 ⟨hi, hj, rfl⟩⟩

theorem isOp_of_opAt {T : List Transaction} {p : ℕ × ℕ} {o : Operation}
    (h : opAt T p = some o) : IsOp T p := by
  unfold IsOp; rw [h]; rfl

theorem mem_ops {T : List Transaction} {p : ℕ × ℕ} : p ∈ ops T ↔ IsOp T p := by
  obtain ⟨i, j⟩ := p
  rw [isOp_iff]
  unfold ops
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨i', hi', j', hj', rfl, rfl⟩
    refine ⟨hi', ?_⟩
    simpa [List.getElem?_eq_getElem hi'] using hj'
  · rintro ⟨hi, hj⟩
    exact ⟨i, hi, j, by simpa [List.getElem?_eq_getElem hi] using hj, rfl, rfl⟩

theorem foldr_max_le_iff (l : List ℕ) (k : ℕ) : l.foldr max 0 ≤ k ↔ ∀ x ∈ l, x ≤ k := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem span_le_iff {T : List Transaction} {s : Schedule} {k : ℕ} :
    span T s ≤ k ↔ ∀ p, IsOp T p → s p + 1 ≤ k := by
  unfold span
  rw [foldr_max_le_iff]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall_congr' fun p => by rw [mem_ops]

theorem conflicting_symm {T : List Transaction} {p q : ℕ × ℕ} (h : Conflicting T p q) :
    Conflicting T q p := by
  obtain ⟨hne, o, o', ho, ho', hobj, hw⟩ := h
  exact ⟨Ne.symm hne, o', o, ho', ho, hobj.symm, hw.symm⟩

theorem Conflicting.isOp_left {T : List Transaction} {p q : ℕ × ℕ} (h : Conflicting T p q) :
    IsOp T p := by
  obtain ⟨-, o, -, ho, -⟩ := h
  exact isOp_of_opAt ho

theorem Conflicting.isOp_right {T : List Transaction} {p q : ℕ × ℕ} (h : Conflicting T p q) :
    IsOp T q := (conflicting_symm h).isOp_left

/-- Lexicographic comparison of `x * N + a` for `a < N`. -/
theorem lex_lt {N x y a b : ℕ} (ha : a < N) (hb : b < N) :
    x * N + a < y * N + b ↔ x < y ∨ (x = y ∧ a < b) := by
  constructor
  · intro h
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · exact Or.inl hxy
    · exact Or.inr ⟨rfl, by omega⟩
    · exfalso
      have : (y + 1) * N ≤ x * N := Nat.mul_le_mul_right _ hxy
      rw [Nat.add_mul, one_mul] at this
      omega
  · rintro (hxy | ⟨rfl, hab⟩)
    · have : (x + 1) * N ≤ y * N := Nat.mul_le_mul_right _ hxy
      rw [Nat.add_mul, one_mul] at this
      omega
    · omega

theorem lex_eq {N x y a b : ℕ} (ha : a < N) (hb : b < N) (h : x * N + a = y * N + b) :
    x = y ∧ a = b := by
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · have := (lex_lt (x := x) (y := y) ha hb).2 (Or.inl hxy); omega
  · exact ⟨rfl, by omega⟩
  · have := (lex_lt (x := y) (y := x) hb ha).2 (Or.inl hxy); omega

theorem length_lt_sum {T : List Transaction} {i : ℕ} (hi : i < T.length) :
    T[i].length ≤ (T.map List.length).sum :=
  List.le_sum_of_mem (List.mem_map.2 ⟨T[i], List.getElem_mem hi, rfl⟩)

/-- **Serializability from a ranking.** If on every pair of conflicting operations, `s` orders
them as the ranks `r` of their transactions, and `s` separates conflicting operations, then `s` is
conflict serializable. -/
theorem serializable_of_rank {T : List Transaction} {s : Schedule} (r : ℕ → ℕ)
    (hne : ∀ p q, Conflicting T p q → s p ≠ s q)
    (hr : ∀ p q, Conflicting T p q → (s p < s q ↔ r p.1 < r q.1)) :
    ConflictSerializable T s := by
  set N := T.length
  set L := (T.map List.length).sum
  let key : ℕ → ℕ := fun i => r i * N + i
  let s₃ : Schedule := fun p => key p.1 * L + p.2
  have hL : ∀ p, IsOp T p → p.2 < L := by
    rintro ⟨i, j⟩ hp
    obtain ⟨hi, hj⟩ := isOp_iff.1 hp
    exact lt_of_lt_of_le hj (length_lt_sum hi)
  have hN : ∀ p, IsOp T p → p.1 < N := by
    rintro ⟨i, j⟩ hp
    exact (isOp_iff.1 hp).1
  have hkey_inj : ∀ i i', i < N → i' < N → key i = key i' → i = i' :=
    fun i i' hi hi' h => (lex_eq hi hi' h).2
  have hs₃_lt : ∀ p q, IsOp T p → IsOp T q →
      (s₃ p < s₃ q ↔ key p.1 < key q.1 ∨ (key p.1 = key q.1 ∧ p.2 < q.2)) :=
    fun p q hp hq => lex_lt (hL p hp) (hL q hq)
  have hs₃_ne : ∀ p q, IsOp T p → IsOp T q → p.1 ≠ q.1 →
      (s₃ p < s₃ q ↔ key p.1 < key q.1) := by
    intro p q hp hq hpq
    rw [hs₃_lt p q hp hq]
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact h
      · exact absurd (hkey_inj _ _ (hN p hp) (hN q hq) h) hpq
    · exact Or.inl
  have hkey_lt : ∀ i i', i < N → i' < N → (key i < key i' ↔ r i < r i' ∨ (r i = r i' ∧ i < i')) :=
    fun i i' hi hi' => lex_lt hi hi'
  refine ⟨s₃, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro p q hp hq h1 h2
    rw [hs₃_lt p q hp hq, h1]
    exact Or.inr ⟨rfl, h2⟩
  · intro p q hpq
    have hp := hpq.isOp_left
    have hq := hpq.isOp_right
    have h1 : p.1 ≠ q.1 := hpq.1
    rw [hs₃_ne p q hp hq h1, hs₃_ne q p hq hp (Ne.symm h1)]
    rcases lt_trichotomy (key p.1) (key q.1) with h | h | h
    · exact Or.inl h
    · exact absurd (hkey_inj _ _ (hN p hp) (hN q hq) h) h1
    · exact Or.inr h
  · intro p q hp hq hpq
    rcases lt_trichotomy (s₃ p) (s₃ q) with h | h | h
    · exact Or.inl h
    · exfalso
      obtain ⟨h1, h2⟩ := lex_eq (hL p hp) (hL q hq) h
      exact hpq (Prod.ext (hkey_inj _ _ (hN p hp) (hN q hq) h1) h2)
    · exact Or.inr h
  · rintro p p' q hp hp' hq h1 - h3 - ⟨hpq, hqp'⟩
    have hqp : q.1 ≠ p.1 := h3
    rw [hs₃_ne p q hp hq (Ne.symm hqp)] at hpq
    rw [hs₃_ne q p' hq hp' (by rw [← h1]; exact hqp), ← h1] at hqp'
    omega
  · intro p q hpq
    have hp := hpq.isOp_left
    have hq := hpq.isOp_right
    have h1 : p.1 ≠ q.1 := hpq.1
    unfold DependsOn
    refine and_congr_right fun _ => ?_
    rw [hs₃_ne p q hp hq h1, hkey_lt _ _ (hN p hp) (hN q hq), ← hr p q hpq]
    have hrq := hr q p (conflicting_symm hpq)
    have hne' := hne p q hpq
    constructor
    · intro h
      exact Or.inl h
    · rintro (h | ⟨h, -⟩)
      · exact h
      · rcases lt_trichotomy (s p) (s q) with h' | h' | h'
        · exact h'
        · exact absurd h' hne'
        · exact absurd (hrq.1 h') (by omega)

/-- In a schedule, operations of one transaction are increasing along the transaction. -/
theorem IsSchedule.le_of_le {T : List Transaction} {s : Schedule} (hs : IsSchedule T s)
    {i j j' : ℕ} (hj' : IsOp T (i, j')) (hjj : j ≤ j') : s (i, j) + (j' - j) ≤ s (i, j') := by
  obtain ⟨hi, hj'l⟩ := isOp_iff.1 hj'
  induction j', hjj using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hn' : IsOp T (i, n) := isOp_iff.2 ⟨hi, by omega⟩
    have := ih hn' (by omega)
    have h2 := hs.1 (i, n) (i, n + 1) hn' hj' rfl (by simp)
    omega

/-- **Serial schedules order transactions.** In a serial schedule, two operations of different
transactions are ordered as the first operations of their transactions. -/
theorem serial_lt_iff {T : List Transaction} {s : Schedule} (hs : IsSerial T s) {p q : ℕ × ℕ}
    (hp : IsOp T p) (hq : IsOp T q) (hpq : p.1 ≠ q.1) :
    s p < s q ↔ s (p.1, 0) < s (q.1, 0) := by
  obtain ⟨⟨hord, -⟩, hconc, hint⟩ := hs
  have hfirst : ∀ p, IsOp T p → IsOp T (p.1, 0) := by
    rintro ⟨i, j⟩ h
    obtain ⟨hi, hj⟩ := isOp_iff.1 h
    exact isOp_iff.2 ⟨hi, Nat.zero_lt_of_lt hj⟩
  have hle : ∀ p, IsOp T p → s (p.1, 0) ≤ s p := by
    rintro ⟨i, j⟩ h
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact le_rfl
    · exact (hord (i, 0) (i, j) (hfirst _ h) h rfl hj).le
  -- the main claim
  have claim : ∀ p q, IsOp T p → IsOp T q → p.1 ≠ q.1 → s (p.1, 0) < s (q.1, 0) → s p < s q := by
    intro p q hp hq hpq h
    rcases hconc p q hp hq (fun e => hpq (congrArg Prod.fst e)) with h' | h'
    · exact h'
    · exfalso
      have hbq := hle q hq
      obtain ⟨i, j⟩ := p
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp only at h hbq h'; omega
      · have hap : s (i, 0) < s (i, j) := hord (i, 0) (i, j) (hfirst _ hp) hp rfl hj
        exact hint (i, 0) (i, j) q (hfirst _ hp) hp hq rfl (by simp; omega)
          (fun e => hpq e.symm) hap ⟨by simp only at h ⊢; omega, h'⟩
  constructor
  · intro h
    rcases hconc (p.1, 0) (q.1, 0) (hfirst _ hp) (hfirst _ hq)
      (fun e => hpq (Prod.mk.inj e).1) with h' | h'
    · exact h'
    · have := claim q p hq hp (Ne.symm hpq) h'
      omega
  · exact claim p q hp hq hpq

end Problem
