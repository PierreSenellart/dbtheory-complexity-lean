import Proof.Machine

/-!
# Facts about the token word of an instance
-/

set_option linter.unusedVariables false
set_option linter.deprecated false

namespace PGQ

variable {K : ℕ}

/-! ### Flags -/

theorem block_flag_iff (it : Item K) (o : ℕ) (ho : o < it.block.length) (t : Tok K)
    (ht1 : ∀ c, t ≠ .bit c) (ht2 : ∀ tg, t ≠ .ne tg) :
    it.block[o] = t ↔ it = .flag t ∧ o = 0 := by
  cases it with
  | num tg x =>
    simp only [Item.block, List.length_append, List.length_map, List.length_singleton] at ho
    simp only [Item.block, reduceCtorEq, false_and, iff_false]
    by_cases hlt : o < x.bits.length
    · rw [List.getElem_append_left (by simpa using hlt)]; simp only [List.getElem_map]
      exact fun h => ht1 _ h.symm
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.getElem_singleton]
      exact fun h => ht2 _ h.symm
  | flag t' =>
    simp only [Item.block, List.length_singleton] at ho
    have : o = 0 := by omega
    subst this
    simp [Item.block]

theorem word_flag_iff {items : List (Item K)} (p : ℕ) (t : Tok K)
    (ht1 : ∀ c, t ≠ .bit c) (ht2 : ∀ tg, t ≠ .ne tg) :
    (word items)[p]? = some t ↔ ∃ m, items[m]? = some (.flag t) ∧ p = stI items m := by
  constructor
  · intro h
    obtain ⟨m, o, hm, ho, rfl, he⟩ := word_getElem? p (lt_of_getElem?_some h)
    rw [h, Option.some.injEq, eq_comm, block_flag_iff _ o ho t ht1 ht2] at he
    obtain ⟨he, rfl⟩ := he
    exact ⟨m, by rw [List.getElem?_eq_getElem hm, he], rfl⟩
  · rintro ⟨m, hm, rfl⟩
    have hm' := lt_of_getElem?_some hm
    rw [List.getElem?_eq_getElem hm', Option.some.injEq] at hm
    have ho : 0 < items[m].block.length := block_length_pos _
    have := word_getElem?_st (items := items) m 0 hm' ho
    rw [Nat.add_zero] at this
    rw [this, Option.some.injEq, block_flag_iff _ 0 ho t ht1 ht2]
    exact ⟨hm, rfl⟩

/-! ### The items of an instance -/

variable {S : List ℕ} {n : ℕ}

theorem length_tupItems (r j : ℕ) (tup : List ℕ) : (tupItems (K := K) r j tup).length = tup.length := by
  induction tup generalizing j with
  | nil => rfl
  | cons x xs ih => simp [tupItems, ih]

theorem getElem?_tupItems (r : ℕ) : ∀ (tup : List ℕ) (j o : ℕ),
    (tupItems (K := K) r j tup)[o]? = tup[o]?.map fun x => .num (capTag r (j + o)) x
  | [], j, o => by simp [tupItems]
  | x :: xs, j, 0 => by simp [tupItems]
  | x :: xs, j, o + 1 => by
    simp only [tupItems, List.getElem?_cons_succ]
    rw [getElem?_tupItems r xs (j + 1) o]
    congr 2; funext x; congr 2; omega

theorem length_candItems (j : ℕ) (t : List ℕ) : (candItems (K := K) j t).length = t.length := by
  induction t generalizing j with
  | nil => rfl
  | cons x xs ih => simp [candItems, ih]

theorem getElem?_candItems : ∀ (t : List ℕ) (j o : ℕ),
    (candItems (K := K) j t)[o]? = t[o]?.map fun x => .num (candTag (j + o)) x
  | [], j, o => by simp [candItems]
  | x :: xs, j, 0 => by simp [candItems]
  | x :: xs, j, o + 1 => by
    simp only [candItems, List.getElem?_cons_succ]
    rw [getElem?_candItems xs (j + 1) o]
    congr 2; funext x; congr 2; omega

/-- The tuples of a database, with their relations, in order. -/
def tupBlocks : ℕ → List (Finset (List ℕ)) → List (ℕ × List ℕ)
  | _, [] => []
  | r, R :: D => (Spec.relList R).map (fun tup => (r, tup)) ++ tupBlocks (r + 1) D

theorem dbItems_eq : ∀ (r : ℕ) (D : List (Finset (List ℕ))),
    dbItems (K := K) r D = ((tupBlocks r D).map fun b => tupItems b.1 0 b.2).flatten
  | _, [] => rfl
  | r, R :: D => by
    simp only [dbItems, tupBlocks, relItems, List.map_append, List.flatten_append, List.map_map,
      dbItems_eq (r + 1) D, List.flatMap_def]
    rfl

theorem mem_tupBlocks : ∀ (r₀ : ℕ) (D : List (Finset (List ℕ))) (r : ℕ) (tup : List ℕ),
    (r, tup) ∈ tupBlocks r₀ D ↔ r₀ ≤ r ∧ ∃ R, D[r - r₀]? = some R ∧ tup ∈ R
  | r₀, [], r, tup => by simp [tupBlocks]
  | r₀, R :: D, r, tup => by
    simp only [tupBlocks, List.mem_append, List.mem_map, Prod.mk.injEq, mem_tupBlocks (r₀ + 1) D]
    constructor
    · rintro (⟨tup', ht, rfl, rfl⟩ | ⟨h1, R', h2, h3⟩)
      · exact ⟨le_rfl, R, by simp, (Finset.mem_sort _).mp ht⟩
      · refine ⟨by omega, R', ?_, h3⟩
        rw [show r - r₀ = (r - (r₀ + 1)) + 1 by omega]; simpa using h2
    · rintro ⟨h1, R', h2, h3⟩
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · left; simp at h2; subst h2; exact ⟨tup, (Finset.mem_sort _).mpr h3, rfl, rfl⟩
      · right; refine ⟨by omega, R', ?_, h3⟩
        rw [show r - r₀ = (r - (r₀ + 1)) + 1 by omega] at h2; simpa using h2

theorem capTag_inj {r j r' j' : ℕ} (h1 : r < K) (h2 : j < K) (h3 : r' < K) (h4 : j' < K)
    (h : capTag (K := K) r j = capTag r' j') : r = r' ∧ j = j' := by
  unfold capTag at h
  rw [dif_pos ⟨h1, h2⟩, dif_pos ⟨h3, h4⟩] at h
  simp only [Tag.db.injEq, Fin.mk.injEq] at h
  exact h

/-- **The tuples of a relation** are the runs of occurrences tagged with that relation and the
columns `0, …, k - 1`. -/
theorem dbItems_tuple_iff {D : List (Finset (List ℕ))} (hc : Problem.Conforms S D)
    (hK : S.length < K) (hK' : ∀ r, S.getD r 0 < K) {r : ℕ} (hr : r < S.length) {k : ℕ}
    (hk : k = S.getD r 0) (hk1 : 1 ≤ k) (xs : Fin k → ℕ) :
    (∃ m₀ : ℕ, ∀ j : Fin k, (dbItems (K := K) 0 D)[m₀ + j.1]? = some (.num (capTag r j.1) (xs j))) ↔
      List.ofFn xs ∈ D.getD r ∅ := by
  have hlen := hc.length_eq
  have hconf : ∀ r' (hr' : r' < D.length), ∀ t ∈ D[r'], t.length = S.getD r' 0 := by
    intro r' hr' t ht
    have := (List.forall₂_iff_get.mp hc).2 r' hr' (by omega)
    simp only [List.get_eq_getElem] at this
    rw [List.getD_eq_getElem _ _ (by omega)]; exact this t ht
  rw [dbItems_eq]
  set L := (tupBlocks 0 D).map fun b => tupItems (K := K) b.1 0 b.2 with hL
  constructor
  · rintro ⟨m₀, h⟩
    have h0 := h ⟨0, hk1⟩
    simp only [Nat.add_zero] at h0
    obtain ⟨T, o, hT, ho, rfl⟩ := exists_st_of_lt L m₀ (lt_of_getElem?_some h0)
    have hT' : T < (tupBlocks 0 D).length := by simpa [hL] using hT
    set b := (tupBlocks 0 D)[T] with hb
    have hLT : L[T] = tupItems b.1 0 b.2 := by simp [hL, hb]
    have hbm : b ∈ tupBlocks 0 D := List.getElem_mem hT'
    obtain ⟨-, R, hR, htR⟩ := (mem_tupBlocks 0 D b.1 b.2).mp hbm
    simp only [Nat.sub_zero] at hR
    have hb1 : b.1 < D.length := lt_of_getElem?_some hR
    rw [List.getElem?_eq_getElem hb1, Option.some.injEq] at hR
    have hbl : b.2.length = S.getD b.1 0 := hconf b.1 hb1 b.2 (hR ▸ htR)
    have ho' : o < b.2.length := by rw [hLT, length_tupItems] at ho; exact ho
    have hget : ∀ o' (ho' : o' < b.2.length),
        L.flatten[st L T + o']? = some (.num (capTag b.1 o') b.2[o']) := by
      intro o' ho'
      rw [getElem?_flatten_st L T o' hT (by rw [hLT, length_tupItems]; exact ho')]
      have := getElem?_tupItems (K := K) b.1 b.2 0 o'
      rw [List.getElem?_eq_getElem (by rw [length_tupItems]; exact ho'),
        List.getElem?_eq_getElem ho'] at this
      simp only [Option.map_some, Option.some.injEq, Nat.zero_add] at this
      simp only [hLT, this]
    rw [hget o ho', Option.some.injEq, Item.num.injEq] at h0
    obtain ⟨hb1r, ho0⟩ := capTag_inj (K := K) (r := b.1) (j := o) (r' := r) (j' := 0)
      (by omega) (by have := hK' b.1; omega) (by omega) (by omega) h0.1
    subst ho0
    have hbk : b.2.length = k := by rw [hbl, hb1r, hk]
    have : List.ofFn xs = b.2 := by
      apply List.ext_getElem (by simp [hbk])
      intro j h1 h2
      have := h ⟨j, by simpa using h1⟩
      rw [Nat.add_zero, hget j h2, Option.some.injEq, Item.num.injEq] at this
      simp [this.2]
    rw [this, List.getD_eq_getElem _ _ (by omega)]
    have : D[r] = R := by rw [← hR]; congr 1; exact hb1r.symm
    rw [this]; exact htR
  · intro hm
    have hrD : r < D.length := by omega
    rw [List.getD_eq_getElem _ _ hrD] at hm
    have hbm : (r, List.ofFn xs) ∈ tupBlocks 0 D :=
      (mem_tupBlocks 0 D r _).mpr ⟨Nat.zero_le _, D[r], by simp [List.getElem?_eq_getElem hrD], hm⟩
    obtain ⟨T, hT, hTe⟩ := List.mem_iff_getElem.mp hbm
    refine ⟨st L T, fun j => ?_⟩
    have hT' : T < L.length := by simpa [hL] using hT
    have hLT : L[T] = tupItems r 0 (List.ofFn xs) := by simp [hL, hTe]
    rw [getElem?_flatten_st L T j hT' (by rw [hLT, length_tupItems]; simp)]
    have := getElem?_tupItems (K := K) r (List.ofFn xs) 0 j
    rw [List.getElem?_eq_getElem (by rw [length_tupItems]; simp),
      List.getElem?_eq_getElem (by simp)] at this
    simp only [Option.map_some, Option.some.injEq, Nat.zero_add, List.getElem_ofFn] at this
    simp only [hLT, this]

/-! ### The items of an instance -/

theorem allItems_eq (i : Problem.Instance) :
    allItems S n i = dbItems 0 i.db ++ [.flag (.okdb (confB S n i.db))] ++
      candItems 0 i.tuple ++ [.flag (.okc (decide (i.tuple.length = n)))] := rfl

theorem candTag_ne_db {K : ℕ} (j : ℕ) (r j' : Fin K) : candTag (K := K) j ≠ .db r j' := by
  unfold candTag; split <;> simp

theorem capTag_ne_cand {K : ℕ} (r j : ℕ) (j' : Fin K) : capTag (K := K) r j ≠ .cand j' := by
  unfold capTag; split <;> simp

theorem mem_tupItems_tag {K : ℕ} (r : ℕ) : ∀ (tup : List ℕ) (j : ℕ) {tg : Tag K} {x : ℕ},
    Item.num tg x ∈ tupItems (K := K) r j tup → ∃ r' j', tg = capTag r' j'
  | [], _, _, _, h => by simp [tupItems] at h
  | y :: ys, j, tg, x, h => by
    simp only [tupItems, List.mem_cons, Item.num.injEq] at h
    rcases h with ⟨rfl, -⟩ | h
    · exact ⟨_, _, rfl⟩
    · exact mem_tupItems_tag r ys (j + 1) h

theorem mem_dbItems_tag {K : ℕ} : ∀ (D : List (Finset (List ℕ))) (r : ℕ) {tg : Tag K} {x : ℕ},
    Item.num tg x ∈ dbItems (K := K) r D → ∃ r' j', tg = capTag r' j'
  | [], _, _, _, h => by simp [dbItems] at h
  | R :: D, r, tg, x, h => by
    simp only [dbItems, List.mem_append, relItems, List.mem_flatMap] at h
    rcases h with ⟨tup, -, h⟩ | h
    · exact mem_tupItems_tag r tup 0 h
    · exact mem_dbItems_tag D (r + 1) h

theorem getElem?_dbItems_tag {K : ℕ} (D : List (Finset (List ℕ))) (m : ℕ) {tg : Tag K} {x : ℕ}
    (h : (dbItems (K := K) 0 D)[m]? = some (.num tg x)) : ∃ r j, tg = capTag r j :=
  mem_dbItems_tag D 0 (List.mem_of_getElem? h)

variable (S n) in
theorem allItems_getElem?_db (i : Problem.Instance) (m : ℕ) (hm : m < (dbItems (K := bound S n) 0 i.db).length) :
    (allItems S n i)[m]? = (dbItems 0 i.db)[m]? := by
  rw [allItems_eq, List.append_assoc, List.append_assoc, List.getElem?_append_left hm]

variable (S n) in
theorem allItems_getElem?_cand (i : Problem.Instance) (j : ℕ) :
    (allItems S n i)[(dbItems (K := bound S n) 0 i.db).length + 1 + j]? =
      (candItems 0 i.tuple ++ [.flag (.okc (decide (i.tuple.length = n)))])[j]? := by
  rw [allItems_eq, List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega)]
  rw [show (dbItems (K := bound S n) 0 i.db).length + 1 + j - (dbItems 0 i.db).length = j + 1 by omega]
  simp

variable (S n) in
theorem allItems_num_db (i : Problem.Instance) (m : ℕ) (r j : Fin (bound S n)) (x : ℕ) :
    (allItems S n i)[m]? = some (.num (.db r j) x) ↔
      (dbItems (K := bound S n) 0 i.db)[m]? = some (.num (.db r j) x) := by
  by_cases hm : m < (dbItems (K := bound S n) 0 i.db).length
  · rw [allItems_getElem?_db S n i m hm]
  · rw [List.getElem?_eq_none (by omega : (dbItems (K := bound S n) 0 i.db).length ≤ m)]
    simp only [reduceCtorEq, iff_false]
    intro h
    obtain ⟨j', rfl⟩ : ∃ j', m = (dbItems (K := bound S n) 0 i.db).length + j' :=
      ⟨m - (dbItems (K := bound S n) 0 i.db).length, by omega⟩
    cases j' with
    | zero =>
      rw [allItems_eq, List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega)] at h
      simp at h
    | succ j' =>
      rw [show (dbItems (K := bound S n) 0 i.db).length + (j' + 1) =
        (dbItems (K := bound S n) 0 i.db).length + 1 + j' by omega, allItems_getElem?_cand] at h
      by_cases hj : j' < (candItems (K := bound S n) 0 i.tuple).length
      · rw [List.getElem?_append_left hj, getElem?_candItems] at h
        rw [length_candItems] at hj
        rw [List.getElem?_eq_getElem hj] at h
        simp only [Option.map_some, Option.some.injEq, Item.num.injEq] at h
        exact candTag_ne_db _ _ _ h.1
      · rw [List.getElem?_append_right (by omega)] at h
        rcases Nat.lt_or_ge (j' - (candItems (K := bound S n) 0 i.tuple).length) 1 with h' | h'
        · rw [List.getElem?_eq_getElem (by simpa using h')] at h; simp at h
        · rw [List.getElem?_eq_none (by simpa using h')] at h; cases h

variable (S n) in
theorem allItems_num_cand (i : Problem.Instance) (hn : i.tuple.length = n) (m : ℕ)
    (j : Fin (bound S n)) (x : ℕ) :
    (allItems S n i)[m]? = some (.num (.cand j) x) ↔
      j.1 < n ∧ m = (dbItems (K := bound S n) 0 i.db).length + 1 + j ∧ i.tuple[j.1]? = some x := by
  have hK := n_lt_bound S n
  constructor
  · intro h
    by_cases hm : m < (dbItems (K := bound S n) 0 i.db).length
    · rw [allItems_getElem?_db S n i m hm] at h
      obtain ⟨r', j', e⟩ := getElem?_dbItems_tag _ _ h
      exact absurd e.symm (capTag_ne_cand _ _ _)
    · obtain ⟨j', rfl⟩ : ∃ j', m = (dbItems (K := bound S n) 0 i.db).length + j' :=
      ⟨m - (dbItems (K := bound S n) 0 i.db).length, by omega⟩
      cases j' with
      | zero =>
        rw [allItems_eq, List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega)] at h
        simp at h
      | succ j' =>
        rw [show (dbItems (K := bound S n) 0 i.db).length + (j' + 1) =
          (dbItems (K := bound S n) 0 i.db).length + 1 + j' by omega, allItems_getElem?_cand] at h
        by_cases hj : j' < (candItems (K := bound S n) 0 i.tuple).length
        · rw [List.getElem?_append_left hj, getElem?_candItems] at h
          rw [length_candItems] at hj
          rw [List.getElem?_eq_getElem hj] at h
          simp only [Option.map_some, Option.some.injEq, Item.num.injEq, Nat.zero_add] at h
          unfold candTag at h
          rw [dif_pos (by omega)] at h
          simp only [Tag.cand.injEq] at h
          obtain ⟨h1, rfl⟩ := h
          have hjj : j.1 = j' := by rw [← h1]
          refine ⟨by omega, by omega, ?_⟩
          rw [hjj]; exact List.getElem?_eq_getElem hj
        · rw [List.getElem?_append_right (by omega)] at h
          rcases Nat.lt_or_ge (j' - (candItems (K := bound S n) 0 i.tuple).length) 1 with h' | h'
          · rw [List.getElem?_eq_getElem (by simpa using h')] at h; simp at h
          · rw [List.getElem?_eq_none (by simpa using h')] at h; cases h
  · rintro ⟨hj, rfl, hx⟩
    rw [allItems_getElem?_cand]
    have hj' : j.1 < (candItems (K := bound S n) 0 i.tuple).length := by
      rw [length_candItems]; omega
    rw [List.getElem?_append_left hj', getElem?_candItems, hx]
    simp only [Option.map_some, Nat.zero_add, candTag, dif_pos j.2]

end PGQ
