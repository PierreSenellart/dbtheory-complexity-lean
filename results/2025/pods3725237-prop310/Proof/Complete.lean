import Proof.SoundInv

/-!
# From a word without errors to a tiling: infixes and runs

The word `enc rows` of `K₀`. The errors are located in it as infixes, and runs of the
error automata on them are built.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity
open scoped Classical

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-! ### Infixes of the word of rows -/

/-- The marker before row `k`. -/
noncomputable def mBefore (k : ℕ) : LTag × A := if k = 0 then begL A else sepL A

/-- The marker after row `k` of `m` rows. -/
noncomputable def mAfter (m k : ℕ) : LTag × A := if k + 1 < m then sepL A else finL A

theorem joinR_decomp : ∀ (rows : List (List (Cell A))) (k : ℕ) (hk : k < rows.length),
    ∃ X Y, joinR rows ++ [finL A] = X ++ rowW rows[k] ++ mAfter rows.length k :: Y ∧
      (k = 0 → X = []) ∧ (0 < k → ∃ X', X = X' ++ [sepL A]) := by
  intro rows
  induction rows with
  | nil => intro k hk; simp at hk
  | cons r rs ih =>
    intro k hk
    rcases rs with _ | ⟨r', rs⟩
    · simp at hk; subst hk
      exact ⟨[], [], by simp [joinR, mAfter], fun _ => rfl, fun h => absurd h (by omega)⟩
    · rcases k with _ | k
      · refine ⟨[], joinR (r' :: rs) ++ [finL A], ?_, fun _ => rfl, fun h => absurd h (by omega)⟩
        simp [joinR, mAfter]
      · obtain ⟨X, Y, hXY, h0, h1⟩ := ih k (by simpa using hk)
        refine ⟨rowW r ++ sepL A :: X, Y, ?_, fun h => absurd h (by omega), fun _ => ?_⟩
        · simp only [joinR, List.append_assoc, List.cons_append] at hXY ⊢
          rw [hXY]
          simp [mAfter]
        · rcases Nat.eq_zero_or_pos k with rfl | hk0
          · exact ⟨rowW r, by simp [h0 rfl]⟩
          · obtain ⟨X', rfl⟩ := h1 hk0
            exact ⟨rowW r ++ sepL A :: X', by simp⟩

/-- Row `k` sits between its two markers. -/
theorem enc_decomp (rows : List (List (Cell A))) (k : ℕ) (hk : k < rows.length) :
    ∃ X Y, enc rows = X ++ mBefore k :: (rowW rows[k] ++ mAfter rows.length k :: Y) := by
  obtain ⟨X, Y, hXY, h0, h1⟩ := joinR_decomp rows k hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · refine ⟨[], Y, ?_⟩
    rw [enc, hXY, h0 rfl]; simp [mBefore]
  · obtain ⟨X', rfl⟩ := h1 hk0
    refine ⟨begL A :: X', Y, ?_⟩
    rw [enc, hXY]; simp [mBefore, show k ≠ 0 by omega]

theorem joinR_cons_eq (r : List (Cell A)) (rs : List (List (Cell A))) :
    ∃ Z, joinR (r :: rs) = rowW r ++ Z := by
  rcases rs with _ | ⟨r', rs⟩
  · exact ⟨[], by simp [joinR]⟩
  · exact ⟨_, rfl⟩

theorem joinR_decomp2 : ∀ (rows : List (List (Cell A))) (k : ℕ) (hk : k + 1 < rows.length),
    ∃ X Y, joinR rows = X ++ (rowW rows[k] ++ sepL A :: rowW rows[k + 1]) ++ Y := by
  intro rows
  induction rows with
  | nil => intro k hk; simp at hk
  | cons r rs ih =>
    intro k hk
    rcases rs with _ | ⟨r', rs⟩
    · simp at hk
    · rcases k with _ | k
      · obtain ⟨Z, hZ⟩ := joinR_cons_eq r' rs
        refine ⟨[], Z, ?_⟩
        simp [joinR, hZ]
      · obtain ⟨X, Y, hXY⟩ := ih k (by simpa using hk)
        refine ⟨rowW r ++ sepL A :: X, Y, ?_⟩
        simp only [joinR] at hXY ⊢
        rw [hXY]
        simp

/-- Two consecutive rows. -/
theorem enc_decomp2 (rows : List (List (Cell A))) (k : ℕ) (hk : k + 1 < rows.length) :
    ∃ X Y, enc rows = X ++ (rowW rows[k] ++ sepL A :: rowW rows[k + 1]) ++ Y := by
  obtain ⟨X, Y, hXY⟩ := joinR_decomp2 rows k hk
  exact ⟨begL A :: X, Y ++ [finL A], by rw [enc, hXY]; simp⟩

/-- A cell inside a row. -/
theorem rowW_decomp (r : List (Cell A)) (i : ℕ) (hi : i < r.length) :
    rowW r = (r.take i).flatMap cellW ++ cellW r[i] ++ (r.drop (i + 1)).flatMap cellW := by
  have e : r = r.take i ++ r[i] :: r.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  unfold rowW
  nth_rewrite 1 [e]
  rw [List.flatMap_append, List.flatMap_cons, List.append_assoc]

/-! ### Building runs of the error automata -/

/-- Rules of the errors `E1`–`E10`, shared by all the atoms `L_j`. -/
def Rule.isF (n : Rule) : Bool := !n.isK && !n.isGs && !n.isGa

theorem applies_of_isF {κ : Kind} (hκ : κ ≠ .K) {n : Rule} (h : n.isF = true) :
    n.applies κ = true := by
  simp only [Rule.isF, Bool.and_eq_true, Bool.not_eq_true'] at h
  cases κ <;> simp_all [Rule.applies]

theorem acc_of_path {κ : Kind} {j : A} {s t : STag} {f : List (LTag × A)}
    (hs : s ∈ inits κ) (ht : t ∈ finals κ)
    (hp : NPath (nfa A κ j) (s, amin A) f (t, amin A)) : f ∈ (nfa A κ j).accepts :=
  accepts_iff.2 ⟨_, ⟨hs, rfl⟩, _, ⟨ht, rfl⟩, hp⟩

/-- The hypothesis: no infix of the word is in every `L_j`. -/
def NoErr (v : List (LTag × A)) : Prop :=
  ∀ f, f <:+: v → f ∈ (nfa A .Ls (amin A)).accepts → (∀ d, WTDig d → f ∈ (nfa A .Ld d).accepts) →
    False

theorem noErr_F {v f : List (LTag × A)} (hno : NoErr v) (hf : f <:+: v)
    (hacc : ∀ κ j, κ ≠ .K → f ∈ (nfa A κ j).accepts) : False :=
  hno f hf (hacc _ _ (by decide)) (fun d _ => hacc _ _ (by decide))

theorem bitsW_split (b : A → Bool) (a : A) :
    bitsW b = ((els A).take (idx a)).map (fun y => (LTag.bit (b y), y)) ++
      (LTag.bit (b a), a) :: ((els A).drop (idx a + 1)).map (fun y => (LTag.bit (b y), y)) := by
  have e : els A = (els A).take (idx a) ++ (els A)[idx a]'(idx_lt a) :: (els A).drop (idx a + 1) := by
    rw [← List.drop_eq_getElem_cons (idx_lt a), List.take_append_drop]
  unfold bitsW
  nth_rewrite 1 [e]
  rw [List.map_append, List.map_cons, els_idx]

theorem bitsW_head (b : A → Bool) :
    bitsW b = (LTag.bit (b (amin A)), amin A) :: ((els A).drop 1).map (fun y => (LTag.bit (b y), y)) := by
  have := bitsW_split b (amin A)
  rwa [idx_amin, List.take_zero, List.map_nil, List.nil_append] at this

/-- A loop on all the bits. -/
theorem loop_bits {κ : Kind} {j : A} {q : STag × A} {L : List (LTag × A)}
    (hL : ∀ ℓ ∈ L, ∃ b, ℓ.1 = .bit b)
    (hloop : ∀ (b : Bool) (y : A), q ∈ (nfa A κ j).step q (.bit b, y)) :
    NPath (nfa A κ j) q L q :=
  NPath.loop fun ℓ hℓ => by
    obtain ⟨b, hb⟩ := hL ℓ hℓ
    obtain ⟨l1, l2⟩ := ℓ
    simp only at hb; subst hb
    exact hloop b l2

/-- A loop on the bits and the tiles. -/
theorem loop_cells {κ : Kind} {j : A} {q : STag × A} {L : List (LTag × A)}
    (hL : ∀ ℓ ∈ L, (∃ b, ℓ.1 = .bit b) ∨ ℓ.1 = .tile)
    (hloopB : ∀ (b : Bool) (y : A), q ∈ (nfa A κ j).step q (.bit b, y))
    (hloopT : ∀ (y : A), q ∈ (nfa A κ j).step q (.tile, y)) :
    NPath (nfa A κ j) q L q :=
  NPath.loop fun ℓ hℓ => by
    obtain ⟨l1, l2⟩ := ℓ
    rcases hL _ hℓ with ⟨b, hb⟩ | hb <;> simp only at hb <;> subst hb
    · exact hloopB b l2
    · exact hloopT l2

theorem bits_mem {b : A → Bool} {L : List A} :
    ∀ ℓ ∈ L.map (fun y => (LTag.bit (b y), y)), ∃ b', ℓ.1 = .bit b' := by
  intro ℓ hℓ
  simp only [List.mem_map] at hℓ
  obtain ⟨y, -, rfl⟩ := hℓ
  exact ⟨_, rfl⟩

theorem bitsW_mem {b : A → Bool} : ∀ ℓ ∈ bitsW b, ∃ b', ℓ.1 = .bit b' := bits_mem

theorem cells_mem {cs : List (Cell A)} :
    ∀ ℓ ∈ cs.flatMap cellW, (∃ b, ℓ.1 = .bit b) ∨ ℓ.1 = .tile := by
  intro ℓ hℓ
  simp only [List.mem_flatMap, cellW, List.mem_append, List.mem_singleton] at hℓ
  obtain ⟨c, -, hc | rfl⟩ := hℓ
  · exact Or.inl (bitsW_mem ℓ hc)
  · exact Or.inr rfl

/-! ### Flags along a list of bits -/

/-- The carry update on a letter. -/
noncomputable def updF (a : A) (f : Bool) (ℓ : LTag × A) : Bool :=
  decide (Upd f a ℓ.2 (match ℓ.1 with | .bit b => b | _ => false))

theorem updF_bit (a y : A) (f bb : Bool) : updF a f (LTag.bit bb, y) = true ↔ Upd f a y bb := by
  unfold updF; exact decide_eq_true_iff

theorem foldl_updF (a : A) (b : A → Bool) (L : List A) (f : Bool) :
    (L.map (fun y => (LTag.bit (b y), y))).foldl (updF a) f = true ↔
      f = true ∧ ∀ y ∈ L, (WTDig y ∧ Pr a y) → b y = true := by
  induction L generalizing f with
  | nil => simp
  | cons y L ih =>
    rw [List.map_cons, List.foldl_cons, ih, updF_bit]
    simp only [Upd, List.mem_cons, forall_eq_or_imp, Dg]
    tauto

/-- The violation flag of rule E9, branch B, on a letter. -/
noncomputable def violF (m : A) (f : Bool) (ℓ : LTag × A) : Bool :=
  decide (f = true ∨ Viol m ℓ.2 (match ℓ.1 with | .bit b => b | _ => false))

theorem violF_bit (m y : A) (f bb : Bool) :
    violF m f (LTag.bit bb, y) = true ↔ f = true ∨ Viol m y bb := by
  unfold violF; exact decide_eq_true_iff

theorem foldl_violF (m : A) (b : A → Bool) (L : List A) (f : Bool) :
    (L.map (fun y => (LTag.bit (b y), y))).foldl (violF m) f = true ↔
      f = true ∨ ∃ y ∈ L, Viol m y (b y) := by
  induction L generalizing f with
  | nil => simp
  | cons y L ih =>
    rw [List.map_cons, List.foldl_cons, ih, violF_bit]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

theorem mem_take_idx {a y : A} (h : y ∈ (els A).take (idx a)) : y ≠ a := by
  rintro rfl
  obtain ⟨m, hm, he⟩ := List.getElem_of_mem h
  simp only [List.length_take] at hm
  rw [List.getElem_take] at he
  have := congrArg idx he
  rw [idx_els] at this
  omega

theorem mem_drop_idx {a y : A} (h : y ∈ (els A).drop (idx a + 1)) : y ≠ a := by
  rintro rfl
  obtain ⟨m, hm, he⟩ := List.getElem_of_mem h
  rw [List.getElem_drop] at he
  have := congrArg idx he
  rw [idx_els] at this
  omega

theorem mem_take_or_drop {a y : A} (hy : y ≠ a) :
    y ∈ (els A).take (idx a) ∨ y ∈ (els A).drop (idx a + 1) := by
  have := mem_els y
  rw [← List.take_append_drop (idx a) (els A), List.drop_eq_getElem_cons (idx_lt a)] at this
  simp only [List.mem_append, List.mem_cons, els_idx] at this
  tauto

/-! ### The properties of an errorless word of `K₀` -/

section Props

variable {rows : List (List (Cell A))} (hok : RowsOk rows) (hno : NoErr (enc rows))
include hok hno

theorem row_ne {k : ℕ} (hk : k < rows.length) : 0 < rows[k].length :=
  List.length_pos_iff.2 (hok.2 _ (List.getElem_mem hk)).1

theorem cell_ok {k i : ℕ} (hk : k < rows.length) (hi : i < rows[k].length) : CellOk rows[k][i] :=
  (hok.2 _ (List.getElem_mem hk)).2 _ (List.getElem_mem hi)

omit hok hno in
theorem mkBefore_step {κ : Kind} (hκ : κ ≠ .K) {j : A} (k : ℕ) {s t : STag}
    (hbeg : Rule.tags .e1beg = (s, .beg, t) ∨ Rule.tags .e6beg = (s, .beg, t) ∨
      Rule.tags .e10beg = (s, .beg, t))
    (hsep : Rule.tags .e1sep = (s, .sep, t) ∨ Rule.tags .e6sep = (s, .sep, t) ∨
      Rule.tags .e10sep = (s, .sep, t)) :
    (t, amin A) ∈ (nfa A κ j).step (s, amin A) (mBefore k) := by
  unfold mBefore
  split_ifs
  · rcases hbeg with h | h | h
    · exact mkStep .e1beg (applies_of_isF hκ rfl) h (okS_amin _) (okL_amin _) (okS_amin _) trivial
    · exact mkStep .e6beg (applies_of_isF hκ rfl) h (okS_amin _) (okL_amin _) (okS_amin _) trivial
    · exact mkStep .e10beg (applies_of_isF hκ rfl) h (okS_amin _) (okL_amin _) (okS_amin _) trivial
  · rcases hsep with h | h | h
    · exact mkStep .e1sep (applies_of_isF hκ rfl) h (okS_amin _) (okL_amin _) (okS_amin _) trivial
    · exact mkStep .e6sep (applies_of_isF hκ rfl) h (okS_amin _) (okL_amin _) (okS_amin _) trivial
    · exact mkStep .e10sep (applies_of_isF hκ rfl) h (okS_amin _) (okL_amin _) (okS_amin _) trivial

/-- **E1**: every row starts at address `0`. -/
theorem rowStart_zero {k : ℕ} (hk : k < rows.length) (a : A) :
    (rows[k][0]'(row_ne hok hno hk)).1 a = false := by
  by_contra hc
  simp only [Bool.not_eq_false] at hc
  set c := rows[k][0]'(row_ne hok hno hk)
  let f : List (LTag × A) := mBefore k :: (((els A).take (idx a)).map (fun y => (LTag.bit (c.1 y), y)) ++
    [(LTag.bit true, a)])
  apply noErr_F hno (f := f)
  · obtain ⟨X, Y, hXY⟩ := enc_decomp rows k hk
    rw [hXY, rowW_decomp _ 0 (row_ne hok hno hk)]
    refine ⟨X, ((els A).drop (idx a + 1)).map (fun y => (LTag.bit (c.1 y), y)) ++
      (.tile, c.2) :: ((rows[k].drop 1).flatMap cellW ++ mAfter rows.length k :: Y), ?_⟩
    simp only [f, cellW, List.take_zero, List.flatMap_nil, List.nil_append, zero_add]
    rw [bitsW_split c.1 a, hc]
    simp; rfl
  · intro κ j hκ
    refine acc_of_path (s := .e1i) (t := .e1f) (by cases κ <;> simp_all [inits])
      (by cases κ <;> simp_all [finals]) ?_
    refine .cons (mkBefore_step hκ k (Or.inl rfl) (Or.inl rfl)) ?_
    refine (loop_bits bits_mem fun b y => ?_).snoc ?_
    · exact mkStep (.e1loop b) (applies_of_isF hκ rfl) rfl (okS_amin _) (Or.inl rfl) (okS_amin _)
        trivial
    · exact mkStep .e1hit (applies_of_isF hκ rfl) rfl (okS_amin _) (Or.inl rfl) (okS_amin _) trivial

theorem rowW_last {k : ℕ} (hk : k < rows.length) :
    rowW rows[k] = (rows[k].take (rows[k].length - 1)).flatMap cellW ++
      cellW (rows[k][rows[k].length - 1]'(by have := row_ne hok hno hk; omega)) := by
  have h0 := row_ne hok hno hk
  rw [rowW_decomp _ (rows[k].length - 1) (by omega),
    List.drop_eq_nil_of_le (by omega : rows[k].length ≤ rows[k].length - 1 + 1)]
  simp

theorem rowW_pair {k i : ℕ} (hk : k < rows.length) (hi : i + 1 < rows[k].length) :
    ∃ X Y, rowW rows[k] = X ++ (cellW rows[k][i] ++ cellW rows[k][i + 1]) ++ Y := by
  rw [rowW_decomp _ i (by omega), List.drop_eq_getElem_cons hi, List.flatMap_cons]
  exact ⟨(rows[k].take i).flatMap cellW, (rows[k].drop (i + 1 + 1)).flatMap cellW, by simp⟩

/-- **E2**: every row ends at the full address. -/
theorem rowEnd_full {k : ℕ} (hk : k < rows.length) (a : A) (ha : WTDig a) :
    (rows[k][rows[k].length - 1]'(by have := row_ne hok hno hk; omega)).1 a = true := by
  by_contra hc
  simp only [Bool.not_eq_true] at hc
  set c := rows[k][rows[k].length - 1]'(by have := row_ne hok hno hk; omega)
  let f : List (LTag × A) := (LTag.bit false, a) ::
    (((els A).drop (idx a + 1)).map (fun y => (LTag.bit (c.1 y), y)) ++
      [(LTag.tile, c.2), mAfter rows.length k])
  apply noErr_F hno (f := f)
  · obtain ⟨X, Y, hXY⟩ := enc_decomp rows k hk
    rw [hXY, rowW_last hok hno hk]
    refine ⟨X ++ mBefore k :: ((rows[k].take (rows[k].length - 1)).flatMap cellW ++
      ((els A).take (idx a)).map (fun y => (LTag.bit (c.1 y), y))), Y, ?_⟩
    simp only [f, cellW]
    rw [bitsW_split c.1 a, hc]
    simp; rfl
  · intro κ j hκ
    refine acc_of_path (s := .e2i) (t := .e2f) (by cases κ <;> simp_all [inits])
      (by cases κ <;> simp_all [finals]) ?_
    refine .cons (mkStep .e2start (applies_of_isF hκ rfl) rfl (okS_amin _) (Or.inl rfl)
      (okS_amin _) ha) ?_
    refine (loop_bits bits_mem fun b y => ?_).append ?_
    · exact mkStep (.e2loop b) (applies_of_isF hκ rfl) rfl (okS_amin _) (Or.inl rfl) (okS_amin _)
        trivial
    · refine .cons (mkStep .e2tile (applies_of_isF hκ rfl) rfl (okS_amin _) (Or.inl rfl)
        (okS_amin _) trivial) (.cons ?_ (.nil _))
      unfold mAfter
      split_ifs
      · exact mkStep .e2sep (applies_of_isF hκ rfl) rfl (okS_amin _) (okL_amin _) (okS_amin _)
          trivial
      · exact mkStep .e2fin (applies_of_isF hκ rfl) rfl (okS_amin _) (okL_amin _) (okS_amin _)
          trivial

/-- **E3**: the full address only at the end of a row. -/
theorem not_full_inner {k i : ℕ} (hk : k < rows.length) (hi : i + 1 < rows[k].length) :
    ¬ ∀ a, WTDig a → rows[k][i].1 a = true := by
  intro hfull
  set c := rows[k][i]
  set c' := rows[k][i + 1]
  have hcok := cell_ok hok hno hk (i := i) (by omega)
  have hiff : ∀ y, (c.1 y = true ↔ WTDig y) := fun y => ⟨hcok.1 y, hfull y⟩
  let f : List (LTag × A) := cellW c ++ [(LTag.bit (c'.1 (amin A)), amin A)]
  apply noErr_F hno (f := f)
  · obtain ⟨X, Y, hXY⟩ := enc_decomp rows k hk
    obtain ⟨X1, Y1, h1⟩ := rowW_pair hok hno hk hi
    rw [hXY, h1]
    refine ⟨X ++ mBefore k :: X1, ((els A).drop 1).map (fun y => (LTag.bit (c'.1 y), y)) ++
      (.tile, c'.2) :: (Y1 ++ mAfter rows.length k :: Y), ?_⟩
    simp only [f]
    rw [show cellW c' = bitsW c'.1 ++ [(LTag.tile, c'.2)] from rfl, bitsW_head c'.1]
    simp; rfl
  · intro κ j hκ
    refine acc_of_path (s := .e3i) (t := .e3f) (by cases κ <;> simp_all [inits])
      (by cases κ <;> simp_all [finals]) ?_
    have hf : f = (LTag.bit (c.1 (amin A)), amin A) ::
        (((els A).drop 1).map (fun y => (LTag.bit (c.1 y), y)) ++
          [(LTag.tile, c.2), (LTag.bit (c'.1 (amin A)), amin A)]) := by
      simp [f, cellW, bitsW_head c.1]
    rw [hf]
    refine .cons (mkStep (.e3start _) (applies_of_isF hκ rfl) rfl (okS_amin _) (Or.inl rfl)
      (okS_amin _) ⟨rfl, hiff _⟩) ((NPath.loop fun ℓ hℓ => ?_).append ?_)
    · simp only [List.mem_map] at hℓ
      obtain ⟨y, -, rfl⟩ := hℓ
      exact mkStep (.e3loop _) (applies_of_isF hκ rfl) rfl (okS_amin _) (Or.inl rfl) (okS_amin _)
        (hiff y)
    · exact .cons (mkStep .e3tile (applies_of_isF hκ rfl) rfl (okS_amin _) (Or.inl rfl)
        (okS_amin _) trivial) (.cons (mkStep (.e3next _) (applies_of_isF hκ rfl) rfl (okS_amin _)
        (Or.inl rfl) (okS_amin _) trivial) (.nil _))

/-- **E5**: horizontal neighbors are compatible. -/
theorem horiz_ok {k i : ℕ} (hk : k < rows.length) (hi : i + 1 < rows[k].length) :
    WTHoriz rows[k][i].2 rows[k][i + 1].2 := by
  by_contra hc
  let f : List (LTag × A) := (LTag.tile, rows[k][i].2) ::
    (bitsW rows[k][i + 1].1 ++ [(LTag.tile, rows[k][i + 1].2)])
  apply noErr_F hno (f := f)
  · obtain ⟨X, Y, hXY⟩ := enc_decomp rows k hk
    obtain ⟨X1, Y1, h1⟩ := rowW_pair hok hno hk hi
    rw [hXY, h1]
    exact ⟨X ++ mBefore k :: (X1 ++ bitsW rows[k][i].1), Y1 ++ mAfter rows.length k :: Y,
      by simp [f, cellW]⟩
  · intro κ j hκ
    refine acc_of_path (s := .e5i) (t := .e5f) (by cases κ <;> simp_all [inits])
      (by cases κ <;> simp_all [finals]) ?_
    refine .cons (r := (.e5h, rows[k][i].2)) (mkStep .e5start (applies_of_isF hκ rfl) rfl
      (okS_amin _) (Or.inl rfl) (Or.inl rfl) rfl) ((loop_bits bitsW_mem fun b y => ?_).snoc ?_)
    · exact mkStep (.e5loop b) (applies_of_isF hκ rfl) rfl (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        rfl
    · exact mkStep .e5hit (applies_of_isF hκ rfl) rfl (Or.inl rfl) (Or.inl rfl) (okS_amin _) hc

/-- **E6**: the first cell of a row carries a left-edge tile. -/
theorem edgeL_ok {k : ℕ} (hk : k < rows.length) : WTEdgeL (rows[k][0]'(row_ne hok hno hk)).2 := by
  by_contra hc
  let f : List (LTag × A) := mBefore k :: cellW (rows[k][0]'(row_ne hok hno hk))
  apply noErr_F hno (f := f)
  · obtain ⟨X, Y, hXY⟩ := enc_decomp rows k hk
    rw [hXY, rowW_decomp _ 0 (row_ne hok hno hk)]
    exact ⟨X, (rows[k].drop 1).flatMap cellW ++ mAfter rows.length k :: Y, by simp [f]⟩
  · intro κ j hκ
    refine acc_of_path (s := .e6i) (t := .e6f) (by cases κ <;> simp_all [inits])
      (by cases κ <;> simp_all [finals]) ?_
    refine .cons (mkBefore_step hκ k (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)))
      ((loop_bits bitsW_mem fun b y => ?_).snoc ?_)
    · exact mkStep (.e6loop b) (applies_of_isF hκ rfl) rfl (okS_amin _) (Or.inl rfl)
        (okS_amin _) trivial
    · exact mkStep .e6hit (applies_of_isF hκ rfl) rfl (okS_amin _) (Or.inl rfl) (okS_amin _) hc

/-- **E7**: the last cell of a row carries a right-edge tile. -/
theorem edgeR_ok {k : ℕ} (hk : k < rows.length) :
    WTEdgeR (rows[k][rows[k].length - 1]'(by have := row_ne hok hno hk; omega)).2 := by
  by_contra hc
  set c := rows[k][rows[k].length - 1]'(by have := row_ne hok hno hk; omega)
  let f : List (LTag × A) := [(LTag.tile, c.2), mAfter rows.length k]
  apply noErr_F hno (f := f)
  · obtain ⟨X, Y, hXY⟩ := enc_decomp rows k hk
    rw [hXY, rowW_last hok hno hk]
    refine ⟨X ++ mBefore k :: ((rows[k].take (rows[k].length - 1)).flatMap cellW ++ bitsW c.1),
      Y, ?_⟩
    simp [f, cellW]; rfl
  · intro κ j hκ
    refine acc_of_path (s := .e7i) (t := .e7f) (by cases κ <;> simp_all [inits])
      (by cases κ <;> simp_all [finals]) ?_
    refine .cons (mkStep .e7start (applies_of_isF hκ rfl) rfl (okS_amin _) (Or.inl rfl)
      (okS_amin _) hc) (.cons ?_ (.nil _))
    unfold mAfter
    split_ifs
    · exact mkStep .e7sep (applies_of_isF hκ rfl) rfl (okS_amin _) (okL_amin _) (okS_amin _) trivial
    · exact mkStep .e7fin (applies_of_isF hκ rfl) rfl (okS_amin _) (okL_amin _) (okS_amin _) trivial

/-- **E8**: the corner carries a start tile. -/
theorem start_ok (h0 : 0 < rows.length) : WTStart (rows[0][0]'(row_ne hok hno h0)).2 := by
  by_contra hc
  let f : List (LTag × A) := begL A :: cellW (rows[0][0]'(row_ne hok hno h0))
  apply noErr_F hno (f := f)
  · obtain ⟨X, Y, hXY⟩ := enc_decomp rows 0 h0
    rw [hXY, rowW_decomp _ 0 (row_ne hok hno h0)]
    exact ⟨X, (rows[0].drop 1).flatMap cellW ++ mAfter rows.length 0 :: Y, by simp [f, mBefore]⟩
  · intro κ j hκ
    refine acc_of_path (s := .e8i) (t := .e8f) (by cases κ <;> simp_all [inits])
      (by cases κ <;> simp_all [finals]) ?_
    refine .cons (mkStep .e8beg (applies_of_isF hκ rfl) rfl (okS_amin _) (okL_amin _)
      (okS_amin _) trivial) ((loop_bits bitsW_mem fun b y => ?_).snoc ?_)
    · exact mkStep (.e8loop b) (applies_of_isF hκ rfl) rfl (okS_amin _) (Or.inl rfl)
        (okS_amin _) trivial
    · exact mkStep .e8hit (applies_of_isF hκ rfl) rfl (okS_amin _) (Or.inl rfl) (okS_amin _) hc

omit hok hno in
theorem mem_rowW {r : List (Cell A)} {ℓ : LTag × A} (hℓ : ℓ ∈ rowW r) :
    (∃ b, ℓ.1 = .bit b) ∨ ∃ c ∈ r, ℓ = (.tile, c.2) := by
  simp only [rowW, List.mem_flatMap, cellW, List.mem_append, List.mem_singleton] at hℓ
  obtain ⟨c, hc, hℓ | rfl⟩ := hℓ
  · exact Or.inl (bitsW_mem ℓ hℓ)
  · exact Or.inr ⟨c, hc, rfl⟩

/-- **E10**: the last row has an accepting tile. -/
theorem acc_ok (h0 : 0 < rows.length) :
    ∃ c ∈ rows[rows.length - 1]'(by omega), WTAcc c.2 := by
  by_contra hc
  simp only [not_exists, not_and] at hc
  have hk : rows.length - 1 < rows.length := by omega
  let f : List (LTag × A) := mBefore (rows.length - 1) :: (rowW rows[rows.length - 1] ++ [finL A])
  apply noErr_F hno (f := f)
  · obtain ⟨X, Y, hXY⟩ := enc_decomp rows (rows.length - 1) hk
    rw [hXY]
    refine ⟨X, Y, ?_⟩
    simp [f, mAfter, show ¬ (rows.length - 1 + 1 < rows.length) by omega]
  · intro κ j hκ
    refine acc_of_path (s := .e10i) (t := .e10f) (by cases κ <;> simp_all [inits])
      (by cases κ <;> simp_all [finals]) ?_
    refine .cons (mkBefore_step hκ _ (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)))
      ((NPath.loop fun ℓ hℓ => ?_).snoc ?_)
    · rcases mem_rowW hℓ with ⟨b, hb⟩ | ⟨c, hc', rfl⟩
      · obtain ⟨l1, l2⟩ := ℓ
        simp only at hb; subst hb
        exact mkStep (.e10loopB b) (applies_of_isF hκ rfl) rfl (okS_amin _) (Or.inl rfl)
          (okS_amin _) trivial
      · exact mkStep .e10loopT (applies_of_isF hκ rfl) rfl (okS_amin _) (Or.inl rfl)
          (okS_amin _) (hc c hc')
    · exact mkStep .e10fin (applies_of_isF hκ rfl) rfl (okS_amin _) (okL_amin _) (okS_amin _) trivial

/-- **E4**: consecutive cells of a row have consecutive addresses. -/
theorem inc_ok {k i : ℕ} (hk : k < rows.length) (hi : i + 1 < rows[k].length) (a : A) :
    rows[k][i + 1].1 a = true ↔ IncOf (fun x => rows[k][i].1 x = true) a := by
  set c := rows[k][i]
  set c' := rows[k][i + 1]
  have hcok' : CellOk c' := cell_ok hok hno hk hi
  by_cases ha : WTDig a
  swap
  · exact iff_of_false (fun h => ha (hcok'.1 a h)) (fun h => ha h.1)
  by_contra hne
  let e : Bool := decide (IncOf (fun x => c.1 x = true) a)
  have he' : c'.1 a = !e := by
    simp only [e]
    by_cases h1 : IncOf (fun x => c.1 x = true) a <;> simp_all
  let f : List (LTag × A) := cellW c ++
    (((els A).take (idx a)).map (fun y => (LTag.bit (c'.1 y), y)) ++ [(LTag.bit (c'.1 a), a)])
  apply noErr_F hno (f := f)
  · obtain ⟨X, Y, hXY⟩ := enc_decomp rows k hk
    obtain ⟨X1, Y1, h1⟩ := rowW_pair hok hno hk hi
    rw [hXY, h1]
    refine ⟨X ++ mBefore k :: X1, ((els A).drop (idx a + 1)).map (fun y => (LTag.bit (c'.1 y), y)) ++
      (.tile, c'.2) :: (Y1 ++ mAfter rows.length k :: Y), ?_⟩
    simp only [f]
    rw [show cellW c' = bitsW c'.1 ++ [(LTag.tile, c'.2)] from rfl, bitsW_split c'.1 a]
    simp; rfl
  · intro κ j hκ
    refine acc_of_path (s := .e4i) (t := .e4f) (by cases κ <;> simp_all [inits])
      (by cases κ <;> simp_all [finals]) ?_
    -- the flag after the bits of `c` other than `a`
    let P := (els A).take (idx a)
    let Q := (els A).drop (idx a + 1)
    let bl : A → LTag × A := fun y => (LTag.bit (c.1 y), y)
    have hpost : ∀ (fl : Bool), NPath (nfa A κ j) (.e4post (c.1 a) fl, a) (Q.map bl)
        (.e4post (c.1 a) ((Q.map bl).foldl (updF a) fl), a) :=
      fun fl => NPath.fold (fun x => ((STag.e4post (c.1 a) x, a) : STag × A)) (updF a)
        fun x ℓ hℓ => by
          simp only [List.mem_map] at hℓ
          obtain ⟨y, -, rfl⟩ := hℓ
          exact mkStep (.e4post _ x _ _) (applies_of_isF hκ rfl) rfl (Or.inl rfl) (Or.inl rfl)
            (Or.inl rfl) ⟨rfl, by simp only [updF, bl]; exact decide_eq_true_iff⟩
    -- the run on `c` reaches `e4post (c a) F` with `F` the carry
    have hc_run : ∃ F : Bool, (F = true ↔ Carry (fun x => c.1 x = true) a) ∧
        NPath (nfa A κ j) (.e4i, amin A) (bitsW c.1) (.e4post (c.1 a) F, a) := by
      rcases Nat.eq_zero_or_pos (idx a) with h0 | h0
      · have hae : a = amin A := (eq_amin_iff a).2 h0
        refine ⟨(Q.map bl).foldl (updF a) true, ?_, ?_⟩
        · rw [foldl_updF]
          simp only [true_and, Carry]
          constructor
          · intro h y hy hpr
            exact h y ((mem_take_or_drop (fun (he : y = a) => pr_irrefl a (he ▸ hpr))).resolve_left
              (by simp [h0])) ⟨hy, hpr⟩
          · intro h y _ ⟨hy, hpr⟩; exact h y hy hpr
        · rw [bitsW_split c.1 a, show (els A).take (idx a) = [] by simp [h0], List.map_nil,
            List.nil_append]
          exact .cons (mkStep (.e4sPost _) (applies_of_isF hκ rfl) rfl (okS_amin _) (Or.inl rfl)
            (Or.inl rfl) ⟨hae, rfl, ha⟩) (hpost true)
      · obtain ⟨P', hP'⟩ : ∃ P', P = amin A :: P' := by
          refine ⟨((els A).drop 1).take (idx a - 1), ?_⟩
          have e0 : els A = (els A)[0]'els_pos :: (els A).drop 1 := by
            rw [← List.drop_eq_getElem_cons els_pos, List.drop_zero]
          obtain ⟨m, hm⟩ : ∃ m, idx a = m + 1 := ⟨idx a - 1, by omega⟩
          show (els A).take (idx a) = _
          rw [hm, Nat.add_sub_cancel]
          nth_rewrite 1 [e0]
          rw [List.take_succ_cons, els_zero]
        have hamin : amin A ≠ a := fun he => by rw [← he, idx_amin] at h0; omega
        let f1 : Bool := updF a true (bl (amin A))
        have hpre : NPath (nfa A κ j) (.e4pre f1, a) (P'.map bl)
            (.e4pre ((P'.map bl).foldl (updF a) f1), a) :=
          NPath.fold (fun x => ((STag.e4pre x, a) : STag × A)) (updF a) fun x ℓ hℓ => by
            simp only [List.mem_map] at hℓ
            obtain ⟨y, hy, rfl⟩ := hℓ
            have hya : y ≠ a := mem_take_idx (a := a) (by
              show y ∈ P; rw [hP']; exact List.mem_cons_of_mem _ hy)
            exact mkStep (.e4pre x _ _) (applies_of_isF hκ rfl) rfl (Or.inl rfl) (Or.inl rfl)
              (Or.inl rfl) ⟨rfl, hya, by simp only [updF, bl]; exact decide_eq_true_iff⟩
        let F2 := (P'.map bl).foldl (updF a) f1
        refine ⟨(Q.map bl).foldl (updF a) F2, ?_, ?_⟩
        · rw [foldl_updF]
          simp only [F2]
          have hF2 : (P'.map bl).foldl (updF a) f1 = true ↔
              ∀ y ∈ P, (WTDig y ∧ Pr a y) → c.1 y = true := by
            have := foldl_updF a c.1 (amin A :: P') true
            simp only [List.map_cons, List.foldl_cons] at this
            rw [hP']; exact this.trans (by simp)
          rw [hF2]
          simp only [Carry]
          constructor
          · rintro ⟨h1, h2⟩ y hy hpr
            rcases mem_take_or_drop (a := a) (fun (he : y = a) => pr_irrefl a (he ▸ hpr)) with
              hm | hm
            · exact h1 y hm ⟨hy, hpr⟩
            · exact h2 y hm ⟨hy, hpr⟩
          · intro h
            exact ⟨fun y _ ⟨hy, hpr⟩ => h y hy hpr, fun y _ ⟨hy, hpr⟩ => h y hy hpr⟩
        · rw [bitsW_split c.1 a]
          change NPath _ _ (P.map bl ++ bl a :: Q.map bl) _
          rw [hP', List.map_cons, List.cons_append]
          refine .cons (mkStep (.e4sPre _ _) (applies_of_isF hκ rfl) rfl (okS_amin _) (Or.inl rfl)
            (Or.inl rfl) ⟨rfl, hamin, ha, by simp [f1, updF, bl]⟩) (hpre.append (.cons ?_ (hpost F2)))
          exact mkStep (.e4toPost _ _) (applies_of_isF hκ rfl) rfl (Or.inl rfl) (Or.inl rfl)
            (Or.inl rfl) ⟨rfl, rfl⟩
    obtain ⟨F, hF, hrun⟩ := hc_run
    have hxor : xor (c.1 a) F = e := by
      simp only [e, IncOf, ha, true_and]
      cases hca : c.1 a <;> cases F <;> simp_all
    simp only [f, cellW, List.append_assoc]
    refine hrun.append (.cons (r := (.e4nxt e, a)) ?_ ?_)
    · rw [← hxor]
      exact mkStep (.e4tile _ _) (applies_of_isF hκ rfl) rfl (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        rfl
    · refine (NPath.loop fun ℓ hℓ => ?_).snoc ?_
      · simp only [List.mem_map] at hℓ
        obtain ⟨y, hy, rfl⟩ := hℓ
        exact mkStep (.e4nxt _ _) (applies_of_isF hκ rfl) rfl (Or.inl rfl) (Or.inl rfl)
          (Or.inl rfl) ⟨rfl, mem_take_idx hy⟩
      · rw [he']
        exact mkStep (.e4hit _) (applies_of_isF hκ rfl) rfl (Or.inl rfl) (Or.inl rfl)
          (okS_amin _) rfl

/-- **G**: vertical neighbors with the same address are compatible. -/
theorem vert_ok {k i : ℕ} (hk : k + 1 < rows.length) (hi : i < rows[k].length)
    (hi' : i < rows[k + 1].length) (heq : ∀ a, rows[k][i].1 a = rows[k + 1][i].1 a) :
    WTVert rows[k][i].2 rows[k + 1][i].2 := by
  by_contra hv
  set c := rows[k][i]
  set c' := rows[k + 1][i]
  let mid : List (LTag × A) := (rows[k].drop (i + 1)).flatMap cellW ++ sepL A ::
    (rows[k + 1].take i).flatMap cellW
  let f : List (LTag × A) := cellW c ++ (mid ++ cellW c')
  have hmid : ∀ ℓ ∈ (rows[k].drop (i + 1)).flatMap cellW, (∃ b, ℓ.1 = .bit b) ∨ ℓ.1 = .tile :=
    cells_mem
  have hmid' : ∀ ℓ ∈ (rows[k + 1].take i).flatMap cellW, (∃ b, ℓ.1 = .bit b) ∨ ℓ.1 = .tile :=
    cells_mem
  apply hno f
  · obtain ⟨X, Y, hXY⟩ := enc_decomp2 rows k hk
    rw [hXY, rowW_decomp _ i hi, rowW_decomp _ i hi']
    exact ⟨X ++ (rows[k].take i).flatMap cellW, (rows[k + 1].drop (i + 1)).flatMap cellW ++ Y,
      by simp [f, mid]; rfl⟩
  · -- `G_*`
    refine acc_of_path (s := .gs0) (t := .gs4) (by simp [inits]) (by simp [finals]) ?_
    have happ : ∀ n : Rule, n.isK = false → n.isGa = false → n.applies .Ls = true := by
      intro n h1 h2; simp [Rule.applies, h1, h2]
    simp only [f, mid, cellW]
    rw [bitsW_head c.1]
    simp only [List.cons_append, List.append_assoc]
    refine .cons (mkStep (.gsStart _) (happ _ rfl rfl) rfl (okS_amin _) (Or.inl rfl) (okS_amin _)
      rfl) ((loop_bits bits_mem fun b y => ?_).append (.cons (r := (.gs2, c.2)) ?_ ?_))
    · exact mkStep (.gs1loop b) (happ _ rfl rfl) rfl (okS_amin _) (Or.inl rfl) (okS_amin _) trivial
    · exact mkStep .gs1tile (happ _ rfl rfl) rfl (okS_amin _) (Or.inl rfl) (Or.inl rfl) rfl
    refine (loop_cells hmid (fun b y => ?_) (fun y => ?_)).append (.cons (r := (.gs3, c.2)) ?_ ?_)
    · exact mkStep (.gs2loopB b) (happ _ rfl rfl) rfl (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) rfl
    · exact mkStep .gs2loopT (happ _ rfl rfl) rfl (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) rfl
    · exact mkStep .gs2sep (happ _ rfl rfl) rfl (Or.inl rfl) (okL_amin _) (Or.inl rfl) rfl
    refine (loop_cells hmid' (fun b y => ?_) (fun y => ?_)).append
      ((loop_bits bitsW_mem fun b y => ?_).snoc ?_)
    · exact mkStep (.gs3loopB b) (happ _ rfl rfl) rfl (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) rfl
    · exact mkStep .gs3loopT (happ _ rfl rfl) rfl (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) rfl
    · exact mkStep (.gs3loopB b) (happ _ rfl rfl) rfl (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) rfl
    · exact mkStep .gsHit (happ _ rfl rfl) rfl (Or.inl rfl) (Or.inl rfl) (okS_amin _) hv
  · -- `G_d`
    intro d hd
    refine acc_of_path (s := .ga0) (t := .ga5) (by simp [inits]) (by simp [finals]) ?_
    have happ : ∀ n : Rule, n.isK = false → n.isGs = false → n.applies .Ld = true := by
      intro n h1 h2; simp [Rule.applies, h1, h2]
    simp only [f, mid, cellW]
    rw [bitsW_split c.1 d, bitsW_split c'.1 d]
    simp only [List.cons_append, List.append_assoc]
    refine (loop_bits bits_mem fun b y => ?_).append (.cons (r := (.ga1 (c.1 d), amin A)) ?_
      ((loop_bits bits_mem fun b y => ?_).append (.cons (r := (.ga2 (c.1 d), amin A)) ?_ ?_)))
    · exact mkStep (.ga0loop b) (happ _ rfl rfl) rfl (okS_amin _) (Or.inl rfl) (okS_amin _) trivial
    · exact mkStep (.ga0hit _) (happ _ rfl rfl) rfl (okS_amin _) (Or.inl rfl) (okS_amin _) rfl
    · exact mkStep (.ga1loop _ b) (happ _ rfl rfl) rfl (okS_amin _) (Or.inl rfl) (okS_amin _)
        trivial
    · exact mkStep (.ga1tile _) (happ _ rfl rfl) rfl (okS_amin _) (Or.inl rfl) (okS_amin _) trivial
    refine (loop_cells hmid (fun b y => ?_) (fun y => ?_)).append
      (.cons (r := (.ga3 (c.1 d), amin A)) ?_ ?_)
    · exact mkStep (.ga2loopB _ b) (happ _ rfl rfl) rfl (okS_amin _) (Or.inl rfl) (okS_amin _)
        trivial
    · exact mkStep (.ga2loopT _) (happ _ rfl rfl) rfl (okS_amin _) (Or.inl rfl) (okS_amin _) trivial
    · exact mkStep (.ga2sep _) (happ _ rfl rfl) rfl (okS_amin _) (okL_amin _) (okS_amin _) trivial
    refine (loop_cells hmid' (fun b y => ?_) (fun y => ?_)).append
      ((loop_bits bits_mem fun b y => ?_).append (.cons (r := (.ga4, amin A)) ?_
        ((loop_bits bits_mem fun b y => ?_).snoc ?_)))
    · exact mkStep (.ga3loopB _ b) (happ _ rfl rfl) rfl (okS_amin _) (Or.inl rfl) (okS_amin _)
        trivial
    · exact mkStep (.ga3loopT _) (happ _ rfl rfl) rfl (okS_amin _) (Or.inl rfl) (okS_amin _) trivial
    · exact mkStep (.ga3loopB _ b) (happ _ rfl rfl) rfl (okS_amin _) (Or.inl rfl) (okS_amin _)
        trivial
    · rw [← heq d]
      exact mkStep (.ga3hit _) (happ _ rfl rfl) rfl (okS_amin _) (Or.inl rfl) (okS_amin _) rfl
    · exact mkStep (.ga4loop b) (happ _ rfl rfl) rfl (okS_amin _) (Or.inl rfl) (okS_amin _) trivial
    · exact mkStep .ga4tile (happ _ rfl rfl) rfl (okS_amin _) (Or.inl rfl) (okS_amin _) trivial

/-- **E9**: the bottom row is as described. -/
theorem first_ok (hlin : IsLinOrd (WTLe (A := A))) (h0 : 0 < rows.length) {i : ℕ}
    (hi : i < rows[0].length) (hne : ∃ x, rows[0][i].1 x = true) :
    (wideTileData A).FirstTile (Sum.inl (fun x => rows[0][i].1 x = true))
      (Sum.inr rows[0][i].2) := by
  set c := rows[0][i]
  obtain ⟨m, hm, hmax⟩ := exists_greatest hlin hne
  simp only [TileData.FirstTile, wideTileData, wtpFirst, wpMark]
  by_contra hft
  let pre := (rows[0].take i).flatMap cellW
  let f : List (LTag × A) := begL A :: (pre ++ cellW c)
  have hinf : f <:+: enc rows := by
    obtain ⟨X, Y, hXY⟩ := enc_decomp rows 0 h0
    rw [hXY, rowW_decomp _ i hi]
    exact ⟨X, (rows[0].drop (i + 1)).flatMap cellW ++ mAfter rows.length 0 :: Y,
      by simp [f, pre, mBefore]; rfl⟩
  have hpre : ∀ κ (j : A), κ ≠ .K → NPath (nfa A κ j) (.e9i, amin A) (begL A :: pre)
      (.e9p, amin A) := by
    intro κ j hκ
    refine .cons (mkStep .e9beg (applies_of_isF hκ rfl) rfl (okS_amin _) (okL_amin _)
      (okS_amin _) trivial) (loop_cells cells_mem (fun b y => ?_) (fun y => ?_))
    · exact mkStep (.e9loopB b) (applies_of_isF hκ rfl) rfl (okS_amin _) (Or.inl rfl)
        (okS_amin _) trivial
    · exact mkStep .e9loopT (applies_of_isF hκ rfl) rfl (okS_amin _) (Or.inl rfl) (okS_amin _)
        trivial
  have hf : f = (begL A :: pre) ++ (LTag.bit (c.1 (amin A)), amin A) ::
      (((els A).drop 1).map (fun y => (LTag.bit (c.1 y), y)) ++ [(LTag.tile, c.2)]) := by
    simp [f, cellW, bitsW_head c.1]
  by_cases hseg : WTHasFirst m ∧ ∀ y, c.1 y = true ↔ (WTLe y m ∧ WTHasFirst y)
  · -- branch A
    have hnf : ¬ WTFirst m c.2 := fun hf' => hft (Or.inl ⟨m, hseg.2, hf'⟩)
    apply noErr_F hno hinf
    intro κ j hκ
    refine acc_of_path (s := .e9i) (t := .e9f) (by cases κ <;> simp_all [inits])
      (by cases κ <;> simp_all [finals]) ?_
    rw [hf]
    refine (hpre κ j hκ).append (.cons (r := (.e9a, m)) ?_ ((NPath.loop fun ℓ hℓ => ?_).snoc ?_))
    · exact mkStep (.e9aStart _) (applies_of_isF hκ rfl) rfl (okS_amin _) (Or.inl rfl) (Or.inl rfl)
        ⟨rfl, hseg.1, hseg.2 _⟩
    · simp only [List.mem_map] at hℓ
      obtain ⟨y, -, rfl⟩ := hℓ
      exact mkStep (.e9aLoop _) (applies_of_isF hκ rfl) rfl (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        ⟨rfl, hseg.2 y⟩
    · exact mkStep .e9aHit (applies_of_isF hκ rfl) rfl (Or.inl rfl) (Or.inl rfl) (okS_amin _) hnf
  · -- branch B
    have hseg' : ∀ x, WMFileSeg WTLe WTHasFirst (fun x => c.1 x = true) x → WTHasFirst x →
        x = m := by
      intro x hx hHx
      have hxs : c.1 x = true := (hx x).2 ⟨hlin.1 x, hHx⟩
      exact hlin.2.2.1 _ _ (hmax x hxs) ((hx m).1 hm).1
    have hnb : ¬ WTBase c.2 := by
      intro hb
      refine hft (Or.inr ⟨fun u hu => ?_, hb⟩)
      rcases u with u | u
      · exact hu
      · obtain ⟨x, hx, hfx⟩ := hu
        have := hseg' x hx ⟨_, hfx⟩
        subst this
        exact hseg ⟨⟨_, hfx⟩, hx⟩
    have hok : ∀ y, OkB m y (c.1 y) := by
      intro y
      refine ⟨fun he => he ▸ hm, fun hpr => ?_⟩
      by_contra hc
      simp only [Bool.not_eq_false] at hc
      exact hpr.2 (hmax y hc)
    have hviol : ∃ y, Viol m y (c.1 y) := by
      by_cases hHm : WTHasFirst m
      · have : ¬ ∀ y, c.1 y = true ↔ (WTLe y m ∧ WTHasFirst y) := fun h => hseg ⟨hHm, h⟩
        simp only [not_forall] at this
        obtain ⟨y, hy⟩ := this
        by_cases hym : WTLe y m
        · refine ⟨y, hym, ?_⟩
          constructor
          · intro hcy hHy; exact hy ⟨fun _ => ⟨hym, hHy⟩, fun _ => hcy⟩
          · intro hHy
            by_contra hcy
            exact hy ⟨fun h => absurd h hcy, fun h => absurd h.2 hHy⟩
        · exfalso
          refine hy ⟨fun h => absurd (hmax y h) hym, fun h => absurd h.1 hym⟩
      · exact ⟨m, hlin.1 m, ⟨fun _ => hHm, fun _ => hm⟩⟩
    apply noErr_F hno hinf
    intro κ j hκ
    refine acc_of_path (s := .e9i) (t := .e9f) (by cases κ <;> simp_all [inits])
      (by cases κ <;> simp_all [finals]) ?_
    rw [hf]
    let f1 : Bool := violF m false (LTag.bit (c.1 (amin A)), amin A)
    let L := ((els A).drop 1).map (fun y => (LTag.bit (c.1 y), y))
    have hF : L.foldl (violF m) f1 = true := by
      rw [foldl_violF]
      simp only [f1, violF_bit]
      obtain ⟨y, hy⟩ := hviol
      by_cases hya : y = amin A
      · subst hya; exact Or.inl (Or.inr hy)
      · right
        refine ⟨y, ?_, hy⟩
        have := mem_take_or_drop (a := amin A) hya
        rw [idx_amin, List.take_zero, zero_add] at this
        simpa using this
    refine (hpre κ j hκ).append (.cons (r := (.e9b f1, m)) ?_ ?_)
    · exact mkStep (.e9bStart _ _) (applies_of_isF hκ rfl) rfl (okS_amin _) (Or.inl rfl)
        (Or.inl rfl) ⟨rfl, hok _, by simp only [f1, violF_bit]; simp⟩
    · have hrun := NPath.fold (M := nfa A κ j) (x := f1) (w := L)
        (fun x => ((STag.e9b x, m) : STag × A)) (violF m) fun x ℓ hℓ => by
          simp only [L, List.mem_map] at hℓ
          obtain ⟨y, -, rfl⟩ := hℓ
          exact mkStep (.e9bLoop x _ _) (applies_of_isF hκ rfl) rfl (Or.inl rfl) (Or.inl rfl)
            (Or.inl rfl) ⟨rfl, hok y, violF_bit _ _ _ _⟩
      rw [hF] at hrun
      exact hrun.snoc (mkStep .e9bHit (applies_of_isF hκ rfl) rfl (Or.inl rfl) (Or.inl rfl)
        (okS_amin _) hnb)

end Props

end Proof
