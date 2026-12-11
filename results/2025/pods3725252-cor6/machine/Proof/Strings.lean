import Problem

/-!
# Block strings and the strings of the reduction

Binary symbols are `Bool`, with `false` for `0` and `true` for `1`.

* `blk u` writes each `false` of `u` as the block `0` and each `true` as the block `01`. Every
  string in the reduction of the paper (Section 4) is a block string, and so is every MCS
  (paper, Observation 2, and the remark following it).
* `toks X` reads a string as a sequence of blocks, inserting the missing `0` before a `1` not
  preceded by a `0`; `X` is a subsequence of `blk (toks X)`.
* `sE e` is the string `S_E` of the paper for the hyperedge with characteristic mask `e`:
  `D(e₀) 01 D(e₁) 01 ⋯ 01 D(e_{n-1})` with `D(1) = 0` and `D(0) = ε`.
-/

namespace MCSProof

open List

/-- Each `false` becomes `0` and each `true` becomes `01`. -/
def blk (u : List Bool) : List Bool := u.flatMap fun b => if b then [false, true] else [false]

@[simp] theorem blk_nil : blk [] = [] := rfl

@[simp] theorem blk_true_cons (u : List Bool) : blk (true :: u) = false :: true :: blk u := by
  simp [blk]

@[simp] theorem blk_false_cons (u : List Bool) : blk (false :: u) = false :: blk u := by
  simp [blk]

theorem blk_cons (b : Bool) (u : List Bool) :
    blk (b :: u) = (if b then [false, true] else [false]) ++ blk u := by
  simp [blk]

theorem blk_append (u v : List Bool) : blk (u ++ v) = blk u ++ blk v := by
  simp [blk]

/-- Reading a string as blocks. -/
def toks : List Bool → List Bool
  | [] => []
  | true :: r => true :: toks r
  | [false] => [false]
  | false :: false :: r => false :: toks (false :: r)
  | false :: true :: r => true :: toks r

theorem toks_blk : ∀ u : List Bool, toks (blk u) = u
  | [] => rfl
  | true :: u => by simp [toks, toks_blk u]
  | false :: u => by
    cases u with
    | nil => rfl
    | cons b u =>
      cases b
      · have := toks_blk (false :: u)
        simp only [blk_false_cons] at this ⊢
        simp [toks, this]
      · have := toks_blk (true :: u)
        simp only [blk_false_cons, blk_true_cons] at this ⊢
        simp only [toks] at this ⊢
        rw [this]

theorem blk_injective : Function.Injective blk := fun u v h => by
  rw [← toks_blk u, ← toks_blk v, h]

theorem sub_blk_toks : ∀ X : List Bool, X <+ blk (toks X)
  | [] => Sublist.slnil
  | true :: r => by
    simp only [toks, blk_true_cons]
    exact (sub_blk_toks r).cons_cons _ |>.cons _
  | [false] => by simp [toks]
  | false :: false :: r => by
    simp only [toks, blk_false_cons]
    exact (sub_blk_toks (false :: r)).cons_cons _
  | false :: true :: r => by
    simp only [toks, blk_true_cons]
    exact ((sub_blk_toks r).cons_cons _).cons_cons _

theorem sublist_of_cons_sublist_cons_ne {a b : Bool} {X L : List Bool} (h : a :: X <+ b :: L)
    (hab : a ≠ b) : a :: X <+ L := by
  rcases sublist_cons_iff.1 h with h | ⟨r, hr, _⟩
  · exact h
  · cases hr; exact absurd rfl hab

/-- Normalizing to blocks preserves being a subsequence of a block string. -/
theorem toks_sub : ∀ {w X : List Bool}, X <+ blk w → blk (toks X) <+ blk w
  | [], X, h => by
    rw [blk_nil, sublist_nil] at h
    subst h
    exact Sublist.slnil
  | b :: w, X, h => by
    have ih : ∀ {Y : List Bool}, Y <+ blk w → blk (toks Y) <+ blk w := fun hY => toks_sub hY
    -- `blk (b :: w) = 0 :: T`
    have hT : blk (b :: w) = false :: (if b then true :: blk w else blk w) := by
      cases b <;> simp
    rw [hT] at h ⊢
    have weak : ∀ {Z : List Bool}, Z <+ blk w → Z <+ false :: (if b then true :: blk w else blk w) :=
      fun hZ => by cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;>
        first | exact (hZ.cons _).cons _ | exact hZ.cons _
    rcases sublist_cons_iff.1 h with h1 | ⟨X', rfl, h1⟩
    · -- the leading `0` is not used
      cases b
      · exact weak (ih h1)
      · simp only [ite_true] at h1 ⊢
        rcases sublist_cons_iff.1 h1 with h2 | ⟨r, rfl, h2⟩
        · exact weak (ih h2)
        · simp only [toks, blk_true_cons]
          exact ((ih h2).cons_cons _).cons_cons _
    · cases X' with
      | nil => simp [toks]
      | cons x r =>
        cases x
        · -- `X = 0 0 r`
          simp only [toks, blk_false_cons]
          refine Sublist.cons_cons _ ?_
          cases b
          · exact ih h1
          · simp only [ite_true] at h1 ⊢
            exact (ih (sublist_of_cons_sublist_cons_ne h1 (by decide))).cons _
        · -- `X = 0 1 r`
          simp only [toks, blk_true_cons]
          refine Sublist.cons_cons _ ?_
          cases b
          · simp only [Bool.false_eq_true, ite_false] at h1 ⊢
            have := ih h1
            simp only [toks, blk_true_cons] at this
            exact sublist_of_cons_sublist this
          · simp only [ite_true] at h1 ⊢
            exact ((ih (cons_sublist_cons.1 h1)).cons_cons _)


/-! ### The strings `S_E` and the hitting test -/

/-- `D(1) = 0`, `D(0) = ε`. -/
def dz (b : Bool) : List Bool := if b then [false] else []

/-- The tail `01 D(e₁) 01 D(e₂) ⋯` of `S_E`. -/
def tailE (rest : List Bool) : List Bool := rest.flatMap fun c => false :: true :: dz c

/-- The string `S_E = D(e₀) 01 D(e₁) ⋯ 01 D(e_{n-1})` of the paper for the mask `e`. -/
def sE : List Bool → List Bool
  | [] => []
  | b :: rest => dz b ++ tailE rest

@[simp] theorem tailE_nil : tailE [] = [] := rfl

@[simp] theorem tailE_cons (c : Bool) (rest : List Bool) :
    tailE (c :: rest) = false :: true :: (dz c ++ tailE rest) := by
  simp [tailE]

/-- `hit e u`: some vertex of the hyperedge `e` is outside `u`. -/
def hit : List Bool → List Bool → Bool
  | a :: e, b :: u => (a && !b) || hit e u
  | _, _ => false

@[simp] theorem hit_cons_cons (a b : Bool) (e u : List Bool) :
    hit (a :: e) (b :: u) = ((a && !b) || hit e u) := rfl

@[simp] theorem hit_nil_left (u : List Bool) : hit [] u = false := by cases u <;> rfl

@[simp] theorem hit_nil_right (e : List Bool) : hit e [] = false := by cases e <;> rfl

theorem hit_iff : ∀ (e u : List Bool), hit e u = true ↔
    ∃ i : ℕ, e[i]? = some true ∧ u[i]? = some false
  | [], u => by simp
  | a :: e, [] => by simp
  | a :: e, b :: u => by
    rw [hit_cons_cons, Bool.or_eq_true, hit_iff e u]
    constructor
    · rintro (h | ⟨i, hi⟩)
      · exact ⟨0, by cases a <;> cases b <;> simp_all⟩
      · exact ⟨i + 1, by simpa using hi⟩
    · rintro ⟨i, hi⟩
      cases i with
      | zero => left; cases a <;> cases b <;> simp_all
      | succ i => right; exact ⟨i, by simpa using hi⟩

theorem hit_append : ∀ {e₁ u₁ : List Bool} (e₂ u₂ : List Bool), e₁.length = u₁.length →
    hit (e₁ ++ e₂) (u₁ ++ u₂) = (hit e₁ u₁ || hit e₂ u₂)
  | [], [], _, _, _ => by simp
  | a :: e, b :: u, e₂, u₂, h => by
    simp only [List.cons_append, hit_cons_cons, Bool.or_assoc]
    rw [hit_append e₂ u₂ (by simpa using h)]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h

theorem hit_replicate_true : ∀ (e : List Bool) (k : ℕ), hit e (List.replicate k true) = false
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | a :: e, k + 1 => by simp [List.replicate_succ, hit_replicate_true e k]

/-- Every block string of the right length fits in the tail. -/
theorem blk_sub_tailE : ∀ {rest us : List Bool}, us.length = rest.length → blk us <+ tailE rest
  | [], [], _ => by simp
  | c :: rest, y :: us, h => by
    have ih := blk_sub_tailE (rest := rest) (us := us) (by simpa using h)
    rw [tailE_cons]
    cases y
    · rw [blk_false_cons]
      exact Sublist.cons_cons _ ((ih.trans (sublist_append_right _ _)).cons _)
    · rw [blk_true_cons]
      exact Sublist.cons_cons _ (Sublist.cons_cons _ (ih.trans (sublist_append_right _ _)))
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem cons_sublist_cons_ne_iff {a b : Bool} {X L : List Bool} (hab : a ≠ b) :
    a :: X <+ b :: L ↔ a :: X <+ L :=
  ⟨fun h => sublist_of_cons_sublist_cons_ne h hab, fun h => h.cons _⟩

/-- **Lemma 5 of the paper and its converse.** For `u` of the same length as `e`, the block
string `blk u` is a subsequence of `S_E` exactly when some vertex of `E` is outside `u`. -/
theorem blk_sub_tail_iff : ∀ (rest : List Bool) (b x : Bool) (us : List Bool),
    us.length = rest.length →
    (blk (x :: us) <+ dz b ++ tailE rest ↔ ((b && !x) || hit rest us) = true)
  | [], b, x, [], _ => by
    cases b <;> cases x <;> simp [dz]
  | c :: rest, b, x, y :: us, h => by
    have hl : us.length = rest.length := by simpa using h
    have ih := blk_sub_tail_iff rest c y us hl
    rw [tailE_cons, hit_cons_cons]
    cases b <;> cases x
    · -- b = 0, x = 0
      simp only [dz, Bool.false_eq_true, ite_false, List.nil_append, blk_false_cons,
        cons_sublist_cons, Bool.false_and, Bool.false_or]
      rw [← ih]
      cases y <;> simp only [blk_false_cons, blk_true_cons] <;>
        exact cons_sublist_cons_ne_iff (by decide)
    · -- b = 0, x = 1
      simp only [dz, Bool.false_eq_true, ite_false, List.nil_append, blk_true_cons,
        cons_sublist_cons, Bool.false_and, Bool.false_or]
      exact ih
    · -- b = 1, x = 0
      simp only [dz, ite_true, List.cons_append, List.nil_append, blk_false_cons,
        cons_sublist_cons, Bool.not_false, Bool.and_self, Bool.true_or, iff_true]
      have := blk_sub_tailE (rest := c :: rest) (us := y :: us) (by simpa using h)
      rw [tailE_cons] at this
      exact this
    · -- b = 1, x = 1
      simp only [dz, ite_true, List.cons_append, List.nil_append, blk_true_cons,
        cons_sublist_cons, Bool.not_true, Bool.and_false, Bool.false_or]
      rw [cons_sublist_cons_ne_iff (by decide), cons_sublist_cons]
      exact ih
  | [], _, _, _ :: _, h => by simp at h
  | _ :: _, _, _, [], h => by simp at h

theorem blk_sub_sE_iff {e u : List Bool} (hl : u.length = e.length) (hpos : 0 < e.length) :
    blk u <+ sE e ↔ hit e u = true := by
  cases e with
  | nil => simp at hpos
  | cons b rest =>
    cases u with
    | nil => simp at hl
    | cons x us =>
      rw [sE, hit_cons_cons]
      exact blk_sub_tail_iff rest b x us (by simpa using hl)

/-- `S_E` is a block string. -/
theorem sE_eq_blk (e : List Bool) : ∃ w, sE e = blk w := by
  cases e with
  | nil => exact ⟨[], rfl⟩
  | cons b rest =>
    refine ⟨(if b then [false] else []) ++
      rest.flatMap (fun c => true :: if c then [false] else []), ?_⟩
    rw [sE, blk_append]
    congr 1
    · cases b <;> rfl
    · induction rest with
      | nil => rfl
      | cons c rest ih =>
        rw [tailE_cons, List.flatMap_cons, blk_append, ← ih]
        cases c <;> rfl

theorem count_true_sE {e : List Bool} (h : 0 < e.length) : (sE e).count true = e.length - 1 := by
  cases e with
  | nil => simp at h
  | cons b rest =>
    simp only [sE, List.count_append, List.length_cons, Nat.add_sub_cancel]
    have : (dz b).count true = 0 := by cases b <;> rfl
    rw [this, Nat.zero_add]
    clear h
    induction rest with
    | nil => rfl
    | cons c rest ih =>
      rw [tailE_cons, List.count_cons, List.count_cons, List.count_append, ih]
      cases c <;> simp [dz]

theorem count_false_blk (u : List Bool) : (blk u).count false = u.length := by
  induction u with
  | nil => rfl
  | cons b u ih => cases b <;> simp [ih]

theorem count_true_blk (u : List Bool) : (blk u).count true = u.count true := by
  induction u with
  | nil => rfl
  | cons b u ih => cases b <;> simp [ih]

theorem blk_sub_blk_replicate : ∀ {u : List Bool} {k : ℕ}, u.length ≤ k →
    blk u <+ blk (List.replicate k true)
  | [], _, _ => by simp
  | _ :: _, 0, h => by simp at h
  | b :: u, k + 1, h => by
    have ih := blk_sub_blk_replicate (u := u) (k := k) (by simpa using h)
    rw [List.replicate_succ, blk_true_cons]
    cases b
    · rw [blk_false_cons]; exact Sublist.cons_cons _ (ih.cons _)
    · rw [blk_true_cons]; exact Sublist.cons_cons _ (Sublist.cons_cons _ ih)

/-! ### Pointwise order on masks -/

/-- Pointwise order of Boolean lists of the same length. -/
abbrev Le (u v : List Bool) : Prop := List.Forall₂ (fun a b : Bool => a ≤ b) u v

theorem blk_sub_blk_of_le : ∀ {u v : List Bool}, Le u v → blk u <+ blk v
  | [], [], _ => by simp
  | a :: u, b :: v, List.Forall₂.cons hab h => by
    have ih := blk_sub_blk_of_le h
    cases a <;> cases b
    · simpa using ih
    · simp only [blk_false_cons, blk_true_cons]; exact Sublist.cons_cons _ (ih.cons _)
    · exact absurd hab (by decide)
    · simpa using ih

/-- A subsequence of a block string `blk w` with all its zeros is a block string below `w`. -/
theorem eq_blk_of_sub : ∀ {w Y : List Bool}, Y <+ blk w → Y.count false = w.length →
    ∃ v, Y = blk v ∧ Le v w
  | [], Y, h, _ => by
    rw [blk_nil, sublist_nil] at h
    exact ⟨[], by simp [h], List.Forall₂.nil⟩
  | b :: w, Y, h, hc => by
    have hT : blk (b :: w) = false :: (if b then true :: blk w else blk w) := by
      cases b <;> simp
    rw [hT] at h
    rcases sublist_cons_iff.1 h with h1 | ⟨Y', rfl, h1⟩
    · exfalso
      have := h1.count_le false
      have h2 : (if b then true :: blk w else blk w).count false = w.length := by
        cases b <;> simp [count_false_blk]
      simp only [List.length_cons] at hc
      omega
    · simp only [List.count_cons_self, List.length_cons, Nat.add_right_cancel_iff] at hc
      cases b
      · simp only [Bool.false_eq_true, ite_false] at h1
        obtain ⟨v, rfl, hv⟩ := eq_blk_of_sub h1 hc
        exact ⟨false :: v, by simp, List.Forall₂.cons (by decide) hv⟩
      · simp only [ite_true] at h1
        rcases sublist_cons_iff.1 h1 with h2 | ⟨Y'', rfl, h2⟩
        · obtain ⟨v, rfl, hv⟩ := eq_blk_of_sub h2 hc
          exact ⟨false :: v, by simp, List.Forall₂.cons (by decide) hv⟩
        · simp only [List.count_cons, beq_iff_eq, Bool.true_eq_false, ite_false,
            Nat.add_zero] at hc
          obtain ⟨v, rfl, hv⟩ := eq_blk_of_sub h2 hc
          exact ⟨true :: v, by simp, List.Forall₂.cons (by decide) hv⟩

theorem le_of_blk_sub_blk {u v : List Bool} (h : blk u <+ blk v) (hl : u.length = v.length) :
    Le u v := by
  obtain ⟨v', hv', hle⟩ := eq_blk_of_sub h (by rw [count_false_blk, hl])
  rw [blk_injective hv']
  exact hle

theorem hit_of_le : ∀ {e u v : List Bool}, Le u v → hit e v = true → hit e u = true
  | [], _, _, _, h => by simp at h
  | _ :: _, [], [], _, h => by simp at h
  | a :: e, x :: u, y :: v, List.Forall₂.cons hxy hle, h => by
    simp only [hit_cons_cons, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · left; cases a <;> cases x <;> cases y <;> simp_all <;> exact absurd hxy (by decide)
    · right; exact hit_of_le hle h

theorem le_refl' : ∀ u : List Bool, Le u u
  | [] => List.Forall₂.nil
  | _ :: u => List.Forall₂.cons le_rfl (le_refl' u)

theorem le_set_true : ∀ (u : List Bool) (i : ℕ), Le u (u.set i true)
  | [], _ => List.Forall₂.nil
  | a :: u, 0 => List.Forall₂.cons (by cases a <;> decide) (le_refl' u)
  | a :: u, i + 1 => List.Forall₂.cons le_rfl (le_set_true u i)

theorem exists_set_le : ∀ {u v : List Bool}, Le u v → u ≠ v →
    ∃ i, u[i]? = some false ∧ Le (u.set i true) v
  | [], [], _, h => absurd rfl h
  | a :: u, b :: v, List.Forall₂.cons hab hle, hne => by
    by_cases hu : u = v
    · subst hu
      have : a ≠ b := fun h => hne (by rw [h])
      cases a <;> cases b
      · exact absurd rfl this
      · exact ⟨0, rfl, List.Forall₂.cons le_rfl (le_refl' u)⟩
      · exact absurd hab (by decide)
      · exact absurd rfl this
    · obtain ⟨i, hi, hle'⟩ := exists_set_le hle hu
      exact ⟨i + 1, by simpa using hi, List.Forall₂.cons hab hle'⟩

end MCSProof
