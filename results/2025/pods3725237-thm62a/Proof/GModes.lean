import Proof.FModes

/-!
# The vertical errors of encoded words
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Enc

open DescriptiveComplexity FirstOrder Language

/-! ### Sublists by indices -/

section Sub

variable {α : Type} (u : List α)

/-- The letters of `u` at the indices `x ≤ k < y`. -/
def sub (x y : ℕ) : List α := (u.drop x).take (y - x)

theorem sub_length {x y : ℕ} (hxy : x ≤ y) (hy : y ≤ u.length) : (sub u x y).length = y - x := by
  simp [sub]; omega

theorem getElem_sub {x y j : ℕ} (hj : j < (sub u x y).length) :
    (sub u x y)[j] = u[x + j]'(by simp [sub] at hj; omega) := by
  simp [sub]

theorem mem_sub {x y : ℕ} (hy : y ≤ u.length) (z : α) :
    z ∈ sub u x y ↔ ∃ k, ∃ hk : k < u.length, x ≤ k ∧ k < y ∧ u[k] = z := by
  constructor
  · intro hz
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
    have hj' := hj
    simp [sub] at hj'
    exact ⟨x + j, by omega, by omega, by omega, (getElem_sub u hj).symm⟩
  · rintro ⟨k, hk, h1, h2, rfl⟩
    have hl : k - x < (sub u x y).length := by simp [sub]; omega
    have := getElem_sub u hl
    simp only [show x + (k - x) = k by omega] at this
    exact this ▸ List.getElem_mem hl

theorem sub_append {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z) :
    sub u x z = sub u x y ++ sub u y z := by
  simp only [sub]
  rw [show z - x = (y - x) + (z - y) by omega, List.take_add, List.drop_drop]
  congr 3
  omega

theorem sub_cons {x y : ℕ} (hxy : x < y) (hy : y ≤ u.length) :
    sub u x y = u[x]'(by omega) :: sub u (x + 1) y := by
  simp only [sub]
  rw [List.drop_eq_getElem_cons (by omega), show y - x = (y - (x + 1)) + 1 by omega,
    List.take_succ_cons]

theorem sub_infix (x y : ℕ) : sub u x y <:+: u :=
  (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

theorem infix_sub {v : List α} (h : v <:+: u) : ∃ x, x + v.length ≤ u.length ∧ v = sub u x (x + v.length) := by
  obtain ⟨x, hx, hidx⟩ := (infix_iff_index v u).mp h
  refine ⟨x, hx, List.ext_getElem (by simp [sub]; omega) fun j h1 h2 => ?_⟩
  obtain ⟨_, e⟩ := hidx j h1
  rw [getElem_sub, ← e]

/-- Splitting a sublist along a decomposition. -/
theorem sub_eq_append {x z : ℕ} (hz : z ≤ u.length) (hxz : x ≤ z) {P Q : List α}
    (h : sub u x z = P ++ Q) :
    x + P.length ≤ z ∧ P = sub u x (x + P.length) ∧ Q = sub u (x + P.length) z := by
  have hl := congrArg List.length h
  rw [sub_length u hxz hz, List.length_append] at hl
  rw [sub_append u (y := x + P.length) (by omega) (by omega)] at h
  have hP : (sub u x (x + P.length)).length = P.length := by rw [sub_length u] <;> omega
  obtain ⟨h1, h2⟩ := List.append_inj h hP
  exact ⟨by omega, h1.symm, h2.symm⟩

end Sub

/-- The position of the last letter failing `P` in a list is unique. -/
theorem last_unique {α : Type} (P : α → Prop) {X Y X' Y' : List α} {y y' : α}
    (h : X ++ y :: Y = X' ++ y' :: Y') (hy : ¬P y) (hy' : ¬P y') (hY : ∀ z ∈ Y, P z)
    (hY' : ∀ z ∈ Y', P z) : X.length = X'.length := by
  have key : ∀ {X Y X' Y' : List α} {y y' : α}, X ++ y :: Y = X' ++ y' :: Y' → ¬P y' →
      (∀ z ∈ Y, P z) → ¬X.length < X'.length := by
    intro X Y X' Y' y y' h hy' hY hlt
    have := congrArg (fun l => l[X'.length]?) h
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (le_refl _),
      Nat.sub_self] at this
    simp only [List.getElem?_cons_zero] at this
    rw [show X'.length - X.length = (X'.length - X.length - 1) + 1 by omega,
      List.getElem?_cons_succ] at this
    exact hy' (hY _ (List.mem_of_getElem? this))
  have h1 := key h hy' hY
  have h2 := key h.symm hy hY'
  omega

variable {A : Type} [Language.wtile.Structure A] [Finite A]

set_option quotPrecheck false in
local notation "NN" => (ds (A := A)).length

/-- Exactly one row start among the cells `i < j ≤ i'`, the flag of `i'` being `r'`. -/
def OneRSCells (cs : List (Cell A)) (i i' : ℕ) (r' : Bool) : Prop :=
  (r' = true ∧ ∀ j (hj : j < cs.length), i < j → j < i' → cs[j].r = false) ∨
    (r' = false ∧ ∃ j, ∃ hj : j < cs.length, i < j ∧ j < i' ∧ cs[j].r = true ∧
      ∀ j' (hj' : j' < cs.length), i < j' → j' < i' → j' ≠ j → cs[j'].r = false)

theorem rs_pos (cs : List (Cell A)) (k : ℕ) (hk : k < (fmt cs).length) :
    (fmt cs)[k].IsRS ↔ ∃ j, ∃ hj : j < cs.length, k = 1 + j * (NN + 1) ∧ cs[j].r = true := by
  constructor
  · intro h
    rcases e : (fmt cs)[k] with _ | _ | ⟨t, r⟩ | _ <;> simp only [e, Ltr.IsRS] at h
    · rcases r
      · exact h.elim
      · obtain ⟨j, hj, rfl, -, hr⟩ := tile_pos cs k hk e
        exact ⟨j, hj, rfl, hr⟩
  · rintro ⟨j, hj, rfl, hr⟩
    obtain ⟨_, e⟩ := fmt_tile cs j hj
    rw [e, hr]
    trivial

theorem oneRS_sub (cs : List (Cell A)) (i i' : ℕ) (hi' : i' < cs.length) (hii : i < i')
    (r' : Bool) (y0 : ℕ) (hy1 : 1 + i * (NN + 1) + 1 ≤ y0) (hy2 : y0 ≤ 1 + i * (NN + 1) + (NN + 1)) :
    OneRS (sub (fmt cs) y0 (1 + i' * (NN + 1))) r' ↔ OneRSCells cs i i' r' := by
  have hl := fmt_length cs
  have hle := cell_le cs i' hi'
  have hlt := (tile_lt_iff (A := A) i i').mpr hii
  have hcl := mul_lt_mul_of_lt (cl := NN + 1) hii
  -- the row starts strictly inside
  have hin : ∀ (x y : ℕ), y0 ≤ x → y ≤ 1 + i' * (NN + 1) →
      ((∀ z ∈ sub (fmt cs) x y, ¬z.IsRS) ↔
        ∀ j (hj : j < cs.length), x ≤ 1 + j * (NN + 1) → 1 + j * (NN + 1) < y → cs[j].r = false) := by
    intro x y hx hy
    constructor
    · intro h j hj h1 h2
      have hjk := cell_le cs j hj
      have := h _ ((mem_sub (fmt cs) (by omega) _).mpr ⟨_, by omega, h1, h2, rfl⟩)
      cases hr : cs[j].r
      · rfl
      · exact absurd ((rs_pos cs _ (by omega)).mpr ⟨j, hj, rfl, hr⟩) this
    · intro h z hz hrs
      obtain ⟨k, hk, h1, h2, rfl⟩ := (mem_sub (fmt cs) (by omega) z).mp hz
      obtain ⟨j, hj, rfl, hr⟩ := (rs_pos cs k hk).mp hrs
      rw [h j hj h1 h2] at hr
      cases hr
  have hrange : ∀ j, (y0 ≤ 1 + j * (NN + 1) ∧ 1 + j * (NN + 1) < 1 + i' * (NN + 1)) ↔
      (i < j ∧ j < i') := by
    intro j
    rw [tile_lt_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(tile_lt_iff (A := A) i j).mp (by omega), h2⟩
    · rintro ⟨h1, h2⟩
      have := mul_lt_mul_of_lt (cl := NN + 1) h1
      exact ⟨by omega, h2⟩
  constructor
  · rintro (⟨rfl, hw⟩ | ⟨rfl, w₁, t₂, w₂, he, hw₁, hw₂⟩)
    · refine Or.inl ⟨rfl, fun j hj h1 h2 => ?_⟩
      exact (hin _ _ le_rfl le_rfl).mp hw j hj ((hrange j).mpr ⟨h1, h2⟩).1 ((hrange j).mpr ⟨h1, h2⟩).2
    · right
      refine ⟨rfl, ?_⟩
      obtain ⟨hle1, e1, e2⟩ := sub_eq_append (fmt cs) (by omega) (by omega) he
      have hl2 := congrArg List.length e2
      rw [List.length_cons, sub_length _ hle1 (by omega)] at hl2
      rw [sub_cons _ (by omega) (by omega)] at e2
      obtain ⟨hp, -⟩ := List.cons.inj e2
      set p := y0 + w₁.length with hpdef
      have hrs : (fmt cs)[p].IsRS := by rw [← hp]; trivial
      obtain ⟨j, hj, hpj, hr⟩ := (rs_pos cs p (by omega)).mp hrs
      have hjr := (hrange j).mp ⟨by omega, by omega⟩
      refine ⟨j, hj, hjr.1, hjr.2, hr, fun j' hj' h1 h2 hne => ?_⟩
      have hjj := (hrange j').mpr ⟨h1, h2⟩
      rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
      · rw [e1] at hw₁
        exact (hin _ _ le_rfl (by omega)).mp hw₁ j' hj' hjj.1
          (by have := (tile_lt_iff (A := A) j' j).mpr hlt'; omega)
      · have e3 : w₂ = sub (fmt cs) (p + 1) (1 + i' * (NN + 1)) := (List.cons.inj e2).2
        rw [e3] at hw₂
        exact (hin _ _ (by omega) le_rfl).mp hw₂ j' hj'
          (by have := (tile_lt_iff (A := A) j j').mpr hgt'; omega) hjj.2
  · rintro (⟨rfl, h⟩ | ⟨rfl, j, hj, h1, h2, hr, h3⟩)
    · refine Or.inl ⟨rfl, (hin _ _ le_rfl le_rfl).mpr fun j hj ha hb => ?_⟩
      have := (hrange j).mp ⟨ha, hb⟩
      exact h j hj this.1 this.2
    · right
      refine ⟨rfl, sub (fmt cs) y0 (1 + j * (NN + 1)), cs[j].t,
        sub (fmt cs) (1 + j * (NN + 1) + 1) (1 + i' * (NN + 1)), ?_, ?_, ?_⟩
      · have hjr := (hrange j).mpr ⟨h1, h2⟩
        rw [sub_append _ (y := 1 + j * (NN + 1)) hjr.1 (by omega),
          sub_cons _ (x := 1 + j * (NN + 1)) (by omega) (by omega)]
        obtain ⟨_, e⟩ := fmt_tile cs j hj
        rw [e, hr]
      · refine (hin _ _ le_rfl (by have := (hrange j).mpr ⟨h1, h2⟩; omega)).mpr
          fun j' hj' ha hb => h3 j' hj' ((hrange j').mp ⟨ha, by
            have := (hrange j).mpr ⟨h1, h2⟩; omega⟩).1 ((hrange j').mp ⟨ha, by
            have := (hrange j).mpr ⟨h1, h2⟩; omega⟩).2 (fun he => by subst he; omega)
      · refine (hin _ _ (by have := (hrange j).mpr ⟨h1, h2⟩; omega) le_rfl).mpr
          fun j' hj' ha hb => ?_
        have hj'r := (hrange j').mp ⟨by have := (hrange j).mpr ⟨h1, h2⟩; omega, hb⟩
        exact h3 j' hj' hj'r.1 hj'r.2 (fun he => by subst he; omega)


/-- Splitting a sublist at a letter. -/
theorem sub_eq_split {α : Type} (u : List α) {x z : ℕ} (hz : z ≤ u.length) (hxz : x ≤ z)
    {P Q : List α} {y : α} (h : sub u x z = P ++ y :: Q) :
    ∃ hlt : x + P.length < z, u[x + P.length]'(by omega) = y ∧ P = sub u x (x + P.length) ∧
      Q = sub u (x + P.length + 1) z := by
  obtain ⟨hle, e1, e2⟩ := sub_eq_append u hz hxz h
  have hl := congrArg List.length e2
  rw [List.length_cons, sub_length u hle hz] at hl
  have hlt : x + P.length < z := by omega
  rw [sub_cons u hlt hz] at e2
  obtain ⟨e3, e4⟩ := List.cons.inj e2
  exact ⟨hlt, e3.symm, e1, e4⟩

theorem forall_sub {α : Type} (u : List α) {x z : ℕ} (hz : z ≤ u.length) (P : α → Prop) :
    (∀ a ∈ sub u x z, P a) ↔ ∀ k (hk : k < u.length), x ≤ k → k < z → P u[k] := by
  constructor
  · intro h k hk h1 h2
    exact h _ ((mem_sub u hz _).mpr ⟨k, hk, h1, h2, rfl⟩)
  · intro h a ha
    obtain ⟨k, hk, h1, h2, rfl⟩ := (mem_sub u hz a).mp ha
    exact h k hk h1 h2

open Classical in
/-- The letters of a cell after its tile letter. -/
theorem cell_bits (cs : List (Cell A)) (i : ℕ) (hi : i < cs.length) (k : ℕ)
    (h1 : 1 + i * (NN + 1) < k) (h2 : k < 1 + i * (NN + 1) + (NN + 1)) (hk : k < (fmt cs).length) :
    ∃ o, ∃ ho : o < NN, k = 1 + i * (NN + 1) + (o + 1) ∧
      (fmt cs)[k] = .bit (ds (A := A))[o] (decide (cs[i].s (ds (A := A))[o]))
        (decide (Wd.carry cs[i].s (ds (A := A))[o])) := by
  obtain ⟨o, ho, rfl⟩ := fmt_inner cs i hi k h1 (by rw [succ_idx]; exact h2)
  obtain ⟨_, e⟩ := fmt_bit cs i o hi ho
  exact ⟨o, ho, rfl, e⟩

open Classical in
/-- A bit reached from the tile of cell `i` through bits only is a bit of cell `i`. -/
theorem bit_in_cell (cs : List (Cell A)) (i : ℕ) (hi : i < cs.length) (y : ℕ)
    (hy : y < (fmt cs).length) (h1 : 1 + i * (NN + 1) < y)
    (hbits : ∀ k (hk : k < (fmt cs).length), 1 + i * (NN + 1) < k → k ≤ y → (fmt cs)[k].IsBit) :
    ∃ o, ∃ ho : o < NN, y = 1 + i * (NN + 1) + (o + 1) := by
  have hb := hbits y hy h1 le_rfl
  obtain ⟨i'', o, hi'', ho, rfl⟩ := (fmt_isBit_iff cs y hy).mp hb
  rcases Nat.lt_trichotomy i'' i with h | rfl | h
  · have := mul_lt_mul_of_lt (cl := NN + 1) h
    omega
  · exact ⟨o, ho, rfl⟩
  · exfalso
    obtain ⟨hk, e⟩ := fmt_tile cs (i + 1) (by omega)
    have hm : (i + 1) * (NN + 1) ≤ i'' * (NN + 1) := Nat.mul_le_mul_right _ h
    have := hbits _ hk (by rw [succ_idx]; omega) (by omega)
    rw [e] at this
    exact this

/-- The vertical errors, for a word with both kinds of automata. -/
def GAll (v : List (Ltr A)) : Prop := GAut.Acc v ∧ ∀ d, WTDig d → (DAut d).Acc v

open Classical in
/-- **A vertical error in an encoded word** is a pair of cells with one row start between
them, the same bits and incompatible tiles. -/
theorem gocc_cells (hlin : IsLinOrd (WTLe (A := A))) (cs : List (Cell A))
    (h : HasFactor GAll (fmt cs)) :
    ∃ i i', ∃ hi' : i' < cs.length, ∃ hii : i < i', OneRSCells cs i i' cs[i'].r ∧
      (∀ o (ho : o < NN), (cs[i].s (ds (A := A))[o] ↔ cs[i'].s (ds (A := A))[o])) ∧
      ¬WTVert cs[i].t cs[i'].t := by
  obtain ⟨v, hv, hG, hD⟩ := h
  obtain ⟨x, hx, hvx⟩ := infix_sub _ hv
  obtain ⟨t, r, w, t', r', β, he₀, hβ, hvert, hone⟩ := (gacc_iff _).mp hG
  have he : sub (fmt cs) x (x + v.length) = .tile t r :: (w ++ .tile t' r' :: β) :=
    hvx.symm.trans he₀
  have hz : x + v.length ≤ (fmt cs).length := hx
  obtain ⟨hlt0, e0, -, e0'⟩ := sub_eq_split (fmt cs) (x := x) (z := x + v.length) hz (by omega)
    (P := []) (y := .tile t r) (by simpa using he)
  simp only [List.length_nil, Nat.add_zero] at hlt0 e0 e0'
  obtain ⟨hlt1, e1, ew, eβ⟩ := sub_eq_split (fmt cs) hz (by omega) e0'.symm
  obtain ⟨i, hi, hxi, rfl, rfl⟩ := tile_pos cs x (by omega) e0
  obtain ⟨i', hi', hxi', rfl, rfl⟩ := tile_pos cs _ (by omega) e1
  have hii : i < i' := (tile_lt_iff (A := A) i i').mp (by omega)
  have hbits' : ∀ k (hk : k < (fmt cs).length), x + 1 + w.length < k → k < x + v.length →
      (fmt cs)[k].IsBit := by
    rw [eβ] at hβ
    exact (forall_sub _ hz _).mp hβ
  refine ⟨i, i', hi', hii, ?_, fun o ho => ?_, hvert⟩
  · have hone' : OneRS (sub (fmt cs) (1 + i * (NN + 1) + 1) (1 + i' * (NN + 1))) cs[i'].r := by
      have e1' : x + 1 = 1 + i * (NN + 1) + 1 := by omega
      rw [ew, hxi', e1'] at hone
      exact hone
    exact (oneRS_sub cs i i' hi' hii _ _ le_rfl (by omega)).mp hone'
  · -- the bit of the digit `ds[o]`
    obtain ⟨t₁, r₁, β₁, b, c, w₂, t₂, r₂, β₂, c', β₃, hd₀, hβ₁, -, hβ₂, hβ₃⟩ :=
      (dacc_iff _ _).mp (hD _ (ds_dig hlin o ho))
    have hd : sub (fmt cs) x (x + v.length) = .tile t₁ r₁ :: (β₁ ++ .bit (ds (A := A))[o] b c ::
        (w₂ ++ .tile t₂ r₂ :: (β₂ ++ .bit (ds (A := A))[o] b c' :: β₃))) := hvx.symm.trans hd₀
    -- the last tile is the same in both decompositions
    have hsame : (Ltr.tile cs[i].t cs[i].r :: w).length =
        (Ltr.tile t₁ r₁ :: (β₁ ++ .bit (ds (A := A))[o] b c :: w₂)).length := by
      refine last_unique Ltr.IsBit (y := .tile cs[i'].t cs[i'].r) (y' := .tile t₂ r₂)
        (Y' := β₂ ++ .bit (ds (A := A))[o] b c' :: β₃) ?_
        (by simp [Ltr.IsBit]) (by simp [Ltr.IsBit]) hβ ?_
      · have := he₀.symm.trans hd₀
        simpa using this
      · intro z hz
        simp only [List.mem_append, List.mem_cons] at hz
        rcases hz with hz | rfl | hz
        · exact (hβ₂ z hz).1
        · trivial
        · exact hβ₃ z hz
    simp only [List.length_cons, List.length_append] at hsame
    obtain ⟨-, -, -, eD⟩ := sub_eq_split (fmt cs) (x := x) (z := x + v.length) hz (by omega)
      (P := []) (y := .tile t₁ r₁) (by simpa using hd)
    simp only [List.length_nil, Nat.add_zero] at eD
    obtain ⟨hlt2, e2, eβ₁, e2'⟩ := sub_eq_split (fmt cs) hz (by omega) eD.symm
    -- the first bit of the digit is in cell `i`
    have hb1 := bit_in_cell cs i hi (x + 1 + β₁.length) (by omega) (by omega) (fun k hk h1 h2 => by
      rcases Nat.lt_or_eq_of_le h2 with h2 | rfl
      · rw [eβ₁] at hβ₁
        exact ((forall_sub _ (by omega) _).mp hβ₁ k hk (by omega) h2).1
      · rw [e2]; trivial)
    obtain ⟨o₁, ho₁, hpos1⟩ := hb1
    obtain ⟨_, ebit1⟩ := fmt_bit cs i o₁ hi ho₁
    simp only [← hpos1] at ebit1
    rw [e2] at ebit1
    obtain ⟨hd1, hb1v, -⟩ := Ltr.bit.inj ebit1
    have ho1 : o₁ = o := ds_inj hlin ho₁ ho hd1.symm
    subst ho1
    -- the second one is in cell `i'`
    have e2'' : sub (fmt cs) (x + 1 + β₁.length + 1) (x + v.length) =
        w₂ ++ .tile t₂ r₂ :: (β₂ ++ .bit (ds (A := A))[o₁] b c' :: β₃) := e2'.symm
    obtain ⟨hlt3, e3, -, e3'⟩ := sub_eq_split (fmt cs) hz (by omega) e2''
    have hpos3 : x + 1 + β₁.length + 1 + w₂.length = x + 1 + w.length := by omega
    obtain ⟨hlt4, e4, eβ₂, -⟩ := sub_eq_split (fmt cs) hz (by omega) e3'.symm
    have hb2 := bit_in_cell cs i' hi' (x + 1 + β₁.length + 1 + w₂.length + 1 + β₂.length)
      (by omega) (by omega) (fun k hk h1 h2 => by
        rcases Nat.lt_or_eq_of_le h2 with h2 | rfl
        · rw [eβ₂] at hβ₂
          exact ((forall_sub _ (by omega) _).mp hβ₂ k hk (by omega) h2).1
        · rw [e4]; trivial)
    obtain ⟨o₂, ho₂, hpos2⟩ := hb2
    obtain ⟨_, ebit2⟩ := fmt_bit cs i' o₂ hi' ho₂
    simp only [← hpos2] at ebit2
    rw [e4] at ebit2
    obtain ⟨hd2, hb2v, -⟩ := Ltr.bit.inj ebit2
    have ho2 : o₂ = o₁ := ds_inj hlin ho₂ ho hd2.symm
    subst ho2
    have := hb1v.symm.trans hb2v
    simpa using this


open Classical in
/-- **A pair of cells one row apart with incompatible tiles gives a vertical error.** -/
theorem cells_gocc (hlin : IsLinOrd (WTLe (A := A))) (cs : List (Cell A)) (i i' : ℕ)
    (hi' : i' < cs.length) (hii : i < i') (h1 : OneRSCells cs i i' cs[i'].r)
    (h2 : ∀ o (ho : o < NN), (cs[i].s (ds (A := A))[o] ↔ cs[i'].s (ds (A := A))[o]))
    (h3 : ¬WTVert cs[i].t cs[i'].t) : HasFactor GAll (fmt cs) := by
  have hi : i < cs.length := by omega
  have hl := fmt_length cs
  have hle := cell_le cs i' hi'
  have hcl := mul_lt_mul_of_lt (cl := NN + 1) hii
  set x := 1 + i * (NN + 1) with hx
  set x' := 1 + i' * (NN + 1) with hx'
  set z := 1 + i' * (NN + 1) + (NN + 1) with hz
  have hzl : z ≤ (fmt cs).length := by omega
  have ex : (fmt cs)[x]'(by omega) = .tile cs[i].t cs[i].r := by
    obtain ⟨_, e⟩ := fmt_tile cs i hi
    simpa [hx] using e
  have ex' : (fmt cs)[x']'(by omega) = .tile cs[i'].t cs[i'].r := by
    obtain ⟨_, e⟩ := fmt_tile cs i' hi'
    simpa [hx'] using e
  -- the bits of the last cell
  have hβ : ∀ a ∈ sub (fmt cs) (x' + 1) z, a.IsBit := by
    refine (forall_sub _ hzl _).mpr fun k hk ha hb => ?_
    obtain ⟨o, ho, rfl, e⟩ := cell_bits cs i' hi' k (by omega) (by omega) hk
    rw [e]; trivial
  refine ⟨sub (fmt cs) x z, sub_infix _ _ _, ?_, fun d hd => ?_⟩
  · refine (gacc_iff _).mpr ⟨cs[i].t, cs[i].r, sub (fmt cs) (x + 1) x', cs[i'].t, cs[i'].r,
      sub (fmt cs) (x' + 1) z, ?_, hβ, h3, ?_⟩
    · rw [sub_cons _ (by omega) hzl, sub_append _ (y := x') (by omega) (by omega),
        sub_cons _ (x := x') (by omega) hzl]
      simp only [ex, ex']
    · exact (oneRS_sub cs i i' hi' hii _ _ le_rfl (by omega)).mpr h1
  · obtain ⟨o, ho, rfl⟩ := exists_ds hlin hd
    set p1 := x + (o + 1) with hp1
    set p2 := x' + (o + 1) with hp2
    have e1 : (fmt cs)[p1]'(by omega) = .bit (ds (A := A))[o] (decide (cs[i].s (ds (A := A))[o]))
        (decide (Wd.carry cs[i].s (ds (A := A))[o])) := by
      obtain ⟨_, e⟩ := fmt_bit cs i o hi ho
      simpa [hp1, hx] using e
    have e2 : (fmt cs)[p2]'(by omega) = .bit (ds (A := A))[o] (decide (cs[i'].s (ds (A := A))[o]))
        (decide (Wd.carry cs[i'].s (ds (A := A))[o])) := by
      obtain ⟨_, e⟩ := fmt_bit cs i' o hi' ho
      simpa [hp2, hx'] using e
    have hb : decide (cs[i'].s (ds (A := A))[o]) = decide (cs[i].s (ds (A := A))[o]) :=
      decide_eq_decide.mpr (h2 o ho).symm
    refine (dacc_iff _ _).mpr ⟨cs[i].t, cs[i].r, sub (fmt cs) (x + 1) p1,
      decide (cs[i].s (ds (A := A))[o]), decide (Wd.carry cs[i].s (ds (A := A))[o]),
      sub (fmt cs) (p1 + 1) x', cs[i'].t, cs[i'].r, sub (fmt cs) (x' + 1) p2,
      decide (Wd.carry cs[i'].s (ds (A := A))[o]), sub (fmt cs) (p2 + 1) z, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sub_cons _ (by omega) hzl, sub_append _ (y := p1) (by omega) (by omega),
        sub_cons _ (x := p1) (by omega) hzl, sub_append _ (x := p1 + 1) (y := x') (by omega) (by omega),
        sub_cons _ (x := x') (by omega) hzl,
        sub_append _ (x := x' + 1) (y := p2) (by omega) (by omega),
        sub_cons _ (x := p2) (by omega) hzl]
      simp only [ex, ex', e1, e2, hb]
    · refine (forall_sub _ (by omega) _).mpr fun k hk ha hb' => ?_
      obtain ⟨o', ho', rfl, e⟩ := cell_bits cs i hi k (by omega) (by omega) hk
      rw [e]
      refine ⟨trivial, fun he => ?_⟩
      have := ds_inj hlin ho' ho he
      omega
    · exact (oneRS_sub cs i i' hi' hii _ _ (by omega) (by omega)).mpr h1
    · refine (forall_sub _ (by omega) _).mpr fun k hk ha hb' => ?_
      obtain ⟨o', ho', rfl, e⟩ := cell_bits cs i' hi' k (by omega) (by omega) hk
      rw [e]
      refine ⟨trivial, fun he => ?_⟩
      have := ds_inj hlin ho' ho he
      omega
    · intro a ha
      exact hβ a ((mem_sub _ hzl a).mpr (by
        obtain ⟨k, hk, h1, h2, rfl⟩ := (mem_sub _ hzl a).mp ha
        exact ⟨k, hk, by omega, h2, rfl⟩))

end Enc
