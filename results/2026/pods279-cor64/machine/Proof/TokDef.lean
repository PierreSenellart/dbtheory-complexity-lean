import Proof.Struct
import Proof.TokSem

/-!
# Definable relations on token structures
-/

set_option linter.unusedVariables false
set_option linter.deprecated false

open FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered

namespace PGQ

variable {S : List ℕ} {n : ℕ} {C : Problem.Instance → Prop}

local notation "TS" => tokStruct S n

/-! ### Atoms -/

theorem Def.tok {α : Type} (t : Tok (bound S n)) (x : α) :
    Def TS C (fun i v => (W S n i)[(v x).1]? = some t) :=
  (Def.rel (M := TS) (C := C) (TokRel.mk t) ![x]).congr fun i _ v => by
    rw [relMap_tokStruct]; rfl

theorem Def.lt {α : Type} (x y : α) : Def TS C (fun i v => v x < v y) :=
  ((Def.le x y).and (Def.eq x y).not).congr fun i _ v => by
    rw [lt_iff_le_and_ne]

theorem Def.succ {α : Type} (x y : α) :
    Def TS C (fun i v => (v x).1 + 1 = (v y).1) := by
  have h := ((Def.lt (S := S) (n := n) (C := C) (Sum.inl x : α ⊕ Fin 1) (Sum.inr 0)).and
    (Def.lt (Sum.inr 0) (Sum.inl y))).not.allFin
  refine ((Def.lt x y).and h).congr fun i _ v => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨hxy, h⟩
    by_contra hne
    have : (v x).1 + 1 < (v y).1 := by
      have := Fin.lt_def.mp hxy; omega
    exact h (fun _ => ⟨(v x).1 + 1, by omega⟩) ⟨Fin.lt_def.mpr (by simp), Fin.lt_def.mpr (by simpa)⟩
  · intro h
    refine ⟨Fin.lt_def.mpr (by omega), fun w ⟨h1, h2⟩ => ?_⟩
    have := Fin.lt_def.mp h1; have := Fin.lt_def.mp h2; omega

theorem Def.addConst {α : Type} (x y : α) :
    ∀ d : ℕ, Def TS C (fun i v => (v x).1 + d = (v y).1)
  | 0 => (Def.eq x y).congr fun i _ v => by simp [Fin.ext_iff]
  | d + 1 => by
    have h := ((Def.addConst (Sum.inl x : α ⊕ Fin 1) (Sum.inr 0) d).and
      (Def.succ (Sum.inr 0) (Sum.inl y))).exFin
    refine h.congr fun i _ v => ?_
    simp only [Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨w, h1, h2⟩; omega
    · intro h
      exact ⟨fun _ => ⟨(v x).1 + d, by have := (v y).2; omega⟩, rfl, by simp; omega⟩

theorem Def.isBit {α : Type} (x : α) :
    Def TS C (fun i v => ∃ c, (W S n i)[(v x).1]? = some (.bit c)) :=
  ((Def.tok (.bit true) x).or (Def.tok (.bit false) x)).congr fun i _ v => by
    constructor
    · rintro (h | h) <;> exact ⟨_, h⟩
    · rintro ⟨c, h⟩; cases c
      · exact Or.inr h
      · exact Or.inl h

theorem Def.isNE {α : Type} (x : α) :
    Def TS C (fun i v => ∃ tg, (W S n i)[(v x).1]? = some (.ne tg)) :=
  Def.fintypeEx fun tg => Def.tok (.ne tg) x

theorem Def.startOK {α : Type} (x : α) :
    Def TS C (fun i v => StartOK (W S n i) (v x).1) := by
  have h := ((Def.succ (S := S) (n := n) (C := C) (Sum.inr 0 : α ⊕ Fin 1) (Sum.inl x)).imp
    (Def.isBit (Sum.inr 0)).not).allFin
  refine h.congr fun i _ v => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, StartOK]
  constructor
  · intro h z c hz hb
    have hzl : z < (tokStruct S n i).size := by have := (v x).2; omega
    exact h (fun _ => ⟨z, hzl⟩) hz ⟨c, hb⟩
  · rintro h w hz ⟨c, hb⟩
    exact h _ c hz hb

/-! ### Comparing numbers -/

/-- The backwards walk over equal bits, as a relation on pairs of elements. -/
theorem Def.bitStepBody {β : Type} :
    Def TS C (fun i (w : β ⊕ Fin (2 * 2) → Fin (tokStruct S n i).size) =>
      BitStep (W S n i)
        ((w (.inr (Fin.cast (Nat.two_mul 2).symm (Fin.castAdd 2 0)))).1,
          (w (.inr (Fin.cast (Nat.two_mul 2).symm (Fin.castAdd 2 1)))).1)
        ((w (.inr (Fin.cast (Nat.two_mul 2).symm (Fin.natAdd 2 0)))).1,
          (w (.inr (Fin.cast (Nat.two_mul 2).symm (Fin.natAdd 2 1)))).1)) := by
  let xs : Fin 2 → β ⊕ Fin (2 * 2) := fun j => .inr (Fin.cast (Nat.two_mul 2).symm (Fin.castAdd 2 j))
  let ys : Fin 2 → β ⊕ Fin (2 * 2) := fun j => .inr (Fin.cast (Nat.two_mul 2).symm (Fin.natAdd 2 j))
  refine ((Def.succ (ys 0) (xs 0)).and ((Def.succ (ys 1) (xs 1)).and
    (((Def.tok (.bit true) (ys 0)).and (Def.tok (.bit true) (ys 1))).or
     ((Def.tok (.bit false) (ys 0)).and (Def.tok (.bit false) (ys 1)))))).congr fun i _ w => ?_
  simp only [BitStep]
  constructor
  · rintro ⟨h1, h2, (⟨h3, h4⟩ | ⟨h3, h4⟩)⟩
    · exact ⟨h1, h2, true, h3, h4⟩
    · exact ⟨h1, h2, false, h3, h4⟩
  · rintro ⟨h1, h2, c, h3, h4⟩
    refine ⟨h1, h2, ?_⟩
    cases c
    · exact Or.inr ⟨h3, h4⟩
    · exact Or.inl ⟨h3, h4⟩

/-- Pairs of elements and pairs of positions. -/
theorem rtg_transfer {N : ℕ} (W : List (Tok (bound S n))) (s : Fin 2 → Fin N) (P : ℕ → ℕ → Prop) :
    (∃ t : Fin 2 → Fin N, Relation.ReflTransGen
        (fun xs ys : Fin 2 → Fin N => BitStep W ((xs 0).1, (xs 1).1) ((ys 0).1, (ys 1).1)) s t ∧
        P (t 0).1 (t 1).1) ↔
      ∃ a b, Relation.ReflTransGen (BitStep W) ((s 0).1, (s 1).1) (a, b) ∧ P a b := by
  constructor
  · rintro ⟨t, hr, hp⟩
    refine ⟨_, _, ?_, hp⟩
    clear hp
    induction hr with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail h
  · rintro ⟨a, b, hr, hp⟩
    have : ∀ ab, Relation.ReflTransGen (BitStep W) ((s 0).1, (s 1).1) ab →
        ∃ t : Fin 2 → Fin N, Relation.ReflTransGen
          (fun xs ys : Fin 2 → Fin N => BitStep W ((xs 0).1, (xs 1).1) ((ys 0).1, (ys 1).1)) s t ∧
          (t 0).1 = ab.1 ∧ (t 1).1 = ab.2 := by
      intro ab hr
      induction hr with
      | refl => exact ⟨s, .refl, rfl, rfl⟩
      | @tail ab' ab'' _ h ih =>
        obtain ⟨t, ht, h1, h2⟩ := ih
        have hb := h
        obtain ⟨e1, e2, -⟩ := h
        refine ⟨![⟨ab''.1, by have := (t 0).2; omega⟩, ⟨ab''.2, by have := (t 1).2; omega⟩],
          ht.tail ?_, rfl, rfl⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [h1, h2]; exact hb
    obtain ⟨t, ht, h1, h2⟩ := this _ hr
    exact ⟨t, ht, by rw [h1, h2]; exact hp⟩

/-- Equality of the numbers ending at two positions, by transitive closure. -/
theorem Def.eqAny {α : Type} (x y : α) :
    Def TS C (fun i v => ∃ a b, Relation.ReflTransGen (BitStep (W S n i)) ((v x).1, (v y).1) (a, b) ∧
      StartOK (W S n i) a ∧ StartOK (W S n i) b) := by
  have htc := (Def.bitStepBody (S := S) (n := n) (C := C) (β := α ⊕ Fin 2)).tc
    ![Sum.inl x, Sum.inl y] ![Sum.inr 0, Sum.inr 1]
  have h := (htc.and ((Def.startOK (Sum.inr 0)).and (Def.startOK (Sum.inr 1)))).exFin
  refine h.congr fun i _ v => ?_
  have e1 : ∀ (xs ys : Fin 2 → Fin (tokStruct S n i).size) (j : Fin 2),
      TC.pair xs ys (Fin.cast (Nat.two_mul 2).symm (Fin.castAdd 2 j)) = xs j :=
    fun xs ys j => congrFun (TC.left_pair xs ys) j
  have e2 : ∀ (xs ys : Fin 2 → Fin (tokStruct S n i).size) (j : Fin 2),
      TC.pair xs ys (Fin.cast (Nat.two_mul 2).symm (Fin.natAdd 2 j)) = ys j :=
    fun xs ys j => congrFun (TC.right_pair xs ys) j
  simp only [Sum.elim_inr, e1, e2]
  have hs : (Sum.elim v (fun w => w) ∘ ![Sum.inl x, Sum.inl y] : Fin 2 → _) = ![v x, v y] := by
    funext j; fin_cases j <;> rfl
  have := rtg_transfer (W S n i) ![v x, v y]
    (fun a b => StartOK (W S n i) a ∧ StartOK (W S n i) b)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
  rw [← this]
  constructor
  · rintro ⟨w, hr, h1, h2⟩
    refine ⟨w, ?_, h1, h2⟩
    have e2 : (Sum.elim v w ∘ ![Sum.inl x, Sum.inl y] : Fin 2 → _) = ![v x, v y] := by
      funext j; fin_cases j <;> rfl
    have e3 : (Sum.elim v w ∘ ![Sum.inr 0, Sum.inr 1] : Fin 2 → _) = w := by
      funext j; fin_cases j <;> rfl
    rw [e2, e3] at hr
    exact hr
  · rintro ⟨w, hr, h1, h2⟩
    refine ⟨w, ?_, h1, h2⟩
    have e2 : (Sum.elim v w ∘ ![Sum.inl x, Sum.inl y] : Fin 2 → _) = ![v x, v y] := by
      funext j; fin_cases j <;> rfl
    have e3 : (Sum.elim v w ∘ ![Sum.inr 0, Sum.inr 1] : Fin 2 → _) = w := by
      funext j; fin_cases j <;> rfl
    rw [e2, e3]
    exact hr

/-! ### Values of positions -/

section Items

variable {K : ℕ} {items : List (Item K)}

theorem endP_inj {m m' : ℕ} {tg tg' : Tag K} {x x' : ℕ}
    (hm : items[m]? = some (.num tg x)) (hm' : items[m']? = some (.num tg' x'))
    (h : endP items m x = endP items m' x') : m = m' ∧ x = x' := by
  have h1 := lt_of_getElem?_some hm
  have h2 := lt_of_getElem?_some hm'
  rw [List.getElem?_eq_getElem h1, Option.some.injEq] at hm
  rw [List.getElem?_eq_getElem h2, Option.some.injEq] at hm'
  have := st_unique (items.map Item.block) (m := m) (m' := m') (o := x.bits.length)
    (o' := x'.bits.length) (by simpa using h1) (by simpa using h2)
    (by simp [hm, Item.block]) (by simp [hm', Item.block]) h
  obtain ⟨rfl, -⟩ := this
  rw [hm] at hm'
  simp only [Item.num.injEq] at hm'
  exact ⟨rfl, hm'.2⟩

theorem endP_lt_iff {m m' : ℕ} {tg tg' : Tag K} {x x' : ℕ}
    (hm : items[m]? = some (.num tg x)) (hm' : items[m']? = some (.num tg' x')) :
    endP items m x < endP items m' x' ↔ m < m' := by
  have h1 := lt_of_getElem?_some hm
  have h2 := lt_of_getElem?_some hm'
  have e1 := hm
  have e2 := hm'
  rw [List.getElem?_eq_getElem h1, Option.some.injEq] at e1
  rw [List.getElem?_eq_getElem h2, Option.some.injEq] at e2
  have hb1 : x.bits.length < ((items.map Item.block)[m]'(by simpa using h1)).length := by
    simp [List.getElem_map, e1, Item.block]
  have hb2 : x'.bits.length < ((items.map Item.block)[m']'(by simpa using h2)).length := by
    simp [List.getElem_map, e2, Item.block]
  constructor
  · intro h
    by_contra hc
    rcases Nat.lt_or_ge m' m with h3 | h3
    · have := st_lt_st (items.map Item.block) h3 (by simpa using h2) _ hb2
      simp only [endP, stI] at h; omega
    · have : m = m' := by omega
      subst this
      rw [e1] at e2; simp only [Item.num.injEq] at e2
      rw [e2.2] at h; omega
  · intro h
    have := st_lt_st (items.map Item.block) h (by simpa using h1) _ hb1
    simp only [endP, stI]; omega

open Classical in
/-- The value of the number ending at a position. -/
noncomputable def valAt (items : List (Item K)) (p : ℕ) : ℕ :=
  if h : ∃ x m tg, items[m]? = some (.num tg x) ∧ p = endP items m x then h.choose else 0

theorem valAt_eq {m : ℕ} {tg : Tag K} {x : ℕ} (hm : items[m]? = some (.num tg x)) :
    valAt items (endP items m x) = x := by
  have h : ∃ x' m' tg', items[m']? = some (.num tg' x') ∧ endP items m x = endP items m' x' :=
    ⟨x, m, tg, hm, rfl⟩
  classical
  rw [valAt, dif_pos h]
  obtain ⟨m', tg', hm', he⟩ := h.choose_spec
  exact (endP_inj hm hm' he).2.symm

theorem const_iff (hwf : ∀ it ∈ items, it.WF) {m : ℕ} {tg : Tag K} {x : ℕ}
    (hm : items[m]? = some (.num tg x)) (c : ℕ) :
    (∃ a, StartOK (word items) a ∧ a + c.bits.length = endP items m x ∧
      ∀ j (hj : j < c.bits.length), (word items)[a + j]? = some (.bit c.bits[j])) ↔ x = c := by
  have hml := lt_of_getElem?_some hm
  constructor
  · rintro ⟨a, ha, he, hb⟩
    simp only [endP] at he
    have hL : c.bits.length = x.bits.length := by
      rcases lt_trichotomy c.bits.length x.bits.length with h | h | h
      · exfalso
        exact ha (stI items m + (x.bits.length - c.bits.length - 1)) _ (by omega)
          (word_bit_at hwf hm _ (by omega))
      · exact h
      · exfalso
        have := hb (c.bits.length - x.bits.length - 1) (by omega)
        exact not_bit_before_stI hwf m hml _ (by omega) _ this
    have ha' : a = stI items m := by omega
    subst ha'
    apply nat_bits_injective
    apply List.ext_getElem hL.symm
    intro j h1 h2
    have := hb j h2
    rw [word_bit_at hwf hm j h1, Option.some.injEq, Tok.bit.injEq] at this
    exact this
  · rintro rfl
    refine ⟨stI items m, fun z c hz => not_bit_before_stI hwf m hml z hz c, rfl,
      fun j hj => word_bit_at hwf hm j hj⟩

end Items

theorem Def.constAt {α : Type} (c : ℕ) (x : α) :
    Def TS C (fun i v => ∃ a, StartOK (W S n i) a ∧ a + c.bits.length = (v x).1 ∧
      ∀ j (hj : j < c.bits.length), (W S n i)[a + j]? = some (.bit c.bits[j])) := by
  have hq : ∀ j : Fin c.bits.length, Def TS C (fun i (w : (α ⊕ Fin 1) ⊕ Fin 1 → _) =>
      (w (.inl (.inr 0))).1 + j.1 = (w (.inr 0)).1 ∧
        (W S n i)[(w (.inr 0)).1]? = some (.bit c.bits[j])) :=
    fun j => (Def.addConst (Sum.inl (Sum.inr 0) : (α ⊕ Fin 1) ⊕ Fin 1) (Sum.inr 0) j.1).and
      (Def.tok _ _)
  have h := ((Def.startOK (S := S) (n := n) (C := C) (Sum.inr 0 : α ⊕ Fin 1)).and
    ((Def.addConst (Sum.inr 0) (Sum.inl x) c.bits.length).and
    (Def.finAll fun j => (hq j).exFin))).exFin
  refine h.congr fun i _ v => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨w, h1, h2, h3⟩
    refine ⟨(w 0).1, h1, h2, fun j hj => ?_⟩
    obtain ⟨q, hq1, hq2⟩ := h3 ⟨j, hj⟩
    rw [hq1]; exact hq2
  · rintro ⟨a, h1, h2, h3⟩
    have ha : a < (tokStruct S n i).size := by have := (v x).2; omega
    refine ⟨fun _ => ⟨a, ha⟩, h1, h2, fun j => ⟨fun _ => ⟨a + j.1, ?_⟩, rfl, h3 j.1 j.2⟩⟩
    have := (v x).2; omega

end PGQ
