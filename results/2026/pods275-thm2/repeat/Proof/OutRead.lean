import Proof.OutWF
import Proof.ReadGen

/-!
# Reading the output: ranks of positions, names, decoded atoms
-/

namespace Proof

open Problem DescriptiveComplexity FinSat FirstOrder Language

section Read

variable {A : Type} [Language.finsat.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

theorem out_trans : ∀ x y z : Out A, Spec.Lt x y → Spec.Lt y z → Spec.Lt x z :=
  fun _ _ _ h1 h2 => posLt_trans h1 h2

theorem out_irr : ∀ x : Out A, ¬ Spec.Lt x x := fun _ h => posLt_irrefl _ h

theorem out_tot : ∀ x y : Out A, Spec.Pos x → Spec.Pos y → x = y ∨ Spec.Lt x y ∨ Spec.Lt y x := by
  intro x y hx hy
  rcases posLt_total hx hy with h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem rank_inj' {p q : Out A} (hp : Spec.Pos p) (hq : Spec.Pos q)
    (h : Spec.rank p = Spec.rank q) : p = q :=
  rank_inj out_trans out_irr out_tot hp hq h

/-- The slot position of an element. -/
noncomputable def slotE (a : A) : Out A := ⟨(.slot, slotTup a (amin A)), by
  show slotTup a (amin A) = slotTup (slotTup a (amin A) 0) (amin A)
  simp [slotTup]⟩

/-- The extra position. -/
noncomputable def extraE : Out A := ⟨(.extra, cTup (amin A)), rfl⟩

theorem slotTup_lt_iff (x y a0 : A) : toLex (slotTup x a0) < toLex (slotTup y a0) ↔ x < y := by
  have key : ∀ x y : A, x < y → toLex (slotTup x a0) < toLex (slotTup y a0) := by
    intro x y h
    exact ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), by simpa [slotTup] using h⟩
  constructor
  · intro h
    rcases lt_trichotomy x y with h' | rfl | h'
    · exact h'
    · exact absurd h (lt_irrefl _)
    · exact absurd h (lt_asymm (key _ _ h'))
  · exact key x y

theorem slot_eq (p : Out A) (h : p.1.1 = .slot) : p = slotE (p.1.2 0) := by
  obtain ⟨⟨t, w⟩, hd⟩ := p
  simp only at h
  subst h
  exact Subtype.ext (Prod.ext rfl hd)

theorem extra_eq (p : Out A) (h : p.1.1 = .extra) : p = extraE := by
  obtain ⟨⟨t, w⟩, hd⟩ := p
  simp only at h
  subst h
  exact Subtype.ext (Prod.ext rfl hd)

theorem posRank_zero {t : OT} (ht : t.isPos) (h : t.posRank = 0) : t = .slot :=
  OT.posRank_injective ht (by simp [OT.isPos]) (by rw [h]; rfl)

theorem lt_slot_iff (p : Out A) (a : A) :
    (Spec.Pos p ∧ Spec.Lt p (slotE a)) ↔ ∃ a', a' < a ∧ p = slotE a' := by
  constructor
  · rintro ⟨hp, -, -, h⟩
    rcases h with h | ⟨e, h⟩
    · exact absurd h (Nat.not_lt_zero _)
    · refine ⟨p.1.2 0, ?_, slot_eq p e⟩
      have := slot_eq p e
      rw [this] at h
      exact (slotTup_lt_iff _ _ _).mp h
  · rintro ⟨a', h, rfl⟩
    exact ⟨(pos_iff _).mpr trivial, (lt_iff _ _).mpr ⟨trivial, trivial,
      Or.inr ⟨rfl, (slotTup_lt_iff _ _ _).mpr h⟩⟩⟩

theorem rank_slotE (a : A) : Spec.rank (slotE a) = Nat.card {a' : A // a' < a} := by
  unfold Spec.rank
  refine Nat.card_congr
    { toFun := fun p => ⟨p.1.1.2 0, ?_⟩
      invFun := fun a' => ⟨slotE a'.1, (lt_slot_iff _ _).mpr ⟨a'.1, a'.2, rfl⟩⟩
      left_inv := ?_
      right_inv := fun a' => rfl }
  · obtain ⟨a', h, e⟩ := (lt_slot_iff _ _).mp p.2
    rw [e]; simpa [slotE, slotTup] using h
  · intro p
    obtain ⟨a', h, e⟩ := (lt_slot_iff _ _).mp p.2
    exact Subtype.ext (slot_eq p.1 (by rw [e]; rfl)).symm

theorem rank_extraE : Spec.rank (extraE : Out A) = Nat.card A := by
  unfold Spec.rank
  have key : ∀ p : Out A, (Spec.Pos p ∧ Spec.Lt p extraE) ↔ p.1.1 = .slot := by
    intro p
    constructor
    · rintro ⟨hp, -, -, h⟩
      rcases h with h | ⟨e, h⟩
      · exact posRank_zero hp (Nat.lt_one_iff.mp h)
      · exfalso
        rw [extra_eq p e] at h
        exact lt_irrefl _ h
    · intro h
      refine ⟨(pos_iff p).mpr (by rw [h]; trivial), (lt_iff _ _).mpr ⟨by rw [h]; trivial,
        trivial, Or.inl ?_⟩⟩
      rw [h]; simp [extraE, OT.posRank]
  refine Nat.card_congr
    { toFun := fun p => p.1.1.2 0
      invFun := fun a => ⟨slotE a, (key _).mpr rfl⟩
      left_inv := fun p => Subtype.ext (slot_eq p.1 ((key _).mp p.2)).symm
      right_inv := fun a => by simp [slotE, slotTup] }

variable (A) in
/-- The increasing enumeration of `A`. -/
noncomputable def ordE : Fin (Nat.card A) ≃o A :=
  @Fintype.orderIsoFinOfCardEq A _ (Fintype.ofFinite A) _
    (@Fintype.card_eq_nat_card A (Fintype.ofFinite A))

variable (A) in
/-- The elements of `A` in increasing order. -/
noncomputable def els : List A := List.ofFn (ordE A)

theorem mem_els (a : A) : a ∈ els A := by
  unfold els
  rw [List.mem_ofFn]
  exact ⟨(ordE A).symm a, by simp⟩

theorem els_length : (els A).length = Nat.card A := by simp [els]

theorem card_pos' : 0 < Nat.card A := Nat.card_pos

theorem ordE_zero : ordE A ⟨0, card_pos'⟩ = amin A := by
  refine le_antisymm ?_ (amin_le A _)
  rw [← (ordE A).apply_symm_apply (amin A), (ordE A).le_iff_le]
  exact Fin.zero_le _

open Classical in
theorem card_lt_ordE (j : Fin (Nat.card A)) : Nat.card {a' : A // a' < ordE A j} = j := by
  rw [Nat.card_congr ((ordE A).symm.toEquiv.subtypeEquiv (p := fun a' => a' < ordE A j)
    (q := fun i => i < j) (fun a' => by
    change a' < ordE A j ↔ (ordE A).symm a' < j
    rw [← (ordE A).symm.lt_iff_lt, OrderIso.symm_apply_apply]))]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have : (Finset.univ.filter fun i : Fin (Nat.card A) => i < j) = Finset.Iio j := by
    ext i; simp
  rw [this, Fin.card_Iio]

theorem rank_slot_ordE (j : Fin (Nat.card A)) : Spec.rank (slotE (ordE A j)) = j := by
  rw [rank_slotE, card_lt_ordE]

theorem ordE_ne_amin (j : Fin (Nat.card A)) (hj : j.1 ≠ 0) : ordE A j ≠ amin A := by
  rw [← ordE_zero]
  intro h
  exact hj (congrArg Fin.val ((ordE A).injective h))

open Classical in
/-- The name of a position (`2 ^ rank`). -/
noncomputable def nameOf (p : OT × Tup A) : ℕ :=
  if h : OutDom (amin A) p then 2 ^ Spec.rank (A := Out A) ⟨p, h⟩ else 0

/-- The concrete term of a term specification. -/
noncomputable def tmC : TSpec A → Problem.Term
  | .var b => .var (nameOf b)
  | .mars => .mars
  | .venus => .venus

theorem relPos_dom (x : OT × Tup A) : OutDom (amin A) (relPos (amin A) x) := by
  obtain ⟨t, w⟩ := x
  cases t <;> simp [relPos, symPos, OutDom]

theorem argT_var_dom {x : OT × Tup A} {o : Option A} {b : OT × Tup A}
    (h : argT (amin A) x o = .var b) : OutDom (amin A) b := by
  obtain ⟨t, w⟩ := x
  cases t <;> cases o <;> simp only [argT] at h <;>
    first
    | (cases h; simp [varPos, alPos, OutDom]; done)
    | (split_ifs at h <;> cases h <;> simp [varPos, alPos, OutDom]; done)
    | (split at h <;> cases h; simp [varPos, OutDom])
    | cases h

theorem hasArg_iff' (a p : Out A) (ha : a.1.1.isAtom) :
    Spec.HasArg a p ↔ p.1.1 = .slot ∨ (p.1.1 = .extra ∧ hasExtra (amin A) a.1.1 = true) := by
  rw [hasArg_iff]
  constructor
  · rintro ⟨-, o, ho⟩; exact argOf_slot_or_extra ho
  · rintro (h | ⟨h, he⟩)
    · exact ⟨ha, _, by unfold argOf; rw [h]⟩
    · exact ⟨ha, none, by unfold argOf; rw [h]; simp [he]⟩

theorem arity_eq (a : Out A) (ha : a.1.1.isAtom) :
    Spec.arity a = Nat.card A + (if hasExtra (amin A) a.1.1 = true then 1 else 0) := by
  classical
  unfold Spec.arity
  have hcard : Nat.card {u : Unit // hasExtra (amin A) a.1.1 = true} =
      if hasExtra (amin A) a.1.1 = true then 1 else 0 := by
    split_ifs with h
    · rw [Nat.card_eq_one_iff_unique]; exact ⟨inferInstance, ⟨⟨(), h⟩⟩⟩
    · rw [Finite.card_eq_zero_iff]; exact ⟨fun u => h u.2⟩
  rw [← hcard, ← Nat.card_sum]
  refine Nat.card_congr
    { toFun := fun p => if h : p.1.1.1 = .slot then .inl (p.1.1.2 0) else .inr ⟨(), ?_⟩
      invFun := fun s => match s with
        | .inl q => ⟨slotE q, (pos_iff _).mpr trivial, (hasArg_iff' _ _ ha).mpr (Or.inl rfl)⟩
        | .inr u => ⟨extraE, (pos_iff _).mpr trivial, (hasArg_iff' _ _ ha).mpr
            (Or.inr ⟨rfl, u.2⟩)⟩
      left_inv := ?_
      right_inv := ?_ }
  · rcases (hasArg_iff' _ _ ha).mp p.2.2 with h' | ⟨-, he⟩
    · exact absurd h' h
    · exact he
  · intro p
    by_cases h : p.1.1.1 = .slot
    · simp only [dif_pos h]
      exact Subtype.ext (slot_eq p.1 h).symm
    · simp only [dif_neg h]
      rcases (hasArg_iff' _ _ ha).mp p.2.2 with h' | ⟨h', -⟩
      · exact absurd h' h
      · exact Subtype.ext (extra_eq p.1 h').symm
  · rintro (q | u)
    · simp [slotE, slotTup]
    · simp [extraE]

/-- The position of rank `j` (for `j ≤ |A|`). -/
noncomputable def posAt (j : ℕ) : Out A :=
  if h : j < Nat.card A then slotE (ordE A ⟨j, h⟩) else extraE

theorem posAt_pos (j : ℕ) : Spec.Pos (posAt (A := A) j) := by
  unfold posAt; split_ifs <;> exact (pos_iff _).mpr trivial

theorem rank_posAt (j : ℕ) (hj : j ≤ Nat.card A) : Spec.rank (posAt (A := A) j) = j := by
  unfold posAt
  split_ifs with h
  · rw [rank_slot_ordE]
  · rw [rank_extraE]; omega

theorem kindAt_iff (K : Out A → Out A → Prop) (a : Out A) (j : ℕ) (hj : j ≤ Nat.card A) :
    Spec.KindAt K a j ↔ K a (posAt j) := by
  constructor
  · rintro ⟨p, hp, hr, hk⟩
    rw [← rank_posAt j hj] at hr
    rwa [rank_inj' hp (posAt_pos j) hr] at hk
  · intro h
    exact ⟨_, posAt_pos j, rank_posAt j hj, h⟩

theorem nameAt_eq (a : Out A) (j : ℕ) (hj : j ≤ Nat.card A) :
    Spec.nameAt a j = Spec.binVal (fun b => Spec.ArgBit a (posAt j) b) := by
  unfold Spec.nameAt
  congr 1
  funext b
  exact propext (kindAt_iff (fun a p => Spec.ArgBit a p b) a j hj)

/-- The argument index of the position of rank `j`. -/
noncomputable def oAt (j : ℕ) : Option A := if h : j < Nat.card A then some (ordE A ⟨j, h⟩) else none

theorem argOf_posAt (a : Out A) (j : ℕ) (hj : j < Spec.arity a) (ha : a.1.1.isAtom) :
    argOf (amin A) a.1 (posAt j).1 = some (oAt j) := by
  rw [arity_eq a ha] at hj
  unfold posAt oAt
  split_ifs with h
  · simp [argOf, slotE, slotTup]
  · have he : hasExtra (amin A) a.1.1 = true := by
      by_contra he; simp [he] at hj; omega
    simp [argOf, extraE, he]

theorem termAt_eq (a : Out A) (ha : a.1.1.isAtom) (j : ℕ) (hj : j < Spec.arity a) :
    Spec.termAt a j = tmC (argT (amin A) a.1 (oAt j)) := by
  classical
  have hjn : j ≤ Nat.card A := by rw [arity_eq a ha] at hj; split_ifs at hj <;> omega
  have hao := argOf_posAt a j hj ha
  unfold Spec.termAt
  simp only [kindAt_iff _ a j hjn, argVar_iff, argCnst_iff, argMars_iff, hao, Option.some.injEq,
    exists_eq_left', ha, true_and, false_and, exists_false, if_false]
  cases hT : argT (amin A) a.1 (oAt j) with
  | var b =>
    rw [if_pos ⟨b, rfl⟩, nameAt_eq a j hjn, tmC, nameOf, dif_pos (argT_var_dom hT)]
    congr 1
    refine binVal_single ((pos_iff _).mpr (argT_var_isPos hT)) fun p _ => ?_
    rw [argBit_iff, hao]
    simp only [Option.some.injEq, exists_eq_left', ha, true_and, hT, TSpec.var.injEq]
    exact ⟨fun h => Subtype.ext h.symm, fun h => by rw [h]⟩
  | mars => simp [tmC]
  | venus => simp [tmC]

theorem atomOf_eq (a : Out A) (ha : a.1.1.isAtom) :
    Spec.atomOf a = ⟨nameOf (relPos (amin A) a.1),
      (els A).map (fun q => tmC (argT (amin A) a.1 (some q))) ++
        (if hasExtra (amin A) a.1.1 = true then [tmC (argT (amin A) a.1 none)] else [])⟩ := by
  classical
  unfold Spec.atomOf
  congr 1
  · rw [nameOf, dif_pos (relPos_dom a.1)]
    refine binVal_single ((pos_iff _).mpr (relPos_isPos a.1)) fun p _ => ?_
    rw [relBit_iff]
    exact ⟨fun h => Subtype.ext h.2, fun h => ⟨ha, by rw [h]⟩⟩
  · rw [List.ofFn_congr (arity_eq a ha), List.ofFn_add]
    congr 1
    · rw [els, List.map_ofFn]
      refine List.ofFn_inj.mpr (funext fun i => ?_)
      simp only [Function.comp_apply]
      rw [termAt_eq a ha _ (Fin.isLt _)]
      simp [oAt]
    · split_ifs with he
      · simp only [List.ofFn_succ, List.ofFn_zero]
        rw [termAt_eq a ha _ (Fin.isLt _)]
        simp [oAt]
      · simp

end Read

end Proof
