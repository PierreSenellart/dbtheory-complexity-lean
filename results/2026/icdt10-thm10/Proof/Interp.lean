import Proof.CoreThm
import DescriptiveComplexity.OrderWalk
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Problems.ThreeColorability.Defs

/-!
# The reduction as an ordered first-order interpretation

From an ordered graph `A` (the input of 3-colorability), we interpret, with dimension `3`,
the structure encoding the instance of `SchedProof.coreFrame`:

* `(txn, (v, v, v))` is the transaction of `v` (other `txn` elements are empty
  transactions);
* `(op k, (v, a, b))` is the operation of the transaction of `v` at slot `(k, a, b)`; slots
  are ordered lexicographically, using the order of `A`;
* `(sh k, (a, b, a))` is the shared object of the edge `(a, b)` in block `k`, and
  `(pr k, (v, a, b))` the fresh object of the operation `(op k, (v, a, b))`; objects are
  written with a single bit, set at their position element;
* `(bnd k, (a, b, a))` and `(bx j, (m, m, m))`, `m` the minimum, form the bound set, of
  cardinality `3 n² + 2`. The remaining elements of these tags are (unused) positions.
-/

namespace SchedProof

open FirstOrder Language Structure DescriptiveComplexity Spec

/-- The tags of the interpretation. -/
inductive RTag : Type
  | txn : RTag
  | op : Fin 3 → RTag
  | sh : Fin 3 → RTag
  | pr : Fin 3 → RTag
  | bnd : Fin 3 → RTag
  | bx : Fin 2 → RTag
  deriving DecidableEq

/-- The tags, as a sum type. -/
def rtagEquiv : RTag ≃ Unit ⊕ Fin 3 ⊕ Fin 3 ⊕ Fin 3 ⊕ Fin 3 ⊕ Fin 2 where
  toFun
    | .txn => .inl ()
    | .op k => .inr (.inl k)
    | .sh k => .inr (.inr (.inl k))
    | .pr k => .inr (.inr (.inr (.inl k)))
    | .bnd k => .inr (.inr (.inr (.inr (.inl k))))
    | .bx j => .inr (.inr (.inr (.inr (.inr j))))
  invFun
    | .inl () => .txn
    | .inr (.inl k) => .op k
    | .inr (.inr (.inl k)) => .sh k
    | .inr (.inr (.inr (.inl k))) => .pr k
    | .inr (.inr (.inr (.inr (.inl k)))) => .bnd k
    | .inr (.inr (.inr (.inr (.inr j)))) => .bx j
  left_inv t := by cases t <;> rfl
  right_inv x := by rcases x with _ | _ | _ | _ | _ | _ <;> rfl

instance : Finite RTag := Finite.of_equiv _ rtagEquiv.symm

instance : Nonempty RTag := ⟨.txn⟩

/-- The adjacency symbol over the ordered expansion of graphs. -/
abbrev oAdj : (Language.graph.sum Language.order).Relations 2 := Sum.inl Language.adj

/-- The ordered language of graphs. -/
abbrev GOrd : Language := Language.graph.sum Language.order

/-- `u` is the tuple `(m, m, m)` with `m` the minimum. -/
noncomputable def bxF {α : Type} (x y z : α) : GOrd.Formula α :=
  fo%[x, y, z] x ≐ y ∧ y ≐ z ∧ minF⟨x⟩

/-- The order of slots `(k, x₁, x₂) < (k', y₁, y₂)`, the block indices `k, k'` being
static. -/
noncomputable def slotLtF {α : Type} (k k' : Fin 3) (x₁ x₂ y₁ y₂ : α) : GOrd.Formula α :=
  if k < k' then ⊤ else if k = k' then
    ltF x₁ y₁ ⊔ (Term.equal (Term.var x₁) (Term.var y₁) ⊓ ltF x₂ y₂) else ⊥

/-- The slot `(x₁, x₂)` is an edge containing `x₀`. -/
noncomputable def incF {α : Type} (x₀ x₁ x₂ : α) : GOrd.Formula α :=
  fo%[x₀, x₁, x₂] oAdj(x₁, x₂) ∧ (x₀ ≐ x₁ ∨ x₀ ≐ x₂)

/-- The interpretation. -/
noncomputable def schedInterp : FOInterpretation GOrd Spec.L RTag 3 where
  relFormula {n} R :=
    match n, R with
    | _, .txn => fun t => match t 0 with
      | .txn => ⊤
      | _ => ⊥
    | _, .op => fun t => match t 0 with
      | .op _ => ⊤
      | _ => ⊥
    | _, .pos => fun t => match t 0 with
      | .sh _ => ⊤
      | .pr _ => ⊤
      | .bnd _ => fo%⟨u⟩ ¬ u[2] ≐ u
      | .bx _ => fo%⟨u⟩ ¬ bxF⟨u, u[1], u[2]⟩
      | _ => ⊥
    | _, .bound => fun t => match t 0 with
      | .bnd _ => fo%⟨u⟩ u[2] ≐ u
      | .bx _ => fo%⟨u⟩ bxF⟨u, u[1], u[2]⟩
      | _ => ⊥
    | _, .inTxn => fun t => match t 0, t 1 with
      | .op _, .txn => fo%⟨u, v⟩ u ≐ v ∧ v[1] ≐ v ∧ v[2] ≐ v
      | _, _ => ⊥
    | _, .prec => fun t => match t 0, t 1 with
      | .op k, .op k' => fo%⟨u, v⟩ u ≐ v ∧ (slotLtF k k')⟨u[1], u[2], v[1], v[2]⟩
      | _, _ => ⊥
    | _, .write => fun t => match t 0 with
      | .op _ => ⊤
      | _ => ⊥
    | _, .bit => fun t => match t 0, t 1 with
      | .op k, .sh k' => fo%⟨u, v⟩ incF⟨u, u[1], u[2]⟩ ∧ v ≐ u[1] ∧ v[1] ≐ u[2] ∧
          v[2] ≐ u[1] ∧ ((if k' = 0 then u[1] ≐ u[2] else ⊥ᶠ) ∨
            (if k' = k then ¬ u[1] ≐ u[2] else ⊥ᶠ))
      | .op k, .pr k' => fo%⟨u, v⟩ if k' = k then
          ¬ incF⟨u, u[1], u[2]⟩ ∧ v ≐ u ∧ v[1] ≐ u[1] ∧ v[2] ≐ u[2] else ⊥ᶠ
      | _, _ => ⊥

section Char

variable {A : Type} [Language.graph.Structure A] [LinearOrder A]

/-- The adjacency of the input graph. -/
def gAdj (a b : A) : Prop := RelMap Language.adj ![a, b]

theorem realize_bxF {α : Type} {v : α → A} (x y z : α) :
    (bxF x y z).Realize v ↔ v x = v y ∧ v y = v z ∧ ∀ a, v x ≤ a := by
  simp [bxF]

theorem realize_incF {α : Type} {v : α → A} (x₀ x₁ x₂ : α) :
    (incF x₀ x₁ x₂).Realize v ↔ gAdj (v x₁) (v x₂) ∧ (v x₀ = v x₁ ∨ v x₀ = v x₂) := by
  simp [incF, gAdj, Formula.realize_rel₂]

theorem realize_slotLtF {α : Type} {v : α → A} (k k' : Fin 3) (x₁ x₂ y₁ y₂ : α) :
    (slotLtF k k' x₁ x₂ y₁ y₂).Realize v ↔
      k < k' ∨ (k = k' ∧ (v x₁ < v y₁ ∨ (v x₁ = v y₁ ∧ v x₂ < v y₂))) := by
  unfold slotLtF
  split_ifs with h1 h2
  · simp [h1]
  · subst h2
    simp
  · simp only [Formula.realize_bot, false_iff, not_or, not_and]
    exact ⟨h1, fun h => absurd h h2⟩

theorem txn_iff (t : RTag) (w : Fin 3 → A) :
    SCTxn (A := schedInterp.Map A) (t, w) ↔ t = .txn := by
  change RelMap (M := schedInterp.Map A) scTxn ![(t, w)] ↔ _
  rw [FOInterpretation.relMap_map]
  cases t <;> simp [schedInterp]

theorem op_iff (t : RTag) (w : Fin 3 → A) :
    SCOp (A := schedInterp.Map A) (t, w) ↔ ∃ k, t = .op k := by
  change RelMap (M := schedInterp.Map A) scOp ![(t, w)] ↔ _
  rw [FOInterpretation.relMap_map]
  cases t <;> simp [schedInterp]

theorem pos_iff (t : RTag) (w : Fin 3 → A) :
    SCPos (A := schedInterp.Map A) (t, w) ↔ (∃ k, t = .sh k) ∨ (∃ k, t = .pr k) ∨
      ((∃ k, t = .bnd k) ∧ ¬ w 2 = w 0) ∨
      ((∃ j, t = .bx j) ∧ ¬ (w 0 = w 1 ∧ w 1 = w 2 ∧ ∀ a, w 0 ≤ a)) := by
  change RelMap (M := schedInterp.Map A) scPos ![(t, w)] ↔ _
  rw [FOInterpretation.relMap_map]
  cases t <;> simp [schedInterp, realize_bxF]

theorem bound_iff (t : RTag) (w : Fin 3 → A) :
    SCBound (A := schedInterp.Map A) (t, w) ↔
      ((∃ k, t = .bnd k) ∧ w 2 = w 0) ∨
      ((∃ j, t = .bx j) ∧ (w 0 = w 1 ∧ w 1 = w 2 ∧ ∀ a, w 0 ≤ a)) := by
  change RelMap (M := schedInterp.Map A) scBound ![(t, w)] ↔ _
  rw [FOInterpretation.relMap_map]
  cases t <;> simp [schedInterp, realize_bxF]

theorem inTxn_iff (t t' : RTag) (w w' : Fin 3 → A) :
    SCInTxn (A := schedInterp.Map A) (t, w) (t', w') ↔
      (∃ k, t = .op k) ∧ t' = .txn ∧ w 0 = w' 0 ∧ w' 1 = w' 0 ∧ w' 2 = w' 0 := by
  change RelMap (M := schedInterp.Map A) scInTxn ![(t, w), (t', w')] ↔ _
  rw [FOInterpretation.relMap_map]
  cases t <;> cases t' <;> simp [schedInterp]

theorem prec_iff (t t' : RTag) (w w' : Fin 3 → A) :
    SCPrec (A := schedInterp.Map A) (t, w) (t', w') ↔
      ∃ k k', t = .op k ∧ t' = .op k' ∧ w 0 = w' 0 ∧
        (k < k' ∨ (k = k' ∧ (w 1 < w' 1 ∨ (w 1 = w' 1 ∧ w 2 < w' 2)))) := by
  change RelMap (M := schedInterp.Map A) scPrec ![(t, w), (t', w')] ↔ _
  rw [FOInterpretation.relMap_map]
  cases t <;> cases t' <;> simp [schedInterp, realize_slotLtF]

theorem write_iff (t : RTag) (w : Fin 3 → A) :
    SCWrite (A := schedInterp.Map A) (t, w) ↔ ∃ k, t = .op k := by
  change RelMap (M := schedInterp.Map A) scWrite ![(t, w)] ↔ _
  rw [FOInterpretation.relMap_map]
  cases t <;> simp [schedInterp]

theorem fin3_ext {β : Type} {f g : Fin 3 → β} : f = g ↔ f 0 = g 0 ∧ f 1 = g 1 ∧ f 2 = g 2 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

/-- The position element of an object of the core frame. -/
def objPos : Slot A ⊕ (A × Slot A) → RTag × (Fin 3 → A)
  | .inl (k, a, b) => (.sh k, ![a, b, a])
  | .inr (v, k, a, b) => (.pr k, ![v, a, b])

omit [Language.graph.Structure A] [LinearOrder A] in
theorem objPos_injective : Function.Injective (objPos (A := A)) := by
  intro x y h
  rcases x with ⟨k, a, b⟩ | ⟨v, k, a, b⟩ <;> rcases y with ⟨k', a', b'⟩ | ⟨v', k', a', b'⟩ <;>
    simp only [objPos, Prod.mk.injEq, fin3_ext] at h
  · simp only [RTag.sh.injEq, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    obtain ⟨rfl, rfl, rfl, -⟩ := h
    rfl
  · exact absurd h.1 (by simp)
  · exact absurd h.1 (by simp)
  · simp only [RTag.pr.injEq, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    obtain ⟨rfl, rfl, rfl, h⟩ := h
    simp only [Matrix.cons_val, Fin.isValue] at h
    simp [h]

theorem ite_posI {c : Prop} {_ : Decidable c} {β : Type} {a b : β} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ite_negI {c : Prop} {_ : Decidable c} {β : Type} {a b : β} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

@[simp]
theorem realize_ite_bot {L : Language} {M α : Type} [L.Structure M] {c : Prop} [Decidable c]
    {φ : L.Formula α} {v : α → M} :
    (if c then φ else ⊥ : L.Formula α).Realize v ↔ c ∧ φ.Realize v := by
  split_ifs with h <;> simp [h]

theorem bit_op_iff (k : Fin 3) (t' : RTag) (w w' : Fin 3 → A) :
    SCBit (A := schedInterp.Map A) (.op k, w) (t', w') ↔
      (t', w') = objPos (obj gAdj (w 0) (k, w 1, w 2)) := by
  change RelMap (M := schedInterp.Map A) scBit ![(.op k, w), (t', w')] ↔ _
  rw [FOInterpretation.relMap_map]
  simp only [obj]
  by_cases hi : gAdj (w 1) (w 2) ∧ (w 0 = w 1 ∨ w 0 = w 2)
  · rw [ite_posI hi]
    cases t' with
    | sh k' =>
      simp [schedInterp, realize_incF, objPos, fin3_ext]
      by_cases hab : w 1 = w 2
      · rw [ite_posI hab]
        constructor
        · rintro ⟨-, h1, h2, h3, (⟨h4, -⟩ | ⟨-, h4⟩)⟩
          · exact ⟨h4, h1, h2, h3⟩
          · exact absurd hab h4
        · rintro ⟨h4, h1, h2, h3⟩
          exact ⟨hi, h1, h2, h3, Or.inl ⟨h4, hab⟩⟩
      · rw [ite_negI hab]
        constructor
        · rintro ⟨-, h1, h2, h3, (⟨-, h4⟩ | ⟨h4, -⟩)⟩
          · exact absurd h4 hab
          · exact ⟨h4, h1, h2, h3⟩
        · rintro ⟨h4, h1, h2, h3⟩
          exact ⟨hi, h1, h2, h3, Or.inr ⟨h4, hab⟩⟩
    | pr k' => by_cases hk : k' = k <;> simp [schedInterp, realize_incF, hi, hk, objPos]
    | _ => simp [schedInterp, objPos]
  · rw [ite_negI hi]
    cases t' with
    | sh k' =>
      simp [schedInterp, realize_incF, objPos, fin3_ext]
      exact fun h1 h2 => absurd ⟨h1, h2⟩ hi
    | pr k' =>
      simp [schedInterp, realize_incF, objPos, fin3_ext]
      intro _ _ _ _ h1
      exact ⟨fun h2 => hi ⟨h1, Or.inl h2⟩, fun h2 => hi ⟨h1, Or.inr h2⟩⟩
    | _ => simp [schedInterp, objPos]

theorem bit_not_op (t t' : RTag) (w w' : Fin 3 → A) (ht : ∀ k, t ≠ .op k) :
    ¬ SCBit (A := schedInterp.Map A) (t, w) (t', w') := by
  change ¬ RelMap (M := schedInterp.Map A) scBit ![(t, w), (t', w')]
  rw [FOInterpretation.relMap_map]
  cases t with
  | op k => exact absurd rfl (ht k)
  | _ => simp [schedInterp]

end Char

end SchedProof
