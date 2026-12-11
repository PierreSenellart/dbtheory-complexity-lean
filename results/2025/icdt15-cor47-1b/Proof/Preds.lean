import Proof.Logic

/-!
# Derived formulas on words and their meaning

Each formula builder comes with a lemma giving its satisfaction on the positions of a word
in terms of the closed forms of `Proof.Parse` (phases, blocks, values, tuples, facts).
-/

set_option linter.style.haveILetI false

noncomputable section

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Spec Classical

variable {b : ℕ}

/-- Formulas with one distinguished variable, for any type of variables. -/
abbrev Pred1 (b : ℕ) : Type 1 := ∀ {β : Type}, β → (Lk b).Formula β

section Builders

variable {α : Type}

/-- A marker. -/
def markF (y : α) : (Lk b).Formula α :=
  letF .close y ⊔ letF .qend y ⊔ letF .pend y ⊔ letF .nend y

/-- No position strictly between `x` and `y` satisfies `P`. -/
def noInF (P : Pred1 b) (x y : α) : (Lk b).Formula α :=
  allF (∼(ltF (Sum.inl x) (Sum.inr ()) ⊓ ltF (Sum.inr ()) (Sum.inl y) ⊓ P (Sum.inr ())))

/-- The last marker before `x` is `c`. -/
def lastIsF (c : Letter) (x : α) : (Lk b).Formula α :=
  exF (ltF (Sum.inr ()) (Sum.inl x) ⊓ letF c (Sum.inr ()) ⊓
    noInF (fun y => markF y) (Sum.inr ()) (Sum.inl x))

/-- A fact close. -/
def factCloseF (x : α) : (Lk b).Formula α :=
  letF .close x ⊓ (lastIsF .close x ⊔ lastIsF .qend x)

/-- The head close. -/
def headCloseF (x : α) : (Lk b).Formula α :=
  letF .close x ⊓ ∼(exF (ltF (Sum.inr ()) (Sum.inl x) ⊓ markF (Sum.inr ())))

/-- A positive example close. -/
def posCloseF (x : α) : (Lk b).Formula α := letF .close x ⊓ lastIsF .pend x

/-- A negative example close. -/
def negCloseF (x : α) : (Lk b).Formula α := letF .close x ⊓ lastIsF .nend x

/-- A reset of the facts. -/
def factsResetF (x : α) : (Lk b).Formula α := letF .qend x ⊔ posCloseF x ⊔ negCloseF x

/-- An entry digit. -/
def isDF (x : α) : (Lk b).Formula α := letF .d0 x ⊔ letF .d1 x

/-- A symbol digit. -/
def isSF (x : α) : (Lk b).Formula α := letF .s0 x ⊔ letF .s1 x

/-- A `sep`. -/
def sepF (x : α) : (Lk b).Formula α := letF .sep x

/-- A `close`. -/
def closeF (x : α) : (Lk b).Formula α := letF .close x

/-- A `qend`. -/
def qF (x : α) : (Lk b).Formula α := letF .qend x

/-- `x` belongs to the block before `p`. -/
def inBlkF (D B : Pred1 b) (x p : α) : (Lk b).Formula α := D x ⊓ ltF x p ⊓ noInF B x p

/-- `x'` is the predecessor of `x` in its block. -/
def prevF (D B : Pred1 b) (x' x : α) : (Lk b).Formula α :=
  ltF x' x ⊓ D x' ⊓ noInF B x' x ⊓ noInF D x' x

/-- `x` is first in its block. -/
def firstF (D B : Pred1 b) (x : α) : (Lk b).Formula α :=
  ∼(exF (inBlkF D B (Sum.inr ()) (Sum.inl x)))

end Builders

/-- The alignment relation `k` is "same index in the block". -/
def alOKF (k : Fin 3) (D B : Pred1 b) : (Lk b).Formula Empty :=
  let x : Empty ⊕ Fin 2 := Sum.inr 0
  let y : Empty ⊕ Fin 2 := Sum.inr 1
  let x' : (Empty ⊕ Fin 2) ⊕ Fin 2 := Sum.inr 0
  let y' : (Empty ⊕ Fin 2) ⊕ Fin 2 := Sum.inr 1
  Formula.iAlls (Fin 2)
    ((alF k x y).imp (D x ⊓ D y) ⊓
      ((D x ⊓ D y).imp ((alF k x y).iff ((firstF D B x ⊓ firstF D B y) ⊔
        Formula.iExs (Fin 2) (prevF D B x' (Sum.inl x) ⊓ prevF D B y' (Sum.inl y) ⊓
          alF k x' y')))))

section Sat

variable {w : List Letter} {ρ : (blockB b).Assignment (Fin w.length)} {α : Type}

theorem lt_of_ne_stop {i : ℕ} (h : lt w i ≠ .stop) : i < w.length := by
  by_contra h'
  apply h
  simp [lt, List.getElem?_eq_none (by omega : w.length ≤ i)]

@[simp] theorem sat_markF (y : α) (v : α → Fin w.length) :
    Sat b w ρ (markF y) v ↔ Mk w (v y) := by
  simp [markF, Mk, IsMarkL, or_assoc]

theorem sat_noInF (P : Pred1 b) (Pn : ℕ → Prop)
    (hP : ∀ {β : Type} (v : β → Fin w.length) (y : β), Sat b w ρ (P y) v ↔ Pn (v y))
    (x y : α) (v : α → Fin w.length) :
    Sat b w ρ (noInF P x y) v ↔ noIn Pn (v x) (v y) := by
  simp only [noInF, sat_allF, sat_not, sat_inf, sat_ltF, Sum.elim_inl, Sum.elim_inr, hP]
  constructor
  · intro h j h1 h2 hj
    exact h ⟨j, by have := (v y).2; omega⟩ ⟨⟨h1, h2⟩, hj⟩
  · rintro h j ⟨⟨h1, h2⟩, hj⟩
    exact h j h1 h2 hj

@[simp] theorem sat_lastIsF (c : Letter) (x : α) (v : α → Fin w.length) :
    Sat b w ρ (lastIsF c x) v ↔ LastIs w c (v x) := by
  simp only [lastIsF, sat_exF, sat_inf, sat_ltF, sat_letF, Sum.elim_inl, Sum.elim_inr,
    sat_noInF (fun y => markF y) (Mk w) (fun v y => sat_markF y v)]
  unfold LastIs
  constructor
  · rintro ⟨y, ⟨h1, h2⟩, h3⟩; exact ⟨y, h1, h2, h3⟩
  · rintro ⟨y, h1, h2, h3⟩; exact ⟨⟨y, by have := (v x).2; omega⟩, ⟨h1, h2⟩, h3⟩

@[simp] theorem sat_factCloseF (x : α) (v : α → Fin w.length) :
    Sat b w ρ (factCloseF x) v ↔ FactClose w (v x) := by
  simp [factCloseF, factClose_iff]

@[simp] theorem sat_headCloseF (x : α) (v : α → Fin w.length) :
    Sat b w ρ (headCloseF x) v ↔ HeadClose w (v x) := by
  simp only [headCloseF, sat_inf, sat_letF, sat_not, sat_exF, sat_ltF, sat_markF, Sum.elim_inl,
    Sum.elim_inr, headClose_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun y hy hm => h2 ⟨⟨y, by have := (v x).2; omega⟩, hy, hm⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun ⟨y, hy, hm⟩ => h2 y hy hm⟩

@[simp] theorem sat_posCloseF (x : α) (v : α → Fin w.length) :
    Sat b w ρ (posCloseF x) v ↔ PosClose w (v x) := by
  simp [posCloseF, posClose_iff]

@[simp] theorem sat_negCloseF (x : α) (v : α → Fin w.length) :
    Sat b w ρ (negCloseF x) v ↔ NegClose w (v x) := by
  simp [negCloseF, negClose_iff]

@[simp] theorem sat_factsResetF (x : α) (v : α → Fin w.length) :
    Sat b w ρ (factsResetF x) v ↔ FactsReset w (v x) := by
  simp [factsResetF, FactsReset, or_assoc]

@[simp] theorem sat_isDF (x : α) (v : α → Fin w.length) :
    Sat b w ρ (isDF x) v ↔ IsD w (v x) := by simp [isDF, IsD]

@[simp] theorem sat_isSF (x : α) (v : α → Fin w.length) :
    Sat b w ρ (isSF x) v ↔ IsS w (v x) := by simp [isSF, IsS]

@[simp] theorem sat_sepF (x : α) (v : α → Fin w.length) :
    Sat b w ρ (sepF x) v ↔ IsSep w (v x) := by simp [sepF, IsSep]

@[simp] theorem sat_closeF (x : α) (v : α → Fin w.length) :
    Sat b w ρ (closeF x) v ↔ IsClose w (v x) := by simp [closeF, IsClose]

@[simp] theorem sat_qF (x : α) (v : α → Fin w.length) :
    Sat b w ρ (qF x) v ↔ IsQ w (v x) := by simp [qF, IsQ]

/-- A formula builder meaning a predicate on positions. -/
def Means (P : Pred1 b) (Pn : ℕ → Prop) (w : List Letter)
    (ρ : (blockB b).Assignment (Fin w.length)) : Prop :=
  ∀ {β : Type} (v : β → Fin w.length) (y : β), Sat b w ρ (P y) v ↔ Pn (v y)

theorem sat_inBlkF {D B : Pred1 b} {Dn Bn : ℕ → Prop} (hD : ∀ {β : Type} (v : β → Fin w.length) (y : β), Sat b w ρ (D y) v ↔ Dn (v y))
    (hB : ∀ {β : Type} (v : β → Fin w.length) (y : β), Sat b w ρ (B y) v ↔ Bn (v y)) (x p : α) (v : α → Fin w.length) :
    Sat b w ρ (inBlkF D B x p) v ↔ (v x : ℕ) ∈ blk Dn Bn (v p) := by
  simp only [inBlkF, sat_inf, sat_ltF, hD, sat_noInF B Bn hB, mem_blk]
  tauto

theorem sat_prevF {D B : Pred1 b} {Dn Bn : ℕ → Prop} (hD : ∀ {β : Type} (v : β → Fin w.length) (y : β), Sat b w ρ (D y) v ↔ Dn (v y))
    (hB : ∀ {β : Type} (v : β → Fin w.length) (y : β), Sat b w ρ (B y) v ↔ Bn (v y)) (x' x : α) (v : α → Fin w.length) :
    Sat b w ρ (prevF D B x' x) v ↔ Prev Dn Bn (v x') (v x) := by
  simp only [prevF, sat_inf, sat_ltF, hD, sat_noInF B Bn hB, sat_noInF D Dn hD, Prev]
  tauto

theorem sat_firstF {D B : Pred1 b} {Dn Bn : ℕ → Prop} (hD : ∀ {β : Type} (v : β → Fin w.length) (y : β), Sat b w ρ (D y) v ↔ Dn (v y))
    (hB : ∀ {β : Type} (v : β → Fin w.length) (y : β), Sat b w ρ (B y) v ↔ Bn (v y)) (x : α) (v : α → Fin w.length) :
    Sat b w ρ (firstF D B x) v ↔ blk Dn Bn (v x) = [] := by
  simp only [firstF, sat_not, sat_exF, sat_inBlkF hD hB, Sum.elim_inl, Sum.elim_inr,
    List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h y hy
    exact h ⟨⟨y, by have := (mem_blk.mp hy).1; have := (v x).2; omega⟩, hy⟩
  · rintro h ⟨y, hy⟩
    exact h _ hy

/-- The alignment `k` is correct. -/
def AlRight (k : Fin 3) (Dn Bn : ℕ → Prop) (ρ : (blockB b).Assignment (Fin w.length)) : Prop :=
  ∀ x y : Fin w.length, ρ (Sum.inl k) ![x, y] ↔ Dn x ∧ Dn y ∧ bidx Dn Bn x = bidx Dn Bn y

theorem sat_alOKF (k : Fin 3) {D B : Pred1 b} {Dn Bn : ℕ → Prop} (hD : ∀ {β : Type} (v : β → Fin w.length) (y : β), Sat b w ρ (D y) v ↔ Dn (v y))
    (hB : ∀ {β : Type} (v : β → Fin w.length) (y : β), Sat b w ρ (B y) v ↔ Bn (v y)) (hDB : ∀ y, Dn y → ¬ Bn y) (hDl : ∀ y, Dn y → y < w.length)
    (v : Empty → Fin w.length) :
    Sat b w ρ (alOKF k D B) v ↔ AlRight k Dn Bn ρ := by
  simp only [alOKF, sat_iAlls, sat_inf, sat_imp, sat_iff, sat_sup, sat_iExs, sat_alF, hD,
    sat_firstF hD hB, sat_prevF hD hB, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h
    -- the relation on ℕ
    let R : ℕ → ℕ → Prop := fun a c => ∃ ha : a < w.length, ∃ hc : c < w.length,
      ρ (Sum.inl k) ![⟨a, ha⟩, ⟨c, hc⟩]
    have hR : ∀ x y, Dn x → Dn y → (R x y ↔ (blk Dn Bn x = [] ∧ blk Dn Bn y = []) ∨
        ∃ x' y', Prev Dn Bn x' x ∧ Prev Dn Bn y' y ∧ R x' y') := by
      intro x y hx hy
      have hxl := hDl x hx
      have hyl := hDl y hy
      have := (h ![⟨x, hxl⟩, ⟨y, hyl⟩]).2 ⟨hx, hy⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
      constructor
      · rintro ⟨_, _, hr⟩
        rcases this.mp hr with h1 | ⟨i, ⟨h1, h2⟩, h3⟩
        · exact Or.inl h1
        · right
          exact ⟨i 0, i 1, h1, h2, (i 0).2, (i 1).2, h3⟩
      · rintro (h1 | ⟨x', y', h1, h2, ha, hc, h3⟩)
        · exact ⟨hxl, hyl, this.mpr (Or.inl h1)⟩
        · refine ⟨hxl, hyl, this.mpr (Or.inr ⟨![⟨x', ha⟩, ⟨y', hc⟩], ⟨h1, h2⟩, ?_⟩)⟩
          simpa using h3
    have key := align_unique hDB R hR
    intro x y
    constructor
    · intro hr
      have hd := (h ![x, y]).1 (by simpa using hr)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hd
      exact ⟨hd.1, hd.2, (key x y hd.1 hd.2).mp ⟨x.2, y.2, hr⟩⟩
    · rintro ⟨hx, hy, he⟩
      obtain ⟨_, _, hr⟩ := (key x y hx hy).mpr he
      exact hr
  · intro h i
    have h' := h (i 0) (i 1)
    refine ⟨fun hr => ⟨(h'.mp hr).1, (h'.mp hr).2.1⟩, fun ⟨hx, hy⟩ => ?_⟩
    rw [h', align_spec hDB]
    simp only [hx, hy, true_and]
    constructor
    · rintro (h1 | ⟨x', y', h1, h2, h3⟩)
      · exact Or.inl h1
      · right
        refine ⟨![⟨x', by have := h1.1; have := (i 0).2; omega⟩,
          ⟨y', by have := h2.1; have := (i 1).2; omega⟩], ⟨h1, h2⟩, ?_⟩
        exact (h _ _).mpr ⟨h1.2.1, h2.2.1, h3⟩
    · rintro (h1 | ⟨j, ⟨h1, h2⟩, h3⟩)
      · exact Or.inl h1
      · right
        exact ⟨j 0, j 1, h1, h2, ((h _ _).mp h3).2.2⟩

end Sat

end Proof

end
