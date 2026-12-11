import Proof.StrProg

/-!
# The interpretation defined by a string program, and its output
-/

namespace StrProg

open FirstOrder Language Structure DescriptiveComplexity

variable {L : FirstOrder.Language.{0, 0}}

namespace Prog

section Formulas

variable (D : ℕ)

/-- Clamped coordinates. -/
def cl (i : ℕ) : Fin (D + 1) := ⟨min i D, by omega⟩

/-- `x ≤ y` in the ordered expansion. -/
def leF {α : Type} (x y : α) : (L.sum Language.order).Formula α :=
  Relations.formula₂ (leSymb : (L.sum Language.order).Relations 2) (Term.var x) (Term.var y)

/-- `x < y`. -/
def ltF' {α : Type} (x y : α) : (L.sum Language.order).Formula α :=
  leF x y ⊓ ∼(Term.equal (Term.var x) (Term.var y))

/-- `x` is the least element. -/
noncomputable def isMinF {α : Type} (x : α) : (L.sum Language.order).Formula α :=
  Formula.iAlls (Fin 1) (leF (Sum.inl x) (Sum.inr 0))

/-- The filters along the path to a position. -/
def guard : {n : ℕ} → Prog L n → ℕ → (L.sum Language.order).Formula (Fin (D + 1))
  | _, .emit _, _ => ⊤
  | _, .nil, _ => ⊥
  | _, .seq p q, k => if k < size p then guard p k else guard q (k - size p)
  | _, .cond φ p, k => φ.relabel (fun i : Fin _ => cl D i.val) ⊓ guard p k
  | _, .loop φ p, k => φ.relabel (fun i : Fin _ => cl D i.val) ⊓ guard p k

/-- The order between two emitted elements, as a formula. -/
def ordF : {n : ℕ} → Prog L n → ℕ → ℕ → (L.sum Language.order).Formula (Fin 2 × Fin (D + 1))
  | _, .emit _, _, _ => ⊥
  | _, .nil, _, _ => ⊥
  | _, .seq p q, a, b =>
      if a < size p then (if b < size p then ordF p a b else ⊤)
      else (if b < size p then ⊥ else ordF q (a - size p) (b - size p))
  | _, .cond _ p, a, b => ordF p a b
  | n, .loop _ p, a, b =>
      ltF' ((0 : Fin 2), cl D n) ((1 : Fin 2), cl D n) ⊔
        (Term.equal (Term.var ((0 : Fin 2), cl D n)) (Term.var ((1 : Fin 2), cl D n)) ⊓
          ordF p a b)

/-- Coordinates beyond the depth of a position are the least element. -/
noncomputable def pinF (k : ℕ) : (L.sum Language.order).Formula (Fin (D + 1)) :=
  Formula.iInf fun j : Fin (D + 1) => if k ≤ j.val then isMinF j else ⊤

end Formulas

section FormulaSemantics

variable {A : Type} [L.Structure A] [LinearOrder A] {D : ℕ}

theorem realize_leF {α : Type} {x y : α} {v : α → A} :
    (leF (L := L) x y).Realize v ↔ v x ≤ v y := by
  simp only [leF, Formula.realize_rel₂, Term.realize_var, relMap_leSymb, Matrix.cons_val_zero,
    Matrix.cons_val_one]

theorem realize_ltF' {α : Type} {x y : α} {v : α → A} :
    (ltF' (L := L) x y).Realize v ↔ v x < v y := by
  simp only [ltF', Formula.realize_inf, realize_leF, Formula.realize_not, Formula.realize_equal,
    Term.realize_var]
  exact lt_iff_le_and_ne.symm

theorem realize_isMinF {α : Type} {x : α} {v : α → A} :
    (isMinF (L := L) x).Realize v ↔ ∀ y, v x ≤ y := by
  simp only [isMinF, Formula.realize_iAlls, realize_leF, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h y => h fun _ => y, fun h w => h _⟩

theorem realize_pinF {k : ℕ} {v : Fin (D + 1) → A} :
    (pinF (L := L) D k).Realize v ↔ ∀ j : Fin (D + 1), k ≤ j.val → ∀ y, v j ≤ y := by
  simp only [pinF, Formula.realize_iInf]
  refine forall_congr' fun j => ?_
  split
  · rw [realize_isMinF]; simp_all
  · simp_all

/-- Tuples: context, then own loop variables, then the default. -/
def pad (m0 : A) (n : ℕ) (ctx : Fin n → A) (l : List A) : Fin (D + 1) → A :=
  fun j => if h : j.val < n then ctx ⟨j, h⟩ else l.getD (j.val - n) m0

theorem pad_cl (m0 : A) {n : ℕ} (hn : n ≤ D) (ctx : Fin n → A) (l : List A) (i : Fin n) :
    pad (D := D) m0 n ctx l (cl D i) = ctx i := by
  have : (cl D i).val = i.val := by simp [cl]; omega
  simp only [pad, this, i.isLt, dif_pos]

theorem pad_snoc (m0 : A) {n : ℕ} (ctx : Fin n → A) (a : A) (l : List A) :
    pad (D := D) m0 (n + 1) (Fin.snoc ctx a) l = pad m0 n ctx (a :: l) := by
  funext j
  simp only [pad]
  by_cases h1 : j.val < n
  · rw [dif_pos (by omega), dif_pos h1]
    have := Fin.snoc_castSucc (α := fun _ => A) (p := ctx) (x := a) ⟨j, h1⟩
    simpa using this
  · rw [dif_neg h1]
    by_cases h2 : j.val = n
    · rw [dif_pos (by omega)]
      have hj : (⟨j.val, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp [h2])
      rw [hj, Fin.snoc_last]
      simp [h2]
    · rw [dif_neg (by omega)]
      have : j.val - n = (j.val - (n + 1)) + 1 := by omega
      rw [this]; simp

theorem pad_at (m0 : A) {n : ℕ} (hn : n ≤ D) (ctx : Fin n → A) (a : A) (l : List A) :
    pad (D := D) m0 n ctx (a :: l) (cl D n) = a := by
  have : (cl D n).val = n := by simp [cl]; omega
  simp [pad, this]

theorem realize_relabel_pad (m0 : A) {n : ℕ} (hn : n ≤ D) (ctx : Fin n → A) (l : List A)
    (φ : (L.sum Language.order).Formula (Fin n)) :
    (φ.relabel (fun i : Fin _ => cl D i.val)).Realize (pad m0 n ctx l) ↔ φ.Realize ctx := by
  rw [Formula.realize_relabel]
  have : (pad (D := D) m0 n ctx l ∘ fun i : Fin n => cl D i.val) = ctx := by
    funext i; exact pad_cl m0 hn ctx l i
  rw [this]

variable {us : List A}

theorem guard_iff (hall : ∀ a, a ∈ us) (m0 : A) : {n : ℕ} → (p : Prog L n) → LvlOK D p →
    (ctx : Fin n → A) → (k : ℕ) → (l : List A) → l.length = depth p k → k < size p →
    ((guard D p k).Realize (pad m0 n ctx l) ↔ (k, l) ∈ elems us p ctx)
  | _, .emit _, _, ctx, k, l, hl, hk => by
      simp only [depth, List.length_eq_zero_iff] at hl; subst hl
      simp only [size, Nat.lt_one_iff] at hk; subst hk
      simp [guard, elems]
  | _, .nil, _, _, _, _, _, hk => by simp [size] at hk
  | _, .seq p q, h, ctx, k, l, hl, hk => by
      simp only [guard]
      rw [mem_elems_seq]
      by_cases hkp : k < size p
      · simp only [hkp, if_true]
        simp only [depth, hkp, if_true] at hl
        rw [guard_iff hall m0 p h.1 ctx k l hl hkp]
        constructor
        · exact Or.inl
        · rintro (h' | ⟨y, hy, he⟩)
          · exact h'
          · simp only [Prod.mk.injEq] at he; omega
      · simp only [hkp, if_false]
        simp only [depth, hkp, if_false] at hl
        simp only [size] at hk
        rw [guard_iff hall m0 q h.2 ctx (k - size p) l hl (by omega)]
        constructor
        · intro h'; exact Or.inr ⟨_, h', Prod.ext (by show k = (k - size p) + size p; omega) rfl⟩
        · rintro (h' | ⟨y, hy, he⟩)
          · exact absurd (lt_size_of_mem p ctx _ h') hkp
          · simp only [Prod.mk.injEq] at he
            obtain ⟨h1, rfl⟩ := he
            have : k - size p = y.1 := by omega
            rw [this]; exact hy
  | _, .cond φ p, h, ctx, k, l, hl, hk => by
      rw [guard, Formula.realize_inf, realize_relabel_pad m0 h.1,
        guard_iff hall m0 p h.2 ctx k l hl hk, mem_elems_cond]
  | _, .loop φ p, h, ctx, k, l, hl, hk => by
      cases l with
      | nil => simp [depth] at hl
      | cons x l =>
        simp only [depth, List.length_cons, add_left_inj] at hl
        rw [guard, Formula.realize_inf]
        rw [← pad_snoc, realize_relabel_pad m0 h.1, guard_iff hall m0 p h.2 _ k l hl hk,
          mem_elems_loop]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨x, hall x, h1, _, h2, rfl⟩
        · rintro ⟨y, -, hy, z, hz, he⟩
          simp only [Prod.mk.injEq, List.cons.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          exact ⟨hy, hz⟩

/-- Valuation of a pair of elements. -/
def pad2 (m0 : A) (n : ℕ) (ctx : Fin n → A) (lx ly : List A) : Fin 2 × Fin (D + 1) → A :=
  fun ij => if ij.1 = 0 then pad m0 n ctx lx ij.2 else pad m0 n ctx ly ij.2

theorem ordF_iff (m0 : A) : {n : ℕ} → (p : Prog L n) → LvlOK D p → (ctx : Fin n → A) →
    ∀ x ∈ elems us p ctx, ∀ y ∈ elems us p ctx,
      ((ordF D p x.1 y.1).Realize (pad2 m0 n ctx x.2 y.2) ↔ slt p x.1 x.2 y.1 y.2)
  | _, .emit _, _, _, x, _, y, _ => by simp [ordF, slt]
  | _, .nil, _, _, x, hx, _, _ => by simp [elems] at hx
  | _, .seq p q, h, ctx, x, hx, y, hy => by
      rcases mem_elems_seq.mp hx with hx | ⟨x', hx', rfl⟩ <;>
        rcases mem_elems_seq.mp hy with hy | ⟨y', hy', rfl⟩
      · simp only [ordF, slt, lt_size_of_mem p ctx x hx, lt_size_of_mem p ctx y hy, if_true]
        exact ordF_iff m0 p h.1 ctx x hx y hy
      · simp [ordF, slt, lt_size_of_mem p ctx x hx]
      · simp [ordF, slt, lt_size_of_mem p ctx y hy]
      · simp only [ordF, slt, show ¬ x'.1 + size p < size p by omega,
          show ¬ y'.1 + size p < size p by omega, if_false, Nat.add_sub_cancel]
        exact ordF_iff m0 q h.2 ctx x' hx' y' hy'
  | _, .cond φ p, h, ctx, x, hx, y, hy =>
      ordF_iff m0 p h.2 ctx x (mem_elems_cond.mp hx).2 y (mem_elems_cond.mp hy).2
  | n, .loop φ p, h, ctx, x, hx, y, hy => by
      obtain ⟨a, -, -, x', hx', rfl⟩ := mem_elems_loop.mp hx
      obtain ⟨b, -, -, y', hy', rfl⟩ := mem_elems_loop.mp hy
      simp only [ordF, slt, Formula.realize_sup, Formula.realize_inf, realize_ltF',
        Formula.realize_equal, Term.realize_var]
      have e0 : pad2 (D := D) m0 n ctx (a :: x'.2) (b :: y'.2) ((0 : Fin 2), cl D n) = a := by
        simp [pad2, pad_at m0 (show n ≤ D by have := h.1; omega)]
      have e1 : pad2 (D := D) m0 n ctx (a :: x'.2) (b :: y'.2) ((1 : Fin 2), cl D n) = b := by
        simp [pad2, pad_at m0 (show n ≤ D by have := h.1; omega)]
      rw [e0, e1]
      have hp2 : ∀ c : A, pad2 (D := D) m0 n ctx (c :: x'.2) (c :: y'.2) =
          pad2 m0 (n + 1) (Fin.snoc ctx c) x'.2 y'.2 := by
        intro c; funext ij; simp only [pad2, pad_snoc]
      constructor
      · rintro (h1 | ⟨rfl, h2⟩)
        · exact Or.inl h1
        · refine Or.inr ⟨rfl, ?_⟩
          rw [hp2] at h2
          exact (ordF_iff m0 p h.2 _ x' hx' y' hy').mp h2
      · rintro (h1 | ⟨rfl, h2⟩)
        · exact Or.inl h1
        · refine Or.inr ⟨rfl, ?_⟩
          rw [hp2]
          exact (ordF_iff m0 p h.2 _ x' hx' y' hy').mpr h2

end FormulaSemantics

end Prog

end StrProg
