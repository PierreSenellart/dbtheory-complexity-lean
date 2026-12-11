import Proof.WordList
import DescriptiveComplexity.Problems.ThreeColorability
import DescriptiveComplexity.Ordered

/-!
# The reduction from non-3-colorability: the interpretation

The output word of a graph `G` (ordered) is, up to `stop` letters (which the parser
ignores):

* `close` (the empty head);
* for every edge `(x, y)`, in lexicographic order, the atom `E(x, y)` where a vertex `x` is
  written with one digit per vertex `w`, `1` iff `w = x`;
* `qend`, the six facts of the triangle `K₃` on values `0, 1, 2`, then `nend close`: one
  negative example `(K₃, ())`.

Positions are tagged triples `(t, x, y, w)`, ordered lexicographically by
`(section t, x, y, slot t, w)`.
-/

noncomputable section

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Spec Classical

/-! ### The constant tail of the word -/

/-- The binary digits of a color. -/
def colDigits : Fin 3 → List Bool
  | 0 => [false]
  | 1 => [true]
  | 2 => [false, true]

/-- The edges of `K₃`. -/
def k3Pairs : List (Fin 3 × Fin 3) := [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)]

/-- A fact with symbol `0` and two entries, as a word. -/
def factW (e1 e2 : List Bool) : List Letter :=
  [Letter.s0] ++ e1.map digE ++ [Letter.sep] ++ e2.map digE ++ [Letter.sep, Letter.close]

/-- The tail of the word: `qend`, the facts of `K₃`, `nend`, `close`. -/
def tailW : List Letter :=
  [Letter.qend] ++ k3Pairs.flatMap (fun p => factW (colDigits p.1) (colDigits p.2)) ++
    [Letter.nend, Letter.close]

theorem tailW_ne_stop (i : Fin tailW.length) : tailW.get i ≠ .stop := by
  revert i; decide

/-! ### Tags, keys, letters -/

/-- The tags: the head, six body slots, and the letters of the tail. -/
abbrev HTag : Type := Fin 1 ⊕ Fin 6 ⊕ Fin tailW.length

/-- The section of a tag. -/
def secOf : HTag → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

/-- The slot of a tag. -/
def slotOf : HTag → ℕ
  | .inl _ => 0
  | .inr (.inl s) => s.val
  | .inr (.inr i) => i.val

theorem tag_ext {t t' : HTag} (h1 : secOf t = secOf t') (h2 : slotOf t = slotOf t') : t = t' := by
  rcases t with t | t | t <;> rcases t' with t' | t' | t' <;> simp [secOf, slotOf] at h1 h2 ⊢
  · exact Subsingleton.elim _ _
  · exact Fin.ext h2
  · exact Fin.ext h2

variable {V : Type} [LinearOrder V]

/-- The key of a position. -/
def keyOf (p : HTag × (Fin 3 → V)) : Lex (ℕ × Lex (V × Lex (V × Lex (ℕ × V)))) :=
  toLex (secOf p.1, toLex (p.2 0, toLex (p.2 1, toLex (slotOf p.1, p.2 2))))

theorem keyOf_injective : Function.Injective (keyOf (V := V)) := by
  rintro ⟨t, f⟩ ⟨t', f'⟩ h
  simp only [keyOf, toLex_inj, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have ht := tag_ext h1 h4
  subst ht
  congr 1
  funext i
  fin_cases i <;> assumption

/-- The order of positions. -/
def KeyLt (p q : HTag × (Fin 3 → V)) : Prop := keyOf p < keyOf q

theorem keyLt_iff (p q : HTag × (Fin 3 → V)) :
    KeyLt p q ↔ secOf p.1 < secOf q.1 ∨ secOf p.1 = secOf q.1 ∧ (p.2 0 < q.2 0 ∨ p.2 0 = q.2 0 ∧
      (p.2 1 < q.2 1 ∨ p.2 1 = q.2 1 ∧ (slotOf p.1 < slotOf q.1 ∨ slotOf p.1 = slotOf q.1 ∧
        p.2 2 < q.2 2))) := by
  simp [KeyLt, keyOf, Prod.Lex.lt_iff]

/-- The letter of a body slot (on an edge). -/
def bodyLetter (s : Fin 6) (f : Fin 3 → V) (m : V) : Letter :=
  if s.val = 0 then .s0
  else if s.val = 1 then (if f 2 = f 0 then .d1 else .d0)
  else if s.val = 3 then (if f 2 = f 1 then .d1 else .d0)
  else if f 2 = m then (if s.val = 5 then .close else .sep)
  else .stop

/-- The letter of a position. -/
def ltrOf (E : V → V → Prop) (m : V) : HTag × (Fin 3 → V) → Letter
  | (.inl _, f) => if f 0 = m ∧ f 1 = m ∧ f 2 = m then .close else .stop
  | (.inr (.inl s), f) => if E (f 0) (f 1) then bodyLetter s f m else .stop
  | (.inr (.inr i), f) => if f 0 = m ∧ f 1 = m ∧ f 2 = m then tailW.get i else .stop

/-! ### Formulas -/

/-- The ordered graph vocabulary. -/
abbrev Lg : FirstOrder.Language.{0, 0} := Language.graph.sum Language.order

section Formulas

variable {α : Type}

/-- `x ≤ y`. -/
def leGF (x y : α) : Lg.Formula α := Relations.formula₂ leSymb (Term.var x) (Term.var y)

/-- `x = y`. -/
def eqGF (x y : α) : Lg.Formula α := Term.equal (Term.var x) (Term.var y)

/-- `x < y`. -/
def ltGF (x y : α) : Lg.Formula α := leGF x y ⊓ ∼(eqGF x y)

/-- An edge `(x, y)`. -/
def adjGF (x y : α) : Lg.Formula α :=
  Relations.formula₂ (Sum.inl adj : Lg.Relations 2) (Term.var x) (Term.var y)

/-- `x` is the least element. -/
def minGF (x : α) : Lg.Formula α :=
  Formula.iAlls (Fin 1) (leGF (Sum.inl x) (Sum.inr 0))

/-- A constant formula. -/
def cstF (b : Prop) [Decidable b] : Lg.Formula α := if b then ⊤ else ⊥

end Formulas

/-- The coordinates of the argument. -/
abbrev cx : Fin 1 × Fin 3 := (0, 0)
/-- The second coordinate. -/
abbrev cy : Fin 1 × Fin 3 := (0, 1)
/-- The third coordinate. -/
abbrev cw : Fin 1 × Fin 3 := (0, 2)

/-- All three coordinates are the least element. -/
def m3F : Lg.Formula (Fin 1 × Fin 3) := minGF cx ⊓ minGF cy ⊓ minGF cw

/-- The letter `c` at a body slot (on an edge). -/
def bodyF (s : Fin 6) (c : Letter) : Lg.Formula (Fin 1 × Fin 3) :=
  if s.val = 0 then cstF (c = .s0)
  else if s.val = 1 then (cstF (c = .d1) ⊓ eqGF cw cx) ⊔ (cstF (c = .d0) ⊓ ∼(eqGF cw cx))
  else if s.val = 3 then (cstF (c = .d1) ⊓ eqGF cw cy) ⊔ (cstF (c = .d0) ⊓ ∼(eqGF cw cy))
  else (minGF cw ⊓ cstF (c = (if s.val = 5 then .close else .sep))) ⊔
    (∼(minGF cw) ⊓ cstF (c = .stop))

/-- The letter `c` at a tagged position. -/
def letterF : HTag → Letter → Lg.Formula (Fin 1 × Fin 3)
  | .inl _, c => (m3F ⊓ cstF (c = .close)) ⊔ (∼m3F ⊓ cstF (c = .stop))
  | .inr (.inl s), c => (adjGF cx cy ⊓ bodyF s c) ⊔ (∼(adjGF cx cy) ⊓ cstF (c = .stop))
  | .inr (.inr i), c => (m3F ⊓ cstF (c = tailW.get i)) ⊔ (∼m3F ⊓ cstF (c = .stop))

/-- The order of positions. -/
def ltKeyF (t t' : HTag) : Lg.Formula (Fin 2 × Fin 3) :=
  let x : Fin 2 × Fin 3 := (0, 0)
  let y : Fin 2 × Fin 3 := (0, 1)
  let w : Fin 2 × Fin 3 := (0, 2)
  let x' : Fin 2 × Fin 3 := (1, 0)
  let y' : Fin 2 × Fin 3 := (1, 1)
  let w' : Fin 2 × Fin 3 := (1, 2)
  cstF (secOf t < secOf t') ⊔ (cstF (secOf t = secOf t') ⊓ (ltGF x x' ⊔ (eqGF x x' ⊓
    (ltGF y y' ⊔ (eqGF y y' ⊓ (cstF (slotOf t < slotOf t') ⊔ (cstF (slotOf t = slotOf t') ⊓
      ltGF w w')))))))

/-- **The interpretation.** -/
def hardInterp : FOInterpretation Lg lang HTag 3 where
  relFormula := fun {n} R => match n, R with
    | _, .letter c => fun t => letterF (t 0) c
    | _, .lt => fun t => ltKeyF (t 0) (t 1)

/-! ### Realization -/

section Realize

variable [Language.graph.Structure V]

/-- The edge relation of the graph. -/
def Edge (x y : V) : Prop := RelMap adj ![x, y]

/-- The least vertex. -/
def minV [Fintype V] [Nonempty V] : V := Finset.univ.min' Finset.univ_nonempty

variable {α : Type}

@[simp] theorem realize_leGF (x y : α) (v : α → V) : (leGF x y).Realize v ↔ v x ≤ v y := by
  simp only [leGF, Formula.realize_rel₂, Term.realize_var]
  exact relMap_leSymb (L := Lg) _

@[simp] theorem realize_eqGF (x y : α) (v : α → V) : (eqGF (α := α) x y).Realize v ↔ v x = v y := by
  simp [eqGF]

@[simp] theorem realize_ltGF (x y : α) (v : α → V) : (ltGF x y).Realize v ↔ v x < v y := by
  simp [ltGF, lt_iff_le_and_ne]

@[simp] theorem realize_adjGF (x y : α) (v : α → V) :
    (adjGF x y).Realize v ↔ Edge (v x) (v y) := by
  unfold adjGF Edge
  change RelMap adj _ ↔ _
  refine iff_of_eq (congrArg _ (funext fun j => ?_))
  fin_cases j <;> rfl

@[simp] theorem realize_minGF [Fintype V] [Nonempty V] (x : α) (v : α → V) :
    (minGF x).Realize v ↔ v x = minV := by
  simp only [minGF, Formula.realize_iAlls, realize_leGF, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h
    apply le_antisymm (h fun _ => minV)
    exact Finset.min'_le _ _ (Finset.mem_univ _)
  · intro h i
    rw [h]
    exact Finset.min'_le _ _ (Finset.mem_univ _)

@[simp] theorem realize_cstF (b : Prop) [Decidable b] (v : α → V) :
    (cstF (α := α) b).Realize v ↔ b := by
  unfold cstF; split_ifs with h <;> simp [h]

theorem realize_letterF [Fintype V] [Nonempty V] (t : HTag) (c : Letter) (f : Fin 3 → V) :
    (letterF t c).Realize (fun p => f p.2) ↔ ltrOf Edge minV (t, f) = c := by
  rcases t with t | s | i
  · simp only [letterF, m3F, Formula.realize_sup, Formula.realize_inf, Formula.realize_not,
      realize_minGF, realize_cstF, ltrOf]
    split_ifs with h <;> simp_all [eq_comm]
  · simp only [letterF, Formula.realize_sup, Formula.realize_inf, Formula.realize_not,
      realize_adjGF, realize_cstF, ltrOf]
    by_cases hE : Edge (f 0) (f 1)
    · simp only [hE, not_true_eq_false, false_and, or_false, true_and, ite_true]
      unfold bodyF bodyLetter
      split_ifs <;> simp_all [eq_comm]
    · simp [hE, eq_comm]
  · simp only [letterF, m3F, Formula.realize_sup, Formula.realize_inf, Formula.realize_not,
      realize_minGF, realize_cstF, ltrOf]
    split_ifs with h <;> simp_all [eq_comm]

theorem realize_ltKeyF (t t' : HTag) (f f' : Fin 3 → V) :
    (ltKeyF t t').Realize (fun p : Fin 2 × Fin 3 => (![f, f'] p.1) p.2) ↔
      KeyLt (t, f) (t', f') := by
  rw [keyLt_iff]
  simp [ltKeyF]

end Realize

end Proof

end
