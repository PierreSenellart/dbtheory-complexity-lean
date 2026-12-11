import Proof.Bound
import DescriptiveComplexity.Relativized

/-!
# The interpretation
-/

open Problem Spec FirstOrder Language Structure DescriptiveComplexity DescriptiveComplexity.Pcp

namespace Proof

/-- The source vocabulary: Post correspondence systems with a linear order. -/
abbrev Ls : Language := Language.pcp.sum Language.order

abbrev domS : Ls.Relations 1 := Sum.inl .dom
abbrev uS : Ls.Relations 3 := Sum.inl .uAt
abbrev vS : Ls.Relations 3 := Sum.inl .vAt
abbrev pordS : Ls.Relations 2 := Sum.inl .le
abbrev oleS : Ls.Relations 2 := Sum.inr leSymb

section Builders

variable {α : Type}

noncomputable def tf (P : Prop) : Ls.Formula α := by classical exact if P then ⊤ else ⊥
def eqF (x y : α) : Ls.Formula α := Term.equal (Term.var x) (Term.var y)
def oleF (x y : α) : Ls.Formula α := Relations.formula₂ oleS (Term.var x) (Term.var y)
def oltF (x y : α) : Ls.Formula α := oleF x y ⊓ ∼(eqF x y)
noncomputable def minF (x : α) : Ls.Formula α :=
  Formula.iAlls (Fin 1) (oleF (Sum.inl x) (Sum.inr 0))
def domF (x : α) : Ls.Formula α := Relations.formula₁ domS (Term.var x)
def uF (x y z : α) : Ls.Formula α := Relations.formula uS ![Term.var x, Term.var y, Term.var z]
def vF (x y z : α) : Ls.Formula α := Relations.formula vS ![Term.var x, Term.var y, Term.var z]
def pordF (x y : α) : Ls.Formula α := Relations.formula₂ pordS (Term.var x) (Term.var y)

noncomputable def validF (k : Fin 5) (c : Fin 3 → α) : Ls.Formula α :=
  if k = 0 then domF (c 0) ⊓ (minF (c 1) ⊓ minF (c 2))
  else if k = 1 then uF (c 0) (c 1) (c 2)
  else if k = 2 then vF (c 0) (c 1) (c 2)
  else if k = 3 then pordF (c 0) (c 1) ⊓ minF (c 2)
  else minF (c 1) ⊓ minF (c 2)

def lexF (c c' : Fin 3 → α) : Ls.Formula α :=
  oltF (c 0) (c' 0) ⊔ (eqF (c 0) (c' 0) ⊓ (oltF (c 1) (c' 1) ⊔ (eqF (c 1) (c' 1) ⊓
    oltF (c 2) (c' 2))))

noncomputable def itemLtF (k k' : Fin 5) (c c' : Fin 3 → α) : Ls.Formula α :=
  tf (k < k') ⊔ (tf (k = k') ⊓ lexF c c')

noncomputable def itemEqF (k k' : Fin 5) (c c' : Fin 3 → α) : Ls.Formula α :=
  tf (k = k') ⊓ (eqF (c 0) (c' 0) ⊓ (eqF (c 1) (c' 1) ⊓ eqF (c 2) (c' 2)))

/-- The item `(k, c)` is the least one. -/
noncomputable def isMinF (k : Fin 5) (c : Fin 3 → α) : Ls.Formula α :=
  Formula.iAlls (Fin 3) (Formula.iInf fun k'' : Fin 5 =>
    (validF k'' Sum.inr).imp ∼(itemLtF k'' k Sum.inr (Sum.inl ∘ c)))

/-- The item `(k, c)` is the largest one. -/
noncomputable def isMaxF (k : Fin 5) (c : Fin 3 → α) : Ls.Formula α :=
  Formula.iAlls (Fin 3) (Formula.iInf fun k'' : Fin 5 =>
    (validF k'' Sum.inr).imp ∼(itemLtF k k'' (Sum.inl ∘ c) Sum.inr))

/-- The item `(k', c')` comes right after `(k, c)`. -/
noncomputable def succF (k : Fin 5) (c : Fin 3 → α) (k' : Fin 5) (c' : Fin 3 → α) :
    Ls.Formula α :=
  itemLtF k k' c c' ⊓ Formula.iAlls (Fin 3) (Formula.iInf fun k'' : Fin 5 =>
    (validF k'' Sum.inr).imp ∼(itemLtF k k'' (Sum.inl ∘ c) Sum.inr ⊓
      itemLtF k'' k' Sum.inr (Sum.inl ∘ c')))

end Builders

section Realize

set_option linter.unusedSectionVars false

variable {α A : Type} [Language.pcp.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]
  {v : α → A}

@[simp] theorem realize_tf (P : Prop) : (tf P : Ls.Formula α).Realize v ↔ P := by
  classical
  unfold tf
  split_ifs with h <;> simp [h]

@[simp] theorem realize_eqF (x y : α) : (eqF x y).Realize v ↔ v x = v y := by
  simp [eqF]

@[simp] theorem realize_oleF (x y : α) : (oleF x y).Realize v ↔ v x ≤ v y := by
  rw [oleF, Formula.realize_rel₂]; exact Iff.rfl

@[simp] theorem realize_oltF (x y : α) : (oltF x y).Realize v ↔ v x < v y := by
  simp only [oltF, Formula.realize_inf, realize_oleF, Formula.realize_not, realize_eqF]
  exact ⟨fun h => lt_of_le_of_ne h.1 h.2, fun h => ⟨h.le, h.ne⟩⟩

@[simp] theorem realize_minF (x : α) : (minF x).Realize v ↔ v x = amin A := by
  simp only [minF, Formula.realize_iAlls, realize_oleF, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h
    exact le_antisymm (h (fun _ => amin A)) (amin_le _)
  · intro h i; rw [h]; exact amin_le _

@[simp] theorem realize_domF (x : α) : (domF x).Realize v ↔ DomG (v x) := by
  rw [domF, Formula.realize_rel₁]; exact Iff.rfl

@[simp] theorem realize_uF (x y z : α) : (uF x y z).Realize v ↔ UAt (v x) (v y) (v z) := by
  rw [uF, realize_rel₃]; exact Iff.rfl

@[simp] theorem realize_vF (x y z : α) : (vF x y z).Realize v ↔ VAt (v x) (v y) (v z) := by
  rw [vF, realize_rel₃]; exact Iff.rfl

@[simp] theorem realize_pordF (x y : α) : (pordF x y).Realize v ↔ Ord (v x) (v y) := by
  rw [pordF, Formula.realize_rel₂]; exact Iff.rfl

theorem realize_validF (k : Fin 5) (c : Fin 3 → α) :
    (validF k c).Realize v ↔ ValidItem (k, v ∘ c) := by
  simp only [validF, ValidItem, Function.comp]
  split_ifs <;> simp

theorem realize_lexF (c c' : Fin 3 → α) :
    (lexF c c').Realize v ↔ (v (c 0) < v (c' 0) ∨ (v (c 0) = v (c' 0) ∧ (v (c 1) < v (c' 1) ∨
      (v (c 1) = v (c' 1) ∧ v (c 2) < v (c' 2))))) := by
  simp [lexF]

theorem realize_itemLtF (k k' : Fin 5) (c c' : Fin 3 → α) :
    (itemLtF k k' c c').Realize v ↔ itemLt (k, v ∘ c) (k', v ∘ c') := by
  simp only [itemLtF, Formula.realize_sup, Formula.realize_inf, realize_tf, realize_lexF, itemLt,
    Function.comp_apply]

theorem realize_itemEqF (k k' : Fin 5) (c c' : Fin 3 → α) :
    (itemEqF k k' c c').Realize v ↔ ((k, v ∘ c) : Item A) = (k', v ∘ c') := by
  simp only [itemEqF, Formula.realize_inf, realize_tf, realize_eqF, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, ?_⟩
    funext j; fin_cases j <;> simpa
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_, ?_, ?_⟩ <;> simpa using congrFun h2 _

theorem realize_isMinF (k : Fin 5) (c : Fin 3 → α) :
    (isMinF k c).Realize v ↔ ∀ z : Item A, ValidItem z → ¬itemLt z (k, v ∘ c) := by
  simp only [isMinF, Formula.realize_iAlls, Formula.realize_iInf, Formula.realize_imp,
    Formula.realize_not, realize_validF, realize_itemLtF]
  constructor
  · rintro h ⟨k'', z⟩ hz
    have := h z k''
    simp only [Function.comp_def, Sum.elim_inr, Sum.elim_inl] at this
    exact this hz
  · intro h z k'' hz
    simp only [Function.comp_def, Sum.elim_inr, Sum.elim_inl] at hz ⊢
    exact h (k'', z) hz

theorem realize_isMaxF (k : Fin 5) (c : Fin 3 → α) :
    (isMaxF k c).Realize v ↔ ∀ z : Item A, ValidItem z → ¬itemLt (k, v ∘ c) z := by
  simp only [isMaxF, Formula.realize_iAlls, Formula.realize_iInf, Formula.realize_imp,
    Formula.realize_not, realize_validF, realize_itemLtF]
  constructor
  · rintro h ⟨k'', z⟩ hz
    have := h z k''
    simp only [Function.comp_def, Sum.elim_inr, Sum.elim_inl] at this
    exact this hz
  · intro h z k'' hz
    simp only [Function.comp_def, Sum.elim_inr, Sum.elim_inl] at hz ⊢
    exact h (k'', z) hz

theorem realize_succF (k : Fin 5) (c : Fin 3 → α) (k' : Fin 5) (c' : Fin 3 → α) :
    (succF k c k' c').Realize v ↔ itemLt (k, v ∘ c) (k', v ∘ c') ∧
      ∀ z : Item A, ValidItem z → ¬(itemLt (k, v ∘ c) z ∧ itemLt z (k', v ∘ c')) := by
  simp only [succF, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_iInf,
    Formula.realize_imp, Formula.realize_not, realize_validF, realize_itemLtF]
  apply and_congr Iff.rfl
  constructor
  · rintro h ⟨k'', z⟩ hz
    have := h z k''
    simp only [Function.comp_def, Sum.elim_inr, Sum.elim_inl] at this
    exact this hz
  · intro h z k'' hz
    simp only [Function.comp_def, Sum.elim_inr, Sum.elim_inl] at hz ⊢
    exact h (k'', z) hz

end Realize

/-! ### Tags -/

/-- The nodes of the template. -/
abbrev TPath : Type := {p : List ℕ // HTree.NodeAt C p}

instance : Finite TPath := by
  have : {p : List ℕ | HTree.NodeAt C p}.Finite :=
    (List.finite_toSet (HTree.nodePaths C)).subset (fun p hp => (HTree.mem_nodePaths C p).mpr hp)
  exact this.to_subtype

/-- The tags: template nodes, nodes of a tuple of the comb (in hole `h`, of kind `k`,
with role `ρ`), nodes of the base of the comb, the five small bit positions, and
the bit positions of the elements. -/
inductive Tg where
  | tm (p : TPath)
  | cb (h : Bool) (k : Fin 5) (ρ : Fin 7)
  | bs (h : Bool) (β : Fin 6)
  | bt (j : Fin 5)
  | be

/-- Tags as a sum. -/
def Tg.toSum : Tg → TPath ⊕ (Bool × Fin 5 × Fin 7) ⊕ (Bool × Fin 6) ⊕ Fin 5 ⊕ Unit
  | tm p => .inl p
  | cb h k ρ => .inr (.inl (h, k, ρ))
  | bs h β => .inr (.inr (.inl (h, β)))
  | bt j => .inr (.inr (.inr (.inl j)))
  | be => .inr (.inr (.inr (.inr ())))

instance : Finite Tg :=
  Finite.of_injective Tg.toSum (by
    intro a b h
    cases a <;> cases b <;> simp_all [Tg.toSum])

/-- The holes. -/
def holeOf : Bool → List ℕ
  | false => h1
  | true => h2

/-- The label of a template node. -/
noncomputable def tmLab (p : TPath) : Lbl :=
  match HTree.hsub C p.1 with
  | some (.node l _ _) => l
  | _ => .root

/-- The value of a template node. -/
noncomputable def tmVal (p : TPath) : ℕ :=
  match HTree.hsub C p.1 with
  | some (.node _ v _) => v
  | _ => 0

/-! ### The defining formulas -/

section Defs

variable {α : Type}

noncomputable def labF (l : Lbl) : Tg → Ls.Formula α
  | .tm p => tf (tmLab p = l)
  | .cb _ _ ρ => tf (tlab ρ = l)
  | .bs _ β => tf (blab β = l)
  | .bt _ => ⊥
  | .be => ⊥

def posF : Tg → Ls.Formula α
  | .bt _ => ⊤
  | .be => ⊤
  | _ => ⊥

noncomputable def ltF (c c' : Fin 3 → α) : Tg → Tg → Ls.Formula α
  | .tm p, .tm p' => tf (lexLt p.1 p'.1)
  | .tm p, .cb h _ _ => tf (lexLt p.1 (holeOf h))
  | .tm p, .bs h _ => tf (lexLt p.1 (holeOf h))
  | .cb h _ _, .tm p => tf (lexLt (holeOf h) p.1)
  | .bs h _, .tm p => tf (lexLt (holeOf h) p.1)
  | .cb h k ρ, .cb h' k' ρ' =>
    if h = h' then itemLtF k k' c c' ⊔ (itemEqF k k' c c' ⊓ tf (lexLt (trole ρ) (trole ρ')))
    else tf (lexLt (holeOf h) (holeOf h'))
  | .cb h _ _, .bs h' _ => if h = h' then ⊤ else tf (lexLt (holeOf h) (holeOf h'))
  | .bs h _, .cb h' _ _ => if h = h' then ⊥ else tf (lexLt (holeOf h) (holeOf h'))
  | .bs h β, .bs h' β' =>
    if h = h' then tf (lexLt (brole β) (brole β')) else tf (lexLt (holeOf h) (holeOf h'))
  | .tm _, .bt _ => ⊤
  | .tm _, .be => ⊤
  | .cb _ _ _, .bt _ => ⊤
  | .cb _ _ _, .be => ⊤
  | .bs _ _, .bt _ => ⊤
  | .bs _ _, .be => ⊤
  | .bt _, .tm _ => ⊥
  | .bt _, .cb _ _ _ => ⊥
  | .bt _, .bs _ _ => ⊥
  | .be, .tm _ => ⊥
  | .be, .cb _ _ _ => ⊥
  | .be, .bs _ _ => ⊥
  | .bt j, .bt j' => tf (j < j')
  | .bt _, .be => ⊤
  | .be, .bt _ => ⊥
  | .be, .be => oltF (c 0) (c' 0)

noncomputable def bitF (c c' : Fin 3 → α) : Tg → Tg → Ls.Formula α
  | .tm p, .bt j => tf ((tmVal p).testBit j = true)
  | .cb _ k ρ, .bt j => tf ((ρ : ℕ) = 3 ∧ (k.val + 1).testBit j = true)
  | .cb _ k ρ, .be =>
    if (ρ : ℕ) = 4 then eqF (c 0) (c' 0)
    else if (ρ : ℕ) = 5 ∧ ((k : ℕ) = 1 ∨ (k : ℕ) = 2 ∨ (k : ℕ) = 3) then eqF (c 1) (c' 0)
    else if (ρ : ℕ) = 6 ∧ ((k : ℕ) = 1 ∨ (k : ℕ) = 2) then eqF (c 2) (c' 0)
    else ⊥
  | _, _ => ⊥

open Classical in
noncomputable def parF (c c' : Fin 3 → α) : Tg → Tg → Ls.Formula α
  | .tm p, .tm p' => tf (∃ k, p'.1 = p.1 ++ [k])
  | .tm p, .cb h k' ρ' => if p.1 = (holeOf h).dropLast ∧ ρ' = 0 then isMinF k' c' else ⊥
  | .cb h k ρ, .cb h' k' ρ' =>
    if h = h' then
      (if ρ = 0 ∧ ρ' = 0 then succF k c k' c'
       else if ∃ k0, trole ρ' = trole ρ ++ [k0] then itemEqF k k' c c' else ⊥)
    else ⊥
  | .cb h k ρ, .bs h' β => if h = h' ∧ ρ = 0 ∧ β = 0 then isMaxF k c else ⊥
  | .bs h β, .bs h' β' => tf (h = h' ∧ ∃ k0, brole β' = brole β ++ [k0])
  | _, _ => ⊥

end Defs

/-- The domain formulas. -/
noncomputable def domFm : Tg → Ls.Formula (Fin 3)
  | .tm _ => minF 0 ⊓ (minF 1 ⊓ minF 2)
  | .cb _ k _ => validF k id
  | .bs _ _ => minF 0 ⊓ (minF 1 ⊓ minF 2)
  | .bt _ => minF 0 ⊓ (minF 1 ⊓ minF 2)
  | .be => minF 1 ⊓ minF 2

/-- The defining formula of each relation. -/
noncomputable def relF : ∀ {n : ℕ}, Spec.Rel n → (Fin n → Tg) → Ls.Formula (Fin n × Fin 3)
  | _, .lab l, ts => labF l (ts 0)
  | _, .pos, ts => posF (ts 0)
  | _, .lt, ts => ltF (fun j => (0, j)) (fun j => (1, j)) (ts 0) (ts 1)
  | _, .bit, ts => bitF (fun j => (0, j)) (fun j => (1, j)) (ts 0) (ts 1)
  | _, .par, ts => parF (fun j => (0, j)) (fun j => (1, j)) (ts 0) (ts 1)

/-- **The interpretation.** -/
noncomputable def interp : RelFOInterpretation Ls Spec.L Tg 3 where
  relFormula R ts := relF R ts
  domFormula := domFm

end Proof
