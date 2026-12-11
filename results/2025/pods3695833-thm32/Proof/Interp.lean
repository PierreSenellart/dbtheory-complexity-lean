import Spec
import DescriptiveComplexity.Problems.ThreeDimMatching
import DescriptiveComplexity.Padding

/-!
# The interpretation: from 3-dimensional matching to Weitzman diversity of 5-tuples

The paper reduces from Independent Set on graphs of degree at most 3, building the tuples
by a sequential greedy process (Appendix A.2), which is not first-order. We keep the
paper's key idea: a set of 5-tuples in which two distinct tuples share a value at *at
most one* position, so that every Hamming distance is `4` or `5`, and `δ_W(S)` is
`4 (|S| - 1) + (α - 1)` with `α` the largest number of pairwise "disjoint" tuples
(Theorem 3.1's counting argument, `Proof.Weitzman`). The source problem is
3-dimensional matching, which the library proves NP-hard, and the tuples are a gadget per
triple:

for each valid triple `t = (a, b, c)` and each copy `r : Fin 3`, four tuples
* `EX = (V a, P,   ·,   ·, ·)`,
* `EY = (·,   V b, P,   ·, ·)`,
* `EZ = (P,   ·,   V c, ·, ·)`,
* `EP = (P,   P,   P,   ·, ·)` (here `P` is the element `EP` itself),

where `V a` is the value element of `a` in copy `r` and `·` is a private filler (the tuple
element itself). Plus one isolated tuple, at the minimum of the order.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

/-- Gadget kinds. -/
inductive TK
  | ex | ey | ez | ep
  deriving DecidableEq

/-- Tags of the interpretation. -/
inductive Tg
  /-- gadget tuple of kind `k` in copy `r`, over a triple. -/
  | g (k : TK) (r : Fin 3)
  /-- value element of a data element in copy `r` (over a constant triple). -/
  | vl (r : Fin 3)
  /-- the isolated tuple (over the constant triple at the minimum). -/
  | iso
  /-- marked elements, 51 per valid triple. -/
  | mk (j : Fin 51)
  /-- marked elements, 2 per element of each class (class `s`). -/
  | mb (j : Fin 2) (s : Fin 3)
  deriving DecidableEq

instance : Fintype TK where
  elems := {.ex, .ey, .ez, .ep}
  complete := by intro k; cases k <;> decide

theorem TK.card : Fintype.card TK = 4 := rfl

/-- An injection of the tags into a finite type. -/
def Tg.code : Tg → (TK × Fin 3) ⊕ (Fin 3 ⊕ (Unit ⊕ (Fin 51 ⊕ (Fin 2 × Fin 3))))
  | .g k r => .inl (k, r)
  | .vl r => .inr (.inl r)
  | .iso => .inr (.inr (.inl ()))
  | .mk j => .inr (.inr (.inr (.inl j)))
  | .mb j s => .inr (.inr (.inr (.inr (j, s))))

theorem Tg.code_injective : Function.Injective Tg.code := by
  intro a b h
  cases a <;> cases b <;> simp_all [Tg.code]

instance : Finite Tg := Finite.of_injective _ Tg.code_injective

instance : Nonempty Tg := ⟨.iso⟩

/-- The ordered source vocabulary. -/
abbrev L3 : Language := Language.tripleSys.sum Language.order

/-! ### Value tags and coordinate maps -/

/-- The tag of the value at position `i` of a tuple of tag `s`. -/
def tv : Tg → Fin 5 → Tg
  | .g .ex r, i => if i = 0 then .vl r else if i = 1 then .g .ep r else .g .ex r
  | .g .ey r, i => if i = 1 then .vl r else if i = 2 then .g .ep r else .g .ey r
  | .g .ez r, i => if i = 2 then .vl r else if i = 0 then .g .ep r else .g .ez r
  | s, _ => s

/-- The coordinates of the value at position `i` of a tuple of tag `s`, read off the
coordinates of the tuple. -/
def tc : Tg → Fin 5 → Fin 3 → Fin 3
  | .g .ex _, i, j => if i = 0 then 0 else j
  | .g .ey _, i, j => if i = 1 then 1 else j
  | .g .ez _, i, j => if i = 2 then 2 else j
  | _, _, j => j

/-! ### Formulas -/

section Formulas

variable {α : Type}

/-- The symbol `X` in the ordered expansion. -/
abbrev xSym : L3.Relations 1 := Sum.inl tsXEl
/-- The symbol `Y` in the ordered expansion. -/
abbrev ySym : L3.Relations 1 := Sum.inl tsYEl
/-- The symbol `Z` in the ordered expansion. -/
abbrev zSym : L3.Relations 1 := Sum.inl tsZEl
/-- The symbol `trip` in the ordered expansion. -/
abbrev tripSym : L3.Relations 3 := Sum.inl tsTrip

/-- `X(a)`. -/
def xF (a : α) : L3.Formula α := Relations.formula₁ xSym (Term.var a)
/-- `Y(a)`. -/
def yF (a : α) : L3.Formula α := Relations.formula₁ ySym (Term.var a)
/-- `Z(a)`. -/
def zF (a : α) : L3.Formula α := Relations.formula₁ zSym (Term.var a)
/-- `trip(a, b, c)`. -/
def tripF (a b c : α) : L3.Formula α :=
  Relations.formula tripSym ![Term.var a, Term.var b, Term.var c]
/-- `x = y`. -/
def eqF (a b : α) : L3.Formula α := Term.equal (Term.var a) (Term.var b)

/-- The class `s` (`X`, `Y` or `Z`). -/
def roleF : Fin 3 → α → L3.Formula α
  | 0, a => xF a
  | 1, a => yF a
  | 2, a => zF a

/-- A valid triple: an available triple inside the three classes. -/
def validF (x : Fin 3 → α) : L3.Formula α :=
  xF (x 0) ⊓ yF (x 1) ⊓ zF (x 2) ⊓ tripF (x 0) (x 1) (x 2)

/-- The defining formula of the tuple elements of tag `s` (over the coordinates `x`). -/
noncomputable def tupF : Tg → (Fin 3 → α) → L3.Formula α
  | .g _ _, x => validF x
  | .iso, x => botF (x 0) ⊓ botF (x 1) ⊓ botF (x 2)
  | _, _ => ⊥

/-- The defining formula of `val i`. -/
noncomputable def valF (i : Fin 5) (s₁ s₂ : Tg) : L3.Formula (Fin 2 × Fin 3) :=
  if s₂ = tv s₁ i then
    tupF s₁ (fun j => (0, j)) ⊓
      (eqF (1, 0) (0, tc s₁ i 0) ⊓ eqF (1, 1) (0, tc s₁ i 1) ⊓ eqF (1, 2) (0, tc s₁ i 2))
  else ⊥

/-- The defining formula of the marked elements. -/
noncomputable def thrF : Tg → L3.Formula (Fin 1 × Fin 3)
  | .mk _ => validF fun j => (0, j)
  | .mb _ s => roleF s (0, 0) ⊓ eqF (0, 1) (0, 0) ⊓ eqF (0, 2) (0, 0)
  | _ => ⊥

end Formulas

/-- The interpretation. -/
noncomputable def interp : FOInterpretation L3 Spec.L Tg 3 where
  relFormula {n} R :=
    match n, R with
    | _, Spec.Rel.tup => fun t => tupF (t 0) fun j => (0, j)
    | _, Spec.Rel.val i => fun t => valF i (t 0) (t 1)
    | _, Spec.Rel.thr => fun t => thrF (t 0)

/-! ### Semantics -/

section Semantics

variable {A : Type} [Language.tripleSys.Structure A] [LinearOrder A]

/-- A valid triple. -/
def Valid (v : Fin 3 → A) : Prop :=
  TSXEl (v 0) ∧ TSYEl (v 1) ∧ TSZEl (v 2) ∧ TSTrip (v 0) (v 1) (v 2)

/-- The class `s`. -/
def Role : Fin 3 → A → Prop
  | 0, a => TSXEl a
  | 1, a => TSYEl a
  | 2, a => TSZEl a

/-- Tuple elements. -/
def IsTupS : Tg → (Fin 3 → A) → Prop
  | .g _ _, v => Valid v
  | .iso, v => ∀ j, IsBot (v j)
  | _, _ => False

/-- Marked elements. -/
def IsThrS : Tg → (Fin 3 → A) → Prop
  | .mk _, v => Valid v
  | .mb _ s, v => Role s (v 0) ∧ v 1 = v 0 ∧ v 2 = v 0
  | _, _ => False

/-- The point of tag `s` over `v`. -/
def pt (s : Tg) (v : Fin 3 → A) : interp.Map A := (s, v)

/-- The value at position `i` of the tuple element `x`. -/
def valOf (x : interp.Map A) (i : Fin 5) : interp.Map A :=
  (tv x.1 i, fun j => x.2 (tc x.1 i j))

variable {α : Type} {w : α → A}

@[simp] theorem realize_xF (a : α) : (xF a).Realize w ↔ TSXEl (w a) := by
  rw [xF, Formula.realize_rel₁]; exact Iff.rfl
@[simp] theorem realize_yF (a : α) : (yF a).Realize w ↔ TSYEl (w a) := by
  rw [yF, Formula.realize_rel₁]; exact Iff.rfl
@[simp] theorem realize_zF (a : α) : (zF a).Realize w ↔ TSZEl (w a) := by
  rw [zF, Formula.realize_rel₁]; exact Iff.rfl
@[simp] theorem realize_tripF (a b c : α) :
    (tripF a b c).Realize w ↔ TSTrip (w a) (w b) (w c) := by
  rw [tripF, realize_rel₃]; exact Iff.rfl
@[simp] theorem realize_eqF (a b : α) : (eqF a b).Realize w ↔ w a = w b := by
  simp [eqF]

@[simp] theorem realize_roleF (s : Fin 3) (a : α) : (roleF s a).Realize w ↔ Role s (w a) := by
  fin_cases s <;> simp [roleF, Role]

@[simp] theorem realize_validF (x : Fin 3 → α) :
    (validF x).Realize w ↔ Valid fun j => w (x j) := by
  simp [validF, Valid, and_assoc]

theorem realize_tupF (s : Tg) (x : Fin 3 → α) :
    (tupF s x).Realize w ↔ IsTupS s fun j => w (x j) := by
  cases s with
  | g k r => simp [tupF, IsTupS]
  | iso =>
    simp only [tupF, IsTupS, Formula.realize_inf, realize_botF, Fin.forall_fin_succ]
    simp [and_assoc]
  | vl r => simp [tupF, IsTupS]
  | mk j => simp [tupF, IsTupS]
  | mb j s => simp [tupF, IsTupS]

omit [Language.tripleSys.Structure A] [LinearOrder A] in
theorem fin3_ext {v w : Fin 3 → A} (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) :
    v = w := by
  funext j; fin_cases j
  · exact h0
  · exact h1
  · exact h2

theorem rel_tup (x : interp.Map A) : RelMap Spec.tupR ![x] ↔ IsTupS x.1 x.2 := by
  rw [FOInterpretation.relMap_map]
  change (tupF x.1 fun j => ((0 : Fin 1), j)).Realize _ ↔ _
  rw [realize_tupF]
  rfl

theorem rel_val (i : Fin 5) (x y : interp.Map A) :
    RelMap (Spec.valR i) ![x, y] ↔ IsTupS x.1 x.2 ∧ y = valOf x i := by
  rw [FOInterpretation.relMap_map]
  change (valF i x.1 y.1).Realize _ ↔ _
  unfold valF
  obtain ⟨s, v⟩ := x
  obtain ⟨s', v'⟩ := y
  split_ifs with h
  · simp only [Formula.realize_inf, realize_tupF, realize_eqF]
    simp only [valOf]
    change IsTupS s v ∧ (v' 0 = v (tc s i 0) ∧ v' 1 = v (tc s i 1)) ∧ v' 2 = v (tc s i 2) ↔ _
    constructor
    · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
      exact ⟨h1, Prod.ext h (fin3_ext h2 h3 h4)⟩
    · rintro ⟨h1, h2⟩
      have := congrArg Prod.snd h2
      simp only at this
      subst this
      exact ⟨h1, ⟨rfl, rfl⟩, rfl⟩
  · simp only [Formula.realize_bot, false_iff, not_and]
    intro _ h2
    exact h (congrArg Prod.fst h2)

theorem rel_thr (x : interp.Map A) : RelMap Spec.thrR ![x] ↔ IsThrS x.1 x.2 := by
  rw [FOInterpretation.relMap_map]
  change (thrF x.1).Realize _ ↔ _
  obtain ⟨s, v⟩ := x
  cases s with
  | mk j => simp [thrF, IsThrS]
  | mb j s => simp [thrF, IsThrS, and_assoc]
  | g k r => simp [thrF, IsThrS]
  | vl r => simp [thrF, IsThrS]
  | iso => simp [thrF, IsThrS]

/-- Agreement of tuple elements is equality of their values. -/
theorem agree_iff {x y : interp.Map A} (hx : IsTupS x.1 x.2) (hy : IsTupS y.1 y.2) (i : Fin 5) :
    Spec.Agree i x y ↔ valOf x i = valOf y i := by
  simp only [Spec.Agree, rel_val]
  constructor
  · rintro ⟨w, ⟨-, rfl⟩, ⟨-, h⟩⟩
    exact h
  · intro h
    exact ⟨valOf x i, ⟨hx, rfl⟩, ⟨hy, h⟩⟩

end Semantics

end Proof
