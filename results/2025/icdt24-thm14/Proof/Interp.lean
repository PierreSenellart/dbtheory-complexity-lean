import Proof.Inst
import DescriptiveComplexity.OrderWalk
import DescriptiveComplexity.Relativized
import DescriptiveComplexity.Problems.ThreeColorability

/-!
# The first-order interpretation

The reduction from 3-colourability is a relativized ordered first-order
interpretation of dimension 2. A pair `(u, v)` of elements of the input graph
stands for the pair of vertices of indices `ι u`, `ι v` in the linear order, and
for the number `N = n * ι u + ι v`.

The tags are the shapes of the nodes of the four trees of the instance
(`Thm14.inst`) and three kinds of bit positions:

* `root`: the root (the tuple is forced to be `(min, min)`);
* `d`: the gadget `D_{u,v}`, at address `[N]`;
* `ch c`: its child `c`, at address `[c, N]`;
* `lf c b`: the child `b` of the child `c`, at address `[b, c, N]`;
* the bit positions `0` and `1` (`c0`, `c1`) and `2 + N` (`pp`).

In the body and the head, only the children `0, 1, 2` of `D_{u,v}` exist, and only
the children of its child `1`; the domain formula removes the other tags.
-/

namespace Thm14

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

/-! ### Tags -/

/-- The shape of a node of one of the trees. -/
inductive Sh : Type where
  | root
  | d
  | ch (c : Fin 9)
  | lf (c : Fin 9) (b : Fin 2)
  deriving DecidableEq

/-- The bit positions. -/
inductive PSh : Type where
  | c0
  | c1
  | pp
  deriving DecidableEq

/-- An injection of shapes into a finite type. -/
def Sh.code : Sh → Option (Option (Fin 9 ⊕ (Fin 9 × Fin 2)))
  | .root => none
  | .d => some none
  | .ch c => some (some (.inl c))
  | .lf c b => some (some (.inr (c, b)))

instance : Finite Sh :=
  Finite.of_injective Sh.code fun x y h => by
    cases x <;> cases y <;> simp_all [Sh.code]

instance : Fintype PSh where
  elems := {.c0, .c1, .pp}
  complete x := by cases x <;> simp

instance : Fintype TreeKind where
  elems := {.body, .head, .source, .target}
  complete x := by cases x <;> simp

/-- The tags of the interpretation. -/
abbrev Tg : Type := (TreeKind × Sh) ⊕ PSh

/-- The trees of the data (as opposed to the patterns). -/
def isData : TreeKind → Bool
  | .source => true
  | .target => true
  | _ => false

/-- The shapes that exist in a tree. -/
def valid (k : TreeKind) : Sh → Bool
  | .root => true
  | .d => true
  | .ch c => isData k || decide (c.val < 3)
  | .lf c _ => isData k || decide (c.val = 1)

/-! ### Ranks in the linear order -/

section Rank

variable {A : Type} [LinearOrder A] [Finite A]

/-- The order isomorphism between `Fin (Nat.card A)` and `A`. -/
noncomputable def oi (A : Type) [LinearOrder A] [Finite A] : Fin (Nat.card A) ≃o A :=
  letI := Fintype.ofFinite A
  monoEquivOfFin A Nat.card_eq_fintype_card.symm

/-- The rank of an element. -/
noncomputable def ι (a : A) : ℕ := ((oi A).symm a : ℕ)

theorem ι_lt (a : A) : ι a < Nat.card A := ((oi A).symm a).isLt

theorem ι_inj {a b : A} : ι a = ι b ↔ a = b := by
  unfold ι
  rw [← Fin.ext_iff]
  exact (oi A).symm.injective.eq_iff

theorem ι_le {a b : A} : ι a ≤ ι b ↔ a ≤ b := by
  unfold ι
  rw [← Fin.le_iff_val_le_val]
  exact (oi A).symm.le_iff_le

theorem ι_lt_iff {a b : A} : ι a < ι b ↔ a < b := by
  unfold ι
  rw [← Fin.lt_def]
  exact (oi A).symm.lt_iff_lt

theorem ι_oi (i : Fin (Nat.card A)) : ι (oi A i) = i := by
  simp [ι]

/-- The element of a rank. -/
noncomputable def ofRank (i : ℕ) (h : i < Nat.card A) : A := oi A ⟨i, h⟩

theorem ι_ofRank (i : ℕ) (h : i < Nat.card A) : ι (ofRank i h) = i := by
  simp [ofRank, ι_oi]

theorem card_pos (a : A) : 0 < Nat.card A := by
  have := ι_lt a; omega

theorem ι_min {a : A} : (∀ z : A, a ≤ z) ↔ ι a = 0 := by
  constructor
  · intro h
    have := ι_le.mpr (h (ofRank 0 (card_pos a)))
    rw [ι_ofRank] at this
    omega
  · intro h z
    rw [← ι_le, h]
    exact Nat.zero_le _

theorem ι_max {a : A} : (∀ z : A, z ≤ a) ↔ ι a + 1 = Nat.card A := by
  constructor
  · intro h
    have h1 := ι_le.mpr (h (ofRank (Nat.card A - 1) (by have := card_pos a; omega)))
    rw [ι_ofRank] at h1
    have := ι_lt a
    omega
  · intro h z
    rw [← ι_le]
    have := ι_lt z
    omega

theorem ι_succ {a b : A} : (a < b ∧ ∀ z : A, ¬ (a < z ∧ z < b)) ↔ ι b = ι a + 1 := by
  constructor
  · rintro ⟨hab, h⟩
    have h1 := ι_lt_iff.mpr hab
    by_contra hne
    have hlt : ι a + 1 < Nat.card A := by have := ι_lt b; omega
    exact h (ofRank (A := A) (ι a + 1) hlt)
      ⟨ι_lt_iff.mp (by rw [ι_ofRank]; omega), ι_lt_iff.mp (by rw [ι_ofRank]; omega)⟩
  · intro h
    refine ⟨ι_lt_iff.mp (by omega), fun z ⟨h1, h2⟩ => ?_⟩
    have := ι_lt_iff.mpr h1
    have := ι_lt_iff.mpr h2
    omega

end Rank

/-! ### Pairs as numbers -/

/-- The number of a pair. -/
def pr (n u v : ℕ) : ℕ := n * u + v

theorem pr_inj {n u v u' v' : ℕ} (hv : v < n) (hv' : v' < n) :
    pr n u v = pr n u' v' ↔ u = u' ∧ v = v' := by
  constructor
  · intro h
    have h1 := div_mod_pair (u := u) hv
    have h2 := div_mod_pair (u := u') hv'
    unfold pr at h
    rw [h] at h1
    exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem pr_eq_zero {n u v : ℕ} (hn : 0 < n) : pr n u v = 0 ↔ u = 0 ∧ v = 0 := by
  unfold pr
  constructor
  · intro h
    have : n * u = 0 := by omega
    rcases Nat.mul_eq_zero.mp this with h' | h'
    · omega
    · omega
  · rintro ⟨rfl, rfl⟩; simp

theorem pr_succ {n u v u' v' : ℕ} (hv : v < n) (hv' : v' < n) :
    pr n u' v' = pr n u v + 1 ↔ (u' = u ∧ v' = v + 1) ∨ (u' = u + 1 ∧ v + 1 = n ∧ v' = 0) := by
  constructor
  · intro h
    by_cases hlt : v + 1 < n
    · have : pr n u' v' = pr n u (v + 1) := h
      exact Or.inl ((pr_inj hv' hlt).mp this)
    · have hvn : v + 1 = n := by omega
      have : pr n u' v' = pr n (u + 1) 0 := by
        unfold pr at h ⊢; rw [Nat.mul_succ]; omega
      have := (pr_inj hv' (by omega)).mp this
      exact Or.inr ⟨this.1, hvn, this.2⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, hvn, rfl⟩)
    · unfold pr; omega
    · unfold pr; rw [Nat.mul_succ]; omega

theorem pr_lt {n u v : ℕ} (hu : u < n) (hv : v < n) : pr n u v < n * n := pair_lt hu hv

/-! ### Formulas -/

/-- The ordered expansion of the vocabulary of graphs. -/
abbrev Lg : Language := Language.graph.sum Language.order

/-- The adjacency symbol in the ordered expansion. -/
abbrev adjS : Lg.Relations 2 := Sum.inl adj

section Formulas

variable {α : Type}

/-- `x = y`. -/
noncomputable def eqF (x y : α) : Lg.Formula α := Term.equal (Term.var x) (Term.var y)

/-- `adj(x, y)`. -/
noncomputable def adjF (x y : α) : Lg.Formula α :=
  Relations.formula₂ adjS (Term.var x) (Term.var y)

/-- A constant formula. -/
noncomputable def boolF (b : Bool) : Lg.Formula α := if b then ⊤ else ⊥

variable {r : ℕ}

/-- The two tuples `i` and `i'` are equal. -/
noncomputable def eqCoF (i i' : Fin r) : Lg.Formula (Fin r × Fin 2) :=
  eqF (i, 0) (i', 0) ⊓ eqF (i, 1) (i', 1)

/-- The tuple `i` is `(min, min)`. -/
noncomputable def minCoF (i : Fin r) : Lg.Formula (Fin r × Fin 2) :=
  minF (L := Language.graph) (i, 0) ⊓ minF (L := Language.graph) (i, 1)

/-- The tuple `i'` is the successor of the tuple `i` in lexicographic order. -/
noncomputable def lexSuccF (i i' : Fin r) : Lg.Formula (Fin r × Fin 2) :=
  (eqF (i, 0) (i', 0) ⊓ succF (L := Language.graph) (i, 1) (i', 1)) ⊔
    (succF (L := Language.graph) (i, 0) (i', 0) ⊓
      (maxF (L := Language.graph) (i, 1) ⊓ minF (L := Language.graph) (i', 1)))

variable {A : Type} [Language.graph.Structure A] [LinearOrder A]

@[simp] theorem realize_eqF (x y : α) (v : α → A) : (eqF x y).Realize v ↔ v x = v y := by
  simp [eqF]

@[simp] theorem realize_adjF (x y : α) (v : α → A) :
    (adjF x y).Realize v ↔ RelMap adj ![v x, v y] := by
  unfold adjF
  rw [Formula.realize_rel₂]
  simp only [Term.realize_var]
  exact relMap_sumInl _ _

@[simp] theorem realize_boolF (b : Bool) (v : α → A) : (boolF b).Realize v ↔ b = true := by
  cases b <;> simp [boolF]

variable [Finite A]

@[simp] theorem realize_eqCoF (i i' : Fin r) (v : Fin r × Fin 2 → A) :
    (eqCoF i i').Realize v ↔ ι (v (i, 0)) = ι (v (i', 0)) ∧ ι (v (i, 1)) = ι (v (i', 1)) := by
  simp [eqCoF, ι_inj]

@[simp] theorem realize_minCoF (i : Fin r) (v : Fin r × Fin 2 → A) :
    (minCoF i).Realize v ↔ ι (v (i, 0)) = 0 ∧ ι (v (i, 1)) = 0 := by
  simp only [minCoF, Formula.realize_inf, realize_minF, ι_min]

@[simp] theorem realize_lexSuccF (i i' : Fin r) (v : Fin r × Fin 2 → A) :
    (lexSuccF i i').Realize v ↔
      pr (Nat.card A) (ι (v (i', 0))) (ι (v (i', 1))) =
        pr (Nat.card A) (ι (v (i, 0))) (ι (v (i, 1))) + 1 := by
  simp only [lexSuccF, Formula.realize_sup, Formula.realize_inf, realize_eqF, realize_succF,
    realize_maxF, realize_minF, ι_succ, ι_max, ι_min]
  rw [pr_succ (ι_lt _) (ι_lt _), ← ι_inj]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨h1.symm, h2⟩
    · exact Or.inr ⟨h1, h2, h3⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨h1.symm, h2⟩
    · exact Or.inr ⟨h1, h2, h3⟩

end Formulas

/-! ### The interpretation -/

/-- The address of a node of a shape, `N` being the number of its pair. -/
def addr (N : ℕ) : Sh → List ℕ
  | .root => []
  | .d => [N]
  | .ch c => [c.val, N]
  | .lf c b => [b.val, c.val, N]

/-- The domain formula. -/
noncomputable def domF : Tg → Lg.Formula (Fin 2)
  | .inl (_, .root) => minF (L := Language.graph) 0 ⊓ minF (L := Language.graph) 1
  | .inl (k, .d) => boolF (valid k .d)
  | .inl (k, .ch c) => boolF (valid k (.ch c))
  | .inl (k, .lf c b) => boolF (valid k (.lf c b))
  | .inr .c0 => minF (L := Language.graph) 0 ⊓ minF (L := Language.graph) 1
  | .inr .c1 => minF (L := Language.graph) 0 ⊓ minF (L := Language.graph) 1
  | .inr .pp => ⊤

/-- The label of a node of a pattern (its numbers are those of the pair `(u, v)`). -/
def labP (n u v : ℕ) : Sh → PLabel
  | .root => .lab 2
  | .d => .lab 0
  | .ch c => if c.val = 0 then .ivar (wv (pr n u v)) else if c.val = 1 then .lab 0
      else .ivar (wv (pr n u v) + 1)
  | .lf _ b => .tvar (xv n (if b.val = 0 then u else v))

/-- The label of a node of the data trees. -/
def labD (G : ℕ → ℕ → Bool) (u v : ℕ) : Sh → ℕ
  | .root => 2
  | .d => 0
  | .ch c => pLabel G u v c
  | .lf c b => (if b.val = 0 then c.val / 3 else c.val % 3) + 1

/-- The tree of a tag. -/
def tKind : Tg → Option TreeKind
  | .inl (k, _) => some k
  | .inr _ => none

/-- The shape of a tag. -/
def tShape : Tg → Option Sh
  | .inl (_, s) => some s
  | .inr _ => none

/-- The kind of label of the nodes of a tag, read by `f`. -/
def kindB (f : PLabel → Bool) : Tg → Bool
  | .inl (k, s) => !isData k && f (labP 0 0 0 s)
  | .inr _ => false

/-- First child, on shapes. -/
noncomputable def fcS : Sh → Sh → Lg.Formula (Fin 2 × Fin 2)
  | .root, .root => ⊥
  | .root, .d => minCoF 1
  | .root, .ch _ => ⊥
  | .root, .lf _ _ => ⊥
  | .d, .root => ⊥
  | .d, .d => ⊥
  | .d, .ch c => boolF (c.val == 0) ⊓ eqCoF 0 1
  | .d, .lf _ _ => ⊥
  | .ch _, .root => ⊥
  | .ch _, .d => ⊥
  | .ch _, .ch _ => ⊥
  | .ch c, .lf c' b => boolF (c == c' && b.val == 0) ⊓ eqCoF 0 1
  | .lf _ _, _ => ⊥

/-- Next sibling, on shapes. -/
noncomputable def nsS : Sh → Sh → Lg.Formula (Fin 2 × Fin 2)
  | .root, _ => ⊥
  | .d, .root => ⊥
  | .d, .d => lexSuccF 0 1
  | .d, .ch _ => ⊥
  | .d, .lf _ _ => ⊥
  | .ch _, .root => ⊥
  | .ch _, .d => ⊥
  | .ch c, .ch c' => boolF (c'.val == c.val + 1) ⊓ eqCoF 0 1
  | .ch _, .lf _ _ => ⊥
  | .lf _ _, .root => ⊥
  | .lf _ _, .d => ⊥
  | .lf _ _, .ch _ => ⊥
  | .lf c b, .lf c' b' => boolF (c == c' && b.val == 0 && b'.val == 1) ⊓ eqCoF 0 1

/-- A relation between two nodes of the same tree, from a relation on shapes. -/
noncomputable def sameTree (F : Sh → Sh → Lg.Formula (Fin 2 × Fin 2)) :
    Tg → Tg → Lg.Formula (Fin 2 × Fin 2)
  | .inl (k, s), .inl (k', s') => if k = k' then F s s' else ⊥
  | .inl _, .inr _ => ⊥
  | .inr _, _ => ⊥

/-- The successor of bit positions. -/
noncomputable def succT : Tg → Tg → Lg.Formula (Fin 2 × Fin 2)
  | .inr .c0, .inr .c1 => ⊤
  | .inr .c1, .inr .pp => minCoF 1
  | .inr .pp, .inr .pp => lexSuccF 0 1
  | .inr .c0, .inr .c0 => ⊥
  | .inr .c0, .inr .pp => ⊥
  | .inr .c1, .inr .c0 => ⊥
  | .inr .c1, .inr .c1 => ⊥
  | .inr .pp, .inr .c0 => ⊥
  | .inr .pp, .inr .c1 => ⊥
  | .inr _, .inl _ => ⊥
  | .inl _, _ => ⊥

/-- The bit `j < 2` of the label of a node of the data trees. -/
noncomputable def bitDj (j : ℕ) : Sh → Lg.Formula (Fin 2 × Fin 2)
  | .root => boolF ((2 : ℕ).testBit j)
  | .d => ⊥
  | .ch c => boolF (j == 0 && c.val / 3 == c.val % 3) ⊓ adjF (0, 0) (0, 1)
  | .lf c b => boolF (((if b.val = 0 then c.val / 3 else c.val % 3) + 1).testBit j)

/-- The bits of the labels of the data trees. -/
noncomputable def bitD (s : Sh) : PSh → Lg.Formula (Fin 2 × Fin 2)
  | .c0 => bitDj 0 s
  | .c1 => bitDj 1 s
  | .pp => ⊥

/-- The bits of the labels of the patterns. -/
noncomputable def bitP : Sh → PSh → Lg.Formula (Fin 2 × Fin 2)
  | .root, .c0 => ⊥
  | .root, .c1 => ⊤
  | .root, .pp => ⊥
  | .d, _ => ⊥
  | .ch c, .c0 => boolF (c.val == 2)
  | .ch _, .c1 => ⊥
  | .ch c, .pp => boolF (c.val == 0 || c.val == 2) ⊓ eqCoF 0 1
  | .lf _ _, .c0 => ⊥
  | .lf _ _, .c1 => ⊥
  | .lf _ b, .pp => eqF (1, 0) (0, b) ⊓ eqF (1, 1) (0, b)

/-- The bit relation. -/
noncomputable def bitT : Tg → Tg → Lg.Formula (Fin 2 × Fin 2)
  | .inl (k, s), .inr q => if isData k then bitD s q else bitP s q
  | .inl _, .inl _ => ⊥
  | .inr _, _ => ⊥

/-- The defining formulas of the relations. -/
noncomputable def relF : ∀ {r : ℕ}, Spec.L.Relations r → (Fin r → Tg) → Lg.Formula (Fin r × Fin 2)
  | _, .body, ts => boolF (tKind (ts 0) == some .body)
  | _, .head, ts => boolF (tKind (ts 0) == some .head)
  | _, .source, ts => boolF (tKind (ts 0) == some .source)
  | _, .target, ts => boolF (tKind (ts 0) == some .target)
  | _, .root, ts => boolF (tShape (ts 0) == some .root)
  | _, .pos, ts => boolF (tKind (ts 0)).isNone
  | _, .lab, ts => boolF (kindB isLab (ts 0))
  | _, .nvar, ts => boolF (kindB isNVar (ts 0))
  | _, .tvar, ts => boolF (kindB isTVar (ts 0))
  | _, .ivar, ts => boolF (kindB isIVar (ts 0))
  | _, .firstChild, ts => sameTree fcS (ts 0) (ts 1)
  | _, .nextSibling, ts => sameTree nsS (ts 0) (ts 1)
  | _, .succ, ts => succT (ts 0) (ts 1)
  | _, .bit, ts => bitT (ts 0) (ts 1)

/-- The interpretation. -/
noncomputable def interp : RelFOInterpretation Lg Spec.L Tg 2 where
  relFormula := relF
  domFormula := domF

end Thm14
