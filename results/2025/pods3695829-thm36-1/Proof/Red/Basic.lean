import Spec
import Proof.Datalog
import Mathlib.Tactic.DeriveFintype

/-!
# The reduction to hyperflows: basic data and formula builders

For a fixed query `q`, the ground hypergraph of an instance is interpreted in the instance,
in dimension `dimq q`, with one tag per predicate of `idb(Σ)` (nodes), per rule (hyperedges),
per rule and body position (ports), per predicate of `edb(Σ)` (facts), plus a root port and
two kinds of bit positions.
-/

set_option linter.unusedSectionVars false

namespace Proof.Red

open FirstOrder Language Structure DescriptiveComplexity Problem

variable (q : Param)

/-- The ordered expansion of the vocabulary of the instances. -/
abbrev Lq : Language := (Spec.L q).sum Language.order

/-- The predicates of `idb(Σ)`, without repetitions. -/
def idbL : List Pred := (q.query.prog.map (·.head.pred)).dedup

/-- The predicates of `edb(Σ)`, without repetitions. -/
def edbL : List Pred := (Spec.edbList q).dedup

/-- The size of the program, a bound on all arities and numbers of variables. -/
def progSize : ℕ :=
  (q.query.prog.map (fun σ => σ.head.args.length + (σ.body.map (·.args.length)).sum)).sum

/-- A bound on the lengths of the rule bodies. -/
def bodyBound : ℕ := 1 + (q.query.prog.map (fun σ => σ.body.length)).sum

/-- The dimension of the interpretation. -/
def dimq : ℕ := 4 + progSize q + (edbL q).length

/-- The tags of the interpretation. -/
inductive Tg
  | node (k : Fin (idbL q).length)
  | edge (i : Fin q.query.prog.length)
  | port (i : Fin q.query.prog.length) (j : Fin (bodyBound q))
  | fact (k : Fin (edbL q).length)
  | root
  | posLow
  | posHigh
  deriving DecidableEq, Fintype

instance : Nonempty (Tg q) := ⟨.root⟩

variable {q}

/-- The kind of a tag. -/
def Tg.kind : Tg q → ℕ
  | .posLow => 0
  | .posHigh => 1
  | .root => 2
  | .node _ => 3
  | .edge _ => 4
  | .fact _ => 5
  | .port _ _ => 6

/-- The parameter of a tag. -/
def Tg.sub : Tg q → ℕ
  | .node k => k
  | .edge i => i
  | .fact k => k
  | .port i j => Nat.pair i j
  | _ => 0

/-- An injective numbering of the tags, the low positions first, then the high ones. -/
def Tg.idx (t : Tg q) : ℕ := Nat.pair t.kind t.sub

theorem Tg.idx_injective : Function.Injective (Tg.idx (q := q)) := by
  intro t t' h
  have h1 := Nat.pair_eq_pair.mp h
  cases t <;> cases t' <;> simp_all [Tg.kind, Tg.sub, Fin.ext_iff]

theorem Tg.idx_posLow_lt (t : Tg q) (ht : t ≠ .posLow) : (Tg.posLow : Tg q).idx < t.idx := by
  have : 0 < t.idx := by
    rcases Nat.eq_zero_or_pos t.idx with h | h
    · exfalso; apply ht
      have := Nat.pair_eq_pair.mp (show Nat.pair t.kind t.sub = Nat.pair 0 0 from h)
      cases t <;> simp_all [Tg.kind]
    · exact h
  have h00 : (Tg.posLow : Tg q).idx = 0 := rfl
  rw [h00]; exact this

/-- A coordinate index, `0` when out of range. -/
def ix (a : ℕ) : Fin (dimq q) := if h : a < dimq q then ⟨a, h⟩ else ⟨0, by simp [dimq]⟩

theorem ix_val {a : ℕ} (h : a < dimq q) : (ix (q := q) a).val = a := by simp [ix, h]

/-! ### Formula builders -/

section Builders

variable {α : Type}

/-- An atom of the vocabulary of the instances. -/
def symF {n : ℕ} (R : Spec.Sym q n) (xs : Fin n → α) : (Lq q).Formula α :=
  Relations.formula (Sum.inl R : (Lq q).Relations n) (fun i => Term.var (xs i))

/-- `x ≤ y` in the given order. -/
def leqF (x y : α) : (Lq q).Formula α := Relations.formula₂ leSymb (Term.var x) (Term.var y)

/-- `x = y`. -/
def eqF (x y : α) : (Lq q).Formula α := Term.equal (Term.var x) (Term.var y)

/-- `x` is a bit position. -/
def posnF (x : α) : (Lq q).Formula α := symF Spec.Sym.posn ![x]

/-- `x` is a foreign element. -/
def foreignF (x : α) : (Lq q).Formula α := symF Spec.Sym.foreign ![x]

/-- `le x y`. -/
def leF (x y : α) : (Lq q).Formula α := symF Spec.Sym.le ![x, y]

/-- `bit x y`. -/
def bitF (x y : α) : (Lq q).Formula α := symF Spec.Sym.bit ![x, y]

/-- The order used on coordinates: the positions first, ordered by `le`, then the other
elements, ordered by the given order. -/
def le'F (x y : α) : (Lq q).Formula α :=
  (posnF x ⊓ (posnF y ⊓ leF x y)) ⊔ ((posnF x ⊓ ∼(posnF y)) ⊔ (∼(posnF x) ⊓ (∼(posnF y) ⊓ leqF x y)))

/-- The lexicographic order of tuples. -/
def lexF : ∀ {n : ℕ}, (Fin n → α) → (Fin n → α) → (Lq q).Formula α
  | 0, _, _ => ⊤
  | _ + 1, x, y => (le'F (x 0) (y 0) ⊓ ∼(eqF (x 0) (y 0))) ⊔
      (eqF (x 0) (y 0) ⊓ lexF (Fin.tail x) (Fin.tail y))

/-- `z` is the least element of the given order. -/
noncomputable def isBotF (z : α) : (Lq q).Formula α :=
  Formula.iAlls Unit (leqF (Sum.inl z) (Sum.inr ()))

/-- The coordinates of `x` from `m` on are the least element. -/
noncomputable def canonF (x : Fin (dimq q) → α) (m : ℕ) : (Lq q).Formula α :=
  Formula.iInf fun c : Fin (dimq q) => if m ≤ c.val then isBotF (x c) else ⊤

end Builders

/-! ### Realization -/

section Realize

variable {A : Type} [(Spec.L q).Structure A] [LinearOrder A] {α : Type} {v : α → A}

@[simp]
theorem realize_symF {n : ℕ} (R : Spec.Sym q n) (xs : Fin n → α) :
    (symF R xs).Realize v ↔ RelMap (L := Spec.L q) R (v ∘ xs) := by
  simp only [symF, Formula.realize_rel, Term.realize_var]
  rfl

@[simp]
theorem realize_leqF (x y : α) : (leqF (q := q) x y).Realize v ↔ v x ≤ v y := by
  simp [leqF, Formula.realize_rel₂]

@[simp]
theorem realize_eqF (x y : α) : (eqF (q := q) x y).Realize v ↔ v x = v y := by
  simp [eqF]

theorem comp_vec1 (f : α → A) (a : α) : f ∘ ![a] = ![f a] := by
  funext i; fin_cases i; rfl

theorem comp_vec2 (f : α → A) (a b : α) : f ∘ ![a, b] = ![f a, f b] := by
  funext i; fin_cases i <;> rfl

@[simp]
theorem realize_posnF (x : α) : (posnF (q := q) x).Realize v ↔ Spec.Posn q (v x) := by
  simp [posnF, comp_vec1, Spec.Posn]

@[simp]
theorem realize_foreignF (x : α) : (foreignF (q := q) x).Realize v ↔ Spec.Foreign q (v x) := by
  simp [foreignF, comp_vec1, Spec.Foreign]

@[simp]
theorem realize_leF (x y : α) : (leF (q := q) x y).Realize v ↔ Spec.Le q (v x) (v y) := by
  simp [leF, comp_vec2, Spec.Le]

@[simp]
theorem realize_bitF (x y : α) : (bitF (q := q) x y).Realize v ↔ Spec.Bit q (v x) (v y) := by
  simp [bitF, comp_vec2, Spec.Bit]

/-- The order used on coordinates. -/
def le' (a b : A) : Prop :=
  (Spec.Posn q a ∧ Spec.Posn q b ∧ Spec.Le q a b) ∨ (Spec.Posn q a ∧ ¬Spec.Posn q b) ∨
    (¬Spec.Posn q a ∧ ¬Spec.Posn q b ∧ a ≤ b)

@[simp]
theorem realize_le'F (x y : α) : (le'F (q := q) x y).Realize v ↔ le' (q := q) (v x) (v y) := by
  simp [le'F, le']

/-- The lexicographic order of tuples, for a relation on the coordinates. -/
def lexTup (le : A → A → Prop) : ∀ {n : ℕ}, (Fin n → A) → (Fin n → A) → Prop
  | 0, _, _ => True
  | _ + 1, x, y => (le (x 0) (y 0) ∧ x 0 ≠ y 0) ∨ (x 0 = y 0 ∧ lexTup le (Fin.tail x) (Fin.tail y))

theorem realize_lexF : ∀ {n : ℕ} (x y : Fin n → α),
    (lexF (q := q) x y).Realize v ↔ lexTup (le' (q := q)) (v ∘ x) (v ∘ y)
  | 0, _, _ => by simp [lexF, lexTup]
  | n + 1, x, y => by
    have ih := realize_lexF (Fin.tail x) (Fin.tail y)
    simp only [lexF, Formula.realize_sup, Formula.realize_inf, Formula.realize_not,
      realize_le'F, realize_eqF, ih, lexTup, Function.comp_apply]
    rfl

@[simp]
theorem realize_isBotF (z : α) : (isBotF (q := q) z).Realize v ↔ ∀ y : A, v z ≤ y := by
  simp only [isBotF, Formula.realize_iAlls, realize_leqF, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h y => h (fun _ => y), fun h i => h (i ())⟩

@[simp]
theorem realize_canonF (x : Fin (dimq q) → α) (m : ℕ) :
    (canonF x m).Realize v ↔ ∀ c : Fin (dimq q), m ≤ c.val → ∀ y : A, v (x c) ≤ y := by
  simp only [canonF, Formula.realize_iInf]
  refine forall_congr' fun c => ?_
  split_ifs with h
  · simp [h]
  · simp [h]

end Realize

/-! ### Linearity of the lexicographic order -/

section Lex

variable {A : Type} {le : A → A → Prop}

theorem isLinOrd_unique_tuple : IsLinOrd (fun (_ _ : Fin 0 → A) => True) :=
  ⟨fun _ => trivial, fun _ _ _ _ _ => trivial, fun a b _ _ => funext fun i => i.elim0,
    fun _ _ => Or.inl trivial⟩

theorem isLinOrd_lexTup (h : IsLinOrd le) : ∀ n : ℕ, IsLinOrd (lexTup le (n := n))
  | 0 => by
    have : (lexTup le (n := 0)) = fun _ _ => True := by funext x y; simp [lexTup]
    rw [this]; exact isLinOrd_unique_tuple
  | n + 1 => by
    have ih := isLinOrd_lexTup h n
    refine isLinOrd_of_key (isLinOrd_lexRel h ih) (fun x => (x 0, Fin.tail x)) ?_ ?_
    · intro x y hxy
      simp only [Prod.mk.injEq] at hxy
      exact (Fin.cons_self_tail x).symm.trans (by rw [hxy.1, hxy.2, Fin.cons_self_tail])
    · intro x y
      rfl

end Lex

end Proof.Red
