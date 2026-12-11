import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Numbers.BinEnum
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Vocabulary

/-!
# Satisfiability of CCQ= queries, on finite structures

The vocabulary, the problem on finite structures, the well-formedness sentence, the
encoding of `Problem.Instance` and the decoding back, for Lemma 9 of Gottlob, Manna,
Pieris, Ricioppo (ICDT 2026): deciding whether a query of CCQ= is satisfiable is
coNP-complete.

See `Spec.NOTES.md` for a description of the encoding.
-/

namespace FirstOrder.Language

/-- The relational vocabulary of encoded CCQ= queries. The universe holds bit positions
(linearly ordered by `le`, also used as argument slots), schema entries, answer entries,
atoms (positive, or members of a negated conjunction), equalities, inequalities and
negated conjunctions. Numbers (relation names, arities, constants and variables) are
written in binary over the bit positions. -/
fo_language ccqSat with cs where
  /-- `posn p`: `p` is a bit position (also an argument slot). -/
  posn : 1
  /-- `le p q`: the position `p` is below or equal to the position `q`. -/
  le : 2
  /-- `sch x`: `x` is an entry `(R, ar(R))` of the schema. -/
  sch : 1
  /-- `ans x`: `x` is an entry of the answer tuple `ū`. -/
  ans : 1
  /-- `patom x`: `x` is an atom of `rel(Φ₁)`. -/
  patom : 1
  /-- `inBlk x b`: `x` is an atom of the negated conjunction `b`. -/
  inBlk : 2
  /-- `blk b`: `b` is a negated conjunction `Φ₃ⁱ`. -/
  blk : 1
  /-- `eqp x`: `x` is an equality `t = t'` of `eq(Φ₁)`. -/
  eqp : 1
  /-- `neqp x`: `x` is an inequality `t ≠ t'` of `Φ₂`. -/
  neqp : 1
  /-- `bit x p`: the bit at position `p` of the number carried by `x` is `1`. The number
  is the relation name of a schema entry or of an atom, or the variable of an answer
  entry. -/
  bit : 2
  /-- `abit x p`: the bit at position `p` of the arity of the schema entry `x` is `1`. -/
  abit : 2
  /-- `hasArg x s`: the atom (or (in)equality) `x` has an argument in the slot `s`. -/
  hasArg : 2
  /-- `argVar x s`: the argument of `x` in the slot `s` is a variable (otherwise it is a
  constant). -/
  argVar : 2
  /-- `argBit x s p`: the bit at position `p` of the name of the argument of `x` in the
  slot `s` is `1`. -/
  argBit : 3

end FirstOrder.Language

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-- The vocabulary of encoded CCQ= queries. -/
abbrev L : FirstOrder.Language := FirstOrder.Language.ccqSat

/-! ### Queries as sets

The yes-instances of `Problem.IsYes` depend on the lists of an instance only through
membership. `AbsInstance` holds the same data as sets, and `AbsInstance.IsYes` is
`Problem.IsYes` read on sets. -/

/-- A ccq= with its schema, every list of `Problem.Instance` replaced by the set of its
elements (each negated conjunction becoming a set of atoms). -/
structure AbsInstance where
  /-- The schema, as a set of pairs `(R, ar(R))`. -/
  schema : Set (ℕ × ℕ)
  /-- The variables of the answer tuple. -/
  answer : Set ℕ
  /-- The relational atoms of `Φ₁`. -/
  posAtoms : Set Problem.Atom
  /-- The equalities of `Φ₁`. -/
  eqs : Set (Problem.Term × Problem.Term)
  /-- The inequalities of `Φ₂`. -/
  neqs : Set (Problem.Term × Problem.Term)
  /-- The negated conjunctions, each a set of atoms. -/
  negConj : Set (Set Problem.Atom)

namespace AbsInstance

/-- `v` is a variable of `Φ₁` (`Problem.Instance.PosVar`). -/
def PosVar (q : AbsInstance) (v : ℕ) : Prop :=
  (∃ a ∈ q.posAtoms, Problem.Term.var v ∈ a.args) ∨
  (∃ e ∈ q.eqs, e.1.HasVar v ∨ e.2.HasVar v)

/-- Syntactic well-formedness (`Problem.Instance.WellFormed`). -/
def WellFormed (q : AbsInstance) : Prop :=
  (∀ p ∈ q.schema, 0 < p.2) ∧
  (∀ p ∈ q.schema, ∀ p' ∈ q.schema, p.1 = p'.1 → p.2 = p'.2) ∧
  (∀ a ∈ q.posAtoms, (a.pred, a.args.length) ∈ q.schema) ∧
  (∀ B ∈ q.negConj, ∀ a ∈ B, (a.pred, a.args.length) ∈ q.schema) ∧
  q.posAtoms.Nonempty ∧
  (∀ v ∈ q.answer, q.PosVar v) ∧
  (∀ e ∈ q.neqs, ∀ v, (e.1.HasVar v ∨ e.2.HasVar v) → q.PosVar v) ∧
  (∀ B ∈ q.negConj, B.Nonempty)

/-- Yes-instances (`Problem.IsYes`): well-formed, and there are a database `D` over the
schema and an assignment `h` satisfying the four conditions of `Problem.IsAnswer` (the
answer tuple being `h(ū)`). -/
def IsYes (q : AbsInstance) : Prop :=
  q.WellFormed ∧
  ∃ D : Finset Problem.Fact,
    (D.Nonempty ∧ ∀ f ∈ D, (f.pred, f.args.length) ∈ q.schema) ∧
    ∃ h : ℕ → ℕ,
      (∀ a ∈ q.posAtoms, a.eval h ∈ D) ∧
      (∀ e ∈ q.eqs, e.1.eval h = e.2.eval h) ∧
      (∀ e ∈ q.neqs, e.1.eval h ≠ e.2.eval h) ∧
      (∀ B ∈ q.negConj, ¬ ∃ g : ℕ → ℕ,
          (∀ v, q.PosVar v → g v = h v) ∧ ∀ a ∈ B, a.eval g ∈ D)

/-- The sets of a concrete instance. -/
def ofInstance (q : Problem.Instance) : AbsInstance where
  schema := {p | p ∈ q.schema}
  answer := {v | v ∈ q.answer}
  posAtoms := {a | a ∈ q.posAtoms}
  eqs := {e | e ∈ q.eqs}
  neqs := {e | e ∈ q.neqs}
  negConj := {B | ∃ l ∈ q.negConj, B = {a | a ∈ l}}

/-- Quantifying over the negated conjunctions of `ofInstance q`. -/
theorem forall_negConj (q : Problem.Instance) (P : Set Problem.Atom → Prop) :
    (∀ B ∈ (ofInstance q).negConj, P B) ↔ ∀ l ∈ q.negConj, P {a | a ∈ l} := by
  constructor
  · intro h l hl
    exact h _ ⟨l, hl, rfl⟩
  · rintro h B ⟨l, hl, rfl⟩
    exact h l hl

/-- `Problem.IsYes` depends on the lists of an instance only through their elements. -/
theorem isYes_ofInstance (q : Problem.Instance) :
    Problem.IsYes q ↔ (ofInstance q).IsYes := by
  have hpv : ∀ v, q.PosVar v ↔ (ofInstance q).PosVar v := fun v => Iff.rfl
  unfold Problem.IsYes IsYes Problem.Instance.WellFormed WellFormed
  rw [forall_negConj q (fun B => ∀ a ∈ B, (a.pred, a.args.length) ∈ (ofInstance q).schema),
    forall_negConj q (fun B => B.Nonempty)]
  have hne : q.posAtoms ≠ [] ↔ (ofInstance q).posAtoms.Nonempty := by
    exact ⟨fun h => List.exists_mem_of_ne_nil _ h, fun ⟨a, ha⟩ => List.ne_nil_of_mem ha⟩
  have hB : ∀ l : List Problem.Atom, l ≠ [] ↔ ({a | a ∈ l} : Set Problem.Atom).Nonempty := by
    intro l
    exact ⟨fun h => List.exists_mem_of_ne_nil _ h, fun ⟨a, ha⟩ => List.ne_nil_of_mem ha⟩
  refine and_congr ?_ ?_
  · simp only [Problem.Atom.OverSchema, hne, hB]
    rfl
  · refine exists_congr fun D => and_congr Iff.rfl ?_
    constructor
    · rintro ⟨c, h, -, h1, h2, h3, h4⟩
      refine ⟨h, h1, h2, h3, ?_⟩
      rw [forall_negConj q (fun B => ¬ ∃ g : ℕ → ℕ,
          (∀ v, (ofInstance q).PosVar v → g v = h v) ∧ ∀ a ∈ B, a.eval g ∈ D)]
      exact h4
    · rintro ⟨h, h1, h2, h3, h4⟩
      refine ⟨_, h, rfl, h1, h2, h3, ?_⟩
      rw [forall_negConj q (fun B => ¬ ∃ g : ℕ → ℕ,
          (∀ v, (ofInstance q).PosVar v → g v = h v) ∧ ∀ a ∈ B, a.eval g ∈ D)] at h4
      exact h4

end AbsInstance

/-! ### Reading a query off a structure -/

section Read

variable {A : Type} [L.Structure A]

/-- `p` is a bit position. -/
def Posn (p : A) : Prop := RelMap csPosn ![p]
/-- The order of the bit positions. -/
def Le (p q : A) : Prop := RelMap csLe ![p, q]
/-- `x` is a schema entry. -/
def Sch (x : A) : Prop := RelMap csSch ![x]
/-- `x` is an answer entry. -/
def Ans (x : A) : Prop := RelMap csAns ![x]
/-- `x` is an atom of `Φ₁`. -/
def PAtom (x : A) : Prop := RelMap csPatom ![x]
/-- `x` is an atom of the negated conjunction `b`. -/
def InBlk (x b : A) : Prop := RelMap csInBlk ![x, b]
/-- `b` is a negated conjunction. -/
def Blk (b : A) : Prop := RelMap csBlk ![b]
/-- `x` is an equality. -/
def Eqp (x : A) : Prop := RelMap csEqp ![x]
/-- `x` is an inequality. -/
def Neqp (x : A) : Prop := RelMap csNeqp ![x]
/-- Bit `p` of the number carried by `x`. -/
def Bit (x p : A) : Prop := RelMap csBit ![x, p]
/-- Bit `p` of the arity carried by `x`. -/
def ABit (x p : A) : Prop := RelMap csAbit ![x, p]
/-- `x` has an argument in slot `s`. -/
def HasArg (x s : A) : Prop := RelMap csHasArg ![x, s]
/-- The argument of `x` in slot `s` is a variable. -/
def ArgVar (x s : A) : Prop := RelMap csArgVar ![x, s]
/-- Bit `p` of the name of the argument of `x` in slot `s`. -/
def ArgBit (x s p : A) : Prop := RelMap csArgBit ![x, s, p]

/-- The rank of a position: the number of positions strictly below it. -/
noncomputable def rank (p : A) : ℕ := bitRank Le Posn p

/-- The number written in binary by a set of bits: `∑ 2 ^ rank p` over the positions `p`
of the set. -/
noncomputable def numOf (b : A → Prop) : ℕ := binNum Le Posn b

/-- The number carried by `x` (a relation name or a variable). -/
noncomputable def name (x : A) : ℕ := numOf (Bit x)

/-- The arity carried by `x`. -/
noncomputable def arity (x : A) : ℕ := numOf (ABit x)

/-- Bit `p` of the name of the argument of `x` in the slot of rank `k`. -/
def SlotBit (x : A) (k : ℕ) (p : A) : Prop := ∃ s, Posn s ∧ rank s = k ∧ ArgBit x s p

/-- The argument of `x` in the slot of rank `k` is a variable. -/
def SlotVar (x : A) (k : ℕ) : Prop := ∃ s, Posn s ∧ rank s = k ∧ ArgVar x s

open Classical in
/-- The argument of `x` in the slot of rank `k`. -/
noncomputable def termAt (x : A) (k : ℕ) : Problem.Term :=
  if SlotVar x k then .var (numOf (SlotBit x k)) else .const (numOf (SlotBit x k))

/-- The number of argument slots of `x`. -/
noncomputable def nargs (x : A) : ℕ := {s : A | Posn s ∧ HasArg x s}.ncard

/-- The atom carried by `x`: its relation name, and the arguments in its slots of ranks
`0, …, nargs x - 1`. -/
noncomputable def atomAt (x : A) : Problem.Atom :=
  ⟨name x, (List.range (nargs x)).map (termAt x)⟩

variable (A) in
/-- The query read off a structure: the schema entries `(name x, arity x)` of the
elements `x` marked `sch`, the variables `name x` of the elements marked `ans`, the atoms
`atomAt x` of the elements marked `patom`, the pairs of arguments in the slots of ranks
`0` and `1` of the elements marked `eqp` and `neqp`, and, for each element `b` marked
`blk`, the set of the atoms `atomAt x` of the elements `x` with `inBlk x b`. -/
noncomputable def read : AbsInstance where
  schema := {p | ∃ x : A, Sch x ∧ p = (name x, arity x)}
  answer := {v | ∃ x : A, Ans x ∧ v = name x}
  posAtoms := {a | ∃ x : A, PAtom x ∧ a = atomAt x}
  eqs := {e | ∃ x : A, Eqp x ∧ e = (termAt x 0, termAt x 1)}
  neqs := {e | ∃ x : A, Neqp x ∧ e = (termAt x 0, termAt x 1)}
  negConj := {B | ∃ b : A, Blk b ∧ B = {a | ∃ x : A, InBlk x b ∧ a = atomAt x}}

end Read

/-! ### Invariance under isomorphism -/

section Iso

variable {A B : Type} [L.Structure A] [L.Structure B] (e : A ≃[L] B)

include e in
private theorem rel1 (R : L.Relations 1) (x : A) : RelMap R ![e x] ↔ RelMap R ![x] := by
  rw [← e.map_rel R ![x] ]
  have : (e ∘ ![x]) = ![e x] := by
    ext i
    fin_cases i
    rfl
  rw [this]

include e in
private theorem rel2 (R : L.Relations 2) (x y : A) :
    RelMap R ![e x, e y] ↔ RelMap R ![x, y] := by
  rw [← e.map_rel R ![x, y] ]
  have : (e ∘ ![x, y]) = ![e x, e y] := by
    ext i
    fin_cases i <;> rfl
  rw [this]

include e in
private theorem rel3 (R : L.Relations 3) (x y z : A) :
    RelMap R ![e x, e y, e z] ↔ RelMap R ![x, y, z] := by
  rw [← e.map_rel R ![x, y, z] ]
  have : (e ∘ ![x, y, z]) = ![e x, e y, e z] := by
    ext i
    fin_cases i <;> rfl
  rw [this]

private theorem rank_equiv (p : A) : rank (e p) = rank p := by
  unfold rank bitRank
  refine (ncard_setOf_equiv e.toEquiv fun q => ?_).symm
  change _ ↔ Posn (e q) ∧ Le (e q) (e p) ∧ e q ≠ e p
  simp only [Posn, Le, rel1 e, rel2 e, ne_eq, e.injective.eq_iff]

private theorem numOf_equiv {bA : A → Prop} {bB : B → Prop} (h : ∀ p, bA p ↔ bB (e p)) :
    numOf bA = numOf bB := by
  unfold numOf
  exact binNum_equiv e.toEquiv (fun p q => (rel2 e _ p q).symm) (fun p => (rel1 e _ p).symm) h

private theorem exists_equiv {P : A → Prop} {Q : B → Prop} (h : ∀ a, P a ↔ Q (e a)) :
    (∃ a, P a) ↔ ∃ b, Q b := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨e a, (h a).mp ha⟩
  · rintro ⟨b, hb⟩
    refine ⟨e.symm b, (h _).mpr ?_⟩
    simpa using hb

private theorem name_equiv (x : A) : name (e x) = name x :=
  (numOf_equiv e fun p => (rel2 e _ x p).symm).symm

private theorem arity_equiv (x : A) : arity (e x) = arity x :=
  (numOf_equiv e fun p => (rel2 e _ x p).symm).symm

private theorem termAt_equiv (x : A) (k : ℕ) : termAt (e x) k = termAt x k := by
  have hb : numOf (SlotBit x k) = numOf (SlotBit (e x) k) := by
    refine numOf_equiv e fun p => exists_equiv e fun s => ?_
    simp only [Posn, ArgBit, rel1 e, rel3 e, rank_equiv e]
  have hv : SlotVar x k ↔ SlotVar (e x) k := by
    refine exists_equiv e fun s => ?_
    simp only [Posn, ArgVar, rel1 e, rel2 e, rank_equiv e]
  unfold termAt
  rw [hb, hv]

private theorem nargs_equiv (x : A) : nargs (e x) = nargs x := by
  unfold nargs
  refine (ncard_setOf_equiv e.toEquiv fun s => ?_).symm
  change _ ↔ Posn (e s) ∧ HasArg (e x) (e s)
  simp only [Posn, HasArg, rel1 e, rel2 e]

private theorem atomAt_equiv (x : A) : atomAt (e x) = atomAt x := by
  unfold atomAt
  rw [name_equiv e, nargs_equiv e]
  congr 2
  funext k
  exact termAt_equiv e x k

private theorem setOf_equiv {α : Type} {P : A → Prop} {Q : B → Prop} (f : A → α) (g : B → α)
    (hP : ∀ x, P x ↔ Q (e x)) (hf : ∀ x, f x = g (e x)) :
    {a | ∃ x, P x ∧ a = f x} = {a | ∃ y, Q y ∧ a = g y} := by
  ext a
  exact exists_equiv e fun x => by rw [hP x, hf x]

include e in
/-- Isomorphic structures have the same query read off them. -/
theorem read_equiv : read A = read B := by
  unfold read
  congr 1
  · exact setOf_equiv e _ _ (fun x => (rel1 e _ x).symm)
      (fun x => by rw [name_equiv e, arity_equiv e])
  · exact setOf_equiv e _ _ (fun x => (rel1 e _ x).symm) (fun x => (name_equiv e x).symm)
  · exact setOf_equiv e _ _ (fun x => (rel1 e _ x).symm) (fun x => (atomAt_equiv e x).symm)
  · exact setOf_equiv e _ _ (fun x => (rel1 e _ x).symm)
      (fun x => by rw [termAt_equiv e, termAt_equiv e])
  · exact setOf_equiv e _ _ (fun x => (rel1 e _ x).symm)
      (fun x => by rw [termAt_equiv e, termAt_equiv e])
  · refine setOf_equiv e _ _ (fun x => (rel1 e _ x).symm) (fun b => ?_)
    exact setOf_equiv e _ _ (fun x => (rel2 e _ x b).symm) (fun x => (atomAt_equiv e x).symm)

end Iso

/-- **The problem on finite structures**: the query read off the structure (`read`) is a
yes-instance (`AbsInstance.IsYes`, i.e. `Problem.IsYes` on sets). -/
def problem : DecisionProblem L where
  Holds A _ := (read A).IsYes
  iso_invariant e := by rw [read_equiv e]

/-! ### The encoding -/

/-- The name (a natural number) of a term. -/
def termName : Problem.Term → ℕ
  | .const c => c
  | .var v => v

/-- The universe of the encoding of an instance `q`:
* `pos k`, for `k < Problem.size q`: the bit positions, which are also the argument slots;
* `sch j`, `ans j`, `patom j`, `eqp j`, `neqp j`, `blk j`: the `j`-th entry of the schema,
  of the answer tuple, of `rel(Φ₁)`, of `eq(Φ₁)`, of `Φ₂`, and the `j`-th negated
  conjunction;
* `natom j k`: the `k`-th atom of the `j`-th negated conjunction. -/
inductive Elem (q : Problem.Instance) : Type
  | pos (k : Fin (Problem.size q))
  | sch (j : Fin q.schema.length)
  | ans (j : Fin q.answer.length)
  | patom (j : Fin q.posAtoms.length)
  | eqp (j : Fin q.eqs.length)
  | neqp (j : Fin q.neqs.length)
  | blk (j : Fin q.negConj.length)
  | natom (j : Fin q.negConj.length) (k : Fin (q.negConj.get j).length)
  deriving DecidableEq

namespace Elem

variable {q : Problem.Instance}

/-- The universe as a sum type. -/
abbrev Sum (q : Problem.Instance) : Type :=
  Fin (Problem.size q) ⊕ Fin q.schema.length ⊕ Fin q.answer.length ⊕ Fin q.posAtoms.length ⊕
    Fin q.eqs.length ⊕ Fin q.neqs.length ⊕ Fin q.negConj.length ⊕
    (Σ j : Fin q.negConj.length, Fin (q.negConj.get j).length)

/-- The universe is the sum type `Elem.Sum q`. -/
def equivSum : Elem q ≃ Sum q where
  toFun
    | pos k => .inl k
    | sch j => .inr (.inl j)
    | ans j => .inr (.inr (.inl j))
    | patom j => .inr (.inr (.inr (.inl j)))
    | eqp j => .inr (.inr (.inr (.inr (.inl j))))
    | neqp j => .inr (.inr (.inr (.inr (.inr (.inl j)))))
    | blk j => .inr (.inr (.inr (.inr (.inr (.inr (.inl j))))))
    | natom j k => .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨j, k⟩))))))
  invFun
    | .inl k => pos k
    | .inr (.inl j) => sch j
    | .inr (.inr (.inl j)) => ans j
    | .inr (.inr (.inr (.inl j))) => patom j
    | .inr (.inr (.inr (.inr (.inl j)))) => eqp j
    | .inr (.inr (.inr (.inr (.inr (.inl j))))) => neqp j
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl j)))))) => blk j
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨j, k⟩)))))) => natom j k
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with k | j | j | j | j | j | j | ⟨j, k⟩ <;> rfl

instance : Fintype (Elem q) := Fintype.ofEquiv _ equivSum.symm

/-- The number carried by an element: the relation name of a schema entry or of an atom,
the variable of an answer entry; `0` for the other elements. -/
def num : Elem q → ℕ
  | sch j => (q.schema.get j).1
  | ans j => q.answer.get j
  | patom j => (q.posAtoms.get j).pred
  | natom j k => ((q.negConj.get j).get k).pred
  | _ => 0

/-- The arity carried by a schema entry; `0` for the other elements. -/
def arity : Elem q → ℕ
  | sch j => (q.schema.get j).2
  | _ => 0

/-- The arguments of an element: those of an atom, the two sides of an (in)equality, none
for the other elements. -/
def slots : Elem q → List Problem.Term
  | patom j => (q.posAtoms.get j).args
  | natom j k => ((q.negConj.get j).get k).args
  | eqp j => [(q.eqs.get j).1, (q.eqs.get j).2]
  | neqp j => [(q.neqs.get j).1, (q.neqs.get j).2]
  | _ => []

/-- The kind of an element. -/
def kind : Elem q → Fin 8
  | pos _ => 0
  | sch _ => 1
  | ans _ => 2
  | patom _ => 3
  | natom _ _ => 4
  | blk _ => 5
  | eqp _ => 6
  | neqp _ => 7

end Elem

/-- Whether the term `t` is a variable. -/
def isVarTerm : Option Problem.Term → Bool
  | some (.var _) => true
  | _ => false

/-- Bit `p` of the name of the term `t`, `false` if there is no term. -/
def termBit : Option Problem.Term → ℕ → Bool
  | some t, p => (termName t).testBit p
  | none, _ => false

/-- **The encoder**: the relations of the encoded structure of `q`, on `Elem q`. -/
def relBool (q : Problem.Instance) : ∀ {n}, L.Relations n → (Fin n → Elem q) → Bool
  | _, .posn, x => decide ((x 0).kind = 0)
  | _, .le, x =>
    match x 0, x 1 with
    | .pos k, .pos k' => decide (k ≤ k')
    | _, _ => false
  | _, .sch, x => decide ((x 0).kind = 1)
  | _, .ans, x => decide ((x 0).kind = 2)
  | _, .patom, x => decide ((x 0).kind = 3)
  | _, .inBlk, x =>
    match x 0, x 1 with
    | .natom j _, .blk j' => decide (j = j')
    | _, _ => false
  | _, .blk, x => decide ((x 0).kind = 5)
  | _, .eqp, x => decide ((x 0).kind = 6)
  | _, .neqp, x => decide ((x 0).kind = 7)
  | _, .bit, x =>
    match x 1 with
    | .pos k => (x 0).num.testBit k
    | _ => false
  | _, .abit, x =>
    match x 1 with
    | .pos k => (x 0).arity.testBit k
    | _ => false
  | _, .hasArg, x =>
    match x 1 with
    | .pos k => decide (k.1 < (x 0).slots.length)
    | _ => false
  | _, .argVar, x =>
    match x 1 with
    | .pos k => isVarTerm (x 0).slots[k.1]?
    | _ => false
  | _, .argBit, x =>
    match x 1, x 2 with
    | .pos k, .pos p => termBit (x 0).slots[k.1]? p
    | _, _ => false

/-! #### Size bounds -/

section Bounds

open Problem

private theorem length_le_sum_map {α : Type} (l : List α) (f : α → ℕ) (h : ∀ x, 1 ≤ f x) :
    l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; have := h a; omega

private theorem sum_map_le {α : Type} (l : List α) (f g : α → ℕ) (h : ∀ x, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; have := h a; omega

private theorem sum_univ_get {α : Type} (l : List α) (g : α → ℕ) :
    ∑ j : Fin l.length, g (l.get j) = (l.map g).sum := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_get <;> simp

private theorem card_elem (q : Instance) :
    Fintype.card (Elem q) = size q + q.schema.length + q.answer.length + q.posAtoms.length +
      q.eqs.length + q.neqs.length + (q.negConj.map (fun B => 1 + B.length)).sum := by
  rw [Fintype.card_congr Elem.equivSum]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
  have h1 := sum_univ_get q.negConj (fun B => B.length)
  have h2 : (q.negConj.map (fun B => 1 + B.length)).sum =
      q.negConj.length + (q.negConj.map (fun B => B.length)).sum := by
    clear h1
    induction q.negConj with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  simp only [List.get_eq_getElem] at h1 ⊢
  rw [h2, ← h1]
  omega

private theorem card_le_size (q : Instance) : Fintype.card (Elem q) ≤ 2 * size q := by
  rw [card_elem]
  have hs := length_le_sum_map q.schema (fun p => 1 + numSize p.1 + numSize p.2)
    (fun _ => by omega)
  have ha := length_le_sum_map q.answer (fun v => 1 + numSize v) (fun _ => by omega)
  have hp := length_le_sum_map q.posAtoms atomSize (fun _ => by unfold atomSize; omega)
  have he := length_le_sum_map q.eqs pairSize (fun _ => by unfold pairSize; omega)
  have hn := length_le_sum_map q.neqs pairSize (fun _ => by unfold pairSize; omega)
  have hb := sum_map_le q.negConj (fun B => 1 + B.length)
    (fun B => 1 + (B.map atomSize).sum)
    (fun B => by
      have := length_le_sum_map B atomSize (fun _ => by unfold atomSize; omega)
      omega)
  unfold size
  omega

private theorem size_le_card (q : Instance) : size q ≤ Fintype.card (Elem q) := by
  rw [card_elem]
  omega

end Bounds

/-- **The encoding** of instances by finite `L`-structures, with universe `Elem q`
and relations `relBool q`. -/
def encoding : Encoding L Problem.Instance where
  size := Problem.size
  Univ := Elem
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun q {_} R => relBool q R
  card_le := Encoding.linear_bound (c := 2) fun q => by
    rw [Nat.card_eq_fintype_card]
    have := card_le_size q
    omega
  le_card := Encoding.linear_bound (c := 1) fun q => by
    rw [Nat.card_eq_fintype_card]
    have := size_le_card q
    omega

/-- The size of the encoding is `Problem.size`. -/
theorem encoding_size : encoding.size = Problem.size := rfl

/-! #### Numbers fit in the bit positions -/

section Fit

open Problem

variable {q : Instance}

private theorem lt_two_pow_of_numSize {n m : ℕ} (h : numSize n ≤ m) : n < 2 ^ m :=
  lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by norm_num) h)

private theorem schema_bound {p : ℕ × ℕ} (h : p ∈ q.schema) :
    1 + numSize p.1 + numSize p.2 ≤ size q := by
  have := List.le_sum_of_mem (List.mem_map_of_mem
    (f := fun p : ℕ × ℕ => 1 + numSize p.1 + numSize p.2) h)
  unfold size
  omega

private theorem answer_bound {v : ℕ} (h : v ∈ q.answer) : 1 + numSize v ≤ size q := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun v => 1 + numSize v) h)
  unfold size
  omega

private theorem posAtom_bound {a : Atom} (h : a ∈ q.posAtoms) : atomSize a ≤ size q := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := atomSize) h)
  unfold size
  omega

private theorem eq_bound {e : Term × Term} (h : e ∈ q.eqs) : pairSize e ≤ size q := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := pairSize) h)
  unfold size
  omega

private theorem neq_bound {e : Term × Term} (h : e ∈ q.neqs) : pairSize e ≤ size q := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := pairSize) h)
  unfold size
  omega

private theorem negAtom_bound {B : List Atom} {a : Atom} (hB : B ∈ q.negConj) (ha : a ∈ B) :
    atomSize a ≤ size q := by
  have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := atomSize) ha)
  have h2 := List.le_sum_of_mem
    (List.mem_map_of_mem (f := fun B : List Atom => 1 + (B.map atomSize).sum) hB)
  unfold size
  omega

private theorem args_bound (a : Atom) : numSize a.pred + a.args.length ≤ atomSize a := by
  have := length_le_sum_map a.args termSize (fun t => by cases t <;> simp [termSize])
  unfold atomSize
  omega

private theorem term_bound {a : Atom} {t : Term} (h : t ∈ a.args) : termSize t ≤ atomSize a := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := termSize) h)
  unfold atomSize
  omega

private theorem termName_bound (t : Term) : numSize (termName t) < termSize t := by
  cases t <;> simp [termName, termSize]

private theorem pair_bound (e : Term × Term) :
    termSize e.1 + termSize e.2 < pairSize e := by
  unfold pairSize
  omega

private theorem termSize_pos (t : Term) : 1 ≤ termSize t := by
  cases t <;> simp [termSize]

theorem Elem.num_lt (x : Elem q) : x.num < 2 ^ size q := by
  apply lt_two_pow_of_numSize
  cases x with
  | sch j => have := schema_bound (List.get_mem q.schema j); simp only [Elem.num]; omega
  | ans j => have := answer_bound (List.get_mem q.answer j); simp only [Elem.num]; omega
  | patom j =>
    have := posAtom_bound (List.get_mem q.posAtoms j)
    have := args_bound (q.posAtoms.get j)
    simp only [Elem.num]; omega
  | natom j k =>
    have := negAtom_bound (List.get_mem q.negConj j) (List.get_mem _ k)
    have := args_bound ((q.negConj.get j).get k)
    simp only [Elem.num]; omega
  | _ => simp [Elem.num, numSize]; unfold size; omega

theorem Elem.arity_lt (x : Elem q) : x.arity < 2 ^ size q := by
  apply lt_two_pow_of_numSize
  cases x with
  | sch j => have := schema_bound (List.get_mem q.schema j); simp only [Elem.arity]; omega
  | _ => simp [Elem.arity, numSize]; unfold size; omega

theorem Elem.slots_length_le (x : Elem q) : x.slots.length ≤ size q := by
  cases x with
  | patom j =>
    have := posAtom_bound (List.get_mem q.posAtoms j)
    have := args_bound (q.posAtoms.get j)
    simp only [Elem.slots]; omega
  | natom j k =>
    have := negAtom_bound (List.get_mem q.negConj j) (List.get_mem _ k)
    have := args_bound ((q.negConj.get j).get k)
    simp only [Elem.slots]; omega
  | eqp j =>
    have := eq_bound (List.get_mem q.eqs j)
    have := pair_bound (q.eqs.get j)
    have := termSize_pos (q.eqs.get j).1
    have := termSize_pos (q.eqs.get j).2
    simp only [Elem.slots, List.length_cons, List.length_nil]; omega
  | neqp j =>
    have := neq_bound (List.get_mem q.neqs j)
    have := pair_bound (q.neqs.get j)
    have := termSize_pos (q.neqs.get j).1
    have := termSize_pos (q.neqs.get j).2
    simp only [Elem.slots, List.length_cons, List.length_nil]; omega
  | _ => simp [Elem.slots]

theorem Elem.slot_lt (x : Elem q) {t : Term} (ht : t ∈ x.slots) :
    termName t < 2 ^ size q := by
  apply lt_two_pow_of_numSize
  have := termName_bound t
  cases x with
  | patom j =>
    have := posAtom_bound (List.get_mem q.posAtoms j)
    have := term_bound (a := q.posAtoms.get j) ht
    omega
  | natom j k =>
    have := negAtom_bound (List.get_mem q.negConj j) (List.get_mem _ k)
    have := term_bound (a := (q.negConj.get j).get k) ht
    omega
  | eqp j =>
    have := eq_bound (List.get_mem q.eqs j)
    have := pair_bound (q.eqs.get j)
    simp only [Elem.slots, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> omega
  | neqp j =>
    have := neq_bound (List.get_mem q.neqs j)
    have := pair_bound (q.neqs.get j)
    simp only [Elem.slots, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> omega
  | _ => simp [Elem.slots] at ht

end Fit

/-! #### The encoded structure, read back -/

/-- The encoded structure of `q`, on `Elem q`. -/
instance (q : Problem.Instance) : L.Structure (Elem q) := encoding.str q

section Encoded

variable {q : Problem.Instance}

open Elem

theorem relMap_elem {n} (R : L.Relations n) (v : Fin n → Elem q) :
    RelMap R v ↔ relBool q R v = true := Iff.rfl

theorem posn_iff (x : Elem q) : Posn x ↔ ∃ k, x = pos k := by
  cases x <;> simp [Posn, relMap_elem, relBool, Elem.kind]

theorem sch_iff (x : Elem q) : Sch x ↔ ∃ j, x = sch j := by
  cases x <;> simp [Sch, relMap_elem, relBool, Elem.kind]

theorem ans_iff (x : Elem q) : Ans x ↔ ∃ j, x = ans j := by
  cases x <;> simp [Ans, relMap_elem, relBool, Elem.kind]

theorem patom_iff (x : Elem q) : PAtom x ↔ ∃ j, x = patom j := by
  cases x <;> simp [PAtom, relMap_elem, relBool, Elem.kind]

theorem blk_iff (x : Elem q) : Blk x ↔ ∃ j, x = blk j := by
  cases x <;> simp [Blk, relMap_elem, relBool, Elem.kind]

theorem eqp_iff (x : Elem q) : Eqp x ↔ ∃ j, x = eqp j := by
  cases x <;> simp [Eqp, relMap_elem, relBool, Elem.kind]

theorem neqp_iff (x : Elem q) : Neqp x ↔ ∃ j, x = neqp j := by
  cases x <;> simp [Neqp, relMap_elem, relBool, Elem.kind]

theorem inBlk_iff (x b : Elem q) : InBlk x b ↔ ∃ j k, x = natom j k ∧ b = blk j := by
  constructor
  · intro h
    cases x <;> cases b <;> simp [InBlk, relMap_elem, relBool] at h
    subst h
    exact ⟨_, _, rfl, rfl⟩
  · rintro ⟨j, k, rfl, rfl⟩
    simp [InBlk, relMap_elem, relBool]

theorem le_pos (k k' : Fin (Problem.size q)) : Le (pos k : Elem q) (pos k') ↔ k ≤ k' := by
  simp [Le, relMap_elem, relBool]

theorem bit_pos (x : Elem q) (k : Fin (Problem.size q)) :
    Bit x (pos k) ↔ x.num.testBit k = true := by
  simp [Bit, relMap_elem, relBool]

theorem abit_pos (x : Elem q) (k : Fin (Problem.size q)) :
    ABit x (pos k) ↔ x.arity.testBit k = true := by
  simp [ABit, relMap_elem, relBool]

theorem hasArg_pos (x : Elem q) (k : Fin (Problem.size q)) :
    HasArg x (pos k) ↔ k.1 < x.slots.length := by
  simp only [HasArg, relMap_elem, relBool, Matrix.cons_val_one, Matrix.cons_val_zero]
  exact decide_eq_true_iff

theorem argVar_pos (x : Elem q) (k : Fin (Problem.size q)) :
    ArgVar x (pos k) ↔ isVarTerm x.slots[k.1]? = true := by
  simp [ArgVar, relMap_elem, relBool]

theorem argBit_pos (x : Elem q) (k p : Fin (Problem.size q)) :
    ArgBit x (pos k) (pos p) ↔ termBit x.slots[k.1]? p = true := by
  simp [ArgBit, relMap_elem, relBool]

theorem binEnum : BinEnum (Le (A := Elem q)) Posn pos where
  injective a b h := by cases h; rfl
  posn_iff x := posn_iff x
  le_iff := le_pos

theorem rank_pos (k : Fin (Problem.size q)) : rank (pos k : Elem q) = k :=
  binEnum.bitRank_eq k

theorem numOf_eq (b : Elem q → Prop) (w : ℕ) (hw : w < 2 ^ Problem.size q)
    (hb : ∀ p : Fin (Problem.size q), b (pos p) ↔ w.testBit p = true) : numOf b = w :=
  binEnum.binNum_eq_of_testBit w hw b hb

theorem name_eq (x : Elem q) : name x = x.num :=
  numOf_eq _ _ x.num_lt fun p => bit_pos x p

theorem arity_eq (x : Elem q) : arity x = x.arity :=
  numOf_eq _ _ x.arity_lt fun p => abit_pos x p

theorem slotBit_pos (x : Elem q) {k : ℕ} (hk : k < x.slots.length)
    (p : Fin (Problem.size q)) :
    SlotBit x k (pos p) ↔ (termName x.slots[k]).testBit p = true := by
  constructor
  · rintro ⟨s, hs, hr, hb⟩
    obtain ⟨k', rfl⟩ := (posn_iff s).mp hs
    rw [rank_pos] at hr
    subst hr
    rw [argBit_pos, List.getElem?_eq_getElem hk] at hb
    exact hb
  · intro h
    refine ⟨pos ⟨k, lt_of_lt_of_le hk x.slots_length_le⟩, (posn_iff _).mpr ⟨_, rfl⟩,
      rank_pos _, ?_⟩
    rw [argBit_pos]
    simp only [List.getElem?_eq_getElem hk]
    exact h

theorem slotVar_iff (x : Elem q) {k : ℕ} (hk : k < x.slots.length) :
    SlotVar x k ↔ isVarTerm (some x.slots[k]) = true := by
  constructor
  · rintro ⟨s, hs, hr, hb⟩
    obtain ⟨k', rfl⟩ := (posn_iff s).mp hs
    rw [rank_pos] at hr
    subst hr
    rw [argVar_pos, List.getElem?_eq_getElem hk] at hb
    exact hb
  · intro h
    refine ⟨pos ⟨k, lt_of_lt_of_le hk x.slots_length_le⟩, (posn_iff _).mpr ⟨_, rfl⟩,
      rank_pos _, ?_⟩
    rw [argVar_pos]
    simp only [List.getElem?_eq_getElem hk]
    exact h

theorem termAt_eq (x : Elem q) {k : ℕ} (hk : k < x.slots.length) :
    termAt x k = x.slots[k] := by
  have hn : numOf (SlotBit x k) = termName x.slots[k] :=
    numOf_eq _ _ (x.slot_lt (List.getElem_mem hk)) fun p => slotBit_pos x hk p
  unfold termAt
  rw [hn]
  have hv := slotVar_iff x hk
  generalize x.slots[k] = t at hv ⊢
  split_ifs with h
  · cases t <;> simp_all [isVarTerm, termName]
  · cases t <;> simp_all [isVarTerm, termName]

theorem nargs_eq (x : Elem q) : nargs x = x.slots.length := by
  have hle := x.slots_length_le
  have hset : {s : Elem q | Posn s ∧ HasArg x s} =
      Set.range (fun k : Fin x.slots.length => pos (Fin.castLE hle k)) := by
    ext s
    constructor
    · rintro ⟨hs, ha⟩
      obtain ⟨k, rfl⟩ := (posn_iff s).mp hs
      rw [hasArg_pos] at ha
      exact ⟨⟨k, ha⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨(posn_iff _).mpr ⟨_, rfl⟩, (hasArg_pos _ _).mpr k.2⟩
  unfold nargs
  rw [hset, Set.ncard_range_of_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  intro a b h
  exact Fin.castLE_injective hle (Elem.pos.inj h)

theorem atomAt_eq (x : Elem q) : atomAt x = ⟨x.num, x.slots⟩ := by
  unfold atomAt
  rw [name_eq, nargs_eq]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact termAt_eq x h2

/-- The query read off the encoding of `q` has the sets of `q`. -/
theorem read_encoding : read (Elem q) = AbsInstance.ofInstance q := by
  unfold read AbsInstance.ofInstance
  congr 1
  · ext p
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨j, rfl⟩ := (sch_iff x).mp hx
      rw [name_eq, arity_eq]
      exact List.get_mem q.schema j
    · intro hp
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hp
      exact ⟨sch j, (sch_iff _).mpr ⟨j, rfl⟩, by rw [name_eq, arity_eq]; rfl⟩
  · ext v
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨j, rfl⟩ := (ans_iff x).mp hx
      rw [name_eq]
      exact List.get_mem q.answer j
    · intro hv
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hv
      exact ⟨ans j, (ans_iff _).mpr ⟨j, rfl⟩, by rw [name_eq]; rfl⟩
  · ext a
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨j, rfl⟩ := (patom_iff x).mp hx
      rw [atomAt_eq]
      exact List.get_mem q.posAtoms j
    · intro ha
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
      exact ⟨patom j, (patom_iff _).mpr ⟨j, rfl⟩, by rw [atomAt_eq]; rfl⟩
  · ext e
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨j, rfl⟩ := (eqp_iff x).mp hx
      rw [termAt_eq _ (by simp [Elem.slots]), termAt_eq _ (by simp [Elem.slots])]
      exact List.get_mem q.eqs j
    · intro he
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp he
      refine ⟨eqp j, (eqp_iff _).mpr ⟨j, rfl⟩, ?_⟩
      rw [termAt_eq _ (by simp [Elem.slots]), termAt_eq _ (by simp [Elem.slots])]
      rfl
  · ext e
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨j, rfl⟩ := (neqp_iff x).mp hx
      rw [termAt_eq _ (by simp [Elem.slots]), termAt_eq _ (by simp [Elem.slots])]
      exact List.get_mem q.neqs j
    · intro he
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp he
      refine ⟨neqp j, (neqp_iff _).mpr ⟨j, rfl⟩, ?_⟩
      rw [termAt_eq _ (by simp [Elem.slots]), termAt_eq _ (by simp [Elem.slots])]
      rfl
  · have hblock : ∀ j : Fin q.negConj.length,
        {a | ∃ x : Elem q, InBlk x (blk j) ∧ a = atomAt x} = {a | a ∈ q.negConj.get j} := by
      intro j
      ext a
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨j', k, rfl, hb⟩ := (inBlk_iff x _).mp hx
        cases hb
        rw [atomAt_eq]
        exact List.get_mem _ k
      · intro ha
        obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ha
        exact ⟨natom j k, (inBlk_iff _ _).mpr ⟨j, k, rfl, rfl⟩, by rw [atomAt_eq]; rfl⟩
    ext B
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨j, rfl⟩ := (blk_iff b).mp hb
      exact ⟨_, List.get_mem q.negConj j, hblock j⟩
    · rintro ⟨l, hl, rfl⟩
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hl
      exact ⟨blk j, (blk_iff _).mpr ⟨j, rfl⟩, (hblock j).symm⟩

end Encoded

/-! ### Well-formedness -/

section WF

/-- The ternary atom `argBit(x, s, p)`, as a formula builder. -/
noncomputable def argBitF {α : Type} (x s p : α) : L.Formula α :=
  Relations.formula csArgBit ![Term.var x, Term.var s, Term.var p]

/-- The eight kinds of elements, as formula builders: positions, schema entries, answer
entries, atoms of `Φ₁`, atoms of a negated conjunction, negated conjunctions, equalities,
inequalities. -/
noncomputable def kindF {α : Type} : Fin 8 → α → L.Formula α
  | 0, x => Relations.formula₁ csPosn (Term.var x)
  | 1, x => Relations.formula₁ csSch (Term.var x)
  | 2, x => Relations.formula₁ csAns (Term.var x)
  | 3, x => Relations.formula₁ csPatom (Term.var x)
  | 4, x => Formula.iExs (Fin 1)
      (Relations.formula₂ csInBlk (Term.var (Sum.inl x)) (Term.var (Sum.inr 0)))
  | 5, x => Relations.formula₁ csBlk (Term.var x)
  | 6, x => Relations.formula₁ csEqp (Term.var x)
  | 7, x => Relations.formula₁ csNeqp (Term.var x)

/-- **The well-formedness sentence**:
* every element has exactly one of the eight kinds of `kindF`;
* `le` is a linear order on the positions (and relates positions only);
* the bits of a number are positions, and only schema entries, answer entries and atoms
  carry a number; only schema entries carry an arity;
* an atom of a negated conjunction belongs to exactly one negated conjunction;
* only atoms, equalities and inequalities have argument slots, which are positions; a
  variable flag or a bit of an argument is in an existing slot, and the bits are
  positions;
* the slots of an element form an initial segment of the positions;
* an equality or inequality has exactly two slots. -/
noncomputable def wfSentence : L.Sentence :=
  (fo% ∀ x, ⋁ i : Fin 8, (kindF i)⟨x⟩ ∧ ⋀ j : Fin 8, if j = i then ⊤ᶠ else ¬ (kindF j)⟨x⟩) ⊓
  (fo% ∀ p q, csLe(p, q) → csPosn(p) ∧ csPosn(q)) ⊓
  (fo% ∀ p, csPosn(p) → csLe(p, p)) ⊓
  (fo% ∀ p q, ∀ r, csLe(p, q) ∧ csLe(q, r) → csLe(p, r)) ⊓
  (fo% ∀ p q, csLe(p, q) ∧ csLe(q, p) → p ≐ q) ⊓
  (fo% ∀ p q, csPosn(p) ∧ csPosn(q) → csLe(p, q) ∨ csLe(q, p)) ⊓
  (fo% ∀ x p, csBit(x, p) →
    (csSch(x) ∨ csAns(x) ∨ csPatom(x) ∨ ∃ b, csInBlk(x, b)) ∧ csPosn(p)) ⊓
  (fo% ∀ x p, csAbit(x, p) → csSch(x) ∧ csPosn(p)) ⊓
  (fo% ∀ x b, csInBlk(x, b) → csBlk(b) ∧ ∀ c, csInBlk(x, c) → c ≐ b) ⊓
  (fo% ∀ x s, csHasArg(x, s) →
    (csPatom(x) ∨ (∃ b, csInBlk(x, b)) ∨ csEqp(x) ∨ csNeqp(x)) ∧ csPosn(s)) ⊓
  (fo% ∀ x s, csArgVar(x, s) → csHasArg(x, s)) ⊓
  (fo% ∀ x s, ∀ p, argBitF⟨x, s, p⟩ → csHasArg(x, s) ∧ csPosn(p)) ⊓
  (fo% ∀ x s, ∀ t, csHasArg(x, s) ∧ csLe(t, s) → csHasArg(x, t)) ⊓
  (fo% ∀ x, csEqp(x) ∨ csNeqp(x) →
    ∃ s t, ¬ s ≐ t ∧ csHasArg(x, s) ∧ csHasArg(x, t) ∧ ∀ u, csHasArg(x, u) → u ≐ s ∨ u ≐ t)

/-- The structures satisfying `wfSentence`. -/
noncomputable def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence

variable {A : Type} [L.Structure A]

/-- The kinds of `kindF`, on a structure. -/
def Kind : Fin 8 → A → Prop
  | 0, x => Posn x
  | 1, x => Sch x
  | 2, x => Ans x
  | 3, x => PAtom x
  | 4, x => ∃ b, InBlk x b
  | 5, x => Blk x
  | 6, x => Eqp x
  | 7, x => Neqp x

/-- What `wfSentence` says, on a structure. -/
def WF (A : Type) [L.Structure A] : Prop :=
  (∀ x : A, ∃ i, Kind i x ∧ ∀ j, j = i ∨ ¬ Kind j x) ∧
  (∀ p q : A, Le p q → Posn p ∧ Posn q) ∧
  (∀ p : A, Posn p → Le p p) ∧
  (∀ p q r : A, Le p q → Le q r → Le p r) ∧
  (∀ p q : A, Le p q → Le q p → p = q) ∧
  (∀ p q : A, Posn p → Posn q → Le p q ∨ Le q p) ∧
  (∀ x p : A, Bit x p → (Sch x ∨ Ans x ∨ PAtom x ∨ ∃ b, InBlk x b) ∧ Posn p) ∧
  (∀ x p : A, ABit x p → Sch x ∧ Posn p) ∧
  (∀ x b : A, InBlk x b → Blk b ∧ ∀ c, InBlk x c → c = b) ∧
  (∀ x s : A, HasArg x s → (PAtom x ∨ (∃ b, InBlk x b) ∨ Eqp x ∨ Neqp x) ∧ Posn s) ∧
  (∀ x s : A, ArgVar x s → HasArg x s) ∧
  (∀ x s p : A, ArgBit x s p → HasArg x s ∧ Posn p) ∧
  (∀ x s t : A, HasArg x s → Le t s → HasArg x t) ∧
  (∀ x : A, Eqp x ∨ Neqp x →
    ∃ s t, s ≠ t ∧ HasArg x s ∧ HasArg x t ∧ ∀ u, HasArg x u → u = s ∨ u = t)

omit [L.Structure A] in
private theorem realize_argBitF {α : Type} [L.Structure A] (v : α → A) (x s p : α) :
    (argBitF x s p).Realize v ↔ ArgBit (v x) (v s) (v p) := by
  simp only [argBitF, Formula.realize_rel, ArgBit]
  apply iff_of_eq
  congr 1
  ext i
  fin_cases i <;> rfl

omit [L.Structure A] in
private theorem realize_kindF {α : Type} [L.Structure A] (i : Fin 8) (v : α → A) (x : α) :
    (kindF i x).Realize v ↔ Kind i (v x) := by
  fin_cases i <;> simp [kindF, Kind, Formula.realize_iExs, Fin.exists_fin_succ_pi,
    Posn, Sch, Ans, PAtom, InBlk, Blk, Eqp, Neqp]

omit [L.Structure A] in
private theorem realize_ite_top {α : Type} [L.Structure A] (c : Prop) [Decidable c]
    (φ : L.Formula α) (v : α → A) :
    (if c then ⊤ else φ).Realize v ↔ c ∨ φ.Realize v := by
  split_ifs with h <;> simp [h]

/-- The meaning of `wfSentence`. -/
theorem realize_wfSentence : A ⊨ wfSentence ↔ WF A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iSup, Formula.realize_iInf, realize_ite_top, realize_kindF]
  simp [realize_kindF, realize_argBitF, Formula.realize_iExs, Fin.forall_fin_succ_pi,
    Fin.exists_fin_succ_pi, WF, Posn, Le, Sch, Ans, PAtom, InBlk, Blk,
    Eqp, Neqp, Bit, ABit, HasArg, ArgVar, ArgBit, and_assoc]

end WF

/-! #### Encoded structures are well-formed -/

section EncodedWF

variable {q : Problem.Instance}

open Elem

theorem le_iff (x y : Elem q) : Le x y ↔ ∃ k k', x = pos k ∧ y = pos k' ∧ k ≤ k' := by
  cases x <;> cases y <;> simp [Le, relMap_elem, relBool]

theorem bit_iff (x y : Elem q) : Bit x y ↔ ∃ k, y = pos k ∧ x.num.testBit k = true := by
  cases y <;> simp [Bit, relMap_elem, relBool]

theorem abit_iff (x y : Elem q) : ABit x y ↔ ∃ k, y = pos k ∧ x.arity.testBit k = true := by
  cases y <;> simp [ABit, relMap_elem, relBool]

theorem hasArg_iff (x y : Elem q) : HasArg x y ↔ ∃ k, y = pos k ∧ k.1 < x.slots.length := by
  cases y with
  | pos k => simp only [hasArg_pos]; simp
  | _ => simp [HasArg, relMap_elem, relBool]

theorem argVar_iff (x y : Elem q) :
    ArgVar x y ↔ ∃ k, y = pos k ∧ isVarTerm x.slots[k.1]? = true := by
  cases y <;> simp [ArgVar, relMap_elem, relBool]

theorem argBit_iff (x y z : Elem q) :
    ArgBit x y z ↔ ∃ k p, y = pos k ∧ z = pos p ∧ termBit x.slots[k.1]? p = true := by
  cases y <;> cases z <;> simp [ArgBit, relMap_elem, relBool]

theorem kind_iff (i : Fin 8) (x : Elem q) : Kind i x ↔ x.kind = i := by
  fin_cases i <;> cases x <;>
    simp [Kind, posn_iff, sch_iff, ans_iff, patom_iff, blk_iff, eqp_iff, neqp_iff, inBlk_iff,
      Elem.kind]

private theorem kind_of_num {x : Elem q} {k : ℕ} (h : x.num.testBit k = true) :
    Sch x ∨ Ans x ∨ PAtom x ∨ ∃ b, InBlk x b := by
  have h' := (kind_iff 1 x).symm
  have h2 := (kind_iff 2 x).symm
  have h3 := (kind_iff 3 x).symm
  have h4 := (kind_iff 4 x).symm
  simp only [Kind] at h' h2 h3 h4
  rw [← h', ← h2, ← h3, ← h4]
  cases x <;> simp_all [Elem.num, Elem.kind]

private theorem kind_of_slots {x : Elem q} (h : 0 < x.slots.length) :
    PAtom x ∨ (∃ b, InBlk x b) ∨ Eqp x ∨ Neqp x := by
  have h3 := (kind_iff 3 x).symm
  have h4 := (kind_iff 4 x).symm
  have h6 := (kind_iff 6 x).symm
  have h7 := (kind_iff 7 x).symm
  simp only [Kind] at h3 h4 h6 h7
  rw [← h3, ← h4, ← h6, ← h7]
  cases x <;> simp_all [Elem.slots, Elem.kind]

private theorem isVarTerm_some {o : Option Problem.Term} (h : isVarTerm o = true) :
    o.isSome := by
  cases o <;> simp_all [isVarTerm]

private theorem termBit_some {o : Option Problem.Term} {p : ℕ} (h : termBit o p = true) :
    o.isSome := by
  cases o <;> simp_all [termBit]

/-- Encoded structures are well-formed. -/
theorem wf_encoding : WF (Elem q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    refine ⟨x.kind, (kind_iff _ x).mpr rfl, fun j => ?_⟩
    rw [kind_iff]
    exact (eq_or_ne j x.kind).imp id fun h h' => h h'.symm
  · intro p q h
    obtain ⟨k, k', rfl, rfl, -⟩ := (le_iff _ _).mp h
    exact ⟨(posn_iff _).mpr ⟨k, rfl⟩, (posn_iff _).mpr ⟨k', rfl⟩⟩
  · intro p h
    obtain ⟨k, rfl⟩ := (posn_iff _).mp h
    exact (le_pos k k).mpr le_rfl
  · intro p q r h1 h2
    obtain ⟨k, k', rfl, rfl, h⟩ := (le_iff _ _).mp h1
    obtain ⟨_, k'', h', rfl, h''⟩ := (le_iff _ _).mp h2
    cases h'
    exact (le_pos _ _).mpr (h.trans h'')
  · intro p q h1 h2
    obtain ⟨k, k', rfl, rfl, h⟩ := (le_iff _ _).mp h1
    have := (le_pos _ _).mp h2
    rw [le_antisymm h this]
  · intro p q h1 h2
    obtain ⟨k, rfl⟩ := (posn_iff _).mp h1
    obtain ⟨k', rfl⟩ := (posn_iff _).mp h2
    rcases le_total k k' with h | h
    · exact Or.inl ((le_pos _ _).mpr h)
    · exact Or.inr ((le_pos _ _).mpr h)
  · intro x p h
    obtain ⟨k, rfl, hb⟩ := (bit_iff _ _).mp h
    exact ⟨kind_of_num hb, (posn_iff _).mpr ⟨k, rfl⟩⟩
  · intro x p h
    obtain ⟨k, rfl, hb⟩ := (abit_iff _ _).mp h
    refine ⟨?_, (posn_iff _).mpr ⟨k, rfl⟩⟩
    rw [sch_iff]
    cases x <;> simp_all [Elem.arity]
  · intro x b h
    obtain ⟨j, k, rfl, rfl⟩ := (inBlk_iff _ _).mp h
    refine ⟨(blk_iff _).mpr ⟨j, rfl⟩, fun c hc => ?_⟩
    obtain ⟨j', k', h1, rfl⟩ := (inBlk_iff _ _).mp hc
    cases h1
    rfl
  · intro x s h
    obtain ⟨k, rfl, hk⟩ := (hasArg_iff _ _).mp h
    exact ⟨kind_of_slots (by omega), (posn_iff _).mpr ⟨k, rfl⟩⟩
  · intro x s h
    obtain ⟨k, rfl, hk⟩ := (argVar_iff _ _).mp h
    have : k.1 < x.slots.length := by simpa using isVarTerm_some hk
    exact (hasArg_iff _ _).mpr ⟨k, rfl, this⟩
  · intro x s p h
    obtain ⟨k, p, rfl, rfl, hk⟩ := (argBit_iff _ _ _).mp h
    have : k.1 < x.slots.length := by simpa using termBit_some hk
    exact ⟨(hasArg_iff _ _).mpr ⟨k, rfl, this⟩, (posn_iff _).mpr ⟨p, rfl⟩⟩
  · intro x s t h1 h2
    obtain ⟨k, rfl, hk⟩ := (hasArg_iff _ _).mp h1
    obtain ⟨k', k'', rfl, h', hle⟩ := (le_iff _ _).mp h2
    cases h'
    exact (hasArg_iff _ _).mpr ⟨k', rfl, lt_of_le_of_lt (Fin.le_def.mp hle) hk⟩
  · intro x hx
    have hlen : x.slots.length = 2 := by
      rcases hx with hx | hx
      · obtain ⟨j, rfl⟩ := (eqp_iff _).mp hx
        rfl
      · obtain ⟨j, rfl⟩ := (neqp_iff _).mp hx
        rfl
    have hN : 2 ≤ Problem.size q := hlen ▸ x.slots_length_le
    refine ⟨pos ⟨0, by omega⟩, pos ⟨1, by omega⟩, by simp, (hasArg_iff _ _).mpr ⟨_, rfl, ?_⟩,
      (hasArg_iff _ _).mpr ⟨_, rfl, ?_⟩, fun u hu => ?_⟩
    · simp [hlen]
    · simp [hlen]
    · obtain ⟨k, rfl, hk⟩ := (hasArg_iff _ _).mp hu
      rw [hlen] at hk
      rcases k with ⟨k, hk'⟩
      interval_cases k <;> simp

end EncodedWF

/-- **Faithfulness of the encoding**: an instance is a yes-instance exactly when its
encoding is a well-formed yes-instance of `problem`. -/
theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := by
  intro q
  change Problem.IsYes q ↔ (Elem q ⊨ wfSentence) ∧ (read (Elem q)).IsYes
  rw [read_encoding, realize_wfSentence, ← AbsInstance.isYes_ofInstance]
  exact ⟨fun h => ⟨wf_encoding, h⟩, And.right⟩

/-! ### The decoding -/

section Decode

variable (S : FinPresentation L)

/-- `p` is a position of the presented structure. -/
def dPosn (p : Fin S.card) : Bool := S.relBool csPosn ![p]

/-- The rank of a position of the presented structure. -/
def dRank (p : Fin S.card) : ℕ :=
  (Finset.univ.filter fun r => dPosn S r = true ∧ S.relBool csLe ![r, p] = true ∧ r ≠ p).card

/-- The number written in binary by a set of bits of the presented structure. -/
def dNum (b : Fin S.card → Bool) : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p => dPosn S p = true ∧ b p = true), 2 ^ dRank S p

/-- The number carried by `x`. -/
def dName (x : Fin S.card) : ℕ := dNum S fun p => S.relBool csBit ![x, p]

/-- The arity carried by `x`. -/
def dArity (x : Fin S.card) : ℕ := dNum S fun p => S.relBool csAbit ![x, p]

/-- Bit `p` of the name of the argument of `x` in the slot of rank `k`. -/
def dSlotBit (x : Fin S.card) (k : ℕ) (p : Fin S.card) : Bool :=
  decide (∃ s, dPosn S s = true ∧ dRank S s = k ∧ S.relBool csArgBit ![x, s, p] = true)

/-- The argument of `x` in the slot of rank `k` is a variable. -/
def dSlotVar (x : Fin S.card) (k : ℕ) : Bool :=
  decide (∃ s, dPosn S s = true ∧ dRank S s = k ∧ S.relBool csArgVar ![x, s] = true)

/-- The argument of `x` in the slot of rank `k`. -/
def dTermAt (x : Fin S.card) (k : ℕ) : Problem.Term :=
  if dSlotVar S x k then .var (dNum S (dSlotBit S x k)) else .const (dNum S (dSlotBit S x k))

/-- The number of argument slots of `x`. -/
def dNargs (x : Fin S.card) : ℕ :=
  (Finset.univ.filter fun s => dPosn S s = true ∧ S.relBool csHasArg ![x, s] = true).card

/-- The atom carried by `x`. -/
def dAtomAt (x : Fin S.card) : Problem.Atom :=
  ⟨dName S x, (List.range (dNargs S x)).map (dTermAt S x)⟩

/-- **The decoder**: the instance read off a presented structure, its lists enumerating
the elements of each kind in the order of `Fin S.card`. -/
def decode : Problem.Instance :=
  let els := List.finRange S.card
  { schema := (els.filter fun x => S.relBool csSch ![x]).map fun x => (dName S x, dArity S x)
    answer := (els.filter fun x => S.relBool csAns ![x]).map (dName S)
    posAtoms := (els.filter fun x => S.relBool csPatom ![x]).map (dAtomAt S)
    eqs := (els.filter fun x => S.relBool csEqp ![x]).map fun x => (dTermAt S x 0, dTermAt S x 1)
    neqs := (els.filter fun x => S.relBool csNeqp ![x]).map
      fun x => (dTermAt S x 0, dTermAt S x 1)
    negConj := (els.filter fun b => S.relBool csBlk ![b]).map
      fun b => (els.filter fun x => S.relBool csInBlk ![x, b]).map (dAtomAt S) }

private theorem rank_fin (p : Fin S.card) : rank p = dRank S p := by
  unfold rank bitRank dRank
  rw [show {q : Fin S.card | Posn q ∧ Le q p ∧ q ≠ p} =
      ↑(Finset.univ.filter fun r => dPosn S r = true ∧ S.relBool csLe ![r, p] = true ∧ r ≠ p) by
    ext r; rw [Finset.mem_coe, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]; exact Iff.rfl, Set.ncard_coe_finset]

private theorem numOf_fin (b : Fin S.card → Prop) (b' : Fin S.card → Bool)
    (h : ∀ p, b p ↔ b' p = true) : numOf b = dNum S b' := by
  unfold numOf binNum dNum
  rw [show {p : Fin S.card | Posn p ∧ b p} =
      ↑(Finset.univ.filter fun p => dPosn S p = true ∧ b' p = true) by
    ext r; rw [Finset.mem_coe, Finset.mem_filter]; simp only [Finset.mem_univ, true_and, ← h r]; exact Iff.rfl, finsum_mem_coe_finset]
  exact Finset.sum_congr rfl fun p _ => congrArg (2 ^ ·) (rank_fin S p)

private theorem name_fin (x : Fin S.card) : name x = dName S x :=
  numOf_fin S _ _ fun _ => Iff.rfl

private theorem arity_fin (x : Fin S.card) : arity x = dArity S x :=
  numOf_fin S _ _ fun _ => Iff.rfl

private theorem termAt_fin (x : Fin S.card) (k : ℕ) : termAt x k = dTermAt S x k := by
  have hb : numOf (SlotBit x k) = dNum S (dSlotBit S x k) := by
    refine numOf_fin S _ _ fun p => ?_
    simp only [SlotBit, dSlotBit, decide_eq_true_eq, rank_fin]
    rfl
  have hv : SlotVar x k ↔ dSlotVar S x k = true := by
    simp only [SlotVar, dSlotVar, decide_eq_true_eq, rank_fin]
    rfl
  unfold termAt dTermAt
  rw [hb]
  by_cases h : SlotVar x k
  · simp [h, hv.mp h]
  · have h' : dSlotVar S x k ≠ true := fun h' => h (hv.mpr h')
    simp [h, h']

private theorem nargs_fin (x : Fin S.card) : nargs x = dNargs S x := by
  unfold nargs dNargs
  rw [show {s : Fin S.card | Posn s ∧ HasArg x s} =
      ↑(Finset.univ.filter fun s => dPosn S s = true ∧ S.relBool csHasArg ![x, s] = true) by
    ext r; rw [Finset.mem_coe, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]; exact Iff.rfl, Set.ncard_coe_finset]

private theorem atomAt_fin (x : Fin S.card) : atomAt x = dAtomAt S x := by
  unfold atomAt dAtomAt
  rw [name_fin, nargs_fin]
  congr 2
  funext k
  exact termAt_fin S x k

/-- The decoded instance has the sets of the query read off the structure. -/
theorem ofInstance_decode : AbsInstance.ofInstance (decode S) = read (Fin S.card) := by
  unfold AbsInstance.ofInstance decode read
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  congr 1
  · ext p
    simp only [Set.mem_ofPred_eq, Sch, ← name_fin, ← arity_fin]
    exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩⟩
  · ext v
    simp only [Set.mem_ofPred_eq, Ans, ← name_fin]
    exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩⟩
  · ext a
    simp only [Set.mem_ofPred_eq, PAtom, ← atomAt_fin]
    exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩⟩
  · ext e
    simp only [Set.mem_ofPred_eq, Eqp, ← termAt_fin]
    exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩⟩
  · ext e
    simp only [Set.mem_ofPred_eq, Neqp, ← termAt_fin]
    exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩⟩
  · have hblock : ∀ b : Fin S.card,
        {a | ∃ x, S.relBool csInBlk ![x, b] = true ∧ dAtomAt S x = a} =
          {a | ∃ x : Fin S.card, InBlk x b ∧ a = atomAt x} := by
      intro b
      ext a
      simp only [Set.mem_ofPred_eq, InBlk, ← atomAt_fin]
      exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩⟩
    ext B
    simp only [Set.mem_ofPred_eq, Blk]
    constructor
    · rintro ⟨l, ⟨b, hb, rfl⟩, rfl⟩
      refine ⟨b, hb, ?_⟩
      rw [← hblock]
      ext a
      simp
    · rintro ⟨b, hb, rfl⟩
      refine ⟨_, ⟨b, hb, rfl⟩, ?_⟩
      rw [← hblock]
      ext a
      simp

end Decode

/-- **The decoding** of presented structures into instances. Every presented structure
decodes (`decode`), to an instance that is a yes-instance exactly when the structure is a
yes-instance of `problem`. -/
def decoding : Decoding L wellFormed Problem.IsYes problem where
  dec S := some (decode S)
  sound S i hi := by
    cases hi
    change Problem.IsYes (decode S) ↔ (read (Fin S.card)).IsYes
    rw [AbsInstance.isYes_ofInstance, ofInstance_decode]
  total _ _ _ := rfl

/-! ### Running the encoder and the decoder -/

/-- A small instance: schema `{R/1}`, query `{x₀ | R(x₀) ∧ x₀ ≠ c₁ ∧ ¬ R(c₂)}`. -/
def example1 : Problem.Instance where
  schema := [(0, 1)]
  answer := [0]
  posAtoms := [⟨0, [.var 0]⟩]
  eqs := []
  neqs := [(.var 0, .const 1)]
  negConj := [ [⟨0, [.const 2]⟩] ]

/-- The bit position `j mod (Problem.size q)` of the encoding of `q`. -/
def posMod (q : Problem.Instance) (j : ℕ) : Elem q :=
  .pos ⟨j % Problem.size q, Nat.mod_lt _ (by unfold Problem.size; omega)⟩

/-- The `j`-th bit position of the encoding of `example1`. -/
def example1Pos (j : ℕ) : Elem example1 := posMod example1 j

-- the arity `1` of the schema entry is written with its bit `0`
#guard relBool example1 csAbit ![.sch ⟨0, by decide⟩, example1Pos 0]
#guard !relBool example1 csAbit ![.sch ⟨0, by decide⟩, example1Pos 1]
-- the constant `2` of the negated atom is written with its bit `1`, in slot `0`
#guard relBool example1 csArgBit ![.natom ⟨0, by decide⟩ ⟨0, by decide⟩, example1Pos 0,
  example1Pos 1]
#guard !relBool example1 csArgBit ![.natom ⟨0, by decide⟩ ⟨0, by decide⟩, example1Pos 0,
  example1Pos 0]
-- the atom `R(x₀)` has one slot, holding a variable
#guard relBool example1 csHasArg ![.patom ⟨0, by decide⟩, example1Pos 0]
#guard !relBool example1 csHasArg ![.patom ⟨0, by decide⟩, example1Pos 1]
#guard relBool example1 csArgVar ![.patom ⟨0, by decide⟩, example1Pos 0]
#guard relBool example1 csInBlk ![.natom ⟨0, by decide⟩ ⟨0, by decide⟩, .blk ⟨0, by decide⟩]

/-- A presented structure with three elements: a bit position `0`, a schema entry `1`
(name `0`, arity `1`) and an atom `2` of `Φ₁` (relation name `0`, one slot holding the
variable `0`). -/
def example2 : FinPresentation L where
  card := 3
  relBool := fun {n} R =>
    match n, R with
    | _, .posn => fun x => x 0 == 0
    | _, .le => fun x => x 0 == 0 && x 1 == 0
    | _, .sch => fun x => x 0 == 1
    | _, .patom => fun x => x 0 == 2
    | _, .abit => fun x => x 0 == 1 && x 1 == 0
    | _, .hasArg => fun x => x 0 == 2 && x 1 == 0
    | _, .argVar => fun x => x 0 == 2 && x 1 == 0
    | _, _ => fun _ => false

#guard decode example2 =
  { schema := [(0, 1)], answer := [], posAtoms := [⟨0, [.var 0]⟩], eqs := [], neqs := [],
    negConj := [] }

end Spec

/-- **Lemma 9** (Gottlob, Manna, Pieris, Ricioppo, ICDT 2026): deciding whether a query
of CCQ= is satisfiable is coNP-complete, on well-formed encoded queries. -/
def MainStatement : Prop := DescriptiveComplexity.coNP.Complete (Spec.wellFormed ⊓ Spec.problem)
