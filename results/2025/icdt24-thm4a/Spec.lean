import Problem
import DescriptiveComplexity
import Coding

/-!
# LearningTreeTransformations with `s = 1`, on finite structures

The statement of Theorem 4, item 1, of Neider, Sabellek, Schmidt, Vehlken and Zeume,
*Learning Tree Pattern Transformations*, for the decision version of the problem with the
number of steps fixed to `s = 1` (`Problem.IsYes`), over finite relational structures.

An instance is encoded as a structure whose universe has four sorts:

* the **nodes** of all the trees of all the example pairs (one copy per tree), with the
  proper-ancestor relation `anc` and the left-sibling order `sib`;
* the **bit positions** `0, 1, …, size - 1`, linearly ordered by `posLt`; `bit u q` says that
  bit `q` of the binary representation of the label of node `u` is `1`;
* the **pairs** `(tᵢ, tᵢ⋆)`, each linked to the root of its source tree by `fst` and to the
  root of its target tree by `snd`;
* the **marks**, a set whose cardinality is the bound `r`, capped at the number of pairs.

See `Spec.NOTES.md` for the choices made in the encoding.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace FirstOrder.Language

/-- The relational vocabulary of lists of pairs of ordered, labelled trees with a bound. -/
fo_language treePairs with tp where
  /-- `node u`: `u` is a node of one of the trees. -/
  node : 1
  /-- `pos q`: `q` is a bit position. -/
  pos : 1
  /-- `pair p`: `p` is an example pair. -/
  pair : 1
  /-- `mark m`: `m` belongs to the marked set whose cardinality is the bound `r`. -/
  mark : 1
  /-- `anc u v`: the node `u` is a proper ancestor of the node `v`. -/
  anc : 2
  /-- `sib u v`: the nodes `u` and `v` are children of the same node, `u` to the left of
  `v`. -/
  sib : 2
  /-- `bit u q`: bit `q` of the binary representation of the label of node `u` is `1`. -/
  bit : 2
  /-- `posLt q q'`: the bit position `q` is less significant than `q'`. -/
  posLt : 2
  /-- `fst p u`: the node `u` is the root of the source tree of the pair `p`. -/
  fst : 2
  /-- `snd p u`: the node `u` is the root of the target tree of the pair `p`. -/
  snd : 2

end FirstOrder.Language

namespace Spec

open Problem

/-- The vocabulary: `Language.treePairs`. -/
abbrev L : Language := Language.treePairs

/-! ### Reading the symbols off a structure -/

section Predicates

variable {A : Type} [L.Structure A]

/-- `u` is a node. -/
abbrev IsNode (x : A) : Prop := RelMap tpNode ![x]
/-- `q` is a bit position. -/
abbrev IsPos (x : A) : Prop := RelMap tpPos ![x]
/-- `p` is an example pair. -/
abbrev IsPair (x : A) : Prop := RelMap tpPair ![x]
/-- `m` is marked. -/
abbrev IsMark (x : A) : Prop := RelMap tpMark ![x]
/-- `u` is a proper ancestor of `v`. -/
abbrev Anc (x y : A) : Prop := RelMap tpAnc ![x, y]
/-- `u` is a left sibling of `v`. -/
abbrev Sib (x y : A) : Prop := RelMap tpSib ![x, y]
/-- Bit `q` of the label of `u` is `1`. -/
abbrev Bit (x y : A) : Prop := RelMap tpBit ![x, y]
/-- Position `q` is below position `q'`. -/
abbrev PosLt (x y : A) : Prop := RelMap tpPosLt ![x, y]
/-- `u` is the root of the source tree of `p`. -/
abbrev Fst (x y : A) : Prop := RelMap tpFst ![x, y]
/-- `u` is the root of the target tree of `p`. -/
abbrev Snd (x y : A) : Prop := RelMap tpSnd ![x, y]
/-- `x` is a child of `z`: a proper descendant with no node strictly in between. -/
abbrev Child (z x : A) : Prop := Anc z x ∧ ∀ w, ¬(Anc z w ∧ Anc w x)

end Predicates

/-! ### Well-formedness -/

section WellFormed

variable (A : Type) [L.Structure A]

/-- Every element has exactly one of the four sorts. -/
def WFSorts : Prop :=
  ∀ x : A, (IsNode x ∨ IsPos x ∨ IsPair x ∨ IsMark x) ∧ ¬(IsNode x ∧ IsPos x) ∧
    ¬(IsNode x ∧ IsPair x) ∧ ¬(IsNode x ∧ IsMark x) ∧ ¬(IsPos x ∧ IsPair x) ∧
    ¬(IsPos x ∧ IsMark x) ∧ ¬(IsPair x ∧ IsMark x)

/-- The binary relations relate elements of the intended sorts. -/
def WFTypes : Prop :=
  ∀ x y : A, (Anc x y → IsNode x ∧ IsNode y) ∧ (Sib x y → IsNode x ∧ IsNode y) ∧
    (Bit x y → IsNode x ∧ IsPos y) ∧ (PosLt x y → IsPos x ∧ IsPos y) ∧
    (Fst x y → IsPair x ∧ IsNode y) ∧ (Snd x y → IsPair x ∧ IsNode y)

/-- `posLt` is a strict linear order on the bit positions. -/
def WFPosOrder : Prop :=
  ∀ x y z : A, ¬PosLt x x ∧ (PosLt x y → PosLt y z → PosLt x z) ∧
    (IsPos x → IsPos y → x = y ∨ PosLt x y ∨ PosLt y x)

/-- `anc` is the proper-ancestor relation of a forest: a strict order in which the
ancestors of every node form a chain. -/
def WFForest : Prop :=
  ∀ x y z : A, ¬Anc x x ∧ (Anc x y → Anc y z → Anc x z) ∧
    (Anc x z → Anc y z → x = y ∨ Anc x y ∨ Anc y x)

/-- `sib` is a strict order relating children of a common node only, and linear on the
children of each node. -/
def WFSib : Prop :=
  ∀ x y z : A, ¬Sib x x ∧ (Sib x y → Sib y z → Sib x z) ∧
    (Sib x y → ∃ w, Child w x ∧ Child w y) ∧
    (Child z x → Child z y → x = y ∨ Sib x y ∨ Sib y x)

/-- Every pair has exactly one source root and exactly one target root. -/
def WFPairs : Prop :=
  ∀ p : A, IsPair p → (∃ u, Fst p u ∧ ∀ u', Fst p u' → u' = u) ∧
    (∃ w, Snd p w ∧ ∀ w', Snd p w' → w' = w)

/-- The source and target roots of the pairs are roots of the forest. -/
def WFRoots : Prop :=
  ∀ p u : A, (Fst p u → ∀ z, ¬Anc z u) ∧ (Snd p u → ∀ z, ¬Anc z u)

/-- Every root of the forest is the source or target root of a pair. -/
def WFCover : Prop :=
  ∀ u : A, IsNode u → (∀ z, ¬Anc z u) → ∃ p, Fst p u ∨ Snd p u

/-- Every root of the forest belongs to a single pair, in a single role. -/
def WFRoles : Prop :=
  ∀ p p' u : A, (Fst p u → Fst p' u → p = p') ∧ (Snd p u → Snd p' u → p = p') ∧
    ¬(Fst p u ∧ Snd p' u)

/-- Well-formedness: the structure is a disjoint union of pairs of ordered trees, with
linearly ordered bit positions and a marked set. -/
def WF : Prop :=
  WFSorts A ∧ WFTypes A ∧ WFPosOrder A ∧ WFForest A ∧ WFSib A ∧ WFPairs A ∧ WFRoots A ∧
    WFCover A ∧ WFRoles A

/-- First-order form of `WFSorts`. -/
noncomputable def sortsS : L.Sentence :=
  fo% ∀ x, (tpNode(x) ∨ tpPos(x) ∨ tpPair(x) ∨ tpMark(x)) ∧ ¬(tpNode(x) ∧ tpPos(x)) ∧
    ¬(tpNode(x) ∧ tpPair(x)) ∧ ¬(tpNode(x) ∧ tpMark(x)) ∧ ¬(tpPos(x) ∧ tpPair(x)) ∧
    ¬(tpPos(x) ∧ tpMark(x)) ∧ ¬(tpPair(x) ∧ tpMark(x))

/-- First-order form of `WFTypes`. -/
noncomputable def typesS : L.Sentence :=
  fo% ∀ x, ∀ y, (tpAnc(x, y) → tpNode(x) ∧ tpNode(y)) ∧ (tpSib(x, y) → tpNode(x) ∧ tpNode(y)) ∧
    (tpBit(x, y) → tpNode(x) ∧ tpPos(y)) ∧ (tpPosLt(x, y) → tpPos(x) ∧ tpPos(y)) ∧
    (tpFst(x, y) → tpPair(x) ∧ tpNode(y)) ∧ (tpSnd(x, y) → tpPair(x) ∧ tpNode(y))

/-- First-order form of `WFPosOrder`. -/
noncomputable def posOrderS : L.Sentence :=
  fo% ∀ x, ∀ y, ∀ z, ¬tpPosLt(x, x) ∧ (tpPosLt(x, y) → tpPosLt(y, z) → tpPosLt(x, z)) ∧
    (tpPos(x) → tpPos(y) → x ≐ y ∨ tpPosLt(x, y) ∨ tpPosLt(y, x))

/-- First-order form of `WFForest`. -/
noncomputable def forestS : L.Sentence :=
  fo% ∀ x, ∀ y, ∀ z, ¬tpAnc(x, x) ∧ (tpAnc(x, y) → tpAnc(y, z) → tpAnc(x, z)) ∧
    (tpAnc(x, z) → tpAnc(y, z) → x ≐ y ∨ tpAnc(x, y) ∨ tpAnc(y, x))

/-- First-order form of `WFSib`. -/
noncomputable def sibS : L.Sentence :=
  fo% ∀ x, ∀ y, ∀ z, ¬tpSib(x, x) ∧ (tpSib(x, y) → tpSib(y, z) → tpSib(x, z)) ∧
    (tpSib(x, y) → ∃ w, (tpAnc(w, x) ∧ ∀ v, ¬(tpAnc(w, v) ∧ tpAnc(v, x))) ∧
      (tpAnc(w, y) ∧ ∀ v, ¬(tpAnc(w, v) ∧ tpAnc(v, y)))) ∧
    ((tpAnc(z, x) ∧ ∀ v, ¬(tpAnc(z, v) ∧ tpAnc(v, x))) →
      (tpAnc(z, y) ∧ ∀ v, ¬(tpAnc(z, v) ∧ tpAnc(v, y))) → x ≐ y ∨ tpSib(x, y) ∨ tpSib(y, x))

/-- First-order form of `WFPairs`. -/
noncomputable def pairsS : L.Sentence :=
  fo% ∀ p, tpPair(p) → (∃ u, tpFst(p, u) ∧ ∀ v, tpFst(p, v) → v ≐ u) ∧
    (∃ u, tpSnd(p, u) ∧ ∀ v, tpSnd(p, v) → v ≐ u)

/-- First-order form of `WFRoots`. -/
noncomputable def rootsS : L.Sentence :=
  fo% ∀ p, ∀ u, (tpFst(p, u) → ∀ z, ¬tpAnc(z, u)) ∧ (tpSnd(p, u) → ∀ z, ¬tpAnc(z, u))

/-- First-order form of `WFCover`. -/
noncomputable def coverS : L.Sentence :=
  fo% ∀ u, tpNode(u) → (∀ z, ¬tpAnc(z, u)) → ∃ p, tpFst(p, u) ∨ tpSnd(p, u)

/-- First-order form of `WFRoles`. -/
noncomputable def rolesS : L.Sentence :=
  fo% ∀ p, ∀ q, ∀ u, (tpFst(p, u) → tpFst(q, u) → p ≐ q) ∧ (tpSnd(p, u) → tpSnd(q, u) → p ≐ q) ∧
    ¬(tpFst(p, u) ∧ tpSnd(q, u))

end WellFormed

/-- The well-formedness sentence: the conjunction of the clauses of `WF`. -/
noncomputable def wfSentence : L.Sentence :=
  sortsS ⊓ (typesS ⊓ (posOrderS ⊓ (forestS ⊓ (sibS ⊓ (pairsS ⊓ (rootsS ⊓ (coverS ⊓ rolesS)))))))

/-- The well-formed structures. -/
noncomputable def wellFormed : DecisionProblem L :=
  DecisionProblem.ofSentence wfSentence

theorem realize_wfSentence (A : Type) [L.Structure A] : A ⊨ wfSentence ↔ WF A := by
  simp only [wfSentence, WF, sortsS, typesS, posOrderS, forestS, sibS, pairsS, rootsS, coverS,
    rolesS, WFSorts, WFTypes, WFPosOrder, WFForest, WFSib, WFPairs, WFRoots, WFCover, WFRoles,
    Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_sup, Formula.realize_imp, Formula.realize_not, Formula.realize_rel₁,
    Formula.realize_rel₂, Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero]

theorem wellFormed_iff (A : Type) [L.Structure A] : wellFormed A ↔ WF A :=
  realize_wfSentence A

/-! ### The problem on structures -/

section Semantics

variable {A : Type} [L.Structure A]

/-- The rank of a bit position: the number of positions below it. -/
noncomputable def rank (q : A) : ℕ := Nat.card {q' : A // PosLt q' q}

/-- The node `u` carries the label `a`: bit `k` of `a` is `1` exactly when the bit of `u` at
the position of rank `k` is set. -/
def HasLabel (u : A) (a : ℕ) : Prop :=
  ∀ k, a.testBit k = true ↔ ∃ q, Bit u q ∧ rank q = k

/-- `l` lists the children of `u`, from left to right. -/
def ChildList (u : A) (l : List A) : Prop :=
  (∀ w, w ∈ l ↔ Child u w) ∧ l.Pairwise Sib

mutual
/-- `Repr u t`: the subtree of the structure rooted at node `u` is the ordered, labelled
tree `t`. -/
def Repr : A → OTree ℕ → Prop
  | u, .node a cs => HasLabel u a ∧ ∃ l : List A, ChildList u l ∧ ReprList l cs
/-- `ReprList l cs`: the subtrees rooted at the nodes of `l` are, in order, the trees of
`cs`. -/
def ReprList : List A → List (OTree ℕ) → Prop
  | [], [] => True
  | u :: l, c :: cs => Repr u c ∧ ReprList l cs
  | [], _ :: _ => False
  | _ :: _, [] => False
end

variable (A) in
/-- The problem on structures: there is a list `Γ` of valid tree pattern transformations, no
longer than the number of marked elements, such that for every pair `p`, with source root
`u` and target root `w`, the tree rooted at `u` can be transformed into the tree rooted at
`w` with transformations from `Γ` in at most `s = 1` steps. -/
def Holds : Prop :=
  ∃ Γ : List Transformation, Γ.length ≤ Nat.card {x : A // IsMark x} ∧
    (∀ ρ ∈ Γ, ρ.IsValid) ∧
    ∀ p u w : A, Fst p u → Snd p w →
      ∃ t t', Repr u t ∧ Repr w t' ∧ Explains Γ Problem.s t t'

end Semantics

section Invariance

variable {A B : Type} [L.Structure A] [L.Structure B] (e : A ≃[L] B)
include e

omit e in
private theorem rel1 (e : A ≃[L] B) (R : L.Relations 1) (x : A) :
    RelMap R ![e x] ↔ RelMap R ![x] := (relMap_equiv₁ e R x).symm

omit e in
private theorem rel2 (e : A ≃[L] B) (R : L.Relations 2) (x y : A) :
    RelMap R ![e x, e y] ↔ RelMap R ![x, y] := (relMap_equiv₂ e R x y).symm

private theorem rank_map (q : A) : rank (e q) = rank q := by
  unfold rank
  refine Nat.card_congr (e.toEquiv.subtypeEquiv fun q' => ?_).symm
  exact (rel2 e tpPosLt q' q).symm

private theorem hasLabel_map (u : A) (a : ℕ) : HasLabel u a → HasLabel (e u) a := by
  intro h k
  rw [h k]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨e q, (rel2 e tpBit u q).mpr hq, rank_map e q⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨e.symm q, ?_, ?_⟩
    · have := (rel2 e tpBit u (e.symm q)).mp
      simp only [Language.Equiv.apply_symm_apply] at this
      exact this hq
    · have := rank_map e (e.symm q)
      simp only [Language.Equiv.apply_symm_apply] at this
      exact this.symm

private theorem child_map (u w : A) : Child (e u) (e w) ↔ Child u w := by
  simp only [Child, rel2 e tpAnc]
  refine and_congr Iff.rfl ⟨fun h z hz => h (e z) ?_, fun h z hz => h (e.symm z) ?_⟩
  · simpa only [rel2 e tpAnc] using hz
  · have h1 := (rel2 e tpAnc u (e.symm z)).mp
    have h2 := (rel2 e tpAnc (e.symm z) w).mp
    simp only [Language.Equiv.apply_symm_apply] at h1 h2
    exact ⟨h1 hz.1, h2 hz.2⟩

private theorem childList_map (u : A) (l : List A) :
    ChildList u l → ChildList (e u) (l.map e) := by
  rintro ⟨hm, hp⟩
  refine ⟨fun w => ?_, ?_⟩
  · obtain ⟨w, rfl⟩ := e.surjective w
    rw [List.mem_map_of_injective e.injective, child_map e, hm]
  · rw [List.pairwise_map]
    exact hp.imp fun h => (rel2 e tpSib _ _).mpr h

mutual
private theorem repr_map : ∀ (u : A) (t : OTree ℕ), Repr u t → Repr (e u) t
  | u, .node a cs, h => by
    rw [Repr] at h ⊢
    obtain ⟨hl, l, hc, hr⟩ := h
    exact ⟨hasLabel_map e u a hl, l.map e, childList_map e u l hc, reprList_map l cs hr⟩
private theorem reprList_map : ∀ (l : List A) (cs : List (OTree ℕ)),
    ReprList l cs → ReprList (l.map e) cs
  | [], [], _ => by simp [ReprList]
  | u :: l, c :: cs, h => by
    rw [ReprList] at h
    rw [List.map_cons, ReprList]
    exact ⟨repr_map u c h.1, reprList_map l cs h.2⟩
  | [], _ :: _, h => by simp [ReprList] at h
  | _ :: _, [], h => by simp [ReprList] at h
end

private theorem holds_map : Holds A → Holds B := by
  rintro ⟨Γ, hlen, hval, hex⟩
  refine ⟨Γ, ?_, hval, fun p u w hu hw => ?_⟩
  · have : Nat.card {x : A // IsMark x} = Nat.card {x : B // IsMark x} :=
      Nat.card_congr (e.toEquiv.subtypeEquiv fun x => (rel1 e tpMark x).symm)
    omega
  · have hu' : Fst (e.symm p) (e.symm u) := by
      have := (rel2 e tpFst (e.symm p) (e.symm u)).mp
      simp only [Language.Equiv.apply_symm_apply] at this
      exact this hu
    have hw' : Snd (e.symm p) (e.symm w) := by
      have := (rel2 e tpSnd (e.symm p) (e.symm w)).mp
      simp only [Language.Equiv.apply_symm_apply] at this
      exact this hw
    obtain ⟨t, t', ht, ht', hx⟩ := hex _ _ _ hu' hw'
    refine ⟨t, t', ?_, ?_, hx⟩
    · simpa using repr_map e _ t ht
    · simpa using repr_map e _ t' ht'

end Invariance

/-- The problem on finite structures: `Holds`, which is invariant under isomorphism. -/
def problem : DecisionProblem L where
  Holds := fun A _ => Holds A
  iso_invariant := fun e => ⟨holds_map e, holds_map e.symm⟩

/-! ### The encoding -/

/-- The label of the root of a tree. -/
def rootLabel : OTree ℕ → ℕ
  | .node a _ => a

mutual
/-- The reversed positions of the nodes of the tree `t`, in preorder, when `t` is the `j`-th
child of the node at the reversed position `rv`: the root of `t` is at `j :: rv`. -/
def goT (rv : List ℕ) (j : ℕ) : OTree ℕ → List (List ℕ)
  | .node _ cs => (j :: rv) :: goF (j :: rv) 0 cs
/-- The reversed positions of the nodes of the trees of `cs`, in preorder, when they are the
children `j, j + 1, …` of the node at the reversed position `rv`. -/
def goF (rv : List ℕ) : ℕ → List (OTree ℕ) → List (List ℕ)
  | _, [] => []
  | j, c :: cs => goT rv j c ++ goF rv (j + 1) cs
end

open Coding in
/-- `goF`, computed on a budget: the argument `(rv, j, cs)` stands for `goF rv j cs`. A list
of trees with `N` nodes in all takes `2 * N + 1` calls. -/
def goB : List ℕ × ℕ × List (OTree ℕ) → Budget (List (List ℕ)) :=
  Budget.fix fun rec a =>
    match a with
    | (_, _, []) => pure []
    | (rv, j, .node _ cs :: rest) => do
      let r₁ ← rec (j :: rv, 0, cs)
      let r₂ ← rec (rv, j + 1, rest)
      pure ((j :: rv) :: (r₁ ++ r₂))

/-- The reversed positions of the nodes of a tree, in preorder (the `i`-th child of the node
at the position `v` being at `v i`), computed with the budget `B` (`[]` for the children when
the budget does not suffice). -/
def pathsE (t : OTree ℕ) (B : ℕ) : List (List ℕ) :=
  match t with
  | .node _ cs => [] :: (Coding.Budget.run (goB ([], 0, cs)) B).getD []

/-- The size of an instance, `Problem.size`. -/
abbrev instSize : Instance → ℕ := Problem.size

/-- The elements of encoded structures: `node i s rv` is the node at position `rv.reverse`
of the source tree (`s = false`) or the target tree (`s = true`) of the `i`-th pair (the
position is stored reversed, the last step first); `pos k` is the bit position `k`;
`pair i` is the `i`-th pair; `mark k` is the `k`-th marked element. -/
inductive Elem where
  | node (i : ℕ) (s : Bool) (rv : List ℕ)
  | pos (k : ℕ)
  | pair (i : ℕ)
  | mark (k : ℕ)
  deriving DecidableEq

/-- The source (`s = false`) or target (`s = true`) tree of the `i`-th pair. -/
def treeOf (I : Instance) (i : ℕ) (s : Bool) : Option (OTree ℕ) :=
  I.pairs[i]?.map fun p => if s then p.2 else p.1

/-- The subtree at the node `node i s rv`. -/
def nodeAt (I : Instance) (i : ℕ) (s : Bool) (rv : List ℕ) : Option (OTree ℕ) :=
  (treeOf I i s).bind fun t => t.subtree? rv.reverse

/-- The label of the node `node i s rv`. -/
def labelAt (I : Instance) (i : ℕ) (s : Bool) (rv : List ℕ) : ℕ :=
  ((nodeAt I i s rv).map rootLabel).getD 0

/-- The bound `r` capped at the number of pairs: the number of marked elements. -/
def cap (I : Instance) : ℕ := min I.r I.pairs.length

/-- The elements present in the encoding of an instance: the nodes of its trees, the bit
positions below `size I`, its pairs, and `cap I` marks. -/
def valid (I : Instance) : Elem → Bool
  | .node i s rv => (nodeAt I i s rv).isSome
  | .pos k => decide (k < instSize I)
  | .pair i => decide (i < I.pairs.length)
  | .mark k => decide (k < cap I)

/-- A list of the elements of the encoding of an instance. -/
def elemList (I : Instance) : List Elem :=
  (I.pairs.zipIdx.flatMap fun x =>
      (pathsE x.1.1 (2 * instSize I + 1)).map (fun v => Elem.node x.2 false v) ++
        (pathsE x.1.2 (2 * instSize I + 1)).map (fun v => Elem.node x.2 true v)) ++
    ((List.range (instSize I)).map Elem.pos ++
      ((List.range I.pairs.length).map Elem.pair ++ (List.range (cap I)).map Elem.mark))

/-- `isNode`, on elements. -/
def isNodeB : Elem → Bool
  | .node .. => true
  | _ => false

/-- `isPos`, on elements. -/
def isPosB : Elem → Bool
  | .pos _ => true
  | _ => false

/-- `isPair`, on elements. -/
def isPairB : Elem → Bool
  | .pair _ => true
  | _ => false

/-- `isMark`, on elements. -/
def isMarkB : Elem → Bool
  | .mark _ => true
  | _ => false

/-- Proper ancestor: same tree, and the position of the first node is a proper prefix of
that of the second. -/
def ancB : Elem → Elem → Bool
  | .node i s rv, .node i' s' rv' =>
    decide (i = i' ∧ s = s' ∧ rv.length < rv'.length ∧ rv <:+ rv')
  | _, _ => false

/-- Left sibling: same tree, same parent position, smaller last step. -/
def sibB : Elem → Elem → Bool
  | .node i s (j :: p), .node i' s' (k :: p') => decide (i = i' ∧ s = s' ∧ p = p' ∧ j < k)
  | _, _ => false

/-- Bit `k` of the label of a node. -/
def bitB (I : Instance) : Elem → Elem → Bool
  | .node i s rv, .pos k => (labelAt I i s rv).testBit k
  | _, _ => false

/-- The order of the bit positions. -/
def posLtB : Elem → Elem → Bool
  | .pos k, .pos k' => decide (k < k')
  | _, _ => false

/-- The source root of a pair. -/
def fstB : Elem → Elem → Bool
  | .pair i, .node i' s rv => decide (i' = i ∧ s = false ∧ rv = [])
  | _, _ => false

/-- The target root of a pair. -/
def sndB : Elem → Elem → Bool
  | .pair i, .node i' s rv => decide (i' = i ∧ s = true ∧ rv = [])
  | _, _ => false

/-- The universe of the encoding of an instance. -/
abbrev Univ (I : Instance) : Type := {x : Elem // valid I x = true}

/-- The relations of the encoding of an instance. -/
def relBool (I : Instance) {n : ℕ} (R : L.Relations n) (x : Fin n → Univ I) : Bool :=
  match n, R with
  | _, .node => isNodeB (x 0).1
  | _, .pos => isPosB (x 0).1
  | _, .pair => isPairB (x 0).1
  | _, .mark => isMarkB (x 0).1
  | _, .anc => ancB (x 0).1 (x 1).1
  | _, .sib => sibB (x 0).1 (x 1).1
  | _, .bit => bitB I (x 0).1 (x 1).1
  | _, .posLt => posLtB (x 0).1 (x 1).1
  | _, .fst => fstB (x 0).1 (x 1).1
  | _, .snd => sndB (x 0).1 (x 1).1

section Size

theorem subtree?_append :
    ∀ (t : OTree ℕ) (p q : List ℕ), t.subtree? (p ++ q) = (t.subtree? p).bind (·.subtree? q)
  | t, [], q => by simp [OTree.subtree?]
  | .node a cs, j :: p, q => by
    simp only [List.cons_append, OTree.subtree?, Option.bind_assoc]
    congr 1
    funext c
    exact subtree?_append c p q

theorem mem_goF_of : ∀ (cs : List (OTree ℕ)) (rv : List ℕ) (j i : ℕ) (c : OTree ℕ)
    (q : List ℕ), cs[i]? = some c → q ∈ goT rv (j + i) c → q ∈ goF rv j cs
  | [], _, _, _, _, _, h, _ => by simp at h
  | c' :: cs, rv, j, 0, c, q, h, hq => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rw [goF]
    exact List.mem_append_left _ hq
  | c' :: cs, rv, j, i + 1, c, q, h, hq => by
    simp only [List.getElem?_cons_succ] at h
    rw [goF]
    refine List.mem_append_right _ (mem_goF_of cs rv (j + 1) i c q h ?_)
    rwa [show j + 1 + i = j + (i + 1) by omega]

theorem mem_goT : ∀ (t : OTree ℕ) (rv : List ℕ) (j : ℕ) (p : List ℕ),
    (t.subtree? p).isSome → p.reverse ++ j :: rv ∈ goT rv j t
  | .node a cs, rv, j, [], _ => by simp [goT]
  | .node a cs, rv, j, i :: p, h => by
    simp only [OTree.subtree?] at h
    obtain ⟨c, hc, hp⟩ : ∃ c, cs[i]? = some c ∧ (c.subtree? p).isSome := by
      cases hci : cs[i]? with
      | none => simp [hci] at h
      | some c => exact ⟨c, rfl, by simpa [hci] using h⟩
    have := mem_goF_of cs (j :: rv) 0 i c _ hc
      (by rw [Nat.zero_add]; exact mem_goT c (j :: rv) i p hp)
    rw [goT]
    refine List.mem_cons_of_mem _ ?_
    simpa using this

mutual
theorem length_goT : ∀ (rv : List ℕ) (j : ℕ) (t : OTree ℕ), (goT rv j t).length ≤ t.size
  | rv, j, .node a cs => by
    have := length_goF (j :: rv) 0 cs
    simp only [goT, List.length_cons, OTree.size]
    omega
theorem length_goF : ∀ (rv : List ℕ) (j : ℕ) (cs : List (OTree ℕ)),
    (goF rv j cs).length ≤ (cs.map OTree.size).sum
  | _, _, [] => by simp [goF]
  | rv, j, c :: cs => by
    have h1 := length_goT rv j c
    have h2 := length_goF rv (j + 1) cs
    simp only [goF, List.length_append, List.map_cons, List.sum_cons]
    omega
end

open Coding in
/-- A step function with the equations of the one of `goB` computes `goF` when the depth
bound and the budget are at least `2 * N + 1`, `N` being the number of nodes. -/
theorem goAux
    (F : (List ℕ × ℕ × List (OTree ℕ) → Budget (List (List ℕ))) →
      List ℕ × ℕ × List (OTree ℕ) → Budget (List (List ℕ)))
    (hnil : ∀ rec rv j, F rec (rv, j, []) = pure [])
    (hcons : ∀ rec rv j x cs rest, F rec (rv, j, .node x cs :: rest) = (do
      let r₁ ← rec (j :: rv, 0, cs)
      let r₂ ← rec (rv, j + 1, rest)
      pure ((j :: rv) :: (r₁ ++ r₂)))) :
    ∀ (k : ℕ) (rv : List ℕ) (j : ℕ) (cs : List (OTree ℕ)) (n : ℕ),
      2 * (goF rv j cs).length + 1 ≤ k → 2 * (goF rv j cs).length + 1 ≤ n →
      (Budget.fixAux F k (rv, j, cs)).raw n =
        some (goF rv j cs, n - (2 * (goF rv j cs).length + 1)) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ h; omega
  | succ k ih =>
    intro rv j cs n hk hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Budget.raw_fixAux_succ]
    cases cs with
    | nil => rw [hnil]; simp [goF]
    | cons c rest =>
      cases c with
      | node x cs =>
      have hlen : (goF rv j (.node x cs :: rest)).length =
          1 + (goF (j :: rv) 0 cs).length + (goF rv (j + 1) rest).length := by
        simp only [goF, goT, List.length_append, List.length_cons]
        omega
      rw [hlen] at hk hn ⊢
      rw [hcons]
      simp only [Budget.raw_bind]
      rw [ih (j :: rv) 0 cs n (by omega) (by omega)]
      simp only
      rw [ih rv (j + 1) rest _ (by omega) (by omega)]
      simp only [Budget.raw_pure, goF, goT, List.cons_append, Option.some.injEq, Prod.mk.injEq,
        true_and]
      omega

theorem goB_run (rv : List ℕ) (j : ℕ) (cs : List (OTree ℕ)) (B : ℕ)
    (h : 2 * (goF rv j cs).length + 1 ≤ B) :
    Coding.Budget.run (goB (rv, j, cs)) B = some (goF rv j cs) := by
  unfold goB Coding.Budget.run
  rw [Coding.Budget.raw_fix, goAux _ (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) B rv j cs B h h]
  rfl

theorem pathsE_eq (a : ℕ) (cs : List (OTree ℕ)) (B : ℕ) (h : 2 * (OTree.node a cs).size + 1 ≤ B) :
    pathsE (.node a cs) B = [] :: goF [] 0 cs := by
  have := length_goF [] 0 cs
  simp only [OTree.size] at h
  simp only [pathsE, goB_run [] 0 cs B (by omega), Option.getD_some]

theorem mem_pathsE (t : OTree ℕ) (B : ℕ) (hB : 2 * t.size + 1 ≤ B) (p : List ℕ)
    (h : (t.subtree? p).isSome) : p.reverse ∈ pathsE t B := by
  cases t with
  | node a cs =>
  rw [pathsE_eq a cs B hB]
  cases p with
  | nil => simp
  | cons i p =>
    simp only [OTree.subtree?] at h
    obtain ⟨c, hc, hp⟩ : ∃ c, cs[i]? = some c ∧ (c.subtree? p).isSome := by
      cases hci : cs[i]? with
      | none => simp [hci] at h
      | some c => exact ⟨c, rfl, by simpa [hci] using h⟩
    have := mem_goF_of cs [] 0 i c _ hc (by rw [Nat.zero_add]; exact mem_goT c [] i p hp)
    refine List.mem_cons_of_mem _ ?_
    simpa using this

theorem length_pathsE (t : OTree ℕ) (B : ℕ) (hB : 2 * t.size + 1 ≤ B) :
    (pathsE t B).length ≤ t.size := by
  cases t with
  | node a cs =>
  rw [pathsE_eq a cs B hB]
  have := length_goF [] 0 cs
  simp only [List.length_cons, OTree.size]
  omega

theorem size_le_of_mem (I : Instance) {pr : OTree ℕ × OTree ℕ} (h : pr ∈ I.pairs) :
    pr.1.size + pr.2.size ≤ size I := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun p => p.1.size + p.2.size) h)
  unfold size
  omega

theorem one_le_size (t : OTree ℕ) : 1 ≤ t.size := by
  cases t
  simp only [OTree.size]
  omega

theorem mem_elemList (I : Instance) (x : Elem) (h : valid I x = true) : x ∈ elemList I := by
  cases x with
  | node i s rv =>
    simp only [valid, nodeAt, treeOf] at h
    obtain ⟨pr, hpr, ht⟩ : ∃ pr, I.pairs[i]? = some pr ∧
        ((if s then pr.2 else pr.1).subtree? rv.reverse).isSome := by
      cases hp : I.pairs[i]? with
      | none => simp [hp] at h
      | some pr => exact ⟨pr, rfl, by simpa [hp] using h⟩
    have hz : (pr, i) ∈ I.pairs.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hpr
    have hs := size_le_of_mem I (List.mem_of_getElem? hpr)
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨(pr, i), hz, ?_⟩)
    cases s
    · have hm := mem_pathsE pr.1 (2 * instSize I + 1) (by simp only [instSize]; omega) _
        (by simpa using ht)
      exact List.mem_append_left _ (List.mem_map.mpr ⟨rv, by simpa using hm, rfl⟩)
    · have hm := mem_pathsE pr.2 (2 * instSize I + 1) (by simp only [instSize]; omega) _
        (by simpa using ht)
      exact List.mem_append_right _ (List.mem_map.mpr ⟨rv, by simpa using hm, rfl⟩)
  | pos k => simp_all [elemList, valid]
  | pair i => simp_all [elemList, valid]
  | mark k => simp_all [elemList, valid]

theorem length_elemList (I : Instance) : (elemList I).length ≤ 4 * (size I + 1) := by
  have hn : I.pairs.length ≤ (I.pairs.map fun p => p.1.size + p.2.size).sum := by
    have := List.length_le_sum_of_one_le (I.pairs.map fun p => p.1.size + p.2.size)
      (by
        intro x hx
        obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
        have := one_le_size p.1
        omega)
    simpa using this
  have hnodes : (I.pairs.zipIdx.flatMap fun x =>
      (pathsE x.1.1 (2 * instSize I + 1)).map (fun v => Elem.node x.2 false v) ++
        (pathsE x.1.2 (2 * instSize I + 1)).map (fun v => Elem.node x.2 true v)).length ≤
      (I.pairs.map fun p => p.1.size + p.2.size).sum := by
    rw [List.length_flatMap]
    have h1 : (I.pairs.zipIdx.map fun x =>
        ((pathsE x.1.1 (2 * instSize I + 1)).map (fun v => Elem.node x.2 false v) ++
          (pathsE x.1.2 (2 * instSize I + 1)).map (fun v => Elem.node x.2 true v)).length) =
        ((I.pairs.zipIdx.map Prod.fst).map fun p =>
          (pathsE p.1 (2 * instSize I + 1)).length + (pathsE p.2 (2 * instSize I + 1)).length) := by
      simp only [List.length_append, List.length_map, List.map_map]
      rfl
    rw [h1, List.zipIdx_map_fst]
    refine List.sum_le_sum fun p hp => ?_
    have hs := size_le_of_mem I hp
    exact Nat.add_le_add (length_pathsE _ _ (by simp only [instSize]; omega))
      (length_pathsE _ _ (by simp only [instSize]; omega))
  have hcap : cap I ≤ I.pairs.length := min_le_right _ _
  have hsize : (I.pairs.map fun p => p.1.size + p.2.size).sum ≤ size I := by
    simp [size]
  simp only [instSize] at hnodes
  simp only [elemList, instSize, List.length_append, List.length_map, List.length_range]
  omega

end Size

/-- The finite universe of the encoding of an instance. -/
instance (I : Instance) : Fintype (Univ I) :=
  Fintype.subtype ((elemList I).toFinset.filter fun x => valid I x = true) fun x => by
    simp only [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨mem_elemList I x h, h⟩⟩

/-- The encoding of instances: the universe `Univ I`, the relations `relBool I`, and
`Problem.size` as the size. -/
def encoding : Encoding L Instance where
  size := size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R x => relBool I R x
  card_le := Encoding.linear_bound (c := 4) fun I => by
    rw [Nat.card_eq_fintype_card]
    refine le_trans ?_ (length_elemList I)
    change Fintype.card (Univ I) ≤ _
    rw [Fintype.card_of_subtype ((elemList I).toFinset.filter fun x => valid I x = true)
      (fun x => by
        simp only [Finset.mem_filter, List.mem_toFinset]
        exact ⟨fun h => h.2, fun h => ⟨mem_elemList I x h, h⟩⟩)]
    exact le_trans (Finset.card_filter_le _ _) (List.toFinset_card_le _)
  le_card := Encoding.linear_bound (c := 1) fun I => by
    have := Nat.card_le_card_of_injective (β := Univ I) (fun k : Fin (size I) =>
        (⟨Elem.pos k.1, by simp [valid]⟩ : Univ I))
      (fun a b h => Fin.ext (by simpa using congrArg Subtype.val h))
    rw [Nat.card_fin] at this
    change size I ≤ 1 * (Nat.card (Univ I) + 1)
    omega

theorem encoding_size : encoding.size = Problem.size := rfl

/-! ### Faithfulness -/

section Trees

/-- Induction on trees, with a hypothesis for every child. -/
theorem otree_ind {P : OTree ℕ → Prop} (h : ∀ a cs, (∀ c ∈ cs, P c) → P (.node a cs)) :
    ∀ t, P t
  | .node a cs => h a cs fun c _ => otree_ind h c

/-- A tree, read as a tree pattern without variables. -/
def toPat : OTree ℕ → Pattern
  | .node a cs => .node (.sym a) (cs.map toPat)

theorem inst_toPat (β : Valuation) (t : OTree ℕ) : (toPat t).inst β = t := by
  induction t using otree_ind with
  | h a cs ih =>
    simp only [toPat, Pattern.inst, List.map_map]
    congr 1
    exact (List.map_congr_left (f := Pattern.inst β ∘ toPat) (g := id)
      (fun c hc => ih c hc)).trans (List.map_id cs)

theorem isTreePattern_toPat (t : OTree ℕ) : IsTreePattern (toPat t) := by
  induction t using otree_ind with
  | h a cs ih =>
    simp only [toPat]
    exact IsTreePattern.sym a _ fun c hc => by
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      exact ih c' hc'

theorem not_isVar_toPat (t : OTree ℕ) : ∀ l ∈ (toPat t).labels, ¬l.IsVar := by
  induction t using otree_ind with
  | h a cs ih =>
    intro l hl
    simp only [toPat, OTree.labels, List.mem_cons, List.mem_flatten, List.map_map,
      List.mem_map, Function.comp_apply] at hl
    rcases hl with rfl | ⟨_, ⟨c, hc, rfl⟩, hl⟩
    · exact id
    · exact ih c hc l hl

/-- The transformation rewriting the whole tree `t` into `t'`. -/
def wholeTransformation (t t' : OTree ℕ) : Transformation := ⟨toPat t, toPat t'⟩

theorem wholeTransformation_valid (t t' : OTree ℕ) : (wholeTransformation t t').IsValid :=
  ⟨isTreePattern_toPat t, isTreePattern_toPat t', fun l hl hv =>
    absurd hv (not_isVar_toPat t' l hl)⟩

theorem explains_whole (Γ : List Transformation) (t t' : OTree ℕ)
    (h : wholeTransformation t t' ∈ Γ) : Explains Γ Problem.s t t' := by
  let β : Valuation := ⟨fun _ => 0, fun _ => .node 0 []⟩
  refine ⟨1, le_refl _, t', ⟨_, h, [], β, β, ?_, ?_, ?_, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
    rfl⟩
  · simp [IsMatch, OTree.subtree?, wholeTransformation, inst_toPat]
  · simp [IsMatch, OTree.subtree?, wholeTransformation, inst_toPat]
  · simp [OTree.replaceAt, wholeTransformation, inst_toPat]

/-- Capping `r` at the number of pairs does not change the answer. -/
theorem isYes_iff_cap (I : Instance) :
    IsYes I ↔ ∃ Γ : List Transformation, Γ.length ≤ cap I ∧ (∀ ρ ∈ Γ, ρ.IsValid) ∧
      ∀ p ∈ I.pairs, Explains Γ Problem.s p.1 p.2 := by
  constructor
  · rintro ⟨Γ, hlen, hval, hex⟩
    by_cases hr : I.r ≤ I.pairs.length
    · exact ⟨Γ, by simp [cap, hr, hlen], hval, hex⟩
    · refine ⟨I.pairs.map fun p => wholeTransformation p.1 p.2, ?_, ?_, ?_⟩
      · simp only [List.length_map, cap]
        omega
      · intro ρ hρ
        obtain ⟨p, -, rfl⟩ := List.mem_map.mp hρ
        exact wholeTransformation_valid _ _
      · intro p hp
        exact explains_whole _ _ _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  · rintro ⟨Γ, hlen, hval, hex⟩
    exact ⟨Γ, le_trans hlen (min_le_left _ _), hval, hex⟩

end Trees

section Unique

variable {A : Type} [L.Structure A]

theorem reprList_iff : ∀ (l : List A) (cs : List (OTree ℕ)),
    ReprList l cs ↔ l.length = cs.length ∧
      ∀ (j : ℕ) (h1 : j < l.length) (h2 : j < cs.length), Repr l[j] cs[j]
  | [], [] => by simp [ReprList]
  | [], _ :: _ => by simp [ReprList]
  | _ :: _, [] => by simp [ReprList]
  | u :: l, c :: cs => by
    rw [ReprList, reprList_iff l cs]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨by simp [h2], fun j hj1 hj2 => ?_⟩
      cases j with
      | zero => simpa using h1
      | succ j => simpa using h3 j (by simpa using hj1) (by simpa using hj2)
    · rintro ⟨h1, h2⟩
      refine ⟨h2 0 (by simp) (by simp), by simpa using h1, fun j hj1 hj2 => ?_⟩
      exact h2 (j + 1) (by simpa using hj1) (by simpa using hj2)

theorem repr_node (u : A) (a : ℕ) (cs : List (OTree ℕ)) :
    Repr u (.node a cs) ↔ HasLabel u a ∧ ∃ l : List A, ChildList u l ∧ ReprList l cs := by
  rw [Repr]

theorem hasLabel_unique {u : A} {a a' : ℕ} (h : HasLabel u a) (h' : HasLabel u a') : a = a' :=
  Nat.eq_of_testBit_eq fun k => Bool.eq_iff_iff.mpr ((h k).trans (h' k).symm)

theorem childList_unique (hW : WFSib A) {u : A} {l l' : List A} (h : ChildList u l)
    (h' : ChildList u l') : l = l' := by
  have hirr : ∀ x : A, ¬Sib x x := fun x => (hW x x x).1
  have hnd : ∀ m : List A, m.Pairwise Sib → m.Nodup := fun m hm =>
    hm.imp fun {a b} hab heq => by subst heq; exact hirr a hab
  refine List.Perm.eq_of_pairwise (fun a b _ _ hab hba => ?_) h.2 h'.2 ?_
  · exact absurd ((hW a b a).2.1 hab hba) (hirr a)
  · exact (List.perm_ext_iff_of_nodup (hnd l h.2) (hnd l' h'.2)).mpr fun w =>
      (h.1 w).trans (h'.1 w).symm

theorem repr_unique (hW : WFSib A) (t : OTree ℕ) :
    ∀ (u : A) (t' : OTree ℕ), Repr u t → Repr u t' → t = t' := by
  induction t using otree_ind with
  | h a cs ih =>
    intro u t' ht ht'
    obtain ⟨a', cs'⟩ := t'
    rw [repr_node] at ht ht'
    obtain ⟨hl, l, hc, hr⟩ := ht
    obtain ⟨hl', l', hc', hr'⟩ := ht'
    obtain rfl := hasLabel_unique hl hl'
    obtain rfl := childList_unique hW hc hc'
    rw [reprList_iff] at hr hr'
    congr 1
    refine List.ext_getElem (hr.1.symm.trans hr'.1) fun j h1 h2 => ?_
    exact ih _ (List.getElem_mem h1) l[j] _ (hr.2 j (by omega) h1) (hr'.2 j (by omega) h2)

end Unique

section Encoded

variable {I : Instance}

@[simp] theorem rb_node (x : encoding.Univ I) :
    encoding.relBool I tpNode ![x] = isNodeB x.1 := rfl
@[simp] theorem rb_pos (x : encoding.Univ I) : encoding.relBool I tpPos ![x] = isPosB x.1 := rfl
@[simp] theorem rb_pair (x : encoding.Univ I) :
    encoding.relBool I tpPair ![x] = isPairB x.1 := rfl
@[simp] theorem rb_mark (x : encoding.Univ I) :
    encoding.relBool I tpMark ![x] = isMarkB x.1 := rfl
@[simp] theorem rb_anc (x y : encoding.Univ I) :
    encoding.relBool I tpAnc ![x, y] = ancB x.1 y.1 := rfl
@[simp] theorem rb_sib (x y : encoding.Univ I) :
    encoding.relBool I tpSib ![x, y] = sibB x.1 y.1 := rfl
@[simp] theorem rb_bit (x y : encoding.Univ I) :
    encoding.relBool I tpBit ![x, y] = bitB I x.1 y.1 := rfl
@[simp] theorem rb_posLt (x y : encoding.Univ I) :
    encoding.relBool I tpPosLt ![x, y] = posLtB x.1 y.1 := rfl
@[simp] theorem rb_fst (x y : encoding.Univ I) :
    encoding.relBool I tpFst ![x, y] = fstB x.1 y.1 := rfl
@[simp] theorem rb_snd (x y : encoding.Univ I) :
    encoding.relBool I tpSnd ![x, y] = sndB x.1 y.1 := rfl

/-- An element of the encoding of `I`. -/
def encElem (e : Elem) (h : valid I e = true) : encoding.Univ I := ⟨e, h⟩

@[simp] theorem encElem_val (e : Elem) (h : valid I e = true) : (encElem e h).1 = e := rfl

/-- Unfold the relations of an encoded structure to the encoder's computations. -/
syntax "enc_simp" (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| enc_simp $[$loc]?) => `(tactic| simp only [IsNode, IsPos, IsPair, IsMark, Anc, Sib,
    Bit, PosLt, Fst, Snd, Encoding.relMap_iff, rb_node, rb_pos, rb_pair, rb_mark, rb_anc, rb_sib,
    rb_bit, rb_posLt, rb_fst, rb_snd] $[$loc]?)

theorem enc_anc (x y : encoding.Univ I) : Anc x y ↔ ancB x.1 y.1 = true := Iff.rfl
theorem enc_sib (x y : encoding.Univ I) : Sib x y ↔ sibB x.1 y.1 = true := Iff.rfl

theorem ancB_iff (a b : Elem) : ancB a b = true ↔ ∃ i s rv rv', a = .node i s rv ∧
    b = .node i s rv' ∧ rv.length < rv'.length ∧ rv <:+ rv' := by
  constructor
  · intro h
    cases a <;> cases b <;> simp only [ancB, decide_eq_true_eq, Bool.false_eq_true] at h
    obtain ⟨rfl, rfl, h1, h2⟩ := h
    exact ⟨_, _, _, _, rfl, rfl, h1, h2⟩
  · rintro ⟨i, s, rv, rv', rfl, rfl, h1, h2⟩
    simp [ancB, h1, h2]

theorem sibB_iff (a b : Elem) : sibB a b = true ↔ ∃ i s p j k, a = .node i s (j :: p) ∧
    b = .node i s (k :: p) ∧ j < k := by
  constructor
  · intro h
    rcases a with ⟨i, s, _ | ⟨j, p⟩⟩ | _ | _ | _ <;>
      rcases b with ⟨i', s', _ | ⟨k, p'⟩⟩ | _ | _ | _ <;>
      simp only [sibB, decide_eq_true_eq, Bool.false_eq_true] at h
    obtain ⟨rfl, rfl, rfl, h⟩ := h
    exact ⟨_, _, _, _, _, rfl, rfl, h⟩
  · rintro ⟨i, s, p, j, k, rfl, rfl, h⟩
    simp [sibB, h]

theorem nodeAt_append (i : ℕ) (s : Bool) (t rv : List ℕ) :
    nodeAt I i s (t ++ rv) = (nodeAt I i s rv).bind (·.subtree? t.reverse) := by
  simp only [nodeAt, List.reverse_append, Option.bind_assoc, subtree?_append]

theorem nodeAt_suffix {i : ℕ} {s : Bool} {t rv : List ℕ} (h : (nodeAt I i s (t ++ rv)).isSome) :
    (nodeAt I i s rv).isSome := by
  rw [nodeAt_append] at h
  cases hn : nodeAt I i s rv with
  | none => simp [hn] at h
  | some _ => rfl

theorem nodeAt_cons (i : ℕ) (s : Bool) (j : ℕ) (rv : List ℕ) (a : ℕ) (cs : List (OTree ℕ))
    (h : nodeAt I i s rv = some (.node a cs)) : nodeAt I i s (j :: rv) = cs[j]? := by
  have := nodeAt_append (I := I) i s [j] rv
  simp only [List.singleton_append] at this
  rw [this, h]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, Option.bind_some,
    OTree.subtree?]
  cases cs[j]? <;> rfl

theorem enc_child (x y : encoding.Univ I) :
    Child x y ↔ ∃ i s rv j, x.1 = .node i s rv ∧ y.1 = .node i s (j :: rv) := by
  constructor
  · rintro ⟨hxy, hmid⟩
    rw [enc_anc, ancB_iff] at hxy
    obtain ⟨i, s, rv, rv', hx, hy, hlen, t, rfl⟩ := hxy
    rcases List.eq_nil_or_concat' t with rfl | ⟨t', j, rfl⟩
    · simp at hlen
    rcases t' with _ | ⟨b, t'⟩
    · exact ⟨i, s, rv, j, hx, by simpa using hy⟩
    · exfalso
      have hv : valid I (.node i s (j :: rv)) = true := by
        have := y.2
        rw [hy] at this
        exact nodeAt_suffix (t := b :: t') (by simpa [valid] using this)
      refine hmid ⟨.node i s (j :: rv), hv⟩ ⟨?_, ?_⟩
      · exact (ancB_iff _ _).mpr ⟨i, s, rv, j :: rv, hx, rfl, by simp, List.suffix_cons _ _⟩
      · exact (ancB_iff _ _).mpr ⟨i, s, j :: rv, _, rfl, hy, by simp, ⟨b :: t', by simp⟩⟩
  · rintro ⟨i, s, rv, j, hx, hy⟩
    refine ⟨?_, fun w ⟨h1, h2⟩ => ?_⟩
    · rw [enc_anc, ancB_iff]
      exact ⟨i, s, rv, j :: rv, hx, hy, by simp, List.suffix_cons _ _⟩
    · rw [enc_anc, ancB_iff] at h1 h2
      obtain ⟨_, _, _, _, hx', hw, hl1, -⟩ := h1
      obtain ⟨_, _, _, _, hw', hy', hl2, -⟩ := h2
      rw [hx] at hx'
      rw [hy] at hy'
      rw [hw] at hw'
      simp only [Elem.node.injEq] at hx' hy' hw'
      obtain ⟨-, -, rfl⟩ := hx'
      obtain ⟨-, -, rfl⟩ := hy'
      obtain ⟨-, -, rfl⟩ := hw'
      simp at hl2
      omega

theorem enc_wf : WF (encoding.Univ I) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    enc_simp
    obtain ⟨x, -⟩ := x
    cases x <;> simp [isNodeB, isPosB, isPairB, isMarkB]
  · intro x y
    enc_simp
    obtain ⟨x, -⟩ := x
    obtain ⟨y, -⟩ := y
    cases x <;> cases y <;> simp [isNodeB, isPosB, isPairB, ancB, sibB, bitB, posLtB, fstB, sndB]
  · intro x y z
    enc_simp
    obtain ⟨x, -⟩ := x
    obtain ⟨y, -⟩ := y
    obtain ⟨z, -⟩ := z
    refine ⟨?_, ?_, ?_⟩
    · cases x <;> simp [posLtB]
    · cases x <;> cases y <;> cases z <;> simp [posLtB]
      omega
    · intro hx hy
      rcases x with ⟨⟩ | k | ⟨⟩ | ⟨⟩ <;> rcases y with ⟨⟩ | k' | ⟨⟩ | ⟨⟩ <;>
        simp only [isPosB, Bool.false_eq_true] at hx hy
      rcases lt_trichotomy k k' with h | rfl | h
      · exact Or.inr (Or.inl (by simp [posLtB, h]))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (by simp [posLtB, h]))
  · intro x y z
    refine ⟨?_, ?_, ?_⟩
    · rw [enc_anc, ancB_iff]
      rintro ⟨_, _, _, _, h1, h2, h3, -⟩
      rw [h1] at h2
      simp only [Elem.node.injEq] at h2
      obtain ⟨-, -, rfl⟩ := h2
      omega
    · simp only [enc_anc, ancB_iff]
      rintro ⟨i, s, rv, rv', h1, h2, h3, h4⟩ ⟨_, _, _, rv'', h5, h6, h7, h8⟩
      rw [h2] at h5
      simp only [Elem.node.injEq] at h5
      obtain ⟨rfl, rfl, rfl⟩ := h5
      exact ⟨i, s, rv, rv'', h1, h6, by omega, h4.trans h8⟩
    · simp only [enc_anc, ancB_iff]
      rintro ⟨i, s, rv, rv', h1, h2, h3, h4⟩ ⟨_, _, rv₂, _, h5, h6, h7, h8⟩
      rw [h2] at h6
      simp only [Elem.node.injEq] at h6
      obtain ⟨rfl, rfl, rfl⟩ := h6
      rcases List.suffix_or_suffix_of_suffix h4 h8 with h | h
      · rcases Nat.lt_or_ge rv.length rv₂.length with hl | hl
        · exact Or.inr (Or.inl ⟨i, s, rv, rv₂, h1, h5, hl, h⟩)
        · left
          apply Subtype.ext
          rw [h1, h5, h.eq_of_length (le_antisymm h.length_le hl)]
      · rcases Nat.lt_or_ge rv₂.length rv.length with hl | hl
        · exact Or.inr (Or.inr ⟨i, s, rv₂, rv, h5, h1, hl, h⟩)
        · left
          apply Subtype.ext
          rw [h1, h5, h.eq_of_length (le_antisymm h.length_le hl)]
  · intro x y z
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [enc_sib, sibB_iff]
      rintro ⟨_, _, _, _, _, h1, h2, h3⟩
      rw [h1] at h2
      simp only [Elem.node.injEq, List.cons.injEq] at h2
      omega
    · simp only [enc_sib, sibB_iff]
      rintro ⟨i, s, p, j, k, h1, h2, h3⟩ ⟨_, _, _, _, l, h5, h6, h7⟩
      rw [h2] at h5
      simp only [Elem.node.injEq, List.cons.injEq] at h5
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h5
      exact ⟨i, s, p, j, l, h1, h6, by omega⟩
    · simp only [enc_sib, sibB_iff]
      rintro ⟨i, s, p, j, k, h1, h2, h3⟩
      have hv : valid I (.node i s p) = true := by
        have := x.2
        rw [h1] at this
        exact nodeAt_suffix (t := [j]) (by simpa [valid] using this)
      refine ⟨⟨.node i s p, hv⟩, ?_, ?_⟩
      · exact (enc_child _ _).mpr ⟨i, s, p, j, rfl, h1⟩
      · exact (enc_child _ _).mpr ⟨i, s, p, k, rfl, h2⟩
    · simp only [enc_child, enc_sib, sibB_iff]
      rintro ⟨i, s, rv, j, h1, h2⟩ ⟨_, _, _, k, h3, h4⟩
      rw [h1] at h3
      simp only [Elem.node.injEq] at h3
      obtain ⟨rfl, rfl, rfl⟩ := h3
      rcases lt_trichotomy j k with h | rfl | h
      · exact Or.inr (Or.inl ⟨i, s, rv, j, k, h2, h4, h⟩)
      · exact Or.inl (Subtype.ext (h2.trans h4.symm))
      · exact Or.inr (Or.inr ⟨i, s, rv, k, j, h4, h2, h⟩)
  · intro p hpair
    enc_simp at hpair ⊢
    obtain ⟨p, hp⟩ := p
    cases p with
    | pair i =>
      have hi : i < I.pairs.length := by simpa [valid] using hp
      have hv : ∀ s, valid I (.node i s []) = true := fun s => by
        simp [valid, nodeAt, treeOf, OTree.subtree?, hi]
      refine ⟨⟨⟨.node i false [], hv false⟩, by simp [fstB], ?_⟩,
        ⟨⟨.node i true [], hv true⟩, by simp [sndB], ?_⟩⟩
      · intro u h
        obtain ⟨u, hu⟩ := u
        apply Subtype.ext
        cases u <;> simp_all [fstB]
      · intro u h
        obtain ⟨u, hu⟩ := u
        apply Subtype.ext
        cases u <;> simp_all [sndB]
    | _ => simp [isPairB] at hpair
  · intro p u
    enc_simp
    obtain ⟨p, -⟩ := p
    obtain ⟨u, -⟩ := u
    refine ⟨?_, ?_⟩ <;>
    · intro h z hz
      rw [ancB_iff] at hz
      obtain ⟨_, _, _, _, -, hu, hl, -⟩ := hz
      cases p <;> cases u <;> simp_all [fstB, sndB]
  · intro u
    enc_simp
    intro hnode hroot
    obtain ⟨u, hu⟩ := u
    cases u with
    | node i s rv =>
      cases rv with
      | nil =>
        have hi : i < I.pairs.length := by
          by_contra hcon
          simp [valid, nodeAt, treeOf, hcon] at hu
        refine ⟨⟨.pair i, by simp [valid, hi]⟩, ?_⟩
        cases s <;> simp [fstB, sndB]
      | cons j rv =>
        exfalso
        have hv : valid I (.node i s rv) = true :=
          nodeAt_suffix (t := [j]) (by simpa [valid] using hu)
        exact hroot ⟨.node i s rv, hv⟩
          ((ancB_iff _ _).mpr ⟨i, s, rv, j :: rv, rfl, rfl, by simp, List.suffix_cons _ _⟩)
    | _ => simp [isNodeB] at hnode
  · intro p q u
    enc_simp
    obtain ⟨p, -⟩ := p
    obtain ⟨q, -⟩ := q
    obtain ⟨u, -⟩ := u
    refine ⟨?_, ?_, ?_⟩
    · intro h1 h2
      apply Subtype.ext
      cases p <;> cases q <;> cases u <;> simp_all [fstB]
    · intro h1 h2
      apply Subtype.ext
      cases p <;> cases q <;> cases u <;> simp_all [sndB]
    · rintro ⟨h1, h2⟩
      cases p <;> cases q <;> cases u <;> simp_all [fstB, sndB]

theorem subtree_size : ∀ (t : OTree ℕ) (p : List ℕ) (t' : OTree ℕ),
    t.subtree? p = some t' → t'.size ≤ t.size
  | t, [], t', h => by
    simp only [OTree.subtree?, Option.some.injEq] at h
    rw [h]
  | .node a cs, j :: p, t', h => by
    simp only [OTree.subtree?] at h
    cases hc : cs[j]? with
    | none => simp [hc] at h
    | some c =>
      rw [hc, Option.bind_some] at h
      have h1 := subtree_size c p t' h
      have h2 : c.size ≤ (cs.map OTree.size).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨c, List.mem_of_getElem? hc, rfl⟩)
      simp only [OTree.size]
      omega

theorem nodeAt_size {i : ℕ} {s : Bool} {rv : List ℕ} {T : OTree ℕ}
    (h : nodeAt I i s rv = some T) : T.size ≤ size I := by
  simp only [nodeAt, treeOf] at h
  cases hp : I.pairs[i]? with
  | none => simp [hp] at h
  | some pr =>
    rw [hp, Option.map_some, Option.bind_some] at h
    have h1 := subtree_size _ _ _ h
    have h2 : pr.1.size + pr.2.size ≤ (I.pairs.map fun p => p.1.size + p.2.size).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨pr, List.mem_of_getElem? hp, rfl⟩)
    have h3 : (I.pairs.map fun p => p.1.size + p.2.size).sum ≤ size I := by simp [size]
    split at h1 <;> omega

theorem lt_size_of_testBit {a k : ℕ} (h : a.testBit k = true) : k < a.size := by
  by_contra hk
  have : a < 2 ^ k := lt_of_lt_of_le (Nat.lt_size_self a)
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [Nat.testBit_lt_two_pow this] at h
  exact Bool.false_ne_true h

theorem enc_rank (k : ℕ) (h : valid I (.pos k) = true) :
    rank (encElem (.pos k) h) = k := by
  have hk : k < size I := by simpa [valid] using h
  have hv : ∀ j : Fin k, valid I (.pos j.1) = true := fun j => by
    simp only [valid, instSize, decide_eq_true_eq]
    omega
  let f : Fin k → {q' : encoding.Univ I // PosLt q' (encElem (.pos k) h)} := fun j =>
    ⟨encElem (.pos j.1) (hv j), by enc_simp; simp [posLtB]⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      have := congrArg (fun x => x.1.1) hab
      simp only [f, encElem_val, Elem.pos.injEq] at this
      exact Fin.ext this
    · rintro ⟨q, hlt⟩
      enc_simp at hlt
      obtain ⟨q, hq⟩ := q
      cases q with
      | pos j =>
        have hj : j < k := by simpa [posLtB] using hlt
        exact ⟨⟨j, hj⟩, rfl⟩
      | _ => simp [posLtB] at hlt
  unfold rank
  exact (Nat.card_eq_of_bijective f hf).symm.trans (Nat.card_fin k)

theorem enc_hasLabel {i : ℕ} {s : Bool} {rv : List ℕ} {a : ℕ} {cs : List (OTree ℕ)}
    (x : encoding.Univ I) (hx : x.1 = .node i s rv) (hn : nodeAt I i s rv = some (.node a cs)) :
    HasLabel x a := by
  have hlab : labelAt I i s rv = a := by simp [labelAt, hn, rootLabel]
  intro k
  constructor
  · intro hb
    have hk : k < size I := by
      have h1 := lt_size_of_testBit hb
      have h2 := nodeAt_size hn
      simp only [OTree.size] at h2
      omega
    have hv : valid I (.pos k) = true := by simpa [valid] using hk
    refine ⟨encElem (.pos k) hv, ?_, enc_rank k hv⟩
    enc_simp
    simp [hx, bitB, hlab, hb]
  · rintro ⟨q, hb, hr⟩
    enc_simp at hb
    rw [hx] at hb
    obtain ⟨q, hq⟩ := q
    cases q with
    | pos j =>
      have : rank (encElem (I := I) (.pos j) hq) = j := enc_rank j hq
      change rank (encElem (I := I) (.pos j) hq) = k at hr
      rw [this] at hr
      subst hr
      simpa [bitB, hlab] using hb
    | _ => simp [bitB] at hb

theorem enc_repr (T : OTree ℕ) : ∀ (x : encoding.Univ I) (i : ℕ) (s : Bool) (rv : List ℕ),
    x.1 = .node i s rv → nodeAt I i s rv = some T → Repr x T := by
  induction T using otree_ind with
  | h a cs ih =>
    intro x i s rv hx hn
    have hc : ∀ j : ℕ, nodeAt I i s (j :: rv) = cs[j]? := fun j => nodeAt_cons i s j rv a cs hn
    have hv : ∀ j : Fin cs.length, valid I (.node i s (j.1 :: rv)) = true := fun j => by
      simp [valid, hc]
    let l : List (encoding.Univ I) :=
      (List.finRange cs.length).map fun j => encElem (.node i s (j.1 :: rv)) (hv j)
    rw [repr_node]
    refine ⟨enc_hasLabel x hx hn, l, ⟨fun w => ?_, ?_⟩, ?_⟩
    · rw [enc_child]
      constructor
      · intro hw
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hw
        exact ⟨i, s, rv, j.1, hx, rfl⟩
      · rintro ⟨i', s', rv', j, hx', hw⟩
        rw [hx] at hx'
        simp only [Elem.node.injEq] at hx'
        obtain ⟨rfl, rfl, rfl⟩ := hx'
        have hj : j < cs.length := by
          have := w.2
          rw [hw] at this
          simp only [valid, hc] at this
          by_contra hcon
          simp [hcon] at this
        exact List.mem_map.mpr ⟨⟨j, hj⟩, List.mem_finRange _, Subtype.ext hw.symm⟩
    · rw [List.pairwise_map]
      refine (List.pairwise_lt_finRange cs.length).imp fun {j k} hjk => ?_
      enc_simp
      simpa [sibB] using hjk
    · rw [reprList_iff]
      refine ⟨by simp [l], fun j h1 h2 => ?_⟩
      refine ih cs[j] (List.getElem_mem h2) _ i s (j :: rv) (by simp [l]) ?_
      rw [hc, List.getElem?_eq_getElem h2]

theorem enc_markCount : Nat.card {x : encoding.Univ I // IsMark x} = cap I := by
  let f : Fin (cap I) → {x : encoding.Univ I // IsMark x} := fun j =>
    ⟨encElem (.mark j.1) (by simp [valid]), by enc_simp; simp [isMarkB]⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      have := congrArg (fun x => x.1.1) hab
      simp only [f, encElem_val, Elem.mark.injEq] at this
      exact Fin.ext this
    · rintro ⟨q, hm⟩
      enc_simp at hm
      obtain ⟨q, hq⟩ := q
      cases q with
      | mark j =>
        have hj : j < cap I := by simpa [valid] using hq
        exact ⟨⟨j, hj⟩, rfl⟩
      | _ => simp [isMarkB] at hm
  exact (Nat.card_eq_of_bijective f hf).symm.trans (Nat.card_fin _)

theorem nodeAt_root {i : ℕ} (hi : i < I.pairs.length) (s : Bool) :
    nodeAt I i s [] = some (if s then I.pairs[i].2 else I.pairs[i].1) := by
  simp [nodeAt, treeOf, OTree.subtree?, List.getElem?_eq_getElem hi]

theorem holds_enc : Holds (encoding.Univ I) ↔ IsYes I := by
  have hW : WFSib (encoding.Univ I) := enc_wf.2.2.2.2.1
  rw [isYes_iff_cap]
  unfold Holds
  rw [enc_markCount]
  refine exists_congr fun Γ => and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h p hp => ?_, ?_⟩)
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    have hv : ∀ s, valid I (.node i s []) = true := fun s => by
      simp [valid, nodeAt_root hi]
    obtain ⟨t, t', ht, ht', hx⟩ := h (encElem (.pair i) (by simp [valid, hi]))
      (encElem (.node i false []) (hv false)) (encElem (.node i true []) (hv true))
      (by enc_simp; simp [fstB]) (by enc_simp; simp [sndB])
    have e1 := repr_unique hW t _ _ ht (enc_repr _ _ i false [] rfl (nodeAt_root hi false))
    have e2 := repr_unique hW t' _ _ ht' (enc_repr _ _ i true [] rfl (nodeAt_root hi true))
    simp only [Bool.false_eq_true, ite_false, ite_true] at e1 e2
    rw [← e1, ← e2]
    exact hx
  · intro h p u w hu hw
    enc_simp at hu hw
    obtain ⟨p, hp⟩ := p
    obtain ⟨u, hu'⟩ := u
    obtain ⟨w, hw'⟩ := w
    cases p with
    | pair i =>
      have hi : i < I.pairs.length := by simpa [valid] using hp
      cases u with
      | node i₁ s₁ rv₁ =>
        cases w with
        | node i₂ s₂ rv₂ =>
          simp only [fstB, sndB, decide_eq_true_eq] at hu hw
          obtain ⟨rfl, rfl, rfl⟩ := hu
          obtain ⟨rfl, rfl, rfl⟩ := hw
          refine ⟨I.pairs[i₂].1, I.pairs[i₂].2, enc_repr _ _ i₂ false [] rfl ?_,
            enc_repr _ _ i₂ true [] rfl ?_, h _ (List.getElem_mem hi)⟩
          · simpa using nodeAt_root hi false
          · simpa using nodeAt_root hi true
        | _ => simp [sndB] at hw
      | _ => simp [fstB] at hu
    | _ => simp [fstB] at hu

end Encoded

/-- The encoding is faithful: an instance is a yes-instance exactly when its encoding is
well-formed and satisfies `problem`. -/
theorem faithful : encoding.Faithful IsYes (wellFormed ⊓ problem) := fun _ =>
  holds_enc.symm.trans ⟨fun h => ⟨(wellFormed_iff _).mpr enc_wf, h⟩, fun h => h.2⟩

/-! ### Decoding -/

section Bits

/-- The number whose bit `k` is set exactly when `k < N` and `P k`. -/
def bitsOf (P : ℕ → Prop) [DecidablePred P] (N : ℕ) : ℕ :=
  ∑ k ∈ Finset.range N, if P k then 2 ^ k else 0

theorem bitsOf_lt (P : ℕ → Prop) [DecidablePred P] (N : ℕ) : bitsOf P N < 2 ^ N := by
  induction N with
  | zero => simp [bitsOf]
  | succ N ih =>
    simp only [bitsOf, Finset.sum_range_succ] at ih ⊢
    split <;> rw [pow_succ] <;> omega

theorem testBit_bitsOf (P : ℕ → Prop) [DecidablePred P] (N j : ℕ) :
    (bitsOf P N).testBit j = true ↔ j < N ∧ P j := by
  induction N with
  | zero => simp [bitsOf]
  | succ N ih =>
    have hlt := bitsOf_lt P N
    have hsucc : bitsOf P (N + 1) = bitsOf P N + if P N then 2 ^ N else 0 := by
      simp [bitsOf, Finset.sum_range_succ]
    rw [hsucc]
    rcases lt_trichotomy j N with h | rfl | h
    · split
      · rw [add_comm, Nat.testBit_two_pow_add_gt h, ih]
        constructor
        · exact fun ⟨_, hp⟩ => ⟨by omega, hp⟩
        · exact fun ⟨_, hp⟩ => ⟨h, hp⟩
      · rw [add_zero, ih]
        constructor
        · exact fun ⟨_, hp⟩ => ⟨by omega, hp⟩
        · exact fun ⟨_, hp⟩ => ⟨h, hp⟩
    · split
      · rename_i hp
        rw [add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
        simp [hp]
      · rename_i hp
        rw [add_zero, Nat.testBit_lt_two_pow hlt]
        simp [hp]
    · have hb : bitsOf P N + (if P N then 2 ^ N else 0) < 2 ^ j := by
        have : 2 ^ (N + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) h
        split <;> rw [pow_succ] at this <;> omega
      rw [Nat.testBit_lt_two_pow hb]
      constructor
      · intro h'
        exact absurd h' Bool.false_ne_true
      · rintro ⟨h', -⟩
        omega

end Bits

section Decoder

variable (S : FinPresentation L)

instance decRelMap {n : ℕ} (R : L.Relations n) (x : Fin n → Fin S.card) :
    Decidable (RelMap R x) :=
  decidable_of_iff _ (S.relMap_iff R x).symm

instance decSorts : Decidable (WFSorts (Fin S.card)) := by unfold WFSorts; infer_instance
instance decTypes : Decidable (WFTypes (Fin S.card)) := by unfold WFTypes; infer_instance
instance decPosOrder : Decidable (WFPosOrder (Fin S.card)) := by
  unfold WFPosOrder; infer_instance
instance decForest : Decidable (WFForest (Fin S.card)) := by unfold WFForest; infer_instance
set_option synthInstance.maxSize 1024 in
instance decSib : Decidable (WFSib (Fin S.card)) := by unfold WFSib; infer_instance
instance decPairs : Decidable (WFPairs (Fin S.card)) := by unfold WFPairs; infer_instance
instance decRoots : Decidable (WFRoots (Fin S.card)) := by unfold WFRoots; infer_instance
instance decCover : Decidable (WFCover (Fin S.card)) := by unfold WFCover; infer_instance
instance decRoles : Decidable (WFRoles (Fin S.card)) := by unfold WFRoles; infer_instance
instance decWF : Decidable (WF (Fin S.card)) := by unfold WF; infer_instance

/-- The rank of a bit position of a presented structure. -/
def rankD (q : Fin S.card) : ℕ := (Finset.univ.filter fun q' => PosLt q' q).card

/-- The label of a node of a presented structure, read from its bits. -/
def labelD (u : Fin S.card) : ℕ :=
  bitsOf (fun k => ∃ q, Bit u q ∧ rankD S q = k) (S.card + 1)

/-- The number of left siblings of a child `w` of `u`. -/
def keyD (u w : Fin S.card) : ℕ := (Finset.univ.filter fun w' => Child u w' ∧ Sib w' w).card

/-- The children of `u`, from left to right. -/
def childrenD (u : Fin S.card) : List (Fin S.card) :=
  ((List.finRange S.card).filter fun w => decide (Child u w)).mergeSort
    fun a b => decide (keyD S u a ≤ keyD S u b)

open Coding in
/-- The tree rooted at `u`, computed on a budget: each node of the tree takes one call. -/
def readTreeB : Fin S.card → Budget (OTree ℕ) :=
  Budget.fix fun rec u => do
    let cs ← (childrenD S u).mapM rec
    pure (.node (labelD S u) cs)

/-- The tree rooted at `u`, computed with the budget `S.card` (a single node when the budget
does not suffice). -/
def readTree (u : Fin S.card) : OTree ℕ :=
  (Coding.Budget.run (readTreeB S u) S.card).getD (.node (labelD S u) [])

/-- The example pairs of a presented structure: for each pair, the trees rooted at its source
and target roots. -/
def pairsD : List (OTree ℕ × OTree ℕ) :=
  ((List.finRange S.card).filter fun p => decide (IsPair p)).filterMap fun p =>
    match (List.finRange S.card).find? (fun u => decide (Fst p u)),
      (List.finRange S.card).find? (fun w => decide (Snd p w)) with
    | some u, some w => some (readTree S u, readTree S w)
    | _, _ => none

/-- The decoder: on a well-formed presented structure, the pairs of trees it represents and
the number of marked elements as the bound `r`; `none` otherwise. -/
def decode : Option Instance :=
  if WF (Fin S.card) then
    some ⟨pairsD S, (Finset.univ.filter fun x : Fin S.card => IsMark x).card⟩
  else none

end Decoder

section DecoderProofs

variable {S : FinPresentation L}

theorem rank_eq_rankD (q : Fin S.card) : rank q = rankD S q := by
  unfold rank rankD
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem rankD_le (q : Fin S.card) : rankD S q ≤ S.card := by
  unfold rankD
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem hasLabel_labelD (u : Fin S.card) : HasLabel u (labelD S u) := by
  intro k
  unfold labelD
  rw [testBit_bitsOf]
  simp only [rank_eq_rankD]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    obtain ⟨q, -, rfl⟩ := h
    have := rankD_le q
    omega

variable (hW : WF (Fin S.card))
include hW

theorem keyD_lt {u a b : Fin S.card} (ha : Child u a) (hab : Sib a b) :
    keyD S u a < keyD S u b := by
  unfold keyD
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨a, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ha, hab⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      exact fun _ => (hW.2.2.2.2.1 a a a).1
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact ⟨hw.1, (hW.2.2.2.2.1 w a b).2.1 hw.2 hab⟩

theorem childList_childrenD (u : Fin S.card) : ChildList u (childrenD S u) := by
  have hperm := List.mergeSort_perm ((List.finRange S.card).filter fun w => decide (Child u w))
    fun a b => decide (keyD S u a ≤ keyD S u b)
  have hmem : ∀ w, w ∈ childrenD S u ↔ Child u w := fun w => by
    rw [childrenD, hperm.mem_iff, List.mem_filter]
    simp only [List.mem_finRange, true_and, decide_eq_true_eq]
  refine ⟨hmem, ?_⟩
  have h1 := List.pairwise_mergeSort (le := fun a b => decide (keyD S u a ≤ keyD S u b))
    (fun a b c => by simp only [decide_eq_true_eq]; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    ((List.finRange S.card).filter fun w => decide (Child u w))
  have hnd : (childrenD S u).Nodup :=
    hperm.nodup_iff.mpr ((List.nodup_finRange _).filter _)
  refine (h1.and hnd).imp_of_mem fun {a b} ha hb hab => ?_
  obtain ⟨hle, hne⟩ := hab
  rcases (hW.2.2.2.2.1 a b u).2.2.2 ((hmem a).mp ha) ((hmem b).mp hb) with h | h | h
  · exact absurd h hne
  · exact h
  · have := keyD_lt hW ((hmem b).mp hb) h
    simp only [decide_eq_true_eq] at hle
    omega

omit hW in
/-- `List.mapM` on a budget: when each call on an element `a` succeeds with a budget of at
least `c a`, spending at most `c a`, the calls on the whole list succeed with a budget of at
least the sum, spending at most the sum. -/
theorem mapM_raw {α β : Type} (f : α → Coding.Budget β) (P : α → β → Prop) (c : α → ℕ) :
    ∀ (l : List α) (n : ℕ), (∀ a ∈ l, ∀ n, c a ≤ n → ∃ b m, (f a).raw n = some (b, m) ∧
      n - c a ≤ m ∧ P a b) → (l.map c).sum ≤ n →
      ∃ bs m, (l.mapM f).raw n = some (bs, m) ∧ n - (l.map c).sum ≤ m ∧ List.Forall₂ P l bs
  | [], n, _, _ => ⟨[], n, by simp [List.mapM_nil], by simp, List.Forall₂.nil⟩
  | a :: l, n, hf, hn => by
    simp only [List.map_cons, List.sum_cons] at hn ⊢
    obtain ⟨b, m, hb, hm, hP⟩ := hf a (by simp) n (by omega)
    obtain ⟨bs, m', hbs, hm', hP'⟩ := mapM_raw f P c l m (fun a' ha' => hf a' (by simp [ha']))
      (by omega)
    refine ⟨b :: bs, m', ?_, by omega, List.Forall₂.cons hP hP'⟩
    rw [List.mapM_cons]
    simp only [Coding.Budget.raw_bind, hb, hbs, Coding.Budget.raw_pure]

/-- The node `u` and its descendants. -/
def subD (u : Fin S.card) : Finset (Fin S.card) := Finset.univ.filter fun z => z = u ∨ Anc u z

omit hW in
theorem one_le_subD (u : Fin S.card) : 1 ≤ (subD u).card :=
  Finset.card_pos.mpr ⟨u, by simp [subD]⟩

omit hW in
theorem subD_le_card (u : Fin S.card) : (subD u).card ≤ S.card :=
  (Finset.card_le_univ _).trans (by simp)

omit hW in
theorem nodup_childrenD (u : Fin S.card) : (childrenD S u).Nodup :=
  (List.mergeSort_perm ((List.finRange S.card).filter fun w => decide (Child u w))
    fun a b => decide (keyD S u a ≤ keyD S u b)).nodup_iff.mpr ((List.nodup_finRange _).filter _)

theorem sum_subD_lt (u : Fin S.card) :
    ((childrenD S u).map fun c => (subD c).card).sum + 1 ≤ (subD u).card := by
  have hF := hW.2.2.2.1
  have hch : ∀ c ∈ (childrenD S u), Child u c := fun c hc =>
    ((childList_childrenD hW u).1 c).mp hc
  rw [← List.sum_toFinset _ (nodup_childrenD u), ← Finset.card_biUnion]
  · apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨u, by simp [subD], ?_⟩
      simp only [Finset.mem_biUnion, List.mem_toFinset, subD, Finset.mem_filter,
        Finset.mem_univ, true_and, not_exists, not_and]
      intro c hc h
      have hc' := (hch c hc).1
      rcases h with h | h
      · subst h; exact (hF u u u).1 hc'
      · exact (hF u u u).1 ((hF u c u).2.1 hc' h)
    · intro z hz
      simp only [Finset.mem_biUnion, List.mem_toFinset, subD, Finset.mem_filter,
        Finset.mem_univ, true_and] at hz ⊢
      obtain ⟨c, hc, h⟩ := hz
      have hc' := (hch c hc).1
      rcases h with h | h
      · subst h; exact Or.inr hc'
      · exact Or.inr ((hF u c z).2.1 hc' h)
  · intro c hc c' hc' hne
    simp only [List.coe_toFinset, Set.mem_ofPred_eq] at hc hc'
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz hz'
    simp only [subD, Finset.mem_filter, Finset.mem_univ, true_and] at hz hz'
    have h1 := hch c hc
    have h2 := hch c' hc'
    have no1 : ¬Anc c c' := fun h => h2.2 c ⟨h1.1, h⟩
    have no2 : ¬Anc c' c := fun h => h1.2 c' ⟨h2.1, h⟩
    rcases hz with rfl | hz <;> rcases hz' with rfl | hz'
    · exact hne rfl
    · exact no2 hz'
    · exact no1 hz
    · rcases (hF c c' z).2.2 hz hz' with h | h | h
      · exact hne h
      · exact no1 h
      · exact no2 h

theorem readTreeAux : ∀ (k : ℕ) (u : Fin S.card) (n : ℕ), (subD u).card ≤ k →
    (subD u).card ≤ n → ∃ t m, (Coding.Budget.fixAux (fun rec u => do
      let cs ← (childrenD S u).mapM rec
      pure (.node (labelD S u) cs)) k u).raw n = some (t, m) ∧ n - (subD u).card ≤ m ∧
      Repr u t := by
  intro k
  induction k with
  | zero => intro u _ h _; have := one_le_subD u; omega
  | succ k ih =>
    intro u n hk hn
    have h1 := one_le_subD u
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Coding.Budget.raw_fixAux_succ]
    have hsum := sum_subD_lt hW u
    obtain ⟨cs, m, hcs, hm, hP⟩ := mapM_raw _ (fun c t => Repr c t) (fun c => (subD c).card)
      (childrenD S u) n (fun c hc n' hn' => ih c n' (by
        have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun c => (subD c).card) hc)
        omega) hn') (by omega)
    refine ⟨.node (labelD S u) cs, m, ?_, by omega, ?_⟩
    · simp only [Coding.Budget.raw_bind, hcs, Coding.Budget.raw_pure]
    · rw [repr_node]
      refine ⟨hasLabel_labelD u, childrenD S u, childList_childrenD hW u, ?_⟩
      clear hcs
      generalize childrenD S u = l at hP ⊢
      induction hP with
      | nil => trivial
      | cons h _ ih' => exact ⟨h, ih'⟩

theorem repr_readTree (u : Fin S.card) : Repr u (readTree S u) := by
  obtain ⟨t, m, ht, -, hr⟩ := readTreeAux hW S.card u S.card (subD_le_card u)
    (subD_le_card u)
  unfold readTree readTreeB Coding.Budget.run
  rw [Coding.Budget.raw_fix, ht]
  exact hr

omit hW in
theorem find?_eq {P : Fin S.card → Fin S.card → Prop} [∀ a b, Decidable (P a b)] {p u : Fin S.card}
    (hu : P p u) (huniq : ∀ u', P p u' → u' = u) :
    (List.finRange S.card).find? (fun v => decide (P p v)) = some u := by
  cases h : (List.finRange S.card).find? (fun v => decide (P p v)) with
  | none =>
    have := List.find?_eq_none.mp h u (List.mem_finRange u)
    simp [hu] at this
  | some u' =>
    have := List.find?_some h
    simp only [decide_eq_true_eq] at this
    rw [huniq u' this]

theorem mem_pairsD (q : OTree ℕ × OTree ℕ) : q ∈ pairsD S ↔
    ∃ p u w, Fst p u ∧ Snd p w ∧ q = (readTree S u, readTree S w) := by
  unfold pairsD
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨p, -, hq⟩
    split at hq
    · rename_i u w hu hw
      have h1 := List.find?_some hu
      have h2 := List.find?_some hw
      simp only [decide_eq_true_eq] at h1 h2
      exact ⟨p, u, w, h1, h2, (Option.some.inj hq).symm⟩
    · exact absurd hq (by simp)
  · rintro ⟨p, u, w, hu, hw, rfl⟩
    have hp : IsPair p := ((hW.2.1 p u).2.2.2.2.1 hu).1
    obtain ⟨⟨u₀, hu₀, hu₀'⟩, ⟨w₀, hw₀, hw₀'⟩⟩ := hW.2.2.2.2.2.1 p hp
    have e1 := hu₀' u hu
    have e2 := hw₀' w hw
    subst e1 e2
    refine ⟨p, List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using hp⟩, ?_⟩
    rw [find?_eq (P := Fst) hu hu₀', find?_eq (P := Snd) hw hw₀']

end DecoderProofs

theorem decode_sound (S : FinPresentation L) (I : Instance) (hI : I ∈ decode S) :
    IsYes I ↔ problem (Fin S.card) := by
  unfold decode at hI
  split at hI
  · rename_i hW
    rw [Option.mem_def, Option.some.injEq] at hI
    subst hI
    change _ ↔ Holds (Fin S.card)
    unfold IsYes Holds
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine exists_congr fun Γ => and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h p u w hu hw => ?_,
      fun h q hq => ?_⟩)
    · exact ⟨_, _, repr_readTree hW u,
        repr_readTree hW w,
        h _ ((mem_pairsD hW _).mpr ⟨p, u, w, hu, hw, rfl⟩)⟩
    · obtain ⟨p, u, w, hu, hw, rfl⟩ := (mem_pairsD hW q).mp hq
      obtain ⟨t, t', ht, ht', hx⟩ := h p u w hu hw
      rw [repr_unique hW.2.2.2.2.1 t u _ ht (repr_readTree hW u),
        repr_unique hW.2.2.2.2.1 t' w _ ht' (repr_readTree hW w)] at hx
      exact hx
  · exact absurd hI (by simp)

theorem decode_total (S : FinPresentation L) (_ : 0 < S.card) (hW : wellFormed (Fin S.card)) :
    (decode S).isSome := by
  unfold decode
  split
  · rfl
  · rename_i h
    exact absurd ((wellFormed_iff _).mp hW) h

/-- The decoding of well-formed structures into instances. -/
def decoding : Decoding L wellFormed IsYes problem where
  dec := decode
  sound := decode_sound
  total := decode_total

end Spec

/-- Theorem 4, item 1: LearningTreeTransformations with `s = 1` is NP-complete, on the
well-formed structures. -/
def MainStatement : Prop := DescriptiveComplexity.NP.Complete (Spec.wellFormed ⊓ Spec.problem)
