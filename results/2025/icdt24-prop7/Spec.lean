import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Hierarchy
import Coding

/-!
# LearningTreeTransformations (`s = 3`, `r = 2`, binary examples) on finite structures

The problem of `Problem.lean` as a decision problem of the library, with a faithful,
size-honest encoding of its instances, a first-order well-formedness condition, and a
computable decoding of well-formed structures.

An instance (a list of pairs of `ℕ`-labelled ordered trees) is encoded as a structure with
three sorts of elements:

* one *pair* element per example pair;
* one *node* element per node of each of the two trees of a pair; the root of the source
  tree (resp. target tree) of a pair is linked to the pair by `src` (resp. `tgt`), the tree
  shape is given by the strict ancestor relation `anc` and the parent–child relation
  `child`, and the order of the children of a node by the sibling order `sib`;
* one *bit* element per binary digit of the label of each node: `bitOf` links a node to
  its digits, `bitLt` orders the digits of a node from the least to the most significant
  one, and `one` marks the digits equal to `1`. A label `a` has `Problem.bitLength a`
  digits, without leading zeros.

The universe of the encoding of an instance `I` has exactly `Problem.size I` elements.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

/-- The relational vocabulary of tree-pair instances. -/
fo_language L with tt where
  /-- `pair p`: `p` is an example pair. -/
  pair : 1
  /-- `node v`: `v` is a node of an example tree. -/
  node : 1
  /-- `bit b`: `b` is a binary digit of the label of a node. -/
  bit : 1
  /-- `src p r`: `r` is the root of the source tree of the pair `p`. -/
  src : 2
  /-- `tgt p r`: `r` is the root of the target tree of the pair `p`. -/
  tgt : 2
  /-- `anc u v`: the node `u` is a strict ancestor of the node `v`. -/
  anc : 2
  /-- `child u v`: the node `v` is a child of the node `u`. -/
  child : 2
  /-- `sib v w`: `v` and `w` are children of the same node, `v` before `w`. -/
  sib : 2
  /-- `bitOf v b`: `b` is a binary digit of the label of the node `v`. -/
  bitOf : 2
  /-- `bitLt b c`: `b` and `c` are digits of the same label, `b` less significant
  than `c`. -/
  bitLt : 2
  /-- `one b`: the binary digit `b` is `1`. -/
  one : 1

section Predicates

variable {A : Type} [Spec.L.Structure A]

/-- `p` is an example pair. -/
abbrev IsPair (p : A) : Prop := RelMap ttPair ![p]
/-- `v` is a node. -/
abbrev IsNode (v : A) : Prop := RelMap ttNode ![v]
/-- `b` is a binary digit. -/
abbrev IsBit (b : A) : Prop := RelMap ttBit ![b]
/-- `r` is the root of the source tree of `p`. -/
abbrev Src (p r : A) : Prop := RelMap ttSrc ![p, r]
/-- `r` is the root of the target tree of `p`. -/
abbrev Tgt (p r : A) : Prop := RelMap ttTgt ![p, r]
/-- `u` is a strict ancestor of `v`. -/
abbrev Anc (u v : A) : Prop := RelMap ttAnc ![u, v]
/-- `v` is a child of `u`. -/
abbrev Child (u v : A) : Prop := RelMap ttChild ![u, v]
/-- `v` is a sibling of `w` placed before it. -/
abbrev Sib (v w : A) : Prop := RelMap ttSib ![v, w]
/-- `b` is a digit of the label of `v`. -/
abbrev BitOf (v b : A) : Prop := RelMap ttBitOf ![v, b]
/-- `b` is a less significant digit than `c`. -/
abbrev BitLt (b c : A) : Prop := RelMap ttBitLt ![b, c]
/-- The digit `b` is `1`. -/
abbrev One (b : A) : Prop := RelMap ttOne ![b]

end Predicates

/-! ### Reading trees off a structure -/

section Reading

variable {A : Type}

/-- `Enumerates R P l`: the list `l` lists exactly the elements satisfying `P`, in strictly
increasing order for `R`. -/
def Enumerates (R : A → A → Prop) (P : A → Prop) (l : List A) : Prop :=
  l.Pairwise R ∧ ∀ x, x ∈ l ↔ P x

variable [Spec.L.Structure A]

/-- `BitsValue bs n`: the digits `bs`, least significant first, are the binary
representation of `n`. -/
inductive BitsValue : List A → ℕ → Prop
  | nil : BitsValue [] 0
  | zero {b : A} {bs : List A} {n : ℕ} : ¬One b → BitsValue bs n → BitsValue (b :: bs) (2 * n)
  | one {b : A} {bs : List A} {n : ℕ} : One b → BitsValue bs n → BitsValue (b :: bs) (2 * n + 1)

/-- `LabelIs v a`: the digits of the node `v`, read from the least significant one, are the
binary representation of `a`. -/
def LabelIs (v : A) (a : ℕ) : Prop :=
  ∃ bs : List A, Enumerates BitLt (BitOf v) bs ∧ BitsValue bs a

/-- `TreeAt v t`: the subtree of the structure rooted at the node `v` is `t`: the label of
`v` is the label of the root of `t`, and the children of `v`, in sibling order, carry the
subtrees of the root of `t`, in order. -/
inductive TreeAt : A → Problem.Tree → Prop
  | mk (v : A) (a : ℕ) (cs : List A) (ts : List Problem.Tree)
      (hlab : LabelIs v a) (hcs : Enumerates Sib (Child v) cs)
      (hlen : cs.length = ts.length)
      (hch : ∀ (i : ℕ) (h₁ : i < cs.length) (h₂ : i < ts.length), TreeAt cs[i] ts[i]) :
      TreeAt v (.node a ts)

/-- `PairIs p q`: the pair element `p` carries the pair of trees `q`. -/
def PairIs (p : A) (q : Problem.Tree × Problem.Tree) : Prop :=
  ∃ r r' : A, Src p r ∧ Tgt p r' ∧ TreeAt r q.1 ∧ TreeAt r' q.2

/-- `Represents A I`: the pairs of trees carried by the pair elements of `A` are exactly
the pairs of the list `I` (as a set: order and repetitions of `I` are not represented). -/
def Represents (A : Type) [Spec.L.Structure A] (I : Problem.Instance) : Prop :=
  (∀ q ∈ I, ∃ p : A, IsPair p ∧ PairIs p q) ∧ (∀ p : A, IsPair p → ∃ q ∈ I, PairIs p q)

end Reading

/-! ### Invariance under isomorphism -/

section Iso

variable {A B : Type} [Spec.L.Structure A] [Spec.L.Structure B]

private theorem enumerates_map (e : A ≃[Spec.L] B) {R : A → A → Prop} {R' : B → B → Prop}
    {P : A → Prop} {P' : B → Prop} (hR : ∀ x y, R x y ↔ R' (e x) (e y))
    (hP : ∀ x, P x ↔ P' (e x)) {l : List A} (h : Enumerates R P l) :
    Enumerates R' P' (l.map e) := by
  refine ⟨List.pairwise_map.mpr (h.1.imp fun hxy => (hR _ _).mp hxy), fun y => ?_⟩
  rw [List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hP x).mp ((h.2 x).mp hx)
  · intro hy
    refine ⟨e.symm y, (h.2 _).mpr ((hP _).mpr ?_), by simp⟩
    simpa using hy

private theorem bitsValue_map (e : A ≃[Spec.L] B) {bs : List A} {n : ℕ} (h : BitsValue bs n) :
    BitsValue (bs.map e) n := by
  induction h with
  | nil => exact .nil
  | zero hb _ ih => exact .zero (fun h' => hb ((relMap_equiv₁ e _ _).mpr h')) ih
  | one hb _ ih => exact .one ((relMap_equiv₁ e _ _).mp hb) ih

private theorem labelIs_map (e : A ≃[Spec.L] B) {v : A} {a : ℕ} (h : LabelIs v a) :
    LabelIs (e v) a := by
  obtain ⟨bs, hbs, hval⟩ := h
  exact ⟨bs.map e, enumerates_map e (fun x y => relMap_equiv₂ e _ x y)
    (fun x => relMap_equiv₂ e _ v x) hbs, bitsValue_map e hval⟩

private theorem treeAt_map (e : A ≃[Spec.L] B) {v : A} {t : Problem.Tree} (h : TreeAt v t) :
    TreeAt (e v) t := by
  induction h with
  | mk v a cs ts hlab hcs hlen _ ih =>
    refine .mk (e v) a (cs.map e) ts (labelIs_map e hlab)
      (enumerates_map e (fun x y => relMap_equiv₂ e _ x y)
        (fun x => relMap_equiv₂ e _ v x) hcs) (by simpa using hlen) ?_
    intro i h₁ h₂
    simpa using ih i (by simpa using h₁) h₂

private theorem pairIs_map (e : A ≃[Spec.L] B) {p : A} {q : Problem.Tree × Problem.Tree}
    (h : PairIs p q) : PairIs (e p) q := by
  obtain ⟨r, r', hr, hr', ht, ht'⟩ := h
  exact ⟨e r, e r', (relMap_equiv₂ e _ _ _).mp hr, (relMap_equiv₂ e _ _ _).mp hr',
    treeAt_map e ht, treeAt_map e ht'⟩

private theorem represents_map (e : A ≃[Spec.L] B) {I : Problem.Instance} (h : Represents A I) :
    Represents B I := by
  refine ⟨fun q hq => ?_, fun p hp => ?_⟩
  · obtain ⟨p, hp, hpq⟩ := h.1 q hq
    exact ⟨e p, (relMap_equiv₁ e _ _).mp hp, pairIs_map e hpq⟩
  · obtain ⟨q, hq, hpq⟩ := h.2 (e.symm p) ((relMap_equiv₁ e.symm _ _).mp hp)
    exact ⟨q, hq, by simpa using pairIs_map e hpq⟩

/-- The instances represented by a structure are invariant under isomorphism. -/
theorem represents_iso (e : A ≃[Spec.L] B) (I : Problem.Instance) :
    Represents A I ↔ Represents B I :=
  ⟨represents_map e, represents_map e.symm⟩

end Iso

/-- LearningTreeTransformations with `s = 3`, `r = 2` and binary examples, on finite
structures: the pairs of trees carried by the pair elements form a yes-instance. -/
def problem : DecisionProblem Spec.L where
  Holds := fun A _ => ∃ I : Problem.Instance, Represents A I ∧ Problem.IsYes I
  iso_invariant := fun e => exists_congr fun I => and_congr (represents_iso e I) Iff.rfl


/-! ### Well-formedness -/

section WellFormed

variable (A : Type) [Spec.L.Structure A]

/-- Well-formedness of a structure, as a list of first-order conditions: the elements are
sorted into pairs, nodes and digits; every pair has one source root and one target root,
and every root node is the source or target root of exactly one pair, in exactly one
role; `anc` is a strict order on nodes whose ancestors of a node form a chain, and
`child` is its covering relation, so that the nodes form a forest whose trees are rooted
at the roots of the pairs; `sib` strictly and totally orders the children of each node;
every digit belongs to exactly one node, every node has a digit, `bitLt` strictly and
totally orders the digits of each node, and the most significant digit of a node is `1`
unless it is its only digit. -/
structure WF : Prop where
  sorts : ∀ x : A, (IsPair x ∨ IsNode x ∨ IsBit x) ∧ ¬(IsPair x ∧ IsNode x) ∧
    ¬(IsPair x ∧ IsBit x) ∧ ¬(IsNode x ∧ IsBit x)
  src_dom : ∀ p r : A, Src p r → IsPair p ∧ IsNode r ∧ ∀ z, ¬Anc z r
  tgt_dom : ∀ p r : A, Tgt p r → IsPair p ∧ IsNode r ∧ ∀ z, ¬Anc z r
  src_fun : ∀ p : A, IsPair p → ∃ r, Src p r ∧ ∀ r', Src p r' → r' = r
  tgt_fun : ∀ p : A, IsPair p → ∃ r, Tgt p r ∧ ∀ r', Tgt p r' → r' = r
  root : ∀ r : A, IsNode r → (∀ z, ¬Anc z r) → (∃ p, Src p r) ∨ ∃ p, Tgt p r
  root_unique : ∀ r p p' : A, (Src p r → Src p' r → p = p') ∧
    (Tgt p r → Tgt p' r → p = p') ∧ ¬(Src p r ∧ Tgt p' r)
  anc_dom : ∀ u v : A, Anc u v → IsNode u ∧ IsNode v
  anc_irrefl : ∀ u : A, ¬Anc u u
  anc_trans : ∀ u v w : A, Anc u v → Anc v w → Anc u w
  anc_total : ∀ u u' v : A, Anc u v → Anc u' v → u = u' ∨ Anc u u' ∨ Anc u' u
  child_iff : ∀ u v : A, Child u v ↔ Anc u v ∧ ∀ w, ¬(Anc u w ∧ Anc w v)
  sib_dom : ∀ v w : A, Sib v w → ∃ u, Child u v ∧ Child u w
  sib_irrefl : ∀ v : A, ¬Sib v v
  sib_trans : ∀ u v w : A, Sib u v → Sib v w → Sib u w
  sib_total : ∀ u v w : A, Child u v → Child u w → v = w ∨ Sib v w ∨ Sib w v
  bitOf_dom : ∀ v b : A, BitOf v b → IsNode v ∧ IsBit b
  bit_owner : ∀ b : A, IsBit b → ∃ v, BitOf v b ∧ ∀ v', BitOf v' b → v' = v
  bitLt_dom : ∀ b c : A, BitLt b c → ∃ v, BitOf v b ∧ BitOf v c
  bitLt_irrefl : ∀ b : A, ¬BitLt b b
  bitLt_trans : ∀ b c d : A, BitLt b c → BitLt c d → BitLt b d
  bitLt_total : ∀ v b c : A, BitOf v b → BitOf v c → b = c ∨ BitLt b c ∨ BitLt c b
  one_dom : ∀ b : A, One b → IsBit b
  has_bit : ∀ v : A, IsNode v → ∃ b, BitOf v b
  top_one : ∀ v b : A, BitOf v b → (∀ c, BitOf v c → ¬BitLt b c) →
    One b ∨ ∀ c, BitOf v c → c = b

end WellFormed

/-- The well-formedness sentence: the conjunction of the conditions of `Spec.WF`. -/
noncomputable def wfSentence : Spec.L.Sentence :=
  (fo% ∀ x, (ttPair(x) ∨ ttNode(x) ∨ ttBit(x)) ∧ ¬ (ttPair(x) ∧ ttNode(x)) ∧
    ¬ (ttPair(x) ∧ ttBit(x)) ∧ ¬ (ttNode(x) ∧ ttBit(x))) ⊓
  (fo% ∀ p r, ttSrc(p, r) → ttPair(p) ∧ ttNode(r) ∧ ∀ z, ¬ ttAnc(z, r)) ⊓
  (fo% ∀ p r, ttTgt(p, r) → ttPair(p) ∧ ttNode(r) ∧ ∀ z, ¬ ttAnc(z, r)) ⊓
  (fo% ∀ p, ttPair(p) → ∃ r, ttSrc(p, r) ∧ ∀ r', ttSrc(p, r') → r' ≐ r) ⊓
  (fo% ∀ p, ttPair(p) → ∃ r, ttTgt(p, r) ∧ ∀ r', ttTgt(p, r') → r' ≐ r) ⊓
  (fo% ∀ r, ttNode(r) → (∀ z, ¬ ttAnc(z, r)) → (∃ p, ttSrc(p, r)) ∨ ∃ p, ttTgt(p, r)) ⊓
  (fo% ∀ r p p', (ttSrc(p, r) → ttSrc(p', r) → p ≐ p') ∧
    (ttTgt(p, r) → ttTgt(p', r) → p ≐ p') ∧ ¬ (ttSrc(p, r) ∧ ttTgt(p', r))) ⊓
  (fo% ∀ u v, ttAnc(u, v) → ttNode(u) ∧ ttNode(v)) ⊓
  (fo% ∀ u, ¬ ttAnc(u, u)) ⊓
  (fo% ∀ u v w, ttAnc(u, v) → ttAnc(v, w) → ttAnc(u, w)) ⊓
  (fo% ∀ u u' v, ttAnc(u, v) → ttAnc(u', v) → u ≐ u' ∨ ttAnc(u, u') ∨ ttAnc(u', u)) ⊓
  (fo% ∀ u v, ttChild(u, v) ↔ ttAnc(u, v) ∧ ∀ w, ¬ (ttAnc(u, w) ∧ ttAnc(w, v))) ⊓
  (fo% ∀ v w, ttSib(v, w) → ∃ u, ttChild(u, v) ∧ ttChild(u, w)) ⊓
  (fo% ∀ v, ¬ ttSib(v, v)) ⊓
  (fo% ∀ u v w, ttSib(u, v) → ttSib(v, w) → ttSib(u, w)) ⊓
  (fo% ∀ u v w, ttChild(u, v) → ttChild(u, w) → v ≐ w ∨ ttSib(v, w) ∨ ttSib(w, v)) ⊓
  (fo% ∀ v b, ttBitOf(v, b) → ttNode(v) ∧ ttBit(b)) ⊓
  (fo% ∀ b, ttBit(b) → ∃ v, ttBitOf(v, b) ∧ ∀ v', ttBitOf(v', b) → v' ≐ v) ⊓
  (fo% ∀ b c, ttBitLt(b, c) → ∃ v, ttBitOf(v, b) ∧ ttBitOf(v, c)) ⊓
  (fo% ∀ b, ¬ ttBitLt(b, b)) ⊓
  (fo% ∀ b c d, ttBitLt(b, c) → ttBitLt(c, d) → ttBitLt(b, d)) ⊓
  (fo% ∀ v b c, ttBitOf(v, b) → ttBitOf(v, c) → b ≐ c ∨ ttBitLt(b, c) ∨ ttBitLt(c, b)) ⊓
  (fo% ∀ b, ttOne(b) → ttBit(b)) ⊓
  (fo% ∀ v, ttNode(v) → ∃ b, ttBitOf(v, b)) ⊓
  (fo% ∀ v b, ttBitOf(v, b) → (∀ c, ttBitOf(v, c) → ¬ ttBitLt(b, c)) →
    ttOne(b) ∨ ∀ c, ttBitOf(v, c) → c ≐ b)

/-- The well-formedness sentence expresses the conditions of `Spec.WF`. -/
theorem realize_wfSentence (A : Type) [Spec.L.Structure A] : A ⊨ wfSentence ↔ WF A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_sup, Formula.realize_not,
    Formula.realize_iff, Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi,
    Fin.forall_fin_zero_pi, Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
      h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23, h24, h25⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23, h24, h25⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
      h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩

/-- The well-formed structures. -/
noncomputable def wellFormed : DecisionProblem Spec.L := DecisionProblem.ofSentence wfSentence


/-! ### Uniqueness of the trees read off a well-formed structure -/

section Unique

variable {A : Type}

private theorem enumerates_unique {R : A → A → Prop} {P : A → Prop}
    (hirr : ∀ x, ¬R x x) (htr : ∀ x y z, R x y → R y z → R x z) :
    ∀ {l l' : List A}, Enumerates R P l → Enumerates R P l' → l = l'
  | [], [], _, _ => rfl
  | [], b :: _, h, h' => absurd ((h.2 b).mpr ((h'.2 b).mp List.mem_cons_self)) (by simp)
  | a :: _, [], h, h' => absurd ((h'.2 a).mpr ((h.2 a).mp List.mem_cons_self)) (by simp)
  | a :: l, b :: l', h, h' => by
    have hp := List.pairwise_cons.mp h.1
    have hp' := List.pairwise_cons.mp h'.1
    have hab : a = b := by
      by_contra hne
      have ha : a ∈ l' := by
        have := (h'.2 a).mpr ((h.2 a).mp List.mem_cons_self)
        rcases List.mem_cons.mp this with h1 | h1
        · exact absurd h1 hne
        · exact h1
      have hb : b ∈ l := by
        have := (h.2 b).mpr ((h'.2 b).mp List.mem_cons_self)
        rcases List.mem_cons.mp this with h1 | h1
        · exact absurd h1.symm hne
        · exact h1
      exact hirr a (htr _ _ _ (hp.1 b hb) (hp'.1 a ha))
    subst hab
    have hnot : ∀ {m : List A}, (∀ x ∈ m, R a x) → a ∉ m := fun hm ham => hirr a (hm a ham)
    have hrest : ∀ x, x ∈ l ↔ x ∈ l' := by
      intro x
      constructor
      · intro hx
        have := (h'.2 x).mpr ((h.2 x).mp (List.mem_cons_of_mem a hx))
        rcases List.mem_cons.mp this with h1 | h1
        · subst h1; exact absurd hx (hnot hp.1)
        · exact h1
      · intro hx
        have := (h.2 x).mpr ((h'.2 x).mp (List.mem_cons_of_mem a hx))
        rcases List.mem_cons.mp this with h1 | h1
        · subst h1; exact absurd hx (hnot hp'.1)
        · exact h1
    rw [enumerates_unique hirr htr (P := fun x => x ∈ l) ⟨hp.2, fun x => Iff.rfl⟩
      ⟨hp'.2, fun x => (hrest x).symm⟩]

variable [Spec.L.Structure A]

private theorem bitsValue_unique {bs : List A} {n n' : ℕ} (h : BitsValue bs n)
    (h' : BitsValue bs n') : n = n' := by
  induction h generalizing n' with
  | nil => cases h'; rfl
  | zero hb _ ih =>
    cases h' with
    | zero _ h2 => rw [ih h2]
    | one hb' _ => exact absurd hb' hb
  | one hb _ ih =>
    cases h' with
    | zero hb' _ => exact absurd hb hb'
    | one _ h2 => rw [ih h2]

/-- On a well-formed structure, a node has at most one label. -/
theorem labelIs_unique (hA : WF A) {v : A} {a a' : ℕ} (h : LabelIs v a) (h' : LabelIs v a') :
    a = a' := by
  obtain ⟨bs, hbs, hv⟩ := h
  obtain ⟨bs', hbs', hv'⟩ := h'
  obtain rfl := enumerates_unique hA.bitLt_irrefl hA.bitLt_trans hbs hbs'
  exact bitsValue_unique hv hv'

/-- On a well-formed structure, a node is the root of at most one tree. -/
theorem treeAt_unique (hA : WF A) {v : A} {t t' : Problem.Tree} (h : TreeAt v t)
    (h' : TreeAt v t') : t = t' := by
  induction h generalizing t' with
  | mk v a cs ts hlab hcs hlen _ ih =>
    cases h' with
    | mk _ a' cs' ts' hlab' hcs' hlen' hch' =>
      obtain rfl := labelIs_unique hA hlab hlab'
      obtain rfl := enumerates_unique hA.sib_irrefl hA.sib_trans hcs hcs'
      have hts : ts = ts' := by
        apply List.ext_getElem (hlen.symm.trans hlen')
        intro i h₁ h₂
        exact ih i (by omega) h₁ (hch' i (by omega) h₂)
      rw [hts]

/-- On a well-formed structure, a pair element carries at most one pair of trees. -/
theorem pairIs_unique (hA : WF A) {p : A} {q q' : Problem.Tree × Problem.Tree}
    (h : PairIs p q) (h' : PairIs p q') : q = q' := by
  obtain ⟨r, s, hr, hs, ht, hu⟩ := h
  obtain ⟨r', s', hr', hs', ht', hu'⟩ := h'
  obtain ⟨r₀, -, hr₀⟩ := hA.src_fun p (hA.src_dom p r hr).1
  obtain ⟨s₀, -, hs₀⟩ := hA.tgt_fun p (hA.tgt_dom p s hs).1
  obtain rfl : r' = r := (hr₀ r' hr').trans (hr₀ r hr).symm
  obtain rfl : s' = s := (hs₀ s' hs').trans (hs₀ s hs).symm
  exact Prod.ext (treeAt_unique hA ht ht') (treeAt_unique hA hu hu')

/-- Being a yes-instance depends only on the set of pairs of an instance. -/
theorem isYes_congr {I J : Problem.Instance} (h : ∀ q, q ∈ I ↔ q ∈ J) :
    Problem.IsYes I ↔ Problem.IsYes J := by
  simp only [Problem.IsYes, h]

/-- On a well-formed structure, the instances it represents are all equivalent. -/
theorem represents_isYes (hA : WF A) {I J : Problem.Instance} (hI : Represents A I)
    (hJ : Represents A J) : Problem.IsYes I ↔ Problem.IsYes J := by
  have key : ∀ {I J : Problem.Instance}, Represents A I → Represents A J → ∀ q ∈ I, q ∈ J := by
    intro I J hI hJ q hq
    obtain ⟨p, hp, hpq⟩ := hI.1 q hq
    obtain ⟨q', hq', hpq'⟩ := hJ.2 p hp
    rwa [pairIs_unique hA hpq hpq']
  exact isYes_congr fun q => ⟨key hI hJ q, key hJ hI q⟩

/-- On a well-formed structure, `Spec.problem` holds exactly when an instance it
represents is a yes-instance. -/
theorem problem_iff (hA : WF A) {I : Problem.Instance} (hI : Represents A I) :
    problem A ↔ Problem.IsYes I :=
  ⟨fun ⟨_, hJ, hy⟩ => (represents_isYes hA hI hJ).mpr hy, fun hy => ⟨I, hI, hy⟩⟩

end Unique


/-! ### The decoder -/

section Decoder

variable {α : Type} [Fintype α]

/-- The rank of `x` for a relation `R`: the number of elements `R`-below `x`. -/
def rank (R : α → α → Prop) [DecidableRel R] (x : α) : ℕ :=
  (Finset.univ.filter fun y => R y x).card

/-- The list `l`, sorted by increasing rank for `R`. -/
def sortBy (R : α → α → Prop) [DecidableRel R] (l : List α) : List α :=
  l.mergeSort fun a b => decide (rank R a ≤ rank R b)

theorem mem_sortBy (R : α → α → Prop) [DecidableRel R] (l : List α) (x : α) :
    x ∈ sortBy R l ↔ x ∈ l :=
  List.mem_mergeSort

theorem pairwise_sortBy (R : α → α → Prop) [DecidableRel R] {l : List α} (hl : l.Nodup)
    (hirr : ∀ x, ¬R x x) (htr : ∀ x y z, R x y → R y z → R x z)
    (htot : ∀ x ∈ l, ∀ y ∈ l, x = y ∨ R x y ∨ R y x) : (sortBy R l).Pairwise R := by
  have hsorted := List.pairwise_mergeSort (l := l)
    (le := fun a b => decide (rank R a ≤ rank R b))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
  have hnd : (sortBy R l).Nodup := (List.mergeSort_perm l _).nodup_iff.mpr hl
  have hne := List.nodup_iff_pairwise_ne.mp hnd
  refine (hsorted.and hne).imp_of_mem fun {a b} ha hb ⟨hab, hneq⟩ => ?_
  rw [mem_sortBy] at ha hb
  rcases htot a ha b hb with h | h | h
  · exact absurd h hneq
  · exact h
  · exfalso
    have hlt : rank R b < rank R a := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨b, ?_, ?_⟩
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact htr _ _ _ hy h
      · simpa using h
      · simpa using hirr b
    simp only [decide_eq_true_eq] at hab
    omega

theorem enumerates_sortBy (R : α → α → Prop) [DecidableRel R] (P : α → Prop)
    [DecidablePred P] {l : List α} (hl : l.Nodup) (hall : ∀ x, x ∈ l)
    (hirr : ∀ x, ¬R x x) (htr : ∀ x y z, R x y → R y z → R x z)
    (htot : ∀ x y, P x → P y → x = y ∨ R x y ∨ R y x) :
    Enumerates R P (sortBy R (l.filter fun x => decide (P x))) := by
  refine ⟨pairwise_sortBy R (hl.filter _) hirr htr ?_, fun x => ?_⟩
  · intro x hx y hy
    simp only [List.mem_filter, decide_eq_true_eq] at hx hy
    exact htot x y hx.2 hy.2
  · simp [mem_sortBy, hall]

end Decoder

section Presentation

variable (S : FinPresentation Spec.L)

instance (S : FinPresentation Spec.L) {n : ℕ} (R : Spec.L.Relations n) (x : Fin n → Fin S.card) :
    Decidable (RelMap R x) :=
  inferInstanceAs (Decidable (S.relBool R x = true))

set_option synthInstance.maxSize 4096 in
instance decidableWF (S : FinPresentation Spec.L) : Decidable (WF (Fin S.card)) :=
  decidable_of_iff
    ((∀ x : Fin S.card, (IsPair x ∨ IsNode x ∨ IsBit x) ∧ ¬(IsPair x ∧ IsNode x) ∧ ¬(IsPair x ∧ IsBit x) ∧ ¬(IsNode x ∧ IsBit x)) ∧
    (∀ p r : Fin S.card, Src p r → IsPair p ∧ IsNode r ∧ ∀ z, ¬Anc z r) ∧
    (∀ p r : Fin S.card, Tgt p r → IsPair p ∧ IsNode r ∧ ∀ z, ¬Anc z r) ∧
    (∀ p : Fin S.card, IsPair p → ∃ r, Src p r ∧ ∀ r', Src p r' → r' = r) ∧
    (∀ p : Fin S.card, IsPair p → ∃ r, Tgt p r ∧ ∀ r', Tgt p r' → r' = r) ∧
    (∀ r : Fin S.card, IsNode r → (∀ z, ¬Anc z r) → (∃ p, Src p r) ∨ ∃ p, Tgt p r) ∧
    (∀ r p p' : Fin S.card, (Src p r → Src p' r → p = p') ∧ (Tgt p r → Tgt p' r → p = p') ∧ ¬(Src p r ∧ Tgt p' r)) ∧
    (∀ u v : Fin S.card, Anc u v → IsNode u ∧ IsNode v) ∧
    (∀ u : Fin S.card, ¬Anc u u) ∧
    (∀ u v w : Fin S.card, Anc u v → Anc v w → Anc u w) ∧
    (∀ u u' v : Fin S.card, Anc u v → Anc u' v → u = u' ∨ Anc u u' ∨ Anc u' u) ∧
    (∀ u v : Fin S.card, Child u v ↔ Anc u v ∧ ∀ w, ¬(Anc u w ∧ Anc w v)) ∧
    (∀ v w : Fin S.card, Sib v w → ∃ u, Child u v ∧ Child u w) ∧
    (∀ v : Fin S.card, ¬Sib v v) ∧
    (∀ u v w : Fin S.card, Sib u v → Sib v w → Sib u w) ∧
    (∀ u v w : Fin S.card, Child u v → Child u w → v = w ∨ Sib v w ∨ Sib w v) ∧
    (∀ v b : Fin S.card, BitOf v b → IsNode v ∧ IsBit b) ∧
    (∀ b : Fin S.card, IsBit b → ∃ v, BitOf v b ∧ ∀ v', BitOf v' b → v' = v) ∧
    (∀ b c : Fin S.card, BitLt b c → ∃ v, BitOf v b ∧ BitOf v c) ∧
    (∀ b : Fin S.card, ¬BitLt b b) ∧
    (∀ b c d : Fin S.card, BitLt b c → BitLt c d → BitLt b d) ∧
    (∀ v b c : Fin S.card, BitOf v b → BitOf v c → b = c ∨ BitLt b c ∨ BitLt c b) ∧
    (∀ b : Fin S.card, One b → IsBit b) ∧
    (∀ v : Fin S.card, IsNode v → ∃ b, BitOf v b) ∧
    (∀ v b : Fin S.card, BitOf v b → (∀ c, BitOf v c → ¬BitLt b c) → One b ∨ ∀ c, BitOf v c → c = b))
    ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25⟩, fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25⟩⟩

/-- The elements of a presentation satisfying `P`, in increasing order. -/
def elemsWith (P : Fin S.card → Prop) [DecidablePred P] : List (Fin S.card) :=
  (List.finRange S.card).filter fun x => decide (P x)

/-- The value of a list of digits, least significant first. -/
def digitsValue (bs : List (Fin S.card)) : ℕ :=
  bs.foldr (fun b n => if One b then 2 * n + 1 else 2 * n) 0

/-- The label of a node: the value of its digits sorted by significance. -/
def labelOf (v : Fin S.card) : ℕ :=
  digitsValue S (sortBy BitLt (elemsWith S (BitOf v)))

/-- The children of a node, in sibling order. -/
def childrenOf (v : Fin S.card) : List (Fin S.card) :=
  sortBy Sib (elemsWith S (Child v))

/-- The tree rooted at a node, as a recursion on a budget: the label of the node, and the
trees rooted at its children, in sibling order. Every node read spends one unit. -/
def readTreeB : Fin S.card → Coding.Budget Problem.Tree :=
  Coding.Budget.fix fun rec v => do
    let ts ← (childrenOf S v).mapM rec
    pure (.node (labelOf S v) ts)

/-- The tree rooted at a node, read with a budget of `S.card` nodes; the leaf labelled `0`
if the budget does not suffice. -/
def readTree (v : Fin S.card) : Problem.Tree :=
  ((readTreeB S v).run S.card).getD (.node 0 [])

/-- The root of the source tree of a pair (the pair itself if there is none). -/
def srcOf (p : Fin S.card) : Fin S.card :=
  ((List.finRange S.card).find? fun r => decide (Src p r)).getD p

/-- The root of the target tree of a pair (the pair itself if there is none). -/
def tgtOf (p : Fin S.card) : Fin S.card :=
  ((List.finRange S.card).find? fun r => decide (Tgt p r)).getD p

/-- The decoder: on a well-formed presentation, the list of the pairs of trees carried by
its pair elements; `none` otherwise. -/
def decode : Option Problem.Instance :=
  if WF (Fin S.card) then
    some ((elemsWith S IsPair).map fun p =>
      (readTree S (srcOf S p), readTree S (tgtOf S p)))
  else none


/-- The step of the recursion of `readTreeB`. -/
def readStep (rec : Fin S.card → Coding.Budget Problem.Tree) (v : Fin S.card) :
    Coding.Budget Problem.Tree := do
  let ts ← (childrenOf S v).mapM rec
  pure (.node (labelOf S v) ts)

/-- The nodes of the subtree rooted at `v`. -/
def below (v : Fin S.card) : Finset (Fin S.card) :=
  Finset.univ.filter fun w => v = w ∨ Anc v w

variable {S}

private theorem bitsValue_digitsValue (bs : List (Fin S.card)) :
    BitsValue bs (digitsValue S bs) := by
  induction bs with
  | nil => exact .nil
  | cons b bs ih =>
    unfold digitsValue at ih ⊢
    rw [List.foldr_cons]
    split_ifs with h
    · exact .one h ih
    · exact .zero h ih

private theorem labelIs_labelOf (hA : WF (Fin S.card)) (v : Fin S.card) :
    LabelIs v (labelOf S v) :=
  ⟨_, enumerates_sortBy _ _ (List.nodup_finRange _) (List.mem_finRange) hA.bitLt_irrefl
    hA.bitLt_trans (hA.bitLt_total v), bitsValue_digitsValue _⟩

private theorem enumerates_childrenOf (hA : WF (Fin S.card)) (v : Fin S.card) :
    Enumerates Sib (Child v) (childrenOf S v) :=
  enumerates_sortBy _ _ (List.nodup_finRange _) (List.mem_finRange) hA.sib_irrefl
    hA.sib_trans (hA.sib_total v)

private theorem readTreeB_eq : readTreeB S = Coding.Budget.fix (readStep S) := rfl

private theorem mem_below_self (v : Fin S.card) : v ∈ below S v := by
  simp [below]

private theorem below_child_subset (hA : WF (Fin S.card)) {v c : Fin S.card}
    (hc : Child v c) : below S c ⊆ Finset.univ.filter fun w => Anc v w := by
  intro w hw
  have hvc := ((hA.child_iff v c).mp hc).1
  simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  rcases hw with rfl | h
  · exact hvc
  · exact hA.anc_trans _ _ _ hvc h

private theorem below_disjoint (hA : WF (Fin S.card)) {v c c' : Fin S.card}
    (hc : Child v c) (hc' : Child v c') (hne : c ≠ c') : Disjoint (below S c) (below S c') := by
  rw [Finset.disjoint_left]
  intro w hw hw'
  simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at hw hw'
  have h1 := (hA.child_iff v c).mp hc
  have h2 := (hA.child_iff v c').mp hc'
  rcases hw with rfl | hw <;> rcases hw' with rfl | hw'
  · exact hne rfl
  · exact h1.2 c' ⟨h2.1, hw'⟩
  · exact h2.2 c ⟨h1.1, hw⟩
  · rcases hA.anc_total c c' w hw hw' with h | h | h
    · exact hne h
    · exact h2.2 c ⟨h1.1, h⟩
    · exact h1.2 c' ⟨h2.1, h⟩

private theorem card_below_pos (v : Fin S.card) : 0 < (below S v).card :=
  Finset.card_pos.mpr ⟨v, mem_below_self v⟩

private theorem nodup_childrenOf (hA : WF (Fin S.card)) (v : Fin S.card) :
    (childrenOf S v).Nodup :=
  (enumerates_childrenOf hA v).1.imp fun {a b} (h : Sib a b) (e : a = b) =>
    hA.sib_irrefl a (by rw [e] at h ⊢; exact h)

private theorem readAux (hA : WF (Fin S.card)) :
    ∀ (k : ℕ) (v : Fin S.card) (n : ℕ), n ≤ k → (below S v).card ≤ n →
      ∃ t m, (Coding.Budget.fixAux (readStep S) k v).raw n = some (t, m) ∧ TreeAt v t ∧
        n - (below S v).card ≤ m ∧ m ≤ n := by
  intro k
  induction k with
  | zero =>
    intro v n hn hb
    have := card_below_pos v
    omega
  | succ k ih =>
    intro v n hn hb
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := card_below_pos v; omega⟩
    rw [Coding.Budget.raw_fixAux_succ]
    -- The children, read one after the other.
    have hlist : ∀ l : List (Fin S.card), l.Nodup → (∀ c ∈ l, Child v c) → ∀ n₁, n₁ ≤ k →
        (l.toFinset.biUnion (below S)).card ≤ n₁ →
        ∃ ts m, (l.mapM (Coding.Budget.fixAux (readStep S) k)).raw n₁ = some (ts, m) ∧
          List.Forall₂ TreeAt l ts ∧ n₁ - (l.toFinset.biUnion (below S)).card ≤ m ∧ m ≤ n₁ := by
      intro l
      induction l with
      | nil =>
        intro _ _ n₁ _ _
        exact ⟨[], n₁, rfl, .nil, by simp, le_refl _⟩
      | cons c l ihl =>
        intro hnd hch n₁ hn₁ hcard
        have hcl : c ∉ l := (List.nodup_cons.mp hnd).1
        have hdisj : Disjoint (below S c) (l.toFinset.biUnion (below S)) := by
          rw [Finset.disjoint_biUnion_right]
          intro c' hc'
          rw [List.mem_toFinset] at hc'
          exact below_disjoint hA (hch c (by simp)) (hch c' (by simp [hc']))
            (fun e => hcl (e ▸ hc'))
        have hsplit : ((c :: l).toFinset.biUnion (below S)).card =
            (below S c).card + (l.toFinset.biUnion (below S)).card := by
          rw [List.toFinset_cons, Finset.biUnion_insert, Finset.card_union_of_disjoint hdisj]
        rw [hsplit] at hcard ⊢
        obtain ⟨t, m₁, h₁, ht, hm₁, hm₁'⟩ := ih c n₁ hn₁ (by omega)
        obtain ⟨ts, m₂, h₂, hts, hm₂, hm₂'⟩ := ihl (List.nodup_cons.mp hnd).2
          (fun c' hc' => hch c' (by simp [hc'])) m₁ (by omega) (by omega)
        refine ⟨t :: ts, m₂, ?_, .cons ht hts, by omega, by omega⟩
        rw [List.mapM_cons]
        simp only [Coding.Budget.raw_bind, h₁, h₂, Coding.Budget.raw_pure]
    have hsub : (childrenOf S v).toFinset.biUnion (below S) ⊆
        Finset.univ.filter fun w => Anc v w := by
      intro w hw
      obtain ⟨c, hc, hw⟩ := Finset.mem_biUnion.mp hw
      rw [List.mem_toFinset] at hc
      exact below_child_subset hA (((enumerates_childrenOf hA v).2 c).mp hc) hw
    have hlt : (Finset.univ.filter fun w => Anc v w).card < (below S v).card := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨v, mem_below_self v, ?_⟩
      · intro w hw
        simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact Or.inr hw
      · simpa using hA.anc_irrefl v
    have hcB := Finset.card_le_card hsub
    obtain ⟨ts, m, h, hts, hm, hm'⟩ := hlist (childrenOf S v) (nodup_childrenOf hA v)
      (fun c hc => ((enumerates_childrenOf hA v).2 c).mp hc) n' (by omega) (by omega)
    refine ⟨.node (labelOf S v) ts, m, ?_, ?_, by omega, by omega⟩
    · simp only [readStep, Coding.Budget.raw_bind, h, Coding.Budget.raw_pure]
    · obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hts
      exact .mk v _ (childrenOf S v) ts (labelIs_labelOf hA v) (enumerates_childrenOf hA v)
        hlen fun i h₁ h₂ => hget i h₁ h₂

private theorem treeAt_readTree (hA : WF (Fin S.card)) (v : Fin S.card) :
    TreeAt v (readTree S v) := by
  have hb : (below S v).card ≤ S.card :=
    (Finset.card_le_univ _).trans (by simp)
  obtain ⟨t, m, h, ht, -, -⟩ := readAux hA S.card v S.card le_rfl hb
  have hrun : (readTreeB S v).run S.card = some t := by
    rw [readTreeB_eq, Coding.Budget.run_eq_some]
    exact ⟨m, by rw [Coding.Budget.raw_fix]; exact h⟩
  simpa [readTree, hrun] using ht

private theorem src_srcOf (hA : WF (Fin S.card)) {p : Fin S.card} (hp : IsPair p) :
    Src p (srcOf S p) := by
  obtain ⟨r, hr, -⟩ := hA.src_fun p hp
  unfold srcOf
  cases hfind : (List.finRange S.card).find? (fun r => decide (Src p r)) with
  | none =>
    rw [List.find?_eq_none] at hfind
    exact absurd (decide_eq_true hr) (hfind r (List.mem_finRange r))
  | some r' => simpa using List.find?_some hfind

private theorem tgt_tgtOf (hA : WF (Fin S.card)) {p : Fin S.card} (hp : IsPair p) :
    Tgt p (tgtOf S p) := by
  obtain ⟨r, hr, -⟩ := hA.tgt_fun p hp
  unfold tgtOf
  cases hfind : (List.finRange S.card).find? (fun r => decide (Tgt p r)) with
  | none =>
    rw [List.find?_eq_none] at hfind
    exact absurd (decide_eq_true hr) (hfind r (List.mem_finRange r))
  | some r' => simpa using List.find?_some hfind

private theorem represents_decode (hA : WF (Fin S.card)) :
    Represents (Fin S.card) ((elemsWith S IsPair).map fun p =>
      (readTree S (srcOf S p), readTree S (tgtOf S p))) := by
  have hpair : ∀ p : Fin S.card, IsPair p →
      PairIs p (readTree S (srcOf S p), readTree S (tgtOf S p)) :=
    fun p hp => ⟨_, _, src_srcOf hA hp, tgt_tgtOf hA hp, treeAt_readTree hA _,
      treeAt_readTree hA _⟩
  refine ⟨fun q hq => ?_, fun p hp => ⟨_, List.mem_map.mpr ⟨p, ?_, rfl⟩, hpair p hp⟩⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    simp only [elemsWith, List.mem_filter, decide_eq_true_eq] at hp
    exact ⟨p, hp.2, hpair p hp.2⟩
  · simpa [elemsWith] using hp

/-- A decoded instance is a yes-instance exactly when the presented structure is a
yes-instance of `Spec.problem`. -/
theorem decode_sound (I : Problem.Instance) (hI : I ∈ decode S) :
    Problem.IsYes I ↔ problem (Fin S.card) := by
  unfold decode at hI
  split_ifs at hI with hA
  · rw [Option.mem_def, Option.some.injEq] at hI
    subst hI
    exact (problem_iff hA (represents_decode hA)).symm
  · exact absurd hI (by simp)

/-- Every well-formed presentation is decoded. -/
theorem decode_total (hW : wellFormed (Fin S.card)) : (decode S).isSome := by
  have hA : WF (Fin S.card) := (realize_wfSentence _).mp hW
  simp [decode, hA]

end Presentation

/-- The decoding of well-formed structures into instances. -/
def decoding : Decoding Spec.L wellFormed Problem.IsYes problem where
  dec := decode
  sound := fun _ I hI => decode_sound I hI
  total := fun _ _ hW => decode_total hW


/-! ### The encoding -/

/-- Elements of the encoding of an instance. A node is addressed by the index `i` of its
pair, its side `s` (`false` for the source tree, `true` for the target tree), and its
address `p`: the list of child indices on the path from the node up to the root (so the
`k`-th child of the node at address `p` is at address `k :: p`). -/
inductive Elem where
  /-- The pair of index `i`. -/
  | pair (i : ℕ)
  /-- The node at address `p` of the tree on side `s` of the pair `i`. -/
  | node (i : ℕ) (s : Bool) (p : List ℕ)
  /-- The binary digit of weight `2 ^ j` of the label of that node. -/
  | bit (i : ℕ) (s : Bool) (p : List ℕ) (j : ℕ)
  deriving DecidableEq

/-- The label of the root of a tree. -/
def rootLabel : Problem.Tree → ℕ
  | .node a _ => a

/-- The subtrees of the root of a tree. -/
def subtrees : Problem.Tree → List Problem.Tree
  | .node _ cs => cs

/-- The subtree at an address (child indices listed from the node up to the root). -/
def sub (t : Problem.Tree) : List ℕ → Option Problem.Tree
  | [] => some t
  | k :: p => (sub t p).bind fun u => (subtrees u)[k]?

mutual
/-- The node and digit elements of a tree whose root has address `p`. -/
def treeElems (i : ℕ) (s : Bool) (p : List ℕ) : Problem.Tree → List Elem
  | .node a cs => .node i s p :: ((List.range (Problem.bitLength a)).map (.bit i s p) ++
      forestElems i s p 0 cs)

/-- The elements of the trees `cs`, the children of the node at address `p` starting at
index `k`. -/
def forestElems (i : ℕ) (s : Bool) (p : List ℕ) (k : ℕ) : List Problem.Tree → List Elem
  | [] => []
  | c :: cs => treeElems i s (k :: p) c ++ forestElems i s p (k + 1) cs
end

/-- The elements of the pairs of `I`, numbered from `k`. -/
def elemsFrom (k : ℕ) : Problem.Instance → List Elem
  | [] => []
  | q :: I => (.pair k :: (treeElems k false [] q.1 ++ treeElems k true [] q.2)) ++
      elemsFrom (k + 1) I

/-- The elements of the encoding of an instance. -/
def elems (I : Problem.Instance) : List Elem := elemsFrom 0 I

/-- The node at address `p` of the tree on side `s` of the pair `i`, if any. -/
def nodeAt (I : Problem.Instance) (i : ℕ) (s : Bool) (p : List ℕ) : Option Problem.Tree :=
  I[i]?.bind fun q => sub (if s then q.2 else q.1) p

/-- The elements that exist in the encoding of `I`. -/
def Valid (I : Problem.Instance) : Elem → Prop
  | .pair i => i < I.length
  | .node i s p => (nodeAt I i s p).isSome
  | .bit i s p j => ∃ u, nodeAt I i s p = some u ∧ j < Problem.bitLength (rootLabel u)

section Lists

theorem sub_append (t : Problem.Tree) (q : List ℕ) :
    ∀ q' : List ℕ, sub t (q ++ q') = (sub t q').bind fun u => sub u q := by
  induction q with
  | nil => intro q'; simp [sub]
  | cons k q ih => intro q'; simp [sub, ih, Option.bind_assoc]

theorem sub_node_concat (a : ℕ) (cs : List Problem.Tree) (q : List ℕ) (m : ℕ) :
    sub (.node a cs) (q ++ [m]) = cs[m]?.bind fun u => sub u q := by
  rw [sub_append]; simp [sub, subtrees]

theorem mem_forestElems (i : ℕ) (s : Bool) (p : List ℕ) (e : Elem) :
    ∀ (k : ℕ) (cs : List Problem.Tree), e ∈ forestElems i s p k cs ↔
      ∃ (m : ℕ) (hm : m < cs.length), e ∈ treeElems i s ((k + m) :: p) cs[m]
  | k, [] => by simp [forestElems]
  | k, c :: cs => by
    rw [forestElems, List.mem_append, mem_forestElems i s p e (k + 1) cs]
    constructor
    · rintro (h | ⟨m, hm, h⟩)
      · exact ⟨0, by simp, by simpa using h⟩
      · exact ⟨m + 1, by simpa using hm, by simpa [Nat.add_assoc, Nat.add_comm 1 m] using h⟩
    · rintro ⟨m, hm, h⟩
      cases m with
      | zero => left; simpa using h
      | succ m =>
        right
        exact ⟨m, by simpa using hm, by simpa [Nat.add_assoc, Nat.add_comm 1 m] using h⟩

/-- The elements of a tree whose root has address `p`. -/
def InTree (i : ℕ) (s : Bool) (p : List ℕ) (t : Problem.Tree) (e : Elem) : Prop :=
  (∃ q, (sub t q).isSome ∧ e = .node i s (q ++ p)) ∨
    ∃ q j u, sub t q = some u ∧ j < Problem.bitLength (rootLabel u) ∧ e = .bit i s (q ++ p) j

theorem mem_treeElems (i : ℕ) (s : Bool) :
    ∀ (t : Problem.Tree) (p : List ℕ) (e : Elem), e ∈ treeElems i s p t ↔ InTree i s p t e
  | .node a cs, p, e => by
    have ih : ∀ (m : ℕ) (hm : m < cs.length), e ∈ treeElems i s (m :: p) cs[m] ↔
        InTree i s (m :: p) cs[m] e := fun m hm => mem_treeElems i s cs[m] (m :: p) e
    rw [treeElems, List.mem_cons, List.mem_append, mem_forestElems]
    simp only [Nat.zero_add, ih, List.mem_map, List.mem_range]
    unfold InTree
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩ | ⟨m, hm, ⟨q, hq, rfl⟩ | ⟨q, j, u, hq, hj, rfl⟩⟩)
      · exact Or.inl ⟨[], by simp [sub], by simp⟩
      · exact Or.inr ⟨[], j, _, rfl, hj, by simp⟩
      · refine Or.inl ⟨q ++ [m], ?_, by simp⟩
        rw [sub_node_concat, List.getElem?_eq_getElem hm]
        simpa using hq
      · refine Or.inr ⟨q ++ [m], j, u, ?_, hj, by simp⟩
        rw [sub_node_concat, List.getElem?_eq_getElem hm]
        simpa using hq
    · rintro (⟨q, hq, rfl⟩ | ⟨q, j, u, hq, hj, rfl⟩)
      · rcases List.eq_nil_or_concat q with rfl | ⟨q', m, rfl⟩
        · exact Or.inl (by simp)
        · rw [List.concat_eq_append, sub_node_concat] at hq
          have hm : m < cs.length := by
            by_contra hm
            simp [List.getElem?_eq_none (Nat.le_of_not_lt hm)] at hq
          rw [List.getElem?_eq_getElem hm] at hq
          exact Or.inr (Or.inr ⟨m, hm, Or.inl ⟨q', by simpa using hq, by simp⟩⟩)
      · rcases List.eq_nil_or_concat q with rfl | ⟨q', m, rfl⟩
        · simp only [sub, Option.some.injEq] at hq
          subst hq
          exact Or.inr (Or.inl ⟨j, hj, by simp⟩)
        · rw [List.concat_eq_append, sub_node_concat] at hq
          have hm : m < cs.length := by
            by_contra hm
            simp [List.getElem?_eq_none (Nat.le_of_not_lt hm)] at hq
          rw [List.getElem?_eq_getElem hm] at hq
          exact Or.inr (Or.inr ⟨m, hm, Or.inr ⟨q', j, u, by simpa using hq, hj, by simp⟩⟩)
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem (List.getElem_mem hm)
  simp only [Problem.OTree.node.sizeOf_spec]
  omega


mutual
theorem length_treeElems (i : ℕ) (s : Bool) :
    ∀ (p : List ℕ) (t : Problem.Tree),
      (treeElems i s p t).length = Problem.OTree.size Problem.bitLength t
  | p, .node a cs => by
    simp only [treeElems, List.length_cons, List.length_append, List.length_map,
      List.length_range, length_forestElems, Problem.OTree.size]
    omega
theorem length_forestElems (i : ℕ) (s : Bool) :
    ∀ (p : List ℕ) (k : ℕ) (cs : List Problem.Tree),
      (forestElems i s p k cs).length = Problem.OTree.sizeList Problem.bitLength cs
  | p, k, [] => by simp [forestElems, Problem.OTree.sizeList]
  | p, k, c :: cs => by
    simp only [forestElems, List.length_append, length_treeElems, length_forestElems,
      Problem.OTree.sizeList]
end

theorem length_elemsFrom : ∀ (k : ℕ) (I : Problem.Instance),
    (elemsFrom k I).length = Problem.size I
  | k, [] => by simp [elemsFrom, Problem.size]
  | k, q :: I => by
    have := length_elemsFrom (k + 1) I
    simp only [elemsFrom, List.length_append, List.length_cons, length_treeElems] at this ⊢
    simp only [Problem.size, List.map_cons, List.sum_cons] at this ⊢
    omega

/-- The pair index of an element. -/
def Elem.idx : Elem → ℕ
  | .pair i => i
  | .node i _ _ => i
  | .bit i _ _ _ => i

/-- The side of a node or digit element. -/
def Elem.side : Elem → Option Bool
  | .pair _ => none
  | .node _ s _ => some s
  | .bit _ s _ _ => some s

/-- The address of a node or digit element. -/
def Elem.addr : Elem → List ℕ
  | .pair _ => []
  | .node _ _ p => p
  | .bit _ _ p _ => p

theorem inTree_props {i : ℕ} {s : Bool} {p : List ℕ} {t : Problem.Tree} {e : Elem}
    (h : InTree i s p t e) : e.idx = i ∧ e.side = some s ∧ ∃ q, e.addr = q ++ p := by
  rcases h with ⟨q, -, rfl⟩ | ⟨q, j, u, -, -, rfl⟩
  · exact ⟨rfl, rfl, q, rfl⟩
  · exact ⟨rfl, rfl, q, rfl⟩

private theorem cons_addr_inj {q q' p : List ℕ} {a b : ℕ} (h : q ++ a :: p = q' ++ b :: p) :
    a = b := by
  have hl : q.length = q'.length := by
    have := congrArg List.length h
    simp at this
    omega
  have := (List.append_inj h hl).2
  simpa using this

theorem nodup_forestElems (i : ℕ) (s : Bool) (p : List ℕ) :
    ∀ (k : ℕ) (cs : List Problem.Tree),
      (∀ (m : ℕ) (hm : m < cs.length) (p' : List ℕ), (treeElems i s p' cs[m]).Nodup) →
      (forestElems i s p k cs).Nodup
  | k, [], _ => by simp [forestElems]
  | k, c :: cs, h => by
    rw [forestElems, List.nodup_append]
    refine ⟨h 0 (by simp) _, nodup_forestElems i s p (k + 1) cs
      (fun m hm p' => h (m + 1) (by simpa using hm) p'), ?_⟩
    intro x hx y hy hxy
    subst hxy
    obtain ⟨m, hm, hy⟩ := (mem_forestElems i s p x (k + 1) cs).mp hy
    obtain ⟨-, -, q, hq⟩ := inTree_props ((mem_treeElems i s _ _ x).mp hx)
    obtain ⟨-, -, q', hq'⟩ := inTree_props ((mem_treeElems i s _ _ x).mp hy)
    have := cons_addr_inj (hq.symm.trans hq')
    omega

theorem nodup_treeElems (i : ℕ) (s : Bool) :
    ∀ (t : Problem.Tree) (p : List ℕ), (treeElems i s p t).Nodup
  | .node a cs, p => by
    have ih : ∀ (m : ℕ) (hm : m < cs.length) (p' : List ℕ), (treeElems i s p' cs[m]).Nodup :=
      fun m hm p' => nodup_treeElems i s cs[m] p'
    have hlong : ∀ x ∈ forestElems i s p 0 cs, p.length < x.addr.length := by
      intro x hx
      obtain ⟨m, hm, hx⟩ := (mem_forestElems i s p x 0 cs).mp hx
      obtain ⟨-, -, q, hq⟩ := inTree_props ((mem_treeElems i s _ _ x).mp hx)
      rw [hq]
      simp only [List.length_append, List.length_cons]
      omega
    rw [treeElems, List.nodup_cons, List.nodup_append]
    refine ⟨?_, ?_, nodup_forestElems i s p 0 cs ih, ?_⟩
    · rw [List.mem_append, not_or]
      refine ⟨by simp, fun h => ?_⟩
      have := hlong _ h
      simp [Elem.addr] at this
    · exact (List.nodup_range).map fun j j' h => by simpa using h
    · intro x hx y hy hxy
      subst hxy
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
      have := hlong _ hy
      simp [Elem.addr] at this
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem (List.getElem_mem hm)
  simp only [Problem.OTree.node.sizeOf_spec]
  omega

theorem mem_elemsFrom (e : Elem) : ∀ (k : ℕ) (I : Problem.Instance),
    e ∈ elemsFrom k I ↔ ∃ (i : ℕ) (hi : i < I.length),
      e = .pair (k + i) ∨ InTree (k + i) false [] I[i].1 e ∨ InTree (k + i) true [] I[i].2 e
  | k, [] => by simp [elemsFrom]
  | k, q :: I => by
    rw [elemsFrom, List.mem_append, List.mem_cons, List.mem_append, mem_treeElems,
      mem_treeElems, mem_elemsFrom e (k + 1) I]
    constructor
    · rintro ((h | h | h) | ⟨i, hi, h⟩)
      · exact ⟨0, by simp, Or.inl (by simpa using h)⟩
      · exact ⟨0, by simp, Or.inr (Or.inl (by simpa using h))⟩
      · exact ⟨0, by simp, Or.inr (Or.inr (by simpa using h))⟩
      · exact ⟨i + 1, by simpa using hi, by simpa [Nat.add_assoc, Nat.add_comm 1 i] using h⟩
    · rintro ⟨i, hi, h⟩
      cases i with
      | zero =>
        left
        rcases h with h | h | h
        · exact Or.inl (by simpa using h)
        · exact Or.inr (Or.inl (by simpa using h))
        · exact Or.inr (Or.inr (by simpa using h))
      | succ i =>
        right
        exact ⟨i, by simpa using hi, by simpa [Nat.add_assoc, Nat.add_comm 1 i] using h⟩

theorem idx_of_mem_elemsFrom {e : Elem} {k : ℕ} {I : Problem.Instance}
    (h : e ∈ elemsFrom k I) : k ≤ e.idx := by
  obtain ⟨i, hi, h' | h' | h'⟩ := (mem_elemsFrom e k I).mp h
  · subst h'; simp [Elem.idx]
  · rw [(inTree_props h').1]; omega
  · rw [(inTree_props h').1]; omega

theorem nodup_elemsFrom : ∀ (k : ℕ) (I : Problem.Instance), (elemsFrom k I).Nodup
  | k, [] => by simp [elemsFrom]
  | k, q :: I => by
    rw [elemsFrom, List.nodup_append, List.nodup_cons, List.nodup_append]
    refine ⟨⟨?_, ⟨nodup_treeElems _ _ _ _, nodup_treeElems _ _ _ _, ?_⟩⟩,
      nodup_elemsFrom (k + 1) I, ?_⟩
    · rw [List.mem_append, mem_treeElems, mem_treeElems]
      rintro (h | h) <;> simpa [Elem.side] using (inTree_props h).2.1
    · intro x hx y hy hxy
      subst hxy
      have h1 := (inTree_props ((mem_treeElems _ _ _ _ _).mp hx)).2.1
      have h2 := (inTree_props ((mem_treeElems _ _ _ _ _).mp hy)).2.1
      rw [h1] at h2
      simp at h2
    · intro x hx y hy hxy
      subst hxy
      have h2 := idx_of_mem_elemsFrom hy
      have h1 : x.idx = k := by
        rcases List.mem_cons.mp hx with h | h
        · subst h; rfl
        · rcases List.mem_append.mp h with h | h
          · exact (inTree_props ((mem_treeElems _ _ _ _ _).mp h)).1
          · exact (inTree_props ((mem_treeElems _ _ _ _ _).mp h)).1
      omega

/-- The elements of the encoding are the valid elements. -/
theorem mem_elems (I : Problem.Instance) (e : Elem) : e ∈ elems I ↔ Valid I e := by
  rw [elems, mem_elemsFrom]
  cases e with
  | pair i =>
    simp only [Valid, Nat.zero_add, Elem.pair.injEq, InTree]
    constructor
    · rintro ⟨i', hi', rfl | h | h⟩
      · exact hi'
      · rcases h with ⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;> cases h
      · rcases h with ⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;> cases h
    · intro hi
      exact ⟨i, hi, Or.inl rfl⟩
  | node i s p =>
    simp only [Valid, nodeAt, Nat.zero_add, InTree, List.append_nil, reduceCtorEq, false_or,
      Elem.node.injEq, and_false, exists_false, or_false]
    constructor
    · rintro ⟨i', hi', ⟨q, hq, rfl, rfl, rfl⟩ | ⟨q, hq, rfl, rfl, rfl⟩⟩
      · simpa [List.getElem?_eq_getElem hi'] using hq
      · simpa [List.getElem?_eq_getElem hi'] using hq
    · intro h
      have hi : i < I.length := by
        by_contra hi
        simp [List.getElem?_eq_none (Nat.le_of_not_lt hi)] at h
      rw [List.getElem?_eq_getElem hi] at h
      cases s
      · exact ⟨i, hi, Or.inl ⟨p, by simpa using h, rfl, rfl, rfl⟩⟩
      · exact ⟨i, hi, Or.inr ⟨p, by simpa using h, rfl, rfl, rfl⟩⟩
  | bit i s p j =>
    simp only [Valid, nodeAt, Nat.zero_add, InTree, List.append_nil, reduceCtorEq, false_or,
      Elem.bit.injEq, and_false, exists_false]
    constructor
    · rintro ⟨i', hi', ⟨q, j', u, hq, hj, rfl, rfl, rfl, rfl⟩ |
        ⟨q, j', u, hq, hj, rfl, rfl, rfl, rfl⟩⟩
      · exact ⟨u, by simpa [List.getElem?_eq_getElem hi'] using hq, hj⟩
      · exact ⟨u, by simpa [List.getElem?_eq_getElem hi'] using hq, hj⟩
    · rintro ⟨u, h, hj⟩
      have hi : i < I.length := by
        by_contra hi
        simp [List.getElem?_eq_none (Nat.le_of_not_lt hi)] at h
      rw [List.getElem?_eq_getElem hi] at h
      cases s
      · exact ⟨i, hi, Or.inl ⟨p, j, u, by simpa using h, hj, rfl, rfl, rfl, rfl⟩⟩
      · exact ⟨i, hi, Or.inr ⟨p, j, u, by simpa using h, hj, rfl, rfl, rfl, rfl⟩⟩

end Lists


/-- Pair elements. -/
def ePair : Elem → Bool
  | .pair _ => true
  | _ => false

/-- Node elements. -/
def eNode : Elem → Bool
  | .node .. => true
  | _ => false

/-- Digit elements. -/
def eBit : Elem → Bool
  | .bit .. => true
  | _ => false

/-- A pair and the root of its source tree. -/
def eSrc : Elem → Elem → Bool
  | .pair i, .node i' s p => decide (i = i' ∧ s = false ∧ p = [])
  | _, _ => false

/-- A pair and the root of its target tree. -/
def eTgt : Elem → Elem → Bool
  | .pair i, .node i' s p => decide (i = i' ∧ s = true ∧ p = [])
  | _, _ => false

/-- A node and a node strictly below it in the same tree. -/
def eAnc : Elem → Elem → Bool
  | .node i s p, .node i' s' p' => decide (i = i' ∧ s = s' ∧ p <:+ p' ∧ p.length < p'.length)
  | _, _ => false

/-- A node and one of its children. -/
def eChild : Elem → Elem → Bool
  | .node i s p, .node i' s' (_ :: p') => decide (i = i' ∧ s = s' ∧ p = p')
  | _, _ => false

/-- Two children of the same node, the first one before the second one. -/
def eSib : Elem → Elem → Bool
  | .node i s (k :: p), .node i' s' (k' :: p') => decide (i = i' ∧ s = s' ∧ p = p' ∧ k < k')
  | _, _ => false

/-- A node and one of the digits of its label. -/
def eBitOf : Elem → Elem → Bool
  | .node i s p, .bit i' s' p' _ => decide (i = i' ∧ s = s' ∧ p = p')
  | _, _ => false

/-- Two digits of the same label, the first one less significant. -/
def eBitLt : Elem → Elem → Bool
  | .bit i s p j, .bit i' s' p' j' => decide (i = i' ∧ s = s' ∧ p = p' ∧ j < j')
  | _, _ => false

/-- The digits equal to `1`: the digit of weight `2 ^ j` of the label of the node. -/
def eOne (I : Problem.Instance) : Elem → Bool
  | .bit i s p j =>
    match nodeAt I i s p with
    | some u => (rootLabel u).testBit j
    | none => false
  | _ => false

/-- The elements of the encoding of an instance, as a finite set. -/
def elemsFinset (I : Problem.Instance) : Finset Elem :=
  ⟨elems I, nodup_elemsFrom 0 I⟩

theorem mem_elemsFinset (I : Problem.Instance) (e : Elem) : e ∈ elemsFinset I ↔ Valid I e :=
  (Multiset.mem_coe).trans (mem_elems I e)

/-- The universe of the encoding of an instance. -/
abbrev Univ (I : Problem.Instance) : Type := {e : Elem // e ∈ elemsFinset I}

/-- The relations of the encoding of an instance. -/
def encRel (I : Problem.Instance) : {n : ℕ} → Spec.L.Relations n → (Fin n → Univ I) → Bool
  | _, .pair, x => ePair (x 0).1
  | _, .node, x => eNode (x 0).1
  | _, .bit, x => eBit (x 0).1
  | _, .src, x => eSrc (x 0).1 (x 1).1
  | _, .tgt, x => eTgt (x 0).1 (x 1).1
  | _, .anc, x => eAnc (x 0).1 (x 1).1
  | _, .child, x => eChild (x 0).1 (x 1).1
  | _, .sib, x => eSib (x 0).1 (x 1).1
  | _, .bitOf, x => eBitOf (x 0).1 (x 1).1
  | _, .bitLt, x => eBitLt (x 0).1 (x 1).1
  | _, .one, x => eOne I (x 0).1

/-- The universe of the encoding of an instance has `Problem.size I` elements. -/
theorem card_univ (I : Problem.Instance) : Nat.card (Univ I) = Problem.size I := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact length_elemsFrom 0 I

/-- The encoding of instances: pair, node and digit elements, with exactly
`Problem.size I` elements. -/
abbrev encoding : Encoding Spec.L Problem.Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R x => encRel I R x
  card_le := Encoding.linear_bound (c := 1) fun I => by rw [card_univ]; omega
  le_card := Encoding.linear_bound (c := 1) fun I => by rw [card_univ]; omega

/-- The size of the encoding is the size of `Problem.lean`. -/
theorem encoding_size : encoding.size = Problem.size := rfl

/-- The structure of the encoding of an instance. -/
instance univStructure (I : Problem.Instance) : Spec.L.Structure (Univ I) := encoding.str I

section EncodedPredicates

variable {I : Problem.Instance}

@[simp] theorem univ_relMap {n : ℕ} (R : Spec.L.Relations n) (x : Fin n → Univ I) :
    RelMap R x ↔ encRel I R x = true := Iff.rfl

@[simp] theorem enc_pair (x : Univ I) : encRel I ttPair ![x] = ePair x.1 := rfl
@[simp] theorem enc_node (x : Univ I) : encRel I ttNode ![x] = eNode x.1 := rfl
@[simp] theorem enc_bit (x : Univ I) : encRel I ttBit ![x] = eBit x.1 := rfl
@[simp] theorem enc_src (x y : Univ I) : encRel I ttSrc ![x, y] = eSrc x.1 y.1 := rfl
@[simp] theorem enc_tgt (x y : Univ I) : encRel I ttTgt ![x, y] = eTgt x.1 y.1 := rfl
@[simp] theorem enc_anc (x y : Univ I) : encRel I ttAnc ![x, y] = eAnc x.1 y.1 := rfl
@[simp] theorem enc_child (x y : Univ I) : encRel I ttChild ![x, y] = eChild x.1 y.1 := rfl
@[simp] theorem enc_sib (x y : Univ I) : encRel I ttSib ![x, y] = eSib x.1 y.1 := rfl
@[simp] theorem enc_bitOf (x y : Univ I) : encRel I ttBitOf ![x, y] = eBitOf x.1 y.1 := rfl
@[simp] theorem enc_bitLt (x y : Univ I) : encRel I ttBitLt ![x, y] = eBitLt x.1 y.1 := rfl
@[simp] theorem enc_one (x : Univ I) : encRel I ttOne ![x] = eOne I x.1 := rfl

end EncodedPredicates


section Validity

variable {I : Problem.Instance}

theorem nodeAt_append (i : ℕ) (s : Bool) (q p : List ℕ) :
    nodeAt I i s (q ++ p) = (nodeAt I i s p).bind fun u => sub u q := by
  simp only [nodeAt, sub_append, Option.bind_assoc]

theorem nodeAt_cons (i : ℕ) (s : Bool) (k : ℕ) (p : List ℕ) :
    nodeAt I i s (k :: p) = (nodeAt I i s p).bind fun u => (subtrees u)[k]? := by
  simp only [nodeAt, sub, Option.bind_assoc]

theorem valid_node_of_suffix {i : ℕ} {s : Bool} {p p' : List ℕ} (h : Valid I (.node i s p'))
    (hs : p <:+ p') : Valid I (.node i s p) := by
  obtain ⟨q, rfl⟩ := hs
  simp only [Valid, nodeAt_append] at h ⊢
  cases hn : nodeAt I i s p with
  | none => simp [hn] at h
  | some u => simp

theorem valid_root {i : ℕ} (s : Bool) (hi : i < I.length) : Valid I (.node i s []) := by
  simp [Valid, nodeAt, sub, List.getElem?_eq_getElem hi]

theorem valid_pair_of_node {i : ℕ} {s : Bool} {p : List ℕ} (h : Valid I (.node i s p)) :
    Valid I (.pair i) := by
  simp only [Valid, nodeAt] at h ⊢
  by_contra hi
  simp [List.getElem?_eq_none (Nat.le_of_not_lt hi)] at h

theorem valid_node_of_bit {i : ℕ} {s : Bool} {p : List ℕ} {j : ℕ} (h : Valid I (.bit i s p j)) :
    Valid I (.node i s p) := by
  obtain ⟨u, hu, -⟩ := h
  simp [Valid, hu]

theorem bitLength_pos (a : ℕ) : 0 < Problem.bitLength a := by
  simp [Problem.bitLength]

/-- An element of the universe, from an element of `Elem` and its validity. -/
def mkU (e : Elem) (h : Valid I e) : encoding.Univ I := ⟨e, (mem_elemsFinset I e).mpr h⟩

theorem valid_of_univ (x : encoding.Univ I) : Valid I x.1 := (mem_elemsFinset I x.1).mp x.2

end Validity

section Clauses
variable (I : Problem.Instance)

theorem enc_root_unique : ∀ r p p' : encoding.Univ I, (Src p r → Src p' r → p = p') ∧
    (Tgt p r → Tgt p' r → p = p') ∧ ¬(Src p r ∧ Tgt p' r) := by
  rintro ⟨r, _⟩ ⟨p, _⟩ ⟨p', _⟩
  rcases r with _ | ⟨i, s, q⟩ | _ <;> rcases p with _ | ⟨_, _, _⟩ | _ <;>
    rcases p' with _ | ⟨_, _, _⟩ | _ <;> simp [eSrc, eTgt]
  exact ⟨fun ha _ _ hb _ _ => ha.trans hb.symm, fun ha _ _ hb _ _ => ha.trans hb.symm,
    fun _ h1 _ _ h2 => by rw [h1] at h2; exact absurd h2 (by decide)⟩

theorem enc_anc_total : ∀ u u' v : encoding.Univ I, Anc u v → Anc u' v →
    u = u' ∨ Anc u u' ∨ Anc u' u := by
  rintro ⟨u, _⟩ ⟨u', _⟩ ⟨v, _⟩ h1 h2
  rcases u with _ | ⟨i, s, p⟩ | _ <;> rcases u' with _ | ⟨i', s', p'⟩ | _ <;>
    rcases v with _ | ⟨i'', s'', p''⟩ | _ <;> simp [eAnc] at h1 h2 ⊢
  obtain ⟨rfl, rfl, h1, h1'⟩ := h1
  obtain ⟨rfl, rfl, h2, h2'⟩ := h2
  simp only [true_and]
  rcases List.suffix_or_suffix_of_suffix h1 h2 with h | h
  · by_cases hl : p.length = p'.length
    · exact Or.inl (h.eq_of_length hl)
    · exact Or.inr (Or.inl ⟨h, by have := h.length_le; omega⟩)
  · by_cases hl : p.length = p'.length
    · exact Or.inl (h.eq_of_length hl.symm).symm
    · exact Or.inr (Or.inr ⟨h, by have := h.length_le; omega⟩)

theorem enc_child_iff : ∀ u v : encoding.Univ I,
    Child u v ↔ Anc u v ∧ ∀ w, ¬(Anc u w ∧ Anc w v) := by
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  rcases u with _ | ⟨i, s, p⟩ | _ <;> rcases v with _ | ⟨i', s', _ | ⟨k, t⟩⟩ | _ <;>
    simp [eChild, eAnc]
  constructor
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨⟨rfl, rfl, List.suffix_cons _ _, le_refl _⟩, ?_⟩
    intro a _ h1
    rcases a with _ | ⟨i'', s'', p''⟩ | _ <;> simp at h1 ⊢
    intro _ _ _
    omega
  · rintro ⟨⟨rfl, rfl, hs, hl⟩, hno⟩
    refine ⟨rfl, rfl, ?_⟩
    by_contra hne
    have hst : p <:+ t := by
      rcases List.suffix_cons_iff.mp hs with h | h
      · subst h; simp at hl
      · exact h
    have hlt : p.length < t.length := by
      have := hst.length_le
      by_contra h'
      exact hne (hst.eq_of_length (by omega))
    have := hno (.node i s t) ((mem_elemsFinset _ _).mpr
      (valid_node_of_suffix ((mem_elemsFinset _ _).mp hv) (List.suffix_cons _ _)))
    simp [hst, hlt, List.suffix_cons] at this

theorem enc_sib_dom : ∀ v w : encoding.Univ I, Sib v w → ∃ u, Child u v ∧ Child u w := by
  rintro ⟨v, hv⟩ ⟨w, hw⟩ h
  rcases v with _ | ⟨i, s, _ | ⟨k, t⟩⟩ | _ <;> rcases w with _ | ⟨i', s', _ | ⟨k', t'⟩⟩ | _ <;>
    simp [eSib] at h
  obtain ⟨rfl, rfl, rfl, -⟩ := h
  exact ⟨mkU (.node i s t) (valid_node_of_suffix ((mem_elemsFinset _ _).mp hv)
    (List.suffix_cons _ _)), by simp [mkU, eChild], by simp [mkU, eChild]⟩

theorem enc_sib_trans : ∀ u v w : encoding.Univ I, Sib u v → Sib v w → Sib u w := by
  rintro ⟨u, _⟩ ⟨v, _⟩ ⟨w, _⟩ h1 h2
  rcases u with _ | ⟨i, s, _ | ⟨k, p⟩⟩ | _ <;> rcases v with _ | ⟨i', s', _ | ⟨k', p'⟩⟩ | _ <;>
    rcases w with _ | ⟨i'', s'', _ | ⟨k'', p''⟩⟩ | _ <;> simp [eSib] at h1 h2 ⊢
  obtain ⟨rfl, rfl, rfl, h1⟩ := h1
  obtain ⟨rfl, rfl, rfl, h2⟩ := h2
  simp only [true_and]
  omega

theorem enc_sib_total : ∀ u v w : encoding.Univ I, Child u v → Child u w →
    v = w ∨ Sib v w ∨ Sib w v := by
  rintro ⟨u, _⟩ ⟨v, _⟩ ⟨w, _⟩ h1 h2
  rcases u with _ | ⟨i, s, p⟩ | _ <;> rcases v with _ | ⟨i', s', _ | ⟨k', p'⟩⟩ | _ <;>
    rcases w with _ | ⟨i'', s'', _ | ⟨k'', p''⟩⟩ | _ <;> simp [eChild] at h1 h2
  obtain ⟨rfl, rfl, rfl⟩ := h1
  obtain ⟨rfl, rfl, rfl⟩ := h2
  simp [eSib]
  omega

theorem enc_bitLt_dom : ∀ b c : encoding.Univ I, BitLt b c → ∃ v, BitOf v b ∧ BitOf v c := by
  rintro ⟨b, hb⟩ ⟨c, _⟩ h
  rcases b with _ | _ | ⟨i, s, p, j⟩ <;> rcases c with _ | _ | ⟨i', s', p', j'⟩ <;>
    simp [eBitLt] at h
  obtain ⟨rfl, rfl, rfl, -⟩ := h
  exact ⟨mkU (.node i s p) (valid_node_of_bit ((mem_elemsFinset _ _).mp hb)),
    by simp [mkU, eBitOf], by simp [mkU, eBitOf]⟩

theorem enc_bitLt_trans : ∀ b c d : encoding.Univ I, BitLt b c → BitLt c d → BitLt b d := by
  rintro ⟨b, _⟩ ⟨c, _⟩ ⟨d, _⟩ h1 h2
  rcases b with _ | _ | ⟨i, s, p, j⟩ <;> rcases c with _ | _ | ⟨i', s', p', j'⟩ <;>
    rcases d with _ | _ | ⟨i'', s'', p'', j''⟩ <;> simp [eBitLt] at h1 h2 ⊢
  obtain ⟨rfl, rfl, rfl, h1⟩ := h1
  obtain ⟨rfl, rfl, rfl, h2⟩ := h2
  simp only [true_and]
  omega

theorem enc_bitLt_total : ∀ v b c : encoding.Univ I, BitOf v b → BitOf v c →
    b = c ∨ BitLt b c ∨ BitLt c b := by
  rintro ⟨v, _⟩ ⟨b, _⟩ ⟨c, _⟩ h1 h2
  rcases v with _ | ⟨i, s, p⟩ | _ <;> rcases b with _ | _ | ⟨i', s', p', j'⟩ <;>
    rcases c with _ | _ | ⟨i'', s'', p'', j''⟩ <;> simp [eBitOf] at h1 h2
  obtain ⟨rfl, rfl, rfl⟩ := h1
  obtain ⟨rfl, rfl, rfl⟩ := h2
  simp [eBitLt]
  omega

theorem enc_top_one : ∀ v b : encoding.Univ I, BitOf v b → (∀ c, BitOf v c → ¬BitLt b c) →
    One b ∨ ∀ c, BitOf v c → c = b := by
  rintro ⟨v, hv⟩ ⟨b, hb⟩ h htop
  rcases v with _ | ⟨i, s, p⟩ | _ <;> rcases b with _ | _ | ⟨i', s', p', j⟩ <;> simp [eBitOf] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨u, hu, hj⟩ : Valid I (.bit i s p j) := (mem_elemsFinset _ _).mp hb
  have hmax : j + 1 = Problem.bitLength (rootLabel u) := by
    by_contra hne
    apply htop (mkU (.bit i s p (j + 1)) ⟨u, hu, by omega⟩)
    · simp [mkU, eBitOf]
    · simp [mkU, eBitLt]
  by_cases ha : rootLabel u = 0
  · right
    rintro ⟨c, hc⟩ hbc
    rcases c with _ | _ | ⟨i'', s'', p'', j''⟩ <;> simp [eBitOf] at hbc
    obtain ⟨rfl, rfl, rfl⟩ := hbc
    obtain ⟨u', hu', hj'⟩ : Valid I (.bit i s p j'') := (mem_elemsFinset _ _).mp hc
    rw [hu] at hu'
    cases hu'
    simp only [ha, Problem.bitLength, Nat.log_zero_right] at hj hj' hmax
    simp only [Subtype.mk.injEq, Elem.bit.injEq, true_and]
    omega
  · left
    have hj : j = Nat.log 2 (rootLabel u) := by
      simp only [Problem.bitLength] at hmax
      omega
    subst hj
    simp only [univ_relMap, enc_one, eOne, hu]
    rw [← Nat.log2_eq_log_two]
    exact Nat.testBit_log2 ha

end Clauses

/-- The encoding of an instance is well-formed. -/
theorem wf_encoding (I : Problem.Instance) : WF (encoding.Univ I) where
  sorts := by
    rintro ⟨e, he⟩
    cases e <;> simp [ePair, eNode, eBit]
  src_dom := by
    rintro ⟨e, he⟩ ⟨e', he'⟩ h
    cases e <;> cases e' <;> simp [eSrc] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨rfl, rfl, fun ⟨z, _⟩ => ?_⟩
    cases z <;> simp [eAnc]
  tgt_dom := by
    rintro ⟨e, he⟩ ⟨e', he'⟩ h
    cases e <;> cases e' <;> simp [eTgt] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨rfl, rfl, fun ⟨z, _⟩ => ?_⟩
    cases z <;> simp [eAnc]
  src_fun := by
    rintro ⟨e, he⟩ hp
    cases e <;> simp [ePair] at hp
    case pair i =>
    have hi : i < I.length := valid_of_univ ⟨_, he⟩
    refine ⟨mkU (.node i false []) (valid_root false hi), by simp [mkU, eSrc], ?_⟩
    rintro ⟨e', he'⟩ h
    cases e' <;> simp [eSrc] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  tgt_fun := by
    rintro ⟨e, he⟩ hp
    cases e <;> simp [ePair] at hp
    case pair i =>
    have hi : i < I.length := valid_of_univ ⟨_, he⟩
    refine ⟨mkU (.node i true []) (valid_root true hi), by simp [mkU, eTgt], ?_⟩
    rintro ⟨e', he'⟩ h
    cases e' <;> simp [eTgt] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  root := by
    rintro ⟨e, he⟩ hn hroot
    cases e <;> simp [eNode] at hn
    case node i s p =>
    have hv : Valid I (.node i s p) := valid_of_univ ⟨_, he⟩
    have hp : p = [] := by
      by_contra hp
      apply hroot (mkU (.node i s []) (valid_node_of_suffix hv (List.nil_suffix)))
      simp [mkU, eAnc, List.length_pos_iff.mpr hp]
    subst hp
    have hi : i < I.length := valid_pair_of_node hv
    cases s
    · exact Or.inl ⟨mkU (.pair i) hi, by simp [mkU, eSrc]⟩
    · exact Or.inr ⟨mkU (.pair i) hi, by simp [mkU, eTgt]⟩
  root_unique := enc_root_unique I
  anc_dom := by
    rintro ⟨e, _⟩ ⟨e', _⟩ h
    cases e <;> cases e' <;> simp [eAnc, eNode] at h ⊢
  anc_irrefl := by
    rintro ⟨e, _⟩
    cases e <;> simp [eAnc]
  anc_trans := by
    rintro ⟨u, _⟩ ⟨v, _⟩ ⟨w, _⟩ h1 h2
    cases u <;> cases v <;> cases w <;> simp [eAnc] at h1 h2 ⊢
    obtain ⟨rfl, rfl, h1, h1'⟩ := h1
    obtain ⟨rfl, rfl, h2, h2'⟩ := h2
    exact ⟨rfl, rfl, h1.trans h2, by omega⟩
  anc_total := enc_anc_total I
  child_iff := enc_child_iff I
  sib_dom := enc_sib_dom I
  sib_irrefl := by
    rintro ⟨v, _⟩
    rcases v with _ | ⟨i, s, _ | ⟨k, p⟩⟩ | _ <;> simp [eSib]
  sib_trans := enc_sib_trans I
  sib_total := enc_sib_total I
  bitOf_dom := by
    rintro ⟨v, _⟩ ⟨b, _⟩ h
    cases v <;> cases b <;> simp [eBitOf, eNode, eBit] at h ⊢
  bit_owner := by
    rintro ⟨b, hb⟩ h
    cases b <;> simp [eBit] at h
    case bit i s p j =>
    refine ⟨mkU (.node i s p) (valid_node_of_bit (valid_of_univ ⟨_, hb⟩)), by simp [mkU, eBitOf],
      ?_⟩
    rintro ⟨v, _⟩ hv
    cases v <;> simp [eBitOf] at hv
    obtain ⟨rfl, rfl, rfl⟩ := hv
    rfl
  bitLt_dom := enc_bitLt_dom I
  bitLt_irrefl := by
    rintro ⟨b, _⟩
    cases b <;> simp [eBitLt]
  bitLt_trans := enc_bitLt_trans I
  bitLt_total := enc_bitLt_total I
  one_dom := by
    rintro ⟨b, _⟩ h
    cases b <;> simp [eOne, eBit] at h ⊢
  has_bit := by
    rintro ⟨v, hv⟩ h
    cases v <;> simp [eNode] at h
    case node i s p =>
    have hv' : Valid I (.node i s p) := valid_of_univ ⟨_, hv⟩
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hv'
    exact ⟨mkU (.bit i s p 0) ⟨u, hu, bitLength_pos _⟩, by simp [mkU, eBitOf]⟩
  top_one := enc_top_one I

/-! ### The encoded structure represents the instance -/

theorem bitsValue_of_list {A : Type} [Spec.L.Structure A] (a : ℕ) :
    ∀ (l : List A) (k : ℕ), (∀ (j : ℕ) (h : j < l.length), One l[j] ↔ a.testBit (k + j) = true) →
      BitsValue l (a / 2 ^ k % 2 ^ l.length)
  | [], k, _ => by rw [List.length_nil, Nat.pow_zero, Nat.mod_one]; exact .nil
  | b :: l, k, h => by
    have ih := bitsValue_of_list a l (k + 1) fun j hj => by
      have := h (j + 1) (by simpa using hj)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
    have hdiv : a / 2 ^ (k + 1) = a / 2 ^ k / 2 := by
      rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
    have hval : a / 2 ^ k % 2 ^ (b :: l).length =
        2 * (a / 2 ^ (k + 1) % 2 ^ l.length) + a / 2 ^ k % 2 := by
      rw [List.length_cons, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mod_mul, hdiv]
      omega
    have hb := h 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero, Nat.testBit_eq_decide_div_mod_eq,
      decide_eq_true_eq] at hb
    rw [hval]
    by_cases h1 : a / 2 ^ k % 2 = 1
    · rw [h1]
      exact .one (hb.mpr h1) ih
    · have h0 : a / 2 ^ k % 2 = 0 := by omega
      rw [h0, Nat.add_zero]
      exact .zero (fun h' => h1 (hb.mp h')) ih

section Represents

variable {I : Problem.Instance}

theorem nodeAt_child {i : ℕ} {s : Bool} {p : List ℕ} {a : ℕ} {cs : List Problem.Tree}
    (h : nodeAt I i s p = some (.node a cs)) (m : ℕ) (hm : m < cs.length) :
    nodeAt I i s (m :: p) = some cs[m] := by
  rw [nodeAt_cons, h]
  simp [subtrees, List.getElem?_eq_getElem hm]

theorem labelIs_enc {i : ℕ} {s : Bool} {p : List ℕ} {u : Problem.Tree}
    (h : nodeAt I i s p = some u) :
    LabelIs (mkU (.node i s p) (by simp [Valid, h]) : encoding.Univ I) (rootLabel u) := by
  refine ⟨List.ofFn fun j : Fin (Problem.bitLength (rootLabel u)) =>
    mkU (.bit i s p j) ⟨u, h, j.isLt⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [List.pairwise_ofFn]
    intro j j' hjj
    simp [mkU, eBitLt, hjj]
  · rintro ⟨e, he⟩
    rw [List.mem_ofFn]
    constructor
    · rintro ⟨j, hj⟩
      rw [← hj]
      simp [mkU, eBitOf]
    · intro hb
      rcases e with _ | _ | ⟨i', s', p', j'⟩ <;> simp [mkU, eBitOf] at hb
      obtain ⟨rfl, rfl, rfl⟩ := hb
      obtain ⟨u', hu', hj'⟩ : Valid I (.bit i s p j') := (mem_elemsFinset _ _).mp he
      rw [h] at hu'
      cases hu'
      exact ⟨⟨j', hj'⟩, rfl⟩
  · have hlt : rootLabel u < 2 ^ Problem.bitLength (rootLabel u) :=
      Nat.lt_pow_succ_log_self (by norm_num) _
    have := bitsValue_of_list (A := encoding.Univ I) (rootLabel u)
      (List.ofFn fun j : Fin (Problem.bitLength (rootLabel u)) =>
        mkU (.bit i s p j) ⟨u, h, j.isLt⟩) 0 (fun j hj => by
          simp [mkU, eOne, h])
    simpa [Nat.mod_eq_of_lt hlt] using this

theorem treeAt_enc : ∀ (u : Problem.Tree) (i : ℕ) (s : Bool) (p : List ℕ)
    (h : nodeAt I i s p = some u),
    TreeAt (mkU (.node i s p) (by simp [Valid, h]) : encoding.Univ I) u
  | .node a cs, i, s, p, h => by
    refine .mk _ a (List.ofFn fun m : Fin cs.length =>
        mkU (.node i s (m :: p)) (by simp [Valid, nodeAt_child h m m.isLt])) cs
      (labelIs_enc h) ⟨?_, ?_⟩ (by simp) fun m h₁ h₂ => ?_
    · rw [List.pairwise_ofFn]
      intro m m' hmm
      simp [mkU, eSib, hmm]
    · rintro ⟨e, he⟩
      rw [List.mem_ofFn]
      constructor
      · rintro ⟨m, hm⟩
        rw [← hm]
        simp [mkU, eChild]
      · intro hc
        rcases e with _ | ⟨i', s', _ | ⟨k, p'⟩⟩ | _ <;> simp [mkU, eChild] at hc
        obtain ⟨rfl, rfl, rfl⟩ := hc
        have hv : Valid I (.node i s (k :: p)) := (mem_elemsFinset _ _).mp he
        simp only [Valid, nodeAt_cons, h, Option.bind_some, subtrees] at hv
        have hk : k < cs.length := by
          by_contra hk
          simp [List.getElem?_eq_none (Nat.le_of_not_lt hk)] at hv
        exact ⟨⟨k, hk⟩, rfl⟩
    · simp only [List.getElem_ofFn]
      exact treeAt_enc cs[m] i s (m :: p) (nodeAt_child h m h₂)
termination_by u => sizeOf u
decreasing_by
  have := List.sizeOf_lt_of_mem (List.getElem_mem h₂)
  simp only [Problem.OTree.node.sizeOf_spec]
  omega

theorem pairIs_enc {i : ℕ} (hi : i < I.length) :
    PairIs (mkU (.pair i) hi : encoding.Univ I) I[i] := by
  have h1 : nodeAt I i false [] = some I[i].1 := by
    simp [nodeAt, sub, List.getElem?_eq_getElem hi]
  have h2 : nodeAt I i true [] = some I[i].2 := by
    simp [nodeAt, sub, List.getElem?_eq_getElem hi]
  exact ⟨_, _, by simp [mkU, eSrc], by simp [mkU, eTgt], treeAt_enc _ i false [] h1,
    treeAt_enc _ i true [] h2⟩

/-- The encoding of an instance represents it. -/
theorem represents_enc (I : Problem.Instance) : Represents (encoding.Univ I) I := by
  refine ⟨fun q hq => ?_, fun x hx => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    exact ⟨mkU (.pair i) hi, by simp [mkU, ePair], pairIs_enc hi⟩
  · obtain ⟨e, he⟩ := x
    rcases e with i | _ | _ <;> simp [ePair] at hx
    have hi : i < I.length := (mem_elemsFinset _ _).mp he
    exact ⟨I[i], List.getElem_mem hi, pairIs_enc hi⟩

end Represents

/-- The encoding is faithful: an instance is a yes-instance exactly when its encoding is a
well-formed yes-instance of `Spec.problem`. -/
theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := by
  intro I
  have hwf := wf_encoding I
  have hrep := represents_enc I
  exact ⟨fun h => ⟨(realize_wfSentence _).mpr hwf, ⟨I, hrep, h⟩⟩,
    fun ⟨_, hp⟩ => (problem_iff hwf hrep).mp hp⟩

end Spec

/-- Proposition 7: LearningTreeTransformations is NP-hard, even when all examples are binary
trees and when fixing both `s = 3` and `r = 2`. -/
def MainStatement : Prop := DescriptiveComplexity.NP.Hard (Spec.wellFormed ⊓ Spec.problem)
