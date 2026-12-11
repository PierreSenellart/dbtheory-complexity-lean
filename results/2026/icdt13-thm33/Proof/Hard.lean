import Proof.Member
import Proof.HardSem
import DescriptiveComplexity.TransitiveClosureReach

/-!
# NL-hardness: a first-order reduction from REACH

A graph with marked sources and targets is encoded as a property graph: one
node per vertex, one edge per edge, the label `0` on sources and `1` on
targets. Identifiers are written in unary positions of a binary number: the
node of the vertex `a` has the single bit at the position of `a` in a first
block of positions, and the edge `(a, b)` has the bits of `a` in the first block
and of `b` in a second block, so that distinct vertices and distinct edges get
distinct identifiers. The reachability query (`GQLProof.reachQ`) then holds
exactly when some target is reachable from some source.

Tags: `0` node entries, `1` edge entries, `2` labels of sources, `3` labels of
targets, `4` and `5` the two blocks of positions; all live on pairs of
vertices, the diagonal except for edges.
-/

namespace GQLProof

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

/-- The input vocabulary, ordered. -/
abbrev SL : Language := Language.stGraph.sum Language.order

/-! ### The interpretation -/

/-- Equality of two variables. -/
noncomputable def eqv {α : Type} (a b : α) : SL.Formula α := Term.equal (Term.var a) (Term.var b)

/-- The domain formulas. -/
noncomputable def domF (t : Fin 6) : SL.Formula (Fin 2) :=
  if t = 1 then Relations.formula₂ sgEdgeO (Term.var 0) (Term.var 1)
  else if t = 2 then eqv 0 1 ⊓ Relations.formula₁ sgSourceO (Term.var 0)
  else if t = 3 then eqv 0 1 ⊓ Relations.formula₁ sgTargetO (Term.var 0)
  else eqv 0 1

/-- The defining formulas. -/
noncomputable def relF : ∀ {n : ℕ}, Language.propGraph.Relations n → (Fin n → Fin 6) →
    SL.Formula (Fin n × Fin 2)
  | _, .node => fun τ => if τ 0 = 0 then ⊤ else ⊥
  | _, .edge => fun τ => if τ 0 = 1 then ⊤ else ⊥
  | _, .prop => fun _ => ⊥
  | _, .label => fun τ => if τ 0 = 2 ∨ τ 0 = 3 then ⊤ else ⊥
  | _, .comp => fun _ => ⊥
  | _, .posn => fun τ => if τ 0 = 4 ∨ τ 0 = 5 then ⊤ else ⊥
  | _, .le => fun τ => if τ 0 < τ 1 then ⊤ else if τ 1 < τ 0 then ⊥ else
      ltF (0, 0) (1, 0) ⊔ (eqv (0, 0) (1, 0) ⊓ leF (0, 1) (1, 1))
  | _, .bitA => fun τ => if τ 1 = 4 ∧ τ 0 < 4 then eqv (0, 0) (1, 0)
      else if τ 0 = 1 ∧ τ 1 = 5 then eqv (0, 1) (1, 0) else ⊥
  | _, .bitB => fun τ => if τ 0 = 1 ∧ τ 1 = 4 then eqv (0, 0) (1, 0)
      else if τ 0 = 3 ∧ τ 1 = 4 then minF (1, 0) else ⊥
  | _, .bitC => fun τ => if τ 0 = 1 ∧ τ 1 = 4 then eqv (0, 1) (1, 0) else ⊥
  | _, .isEdge => fun _ => ⊥
  | _, .isData => fun _ => ⊥

/-- The interpretation. -/
noncomputable def hardInterp : RelFOInterpretation SL Language.propGraph (Fin 6) 2 where
  relFormula := relF
  domFormula := domF

theorem hardInterp_relFormula {n : ℕ} (R : Language.propGraph.Relations n) (τ : Fin n → Fin 6) :
    hardInterp.relFormula R τ = relF R τ := rfl

/-! ### The interpreted structure -/

section Structure

variable {A : Type} [Language.stGraph.Structure A] [LinearOrder A]

/-- The interpreted structure. -/
abbrev Bs (A : Type) [Language.stGraph.Structure A] [LinearOrder A] : Type := hardInterp.MapRel A

theorem realize_eqv {α : Type} (v : α → A) (a b : α) : (eqv a b).Realize v ↔ v a = v b := by
  simp [eqv]

theorem realize_edgeF {α : Type} (v : α → A) (a b : α) :
    (Relations.formula₂ sgEdgeO (Term.var a) (Term.var b) : SL.Formula α).Realize v ↔
      SGEdge (v a) (v b) := by
  rw [Formula.realize_rel₂, DescriptiveComplexity.relMap_sumInl]; rfl

theorem realize_sourceF {α : Type} (v : α → A) (a : α) :
    (Relations.formula₁ sgSourceO (Term.var a) : SL.Formula α).Realize v ↔
      SGSource (v a) := by
  rw [Formula.realize_rel₁, DescriptiveComplexity.relMap_sumInl]; rfl

theorem realize_targetF {α : Type} (v : α → A) (a : α) :
    (Relations.formula₁ sgTargetO (Term.var a) : SL.Formula α).Realize v ↔
      SGTarget (v a) := by
  rw [Formula.realize_rel₁, DescriptiveComplexity.relMap_sumInl]; rfl

theorem dom_iff (t : Fin 6) (c : Fin 2 → A) : (domF t).Realize c ↔
    (t = 1 ∧ SGEdge (c 0) (c 1)) ∨ (t ≠ 1 ∧ c 0 = c 1 ∧ (t = 2 → SGSource (c 0)) ∧
      (t = 3 → SGTarget (c 0))) := by
  unfold domF
  split_ifs with h1 h2 h3
  · subst h1; simp [realize_edgeF, SGEdge]
  · subst h2; simp [realize_eqv, realize_sourceF, SGSource]
  · subst h3; simp [realize_eqv, realize_targetF, SGTarget]
  · simp [realize_eqv, h1, h2, h3]

/-- The tag of an element. -/
def tg (x : Bs A) : Fin 6 := x.1.1

/-- The coordinates of an element. -/
def co (x : Bs A) : Fin 2 → A := x.1.2

theorem Bs.dom (x : Bs A) : (tg x = 1 ∧ SGEdge (co x 0) (co x 1)) ∨
    (tg x ≠ 1 ∧ co x 0 = co x 1 ∧ (tg x = 2 → SGSource (co x 0)) ∧
      (tg x = 3 → SGTarget (co x 0))) :=
  (dom_iff _ _).mp x.2

theorem Bs.diag (x : Bs A) (h : tg x ≠ 1) : co x 0 = co x 1 := by
  rcases x.dom with ⟨h', -⟩ | ⟨-, h', -⟩
  · exact absurd h' h
  · exact h'

theorem Bs.ext {x y : Bs A} (ht : tg x = tg y) (h0 : co x 0 = co y 0) (h1 : co x 1 = co y 1) :
    x = y := by
  apply Subtype.ext
  refine Prod.ext ht (funext fun j => ?_)
  fin_cases j
  · exact h0
  · exact h1

/-- An element from its tag and coordinates. -/
def mkB (t : Fin 6) (a b : A) (h : (domF t).Realize ![a, b]) : Bs A := ⟨(t, ![a, b]), h⟩

@[simp] theorem tg_mkB (t : Fin 6) (a b : A) (h) : tg (mkB t a b h) = t := rfl
@[simp] theorem co_mkB0 (t : Fin 6) (a b : A) (h) : co (mkB t a b h) 0 = a := rfl
@[simp] theorem co_mkB1 (t : Fin 6) (a b : A) (h) : co (mkB t a b h) 1 = b := rfl

theorem bs_rel1 (R : Language.propGraph.Relations 1) (x : Bs A) :
    RelMap R ![x] ↔ (relF R ![tg x]).Realize (fun q : Fin 1 × Fin 2 => co x q.2) := by
  rw [RelFOInterpretation.relMap_mapRel, hardInterp_relFormula]
  have h1 : (fun i => (![x] i).1.1) = ![tg x] := by
    funext i; fin_cases i; rfl
  have h2 : (fun q : Fin 1 × Fin 2 => (![x] q.1).1.2 q.2) = (fun q : Fin 1 × Fin 2 => co x q.2) := by
    funext q; rcases q with ⟨i, j⟩; fin_cases i; rfl
  rw [h1, h2]

theorem bs_rel2 (R : Language.propGraph.Relations 2) (x y : Bs A) :
    RelMap R ![x, y] ↔ (relF R ![tg x, tg y]).Realize
      (fun q : Fin 2 × Fin 2 => (![co x, co y] q.1) q.2) := by
  rw [RelFOInterpretation.relMap_mapRel, hardInterp_relFormula]
  have h1 : (fun i => (![x, y] i).1.1) = ![tg x, tg y] := by
    funext i; fin_cases i <;> rfl
  have h2 : (fun q : Fin 2 × Fin 2 => (![x, y] q.1).1.2 q.2) =
      (fun q : Fin 2 × Fin 2 => (![co x, co y] q.1) q.2) := by
    funext q; rcases q with ⟨i, j⟩; fin_cases i <;> rfl
  rw [h1, h2]

theorem bs_node (x : Bs A) : PGNode x ↔ tg x = 0 := by
  unfold PGNode; rw [bs_rel1]
  simp only [relF, Matrix.cons_val_zero]; split_ifs with h <;> simp [h]

theorem bs_edge (x : Bs A) : PGEdge x ↔ tg x = 1 := by
  unfold PGEdge; rw [bs_rel1]
  simp only [relF, Matrix.cons_val_zero]; split_ifs with h <;> simp [h]

theorem bs_prop (x : Bs A) : ¬ PGProp x := by
  unfold PGProp; rw [bs_rel1]; simp [relF]

theorem bs_comp (x : Bs A) : ¬ PGComp x := by
  unfold PGComp; rw [bs_rel1]; simp [relF]

theorem bs_isEdge (x : Bs A) : ¬ PGIsEdge x := by
  unfold PGIsEdge; rw [bs_rel1]; simp [relF]

theorem bs_isData (x : Bs A) : ¬ PGIsData x := by
  unfold PGIsData; rw [bs_rel1]; simp [relF]

theorem bs_label (x : Bs A) : PGLabel x ↔ tg x = 2 ∨ tg x = 3 := by
  unfold PGLabel; rw [bs_rel1]
  simp only [relF, Matrix.cons_val_zero]; split_ifs with h <;> simp [h]

theorem bs_posn (x : Bs A) : PGPosn x ↔ tg x = 4 ∨ tg x = 5 := by
  unfold PGPosn; rw [bs_rel1]
  simp only [relF, Matrix.cons_val_zero]; split_ifs with h <;> simp [h]

theorem bs_le (x y : Bs A) : PGLe x y ↔
    toLex (tg x, toLex (co x 0, co x 1)) ≤ toLex (tg y, toLex (co y 0, co y 1)) := by
  unfold PGLe
  rw [bs_rel2]
  simp only [relF, Prod.Lex.toLex_le_toLex]
  split_ifs with h1 h2
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1; simp [h1]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1 h2; simp [h2, not_lt_of_gt h2, ne_of_gt h2]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1 h2
    have : tg x = tg y := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
    simp only [Formula.realize_sup, Formula.realize_inf, realize_ltF, realize_leF, realize_eqv]
    simp [this]

theorem bs_bitA (x p : Bs A) : RelMap pgBitA ![x, p] ↔
    (tg p = 4 ∧ tg x < 4 ∧ co x 0 = co p 0) ∨ (tg x = 1 ∧ tg p = 5 ∧ co x 1 = co p 0) := by
  rw [bs_rel2]
  simp only [relF]
  split_ifs with h1 h2
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1; rw [realize_eqv]; simp [h1]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1 h2
    rw [realize_eqv]
    constructor
    · intro h; exact Or.inr ⟨h2.1, h2.2, h⟩
    · rintro (⟨h3, h4, -⟩ | ⟨-, -, h⟩)
      · exact absurd ⟨h3, h4⟩ h1
      · exact h
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1 h2
    simp only [Formula.realize_bot, false_iff, not_or, not_and]
    exact ⟨fun h3 h4 _ => h1 ⟨h3, h4⟩, fun h3 h4 _ => h2 ⟨h3, h4⟩⟩

theorem bs_bitB (x p : Bs A) : RelMap pgBitB ![x, p] ↔
    (tg x = 1 ∧ tg p = 4 ∧ co x 0 = co p 0) ∨ (tg x = 3 ∧ tg p = 4 ∧ ∀ c, co p 0 ≤ c) := by
  rw [bs_rel2]
  simp only [relF]
  split_ifs with h1 h2
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1; rw [realize_eqv]; simp [h1]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1 h2
    rw [realize_minF]
    have : ¬ (tg x = 1) := fun h => by rw [h2.1] at h; exact absurd h (by decide)
    simp [h2, this]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1 h2
    simp only [Formula.realize_bot, false_iff, not_or, not_and]
    exact ⟨fun h3 h4 _ => h1 ⟨h3, h4⟩, fun h3 h4 _ => h2 ⟨h3, h4⟩⟩

theorem bs_bitC (x p : Bs A) : RelMap pgBitC ![x, p] ↔
    tg x = 1 ∧ tg p = 4 ∧ co x 1 = co p 0 := by
  rw [bs_rel2]
  simp only [relF]
  split_ifs with h1
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1; rw [realize_eqv]; simp [h1]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1
    simp only [Formula.realize_bot, false_iff, not_and]
    exact fun h3 h4 _ => h1 ⟨h3, h4⟩

theorem fin6_cases (t : Fin 6) : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by
  fin_cases t <;> simp

theorem bs_wf : WF (Bs A) := by
  have key : ∀ x y : Bs A, toLex (tg x, toLex (co x 0, co x 1)) =
      toLex (tg y, toLex (co y 0, co y 1)) → x = y := by
    intro x y h
    simp only [toLex_inj, Prod.mk.injEq] at h
    exact Bs.ext h.1 h.2.1 h.2.2
  refine ⟨⟨fun x => ?_, fun x y z h1 h2 => ?_, fun x y h1 h2 => ?_, fun x y => ?_⟩,
    fun x => ?_, fun x => ?_, fun x p h => ?_, fun x p h => ?_, fun x p h => ?_,
    fun x h => ?_, fun x h => ?_⟩
  · show PGLe x x
    rw [bs_le]
  · show PGLe x z
    change PGLe x y at h1
    change PGLe y z at h2
    rw [bs_le] at *
    exact le_trans h1 h2
  · change PGLe x y at h1
    change PGLe y x at h2
    rw [bs_le] at h1 h2
    exact key x y (le_antisymm h1 h2)
  · show PGLe x y ∨ PGLe y x
    rw [bs_le, bs_le]
    exact le_total _ _
  · rw [bs_node, bs_edge, bs_label, bs_posn]
    rcases fin6_cases (tg x) with h | h | h | h | h | h <;> simp [h]
  · simp only [bs_node, bs_edge, bs_label, bs_posn]
    have h1 := bs_prop x
    have h2 := bs_comp x
    rcases fin6_cases (tg x) with h | h | h | h | h | h <;> simp [h, h1, h2]
  · change RelMap pgBitA ![x, p] at h
    rw [bs_bitA] at h
    rw [bs_posn, bs_posn]
    rcases h with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · refine ⟨Or.inl h1, ?_⟩
      rcases fin6_cases (tg x) with h | h | h | h | h | h <;> rw [h] at h2 ⊢ <;> simp_all
    · exact ⟨Or.inr h2, by simp [h1]⟩
  · change RelMap pgBitB ![x, p] at h
    rw [bs_bitB] at h
    rw [bs_posn, bs_edge, bs_label]
    rcases h with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · exact ⟨Or.inl h2, Or.inl h1⟩
    · exact ⟨Or.inl h2, Or.inr (Or.inr (Or.inr h1))⟩
  · change RelMap pgBitC ![x, p] at h
    rw [bs_bitC] at h
    rw [bs_posn, bs_edge]
    exact ⟨Or.inl h.2.1, Or.inl h.1⟩
  · exact absurd h (bs_isEdge x)
  · exact absurd h (bs_isData x)

/-! ### Named elements -/

/-- The node entry of a vertex. -/
def nodeE (a : A) : Bs A := mkB 0 a a (by rw [dom_iff]; simp)
/-- The first-block position of a vertex. -/
def posE (a : A) : Bs A := mkB 4 a a (by rw [dom_iff]; simp)
/-- The second-block position of a vertex. -/
def posQ (a : A) : Bs A := mkB 5 a a (by rw [dom_iff]; simp)
/-- The edge entry of an edge. -/
def edgeE (a b : A) (h : SGEdge a b) : Bs A := mkB 1 a b (by rw [dom_iff]; simpa using h)
/-- The label entry of a source. -/
def srcE (a : A) (h : SGSource a) : Bs A := mkB 2 a a (by rw [dom_iff]; simpa using h)
/-- The label entry of a target. -/
def tgtE (a : A) (h : SGTarget a) : Bs A := mkB 3 a a (by rw [dom_iff]; simpa using h)

theorem eq_nodeE (x : Bs A) (h : tg x = 0) : x = nodeE (co x 0) :=
  Bs.ext (by simp [nodeE, h]) (by simp [nodeE]) (by simp [nodeE, x.diag (by rw [h]; decide)])

theorem eq_edgeE (x : Bs A) (h : tg x = 1) : ∃ hE, x = edgeE (co x 0) (co x 1) hE := by
  rcases x.dom with ⟨-, hE⟩ | ⟨h', -⟩
  · exact ⟨hE, Bs.ext (by simp [edgeE, h]) (by simp [edgeE]) (by simp [edgeE])⟩
  · exact absurd h h'

theorem eq_srcE (x : Bs A) (h : tg x = 2) : ∃ hS, x = srcE (co x 0) hS := by
  rcases x.dom with ⟨h', -⟩ | ⟨-, hd, hS, -⟩
  · rw [h] at h'; exact absurd h' (by decide)
  · exact ⟨hS h, Bs.ext (by simp [srcE, h]) (by simp [srcE]) (by simp [srcE, hd])⟩

theorem eq_tgtE (x : Bs A) (h : tg x = 3) : ∃ hT, x = tgtE (co x 0) hT := by
  rcases x.dom with ⟨h', -⟩ | ⟨-, hd, -, hT⟩
  · rw [h] at h'; exact absurd h' (by decide)
  · exact ⟨hT h, Bs.ext (by simp [tgtE, h]) (by simp [tgtE]) (by simp [tgtE, hd])⟩

theorem posn_cases (p : Bs A) (hp : PGPosn p) : p = posE (co p 0) ∨ p = posQ (co p 0) := by
  rw [bs_posn] at hp
  rcases hp with h | h
  · exact Or.inl (Bs.ext (by simp [posE, h]) (by simp [posE])
      (by simp [posE, p.diag (by rw [h]; decide)]))
  · exact Or.inr (Bs.ext (by simp [posQ, h]) (by simp [posQ])
      (by simp [posQ, p.diag (by rw [h]; decide)]))

end Structure

/-! ### The instance read off the interpreted structure -/

section Read

variable {A : Type} [Language.stGraph.Structure A] [LinearOrder A]
  {l : List (Bs A)} (hl : IsListing (Bs A) l)
include hl

theorem numA_node_eq (a b : A) :
    num l pgBitA (nodeE a) = num l pgBitA (nodeE b) ↔ a = b := by
  rw [num_eq_iff hl]
  constructor
  · intro h
    have := (h (posE a) (by rw [bs_posn]; simp [posE])).mp
      (by rw [bs_bitA]; simp [nodeE, posE])
    rw [bs_bitA] at this
    simpa [nodeE, posE, eq_comm] using this
  · rintro rfl; exact fun _ _ => Iff.rfl

theorem numB_edge (a b : A) (h : SGEdge a b) :
    num l pgBitB (edgeE a b h) = num l pgBitA (nodeE a) := by
  rw [num_eq_iff hl]
  intro p hp
  rw [bs_bitB, bs_bitA]
  simp [edgeE, nodeE]

theorem numC_edge (a b : A) (h : SGEdge a b) :
    num l pgBitC (edgeE a b h) = num l pgBitA (nodeE b) := by
  rw [num_eq_iff hl]
  intro p hp
  rw [bs_bitC, bs_bitA]
  simp [edgeE, nodeE]

theorem numA_src (a : A) (h : SGSource a) :
    num l pgBitA (srcE a h) = num l pgBitA (nodeE a) := by
  rw [num_eq_iff hl]
  intro p hp
  rw [bs_bitA, bs_bitA]
  simp [srcE, nodeE]

theorem numA_tgt (a : A) (h : SGTarget a) :
    num l pgBitA (tgtE a h) = num l pgBitA (nodeE a) := by
  rw [num_eq_iff hl]
  intro p hp
  rw [bs_bitA, bs_bitA]
  simp [tgtE, nodeE]

theorem numA_edge_inj (a b a' b' : A) (h : SGEdge a b) (h' : SGEdge a' b')
    (he : num l pgBitA (edgeE a b h) = num l pgBitA (edgeE a' b' h')) : a = a' ∧ b = b' := by
  rw [num_eq_iff hl] at he
  have h1 := (he (posE a) (by rw [bs_posn]; simp [posE])).mp (by rw [bs_bitA]; simp [edgeE, posE])
  have h2 := (he (posQ b) (by rw [bs_posn]; simp [posQ])).mp (by rw [bs_bitA]; simp [edgeE, posQ])
  rw [bs_bitA] at h1 h2
  simp [edgeE, posE, posQ] at h1 h2
  exact ⟨h1.symm, h2.symm⟩

theorem numB_src (a : A) (h : SGSource a) : num l pgBitB (srcE a h) = 0 := by
  rw [num_eq_const_iff hl bs_wf.1]
  refine ⟨Fin.elim0, fun i => i.elim0, fun q _ => ?_⟩
  rw [bs_bitB]
  simp [srcE]

theorem numB_tgt [Finite A] [Nonempty A] (a : A) (h : SGTarget a) :
    num l pgBitB (tgtE a h) = 1 := by
  obtain ⟨m, hm⟩ := exists_bot A
  rw [num_eq_const_iff hl bs_wf.1]
  have hs : Nat.size 1 = 1 := by decide
  rw [hs]
  refine ⟨fun _ => posE m, fun i => ⟨by show PGPosn (posE m); rw [bs_posn]; simp [posE],
    fun _ q hq => ?_,
    fun j hj => absurd hj (by omega)⟩, fun q hq => ?_⟩
  · show PGLe (posE m) q
    rw [bs_le]
    rcases posn_cases q hq with hq' | hq' <;> rw [hq']
    · simp only [posE, tg_mkB, co_mkB0, co_mkB1, Prod.Lex.toLex_le_toLex, lt_self_iff_false,
        true_and, false_or]
      rcases eq_or_lt_of_le (hm (co q 0)) with h' | h' <;> simp [h']
    · simp [posE, posQ, Prod.Lex.toLex_le_toLex]
  · rw [bs_bitB]
    simp only [tgtE, tg_mkB, show ¬ ((3 : Fin 6) = 1) by decide, false_and, false_or, true_and]
    constructor
    · rintro ⟨h4, hmin⟩
      refine ⟨0, by decide, ?_⟩
      exact Bs.ext (by simp [posE, h4]) (by simp [posE]; exact le_antisymm (hmin m) (hm _))
        (by rw [← q.diag (by rw [h4]; decide)]; simp [posE]; exact le_antisymm (hmin m) (hm _))
    · rintro ⟨i, -, rfl⟩
      exact ⟨by simp [posE], fun c => by simpa [posE] using hm c⟩

theorem mem_nodes_bs (n : ℕ) :
    n ∈ (inst l).graph.nodes ↔ ∃ a, num l pgBitA (nodeE a) = n := by
  rw [mem_nodes hl]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [bs_node] at hx
    exact ⟨co x 0, by rw [← eq_nodeE x hx]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨nodeE a, by rw [bs_node]; simp [nodeE], rfl⟩

theorem mem_edges_bs (e s t : ℕ) :
    (e, s, t) ∈ (inst l).graph.edges ↔ ∃ a b, ∃ h : SGEdge a b,
      num l pgBitA (edgeE a b h) = e ∧ num l pgBitA (nodeE a) = s ∧
        num l pgBitA (nodeE b) = t := by
  rw [mem_edges hl]
  constructor
  · rintro ⟨x, hx, rfl, rfl, rfl⟩
    rw [bs_edge] at hx
    obtain ⟨hE, hxe⟩ := eq_edgeE x hx
    rw [hxe]
    exact ⟨_, _, hE, rfl, (numB_edge hl _ _ hE).symm, (numC_edge hl _ _ hE).symm⟩
  · rintro ⟨a, b, h, rfl, rfl, rfl⟩
    exact ⟨edgeE a b h, by rw [bs_edge]; simp [edgeE], rfl, numB_edge hl _ _ h,
      numC_edge hl _ _ h⟩

omit hl in
theorem entryObj_bs (x : Bs A) : entryObj l x = .node (num l pgBitA x) := by
  unfold entryObj readObj
  have : relOf (Bs A) pgIsEdge ![x] = false := by
    rcases h : relOf (Bs A) pgIsEdge ![x]
    · rfl
    · exact absurd ((relOf_eq_true _ _).mp h) (bs_isEdge x)
  rw [this]
  rfl

theorem mem_labels_bs [Finite A] [Nonempty A] (o : Obj) (k : ℕ) :
    (o, k) ∈ (inst l).graph.labels ↔ ∃ a, (SGSource a ∧ o = .node (num l pgBitA (nodeE a)) ∧ k = 0) ∨
      (SGTarget a ∧ o = .node (num l pgBitA (nodeE a)) ∧ k = 1) := by
  rw [mem_labels hl]
  constructor
  · rintro ⟨x, hx, rfl, rfl⟩
    rw [bs_label] at hx
    rcases hx with hx | hx
    · obtain ⟨hS, hxe⟩ := eq_srcE x hx
      rw [hxe]
      exact ⟨_, Or.inl ⟨hS, by rw [entryObj_bs, numA_src hl], numB_src hl _ hS⟩⟩
    · obtain ⟨hT, hxe⟩ := eq_tgtE x hx
      rw [hxe]
      exact ⟨_, Or.inr ⟨hT, by rw [entryObj_bs, numA_tgt hl], numB_tgt hl _ hT⟩⟩
  · rintro ⟨a, ⟨hS, rfl, rfl⟩ | ⟨hT, rfl, rfl⟩⟩
    · exact ⟨srcE a hS, by rw [bs_label]; simp [srcE], by rw [entryObj_bs, numA_src hl],
        numB_src hl _ hS⟩
    · exact ⟨tgtE a hT, by rw [bs_label]; simp [tgtE], by rw [entryObj_bs, numA_tgt hl],
        numB_tgt hl _ hT⟩

theorem graph_wf_bs [Finite A] [Nonempty A] : (inst l).graph.WellFormed := by
  refine ⟨fun e s t he => ?_, fun e s t s' t' he he' => ?_, fun o k v ho => ?_,
    fun o k v v' ho _ => ?_, fun o k ho => ?_⟩
  · obtain ⟨a, b, h, -, rfl, rfl⟩ := (mem_edges_bs hl _ _ _).mp he
    exact ⟨(mem_nodes_bs hl _).mpr ⟨a, rfl⟩, (mem_nodes_bs hl _).mpr ⟨b, rfl⟩⟩
  · obtain ⟨a, b, h, rfl, rfl, rfl⟩ := (mem_edges_bs hl _ _ _).mp he
    obtain ⟨a', b', h', he₂, rfl, rfl⟩ := (mem_edges_bs hl _ _ _).mp he'
    obtain ⟨rfl, rfl⟩ := numA_edge_inj hl _ _ _ _ h' h he₂
    exact ⟨rfl, rfl⟩
  · obtain ⟨x, hx, -⟩ := (mem_props hl _ _ _).mp ho
    exact absurd hx (bs_prop x)
  · obtain ⟨x, hx, -⟩ := (mem_props hl _ _ _).mp ho
    exact absurd hx (bs_prop x)
  · obtain ⟨a, ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩⟩ := (mem_labels_bs hl _ _).mp ho
    · exact (mem_nodes_bs hl _).mpr ⟨a, rfl⟩
    · exact (mem_nodes_bs hl _).mpr ⟨a, rfl⟩

theorem reach_num_iff (a : A) (v : ℕ) :
    Relation.ReflTransGen (fun u w => ∃ e, (e, u, w) ∈ (inst l).graph.edges)
      (num l pgBitA (nodeE a)) v ↔
      ∃ b, v = num l pgBitA (nodeE b) ∧ Relation.ReflTransGen SGEdge a b := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨a, rfl, Relation.ReflTransGen.refl⟩
    | tail _ huw ih =>
      obtain ⟨b, rfl, hab⟩ := ih
      obtain ⟨e, he⟩ := huw
      obtain ⟨a', b', h', -, ha', rfl⟩ := (mem_edges_bs hl _ _ _).mp he
      rw [numA_node_eq hl] at ha'
      subst ha'
      exact ⟨b', rfl, hab.tail h'⟩
  · rintro ⟨b, rfl, h⟩
    refine Relation.ReflTransGen.lift (fun c => num l pgBitA (nodeE c)) (fun c d hcd => ?_) _ _ h
    exact ⟨_, (mem_edges_bs hl _ _ _).mpr ⟨c, d, hcd, rfl, rfl, rfl⟩⟩

theorem isYes_bs [Finite A] [Nonempty A] : IsYes reachQ (inst l) ↔ REACH A := by
  have hG := graph_wf_bs hl
  have htuple : (inst l).tuple = [] := by
    simp only [inst, Spec.read, List.map_eq_nil_iff, ofKind, List.filter_eq_nil_iff]
    intro x _ h
    exact bs_comp x ((relOf_eq_true _ _).mp h)
  have hsch : reachQ.query.sch = [] := rfl
  unfold IsYes
  rw [htuple, hsch]
  simp only [List.length_nil, true_and, hG]
  change (∃ p μ, (p, μ) ∈ reachPat.sem (inst l).graph ∧ Compatible _ μ [] ∧
    tupleOf [] [] = projectOmega _ μ []) ↔ _
  have hct : ∀ μ, Compatible (inst l).graph μ [] ∧ tupleOf [] [] = projectOmega (inst l).graph μ [] := by
    intro μ
    refine ⟨fun a ha => absurd ha (List.not_mem_nil), funext fun a => ?_⟩
    simp [tupleOf, projectOmega]
  have hct' : ∀ μ, (Compatible (inst l).graph μ [] ∧
      tupleOf [] [] = projectOmega (inst l).graph μ []) ↔ True := fun μ => iff_true_intro (hct μ)
  simp only [hct', and_true]
  rw [reach_sem_iff _ hG]
  change _ ↔ ∃ s t : A, SGSource s ∧ SGTarget t ∧ Relation.ReflTransGen SGEdge s t
  constructor
  · rintro ⟨s, t, hs, ht, -, hr⟩
    obtain ⟨a, ⟨ha, hs', -⟩ | ⟨-, -, h0⟩⟩ := (mem_labels_bs hl _ _).mp hs
    · obtain ⟨b, ⟨-, -, h1⟩ | ⟨hb, ht', -⟩⟩ := (mem_labels_bs hl _ _).mp ht
      · exact absurd h1 (by decide)
      · cases hs'; cases ht'
        obtain ⟨b', hb', hab⟩ := (reach_num_iff hl a _).mp hr
        rw [numA_node_eq hl] at hb'
        subst hb'
        exact ⟨a, b, ha, hb, hab⟩
    · exact absurd h0 (by decide)
  · rintro ⟨a, b, ha, hb, hab⟩
    refine ⟨_, _, (mem_labels_bs hl _ _).mpr ⟨a, Or.inl ⟨ha, rfl, rfl⟩⟩,
      (mem_labels_bs hl _ _).mpr ⟨b, Or.inr ⟨hb, rfl, rfl⟩⟩,
      (mem_nodes_bs hl _).mpr ⟨a, rfl⟩, (reach_num_iff hl a _).mpr ⟨b, rfl, hab⟩⟩

end Read

/-! ### The reduction -/

theorem reach_iff (A : Type) [Language.stGraph.Structure A] [LinearOrder A] [Finite A]
    [Nonempty A] : REACH A ↔ (Spec.wellFormed reachQ ⊓ Spec.problem reachQ) (Bs A) := by
  have : Finite (Bs A) := RelFOInterpretation.mapRel_finite _ _
  obtain ⟨l, hl⟩ := exists_listing (bs_wf (A := A)).1
  rw [DescriptiveComplexity.DecisionProblem.min_holds]
  change _ ↔ Bs A ⊨ wfSentence reachQ ∧ Holds (Bs A) reachQ
  rw [realize_wfSentence, holds_iff_isYes reachQ hl bs_wf.1, isYes_bs hl]
  exact ⟨fun h => ⟨bs_wf, h⟩, fun h => h.2⟩

/-- **REACH reduces to the evaluation of the reachability query.** -/
noncomputable def reachRed : REACH ≤ʳᶠᵒ[≤] (Spec.wellFormed reachQ ⊓ Spec.problem reachQ) where
  Tag := Fin 6
  dim := 2
  toRelInterpretation := hardInterp
  dom_nonempty := fun A _ _ _ _ =>
    ⟨0, fun _ => Classical.arbitrary A, by show (domF 0).Realize _; rw [dom_iff]; simp⟩
  correct := fun A _ _ _ _ => reach_iff A

/-- **The lower bound of Theorem 3.3**: the evaluation problem of the
reachability query is NL-hard. -/
theorem reachQ_NL_hard : NL.Hard (Spec.wellFormed reachQ ⊓ Spec.problem reachQ) :=
  NL.hard_of_relOrderedReduction reachRed reach_NL_hard

end GQLProof
