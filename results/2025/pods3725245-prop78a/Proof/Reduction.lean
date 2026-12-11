import Proof.Count
import DescriptiveComplexity.Problems.CliqueFamily

/-!
# The first-order reduction from Vertex Cover

A two-dimensional interpretation with the tags `Proof.Tg`: the element
`(τ, ![p, q])` of the interpreted structure is the node `(τ, p, q)` of the
encoding `Proof.E` of the graph `Ed x y := x ≠ y ∧ adj x y`. The marked set
is `{(s, ![u, u]) | u marked} ∪ {(nᵢ, ![x, y]) | i = 1, 2, 3, Ed x y}`, of
cardinality `k + 3m`.
-/

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

namespace Proof

/-! ### Formulas -/

/-- The variable for the `j`-th coordinate of the `i`-th argument. -/
abbrev vr {n : ℕ} (i : Fin n) (j : Fin 2) : Language.markedGraph.Term (Fin n × Fin 2) :=
  Term.var (i, j)

/-- `x ≠ y ∧ adj x y`. -/
def edF {α : Type} (x y : Language.markedGraph.Term α) : Language.markedGraph.Formula α :=
  ∼(x.equal y) ⊓ Relations.formula₂ mgAdj x y

/-- The formula defining a fact of a given shape. -/
def kindFormula : Kind → Language.markedGraph.Formula (Fin 2 × Fin 2)
  | .none => ⊥
  | .vert => (vr 0 1).equal (vr 0 0) ⊓ ((vr 1 0).equal (vr 0 0) ⊓ (vr 1 1).equal (vr 0 0))
  | .srcB => (vr 0 1).equal (vr 0 0) ⊓ ((vr 1 0).equal (vr 0 0) ⊓ edF (vr 1 0) (vr 1 1))
  | .tgtB => (vr 0 1).equal (vr 0 0) ⊓ ((vr 1 1).equal (vr 0 0) ⊓ edF (vr 1 0) (vr 1 1))
  | .inner => (vr 1 0).equal (vr 0 0) ⊓ ((vr 1 1).equal (vr 0 1) ⊓ edF (vr 0 0) (vr 0 1))

/-- The formula defining the marked elements of a tag. -/
def markFormula : Tg → Language.markedGraph.Formula (Fin 1 × Fin 2)
  | .s => (vr 0 1).equal (vr 0 0) ⊓ Relations.formula₁ mgMarked (vr 0 0)
  | .n1 => edF (vr 0 0) (vr 0 1)
  | .n2 => edF (vr 0 0) (vr 0 1)
  | .n3 => edF (vr 0 0) (vr 0 1)
  | _ => ⊥

/-- The relation formulas of the interpretation. -/
def relF : ∀ {n : ℕ}, Spec.Rel n → (Fin n → Tg) → Language.markedGraph.Formula (Fin n × Fin 2)
  | _, .edge l => fun tg => kindFormula (tmpl l (tg 0) (tg 1))
  | _, .marked => fun tg => markFormula (tg 0)

/-- The interpretation. -/
def interp : FOInterpretation Language.markedGraph Spec.L Tg 2 where
  relFormula R := relF R

/-! ### Reading the interpreted structure -/

variable {A : Type} [Language.markedGraph.Structure A]

/-- The graph read by the reduction: off-diagonal adjacency. -/
def Ed (x y : A) : Prop := x ≠ y ∧ MGAdj x y

/-- The marked nodes. -/
def markHolds : Tg → A → A → Prop
  | .s, p, q => q = p ∧ MGMarked p
  | .n1, p, q => Ed p q
  | .n2, p, q => Ed p q
  | .n3, p, q => Ed p q
  | _, _, _ => False

theorem realize_edF {α : Type} (v : α → A) (x y : Language.markedGraph.Term α) :
    (edF x y).Realize v ↔ Ed (x.realize v) (y.realize v) := by
  simp [edF, Ed, Formula.realize_rel₂, MGAdj]

theorem relMap_edge (l : Letter) (p q : interp.Map A) :
    RelMap (edgeSym l) ![p, q] ↔
      kindHolds Ed (tmpl l p.1 q.1) (p.2 0) (p.2 1) (q.2 0) (q.2 1) := by
  rw [FOInterpretation.relMap_map]
  change (kindFormula (tmpl l p.1 q.1)).Realize _ ↔ _
  generalize tmpl l p.1 q.1 = k
  cases k <;> simp [kindFormula, kindHolds, realize_edF]

theorem relMap_marked (p : interp.Map A) :
    RelMap markedSym ![p] ↔ markHolds p.1 (p.2 0) (p.2 1) := by
  rw [FOInterpretation.relMap_map]
  change (markFormula p.1).Realize _ ↔ _
  obtain ⟨τ, w⟩ := p
  cases τ <;> simp [markFormula, markHolds, realize_edF, Formula.realize_rel₁, MGMarked]

/-- The nodes of the encoding, inside the interpreted structure. -/
def φ (z : Node A) : interp.Map A := (z.1, ![z.2.1, z.2.2])

omit [Language.markedGraph.Structure A] in
theorem φ_injective : Function.Injective (φ (A := A)) := by
  rintro ⟨τ, a, b⟩ ⟨τ', a', b'⟩ h
  have ht := congrArg Prod.fst h
  have h0 := congrArg (fun p : interp.Map A => p.2 0) h
  have h1 := congrArg (fun p : interp.Map A => p.2 1) h
  simp only [φ] at ht h0 h1
  simp at h0 h1
  rw [ht, h0, h1]

omit [Language.markedGraph.Structure A] in
theorem φ_eta (p : interp.Map A) : φ (p.1, p.2 0, p.2 1) = p := by
  obtain ⟨τ, w⟩ := p
  refine Prod.ext rfl ?_
  funext i
  fin_cases i <;> rfl

theorem facts_eq : Facts (interp.Map A) = mapFact φ '' E (Ed (A := A)) := by
  ext ⟨p, l, q⟩
  change RelMap (edgeSym l) ![p, q] ↔ _
  rw [relMap_edge]
  constructor
  · intro h
    refine ⟨((p.1, p.2 0, p.2 1), l, (q.1, q.2 0, q.2 1)), h, ?_⟩
    simp only [mapFact, φ_eta]
  · rintro ⟨⟨⟨tp, a, b⟩, l', ⟨tq, c, d⟩⟩, hz, he⟩
    simp only [mapFact, φ] at he
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := he
    exact hz

theorem marked_eq : Marked (interp.Map A) = φ '' {z : Node A | markHolds z.1 z.2.1 z.2.2} := by
  ext p
  change RelMap markedSym ![p] ↔ _
  rw [relMap_marked]
  constructor
  · intro h
    exact ⟨(p.1, p.2 0, p.2 1), h, φ_eta p⟩
  · rintro ⟨⟨τ, a, b⟩, hz, rfl⟩
    simpa [φ] using hz

theorem ncard_marked [Finite A] :
    (Marked (interp.Map A)).ncard =
      {x : A | MGMarked x}.ncard + 3 * {p : A × A | Ed p.1 p.2}.ncard := by
  rw [marked_eq, Set.ncard_image_of_injective _ φ_injective]
  have hsplit : {z : Node A | markHolds z.1 z.2.1 z.2.2} =
      (fun u => ((Tg.s, u, u) : Node A)) '' {x : A | MGMarked x} ∪
        (fun q : Tg × (A × A) => ((q.1, q.2.1, q.2.2) : Node A)) ''
          (({Tg.n1, Tg.n2, Tg.n3} : Set Tg) ×ˢ {p : A × A | Ed p.1 p.2}) := by
    ext ⟨τ, a, b⟩
    cases τ <;> simp [markHolds]; aesop
  have hinj1 : Function.Injective (fun u : A => ((Tg.s, u, u) : Node A)) := by
    intro u v h
    simpa using h
  have hinj2 : Function.Injective
      (fun q : Tg × (A × A) => ((q.1, q.2.1, q.2.2) : Node A)) := by
    rintro ⟨τ, a, b⟩ ⟨τ', a', b'⟩ h
    simpa using h
  have hdisj : Disjoint ((fun u => ((Tg.s, u, u) : Node A)) '' {x : A | MGMarked x})
      ((fun q : Tg × (A × A) => ((q.1, q.2.1, q.2.2) : Node A)) ''
          (({Tg.n1, Tg.n2, Tg.n3} : Set Tg) ×ˢ {p : A × A | Ed p.1 p.2})) := by
    rw [Set.disjoint_left]
    rintro z ⟨u, -, rfl⟩ ⟨⟨τ, a, b⟩, ht, he⟩
    simp only [Set.mem_prod, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    simp only [Prod.mk.injEq] at he
    rcases ht.1 with rfl | rfl | rfl <;> simp at he
  have h3 : ({Tg.n1, Tg.n2, Tg.n3} : Set Tg).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by simp)]
  rw [hsplit, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ hinj1, Set.ncard_image_of_injective _ hinj2,
    Set.ncard_prod, h3]

/-! ### Correctness -/

theorem edges_card [Fintype A] [DecidableEq A] [DecidableRel (Ed (A := A))] :
    (edges (Ed (A := A))).card = {p : A × A | Ed p.1 p.2}.ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp [edges]

theorem correct [Finite A] :
    VertexCover A ↔ (Spec.wellFormed ⊓ Spec.problem) (interp.Map A) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  have hfin : Finite (interp.Map A) := FOInterpretation.map_finite interp A
  change (Finite A ∧ CoverOn MGAdj MGMarked) ↔
    (Spec.wellFormed (interp.Map A) ∧ ResYes (interp.Map A))
  simp only [ResYes]
  rw [facts_eq, ncard_marked, res_image_iff φ _ φ_injective.injOn, ← edges_card,
    ← cover_iff_res]
  refine ⟨fun ⟨_, h⟩ => ⟨wellFormed_holds _, hfin, ?_⟩, fun ⟨_, _, h⟩ => ⟨‹_›, ?_⟩⟩
  · obtain ⟨C, hC, hk⟩ := h
    exact ⟨{x | C x}, fun x y hxy => hC x y hxy.1 hxy.2, hk⟩
  · obtain ⟨VC, hC, hk⟩ := h
    exact ⟨(· ∈ VC), fun x y hne hadj => hC x y ⟨hne, hadj⟩, hk⟩

/-- **Vertex Cover FO-reduces to `RES_set(abcd|be|ef)`**, through the gadget of
Figure 15. -/
def reduction : VertexCover ≤ᶠᵒ (Spec.wellFormed ⊓ Spec.problem) where
  Tag := Tg
  dim := 2
  toInterpretation := interp
  correct _ _ _ _ := correct

end Proof
