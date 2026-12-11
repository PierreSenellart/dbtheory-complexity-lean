import Proof.Gadget
import DescriptiveComplexity.Problems.CliqueFamily

/-!
# The first-order interpretation of the gadget encoding

A tagged two-dimensional first-order interpretation of `Spec.L` in marked
graphs. Writing `E u v` for `u ≠ v ∧ adj u v`:

* the element `(s, (u, u))` is the node `s u`, `(t, (u, u))` is `t u`;
* the element `(nᵢ, (u, v))` is the internal node `i` of the copy of the gadget
  for the edge `(u, v)`;
* the marked elements are `(k, (u, u))` for `u` marked, and `(m₀, (u, v))`,
  `(m₁, (u, v))` for every edge `(u, v)` of `E`: the threshold is `k + 2 |E|`.

All other elements are isolated, unmarked nodes.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

open Problem (Letter)

/-- The tags of the interpretation. -/
inductive Tag
  | s | t | n1 | n2 | n3 | n4 | n5 | n6 | n7 | n8 | n9 | n10 | n11 | k | m0 | m1
  deriving DecidableEq

instance : Finite Tag :=
  Finite.of_surjective
    (![.s, .t, .n1, .n2, .n3, .n4, .n5, .n6, .n7, .n8, .n9, .n10, .n11, .k, .m0, .m1] :
      Fin 16 → Tag) (by
    intro T
    cases T
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩,
      ⟨8, rfl⟩, ⟨9, rfl⟩, ⟨10, rfl⟩, ⟨11, rfl⟩, ⟨12, rfl⟩, ⟨13, rfl⟩, ⟨14, rfl⟩, ⟨15, rfl⟩])

instance : Nonempty Tag := ⟨.s⟩

/-- The shapes of facts. -/
inductive Kind
  /-- `s u -> t u`. -/
  | vert
  /-- between two internal nodes of the same copy. -/
  | intl
  /-- from the in-element `t u` of the copy for `(u, v)`. -/
  | src
  /-- from the out-element `t v` of the copy for `(u, v)`. -/
  | tgt

/-- The fact templates: letter, tag of the tail, tag of the head, shape. -/
def rules : List (Letter × Tag × Tag × Kind) :=
  [(.a, .s, .t, .vert), (.b, .t, .n1, .src), (.c, .n1, .n2, .intl), (.d, .n2, .n3, .intl),
   (.e, .n1, .n4, .intl), (.f, .n4, .n5, .intl), (.a, .n6, .n7, .intl), (.b, .n7, .n8, .intl),
   (.e, .n8, .n4, .intl), (.c, .n8, .n9, .intl), (.d, .n9, .n10, .intl),
   (.b, .t, .n11, .tgt), (.c, .n11, .n9, .intl)]

section Formulas

variable {α : Type}

/-- A variable. -/
abbrev V (x : α) : Language.markedGraph.Term α := Term.var x

/-- `x ≠ y ∧ adj x y`. -/
def edgeF (x y : Language.markedGraph.Term α) : Language.markedGraph.Formula α :=
  ∼(x.equal y) ⊓ Relations.formula₂ mgAdj x y

/-- The formula of a shape; variable `(0, j)` is the `j`-th coordinate of the
tail, `(1, j)` that of the head. -/
def kindFormula : Kind → Language.markedGraph.Formula (Fin 2 × Fin 2)
  | .vert => (V (0, 0)).equal (V (0, 1)) ⊓ (V (1, 0)).equal (V (1, 1)) ⊓
      (V (0, 0)).equal (V (1, 0))
  | .intl => (V (0, 0)).equal (V (1, 0)) ⊓ (V (0, 1)).equal (V (1, 1)) ⊓
      edgeF (V (0, 0)) (V (0, 1))
  | .src => (V (0, 0)).equal (V (0, 1)) ⊓ (V (0, 0)).equal (V (1, 0)) ⊓
      edgeF (V (1, 0)) (V (1, 1))
  | .tgt => (V (0, 0)).equal (V (0, 1)) ⊓ (V (0, 0)).equal (V (1, 1)) ⊓
      edgeF (V (1, 0)) (V (1, 1))

/-- The disjunction of a list of formulas. -/
def bigOr : List (Language.markedGraph.Formula α) → Language.markedGraph.Formula α
  | [] => ⊥
  | φ :: l => φ ⊔ bigOr l

theorem realize_bigOr {M : Type} [Language.markedGraph.Structure M] (v : α → M) :
    ∀ l : List (Language.markedGraph.Formula α), (bigOr l).Realize v ↔ ∃ φ ∈ l, φ.Realize v
  | [] => by simp [bigOr]
  | φ :: l => by simp [bigOr, realize_bigOr v l]

/-- The formula of the facts labeled `x` from a `T₁`-element to a `T₂`-element. -/
def edgeFormula (x : Letter) (T₁ T₂ : Tag) : Language.markedGraph.Formula (Fin 2 × Fin 2) :=
  bigOr ((rules.filter fun r => decide (r.1 = x ∧ r.2.1 = T₁ ∧ r.2.2.1 = T₂)).map
    fun r => kindFormula r.2.2.2)

/-- The formula of the marked elements of tag `T`. -/
def markFormula : Tag → Language.markedGraph.Formula (Fin 1 × Fin 2)
  | .k => (V (0, 0)).equal (V (0, 1)) ⊓ Relations.formula₁ mgMarked (V (0, 0))
  | .m0 => edgeF (V (0, 0)) (V (0, 1))
  | .m1 => edgeF (V (0, 0)) (V (0, 1))
  | _ => ⊥

end Formulas

/-- The interpretation. -/
def interp : FOInterpretation Language.markedGraph Spec.L Tag 2 where
  relFormula {n} R :=
    match n, R with
    | _, .edge x => fun T => edgeFormula x (T 0) (T 1)
    | _, .marked => fun T => markFormula (T 0)

section Semantics

variable {A : Type} [Language.markedGraph.Structure A]

/-- The edge relation of the source, loops removed. -/
def EE (u v : A) : Prop := u ≠ v ∧ MGAdj u v

/-- The meaning of a shape. -/
def kindSem : Kind → (Fin 2 → A) → (Fin 2 → A) → Prop
  | .vert, w, w' => w 0 = w 1 ∧ w' 0 = w' 1 ∧ w 0 = w' 0
  | .intl, w, w' => w 0 = w' 0 ∧ w 1 = w' 1 ∧ EE (w 0) (w 1)
  | .src, w, w' => w 0 = w 1 ∧ w 0 = w' 0 ∧ EE (w' 0) (w' 1)
  | .tgt, w, w' => w 0 = w 1 ∧ w 0 = w' 1 ∧ EE (w' 0) (w' 1)

theorem realize_kindFormula (k : Kind) (v : Fin 2 × Fin 2 → A) :
    (kindFormula k).Realize v ↔ kindSem k (fun j => v (0, j)) (fun j => v (1, j)) := by
  cases k <;> simp [kindFormula, kindSem, edgeF, EE, MGAdj, Formula.realize_rel₂, and_assoc]

theorem relMap_edge (x : Letter) (P Q : interp.Map A) :
    RelMap (Spec.edge x) ![P, Q] ↔
      ∃ r ∈ rules, r.1 = x ∧ r.2.1 = P.1 ∧ r.2.2.1 = Q.1 ∧ kindSem r.2.2.2 P.2 Q.2 := by
  rw [FOInterpretation.relMap_map]
  change (edgeFormula x P.1 Q.1).Realize _ ↔ _
  rw [edgeFormula, realize_bigOr]
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨r, ⟨hr, h1, h2, h3⟩, rfl⟩, h⟩
    rw [realize_kindFormula] at h
    exact ⟨r, hr, h1, h2, h3, h⟩
  · rintro ⟨r, hr, h1, h2, h3, h⟩
    refine ⟨_, ⟨r, ⟨hr, h1, h2, h3⟩, rfl⟩, ?_⟩
    rw [realize_kindFormula]
    exact h

/-- The meaning of the marks. -/
def markSem : Tag → (Fin 2 → A) → Prop
  | .k, w => w 0 = w 1 ∧ MGMarked (w 0)
  | .m0, w => EE (w 0) (w 1)
  | .m1, w => EE (w 0) (w 1)
  | _, _ => False

theorem relMap_marked (P : interp.Map A) :
    RelMap Spec.marked ![P] ↔ markSem P.1 P.2 := by
  rw [FOInterpretation.relMap_map]
  change (markFormula P.1).Realize _ ↔ _
  obtain ⟨T, w⟩ := P
  cases T <;> simp [markFormula, markSem, edgeF, EE, MGAdj, MGMarked, Formula.realize_rel₂,
    Formula.realize_rel₁]

end Semantics

section Transfer

variable {A : Type} [Language.markedGraph.Structure A]

/-- The tag of an internal node. -/
def ikTag : IK → Tag
  | .n1 => .n1 | .n2 => .n2 | .n3 => .n3 | .n4 => .n4 | .n5 => .n5 | .n6 => .n6
  | .n7 => .n7 | .n8 => .n8 | .n9 => .n9 | .n10 => .n10 | .n11 => .n11

/-- The gadget nodes inside the interpreted structure. -/
def phi : Node A → interp.Map A
  | .s u => (Tag.s, ![u, u])
  | .t u => (Tag.t, ![u, u])
  | .n k u v => (ikTag k, ![u, v])

/-- A left inverse of `phi`. -/
def phiInv : interp.Map A → Node A
  | (.s, w) => .s (w 0)
  | (.t, w) => .t (w 0)
  | (.n1, w) => .n .n1 (w 0) (w 1)
  | (.n2, w) => .n .n2 (w 0) (w 1)
  | (.n3, w) => .n .n3 (w 0) (w 1)
  | (.n4, w) => .n .n4 (w 0) (w 1)
  | (.n5, w) => .n .n5 (w 0) (w 1)
  | (.n6, w) => .n .n6 (w 0) (w 1)
  | (.n7, w) => .n .n7 (w 0) (w 1)
  | (.n8, w) => .n .n8 (w 0) (w 1)
  | (.n9, w) => .n .n9 (w 0) (w 1)
  | (.n10, w) => .n .n10 (w 0) (w 1)
  | (.n11, w) => .n .n11 (w 0) (w 1)
  | (_, w) => .s (w 0)

omit [Language.markedGraph.Structure A] in
theorem phiInv_phi (p : Node A) : phiInv (phi p) = p := by
  rcases p with u | u | ⟨k, u, v⟩
  · rfl
  · rfl
  · cases k <;> rfl

omit [Language.markedGraph.Structure A] in
theorem phi_injective : Function.Injective (phi (A := A)) :=
  Function.LeftInverse.injective phiInv_phi

omit [Language.markedGraph.Structure A] in
theorem vec2_eta (w : Fin 2 → A) : w = ![w 0, w 1] := by
  ext i
  fin_cases i <;> rfl

theorem relMap_edge_inv {x : Letter} {P Q : interp.Map A}
    (h : RelMap (Spec.edge x) ![P, Q]) :
    ∃ p q, phi p = P ∧ phi q = Q ∧ GFact EE p x q := by
  suffices H : phi (phiInv P) = P ∧ phi (phiInv Q) = Q ∧ GFact EE (phiInv P) x (phiInv Q) from
    ⟨_, _, H⟩
  rw [relMap_edge] at h
  obtain ⟨r, hr, rfl, h2, h3, hk⟩ := h
  obtain ⟨T, w⟩ := P
  obtain ⟨T', w'⟩ := Q
  rw [vec2_eta w] at hk ⊢
  rw [vec2_eta w'] at hk ⊢
  generalize w 0 = a, w 1 = b, w' 0 = c, w' 1 = d at hk ⊢
  dsimp only at h2 h3
  subst h2 h3
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [kindSem, Matrix.cons_val_zero, Matrix.cons_val_one] at hk <;>
    obtain ⟨h1, h2, he⟩ := hk <;> subst_vars
  all_goals exact ⟨rfl, rfl, by first | exact GFact.sa _ | (constructor; assumption)⟩

theorem hF (f : GF A) : f ∈ gfacts EE ↔ Spec.liftFact phi f ∈ Spec.facts (interp.Map A) := by
  obtain ⟨p, x, q⟩ := f
  change GFact EE p x q ↔ RelMap (Spec.edge x) ![phi p, phi q]
  constructor
  · intro h
    rw [relMap_edge]
    cases h <;> simp_all [rules, phi, ikTag, kindSem]
  · intro h
    obtain ⟨p', q', hp, hq, h'⟩ := relMap_edge_inv h
    rwa [← phi_injective hp, ← phi_injective hq]

theorem hR : Spec.facts (interp.Map A) ⊆ Set.range (Spec.liftFact (phi (A := A))) := by
  rintro ⟨P, x, Q⟩ h
  obtain ⟨p, q, rfl, rfl, -⟩ := relMap_edge_inv (x := x) (P := P) (Q := Q) h
  exact ⟨(p, x, q), rfl⟩

/-- An element of the interpreted structure. -/
def mkE (T : Tag) (a b : A) : interp.Map A := (T, ![a, b])

omit [Language.markedGraph.Structure A] in
theorem mkE_inj {T T' : Tag} {a b a' b' : A} (h : mkE T a b = mkE T' a' b') :
    T = T' ∧ a = a' ∧ b = b' := by
  have h' : ((T, ![a, b]) : Tag × (Fin 2 → A)) = (T', ![a', b']) := h
  simpa [Matrix.vecCons_inj] using h'

omit [Language.markedGraph.Structure A] in
theorem mem_img_k {T : Tag} {a b : A} {X : Set A} :
    mkE T a b ∈ (fun u => mkE Tag.k u u) '' X ↔ T = Tag.k ∧ a = b ∧ a ∈ X := by
  constructor
  · rintro ⟨u, hu, h⟩
    obtain ⟨rfl, rfl, rfl⟩ := mkE_inj h
    exact ⟨rfl, rfl, hu⟩
  · rintro ⟨rfl, rfl, h⟩
    exact ⟨a, h, rfl⟩

omit [Language.markedGraph.Structure A] in
theorem mem_img_m {T T₀ : Tag} {a b : A} {Y : Set (A × A)} :
    mkE T a b ∈ (fun p : A × A => mkE T₀ p.1 p.2) '' Y ↔ T = T₀ ∧ (a, b) ∈ Y := by
  constructor
  · rintro ⟨⟨u, v⟩, hu, h⟩
    obtain ⟨rfl, rfl, rfl⟩ := mkE_inj h
    exact ⟨rfl, hu⟩
  · rintro ⟨rfl, h⟩
    exact ⟨(a, b), h, rfl⟩

theorem budget_eq : Spec.budget (interp.Map A) =
    (fun u => mkE Tag.k u u) '' {u | MGMarked u} ∪
      ((fun p : A × A => mkE Tag.m0 p.1 p.2) '' edges EE ∪
        (fun p : A × A => mkE Tag.m1 p.1 p.2) '' edges EE) := by
  ext P
  change RelMap Spec.marked ![P] ↔ _
  rw [relMap_marked]
  obtain ⟨T, w⟩ := P
  dsimp only
  rw [vec2_eta w]
  generalize w 0 = a, w 1 = b
  change _ ↔ mkE T a b ∈ _
  rw [Set.mem_union, Set.mem_union, mem_img_k, mem_img_m, mem_img_m]
  cases T <;> simp [markSem, edges]

theorem budget_ncard [Finite A] : (Spec.budget (interp.Map A)).ncard =
    {u : A | MGMarked u}.ncard + 2 * (edges (EE (A := A))).ncard := by
  have hinj0 : Function.Injective (fun u : A => mkE Tag.k u u) := fun u v h =>
    (mkE_inj h).2.1
  have hinj1 : Function.Injective (fun p : A × A => mkE Tag.m0 p.1 p.2) := fun p q h =>
    Prod.ext (mkE_inj h).2.1 (mkE_inj h).2.2
  have hinj2 : Function.Injective (fun p : A × A => mkE Tag.m1 p.1 p.2) := fun p q h =>
    Prod.ext (mkE_inj h).2.1 (mkE_inj h).2.2
  have : Finite (interp.Map A) := interp.map_finite A
  rw [budget_eq, Set.ncard_union_eq, Set.ncard_union_eq, Set.ncard_image_of_injective _ hinj0,
    Set.ncard_image_of_injective _ hinj1, Set.ncard_image_of_injective _ hinj2]
  · ring
  · rw [Set.disjoint_left]
    rintro _ ⟨p, -, rfl⟩ ⟨q, -, h⟩
    exact absurd (mkE_inj h).1 (by decide)
  · rw [Set.disjoint_left]
    rintro _ ⟨u, -, rfl⟩ (⟨q, -, h⟩ | ⟨q, -, h⟩)
    · exact absurd (mkE_inj h).1 (by decide)
    · exact absurd (mkE_inj h).1 (by decide)

end Transfer

end Proof
