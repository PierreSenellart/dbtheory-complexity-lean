import Spec
import Proof.Lang
import DescriptiveComplexity.Problems.CliqueFamily

/-!
# Hardness gadgets and the reduction from Vertex Cover

A *gadget* (Definition 4.3 of the paper, a pre-gadget) is a finite database over the alphabet
`Fin n` with two distinguished elements `tin`, `tout` that are never the target of a fact,
together with the letter `a` of the endpoint facts added by the completion.

Given a marked graph `A`, the encoding (Definition 4.5) has, for every vertex `u`, an endpoint
fact `s_u -a-> t_u`, and for every ordered pair `(u, v)` of distinct adjacent vertices a copy of
the gadget, with `tin` renamed `t_u` and `tout` renamed `t_v`. We use both orientations of
every edge (no orientation can be chosen first-order without an order), which is harmless:
each copy behaves like an edge of the vertex cover instance.

Instead of the hypergraph condensation argument of Section 4.3 of the paper, we ask of a gadget
(`Proof.Gadget.Good`) the two facts the reduction really uses:

* *upper bound*: for each endpoint `tin`/`tout`, a set of `j` internal facts which, together
  with the corresponding endpoint fact, hits every match, proved by a *potential*: a set of
  words attached to each node, containing the labels of all walks ending there, none of which
  is in `L`;
* *lower bound*: every set of internal facts hitting all matches not using endpoint facts has at
  least `j` elements, and at least `j + 1` if it hits all matches.

These are exactly the properties of the odd path of Definition 4.9 that the proof of
Proposition 4.11 uses (through Proposition 4.2).
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false

/-- The points of a gadget: the in-element, the out-element, or an internal node. -/
inductive Pt (N : Type) : Type
  | tin
  | tout
  | int (x : N)
  deriving DecidableEq

/-- A (pre-)gadget over the alphabet `Fin n`. Facts never end at `tin` or `tout`. -/
structure Gadget (n : ℕ) where
  /-- Internal nodes. -/
  N : Type
  /-- Facts. -/
  F : Type
  [nFin : Finite N]
  [fFin : Finite F]
  /-- Source of a fact. -/
  src : F → Pt N
  /-- Target of a fact (always internal). -/
  tgt : F → N
  /-- Label of a fact. -/
  lab : F → Fin n
  /-- The letter of the endpoint facts. -/
  a : Fin n

attribute [instance] Gadget.nFin Gadget.fFin

namespace Gadget

variable {n : ℕ} (G : Gadget n)

/-- Facts of the completed gadget: the two endpoint facts and the facts of the gadget. -/
inductive CF : Type
  | fin
  | fout
  | g (f : G.F)

/-- Nodes of the completed gadget. -/
inductive CN : Type
  | sin
  | sout
  | pt (p : Pt G.N)

variable {G}

/-- Source of a fact of the completed gadget. -/
def CF.src : G.CF → G.CN
  | .fin => .sin
  | .fout => .sout
  | .g f => .pt (G.src f)

/-- Target of a fact of the completed gadget. -/
def CF.tgt : G.CF → G.CN
  | .fin => .pt .tin
  | .fout => .pt .tout
  | .g f => .pt (.int (G.tgt f))

/-- Label of a fact of the completed gadget. -/
def CF.lab : G.CF → Fin n
  | .fin => G.a
  | .fout => G.a
  | .g f => G.lab f

variable (G)

/-- Walks in the completed gadget using only facts satisfying `K`. -/
def GWalk (K : G.CF → Prop) : G.CN → List (Fin n) → Prop
  | _, [] => True
  | x, ℓ :: w => ∃ f : G.CF, K f ∧ f.src = x ∧ f.lab = ℓ ∧ GWalk K f.tgt w

/-- The facts satisfying `K` contain an `L`-walk. -/
def HasLWalk (L : Set (List (Fin n))) (K : G.CF → Prop) : Prop :=
  ∃ x w, w ∈ L ∧ G.GWalk K x w

/-- The potential at a point, given the potentials `Ptin`, `Ptout` of the endpoints. -/
def preAt (pre : G.N → List (Fin n) → Prop) (Ptin Ptout : List (Fin n) → Prop) :
    Pt G.N → List (Fin n) → Prop
  | .tin => Ptin
  | .tout => Ptout
  | .int x => pre x

/-- `pre` is a potential for the gadget with the facts of `I` removed: it contains the empty
word, contains no word of `L`, and is closed under extension by a remaining fact. -/
def PotOK (L : Set (List (Fin n))) (I : Set G.F) (Ptin Ptout : List (Fin n) → Prop)
    (pre : G.N → List (Fin n) → Prop) : Prop :=
  (∀ x, pre x []) ∧ (∀ x w, pre x w → w ∉ L) ∧
    ∀ f, f ∉ I → ∀ w, G.preAt pre Ptin Ptout (G.src f) w → pre (G.tgt f) (w ++ [G.lab f])

/-- The properties of a gadget used by the reduction, with cost `j`. -/
structure Good (L : Set (List (Fin n))) (j : ℕ) : Prop where
  inj : ∀ f f', G.src f = G.src f' → G.tgt f = G.tgt f' → G.lab f = G.lab f' → f = f'
  nil : [] ∉ L
  single : [G.a] ∉ L
  pat1 : ∃ I : Set G.F, I.ncard ≤ j ∧ ∃ pre, G.PotOK L I (· = []) (fun w => w = [] ∨ w = [G.a]) pre
  pat2 : ∃ I : Set G.F, I.ncard ≤ j ∧ ∃ pre, G.PotOK L I (fun w => w = [] ∨ w = [G.a]) (· = []) pre
  low1 : ∀ C : Set G.F, ¬ G.HasLWalk L (fun f => ∃ h, f = .g h ∧ h ∉ C) → j ≤ C.ncard
  low2 : ∀ C : Set G.F, ¬ G.HasLWalk L (fun f => ∀ h, f = .g h → h ∉ C) → j + 1 ≤ C.ncard

end Gadget

/-! ## The interpretation -/

/-- Tags of the interpretation: `s`, `t` (the endpoint nodes `s_u`, `t_u`, on the diagonal),
`gn x` (the copy of the internal node `x` for the edge `(u, v)`), `ff` (the endpoint fact of
`u`), `gf f` (the copy of the fact `f`), `bk` (the threshold of the input, on the diagonal) and
`be i` (`j` more threshold elements per edge). -/
inductive Tag {n : ℕ} (G : Gadget n) (j : ℕ) : Type
  | s
  | t
  | gn (x : G.N)
  | ff
  | gf (f : G.F)
  | bk
  | be (i : Fin j)

namespace Tag

variable {n : ℕ} {G : Gadget n} {j : ℕ}

/-- Tags as a sum type. -/
def toSum : Tag G j → (Fin 4 ⊕ G.N) ⊕ (G.F ⊕ Fin j)
  | s => .inl (.inl 0)
  | t => .inl (.inl 1)
  | ff => .inl (.inl 2)
  | bk => .inl (.inl 3)
  | gn x => .inl (.inr x)
  | gf f => .inr (.inl f)
  | be i => .inr (.inr i)

theorem toSum_injective : Function.Injective (toSum (G := G) (j := j)) := by
  intro x y h
  cases x <;> cases y <;> simp_all [toSum]

instance : Finite (Tag G j) := Finite.of_injective _ toSum_injective

instance : Nonempty (Tag G j) := ⟨s⟩

end Tag

section Interp

variable (q : Problem.Param) (G : Gadget q.n) (j : ℕ)

/-- `(u, u[1])` is an edge: distinct adjacent vertices. -/
def edgeF : Language.markedGraph.Formula (Fin 1 × Fin 2) :=
  fo%⟨u⟩ ¬ u ≐ u[1] ∧ mgAdj(u, u[1])

/-- `(u, u[1])` is on the diagonal. -/
def diagF : Language.markedGraph.Formula (Fin 1 × Fin 2) :=
  fo%⟨u⟩ u ≐ u[1]

/-- `nodes`. -/
def nodeF : Tag G j → Language.markedGraph.Formula (Fin 1 × Fin 2)
  | .s => diagF
  | .t => diagF
  | .gn _ => edgeF
  | _ => ⊥

/-- `facts`. -/
def factF : Tag G j → Language.markedGraph.Formula (Fin 1 × Fin 2)
  | .ff => diagF
  | .gf _ => edgeF
  | _ => ⊥

/-- `budget`. -/
def budgetF : Tag G j → Language.markedGraph.Formula (Fin 1 × Fin 2)
  | .bk => fo%⟨u⟩ u ≐ u[1] ∧ mgMarked(u)
  | .be _ => edgeF
  | _ => ⊥

open Classical in
/-- `lab ℓ`. -/
noncomputable def labF (ℓ : Fin q.n) : Tag G j → Language.markedGraph.Formula (Fin 1 × Fin 2)
  | .ff => if G.a = ℓ then diagF else ⊥
  | .gf f => if G.lab f = ℓ then edgeF else ⊥
  | _ => ⊥

open Classical in
/-- `src`. -/
noncomputable def srcF : Tag G j → Tag G j → Language.markedGraph.Formula (Fin 2 × Fin 2)
  | .ff, .s => fo%⟨u, v⟩ u ≐ u[1] ∧ v ≐ u ∧ v[1] ≐ u
  | .gf f, .t =>
    if G.src f = .tin then fo%⟨u, v⟩ (¬ u ≐ u[1] ∧ mgAdj(u, u[1])) ∧ v ≐ u ∧ v[1] ≐ u
    else if G.src f = .tout then
      fo%⟨u, v⟩ (¬ u ≐ u[1] ∧ mgAdj(u, u[1])) ∧ v ≐ u[1] ∧ v[1] ≐ u[1]
    else ⊥
  | .gf f, .gn x =>
    if G.src f = .int x then fo%⟨u, v⟩ (¬ u ≐ u[1] ∧ mgAdj(u, u[1])) ∧ v ≐ u ∧ v[1] ≐ u[1]
    else ⊥
  | _, _ => ⊥

open Classical in
/-- `tgt`. -/
noncomputable def tgtF : Tag G j → Tag G j → Language.markedGraph.Formula (Fin 2 × Fin 2)
  | .ff, .t => fo%⟨u, v⟩ u ≐ u[1] ∧ v ≐ u ∧ v[1] ≐ u
  | .gf f, .gn x =>
    if G.tgt f = x then fo%⟨u, v⟩ (¬ u ≐ u[1] ∧ mgAdj(u, u[1])) ∧ v ≐ u ∧ v[1] ≐ u[1]
    else ⊥
  | _, _ => ⊥

/-- The encoding of a marked graph by the gadget `G` (Definition 4.5), as a 2-dimensional
first-order interpretation. -/
noncomputable def interp :
    FOInterpretation Language.markedGraph (Spec.L q) (Tag G j) 2 where
  relFormula {m} R :=
    match m, R with
    | _, Spec.Rel.node => fun ts => nodeF q G j (ts 0)
    | _, Spec.Rel.fact => fun ts => factF q G j (ts 0)
    | _, Spec.Rel.src => fun ts => srcF q G j (ts 0) (ts 1)
    | _, Spec.Rel.tgt => fun ts => tgtF q G j (ts 0) (ts 1)
    | _, Spec.Rel.lab ℓ => fun ts => labF q G j ℓ (ts 0)
    | _, Spec.Rel.budget => fun ts => budgetF q G j (ts 0)

end Interp

/-! ## The interpreted structure, semantically -/

section Semantics

variable {q : Problem.Param} {G : Gadget q.n} {j : ℕ}
variable {A : Type} [Language.markedGraph.Structure A]

/-- Distinct adjacent vertices. -/
def Edge (u v : A) : Prop := u ≠ v ∧ MGAdj u v

/-- Semantic `node`. -/
def nodeP : Tag G j → (Fin 2 → A) → Prop
  | .s, w => w 0 = w 1
  | .t, w => w 0 = w 1
  | .gn _, w => Edge (w 0) (w 1)
  | _, _ => False

/-- Semantic `fact`. -/
def factP : Tag G j → (Fin 2 → A) → Prop
  | .ff, w => w 0 = w 1
  | .gf _, w => Edge (w 0) (w 1)
  | _, _ => False

/-- Semantic `budget`. -/
def budgetP : Tag G j → (Fin 2 → A) → Prop
  | .bk, w => w 0 = w 1 ∧ MGMarked (w 0)
  | .be _, w => Edge (w 0) (w 1)
  | _, _ => False

/-- Semantic `lab ℓ`. -/
def labP (ℓ : Fin q.n) : Tag G j → (Fin 2 → A) → Prop
  | .ff, w => G.a = ℓ ∧ w 0 = w 1
  | .gf f, w => G.lab f = ℓ ∧ Edge (w 0) (w 1)
  | _, _ => False

/-- Semantic `src`. -/
def srcP : Tag G j → (Fin 2 → A) → Tag G j → (Fin 2 → A) → Prop
  | .ff, w, .s, w' => w 0 = w 1 ∧ w' 0 = w 0 ∧ w' 1 = w 0
  | .gf f, w, .t, w' => Edge (w 0) (w 1) ∧
      ((G.src f = .tin ∧ w' 0 = w 0 ∧ w' 1 = w 0) ∨ (G.src f = .tout ∧ w' 0 = w 1 ∧ w' 1 = w 1))
  | .gf f, w, .gn x, w' => Edge (w 0) (w 1) ∧ G.src f = .int x ∧ w' 0 = w 0 ∧ w' 1 = w 1
  | _, _, _, _ => False

/-- Semantic `tgt`. -/
def tgtP : Tag G j → (Fin 2 → A) → Tag G j → (Fin 2 → A) → Prop
  | .ff, w, .t, w' => w 0 = w 1 ∧ w' 0 = w 0 ∧ w' 1 = w 0
  | .gf f, w, .gn x, w' => Edge (w 0) (w 1) ∧ G.tgt f = x ∧ w' 0 = w 0 ∧ w' 1 = w 1
  | _, _, _, _ => False

variable (q G j A)

/-- The interpreted structure. -/
abbrev M := (interp q G j).Map A

variable {q G j A}

/-- The element of the interpreted structure with tag `t` and tuple `w`. -/
def mk (t : Tag G j) (w : Fin 2 → A) : M q G j A := (t, w)

theorem exists_mk (p : M q G j A) : ∃ t w, p = mk t w := by
  obtain ⟨t, w⟩ := p
  exact ⟨t, w, rfl⟩

theorem mk_inj {t t' : Tag G j} {w w' : Fin 2 → A} :
    mk (q := q) t w = mk t' w' ↔ t = t' ∧ w = w' := by
  constructor
  · intro h
    exact ⟨congrArg (fun p : Tag G j × (Fin 2 → A) => p.1) h,
      congrArg (fun p : Tag G j × (Fin 2 → A) => p.2) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem node_iff (t : Tag G j) (w : Fin 2 → A) :
    Spec.Node q (mk (q := q) t w) ↔ nodeP t w := by
  unfold Spec.Node mk
  rw [FOInterpretation.relMap_map]
  cases t <;> simp [interp, nodeF, diagF, edgeF, nodeP, Edge, MGAdj, Formula.realize_rel₂]

theorem fact_iff (t : Tag G j) (w : Fin 2 → A) :
    Spec.Fact q (mk (q := q) t w) ↔ factP t w := by
  unfold Spec.Fact mk
  rw [FOInterpretation.relMap_map]
  cases t <;> simp [interp, factF, diagF, edgeF, factP, Edge, MGAdj, Formula.realize_rel₂]

theorem budget_iff (t : Tag G j) (w : Fin 2 → A) :
    Spec.Budget q (mk (q := q) t w) ↔ budgetP t w := by
  unfold Spec.Budget mk
  rw [FOInterpretation.relMap_map]
  cases t <;> simp [interp, budgetF, diagF, edgeF, budgetP, Edge, MGAdj, MGMarked,
    Formula.realize_rel₂, Formula.realize_rel₁]

theorem lab_iff (ℓ : Fin q.n) (t : Tag G j) (w : Fin 2 → A) :
    Spec.Lab q ℓ (mk (q := q) t w) ↔ labP ℓ t w := by
  unfold Spec.Lab mk
  rw [FOInterpretation.relMap_map]
  cases t with
  | ff => by_cases h : G.a = ℓ <;> simp [interp, labF, labP, h, diagF]
  | gf f =>
    by_cases h : G.lab f = ℓ <;> simp [interp, labF, labP, h, edgeF, Edge, MGAdj,
      Formula.realize_rel₂]
  | _ => simp [interp, labF, labP]

theorem src_iff (t : Tag G j) (w : Fin 2 → A) (t' : Tag G j) (w' : Fin 2 → A) :
    Spec.Src q (mk (q := q) t w) (mk t' w') ↔ srcP t w t' w' := by
  unfold Spec.Src mk
  rw [FOInterpretation.relMap_map]
  cases t with
  | ff => cases t' <;> simp [interp, srcF, srcP]
  | gf f =>
    cases t' with
    | t =>
      cases hs : G.src f <;> simp [interp, srcF, srcP, hs, Edge, MGAdj, Formula.realize_rel₂]
    | gn x =>
      by_cases hs : G.src f = .int x <;>
        simp [interp, srcF, srcP, hs, Edge, MGAdj, Formula.realize_rel₂]
    | _ => simp [interp, srcF, srcP]
  | _ => cases t' <;> simp [interp, srcF, srcP]

theorem tgt_iff (t : Tag G j) (w : Fin 2 → A) (t' : Tag G j) (w' : Fin 2 → A) :
    Spec.Tgt q (mk (q := q) t w) (mk t' w') ↔ tgtP t w t' w' := by
  unfold Spec.Tgt mk
  rw [FOInterpretation.relMap_map]
  cases t with
  | ff => cases t' <;> simp [interp, tgtF, tgtP]
  | gf f =>
    cases t' with
    | gn x =>
      by_cases hs : G.tgt f = x <;>
        simp [interp, tgtF, tgtP, hs, Edge, MGAdj, Formula.realize_rel₂]
    | _ => simp [interp, tgtF, tgtP]
  | _ => cases t' <;> simp [interp, tgtF, tgtP]

theorem mk_eq {t t' : Tag G j} {w w' : Fin 2 → A} (ht : t = t') (h0 : w 0 = w' 0)
    (h1 : w 1 = w' 1) : mk (q := q) t w = mk t' w' := by
  subst ht
  have : w = w' := funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)
  subst this
  rfl

end Semantics

/-! ## Well-formedness -/

section WF

variable {q : Problem.Param} {G : Gadget q.n} {j : ℕ}
variable {A : Type} [Language.markedGraph.Structure A]

theorem interp_wf (hinj : ∀ f f', G.src f = G.src f' → G.tgt f = G.tgt f' →
    G.lab f = G.lab f' → f = f') : Spec.WF q (M q G j A) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p₀
    obtain ⟨t, w, rfl⟩ := exists_mk p₀
    rw [node_iff, fact_iff]
    cases t <;> simp [nodeP, factP]
  · intro p₀
    obtain ⟨t, w, rfl⟩ := exists_mk p₀
    rw [node_iff, budget_iff]
    cases t <;> simp [nodeP, budgetP]
  · intro p₀
    obtain ⟨t, w, rfl⟩ := exists_mk p₀
    rw [fact_iff, budget_iff]
    cases t <;> simp [factP, budgetP]
  · intro p₀ p₁ h
    obtain ⟨t, w, rfl⟩ := exists_mk p₀
    obtain ⟨t', w', rfl⟩ := exists_mk p₁
    rw [src_iff] at h
    rw [fact_iff, node_iff]
    cases t <;> cases t' <;> simp only [srcP] at h <;> simp only [factP, nodeP]
    · exact ⟨h.1, by rw [h.2.1, h.2.2]⟩
    · rcases h with ⟨he, ⟨-, h0, h1⟩ | ⟨-, h0, h1⟩⟩
      · exact ⟨he, by rw [h0, h1]⟩
      · exact ⟨he, by rw [h0, h1]⟩
    · exact ⟨h.1, by rw [h.2.2.1, h.2.2.2]; exact h.1⟩
  · intro p₀ p₁ h
    obtain ⟨t, w, rfl⟩ := exists_mk p₀
    obtain ⟨t', w', rfl⟩ := exists_mk p₁
    rw [tgt_iff] at h
    rw [fact_iff, node_iff]
    cases t <;> cases t' <;> simp only [tgtP] at h <;> simp only [factP, nodeP]
    · exact ⟨h.1, by rw [h.2.1, h.2.2]⟩
    · exact ⟨h.1, by rw [h.2.2.1, h.2.2.2]; exact h.1⟩
  · intro ℓ p₀ h
    obtain ⟨t, w, rfl⟩ := exists_mk p₀
    rw [lab_iff] at h
    rw [fact_iff]
    cases t <;> simp only [labP] at h <;> simp only [factP]
    · exact h.2
    · exact h.2
  · intro p₀ h
    obtain ⟨t, w, rfl⟩ := exists_mk p₀
    rw [fact_iff] at h
    cases t <;> simp only [factP] at h
    · exact ⟨mk Tag.s w, by rw [src_iff]; exact ⟨h, rfl, h.symm⟩⟩
    · rename_i f
      cases hs : G.src f with
      | tin => exact ⟨mk Tag.t ![w 0, w 0], by rw [src_iff]; simp [srcP, hs, h]⟩
      | tout => exact ⟨mk Tag.t ![w 1, w 1], by rw [src_iff]; simp [srcP, hs, h]⟩
      | int x => exact ⟨mk (Tag.gn x) w, by rw [src_iff]; simp [srcP, hs, h]⟩
  · intro p₀ p₁ p₂ ⟨h₁, h₂⟩
    obtain ⟨t, w, rfl⟩ := exists_mk p₀
    obtain ⟨t₁, w₁, rfl⟩ := exists_mk p₁
    obtain ⟨t₂, w₂, rfl⟩ := exists_mk p₂
    rw [src_iff] at h₁ h₂
    cases t <;> cases t₁ <;> cases t₂ <;> simp only [srcP] at h₁ h₂
    · exact mk_eq rfl (h₁.2.1.trans h₂.2.1.symm) (h₁.2.2.trans h₂.2.2.symm)
    · rcases h₁ with ⟨he, ⟨hs₁, a₁, b₁⟩ | ⟨hs₁, a₁, b₁⟩⟩ <;>
        rcases h₂ with ⟨-, ⟨hs₂, a₂, b₂⟩ | ⟨hs₂, a₂, b₂⟩⟩
      · exact mk_eq rfl (a₁.trans a₂.symm) (b₁.trans b₂.symm)
      · rw [hs₁] at hs₂; cases hs₂
      · rw [hs₁] at hs₂; cases hs₂
      · exact mk_eq rfl (a₁.trans a₂.symm) (b₁.trans b₂.symm)
    · rcases h₁ with ⟨-, ⟨hs₁, -⟩ | ⟨hs₁, -⟩⟩ <;> rw [hs₁] at h₂ <;> cases h₂.2.1
    · rcases h₂ with ⟨-, ⟨hs₂, -⟩ | ⟨hs₂, -⟩⟩ <;> rw [hs₂] at h₁ <;> cases h₁.2.1
    · rename_i f x y
      have : x = y := by
        have := h₁.2.1.symm.trans h₂.2.1
        cases this; rfl
      subst this
      exact mk_eq rfl (h₁.2.2.1.trans h₂.2.2.1.symm) (h₁.2.2.2.trans h₂.2.2.2.symm)
  · intro p₀ h
    obtain ⟨t, w, rfl⟩ := exists_mk p₀
    rw [fact_iff] at h
    cases t <;> simp only [factP] at h
    · exact ⟨mk Tag.t w, by rw [tgt_iff]; exact ⟨h, rfl, h.symm⟩⟩
    · rename_i f
      exact ⟨mk (Tag.gn (G.tgt f)) w, by rw [tgt_iff]; simp [tgtP, h]⟩
  · intro p₀ p₁ p₂ ⟨h₁, h₂⟩
    obtain ⟨t, w, rfl⟩ := exists_mk p₀
    obtain ⟨t₁, w₁, rfl⟩ := exists_mk p₁
    obtain ⟨t₂, w₂, rfl⟩ := exists_mk p₂
    rw [tgt_iff] at h₁ h₂
    cases t <;> cases t₁ <;> cases t₂ <;> simp only [tgtP] at h₁ h₂
    · exact mk_eq rfl (h₁.2.1.trans h₂.2.1.symm) (h₁.2.2.trans h₂.2.2.symm)
    · rename_i f x y
      have : x = y := h₁.2.1.symm.trans h₂.2.1
      subst this
      exact mk_eq rfl (h₁.2.2.1.trans h₂.2.2.1.symm) (h₁.2.2.2.trans h₂.2.2.2.symm)
  · intro ℓ ℓ' hne p₀ ⟨h₁, h₂⟩
    obtain ⟨t, w, rfl⟩ := exists_mk p₀
    rw [lab_iff] at h₁ h₂
    cases t <;> simp only [labP] at h₁ h₂
    · exact hne (h₁.1.symm.trans h₂.1)
    · exact hne (h₁.1.symm.trans h₂.1)
  · intro ℓ p₁ p₂ pu pv ⟨hl₁, hl₂, hs₁, hs₂, ht₁, ht₂⟩
    obtain ⟨t₁, w₁, rfl⟩ := exists_mk p₁
    obtain ⟨t₂, w₂, rfl⟩ := exists_mk p₂
    obtain ⟨tu, wu, rfl⟩ := exists_mk pu
    obtain ⟨tv, wv, rfl⟩ := exists_mk pv
    rw [lab_iff] at hl₁ hl₂
    rw [src_iff] at hs₁ hs₂
    rw [tgt_iff] at ht₁ ht₂
    cases t₁ <;> cases t₂ <;> cases tu <;> cases tv <;>
      simp only [labP, srcP, tgtP] at hl₁ hl₂ hs₁ hs₂ ht₁ ht₂
    · -- two endpoint facts
      refine mk_eq rfl ?_ ?_
      · exact ht₁.2.1.symm.trans ht₂.2.1
      · rw [← hl₁.2, ← hl₂.2]; exact ht₁.2.1.symm.trans ht₂.2.1
    · rename_i f₁ f₂ x
      have hw : w₁ = w₂ := funext (Fin.forall_fin_two.mpr
        ⟨ht₁.2.2.1.symm.trans ht₂.2.2.1, ht₁.2.2.2.symm.trans ht₂.2.2.2⟩)
      subst hw
      have hf : f₁ = f₂ := by
        refine hinj f₁ f₂ ?_ (ht₁.2.1.trans ht₂.2.1.symm) (hl₁.1.trans hl₂.1.symm)
        rcases hs₁ with ⟨he, ⟨a₁, b₁, c₁⟩ | ⟨a₁, b₁, c₁⟩⟩ <;>
          rcases hs₂ with ⟨-, ⟨a₂, b₂, c₂⟩ | ⟨a₂, b₂, c₂⟩⟩
        · rw [a₁, a₂]
        · exact absurd (b₁.symm.trans b₂) he.1
        · exact absurd (b₂.symm.trans b₁) he.1
        · rw [a₁, a₂]
      rw [hf]
    · rename_i f₁ f₂ y x
      have hw : w₁ = w₂ := funext (Fin.forall_fin_two.mpr
        ⟨ht₁.2.2.1.symm.trans ht₂.2.2.1, ht₁.2.2.2.symm.trans ht₂.2.2.2⟩)
      subst hw
      have hf : f₁ = f₂ := hinj f₁ f₂ (hs₁.2.1.trans hs₂.2.1.symm)
        (ht₁.2.1.trans ht₂.2.1.symm) (hl₁.1.trans hl₂.1.symm)
      rw [hf]

end WF

/-! ## Walks and potentials on structures -/

section SpecWalks

variable {q : Problem.Param} {B : Type} [(Spec.L q).Structure B]

theorem walk_pre (K : B → Prop) (pre : B → List (Fin q.n) → Prop)
    (hstep : ∀ f u v ℓ, K f → Spec.Lab q ℓ f → Spec.Src q f u → Spec.Tgt q f v →
      ∀ w, pre u w → pre v (w ++ [ℓ])) :
    ∀ (α : List (Fin q.n)) (u : B) (w : List (Fin q.n)), Spec.WalkFrom q K u α → pre u w →
      ∃ v, pre v (w ++ α)
  | [], u, w, _, h => ⟨u, by simpa using h⟩
  | ℓ :: α, u, w, ⟨f, v, hK, hl, hs, ht, hw⟩, h => by
    obtain ⟨v', hv'⟩ := walk_pre K pre hstep α v (w ++ [ℓ]) hw (hstep f u v ℓ hK hl hs ht w h)
    exact ⟨v', by simpa using hv'⟩

/-- A potential excludes all `L`-walks. -/
theorem not_sat_of_pre (K : B → Prop) (pre : B → List (Fin q.n) → Prop)
    (hnil : ∀ u, pre u []) (hsafe : ∀ u w, pre u w → w ∉ q.L) (hε : [] ∉ q.L)
    (hstep : ∀ f u v ℓ, K f → Spec.Lab q ℓ f → Spec.Src q f u → Spec.Tgt q f v →
      ∀ w, pre u w → pre v (w ++ [ℓ])) : ¬ Spec.Sat q K := by
  rintro ⟨α, hα, h | ⟨u, hw⟩⟩
  · subst h; exact hε hα
  · obtain ⟨v, hv⟩ := walk_pre K pre hstep α u [] hw (hnil u)
    exact hsafe v _ hv (by simpa using hα)

end SpecWalks

/-! ## Copies of the completed gadget -/

section Copies

variable {q : Problem.Param} {G : Gadget q.n} {j : ℕ}
variable {A : Type} [Language.markedGraph.Structure A]

/-- The node of the copy of the completed gadget for the edge `(u, v)`. -/
def cnode (u v : A) : G.CN → M q G j A
  | .sin => mk Tag.s ![u, u]
  | .sout => mk Tag.s ![v, v]
  | .pt .tin => mk Tag.t ![u, u]
  | .pt .tout => mk Tag.t ![v, v]
  | .pt (.int x) => mk (Tag.gn x) ![u, v]

/-- The fact of the copy of the completed gadget for the edge `(u, v)`. -/
def cfact (u v : A) : G.CF → M q G j A
  | .fin => mk Tag.ff ![u, u]
  | .fout => mk Tag.ff ![v, v]
  | .g h => mk (Tag.gf h) ![u, v]

theorem cfact_src {u v : A} (he : Edge u v) (c : G.CF) :
    Spec.Src q (cfact (j := j) u v c) (cnode u v c.src) := by
  cases c with
  | fin => simp only [cfact, cnode, Gadget.CF.src]; rw [src_iff]; simp [srcP]
  | fout => simp only [cfact, cnode, Gadget.CF.src]; rw [src_iff]; simp [srcP]
  | g h =>
    simp only [cfact, Gadget.CF.src]
    cases hs : G.src h with
    | tin => simp only [cnode]; rw [src_iff]; simp [srcP, hs, he]
    | tout => simp only [cnode]; rw [src_iff]; simp [srcP, hs, he]
    | int x => simp only [cnode]; rw [src_iff]; simp [srcP, hs, he]

theorem cfact_tgt {u v : A} (he : Edge u v) (c : G.CF) :
    Spec.Tgt q (cfact (j := j) u v c) (cnode u v c.tgt) := by
  cases c with
  | fin => simp only [cfact, cnode, Gadget.CF.tgt]; rw [tgt_iff]; simp [tgtP]
  | fout => simp only [cfact, cnode, Gadget.CF.tgt]; rw [tgt_iff]; simp [tgtP]
  | g h => simp only [cfact, cnode, Gadget.CF.tgt]; rw [tgt_iff]; simp [tgtP, he]

theorem cfact_lab {u v : A} (he : Edge u v) (c : G.CF) :
    Spec.Lab q c.lab (cfact (j := j) u v c) := by
  cases c with
  | fin => simp only [cfact, Gadget.CF.lab]; rw [lab_iff]; simp [labP]
  | fout => simp only [cfact, Gadget.CF.lab]; rw [lab_iff]; simp [labP]
  | g h => simp only [cfact, Gadget.CF.lab]; rw [lab_iff]; simp [labP, he]

theorem cfact_fact {u v : A} (he : Edge u v) (c : G.CF) :
    Spec.Fact q (cfact (j := j) u v c) := by
  cases c with
  | fin => simp only [cfact]; rw [fact_iff]; simp [factP]
  | fout => simp only [cfact]; rw [fact_iff]; simp [factP]
  | g h => simp only [cfact]; rw [fact_iff]; simpa [factP] using he

/-- Walks of the completed gadget are walks of its copies. -/
theorem gwalk_transfer {u v : A} (he : Edge u v) (K' : G.CF → Prop) (K : M q G j A → Prop)
    (hK : ∀ c, K' c → K (cfact u v c)) :
    ∀ (w : List (Fin q.n)) (x : G.CN), G.GWalk K' x w → Spec.WalkFrom q K (cnode u v x) w
  | [], _, _ => trivial
  | ℓ :: w, x, ⟨c, hc, hsrc, hlab, hw⟩ => by
    refine ⟨cfact u v c, cnode u v c.tgt, hK c hc, hlab ▸ cfact_lab he c, hsrc ▸ cfact_src he c,
      cfact_tgt he c, gwalk_transfer he K' K hK w c.tgt hw⟩

end Copies

/-! ## Counting -/

section Counting

variable {q : Problem.Param} {G : Gadget q.n} {j : ℕ}
variable {A : Type} [Language.markedGraph.Structure A]

variable (A) in
/-- The edges of a finite marked graph, as a finset of ordered pairs. -/
noncomputable def edges [Finite A] : Finset (A × A) :=
  (Set.toFinite {e : A × A | Edge e.1 e.2}).toFinset

theorem mem_edges [Finite A] {e : A × A} : e ∈ edges A ↔ Edge e.1 e.2 :=
  Set.Finite.mem_toFinset _

theorem ffE_injective :
    Function.Injective (fun u : A => mk (q := q) (G := G) (j := j) Tag.ff ![u, u]) := by
  intro u u' h
  have := congrFun (mk_inj.mp h).2 0
  simpa using this

theorem gfE_injective (u v : A) :
    Function.Injective (fun h : G.F => mk (q := q) (j := j) (Tag.gf h) ![u, v]) := by
  intro h h' hh
  have := (mk_inj.mp hh).1
  simpa using this

/-- A set of facts of the encoding splits into endpoint facts and facts of the copies. -/
theorem ncard_split [Finite A] (C : Set (M q G j A)) (hC : ∀ p ∈ C, Spec.Fact q p) :
    C.ncard = {u : A | mk (q := q) (G := G) (j := j) Tag.ff ![u, u] ∈ C}.ncard +
      ∑ e ∈ edges A, {h : G.F | mk (q := q) (j := j) (Tag.gf h) ![e.1, e.2] ∈ C}.ncard := by
  classical
  have : Finite (M q G j A) := (interp q G j).map_finite A
  set C₁ : Set (M q G j A) := (fun u : A => mk (q := q) (G := G) (j := j) Tag.ff ![u, u]) ''
    {u : A | mk (q := q) (G := G) (j := j) Tag.ff ![u, u] ∈ C}
  set T : A × A → Finset (M q G j A) := fun e =>
    (Set.toFinite {h : G.F | mk (q := q) (j := j) (Tag.gf h) ![e.1, e.2] ∈ C}).toFinset.image
      (fun h : G.F => mk (q := q) (j := j) (Tag.gf h) ![e.1, e.2])
  have hT : ∀ p, p ∈ ((edges A).biUnion T : Set (M q G j A)) ↔
      ∃ e ∈ edges A, ∃ h : G.F, mk (q := q) (j := j) (Tag.gf h) ![e.1, e.2] ∈ C ∧
        mk (q := q) (j := j) (Tag.gf h) ![e.1, e.2] = p := by
    intro p
    rw [Finset.mem_coe, Finset.mem_biUnion]
    simp only [T, Finset.mem_image, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨e, he, h, hh, rfl⟩
      exact ⟨e, he, h, hh, rfl⟩
    · rintro ⟨e, he, h, hh, rfl⟩
      exact ⟨e, he, h, hh, rfl⟩
  have hsplit : C = C₁ ∪ ↑((edges A).biUnion T) := by
    ext p
    obtain ⟨t, w, rfl⟩ := exists_mk p
    rw [Set.mem_union, hT]
    constructor
    · intro hp
      have hf := hC _ hp
      rw [fact_iff] at hf
      cases t with
      | ff =>
        left
        simp only [factP] at hf
        have hw : mk (q := q) (G := G) (j := j) Tag.ff ![w 0, w 0] = mk Tag.ff w :=
          mk_eq rfl (by simp) (by simp [hf])
        refine ⟨w 0, ?_, hw⟩
        show mk (q := q) (G := G) (j := j) Tag.ff ![w 0, w 0] ∈ C
        rw [hw]
        exact hp
      | gf h =>
        right
        simp only [factP] at hf
        have hw : mk (q := q) (j := j) (Tag.gf h) ![w 0, w 1] = mk (Tag.gf h) w :=
          mk_eq rfl (by simp) (by simp)
        exact ⟨(w 0, w 1), mem_edges.mpr hf, h, by rw [hw]; exact hp, hw⟩
      | _ => simp [factP] at hf
    · rintro (⟨u, hu, he⟩ | ⟨e, -, h, hh, he⟩)
      · rw [← he]; exact hu
      · rw [← he]; exact hh
  have hdisj : Disjoint C₁ ↑((edges A).biUnion T) := by
    rw [Set.disjoint_left]
    rintro p ⟨u, -, hpu⟩ hp
    rw [hT] at hp
    subst hpu
    obtain ⟨e, -, h, -, he⟩ := hp
    have := (mk_inj.mp he).1
    simp at this
  have hC' : C.ncard = (C₁ ∪ ↑((edges A).biUnion T)).ncard := by rw [← hsplit]
  rw [hC', Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ ffE_injective,
    Set.ncard_coe_finset, Finset.card_biUnion]
  · congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [T]
    rw [Finset.card_image_of_injective _ (gfE_injective _ _), ← Set.ncard_eq_toFinset_card]
  · intro e _ e' _ hne
    show Disjoint (T e) (T e')
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [T, Finset.mem_image] at hp hp'
    obtain ⟨h, -, rfl⟩ := hp
    obtain ⟨h', -, he⟩ := hp'
    apply hne
    have h0 := congrFun (mk_inj.mp he).2 0
    have h1 := congrFun (mk_inj.mp he).2 1
    simp at h0 h1
    exact Prod.ext h0.symm h1.symm

theorem budget_ncard [Finite A] :
    {p : M q G j A | Spec.Budget q p}.ncard = {u : A | MGMarked u}.ncard + (edges A).card * j := by
  classical
  have : Finite (M q G j A) := (interp q G j).map_finite A
  set B₁ : Set (M q G j A) := (fun u : A => mk (q := q) (G := G) (j := j) Tag.bk ![u, u]) ''
    {u : A | MGMarked u}
  set T : A × A → Finset (M q G j A) := fun e =>
    Finset.univ.image (fun i : Fin j => mk (q := q) (Tag.be i) ![e.1, e.2])
  have hT : ∀ p, p ∈ ((edges A).biUnion T : Set (M q G j A)) ↔
      ∃ e ∈ edges A, ∃ i : Fin j, mk (q := q) (Tag.be i) ![e.1, e.2] = p := by
    intro p
    rw [Finset.mem_coe, Finset.mem_biUnion]
    simp only [T, Finset.mem_image, Finset.mem_univ, true_and]
  have hsplit : {p : M q G j A | Spec.Budget q p} = B₁ ∪ ↑((edges A).biUnion T) := by
    ext p
    obtain ⟨t, w, rfl⟩ := exists_mk p
    rw [Set.mem_union, hT, Set.mem_setOf_eq, budget_iff]
    constructor
    · intro hb
      cases t with
      | bk =>
        left
        simp only [budgetP] at hb
        exact ⟨w 0, hb.2, mk_eq rfl (by simp) (by simp [hb.1])⟩
      | be i =>
        right
        simp only [budgetP] at hb
        exact ⟨(w 0, w 1), mem_edges.mpr hb, i, mk_eq rfl (by simp) (by simp)⟩
      | _ => simp [budgetP] at hb
    · rintro (⟨u, hu, he⟩ | ⟨e, he, i, hi⟩)
      · obtain ⟨rfl, rfl⟩ := mk_inj.mp he
        simpa [budgetP] using hu
      · obtain ⟨rfl, rfl⟩ := mk_inj.mp hi
        simpa [budgetP] using mem_edges.mp he
  have hdisj : Disjoint B₁ ↑((edges A).biUnion T) := by
    rw [Set.disjoint_left]
    rintro p ⟨u, -, hpu⟩ hp
    rw [hT] at hp
    subst hpu
    obtain ⟨e, -, i, he⟩ := hp
    have := (mk_inj.mp he).1
    simp at this
  have hinj : Function.Injective (fun u : A => mk (q := q) (G := G) (j := j) Tag.bk ![u, u]) := by
    intro u u' h
    have := congrFun (mk_inj.mp h).2 0
    simpa using this
  rw [hsplit, Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ hinj,
    Set.ncard_coe_finset, Finset.card_biUnion]
  · congr 1
    rw [Finset.sum_const_nat (m := j)]
    intro e _
    simp only [T]
    rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro i i' h
    have := (mk_inj.mp h).1
    simpa using this
  · intro e _ e' _ hne
    show Disjoint (T e) (T e')
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [T, Finset.mem_image] at hp hp'
    obtain ⟨i, -, rfl⟩ := hp
    obtain ⟨i', -, he⟩ := hp'
    apply hne
    have h0 := congrFun (mk_inj.mp he).2 0
    have h1 := congrFun (mk_inj.mp he).2 1
    simp at h0 h1
    exact Prod.ext h0.symm h1.symm

end Counting

/-! ## Correctness of the reduction -/

section Correctness

variable {q : Problem.Param} {G : Gadget q.n} {j : ℕ}
variable {A : Type} [Language.markedGraph.Structure A]

theorem labels_of_fact (p : M q G j A) (hp : Spec.Fact q p) : ∃ ℓ, Spec.Lab q ℓ p := by
  obtain ⟨t, w, rfl⟩ := exists_mk p
  rw [fact_iff] at hp
  cases t with
  | ff => exact ⟨G.a, by rw [lab_iff]; exact ⟨rfl, hp⟩⟩
  | gf h => exact ⟨G.lab h, by rw [lab_iff]; exact ⟨rfl, hp⟩⟩
  | _ => simp [factP] at hp

/-- The contingency set built from a vertex cover `S`. -/
def cutP (S : A → Prop) (I₁ I₂ : Set G.F) : Tag G j → (Fin 2 → A) → Prop
  | .ff, w => w 0 = w 1 ∧ S (w 0)
  | .gf f, w => Edge (w 0) (w 1) ∧ ((S (w 0) ∧ f ∈ I₁) ∨ (¬ S (w 0) ∧ f ∈ I₂))
  | _, _ => False

/-- The potential built from a vertex cover `S`. -/
def preT (S : A → Prop) (pre₁ pre₂ : G.N → List (Fin q.n) → Prop) :
    Tag G j → (Fin 2 → A) → List (Fin q.n) → Prop
  | .t, w, l => l = [] ∨ (¬ S (w 0) ∧ l = [G.a])
  | .gn x, w, l => (S (w 0) ∧ pre₁ x l) ∨ (¬ S (w 0) ∧ pre₂ x l)
  | _, _, l => l = []

/-- Upper bound: a vertex cover gives a contingency set. -/
theorem holds_of_cover [Finite A] (hG : G.Good q.L j) (S : A → Prop)
    (hS : ∀ x y, x ≠ y → MGAdj x y → S x ∨ S y)
    (hcard : {x | S x}.ncard ≤ {x | MGMarked (A := A) x}.ncard) :
    Spec.Holds q (M q G j A) := by
  obtain ⟨I₁, hI₁, pre₁, hp₁nil, hp₁safe, hp₁step⟩ := hG.pat1
  obtain ⟨I₂, hI₂, pre₂, hp₂nil, hp₂safe, hp₂step⟩ := hG.pat2
  set C : Set (M q G j A) := {p | ∃ t w, p = mk t w ∧ cutP S I₁ I₂ t w} with hCdef
  have hmemC : ∀ t w, mk (q := q) t w ∈ C ↔ cutP S I₁ I₂ t w := by
    intro t w
    constructor
    · rintro ⟨t', w', he, hc⟩
      obtain ⟨rfl, rfl⟩ := mk_inj.mp he
      exact hc
    · intro hc
      exact ⟨t, w, rfl, hc⟩
  have hCfact : ∀ p ∈ C, Spec.Fact q p := by
    rintro p ⟨t, w, rfl, hc⟩
    rw [fact_iff]
    cases t <;> simp only [cutP] at hc <;> simp only [factP]
    · exact hc.1
    · exact hc.1
  refine ⟨(interp q G j).map_finite A, labels_of_fact, C, hCfact, ?_, ?_⟩
  · -- the size of the contingency set
    rw [ncard_split C hCfact, budget_ncard]
    have h1 : {u : A | mk (q := q) (G := G) (j := j) Tag.ff ![u, u] ∈ C} = {x | S x} := by
      ext u
      rw [Set.mem_setOf_eq, hmemC]
      simp [cutP]
    have h2 : ∀ e ∈ edges A,
        {h : G.F | mk (q := q) (j := j) (Tag.gf h) ![e.1, e.2] ∈ C}.ncard ≤ j := by
      intro e he
      have he' := mem_edges.mp he
      by_cases hs : S e.1
      · have : {h : G.F | mk (q := q) (j := j) (Tag.gf h) ![e.1, e.2] ∈ C} = I₁ := by
          ext h
          rw [Set.mem_setOf_eq, hmemC]
          simp [cutP, he', hs]
        rw [this]; exact hI₁
      · have : {h : G.F | mk (q := q) (j := j) (Tag.gf h) ![e.1, e.2] ∈ C} = I₂ := by
          ext h
          rw [Set.mem_setOf_eq, hmemC]
          simp [cutP, he', hs]
        rw [this]; exact hI₂
    rw [h1]
    have := Finset.sum_le_sum h2
    rw [Finset.sum_const, smul_eq_mul] at this
    omega
  · -- no walk survives: a potential
    refine not_sat_of_pre (fun p => Spec.Fact q p ∧ p ∉ C)
      (fun p l => ∃ t w, p = mk t w ∧ preT S pre₁ pre₂ t w l) ?_ ?_ hG.nil ?_
    · intro p
      obtain ⟨t, w, rfl⟩ := exists_mk p
      refine ⟨t, w, rfl, ?_⟩
      cases t with
      | t => exact Or.inl rfl
      | gn x =>
        by_cases hs : S (w 0)
        · exact Or.inl ⟨hs, hp₁nil x⟩
        · exact Or.inr ⟨hs, hp₂nil x⟩
      | _ => rfl
    · rintro p l ⟨t, w, rfl, hl⟩
      cases t with
      | t =>
        rcases hl with rfl | ⟨-, rfl⟩
        · exact hG.nil
        · exact hG.single
      | gn x =>
        rcases hl with ⟨-, hl⟩ | ⟨-, hl⟩
        · exact hp₁safe x l hl
        · exact hp₂safe x l hl
      | _ => simp only [preT] at hl; subst hl; exact hG.nil
    · rintro f u v ℓ ⟨hf, hfC⟩ hl hs ht l ⟨tu, wu, rfl, hu⟩
      obtain ⟨tf, wf, rfl⟩ := exists_mk f
      obtain ⟨tv, wv, rfl⟩ := exists_mk v
      refine ⟨tv, wv, rfl, ?_⟩
      rw [hmemC] at hfC
      rw [fact_iff] at hf
      rw [lab_iff] at hl
      rw [src_iff] at hs
      rw [tgt_iff] at ht
      cases tf with
      | ff =>
        cases tu <;> simp only [srcP] at hs
        cases tv <;> simp only [tgtP] at ht
        simp only [preT] at hu
        subst hu
        simp only [labP] at hl
        obtain ⟨rfl, -⟩ := hl
        simp only [cutP, not_and] at hfC
        simp only [preT]
        right
        refine ⟨?_, rfl⟩
        rw [ht.2.1]
        exact hfC ht.1
      | gf h =>
        simp only [labP] at hl
        obtain ⟨rfl, he⟩ := hl
        cases tv <;> simp only [tgtP] at ht
        rename_i y
        obtain ⟨-, rfl, hv0, hv1⟩ := ht
        simp only [preT]
        rw [hv0]
        simp only [cutP, not_or, not_and] at hfC
        by_cases hS0 : S (wf 0)
        · left
          refine ⟨hS0, hp₁step h ((hfC he).1 hS0) l ?_⟩
          cases tu <;> simp only [srcP] at hs
          · rcases hs with ⟨-, ⟨hsrc, h0, -⟩ | ⟨hsrc, h0, -⟩⟩
            · rw [hsrc]
              simp only [Gadget.preAt]
              simp only [preT] at hu
              rcases hu with hu | ⟨hn, -⟩
              · exact hu
              · exact absurd (h0 ▸ hS0) hn
            · rw [hsrc]
              simp only [Gadget.preAt]
              simp only [preT] at hu
              rcases hu with hu | ⟨-, hu⟩
              · exact Or.inl hu
              · exact Or.inr hu
          · rename_i x
            obtain ⟨-, hsrc, h0, -⟩ := hs
            rw [hsrc]
            simp only [Gadget.preAt]
            simp only [preT] at hu
            rcases hu with ⟨-, hu⟩ | ⟨hn, -⟩
            · exact hu
            · exact absurd (h0 ▸ hS0) hn
        · right
          refine ⟨hS0, hp₂step h ((hfC he).2 hS0) l ?_⟩
          cases tu <;> simp only [srcP] at hs
          · rcases hs with ⟨-, ⟨hsrc, h0, -⟩ | ⟨hsrc, h0, -⟩⟩
            · rw [hsrc]
              simp only [Gadget.preAt]
              simp only [preT] at hu
              rcases hu with hu | ⟨-, hu⟩
              · exact Or.inl hu
              · exact Or.inr hu
            · rw [hsrc]
              simp only [Gadget.preAt]
              simp only [preT] at hu
              have hS1 : S (wf 1) := (hS _ _ he.1 he.2).resolve_left hS0
              rcases hu with hu | ⟨hn, -⟩
              · exact hu
              · exact absurd (h0 ▸ hS1) hn
          · rename_i x
            obtain ⟨-, hsrc, h0, -⟩ := hs
            rw [hsrc]
            simp only [Gadget.preAt]
            simp only [preT] at hu
            rcases hu with ⟨hn, -⟩ | ⟨-, hu⟩
            · exact absurd (h0 ▸ hn) hS0
            · exact hu
      | _ => simp [factP] at hf

/-- Lower bound: a contingency set gives a vertex cover. -/
theorem cover_of_holds [Finite A] (hG : G.Good q.L j) (h : Spec.Holds q (M q G j A)) :
    ∃ S : A → Prop, (∀ x y, x ≠ y → MGAdj x y → S x ∨ S y) ∧
      {x | S x}.ncard ≤ {x | MGMarked (A := A) x}.ncard := by
  classical
  obtain ⟨-, -, C, hCf, hcard, hsat⟩ := h
  set CF : Set A := {u | mk (q := q) (G := G) (j := j) Tag.ff ![u, u] ∈ C}
  set Ce : A × A → Set G.F := fun e => {h | mk (q := q) (j := j) (Tag.gf h) ![e.1, e.2] ∈ C}
  set bad : A × A → Prop := fun e =>
    mk (q := q) (G := G) (j := j) Tag.ff ![e.1, e.1] ∉ C ∧
      mk (q := q) (G := G) (j := j) Tag.ff ![e.2, e.2] ∉ C
  -- any walk of a copy of the completed gadget avoiding `C` contradicts `hsat`
  have hwalk : ∀ e ∈ edges A, ∀ K' : G.CF → Prop,
      (∀ c, K' c → cfact (q := q) (j := j) e.1 e.2 c ∉ C) → ¬ G.HasLWalk q.L K' := by
    rintro e he K' hK ⟨x, w, hw, hgw⟩
    have he' := mem_edges.mp he
    apply hsat
    refine ⟨w, hw, Or.inr ⟨cnode e.1 e.2 x, gwalk_transfer he' K' _ ?_ w x hgw⟩⟩
    intro c hc
    exact ⟨cfact_fact he' c, hK c hc⟩
  have hlow : ∀ e ∈ edges A, j + (if bad e then 1 else 0) ≤ (Ce e).ncard := by
    intro e he
    by_cases hb : bad e
    · rw [if_pos hb]
      refine hG.low2 (Ce e) (hwalk e he _ ?_)
      intro c hc
      cases c with
      | fin => exact hb.1
      | fout => exact hb.2
      | g h => exact hc h rfl
    · rw [if_neg hb, Nat.add_zero]
      refine hG.low1 (Ce e) (hwalk e he _ ?_)
      rintro c ⟨h, rfl, hh⟩
      exact hh
  set Bad := (edges A).filter bad
  refine ⟨fun u => u ∈ CF ∨ ∃ e ∈ Bad, e.1 = u, ?_, ?_⟩
  · intro x y hxy hadj
    have he : (x, y) ∈ edges A := mem_edges.mpr ⟨hxy, hadj⟩
    by_cases hx : mk (q := q) (G := G) (j := j) Tag.ff ![x, x] ∈ C
    · exact Or.inl (Or.inl hx)
    by_cases hy : mk (q := q) (G := G) (j := j) Tag.ff ![y, y] ∈ C
    · exact Or.inr (Or.inl hy)
    exact Or.inl (Or.inr ⟨(x, y), Finset.mem_filter.mpr ⟨he, hx, hy⟩, rfl⟩)
  · have hS : {u | u ∈ CF ∨ ∃ e ∈ Bad, e.1 = u} = CF ∪ Prod.fst '' (Bad : Set (A × A)) := by
      ext u
      simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_image, Finset.mem_coe]
    have h1 : {u | u ∈ CF ∨ ∃ e ∈ Bad, e.1 = u}.ncard ≤ CF.ncard + Bad.card := by
      rw [hS]
      refine (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ?_ _)
      refine (Set.ncard_image_le (Finset.finite_toSet Bad)).trans ?_
      rw [Set.ncard_coe_finset]
    have h2 := ncard_split C hCf
    rw [budget_ncard] at hcard
    have h3 : ∑ e ∈ edges A, (j + (if bad e then 1 else 0)) ≤ ∑ e ∈ edges A, (Ce e).ncard :=
      Finset.sum_le_sum hlow
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_boole] at h3
    simp only [Nat.cast_id] at h3
    have h4 : {x ∈ edges A | bad x}.card = Bad.card := by
      simp only [Bad]
    have h5 : ∑ e ∈ edges A, (Ce e).ncard =
        ∑ e ∈ edges A, {h : G.F | mk (q := q) (j := j) (Tag.gf h) ![e.1, e.2] ∈ C}.ncard := rfl
    have h6 : {u : A | mk (q := q) (G := G) (j := j) Tag.ff ![u, u] ∈ C}.ncard = CF.ncard := rfl
    have : CF.ncard + Bad.card ≤ {x | MGMarked (A := A) x}.ncard := by
      rw [← h5] at h2
      rw [h6] at h2
      rw [h4] at h3
      omega
    exact h1.trans this

end Correctness

/-! ## The reduction -/

theorem M_wellFormed {q : Problem.Param} {G : Gadget q.n} {j : ℕ} {A : Type}
    [Language.markedGraph.Structure A] (hG : G.Good q.L j) :
    Spec.wellFormed q (M q G j A) :=
  (Spec.realize_wfSentence q _).mpr (interp_wf hG.inj)

/-- **Gadgets imply hardness** (Proposition 4.11): Vertex Cover reduces to `RES_set(L)` on
well-formed structures through the encoding by a good gadget. -/
noncomputable def vertexCover_reduction {q : Problem.Param} (G : Gadget q.n) (j : ℕ)
    (hG : G.Good q.L j) : VertexCover ≤ᶠᵒ (Spec.wellFormed q ⊓ Spec.problem q) where
  Tag := Tag G j
  dim := 2
  toInterpretation := interp q G j
  correct A _ _ _ := by
    show HasSmallVertexCover A ↔ Spec.wellFormed q (M q G j A) ∧ Spec.Holds q (M q G j A)
    constructor
    · rintro ⟨-, S, hS, hcard⟩
      exact ⟨M_wellFormed hG, holds_of_cover hG S hS hcard⟩
    · rintro ⟨-, h⟩
      obtain ⟨S, hS, hcard⟩ := cover_of_holds hG h
      exact ⟨inferInstance, S, hS, hcard⟩

theorem hard_of_good {q : Problem.Param} (G : Gadget q.n) (j : ℕ) (hG : G.Good q.L j) :
    NP.Hard (Spec.wellFormed q ⊓ Spec.problem q) :=
  NP.hard_of_foReduction (vertexCover_reduction G j hG) vertexCover_NP_hard

end Proof
