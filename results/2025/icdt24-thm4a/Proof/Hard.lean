import Proof.Tree
import Proof.Pat

/-!
# NP-hardness: an ordered first-order reduction from Vertex Cover

Following the proof of Proposition 5 of the paper: one example pair per edge `(x, y)` of the
graph. The source tree has a root labelled `0` with one leaf per vertex `u` (in the order of
the vertices), labelled `ℓ_{x,y}` if `u ∈ {x, y}` and `0` otherwise; the target tree is a single
node labelled `ℓ_{x,y}`. The labels `ℓ_{x,y}` are distinct for distinct edges: the bits of
`ℓ_{x,y}` are at the positions of `x` and `y`. (The paper uses a full binary tree of depth
`⌈log n⌉` whose first `n` leaves stand for the vertices; a flat tree serves the same purpose
here.) The bound `r` is the number of marked vertices.

The interpretation has dimension 3. Tuples that do not stand for an element of the instance
become bit positions, ordered after all others and carrying no bit.
-/

open FirstOrder Language Structure Spec Problem DescriptiveComplexity

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

namespace LTTHard

/-- Tags of the interpretation. -/
inductive HTag
  | pos | pair | src | tgt | leaf | mark
  deriving DecidableEq

instance : Fintype HTag :=
  ⟨{.pos, .pair, .src, .tgt, .leaf, .mark}, fun t => by cases t <;> decide⟩

instance : Nonempty HTag := ⟨.pos⟩

/-- The order of the tags (positions first). -/
def tagIdx : HTag → ℕ
  | .pos => 0
  | .pair => 1
  | .src => 2
  | .tgt => 3
  | .leaf => 4
  | .mark => 5

theorem tagIdx_inj {t t' : HTag} (h : tagIdx t = tagIdx t') : t = t' := by
  cases t <;> cases t' <;> simp_all [tagIdx]

/-- The input vocabulary, ordered. -/
abbrev Lin : Language := Language.markedGraph.sum Language.order

/-- The adjacency symbol over the ordered expansion. -/
abbrev oAdj : Lin.Relations 2 := Sum.inl mgAdj
/-- The mark symbol over the ordered expansion. -/
abbrev oMarked : Lin.Relations 1 := Sum.inl mgMarked

section Builders

variable {α : Type}

def edgeF (x y : α) : Lin.Formula α :=
  fo%[x, y] oAdj(x, y) ∧ ¬x ≐ y

def validF : HTag → α → α → α → Lin.Formula α
  | .pos, _, _, _ => ⊥
  | .pair, a, b, c => fo%[a, b, c] edgeF⟨a, b⟩ ∧ minF⟨c⟩
  | .src, a, b, c => fo%[a, b, c] edgeF⟨a, b⟩ ∧ minF⟨c⟩
  | .tgt, a, b, c => fo%[a, b, c] edgeF⟨a, b⟩ ∧ minF⟨c⟩
  | .leaf, a, b, _ => fo%[a, b] edgeF⟨a, b⟩
  | .mark, a, b, c => fo%[a, b, c] oMarked(a) ∧ minF⟨b⟩ ∧ minF⟨c⟩

def lexF (a0 a1 a2 b0 b1 b2 : α) : Lin.Formula α :=
  fo%[a0, a1, a2, b0, b1, b2] ltF⟨a0, b0⟩ ∨ (a0 ≐ b0 ∧ (ltF⟨a1, b1⟩ ∨ (a1 ≐ b1 ∧ ltF⟨a2, b2⟩)))

end Builders

/-- The interpretation. -/
def interp : FOInterpretation Lin Language.treePairs HTag 3 where
  relFormula {n} R :=
    match n, R with
    | _, .node => fun t =>
      match t 0 with
      | .src => fo%⟨u⟩ (validF .src)⟨u, u[1], u[2]⟩
      | .tgt => fo%⟨u⟩ (validF .tgt)⟨u, u[1], u[2]⟩
      | .leaf => fo%⟨u⟩ (validF .leaf)⟨u, u[1], u[2]⟩
      | _ => ⊥
    | _, .pos => fun t => fo%⟨u⟩ ¬(validF (t 0))⟨u, u[1], u[2]⟩
    | _, .pair => fun t =>
      match t 0 with
      | .pair => fo%⟨u⟩ (validF .pair)⟨u, u[1], u[2]⟩
      | _ => ⊥
    | _, .mark => fun t =>
      match t 0 with
      | .mark => fo%⟨u⟩ (validF .mark)⟨u, u[1], u[2]⟩
      | _ => ⊥
    | _, .anc => fun t =>
      match t 0, t 1 with
      | .src, .leaf => fo%⟨u, v⟩ (validF .src)⟨u, u[1], u[2]⟩ ∧ (validF .leaf)⟨v, v[1], v[2]⟩ ∧
          v ≐ u ∧ v[1] ≐ u[1]
      | _, _ => ⊥
    | _, .sib => fun t =>
      match t 0, t 1 with
      | .leaf, .leaf => fo%⟨u, v⟩ (validF .leaf)⟨u, u[1], u[2]⟩ ∧
          (validF .leaf)⟨v, v[1], v[2]⟩ ∧ v ≐ u ∧ v[1] ≐ u[1] ∧ ltF⟨u[2], v[2]⟩
      | _, _ => ⊥
    | _, .bit => fun t =>
      match t 0, t 1 with
      | .leaf, .pos => fo%⟨u, v⟩ (validF .leaf)⟨u, u[1], u[2]⟩ ∧ (u[2] ≐ u ∨ u[2] ≐ u[1]) ∧
          (v ≐ u ∨ v ≐ u[1]) ∧ minF⟨v[1]⟩ ∧ minF⟨v[2]⟩
      | .tgt, .pos => fo%⟨u, v⟩ (validF .tgt)⟨u, u[1], u[2]⟩ ∧
          (v ≐ u ∨ v ≐ u[1]) ∧ minF⟨v[1]⟩ ∧ minF⟨v[2]⟩
      | _, _ => ⊥
    | _, .posLt => fun t =>
      fo%⟨u, v⟩ ¬(validF (t 0))⟨u, u[1], u[2]⟩ ∧ ¬(validF (t 1))⟨v, v[1], v[2]⟩ ∧
        (if tagIdx (t 0) < tagIdx (t 1) then ⊤ᶠ else
          if t 0 = t 1 then lexF⟨u, u[1], u[2], v, v[1], v[2]⟩ else ⊥ᶠ)
    | _, .fst => fun t =>
      match t 0, t 1 with
      | .pair, .src => fo%⟨u, v⟩ (validF .pair)⟨u, u[1], u[2]⟩ ∧ v ≐ u ∧ v[1] ≐ u[1] ∧
          v[2] ≐ u[2]
      | _, _ => ⊥
    | _, .snd => fun t =>
      match t 0, t 1 with
      | .pair, .tgt => fo%⟨u, v⟩ (validF .pair)⟨u, u[1], u[2]⟩ ∧ v ≐ u ∧ v[1] ≐ u[1] ∧
          v[2] ≐ u[2]
      | _, _ => ⊥

section Semantics

variable {A : Type} [Language.markedGraph.Structure A] [LinearOrder A]

/-- An edge between distinct vertices. -/
def Edge (x y : A) : Prop := MGAdj x y ∧ x ≠ y

/-- A minimum of the order. -/
def IsMinE (a : A) : Prop := ∀ b : A, a ≤ b

/-- The tuples standing for an element of the instance. -/
def Valid : HTag → A → A → A → Prop
  | .pos, _, _, _ => False
  | .pair, a, b, c => Edge a b ∧ IsMinE c
  | .src, a, b, c => Edge a b ∧ IsMinE c
  | .tgt, a, b, c => Edge a b ∧ IsMinE c
  | .leaf, a, b, _ => Edge a b
  | .mark, a, b, c => MGMarked a ∧ IsMinE b ∧ IsMinE c

/-- The lexicographic order on triples. -/
def LexLt (a0 a1 a2 b0 b1 b2 : A) : Prop :=
  a0 < b0 ∨ (a0 = b0 ∧ (a1 < b1 ∨ (a1 = b1 ∧ a2 < b2)))

variable {α : Type} (v : α → A)

@[simp] theorem realize_edgeF (x y : α) : (edgeF x y).Realize v ↔ Edge (v x) (v y) := by
  simp only [edgeF, Formula.realize_inf, Formula.realize_not, Formula.realize_rel₂,
    Formula.realize_equal, Term.realize_var, Edge, DescriptiveComplexity.relMap_sumInl]
  rfl

@[simp] theorem realize_validF (t : HTag) (a b c : α) :
    (validF t a b c).Realize v ↔ Valid t (v a) (v b) (v c) := by
  cases t <;> simp [validF, Valid, IsMinE, Formula.realize_rel₁, MGMarked]

@[simp] theorem realize_lexF (a0 a1 a2 b0 b1 b2 : α) :
    (lexF a0 a1 a2 b0 b1 b2).Realize v ↔
      LexLt (v a0) (v a1) (v a2) (v b0) (v b1) (v b2) := by
  simp [lexF, LexLt]

end Semantics


section Chars

variable {A : Type} [Language.markedGraph.Structure A] [LinearOrder A]

/-- The output structure. -/
abbrev M (A : Type) [Language.markedGraph.Structure A] [LinearOrder A] := interp.Map A

/-- Validity of an element of the output. -/
def V (t : HTag) (w : Fin 3 → A) : Prop := Valid t (w 0) (w 1) (w 2)

theorem fin3_ext {B : Type} (w w' : Fin 3 → B) : w' = w ↔ w' 0 = w 0 ∧ w' 1 = w 1 ∧ w' 2 = w 2 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    funext j
    fin_cases j <;> assumption

theorem m_node (t : HTag) (w : Fin 3 → A) :
    IsNode (A := M A) (t, w) ↔ (t = .src ∨ t = .tgt ∨ t = .leaf) ∧ V t w := by
  change RelMap (M := interp.Map A) tpNode ![(t, w)] ↔ _
  rw [FOInterpretation.relMap_map]
  cases t <;> simp [interp, V]

theorem m_pos (t : HTag) (w : Fin 3 → A) : IsPos (A := M A) (t, w) ↔ ¬V t w := by
  change RelMap (M := interp.Map A) tpPos ![(t, w)] ↔ _
  rw [FOInterpretation.relMap_map]
  simp [interp, V]

theorem m_pair (t : HTag) (w : Fin 3 → A) : IsPair (A := M A) (t, w) ↔ t = .pair ∧ V t w := by
  change RelMap (M := interp.Map A) tpPair ![(t, w)] ↔ _
  rw [FOInterpretation.relMap_map]
  cases t <;> simp [interp, V]

theorem m_mark (t : HTag) (w : Fin 3 → A) : IsMark (A := M A) (t, w) ↔ t = .mark ∧ V t w := by
  change RelMap (M := interp.Map A) tpMark ![(t, w)] ↔ _
  rw [FOInterpretation.relMap_map]
  cases t <;> simp [interp, V]

theorem m_anc (t t' : HTag) (w w' : Fin 3 → A) : Anc (A := M A) (t, w) (t', w') ↔
    t = .src ∧ t' = .leaf ∧ V t w ∧ V t' w' ∧ w' 0 = w 0 ∧ w' 1 = w 1 := by
  change RelMap (M := interp.Map A) tpAnc ![(t, w), (t', w')] ↔ _
  rw [FOInterpretation.relMap_map]
  cases t <;> cases t' <;> simp [interp, V]

theorem m_sib (t t' : HTag) (w w' : Fin 3 → A) : Sib (A := M A) (t, w) (t', w') ↔
    t = .leaf ∧ t' = .leaf ∧ V t w ∧ V t' w' ∧ w' 0 = w 0 ∧ w' 1 = w 1 ∧ w 2 < w' 2 := by
  change RelMap (M := interp.Map A) tpSib ![(t, w), (t', w')] ↔ _
  rw [FOInterpretation.relMap_map]
  cases t <;> cases t' <;> simp [interp, V]

theorem m_bit (t t' : HTag) (w w' : Fin 3 → A) : Bit (A := M A) (t, w) (t', w') ↔
    t' = .pos ∧ IsMinE (w' 1) ∧ IsMinE (w' 2) ∧ (w' 0 = w 0 ∨ w' 0 = w 1) ∧
      ((t = .leaf ∧ V t w ∧ (w 2 = w 0 ∨ w 2 = w 1)) ∨ (t = .tgt ∧ V t w)) := by
  change RelMap (M := interp.Map A) tpBit ![(t, w), (t', w')] ↔ _
  rw [FOInterpretation.relMap_map]
  cases t <;> cases t' <;> simp [interp, V, IsMinE] <;> tauto

theorem m_posLt (t t' : HTag) (w w' : Fin 3 → A) : PosLt (A := M A) (t, w) (t', w') ↔
    ¬V t w ∧ ¬V t' w' ∧ (tagIdx t < tagIdx t' ∨
      (t = t' ∧ LexLt (w 0) (w 1) (w 2) (w' 0) (w' 1) (w' 2))) := by
  change RelMap (M := interp.Map A) tpPosLt ![(t, w), (t', w')] ↔ _
  rw [FOInterpretation.relMap_map]
  have e0 : (![(t, w), (t', w')] 0 : M A) = (t, w) := rfl
  have e1 : (![(t, w), (t', w')] 1 : M A) = (t', w') := rfl
  simp only [interp, e0, e1]
  split_ifs with h1 h2
  · have h1' : tagIdx t < tagIdx t' := h1
    simp [V, h1']
  · obtain rfl : t = t' := h2
    simp [V]
  · have h1' : ¬tagIdx t < tagIdx t' := h1
    have h2' : ¬t = t' := h2
    simp [V, h1', h2']

theorem m_fst (t t' : HTag) (w w' : Fin 3 → A) : Fst (A := M A) (t, w) (t', w') ↔
    t = .pair ∧ t' = .src ∧ V t w ∧ w' = w := by
  change RelMap (M := interp.Map A) tpFst ![(t, w), (t', w')] ↔ _
  rw [FOInterpretation.relMap_map, fin3_ext]
  cases t <;> cases t' <;> simp [interp, V]

theorem m_snd (t t' : HTag) (w w' : Fin 3 → A) : Snd (A := M A) (t, w) (t', w') ↔
    t = .pair ∧ t' = .tgt ∧ V t w ∧ w' = w := by
  change RelMap (M := interp.Map A) tpSnd ![(t, w), (t', w')] ↔ _
  rw [FOInterpretation.relMap_map, fin3_ext]
  cases t <;> cases t' <;> simp [interp, V]

end Chars


section WFProof

variable {A : Type} [Language.markedGraph.Structure A] [LinearOrder A]

theorem isMinE_unique {a b : A} (ha : IsMinE a) (hb : IsMinE b) : a = b :=
  le_antisymm (ha b) (hb a)

theorem exists_isMinE [Finite A] [Nonempty A] : ∃ m : A, IsMinE m := by
  obtain ⟨m, hm⟩ := Finite.exists_min (id : A → A)
  exact ⟨m, hm⟩

/-- The sort key of a position. -/
def key (e : M A) : Lex (ℕ × Lex (A × Lex (A × A))) :=
  toLex (tagIdx e.1, toLex (e.2 0, toLex (e.2 1, e.2 2)))

theorem key_lt (t t' : HTag) (w w' : Fin 3 → A) :
    (tagIdx t < tagIdx t' ∨ (t = t' ∧ LexLt (w 0) (w 1) (w 2) (w' 0) (w' 1) (w' 2))) ↔
      key ((t, w) : M A) < key (t', w') := by
  simp only [key, Prod.Lex.toLex_lt_toLex, LexLt]
  constructor
  · rintro (h | ⟨rfl, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨rfl, h⟩
  · rintro (h | ⟨h, h'⟩)
    · exact Or.inl h
    · exact Or.inr ⟨tagIdx_inj h, h'⟩

theorem key_inj {e e' : M A} (h : key e = key e') : e = e' := by
  obtain ⟨t, w⟩ := e
  obtain ⟨t', w'⟩ := e'
  simp only [key, toLex_inj, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [tagIdx_inj h1, (fin3_ext w' w).mpr ⟨h2, h3, h4⟩]

theorem m_posLt' (e e' : M A) : PosLt e e' ↔ IsPos e ∧ IsPos e' ∧ key e < key e' := by
  obtain ⟨t, w⟩ := e
  obtain ⟨t', w'⟩ := e'
  rw [m_posLt, m_pos, m_pos, key_lt]

theorem m_child (t t' : HTag) (w w' : Fin 3 → A) :
    Child (A := M A) (t, w) (t', w') ↔ Anc (A := M A) (t, w) (t', w') := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  rintro ⟨t'', w''⟩ ⟨h1, h2⟩
  rw [m_anc] at h1 h2
  obtain ⟨-, rfl, -⟩ := h1
  obtain ⟨h3, -⟩ := h2
  exact HTag.noConfusion h3

theorem valid_src_pair (w : Fin 3 → A) : V .src w ↔ V .pair w := Iff.rfl
theorem valid_tgt_pair (w : Fin 3 → A) : V .tgt w ↔ V .pair w := Iff.rfl

variable [Finite A] [Nonempty A]

theorem interp_wf : WF (M A) := by
  obtain ⟨m0, hm0⟩ := exists_isMinE (A := A)
  refine ⟨?sorts, ?types, ?posOrder, ?forest, ?sib, ?pairs, ?roots, ?cover, ?roles⟩
  case sorts =>
    rintro ⟨t, w⟩
    rw [m_node, m_pos, m_pair, m_mark]
    cases t <;> simp [V, Valid] <;> tauto
  case types =>
    rintro ⟨t, w⟩ ⟨t', w'⟩
    simp only [m_anc, m_sib, m_bit, m_posLt, m_fst, m_snd, m_node, m_pos, m_pair]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨rfl, rfl, h1, h2, -⟩; simp_all
    · rintro ⟨rfl, rfl, h1, h2, -⟩; simp_all
    · rintro ⟨rfl, -, -, -, (⟨rfl, h, -⟩ | ⟨rfl, h⟩)⟩ <;> simp_all [V, Valid]
    · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
    · rintro ⟨rfl, rfl, h, rfl⟩; exact ⟨⟨rfl, h⟩, Or.inl rfl, h⟩
    · rintro ⟨rfl, rfl, h, rfl⟩; exact ⟨⟨rfl, h⟩, Or.inr (Or.inl rfl), h⟩
  case posOrder =>
    intro x y z
    simp only [m_posLt']
    refine ⟨fun h => lt_irrefl _ h.2.2, fun h1 h2 => ⟨h1.1, h2.2.1, lt_trans h1.2.2 h2.2.2⟩,
      fun hx hy => ?_⟩
    rcases lt_trichotomy (key x) (key y) with h | h | h
    · exact Or.inr (Or.inl ⟨hx, hy, h⟩)
    · exact Or.inl (key_inj h)
    · exact Or.inr (Or.inr ⟨hy, hx, h⟩)
  case forest =>
    rintro ⟨t, w⟩ ⟨t', w'⟩ ⟨t'', w''⟩
    simp only [m_anc]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨rfl, h, -⟩; exact HTag.noConfusion h
    · rintro ⟨-, rfl, -⟩ ⟨h, -⟩; exact HTag.noConfusion h
    · rintro ⟨rfl, rfl, h1, h2, h3, h4⟩ ⟨rfl, -, h5, -, h6, h7⟩
      left
      have e2 : w 2 = w' 2 := isMinE_unique h1.2 h5.2
      rw [(fin3_ext w' w).mpr ⟨h3.symm.trans h6, h4.symm.trans h7, e2⟩]
  case sib =>
    rintro ⟨t, w⟩ ⟨t', w'⟩ ⟨t'', w''⟩
    simp only [m_sib]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨-, -, -, -, -, -, h⟩; exact lt_irrefl _ h
    · rintro ⟨rfl, rfl, h1, h2, h3, h4, h5⟩ ⟨-, rfl, -, h6, h7, h8, h9⟩
      exact ⟨rfl, rfl, h1, h6, h7.trans h3, h8.trans h4, lt_trans h5 h9⟩
    · rintro ⟨rfl, rfl, h1, h2, h3, h4, h5⟩
      refine ⟨(.src, ![w 0, w 1, m0]), ?_, ?_⟩
      · rw [m_child, m_anc]
        exact ⟨rfl, rfl, ⟨h1, hm0⟩, h1, rfl, rfl⟩
      · rw [m_child, m_anc]
        refine ⟨rfl, rfl, ⟨h1, hm0⟩, h2, h3, h4⟩
    · simp only [m_child, m_anc]
      rintro ⟨rfl, rfl, h1, h2, h3, h4⟩ ⟨-, rfl, -, h5, h6, h7⟩
      rcases lt_trichotomy (w 2) (w' 2) with h | h | h
      · exact Or.inr (Or.inl ⟨rfl, rfl, h2, h5, h6.trans h3.symm, h7.trans h4.symm, h⟩)
      · left
        rw [(fin3_ext w' w).mpr ⟨h3.trans h6.symm, h4.trans h7.symm, h⟩]
      · exact Or.inr (Or.inr ⟨rfl, rfl, h5, h2, h3.trans h6.symm, h4.trans h7.symm, h⟩)
  case pairs =>
    rintro ⟨t, w⟩ h
    rw [m_pair] at h
    obtain ⟨rfl, h⟩ := h
    refine ⟨⟨(.src, w), (m_fst _ _ _ _).mpr ⟨rfl, rfl, h, rfl⟩, ?_⟩,
      ⟨(.tgt, w), (m_snd _ _ _ _).mpr ⟨rfl, rfl, h, rfl⟩, ?_⟩⟩
    · rintro ⟨t', w'⟩ h'
      obtain ⟨-, rfl, -, rfl⟩ := (m_fst _ _ _ _).mp h'
      rfl
    · rintro ⟨t', w'⟩ h'
      obtain ⟨-, rfl, -, rfl⟩ := (m_snd _ _ _ _).mp h'
      rfl
  case roots =>
    rintro ⟨t, w⟩ ⟨t', w'⟩
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> rintro ⟨t'', w''⟩ h2
    · obtain ⟨-, rfl, -⟩ := (m_fst _ _ _ _).mp h
      obtain ⟨-, h3, -⟩ := (m_anc _ _ _ _).mp h2
      exact HTag.noConfusion h3
    · obtain ⟨-, rfl, -⟩ := (m_snd _ _ _ _).mp h
      obtain ⟨-, h3, -⟩ := (m_anc _ _ _ _).mp h2
      exact HTag.noConfusion h3
  case cover =>
    rintro ⟨t, w⟩ hn hr
    rw [m_node] at hn
    obtain ⟨ht | ht | ht, hv⟩ := hn
    · subst ht
      exact ⟨(.pair, w), Or.inl ((m_fst _ _ _ _).mpr ⟨rfl, rfl, hv, rfl⟩)⟩
    · subst ht
      exact ⟨(.pair, w), Or.inr ((m_snd _ _ _ _).mpr ⟨rfl, rfl, hv, rfl⟩)⟩
    · subst ht
      exact absurd ((m_anc .src .leaf ![w 0, w 1, m0] w).mpr ⟨rfl, rfl, ⟨hv, hm0⟩, hv, rfl, rfl⟩)
        (hr (.src, ![w 0, w 1, m0]))
  case roles =>
    rintro ⟨t, w⟩ ⟨t', w'⟩ ⟨t'', w''⟩
    refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · obtain ⟨rfl, rfl, -, rfl⟩ := (m_fst _ _ _ _).mp h1
      obtain ⟨rfl, -, -, rfl⟩ := (m_fst _ _ _ _).mp h2
      rfl
    · obtain ⟨rfl, rfl, -, rfl⟩ := (m_snd _ _ _ _).mp h1
      obtain ⟨rfl, -, -, rfl⟩ := (m_snd _ _ _ _).mp h2
      rfl
    · obtain ⟨-, rfl, -⟩ := (m_fst _ _ _ _).mp h1
      obtain ⟨-, h3, -⟩ := (m_snd _ _ _ _).mp h2
      exact HTag.noConfusion h3

end WFProof


/-! ### The shape of the transformations explaining a hard pair -/

/-- The root label of a pattern. -/
def rootP : Pattern → PLabel
  | .node ℓ _ => ℓ

/-- The index of the first child of `σ` labelled `ℓ`. -/
def firstIdx : Pattern → PLabel → Option ℕ
  | .node _ cs, ℓ => if h : ∃ i, (cs[i]?).map rootP = some ℓ then some (Nat.find h) else none

/-- The vertex chosen for a transformation: a child index (variable heads), or a bit
position (constant heads). -/
def cfun (ρ : Transformation) : Option (ℕ ⊕ ℕ) :=
  match ρ.head with
  | .node (.sym a) _ => if h : ∃ k, a.testBit k = true then some (.inr (Nat.find h)) else none
  | .node ℓ _ => (firstIdx ρ.body ℓ).map .inl

/-- A child labelled `ℓ` exists when `ℓ` occurs below the root. -/
theorem var_child (β : Valuation) (ls : List ℕ) {ℓ : PLabel}
    (bcs : List Pattern) (hbcs : ∀ c ∈ bcs, IsTreePattern c)
    (hinst : bcs.map (Pattern.inst β) = ls.map fun a => .node a [])
    (hmem : ∃ c ∈ bcs, ℓ ∈ c.labels) :
    ∃ i : ℕ, (bcs[i]?).map rootP = some ℓ := by
  obtain ⟨c, hc, hl⟩ := hmem
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  refine ⟨i, ?_⟩
  rw [List.getElem?_eq_getElem hi, Option.map_some]
  have hlen : i < ls.length := by
    have := congrArg List.length hinst; simp at this; omega
  have hci : bcs[i].inst β = .node ls[i] [] := by
    have := congrArg (·[i]?) hinst
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hlen, Option.map_some, Option.some.injEq] at this
    exact this
  have htp := hbcs _ hc
  generalize bcs[i] = c at hci htp hl
  cases htp with
  | tvar X =>
    simp only [OTree.labels, List.map_nil, List.flatten_nil, List.mem_singleton] at hl
    rw [hl]; rfl
  | sym a cs hcs =>
    simp only [Pattern.inst, OTree.node.injEq, List.map_eq_nil_iff] at hci
    obtain ⟨-, rfl⟩ := hci
    simp only [OTree.labels, List.map_nil, List.flatten_nil, List.mem_singleton] at hl
    rw [hl]; rfl
  | nvar X cs hcs =>
    simp only [Pattern.inst, OTree.node.injEq, List.map_eq_nil_iff] at hci
    obtain ⟨-, rfl⟩ := hci
    simp only [OTree.labels, List.map_nil, List.flatten_nil, List.mem_singleton] at hl
    rw [hl]; rfl

/-- The variable-head case. -/
theorem var_case (β : Valuation) (ls : List ℕ) {b : ℕ} (hb : b ≠ 0) {ℓ : PLabel}
    (hℓ : ℓ.IsVar) (body : Pattern) (hvb : IsTreePattern body) (hlb : ℓ ∈ body.labels)
    (h1 : OTree.node 0 (ls.map fun a => .node a []) = body.inst β)
    (hR : ∀ c, rootP c = ℓ → rootLabel (c.inst β) = b) :
    ∃ i, firstIdx body ℓ = some i ∧ ls[i]? = some b := by
  obtain ⟨ℓ0, bcs⟩ := body
  by_cases h0 : ℓ0 = ℓ
  · have := hR (.node ℓ0 bcs) h0
    rw [← h1] at this
    exact absurd this.symm hb
  have hmem : ∃ c ∈ bcs, ℓ ∈ c.labels := by
    simp only [OTree.labels, List.mem_cons, List.mem_flatten, List.mem_map] at hlb
    rcases hlb with h | ⟨_, ⟨c, hc, rfl⟩, hl⟩
    · exact absurd h.symm h0
    · exact ⟨c, hc, hl⟩
  have hmap : ∃ a, OTree.node 0 (ls.map fun a => .node a []) =
      .node a (bcs.map (Pattern.inst β)) := by
    cases hvb with
    | tvar Y =>
      obtain ⟨c, hc, -⟩ := hmem
      simp at hc
    | sym a cs _ => exact ⟨a, h1.trans (by simp [Pattern.inst])⟩
    | nvar Y cs _ => exact ⟨β.node Y, h1.trans (by simp [Pattern.inst])⟩
  obtain ⟨a, ha⟩ := hmap
  simp only [OTree.node.injEq] at ha
  have hbcs : ∀ c ∈ bcs, IsTreePattern c := by
    cases hvb with
    | tvar Y => simp
    | sym _ _ h => exact h
    | nvar _ _ h => exact h
  have hex := var_child β ls bcs hbcs ha.2.symm hmem
  refine ⟨Nat.find hex, by simp only [firstIdx, dif_pos hex], ?_⟩
  have hspec := Nat.find_spec hex
  set j := Nat.find hex
  cases hc : bcs[j]? with
  | none => rw [hc] at hspec; simp at hspec
  | some c =>
    rw [hc, Option.map_some, Option.some.injEq] at hspec
    have := congrArg (·[j]?) ha.2
    simp only [List.getElem?_map, hc, Option.map_some] at this
    cases hl : ls[j]? with
    | none => rw [hl] at this; simp at this
    | some a' =>
      rw [hl, Option.map_some, Option.some.injEq] at this
      have hr := hR c hspec
      rw [← this] at hr
      simp only [rootLabel] at hr
      rw [hr]

/-- **The key lemma** (the case analysis (b)(i)–(iii) of the paper): a valid transformation
rewriting a flat tree with root label `0` into a single node labelled `b ≠ 0` has a
constant head labelled `b`, or a variable head standing for a leaf labelled `b`. -/
theorem cfun_spec {ρ : Transformation} (hv : ρ.IsValid) (ls : List ℕ) {b : ℕ} (hb : b ≠ 0)
    (htr : Transforms ρ (.node 0 (ls.map fun a => .node a [])) (.node b [])) :
    (∃ i, cfun ρ = some (.inl i) ∧ ls[i]? = some b) ∨
      (∃ k, cfun ρ = some (.inr k) ∧ b.testBit k = true) := by
  obtain ⟨v, β, h1, h2⟩ := (LTT.transforms_iff hv _ _).mp htr
  cases v with
  | cons i v' =>
    simp only [OTree.replaceAt, OTree.node.injEq] at h2
    exact absurd h2.1 hb
  | nil =>
    simp only [OTree.subtree?, Option.some.injEq] at h1
    simp only [OTree.replaceAt] at h2
    obtain ⟨hvb, hvh, hvl⟩ := hv
    unfold cfun
    rcases hh : ρ.head with ⟨ℓ, hcs⟩
    rw [hh] at hvh hvl h2
    have hlb : ∀ ℓ', ℓ'.IsVar → ℓ' = ℓ → ℓ' ∈ ρ.body.labels := by
      rintro ℓ' hv' rfl
      exact hvl ℓ' (by simp [OTree.labels]) hv'
    cases ℓ with
    | sym a =>
      simp only [Pattern.inst, OTree.node.injEq] at h2
      obtain ⟨rfl, -⟩ := h2
      right
      have h : ∃ k, b.testBit k = true := Nat.exists_testBit_of_ne_zero hb
      exact ⟨Nat.find h, by simp only [dif_pos h], Nat.find_spec h⟩
    | nvar X =>
      left
      have hR : ∀ c, rootP c = .nvar X → rootLabel (c.inst β) = b := by
        rintro ⟨ℓc, ccs⟩ hc
        simp only [rootP] at hc
        subst hc
        simp only [Pattern.inst, OTree.node.injEq] at h2 ⊢
        simp [rootLabel, h2.1]
      obtain ⟨i, hi, hl⟩ := var_case β ls hb (ℓ := .nvar X) trivial ρ.body hvb
        (hlb (.nvar X) trivial rfl) h1 hR
      exact ⟨i, by simp [hi], hl⟩
    | tvar X =>
      left
      have hR : ∀ c, rootP c = .tvar X → rootLabel (c.inst β) = b := by
        rintro ⟨ℓc, ccs⟩ hc
        simp only [rootP] at hc
        subst hc
        simp only [Pattern.inst] at h2 ⊢
        rw [← h2]
        rfl
      obtain ⟨i, hi, hl⟩ := var_case β ls hb (ℓ := .tvar X) trivial ρ.body hvb
        (hlb (.tvar X) trivial rfl) h1 hR
      exact ⟨i, by simp [hi], hl⟩

/-! ### The trees of the reduction -/

section Trees

variable {A : Type} [Language.markedGraph.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

instance : Fintype (M A) := inferInstanceAs (Fintype (HTag × (Fin 3 → A)))

/-- An element of the output. -/
abbrev mk (t : HTag) (w : Fin 3 → A) : M A := (t, w)

variable (A) in
/-- The minimum of the order. -/
def m0 : A := Classical.choose (exists_isMinE (A := A))

theorem m0_min : IsMinE (m0 A) := Classical.choose_spec (exists_isMinE (A := A))

/-- The rank of the bit position of the vertex `v`. -/
def R (v : A) : ℕ := rank (mk .pos ![v, m0 A, m0 A])

/-- The label of the edge `{x, y}`: bits at the positions of `x` and `y`. -/
def eLab (x y : A) : ℕ := bitsOf (fun k => k = R x ∨ k = R y) (R x + R y + 1)

/-- The label of the leaf of `u` in the source tree of the edge `(x, y)`. -/
def lf (x y u : A) : ℕ := if u = x ∨ u = y then eLab x y else 0

variable (A) in
/-- The vertices, in order. -/
def Ls : List A := (Finset.univ : Finset A).sort (· ≤ ·)

/-- The source tree of the edge `(x, y)`. -/
def srcTree (x y : A) : OTree ℕ := .node 0 ((Ls A).map fun u => .node (lf x y u) [])

/-- The target tree of the edge `(x, y)`. -/
def tgtTree (x y : A) : OTree ℕ := .node (eLab x y) []

theorem mem_Ls (u : A) : u ∈ Ls A := by
  simp [Ls, Finset.mem_sort]

theorem Ls_nodup : (Ls A).Nodup := Finset.sort_nodup _ _

theorem Ls_lt : (Ls A).Pairwise (· < ·) :=
  ((Finset.pairwise_sort _ _).and (Ls_nodup (A := A))).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2

theorem testBit_eLab (x y : A) (k : ℕ) : (eLab x y).testBit k = true ↔ k = R x ∨ k = R y := by
  rw [eLab, testBit_bitsOf]
  constructor
  · exact fun h => h.2
  · intro h; refine ⟨?_, h⟩; rcases h with rfl | rfl <;> omega

theorem eLab_ne_zero (x y : A) : eLab x y ≠ 0 := by
  intro h
  have := (testBit_eLab x y (R x)).mpr (Or.inl rfl)
  rw [h, Nat.zero_testBit] at this
  exact Bool.false_ne_true this

theorem pos_eq (q : M A) (ht : q.1 = .pos) (h1 : IsMinE (q.2 1))
    (h2 : IsMinE (q.2 2)) : q = mk .pos ![q.2 0, m0 A, m0 A] := by
  obtain ⟨t, w⟩ := q
  simp only at ht h1 h2 ⊢
  subst ht
  congr 1
  exact (fin3_ext ![w 0, m0 A, m0 A] w).mpr ⟨rfl, isMinE_unique h1 m0_min,
    isMinE_unique h2 m0_min⟩

theorem R_inj (hW : WF (M A)) {v v' : A} (h : R v = R v') : v = v' := by
  have := LTT.rank_inj hW ((m_pos .pos ![v, m0 A, m0 A]).mpr (by simp [V, Valid]))
    ((m_pos .pos ![v', m0 A, m0 A]).mpr (by simp [V, Valid])) h
  have := congrArg (fun e : M A => e.2 0) this
  simpa using this

theorem hasLabel_leaf {x y : A} (hE : Edge x y) (u : A) :
    HasLabel (mk .leaf ![x, y, u]) (lf x y u) := by
  intro k
  constructor
  · intro hk
    unfold lf at hk
    split at hk
    · rename_i hu
      rcases (testBit_eLab x y k).mp hk with rfl | rfl
      · exact ⟨mk .pos ![x, m0 A, m0 A], (m_bit _ _ _ _).mpr ⟨rfl, m0_min, m0_min, by simp,
          Or.inl ⟨rfl, hE, by simpa using hu⟩⟩, rfl⟩
      · exact ⟨mk .pos ![y, m0 A, m0 A], (m_bit _ _ _ _).mpr ⟨rfl, m0_min, m0_min, by simp,
          Or.inl ⟨rfl, hE, by simpa using hu⟩⟩, rfl⟩
    · simp at hk
  · rintro ⟨q, hb, rfl⟩
    obtain ⟨ht, h1, h2, h3, h4⟩ := (m_bit .leaf q.1 ![x, y, u] q.2).mp hb
    rw [pos_eq q ht h1 h2]
    rcases h4 with ⟨-, -, hu⟩ | ⟨h, -⟩
    · have hu' : u = x ∨ u = y := by simpa using hu
      unfold lf
      rw [if_pos hu', testBit_eLab]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h3
      rcases h3 with h | h <;> rw [h] <;> simp [R]
    · exact HTag.noConfusion h

theorem hasLabel_tgt {x y : A} (hE : Edge x y) :
    HasLabel (mk .tgt ![x, y, m0 A]) (eLab x y) := by
  intro k
  constructor
  · intro hk
    rcases (testBit_eLab x y k).mp hk with rfl | rfl
    · exact ⟨mk .pos ![x, m0 A, m0 A], (m_bit _ _ _ _).mpr ⟨rfl, m0_min, m0_min, by simp,
        Or.inr ⟨rfl, hE, m0_min⟩⟩, rfl⟩
    · exact ⟨mk .pos ![y, m0 A, m0 A], (m_bit _ _ _ _).mpr ⟨rfl, m0_min, m0_min, by simp,
        Or.inr ⟨rfl, hE, m0_min⟩⟩, rfl⟩
  · rintro ⟨q, hb, rfl⟩
    obtain ⟨ht, h1, h2, h3, -⟩ := (m_bit .tgt q.1 ![x, y, m0 A] q.2).mp hb
    rw [pos_eq q ht h1 h2, testBit_eLab]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h3
    rcases h3 with h | h <;> rw [h] <;> simp [R]

theorem hasLabel_src (w : Fin 3 → A) : HasLabel (mk .src w) 0 := by
  intro k
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff, not_exists, not_and]
  intro q hb
  obtain ⟨-, -, -, -, h⟩ := (m_bit .src q.1 w q.2).mp hb
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)

theorem childList_nil {t : HTag} (ht : t ≠ .src) (w : Fin 3 → A) :
    ChildList (mk t w) [] := by
  refine ⟨fun c => ⟨fun h => absurd h List.not_mem_nil, fun h => ?_⟩, List.Pairwise.nil⟩
  exact absurd ((m_anc t c.1 w c.2).mp h.1).1 ht

theorem childList_src {x y : A} (hE : Edge x y) :
    ChildList (mk .src ![x, y, m0 A]) ((Ls A).map fun u => mk .leaf ![x, y, u]) := by
  refine ⟨fun c => ?_, ?_⟩
  · refine Iff.trans ?_ ((m_child .src c.1 ![x, y, m0 A] c.2).trans (m_anc _ _ _ _)).symm
    constructor
    · intro hc
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp hc
      exact ⟨rfl, rfl, ⟨hE, m0_min⟩, hE, rfl, rfl⟩
    · rintro ⟨-, h0, -, -, h1, h2⟩
      refine List.mem_map.mpr ⟨c.2 2, mem_Ls _, ?_⟩
      obtain ⟨t', w'⟩ := c
      simp only at h0 h1 h2 ⊢
      subst h0
      congr 1
      exact (fin3_ext w' ![x, y, w' 2]).mpr ⟨by simp [h1], by simp [h2], rfl⟩
  · rw [List.pairwise_map]
    refine (Ls_lt (A := A)).imp fun {u u'} h => ?_
    rw [m_sib]
    exact ⟨rfl, rfl, hE, hE, rfl, rfl, h⟩

theorem repr_src (hE : Edge (A := A) x y) :
    Spec.Repr (mk .src ![x, y, m0 A]) (srcTree x y) := by
  rw [srcTree, repr_node]
  refine ⟨hasLabel_src _, _, childList_src hE, ?_⟩
  rw [reprList_iff]
  refine ⟨by simp, fun j h1 h2 => ?_⟩
  simp only [List.getElem_map]
  rw [repr_node]
  exact ⟨hasLabel_leaf hE _, [], childList_nil (by decide) _, trivial⟩

theorem repr_tgt (hE : Edge (A := A) x y) :
    Spec.Repr (mk .tgt ![x, y, m0 A]) (tgtTree x y) := by
  rw [tgtTree, repr_node]
  exact ⟨hasLabel_tgt hE, [], childList_nil (by decide) _, trivial⟩

end Trees

/-! ### Correctness -/

section Correct

variable {A : Type} [Language.markedGraph.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

theorem mark_of (e : M A) (h : IsMark e) : MGMarked (e.2 0) ∧ IsMinE (e.2 1) ∧ IsMinE (e.2 2) := by
  obtain ⟨t, w⟩ := e
  obtain ⟨rfl, h⟩ := (m_mark t w).mp h
  exact h

theorem card_marks : Nat.card {e : M A // IsMark e} = {a : A | MGMarked a}.ncard := by
  rw [← Nat.card_coe_set_eq]
  apply Nat.card_congr
  refine
    { toFun := fun e => ⟨e.1.2 0, (mark_of e.1 e.2).1⟩
      invFun := fun a => ⟨mk .mark ![a.1, m0 A, m0 A], (m_mark _ _).mpr ⟨rfl, a.2, m0_min, m0_min⟩⟩
      left_inv := fun e => ?_
      right_inv := fun a => rfl }
  obtain ⟨⟨t, w⟩, he⟩ := e
  obtain ⟨rfl, -, h1, h2⟩ := (m_mark t w).mp he
  apply Subtype.ext
  show mk .mark ![w 0, m0 A, m0 A] = mk .mark w
  congr 1
  exact (fin3_ext w ![w 0, m0 A, m0 A]).mpr ⟨rfl, (isMinE_unique h1 m0_min).symm,
    (isMinE_unique h2 m0_min).symm⟩

theorem pair_shape {p u w : M A} (hu : Fst p u) (hw : Snd p w) :
    ∃ x y, Edge x y ∧ u = mk .src ![x, y, m0 A] ∧ w = mk .tgt ![x, y, m0 A] := by
  obtain ⟨tp, wp⟩ := p
  obtain ⟨rfl, h1, hv, h2⟩ := (m_fst tp u.1 wp u.2).mp hu
  obtain ⟨hE, hm⟩ := hv
  obtain ⟨-, h3, -, h4⟩ := (m_snd _ w.1 wp w.2).mp hw
  have hw' : wp = ![wp 0, wp 1, m0 A] :=
    (fin3_ext ![wp 0, wp 1, m0 A] wp).mpr ⟨rfl, rfl, isMinE_unique hm m0_min⟩
  refine ⟨wp 0, wp 1, hE, ?_, ?_⟩
  · obtain ⟨t, w'⟩ := u
    simp only at h1 h2
    subst h1 h2
    rw [← hw']
  · obtain ⟨t, w'⟩ := w
    simp only at h3 h4
    subst h3 h4
    rw [← hw']

theorem fst_mk {x y : A} (hE : Edge x y) :
    Fst (mk .pair ![x, y, m0 A]) (mk .src ![x, y, m0 A]) :=
  (m_fst _ _ _ _).mpr ⟨rfl, rfl, ⟨hE, m0_min⟩, rfl⟩

theorem snd_mk {x y : A} (hE : Edge x y) :
    Snd (mk .pair ![x, y, m0 A]) (mk .tgt ![x, y, m0 A]) :=
  (m_snd _ _ _ _).mpr ⟨rfl, rfl, ⟨hE, m0_min⟩, rfl⟩

/-- The transformation of the paper for the vertex `c`. -/
def ρc (c : A) : Transformation :=
  ⟨.node (.sym 0) ((List.range (Ls A).length).map fun i => .node (.nvar i) []),
    .node (.nvar ((Ls A).idxOf c)) []⟩

theorem ρc_valid (c : A) : (ρc c).IsValid := by
  refine ⟨IsTreePattern.sym _ _ fun d hd => ?_, IsTreePattern.nvar _ _ (by simp),
    fun l hl _ => ?_⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hd
    exact IsTreePattern.nvar _ _ (by simp)
  · simp only [ρc, OTree.labels, List.map_nil, List.flatten_nil, List.mem_singleton] at hl
    subst hl
    have hi : (Ls A).idxOf c < (Ls A).length := List.idxOf_lt_length_iff.mpr (mem_Ls c)
    exact LTT.mem_labels_of_child (List.mem_map.mpr ⟨_, List.mem_range.mpr hi, rfl⟩)
      (by simp [OTree.labels])

theorem map_range_getD {β : Type} (L : List A) (f : A → β) (d : A) :
    (List.range L.length).map (fun i => f (L[i]?.getD d)) = L.map f := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getElem?_eq_getElem (by simpa using h2), Option.getD_some]

theorem transforms_ρc {x y c : A} (hc : c = x ∨ c = y) :
    Transforms (ρc c) (srcTree x y) (tgtTree x y) := by
  rw [LTT.transforms_iff (ρc_valid c)]
  let β : Valuation := ⟨fun i => lf x y ((Ls A)[i]?.getD (m0 A)), fun _ => .node 0 []⟩
  refine ⟨[], β, ?_, ?_⟩
  · simp only [OTree.subtree?, ρc, Pattern.inst, List.map_map, Function.comp_def, β, srcTree,
      List.map_nil]
    have h := map_range_getD (Ls A) (fun u => OTree.node (lf x y u) []) (m0 A)
    rw [h]
  · simp only [OTree.replaceAt, ρc, Pattern.inst, List.map_nil, β, tgtTree]
    rw [List.getElem?_idxOf (mem_Ls c), Option.getD_some, lf, if_pos hc]

/-- Decoding the vertex chosen for a transformation. -/
def dec : Option (ℕ ⊕ ℕ) → Option A
  | some (.inl i) => (Ls A)[i]?
  | some (.inr k) => if h : ∃ v : A, R v = k then some (Classical.choose h) else none
  | none => none

theorem dec_spec (hW : WF (M A)) {x y : A} {ρ : Transformation} (hv : ρ.IsValid)
    (htr : Transforms ρ (srcTree x y) (tgtTree x y)) :
    dec (cfun ρ) = some x ∨ dec (cfun ρ) = some y := by
  have hsrc : srcTree x y = .node 0 (((Ls A).map (lf x y)).map fun a => .node a []) := by
    simp [srcTree, List.map_map, Function.comp_def]
  rw [hsrc, tgtTree] at htr
  rcases cfun_spec hv _ (eLab_ne_zero x y) htr with ⟨i, hi, hl⟩ | ⟨k, hk, hb⟩
  · rw [hi, dec]
    rw [List.getElem?_map] at hl
    cases hu : (Ls A)[i]? with
    | none => rw [hu] at hl; simp at hl
    | some u =>
      rw [hu, Option.map_some, Option.some.injEq] at hl
      unfold lf at hl
      split at hl
      · rename_i h
        rcases h with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · exact absurd hl.symm (eLab_ne_zero x y)
  · rw [hk, dec]
    have key : ∀ z, R z = k → dec (A := A) (some (.inr k)) = some z := by
      intro z hz
      have h : ∃ v : A, R v = k := ⟨z, hz⟩
      simp only [dec, dif_pos h, Option.some.injEq]
      exact R_inj hW ((Classical.choose_spec h).trans hz.symm)
    rcases (testBit_eLab x y k).mp hb with h | h
    · exact Or.inl (key x h.symm)
    · exact Or.inr (key y h.symm)

theorem holds_iff : HasSmallVertexCover A ↔ Holds (M A) := by
  have hW : WF (M A) := interp_wf
  constructor
  · rintro ⟨-, C, hcov, hcard⟩
    refine ⟨((Finset.univ.filter C).toList).map ρc, ?_, ?_, ?_⟩
    · rw [List.length_map, Finset.length_toList, card_marks]
      rw [Set.ncard_eq_toFinset_card' {x | C x}, Set.toFinset_setOf] at hcard
      exact hcard
    · intro ρ hρ
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hρ
      exact ρc_valid c
    · intro p u w hu hw
      obtain ⟨x, y, hE, rfl, rfl⟩ := pair_shape hu hw
      have hc : C x ∨ C y := hcov x y hE.2 hE.1
      have : ∃ c, C c ∧ (c = x ∨ c = y) := by
        rcases hc with h | h
        · exact ⟨x, h, Or.inl rfl⟩
        · exact ⟨y, h, Or.inr rfl⟩
      obtain ⟨c, hCc, hcxy⟩ := this
      refine ⟨srcTree x y, tgtTree x y, repr_src hE, repr_tgt hE, 1, le_refl _, tgtTree x y,
        ⟨ρc c, List.mem_map.mpr ⟨c, by simp [hCc], rfl⟩, transforms_ρc hcxy⟩, rfl⟩
  · rintro ⟨Γ, hlen, hval, hex⟩
    refine ⟨(inferInstance : Finite A), fun v => ∃ ρ ∈ Γ, dec (cfun ρ) = some v, ?_, ?_⟩
    · intro x y hne hadj
      have hE : Edge x y := ⟨hadj, hne⟩
      obtain ⟨t, t', ht, ht', k, hk, hs⟩ := hex _ _ _ (fst_mk hE) (snd_mk hE)
      rw [repr_unique hW.2.2.2.2.1 _ _ _ ht (repr_src hE),
        repr_unique hW.2.2.2.2.1 _ _ _ ht' (repr_tgt hE)] at hs
      have hk' : k ≤ 1 := hk
      interval_cases k
      · simp only [StepsExactly, srcTree, tgtTree, OTree.node.injEq] at hs
        exact absurd hs.1.symm (eLab_ne_zero x y)
      · obtain ⟨t'', ⟨ρ, hρ, htr⟩, rfl⟩ := hs
        rcases dec_spec hW (hval ρ hρ) htr with h | h
        · exact Or.inl ⟨ρ, hρ, h⟩
        · exact Or.inr ⟨ρ, hρ, h⟩
    · have hsub : {v : A | ∃ ρ ∈ Γ, dec (cfun ρ) = some v} ⊆
          (((Γ.filterMap fun ρ => dec (cfun ρ)).toFinset : Finset A) : Set A) := by
        rintro v ⟨ρ, hρ, h⟩
        simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filterMap]
        exact ⟨ρ, hρ, h⟩
      calc {v : A | ∃ ρ ∈ Γ, dec (cfun ρ) = some v}.ncard
          ≤ (((Γ.filterMap fun ρ => dec (cfun ρ)).toFinset : Finset A) : Set A).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ = ((Γ.filterMap fun ρ => dec (cfun ρ)).toFinset).card := Set.ncard_coe_finset _
        _ ≤ (Γ.filterMap fun ρ => dec (cfun ρ)).length := List.toFinset_card_le _
        _ ≤ Γ.length := List.length_filterMap_le _ _
        _ ≤ Nat.card {e : M A // IsMark e} := hlen
        _ = {a : A | MGMarked a}.ncard := card_marks

end Correct

/-- **Vertex Cover reduces to LearningTreeTransformations with `s = 1`.** -/
def vcRed : VertexCover ≤ᶠᵒ[≤] problem where
  Tag := HTag
  dim := 3
  toInterpretation := interp
  correct A _ _ _ _ := by
    let := Fintype.ofFinite A
    exact holds_iff

/-- **NP-hardness.** -/
theorem hard : NP.Hard (wellFormed ⊓ problem) :=
  NP.hard_of_orderedReduction
    (vcRed.withInvariant wellFormed fun A _ _ _ _ => (wellFormed_iff _).mpr interp_wf)
    vertexCover_NP_hard

end LTTHard
