import Proof.Interp

/-!
# Correctness of the reduction

* `Proof.wf_M`: every structure built by `Proof.interp` is well-formed;
* `Proof.tok_ncard`: it has `k + 2m` tokens;
* `Proof.cut_M_iff`: its facts are cut by `n` removals iff the gadget
  database of `Proof.Core` is;
* `Proof.vertexCover_reduction`: the relativized ordered FO reduction
  `VertexCover ≤ʳᶠᵒ[≤] (wellFormed ⊓ problem)`.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

section

variable {A : Type} [Language.markedGraph.Structure A] [LinearOrder A]

omit [Language.markedGraph.Structure A] [LinearOrder A] in
@[simp]
theorem vec2_eq_iff {a b c d : A} : (![a, b] : Fin 2 → A) = ![c, d] ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

omit [Language.markedGraph.Structure A] [LinearOrder A] in
theorem eq_vec2 (w : Fin 2 → A) : w = ![w 0, w 1] := by
  funext i
  fin_cases i <;> rfl

omit [Language.markedGraph.Structure A] [LinearOrder A] in
theorem tuple_ext {w w' : Fin 2 → A} (h0 : w 0 = w' 0) (h1 : w 1 = w' 1) : w = w' := by
  rw [eq_vec2 w, eq_vec2 w', h0, h1]

theorem M_ext {x y : M A} (ht : x.1.1 = y.1.1) (h0 : x.1.2 0 = y.1.2 0)
    (h1 : x.1.2 1 = y.1.2 1) : x = y :=
  Subtype.ext (Prod.ext ht (tuple_ext h0 h1))

/-- Build an element of `M A` from a tag, a tuple and the domain condition. -/
def mk (t : RTag) (w : Fin 2 → A) (h : DomP t w) : M A :=
  ⟨(t, w), (realize_domF t w).mpr h⟩

theorem domP (x : M A) : DomP x.1.1 x.1.2 := (realize_domF _ _).mp x.2

/-! ### Well-formedness -/

omit [Language.markedGraph.Structure A] in
theorem posLt_irrefl (p : RTag × (Fin 2 → A)) : ¬PosLt p p := by
  obtain ⟨t, w⟩ := p
  rcases t with (r | r | j) <;> simp [PosLt, Lex2]

omit [Language.markedGraph.Structure A] in
theorem posLt_trans (p q s : RTag × (Fin 2 → A)) : PosLt p q → PosLt q s → PosLt p s := by
  obtain ⟨t, w⟩ := p
  obtain ⟨t', w'⟩ := q
  obtain ⟨t'', w''⟩ := s
  rcases t with (r | r | j) <;> rcases t' with (r' | r' | j') <;>
    rcases t'' with (r'' | r'' | j'') <;> simp only [PosLt, imp_false,
      IsEmpty.forall_iff, not_false_eq_true, implies_true]
  rintro (h1 | ⟨rfl, h1⟩) (h2 | ⟨rfl, h2⟩)
  · exact Or.inl (h1.trans h2)
  · exact Or.inl h1
  · exact Or.inl h2
  · refine Or.inr ⟨rfl, ?_⟩
    unfold Lex2 at *
    rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1 ▸ h2)
    · exact Or.inr ⟨e1.trans e2, h1.trans h2⟩

theorem wf_M : Spec.WF (M A) where
  sorts := by
    intro x
    simp only [node_iff, pos_iff, tok_iff]
    rcases x with ⟨⟨(r | r | j), w⟩, hx⟩ <;> simp [RTag.isNode, RTag.isPos, RTag.isTok]
  edge_sort := by
    intro x y h
    rw [edge_iff] at h
    simp only [node_iff]
    rcases x with ⟨⟨(r | r | j), w⟩, hx⟩ <;> rcases y with ⟨⟨(r' | r' | j'), w'⟩, hy⟩ <;>
      simp_all [ERaw, RTag.isNode]
  bit_sort := by
    intro x y h
    rw [bit_iff] at h
    simp only [node_iff, pos_iff]
    rcases x with ⟨⟨(r | r | j), w⟩, hx⟩ <;> rcases y with ⟨⟨(r' | r' | j'), w'⟩, hy⟩ <;>
      simp_all [BitP, RTag.isNode, RTag.isPos]
  lt_sort := by
    intro x y h
    rw [lt_iff] at h
    simp only [pos_iff]
    rcases x with ⟨⟨(r | r | j), w⟩, hx⟩ <;> rcases y with ⟨⟨(r' | r' | j'), w'⟩, hy⟩ <;>
      simp_all [PosLt, RTag.isPos]
  lt_irrefl := fun x => by
    rw [lt_iff]
    exact posLt_irrefl _
  lt_trans := fun x y z h1 h2 => by
    rw [lt_iff] at *
    exact posLt_trans _ _ _ h1 h2
  lt_total := by
    intro x y hx hy
    rw [pos_iff] at hx hy
    rw [lt_iff, lt_iff]
    rcases x with ⟨⟨(r | r | j), w⟩, hx'⟩ <;> rcases y with ⟨⟨(r' | r' | j'), w'⟩, hy'⟩ <;>
      simp only [RTag.isPos, Bool.false_eq_true] at hx hy
    simp only [PosLt, Lex2]
    rcases lt_trichotomy r.idx r'.idx with h | h | h
    · exact Or.inl (Or.inl h)
    · obtain rfl := Role.idx_inj h
      rcases lt_trichotomy (w 0) (w' 0) with h0 | h0 | h0
      · exact Or.inl (Or.inr ⟨rfl, Or.inl h0⟩)
      · rcases lt_trichotomy (w 1) (w' 1) with h1 | h1 | h1
        · exact Or.inl (Or.inr ⟨rfl, Or.inr ⟨h0, h1⟩⟩)
        · exact Or.inr (Or.inl (M_ext rfl h0 h1))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr ⟨h0.symm, h1⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl h0⟩))
    · exact Or.inr (Or.inr (Or.inl h))
  bits_inj := by
    intro x y hx hy hne
    rw [node_iff] at hx hy
    obtain ⟨r, hr⟩ : ∃ r, x.1.1 = .node r := by
      rcases x with ⟨⟨(r | r | j), w⟩, _⟩ <;> simp_all [RTag.isNode]
    have hd : DomP (.pos r) x.1.2 := by
      have := domP x
      rw [hr] at this
      exact this
    refine ⟨mk (.pos r) x.1.2 hd, ?_, ?_⟩
    · rw [pos_iff]
      rfl
    · rw [bit_iff, bit_iff]
      intro h
      apply hne
      rcases x with ⟨⟨t, w⟩, hx'⟩
      simp only at hr
      subst hr
      simp only [mk, BitP, and_self, true_iff] at h
      rcases y with ⟨⟨(r' | r' | j'), w'⟩, hy'⟩ <;>
        simp only [RTag.isNode, Bool.false_eq_true] at hy
      simp only at h
      obtain ⟨rfl, h0, h1⟩ := h
      exact Subtype.ext (Prod.ext rfl (tuple_ext h0.symm h1.symm))
  top_used := by
    intro p hp
    rw [pos_iff] at hp
    obtain ⟨r, hr⟩ : ∃ r, p.1.1 = .pos r := by
      rcases p with ⟨⟨(r | r | j), w⟩, _⟩ <;> simp_all [RTag.isPos]
    have hd : DomP (.node r) p.1.2 := by
      have := domP p
      rw [hr] at this
      exact this
    refine ⟨mk (.node r) p.1.2 hd, p, ?_, fun h => posLt_irrefl _ ((lt_iff _ _).mp h)⟩
    rw [bit_iff]
    rcases p with ⟨⟨t, w⟩, hp'⟩
    simp only at hr
    subst hr
    simp [mk, BitP]
  node_active := by
    intro x hx
    rw [node_iff] at hx
    rcases x with ⟨⟨(r | r | j), w⟩, hx'⟩ <;> simp only [RTag.isNode, Bool.false_eq_true] at hx
    have hd : DomP (.node r) w := (realize_domF _ _).mp hx'
    cases r
    · exact ⟨mk (.node .T) w (show w 0 = w 1 from hd),
        Or.inl ((edge_iff (A := A) _ _).mpr (by simp [mk, ERaw, ERole]))⟩
    · exact ⟨mk (.node .S) w (show w 0 = w 1 from hd),
        Or.inr ((edge_iff (A := A) _ _).mpr (by simp [mk, ERaw, ERole]))⟩
    · exact ⟨mk (.node .T) ![w 0, w 0] rfl,
        Or.inr ((edge_iff (A := A) _ _).mpr (by simp [mk, ERaw, ERole]))⟩
    · exact ⟨mk (.node .N1) w hd,
        Or.inr ((edge_iff (A := A) _ _).mpr (by simp [mk, ERaw, ERole]))⟩
    · exact ⟨mk (.node .N2) w hd,
        Or.inr ((edge_iff (A := A) _ _).mpr (by simp [mk, ERaw, ERole]))⟩

end


/-! ### Transport of cuts to the core -/

section Transport

variable {A : Type} [Language.markedGraph.Structure A] [LinearOrder A]

/-- The gadget nodes, as tagged tuples. -/
def g : GN A → RTag × (Fin 2 → A)
  | .s a => (.node .S, ![a, a])
  | .t a => (.node .T, ![a, a])
  | .n1 a b => (.node .N1, ![a, b])
  | .n2 a b => (.node .N2, ![a, b])
  | .n3 a b => (.node .N3, ![a, b])

omit [Language.markedGraph.Structure A] [LinearOrder A] in
theorem g_injective : Function.Injective (g (A := A)) := by
  intro x y h
  cases x <;> cases y <;> simp_all [g]

/-- The underlying tagged tuple of an element. -/
def val' (x : M A) : RTag × (Fin 2 → A) := x.1

theorem val'_injective : Function.Injective (val' (A := A)) := Subtype.val_injective

/-- The facts of the gadget database, on tagged tuples. -/
def E2 (p q : RTag × (Fin 2 → A)) : Prop :=
  ∃ x y, g x = p ∧ g y = q ∧ GE MGAdj x y

omit [LinearOrder A] in
theorem e2_iff (p q : RTag × (Fin 2 → A)) :
    E2 p q ↔ ERaw p q ∧ DomP p.1 p.2 ∧ DomP q.1 q.2 := by
  constructor
  · rintro ⟨x, y, rfl, rfl, h⟩
    cases h <;> simp_all [g, ERaw, ERole, DomP, RoleDom]
  · obtain ⟨t, w⟩ := p
    obtain ⟨t', w'⟩ := q
    rintro ⟨h, hp, hq⟩
    rcases t with (r | r | j) <;> rcases t' with (r' | r' | j') <;> simp only [ERaw] at h
    cases r <;> cases r' <;> simp only [ERole] at h <;> simp only [DomP, RoleDom] at hp hq
    · refine ⟨.s (w 0), .t (w 0), ?_, ?_, GE.st _⟩
      · simp only [g]
        rw [eq_vec2 w, ← hp]
        rfl
      · simp only [g]
        rw [eq_vec2 w', ← h.1, ← h.2, ← hp]
    · refine ⟨.t (w' 0), .n1 (w' 0) (w' 1), ?_, ?_, GE.t1 _ _ hq⟩
      · simp only [g]
        rw [eq_vec2 w, ← hp, h]
      · simp only [g]
        rw [← eq_vec2 w']
    · refine ⟨.t (w' 1), .n2 (w' 0) (w' 1), ?_, ?_, GE.t2 _ _ hq⟩
      · simp only [g]
        rw [eq_vec2 w, ← hp, h]
      · simp only [g]
        rw [← eq_vec2 w']
    · refine ⟨.n1 (w 0) (w 1), .n2 (w 0) (w 1), ?_, ?_, GE.m12 _ _ hp⟩
      · simp only [g]
        rw [← eq_vec2 w]
      · simp only [g]
        rw [h.1, h.2, ← eq_vec2 w']
    · refine ⟨.n2 (w 0) (w 1), .n3 (w 0) (w 1), ?_, ?_, GE.m23 _ _ hp⟩
      · simp only [g]
        rw [← eq_vec2 w]
      · simp only [g]
        rw [h.1, h.2, ← eq_vec2 w']

theorem cut_M_iff (n : ℕ) :
    Spec.CutWithin (Spec.RSEdge (A := M A)) n ↔ Spec.CutWithin (GE (MGAdj (A := A))) n := by
  refine (Spec.cutWithin_map val' val'_injective (E := Spec.RSEdge (A := M A))
    (E' := E2) ?_ ?_ n).trans ?_
  rotate_left 2
  · exact (Spec.cutWithin_map g g_injective
      (fun x y => ⟨fun h => ⟨x, y, rfl, rfl, h⟩, fun ⟨x', y', hx, hy, h⟩ => by
        rw [g_injective hx, g_injective hy] at h
        exact h⟩)
      (fun u v ⟨x, y, hx, hy, _⟩ => ⟨⟨x, hx⟩, ⟨y, hy⟩⟩) n).symm
  · intro x y
    rw [edge_iff, val', val', e2_iff]
    exact ⟨fun h => ⟨h, domP x, domP y⟩, fun h => h.1⟩
  · intro u v h
    obtain ⟨-, hu, hv⟩ := (e2_iff u v).mp h
    exact ⟨⟨⟨u, (realize_domF _ _).mpr hu⟩, rfl⟩, ⟨⟨v, (realize_domF _ _).mpr hv⟩, rfl⟩⟩

end Transport

/-! ### Counting the tokens -/

section Tokens

variable {A : Type} [Language.markedGraph.Structure A] [LinearOrder A] [Finite A]

/-- The marked-vertex tokens. -/
def tokK (a : A) : RTag × (Fin 2 → A) := (.tok .K, ![a, a])

/-- The first edge tokens. -/
def tok1 (p : A × A) : RTag × (Fin 2 → A) := (.tok .K1, ![p.1, p.2])

/-- The second edge tokens. -/
def tok2 (p : A × A) : RTag × (Fin 2 → A) := (.tok .K2, ![p.1, p.2])

omit [Finite A] in
theorem tok_image :
    val' '' {x : M A | Spec.RSTok x} =
      tokK '' {a | MGMarked a} ∪ (tok1 '' ESet MGAdj ∪ tok2 '' ESet MGAdj) := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Set.mem_ofPred_eq, tok_iff] at hx
    simp only [val']
    have hd := domP x
    rcases x with ⟨⟨(r | r | j), w⟩, hx'⟩ <;> simp only [RTag.isTok, Bool.false_eq_true] at hx
    cases j
    · exact Or.inl ⟨w 0, hd.2, Prod.ext rfl (tuple_ext rfl hd.1)⟩
    · refine Or.inr (Or.inl ⟨(w 0, w 1), hd, ?_⟩)
      simp only [tok1]
      rw [← eq_vec2 w]
    · refine Or.inr (Or.inr ⟨(w 0, w 1), hd, ?_⟩)
      simp only [tok2]
      rw [← eq_vec2 w]
  · rintro (⟨a, ha, he⟩ | ⟨p, hp, he⟩ | ⟨p, hp, he⟩)
    · exact ⟨mk (.tok .K) ![a, a] ⟨rfl, ha⟩, (tok_iff _).mpr rfl, he⟩
    · exact ⟨mk (.tok .K1) ![p.1, p.2] hp, (tok_iff _).mpr rfl, he⟩
    · exact ⟨mk (.tok .K2) ![p.1, p.2] hp, (tok_iff _).mpr rfl, he⟩

theorem tok_ncard :
    {x : M A | Spec.RSTok x}.ncard =
      {a : A | MGMarked a}.ncard + 2 * (ESet (MGAdj (A := A))).ncard := by
  rw [← Set.ncard_image_of_injective _ val'_injective, tok_image]
  have hK : Function.Injective (tokK (A := A)) := fun a b h => by
    simpa [tokK] using h
  have h1 : Function.Injective (tok1 (A := A)) := fun a b h => by
    simp only [tok1, Prod.mk.injEq, vec2_eq_iff, true_and] at h
    exact Prod.ext h.1 h.2
  have h2 : Function.Injective (tok2 (A := A)) := fun a b h => by
    simp only [tok2, Prod.mk.injEq, vec2_eq_iff, true_and] at h
    exact Prod.ext h.1 h.2
  rw [Set.ncard_union_eq, Set.ncard_union_eq, Set.ncard_image_of_injective _ hK,
    Set.ncard_image_of_injective _ h1, Set.ncard_image_of_injective _ h2]
  · ring
  · rw [Set.disjoint_left]
    rintro _ ⟨p, -, rfl⟩ ⟨q, -, he⟩
    simp [tok1, tok2] at he
  · rw [Set.disjoint_left]
    rintro _ ⟨a, -, rfl⟩ (⟨q, -, he⟩ | ⟨q, -, he⟩) <;> simp [tokK, tok1, tok2] at he

end Tokens

/-! ### The reduction -/

section Correct

variable (A : Type) [Language.markedGraph.Structure A] [LinearOrder A] [Finite A]

theorem correct :
    VertexCover A ↔ (Spec.wellFormed ⊓ Spec.problem) (M A) := by
  have : Finite (M A) := interp.mapRel_finite A
  rw [DecisionProblem.min_holds]
  change HasSmallVertexCover A ↔ (M A) ⊨ Spec.wfSentence ∧ Spec.HasSmallCut (M A)
  rw [Spec.realize_wfSentence, HasSmallVertexCover, Spec.HasSmallCut, tok_ncard, cut_M_iff,
    cut_iff_cover]
  simp only [wf_M, true_and, CoverOn]
  exact ⟨fun h => ⟨this, h.2⟩, fun h => ⟨‹Finite A›, h.2⟩⟩

end Correct

/-- **Vertex Cover reduces to `RES_set(aa)`** on well-formed structures, by a
relativized ordered first-order reduction building the database `Ξ` of the
proof of Proposition 4.1. -/
noncomputable def vertexCover_reduction :
    VertexCover ≤ʳᶠᵒ[≤] (Spec.wellFormed ⊓ Spec.problem) where
  Tag := RTag
  dim := 2
  toRelInterpretation := interp
  dom_nonempty := fun A _ _ _ _ => by
    obtain ⟨a⟩ := ‹Nonempty A›
    exact ⟨.node .S, ![a, a], (realize_domF (A := A) (.node .S) ![a, a]).mpr
      (show (![a, a] : Fin 2 → A) 0 = ![a, a] 1 from rfl)⟩
  correct := fun A _ _ _ _ => correct A

end Proof
