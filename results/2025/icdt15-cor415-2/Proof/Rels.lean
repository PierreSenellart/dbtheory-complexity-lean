import Proof.Interp

/-!
# The relations of the interpreted structure
-/

set_option linter.unusedSectionVars false

namespace Red

open FirstOrder Language Structure DescriptiveComplexity Spec

section Realize

variable {α : Type} {A : Type} [Language.satPair.Structure A] [LinearOrder A] {x : α → A}

/-- The first three coordinates of a tuple. -/
def w3 (w : Fin 5 → A) : Fin 3 → A := fun i => w (c3 i)

theorem realize_allMinF (v : Fin 5 → α) :
    (allMinF v).Realize x ↔ ∀ i, IsMinP (x (v i)) := by
  simp only [allMinF, Formula.realize_inf, realize_fmin]
  constructor
  · rintro ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ i
    fin_cases i <;> assumption
  · intro h
    exact ⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩

theorem akind_cases (g : Fin 6) : akind g = 0 ∨ akind g = 1 ∨ akind g = 2 := by
  fin_cases g <;> simp [akind]

theorem realize_validF (g : Fin 6) (v : Fin 5 → α) :
    (validF g v).Realize x ↔ Valid g (fun i => x (v (c3 i))) := by
  rcases akind_cases g with h | h | h <;> simp [validF, Valid, h]

theorem realize_atomDomF (g : Fin 6) (v : Fin 5 → α) :
    (atomDomF g v).Realize x ↔
      Valid g (fun i => x (v (c3 i))) ∧ IsMinP (x (v 3)) ∧ IsMinP (x (v 4)) := by
  simp [atomDomF, realize_validF, and_assoc]

theorem realize_leTargetF (g : Fin 6) (j : Fin 3) (σ : Fin 6) (v : Fin 5 → α) :
    (leTargetF g j σ v).Realize x ↔
      mkV σ (x (v 3)) (x (v 4)) ≤ target g j (fun i => x (v (c3 i))) := by
  rw [target, mkV_le_mkV]
  unfold leTargetF
  split_ifs with h1 h2
  · simp [h1]
  · subst h2; simp
  · simp only [Formula.realize_bot, false_iff]
    rintro (h | ⟨h, _⟩)
    · exact h1 h
    · exact h2 h

theorem realize_eqTargetF (g : Fin 6) (j : Fin 3) (σ : Fin 6) (v : Fin 5 → α) :
    (eqTargetF g j σ v).Realize x ↔
      mkV σ (x (v 3)) (x (v 4)) = target g j (fun i => x (v (c3 i))) := by
  rw [target, mkV_inj]
  unfold eqTargetF
  split_ifs with h1
  · subst h1; simp
  · simp [h1]

theorem realize_nameBitF (g : Fin 6) (i : Fin 5) (v : Fin 5 → α) :
    (nameBitF g i v).Realize x ↔ (atomName g (fun i => x (v (c3 i)))).testBit i = true := by
  classical
  unfold nameBitF atomName
  split_ifs with h
  · simp_all
  · simp_all
  · simp only [Formula.realize_sup, nameBitCase]
    by_cases hp : PosR (side g) (x (v 0)) (x (v (c3 (litc (akind g))))) <;>
    by_cases hn : NegR (side g) (x (v 0)) (x (v (c3 (litc (akind g))))) <;>
    split_ifs <;> simp_all

end Realize

/-! ## Semantic specifications -/

section Specs

variable {A : Type} [Language.satPair.Structure A] [LinearOrder A]

/-- All coordinates are the minimum. -/
def AllMin (w : Fin 5 → A) : Prop := ∀ i, IsMinP (w i)

/-- The domain of the atom-level tags. -/
def AtomDom (g : Fin 6) (w : Fin 5 → A) : Prop :=
  Valid g (w3 w) ∧ IsMinP (w 3) ∧ IsMinP (w 4)

/-- The first three coordinates agree. -/
def Same3 (w w' : Fin 5 → A) : Prop := w 0 = w' 0 ∧ w 1 = w' 1 ∧ w 2 = w' 2

/-- The domain. -/
def DomSpec : Tg → (Fin 5 → A) → Prop
  | .root, w => AllMin w
  | .cq _, w => AllMin w
  | .cst u, w => u.1 ≠ [] ∧ AllMin w
  | .atom _ g, w => AtomDom g w
  | .name _ g, w => AtomDom g w
  | .nbit _ g _, w => AtomDom g w
  | .arg _ g j, w => j.val < arity g ∧ AtomDom g w
  | .abit _ g j σ, w => j.val < arity g ∧ Valid g (w3 w) ∧ mkV σ (w 3) (w 4) ≤ target g j (w3 w)

/-- `one`. -/
def OneSpec : Tg → (Fin 5 → A) → Prop
  | .cst u, _ => u.label.val = true
  | .nbit _ g i, w => (atomName g (w3 w)).testBit i = true
  | .abit _ g j σ, w => mkV σ (w 3) (w 4) = target g j (w3 w)
  | _, _ => False

/-- `child`. -/
def ChildSpec : Tg → (Fin 5 → A) → Tg → (Fin 5 → A) → Prop
  | .cq _, _, .root, _ => True
  | .cst u, _, .root, _ => u.1.length = 1
  | .cst u, _, .cst u', _ => treeRel CT Rel.child ![u, u'] = true
  | .atom k _, _, .cq k', _ => k = k'
  | .name k g, w, .atom k' g', w' => k = k' ∧ g = g' ∧ Same3 w w'
  | .arg k g _, w, .atom k' g', w' => k = k' ∧ g = g' ∧ Same3 w w'
  | .nbit k g _, w, .name k' g', w' => k = k' ∧ g = g' ∧ Same3 w w'
  | .abit k g j _, w, .arg k' g' j', w' => k = k' ∧ g = g' ∧ j = j' ∧ Same3 w w'
  | _, _, _, _ => False

/-- `lt`. -/
def LtSpec : Tg → (Fin 5 → A) → Tg → (Fin 5 → A) → Prop
  | .cq k, _, .cq k', _ => k = false ∧ k' = true
  | .cq k, _, .cst u, _ => k = false ∧ u.1.length = 1
  | .cst u, _, .cq k, _ => k = true ∧ u.1.length = 1
  | .cst u, _, .cst u', _ => treeRel CT Rel.lt ![u, u'] = true
  | .atom k g, w, .atom k' g', w' =>
    k = k' ∧ mkA g (w 0) (w 1) (w 2) < mkA g' (w' 0) (w' 1) (w' 2)
  | .name k g, w, .arg k' g' _, w' => k = k' ∧ g = g' ∧ Same3 w w'
  | .arg k g j, w, .arg k' g' j', w' => k = k' ∧ g = g' ∧ j < j' ∧ Same3 w w'
  | .nbit k g i, w, .nbit k' g' i', w' => k = k' ∧ g = g' ∧ i < i' ∧ Same3 w w'
  | .abit k g j σ, w, .abit k' g' j' σ', w' =>
    k = k' ∧ g = g' ∧ j = j' ∧ Same3 w w' ∧ mkV σ (w 3) (w 4) < mkV σ' (w' 3) (w' 4)
  | _, _, _, _ => False

theorem dom_iff (t : Tg) (w : Fin 5 → A) : (domF t).Realize w ↔ DomSpec t w := by
  cases t <;> simp only [domF, DomSpec, realize_allMinF, AllMin, id, realize_atomDomF,
    AtomDom, w3] <;> try rfl
  · split_ifs with h <;> simp [h, realize_allMinF, AllMin]
  · split_ifs with h <;> simp [h, realize_atomDomF] <;> exact fun _ _ => Iff.rfl
  · split_ifs with h <;> simp [h, realize_validF, realize_leTargetF] <;> exact Iff.rfl

end Specs

section E

variable (A : Type) [Language.satPair.Structure A] [LinearOrder A]

/-- The interpreted structure. -/
abbrev E := interp.MapRel A

variable {A}

theorem E.dom (e : E A) : DomSpec e.1.1 e.1.2 := (dom_iff _ _).mp e.2

theorem kindR_iff (e : E A) (k : Kind) : KindR k e ↔ kindOf e.1.1 = k := by
  change (interp.relFormula (Rel.kind k) _).Realize _ ↔ _
  simp only [interp, Matrix.cons_val_zero]
  split_ifs with h <;> simp [h]

theorem oneR_iff (e : E A) : OneR e ↔ OneSpec e.1.1 e.1.2 := by
  change (oneF e.1.1).Realize (fun p : Fin 1 × Fin 5 => (![e] p.1).1.2 p.2) ↔ _
  obtain ⟨⟨t, w⟩, _⟩ := e
  cases t <;> simp only [oneF, OneSpec, Formula.realize_bot] <;> try rfl
  · split_ifs with h <;> simp [h]
  · rw [realize_nameBitF]; exact Iff.rfl
  · rw [realize_eqTargetF]; exact Iff.rfl

theorem childR_iff (e e' : E A) : ChildR e e' ↔ ChildSpec e.1.1 e.1.2 e'.1.1 e'.1.2 := by
  change (childF e.1.1 e'.1.1).Realize (fun p : Fin 2 × Fin 5 => (![e, e'] p.1).1.2 p.2) ↔ _
  obtain ⟨⟨t, w⟩, _⟩ := e
  obtain ⟨⟨t', w'⟩, _⟩ := e'
  cases t <;> cases t' <;> simp only [childF, ChildSpec, Formula.realize_bot] <;>
    (try split_ifs) <;> simp_all [same3F, Same3, and_assoc]

theorem ltR_iff (e e' : E A) : LtR e e' ↔ LtSpec e.1.1 e.1.2 e'.1.1 e'.1.2 := by
  change (ltF e.1.1 e'.1.1).Realize (fun p : Fin 2 × Fin 5 => (![e, e'] p.1).1.2 p.2) ↔ _
  obtain ⟨⟨t, w⟩, _⟩ := e
  obtain ⟨⟨t', w'⟩, _⟩ := e'
  cases t <;> cases t' <;> simp only [ltF, LtSpec, Formula.realize_bot] <;>
    (try split_ifs) <;> simp_all [same3F, Same3, lex3F, lex2F, mkA_lt_mkA, mkV_lt_mkV, and_assoc]

end E

end Red
