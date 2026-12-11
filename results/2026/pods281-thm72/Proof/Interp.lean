import Proof.Formulas

/-! # The first-order interpretation producing the word -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Proof

open FirstOrder Language Structure Spec Problem DescriptiveComplexity Cell Dig Pin

/-- The arc relation. -/
def arcR (A : Type) [Language.digraph.Structure A] : A → A → Prop := fun a b => DGArc a b

section Formulas

variable {γ : Type}

/-- The digit formula. -/
noncomputable def digF (x0 x1 x2 : γ) : Dig → L0.Formula γ
  | .eq0 => eqF x2 x0
  | .eq1 => eqF x2 x1
  | .succ0 => succF x0 x2
  | .isMin => isMinF x2
  | .const b => if b then ⊤ else ⊥

/-- The block formula. -/
noncomputable def pinF (x0 x1 : γ) : Pin → L0.Formula γ
  | .arc => arcF x0 x1
  | .both => isMinF x0 ⊓ isMinF x1
  | .first => isMinF x1

/-- The cell domain formula. -/
noncomputable def cellDomF (x2 : γ) : Option Cell → L0.Formula γ
  | none => ⊥
  | some (.pt _) => isMinF x2
  | some (.dg _) => ⊤

/-- The cell letter formula. -/
noncomputable def cellSymF (t : Tok) (x0 x1 x2 : γ) : Option Cell → L0.Formula γ
  | none => ⊥
  | some (.pt t') => if t = t' then ⊤ else ⊥
  | some (.dg d) =>
    if t = Tok.b1 then digF x0 x1 x2 d else if t = Tok.b0 then ∼(digF x0 x1 x2 d) else ⊥

variable {A : Type} [Language.digraph.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]
  {v : γ → A}

theorem realize_digF (x0 x1 x2 : γ) (d : Dig) :
    (digF x0 x1 x2 d).Realize v ↔ DigHolds d (v x0) (v x1) (v x2) := by
  cases d with
  | eq0 => simp [digF, DigHolds]
  | eq1 => simp [digF, DigHolds]
  | succ0 => simp [digF, DigHolds]
  | isMin => simp [digF, DigHolds]
  | const b => cases b <;> simp [digF, DigHolds]

theorem realize_pinF (x0 x1 : γ) (p : Pin) :
    (pinF x0 x1 p).Realize v ↔ PinHolds (arcR A) p (v x0) (v x1) := by
  cases p <;> simp [pinF, PinHolds, arcR]

end Formulas

/-- The tags: a segment and a cell. -/
abbrev Tag := Fin 15 × Fin 8

/-- The domain formula of a tag. -/
noncomputable def domF (c : Case) (tg : Tag) : L0.Formula (Fin 3) :=
  pinF 0 1 (layout c tg.1).1 ⊓ cellDomF 2 ((layout c tg.1).2[tg.2.1]?)

/-- The lexicographic order of keys. -/
noncomputable def lexF (tg tg' : Tag) : L0.Formula (Fin 2 × Fin 3) :=
  if tg.1 < tg'.1 then ⊤ else if tg.1 = tg'.1 then
    ltF (0, 0) (1, 0) ⊔ (eqF (0, 0) (1, 0) ⊓ (ltF (0, 1) (1, 1) ⊔ (eqF (0, 1) (1, 1) ⊓
      (if tg.2 < tg'.2 then ⊤ else if tg.2 = tg'.2 then ltF (0, 2) (1, 2) else ⊥))))
  else ⊥

/-- The letter formula. -/
noncomputable def symF (c : Case) (t : Tok) (tg : Tag) : L0.Formula (Fin 1 × Fin 3) :=
  cellSymF t (0, 0) (0, 1) (0, 2) ((layout c tg.1).2[tg.2.1]?)

/-- The interpretation. -/
noncomputable def interp (c : Case) : RelFOInterpretation L0 wordLang Tag 3 where
  relFormula := fun {n} R tags => match n, R with
    | _, Rel.lt => lexF (tags 0) (tags 1)
    | _, Rel.sym t => symF c t (tags 0)
  domFormula := domF c

section Correct

variable {A : Type} [Language.digraph.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- The key of a tagged tuple. -/
def keyOf (p : Tag × (Fin 3 → A)) : Key A := mkKey p.1.1 (p.2 0) (p.2 1) p.1.2 (p.2 2)

/-- Tagged tuples are keys. -/
def keyEquiv : Tag × (Fin 3 → A) ≃ Key A where
  toFun := keyOf
  invFun x := (((ofLex x).1, (ofLex (ofLex (ofLex (ofLex x).2).2).2).1),
    ![(ofLex (ofLex x).2).1, (ofLex (ofLex (ofLex x).2).2).1,
      (ofLex (ofLex (ofLex (ofLex x).2).2).2).2])
  left_inv p := by
    obtain ⟨⟨s, r⟩, w⟩ := p
    simp only [keyOf, mkKey, ofLex_toLex]
    refine Prod.ext rfl ?_
    funext i
    fin_cases i <;> rfl
  right_inv x := by
    simp only [keyOf, mkKey]
    rfl

theorem realize_domF (c : Case) (tg : Tag) (w : Fin 3 → A) :
    (domF c tg).Realize w ↔ (G (arcR A) c (keyOf (tg, w))).isSome := by
  classical
  simp only [domF, Formula.realize_inf, realize_pinF, keyOf, G_mkKey, Gc]
  by_cases hp : PinHolds (arcR A) (layout c tg.1).1 (w 0) (w 1)
  · simp only [hp, true_and, ↓reduceIte]
    rcases (layout c tg.1).2[tg.2.1]? with _ | cl
    · simp [cellDomF]
    · cases cl with
      | pt t => simp [cellDomF, cellOut]
      | dg d => simp [cellDomF, cellOut]
  · simp [hp]

theorem mkKey_lt (s s' : Fin 15) (a0 a1 b0 b1 : A) (r r' : Fin 8) (a2 b2 : A) :
    mkKey s a0 a1 r a2 < mkKey s' b0 b1 r' b2 ↔ s < s' ∨ s = s' ∧ (a0 < b0 ∨ a0 = b0 ∧
      (a1 < b1 ∨ a1 = b1 ∧ (r < r' ∨ r = r' ∧ a2 < b2))) := by
  simp only [mkKey, Prod.Lex.toLex_lt_toLex]

theorem realize_lexF (tg tg' : Tag) (v : Fin 2 × Fin 3 → A) :
    (lexF tg tg').Realize v ↔ keyOf (tg, fun i => v (0, i)) < keyOf (tg', fun i => v (1, i)) := by
  rw [keyOf, keyOf, mkKey_lt]
  unfold lexF
  split_ifs with h1 h2 h3 h4
  · simp [h1]
  · simp [h2, h3, lt_irrefl]
  · simp [h2, h4, lt_irrefl]
  · simp [h2, h3, h4, lt_irrefl]
  · simp only [Formula.realize_bot, false_iff]
    rintro (h | ⟨h, -⟩)
    · exact h1 h
    · exact h2 h

theorem lt_mapRel (c : Case) (p q : (interp c).MapRel A) : Lt p q ↔ keyOf p.1 < keyOf q.1 := by
  unfold Lt
  rw [RelFOInterpretation.relMap_mapRel]
  exact realize_lexF _ _ _

theorem sym_mapRel (c : Case) (t : Tok) (p : (interp c).MapRel A) :
    Spec.Sym t p ↔ G (arcR A) c (keyOf p.1) = some t := by
  classical
  unfold Spec.Sym
  rw [RelFOInterpretation.relMap_mapRel]
  have hdom := (realize_domF c p.1.1 p.1.2).mp p.2
  have hv : (fun x : Fin 1 × Fin 3 => ((![p] x.1 : (interp c).MapRel A)).1.2 x.2) =
      fun x => p.1.2 x.2 := by
    funext x
    rw [Subsingleton.elim x.1 0]
    rfl
  rw [hv]
  change (symF c t p.1.1).Realize (fun x => p.1.2 x.2) ↔ _
  simp only [keyOf, G_mkKey, Gc] at hdom ⊢
  by_cases hp : PinHolds (arcR A) (layout c p.1.1.1).1 (p.1.2 0) (p.1.2 1)
  · simp only [hp, ↓reduceIte] at hdom ⊢
    unfold symF
    rcases h : (layout c p.1.1.1).2[p.1.1.2.1]? with _ | cl
    · rw [h] at hdom
      simp at hdom
    · rw [h] at hdom
      cases cl with
      | pt t' =>
        have h2 : p.1.2 2 = bot A := by
          by_contra hne
          simp [cellOut, hne] at hdom
        simp only [cellSymF, Option.bind_some, cellOut, h2, ↓reduceIte, Option.some.injEq]
        by_cases ht : t = t'
        · simp [ht]
        · simp [ht, Ne.symm ht]
      | dg d =>
        simp only [cellSymF, Option.bind_some, cellOut]
        have hd := realize_digF (v := fun x : Fin 1 × Fin 3 => p.1.2 x.2) (0, 0) (0, 1) (0, 2) d
        cases t <;> by_cases hD : DigHolds d (p.1.2 0) (p.1.2 1) (p.1.2 2) <;>
          simp_all
  · simp [hp] at hdom

end Correct

end Proof
