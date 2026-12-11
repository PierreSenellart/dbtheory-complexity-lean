import Proof.Hard.Spec

/-!
# Hardness, part 5: the interpretation

The formulas defining the produced instance, and their realizations: each is the
corresponding predicate of `Proof.Hard.Spec`.
-/

namespace HInterp

open Classical DescriptiveComplexity FirstOrder Language Structure Grid Tile HSpec

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-- The ordered vocabulary of wide tile systems. -/
abbrev Lw : FirstOrder.Language.{0, 0} := Language.wtile.sum Language.order

abbrev sDig : Lw.Relations 1 := Sum.inl wtDig
abbrev sTile : Lw.Relations 1 := Sum.inl wtTile
abbrev sAcc : Lw.Relations 1 := Sum.inl wtAcc
abbrev sBase : Lw.Relations 1 := Sum.inl wtBase
abbrev sStart : Lw.Relations 1 := Sum.inl wtStart
abbrev sEdgeL : Lw.Relations 1 := Sum.inl wtEdgeL
abbrev sEdgeR : Lw.Relations 1 := Sum.inl wtEdgeR
abbrev sWle : Lw.Relations 2 := Sum.inl wtLe
abbrev sHoriz : Lw.Relations 2 := Sum.inl wtHoriz
abbrev sVert : Lw.Relations 2 := Sum.inl wtVert
abbrev sFirst : Lw.Relations 2 := Sum.inl wtFirst

section Builders

variable {α : Type}

noncomputable def digF (u : α) : Lw.Formula α := Relations.formula₁ sDig (Term.var u)
noncomputable def tileF (u : α) : Lw.Formula α := Relations.formula₁ sTile (Term.var u)
noncomputable def accF (u : α) : Lw.Formula α := Relations.formula₁ sAcc (Term.var u)
noncomputable def baseF (u : α) : Lw.Formula α := Relations.formula₁ sBase (Term.var u)
noncomputable def startF (u : α) : Lw.Formula α := Relations.formula₁ sStart (Term.var u)
noncomputable def edgeLF (u : α) : Lw.Formula α := Relations.formula₁ sEdgeL (Term.var u)
noncomputable def edgeRF (u : α) : Lw.Formula α := Relations.formula₁ sEdgeR (Term.var u)
noncomputable def wleF (u v : α) : Lw.Formula α :=
  Relations.formula₂ sWle (Term.var u) (Term.var v)
noncomputable def horizF (u v : α) : Lw.Formula α :=
  Relations.formula₂ sHoriz (Term.var u) (Term.var v)
noncomputable def vertF (u v : α) : Lw.Formula α :=
  Relations.formula₂ sVert (Term.var u) (Term.var v)
noncomputable def firstF (u v : α) : Lw.Formula α :=
  Relations.formula₂ sFirst (Term.var u) (Term.var v)
noncomputable def leF (u v : α) : Lw.Formula α :=
  Relations.formula₂ (leSymb : Lw.Relations 2) (Term.var u) (Term.var v)
noncomputable def eqF (u v : α) : Lw.Formula α := Term.equal (Term.var u) (Term.var v)

noncomputable def ltF (u v : α) : Lw.Formula α := leF u v ⊓ ∼(leF v u)
noncomputable def isMinF (u : α) : Lw.Formula α := fo%[u] ∀ y, leF⟨u, y⟩
noncomputable def hasFirstF (u : α) : Lw.Formula α := fo%[u] ∃ t, firstF⟨u, t⟩
noncomputable def ltWF (u v : α) : Lw.Formula α := fo%[u, v] wleF⟨u, v⟩ ∧ ¬wleF⟨v, u⟩
noncomputable def segF (z u : α) : Lw.Formula α := fo%[z, u] wleF⟨u, z⟩ ∧ hasFirstF⟨u⟩
noncomputable def symFF (z : α) : Lw.Formula α :=
  fo%[z] hasFirstF⟨z⟩ ∧ ∀ u, segF⟨z, u⟩ → digF⟨u⟩
noncomputable def symR1F (d : α) : Lw.Formula α := fo%[d] digF⟨d⟩ ∧ ¬hasFirstF⟨d⟩
noncomputable def symR2F (d d' : α) : Lw.Formula α :=
  fo%[d, d'] hasFirstF⟨d⟩ ∧ hasFirstF⟨d'⟩ ∧ digF⟨d'⟩ ∧ ltWF⟨d, d'⟩
noncomputable def linF : Lw.Formula α :=
  fo% (∀ a, wleF⟨a, a⟩) ∧ (∀ a b c, wleF⟨a, b⟩ → wleF⟨b, c⟩ → wleF⟨a, c⟩) ∧
    (∀ a b, wleF⟨a, b⟩ → wleF⟨b, a⟩ → a ≐ b) ∧ ∀ a b, wleF⟨a, b⟩ ∨ wleF⟨b, a⟩
noncomputable def exDigF : Lw.Formula α := fo% ∃ d, digF⟨d⟩

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] {v : α → A}

@[simp] theorem realize_digF (u : α) : (digF u).Realize v ↔ WTDig (v u) := by
  simp only [digF, Formula.realize_rel₁, Term.realize_var]; rfl
@[simp] theorem realize_tileF (u : α) : (tileF u).Realize v ↔ WTTile (v u) := by
  simp only [tileF, Formula.realize_rel₁, Term.realize_var]; rfl
@[simp] theorem realize_accF (u : α) : (accF u).Realize v ↔ WTAcc (v u) := by
  simp only [accF, Formula.realize_rel₁, Term.realize_var]; rfl
@[simp] theorem realize_baseF (u : α) : (baseF u).Realize v ↔ WTBase (v u) := by
  simp only [baseF, Formula.realize_rel₁, Term.realize_var]; rfl
@[simp] theorem realize_startF (u : α) : (startF u).Realize v ↔ WTStart (v u) := by
  simp only [startF, Formula.realize_rel₁, Term.realize_var]; rfl
@[simp] theorem realize_edgeLF (u : α) : (edgeLF u).Realize v ↔ WTEdgeL (v u) := by
  simp only [edgeLF, Formula.realize_rel₁, Term.realize_var]; rfl
@[simp] theorem realize_edgeRF (u : α) : (edgeRF u).Realize v ↔ WTEdgeR (v u) := by
  simp only [edgeRF, Formula.realize_rel₁, Term.realize_var]; rfl
@[simp] theorem realize_wleF (u w : α) : (wleF u w).Realize v ↔ WTLe (v u) (v w) := by
  simp only [wleF, Formula.realize_rel₂, Term.realize_var]; rfl
@[simp] theorem realize_horizF (u w : α) : (horizF u w).Realize v ↔ WTHoriz (v u) (v w) := by
  simp only [horizF, Formula.realize_rel₂, Term.realize_var]; rfl
@[simp] theorem realize_vertF (u w : α) : (vertF u w).Realize v ↔ WTVert (v u) (v w) := by
  simp only [vertF, Formula.realize_rel₂, Term.realize_var]; rfl
@[simp] theorem realize_firstF (u w : α) : (firstF u w).Realize v ↔ WTFirst (v u) (v w) := by
  simp only [firstF, Formula.realize_rel₂, Term.realize_var]; rfl
@[simp] theorem realize_leF (u w : α) : (leF u w).Realize v ↔ v u ≤ v w := by
  simp only [leF, Formula.realize_rel₂, Term.realize_var, relMap_leSymb, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]
@[simp] theorem realize_eqF (u w : α) : (eqF u w).Realize v ↔ v u = v w := by
  simp only [eqF, Formula.realize_equal, Term.realize_var]
@[simp] theorem realize_ltF (u w : α) : (ltF u w).Realize v ↔ v u < v w := by
  simp only [ltF, Formula.realize_inf, Formula.realize_not, realize_leF, not_le]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

/-- The simp set for builders over quantifiers. -/
macro "bsimp" : tactic => `(tactic| simp only [Formula.realize_iExs, Formula.realize_iAlls,
  Formula.realize_inf, Formula.realize_imp, Formula.realize_iff, Formula.realize_sup,
  Formula.realize_not, Formula.realize_equal, Term.realize_var, Fin.exists_fin_succ_pi,
  Fin.exists_fin_zero_pi, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero,
  Fin.cons_one, Member.cons_two', Member.cons_three', Sum.elim_inr, Sum.elim_inl,
  realize_digF, realize_tileF, realize_accF, realize_baseF, realize_startF, realize_edgeLF,
  realize_edgeRF, realize_wleF, realize_horizF, realize_vertF, realize_firstF, realize_leF,
  realize_eqF, realize_ltF])

@[simp] theorem realize_isMinF (u : α) : (isMinF u).Realize v ↔ IsMin' (v u) := by
  simp only [isMinF]; bsimp; rfl
@[simp] theorem realize_hasFirstF (u : α) : (hasFirstF u).Realize v ↔ WTHasFirst (v u) := by
  simp only [hasFirstF]; bsimp; rfl
@[simp] theorem realize_ltWF (u w : α) : (ltWF u w).Realize v ↔ Lt' WTLe (v u) (v w) := by
  simp only [ltWF]; bsimp; rfl
@[simp] theorem realize_segF (z u : α) : (segF z u).Realize v ↔ Seg (v z) (v u) := by
  simp only [segF]; bsimp; simp only [realize_hasFirstF]; rfl
@[simp] theorem realize_symFF (z : α) : (symFF z).Realize v ↔ SymF (v z) := by
  simp only [symFF]; bsimp; simp only [realize_hasFirstF, realize_segF]; rfl
@[simp] theorem realize_symR1F (d : α) : (symR1F d).Realize v ↔ SymR1 (v d) := by
  simp only [symR1F]; bsimp; simp only [realize_hasFirstF]; rfl
@[simp] theorem realize_symR2F (d d' : α) : (symR2F d d').Realize v ↔ SymR2 (v d) (v d') := by
  simp only [symR2F]; bsimp; simp only [realize_hasFirstF, realize_ltWF]; rfl
@[simp] theorem realize_linF : (linF (α := α)).Realize v ↔ Lin A := by
  simp only [linF]; bsimp; rfl
@[simp] theorem realize_exDigF : (exDigF (α := α)).Realize v ↔ ∃ d : A, WTDig d := by
  simp only [exDigF]; bsimp

end Builders

/-! ### The conditions -/

section Conditions

variable {α : Type}

noncomputable def symCondF : SK → α → α → Lw.Formula α
  | .F, p, _ => symFF p
  | .R1, p, _ => symR1F p
  | .R2, p, p' => symR2F p p'
  | .H, p, _ => digF p
  | .V, p, _ => digF p
  | .W, p, _ => digF p
  | _, _, _ => ⊤

noncomputable def jrelF : SK → Bool → Bool → α → α → α → Lw.Formula α
  | .T, _, _, _, _, _ => ⊤
  | .S, f1, _, _, t1, _ => startF t1 ⊓ (if f1 then accF t1 else ⊤)
  | .EL, _, _, _, t1, _ => edgeLF t1
  | .ER, _, _, _, t1, _ => edgeRF t1
  | .TR, f1, _, _, _, _ => if f1 then ⊤ else ⊥
  | .F, _, _, p, t1, _ => firstF p t1
  | .R1, _, _, _, t1, _ => baseF t1
  | .R2, _, _, _, t1, _ => baseF t1
  | .H, f1, f2, _, t1, t2 => horizF t1 t2 ⊓ (if f2 then (if f1 then ⊤ else accF t2) else ⊤)
  | .V, _, _, _, t1, t2 => vertF t1 t2
  | .W, f1, f2, _, _, t2 => if f2 then (if f1 then ⊤ else accF t2) else ⊤

noncomputable def caseCondF : SK → Fin 3 → α → α → α → Lw.Formula α
  | .F, cs, d, z, _ => if cs = 0 then segF z d else if cs = 1 then ∼(segF z d) else ⊥
  | .R1, cs, d, p, _ => if cs = 0 then eqF d p else if cs = 1 then ∼(eqF d p) else ⊥
  | .R2, cs, d, p, p' =>
    if cs = 0 then eqF d p' else if cs = 1 then eqF d p else ∼(eqF d p) ⊓ ∼(eqF d p')
  | .H, cs, d, j, _ => if cs = 0 then ltWF d j else if cs = 1 then eqF d j else ltWF j d
  | .V, cs, d, j, _ => if cs = 0 then ltWF d j else if cs = 1 then eqF d j else ltWF j d
  | .W, cs, d, j, _ => if cs = 0 then ltWF d j else if cs = 1 then eqF d j else ltWF j d
  | _, cs, _, _, _ => if cs = 0 then ⊤ else ⊥

noncomputable def caCondF (σ : SK) (f1 f2 : Bool) (u : Fin 4 → α) : Lw.Formula α :=
  symCondF σ (u 0) (u 1) ⊓ (linF ⊓ (tileF (u (ix σ.np)) ⊓
    ((if σ.ar = 2 then tileF (u (ix (σ.np + 1))) else ⊤) ⊓
      (jrelF σ f1 f2 (u 0) (u (ix σ.np)) (u (ix (σ.np + 1))) ⊓
        (if σ.ar = 1 ∧ f2 = true then ⊥ else ⊤)))))

noncomputable def condF : OT → (Fin 4 → α) → Lw.Formula α
  | .idx _, _ => ⊤
  | .num .xv, _ => ⊤
  | .num (.iv _ _), _ => exDigF
  | .num (.jv _), u => linF ⊓ tileF (u 0)
  | .num (.sym σ), u => symCondF σ (u 0) (u 1)
  | .qa σ, u => symCondF σ (u 0) (u 1)
  | .ca σ f1 f2, u => caCondF σ f1 f2 u
  | .ex, u => digF (u 0)
  | .fj σ f1 f2, u => digF (u 0) ⊓ caCondF σ f1 f2 (fun k => u (ix (k.1 + 1)))
  | .fi σ x1 y1 x2 y2 cs, u => digF (u 0) ⊓ (symCondF σ (u 1) (u 2) ⊓
      ((if valid σ x1 y1 x2 y2 cs then ⊤ else ⊥) ⊓ caseCondF σ cs (u 0) (u 1) (u 2)))

noncomputable def nrmF (τ : OT) (u : Fin 4 → α) : Lw.Formula α :=
  (if τ.np ≤ 0 then isMinF (u 0) else ⊤) ⊓ ((if τ.np ≤ 1 then isMinF (u 1) else ⊤) ⊓
    ((if τ.np ≤ 2 then isMinF (u 2) else ⊤) ⊓ (if τ.np ≤ 3 then isMinF (u 3) else ⊤)))

noncomputable def domF (τ : OT) (u : Fin 4 → α) : Lw.Formula α := nrmF τ u ⊓ condF τ u

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] {v : α → A}

theorem realize_ite {p : Prop} [Decidable p] (φ ψ : Lw.Formula α) :
    (if p then φ else ψ).Realize v ↔ if p then φ.Realize v else ψ.Realize v := by
  split_ifs <;> rfl

theorem realize_symCondF (σ : SK) (p p' : α) :
    (symCondF σ p p').Realize v ↔ symCond σ (v p) (v p') := by
  cases σ <;> simp [symCondF, symCond]

theorem realize_jrelF (σ : SK) (f1 f2 : Bool) (p t1 t2 : α) :
    (jrelF σ f1 f2 p t1 t2).Realize v ↔ jrel σ f1 f2 (v p) (v t1) (v t2) := by
  cases σ <;> cases f1 <;> cases f2 <;> simp [jrelF, jrel, realize_ite]

theorem realize_caseCondF (σ : SK) (cs : Fin 3) (d p p' : α) :
    (caseCondF σ cs d p p').Realize v ↔ caseCond σ cs (v d) (v p) (v p') := by
  cases σ <;> fin_cases cs <;> simp [caseCondF, caseCond, realize_ite]

theorem realize_caCondF (σ : SK) (f1 f2 : Bool) (u : Fin 4 → α) :
    (caCondF σ f1 f2 u).Realize v ↔ caCond σ f1 f2 (fun k => v (u k)) := by
  simp only [caCondF, caCond, Formula.realize_inf, realize_symCondF, realize_linF,
    realize_tileF, realize_jrelF, realize_ite]
  apply and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_
    (and_congr Iff.rfl ?_))))
  · by_cases h : σ.ar = 2 <;> simp [h]
  · by_cases h : σ.ar = 1 <;> by_cases h2 : f2 = true <;> simp [h, h2]

theorem realize_condF (τ : OT) (u : Fin 4 → α) :
    (condF τ u).Realize v ↔ cond τ (fun k => v (u k)) := by
  cases τ with
  | idx k => simp [condF, HSpec.cond]
  | num ν =>
    cases ν with
    | xv => simp [condF, HSpec.cond]
    | iv a b => simp [condF, HSpec.cond]
    | jv b => simp [condF, HSpec.cond]
    | sym σ => simp [condF, HSpec.cond, realize_symCondF]
  | qa σ => simp [condF, HSpec.cond, realize_symCondF]
  | ca σ f1 f2 => simp [condF, HSpec.cond, realize_caCondF]
  | ex => simp [condF, HSpec.cond]
  | fj σ f1 f2 =>
    simp only [condF, HSpec.cond, Formula.realize_inf, realize_digF, realize_caCondF]
    rfl
  | fi σ x1 y1 x2 y2 cs =>
    simp only [condF, HSpec.cond, Formula.realize_inf, realize_digF, realize_symCondF,
      realize_caseCondF, realize_ite]
    by_cases h : valid σ x1 y1 x2 y2 cs <;> simp [h]

theorem realize_domF (τ : OT) (u : Fin 4 → α) :
    (domF τ u).Realize v ↔ condD τ (fun k => v (u k)) := by
  simp only [domF, condD, Formula.realize_inf, realize_condF, nrmF, realize_ite]
  apply and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨h0, h1, h2, h3⟩ k hk
    fin_cases k
    · simpa [hk] using h0
    · have : τ.np ≤ 1 := hk
      simpa [this] using h1
    · have : τ.np ≤ 2 := hk
      simpa [this] using h2
    · have : τ.np ≤ 3 := hk
      simpa [this] using h3
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · split_ifs with hk
      · exact (realize_isMinF _).mpr (h 0 hk)
      · simp
    · split_ifs with hk
      · exact (realize_isMinF _).mpr (h 1 hk)
      · simp
    · split_ifs with hk
      · exact (realize_isMinF _).mpr (h 2 hk)
      · simp
    · split_ifs with hk
      · exact (realize_isMinF _).mpr (h 3 hk)
      · simp

end Conditions

end HInterp
