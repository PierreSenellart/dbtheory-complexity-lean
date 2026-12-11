import Proof.Member
import DescriptiveComplexity.TransitiveClosureReach

/-!
# NL-hardness: a reduction from REACH

The linear (monadic) query `(π₀, G)` with

* `P(x) ← T(x)`,
* `P(x) ← E(x, y) ∧ P(y)`,
* `G() ← S(x) ∧ P(x)`

expresses reachability from a source `S` to a target `T` along `E`. A graph is mapped
to the temporal database with two copies of the vertices as time points, every slice
holding the graph, the vertices as objects and a copy of the vertices as bit positions:
the object of the vertex `a` is named `2 ^ rank(a)`.
-/

namespace Proof

open Spec Problem FirstOrder Language Structure DescriptiveComplexity Relation

set_option autoImplicit false

/-! ## The query -/

/-- `E`. -/
def rE : RelSym := ⟨0, 2⟩
/-- `S`. -/
def rS : RelSym := ⟨1, 1⟩
/-- `T`. -/
def rT : RelSym := ⟨2, 1⟩
/-- `P`. -/
def rP : RelSym := ⟨3, 1⟩
/-- `G`. -/
def rG : RelSym := ⟨4, 0⟩

/-- An atom without temporal operators. -/
def tat (R : RelSym) (args : List ℕ) : TAtom := ⟨[], ⟨R, args⟩⟩

/-- `P(x) ← T(x)`. -/
def rule1 : Rule := ⟨⟨rP, [0]⟩, [tat rT [0] ]⟩
/-- `P(x) ← E(x, y) ∧ P(y)`. -/
def rule2 : Rule := ⟨⟨rP, [0]⟩, [tat rE [0, 1], tat rP [1] ]⟩
/-- `G() ← S(x) ∧ P(x)`. -/
def rule3 : Rule := ⟨⟨rG, []⟩, [tat rS [0], tat rP [0] ]⟩

/-- The program. -/
def prog0 : Program := [rule1, rule2, rule3]

/-- The query. -/
def query0 : Query := ⟨prog0, rG⟩

instance (π : Program) (R : RelSym) : Decidable (IsIDB π R) := by
  unfold IsIDB; infer_instance

theorem query0_wf : query0.WellFormed := by
  unfold Query.WellFormed; decide

theorem query0_lin : query0.IsLinear := by
  unfold Query.IsLinear Rule.IsLinear; decide

/-- The query, as a parameter. -/
def q0 : Param := ⟨query0, query0_wf, query0_lin⟩

theorem edbList_q0 : edbList q0 = [rT, rE, rS] := by decide

/-! ## The interpretation -/

/-- The ordered graph vocabulary. -/
abbrev Lg : Language := Language.stGraph.sum Language.order

/-- The time point tags. -/
def isTm (t : Fin 4) : Prop := t = 2 ∨ t = 3

instance (t : Fin 4) : Decidable (isTm t) := by unfold isTm; infer_instance

/-- `⊤` or `⊥`. -/
noncomputable def ifT {β : Type} (P : Prop) [Decidable P] : Lg.Formula β := if P then ⊤ else ⊥

theorem arity_of {j : Fin (edbList q0).length} {R : RelSym} (h : (edbList q0)[j] = R) :
    edbArity q0 j = R.arity := by
  unfold edbArity; rw [h]

/-- The body of the definition of an atom relation. -/
noncomputable def atomBody (j : Fin (edbList q0).length) :
    Lg.Formula (Fin (edbArity q0 j + 1) × Fin 1) :=
  if h : (edbList q0)[j] = rT then
    Relations.formula₁ sgTargetO (Term.var (⟨1, by rw [arity_of h]; decide⟩, 0))
  else if h : (edbList q0)[j] = rE then
    Relations.formula₂ sgEdgeO (Term.var (⟨1, by rw [arity_of h]; decide⟩, 0))
      (Term.var (⟨2, by rw [arity_of h]; decide⟩, 0))
  else if h : (edbList q0)[j] = rS then
    Relations.formula₁ sgSourceO (Term.var (⟨1, by rw [arity_of h]; decide⟩, 0))
  else ⊥

open Classical in
/-- The defining formulas. -/
noncomputable def relF : {n : ℕ} → Rel q0 n → (Fin n → Fin 4) → Lg.Formula (Fin n × Fin 1)
  | _, .pos, τ => ifT (τ 0 = 0)
  | _, .obj, τ => ifT (τ 0 = 1)
  | _, .tm, τ => ifT (isTm (τ 0))
  | _, .junk, _ => ⊥
  | _, .posLt, τ => if τ 0 = 0 ∧ τ 1 = 0 then ltF (L := Language.stGraph) (0, 0) (1, 0) else ⊥
  | _, .tmLt, τ => if τ 0 = 2 ∧ τ 1 = 3 then ⊤
      else if isTm (τ 0) ∧ τ 0 = τ 1 then ltF (L := Language.stGraph) (0, 0) (1, 0) else ⊥
  | _, .objBit, τ => if τ 0 = 1 ∧ τ 1 = 0 then Term.equal (Term.var (0, 0)) (Term.var (1, 0))
      else ⊥
  | _, .startPos, _ => ⊥
  | _, .startNeg, _ => ⊥
  | _, .nowPos, _ => ⊥
  | _, .nowNeg, _ => ⊥
  | _, .tupleBit _, _ => ⊥
  | _, .atom j, τ => if isTm (τ 0) ∧ ∀ i : Fin (edbArity q0 j), τ i.succ = 1 then atomBody j
      else ⊥

/-- The interpretation. -/
noncomputable def hardI : FOInterpretation Lg (L q0) (Fin 4) 1 where
  relFormula R τ := relF R τ

/-! ## The interpreted structure -/

section Map

variable {A : Type} [Language.stGraph.Structure A] [LinearOrder A]

@[simp] theorem realize_ifT {β : Type} (P : Prop) [Decidable P] (v : β → A) :
    (ifT P : Lg.Formula β).Realize v ↔ P := by
  unfold ifT; split_ifs with h <;> simp [h]

theorem rel1_iff (r : Rel q0 1) (x : hardI.Map A) :
    Rel1 (q := q0) r x ↔ (relF r ![x.1]).Realize (fun p => x.2 p.2) := by
  unfold Rel1
  change (relF r (fun i => (_ : Fin _ → hardI.Map A) i |>.1)).Realize _ ↔ _
  have h1 : (fun i : Fin 1 => (![x] i).1) = ![x.1] := by funext i; fin_cases i; rfl
  have h2 : (fun p : Fin 1 × Fin 1 => (![x] p.1).2 p.2) = (fun p => x.2 p.2) := by
    funext p; rcases p with ⟨i, j⟩; fin_cases i; rfl
  rw [h1, h2]

theorem rel2_iff (r : Rel q0 2) (x y : hardI.Map A) :
    Rel2 (q := q0) r x y ↔ (relF r ![x.1, y.1]).Realize (fun p => (![x, y] p.1).2 p.2) := by
  unfold Rel2
  change (relF r (fun i => (_ : Fin _ → hardI.Map A) i |>.1)).Realize _ ↔ _
  have h1 : (fun i : Fin 2 => (![x, y] i).1) = ![x.1, y.1] := by
    funext i; fin_cases i <;> rfl
  rw [h1]

@[simp] theorem m_pos (x : hardI.Map A) : Rel1 (q := q0) .pos x ↔ x.1 = 0 := by
  rw [rel1_iff]; simp [relF]
@[simp] theorem m_obj (x : hardI.Map A) : Rel1 (q := q0) .obj x ↔ x.1 = 1 := by
  rw [rel1_iff]; simp [relF]
@[simp] theorem m_tm (x : hardI.Map A) : Rel1 (q := q0) .tm x ↔ isTm x.1 := by
  rw [rel1_iff]; simp [relF]
@[simp] theorem m_junk (x : hardI.Map A) : ¬ Rel1 (q := q0) .junk x := by
  rw [rel1_iff]; simp [relF]
@[simp] theorem m_startPos (x : hardI.Map A) : ¬ Rel1 (q := q0) .startPos x := by
  rw [rel1_iff]; simp [relF]
@[simp] theorem m_startNeg (x : hardI.Map A) : ¬ Rel1 (q := q0) .startNeg x := by
  rw [rel1_iff]; simp [relF]
@[simp] theorem m_nowPos (x : hardI.Map A) : ¬ Rel1 (q := q0) .nowPos x := by
  rw [rel1_iff]; simp [relF]
@[simp] theorem m_nowNeg (x : hardI.Map A) : ¬ Rel1 (q := q0) .nowNeg x := by
  rw [rel1_iff]; simp [relF]

@[simp] theorem m_posLt (x y : hardI.Map A) :
    Rel2 (q := q0) .posLt x y ↔ x.1 = 0 ∧ y.1 = 0 ∧ x.2 0 < y.2 0 := by
  rw [rel2_iff]
  simp only [relF]
  split_ifs with h
  · simp only [realize_ltF]
    simp at h
    simp [h]
  · simp only [Formula.realize_bot, false_iff]
    simp at h
    tauto

@[simp] theorem m_tmLt (x y : hardI.Map A) :
    Rel2 (q := q0) .tmLt x y ↔ (x.1 = 2 ∧ y.1 = 3) ∨ (isTm x.1 ∧ x.1 = y.1 ∧ x.2 0 < y.2 0) := by
  rw [rel2_iff]
  simp only [relF]
  split_ifs with h h'
  · simp at h; simp [h]
  · simp only [realize_ltF]
    simp at h h'
    constructor
    · intro hl; exact Or.inr ⟨h'.1, h'.2, hl⟩
    · rintro (⟨h1, h2⟩ | ⟨-, -, hl⟩)
      · exact absurd h2 (h h1)
      · exact hl
  · simp only [Formula.realize_bot, false_iff]
    simp at h h'
    rintro (⟨h1, h2⟩ | ⟨h1, h2, -⟩)
    · exact h h1 h2
    · exact h' h1 h2

@[simp] theorem m_objBit (x y : hardI.Map A) :
    Rel2 (q := q0) .objBit x y ↔ x.1 = 1 ∧ y.1 = 0 ∧ x.2 0 = y.2 0 := by
  rw [rel2_iff]
  simp only [relF]
  split_ifs with h
  · simp at h
    simp [h, Formula.realize_equal]
  · simp only [Formula.realize_bot, false_iff]
    simp at h
    tauto

theorem m_atom (j : Fin (edbList q0).length) (xs : Fin (edbArity q0 j + 1) → hardI.Map A) :
    RelMap (L := L q0) (Rel.atom j) xs ↔ isTm (xs 0).1 ∧ (∀ i : Fin (edbArity q0 j), (xs i.succ).1 = 1) ∧
      (atomBody j).Realize (fun p => (xs p.1).2 p.2) := by
  change (relF (Rel.atom j) (fun i => (xs i).1)).Realize (fun p => (xs p.1).2 p.2) ↔ _
  simp only [relF]
  split_ifs with h
  · simp [h]
  · simp only [Formula.realize_bot, false_iff]
    tauto

theorem fin1_ext {f g : Fin 1 → A} (h : f 0 = g 0) : f = g := by
  funext i; fin_cases i; exact h

theorem map_ext {x y : hardI.Map A} (h1 : x.1 = y.1) (h2 : x.2 0 = y.2 0) : x = y :=
  Prod.ext h1 (fin1_ext h2)

theorem map_wf : hardI.Map A ⊨ wfSentence q0 := by
  rw [realize_wfSentence]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [realize_sortsClause]
    intro x
    simp only [m_pos, m_obj, m_tm, m_junk, isTm, or_false, not_and, not_false_eq_true,
      implies_true, and_true]
    rcases x with ⟨t, f⟩
    fin_cases t <;> simp
  · rw [realize_orderClause]
    change (∀ x y : hardI.Map A, Rel2 (q := q0) .posLt x y → Rel1 (q := q0) .pos x ∧
        Rel1 (q := q0) .pos y) ∧ (∀ x : hardI.Map A, ¬ Rel2 (q := q0) .posLt x x) ∧
      (∀ x y z : hardI.Map A, Rel2 (q := q0) .posLt x y ∧ Rel2 (q := q0) .posLt y z →
        Rel2 (q := q0) .posLt x z) ∧
      (∀ x y : hardI.Map A, Rel1 (q := q0) .pos x ∧ Rel1 (q := q0) .pos y →
        Rel2 (q := q0) .posLt x y ∨ x = y ∨ Rel2 (q := q0) .posLt y x)
    simp only [m_posLt, m_pos]
    refine ⟨fun x y h => ⟨h.1, h.2.1⟩, fun x h => lt_irrefl _ h.2.2,
      fun x y z ⟨h1, h2⟩ => ⟨h1.1, h2.2.1, lt_trans h1.2.2 h2.2.2⟩, fun x y ⟨hx, hy⟩ => ?_⟩
    rcases lt_trichotomy (x.2 0) (y.2 0) with h | h | h
    · exact Or.inl ⟨hx, hy, h⟩
    · exact Or.inr (Or.inl (map_ext (hx.trans hy.symm) h))
    · exact Or.inr (Or.inr ⟨hy, hx, h⟩)
  · rw [realize_orderClause]
    change (∀ x y : hardI.Map A, Rel2 (q := q0) .tmLt x y → Rel1 (q := q0) .tm x ∧
        Rel1 (q := q0) .tm y) ∧ (∀ x : hardI.Map A, ¬ Rel2 (q := q0) .tmLt x x) ∧
      (∀ x y z : hardI.Map A, Rel2 (q := q0) .tmLt x y ∧ Rel2 (q := q0) .tmLt y z →
        Rel2 (q := q0) .tmLt x z) ∧
      (∀ x y : hardI.Map A, Rel1 (q := q0) .tm x ∧ Rel1 (q := q0) .tm y →
        Rel2 (q := q0) .tmLt x y ∨ x = y ∨ Rel2 (q := q0) .tmLt y x)
    simp only [m_tmLt, m_tm, isTm]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro x y (⟨h1, h2⟩ | ⟨h1, h2, -⟩)
      · exact ⟨Or.inl h1, Or.inr h2⟩
      · exact ⟨h1, h2 ▸ h1⟩
    · rintro x (⟨h1, h2⟩ | ⟨-, -, h⟩)
      · rw [h1] at h2; exact absurd h2 (by decide)
      · exact lt_irrefl _ h
    · rintro x y z ⟨h1 | h1, h2 | h2⟩
      · rw [h1.2] at h2; exact absurd h2.1 (by decide)
      · exact Or.inl ⟨h1.1, h2.2.1 ▸ h1.2⟩
      · exact Or.inl ⟨h1.2.1 ▸ h2.1, h2.2⟩
      · exact Or.inr ⟨h1.1, h1.2.1.trans h2.2.1, lt_trans h1.2.2 h2.2.2⟩
    · rintro x y ⟨hx, hy⟩
      rcases x with ⟨tx, fx⟩
      rcases y with ⟨ty, fy⟩
      simp only at hx hy ⊢
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rcases lt_trichotomy (fx 0) (fy 0) with h | h | h
        · exact Or.inl (Or.inr ⟨Or.inl rfl, rfl, h⟩)
        · exact Or.inr (Or.inl (map_ext rfl h))
        · exact Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, rfl, h⟩))
      · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · rcases lt_trichotomy (fx 0) (fy 0) with h | h | h
        · exact Or.inl (Or.inr ⟨Or.inr rfl, rfl, h⟩)
        · exact Or.inr (Or.inl (map_ext rfl h))
        · exact Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, rfl, h⟩))
  · rw [realize_bitsClause]
    refine ⟨fun x y h => ?_, fun k x h => ?_⟩
    · change Rel2 (q := q0) .objBit x y at h
      rw [m_objBit] at h
      exact ⟨(m_obj x).mpr h.1, (m_pos y).mpr h.2.1⟩
    · rcases k with (_ | i) | k
      · exact absurd h (m_startPos x)
      · exact i.elim0
      · fin_cases k
        · exact absurd h (m_startNeg x)
        · exact absurd h (m_nowPos x)
        · exact absurd h (m_nowNeg x)
  · intro j
    rw [realize_atomClause]
    intro x hx
    rw [show RelMap (sAtom q0 j) x ↔ RelMap (L := L q0) (Rel.atom j) x from Iff.rfl, m_atom] at hx
    exact ⟨(m_tm _).mpr hx.1, fun i => (m_obj _).mpr (hx.2.1 i)⟩
  · rw [realize_namesClause]
    rintro x y ⟨hx, hy, hne⟩
    change Rel1 (q := q0) .obj x at hx
    change Rel1 (q := q0) .obj y at hy
    rw [m_obj] at hx hy
    obtain ⟨p, hp1, hp2⟩ : ∃ p : hardI.Map A, p.1 = 0 ∧ p.2 = x.2 := ⟨(0, x.2), rfl, rfl⟩
    refine ⟨p, fun h => ?_⟩
    have h' : Rel2 (q := q0) .objBit x p ↔ Rel2 (q := q0) .objBit y p := h
    rw [m_objBit, m_objBit] at h'
    have := (h'.mp ⟨hx, hp1, by rw [hp2]⟩).2.2
    rw [hp2] at this
    exact hne (map_ext (hx.trans hy.symm) this.symm)

end Map

end Proof

namespace Proof

open Spec Problem FirstOrder Language Structure DescriptiveComplexity Relation

set_option autoImplicit false

section Sem

variable {A : Type} [Language.stGraph.Structure A] [LinearOrder A] [Finite A]

instance : Finite (hardI.Map A) := FOInterpretation.map_finite (I := hardI) A

/-- An element of the interpreted structure. -/
def mkM (t : Fin 4) (a : A) : hardI.Map A := (t, fun _ => a)

/-- The object of a vertex. -/
def ob (a : A) : hardI.Map A := mkM 1 a

/-- The name of a vertex. -/
noncomputable def nm (a : A) : ℕ := name (q := q0) (ob a)

theorem nm_inj {a b : A} (h : nm a = nm b) : a = b := by
  have := name_inj (wf_of (map_wf (A := A))) ((m_obj _).mpr rfl) ((m_obj _).mpr rfl) h
  exact congrFun (congrArg Prod.snd this) 0

theorem bitVal_empty {X : hardI.Map A → Prop} (hX : ∀ x, ¬ X x) {v : ℕ} (h : BitVal q0 X v) :
    v = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit, Bool.eq_false_iff]
  intro hv
  obtain ⟨p, -, -, hp⟩ := (h i).mp hv
  exact hX p hp

variable {I : Instance} (hI : Presents q0 (hardI.Map A) I)
include hI

theorem start_zero : I.db.start = 0 := by
  obtain ⟨a, b, ha, hb, hs⟩ := hI.start
  rw [hs, bitVal_empty m_startPos ha, bitVal_empty m_startNeg hb]; rfl

theorem time_zero : I.time = 0 := by
  obtain ⟨a, b, ha, hb, hs⟩ := hI.time
  rw [hs, bitVal_empty m_nowPos ha, bitVal_empty m_nowNeg hb]; rfl

theorem tuple_nil : I.tuple = [] := by
  obtain ⟨w, -, hw⟩ := hI.tuple
  rw [hw]
  have : goalArity q0 = 0 := rfl
  exact List.ofFn_eq_nil_iff.mpr this

omit hI in
theorem two_le_count [Nonempty A] : 2 ≤ tmCount q0 (hardI.Map A) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  unfold tmCount
  rw [show (2 ≤ Nat.card {t : hardI.Map A // Rel1 (q := q0) .tm t}) ↔
    1 < Nat.card {t : hardI.Map A // Rel1 (q := q0) .tm t} from Iff.rfl,
    Finite.one_lt_card_iff_nontrivial]
  refine ⟨⟨⟨mkM 2 a, (m_tm _).mpr (Or.inl rfl)⟩, ⟨mkM 3 a, (m_tm _).mpr (Or.inr rfl)⟩, ?_⟩⟩
  intro h
  have := congrArg (fun x => x.1.1) h
  simp [mkM] at this

/-- The atoms of the database. -/
theorem holds_char {ℓ : ℤ} {g : GroundAtom} (h : I.db.Holds ℓ g) :
    (g.rel = rT → ∃ a : A, SGTarget a ∧ g = ⟨rT, [nm a]⟩) ∧
      (g.rel = rE → ∃ a b : A, SGEdge a b ∧ g = ⟨rE, [nm a, nm b]⟩) ∧
      (g.rel = rS → ∃ a : A, SGSource a ∧ g = ⟨rS, [nm a]⟩) := by
  have hW := wf_of (map_wf (A := A))
  obtain ⟨j, -, -, hat⟩ := (holds_iff hW hI).mp h
  obtain ⟨r, x, hx, -, -, rfl⟩ := (atomAt_iff hW hI).mp hat
  rw [m_atom] at hx
  obtain ⟨-, hobj, hbody⟩ := hx
  have hob : ∀ i : Fin (edbArity q0 r), x i.succ = ob ((x i.succ).2 0) := fun i =>
    map_ext (hobj i) rfl
  refine ⟨fun hr => ?_, fun hr => ?_, fun hr => ?_⟩
  · simp only at hr
    simp only [atomBody, dif_pos hr] at hbody
    rw [Formula.realize_rel₁, DescriptiveComplexity.relMap_sumInl] at hbody
    refine ⟨_, hbody, ?_⟩
    simp only [GroundAtom.mk.injEq, hr, true_and]
    apply List.ext_getElem
    · simp [arity_of hr, rT]
    · intro n h1 h2
      simp only [List.length_ofFn, arity_of hr, rT] at h1
      have : n = 0 := by omega
      subst this
      simp only [List.getElem_ofFn, List.getElem_cons_zero]
      rw [hob]
      rfl
  · simp only at hr
    have hnT : ¬ (edbList q0)[r] = rT := by rw [hr]; decide
    simp only [atomBody, dif_neg hnT, dif_pos hr] at hbody
    rw [Formula.realize_rel₂, DescriptiveComplexity.relMap_sumInl] at hbody
    refine ⟨_, _, hbody, ?_⟩
    simp only [GroundAtom.mk.injEq, hr, true_and]
    apply List.ext_getElem
    · simp [arity_of hr, rE]
    · intro n h1 h2
      simp only [List.length_ofFn, arity_of hr, rE] at h1
      simp only [List.getElem_ofFn]
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
      · simp only [List.getElem_cons_zero]; rw [hob]; rfl
      · simp only [List.getElem_cons_succ, List.getElem_cons_zero]; rw [hob]; rfl
  · simp only at hr
    have hnT : ¬ (edbList q0)[r] = rT := by rw [hr]; decide
    have hnE : ¬ (edbList q0)[r] = rE := by rw [hr]; decide
    simp only [atomBody, dif_neg hnT, dif_neg hnE, dif_pos hr] at hbody
    rw [Formula.realize_rel₁, DescriptiveComplexity.relMap_sumInl] at hbody
    refine ⟨_, hbody, ?_⟩
    simp only [GroundAtom.mk.injEq, hr, true_and]
    apply List.ext_getElem
    · simp [arity_of hr, rS]
    · intro n h1 h2
      simp only [List.length_ofFn, arity_of hr, rS] at h1
      have : n = 0 := by omega
      subst this
      simp only [List.getElem_ofFn, List.getElem_cons_zero]
      rw [hob]
      rfl

end Sem

end Proof

namespace Proof

open Spec Problem FirstOrder Language Structure DescriptiveComplexity Relation

set_option autoImplicit false

section Sem2

variable {A : Type} [Language.stGraph.Structure A] [LinearOrder A] [Finite A]
variable {I : Instance} (hI : Presents q0 (hardI.Map A) I)
include hI

theorem mem_edb_q0 {R : RelSym} (h : R ∈ [rT, rE, rS]) :
    ∃ r : Fin (edbList q0).length, (edbList q0)[r] = R := by
  rw [← edbList_q0] at h
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem h
  exact ⟨⟨i, hi⟩, he⟩

theorem holds_at0 [Nonempty A] {R : RelSym} (hR : R ∈ [rT, rE, rS])
    (P : ∀ r : Fin (edbList q0).length, (Fin (edbArity q0 r) → hardI.Map A) → Prop)
    (o : ∀ r : Fin (edbList q0).length, Fin (edbArity q0 r) → hardI.Map A)
    (ho : ∀ r i, Rel1 (q := q0) .obj (o r i))
    (hP : ∀ r t, (edbList q0)[r] = R → Rel1 (q := q0) .tm t → P r (o r) →
      RelMap (L := L q0) (Rel.atom r) (Fin.cons t (o r)))
    (hPr : ∀ r, (edbList q0)[r] = R → P r (o r)) :
    ∃ r : Fin (edbList q0).length, (edbList q0)[r] = R ∧
      I.db.Holds 0 ⟨R, List.ofFn fun i => name (q := q0) (o r i)⟩ := by
  have hW := wf_of (map_wf (A := A))
  obtain ⟨r, hr⟩ := mem_edb_q0 hI hR
  obtain ⟨t, ht, ht0⟩ := hW.tmOrd.exists_rk (i := 0) (by
    have := two_le_count (A := A); change 0 < tmCount q0 _; omega)
  refine ⟨r, hr, ?_⟩
  have := (holds_atom_iff hW hI ht (ho r)).mpr (hP r t hr ht (hPr r hr))
  rw [start_zero hI, show tmIndex q0 (hardI.Map A) t = 0 from ht0, hr] at this
  simpa using this

theorem holds_T [Nonempty A] {a : A} (ha : SGTarget a) : I.db.Holds 0 ⟨rT, [nm a]⟩ := by
  obtain ⟨r, hr, h⟩ := holds_at0 hI (R := rT) (by simp)
    (fun r o => True) (fun r _ => ob a) (fun r i => (m_obj _).mpr rfl)
    (fun r t hr ht _ => by
      rw [m_atom]
      refine ⟨(m_tm _).mp ht, fun i => rfl, ?_⟩
      simp only [atomBody, dif_pos hr]
      rw [Formula.realize_rel₁, DescriptiveComplexity.relMap_sumInl]
      exact ha) (fun _ _ => trivial)
  convert h using 2
  apply List.ext_getElem
  · simp [arity_of hr, rT]
  · intro n h1 h2
    simp only [List.length_cons, List.length_nil] at h1
    have : n = 0 := by omega
    subst this
    simp [nm]

theorem holds_S [Nonempty A] {a : A} (ha : SGSource a) : I.db.Holds 0 ⟨rS, [nm a]⟩ := by
  obtain ⟨r, hr, h⟩ := holds_at0 hI (R := rS) (by simp)
    (fun r o => True) (fun r _ => ob a) (fun r i => (m_obj _).mpr rfl)
    (fun r t hr ht _ => by
      rw [m_atom]
      refine ⟨(m_tm _).mp ht, fun i => rfl, ?_⟩
      have hnT : ¬ (edbList q0)[r] = rT := by rw [hr]; decide
      have hnE : ¬ (edbList q0)[r] = rE := by rw [hr]; decide
      simp only [atomBody, dif_neg hnT, dif_neg hnE, dif_pos hr]
      rw [Formula.realize_rel₁, DescriptiveComplexity.relMap_sumInl]
      exact ha) (fun _ _ => trivial)
  convert h using 2
  apply List.ext_getElem
  · simp [arity_of hr, rS]
  · intro n h1 h2
    simp only [List.length_cons, List.length_nil] at h1
    have : n = 0 := by omega
    subst this
    simp [nm]

theorem holds_E [Nonempty A] {a b : A} (hab : SGEdge a b) :
    I.db.Holds 0 ⟨rE, [nm a, nm b]⟩ := by
  obtain ⟨r, hr, h⟩ := holds_at0 hI (R := rE) (by simp)
    (fun r o => True) (fun r i => if (i : ℕ) = 0 then ob a else ob b)
    (fun r i => by split_ifs <;> exact (m_obj _).mpr rfl)
    (fun r t hr ht _ => by
      rw [m_atom]
      refine ⟨(m_tm _).mp ht, fun i => by simp only [Fin.cons_succ]; split_ifs <;> rfl, ?_⟩
      have hnT : ¬ (edbList q0)[r] = rT := by rw [hr]; decide
      simp only [atomBody, dif_neg hnT, dif_pos hr]
      rw [Formula.realize_rel₂, DescriptiveComplexity.relMap_sumInl]
      have e1 : (⟨1, by rw [arity_of hr]; decide⟩ : Fin (edbArity q0 r + 1)) =
          Fin.succ ⟨0, by rw [arity_of hr]; decide⟩ := rfl
      have e2 : (⟨2, by rw [arity_of hr]; decide⟩ : Fin (edbArity q0 r + 1)) =
          Fin.succ ⟨1, by rw [arity_of hr]; decide⟩ := rfl
      simp only [Term.realize_var, e1, e2, Fin.cons_succ]
      simp only [ob, mkM]; exact hab) (fun _ _ => trivial)
  convert h using 2
  apply List.ext_getElem
  · simp [arity_of hr, rE]
  · intro n h1 h2
    simp only [List.length_cons, List.length_nil] at h1
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · simp [nm]
    · simp [nm]

end Sem2

end Proof

namespace Proof

open Spec Problem FirstOrder Language Structure DescriptiveComplexity Relation

set_option autoImplicit false

theorem isEDB_rT : IsEDB prog0 rT := by unfold IsEDB; decide
theorem isEDB_rE : IsEDB prog0 rE := by unfold IsEDB; decide
theorem isEDB_rS : IsEDB prog0 rS := by unfold IsEDB; decide
theorem isIDB_rP : IsIDB prog0 rP := by decide
theorem not_isEDB_rP : ¬ IsEDB prog0 rP := fun h => h.2 isIDB_rP
theorem not_isEDB_rG : ¬ IsEDB prog0 rG := fun h => h.2 (by decide)

section Sem3

variable {A : Type} [Language.stGraph.Structure A] [LinearOrder A] [Finite A] [Nonempty A]
variable {I : Instance} (hI : Presents q0 (hardI.Map A) I)
include hI

omit [Nonempty A] in
theorem dom_of_holds {ℓ : ℤ} {g : GroundAtom} (h : I.db.Holds ℓ g) {d : ℕ} (hd : d ∈ g.args) :
    I.db.InDomain d := by
  obtain ⟨i, S, hS, -, hg⟩ := h
  exact ⟨S, List.mem_of_getElem? hS, g, hg, hd⟩

theorem entails_of_reach (h : Reachable A) : Entails prog0 I.db 0 ⟨rG, []⟩ := by
  obtain ⟨s, t, hs, ht, hst⟩ := h
  intro E hE
  have hEDB := hE.1.2.2
  have hsat := hE.2
  have hT := holds_T hI ht
  have hP : ∀ a, ReflTransGen SGEdge a t → E 0 ⟨rP, [nm a]⟩ := by
    intro a ha
    induction ha using ReflTransGen.head_induction_on with
    | refl =>
      have := hsat rule1 (by simp [prog0]) 0 (fun _ => nm t)
        (by intro x hx; exact dom_of_holds hI hT (by simp))
        (by intro b hb x hx; exact dom_of_holds hI hT (by simp))
        (by
          intro b hb
          simp only [rule1, List.mem_singleton] at hb
          subst hb
          exact (hEDB _ _ isEDB_rT).mpr hT)
      simpa [rule1, Atom.ground] using this
    | @head a' c hac hct ih =>
      have hE' := holds_E hI hac
      let ν : ℕ → ℕ := fun x => if x = 0 then nm a' else nm c
      have := hsat rule2 (by simp [prog0]) 0 ν
        (by intro x hx; simp [rule2] at hx; subst hx; exact dom_of_holds hI hE' (by simp [ν]))
        (by
          intro b hb x hx
          simp only [rule2, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · simp [tat] at hx
            rcases hx with rfl | rfl
            · exact dom_of_holds hI hE' (by simp [ν])
            · exact dom_of_holds hI hE' (by simp [ν])
          · simp [tat] at hx; subst hx; exact dom_of_holds hI hE' (by simp [ν]))
        (by
          intro b hb
          simp only [rule2, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · exact (hEDB _ _ isEDB_rE).mpr (by simpa [tat, Atom.ground, ν] using hE')
          · simpa [tat, Atom.ground, evalOps, ν] using ih)
      simpa [rule2, Atom.ground, ν] using this
  have hS := holds_S hI hs
  have := hsat rule3 (by simp [prog0]) 0 (fun _ => nm s)
    (by intro x hx; simp [rule3] at hx)
    (by
      intro b hb x hx
      simp only [rule3, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> exact dom_of_holds hI hS (by simp))
    (by
      intro b hb
      simp only [rule3, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact (hEDB _ _ isEDB_rS).mpr (by simpa [tat, Atom.ground] using hS)
      · simpa [tat, Atom.ground, evalOps] using hP s hst)
  simpa [rule3, Atom.ground] using this

theorem reach_of_entails (h : Entails prog0 I.db 0 ⟨rG, []⟩) : Reachable A := by
  by_contra hnr
  have hW := wf_of (map_wf (A := A))
  let E : Interp := fun ℓ g => (IsEDB prog0 g.rel ∧ I.db.Holds ℓ g) ∨
    ∃ a : A, (∃ t, SGTarget t ∧ ReflTransGen SGEdge a t) ∧ g = ⟨rP, [nm a]⟩
  have hdomP : ∀ a : A, (∃ t, SGTarget t ∧ ReflTransGen SGEdge a t) → I.db.InDomain (nm a) := by
    rintro a ⟨t, ht, hat⟩
    rcases hat.cases_head with rfl | ⟨c, hac, -⟩
    · exact dom_of_holds hI (holds_T hI ht) (by simp)
    · exact dom_of_holds hI (holds_E hI hac) (by simp)
  have hmodel : IsModel prog0 I.db E := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rintro ℓ g (⟨he, hh⟩ | ⟨a, -, rfl⟩)
      · obtain ⟨S, hS, hg⟩ := holds_mem hh
        exact ⟨Or.inl he, (overEDB_atoms hI hW S hS g hg).2⟩
      · exact ⟨Or.inr isIDB_rP, rfl⟩
    · rintro ℓ g (⟨-, hh⟩ | ⟨a, ha, rfl⟩) d hd
      · exact dom_of_holds hI hh hd
      · simp only [List.mem_singleton] at hd
        subst hd
        exact hdomP a ha
    · intro ℓ g he
      constructor
      · rintro (⟨-, hh⟩ | ⟨a, -, rfl⟩)
        · exact hh
        · exact absurd he not_isEDB_rP
      · exact fun hh => Or.inl ⟨he, hh⟩
    · intro r hr
      simp only [prog0, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · intro ℓ ν _ _ hbody
        have h1 := hbody (tat rT [0]) (by simp [rule1])
        simp only [tat, evalOps, Atom.ground, List.map] at h1
        rcases h1 with ⟨-, hh⟩ | ⟨a, -, he⟩
        · obtain ⟨a, ha, he⟩ := (holds_char hI hh).1 rfl
          simp only [GroundAtom.mk.injEq, List.cons.injEq, and_true, true_and] at he
          refine Or.inr ⟨a, ⟨a, ha, ReflTransGen.refl⟩, ?_⟩
          simp [rule1, Atom.ground, he]
        · simp [rT, rP] at he
      · intro ℓ ν _ _ hbody
        have h1 := hbody (tat rE [0, 1]) (by simp [rule2])
        have h2 := hbody (tat rP [1]) (by simp [rule2])
        simp only [tat, evalOps, Atom.ground, List.map] at h1 h2
        rcases h1 with ⟨-, hh⟩ | ⟨a, -, he⟩
        · obtain ⟨a, b, hab, he⟩ := (holds_char hI hh).2.1 rfl
          simp only [GroundAtom.mk.injEq, List.cons.injEq, and_true, true_and] at he
          rcases h2 with ⟨hne, -⟩ | ⟨c, ⟨t, ht, hct⟩, he'⟩
          · exact absurd hne not_isEDB_rP
          · simp only [GroundAtom.mk.injEq, List.cons.injEq, and_true, true_and] at he'
            have hbc : b = c := nm_inj (he.2.symm.trans he')
            subst hbc
            refine Or.inr ⟨a, ⟨t, ht, ReflTransGen.head hab hct⟩, ?_⟩
            simp [rule2, Atom.ground, he.1]
        · simp [rE, rP] at he
      · intro ℓ ν _ _ hbody
        have h1 := hbody (tat rS [0]) (by simp [rule3])
        have h2 := hbody (tat rP [0]) (by simp [rule3])
        simp only [tat, evalOps, Atom.ground, List.map] at h1 h2
        exfalso
        rcases h1 with ⟨-, hh⟩ | ⟨a, -, he⟩
        · obtain ⟨s, hs, he⟩ := (holds_char hI hh).2.2 rfl
          simp only [GroundAtom.mk.injEq, List.cons.injEq, and_true, true_and] at he
          rcases h2 with ⟨hne, -⟩ | ⟨c, ⟨t, ht, hct⟩, he'⟩
          · exact not_isEDB_rP hne
          · simp only [GroundAtom.mk.injEq, List.cons.injEq, and_true, true_and] at he'
            have hsc : s = c := nm_inj (he.symm.trans he')
            subst hsc
            exact hnr ⟨s, t, hs, ht, hct⟩
        · simp [rS, rP] at he
  rcases h E hmodel with ⟨he, -⟩ | ⟨a, -, he⟩
  · exact not_isEDB_rG he
  · simp [rG, rP] at he

end Sem3

/-! ## The reduction -/

theorem reduction_correct (A : Type) [Language.stGraph.Structure A] [LinearOrder A] [Finite A]
    [Nonempty A] : REACH A ↔ (wellFormed q0 ⊓ problem q0) (hardI.Map A) := by
  have hW := wf_of (map_wf (A := A))
  constructor
  · intro hr
    obtain ⟨I, hI⟩ := presents_exists (q := q0) (A := hardI.Map A)
    have hlen : 2 ≤ I.db.slices.length := by rw [← tmCount_eq hW hI]; exact two_le_count
    refine ⟨map_wf, fun x => m_junk x, I, hI, ⟨hlen, overEDB_atoms hI hW⟩, ?_, ?_, ?_, ?_⟩
    · rw [tuple_nil hI]; rfl
    · rw [tuple_nil hI]; simp
    · show I.db.start ≤ I.time ∧ I.time < I.db.start + I.db.slices.length
      rw [start_zero hI, time_zero hI]; constructor <;> omega
    · rw [time_zero hI, tuple_nil hI]
      exact entails_of_reach hI hr
  · rintro ⟨-, -, I, hI, hy⟩
    have := hy.2.2.2.2
    rw [time_zero hI, tuple_nil hI] at this
    exact reach_of_entails hI this

/-- **REACH reduces to answering the query `q0`.** -/
noncomputable def reachRed : REACH ≤ᶠᵒ[≤] (wellFormed q0 ⊓ problem q0) where
  Tag := Fin 4
  dim := 1
  toInterpretation := hardI
  correct := fun A _ _ _ _ => reduction_correct A

/-- **NL-hardness.** -/
theorem hard_NL : NL.Hard (wellFormed q0 ⊓ problem q0) :=
  NL.hard_of_orderedReduction reachRed reach_NL_hard

end Proof
