import Proof.Holds
import Proof.KromDef

/-!
# Non-derivability for a linear program, as an SO-Krom program

For a linear program, non-derivability of `R(x̄)` from a set of facts `S` is witnessed by a
set `U` of intensional facts closed under the rules (each rule having at most one distinct
intensional body atom, closure is a 2-clause) that does not contain `R(x̄)`. The set `S` is
given by first-order formulas `μ` depending on parameters `z̄`, and the claim is made for all
parameters satisfying a guard `γ`.
-/

open Problem Spec Spec.Gen FirstOrder Language Structure DescriptiveComplexity

namespace WhyMin

/-- Finite conjunction of formulas. -/
def fInf {L' : Language} {γ : Type} : List (L'.Formula γ) → L'.Formula γ
  | [] => ⊤
  | φ :: l => φ ⊓ fInf l

theorem realize_fInf {L' : Language} {γ M : Type} [L'.Structure M] {v : γ → M}
    (l : List (L'.Formula γ)) : (fInf l).Realize v ↔ ∀ φ ∈ l, φ.Realize v := by
  induction l with
  | nil => simp [fInf]
  | cons φ l ih => simp [fInf, Formula.realize_inf, ih]

theorem ofFn_getD {A : Type} (h : Var → A) {l : List ℕ} {n : ℕ} (hl : l.length = n) :
    List.ofFn (fun i : Fin n => h (l.getD i 0)) = l.map h := by
  subst hl
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem _ _ (by simpa using h1)]

variable (q : Param)

/-- `idb(Σ)` as a finite set. -/
def idbF : Finset Pred := q.program.image fun σ => σ.head.pred

theorem mem_idbF {P : Pred} : P ∈ idbF q ↔ P ∈ idb q.program := by
  simp [idbF, idb]

theorem not_idb_of_edb {P : Pred} (h : P ∈ edb q.program) : P ∉ idbF q := by
  rw [mem_idbF]
  exact h.2

/-- The intensional predicates. -/
abbrev IdbT : Type := {P // P ∈ idbF q}

/-- The extensional predicates. -/
abbrev EdbT : Type := {P // P ∈ edbFinset q}

/-- The parameters of the claim: kinds `J`, with arities `a`, a guard `γ` on the parameters
and a formula `μ` defining the set of facts. -/
structure PSpec where
  /-- The kinds of parameters. -/
  J : Type
  [fin : Fintype J]
  /-- The number of parameters of each kind. -/
  a : J → ℕ
  /-- The guard on the parameters. -/
  γ : ∀ j, ((L q).sum Language.order).Formula (Fin (a j))
  /-- The facts over `P` in the set: arguments on the left, parameters on the right. -/
  μ : ∀ j (P : EdbT q), ((L q).sum Language.order).Formula (Fin P.1.arity ⊕ Fin (a j))

attribute [instance] PSpec.fin

variable {q} (ps : PSpec q)

/-- The block: one relation per intensional predicate and kind of parameters. -/
abbrev block : SOBlock where
  ι := IdbT q × ps.J
  arity p := p.1.1.arity + ps.a p.2

/-- The variables of a rule. -/
def allVars (σ : Rule) : List ℕ := σ.head.args ++ (σ.body.map Atom.args).flatten

variable (q) in
/-- A strict bound on the variables of the rules. -/
def V : ℕ := q.program.sup (fun σ => (allVars σ).sum) + 1

/-- A bound on the numbers of parameters. -/
def Kp : ℕ := Finset.univ.sup ps.a

/-- The number of first-order variables of the program. -/
def kk : ℕ := V q + Kp ps + q.answer.arity

theorem a_le (j : ps.J) : ps.a j ≤ Kp ps := Finset.le_sup (f := ps.a) (Finset.mem_univ j)

/-- The first-order variable holding the rule variable `x`. -/
def vx (x : ℕ) : Fin (kk ps) := ⟨min x (V q - 1), by unfold kk V; omega⟩

/-- The first-order variable holding the `i`-th parameter. -/
def par (j : ps.J) (i : Fin (ps.a j)) : Fin (kk ps) :=
  ⟨V q + i, by have := a_le ps j; have := i.2; unfold kk; omega⟩

/-- The first-order variable holding the `i`-th constant of the answer tuple. -/
def ans (i : Fin q.answer.arity) : Fin (kk ps) := ⟨V q + Kp ps + i, by unfold kk; omega⟩

/-- The guard of a body atom: if extensional, it belongs to the set of facts. -/
noncomputable def atomGuard (j : ps.J) (b : Atom Var) :
    ((L q).sum Language.order).Formula (Fin (kk ps)) :=
  if hb : b.pred ∈ edbFinset q then
    (ps.μ j ⟨b.pred, hb⟩).relabel
      (Sum.elim (fun i : Fin b.pred.arity => vx ps (b.args.getD i 0)) (par ps j))
  else ⊤

/-- The second-order atom `U(b, z̄)`. -/
def uAtom (b : Atom Var) (hb : b.pred ∈ idbF q) (j : ps.J) : SOAtom (block ps) (kk ps) :=
  ⟨(⟨b.pred, hb⟩, j), Fin.addCases (motive := fun _ => Fin (kk ps))
    (fun i => vx ps (b.args.getD i 0)) (par ps j)⟩

/-- The intensional body atom of a rule, if any. -/
def idbAtom (q : Param) (σ : Rule) : Option (Atom Var) := σ.body.find? fun b => decide (b.pred ∈ idbF q)

/-- The clause of a rule: closure of `U` under the rule. -/
noncomputable def ruleClause (σ : Rule) (j : ps.J) :
    KromClause ((L q).sum Language.order) (block ps) (kk ps) where
  guard := fInf (σ.body.map (atomGuard ps j))
  lit₁ := (idbAtom q σ).bind fun b =>
    if hb : b.pred ∈ idbF q then some ⟨uAtom ps b hb j, false⟩ else none
  lit₂ := if hh : σ.head.pred ∈ idbF q then some ⟨uAtom ps σ.head hh j, true⟩ else none

theorem answer_mem_idbF : q.answer ∈ idbF q := (mem_idbF q).mpr q.answer_idb

/-- The `tup i` atom. -/
noncomputable def tupF (i : Fin q.answer.arity) : ((L q).sum Language.order).Formula (Fin (kk ps)) :=
  Relations.formula₁ (Sum.inl (Rel.tup i) : ((L q).sum Language.order).Relations 1)
    (Term.var (ans ps i))

/-- The goal clause: the answer is not in `U`. -/
noncomputable def goalClause (j : ps.J) :
    KromClause ((L q).sum Language.order) (block ps) (kk ps) where
  guard := (ps.γ j).relabel (par ps j) ⊓ fInf ((List.finRange q.answer.arity).map (tupF ps))
  lit₁ := some ⟨⟨(⟨q.answer, answer_mem_idbF⟩, j),
    Fin.addCases (motive := fun _ => Fin (kk ps)) (ans ps) (par ps j)⟩, false⟩
  lit₂ := none

/-- The program. -/
noncomputable def program : KromProgram ((L q).sum Language.order) (block ps) (kk ps) :=
  (q.program.toList.flatMap fun σ => (Finset.univ : Finset ps.J).toList.map (ruleClause ps σ)) ++
    (Finset.univ : Finset ps.J).toList.map (goalClause ps)

/-! ### Semantics -/

variable {A : Type} [(L q).Structure A] [LinearOrder A]

/-- The set of facts defined by `μ` for the parameters `z̄`. -/
def Sset (j : ps.J) (z : Fin (ps.a j) → A) : Set (Atom A) :=
  {f | ∃ (P : EdbT q) (y : Fin P.1.arity → A), f = ⟨P.1, List.ofFn y⟩ ∧
    (ps.μ j P).Realize (Sum.elim y z)}

theorem vx_of_lt {x : ℕ} (hx : x < V q) : (vx ps x : ℕ) = x := by
  simp only [vx]
  omega

theorem var_lt {σ : Rule} (hσ : σ ∈ q.program) {x : ℕ} (hx : x ∈ allVars σ) : x < V q := by
  have h1 : x ≤ (allVars σ).sum := List.le_sum_of_mem hx
  have h2 : (allVars σ).sum ≤ q.program.sup (fun σ => (allVars σ).sum) :=
    Finset.le_sup (f := fun σ => (allVars σ).sum) hσ
  unfold V
  omega

theorem mem_allVars_head {σ : Rule} {x : ℕ} (hx : x ∈ σ.head.args) : x ∈ allVars σ :=
  List.mem_append_left _ hx

theorem mem_allVars_body {σ : Rule} {b : Atom Var} (hb : b ∈ σ.body) {x : ℕ} (hx : x ∈ b.args) :
    x ∈ allVars σ :=
  List.mem_append_right _ (List.mem_flatten.mpr ⟨b.args, List.mem_map_of_mem hb, hx⟩)

theorem realize_atomGuard {j : ps.J} {b : Atom Var} (hb : b.pred ∈ edbFinset q)
    (hl : b.args.length = b.pred.arity) (v : Fin (kk ps) → A) :
    (atomGuard ps j b).Realize v ↔ sub (v ∘ vx ps) b ∈ Sset ps j (v ∘ par ps j) := by
  unfold atomGuard
  rw [dif_pos hb, Formula.realize_relabel]
  constructor
  · intro h
    refine ⟨⟨b.pred, hb⟩, fun i : Fin b.pred.arity => v (vx ps (b.args.getD i 0)), ?_, ?_⟩
    · simp only [sub, Atom.mk.injEq, true_and]
      exact (ofFn_getD (v ∘ vx ps) hl).symm
    · convert h using 2
      funext i
      cases i <;> rfl
  · rintro ⟨⟨P, hP⟩, y, he, hμ⟩
    simp only [sub, Atom.mk.injEq] at he
    obtain ⟨rfl, hy⟩ := he
    have hy' : y = fun i : Fin b.pred.arity => v (vx ps (b.args.getD i 0)) := by
      funext i
      have h1 := congrArg (fun l => l[(i : ℕ)]?) hy
      simp only [List.getElem?_map, List.getElem?_ofFn] at h1
      have hi : (i : ℕ) < b.args.length := by rw [hl]; exact i.2
      rw [List.getElem?_eq_getElem hi] at h1
      simp only [Option.map_some, Option.some.injEq] at h1
      rw [List.getD_eq_getElem _ _ hi]
      simpa [List.ofFnNthVal, i.2] using h1.symm
    subst hy'
    convert hμ using 2
    funext i
    cases i <;> rfl

theorem uAtom_holds (b : Atom Var) (hb : b.pred ∈ idbF q) (j : ps.J)
    (ρ : (block ps).Assignment A) (v : Fin (kk ps) → A) :
    (uAtom ps b hb j).Holds ρ v ↔ ρ (⟨b.pred, hb⟩, j) fun i => v (Fin.addCases
      (motive := fun _ => Fin (kk ps)) (fun i => vx ps (b.args.getD i 0)) (par ps j) i) :=
  Iff.rfl

/-- A valuation extending an assignment of the rule variables, the parameters and the
answer tuple. -/
noncomputable def mkV [Nonempty A] (j : ps.J) (h : Var → A) (z : Fin (ps.a j) → A)
    (x : Fin q.answer.arity → A) : Fin (kk ps) → A := fun n =>
  if hv : n.1 < V q then h n.1
  else if hn : n.1 < V q + ps.a j then z ⟨n.1 - V q, by omega⟩
  else if hn' : V q + Kp ps ≤ n.1 then x ⟨n.1 - V q - Kp ps, by have := n.2; unfold kk at this; omega⟩
  else Classical.arbitrary A

theorem mkV_vx [Nonempty A] (j : ps.J) (h : Var → A) (z : Fin (ps.a j) → A)
    (x : Fin q.answer.arity → A) {y : ℕ} (hy : y < V q) : mkV ps j h z x (vx ps y) = h y := by
  unfold mkV
  rw [dif_pos (by rw [vx_of_lt ps hy]; exact hy), vx_of_lt ps hy]

theorem mkV_par [Nonempty A] (j : ps.J) (h : Var → A) (z : Fin (ps.a j) → A)
    (x : Fin q.answer.arity → A) (i : Fin (ps.a j)) : mkV ps j h z x (par ps j i) = z i := by
  unfold mkV par
  simp only
  rw [dif_neg (by omega), dif_pos (by omega)]
  congr 1
  ext
  simp only
  omega

theorem mkV_ans [Nonempty A] (j : ps.J) (h : Var → A) (z : Fin (ps.a j) → A)
    (x : Fin q.answer.arity → A) (i : Fin q.answer.arity) : mkV ps j h z x (ans ps i) = x i := by
  have := a_le ps j
  unfold mkV ans
  simp only
  rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
  congr 1
  ext
  simp only
  omega

theorem mem_program {c : KromClause ((L q).sum Language.order) (block ps) (kk ps)} :
    c ∈ program ps ↔ (∃ σ ∈ q.program, ∃ j, c = ruleClause ps σ j) ∨ ∃ j, c = goalClause ps j := by
  simp only [program, List.mem_append, List.mem_flatMap, Finset.mem_toList, List.mem_map,
    Finset.mem_univ, true_and]
  constructor
  · rintro (⟨σ, hσ, j, rfl⟩ | ⟨j, rfl⟩)
    · exact Or.inl ⟨σ, hσ, j, rfl⟩
    · exact Or.inr ⟨j, rfl⟩
  · rintro (⟨σ, hσ, j, rfl⟩ | ⟨j, rfl⟩)
    · exact Or.inl ⟨σ, hσ, j, rfl⟩
    · exact Or.inr ⟨j, rfl⟩

theorem idbAtom_spec {σ : Rule} {b : Atom Var} (h : idbAtom q σ = some b) :
    b ∈ σ.body ∧ b.pred ∈ idbF q := by
  unfold idbAtom at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem idbAtom_none {σ : Rule} (h : idbAtom q σ = none) : ∀ b ∈ σ.body, b.pred ∉ idbF q := by
  unfold idbAtom at h
  intro b hb hb'
  have := List.find?_eq_none.mp h b hb
  simp [hb'] at this

theorem body_pred {σ : Rule} (hσ : σ ∈ q.program) {b : Atom Var} (hb : b ∈ σ.body)
    (hni : b.pred ∉ idbF q) : b.pred ∈ edbFinset q := by
  rw [mem_edbFinset]
  exact ⟨⟨σ, hσ, Or.inr ⟨b, hb, rfl⟩⟩, fun h => hni ((mem_idbF q).mpr h)⟩

theorem realize_tupF (i : Fin q.answer.arity) (v : Fin (kk ps) → A) :
    (tupF ps i).Realize v ↔ TupAt i (v (ans ps i)) := by
  unfold tupF TupAt
  have := Formula.realize_rel₁ (L := (L q).sum Language.order) (M := A) (v := v)
    (R := (Sum.inl (Rel.tup i) : ((L q).sum Language.order).Relations 1)) (t := Term.var (ans ps i))
  rw [this]
  rfl

/-- The assignment given by derivability. -/
def derAssign : (block ps).Assignment A := fun p w =>
  Der q.program (Sset ps p.2 fun i => w (Fin.natAdd _ i))
    ⟨p.1.1, List.ofFn fun i => w (Fin.castAdd _ i)⟩

/-- The SO-Krom program defines non-derivability. -/
theorem program_iff [Nonempty A] :
    (∃ ρ : (block ps).Assignment A, (program ps).Holds ρ) ↔
      ∀ (j : ps.J) (z : Fin (ps.a j) → A) (x : Fin q.answer.arity → A),
        (ps.γ j).Realize z → (∀ i, TupAt i (x i)) →
          ¬ Der q.program (Sset ps j z) ⟨q.answer, List.ofFn x⟩ := by
  have hWF := q.wellFormed
  constructor
  · rintro ⟨ρ, hρ⟩ j z x hγ htup hder
    -- every derivable intensional fact is in `U`
    have claim : ∀ f, Der q.program (Sset ps j z) f → ∀ (P : Pred) (hP : P ∈ idbF q)
        (w : Fin (P.arity + ps.a j) → A), (∀ i, w (Fin.natAdd _ i) = z i) →
        f = ⟨P, List.ofFn fun i => w (Fin.castAdd _ i)⟩ → ρ (⟨P, hP⟩, j) w := by
      intro f hf
      induction hf with
      | base hf =>
        intro P hP w _ hfe
        obtain ⟨⟨P', hP'⟩, y, he, -⟩ := hf
        rw [hfe] at he
        simp only [Atom.mk.injEq] at he
        rw [he.1] at hP
        exact absurd hP (not_idb_of_edb q ((mem_edbFinset).mp hP'))
      | @rule σ hσ h hbody ih =>
        intro P hP w hw hfe
        simp only [sub, Atom.mk.injEq] at hfe
        obtain ⟨rfl, hargs⟩ := hfe
        let v := mkV ps j h z x
        have hvx : ∀ y ∈ allVars σ, v (vx ps y) = h y := fun y hy =>
          mkV_vx ps j h z x (var_lt hσ hy)
        have hvp : v ∘ par ps j = z := funext fun i => mkV_par ps j h z x i
        have hcl := hρ v (ruleClause ps σ j) ((mem_program ps).mpr (Or.inl ⟨σ, hσ, j, rfl⟩))
        have hsubb : ∀ b ∈ σ.body, sub (v ∘ vx ps) b = sub h b := by
          intro b hb
          simp only [sub, Atom.mk.injEq, true_and]
          exact List.map_congr_left fun y hy => hvx y (mem_allVars_body hb hy)
        have hguard : (ruleClause ps σ j).guard.Realize v := by
          refine (realize_fInf _).mpr fun φ hφ => ?_
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hφ
          by_cases hbe : b.pred ∈ edbFinset q
          · rw [realize_atomGuard ps hbe ((hWF σ hσ).2.2.1 b hb), hsubb b hb, hvp]
            exact (hbody b hb).mem_of_not_idb fun hi =>
              not_idb_of_edb q (mem_edbFinset.mp hbe) ((mem_idbF q).mpr hi)
          · unfold atomGuard
            rw [dif_neg hbe]
            exact Formula.realize_top.mpr trivial
        rcases hcl hguard with h1 | h2
        · -- the intensional body atom is in `U`, by induction
          exfalso
          rw [KromLit.slotHolds_iff] at h1
          obtain ⟨l, hl, hlh⟩ := h1
          simp only [ruleClause] at hl
          cases hid : idbAtom q σ with
          | none => rw [hid] at hl; cases hl
          | some b =>
            rw [hid] at hl
            obtain ⟨hbm, hbi⟩ := idbAtom_spec hid
            simp only [Option.bind_some, dif_pos hbi, Option.mem_def, Option.some.injEq] at hl
            subst hl
            simp only [KromLit.Holds, Bool.false_eq_true, ↓reduceIte] at hlh
            refine hlh (ih b hbm b.pred hbi _ (fun i => ?_) ?_)
            · simp only [uAtom, Fin.addCases_right]
              exact congrFun hvp i
            · simp only [sub, uAtom, Atom.mk.injEq, true_and, Fin.addCases_left]
              rw [ofFn_getD (fun y => v (vx ps y)) ((hWF σ hσ).2.2.1 b hbm)]
              exact List.map_congr_left fun y hy => (hvx y (mem_allVars_body hbm hy)).symm
        · rw [KromLit.slotHolds_iff] at h2
          obtain ⟨l, hl, hlh⟩ := h2
          simp only [ruleClause] at hl
          split at hl
          · next hh =>
            simp only [Option.mem_def, Option.some.injEq] at hl
            subst hl
            simp only [KromLit.Holds, ↓reduceIte] at hlh
            rw [uAtom_holds] at hlh
            have hw' : w = fun i => v (Fin.addCases (motive := fun _ => Fin (kk ps))
                (fun i => vx ps (σ.head.args.getD i 0)) (par ps j) i) := by
              funext i
              refine Fin.addCases (fun i => ?_) (fun i => ?_) i
              · simp only [Fin.addCases_left]
                have hi : (i : ℕ) < σ.head.args.length := by
                  rw [(hWF σ hσ).2.1]; exact i.2
                have h1 := congrArg (fun l => l[(i : ℕ)]?) hargs
                simp only [List.getElem?_map, List.getElem?_ofFn, List.getElem?_eq_getElem hi,
                  Option.map_some] at h1
                rw [List.getD_eq_getElem _ _ hi,
                  hvx _ (mem_allVars_head (List.getElem_mem hi))]
                simpa [List.ofFnNthVal, i.2] using h1.symm
              · simp only [Fin.addCases_right]
                rw [hw i]
                exact (congrFun hvp i).symm
            rw [hw']
            exact hlh
          · next hn => exact absurd hP hn
    -- the goal clause
    let h0 : Var → A := fun _ => Classical.arbitrary A
    let v := mkV ps j h0 z x
    have hvp : v ∘ par ps j = z := funext fun i => mkV_par ps j h0 z x i
    have hcl := hρ v (goalClause ps j) ((mem_program ps).mpr (Or.inr ⟨j, rfl⟩))
    have hguard : (goalClause ps j).guard.Realize v := by
      refine Formula.realize_inf.mpr ⟨?_, (realize_fInf _).mpr fun φ hφ => ?_⟩
      · rw [Formula.realize_relabel, hvp]
        exact hγ
      · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hφ
        rw [realize_tupF]
        have : v (ans ps i) = x i := mkV_ans ps j h0 z x i
        rw [this]
        exact htup i
    rcases hcl hguard with h1 | h2
    · simp only [goalClause, KromLit.slotHolds, Option.elim_some, KromLit.Holds,
        Bool.false_eq_true, ↓reduceIte, SOAtom.Holds] at h1
      refine h1 (claim _ hder q.answer answer_mem_idbF _ (fun i => ?_) ?_)
      · simp only [Fin.addCases_right]
        exact congrFun hvp i
      · simp only [Fin.addCases_left, Atom.mk.injEq, true_and]
        congr 1
        funext i
        exact (mkV_ans ps j h0 z x i).symm
    · exact h2
  · intro H
    refine ⟨derAssign ps, fun v c hc => ?_⟩
    rcases (mem_program ps).mp hc with ⟨σ, hσ, j, rfl⟩ | ⟨j, rfl⟩
    · intro hguard
      have hz : (fun i => v (Fin.addCases (motive := fun _ => Fin (kk ps))
          (fun i : Fin σ.head.pred.arity => vx ps (σ.head.args.getD i 0)) (par ps j)
          (Fin.natAdd _ i))) = v ∘ par ps j := by
        funext i; simp
      by_cases h1 : KromLit.slotHolds (ruleClause ps σ j).lit₁ (derAssign ps) v
      · exact Or.inl h1
      · right
        have hh : σ.head.pred ∈ idbF q := (mem_idbF q).mpr ⟨σ, hσ, rfl⟩
        simp only [ruleClause, dif_pos hh, KromLit.slotHolds, Option.elim_some, KromLit.Holds,
          ↓reduceIte, uAtom_holds, derAssign]
        simp only [hz, Fin.addCases_left]
        rw [ofFn_getD (fun y => v (vx ps y)) (hWF σ hσ).2.1]
        refine Der.rule hσ (v ∘ vx ps) fun b hb => ?_
        by_cases hbi : b.pred ∈ idbF q
        · -- the intensional body atom
          cases hid : idbAtom q σ with
          | none => exact absurd hbi (idbAtom_none hid b hb)
          | some b₀ =>
            obtain ⟨hb₀, hb₀i⟩ := idbAtom_spec hid
            have hbb : b = b₀ := q.linear σ hσ b hb b₀ hb₀ ((mem_idbF q).mp hbi)
              ((mem_idbF q).mp hb₀i)
            subst hbb
            simp only [ruleClause, hid, Option.bind_some, dif_pos hbi, KromLit.slotHolds,
              Option.elim_some, KromLit.Holds, Bool.false_eq_true, ↓reduceIte, uAtom_holds,
              not_not, derAssign] at h1
            have hz' : (fun i => v (Fin.addCases (motive := fun _ => Fin (kk ps))
                (fun i : Fin b.pred.arity => vx ps (b.args.getD i 0)) (par ps j)
                (Fin.natAdd _ i))) =
                v ∘ par ps j := by
              funext i; simp
            simp only [hz', Fin.addCases_left] at h1
            rw [ofFn_getD (fun y => v (vx ps y)) ((hWF σ hσ).2.2.1 b hb)] at h1
            exact h1
        · have hbe := body_pred hσ hb hbi
          have hg := (realize_fInf _).mp hguard (atomGuard ps j b) (List.mem_map_of_mem hb)
          rw [realize_atomGuard ps hbe ((hWF σ hσ).2.2.1 b hb)] at hg
          exact Der.base hg
    · intro hguard
      obtain ⟨hγ, htup⟩ := Formula.realize_inf.mp hguard
      rw [Formula.realize_relabel] at hγ
      left
      simp only [goalClause, KromLit.slotHolds, Option.elim_some, KromLit.Holds,
        Bool.false_eq_true, ↓reduceIte, SOAtom.Holds, derAssign]
      have hz : (fun i => v (Fin.addCases (motive := fun _ => Fin (kk ps))
          (ans ps) (par ps j) (Fin.natAdd _ i))) = v ∘ par ps j := by
        funext i; simp
      simp only [hz, Fin.addCases_left]
      refine H j _ (fun i => v (ans ps i)) hγ (fun i => ?_)
      have := (realize_fInf _).mp htup (tupF ps i)
        (List.mem_map_of_mem (List.mem_finRange i))
      rwa [realize_tupF] at this

end WhyMin
