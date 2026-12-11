import Spec
import DescriptiveComplexity.Problems.SetFamily

/-!
# `MA^PJ_bound` is NP-hard for a schema with a unary and a binary symbol

The hardness half of Theorem 4.6, item 1, following the reduction of the paper
(proof of Theorem 4.6, from minimum set cover): for the schema `Σ = {P/1, F/2}`
and a set system with elements `u₁, …, uₙ` and sets `s₁, …, sₘ`, the query is

  `ans(x₁, …, xₙ) :- F(y₁, x₁), …, F(yₙ, xₙ), P(y₁), …, P(yₙ)`,

the database is `{F(sⱼ, uᵢ) | uᵢ ∈ sⱼ}`, the tuple is `u₁, …, uₙ`, and the bound is
the threshold `k` of the cover. A set cover of size `k` gives the repair inserting
`P(sⱼ)` for the chosen sets; conversely (Claim 4.7 of the paper) every inserted
fact of a repair can be traded for at most one set of a cover.

The reduction is a first-order interpretation with two tags: the tag `x` carries
the element `uᵢ` both as the head variable `xᵢ` and as the constant `uᵢ` (and the
set `sⱼ` as a constant), the tag `y` carries the variable `yᵢ`. The paper assumes
that the sets cover the ground set; when some element lies in no set, the set
system has no cover at all, and the interpretation marks every element with
`err`, so that the image is not well-formed.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

open Spec Problem

/-- The schema `Σ = {P/1, F/2}`. -/
def q0 : Param := ⟨[1, 2], by simp, by simp⟩

/-- The unary symbol `P`. -/
def P0 : Fin q0.arities.length := ⟨0, by decide⟩
/-- The binary symbol `F`. -/
def F1 : Fin q0.arities.length := ⟨1, by decide⟩
/-- The position of `P`. -/
def i0P : Fin (arity q0 P0) := ⟨0, by decide⟩
/-- The first position of `F`. -/
def i0F : Fin (arity q0 F1) := ⟨0, by decide⟩
/-- The second position of `F`. -/
def i1F : Fin (arity q0 F1) := ⟨1, by decide⟩

@[simp] theorem val_i0P : (i0P : ℕ) = 0 := rfl
@[simp] theorem val_i0F : (i0F : ℕ) = 0 := rfl
@[simp] theorem val_i1F : (i1F : ℕ) = 1 := rfl

theorem ofFn_P {β : Type} (f : Fin (arity q0 P0) → β) : List.ofFn f = [f i0P] := rfl
theorem ofFn_F {β : Type} (f : Fin (arity q0 F1) → β) : List.ofFn f = [f i0F, f i1F] := rfl

theorem R_cases (R : Fin q0.arities.length) : R = P0 ∨ R = F1 := by
  obtain ⟨r, hr⟩ := R
  have : r < 2 := hr
  interval_cases r
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem fin_P (i : Fin (arity q0 P0)) : i = i0P := Fin.ext (Nat.lt_one_iff.mp i.2)

theorem fin_F (i : Fin (arity q0 F1)) : i = i0F ∨ i = i1F := by
  obtain ⟨r, hr⟩ := i
  have : r < 2 := hr
  interval_cases r
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The two tags of the interpretation. -/
inductive HTag
  /-- Elements as head variables `xᵢ` and as constants. -/
  | x
  /-- The variables `yᵢ`. -/
  | y
  deriving DecidableEq

instance : Fintype HTag := ⟨{.x, .y}, by intro t; cases t <;> simp⟩
instance : Nonempty HTag := ⟨.x⟩

/-- The source vocabulary. -/
abbrev SS := Language.setSystem

/-- The coordinate of the `i`-th argument. -/
def vv {n : ℕ} (i : Fin n) : SS.Term (Fin n × Fin 1) := Term.var (i, 0)

/-- Body atoms: `P(yᵤ)` and `F(yᵤ, xᵤ)` for each ground element `u`. -/
def atomFormula : (R : Fin q0.arities.length) → (Fin (arity q0 R) → HTag) →
    SS.Formula (Fin (arity q0 R) × Fin 1)
  | ⟨0, _⟩, t => if t ⟨0, Nat.one_pos⟩ = .y then
      ssElem.formula₁ (Term.var (⟨0, Nat.one_pos⟩, 0)) else ⊥
  | ⟨1, _⟩, t => if t ⟨0, Nat.zero_lt_two⟩ = .y ∧ t ⟨1, Nat.one_lt_two⟩ = .x then
      ssElem.formula₁ (Term.var (⟨0, Nat.zero_lt_two⟩, 0)) ⊓
        Term.equal (Term.var (⟨0, Nat.zero_lt_two⟩, 0)) (Term.var (⟨1, Nat.one_lt_two⟩, 0))
      else ⊥
  | ⟨_ + 2, h⟩, _ => absurd h (by simp [q0])

/-- Database facts: `F(s, u)` for each set `s` and element `u ∈ s`. -/
def factFormula : (R : Fin q0.arities.length) → (Fin (arity q0 R) → HTag) →
    SS.Formula (Fin (arity q0 R) × Fin 1)
  | ⟨0, _⟩, _ => ⊥
  | ⟨1, _⟩, t => if t ⟨0, Nat.zero_lt_two⟩ = .x ∧ t ⟨1, Nat.one_lt_two⟩ = .x then
      ssMem.formula₂ (Term.var (⟨1, Nat.one_lt_two⟩, 0)) (Term.var (⟨0, Nat.zero_lt_two⟩, 0)) ⊓
        ssFam.formula₁ (Term.var (⟨0, Nat.zero_lt_two⟩, 0)) else ⊥
  | ⟨_ + 2, h⟩, _ => absurd h (by simp [q0])

/-- Some ground element lies in no set of the family. -/
noncomputable def errFormula (α : Type) : SS.Formula α :=
  Formula.iExs (Fin 1) (ssElem.formula₁ (Term.var (Sum.inr 0)) ⊓
    Formula.iAlls (Fin 1) (∼ (ssFam.formula₁ (Term.var (Sum.inr 0)) ⊓
      ssMem.formula₂ (Term.var (Sum.inl (Sum.inr 0))) (Term.var (Sum.inr 0)))))

/-- The interpretation of set systems as `MA^PJ_bound` instances over `q0`. -/
noncomputable def redInterp : FOInterpretation SS (L q0) HTag 1 where
  relFormula {n} R :=
    match n, R with
    | _, .atom R => fun t => atomFormula R t
    | _, .fact R => fun t => factFormula R t
    | _, .ans => fun t => if t 0 = .x ∧ t 1 = .x then
        ssElem.formula₁ (vv 0) ⊓ Term.equal (vv 0) (vv 1) else ⊥
    | _, .bound => fun t => if t 0 = .x then ssMarked.formula₁ (vv 0) else ⊥
    | _, .err => fun _ => errFormula _

theorem relFormula_ans (t : Fin 2 → HTag) :
    redInterp.relFormula (ansSym (q := q0)) t = if t 0 = .x ∧ t 1 = .x then
      ssElem.formula₁ (vv 0) ⊓ Term.equal (vv 0) (vv 1) else ⊥ := rfl

theorem relFormula_bound (t : Fin 1 → HTag) :
    redInterp.relFormula (boundSym (q := q0)) t =
      if t 0 = .x then ssMarked.formula₁ (vv 0) else ⊥ := rfl

theorem relFormula_err (t : Fin 1 → HTag) :
    redInterp.relFormula (errSym (q := q0)) t = errFormula _ := rfl

section Characterizations

variable {A : Type} [SS.Structure A]

/-- The element of tag `t` over `u`. -/
def el (t : HTag) (u : A) : redInterp.Map A := (t, fun _ => u)

omit [SS.Structure A] in
@[simp] theorem el_fst (t : HTag) (u : A) : (el t u).1 = t := rfl

omit [SS.Structure A] in
@[simp] theorem el_snd (t : HTag) (u : A) (i : Fin 1) : (el t u).2 i = u := rfl

omit [SS.Structure A] in
theorem el_eta (m : redInterp.Map A) : el m.1 (m.2 0) = m := by
  obtain ⟨t, w⟩ := m
  refine Prod.ext rfl (funext fun i => ?_)
  rw [Subsingleton.elim i 0]
  rfl

theorem rel_atom_P (y : Fin (arity q0 P0) → redInterp.Map A) :
    RelMap (atomSym P0) y ↔ (y i0P).1 = .y ∧ SSElem ((y i0P).2 0) := by
  rw [FOInterpretation.relMap_map]
  simp only [redInterp, atomFormula, P0]
  split_ifs with h
  · simp only [Formula.realize_rel₁, Term.realize_var]
    exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · simp only [Formula.realize_bot, false_iff, not_and]
    exact fun h' => absurd h' h

theorem rel_atom_F (y : Fin (arity q0 F1) → redInterp.Map A) :
    RelMap (atomSym F1) y ↔ (y i0F).1 = .y ∧ (y i1F).1 = .x ∧ SSElem ((y i0F).2 0) ∧
      (y i0F).2 0 = (y i1F).2 0 := by
  rw [FOInterpretation.relMap_map]
  simp only [redInterp, atomFormula, F1]
  split_ifs with h
  · simp only [Formula.realize_inf, Formula.realize_rel₁, Formula.realize_equal,
      Term.realize_var]
    exact ⟨fun h' => ⟨h.1, h.2, h'⟩, fun h' => h'.2.2⟩
  · simp only [Formula.realize_bot, false_iff, not_and]
    exact fun h1 h2 => (h ⟨h1, h2⟩).elim

theorem rel_fact_P (c : Fin (arity q0 P0) → redInterp.Map A) : ¬ RelMap (factSym P0) c := by
  rw [FOInterpretation.relMap_map]
  simp only [redInterp, factFormula, P0]
  exact fun h => h

theorem rel_fact_F (c : Fin (arity q0 F1) → redInterp.Map A) :
    RelMap (factSym F1) c ↔ (c i0F).1 = .x ∧ (c i1F).1 = .x ∧
      SSMem ((c i1F).2 0) ((c i0F).2 0) ∧ SSFam ((c i0F).2 0) := by
  rw [FOInterpretation.relMap_map]
  simp only [redInterp, factFormula, F1]
  split_ifs with h
  · simp only [Formula.realize_inf, Formula.realize_rel₁, Formula.realize_rel₂,
      Term.realize_var]
    exact ⟨fun h' => ⟨h.1, h.2, h'⟩, fun h' => h'.2.2⟩
  · simp only [Formula.realize_bot, false_iff, not_and]
    exact fun h1 h2 => (h ⟨h1, h2⟩).elim

theorem rel_ans (a c : redInterp.Map A) :
    RelMap (ansSym (q := q0)) ![a, c] ↔ a.1 = .x ∧ c.1 = .x ∧ SSElem (a.2 0) ∧ a.2 0 = c.2 0 := by
  rw [FOInterpretation.relMap_map, relFormula_ans]
  split_ifs with h
  · simp only [Formula.realize_inf, Formula.realize_rel₁, Formula.realize_equal,
      Term.realize_var, vv]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h ⊢
    exact ⟨fun h' => ⟨h.1, h.2, h'⟩, fun h' => h'.2.2⟩
  · simp only [Formula.realize_bot, false_iff, not_and]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    exact fun h1 h2 => (h ⟨h1, h2⟩).elim

theorem rel_bound (a : redInterp.Map A) :
    RelMap (boundSym (q := q0)) ![a] ↔ a.1 = .x ∧ SSMarked (a.2 0) := by
  rw [FOInterpretation.relMap_map, relFormula_bound]
  split_ifs with h
  · simp only [Formula.realize_rel₁, Term.realize_var, vv]
    simp only [Matrix.cons_val_zero] at h ⊢
    exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · simp only [Formula.realize_bot, false_iff, not_and]
    simp only [Matrix.cons_val_zero] at h
    exact fun h1 _ => h h1

theorem rel_err (a : redInterp.Map A) :
    RelMap (errSym (q := q0)) ![a] ↔ ∃ u : A, SSElem u ∧ ∀ s, ¬ (SSFam s ∧ SSMem u s) := by
  rw [FOInterpretation.relMap_map, relFormula_err]
  simp only [errFormula, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_iAlls, Formula.realize_not, Formula.realize_rel₁, Formula.realize_rel₂,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl]
  constructor
  · rintro ⟨u, hu, hs⟩
    exact ⟨u 0, hu, fun s => hs (fun _ => s)⟩
  · rintro ⟨u, hu, hs⟩
    exact ⟨fun _ => u, hu, fun s => hs (s 0)⟩

end Characterizations

section Semantics

variable (A : Type) [SS.Structure A]

/-- Some ground element lies in no set of the family. -/
def Uncov : Prop := ∃ u : A, SSElem u ∧ ∀ s, ¬ (SSFam s ∧ SSMem u s)

variable {A}

theorem wf_iff [Nonempty A] : WF q0 (redInterp.Map A) ↔ ¬ Uncov A := by
  constructor
  · rintro ⟨herr, -, -, -⟩ hU
    obtain ⟨a0⟩ := ‹Nonempty A›
    exact herr (el .x a0) ((rel_err _).mpr hU)
  · intro hU
    refine ⟨fun a h => hU ((rel_err a).mp h), fun R y hy => ?_, fun a c c' h1 h2 => ?_,
      fun a c h => ?_⟩
    · rcases R_cases R with rfl | rfl
      · intro i j _
        rw [fin_P i, fin_P j]
      · obtain ⟨h1, h2, -, -⟩ := (rel_atom_F y).mp hy
        intro i j hij
        rcases fin_F i with rfl | rfl <;> rcases fin_F j with rfl | rfl
        · rfl
        · rw [hij, h2] at h1
          exact absurd h1 (by decide)
        · rw [hij, h1] at h2
          exact absurd h2 (by decide)
        · rfl
    · obtain ⟨-, hc, -, hac⟩ := (rel_ans a c).mp h1
      obtain ⟨-, hc', -, hac'⟩ := (rel_ans a c').mp h2
      rw [← el_eta c, ← el_eta c', hc, hc', ← hac, ← hac']
    · obtain ⟨ha, -, hu, -⟩ := (rel_ans a c).mp h
      refine ⟨F1, fun i => if (i : ℕ) = 0 then el .y (a.2 0) else a, i1F,
        (rel_atom_F _).mpr ?_, ?_⟩
      · simp [ha, hu]
      · simp

theorem boundCard_eq : boundCard q0 (redInterp.Map A) = {a : A | SSMarked a}.ncard := by
  unfold boundCard
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr
    { toFun := fun m => ⟨m.1.2 0, ((rel_bound m.1).mp m.2).2⟩
      invFun := fun a => ⟨el .x a.1, (rel_bound _).mpr ⟨rfl, a.2⟩⟩
      left_inv := fun m => by
        refine Subtype.ext ?_
        have h := ((rel_bound m.1).mp m.2).1
        conv_rhs => rw [← el_eta m.1, h]
      right_inv := fun a => rfl }

theorem not_uncov_of_cover (h : CoversOn (SSElem (A := A)) SSFam SSMem SSMarked) :
    ¬ Uncov A := by
  rintro ⟨u, hu, hs⟩
  obtain ⟨G, hGF, hcov, -⟩ := h
  obtain ⟨s, hGs, hm⟩ := hcov u hu
  exact hs s ⟨hGF s hGs, hm⟩

theorem holds_of_cover [Finite A] (h : CoversOn (SSElem (A := A)) SSFam SSMem SSMarked) :
    Holds q0 (redInterp.Map A) := by
  classical
  obtain ⟨G, hGF, hcov, hcard⟩ := h
  let cov : A → A := fun u => if h : ∃ s, G s ∧ SSMem u s then h.choose else u
  have hcov' : ∀ u, SSElem u → G (cov u) ∧ SSMem u (cov u) := fun u hu => by
    have h := hcov u hu
    simp only [cov, h, dite_true]
    exact h.choose_spec
  let g : redInterp.Map A → redInterp.Map A ⊕ ℕ := fun m =>
    if m.1 = .x then Sum.inl m else Sum.inl (el .x (cov (m.2 0)))
  let pf : A → ℕ × List (redInterp.Map A ⊕ ℕ) := fun s => (P0.1, [Sum.inl (el .x s)])
  have hGfin : {s | G s}.Finite := Set.toFinite _
  refine ⟨g, hGfin.toFinset.image pf, ∅, ?_, by simp, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hf
    refine ⟨⟨P0.2, rfl⟩, ?_⟩
    rintro ⟨R, c, hc, heq⟩
    rcases R_cases R with rfl | rfl
    · exact rel_fact_P c hc
    · simp [pf, P0, F1] at heq
  · rintro p ⟨a, c, hr, rfl⟩
    obtain ⟨ha, hc, -, hac⟩ := (rel_ans a c).mp hr
    show g a = Sum.inl c
    simp only [g, ha, ite_true]
    rw [← el_eta a, ← el_eta c, ha, hc, hac]
  · rintro α ⟨R, y, hy, rfl⟩
    refine ⟨?_, by simp⟩
    simp only [List.map_ofFn]
    rcases R_cases R with rfl | rfl
    · obtain ⟨h1, h2⟩ := (rel_atom_P y).mp hy
      right
      rw [ofFn_P]
      refine Finset.mem_image.mpr ⟨cov ((y i0P).2 0), hGfin.mem_toFinset.mpr (hcov' _ h2).1, ?_⟩
      simp [pf, g, h1]
    · obtain ⟨h1, h2, h3, h4⟩ := (rel_atom_F y).mp hy
      left
      refine ⟨F1, fun i => if (i : ℕ) = 0 then el .x (cov ((y i0F).2 0)) else y i1F,
        (rel_fact_F _).mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · simp
      · simp [h2]
      · simp only [val_i0F, val_i1F, one_ne_zero, ite_false, ite_true, el_snd]
        rw [← h4]
        exact (hcov' _ h3).2
      · simp only [val_i0F, ite_true, el_snd]
        exact hGF _ (hcov' _ h3).1
      · rw [ofFn_F, ofFn_F]
        simp [g, h1, h2]
  · simp only [Finset.card_empty, add_zero]
    rw [boundCard_eq]
    calc (hGfin.toFinset.image pf).card ≤ hGfin.toFinset.card := Finset.card_image_le
      _ = {s | G s}.ncard := (Set.ncard_eq_toFinset_card _ hGfin).symm
      _ ≤ _ := hcard

/-- Conversely (Claim 4.7 of the paper): from a repair, each inserted fact pays for
at most one set of a cover – an inserted `P(s)` for the set `s`, an inserted
`F(c, u)` for some set containing `u`. -/
theorem cover_of_holds [Finite A] [Nonempty A] (hU : ¬ Uncov A)
    (h : Holds q0 (redInterp.Map A)) : CoversOn (SSElem (A := A)) SSFam SSMem SSMarked := by
  classical
  obtain ⟨g, Ins, Del, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨a0⟩ := ‹Nonempty A›
  let cov : A → A := fun u => if h : ∃ s, SSFam s ∧ SSMem u s then h.choose else u
  have hcov : ∀ u, SSElem u → SSFam (cov u) ∧ SSMem u (cov u) := by
    intro u hu
    have h : ∃ s, SSFam s ∧ SSMem u s := by
      by_contra hn
      exact hU ⟨u, hu, fun s hs => hn ⟨s, hs⟩⟩
    simp only [cov, h, dite_true]
    exact h.choose_spec
  let ψ : ℕ × List (redInterp.Map A ⊕ ℕ) → A := fun f => match f.2 with
    | [a] => Sum.elim (fun m => m.2 0) (fun _ => a0) a
    | [_, b] => Sum.elim (fun m => cov (m.2 0)) (fun _ => a0) b
    | _ => a0
  refine ⟨fun s => SSFam s ∧ s ∈ ψ '' (Ins : Set _), fun s hs => hs.1, fun u hu => ?_, ?_⟩
  · have hhead : g (el .x u) = Sum.inl (el .x u) :=
      h3 (el .x u, Sum.inl (el .x u)) ⟨el .x u, el .x u, (rel_ans _ _).mpr ⟨rfl, rfl, hu, rfl⟩, rfl⟩
    let yF : Fin (arity q0 F1) → redInterp.Map A :=
      fun i => if (i : ℕ) = 0 then el .y u else el .x u
    have e0 : yF i0F = el .y u := by simp [yF]
    have e1 : yF i1F = el .x u := by simp [yF]
    have hyF : RelMap (atomSym F1) yF := (rel_atom_F _).mpr (by simp [e0, e1, hu])
    have hF := (h4 _ ⟨F1, yF, hyF, rfl⟩).1
    simp only [ofFn_F, List.map_cons, List.map_nil, e0, e1, hhead] at hF
    rcases hF with hF | hF
    · obtain ⟨R, c, hc, heq⟩ := hF
      simp only [Prod.mk.injEq] at heq
      obtain rfl : R = F1 := Fin.ext heq.1.symm
      have heq2 := heq.2
      rw [ofFn_F] at heq2
      simp only [List.cons.injEq, Sum.inl.injEq, and_true] at heq2
      obtain ⟨hg0, hc1⟩ := heq2
      obtain ⟨-, -, hmem, hfam⟩ := (rel_fact_F c).mp hc
      rw [← hc1, el_snd] at hmem
      refine ⟨(c i0F).2 0, ⟨hfam, ?_⟩, hmem⟩
      let yP : Fin (arity q0 P0) → redInterp.Map A := fun _ => el .y u
      have hyP : RelMap (atomSym P0) yP := (rel_atom_P _).mpr ⟨rfl, hu⟩
      have hP := (h4 _ ⟨P0, yP, hyP, rfl⟩).1
      simp only [ofFn_P, List.map_cons, List.map_nil, yP, hg0] at hP
      rcases hP with hP | hP
      · obtain ⟨R', c', hc', heq'⟩ := hP
        simp only [Prod.mk.injEq] at heq'
        obtain rfl : R' = P0 := Fin.ext heq'.1.symm
        exact absurd hc' (rel_fact_P c')
      · exact ⟨_, hP, rfl⟩
    · refine ⟨cov u, ⟨(hcov u hu).1, _, hF, ?_⟩, (hcov u hu).2⟩
      rfl
  · calc {s | SSFam s ∧ s ∈ ψ '' (Ins : Set _)}.ncard ≤ (ψ '' (Ins : Set _)).ncard :=
          Set.ncard_le_ncard (fun s hs => hs.2) (Set.toFinite _)
      _ ≤ Ins.card := (Set.ncard_image_le (Set.toFinite _)).trans (Set.ncard_coe_finset Ins).le
      _ ≤ Ins.card + Del.card := Nat.le_add_right _ _
      _ ≤ boundCard q0 (redInterp.Map A) := h5
      _ = _ := boundCard_eq

end Semantics

/-- **Set Cover FO-reduces to well-formed `MA^PJ_bound` over `{P/1, F/2}`.** -/
noncomputable def setCover_fo_reduction : SetCover ≤ᶠᵒ (wellFormed q0 ⊓ problem q0) where
  Tag := HTag
  dim := 1
  toInterpretation := redInterp
  correct A _ _ _ := by
    change HasSmallSetCover A ↔
      (redInterp.Map A ⊨ wfSentence q0) ∧ Holds q0 (redInterp.Map A)
    rw [realize_wfSentence, wf_iff]
    constructor
    · rintro ⟨-, hcov⟩
      exact ⟨not_uncov_of_cover hcov, holds_of_cover hcov⟩
    · rintro ⟨hU, hh⟩
      exact ⟨inferInstance, cover_of_holds hU hh⟩

/-- **`MA^PJ_bound` is NP-hard** over the schema `{P/1, F/2}`, on well-formed
structures. -/
theorem hard_NP : NP.Hard (wellFormed q0 ⊓ problem q0) :=
  NP.hard_of_foReduction setCover_fo_reduction setCover_NP_hard

end Proof
