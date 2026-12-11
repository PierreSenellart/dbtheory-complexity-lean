import Problem
import DescriptiveComplexity.Counting.Class
import DescriptiveComplexity.Counting.Restrict
import DescriptiveComplexity.Counting.Encoding

/-!
# Theorem 3.3 of Standke–Kimelfeld, on finite structures

For a fixed parameter `q : Problem.Param` (a schema and an aggregate conjunctive
query `A = α ∘ τ ∘ Q` as in Theorem 3.3), an instance `(Dⁿ, Dˣ, f)` is encoded as
a finite structure whose elements stand for the constants of the database (plus
padding elements, so that the universe has exactly `Problem.size` elements):

* for each relation `R/k` of the schema, three `k`-ary relations, holding of the
  tuples `a⃗` with `R(a⃗) ∈ Dⁿ`, `R(a⃗) ∈ Dˣ`, and `R(a⃗) = f` respectively;
* for each constant `k` occurring in `Q`, a unary relation marking the element
  that stands for `k`;
* a unary relation `invalid`, holding of every element when some listed fact is
  not over the schema.

The counting problem `Spec.problem q` computes, on a structure, the number
`|Dⁿ|! · Shapley(f, A)[D] / α({{c}})` of the database read off the structure
(summed over the facts marked as `f`), and `Spec.wfSentence q` cuts out the
structures that represent instances.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

open Problem

/-! ## The vocabulary -/

/-- The constants occurring in the atoms of `Q`, without repetitions. -/
def qConsts (q : Param) : List Const :=
  (q.Q.body.flatMap (fun a => a.args.filterMap Sum.getRight?)).dedup

/-- The name of the `i`-th relation of the schema. -/
def relName (q : Param) (i : Fin q.schema.length) : ℕ := (q.schema.get i).1

/-- The arity of the `i`-th relation of the schema. -/
def arity (q : Param) (i : Fin q.schema.length) : ℕ := (q.schema.get i).2

/-- The three kinds of facts of an instance: endogenous facts, exogenous facts,
and the fact `f`. -/
inductive Kind
  | endo
  | exo
  | fact
  deriving DecidableEq

/-- The relation symbols of arity `n`:
* `rel s i _`: for the `i`-th relation `R` of the schema (of arity `n`), the tuples
  `a⃗` such that `R(a⃗)` is a fact of kind `s`;
* `cst j _` (unary): the element standing for the `j`-th constant of `qConsts q`;
* `invalid _` (unary): the instance has a fact that is not over the schema. -/
inductive Rel (q : Param) (n : ℕ) : Type
  | rel (s : Kind) (i : Fin q.schema.length) (h : arity q i = n)
  | cst (j : Fin (qConsts q).length) (h : n = 1)
  | invalid (h : n = 1)

/-- The vocabulary of instances for the parameter `q`. -/
abbrev L (q : Param) : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Rel q⟩

instance (q : Param) : (L q).IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-- The relation symbol for the facts of kind `s` of the `i`-th relation. -/
abbrev rRel (q : Param) (s : Kind) (i : Fin q.schema.length) : (L q).Relations (arity q i) :=
  Rel.rel s i rfl

/-- The relation symbol marking the element standing for the `j`-th constant of
`qConsts q`. -/
abbrev rCst (q : Param) (j : Fin (qConsts q).length) : (L q).Relations 1 := Rel.cst j rfl

/-- The relation symbol of invalid instances. -/
abbrev rInvalid (q : Param) : (L q).Relations 1 := Rel.invalid rfl

/-! ## Query evaluation and the Shapley value over an arbitrary domain

A database over a domain `Δ` is a set of facts `(R, a⃗)` with `a⃗ : List Δ`; the
constants of the query are interpreted by a relation `κ : Const → Δ → Prop`
(`κ k d`: the element `d` stands for the constant `k`). -/

section Generic

variable {Δ Δ' : Type}

/-- A term of an atom matches an element: a variable `x` matches `h x`, and a
constant `k` matches the elements standing for `k`. -/
def TermMatch (κ : Const → Δ → Prop) (h : Var → Δ) : Term → Δ → Prop
  | Sum.inl x, d => h x = d
  | Sum.inr k, d => κ k d

/-- `h` is a homomorphism from `Q` to `D`: every atom `R(z⃗)` of `Q` matches a fact
`R(a⃗)` of `D` term by term. -/
def GHom (Q : CQ) (κ : Const → Δ → Prop) (D : Set (ℕ × List Δ)) (h : Var → Δ) : Prop :=
  ∀ a ∈ Q.body, ∃ t, (a.rel, t) ∈ D ∧ List.Forall₂ (TermMatch κ h) a.args t

/-- `Q(D) = {h(x⃗) | h ∈ Hom(Q, D)}`. -/
def GAnswers (Q : CQ) (κ : Const → Δ → Prop) (D : Set (ℕ × List Δ)) : Set (List Δ) :=
  {t | ∃ h, GHom Q κ D h ∧ t = Q.head.map h}

/-- `A(D) = α({{τ(t⃗) | t⃗ ∈ Q(D)}})`, with `τ ≡ c`. -/
noncomputable def gAgg (q : Param) (κ : Const → Δ → Prop) (D : Set (ℕ × List Δ)) : ℚ :=
  q.α (Multiset.replicate (GAnswers q.Q κ D).ncard q.c)

/-- `|Dⁿ|! · Shapley(f, A)[Dⁿ ∪ Dˣ] / α({{c}})`, as a natural number. -/
noncomputable def gCount (q : Param) [DecidableEq Δ] (κ : Const → Δ → Prop)
    (Dn Dx : Finset (ℕ × List Δ)) (f : ℕ × List Δ) : ℕ :=
  ⌊(Dn.card.factorial : ℚ) *
      shapley Dn (fun C => gAgg q κ ↑(C ∪ Dx) - gAgg q κ ↑Dx) f / q.α {q.c}⌋₊

/-- Renaming the elements of a fact. -/
def renFact (e : Δ → Δ') (g : ℕ × List Δ) : ℕ × List Δ' := (g.1, g.2.map e)

theorem renFact_injective {e : Δ → Δ'} (he : Function.Injective e) :
    Function.Injective (renFact e) := by
  rintro ⟨a, l⟩ ⟨b, m⟩ h
  simp only [renFact, Prod.mk.injEq] at h
  exact Prod.ext h.1 ((List.map_injective_iff.2 he) h.2)

theorem renFact_ofFn (e : Δ → Δ') (r : ℕ) {k : ℕ} (x : Fin k → Δ) :
    renFact e (r, List.ofFn x) = (r, List.ofFn (fun m => e (x m))) := by
  simp [renFact, List.map_ofFn, Function.comp_def]

private theorem forall₂_imp_mem {α β : Type} {R S : α → β → Prop} :
    ∀ {l : List α} {u : List β}, List.Forall₂ R l u →
      (∀ a ∈ l, ∀ b, R a b → S a b) → List.Forall₂ S l u
  | _, _, List.Forall₂.nil, _ => List.Forall₂.nil
  | _, _, List.Forall₂.cons hab hr, h =>
    List.Forall₂.cons (h _ (List.mem_cons_self ..) _ hab)
      (forall₂_imp_mem hr fun a ha b => h a (List.mem_cons_of_mem _ ha) b)

private theorem forall₂_exists_of_mem {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {u : List β}, List.Forall₂ R l u → ∀ a ∈ l, ∃ b ∈ u, R a b
  | _, _, List.Forall₂.nil, _, h => absurd h List.not_mem_nil
  | _, _, List.Forall₂.cons hab hr, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨b, hb, hr'⟩ := forall₂_exists_of_mem hr a h
      exact ⟨b, List.mem_cons_of_mem _ hb, hr'⟩

/-- Query answers commute with an injective renaming of the domain that
preserves the interpretation of the constants of the query. -/
theorem gAnswers_ren (Q : CQ) (hQ : Q.Safe) (e : Δ → Δ') (r : Δ' → Δ)
    (hr : ∀ d, r (e d) = d) (κ : Const → Δ → Prop) (κ' : Const → Δ' → Prop)
    (hκ : ∀ a ∈ Q.body, ∀ k, (Sum.inr k : Term) ∈ a.args → ∀ d, κ' k (e d) ↔ κ k d)
    (D : Set (ℕ × List Δ)) :
    GAnswers Q κ' (renFact e '' D) = List.map e '' GAnswers Q κ D := by
  ext t'
  constructor
  · rintro ⟨h', hh', rfl⟩
    have hrange : ∀ a ∈ Q.body, ∀ x, (Sum.inl x : Term) ∈ a.args → e (r (h' x)) = h' x := by
      intro a ha x hx
      obtain ⟨t, ⟨g, hg, hgt⟩, hf⟩ := hh' a ha
      obtain ⟨b, hb, hxb⟩ := forall₂_exists_of_mem hf _ hx
      simp only [renFact, Prod.mk.injEq] at hgt
      rw [← hgt.2] at hb
      obtain ⟨d, -, rfl⟩ := List.mem_map.1 hb
      change h' x = e d at hxb
      rw [hxb, hr]
    refine ⟨Q.head.map (r ∘ h'), ⟨r ∘ h', fun a ha => ?_, rfl⟩, ?_⟩
    · obtain ⟨t, ⟨g, hg, hgt⟩, hf⟩ := hh' a ha
      simp only [renFact, Prod.mk.injEq] at hgt
      refine ⟨g.2, by rw [← hgt.1]; exact hg, ?_⟩
      rw [← hgt.2, List.forall₂_map_right_iff] at hf
      refine forall₂_imp_mem hf fun z hz d hzd => ?_
      cases z with
      | inl x =>
        change h' x = e d at hzd
        change r (h' x) = d
        rw [hzd, hr]
      | inr k => exact (hκ a ha k hz d).1 hzd
    · rw [List.map_map]
      refine List.map_congr_left fun x hx => ?_
      obtain ⟨a, ha, hxa⟩ := hQ x hx
      exact hrange a ha x hxa
  · rintro ⟨t, ⟨h, hh, rfl⟩, rfl⟩
    refine ⟨e ∘ h, fun a ha => ?_, by rw [List.map_map]⟩
    obtain ⟨t, ht, hf⟩ := hh a ha
    refine ⟨t.map e, ⟨(a.rel, t), ht, rfl⟩, ?_⟩
    rw [List.forall₂_map_right_iff]
    refine forall₂_imp_mem hf fun z hz d hzd => ?_
    cases z with
    | inl x =>
      change h x = d at hzd
      change e (h x) = e d
      rw [hzd]
    | inr k => exact (hκ a ha k hz d).2 hzd

theorem gAgg_ren (q : Param) (e : Δ → Δ') (he : Function.Injective e) (r : Δ' → Δ)
    (hr : ∀ d, r (e d) = d) (κ : Const → Δ → Prop) (κ' : Const → Δ' → Prop)
    (hκ : ∀ a ∈ q.Q.body, ∀ k, (Sum.inr k : Term) ∈ a.args → ∀ d, κ' k (e d) ↔ κ k d)
    (D : Set (ℕ × List Δ)) :
    gAgg q κ' (renFact e '' D) = gAgg q κ D := by
  unfold gAgg
  rw [gAnswers_ren q.Q q.Q_safe e r hr κ κ' hκ D,
    Set.ncard_image_of_injective _ (List.map_injective_iff.2 he)]

/-- The Shapley value is invariant under an injective renaming of the players. -/
theorem shapley_image {P₁ P₂ : Type} [DecidableEq P₁] [DecidableEq P₂] (φ : P₁ → P₂)
    (hφ : Function.Injective φ) (P : Finset P₁) (ν : Finset P₁ → ℚ) (ν' : Finset P₂ → ℚ)
    (hν : ∀ C, ν' (C.image φ) = ν C) (p : P₁) :
    shapley (P.image φ) ν' (φ p) = shapley P ν p := by
  unfold shapley
  rw [← Finset.image_erase hφ, Finset.powerset_image, Finset.sum_image]
  · refine Finset.sum_congr rfl fun C _ => ?_
    rw [Finset.card_image_of_injective _ hφ, Finset.card_image_of_injective _ hφ,
      ← Finset.image_insert, hν, hν]
  · intro C _ C' _ h
    exact Finset.image_injective hφ h

theorem gCount_ren (q : Param) [DecidableEq Δ] [DecidableEq Δ'] (e : Δ → Δ')
    (he : Function.Injective e) (r : Δ' → Δ) (hr : ∀ d, r (e d) = d)
    (κ : Const → Δ → Prop) (κ' : Const → Δ' → Prop)
    (hκ : ∀ a ∈ q.Q.body, ∀ k, (Sum.inr k : Term) ∈ a.args → ∀ d, κ' k (e d) ↔ κ k d)
    (Dn Dx : Finset (ℕ × List Δ)) (f : ℕ × List Δ) :
    gCount q κ' (Dn.image (renFact e)) (Dx.image (renFact e)) (renFact e f) =
      gCount q κ Dn Dx f := by
  unfold gCount
  rw [Finset.card_image_of_injective _ (renFact_injective he),
    shapley_image (renFact e) (renFact_injective he) Dn
      (fun C => gAgg q κ ↑(C ∪ Dx) - gAgg q κ ↑Dx)]
  intro C
  rw [← Finset.image_union, Finset.coe_image, Finset.coe_image, gAgg_ren q e he r hr κ κ' hκ,
    gAgg_ren q e he r hr κ κ' hκ]

end Generic

/-! ## The counting problem on structures -/

section Structures

variable (q : Param)

/-- The interpretation of the constants of the query in a structure: `a` stands
for `k` if it is marked by the relation of some position `j` of `qConsts q`
holding `k`. -/
def StrConst (A : Type) [(L q).Structure A] (k : Const) (a : A) : Prop :=
  ∃ j : Fin (qConsts q).length, (qConsts q)[j] = k ∧ RelMap (rCst q j) ![a]

open Classical in
/-- The facts of kind `s` of a finite structure: the facts `R(a⃗)` such that the
relation of kind `s` of `R` holds of `a⃗`. -/
noncomputable def strFacts (A : Type) [(L q).Structure A] [Fintype A] (s : Kind) :
    Finset (ℕ × List A) :=
  ((Finset.univ : Finset (Σ i : Fin q.schema.length, Fin (arity q i) → A)).filter
    (fun p => RelMap (rRel q s p.1) p.2)).image (fun p => (relName q p.1, List.ofFn p.2))

theorem mem_strFacts (A : Type) [(L q).Structure A] [Fintype A] (s : Kind)
    (g : ℕ × List A) :
    g ∈ strFacts q A s ↔
      ∃ i, ∃ x : Fin (arity q i) → A, RelMap (rRel q s i) x ∧ g = (relName q i, List.ofFn x) := by
  classical
  unfold strFacts
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Sigma.exists]
  constructor
  · rintro ⟨i, x, hx, rfl⟩
    exact ⟨i, x, hx, rfl⟩
  · rintro ⟨i, x, hx, rfl⟩
    exact ⟨i, x, hx, rfl⟩

open Classical in
/-- The count on a structure: on a finite structure, the sum, over the facts `f`
of kind `fact`, of `|Dⁿ|! · Shapley(f, A)[Dⁿ ∪ Dˣ] / α({{c}})`, where `Dⁿ` and
`Dˣ` are the facts of kinds `endo` and `exo`, and the constants of `Q` are
interpreted by `StrConst`; `0` on an infinite structure. -/
noncomputable def countOn (A : Type) [(L q).Structure A] : ℕ :=
  if _ : Finite A then
    haveI := Fintype.ofFinite A
    ∑ g ∈ strFacts q A Kind.fact,
      gCount q (StrConst q A) (strFacts q A Kind.endo) (strFacts q A Kind.exo) g
  else 0

variable {q}

theorem strFacts_iso {A B : Type} [(L q).Structure A] [(L q).Structure B] [Fintype A]
    [Fintype B] [DecidableEq (ℕ × List B)] (e : A ≃[L q] B) (s : Kind) :
    strFacts q B s = (strFacts q A s).image (renFact e) := by
  ext g
  rw [mem_strFacts, Finset.mem_image]
  constructor
  · rintro ⟨i, y, hy, rfl⟩
    refine ⟨(relName q i, List.ofFn (e.symm ∘ y)),
      (mem_strFacts q A s _).2 ⟨i, e.symm ∘ y, ?_, rfl⟩, ?_⟩
    · rw [← e.map_rel]
      convert hy using 2
      funext m
      simp
    · simp [renFact, List.map_ofFn, Function.comp_def]
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨i, x, hx, rfl⟩ := (mem_strFacts q A s _).1 hg
    exact ⟨i, e ∘ x, (e.map_rel _ _).2 hx, by simp [renFact, List.map_ofFn]⟩

theorem strConst_iso {A B : Type} [(L q).Structure A] [(L q).Structure B]
    (e : A ≃[L q] B) (k : Const) (a : A) : StrConst q B k (e a) ↔ StrConst q A k a := by
  have h : ∀ j, RelMap (rCst q j) ![e a] ↔ RelMap (rCst q j) ![a] := fun j => by
    rw [← e.map_rel]
    convert Iff.rfl using 2
    funext m
    fin_cases m
    rfl
  simp only [StrConst, h]

theorem countOn_iso {A B : Type} [(L q).Structure A] [(L q).Structure B]
    (e : A ≃[L q] B) : countOn q A = countOn q B := by
  classical
  unfold countOn
  by_cases hA : Finite A
  · have hB : Finite B := Finite.of_equiv A e.toEquiv
    rw [dite_eq_left hA, dite_eq_left hB]
    let := Fintype.ofFinite A
    let := Fintype.ofFinite B
    rw [strFacts_iso e Kind.fact, strFacts_iso e Kind.endo, strFacts_iso e Kind.exo,
      Finset.sum_image fun _ _ _ _ h => renFact_injective e.injective h]
    refine Finset.sum_congr rfl fun g _ => ?_
    exact (gCount_ren q e e.injective e.symm (fun d => e.symm_apply_apply d) _ _
      (fun _ _ k _ d => strConst_iso e k d) _ _ _).symm
  · have hB : ¬ Finite B := fun h => hA (Finite.of_equiv B e.symm.toEquiv)
    rw [dite_eq_right hA, dite_eq_right hB]

variable (q)

/-- The counting problem on structures of the vocabulary `L q`. -/
noncomputable def problem : CountingProblem (L q) where
  Count A _ := countOn q A
  iso_invariant e := countOn_iso e

end Structures

/-! ## The concrete count, over the generic definitions -/

section Concrete

variable (q : Param)

/-- Constants of `Const`, interpreted by themselves. -/
def natConst : Const → Const → Prop := fun k d => k = d

theorem answers_eq_gAnswers (Q : CQ) (D : Finset Fact) :
    answers Q D = GAnswers Q natConst ↑D := by
  ext t
  simp only [answers, GAnswers, Set.mem_ofPred_eq]
  refine exists_congr fun h => and_congr_left' ?_
  unfold IsHom GHom
  refine forall₂_congr fun a _ => ?_
  have hm : TermMatch natConst h = fun z d => evalTerm h z = d := by
    funext z d
    cases z <;> rfl
  have ht : ∀ t, List.Forall₂ (TermMatch natConst h) a.args t ↔
      a.args.map (evalTerm h) = t := by
    intro t
    rw [hm, ← List.forall₂_map_left_iff (R := (· = ·)), List.forall₂_eq_eq_eq]
  simp only [ht, Finset.mem_coe, exists_eq_right']

theorem aggEval_eq (D : Finset Fact) : aggEval q.α q.τ q.Q D = gAgg q natConst ↑D := by
  unfold aggEval valueBag gAgg Param.τ
  rw [Multiset.map_const', Finset.card_val, ← answers_eq_gAnswers,
    ← coe_answersFin q.Q q.Q_safe, Set.ncard_coe_finset]

theorem count_eq (I : Instance) (h : Valid q I) :
    Problem.count q I = gCount q natConst I.endo.toFinset I.exo.toFinset I.fact := by
  unfold Problem.count shapleyValue shapleyAgg gCount
  rw [ite_eq_left h]
  simp only [aggEval_eq, Finset.coe_union]

end Concrete

/-! ## Well-formedness -/

section WellFormed

variable (q : Param)

/-- The well-formed structures:
* no element is marked `invalid`;
* each constant of `Q` marks at most one element, and no element is marked by two
  constants;
* no fact is both endogenous and exogenous;
* exactly one fact is marked as `f`, and it is endogenous. -/
structure WF (A : Type) [(L q).Structure A] : Prop where
  noInvalid : ∀ x : Fin 1 → A, ¬ RelMap (rInvalid q) x
  cstUnique : ∀ j (x y : Fin 1 → A), RelMap (rCst q j) x ∧ RelMap (rCst q j) y → x = y
  cstDisj : ∀ (p : {p : Fin (qConsts q).length × Fin (qConsts q).length // p.1 ≠ p.2})
    (x : Fin 1 → A), ¬ (RelMap (rCst q p.1.1) x ∧ RelMap (rCst q p.1.2) x)
  disj : ∀ i (x : Fin (arity q i) → A),
    ¬ (RelMap (rRel q Kind.endo i) x ∧ RelMap (rRel q Kind.exo i) x)
  factEx : ∃ i, ∃ x : Fin (arity q i) → A, RelMap (rRel q Kind.fact i) x
  factRel : ∀ (p : {p : Fin q.schema.length × Fin q.schema.length // p.1 ≠ p.2})
    (x : Fin (arity q p.1.1) → A) (y : Fin (arity q p.1.2) → A),
    ¬ (RelMap (rRel q Kind.fact p.1.1) x ∧ RelMap (rRel q Kind.fact p.1.2) y)
  factTuple : ∀ i (x y : Fin (arity q i) → A),
    RelMap (rRel q Kind.fact i) x ∧ RelMap (rRel q Kind.fact i) y → x = y
  factEndo : ∀ i (x : Fin (arity q i) → A),
    RelMap (rRel q Kind.fact i) x → RelMap (rRel q Kind.endo i) x

theorem wf_iff (A : Type) [(L q).Structure A] :
    WF q A ↔
      (∀ x : Fin 1 → A, ¬ RelMap (rInvalid q) x) ∧
      (∀ j (x y : Fin 1 → A), RelMap (rCst q j) x ∧ RelMap (rCst q j) y → x = y) ∧
      (∀ (p : {p : Fin (qConsts q).length × Fin (qConsts q).length // p.1 ≠ p.2})
        (x : Fin 1 → A), ¬ (RelMap (rCst q p.1.1) x ∧ RelMap (rCst q p.1.2) x)) ∧
      (∀ i (x : Fin (arity q i) → A),
        ¬ (RelMap (rRel q Kind.endo i) x ∧ RelMap (rRel q Kind.exo i) x)) ∧
      (∃ i, ∃ x : Fin (arity q i) → A, RelMap (rRel q Kind.fact i) x) ∧
      (∀ (p : {p : Fin q.schema.length × Fin q.schema.length // p.1 ≠ p.2})
        (x : Fin (arity q p.1.1) → A) (y : Fin (arity q p.1.2) → A),
        ¬ (RelMap (rRel q Kind.fact p.1.1) x ∧ RelMap (rRel q Kind.fact p.1.2) y)) ∧
      (∀ i (x y : Fin (arity q i) → A),
        RelMap (rRel q Kind.fact i) x ∧ RelMap (rRel q Kind.fact i) y → x = y) ∧
      (∀ i (x : Fin (arity q i) → A),
        RelMap (rRel q Kind.fact i) x → RelMap (rRel q Kind.endo i) x) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

variable {q}

/-- The atom `R(v₀, …, v_{n-1})`, with free variables in `α`. -/
def atomF {α : Type} {n : ℕ} (R : (L q).Relations n) (v : Fin n → α) : (L q).Formula α :=
  R.formula (fun m => Term.var (v m))

theorem realize_atomF {A : Type} [(L q).Structure A] {α : Type} {n : ℕ}
    (R : (L q).Relations n) (v : Fin n → α) (w : α → A) :
    (atomF R v).Realize w ↔ RelMap R (w ∘ v) := by
  simp only [atomF, Formula.realize_rel, Term.realize_var]
  rfl

/-- The equality of two tuples of variables. -/
noncomputable def eqF {α : Type} {n : ℕ} (u v : Fin n → α) : (L q).Formula α :=
  Formula.iInf (fun m => Term.equal (Term.var (u m)) (Term.var (v m)))

theorem realize_eqF {A : Type} [(L q).Structure A] {α : Type} {n : ℕ} (u v : Fin n → α)
    (w : α → A) : (eqF (q := q) u v).Realize w ↔ w ∘ u = w ∘ v := by
  simp only [eqF, Formula.realize_iInf, Formula.realize_equal, Term.realize_var, funext_iff,
    Function.comp_apply]

/-- The universal closure of a formula with free variables in a finite type. -/
noncomputable def allS {β : Type} [Finite β] (φ : (L q).Formula β) : (L q).Sentence :=
  Formula.iAlls β (φ.relabel Sum.inr)

/-- The existential closure of a formula with free variables in a finite type. -/
noncomputable def exS {β : Type} [Finite β] (φ : (L q).Formula β) : (L q).Sentence :=
  Formula.iExs β (φ.relabel Sum.inr)

theorem realize_allS {A : Type} [(L q).Structure A] {β : Type} [Finite β]
    (φ : (L q).Formula β) (v : Empty → A) :
    Formula.Realize (allS φ) v ↔ ∀ w : β → A, φ.Realize w := by
  simp only [allS, Formula.realize_iAlls, Formula.realize_relabel]
  rfl

theorem realize_exS {A : Type} [(L q).Structure A] {β : Type} [Finite β]
    (φ : (L q).Formula β) (v : Empty → A) : Formula.Realize (exS φ) v ↔ ∃ w : β → A, φ.Realize w := by
  simp only [exS, Formula.realize_iExs, Formula.realize_relabel]
  rfl

private theorem forall_sum_fun {A : Type} {a b : ℕ} {P : (Fin a → A) → (Fin b → A) → Prop} :
    (∀ w : Fin a ⊕ Fin b → A, P (w ∘ Sum.inl) (w ∘ Sum.inr)) ↔ ∀ x y, P x y :=
  ⟨fun h x y => h (Sum.elim x y), fun h _ => h _ _⟩

variable (q)

/-- The well-formedness sentence: the first-order sentence expressing `WF`. -/
noncomputable def wfSentence : (L q).Sentence :=
  allS (atomF (rInvalid q) (id : Fin 1 → Fin 1)).not ⊓
  Formula.iInf (fun j => allS
    ((atomF (rCst q j) (Sum.inl : Fin 1 → Fin 1 ⊕ Fin 1) ⊓ atomF (rCst q j) Sum.inr).imp
      (eqF Sum.inl Sum.inr))) ⊓
  Formula.iInf (fun p : {p : Fin (qConsts q).length × Fin (qConsts q).length // p.1 ≠ p.2} =>
    allS (atomF (rCst q p.1.1) (id : Fin 1 → Fin 1) ⊓ atomF (rCst q p.1.2) id).not) ⊓
  Formula.iInf (fun i => allS
    (atomF (rRel q Kind.endo i) (id : Fin (arity q i) → Fin (arity q i)) ⊓
      atomF (rRel q Kind.exo i) id).not) ⊓
  Formula.iSup (fun i => exS
    (atomF (rRel q Kind.fact i) (id : Fin (arity q i) → Fin (arity q i)))) ⊓
  Formula.iInf (fun p : {p : Fin q.schema.length × Fin q.schema.length // p.1 ≠ p.2} => allS
    (atomF (rRel q Kind.fact p.1.1)
        (Sum.inl : Fin (arity q p.1.1) → Fin (arity q p.1.1) ⊕ Fin (arity q p.1.2)) ⊓
      atomF (rRel q Kind.fact p.1.2) Sum.inr).not) ⊓
  Formula.iInf (fun i => allS
    ((atomF (rRel q Kind.fact i) (Sum.inl : Fin (arity q i) → Fin (arity q i) ⊕ Fin (arity q i)) ⊓
      atomF (rRel q Kind.fact i) Sum.inr).imp (eqF Sum.inl Sum.inr))) ⊓
  Formula.iInf (fun i => allS
    ((atomF (rRel q Kind.fact i) (id : Fin (arity q i) → Fin (arity q i))).imp
      (atomF (rRel q Kind.endo i) id)))

/-- The well-formed structures, as a decision problem. -/
noncomputable def wellFormed : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

theorem realize_wfSentence (A : Type) [(L q).Structure A] : A ⊨ wfSentence q ↔ WF q A := by
  rw [wf_iff]
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iInf,
    Formula.realize_iSup, realize_allS, realize_exS, Formula.realize_not, Formula.realize_inf,
    Formula.realize_imp, realize_atomF, realize_eqF, Function.comp_id, and_assoc]
  refine and_congr Iff.rfl (and_congr (forall_congr' fun j => forall_sum_fun
    (P := fun x y => RelMap (rCst q j) x ∧ RelMap (rCst q j) y → x = y))
    (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr
      (forall_congr' fun p => forall_sum_fun
        (P := fun x y => ¬(RelMap (rRel q Kind.fact p.1.1) x ∧ RelMap (rRel q Kind.fact p.1.2) y)))
      (and_congr (forall_congr' fun i => forall_sum_fun
        (P := fun x y => RelMap (rRel q Kind.fact i) x ∧ RelMap (rRel q Kind.fact i) y → x = y))
        Iff.rfl))))))

end WellFormed

/-! ## Facts of the schema -/

section Schema

variable (q : Param)

theorem relName_injective : Function.Injective (relName q) := by
  intro i j h
  have hn := q.schema_nodup
  unfold relName at h
  have h' : (q.schema.map Prod.fst)[i.1]'(by simp) = (q.schema.map Prod.fst)[j.1]'(by simp) := by
    simpa using h
  exact Fin.ext ((List.Nodup.getElem_inj_iff hn).1 h')

theorem qConsts_nodup : (qConsts q).Nodup := List.nodup_dedup _

theorem mem_qConsts {a : Atom} (ha : a ∈ q.Q.body) {k : Const} (hk : (Sum.inr k : Term) ∈ a.args) :
    k ∈ qConsts q := by
  unfold qConsts
  rw [List.mem_dedup, List.mem_flatMap]
  exact ⟨a, ha, List.mem_filterMap.2 ⟨Sum.inr k, hk, rfl⟩⟩

private theorem ofFn_getElem_cast {α : Type} (l : List α) (k : ℕ) (h : k = l.length) :
    List.ofFn (fun m : Fin k => l[m.1]'(h ▸ m.2)) = l := by
  subst h
  exact List.ofFn_getElem

/-- A fact over the schema whose constants are all named by an injective map `e`
is the image under `e` of a tuple of the relation of the schema it belongs to. -/
theorem exists_tuple {Δ : Type} (e : Δ → Const) (g : Fact)
    (hg : Fact.OverSchema q.schema g) (hc : ∀ c ∈ g.2, ∃ d, e d = c) :
    ∃ i, ∃ x : Fin (arity q i) → Δ, (relName q i, List.ofFn (fun m => e (x m))) = g := by
  classical
  obtain ⟨nm, args⟩ := g
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hg
  have hn : relName q i = nm := by
    show (q.schema.get i).1 = nm
    rw [hi]
  have ha : arity q i = args.length := by
    show (q.schema.get i).2 = args.length
    rw [hi]
  refine ⟨i, fun m => Classical.choose (hc _ (List.getElem_mem (lt_of_lt_of_eq m.2 ha))), ?_⟩
  rw [hn]
  congr 1
  conv_rhs => rw [← ofFn_getElem_cast args (arity q i) ha]
  congr 1
  funext m
  exact Classical.choose_spec (hc _ (List.getElem_mem (lt_of_lt_of_eq m.2 ha)))

end Schema

/-! ## The encoding -/

section Encoding

variable (q : Param)

/-- The facts of kind `s` of an instance. -/
def kindFacts (I : Instance) : Kind → List Fact
  | Kind.endo => I.endo
  | Kind.exo => I.exo
  | Kind.fact => [I.fact]

/-- All the facts listed in an instance. -/
def allFacts (I : Instance) : List Fact := I.endo ++ I.exo ++ [I.fact]

/-- The constants occurring in the facts of an instance, without repetitions. -/
def adomList (I : Instance) : List Const := ((allFacts I).flatMap Prod.snd).dedup

/-- A constant larger than every constant of the instance and of the query. -/
def fresh (I : Instance) : ℕ := (qConsts q).sum + (adomList I).sum + 1

/-- The constant an element of the universe `Fin (size I)` stands for: the
element `j` stands for the `j`-th constant of `adomList I`, and the remaining
(padding) elements stand for pairwise distinct constants larger than every
constant of the instance and of the query. -/
def elemConst (I : Instance) (j : Fin (size I)) : Const :=
  if h : j.1 < (adomList I).length then (adomList I)[j.1] else fresh q I + j.1

/-- The encoder: the relations of the encoded instance. -/
def encRel (I : Instance) {n : ℕ} : Rel q n → (Fin n → Fin (size I)) → Bool
  | Rel.rel s i h, x =>
    decide ((relName q i, List.ofFn (fun m : Fin (arity q i) => elemConst q I (x (Fin.cast h m))))
      ∈ kindFacts I s)
  | Rel.cst j h, x => decide (elemConst q I (x ⟨0, by omega⟩) = (qConsts q)[j])
  | Rel.invalid _, _ => !(allFacts I).all (fun g => decide ((g.1, g.2.length) ∈ q.schema))

/-- The encoding of instances: universe `Fin (size I)`, relations `encRel`. -/
def encoding : Encoding (L q) Instance where
  size := Problem.size
  Univ I := Fin (Problem.size I)
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool I {_} R x := encRel q I R x
  card_le := ⟨1, 1, fun I => by simp⟩
  le_card := ⟨1, 1, fun I => by simp⟩

theorem encoding_size : (encoding q).size = Problem.size := rfl

/-- The constant an element of an encoded instance stands for. -/
def encConst (I : Instance) : (encoding q).Univ I → Const := elemConst q I

variable {q}

theorem size_pos (I : Instance) : 0 < size I := by
  unfold size factSize
  omega

theorem mem_allFacts_of_kind {I : Instance} {s : Kind} {g : Fact} (h : g ∈ kindFacts I s) :
    g ∈ allFacts I := by
  unfold allFacts
  cases s <;> simp_all [kindFacts]

theorem mem_adomList {I : Instance} {g : Fact} (hg : g ∈ allFacts I) {c : Const} (hc : c ∈ g.2) :
    c ∈ adomList I := by
  unfold adomList
  rw [List.mem_dedup, List.mem_flatMap]
  exact ⟨g, hg, hc⟩

theorem adomList_length_le (I : Instance) : (adomList I).length ≤ size I := by
  have h1 : (adomList I).length ≤ ((allFacts I).flatMap Prod.snd).length :=
    (List.dedup_sublist _).length_le
  have h2 : ((allFacts I).flatMap Prod.snd).length ≤ ((allFacts I).map factSize).sum := by
    rw [List.length_flatMap]
    refine List.sum_le_sum fun g _ => ?_
    unfold factSize
    omega
  have h3 : ((allFacts I).map factSize).sum = size I := by
    simp [allFacts, size, Nat.add_assoc]
  omega

theorem lt_fresh_of_mem_adomList {I : Instance} {c : Const} (hc : c ∈ adomList I) :
    c < fresh q I := by
  have : c ≤ (adomList I).sum := List.le_sum_of_mem hc
  unfold fresh
  exact Nat.lt_succ_of_le (le_trans this (Nat.le_add_left _ _))

theorem lt_fresh_of_mem_qConsts (I : Instance) {c : Const} (hc : c ∈ qConsts q) :
    c < fresh q I := by
  have : c ≤ (qConsts q).sum := List.le_sum_of_mem hc
  unfold fresh
  exact Nat.lt_succ_of_le (le_trans this (Nat.le_add_right _ _))

theorem elemConst_injective (I : Instance) : Function.Injective (elemConst q I) := by
  intro j j' h
  unfold elemConst at h
  by_cases hj : j.1 < (adomList I).length <;> by_cases hj' : j'.1 < (adomList I).length <;>
    simp only [hj, hj', dite_true, dite_false] at h
  · exact Fin.ext ((List.Nodup.getElem_inj_iff (List.nodup_dedup _)).1 h)
  · have := lt_fresh_of_mem_adomList (q := q) (List.getElem_mem hj)
    exact absurd h (ne_of_lt (lt_of_lt_of_le this (Nat.le_add_right _ _)))
  · have := lt_fresh_of_mem_adomList (q := q) (List.getElem_mem hj')
    exact absurd h.symm (ne_of_lt (lt_of_lt_of_le this (Nat.le_add_right _ _)))
  · exact Fin.ext (Nat.add_left_cancel h)

theorem elemConst_surj {I : Instance} {c : Const} (hc : c ∈ adomList I) :
    ∃ j, elemConst q I j = c := by
  have hlt := List.idxOf_lt_length_iff.2 hc
  refine ⟨⟨(adomList I).idxOf c, lt_of_lt_of_le hlt (adomList_length_le I)⟩, ?_⟩
  simp only [elemConst, hlt, dite_true]
  exact List.getElem_idxOf hlt

theorem enc_relMap_rel (I : Instance) (s : Kind) (i : Fin q.schema.length)
    (x : Fin (arity q i) → (encoding q).Univ I) :
    RelMap (rRel q s i) x ↔
      (relName q i, List.ofFn (fun m => elemConst q I (x m))) ∈ kindFacts I s := by
  rw [Encoding.relMap_iff]
  exact decide_eq_true_iff

theorem enc_relMap_cst (I : Instance) (j : Fin (qConsts q).length)
    (x : Fin 1 → (encoding q).Univ I) :
    RelMap (rCst q j) x ↔ elemConst q I (x 0) = (qConsts q)[j] := by
  rw [Encoding.relMap_iff]
  exact decide_eq_true_iff

theorem enc_relMap_invalid (I : Instance) (x : Fin 1 → (encoding q).Univ I) :
    RelMap (rInvalid q) x ↔ ¬ ∀ g ∈ allFacts I, Fact.OverSchema q.schema g := by
  rw [Encoding.relMap_iff]
  change (!(allFacts I).all (fun g => decide ((g.1, g.2.length) ∈ q.schema))) = true ↔ _
  rw [Bool.not_eq_true', ← Bool.not_eq_true, List.all_eq_true]
  simp [Fact.OverSchema]

theorem enc_exists_tuple {I : Instance} {g : Fact} (hg : g ∈ allFacts I)
    (hs : Fact.OverSchema q.schema g) :
    ∃ i, ∃ x : Fin (arity q i) → (encoding q).Univ I,
      (relName q i, List.ofFn (fun m => elemConst q I (x m))) = g :=
  exists_tuple q (elemConst q I) g hs fun _ hc => elemConst_surj (mem_adomList hg hc)

theorem enc_strConst (I : Instance) (k : Const) (hk : k ∈ qConsts q) (j : (encoding q).Univ I) :
    natConst k (elemConst q I j) ↔ StrConst q ((encoding q).Univ I) k j := by
  unfold natConst StrConst
  constructor
  · rintro rfl
    obtain ⟨m, hm⟩ := List.mem_iff_get.1 hk
    exact ⟨m, hm, (enc_relMap_cst I m _).2 (by simpa using hm.symm)⟩
  · rintro ⟨m, rfl, hm⟩
    rw [enc_relMap_cst] at hm
    simpa using hm.symm

theorem enc_strFacts {I : Instance} [Fintype ((encoding q).Univ I)]
    (hI : ∀ g ∈ allFacts I, Fact.OverSchema q.schema g) (s : Kind) :
    (strFacts q ((encoding q).Univ I) s).image (renFact (encConst q I)) =
      (kindFacts I s).toFinset := by
  ext g
  rw [Finset.mem_image, List.mem_toFinset]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨i, x, hx, rfl⟩ := (mem_strFacts q _ s g).1 hg
    rw [enc_relMap_rel] at hx
    rw [renFact_ofFn]
    exact hx
  · intro hg
    obtain ⟨i, x, hx⟩ := enc_exists_tuple (mem_allFacts_of_kind hg) (hI g (mem_allFacts_of_kind hg))
    refine ⟨(relName q i, List.ofFn x), (mem_strFacts q _ s _).2 ⟨i, x, ?_, rfl⟩, ?_⟩
    · rw [enc_relMap_rel, hx]
      exact hg
    · rw [renFact_ofFn]
      exact hx

end Encoding

/-! ## The count of a structure that names a concrete database -/

section Transfer

variable (q)

/-- If an injective naming `e` of the elements of a finite structure by constants
maps its facts of kinds `endo`, `exo`, `fact` to `Dn`, `Dx`, `{f}`, and agrees with
the marking of the constants of the query, the count of the structure is the
concrete count of `(Dn, Dx, f)`. -/
theorem countOn_eq {A : Type} [(L q).Structure A] [Finite A] [Nonempty A] (e : A → Const)
    (he : Function.Injective e)
    (hκ : ∀ a ∈ q.Q.body, ∀ k, (Sum.inr k : Term) ∈ a.args → ∀ d,
      natConst k (e d) ↔ StrConst q A k d)
    (Dn Dx : Finset Fact) (f : Fact)
    (hn : ∀ _ : Fintype A, (strFacts q A Kind.endo).image (renFact e) = Dn)
    (hx : ∀ _ : Fintype A, (strFacts q A Kind.exo).image (renFact e) = Dx)
    (hf : ∀ _ : Fintype A, (strFacts q A Kind.fact).image (renFact e) = {f}) :
    countOn q A = gCount q natConst Dn Dx f := by
  unfold countOn
  rw [dite_eq_left ‹Finite A›, ← hn (Fintype.ofFinite A), ← hx (Fintype.ofFinite A),
    ← Finset.sum_singleton (fun g => gCount q natConst _ _ g) f, ← hf (Fintype.ofFinite A),
    Finset.sum_image fun _ _ _ _ h => renFact_injective he h]
  refine Finset.sum_congr rfl fun g _ => ?_
  exact (@gCount_ren A Const q (fun a b => Classical.propDecidable (a = b)) _ e he
    (Function.invFun e) (Function.leftInverse_invFun he) _ _ hκ _ _ _).symm

end Transfer

/-! ## Faithfulness of the encoding -/

section Faithful

variable {q}

theorem overSchema_of_valid {I : Instance} (h : Valid q I) :
    ∀ g ∈ allFacts I, Fact.OverSchema q.schema g := by
  intro g hg
  unfold allFacts at hg
  rcases List.mem_append.1 hg with hg | hg
  · exact h.1 g hg
  · rw [List.mem_singleton] at hg
    subst hg
    exact h.1 _ (List.mem_append_left _ h.2.2)

theorem wf_of_valid {I : Instance} (h : Valid q I) : WF q ((encoding q).Univ I) where
  noInvalid x hx := (enc_relMap_invalid I x).1 hx (overSchema_of_valid h)
  cstUnique j x y hxy := by
    rw [enc_relMap_cst, enc_relMap_cst] at hxy
    have h0 : x 0 = y 0 := elemConst_injective I (hxy.1.trans hxy.2.symm)
    funext m
    rwa [Subsingleton.elim m 0]
  cstDisj p x hx := by
    rw [enc_relMap_cst, enc_relMap_cst] at hx
    exact p.2 (Fin.ext ((List.Nodup.getElem_inj_iff (qConsts_nodup q)).1 (hx.1.symm.trans hx.2)))
  disj i x hx := by
    rw [enc_relMap_rel, enc_relMap_rel] at hx
    exact Finset.disjoint_left.1 h.2.1 (List.mem_toFinset.2 hx.1) (List.mem_toFinset.2 hx.2)
  factEx := by
    obtain ⟨i, x, hx⟩ := enc_exists_tuple (q := q) (I := I) (g := I.fact) (by simp [allFacts])
      (overSchema_of_valid h _ (by simp [allFacts]))
    exact ⟨i, x, (enc_relMap_rel I _ i x).2 (by rw [hx]; simp [kindFacts])⟩
  factRel p x y hxy := by
    rw [enc_relMap_rel, enc_relMap_rel] at hxy
    simp only [kindFacts, List.mem_singleton] at hxy
    have h1 := congrArg Prod.fst (hxy.1.trans hxy.2.symm)
    exact p.2 (relName_injective q h1)
  factTuple i x y hxy := by
    rw [enc_relMap_rel, enc_relMap_rel] at hxy
    simp only [kindFacts, List.mem_singleton] at hxy
    have := List.ofFn_injective (congrArg Prod.snd (hxy.1.trans hxy.2.symm))
    funext m
    exact elemConst_injective I (congrFun this m)
  factEndo i x hx := by
    rw [enc_relMap_rel] at hx ⊢
    simp only [kindFacts, List.mem_singleton] at hx
    rw [hx]
    exact h.2.2

theorem not_wf_of_not_valid {I : Instance} (h : ¬ Valid q I) : ¬ WF q ((encoding q).Univ I) := by
  intro hw
  by_cases hs : ∀ g ∈ allFacts I, Fact.OverSchema q.schema g
  · apply h
    refine ⟨fun g hg => hs g (by unfold allFacts; exact List.mem_append_left _ hg), ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro g hn hx
      rw [List.mem_toFinset] at hn hx
      obtain ⟨i, x, hgx⟩ := enc_exists_tuple (q := q) (I := I) (g := g) (by simp [allFacts, hn])
        (hs g (by simp [allFacts, hn]))
      exact hw.disj i x ⟨(enc_relMap_rel I _ i x).2 (by rw [hgx]; exact hn),
        (enc_relMap_rel I _ i x).2 (by rw [hgx]; exact hx)⟩
    · by_contra hf
      obtain ⟨i, x, hgx⟩ := enc_exists_tuple (q := q) (I := I) (g := I.fact) (by simp [allFacts])
        (hs _ (by simp [allFacts]))
      have := hw.factEndo i x ((enc_relMap_rel I _ i x).2 (by rw [hgx]; simp [kindFacts]))
      rw [enc_relMap_rel, hgx] at this
      exact hf this
  · exact hw.noInvalid (fun _ => ⟨0, size_pos I⟩) ((enc_relMap_invalid I _).2 hs)

variable (q)

/-- The encoding is faithful: the concrete count of an instance is the count of
the restricted problem on its encoding. -/
theorem faithful :
    (encoding q).CountFaithful (Problem.count q) ((problem q).restrict (wfSentence q)) := by
  intro I
  by_cases hV : Valid q I
  · have hwf := wf_of_valid hV
    rw [CountingProblem.restrict_of_realize _ _ _ ((realize_wfSentence q _).2 hwf)]
    change _ = countOn q ((encoding q).Univ I)
    rw [count_eq q I hV]
    have hS := overSchema_of_valid hV
    have : Nonempty ((encoding q).Univ I) := ⟨⟨0, size_pos I⟩⟩
    refine (countOn_eq q (encConst q I) (elemConst_injective I)
      (fun a ha k hk d => enc_strConst I k (mem_qConsts q ha hk) d) _ _ _
      (fun _ => enc_strFacts hS Kind.endo) (fun _ => enc_strFacts hS Kind.exo)
      (fun _ => ?_)).symm
    rw [enc_strFacts hS Kind.fact]
    simp [kindFacts]
  · rw [CountingProblem.restrict_of_not_realize _ _ _
      (fun h => not_wf_of_not_valid hV ((realize_wfSentence q _).1 h))]
    unfold Problem.count
    rw [ite_eq_right hV]

end Faithful

/-! ## The decoder -/

section Decoding

variable {q}

/-- All the tuples `Fin k → Fin S.card` of elements of a presented structure, as
a list: the `S.card ^ k` tuples, listed through the bijection
`finFunctionFinEquiv` between tuples and numbers below `S.card ^ k` (the digits
of the number in base `S.card`). -/
def allTuples (S : FinPresentation (L q)) (k : ℕ) : List (Fin k → Fin S.card) :=
  (List.finRange (S.card ^ k)).map (fun c => finFunctionFinEquiv.symm c)

theorem mem_allTuples (S : FinPresentation (L q)) {k : ℕ} (x : Fin k → Fin S.card) :
    x ∈ allTuples S k :=
  List.mem_map.2 ⟨finFunctionFinEquiv x, List.mem_finRange _, Equiv.symm_apply_apply _ _⟩

instance decRelMap (S : FinPresentation (L q)) {n : ℕ} (R : (L q).Relations n)
    (x : Fin n → Fin S.card) : Decidable (RelMap R x) :=
  inferInstanceAs (Decidable (S.relBool R x = true))

/-- `WF`, with the pairs of distinct positions quantified one position at a time. -/
theorem wf_iff' (A : Type) [(L q).Structure A] :
    WF q A ↔
      (∀ x : Fin 1 → A, ¬ RelMap (rInvalid q) x) ∧
      (∀ j (x y : Fin 1 → A), RelMap (rCst q j) x ∧ RelMap (rCst q j) y → x = y) ∧
      (∀ j j' : Fin (qConsts q).length, j ≠ j' →
        ∀ x : Fin 1 → A, ¬ (RelMap (rCst q j) x ∧ RelMap (rCst q j') x)) ∧
      (∀ i (x : Fin (arity q i) → A),
        ¬ (RelMap (rRel q Kind.endo i) x ∧ RelMap (rRel q Kind.exo i) x)) ∧
      (∃ i, ∃ x : Fin (arity q i) → A, RelMap (rRel q Kind.fact i) x) ∧
      (∀ i i' : Fin q.schema.length, i ≠ i' →
        ∀ (x : Fin (arity q i) → A) (y : Fin (arity q i') → A),
        ¬ (RelMap (rRel q Kind.fact i) x ∧ RelMap (rRel q Kind.fact i') y)) ∧
      (∀ i (x y : Fin (arity q i) → A),
        RelMap (rRel q Kind.fact i) x ∧ RelMap (rRel q Kind.fact i) y → x = y) ∧
      (∀ i (x : Fin (arity q i) → A),
        RelMap (rRel q Kind.fact i) x → RelMap (rRel q Kind.endo i) x) := by
  rw [wf_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ (and_congr Iff.rfl
    (and_congr Iff.rfl (and_congr ?_ Iff.rfl)))))
  · exact ⟨fun h j j' hj x => h ⟨(j, j'), hj⟩ x, fun h p x => h p.1.1 p.1.2 p.2 x⟩
  · exact ⟨fun h i i' hi x y => h ⟨(i, i'), hi⟩ x y, fun h p x y => h p.1.1 p.1.2 p.2 x y⟩

set_option synthInstance.maxSize 4096 in
/-- `WF` on a presented structure is decided by enumerating the positions of
the schema and of the constants of the query, and the tuples of elements of
the arities of the schema. -/
instance decWF (S : FinPresentation (L q)) : Decidable (WF q (Fin S.card)) :=
  decidable_of_iff _ (wf_iff' (Fin S.card)).symm

variable (S : FinPresentation (L q))

/-- The constant an element of a presented structure stands for: the `m`-th
constant of `qConsts q` if the element is marked by it (the first such `m`), and
otherwise a constant larger than every constant of the query, distinct for
distinct elements. -/
def decConst (j : Fin S.card) : Const :=
  match (List.finRange (qConsts q).length).find? (fun m => S.relBool (rCst q m) ![j]) with
  | some m => (qConsts q)[m]
  | none => (qConsts q).sum + 1 + j.1

/-- The facts of kind `s` of a presented structure, with elements named by
`decConst`. -/
def decFacts (s : Kind) : List Fact :=
  (List.finRange q.schema.length).flatMap (fun i =>
    ((allTuples S (arity q i)).filter (fun x => S.relBool (rRel q s i) x)).map
      (fun x => (relName q i, List.ofFn (fun m => decConst S (x m)))))

/-- The decoder: on a nonempty well-formed presentation, the instance whose
endogenous and exogenous facts are those of the structure and whose fact `f` is
the fact marked as `f`; `none` otherwise. -/
def decode : Option Instance :=
  if 0 < S.card ∧ WF q (Fin S.card) then
    match decFacts S Kind.fact with
    | f :: _ => some ⟨decFacts S Kind.endo, decFacts S Kind.exo, f⟩
    | [] => none
  else none

theorem mem_decFacts (s : Kind) (g : Fact) :
    g ∈ decFacts S s ↔ ∃ i, ∃ x : Fin (arity q i) → Fin S.card,
      RelMap (rRel q s i) x ∧ (relName q i, List.ofFn (fun m => decConst S (x m))) = g := by
  simp only [decFacts, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, FinPresentation.relMap_iff]
  constructor
  · rintro ⟨i, x, ⟨-, hx⟩, rfl⟩
    exact ⟨i, x, hx, rfl⟩
  · rintro ⟨i, x, hx, rfl⟩
    exact ⟨i, x, ⟨mem_allTuples S x, hx⟩, rfl⟩

variable {S}

theorem decConst_of_mem (hw : WF q (Fin S.card)) {j : Fin S.card} {m : Fin (qConsts q).length}
    (hm : RelMap (rCst q m) ![j]) : decConst S j = (qConsts q)[m] := by
  unfold decConst
  cases hf : (List.finRange (qConsts q).length).find? (fun m => S.relBool (rCst q m) ![j]) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd ((FinPresentation.relMap_iff S _ _).1 hm) (by simpa using hf m (List.mem_finRange m))
  | some m' =>
    have hm' : RelMap (rCst q m') ![j] := (FinPresentation.relMap_iff S _ _).2 (List.find?_some (p := fun m => S.relBool (rCst q m) ![j]) hf)
    by_cases he : m' = m
    · subst he
      rfl
    · exact absurd ⟨hm', hm⟩ (hw.cstDisj ⟨(m', m), he⟩ ![j])

theorem decConst_of_not_mem {j : Fin S.card} (hm : ∀ m, ¬ RelMap (rCst q m) ![j]) :
    decConst S j = (qConsts q).sum + 1 + j.1 := by
  unfold decConst
  cases hf : (List.finRange (qConsts q).length).find? (fun m => S.relBool (rCst q m) ![j]) with
  | none => rfl
  | some m' =>
    exact absurd ((FinPresentation.relMap_iff S _ _).2 (List.find?_some (p := fun m => S.relBool (rCst q m) ![j]) hf)) (hm m')

theorem lt_of_mem_qConsts {k : Const} (hk : k ∈ qConsts q) (j : ℕ) : k < (qConsts q).sum + 1 + j := by
  have : k ≤ (qConsts q).sum := List.le_sum_of_mem hk
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le this) (Nat.le_add_right _ _)

theorem decConst_injective (hw : WF q (Fin S.card)) : Function.Injective (decConst S) := by
  intro j j' h
  by_cases hj : ∃ m, RelMap (rCst q m) ![j] <;> by_cases hj' : ∃ m, RelMap (rCst q m) ![j']
  · obtain ⟨m, hm⟩ := hj
    obtain ⟨m', hm'⟩ := hj'
    rw [decConst_of_mem hw hm, decConst_of_mem hw hm'] at h
    have hmm : m = m' := Fin.ext ((List.Nodup.getElem_inj_iff (qConsts_nodup q)).1 h)
    subst hmm
    have := hw.cstUnique m ![j] ![j'] ⟨hm, hm'⟩
    simpa using congrFun this 0
  · obtain ⟨m, hm⟩ := hj
    rw [decConst_of_mem hw hm, decConst_of_not_mem (not_exists.1 hj')] at h
    exact absurd h (ne_of_lt (lt_of_mem_qConsts (List.getElem_mem _) _))
  · obtain ⟨m', hm'⟩ := hj'
    rw [decConst_of_not_mem (not_exists.1 hj), decConst_of_mem hw hm'] at h
    exact absurd h.symm (ne_of_lt (lt_of_mem_qConsts (List.getElem_mem _) _))
  · rw [decConst_of_not_mem (not_exists.1 hj), decConst_of_not_mem (not_exists.1 hj')] at h
    exact Fin.ext (Nat.add_left_cancel h)

theorem dec_strConst (hw : WF q (Fin S.card)) (k : Const) (hk : k ∈ qConsts q) (j : Fin S.card) :
    natConst k (decConst S j) ↔ StrConst q (Fin S.card) k j := by
  unfold natConst StrConst
  constructor
  · intro h
    by_cases hj : ∃ m, RelMap (rCst q m) ![j]
    · obtain ⟨m, hm⟩ := hj
      exact ⟨m, by rw [h, decConst_of_mem hw hm], hm⟩
    · rw [decConst_of_not_mem (not_exists.1 hj)] at h
      exact absurd h (ne_of_lt (lt_of_mem_qConsts hk _))
  · rintro ⟨m, rfl, hm⟩
    exact (decConst_of_mem hw hm).symm

theorem dec_strFacts [Fintype (Fin S.card)] (s : Kind) :
    (strFacts q (Fin S.card) s).image (renFact (decConst S)) = (decFacts S s).toFinset := by
  ext g
  rw [Finset.mem_image, List.mem_toFinset, mem_decFacts]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨i, x, hx, rfl⟩ := (mem_strFacts q _ s g).1 hg
    exact ⟨i, x, hx, (renFact_ofFn _ _ _).symm⟩
  · rintro ⟨i, x, hx, rfl⟩
    exact ⟨_, (mem_strFacts q _ s _).2 ⟨i, x, hx, rfl⟩, renFact_ofFn _ _ _⟩

theorem decFacts_overSchema (s : Kind) {g : Fact} (hg : g ∈ decFacts S s) :
    Fact.OverSchema q.schema g := by
  obtain ⟨i, x, -, rfl⟩ := (mem_decFacts S s g).1 hg
  unfold Fact.OverSchema
  simp only [List.length_ofFn]
  exact List.get_mem q.schema i

theorem decFacts_fact_eq (hw : WF q (Fin S.card)) {g g' : Fact} (hg : g ∈ decFacts S Kind.fact)
    (hg' : g' ∈ decFacts S Kind.fact) : g = g' := by
  obtain ⟨i, x, hx, rfl⟩ := (mem_decFacts S _ g).1 hg
  obtain ⟨i', x', hx', rfl⟩ := (mem_decFacts S _ g').1 hg'
  by_cases hi : i = i'
  · subst hi
    rw [hw.factTuple i x x' ⟨hx, hx'⟩]
  · exact absurd ⟨hx, hx'⟩ (hw.factRel ⟨(i, i'), hi⟩ x x')

theorem decode_valid (hw : WF q (Fin S.card)) {f : Fact} (hf : f ∈ decFacts S Kind.fact) :
    Valid q ⟨decFacts S Kind.endo, decFacts S Kind.exo, f⟩ := by
  refine ⟨fun g hg => ?_, ?_, ?_⟩
  · rcases List.mem_append.1 hg with hg | hg
    · exact decFacts_overSchema _ hg
    · exact decFacts_overSchema _ hg
  · rw [Finset.disjoint_left]
    intro g hn hx
    rw [List.mem_toFinset] at hn hx
    obtain ⟨i, x, hxn, rfl⟩ := (mem_decFacts S _ g).1 hn
    obtain ⟨i', x', hxx, he⟩ := (mem_decFacts S _ _).1 hx
    have h1 := congrArg Prod.fst he
    have hi : i' = i := relName_injective q h1
    subst hi
    have := List.ofFn_injective (congrArg Prod.snd he)
    have hxx' : x' = x := funext fun m => decConst_injective hw (congrFun this m)
    subst hxx'
    exact hw.disj i' x' ⟨hxn, hxx⟩
  · obtain ⟨i, x, hx, rfl⟩ := (mem_decFacts S _ f).1 hf
    exact (mem_decFacts S _ _).2 ⟨i, x, hw.factEndo i x hx, rfl⟩

variable (q)

/-- The decoding of well-formed structures into instances. -/
def decoding : CountDecoding (L q) (wellFormed q) (Problem.count q) (problem q) where
  dec := decode
  sound S I hI := by
    unfold decode at hI
    by_cases hc : 0 < S.card ∧ WF q (Fin S.card)
    swap
    · rw [ite_eq_right hc] at hI
      cases hI
    rw [ite_eq_left hc] at hI
    obtain ⟨hpos, hw⟩ := hc
    cases hfl : decFacts S Kind.fact with
    | nil => rw [hfl] at hI; cases hI
    | cons f rest =>
      rw [hfl] at hI
      cases hI
      have hfm : f ∈ decFacts S Kind.fact := by rw [hfl]; exact List.mem_cons_self ..
      have hV := decode_valid hw hfm
      rw [count_eq q _ hV]
      have : Nonempty (Fin S.card) := ⟨⟨0, hpos⟩⟩
      refine (countOn_eq q (decConst S) (decConst_injective hw)
        (fun a ha k hk d => dec_strConst hw k (mem_qConsts q ha hk) d) _ _ _
        (fun _ => dec_strFacts Kind.endo) (fun _ => dec_strFacts Kind.exo)
        (fun _ => ?_)).symm
      rw [dec_strFacts Kind.fact]
      ext g
      rw [List.mem_toFinset, Finset.mem_singleton]
      exact ⟨fun hg => decFacts_fact_eq hw hg hfm, fun hg => hg ▸ hfm⟩
  total S hpos hW := by
    have hw : WF q (Fin S.card) := (realize_wfSentence q _).1 hW
    unfold decode
    rw [ite_eq_left ⟨hpos, hw⟩]
    obtain ⟨i, x, hx⟩ := hw.factEx
    have hm : (relName q i, List.ofFn (fun m => decConst S (x m))) ∈ decFacts S Kind.fact :=
      (mem_decFacts S _ _).2 ⟨i, x, hx, rfl⟩
    cases hfl : decFacts S Kind.fact with
    | nil => rw [hfl] at hm; cases hm
    | cons f rest => rfl

end Decoding

end Spec

/-- **Theorem 3.3**, on finite structures: for every parameter, the problem
restricted to well-formed structures is `#P`-hard under one-call reductions. -/
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.SharpP.OneCallHard ((Spec.problem q).restrict (Spec.wfSentence q))
