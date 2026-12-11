import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Exponential.Classes

/-!
# The variable-minimization problems for CRPQs and UCRPQs, on finite structures

Figueira, Morvan, Romero, *Minimizing Conjunctive Regular Path Queries*, Theorem 7.2
(lower bounds): the variable-minimization problems for CRPQs and for UCRPQs are
ExpSpace-hard.

This file states the result with the `DescriptiveComplexity` library. An instance of
`Problem.Instance` (an alphabet size `n`, a UCRPQ `Γ` and a bound `k`) is encoded as a
finite structure of the relational vocabulary `Language.crpqVM`:

* the letters `0, …, n-1` are elements marked `letter`, ordered by `before`; one more
  element, not marked, stands for every letter `≥ n` (a letter outside the alphabet);
* the bound `k`, capped at the number of variables of `Γ`, is the number of elements
  marked `bnd`; the arity of `Γ`, capped at one more than the total length of the output
  tuples, is the number of elements marked `ar`;
* every disjunct of `Γ` is an element marked `disj`; every entry of its output tuple is
  an element `p` with `posOf p d`, the entries being ordered by `before`, and
  `outVar p x` names its variable `x`; every atom of the disjunct is an element `α` with
  `atomOf α d`, `src α x` and `tgt α y`;
* variables and NFA states are elements; the NFA of an atom `α` is given by
  `init α s`, `final α s` and `trans α s z s'` (a transition from `s` to `s'` reading the
  letter `z`);
* finally, `Problem.size` isolated padding elements make the universe as large as the
  instance's size.

The abstract problem `Spec.problem q` holds on a structure when it represents
(`Spec.Represents`) some yes-instance; the well-formedness sentence `Spec.wfSentence`
states that `before` orders the letters and the output entries of each disjunct, and that
output entries and atoms have exactly one variable, source and target.
-/

namespace FirstOrder.Language

/-- The relational vocabulary of instances of the variable-minimization problem: an
alphabet, a bound, an arity, and a union of CRPQs whose atoms carry NFAs. -/
fo_language crpqVM with cv where
  /-- `letter z`: `z` is a letter of the alphabet. -/
  letter : 1
  /-- `bnd x`: `x` is one of the elements counting the bound `k` in unary. -/
  bnd : 1
  /-- `ar x`: `x` is one of the elements counting the arity in unary. -/
  ar : 1
  /-- `disj d`: `d` is a disjunct (a CRPQ) of the query. -/
  disj : 1
  /-- `before x y`: `x` comes before `y`, among letters or among the output entries of
  one disjunct. -/
  before : 2
  /-- `posOf p d`: `p` is an entry of the output tuple of the disjunct `d`. -/
  posOf : 2
  /-- `outVar p x`: the output entry `p` is the variable `x`. -/
  outVar : 2
  /-- `atomOf α d`: `α` is an atom of the disjunct `d`. -/
  atomOf : 2
  /-- `src α x`: the source variable of the atom `α` is `x`. -/
  src : 2
  /-- `tgt α y`: the target variable of the atom `α` is `y`. -/
  tgt : 2
  /-- `init α s`: `s` is an initial state of the NFA of the atom `α`. -/
  init : 2
  /-- `final α s`: `s` is a final state of the NFA of the atom `α`. -/
  final : 2
  /-- `trans α s z s'`: the NFA of the atom `α` has a transition from `s` to `s'`
  reading the letter `z`. -/
  trans : 4

end FirstOrder.Language

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

fo_predicates Language.crpqVM cv

/-! ## Variables and states of a query -/

/-- The states of an NFA: those occurring in its transitions or its lists of initial and
final states. -/
def nfaStates (M : Problem.NFAData) : Finset ℕ :=
  (M.transitions.map (·.1)).toFinset ∪ (M.transitions.map (·.2.2)).toFinset ∪
    M.initial.toFinset ∪ M.final.toFinset

/-- The union of a list of finite sets. -/
def unionAll : List (Finset ℕ) → Finset ℕ
  | [] => ∅
  | s :: l => s ∪ unionAll l

/-- Membership in a union of a list of finite sets. -/
theorem mem_unionAll {x : ℕ} : ∀ {l : List (Finset ℕ)}, x ∈ unionAll l ↔ ∃ s ∈ l, x ∈ s
  | [] => by simp [unionAll]
  | s :: l => by simp [unionAll, mem_unionAll]

/-- The size of a union is at most the sum of the sizes. -/
theorem card_unionAll_le : ∀ l : List (Finset ℕ), (unionAll l).card ≤ (l.map Finset.card).sum
  | [] => by simp [unionAll]
  | s :: l => by
    simp only [unionAll, List.map_cons, List.sum_cons]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left (card_unionAll_le l) _)

/-- The states of the NFAs of the atoms of a CRPQ. -/
def crpqStates (γ : Problem.CRPQ) : Finset ℕ :=
  unionAll (γ.atoms.map fun a => nfaStates a.lang)

/-- The variables of a UCRPQ: those of its disjuncts. -/
def allVars (Γ : Problem.UCRPQ) : Finset ℕ :=
  unionAll (Γ.disjuncts.map Problem.CRPQ.vars)

/-- The NFA states of a UCRPQ: those of the atoms of its disjuncts. -/
def allStates (Γ : Problem.UCRPQ) : Finset ℕ :=
  unionAll (Γ.disjuncts.map crpqStates)

/-- Membership in the variables of a UCRPQ. -/
theorem mem_allVars {Γ : Problem.UCRPQ} {x : ℕ} :
    x ∈ allVars Γ ↔ ∃ γ ∈ Γ.disjuncts, x ∈ γ.vars := by
  simp [allVars, mem_unionAll]

/-- Membership in the NFA states of a UCRPQ. -/
theorem mem_allStates {Γ : Problem.UCRPQ} {s : ℕ} :
    s ∈ allStates Γ ↔ ∃ γ ∈ Γ.disjuncts, ∃ a ∈ γ.atoms, s ∈ nfaStates a.lang := by
  simp [allStates, crpqStates, mem_unionAll]

/-! ## Reading a structure -/

section Reading

variable {A : Type} [Language.crpqVM.Structure A]

open Classical in
/-- The letter denoted by an element, for an alphabet of size `n`: the number of letters
before it if it is a letter, and `n` (a letter outside the alphabet) otherwise. -/
noncomputable def letterVal (n : ℕ) (z : A) : ℕ :=
  if CVLetter z then Nat.card {y : A // CVLetter y ∧ CVBefore y z} else n

/-- The element `α` represents the atom `a`, the variables of the query being the
elements `V x` and the NFA states the elements `τ s`: `α` has source `V a.src` and target
`V a.tgt`, and its initial states, final states and transitions are the images of those
of the NFA of `a` (a letter `b` being read as `min b n`, every letter outside the alphabet
being identified). -/
structure AtomRep (n : ℕ) (V τ : ℕ → A) (α : A) (a : Problem.Atom) : Prop where
  src : ∀ x, CVSrc α x ↔ x = V a.src
  tgt : ∀ y, CVTgt α y ↔ y = V a.tgt
  init : ∀ s, CVInit α s ↔ ∃ p ∈ a.lang.initial, τ p = s
  final : ∀ s, CVFinal α s ↔ ∃ p ∈ a.lang.final, τ p = s
  trans_of : ∀ s z s', CVTrans α s z s' →
    ∃ t ∈ a.lang.transitions, τ t.1 = s ∧ letterVal n z = min t.2.1 n ∧ τ t.2.2 = s'
  of_trans : ∀ t ∈ a.lang.transitions,
    ∃ z, CVTrans α (τ t.1) z (τ t.2.2) ∧ letterVal n z = min t.2.1 n

/-- The element `d` represents the CRPQ `γ`: the output entries of `d`, in the order
`before`, are the entries of the output tuple of `γ`, with the same variables; every atom
of `γ` is represented by an atom of `d`, and every atom of `d` represents an atom of
`γ`. -/
structure DisjRep (n : ℕ) (V τ : ℕ → A) (d : A) (γ : Problem.CRPQ) : Prop where
  pos : ∃ π : Fin γ.output.length → A, Function.Injective π ∧
    (∀ p, CVPosOf p d ↔ ∃ t, π t = p) ∧ (∀ t t', CVBefore (π t) (π t') ↔ t < t') ∧
    ∀ t x, CVOutVar (π t) x ↔ x = V γ.output[t]
  atoms : ∀ a ∈ γ.atoms, ∃ α, CVAtomOf α d ∧ AtomRep n V τ α a
  atoms_inv : ∀ α, CVAtomOf α d → ∃ a ∈ γ.atoms, AtomRep n V τ α a

/-- The structure `A` represents the instance `i`: it has `i.alphabetSize` letters,
`i.bound` elements marked `bnd` and `i.query.arity` elements marked `ar`; its disjuncts are
in bijection with those of the query, each representing its CRPQ, through an injective
naming `V` of the variables and an injective naming `τ` of the states. -/
structure Represents (A : Type) [Language.crpqVM.Structure A] (i : Problem.Instance) :
    Prop where
  letters : Nat.card {x : A // CVLetter x} = i.alphabetSize
  bound : Nat.card {x : A // CVBnd x} = i.bound
  arity : Nat.card {x : A // CVAr x} = i.query.arity
  rep : ∃ (δ : Fin i.query.disjuncts.length → A) (V τ : ℕ → A), Function.Injective δ ∧
    (∀ x, CVDisj x ↔ ∃ j, δ j = x) ∧ Set.InjOn V ↑(allVars i.query) ∧
    Set.InjOn τ ↑(allStates i.query) ∧
    ∀ j, DisjRep i.alphabetSize V τ (δ j) i.query.disjuncts[j]

end Reading

/-! ## Transport along isomorphisms -/

section Transport

variable {A B : Type} [Language.crpqVM.Structure A] [Language.crpqVM.Structure B]

private theorem relMap_equiv₄ (e : A ≃[Language.crpqVM] B) (r : Language.crpqVM.Relations 4)
    (a b c d : A) : RelMap r ![a, b, c, d] ↔ RelMap r ![e a, e b, e c, e d] := by
  have h := StrongHomClass.map_rel e r ![a, b, c, d]
  have hv : e ∘ ![a, b, c, d] = ![e a, e b, e c, e d] := by
    funext j
    fin_cases j <;> simp
  rw [hv] at h
  exact h.symm

private theorem letterVal_map (e : A ≃[Language.crpqVM] B) (n : ℕ) (z : A) :
    letterVal n (e z) = letterVal n z := by
  have hl : ∀ x : A, CVLetter x ↔ CVLetter (e x) := fun x => relMap_equiv₁ e cvLetter x
  unfold letterVal
  by_cases hz : CVLetter z
  · rw [ite_eq_left hz, ite_eq_left ((hl z).mp hz)]
    exact (Nat.card_congr (e.toEquiv.subtypeEquiv fun x =>
      and_congr (hl x) (relMap_equiv₂ e cvBefore x z))).symm
  · rw [ite_eq_right hz, ite_eq_right fun h => hz ((hl z).mpr h)]

private theorem exists_map (e : A ≃[Language.crpqVM] B) {P : B → Prop} :
    (∃ y, P y) ↔ ∃ x, P (e x) :=
  ⟨fun ⟨y, hy⟩ => ⟨e.symm y, by simpa using hy⟩, fun ⟨x, hx⟩ => ⟨e x, hx⟩⟩

private theorem forall_map (e : A ≃[Language.crpqVM] B) {P : B → Prop} :
    (∀ y, P y) ↔ ∀ x, P (e x) :=
  ⟨fun h x => h (e x), fun h y => by simpa using h (e.symm y)⟩

private theorem AtomRep.map (e : A ≃[Language.crpqVM] B) {n : ℕ} {V τ : ℕ → A} {α : A}
    {a : Problem.Atom} (h : AtomRep n V τ α a) : AtomRep n (e ∘ V) (e ∘ τ) (e α) a where
  src := (forall_map e).mpr fun x => by
    rw [CVSrc, ← relMap_equiv₂, Function.comp_apply, e.injective.eq_iff]
    exact h.src x
  tgt := (forall_map e).mpr fun x => by
    rw [CVTgt, ← relMap_equiv₂, Function.comp_apply, e.injective.eq_iff]
    exact h.tgt x
  init := (forall_map e).mpr fun x => by
    rw [CVInit, ← relMap_equiv₂]
    simp only [Function.comp_apply, e.injective.eq_iff]
    exact h.init x
  final := (forall_map e).mpr fun x => by
    rw [CVFinal, ← relMap_equiv₂]
    simp only [Function.comp_apply, e.injective.eq_iff]
    exact h.final x
  trans_of := (forall_map e).mpr fun s => (forall_map e).mpr fun z => (forall_map e).mpr
    fun s' hT => by
      rw [CVTrans, ← relMap_equiv₄] at hT
      obtain ⟨t, ht, h1, h2, h3⟩ := h.trans_of s z s' hT
      exact ⟨t, ht, by simp [h1], by rw [letterVal_map]; exact h2, by simp [h3]⟩
  of_trans t ht := by
    obtain ⟨z, hz, hv⟩ := h.of_trans t ht
    refine ⟨e z, ?_, by rw [letterVal_map]; exact hv⟩
    simp only [CVTrans, Function.comp_apply]
    exact (relMap_equiv₄ e cvTrans _ _ _ _).mp hz

private theorem DisjRep.map (e : A ≃[Language.crpqVM] B) {n : ℕ} {V τ : ℕ → A} {d : A}
    {γ : Problem.CRPQ} (h : DisjRep n V τ d γ) : DisjRep n (e ∘ V) (e ∘ τ) (e d) γ where
  pos := by
    obtain ⟨π, hπ, hP, hB, hO⟩ := h.pos
    refine ⟨e ∘ π, e.injective.comp hπ, (forall_map e).mpr fun p => ?_, fun t t' => ?_,
      fun t => (forall_map e).mpr fun x => ?_⟩
    · rw [CVPosOf, ← relMap_equiv₂]
      simp only [Function.comp_apply, e.injective.eq_iff]
      exact hP p
    · rw [CVBefore, Function.comp_apply, Function.comp_apply, ← relMap_equiv₂]
      exact hB t t'
    · rw [CVOutVar, Function.comp_apply, ← relMap_equiv₂, Function.comp_apply,
        e.injective.eq_iff]
      exact hO t x
  atoms a ha := by
    obtain ⟨α, hα, hr⟩ := h.atoms a ha
    exact ⟨e α, (relMap_equiv₂ e cvAtomOf α d).mp hα, hr.map e⟩
  atoms_inv := (forall_map e).mpr fun α hα => by
    obtain ⟨a, ha, hr⟩ := h.atoms_inv α ((relMap_equiv₂ e cvAtomOf α d).mpr hα)
    exact ⟨a, ha, hr.map e⟩

private theorem Represents.map (e : A ≃[Language.crpqVM] B) {i : Problem.Instance}
    (h : Represents A i) : Represents B i := by
  obtain ⟨hl, hb, ha, δ, V, τ, hδ, hD, hV, hτ, hR⟩ := h
  refine ⟨?_, ?_, ?_, e ∘ δ, e ∘ V, e ∘ τ, e.injective.comp hδ,
    (forall_map e).mpr fun x => ?_, e.injective.comp_injOn hV, e.injective.comp_injOn hτ,
    fun j => (hR j).map e⟩
  · rw [← hl]
    exact (Nat.card_congr (e.toEquiv.subtypeEquiv fun x => relMap_equiv₁ e cvLetter x)).symm
  · rw [← hb]
    exact (Nat.card_congr (e.toEquiv.subtypeEquiv fun x => relMap_equiv₁ e cvBnd x)).symm
  · rw [← ha]
    exact (Nat.card_congr (e.toEquiv.subtypeEquiv fun x => relMap_equiv₁ e cvAr x)).symm
  · rw [CVDisj, ← relMap_equiv₁]
    simp only [Function.comp_apply, e.injective.eq_iff]
    exact hD x

private theorem represents_iso (e : A ≃[Language.crpqVM] B) (i : Problem.Instance) :
    Represents A i ↔ Represents B i :=
  ⟨Represents.map e, Represents.map e.symm⟩

end Transport

/-! ## Languages of NFAs under a renaming of states -/

section NFAImage

private theorem mem_nfaStates_src {M : Problem.NFAData} {t : ℕ × ℕ × ℕ}
    (ht : t ∈ M.transitions) : t.1 ∈ nfaStates M := by
  simp only [nfaStates, Finset.mem_union, List.mem_toFinset, List.mem_map]
  exact Or.inl (Or.inl (Or.inl ⟨t, ht, rfl⟩))

private theorem mem_nfaStates_tgt {M : Problem.NFAData} {t : ℕ × ℕ × ℕ}
    (ht : t ∈ M.transitions) : t.2.2 ∈ nfaStates M := by
  simp only [nfaStates, Finset.mem_union, List.mem_toFinset, List.mem_map]
  exact Or.inl (Or.inl (Or.inr ⟨t, ht, rfl⟩))

private theorem mem_nfaStates_init {M : Problem.NFAData} {p : ℕ} (hp : p ∈ M.initial) :
    p ∈ nfaStates M := by
  simp only [nfaStates, Finset.mem_union, List.mem_toFinset]
  exact Or.inl (Or.inr hp)

private theorem mem_nfaStates_final {M : Problem.NFAData} {p : ℕ} (hp : p ∈ M.final) :
    p ∈ nfaStates M := by
  simp only [nfaStates, Finset.mem_union, List.mem_toFinset]
  exact Or.inr hp

private theorem evalFrom_subset (M : Problem.NFAData) :
    ∀ (w : List ℕ) (T : Set ℕ), T ⊆ ↑(nfaStates M) →
      M.toNFA.evalFrom T w ⊆ ↑(nfaStates M)
  | [], T, hT => by rwa [NFA.evalFrom_nil]
  | a :: w, T, hT => by
    rw [NFA.evalFrom_cons]
    refine evalFrom_subset M w _ fun q hq => ?_
    obtain ⟨p, -, hq⟩ := NFA.mem_stepSet.mp hq
    exact mem_nfaStates_tgt (t := (p, a, q)) hq

/-- An NFA whose states are the images of the states of `M` under a map `τ`, injective
on them, and whose transitions, initial and final states are the images of those of `M`,
recognizes the language of `M`. -/
theorem accepts_eq_language_of_image {σ : Type} (M : Problem.NFAData) (τ : ℕ → σ)
    (hτ : Set.InjOn τ ↑(nfaStates M)) (N : NFA ℕ σ)
    (hstep : ∀ s c s', s' ∈ N.step s c ↔
      ∃ t ∈ M.transitions, τ t.1 = s ∧ t.2.1 = c ∧ τ t.2.2 = s')
    (hstart : ∀ s, s ∈ N.start ↔ ∃ p ∈ M.initial, τ p = s)
    (hacc : ∀ s, s ∈ N.accept ↔ ∃ p ∈ M.final, τ p = s) :
    N.accepts = M.language := by
  have key : ∀ (w : List ℕ) (T : Set ℕ), T ⊆ ↑(nfaStates M) →
      N.evalFrom (τ '' T) w = τ '' (M.toNFA.evalFrom T w) := by
    intro w
    induction w with
    | nil => intro T _; simp only [NFA.evalFrom_nil]
    | cons a w ih =>
      intro T hT
      rw [NFA.evalFrom_cons, NFA.evalFrom_cons]
      have hstepSet : N.stepSet (τ '' T) a = τ '' (M.toNFA.stepSet T a) := by
        ext s'
        simp only [NFA.mem_stepSet, Set.mem_image, hstep]
        constructor
        · rintro ⟨s, ⟨p, hp, rfl⟩, t, ht, h1, h2, h3⟩
          have hp' : t.1 = p := hτ (mem_nfaStates_src ht) (hT hp) h1
          refine ⟨t.2.2, ⟨p, hp, ?_⟩, h3⟩
          change (p, a, t.2.2) ∈ M.transitions
          rw [← hp', ← h2]
          exact ht
        · rintro ⟨q, ⟨p, hp, hq⟩, rfl⟩
          exact ⟨τ p, ⟨p, hp, rfl⟩, (p, a, q), hq, rfl, rfl, rfl⟩
      rw [hstepSet]
      refine ih _ fun q hq => ?_
      obtain ⟨p, -, hq⟩ := NFA.mem_stepSet.mp hq
      exact mem_nfaStates_tgt (t := (p, a, q)) hq
  have hstart' : N.start = τ '' {p | p ∈ M.initial} := by
    ext s
    simp [hstart]
  have hinit : {p | p ∈ M.initial} ⊆ ↑(nfaStates M) := fun p hp => mem_nfaStates_init hp
  ext x
  rw [NFA.mem_accepts, Problem.NFAData.language, NFA.mem_accepts, hstart', key x _ hinit]
  constructor
  · rintro ⟨s, hs, p, hp, rfl⟩
    obtain ⟨f, hf, hfp⟩ := (hacc _).mp hs
    have : f = p := hτ (mem_nfaStates_final hf) (evalFrom_subset M x _ hinit hp) hfp
    subst this
    exact ⟨f, hf, hp⟩
  · rintro ⟨p, hp, hpx⟩
    exact ⟨τ p, (hacc _).mpr ⟨p, hp, rfl⟩, p, hpx, rfl⟩

end NFAImage

/-! ## Satisfaction of a CRPQ under a renaming of variables -/

section Transfer

/-- If every variable of `γ'` is sent by `g` to a variable of `γ`, the output tuple of `γ'`
is sent to that of `γ` and every atom of `γ'` to an atom of `γ` with the same language,
then every tuple satisfying `γ` satisfies `γ'`. -/
theorem satisfies_of_rename {γ γ' : Problem.CRPQ} (g : ℕ → ℕ)
    (hg : ∀ y ∈ γ'.vars, g y ∈ γ.vars) (hlen : γ'.output.length = γ.output.length)
    (hout : ∀ (t : ℕ) (h : t < γ.output.length) (h' : t < γ'.output.length),
      g γ'.output[t] = γ.output[t])
    (hat : ∀ a' ∈ γ'.atoms, ∃ a ∈ γ.atoms, g a'.src = a.src ∧ g a'.tgt = a.tgt ∧
      a'.lang.language = a.lang.language)
    {V : Type} {E : V → ℕ → V → Prop} {u : List V} :
    γ.Satisfies E u → γ'.Satisfies E u := by
  rintro ⟨f, hu, hA⟩
  refine ⟨fun y => f ⟨g y.1, hg y.1 y.2⟩, ?_, fun a' ha' => ?_⟩
  · rw [hu]
    refine List.ext_getElem (by simp [hlen]) fun t h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_attach]
    have ht : t < γ.output.length := by simpa using h1
    have ht' : t < γ'.output.length := by simpa using h2
    exact congrArg f (Subtype.ext (hout t ht ht').symm)
  · obtain ⟨a, ha, hs, ht, hl⟩ := hat a' ha'
    obtain ⟨w, hw, hp⟩ := hA a ha
    refine ⟨w, hl ▸ hw, ?_⟩
    have e1 : (⟨g a'.src, hg _ (Problem.CRPQ.src_mem_vars ha')⟩ : γ.vars) =
        ⟨a.src, Problem.CRPQ.src_mem_vars ha⟩ := Subtype.ext hs
    have e2 : (⟨g a'.tgt, hg _ (Problem.CRPQ.tgt_mem_vars ha')⟩ : γ.vars) =
        ⟨a.tgt, Problem.CRPQ.tgt_mem_vars ha⟩ := Subtype.ext ht
    simp only
    rw [e1, e2]
    exact hp

end Transfer

/-! ## A structure represents instances with the same answer -/

section Unique

variable {A : Type} [Language.crpqVM.Structure A]

/-- The number of elements satisfying `Q`, when they are the values of an injective
family indexed by `Fin m`. -/
theorem natCard_eq_of_bij {X : Type} (Q : X → Prop) {m : ℕ} (f : Fin m → X)
    (hf : Function.Injective f) (h : ∀ x, Q x ↔ ∃ b, f b = x) : Nat.card {x // Q x} = m := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun x => (h x).trans Set.mem_range.symm),
    Nat.card_range_of_injective hf, Nat.card_eq_fintype_card, Fintype.card_fin]

omit [Language.crpqVM.Structure A] in
private theorem rank_eq {P : A → Prop} {B : A → A → Prop} {r : ℕ} {π : Fin r → A}
    (hπ : Function.Injective π) (hP : ∀ p, P p ↔ ∃ t, π t = p)
    (hB : ∀ t t', B (π t) (π t') ↔ t < t') (t : Fin r) :
    Nat.card {p // P p ∧ B p (π t)} = t.val := by
  refine natCard_eq_of_bij _ (fun b : Fin t.val => π ⟨b.val, b.2.trans t.2⟩)
    (fun b b' hb => Fin.ext (by simpa using congrArg Fin.val (hπ hb))) fun p => ?_
  constructor
  · rintro ⟨hp, hb⟩
    obtain ⟨s, rfl⟩ := (hP p).mp hp
    have hs : s < t := (hB s t).mp hb
    exact ⟨⟨s.val, hs⟩, rfl⟩
  · rintro ⟨b, rfl⟩
    exact ⟨(hP _).mpr ⟨_, rfl⟩, (hB _ t).mpr (Fin.mk_lt_mk.mpr b.2)⟩

omit [Language.crpqVM.Structure A] in
/-- Two enumerations of the same set, both increasing for the same relation, have the
same length and agree. -/
private theorem enum_unique {P : A → Prop} {B : A → A → Prop} {r r' : ℕ} {π : Fin r → A}
    {π' : Fin r' → A} (hπ : Function.Injective π) (hP : ∀ p, P p ↔ ∃ t, π t = p)
    (hB : ∀ t t', B (π t) (π t') ↔ t < t') (hπ' : Function.Injective π')
    (hP' : ∀ p, P p ↔ ∃ t, π' t = p) (hB' : ∀ t t', B (π' t) (π' t') ↔ t < t') :
    r = r' ∧ ∀ (t : ℕ) (h : t < r) (h' : t < r'), π ⟨t, h⟩ = π' ⟨t, h'⟩ := by
  have hr : r = r' := (natCard_eq_of_bij P π hπ hP).symm.trans (natCard_eq_of_bij P π' hπ' hP')
  refine ⟨hr, fun t h h' => ?_⟩
  obtain ⟨s, hs⟩ := (hP' _).mp ((hP _).mpr ⟨⟨t, h⟩, rfl⟩)
  have e1 := rank_eq hπ hP hB ⟨t, h⟩
  have e2 := rank_eq hπ' hP' hB' s
  rw [hs] at e2
  have : s = ⟨t, h'⟩ := Fin.ext (e2.symm.trans e1)
  rw [← hs, this]

private theorem language_eq_of_atomRep {n : ℕ} {V τ : ℕ → A} {α : A} {a : Problem.Atom}
    (h : AtomRep n V τ α a) (hτ : Set.InjOn τ ↑(nfaStates a.lang))
    (hwf : a.lang.OverAlphabet n) :
    (⟨fun s c => {s' | ∃ z, CVTrans α s z s' ∧ letterVal n z = c}, {s | CVInit α s},
      {s | CVFinal α s}⟩ : NFA ℕ A).accepts = a.lang.language := by
  refine accepts_eq_language_of_image a.lang τ hτ _ (fun s c s' => ?_) h.init h.final
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨t, ht, h1, h2, h3⟩ := h.trans_of s z s' hz
    exact ⟨t, ht, h1, by rw [h2, min_eq_left (hwf t ht).le], h3⟩
  · rintro ⟨t, ht, rfl, rfl, rfl⟩
    obtain ⟨z, hz, hv⟩ := h.of_trans t ht
    exact ⟨z, hz, by rw [hv, min_eq_left (hwf t ht).le]⟩

private theorem disjRep_satisfies_imp {n : ℕ} {V τ V' τ' : ℕ → A} {d : A}
    {γ γ' : Problem.CRPQ} (h : DisjRep n V τ d γ) (h' : DisjRep n V' τ' d γ')
    (hV : Set.InjOn V ↑γ.vars) (hτ : Set.InjOn τ ↑(crpqStates γ))
    (hτ' : Set.InjOn τ' ↑(crpqStates γ')) (hwf : γ.OverAlphabet n)
    (hwf' : γ'.OverAlphabet n) {W : Type} {E : W → ℕ → W → Prop} {u : List W} :
    γ.Satisfies E u → γ'.Satisfies E u := by
  classical
  obtain ⟨π, hπ, hP, hB, hO⟩ := h.pos
  obtain ⟨π', hπ', hP', hB', hO'⟩ := h'.pos
  obtain ⟨hr, hππ'⟩ := enum_unique hπ hP hB hπ' hP' hB'
  have hstates : ∀ {δ : Problem.CRPQ} {a : Problem.Atom}, a ∈ δ.atoms →
      nfaStates a.lang ⊆ crpqStates δ := fun {δ a} ha s hs => by
    simp only [crpqStates, mem_unionAll, List.mem_map]
    exact ⟨_, ⟨a, ha, rfl⟩, hs⟩
  -- the variables at the output entries agree
  have hout : ∀ (t : ℕ) (h1 : t < γ.output.length) (h2 : t < γ'.output.length),
      V' γ'.output[t] = V γ.output[t] := by
    intro t h1 h2
    have := (hO ⟨t, h1⟩ (V' γ'.output[t])).mp
    rw [hππ' t h1 h2] at this
    exact this ((hO' ⟨t, h2⟩ _).mpr rfl)
  -- the atoms correspond
  have hatom : ∀ a' ∈ γ'.atoms, ∃ a ∈ γ.atoms, V a.src = V' a'.src ∧ V a.tgt = V' a'.tgt ∧
      a'.lang.language = a.lang.language := by
    intro a' ha'
    obtain ⟨α, hα, hr'⟩ := h'.atoms a' ha'
    obtain ⟨a, ha, hr⟩ := h.atoms_inv α hα
    refine ⟨a, ha, (hr'.src _).mp ((hr.src _).mpr rfl), (hr'.tgt _).mp ((hr.tgt _).mpr rfl),
      ?_⟩
    rw [← language_eq_of_atomRep hr' (hτ'.mono (hstates ha')) (hwf' a' ha'),
      ← language_eq_of_atomRep hr (hτ.mono (hstates ha)) (hwf a ha)]
  have hvar : ∀ y ∈ γ'.vars, ∃ x ∈ γ.vars, V x = V' y := by
    intro y hy
    simp only [Problem.CRPQ.vars, Finset.mem_union, List.mem_toFinset, List.mem_map] at hy
    rcases hy with (hy | ⟨a', ha', rfl⟩) | ⟨a', ha', rfl⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hy
      have ht' : t < γ.output.length := hr ▸ ht
      exact ⟨_, Problem.CRPQ.mem_vars_of_mem_output (List.getElem_mem ht'),
        (hout t ht' ht).symm⟩
    · obtain ⟨a, ha, hs, -, -⟩ := hatom a' ha'
      exact ⟨_, Problem.CRPQ.src_mem_vars ha, hs⟩
    · obtain ⟨a, ha, -, ht, -⟩ := hatom a' ha'
      exact ⟨_, Problem.CRPQ.tgt_mem_vars ha, ht⟩
  have hg : ∀ y ∈ γ'.vars, V (Function.invFunOn V ↑γ.vars (V' y)) = V' y ∧
      Function.invFunOn V ↑γ.vars (V' y) ∈ γ.vars := fun y hy =>
    ⟨Function.invFunOn_eq (hvar y hy), Function.invFunOn_mem (hvar y hy)⟩
  refine satisfies_of_rename (fun y => Function.invFunOn V ↑γ.vars (V' y))
    (fun y hy => (hg y hy).2) hr.symm (fun t h1 h2 => ?_) (fun a' ha' => ?_)
  · have hy := Problem.CRPQ.mem_vars_of_mem_output (List.getElem_mem h2)
    refine hV (hg _ hy).2 (Problem.CRPQ.mem_vars_of_mem_output (List.getElem_mem h1)) ?_
    rw [(hg _ hy).1, hout t h1 h2]
  · obtain ⟨a, ha, hs, ht, hl⟩ := hatom a' ha'
    have hs' := Problem.CRPQ.src_mem_vars ha'
    have ht' := Problem.CRPQ.tgt_mem_vars ha'
    refine ⟨a, ha, hV (hg _ hs').2 (Problem.CRPQ.src_mem_vars ha) ?_,
      hV (hg _ ht').2 (Problem.CRPQ.tgt_mem_vars ha) ?_, hl⟩
    · rw [(hg _ hs').1, hs]
    · rw [(hg _ ht').1, ht]

/-- The well-formedness of a query, read on a structure: every disjunct has as many
output entries as there are arity elements, and every transition reads a letter. -/
def ReadWF (A : Type) [Language.crpqVM.Structure A] (n ar : ℕ) : Prop :=
  ∀ d : A, CVDisj d → Nat.card {p : A // CVPosOf p d} = ar ∧
    ∀ α : A, CVAtomOf α d → ∀ s z s' : A, CVTrans α s z s' → letterVal n z < n

private theorem mem_allVars_of {Γ : Problem.UCRPQ} {γ : Problem.CRPQ}
    (hγ : γ ∈ Γ.disjuncts) : γ.vars ⊆ allVars Γ :=
  fun _ hx => mem_allVars.mpr ⟨γ, hγ, hx⟩

private theorem mem_allStates_of {Γ : Problem.UCRPQ} {γ : Problem.CRPQ}
    (hγ : γ ∈ Γ.disjuncts) : crpqStates γ ⊆ allStates Γ := fun s hs => by
  simp only [crpqStates, mem_unionAll, List.mem_map] at hs
  obtain ⟨_, ⟨a, ha, rfl⟩, hs⟩ := hs
  exact mem_allStates.mpr ⟨γ, hγ, a, ha, hs⟩

private theorem wellFormed_iff_readWF {i : Problem.Instance} (h : Represents A i) :
    i.query.WellFormed i.alphabetSize ↔ ReadWF A i.alphabetSize i.query.arity := by
  obtain ⟨-, -, -, δ, V, τ, -, hD, -, -, hR⟩ := h
  constructor
  · intro hwf d hd
    obtain ⟨j, rfl⟩ := (hD d).mp hd
    obtain ⟨hlen, hover⟩ := hwf _ (List.getElem_mem j.2)
    obtain ⟨π, hπ, hP, -, -⟩ := (hR j).pos
    refine ⟨(natCard_eq_of_bij _ π hπ hP).trans hlen, fun α hα s z s' hT => ?_⟩
    obtain ⟨a, ha, hr⟩ := (hR j).atoms_inv α hα
    obtain ⟨t, ht, -, hv, -⟩ := hr.trans_of s z s' hT
    rw [hv, min_eq_left (hover a ha t ht).le]
    exact hover a ha t ht
  · intro hrd γ hγ
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hγ
    obtain ⟨hcard, hlet⟩ := hrd (δ ⟨j, hj⟩) ((hD _).mpr ⟨_, rfl⟩)
    obtain ⟨π, hπ, hP, -, -⟩ := (hR ⟨j, hj⟩).pos
    refine ⟨(natCard_eq_of_bij _ π hπ hP).symm.trans hcard, fun a ha t ht => ?_⟩
    obtain ⟨α, hα, hr⟩ := (hR ⟨j, hj⟩).atoms a ha
    obtain ⟨z, hz, hv⟩ := hr.of_trans t ht
    have := hlet α hα _ _ _ hz
    rw [hv] at this
    exact lt_of_not_ge fun hge => (min_eq_right hge ▸ this).false

private theorem satisfies_imp_of_represents {i i' : Problem.Instance} (h : Represents A i)
    (h' : Represents A i') (hn : i.alphabetSize = i'.alphabetSize)
    (hwf : i.query.WellFormed i.alphabetSize) (hwf' : i'.query.WellFormed i'.alphabetSize)
    {W : Type} {E : W → ℕ → W → Prop} {u : List W} :
    i.query.Satisfies E u → i'.query.Satisfies E u := by
  obtain ⟨-, -, -, δ, V, τ, -, hD, hV, hτ, hR⟩ := h
  obtain ⟨-, -, -, δ', V', τ', -, hD', -, hτ', hR'⟩ := h'
  rintro ⟨γ, hγ, hs⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hγ
  obtain ⟨j', hj'⟩ := (hD' (δ ⟨j, hj⟩)).mp ((hD _).mpr ⟨_, rfl⟩)
  have hr' := hR' j'
  rw [hj', ← hn] at hr'
  refine ⟨_, List.getElem_mem j'.2, disjRep_satisfies_imp (hR ⟨j, hj⟩) hr'
    (hV.mono (mem_allVars_of hγ)) (hτ.mono (mem_allStates_of hγ))
    (hτ'.mono (mem_allStates_of (List.getElem_mem j'.2))) (hwf _ hγ).2 ?_ hs⟩
  rw [hn]
  exact (hwf' _ (List.getElem_mem j'.2)).2

/-- Equivalence with a fixed query only depends on the arity and the satisfaction
relation of the query. -/
private theorem equiv_congr {n : ℕ} {Γ Γ' : Problem.UCRPQ} (har : Γ.arity = Γ'.arity)
    (hsat : ∀ m (E : Fin m → ℕ → Fin m → Prop) u, Γ.Satisfies E u ↔ Γ'.Satisfies E u)
    (Δ : Problem.UCRPQ) : Problem.UCRPQ.Equiv n Γ Δ ↔ Problem.UCRPQ.Equiv n Γ' Δ := by
  unfold Problem.UCRPQ.Equiv
  rw [har]
  exact and_congr_right' (forall_congr' fun m => forall_congr' fun E => forall_congr'
    fun _ => forall_congr' fun u => forall_congr' fun _ => by rw [hsat])

/-- Two instances with the same alphabet, bound, arity and number of disjuncts, which are
both well formed or both not, and whose queries are satisfied by the same tuples when they
are well formed, are both yes-instances or both not. -/
theorem isYes_congr (q : Problem.Param) {i i' : Problem.Instance}
    (hn : i.alphabetSize = i'.alphabetSize) (hk : i.bound = i'.bound)
    (har : i.query.arity = i'.query.arity)
    (hlen : i.query.disjuncts.length = i'.query.disjuncts.length)
    (hwf : i.query.WellFormed i.alphabetSize ↔ i'.query.WellFormed i'.alphabetSize)
    (hsat : i.query.WellFormed i.alphabetSize →
      ∀ m (E : Fin m → ℕ → Fin m → Prop) u, i.query.Satisfies E u ↔ i'.query.Satisfies E u) :
    Problem.IsYes q i ↔ Problem.IsYes q i' := by
  obtain ⟨n, Γ, k⟩ := i
  obtain ⟨n', Γ', k'⟩ := i'
  dsimp only at hn hk har hlen hwf hsat
  subst hn hk
  cases q
  · simp only [Problem.IsYes]
    rw [hlen]
    constructor
    · rintro ⟨h1, h2, δ, h3, h4, h5⟩
      exact ⟨h1, hwf.mp h2, δ, h3, h4, (equiv_congr har (hsat h2) _).mp h5⟩
    · rintro ⟨h1, h2, δ, h3, h4, h5⟩
      exact ⟨h1, hwf.mpr h2, δ, h3, h4, (equiv_congr har (hsat (hwf.mpr h2)) _).mpr h5⟩
  · simp only [Problem.IsYes]
    constructor
    · rintro ⟨h2, Δ, h3, h4, h5⟩
      exact ⟨hwf.mp h2, Δ, h3, h4, (equiv_congr har (hsat h2) _).mp h5⟩
    · rintro ⟨h2, Δ, h3, h4, h5⟩
      exact ⟨hwf.mpr h2, Δ, h3, h4, (equiv_congr har (hsat (hwf.mpr h2)) _).mpr h5⟩

/-- **Uniqueness**: two instances represented by the same structure are both
yes-instances or both not. -/
theorem isYes_iff_of_represents (q : Problem.Param) {i i' : Problem.Instance}
    (h : Represents A i) (h' : Represents A i') : Problem.IsYes q i ↔ Problem.IsYes q i' := by
  have hn : i.alphabetSize = i'.alphabetSize := h.letters.symm.trans h'.letters
  have hwf : i.query.WellFormed i.alphabetSize ↔ i'.query.WellFormed i'.alphabetSize := by
    rw [wellFormed_iff_readWF h, wellFormed_iff_readWF h', hn,
      ← h.arity, ← h'.arity]
  refine isYes_congr q hn (h.bound.symm.trans h'.bound) (h.arity.symm.trans h'.arity) ?_ hwf
    fun hw m E u => ⟨satisfies_imp_of_represents h h' hn hw (hwf.mp hw),
      satisfies_imp_of_represents h' h hn.symm (hwf.mp hw) hw⟩
  obtain ⟨-, -, -, δ, -, -, hδ, hD, -⟩ := h
  obtain ⟨-, -, -, δ', -, -, hδ', hD', -⟩ := h'
  exact (natCard_eq_of_bij _ δ hδ hD).symm.trans (natCard_eq_of_bij _ δ' hδ' hD')

end Unique

/-! ## The vocabulary and the problem -/

/-- The vocabulary of the encoded instances (the same for both classes of queries). -/
abbrev L (_q : Problem.Param) : Language := Language.crpqVM

/-- The vocabulary is relational. -/
instance (q : Problem.Param) : (L q).IsRelational :=
  inferInstanceAs Language.crpqVM.IsRelational

/-- The variable-minimization problem on finite structures: the structure represents a
yes-instance. -/
def problem (q : Problem.Param) : DecisionProblem (L q) where
  Holds A _ := ∃ i, Represents A i ∧ Problem.IsYes q i
  iso_invariant e := exists_congr fun i => and_congr_left' (represents_iso e i)

/-! ## Capping the bound and the arity -/

section Cap

/-- The total length of the output tuples of the disjuncts of a query. -/
def outCount (Γ : Problem.UCRPQ) : ℕ := (Γ.disjuncts.map fun γ => γ.output.length).sum

/-- The instance with its bound capped at the number of variables of the query, and its
arity capped at one more than the total length of the output tuples; neither change
affects the answer (`isYes_cap`), and both capped numbers are polynomial in the size of
the instance, so that they can be written in unary. -/
def cap (i : Problem.Instance) : Problem.Instance :=
  ⟨i.alphabetSize, ⟨min i.query.arity (outCount i.query + 1), i.query.disjuncts⟩,
    min i.bound (allVars i.query).card⟩

private theorem equiv_refl (n : ℕ) (Γ : Problem.UCRPQ) : Problem.UCRPQ.Equiv n Γ Γ :=
  ⟨rfl, fun _ _ _ _ _ => Iff.rfl⟩

private theorem wellFormed_of_isYes {q : Problem.Param} {i : Problem.Instance}
    (h : Problem.IsYes q i) : i.query.WellFormed i.alphabetSize := by
  cases q
  · exact h.2.1
  · exact h.1

private theorem isYes_capBound (q : Problem.Param) (n : ℕ) (Γ : Problem.UCRPQ) (k : ℕ) :
    Problem.IsYes q ⟨n, Γ, min k (allVars Γ).card⟩ ↔ Problem.IsYes q ⟨n, Γ, k⟩ := by
  by_cases hk : k ≤ (allVars Γ).card
  · rw [min_eq_left hk]
  rw [min_eq_right (le_of_not_ge hk)]
  have hvars : ∀ γ ∈ Γ.disjuncts, γ.numVars ≤ (allVars Γ).card := fun γ hγ =>
    Finset.card_le_card (mem_allVars_of hγ)
  cases q
  · simp only [Problem.IsYes]
    constructor
    · rintro ⟨h1, h2, δ, h3, h4, h5⟩
      exact ⟨h1, h2, δ, h3, h4.trans (le_of_not_ge hk), h5⟩
    · rintro ⟨h1, h2, -⟩
      obtain ⟨γ, hγ⟩ := List.length_eq_one_iff.mp h1
      have hmem : γ ∈ Γ.disjuncts := by simp [hγ]
      refine ⟨h1, h2, γ, (h2 γ hmem).2, hvars γ hmem, (h2 γ hmem).1.symm, ?_⟩
      intro m E _ u _
      simp [Problem.UCRPQ.Satisfies, Problem.CRPQ.toUCRPQ, hγ]
  · simp only [Problem.IsYes]
    constructor
    · rintro ⟨h2, Δ, h3, h4, h5⟩
      exact ⟨h2, Δ, h3, fun δ hδ => (h4 δ hδ).trans (le_of_not_ge hk), h5⟩
    · rintro ⟨h2, -⟩
      exact ⟨h2, Γ, h2, hvars, equiv_refl n Γ⟩

private theorem isYes_capArity (q : Problem.Param) (n : ℕ) (Γ : Problem.UCRPQ) (k : ℕ) :
    Problem.IsYes q ⟨n, ⟨min Γ.arity (outCount Γ + 1), Γ.disjuncts⟩, k⟩ ↔
      Problem.IsYes q ⟨n, Γ, k⟩ := by
  by_cases har : Γ.arity ≤ outCount Γ + 1
  · rw [min_eq_left har]
  rw [min_eq_right (le_of_not_ge har)]
  rcases hds : Γ.disjuncts with _ | ⟨γ, rest⟩
  · -- no disjunct: the arity does not matter
    have hyes : ∀ a, Problem.IsYes q ⟨n, ⟨a, []⟩, k⟩ ↔ q = .ucrpq := by
      intro a
      cases q
      · simp [Problem.IsYes]
      · simp only [Problem.IsYes, iff_true]
        exact ⟨fun γ h => absurd h List.not_mem_nil, ⟨a, []⟩,
          fun γ h => absurd h List.not_mem_nil, fun δ h => absurd h List.not_mem_nil,
          equiv_refl n _⟩
    have hΓ : Γ = ⟨Γ.arity, []⟩ := by cases Γ; simp_all
    rw [hyes, hΓ, hyes]
  · -- a disjunct: neither instance is well formed
    have hlen : γ.output.length ≤ outCount Γ := List.le_sum_of_mem (by simp [hds])
    have hno : ∀ i : Problem.Instance, i.query.disjuncts = γ :: rest →
        i.query.arity ≠ γ.output.length → ¬Problem.IsYes q i := fun i hi ha hy =>
      ha ((wellFormed_of_isYes hy) γ (by simp [hi])).1.symm
    refine iff_of_false (hno _ rfl (by dsimp only; omega))
      (hno ⟨n, Γ, k⟩ hds (by dsimp only; omega))

/-- Capping the bound and the arity does not change the answer. -/
theorem isYes_cap (q : Problem.Param) (i : Problem.Instance) :
    Problem.IsYes q (cap i) ↔ Problem.IsYes q i := by
  obtain ⟨n, Γ, k⟩ := i
  exact (isYes_capBound q n _ k).trans (isYes_capArity q n Γ k)

end Cap

/-! ## The encoding -/

section Encoder

/-- The elements of an encoded instance: letters (the letter `n` standing for any letter
outside the alphabet), the elements counting the bound and the arity, disjuncts, output
entries (`pos d t`: entry `t` of disjunct `d`), atoms (`atom d j`: atom `j` of disjunct
`d`), variables, NFA states, and padding. -/
inductive Tag : Type
  | letter (b : ℕ)
  | bnd (j : ℕ)
  | ar (j : ℕ)
  | disj (d : ℕ)
  | pos (d t : ℕ)
  | atom (d j : ℕ)
  | var (x : ℕ)
  | state (s : ℕ)
  | pad (j : ℕ)
  deriving DecidableEq

/-- The `d`-th disjunct of a query (an empty CRPQ when out of range). -/
def dj (Γ : Problem.UCRPQ) (d : ℕ) : Problem.CRPQ := Γ.disjuncts.getD d ⟨[], []⟩

/-- The `j`-th atom of the `d`-th disjunct of a query (a dummy atom when out of range). -/
def atm (Γ : Problem.UCRPQ) (d j : ℕ) : Problem.Atom :=
  (dj Γ d).atoms.getD j ⟨0, ⟨[], [], []⟩, 0⟩

/-- The non-padding elements encoding an instance (whose bound and arity have already
been capped). -/
def coreSet (i : Problem.Instance) : Finset Tag :=
  (Finset.range (i.alphabetSize + 1)).image Tag.letter ∪
    (Finset.range i.bound).image Tag.bnd ∪
    (Finset.range i.query.arity).image Tag.ar ∪
    (Finset.range i.query.disjuncts.length).image Tag.disj ∪
    (Finset.range i.query.disjuncts.length).biUnion
      (fun d => (Finset.range (dj i.query d).output.length).image (Tag.pos d)) ∪
    (Finset.range i.query.disjuncts.length).biUnion
      (fun d => (Finset.range (dj i.query d).atoms.length).image (Tag.atom d)) ∪
    (allVars i.query).image Tag.var ∪
    (allStates i.query).image Tag.state

/-- The universe of the encoding of an instance: the elements encoding the capped
instance, and `Problem.size i` padding elements. -/
def univSet (i : Problem.Instance) : Finset Tag :=
  coreSet (cap i) ∪ (Finset.range (Problem.size i)).image Tag.pad

/-- The relations of the encoding of an instance whose alphabet has size `n` and whose
query is `Γ`, on the elements of `Tag`. -/
def relBoolTag (n : ℕ) (Γ : Problem.UCRPQ) :
    ∀ {m : ℕ}, Language.crpqVM.Relations m → (Fin m → Tag) → Bool
  | _, .letter, x => match x 0 with
    | .letter b => decide (b < n)
    | _ => false
  | _, .bnd, x => match x 0 with
    | .bnd _ => true
    | _ => false
  | _, .ar, x => match x 0 with
    | .ar _ => true
    | _ => false
  | _, .disj, x => match x 0 with
    | .disj _ => true
    | _ => false
  | _, .before, x => match x 0, x 1 with
    | .letter b, .letter c => decide (b < c)
    | .pos d t, .pos d' t' => decide (d = d' ∧ t < t')
    | _, _ => false
  | _, .posOf, x => match x 0, x 1 with
    | .pos d _, .disj d' => decide (d = d')
    | _, _ => false
  | _, .outVar, x => match x 0, x 1 with
    | .pos d t, .var v => decide ((dj Γ d).output[t]? = some v)
    | _, _ => false
  | _, .atomOf, x => match x 0, x 1 with
    | .atom d _, .disj d' => decide (d = d')
    | _, _ => false
  | _, .src, x => match x 0, x 1 with
    | .atom d j, .var v => decide ((atm Γ d j).src = v)
    | _, _ => false
  | _, .tgt, x => match x 0, x 1 with
    | .atom d j, .var v => decide ((atm Γ d j).tgt = v)
    | _, _ => false
  | _, .init, x => match x 0, x 1 with
    | .atom d j, .state s => decide (s ∈ (atm Γ d j).lang.initial)
    | _, _ => false
  | _, .final, x => match x 0, x 1 with
    | .atom d j, .state s => decide (s ∈ (atm Γ d j).lang.final)
    | _, _ => false
  | _, .trans, x => match x 0 with
    | .atom d j => match x 1 with
      | .state s => match x 2 with
        | .letter c => match x 3 with
          | .state s' =>
            decide (∃ t ∈ (atm Γ d j).lang.transitions, t.1 = s ∧ min t.2.1 n = c ∧ t.2.2 = s')
          | _ => false
        | _ => false
      | _ => false
    | _ => false

/-! ### Size bounds -/

private theorem mul_length_le_sum {α : Type} (f : α → ℕ) (c : ℕ) :
    ∀ l : List α, (∀ x ∈ l, c ≤ f x) → c * l.length ≤ (l.map f).sum
  | [], _ => by simp
  | x :: l, h => by
    simp only [List.length_cons, List.map_cons, List.sum_cons, mul_add, mul_one]
    have := mul_length_le_sum f c l fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    omega

private theorem bitLen_pos (x : ℕ) : 1 ≤ Problem.bitLen x := by
  simp [Problem.bitLen]

private theorem nfa_size_pos (M : Problem.NFAData) : 1 ≤ M.size := by
  simp [Problem.NFAData.size]

private theorem atom_size_ge (a : Problem.Atom) : 3 ≤ a.size := by
  have := bitLen_pos a.src
  have := bitLen_pos a.tgt
  have := nfa_size_pos a.lang
  simp only [Problem.Atom.size]
  omega

private theorem card_nfaStates_le (M : Problem.NFAData) : (nfaStates M).card ≤ M.size := by
  have h1 : (nfaStates M).card ≤
      M.transitions.length + M.transitions.length + M.initial.length + M.final.length := by
    unfold nfaStates
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) ?_)) ?_)
    · exact (List.toFinset_card_le _).trans (by simp)
    · exact (List.toFinset_card_le _).trans (by simp)
    · exact List.toFinset_card_le _
    · exact List.toFinset_card_le _
  have h2 := mul_length_le_sum (fun t : ℕ × ℕ × ℕ =>
    Problem.bitLen t.1 + Problem.bitLen t.2.1 + Problem.bitLen t.2.2) 3 M.transitions
    fun t _ => by have := bitLen_pos t.1; have := bitLen_pos t.2.1; have := bitLen_pos t.2.2; omega
  have h3 := mul_length_le_sum Problem.bitLen 1 M.initial fun x _ => bitLen_pos x
  have h4 := mul_length_le_sum Problem.bitLen 1 M.final fun x _ => bitLen_pos x
  simp only [Problem.NFAData.size]
  omega

private theorem crpq_size_ge (γ : Problem.CRPQ) :
    γ.output.length + 3 * γ.atoms.length + 1 ≤ γ.size := by
  have h1 := mul_length_le_sum Problem.bitLen 1 γ.output fun x _ => bitLen_pos x
  have h2 := mul_length_le_sum Problem.Atom.size 3 γ.atoms fun a _ => atom_size_ge a
  simp only [Problem.CRPQ.size]
  omega

private theorem card_vars_le (γ : Problem.CRPQ) : γ.vars.card ≤ γ.size := by
  have h1 : γ.vars.card ≤ γ.output.length + γ.atoms.length + γ.atoms.length := by
    unfold Problem.CRPQ.vars
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add ?_ ?_)) ?_)
    · exact List.toFinset_card_le _
    · exact (List.toFinset_card_le _).trans (by simp)
    · exact (List.toFinset_card_le _).trans (by simp)
  have := crpq_size_ge γ
  omega

private theorem card_crpqStates_le (γ : Problem.CRPQ) : (crpqStates γ).card ≤ γ.size := by
  have h1 := card_unionAll_le (γ.atoms.map fun a => nfaStates a.lang)
  rw [List.map_map] at h1
  have h2 : (γ.atoms.map ((Finset.card) ∘ fun a : Problem.Atom => nfaStates a.lang)).sum ≤
      (γ.atoms.map Problem.Atom.size).sum := List.sum_le_sum fun a _ => by
    have := card_nfaStates_le a.lang
    simp only [Function.comp_apply, Problem.Atom.size]
    omega
  have := crpq_size_ge γ
  simp only [Problem.CRPQ.size] at this ⊢
  unfold crpqStates
  omega

private theorem sum_size_le (Γ : Problem.UCRPQ) :
    (Γ.disjuncts.map Problem.CRPQ.size).sum + 1 ≤ Γ.size := by
  have := bitLen_pos Γ.arity
  simp only [Problem.UCRPQ.size]
  omega

private theorem size_le_of_mem {Γ : Problem.UCRPQ} {γ : Problem.CRPQ} (h : γ ∈ Γ.disjuncts) :
    γ.size ≤ Γ.size :=
  (List.le_sum_of_mem (List.mem_map_of_mem h)).trans
    ((Nat.le_succ _).trans (sum_size_le Γ))

private theorem length_le_size (Γ : Problem.UCRPQ) : Γ.disjuncts.length ≤ Γ.size := by
  have := mul_length_le_sum Problem.CRPQ.size 1 Γ.disjuncts fun γ _ => by
    have := crpq_size_ge γ
    omega
  have := sum_size_le Γ
  omega

private theorem outCount_le_size (Γ : Problem.UCRPQ) : outCount Γ ≤ Γ.size := by
  have h : outCount Γ ≤ (Γ.disjuncts.map Problem.CRPQ.size).sum :=
    List.sum_le_sum fun γ _ => by have := crpq_size_ge γ; omega
  have := sum_size_le Γ
  omega

private theorem card_allVars_le (Γ : Problem.UCRPQ) : (allVars Γ).card ≤ Γ.size := by
  have h1 := card_unionAll_le (Γ.disjuncts.map Problem.CRPQ.vars)
  rw [List.map_map] at h1
  have h2 : (Γ.disjuncts.map (Finset.card ∘ Problem.CRPQ.vars)).sum ≤
      (Γ.disjuncts.map Problem.CRPQ.size).sum := List.sum_le_sum fun γ _ => card_vars_le γ
  have := sum_size_le Γ
  unfold allVars
  omega

private theorem card_allStates_le (Γ : Problem.UCRPQ) : (allStates Γ).card ≤ Γ.size := by
  have h1 := card_unionAll_le (Γ.disjuncts.map crpqStates)
  rw [List.map_map] at h1
  have h2 : (Γ.disjuncts.map (Finset.card ∘ crpqStates)).sum ≤
      (Γ.disjuncts.map Problem.CRPQ.size).sum := List.sum_le_sum fun γ _ => card_crpqStates_le γ
  have := sum_size_le Γ
  unfold allStates
  omega

private theorem dj_mem {Γ : Problem.UCRPQ} {d : ℕ} (h : d < Γ.disjuncts.length) :
    dj Γ d ∈ Γ.disjuncts := by
  rw [dj, List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

private theorem dj_size_le (Γ : Problem.UCRPQ) (d : ℕ) : (dj Γ d).size ≤ Γ.size := by
  by_cases h : d < Γ.disjuncts.length
  · exact size_le_of_mem (dj_mem h)
  · rw [dj, List.getD_eq_default _ _ (le_of_not_gt h)]
    have := sum_size_le Γ
    simp only [Problem.CRPQ.size, List.map_nil, List.sum_nil]
    omega

private theorem card_coreSet_le (i : Problem.Instance) :
    (coreSet (cap i)).card ≤ 8 * (Problem.size i + 1) * (Problem.size i + 1) := by
  set s := Problem.size i
  have hS : i.query.size ≤ s := by simp only [s, Problem.size]; omega
  have hn : i.alphabetSize ≤ s := by simp only [s, Problem.size]; omega
  have hD := (length_le_size i.query).trans hS
  have hV := (card_allVars_le i.query).trans hS
  have hSt := (card_allStates_le i.query).trans hS
  have hO := (outCount_le_size i.query).trans hS
  have hdo : ∀ d, (dj i.query d).output.length ≤ s := fun d => by
    have := crpq_size_ge (dj i.query d); have := dj_size_le i.query d; omega
  have hda : ∀ d, (dj i.query d).atoms.length ≤ s := fun d => by
    have := crpq_size_ge (dj i.query d); have := dj_size_le i.query d; omega
  have hpos : ((Finset.range (cap i).query.disjuncts.length).biUnion fun d =>
      (Finset.range (dj (cap i).query d).output.length).image (Tag.pos d)).card ≤ s * s := by
    refine (Finset.card_biUnion_le_card_mul _ _ s fun d _ =>
      Finset.card_image_le.trans ?_).trans ?_
    · simpa [cap, dj] using hdo d
    · simpa [cap] using Nat.mul_le_mul_right s hD
  have hatom : ((Finset.range (cap i).query.disjuncts.length).biUnion fun d =>
      (Finset.range (dj (cap i).query d).atoms.length).image (Tag.atom d)).card ≤ s * s := by
    refine (Finset.card_biUnion_le_card_mul _ _ s fun d _ =>
      Finset.card_image_le.trans ?_).trans ?_
    · simpa [cap, dj] using hda d
    · simpa [cap] using Nat.mul_le_mul_right s hD
  have hl : ((Finset.range ((cap i).alphabetSize + 1)).image Tag.letter).card ≤ s + 1 :=
    Finset.card_image_le.trans (by simp [cap, hn])
  have hb : ((Finset.range (cap i).bound).image Tag.bnd).card ≤ s :=
    Finset.card_image_le.trans (by simp only [Finset.card_range, cap]; omega)
  have ha : ((Finset.range (cap i).query.arity).image Tag.ar).card ≤ s + 1 :=
    Finset.card_image_le.trans (by simp only [Finset.card_range, cap]; omega)
  have hd : ((Finset.range (cap i).query.disjuncts.length).image Tag.disj).card ≤ s :=
    Finset.card_image_le.trans (by simpa [cap] using hD)
  have hv : ((allVars (cap i).query).image Tag.var).card ≤ s :=
    Finset.card_image_le.trans (by simpa [cap, allVars] using hV)
  have hst : ((allStates (cap i).query).image Tag.state).card ≤ s :=
    Finset.card_image_le.trans (by simpa [cap, allStates] using hSt)
  have hcore : (coreSet (cap i)).card ≤ (s + 1) + s + (s + 1) + s + s * s + s * s + s + s := by
    unfold coreSet
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ hst)
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ hv)
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ hatom)
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ hpos)
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ hd)
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ha)
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hl hb)
  nlinarith

private theorem card_univSet (i : Problem.Instance) :
    Problem.size i ≤ (univSet i).card ∧
      (univSet i).card ≤ 9 * (Problem.size i + 1) * (Problem.size i + 1) := by
  have hpad : ((Finset.range (Problem.size i)).image Tag.pad).card = Problem.size i := by
    rw [Finset.card_image_of_injective _ (fun a b h => by injection h), Finset.card_range]
  refine ⟨hpad ▸ Finset.card_le_card Finset.subset_union_right, ?_⟩
  have := card_coreSet_le i
  have := Finset.card_union_le (coreSet (cap i)) ((Finset.range (Problem.size i)).image Tag.pad)
  rw [hpad] at this
  unfold univSet
  nlinarith

end Encoder


/-! ## Well-formedness -/

section WellFormed

/-- `before` is irreflexive. -/
noncomputable def wfIrrefl : Language.crpqVM.Sentence :=
  fo% ∀ x, ¬ cvBefore(x, x)

/-- `before` is transitive. -/
noncomputable def wfTrans : Language.crpqVM.Sentence :=
  fo% ∀ x y z, cvBefore(x, y) → cvBefore(y, z) → cvBefore(x, z)

/-- `before` is total on the letters. -/
noncomputable def wfLetters : Language.crpqVM.Sentence :=
  fo% ∀ x y, cvLetter(x) → cvLetter(y) → x ≐ y ∨ cvBefore(x, y) ∨ cvBefore(y, x)

/-- `before` is total on the output entries of each disjunct. -/
noncomputable def wfPositions : Language.crpqVM.Sentence :=
  fo% ∀ d p r, cvDisj(d) → cvPosOf(p, d) → cvPosOf(r, d) →
    p ≐ r ∨ cvBefore(p, r) ∨ cvBefore(r, p)

/-- Every output entry of a disjunct has exactly one variable. -/
noncomputable def wfOutVar : Language.crpqVM.Sentence :=
  fo% ∀ d p, cvDisj(d) → cvPosOf(p, d) → ∃ x, cvOutVar(p, x) ∧ ∀ y, cvOutVar(p, y) → y ≐ x

/-- Every atom of a disjunct has exactly one source. -/
noncomputable def wfSrc : Language.crpqVM.Sentence :=
  fo% ∀ d a, cvDisj(d) → cvAtomOf(a, d) → ∃ x, cvSrc(a, x) ∧ ∀ y, cvSrc(a, y) → y ≐ x

/-- Every atom of a disjunct has exactly one target. -/
noncomputable def wfTgt : Language.crpqVM.Sentence :=
  fo% ∀ d a, cvDisj(d) → cvAtomOf(a, d) → ∃ x, cvTgt(a, x) ∧ ∀ y, cvTgt(a, y) → y ≐ x

/-- The well-formedness sentence: `before` is a strict order, total on the letters and on
the output entries of each disjunct; every output entry has exactly one variable, and every
atom exactly one source and one target. -/
noncomputable def wfSentence (_q : Problem.Param) : (L _q).Sentence :=
  wfIrrefl ⊓ wfTrans ⊓ wfLetters ⊓ wfPositions ⊓ wfOutVar ⊓ wfSrc ⊓ wfTgt

/-- The well-formed structures. -/
noncomputable def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

/-- The well-formedness condition, as a proposition. -/
def WFProp (A : Type) [Language.crpqVM.Structure A] : Prop :=
  (∀ x : A, ¬CVBefore x x) ∧
  (∀ x y z : A, CVBefore x y → CVBefore y z → CVBefore x z) ∧
  (∀ x y : A, CVLetter x → CVLetter y → x = y ∨ CVBefore x y ∨ CVBefore y x) ∧
  (∀ d p r : A, CVDisj d → CVPosOf p d → CVPosOf r d → p = r ∨ CVBefore p r ∨ CVBefore r p) ∧
  (∀ d p : A, CVDisj d → CVPosOf p d → ∃ x, CVOutVar p x ∧ ∀ y, CVOutVar p y → y = x) ∧
  (∀ d a : A, CVDisj d → CVAtomOf a d → ∃ x, CVSrc a x ∧ ∀ y, CVSrc a y → y = x) ∧
  (∀ d a : A, CVDisj d → CVAtomOf a d → ∃ x, CVTgt a x ∧ ∀ y, CVTgt a y → y = x)

private theorem fin_cons_two {n : ℕ} {α : Type} (a : α) (f : Fin (n + 2) → α) :
    (Fin.cons a f : Fin (n + 3) → α) 2 = f 1 := rfl

/-- The well-formedness sentence holds exactly when `WFProp` does. -/
theorem realize_wfSentence (q : Problem.Param) (A : Type) [Language.crpqVM.Structure A] :
    A ⊨ wfSentence q ↔ WFProp A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, WFProp, and_assoc]
  simp [wfIrrefl, wfTrans, wfLetters, wfPositions, wfOutVar, wfSrc, wfTgt,
    Formula.realize_iAlls, Formula.realize_iExs, Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi,
    fin_cons_two, CVBefore, CVLetter, CVDisj, CVPosOf, CVOutVar, CVAtomOf, CVSrc, CVTgt]

variable {A : Type} [Language.crpqVM.Structure A]

/-- The last four clauses of well-formedness hold in every structure representing an
instance. -/
theorem wf_of_represents {i : Problem.Instance} (h : Represents A i) :
    (∀ d p r : A, CVDisj d → CVPosOf p d → CVPosOf r d → p = r ∨ CVBefore p r ∨ CVBefore r p) ∧
    (∀ d p : A, CVDisj d → CVPosOf p d → ∃ x, CVOutVar p x ∧ ∀ y, CVOutVar p y → y = x) ∧
    (∀ d a : A, CVDisj d → CVAtomOf a d → ∃ x, CVSrc a x ∧ ∀ y, CVSrc a y → y = x) ∧
    (∀ d a : A, CVDisj d → CVAtomOf a d → ∃ x, CVTgt a x ∧ ∀ y, CVTgt a y → y = x) := by
  obtain ⟨-, -, -, δ, V, τ, -, hD, -, -, hR⟩ := h
  refine ⟨fun d p r hd hp hr => ?_, fun d p hd hp => ?_, fun d a hd ha => ?_,
    fun d a hd ha => ?_⟩
  · obtain ⟨j, rfl⟩ := (hD d).mp hd
    obtain ⟨π, -, hP, hB, -⟩ := (hR j).pos
    obtain ⟨t, rfl⟩ := (hP p).mp hp
    obtain ⟨t', rfl⟩ := (hP r).mp hr
    rcases lt_trichotomy t t' with h | rfl | h
    · exact Or.inr (Or.inl ((hB t t').mpr h))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ((hB t' t).mpr h))
  · obtain ⟨j, rfl⟩ := (hD d).mp hd
    obtain ⟨π, -, hP, -, hO⟩ := (hR j).pos
    obtain ⟨t, rfl⟩ := (hP p).mp hp
    exact ⟨_, (hO t _).mpr rfl, fun y hy => (hO t y).mp hy⟩
  · obtain ⟨j, rfl⟩ := (hD d).mp hd
    obtain ⟨a', -, hr⟩ := (hR j).atoms_inv a ha
    exact ⟨_, (hr.src _).mpr rfl, fun y hy => (hr.src y).mp hy⟩
  · obtain ⟨j, rfl⟩ := (hD d).mp hd
    obtain ⟨a', -, hr⟩ := (hR j).atoms_inv a ha
    exact ⟨_, (hr.tgt _).mpr rfl, fun y hy => (hr.tgt y).mp hy⟩

end WellFormed

/-! ## The bundled encoding -/

section Bundle

/-- The encoding of instances: the universe is `univSet i`, the relations are computed
by `relBoolTag` (on the uncapped instance, whose disjuncts and alphabet are those of the
capped one). -/
def encoding (_q : Problem.Param) : Encoding (L _q) Problem.Instance where
  size := Problem.size
  Univ i := {t : Tag // t ∈ univSet i}
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool i {_} R x := relBoolTag i.alphabetSize i.query R fun j => (x j).1
  card_le := ⟨9, 2, fun i => by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    have := (card_univSet i).2
    nlinarith⟩
  le_card := ⟨1, 1, fun i => by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, pow_one, one_mul]
    have := (card_univSet i).1
    omega⟩

/-- The size of the encoding is the size of the instance. -/
theorem encoding_size (q : Problem.Param) : (encoding q).size = Problem.size := rfl

private theorem mem_univSet (i : Problem.Instance) (t : Tag) : t ∈ univSet i ↔
    match t with
    | .letter b => b < i.alphabetSize + 1
    | .bnd j => j < (cap i).bound
    | .ar j => j < (cap i).query.arity
    | .disj d => d < i.query.disjuncts.length
    | .pos d u => d < i.query.disjuncts.length ∧ u < (dj i.query d).output.length
    | .atom d j => d < i.query.disjuncts.length ∧ j < (dj i.query d).atoms.length
    | .var x => x ∈ allVars i.query
    | .state s => s ∈ allStates i.query
    | .pad j => j < Problem.size i := by
  cases t <;>
    simp only [univSet, coreSet, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      Finset.mem_biUnion, reduceCtorEq, and_false, exists_false, or_false, false_or,
      Tag.letter.injEq, Tag.bnd.injEq, Tag.ar.injEq, Tag.disj.injEq, Tag.pos.injEq,
      Tag.atom.injEq, Tag.var.injEq, Tag.state.injEq, Tag.pad.injEq, exists_eq_right,
      exists_eq_right_right, cap] <;>
    exact Iff.rfl

/-- The relations of an encoded instance are computed by `relBoolTag`. -/
@[simp] theorem encoding_relBool {q : Problem.Param} {i : Problem.Instance} {m : ℕ}
    (R : Language.crpqVM.Relations m) (x : Fin m → (encoding q).Univ i) :
    (encoding q).relBool i R x = relBoolTag i.alphabetSize i.query R (fun j => (x j).1) :=
  rfl

/-- An element of the universe of an encoded instance. -/
def mkU (q : Problem.Param) {i : Problem.Instance} (t : Tag) (h : t ∈ univSet i) :
    (encoding q).Univ i := ⟨t, h⟩

/-- The tag of an element built by `mkU`. -/
@[simp] theorem mkU_val (q : Problem.Param) {i : Problem.Instance} (t : Tag)
    (h : t ∈ univSet i) : (mkU q t h).1 = t := rfl

/-- Elements of an encoded instance are equal when their tags are. -/
theorem encoding_ext_iff {q : Problem.Param} {i : Problem.Instance}
    {x y : (encoding q).Univ i} : x = y ↔ x.1 = y.1 :=
  Subtype.ext_iff

private theorem enc_rel {q : Problem.Param} {i : Problem.Instance} {m : ℕ}
    (R : Language.crpqVM.Relations m) (x : Fin m → (encoding q).Univ i) :
    RelMap R x ↔ relBoolTag i.alphabetSize i.query R (fun j => (x j).1) = true :=
  Iff.rfl

end Bundle


/-! ## Encoded instances represent their capped version -/

section EncodedRepresents

variable {q : Problem.Param} {i : Problem.Instance}

private theorem exists_fin_val {n x : ℕ} : (∃ b : Fin n, (b : ℕ) = x) ↔ x < n :=
  ⟨fun ⟨b, h⟩ => h ▸ b.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩

private theorem atm_mem {Γ : Problem.UCRPQ} {d j : ℕ} (_hd : d < Γ.disjuncts.length)
    (hj : j < (dj Γ d).atoms.length) : atm Γ d j ∈ (dj Γ d).atoms := by
  rw [atm, List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

private theorem atm_src_mem {Γ : Problem.UCRPQ} {d j : ℕ} (hd : d < Γ.disjuncts.length)
    (hj : j < (dj Γ d).atoms.length) : (atm Γ d j).src ∈ allVars Γ :=
  mem_allVars_of (dj_mem hd) (Problem.CRPQ.src_mem_vars (atm_mem hd hj))

private theorem atm_tgt_mem {Γ : Problem.UCRPQ} {d j : ℕ} (hd : d < Γ.disjuncts.length)
    (hj : j < (dj Γ d).atoms.length) : (atm Γ d j).tgt ∈ allVars Γ :=
  mem_allVars_of (dj_mem hd) (Problem.CRPQ.tgt_mem_vars (atm_mem hd hj))

private theorem atm_states_mem {Γ : Problem.UCRPQ} {d j : ℕ} (hd : d < Γ.disjuncts.length)
    (hj : j < (dj Γ d).atoms.length) : nfaStates (atm Γ d j).lang ⊆ allStates Γ :=
  fun _ hs => mem_allStates.mpr ⟨_, dj_mem hd, _, atm_mem hd hj, hs⟩

/-- The letter denoted by the element `letter c` of an encoded instance is `c`. -/
private theorem letterVal_encoding (c : ℕ) (hc : c < i.alphabetSize + 1) :
    letterVal (A := (encoding q).Univ i) i.alphabetSize
      (mkU q (.letter c) ((mem_univSet i _).mpr hc)) = c := by
  unfold letterVal
  by_cases hcn : c < i.alphabetSize
  · have hl : CVLetter (mkU q (.letter c) ((mem_univSet i _).mpr hc)) := by
      simp [CVLetter, relBoolTag, hcn]
    rw [ite_eq_left hl]
    refine natCard_eq_of_bij _ (fun b : Fin c =>
      mkU q (.letter b) ((mem_univSet i _).mpr (by omega)))
      (fun b b' h => Fin.ext (by simpa using congrArg Subtype.val h)) fun x => ?_
    simp only [encoding_ext_iff]
    obtain ⟨t, ht⟩ := x
    cases t <;> simp [CVLetter, CVBefore, relBoolTag, exists_fin_val]
    omega
  · have hl : ¬CVLetter (mkU q (.letter c) ((mem_univSet i _).mpr hc)) := by
      simp [CVLetter, relBoolTag, hcn]
    rw [ite_eq_right hl]
    omega

private theorem atomRep_encoding (V τ : ℕ → (encoding q).Univ i)
    (hV : ∀ x, x ∈ allVars i.query → (V x).1 = .var x)
    (hτ : ∀ s, s ∈ allStates i.query → (τ s).1 = .state s)
    (d j : ℕ) (hd : d < i.query.disjuncts.length) (hj : j < (dj i.query d).atoms.length) :
    AtomRep i.alphabetSize V τ
      (mkU q (.atom d j) ((mem_univSet i _).mpr ⟨hd, hj⟩))
      (atm i.query d j) where
  src x := by
    rw [encoding_ext_iff, hV _ (atm_src_mem hd hj)]
    obtain ⟨t, ht⟩ := x
    cases t <;> simp [CVSrc, relBoolTag, eq_comm]
  tgt x := by
    rw [encoding_ext_iff, hV _ (atm_tgt_mem hd hj)]
    obtain ⟨t, ht⟩ := x
    cases t <;> simp [CVTgt, relBoolTag, eq_comm]
  init x := by
    constructor
    · intro h
      obtain ⟨t, ht⟩ := x
      cases t <;> simp [CVInit, relBoolTag] at h
      exact ⟨_, h, encoding_ext_iff.mpr (hτ _ (atm_states_mem hd hj (mem_nfaStates_init h)))⟩
    · rintro ⟨p, hp, rfl⟩
      simp [CVInit, relBoolTag, hτ _ (atm_states_mem hd hj (mem_nfaStates_init hp)), hp]
  final x := by
    constructor
    · intro h
      obtain ⟨t, ht⟩ := x
      cases t <;> simp [CVFinal, relBoolTag] at h
      exact ⟨_, h, encoding_ext_iff.mpr (hτ _ (atm_states_mem hd hj (mem_nfaStates_final h)))⟩
    · rintro ⟨p, hp, rfl⟩
      simp [CVFinal, relBoolTag, hτ _ (atm_states_mem hd hj (mem_nfaStates_final hp)), hp]
  trans_of s z s' h := by
    obtain ⟨ts, hs⟩ := s
    obtain ⟨tz, hz⟩ := z
    obtain ⟨ts', hs'⟩ := s'
    cases ts <;> simp [CVTrans, relBoolTag] at h
    cases tz <;> simp at h
    cases ts' <;> simp at h
    obtain ⟨b, hb, rfl⟩ := h
    have hz' := (mem_univSet i _).mp hz
    refine ⟨_, hb, encoding_ext_iff.mpr ?_, ?_, encoding_ext_iff.mpr ?_⟩
    · exact hτ _ (atm_states_mem hd hj (mem_nfaStates_src hb))
    · exact letterVal_encoding (q := q) _ hz'
    · exact hτ _ (atm_states_mem hd hj (mem_nfaStates_tgt hb))
  of_trans t ht := by
    have hc : min t.2.1 i.alphabetSize < i.alphabetSize + 1 :=
      Nat.lt_succ_of_le (min_le_right _ _)
    refine ⟨mkU q (.letter (min t.2.1 i.alphabetSize)) ((mem_univSet i _).mpr hc), ?_,
      letterVal_encoding _ hc⟩
    simp only [CVTrans, Encoding.relMap_iff, encoding_relBool]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hτ _ (atm_states_mem hd hj (mem_nfaStates_src ht)),
      hτ _ (atm_states_mem hd hj (mem_nfaStates_tgt ht)), relBoolTag, mkU_val,
      decide_eq_true_eq]
    exact ⟨t, ht, rfl, rfl, rfl⟩

/-- **The encoding of an instance represents the capped instance.** -/
theorem represents_encoding (q : Problem.Param) (i : Problem.Instance) :
    Represents ((encoding q).Univ i) (cap i) := by
  have hmem := mem_univSet i
  let V : ℕ → (encoding q).Univ i := fun x =>
    if h : Tag.var x ∈ univSet i then mkU q (.var x) h else mkU q (.letter 0) ((hmem _).mpr (by simp))
  let τ : ℕ → (encoding q).Univ i := fun x =>
    if h : Tag.state x ∈ univSet i then mkU q (.state x) h else mkU q (.letter 0) ((hmem _).mpr (by simp))
  have hV : ∀ x, x ∈ allVars i.query → (V x).1 = .var x := fun x hx => by
    simp only [V, dite_eq_left ((hmem (.var x)).mpr hx), mkU_val]
  have hτ : ∀ s, s ∈ allStates i.query → (τ s).1 = .state s := fun s hs => by
    simp only [τ, dite_eq_left ((hmem (.state s)).mpr hs), mkU_val]
  refine ⟨?_, ?_, ?_, fun j : Fin i.query.disjuncts.length =>
    mkU q (.disj j) ((hmem _).mpr j.2), V, τ,
    fun j j' h => Fin.ext (by simpa using congrArg Subtype.val h), fun x => ?_,
    fun x hx y hy h => ?_, fun x hx y hy h => ?_, fun j => ?_⟩
  · refine natCard_eq_of_bij _ (fun b : Fin i.alphabetSize =>
      mkU q (.letter b) ((hmem (.letter b)).mpr (Nat.lt_succ_of_lt b.2)))
      (fun b b' h => Fin.ext (by simpa using congrArg Subtype.val h)) fun x => ?_
    simp only [encoding_ext_iff]
    obtain ⟨t, ht⟩ := x
    cases t <;> simp [CVLetter, relBoolTag, exists_fin_val, cap]
  · refine natCard_eq_of_bij _ (fun b : Fin (cap i).bound =>
      mkU q (.bnd b) ((hmem _).mpr b.2))
      (fun b b' h => Fin.ext (by simpa using congrArg Subtype.val h)) fun x => ?_
    simp only [encoding_ext_iff]
    obtain ⟨t, ht⟩ := x
    have := (hmem t).mp ht
    cases t <;> simp [CVBnd, relBoolTag, exists_fin_val]
    exact this
  · refine natCard_eq_of_bij _ (fun b : Fin (cap i).query.arity =>
      mkU q (.ar b) ((hmem _).mpr b.2))
      (fun b b' h => Fin.ext (by simpa using congrArg Subtype.val h)) fun x => ?_
    simp only [encoding_ext_iff]
    obtain ⟨t, ht⟩ := x
    have := (hmem t).mp ht
    cases t <;> simp [CVAr, relBoolTag, exists_fin_val]
    exact this
  · simp only [encoding_ext_iff]
    obtain ⟨t, ht⟩ := x
    have := (hmem t).mp ht
    cases t <;> simp [CVDisj, relBoolTag, exists_fin_val, cap]
    exact this
  · have := congrArg Subtype.val h
    rw [hV x hx, hV y hy] at this
    simpa using this
  · have := congrArg Subtype.val h
    rw [hτ x hx, hτ y hy] at this
    simpa using this
  · -- the disjunct `j`
    have hj : j.val < i.query.disjuncts.length := j.2
    have hdj : dj i.query j = i.query.disjuncts[j] := List.getD_eq_getElem _ _ hj
    change DisjRep i.alphabetSize V τ _ i.query.disjuncts[j]
    rw [← hdj]
    refine ⟨⟨fun t => mkU q (.pos j t) ((hmem _).mpr ⟨hj, t.2⟩),
      fun t t' h => Fin.ext (by simpa using congrArg Subtype.val h),
      fun p => ?_, fun t t' => ?_, fun t x => ?_⟩, fun a ha => ?_, fun α h => ?_⟩
    · simp only [encoding_ext_iff]
      obtain ⟨tp, hp⟩ := p
      have := (hmem tp).mp hp
      cases tp <;> simp [CVPosOf, relBoolTag, exists_fin_val]
      exact ⟨fun h => ⟨h.symm, h ▸ this.2⟩, fun h => h.1.symm⟩
    · simp [CVBefore, relBoolTag]
    · have hout : (dj i.query j).output[t] ∈ allVars i.query :=
        mem_allVars_of (dj_mem hj) (Problem.CRPQ.mem_vars_of_mem_output (List.getElem_mem _))
      rw [encoding_ext_iff, hV _ hout]
      obtain ⟨tx, hx⟩ := x
      cases tx <;> simp [CVOutVar, relBoolTag, eq_comm]
    · obtain ⟨jj, hjj, rfl⟩ := List.mem_iff_getElem.mp ha
      have := atomRep_encoding (q := q) V τ hV hτ j jj hj hjj
      rw [atm, List.getD_eq_getElem _ _ hjj] at this
      exact ⟨_, by simp [CVAtomOf, relBoolTag], this⟩
    · obtain ⟨tα, hα⟩ := α
      have hα' := (hmem tα).mp hα
      cases tα <;> simp [CVAtomOf, relBoolTag] at h
      subst h
      exact ⟨_, atm_mem hj hα'.2, atomRep_encoding V τ hV hτ _ _ hj hα'.2⟩

end EncodedRepresents


/-! ## Faithfulness -/

section Faithful

/-- Encoded instances are well formed. -/
theorem wellFormed_encoding (q : Problem.Param) (i : Problem.Instance) :
    wellFormed q ((encoding q).Univ i) := by
  change (encoding q).Univ i ⊨ wfSentence q
  rw [realize_wfSentence]
  refine ⟨fun x => ?_, fun x y z h1 h2 => ?_, fun x y h1 h2 => ?_,
    wf_of_represents (represents_encoding q i)⟩
  · obtain ⟨t, ht⟩ := x
    cases t <;> simp [CVBefore, relBoolTag]
  · obtain ⟨tx, hx⟩ := x
    obtain ⟨ty, hy⟩ := y
    obtain ⟨tz, hz⟩ := z
    cases tx <;> cases ty <;> simp [CVBefore, relBoolTag] at h1 <;>
      cases tz <;> simp [CVBefore, relBoolTag] at h2 ⊢ <;> omega
  · rw [encoding_ext_iff]
    obtain ⟨tx, hx⟩ := x
    obtain ⟨ty, hy⟩ := y
    cases tx <;> simp [CVLetter, relBoolTag] at h1
    cases ty <;> simp [CVLetter, relBoolTag] at h2
    simp [CVBefore, relBoolTag]
    omega

/-- **Faithfulness**: an instance is a yes-instance exactly when its encoding is a
well-formed structure on which the abstract problem holds. -/
theorem faithful (q : Problem.Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := by
  intro i
  rw [DecisionProblem.min_holds]
  constructor
  · intro h
    exact ⟨wellFormed_encoding q i, cap i, represents_encoding q i, (isYes_cap q i).mpr h⟩
  · rintro ⟨-, i', hi', hy⟩
    exact (isYes_cap q i).mp ((isYes_iff_of_represents q (represents_encoding q i) hi').mpr hy)

end Faithful


/-! ## The decoding -/

section Decoder

variable (S : FinPresentation Language.crpqVM)

/-- The relations of a presented structure are decidable. -/
instance decidableRelMapPresentation {m : ℕ} (R : Language.crpqVM.Relations m)
    (x : Fin m → Fin S.card) : Decidable (RelMap R x) :=
  decidable_of_iff _ (FinPresentation.relMap_iff S R x).symm

/-- Well-formedness of a presented structure is decidable. -/
instance decidableWFProp : Decidable (WFProp (Fin S.card)) := by
  unfold WFProp CVBefore CVLetter CVDisj CVPosOf CVOutVar CVAtomOf CVSrc CVTgt
  refine instDecidableAnd (dp := inferInstance) (dq := instDecidableAnd (dp := inferInstance)
    (dq := instDecidableAnd (dp := inferInstance) (dq := instDecidableAnd (dp := inferInstance)
    (dq := instDecidableAnd (dp := inferInstance) (dq := instDecidableAnd (dp := inferInstance)
    (dq := inferInstance))))))

/-- The elements of a presented structure, in increasing order. -/
def elems : List (Fin S.card) := List.finRange S.card

/-- The number of letters of a presented structure. -/
def decN : ℕ := (Finset.univ.filter fun x : Fin S.card => S.relBool cvLetter ![x]).card

/-- The letter denoted by an element of a presented structure (`letterVal`, computed). -/
def decLetterVal (z : Fin S.card) : ℕ :=
  if S.relBool cvLetter ![z] then
    (Finset.univ.filter fun y => S.relBool cvLetter ![y] && S.relBool cvBefore ![y, z]).card
  else decN S

/-- The number of output entries of the disjunct `d` before the entry `p`. -/
def decPosRank (d p : Fin S.card) : ℕ :=
  (Finset.univ.filter fun p' => S.relBool cvPosOf ![p', d] && S.relBool cvBefore ![p', p]).card

/-- The output entries of the disjunct `d`, in the order `before`. -/
def decPositions (d : Fin S.card) : List (Fin S.card) :=
  ((elems S).filter fun p => S.relBool cvPosOf ![p, d]).mergeSort
    fun p p' => decide (decPosRank S d p ≤ decPosRank S d p')

/-- The first element satisfying `P` (or `dflt` if there is none). -/
def decFirst (P : Fin S.card → Bool) (dflt : Fin S.card) : Fin S.card :=
  ((elems S).find? P).getD dflt

/-- The NFA of the atom `α`: its transitions, initial and final states, states being
numbered by their index and letters read by `decLetterVal`. -/
def decNFA (α : Fin S.card) : Problem.NFAData :=
  ⟨(elems S).flatMap fun s => (elems S).flatMap fun z =>
      ((elems S).filter fun s' => S.relBool cvTrans ![α, s, z, s']).map
        fun s' => (s.val, decLetterVal S z, s'.val),
    ((elems S).filter fun s => S.relBool cvInit ![α, s]).map Fin.val,
    ((elems S).filter fun s => S.relBool cvFinal ![α, s]).map Fin.val⟩

/-- The atom `α`: its source, NFA and target. -/
def decAtom (α : Fin S.card) : Problem.Atom :=
  ⟨(decFirst S (fun x => S.relBool cvSrc ![α, x]) α).val, decNFA S α,
    (decFirst S (fun x => S.relBool cvTgt ![α, x]) α).val⟩

/-- The disjunct `d`: the variables of its output entries, in order, and its atoms. -/
def decCRPQ (d : Fin S.card) : Problem.CRPQ :=
  ⟨(decPositions S d).map fun p => (decFirst S (fun x => S.relBool cvOutVar ![p, x]) p).val,
    ((elems S).filter fun α => S.relBool cvAtomOf ![α, d]).map (decAtom S)⟩

/-- The disjuncts of a presented structure. -/
def decDisjuncts : List (Fin S.card) := (elems S).filter fun d => S.relBool cvDisj ![d]

/-- The instance read off a presented structure. -/
def decRead : Problem.Instance :=
  ⟨decN S,
    ⟨(Finset.univ.filter fun x : Fin S.card => S.relBool cvAr ![x]).card,
      (decDisjuncts S).map (decCRPQ S)⟩,
    (Finset.univ.filter fun x : Fin S.card => S.relBool cvBnd ![x]).card⟩

/-- The decoder: a nonempty well-formed presented structure is read off as an instance;
other structures are junk. -/
def decode : Option Problem.Instance :=
  if 0 < S.card ∧ WFProp (Fin S.card) then some (decRead S) else none

end Decoder


/-! ## Well-formed presented structures represent their decoding -/

section DecoderProofs

variable {S : FinPresentation Language.crpqVM}

private theorem mem_elems (x : Fin S.card) : x ∈ elems S := List.mem_finRange x

private theorem nodup_elems : (elems S).Nodup := List.nodup_finRange _

private theorem decFirst_eq {P : Fin S.card → Bool} {dflt x : Fin S.card} (hx : P x = true)
    (hu : ∀ y, P y = true → y = x) : decFirst S P dflt = x := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr ⟨x, mem_elems x, hx⟩ : ((elems S).find? P).isSome)
  unfold decFirst
  rw [hy, Option.getD_some]
  exact hu y (List.find?_some hy)

private theorem natCard_pres (P : Fin S.card → Bool) :
    Nat.card {x : Fin S.card // P x = true} = (Finset.univ.filter fun x => P x).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem letterVal_dec (z : Fin S.card) :
    letterVal (A := Fin S.card) (decN S) z = decLetterVal S z := by
  unfold letterVal decLetterVal
  by_cases h : S.relBool cvLetter ![z] = true
  · have h' : CVLetter z := h
    rw [ite_eq_left h', ite_eq_left h]
    have := natCard_pres (S := S) fun y => S.relBool cvLetter ![y] && S.relBool cvBefore ![y, z]
    simp only [Bool.and_eq_true] at this
    exact this
  · have h' : ¬CVLetter z := h
    rw [ite_eq_right h', ite_eq_right h]

private theorem decLetterVal_le (z : Fin S.card) : decLetterVal S z ≤ decN S := by
  unfold decLetterVal
  split
  · exact Finset.card_le_card fun y hy => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hy ⊢
      exact hy.1
  · exact le_rfl

private theorem mem_decPositions {d p : Fin S.card} :
    p ∈ decPositions S d ↔ CVPosOf p d := by
  simp only [decPositions, List.mem_mergeSort, List.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_elems p, h⟩⟩

private theorem nodup_decPositions (d : Fin S.card) : (decPositions S d).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_elems.filter _)

private theorem rank_lt (hW : WFProp (Fin S.card)) {d p p' : Fin S.card}
    (hp : CVPosOf p d) (hpp' : CVBefore p p') :
    decPosRank S d p < decPosRank S d p' := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun y hy => ?_).mpr ⟨p, ?_, ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hy ⊢
    exact ⟨hy.1, hW.2.1 y p p' hy.2 hpp'⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true]
    exact ⟨hp, hpp'⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, not_and]
    exact fun _ h => hW.1 p h

private theorem before_decPositions (hW : WFProp (Fin S.card)) {d : Fin S.card}
    (hd : CVDisj d) (a b : ℕ) (ha : a < (decPositions S d).length)
    (hb : b < (decPositions S d).length) :
    CVBefore (decPositions S d)[a] (decPositions S d)[b] ↔ a < b := by
  have hpos : ∀ k (hk : k < (decPositions S d).length), CVPosOf (decPositions S d)[k] d := fun k hk =>
    mem_decPositions.mp (List.getElem_mem hk)
  have hsorted : (decPositions S d).Pairwise fun p p' => decide (decPosRank S d p ≤ decPosRank S d p') = true :=
    List.pairwise_mergeSort (fun x y z h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
      (fun x y => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
  have hle : ∀ k k' (hk : k < (decPositions S d).length) (hk' : k' < (decPositions S d).length), k < k' →
      decPosRank S d (decPositions S d)[k] ≤ decPosRank S d (decPositions S d)[k'] := fun k k' hk hk' h => by
    simpa using List.pairwise_iff_getElem.mp hsorted k k' hk hk' h
  have hne : ∀ k k' (hk : k < (decPositions S d).length) (hk' : k' < (decPositions S d).length), k ≠ k' → (decPositions S d)[k] ≠ (decPositions S d)[k'] :=
    fun k k' hk hk' h he => h ((nodup_decPositions d).getElem_inj_iff.mp he)
  constructor
  · intro h
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact hab
    · exact absurd h (hW.1 _)
    · have := hle b a hb ha hab
      have := rank_lt hW (hpos a ha) h
      omega
  · intro hab
    rcases hW.2.2.2.1 d _ _ hd (hpos a ha) (hpos b hb) with h | h | h
    · exact absurd h (hne a b ha hb (Nat.ne_of_lt hab))
    · exact h
    · have := hle a b ha hb hab
      have := rank_lt hW (hpos b hb) h
      omega

private theorem atomRep_dec (hW : WFProp (Fin S.card)) (V : ℕ → Fin S.card)
    (hV : ∀ x : Fin S.card, V x.val = x) {d α : Fin S.card} (hd : CVDisj d)
    (hα : CVAtomOf α d) : AtomRep (decN S) V V α (decAtom S α) where
  src x := by
    obtain ⟨x0, hx0, hu⟩ := hW.2.2.2.2.2.1 d α hd hα
    have : decFirst S (fun x => S.relBool cvSrc ![α, x]) α = x0 := decFirst_eq hx0 hu
    simp only [decAtom, this, hV]
    exact ⟨hu x, fun h => h ▸ hx0⟩
  tgt x := by
    obtain ⟨x0, hx0, hu⟩ := hW.2.2.2.2.2.2 d α hd hα
    have : decFirst S (fun x => S.relBool cvTgt ![α, x]) α = x0 := decFirst_eq hx0 hu
    simp only [decAtom, this, hV]
    exact ⟨hu x, fun h => h ▸ hx0⟩
  init s := by
    simp only [decAtom, decNFA, List.mem_map, List.mem_filter]
    constructor
    · intro h
      exact ⟨s.val, ⟨s, ⟨mem_elems s, h⟩, rfl⟩, hV s⟩
    · rintro ⟨_, ⟨s', ⟨-, h⟩, rfl⟩, rfl⟩
      rw [hV]
      exact h
  final s := by
    simp only [decAtom, decNFA, List.mem_map, List.mem_filter]
    constructor
    · intro h
      exact ⟨s.val, ⟨s, ⟨mem_elems s, h⟩, rfl⟩, hV s⟩
    · rintro ⟨_, ⟨s', ⟨-, h⟩, rfl⟩, rfl⟩
      rw [hV]
      exact h
  trans_of s z s' h := by
    refine ⟨(s.val, decLetterVal S z, s'.val), ?_, hV s, ?_, hV s'⟩
    · simp only [decAtom, decNFA]
      exact List.mem_flatMap.mpr ⟨s, mem_elems s, List.mem_flatMap.mpr ⟨z, mem_elems z,
        List.mem_map.mpr ⟨s', List.mem_filter.mpr ⟨mem_elems s', h⟩, rfl⟩⟩⟩
    · rw [letterVal_dec, min_eq_left (decLetterVal_le z)]
  of_trans t ht := by
    simp only [decAtom, decNFA, List.mem_flatMap, List.mem_map, List.mem_filter] at ht
    obtain ⟨s, -, z, -, s', ⟨-, h⟩, rfl⟩ := ht
    refine ⟨z, ?_, ?_⟩
    · simp only [hV]
      exact h
    · rw [letterVal_dec, min_eq_left (decLetterVal_le z)]

private theorem disjRep_dec (hW : WFProp (Fin S.card)) (V : ℕ → Fin S.card)
    (hV : ∀ x : Fin S.card, V x.val = x) {d : Fin S.card} (hd : CVDisj d) :
    DisjRep (decN S) V V d (decCRPQ S d) where
  pos := by
    have hlen : (decCRPQ S d).output.length = (decPositions S d).length := by
      simp [decCRPQ]
    refine ⟨fun t => (decPositions S d)[t.val]'(hlen ▸ t.2), fun t t' h => Fin.ext
      ((nodup_decPositions d).getElem_inj_iff.mp h), fun p => ?_, fun t t' => ?_,
      fun t x => ?_⟩
    · rw [← mem_decPositions, List.mem_iff_getElem]
      exact ⟨fun ⟨k, hk, he⟩ => ⟨⟨k, hlen ▸ hk⟩, he⟩, fun ⟨t, he⟩ => ⟨t.val, _, he⟩⟩
    · rw [before_decPositions hW hd, Fin.lt_def]
    · have hp : CVPosOf (decPositions S d)[t.val] d :=
        mem_decPositions.mp (List.getElem_mem _)
      obtain ⟨x0, hx0, hu⟩ := hW.2.2.2.2.1 d _ hd hp
      have hdf : decFirst S (fun x => S.relBool cvOutVar ![(decPositions S d)[t.val], x])
          (decPositions S d)[t.val] = x0 := decFirst_eq hx0 hu
      have hout : (decCRPQ S d).output[t] = x0.val := by
        change (decCRPQ S d).output[t.val] = x0.val
        simp only [decCRPQ, List.getElem_map, hdf]
      rw [hout, hV]
      exact ⟨hu x, fun h => h ▸ hx0⟩
  atoms a ha := by
    simp only [decCRPQ, List.mem_map, List.mem_filter] at ha
    obtain ⟨α, ⟨-, hα⟩, rfl⟩ := ha
    exact ⟨α, hα, atomRep_dec hW V hV hd hα⟩
  atoms_inv α hα :=
    ⟨decAtom S α, List.mem_map.mpr ⟨α, List.mem_filter.mpr ⟨mem_elems α, hα⟩, rfl⟩,
      atomRep_dec hW V hV hd hα⟩

private theorem lt_card_of_mem_vars {d : Fin S.card} {x : ℕ} (hx : x ∈ (decCRPQ S d).vars) :
    x < S.card := by
  simp only [Problem.CRPQ.vars, decCRPQ, Finset.mem_union, List.mem_toFinset,
    List.mem_map] at hx
  rcases hx with (⟨p, -, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
  · exact Fin.isLt _
  · obtain ⟨α, -, rfl⟩ := ha
    exact Fin.isLt _
  · obtain ⟨α, -, rfl⟩ := ha
    exact Fin.isLt _

private theorem lt_card_of_mem_states {α : Fin S.card} {x : ℕ}
    (hx : x ∈ nfaStates (decAtom S α).lang) : x < S.card := by
  simp only [nfaStates, decAtom, decNFA, Finset.mem_union, List.mem_toFinset, List.mem_map,
    List.mem_flatMap, List.mem_filter] at hx
  rcases hx with ((⟨_, ⟨s, -, z, -, s', -, rfl⟩, rfl⟩ | ⟨_, ⟨s, -, z, -, s', -, rfl⟩, rfl⟩) |
    ⟨s, -, rfl⟩) | ⟨s, -, rfl⟩ <;> exact Fin.isLt _

/-- **A nonempty well-formed presented structure represents the instance read off it.** -/
theorem represents_decRead (hpos : 0 < S.card) (hW : WFProp (Fin S.card)) :
    Represents (Fin S.card) (decRead S) := by
  let V : ℕ → Fin S.card := fun m => ⟨m % S.card, Nat.mod_lt _ hpos⟩
  have hV : ∀ x : Fin S.card, V x.val = x := fun x => Fin.ext (Nat.mod_eq_of_lt x.2)
  have hVinj : ∀ x y, x < S.card → y < S.card → V x = V y → x = y := fun x y hx hy h => by
    have := congrArg Fin.val h
    simpa [V, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using this
  have hlen : (decRead S).query.disjuncts.length = (decDisjuncts S).length := by
    simp [decRead]
  have hmemD : ∀ x, x ∈ decDisjuncts S ↔ CVDisj x := fun x => by
    simp only [decDisjuncts, List.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_elems x, h⟩⟩
  refine ⟨natCard_pres _, natCard_pres _, natCard_pres _, fun j =>
    (decDisjuncts S)[j.val]'(hlen ▸ j.2), V, V, fun j j' h => Fin.ext
    ((nodup_elems.filter _).getElem_inj_iff.mp h), fun x => ?_, fun x hx y hy h => ?_,
    fun x hx y hy h => ?_, fun j => ?_⟩
  · rw [← hmemD, List.mem_iff_getElem]
    exact ⟨fun ⟨k, hk, he⟩ => ⟨⟨k, hlen ▸ hk⟩, he⟩, fun ⟨t, he⟩ => ⟨t.val, _, he⟩⟩
  · obtain ⟨γ, hγ, hx⟩ := mem_allVars.mp hx
    obtain ⟨γ', hγ', hy⟩ := mem_allVars.mp hy
    simp only [decRead, List.mem_map] at hγ hγ'
    obtain ⟨d, -, rfl⟩ := hγ
    obtain ⟨d', -, rfl⟩ := hγ'
    exact hVinj x y (lt_card_of_mem_vars hx) (lt_card_of_mem_vars hy) h
  · obtain ⟨γ, hγ, a, ha, hx⟩ := mem_allStates.mp hx
    obtain ⟨γ', hγ', a', ha', hy⟩ := mem_allStates.mp hy
    simp only [decRead, List.mem_map] at hγ hγ'
    obtain ⟨d, -, rfl⟩ := hγ
    obtain ⟨d', -, rfl⟩ := hγ'
    simp only [decCRPQ, List.mem_map] at ha ha'
    obtain ⟨α, -, rfl⟩ := ha
    obtain ⟨α', -, rfl⟩ := ha'
    exact hVinj x y (lt_card_of_mem_states hx) (lt_card_of_mem_states hy) h
  · have hd : CVDisj ((decDisjuncts S)[j.val]'(hlen ▸ j.2)) :=
      (hmemD _).mp (List.getElem_mem _)
    have : (decRead S).query.disjuncts[j] =
        decCRPQ S ((decDisjuncts S)[j.val]'(hlen ▸ j.2)) := by
      change (decRead S).query.disjuncts[j.val] = _
      simp only [decRead, List.getElem_map]
    rw [this]
    exact disjRep_dec hW V hV hd

end DecoderProofs

/-- The decoding of well-formed structures into instances, with the same answer. -/
def decoding (q : Problem.Param) :
    Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec := decode
  sound S i hi := by
    unfold decode at hi
    split_ifs at hi with h
    · obtain ⟨hpos, hW⟩ := h
      cases hi
      have hrep := represents_decRead hpos hW
      exact ⟨fun hy => ⟨_, hrep, hy⟩, fun ⟨i', hi', hy⟩ =>
        (isYes_iff_of_represents q hrep hi').mpr hy⟩
    · exact absurd hi (by simp)
  total S hpos hW := by
    have : WFProp (Fin S.card) := (realize_wfSentence q _).mp hW
    simp [decode, hpos, this]



/-! ## Running the encoder and the decoder -/

section Examples

/-- A small instance: the alphabet `{0}`, the CRPQ `γ(x₀) = x₀ —L→ x₁` where `L = {0}` is
recognized by the NFA with the single transition `(0, 0, 1)`, initial state `0` and final
state `1`, and the bound `1`. -/
def exampleInstance : Problem.Instance :=
  ⟨1, ⟨1, [⟨[0], [⟨0, ⟨[(0, 0, 1)], [0], [1]⟩, 1⟩]⟩]⟩, 1⟩

/-- A presented structure with ten elements representing `exampleInstance` (its encoding
without the padding and the element for letters outside the alphabet): `0` is the letter, `1` the disjunct, `2` its output entry, `3` its
atom, `4` and `5` the variables, `6` and `7` the states, `8` the bound element and `9`
the arity element. -/
def examplePresentation : FinPresentation Language.crpqVM where
  card := 10
  relBool := fun {n} R =>
    match n, R with
    | _, .letter => fun x => x 0 == 0
    | _, .bnd => fun x => x 0 == 8
    | _, .ar => fun x => x 0 == 9
    | _, .disj => fun x => x 0 == 1
    | _, .before => fun _ => false
    | _, .posOf => fun x => x 0 == 2 && x 1 == 1
    | _, .outVar => fun x => x 0 == 2 && x 1 == 4
    | _, .atomOf => fun x => x 0 == 3 && x 1 == 1
    | _, .src => fun x => x 0 == 3 && x 1 == 4
    | _, .tgt => fun x => x 0 == 3 && x 1 == 5
    | _, .init => fun x => x 0 == 3 && x 1 == 6
    | _, .final => fun x => x 0 == 3 && x 1 == 7
    | _, .trans => fun x => x 0 == 3 && x 1 == 6 && x 2 == 0 && x 3 == 7

section
set_option linter.hashCommand false

#guard (encoding .crpq).relBool exampleInstance cvSrc
  ![mkU _ (.atom 0 0) (by decide), mkU _ (.var 0) (by decide)]
#guard !(encoding .crpq).relBool exampleInstance cvSrc
  ![mkU _ (.atom 0 0) (by decide), mkU _ (.var 1) (by decide)]
#guard (encoding .crpq).relBool exampleInstance cvTrans
  ![mkU _ (.atom 0 0) (by decide), mkU _ (.state 0) (by decide),
    mkU _ (.letter 0) (by decide), mkU _ (.state 1) (by decide)]
#guard (encoding .crpq).relBool exampleInstance cvLetter ![mkU _ (.letter 0) (by decide)]
#guard !(encoding .crpq).relBool exampleInstance cvLetter ![mkU _ (.letter 1) (by decide)]
#guard (decode examplePresentation).isSome
#guard decode examplePresentation =
  some ⟨1, ⟨1, [⟨[4], [⟨4, ⟨[(6, 0, 7)], [6], [7]⟩, 5⟩]⟩]⟩, 1⟩

end

end Examples

end Spec

/-- **Theorem 7.2 (lower bounds)** of Figueira, Morvan, Romero: for both classes of
queries (CRPQs and UCRPQs), the variable-minimization problem, on well-formed structures,
is ExpSpace-hard. -/
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.EXPSPACE.Hard (Spec.wellFormed q ⊓ Spec.problem q)
