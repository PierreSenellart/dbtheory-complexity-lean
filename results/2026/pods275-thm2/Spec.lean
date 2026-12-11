import Problem
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Numbers.Binary
import DescriptiveComplexity.RecursivelyEnumerable

/-!
# Bag containment of a Boolean UCQ in a Boolean CQ over non-trivial structures, on finite structures

The concrete problem is `Problem.IsYes` (see `Problem.lean`). This file fixes a relational
vocabulary `Spec.L` for its instances, the decision problem `Spec.problem` on finite
`Spec.L`-structures, the first-order well-formedness condition `Spec.wfSentence`, an encoding
`Spec.encoding` of concrete instances with its faithfulness proof `Spec.faithful`, and a
computable decoding `Spec.decoding`. See `Spec.NOTES.md` for the description of the encoding.

## Layout of an instance as a structure

The universe has three kinds of elements:

* one element per CQ: the disjuncts of `Φ_s` (marked `small`) and the CQ `φ_b` (marked `big`);
* one element per atom occurrence, attached by `atom(a, q)` to the CQ `q` it belongs to;
* *positions*, marked `pos` and linearly ordered by `lt`. They serve both as argument indices
  and as bit indices: the `j`-th position is the one with exactly `j` positions below it.

An atom `a` carries:

* its relation name in binary: `relBit(a, p)` when the bit of rank `p` of the name is `1`;
* the kind of each of its arguments: `var(a, p)`, `cnst(a, p)`, `mars(a, p)` or `venus(a, p)`
  when the argument of index (the rank of) `p` is a variable, a constant of `Σ`, `♂` or `♀`;
* the name of each argument that is a variable or a constant of `Σ`, in binary:
  `argBit(a, p, b)` when the bit of rank `b` of the name of the argument of index `p` is `1`.
-/

namespace FirstOrder

namespace Language

/-- The relational vocabulary of instances `(Φ_s, φ_b)`: CQ elements, atom elements and
linearly ordered positions, with relations for the relation names, the kinds and the names of
the arguments of the atoms. -/
fo_language bagUcq with bu where
  /-- `small(q)`: `q` is a disjunct of the UCQ `Φ_s`. -/
  small : 1
  /-- `big(q)`: `q` is the CQ `φ_b`. -/
  big : 1
  /-- `atom(a, q)`: `a` is an atom of the CQ `q`. -/
  atom : 2
  /-- `pos(p)`: `p` is a position (an argument index and a bit index). -/
  pos : 1
  /-- `lt(p, p')`: position `p` comes before position `p'`. -/
  lt : 2
  /-- `relBit(a, p)`: the bit of rank `p` of the relation name of the atom `a` is `1`. -/
  relBit : 2
  /-- `var(a, p)`: the argument of index `p` of the atom `a` is a variable. -/
  var : 2
  /-- `cnst(a, p)`: the argument of index `p` of the atom `a` is a constant of `Σ`. -/
  cnst : 2
  /-- `mars(a, p)`: the argument of index `p` of the atom `a` is `♂`. -/
  mars : 2
  /-- `venus(a, p)`: the argument of index `p` of the atom `a` is `♀`. -/
  venus : 2
  /-- `argBit(a, p, b)`: the bit of rank `b` of the name (variable or constant index) of the
  argument of index `p` of the atom `a` is `1`. -/
  argBit : 3

end Language

end FirstOrder

namespace Spec

open FirstOrder Language Structure Problem
open DescriptiveComplexity (DecisionProblem Encoding Decoding FinPresentation)

/-- The vocabulary of the encoded instances. -/
abbrev L : Language := Language.bagUcq

/-! ### Reading a structure -/

section Reading

variable {A : Type} [L.Structure A]

/-- `q` is a disjunct of `Φ_s`. -/
def Small (q : A) : Prop := RelMap buSmall ![q]
/-- `q` is the CQ `φ_b`. -/
def Big (q : A) : Prop := RelMap buBig ![q]
/-- `a` is an atom of the CQ `q`. -/
def AtomIn (a q : A) : Prop := RelMap buAtom ![a, q]
/-- `p` is a position. -/
def Pos (p : A) : Prop := RelMap buPos ![p]
/-- Position `p` comes before position `p'`. -/
def Lt (p p' : A) : Prop := RelMap buLt ![p, p']
/-- Bit `p` of the relation name of `a` is set. -/
def RelBit (a p : A) : Prop := RelMap buRelBit ![a, p]
/-- Argument `p` of `a` is a variable. -/
def ArgVar (a p : A) : Prop := RelMap buVar ![a, p]
/-- Argument `p` of `a` is a constant of `Σ`. -/
def ArgCnst (a p : A) : Prop := RelMap buCnst ![a, p]
/-- Argument `p` of `a` is `♂`. -/
def ArgMars (a p : A) : Prop := RelMap buMars ![a, p]
/-- Argument `p` of `a` is `♀`. -/
def ArgVenus (a p : A) : Prop := RelMap buVenus ![a, p]
/-- Bit `b` of the name of argument `p` of `a` is set. -/
def ArgBit (a p b : A) : Prop := RelMap buArgBit ![a, p, b]

/-- `a` has an argument at index `p`. -/
def HasArg (a p : A) : Prop := ArgVar a p ∨ ArgCnst a p ∨ ArgMars a p ∨ ArgVenus a p

/-- The rank of an element among the positions: the number of positions below it. -/
noncomputable def rank (p : A) : ℕ := Nat.card {p' : A // Pos p' ∧ Lt p' p}

open Classical in
/-- The number written in binary by a set `B` of positions: the sum of `2 ^ rank p` over the
positions `p` in `B`. -/
noncomputable def binVal (B : A → Prop) : ℕ :=
  ∑ᶠ p : A, if Pos p ∧ B p then 2 ^ rank p else 0

/-- The arity of an atom element: the number of positions at which it has an argument. -/
noncomputable def arity (a : A) : ℕ := Nat.card {p : A // Pos p ∧ HasArg a p}

/-- The argument of index `j` of `a` is of the kind `K`. -/
def KindAt (K : A → A → Prop) (a : A) (j : ℕ) : Prop := ∃ p, Pos p ∧ rank p = j ∧ K a p

/-- The name (variable or constant index) of the argument of index `j` of `a`, read in
binary. -/
noncomputable def nameAt (a : A) (j : ℕ) : ℕ :=
  binVal fun b => ∃ p, Pos p ∧ rank p = j ∧ ArgBit a p b

open Classical in
/-- The argument of index `j` of the atom element `a`. -/
noncomputable def termAt (a : A) (j : ℕ) : Problem.Term :=
  if KindAt ArgVar a j then .var (nameAt a j)
  else if KindAt ArgCnst a j then .cnst (nameAt a j)
  else if KindAt ArgMars a j then .mars
  else .venus

/-- The atom written by the atom element `a`. -/
noncomputable def atomOf (a : A) : Atom :=
  ⟨binVal (RelBit a), List.ofFn fun j : Fin (arity a) => termAt a j⟩

/-- The atoms of the CQ element `q`. -/
def atomsOf (q : A) : Set Atom := {α | ∃ a, AtomIn a q ∧ atomOf a = α}

/-- The atoms of all CQ elements. -/
def allAtoms (A : Type) [L.Structure A] : Set Atom :=
  {α | ∃ q : A, (Small q ∨ Big q) ∧ α ∈ atomsOf q}

/-- Every relation name is used with a single arity. -/
def Consistent (A : Type) [L.Structure A] : Prop :=
  ∀ α ∈ allAtoms A, ∀ β ∈ allAtoms A, α.rel = β.rel → α.args.length = β.args.length

end Reading

/-- The number of homomorphisms from the conjunction of a set `S` of atoms to `D`, as in
`Problem.CQ.eval`: assignments of the variables of `S` satisfying every atom of `S`. -/
noncomputable def setEval (D : Str) (S : Set Atom) : ℕ :=
  Nat.card {h : {x : ℕ // ∃ α ∈ S, Problem.Term.var x ∈ α.args} → D.Dom //
    ∃ g : ℕ → D.Dom, (∀ x, g x.1 = h x) ∧ ∀ α ∈ S, α.Holds D g}

/-- On the atoms of a CQ, `setEval` is `Problem.CQ.eval`. -/
theorem setEval_list (D : Str) (q : CQ) : setEval D {α | α ∈ q} = CQ.eval D q := by
  rfl

open Classical in
/-- The semantics on structures: there is exactly one `big` element `b`, at least one `small`
element, every relation name is used with a single arity, and for every finite non-trivial
`D`, the sum over the `small` elements `q` of the number of homomorphisms from the atoms of `q`
to `D` is at most the number of homomorphisms from the atoms of `b` to `D`. -/
def Holds (A : Type) [L.Structure A] : Prop :=
  ∃ b : A, Big b ∧ (∀ b', Big b' → b' = b) ∧ (∃ q : A, Small q) ∧ Consistent A ∧
    ∀ D : Str, D.NonTrivial →
      (∑ᶠ q : A, if Small q then setEval D (atomsOf q) else 0) ≤ setEval D (atomsOf b)

/-! ### Isomorphism invariance -/

section Iso

variable {A B : Type} [L.Structure A] [L.Structure B] (φ : A ≃[L] B)

include φ in
private theorem relMap_equiv₃' (r : L.Relations 3) (a b c : A) :
    RelMap r ![φ a, φ b, φ c] ↔ RelMap r ![a, b, c] := by
  have h := StrongHomClass.map_rel φ r ![a, b, c]
  have hv : φ ∘ ![a, b, c] = ![φ a, φ b, φ c] := by
    funext j
    fin_cases j <;> simp
  rw [hv] at h
  exact h

private theorem small_iso (q : A) : Small (φ q) ↔ Small q :=
  (DescriptiveComplexity.relMap_equiv₁ φ _ q).symm
private theorem big_iso (q : A) : Big (φ q) ↔ Big q :=
  (DescriptiveComplexity.relMap_equiv₁ φ _ q).symm
private theorem pos_iso (q : A) : Pos (φ q) ↔ Pos q :=
  (DescriptiveComplexity.relMap_equiv₁ φ _ q).symm
private theorem atomIn_iso (a q : A) : AtomIn (φ a) (φ q) ↔ AtomIn a q :=
  (DescriptiveComplexity.relMap_equiv₂ φ _ a q).symm
private theorem lt_iso (a q : A) : Lt (φ a) (φ q) ↔ Lt a q :=
  (DescriptiveComplexity.relMap_equiv₂ φ _ a q).symm
private theorem relBit_iso (a q : A) : RelBit (φ a) (φ q) ↔ RelBit a q :=
  (DescriptiveComplexity.relMap_equiv₂ φ _ a q).symm
private theorem argVar_iso (a q : A) : ArgVar (φ a) (φ q) ↔ ArgVar a q :=
  (DescriptiveComplexity.relMap_equiv₂ φ _ a q).symm
private theorem argCnst_iso (a q : A) : ArgCnst (φ a) (φ q) ↔ ArgCnst a q :=
  (DescriptiveComplexity.relMap_equiv₂ φ _ a q).symm
private theorem argMars_iso (a q : A) : ArgMars (φ a) (φ q) ↔ ArgMars a q :=
  (DescriptiveComplexity.relMap_equiv₂ φ _ a q).symm
private theorem argVenus_iso (a q : A) : ArgVenus (φ a) (φ q) ↔ ArgVenus a q :=
  (DescriptiveComplexity.relMap_equiv₂ φ _ a q).symm
private theorem argBit_iso (a p b : A) : ArgBit (φ a) (φ p) (φ b) ↔ ArgBit a p b :=
  relMap_equiv₃' φ _ a p b
private theorem hasArg_iso (a p : A) : HasArg (φ a) (φ p) ↔ HasArg a p := by
  simp only [HasArg, argVar_iso, argCnst_iso, argMars_iso, argVenus_iso]

private theorem rank_iso (p : A) : rank (φ p) = rank p := by
  unfold rank
  exact Nat.card_congr (φ.toEquiv.subtypeEquiv fun p' => by
    change _ ↔ Pos (φ p') ∧ Lt (φ p') (φ p)
    rw [pos_iso, lt_iso]).symm

private theorem binVal_iso {BA : A → Prop} {BB : B → Prop} (h : ∀ a, BB (φ a) ↔ BA a) :
    binVal BB = binVal BA := by
  classical
  unfold binVal
  rw [← finsum_comp_equiv φ.toEquiv]
  refine finsum_congr fun a => ?_
  change (if Pos (φ a) ∧ BB (φ a) then 2 ^ rank (φ a) else 0) = _
  simp only [pos_iso, h, rank_iso]

private theorem arity_iso (a : A) : arity (φ a) = arity a := by
  unfold arity
  exact Nat.card_congr (φ.toEquiv.subtypeEquiv fun p' => by
    change _ ↔ Pos (φ p') ∧ HasArg (φ a) (φ p')
    rw [pos_iso, hasArg_iso]).symm

private theorem kindAt_iso {KA : A → A → Prop} {KB : B → B → Prop}
    (h : ∀ a p, KB (φ a) (φ p) ↔ KA a p) (a : A) (j : ℕ) :
    KindAt KB (φ a) j ↔ KindAt KA a j := by
  constructor
  · rintro ⟨p', hp, hr, hk⟩
    obtain ⟨p, rfl⟩ := φ.toEquiv.surjective p'
    change Pos (φ p) at hp
    change rank (φ p) = j at hr
    change KB (φ a) (φ p) at hk
    exact ⟨p, (pos_iso φ p).mp hp, (rank_iso φ p) ▸ hr, (h a p).mp hk⟩
  · rintro ⟨p, hp, hr, hk⟩
    exact ⟨φ p, (pos_iso φ p).mpr hp, (rank_iso φ p).trans hr, (h a p).mpr hk⟩

private theorem nameAt_iso (a : A) (j : ℕ) : nameAt (φ a) j = nameAt a j := by
  unfold nameAt
  refine binVal_iso φ fun b => ?_
  constructor
  · rintro ⟨p', hp, hr, hk⟩
    obtain ⟨p, rfl⟩ := φ.toEquiv.surjective p'
    change Pos (φ p) at hp
    change rank (φ p) = j at hr
    change ArgBit (φ a) (φ p) (φ b) at hk
    exact ⟨p, (pos_iso φ p).mp hp, (rank_iso φ p) ▸ hr, (argBit_iso φ a p b).mp hk⟩
  · rintro ⟨p, hp, hr, hk⟩
    exact ⟨φ p, (pos_iso φ p).mpr hp, (rank_iso φ p).trans hr, (argBit_iso φ a p b).mpr hk⟩

private theorem termAt_iso (a : A) (j : ℕ) : termAt (φ a) j = termAt a j := by
  unfold termAt
  rw [kindAt_iso φ (argVar_iso φ), kindAt_iso φ (argCnst_iso φ), kindAt_iso φ (argMars_iso φ),
    nameAt_iso]

private theorem atomOf_iso (a : A) : atomOf (φ a) = atomOf a := by
  unfold atomOf
  rw [binVal_iso φ (relBit_iso φ a)]
  congr 1
  rw [List.ofFn_inj']
  refine Sigma.ext (arity_iso φ a) ?_
  refine (Fin.heq_fun_iff (arity_iso φ a)).mpr fun j => ?_
  exact termAt_iso φ a j

private theorem atomsOf_iso (q : A) : atomsOf (φ q) = atomsOf q := by
  ext α
  constructor
  · rintro ⟨a', ha, rfl⟩
    obtain ⟨a, rfl⟩ := φ.toEquiv.surjective a'
    change AtomIn (φ a) (φ q) at ha
    exact ⟨a, (atomIn_iso φ a q).mp ha, (atomOf_iso φ a).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨φ a, (atomIn_iso φ a q).mpr ha, atomOf_iso φ a⟩

include φ in
private theorem allAtoms_iso : allAtoms B = allAtoms A := by
  ext α
  constructor
  · rintro ⟨q', hq, hα⟩
    obtain ⟨q, rfl⟩ := φ.toEquiv.surjective q'
    change Small (φ q) ∨ Big (φ q) at hq
    change α ∈ atomsOf (φ q) at hα
    rw [small_iso, big_iso] at hq
    rw [atomsOf_iso] at hα
    exact ⟨q, hq, hα⟩
  · rintro ⟨q, hq, hα⟩
    refine ⟨φ q, by rwa [small_iso, big_iso], by rwa [atomsOf_iso]⟩

include φ in
private theorem holds_iso : Holds A ↔ Holds B := by
  classical
  have hsum : ∀ D : Str, (∑ᶠ q : B, if Small q then setEval D (atomsOf q) else 0) =
      ∑ᶠ q : A, if Small q then setEval D (atomsOf q) else 0 := fun D => by
    rw [← finsum_comp_equiv φ.toEquiv]
    refine finsum_congr fun q => ?_
    change (if Small (φ q) then setEval D (atomsOf (φ q)) else 0) = _
    simp only [small_iso, atomsOf_iso]
  have hcons : Consistent B ↔ Consistent A := by
    unfold Consistent
    rw [allAtoms_iso φ]
  unfold Holds
  simp only [hsum, hcons]
  constructor
  · rintro ⟨b, hb, huniq, ⟨q, hq⟩, hc, hle⟩
    refine ⟨φ b, (big_iso φ b).mpr hb, fun c' hc' => ?_, ⟨φ q, (small_iso φ q).mpr hq⟩,
      hc, fun D hD => ?_⟩
    · obtain ⟨c, rfl⟩ := φ.toEquiv.surjective c'
      change Big (φ c) at hc'
      change φ c = φ b
      rw [huniq c ((big_iso φ c).mp hc')]
    · rw [atomsOf_iso]
      exact hle D hD
  · rintro ⟨b', hb, huniq, ⟨q', hq⟩, hc, hle⟩
    obtain ⟨b, rfl⟩ := φ.toEquiv.surjective b'
    obtain ⟨q, rfl⟩ := φ.toEquiv.surjective q'
    change Big (φ b) at hb
    change Small (φ q) at hq
    refine ⟨b, (big_iso φ b).mp hb, fun c hc' => φ.toEquiv.injective ?_, ⟨q, (small_iso φ q).mp hq⟩,
      hc, fun D hD => ?_⟩
    · exact huniq (φ c) ((big_iso φ c).mpr hc')
    · have := hle D hD
      change _ ≤ setEval D (atomsOf (φ b)) at this
      rwa [atomsOf_iso] at this

end Iso

/-! ### Reading an instance off a structure -/

/-- A structure whose `small` elements are listed without repetition by `qs`, whose unique
`big` element is `b`, and whose CQ elements have as atoms the atoms of the CQs of `I` (the
disjunct `F q` for the `small` element `q`, and `φ_b` for `b`) is decided by `Holds` as `I` is
by `Problem.IsYes`. -/
theorem holds_iff_of_list {A : Type} [L.Structure A] (I : Instance) (b : A) (hb : Big b)
    (hbu : ∀ b', Big b' → b' = b) (hbig : atomsOf b = {α | α ∈ I.big}) (qs : List A)
    (hnd : qs.Nodup) (hmem : ∀ q, q ∈ qs ↔ Small q) (F : A → CQ)
    (hF : ∀ q, Small q → atomsOf q = {α | α ∈ F q}) (hsmall : I.small = qs.map F) :
    Holds A ↔ IsYes I := by
  classical
  have hex : (∃ q : A, Small q) ↔ I.small ≠ [] := by
    rw [hsmall, Ne, List.map_eq_nil_iff, List.eq_nil_iff_forall_not_mem]
    simp only [hmem, not_forall, not_not]
  have hall : allAtoms A = {α | α ∈ I.atoms} := by
    ext α
    simp only [allAtoms, Set.mem_ofPred_eq, Instance.atoms, List.mem_append, List.mem_flatten,
      hsmall, List.mem_map]
    constructor
    · rintro ⟨q, hq | hq, hα⟩
      · rw [hF q hq] at hα
        exact Or.inl ⟨F q, ⟨q, (hmem q).mpr hq, rfl⟩, hα⟩
      · rw [hbu q hq, hbig] at hα
        exact Or.inr hα
    · rintro (⟨_, ⟨q, hq, rfl⟩, hα⟩ | hα)
      · have hq' := (hmem q).mp hq
        exact ⟨q, Or.inl hq', by rw [hF q hq']; exact hα⟩
      · exact ⟨b, Or.inr hb, by rw [hbig]; exact hα⟩
  have hcons : Consistent A ↔ I.WellFormed := by
    unfold Consistent Instance.WellFormed
    rw [hall]
    rfl
  have hsum : ∀ D : Str, (∑ᶠ q : A, if Small q then setEval D (atomsOf q) else 0) =
      UCQ.eval D I.small := fun D => by
    rw [finsum_eq_sum_of_support_subset (s := qs.toFinset) _ (fun q hq => by
      rw [Function.mem_support] at hq
      rw [Finset.mem_coe, List.mem_toFinset, hmem]
      by_contra h
      exact hq (by simp [h]))]
    rw [UCQ.eval, hsmall, List.map_map, ← List.sum_toFinset _ hnd]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq' := (hmem q).mp (List.mem_toFinset.mp hq)
    rw [ite_eq_left hq', hF q hq']
    rfl
  unfold Holds IsYes
  simp only [hsum, hcons, hex]
  constructor
  · rintro ⟨b', hb', -, hne, hwf, hle⟩
    rw [hbu b' hb', hbig] at hle
    exact ⟨hne, hwf, hle⟩
  · rintro ⟨hne, hwf, hle⟩
    refine ⟨b, hb, hbu, hne, hwf, ?_⟩
    rw [hbig]
    exact hle

/-- **The problem on finite structures**: the structure writes a pair `(Φ_s, φ_b)` such that
`Φ_s ≤∀^nt φ_b` (see `Spec.Holds`). -/
def problem : DecisionProblem L where
  Holds := fun A _ => Holds A
  iso_invariant := fun φ => holds_iso φ

/-! ### The encoding -/

/-- The CQs of an instance, indexed by `Option (Fin k)`: `none` is `φ_b`, `some i` is the
`i`-th disjunct of `Φ_s`. -/
def cqOf (I : Instance) : Option (Fin I.small.length) → CQ
  | none => I.big
  | some i => I.small[i]

/-- The atom occurrences of an instance: an atom of the CQ `c`, by its index in `c`. -/
abbrev AtomIdx (I : Instance) : Type := Σ c : Option (Fin I.small.length), Fin (cqOf I c).length

/-- The atom at an atom occurrence. -/
def atomAt (I : Instance) (a : AtomIdx I) : Atom := (cqOf I a.1)[a.2]

/-- The universe of the encoding of an instance: one element per CQ, one per atom occurrence,
and `size I` positions. -/
abbrev Univ (I : Instance) : Type :=
  Option (Fin I.small.length) ⊕ AtomIdx I ⊕ Fin (size I)

/-- The CQ element of index `c`. -/
def cqE {I : Instance} (c : Option (Fin I.small.length)) : Univ I := Sum.inl c
/-- The atom element of an atom occurrence. -/
def atE {I : Instance} (a : AtomIdx I) : Univ I := Sum.inr (Sum.inl a)
/-- The position of index `j`. -/
def posE {I : Instance} (j : Fin (size I)) : Univ I := Sum.inr (Sum.inr j)

/-- Case analysis on the elements of an encoded universe. -/
@[elab_as_elim]
def Univ.cases {I : Instance} {motive : Univ I → Sort*} (hc : ∀ c, motive (cqE c))
    (ha : ∀ a, motive (atE a)) (hp : ∀ j, motive (posE j)) : ∀ x, motive x
  | Sum.inl c => hc c
  | Sum.inr (Sum.inl a) => ha a
  | Sum.inr (Sum.inr j) => hp j

/-- The name of a term: the index of a variable or of a constant of `Σ` (`0` for `♂`, `♀`). -/
def termName : Problem.Term → ℕ
  | .var x => x
  | .cnst c => c
  | .mars => 0
  | .venus => 0

/-- Is the term a variable? -/
def isVarT : Problem.Term → Bool
  | .var _ => true
  | _ => false
/-- Is the term a constant of `Σ`? -/
def isCnstT : Problem.Term → Bool
  | .cnst _ => true
  | _ => false
/-- Is the term `♂`? -/
def isMarsT : Problem.Term → Bool
  | .mars => true
  | _ => false
/-- Is the term `♀`? -/
def isVenusT : Problem.Term → Bool
  | .venus => true
  | _ => false

/-- The argument of index `j` of `α` exists and satisfies the test `k`. -/
def argKind (k : Problem.Term → Bool) (α : Atom) (j : ℕ) : Bool :=
  match α.args[j]? with
  | some t => k t
  | none => false

/-- The argument of index `j` of `α` is a variable or a constant of `Σ` whose name has its bit
`b` set. -/
def argBitB (α : Atom) (j b : ℕ) : Bool :=
  match α.args[j]? with
  | some t => (isVarT t || isCnstT t) && (termName t).testBit b
  | none => false

/-- The encoder: the relations of the encoded structure, as computations. -/
def encRel (I : Instance) : ∀ {n}, L.Relations n → (Fin n → Univ I) → Bool
  | _, .small => fun x =>
    match x 0 with
    | Sum.inl (some _) => true
    | _ => false
  | _, .big => fun x =>
    match x 0 with
    | Sum.inl none => true
    | _ => false
  | _, .atom => fun x =>
    match x 0, x 1 with
    | Sum.inr (Sum.inl a), Sum.inl c => decide (a.1 = c)
    | _, _ => false
  | _, .pos => fun x =>
    match x 0 with
    | Sum.inr (Sum.inr _) => true
    | _ => false
  | _, .lt => fun x =>
    match x 0, x 1 with
    | Sum.inr (Sum.inr p), Sum.inr (Sum.inr p') => decide (p < p')
    | _, _ => false
  | _, .relBit => fun x =>
    match x 0, x 1 with
    | Sum.inr (Sum.inl a), Sum.inr (Sum.inr p) => (atomAt I a).rel.testBit p
    | _, _ => false
  | _, .var => fun x =>
    match x 0, x 1 with
    | Sum.inr (Sum.inl a), Sum.inr (Sum.inr p) => argKind isVarT (atomAt I a) p
    | _, _ => false
  | _, .cnst => fun x =>
    match x 0, x 1 with
    | Sum.inr (Sum.inl a), Sum.inr (Sum.inr p) => argKind isCnstT (atomAt I a) p
    | _, _ => false
  | _, .mars => fun x =>
    match x 0, x 1 with
    | Sum.inr (Sum.inl a), Sum.inr (Sum.inr p) => argKind isMarsT (atomAt I a) p
    | _, _ => false
  | _, .venus => fun x =>
    match x 0, x 1 with
    | Sum.inr (Sum.inl a), Sum.inr (Sum.inr p) => argKind isVenusT (atomAt I a) p
    | _, _ => false
  | _, .argBit => fun x =>
    match x 0, x 1, x 2 with
    | Sum.inr (Sum.inl a), Sum.inr (Sum.inr p), Sum.inr (Sum.inr b) => argBitB (atomAt I a) p b
    | _, _, _ => false

/-- The structure of an encoded instance (the one `Encoding.str` derives from `encRel`). -/
@[instance_reducible]
def encStr (I : Instance) : L.Structure (Univ I) where
  funMap f := isEmptyElim f
  RelMap R x := encRel I R x = true

/-! ### Size bounds on the parts of an instance -/

private theorem atom_size_le {I : Instance} {c : Option (Fin I.small.length)} {α : Atom}
    (h : α ∈ cqOf I c) : Atom.size α ≤ size I := by
  have hα : Atom.size α ≤ CQ.size (cqOf I c) :=
    (List.le_sum_of_mem (List.mem_map_of_mem h)).trans (Nat.le_add_left _ _)
  refine hα.trans ?_
  cases c with
  | none => exact Nat.le_add_left _ _
  | some i =>
    have : CQ.size I.small[i] ≤ (I.small.map CQ.size).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem _))
    simp only [cqOf, size]
    omega

private theorem size_le_bitLength (n : ℕ) : n.size ≤ bitLength n := le_max_right _ _

private theorem size_termName_le (t : Problem.Term) : (termName t).size ≤ Term.size t := by
  cases t with
  | var x => simp only [termName, Term.size]; have := size_le_bitLength x; omega
  | cnst x => simp only [termName, Term.size]; have := size_le_bitLength x; omega
  | mars => simp [termName, Term.size]
  | venus => simp [termName, Term.size]

private theorem one_le_term_size (t : Problem.Term) : 1 ≤ Term.size t := by
  cases t <;> simp [Term.size]

private theorem rel_lt {I : Instance} {c : Option (Fin I.small.length)} {α : Atom}
    (h : α ∈ cqOf I c) : α.rel < 2 ^ size I := by
  refine Nat.size_le.mp ((size_le_bitLength _).trans ((?_ : bitLength α.rel ≤ _).trans
    (atom_size_le h)))
  simp only [Atom.size]
  omega

private theorem args_length_le {I : Instance} {c : Option (Fin I.small.length)} {α : Atom}
    (h : α ∈ cqOf I c) : α.args.length ≤ size I := by
  have h1 : α.args.length ≤ (α.args.map Term.size).sum := by
    have := List.length_le_sum_of_one_le (α.args.map Term.size) (by
      simp only [List.mem_map]
      rintro _ ⟨t, -, rfl⟩
      exact one_le_term_size t)
    simpa using this
  refine h1.trans ((?_ : (α.args.map Term.size).sum ≤ Atom.size α).trans (atom_size_le h))
  simp only [Atom.size]
  omega

private theorem termName_lt {I : Instance} {c : Option (Fin I.small.length)} {α : Atom}
    (h : α ∈ cqOf I c) {t : Problem.Term} (ht : t ∈ α.args) : termName t < 2 ^ size I := by
  refine Nat.size_le.mp ((size_termName_le t).trans (le_trans ?_ (atom_size_le h)))
  have : Term.size t ≤ (α.args.map Term.size).sum := List.le_sum_of_mem (List.mem_map_of_mem ht)
  simp only [Atom.size]
  omega

/-- Writing a number below `2 ^ K` in binary over `K` positions and reading it back. -/
private theorem sum_testBit {K k : ℕ} (h : k < 2 ^ K) :
    (∑ j : Fin K, if k.testBit j then 2 ^ (j : ℕ) else 0) = k := by
  classical
  have := DescriptiveComplexity.binValue_binEncode (P := Fin K) (k := k) (by simpa using h)
  simp only [DescriptiveComplexity.binValue, DescriptiveComplexity.binEncode,
    DescriptiveComplexity.posRank_fin] at this
  convert this using 2

/-! ### The semantics on encoded instances -/

section Encoded

attribute [local instance] encStr

variable {I : Instance}

private theorem relMap_enc {n : ℕ} (R : L.Relations n) (x : Fin n → Univ I) :
    RelMap R x ↔ encRel I R x = true := Iff.rfl

private theorem posE_injective : Function.Injective (posE (I := I)) := by
  intro j j' h
  simpa [posE] using h

private theorem small_enc (x : Univ I) : Small x ↔ ∃ i, x = cqE (some i) := by
  induction x using Univ.cases with
  | hc c => cases c <;> simp [Small, relMap_enc, encRel, cqE]
  | ha a => simp [Small, relMap_enc, encRel, cqE, atE]
  | hp j => simp [Small, relMap_enc, encRel, cqE, posE]

private theorem big_enc (x : Univ I) : Big x ↔ x = cqE none := by
  induction x using Univ.cases with
  | hc c => cases c <;> simp [Big, relMap_enc, encRel, cqE]
  | ha a => simp [Big, relMap_enc, encRel, cqE, atE]
  | hp j => simp [Big, relMap_enc, encRel, cqE, posE]

private theorem pos_enc (x : Univ I) : Pos x ↔ ∃ j, x = posE j := by
  induction x using Univ.cases with
  | hc c => simp [Pos, relMap_enc, encRel, cqE, posE]
  | ha a => simp [Pos, relMap_enc, encRel, atE, posE]
  | hp j => simp [Pos, relMap_enc, encRel, posE]

private theorem atomIn_enc (x : Univ I) (c : Option (Fin I.small.length)) :
    AtomIn x (cqE c) ↔ ∃ j, x = atE ⟨c, j⟩ := by
  induction x using Univ.cases with
  | hc c' => simp [AtomIn, relMap_enc, encRel, cqE, atE]
  | ha a =>
    obtain ⟨c', j⟩ := a
    simp only [AtomIn, relMap_enc, encRel, cqE, atE, Matrix.cons_val_zero, Matrix.cons_val_one,
      decide_eq_true_eq, Sum.inr.injEq, Sum.inl.injEq]
    constructor
    · rintro rfl
      exact ⟨j, rfl⟩
    · rintro ⟨j', h⟩
      exact congrArg Sigma.fst h
  | hp j => simp [AtomIn, relMap_enc, encRel, cqE, atE, posE]

private theorem lt_posE (j j' : Fin (size I)) : Lt (posE j) (posE j') ↔ j < j' := by
  simp [Lt, relMap_enc, encRel, posE]

private theorem relBit_enc (a : AtomIdx I) (j : Fin (size I)) :
    RelBit (atE a) (posE j) ↔ (atomAt I a).rel.testBit j = true := by
  simp [RelBit, relMap_enc, encRel, posE, atE]

private theorem argVar_enc (a : AtomIdx I) (j : Fin (size I)) :
    ArgVar (atE a) (posE j) ↔ argKind isVarT (atomAt I a) j = true := by
  simp [ArgVar, relMap_enc, encRel, posE, atE]

private theorem argCnst_enc (a : AtomIdx I) (j : Fin (size I)) :
    ArgCnst (atE a) (posE j) ↔ argKind isCnstT (atomAt I a) j = true := by
  simp [ArgCnst, relMap_enc, encRel, posE, atE]

private theorem argMars_enc (a : AtomIdx I) (j : Fin (size I)) :
    ArgMars (atE a) (posE j) ↔ argKind isMarsT (atomAt I a) j = true := by
  simp [ArgMars, relMap_enc, encRel, posE, atE]

private theorem argVenus_enc (a : AtomIdx I) (j : Fin (size I)) :
    ArgVenus (atE a) (posE j) ↔ argKind isVenusT (atomAt I a) j = true := by
  simp [ArgVenus, relMap_enc, encRel, posE, atE]

private theorem argBit_enc (a : AtomIdx I) (j : Fin (size I)) (x : Univ I) :
    ArgBit (atE a) (posE j) x ↔ ∃ b, x = posE b ∧ argBitB (atomAt I a) j b = true := by
  induction x using Univ.cases with
  | hc c => simp [ArgBit, relMap_enc, encRel, posE, atE, cqE]
  | ha a' => simp [ArgBit, relMap_enc, encRel, posE, atE]
  | hp b =>
    simp only [ArgBit, relMap_enc, encRel, posE, atE, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    constructor
    · intro h
      exact ⟨b, rfl, h⟩
    · rintro ⟨b', hb, h⟩
      rw [show b = b' from posE_injective hb]
      exact h

/-- Counting positions satisfying a condition. -/
private theorem card_pos_enc (Q : Univ I → Prop) :
    Nat.card {x : Univ I // Pos x ∧ Q x} = Nat.card {j : Fin (size I) // Q (posE j)} := by
  refine (Nat.card_congr (Equiv.ofBijective
    (fun j : {j : Fin (size I) // Q (posE j)} =>
      (⟨posE j.1, (pos_enc _).mpr ⟨j.1, rfl⟩, j.2⟩ : {x : Univ I // Pos x ∧ Q x})) ⟨?_, ?_⟩)).symm
  · intro j j' h
    exact Subtype.ext (posE_injective (congrArg Subtype.val h))
  · rintro ⟨x, hx, hq⟩
    obtain ⟨j, rfl⟩ := (pos_enc x).mp hx
    exact ⟨⟨j, hq⟩, rfl⟩

private theorem card_fin_lt {K m : ℕ} (h : m ≤ K) : Nat.card {j : Fin K // (j : ℕ) < m} = m := by
  refine Eq.trans ?_ (Nat.card_fin m)
  exact (Nat.card_congr (Equiv.ofBijective
    (fun i : Fin m => (⟨⟨i, lt_of_lt_of_le i.2 h⟩, i.2⟩ : {j : Fin K // (j : ℕ) < m}))
    ⟨fun i i' hi => Fin.ext (congrArg (fun x => ((x.1 : Fin K) : ℕ)) hi),
      fun ⟨j, hj⟩ => ⟨⟨j, hj⟩, rfl⟩⟩)).symm

private theorem rank_posE (j : Fin (size I)) : rank (posE j) = j := by
  unfold rank
  rw [card_pos_enc (fun p => Lt p (posE j))]
  simp only [lt_posE]
  exact card_fin_lt j.2.le

open Classical in
private theorem binVal_enc (B : Univ I → Prop) :
    binVal B = ∑ j : Fin (size I), if B (posE j) then 2 ^ (j : ℕ) else 0 := by
  classical
  unfold binVal
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.map ⟨posE, posE_injective⟩) _ ?_,
    Finset.sum_map]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Function.Embedding.coeFn_mk, rank_posE]
    by_cases hb : B (posE j)
    · simp [hb, (pos_enc _).mpr ⟨j, rfl⟩]
    · simp [hb]
  · intro x hx
    rw [Function.mem_support] at hx
    have hp : Pos x := by
      by_contra h
      exact hx (by simp [h])
    obtain ⟨j, rfl⟩ := (pos_enc x).mp hp
    simp

private theorem kindAt_enc (K : Univ I → Univ I → Prop) (x : Univ I) {j : ℕ}
    (hj : j < size I) : KindAt K x j ↔ K x (posE ⟨j, hj⟩) := by
  constructor
  · rintro ⟨p, hp, hr, hk⟩
    obtain ⟨j', rfl⟩ := (pos_enc p).mp hp
    rw [rank_posE] at hr
    subst hr
    exact hk
  · intro hk
    exact ⟨_, (pos_enc _).mpr ⟨_, rfl⟩, rank_posE _, hk⟩

private theorem argKind_any (α : Atom) (j : ℕ) :
    (argKind isVarT α j = true ∨ argKind isCnstT α j = true ∨ argKind isMarsT α j = true ∨
      argKind isVenusT α j = true) ↔ j < α.args.length := by
  unfold argKind
  rcases h : α.args[j]? with _ | t
  · simp only [Bool.false_eq_true, or_self, false_iff, not_lt]
    exact List.getElem?_eq_none_iff.mp h
  · have hj : j < α.args.length := (List.getElem?_eq_some_iff.mp h).1
    simp only [hj, iff_true]
    cases t <;> simp [isVarT, isCnstT, isMarsT, isVenusT]

private theorem mem_atomAt (a : AtomIdx I) : atomAt I a ∈ cqOf I a.1 := List.getElem_mem _

private theorem arity_enc (a : AtomIdx I) : arity (atE a) = (atomAt I a).args.length := by
  unfold arity
  rw [card_pos_enc (fun p => HasArg (atE a) p)]
  simp only [HasArg, argVar_enc, argCnst_enc, argMars_enc, argVenus_enc, argKind_any]
  exact card_fin_lt (args_length_le (mem_atomAt a))

private theorem nameAt_enc (a : AtomIdx I) {j : ℕ} (hj : j < (atomAt I a).args.length)
    (hk : isVarT (atomAt I a).args[j] || isCnstT (atomAt I a).args[j]) :
    nameAt (atE a) j = termName (atomAt I a).args[j] := by
  have hjK : j < size I := lt_of_lt_of_le hj (args_length_le (mem_atomAt a))
  unfold nameAt
  rw [binVal_enc]
  conv_rhs => rw [← sum_testBit (termName_lt (mem_atomAt a) (List.getElem_mem hj))]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hc : (∃ p, Pos p ∧ rank p = j ∧ ArgBit (atE a) p (posE b)) ↔
      (termName (atomAt I a).args[j]).testBit b = true := by
    change KindAt (fun x p => ArgBit x p (posE b)) (atE a) j ↔ _
    rw [kindAt_enc _ _ hjK, argBit_enc]
    constructor
    · rintro ⟨b', hb, h⟩
      rw [← posE_injective hb] at h
      simpa [argBitB, List.getElem?_eq_getElem hj, hk] using h
    · intro h
      exact ⟨b, rfl, by simpa [argBitB, List.getElem?_eq_getElem hj, hk] using h⟩
  simp only [hc]

private theorem termAt_enc (a : AtomIdx I) {j : ℕ} (hj : j < (atomAt I a).args.length) :
    termAt (atE a) j = (atomAt I a).args[j] := by
  have hjK : j < size I := lt_of_lt_of_le hj (args_length_le (mem_atomAt a))
  unfold termAt
  simp only [kindAt_enc _ _ hjK, argVar_enc, argCnst_enc, argMars_enc, argKind,
    List.getElem?_eq_getElem hj]
  rcases ht : (atomAt I a).args[j] with x | x | _ | _
  · rw [nameAt_enc a hj (by simp [ht, isVarT])]
    simp [ht, isVarT, termName]
  · rw [nameAt_enc a hj (by simp [ht, isCnstT])]
    simp [ht, isVarT, isCnstT, termName]
  · simp [isVarT, isCnstT, isMarsT]
  · simp [isVarT, isCnstT, isMarsT]

private theorem atomOf_enc (a : AtomIdx I) : atomOf (atE a) = atomAt I a := by
  have hrel : binVal (RelBit (atE a)) = (atomAt I a).rel := by
    rw [binVal_enc]
    conv_rhs => rw [← sum_testBit (rel_lt (mem_atomAt a))]
    simp only [relBit_enc]
  unfold atomOf
  rw [hrel]
  congr 1
  refine List.ext_getElem (by simp only [List.length_ofFn, arity_enc]; rfl) fun j h1 h2 => ?_
  simp only [List.getElem_ofFn]
  exact termAt_enc a h2

private theorem atomsOf_enc (c : Option (Fin I.small.length)) :
    atomsOf (cqE c : Univ I) = {α | α ∈ cqOf I c} := by
  ext α
  simp only [atomsOf, atomIn_enc, Set.mem_ofPred_eq, List.mem_iff_getElem]
  constructor
  · rintro ⟨x, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, j.2, by rw [atomOf_enc]; rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨atE ⟨c, ⟨j, hj⟩⟩, ⟨⟨j, hj⟩, rfl⟩, atomOf_enc _⟩

/-- **The semantics on an encoded instance is the concrete one.** -/
theorem holds_enc : Holds (Univ I) ↔ IsYes I := by
  refine holds_iff_of_list I (cqE none) ((big_enc _).mpr rfl) (fun b' hb => (big_enc b').mp hb)
    (atomsOf_enc none) ((List.finRange I.small.length).map fun i => cqE (some i)) ?_ ?_
    (fun x => match x with
      | Sum.inl (some i) => I.small[i]
      | _ => []) ?_ ?_
  · exact (List.nodup_finRange _).map fun i i' h => by simpa [cqE] using h
  · intro q
    simp only [List.mem_map, List.mem_finRange, true_and, small_enc]
    exact ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩
  · intro q hq
    obtain ⟨i, rfl⟩ := (small_enc q).mp hq
    exact atomsOf_enc (some i)
  · rw [List.map_map]
    exact (List.map_getElem_finRange I.small).symm

end Encoded

/-! ### The bundled encoding -/

private theorem length_add_one_le (q : CQ) : q.length + 1 ≤ CQ.size q := by
  have := List.length_le_sum_of_one_le (q.map Atom.size) (by
    simp only [List.mem_map]
    rintro _ ⟨α, -, rfl⟩
    simp only [Atom.size]
    omega)
  simp only [List.length_map] at this
  simp only [CQ.size]
  omega

private theorem card_univ (I : Instance) :
    Nat.card (Univ I) = I.small.length + 1 + (I.big.length + (I.small.map List.length).sum) +
      size I := by
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_sigma, Fintype.card_fin]
  rw [Fintype.sum_option]
  have h : ∑ i : Fin I.small.length, (cqOf I (some i)).length = (I.small.map List.length).sum :=
    Fin.sum_univ_fun_getElem I.small (fun q => q.length)
  rw [h, show (cqOf I none).length = I.big.length from rfl]
  omega

private theorem card_univ_le (I : Instance) :
    I.small.length + 1 + (I.big.length + (I.small.map List.length).sum) ≤ size I := by
  have h1 : (I.small.map fun q => q.length + 1).sum ≤ (I.small.map CQ.size).sum :=
    List.sum_le_sum fun q _ => length_add_one_le q
  rw [List.sum_map_add] at h1
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at h1
  have h2 := length_add_one_le I.big
  simp only [size]
  omega

/-- **The encoding** of instances: the universe `Univ I` (one element per CQ, one per atom
occurrence, and `size I` positions), with the relations computed by `encRel`. -/
def encoding : Encoding L Instance where
  size := size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R => encRel I R
  card_le := Encoding.linear_bound (c := 2) fun I => by
    rw [card_univ]
    have := card_univ_le I
    omega
  le_card := Encoding.linear_bound (c := 1) fun I => by
    rw [card_univ]
    omega

theorem encoding_size : encoding.size = Problem.size := rfl

/-! ### Well-formedness -/

/-- `a` has an argument at index `p`, as a formula. -/
noncomputable def hasArgF {α : Type} (a p : α) : L.Formula α :=
  fo%[a, p] buVar(a, p) ∨ buCnst(a, p) ∨ buMars(a, p) ∨ buVenus(a, p)

/-- Every element is exactly one of: a disjunct of `Φ_s`, the CQ `φ_b`, a position, or an atom
(an element attached to some CQ by `atom`). -/
noncomputable def wfKinds : L.Sentence :=
  fo% ∀ x, (buSmall(x) ∨ buBig(x) ∨ buPos(x) ∨ ∃ q, buAtom(x, q)) ∧
    ¬ (buSmall(x) ∧ buBig(x)) ∧ ¬ (buSmall(x) ∧ buPos(x)) ∧ ¬ (buBig(x) ∧ buPos(x)) ∧
    (∀ q, buAtom(x, q) → ¬ buSmall(x) ∧ ¬ buBig(x) ∧ ¬ buPos(x))

/-- There is exactly one `big` element. -/
noncomputable def wfBig : L.Sentence :=
  fo% ∃ b, buBig(b) ∧ ∀ c, buBig(c) → c ≐ b

/-- Every atom is attached to exactly one element, which is a CQ. -/
noncomputable def wfAtom : L.Sentence :=
  fo% ∀ a q, buAtom(a, q) → (buSmall(q) ∨ buBig(q)) ∧ ∀ r, buAtom(a, r) → r ≐ q

/-- `lt` is a strict linear order on the positions. -/
noncomputable def wfOrder : L.Sentence :=
  fo% (∀ x y, buLt(x, y) → buPos(x) ∧ buPos(y)) ∧ (∀ x, ¬ buLt(x, x)) ∧
    (∀ x y z, buLt(x, y) ∧ buLt(y, z) → buLt(x, z)) ∧
    (∀ x y, buPos(x) ∧ buPos(y) → x ≐ y ∨ buLt(x, y) ∨ buLt(y, x))

/-- Relation-name bits and arguments link an atom to a position. -/
noncomputable def wfLinks : L.Sentence :=
  fo% ∀ a p, (buRelBit(a, p) ∨ hasArgF⟨a, p⟩) → (∃ q, buAtom(a, q)) ∧ buPos(p)

/-- An argument has at most one kind. -/
noncomputable def wfOneKind : L.Sentence :=
  fo% ∀ a p, ¬ (buVar(a, p) ∧ buCnst(a, p)) ∧ ¬ (buVar(a, p) ∧ buMars(a, p)) ∧
    ¬ (buVar(a, p) ∧ buVenus(a, p)) ∧ ¬ (buCnst(a, p) ∧ buMars(a, p)) ∧
    ¬ (buCnst(a, p) ∧ buVenus(a, p)) ∧ ¬ (buMars(a, p) ∧ buVenus(a, p))

/-- The argument indices of an atom are an initial segment of the positions. -/
noncomputable def wfPrefix : L.Sentence :=
  fo% ∀ a p r, hasArgF⟨a, p⟩ ∧ buLt(r, p) → hasArgF⟨a, r⟩

/-- Name bits are only given to arguments that are variables or constants of `Σ`, and only at
positions. -/
noncomputable def wfArgBit : L.Sentence :=
  fo% ∀ a p b, buArgBit(a, p, b) → (buVar(a, p) ∨ buCnst(a, p)) ∧ buPos(b)

/-- **The well-formedness condition**: the conjunction of the sentences above. -/
noncomputable def wfSentence : L.Sentence :=
  wfKinds ⊓ wfBig ⊓ wfAtom ⊓ wfOrder ⊓ wfLinks ⊓ wfOneKind ⊓ wfPrefix ⊓ wfArgBit

/-- The well-formed structures. -/
noncomputable def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence

section Realize

variable {A : Type} [L.Structure A]

private theorem fin_cons3_two {α : Type} (a b c : α) (f : Fin 0 → α) :
    (Fin.cons a (Fin.cons b (Fin.cons c f)) : Fin 3 → α) 2 = c := rfl

private theorem fold_small (x : A) : RelMap buSmall ![x] ↔ Small x := Iff.rfl
private theorem fold_big (x : A) : RelMap buBig ![x] ↔ Big x := Iff.rfl
private theorem fold_pos (x : A) : RelMap buPos ![x] ↔ Pos x := Iff.rfl
private theorem fold_atom (x y : A) : RelMap buAtom ![x, y] ↔ AtomIn x y := Iff.rfl
private theorem fold_lt (x y : A) : RelMap buLt ![x, y] ↔ Lt x y := Iff.rfl
private theorem fold_relBit (x y : A) : RelMap buRelBit ![x, y] ↔ RelBit x y := Iff.rfl
private theorem fold_var (x y : A) : RelMap buVar ![x, y] ↔ ArgVar x y := Iff.rfl
private theorem fold_cnst (x y : A) : RelMap buCnst ![x, y] ↔ ArgCnst x y := Iff.rfl
private theorem fold_mars (x y : A) : RelMap buMars ![x, y] ↔ ArgMars x y := Iff.rfl
private theorem fold_venus (x y : A) : RelMap buVenus ![x, y] ↔ ArgVenus x y := Iff.rfl
private theorem fold_argBit (x y z : A) : RelMap buArgBit ![x, y, z] ↔ ArgBit x y z := Iff.rfl
private theorem fold_hasArg (x y : A) :
    (ArgVar x y ∨ ArgCnst x y ∨ ArgMars x y ∨ ArgVenus x y) ↔ HasArg x y := Iff.rfl

/-- The well-formedness condition, read on a structure. -/
def WF (A : Type) [L.Structure A] : Prop :=
  (∀ x : A, (Small x ∨ Big x ∨ Pos x ∨ ∃ q, AtomIn x q) ∧ (Small x → ¬Big x) ∧
    (Small x → ¬Pos x) ∧ (Big x → ¬Pos x) ∧ ∀ q, AtomIn x q → ¬Small x ∧ ¬Big x ∧ ¬Pos x) ∧
  (∃ b : A, Big b ∧ ∀ c, Big c → c = b) ∧
  (∀ a q : A, AtomIn a q → (Small q ∨ Big q) ∧ ∀ r, AtomIn a r → r = q) ∧
  ((∀ x y : A, Lt x y → Pos x ∧ Pos y) ∧ (∀ x : A, ¬Lt x x) ∧
    (∀ x y z : A, Lt x y → Lt y z → Lt x z) ∧
    ∀ x y : A, Pos x → Pos y → x = y ∨ Lt x y ∨ Lt y x) ∧
  (∀ a p : A, RelBit a p ∨ HasArg a p → (∃ q, AtomIn a q) ∧ Pos p) ∧
  (∀ a p : A, (ArgVar a p → ¬ArgCnst a p) ∧ (ArgVar a p → ¬ArgMars a p) ∧
    (ArgVar a p → ¬ArgVenus a p) ∧ (ArgCnst a p → ¬ArgMars a p) ∧
    (ArgCnst a p → ¬ArgVenus a p) ∧ (ArgMars a p → ¬ArgVenus a p)) ∧
  (∀ a p r : A, HasArg a p → Lt r p → HasArg a r) ∧
  (∀ a p b : A, ArgBit a p b → (ArgVar a p ∨ ArgCnst a p) ∧ Pos b)

theorem realize_wfSentence : A ⊨ wfSentence ↔ WF A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, WF]
  simp only [wfArgBit, Formula.realize_iAlls, Formula.realize_imp, DescriptiveComplexity.realize_rel₃,
    Term.realize_var]
  simp [wfKinds, wfBig, wfAtom, wfOrder, wfLinks, wfOneKind, wfPrefix, hasArgF,
    Formula.realize_iAlls, Fin.forall_fin_succ_pi, Formula.realize_iExs, Fin.exists_fin_succ_pi,
    fin_cons3_two, fold_small, fold_big, fold_pos, fold_atom, fold_lt, fold_relBit, fold_var,
    fold_cnst, fold_mars, fold_venus, fold_argBit, fold_hasArg, and_assoc]

end Realize

section EncodedWF

attribute [local instance] encStr

variable {I : Instance}

private theorem atomIn_shape {x y : Univ I} (h : AtomIn x y) : ∃ a, x = atE a ∧ y = cqE a.1 := by
  induction x using Univ.cases with
  | hc c => induction y using Univ.cases <;> simp [AtomIn, relMap_enc, encRel, cqE, atE, posE] at h
  | ha a =>
    induction y using Univ.cases with
    | hc c =>
      obtain ⟨j, hj⟩ := (atomIn_enc _ c).mp h
      simp only [atE, Sum.inr.injEq, Sum.inl.injEq] at hj
      subst hj
      exact ⟨_, rfl, rfl⟩
    | ha _ => simp [AtomIn, relMap_enc, encRel, atE] at h
    | hp _ => simp [AtomIn, relMap_enc, encRel, atE, posE] at h
  | hp j => induction y using Univ.cases <;> simp [AtomIn, relMap_enc, encRel, cqE, atE, posE] at h

private theorem atomIn_atE (a : AtomIdx I) : AtomIn (atE a) (cqE a.1) :=
  (atomIn_enc _ _).mpr ⟨a.2, rfl⟩

private theorem lt_shape {x y : Univ I} (h : Lt x y) : ∃ j j', x = posE j ∧ y = posE j' := by
  induction x using Univ.cases <;> induction y using Univ.cases <;>
    simp_all [Lt, relMap_enc, encRel, cqE, atE, posE]

/-- The shape of the elements in a binary relation between atoms and positions. -/
private theorem ap_shape {R : L.Relations 2}
    (hR : ∀ (x y : Univ I), encRel I R ![x, y] = true → ∃ a j, x = atE a ∧ y = posE j)
    {x y : Univ I} (h : RelMap R ![x, y]) : ∃ a j, x = atE a ∧ y = posE j := hR x y h

private theorem relBit_shape {x y : Univ I} (h : RelBit x y) : ∃ a j, x = atE a ∧ y = posE j := by
  refine ap_shape (fun x y h => ?_) h
  induction x using Univ.cases <;> induction y using Univ.cases <;>
    simp_all [encRel, cqE, atE, posE]

private theorem argVar_shape {x y : Univ I} (h : ArgVar x y) : ∃ a j, x = atE a ∧ y = posE j := by
  refine ap_shape (fun x y h => ?_) h
  induction x using Univ.cases <;> induction y using Univ.cases <;>
    simp_all [encRel, cqE, atE, posE]

private theorem argCnst_shape {x y : Univ I} (h : ArgCnst x y) :
    ∃ a j, x = atE a ∧ y = posE j := by
  refine ap_shape (fun x y h => ?_) h
  induction x using Univ.cases <;> induction y using Univ.cases <;>
    simp_all [encRel, cqE, atE, posE]

private theorem argMars_shape {x y : Univ I} (h : ArgMars x y) :
    ∃ a j, x = atE a ∧ y = posE j := by
  refine ap_shape (fun x y h => ?_) h
  induction x using Univ.cases <;> induction y using Univ.cases <;>
    simp_all [encRel, cqE, atE, posE]

private theorem argVenus_shape {x y : Univ I} (h : ArgVenus x y) :
    ∃ a j, x = atE a ∧ y = posE j := by
  refine ap_shape (fun x y h => ?_) h
  induction x using Univ.cases <;> induction y using Univ.cases <;>
    simp_all [encRel, cqE, atE, posE]

private theorem hasArg_shape {x y : Univ I} (h : HasArg x y) : ∃ a j, x = atE a ∧ y = posE j := by
  rcases h with h | h | h | h
  · exact argVar_shape h
  · exact argCnst_shape h
  · exact argMars_shape h
  · exact argVenus_shape h

private theorem argBit_shape {x y z : Univ I} (h : ArgBit x y z) :
    ∃ a j, x = atE a ∧ y = posE j ∧ ∃ b, z = posE b ∧ argBitB (atomAt I a) j b = true := by
  induction x using Univ.cases with
  | hc c =>
    exfalso
    induction y using Univ.cases <;> induction z using Univ.cases <;>
      simp [ArgBit, relMap_enc, encRel, cqE, atE, posE] at h
  | ha a =>
    induction y using Univ.cases with
    | hc c => induction z using Univ.cases <;> simp [ArgBit, relMap_enc, encRel, cqE, atE, posE] at h
    | ha a' => induction z using Univ.cases <;> simp [ArgBit, relMap_enc, encRel, cqE, atE, posE] at h
    | hp j => exact ⟨a, j, rfl, rfl, (argBit_enc a j z).mp h⟩
  | hp j =>
    exfalso
    induction y using Univ.cases <;> induction z using Univ.cases <;>
      simp [ArgBit, relMap_enc, encRel, cqE, atE, posE] at h

private theorem hasArg_enc (a : AtomIdx I) (j : Fin (size I)) :
    HasArg (atE a) (posE j) ↔ (j : ℕ) < (atomAt I a).args.length := by
  simp only [HasArg, argVar_enc, argCnst_enc, argMars_enc, argVenus_enc, argKind_any]

/-- **Encoded instances are well-formed.** -/
theorem wf_enc : WF (Univ I) := by
  refine ⟨fun x => ?_, ⟨cqE none, (big_enc _).mpr rfl, fun c hc => (big_enc c).mp hc⟩,
    fun a q h => ?_, ⟨fun x y h => ?_, fun x h => ?_, fun x y z h1 h2 => ?_, fun x y hx hy => ?_⟩,
    fun a p h => ?_, fun a p => ?_, fun a p r h1 h2 => ?_, fun a p b h => ?_⟩
  · induction x using Univ.cases with
    | hc c =>
      have hna : ∀ q, ¬AtomIn (cqE c : Univ I) q := fun q h => by
        obtain ⟨a, ha, -⟩ := atomIn_shape h
        simp [cqE, atE] at ha
      refine ⟨?_, ?_, ?_, ?_, fun q h => absurd h (hna q)⟩ <;> cases c <;>
        simp [small_enc, big_enc, pos_enc, cqE, posE]
    | ha a =>
      refine ⟨Or.inr (Or.inr (Or.inr ⟨_, atomIn_atE a⟩)), ?_⟩
      simp [small_enc, big_enc, pos_enc, cqE, atE, posE]
    | hp j =>
      have hna : ∀ q, ¬AtomIn (posE j : Univ I) q := fun q h => by
        obtain ⟨a, ha, -⟩ := atomIn_shape h
        simp [posE, atE] at ha
      refine ⟨?_, ?_, ?_, ?_, fun q h => absurd h (hna q)⟩ <;>
        simp [small_enc, big_enc, pos_enc, cqE, posE]
  · obtain ⟨a', rfl, rfl⟩ := atomIn_shape h
    refine ⟨?_, fun r hr => ?_⟩
    · rcases a'.1 with _ | i
      · exact Or.inr ((big_enc _).mpr rfl)
      · exact Or.inl ((small_enc _).mpr ⟨i, rfl⟩)
    · obtain ⟨a'', h1, rfl⟩ := atomIn_shape hr
      simp only [atE, Sum.inr.injEq, Sum.inl.injEq] at h1
      rw [h1]
  · obtain ⟨j, j', rfl, rfl⟩ := lt_shape h
    exact ⟨(pos_enc _).mpr ⟨j, rfl⟩, (pos_enc _).mpr ⟨j', rfl⟩⟩
  · obtain ⟨j, j', rfl, -⟩ := lt_shape h
    rw [lt_posE] at h
    exact lt_irrefl _ h
  · obtain ⟨j, j', rfl, rfl⟩ := lt_shape h1
    obtain ⟨j₁, j'', -, rfl⟩ := lt_shape h2
    rw [lt_posE] at h1 h2 ⊢
    exact h1.trans h2
  · obtain ⟨j, rfl⟩ := (pos_enc x).mp hx
    obtain ⟨j', rfl⟩ := (pos_enc y).mp hy
    rw [lt_posE, lt_posE]
    rcases lt_trichotomy j j' with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (congrArg _ h)
    · exact Or.inr (Or.inr h)
  · obtain ⟨a', j, rfl, rfl⟩ : ∃ (a' : AtomIdx I) (j : Fin (size I)), a = atE a' ∧ p = posE j := by
      rcases h with h | h
      · exact relBit_shape h
      · exact hasArg_shape h
    exact ⟨⟨_, atomIn_atE a'⟩, (pos_enc _).mpr ⟨j, rfl⟩⟩
  · by_cases hs : ∃ a' j, a = atE a' ∧ p = posE j
    · obtain ⟨a', j, rfl, rfl⟩ := hs
      simp only [argVar_enc, argCnst_enc, argMars_enc, argVenus_enc, argKind]
      rcases (atomAt I a').args[(j : ℕ)]? with _ | t
      · simp
      · cases t <;> simp [isVarT, isCnstT, isMarsT, isVenusT]
    · refine ⟨fun h _ => hs (argVar_shape h), fun h _ => hs (argVar_shape h),
        fun h _ => hs (argVar_shape h), fun h _ => hs (argCnst_shape h),
        fun h _ => hs (argCnst_shape h), fun h _ => hs (argMars_shape h)⟩
  · obtain ⟨a', j, rfl, rfl⟩ := hasArg_shape h1
    obtain ⟨j₁, j', rfl, -⟩ := lt_shape h2
    rw [lt_posE] at h2
    rw [hasArg_enc] at h1 ⊢
    exact lt_trans h2 h1
  · obtain ⟨a', j, rfl, rfl, b', rfl, hb⟩ := argBit_shape h
    refine ⟨?_, (pos_enc _).mpr ⟨b', rfl⟩⟩
    rw [argVar_enc, argCnst_enc]
    revert hb
    simp only [argBitB, argKind]
    rcases (atomAt I a').args[(j : ℕ)]? with _ | t
    · simp
    · cases t <;> simp [isVarT, isCnstT]

end EncodedWF

/-! ### Faithfulness -/

/-- **The encoding is faithful**: an instance is a yes-instance exactly when its encoding is a
well-formed yes-instance of `problem`. -/
theorem faithful : encoding.Faithful IsYes (wellFormed ⊓ problem) := fun I => by
  let := encStr I
  change IsYes I ↔ (Univ I ⊨ wfSentence ∧ Holds (Univ I))
  rw [realize_wfSentence, holds_enc]
  exact ⟨fun h => ⟨wf_enc, h⟩, fun h => h.2⟩

/-! ### The decoder -/

section Decoder

variable (S : FinPresentation L)

/-- `small`, read off a presentation. -/
def smallB (x : Fin S.card) : Bool := S.relBool buSmall ![x]
/-- `big`, read off a presentation. -/
def bigB (x : Fin S.card) : Bool := S.relBool buBig ![x]
/-- `atom`, read off a presentation. -/
def atomB (x y : Fin S.card) : Bool := S.relBool buAtom ![x, y]
/-- `pos`, read off a presentation. -/
def posB (x : Fin S.card) : Bool := S.relBool buPos ![x]
/-- `lt`, read off a presentation. -/
def ltB (x y : Fin S.card) : Bool := S.relBool buLt ![x, y]
/-- `relBit`, read off a presentation. -/
def relBitB (x y : Fin S.card) : Bool := S.relBool buRelBit ![x, y]
/-- `var`, read off a presentation. -/
def varB (x y : Fin S.card) : Bool := S.relBool buVar ![x, y]
/-- `cnst`, read off a presentation. -/
def cnstB (x y : Fin S.card) : Bool := S.relBool buCnst ![x, y]
/-- `mars`, read off a presentation. -/
def marsB (x y : Fin S.card) : Bool := S.relBool buMars ![x, y]
/-- `venus`, read off a presentation. -/
def venusB (x y : Fin S.card) : Bool := S.relBool buVenus ![x, y]
/-- `argBit`, read off a presentation. -/
def argBitP (x y z : Fin S.card) : Bool := S.relBool buArgBit ![x, y, z]
/-- `a` has an argument at `p`, read off a presentation. -/
def hasArgB (a p : Fin S.card) : Bool := varB S a p || cnstB S a p || marsB S a p || venusB S a p

/-- The rank of a position, computed. -/
def rankC (p : Fin S.card) : ℕ := (Finset.univ.filter fun p' => posB S p' && ltB S p' p).card

/-- The number written in binary by a set of positions, computed. -/
def binValC (B : Fin S.card → Bool) : ℕ :=
  ∑ p, if posB S p && B p then 2 ^ rankC S p else 0

/-- The arity of an atom element, computed. -/
def arityC (a : Fin S.card) : ℕ := (Finset.univ.filter fun p => posB S p && hasArgB S a p).card

/-- The argument of index `j` of `a` is of the kind `K`, computed. -/
def kindAtC (K : Fin S.card → Fin S.card → Bool) (a : Fin S.card) (j : ℕ) : Bool :=
  decide (∃ p, posB S p = true ∧ rankC S p = j ∧ K a p = true)

/-- The name of the argument of index `j` of `a`, computed. -/
def nameAtC (a : Fin S.card) (j : ℕ) : ℕ :=
  binValC S fun b => decide (∃ p, posB S p = true ∧ rankC S p = j ∧ argBitP S a p b = true)

/-- The argument of index `j` of `a`, computed. -/
def termAtC (a : Fin S.card) (j : ℕ) : Problem.Term :=
  if kindAtC S (varB S) a j then .var (nameAtC S a j)
  else if kindAtC S (cnstB S) a j then .cnst (nameAtC S a j)
  else if kindAtC S (marsB S) a j then .mars
  else .venus

/-- The atom written by an atom element, computed. -/
def atomOfC (a : Fin S.card) : Atom :=
  ⟨binValC S (relBitB S a), List.ofFn fun j : Fin (arityC S a) => termAtC S a j⟩

/-- The CQ written by a CQ element: its atoms, in the order of the presentation. -/
def cqOfC (q : Fin S.card) : CQ :=
  ((List.finRange S.card).filter fun a => atomB S a q).map (atomOfC S)

/-- **The decoder**: when the presentation has exactly one `big` element `b`, the instance whose
`Φ_s` lists the CQs of the `small` elements and whose `φ_b` is the CQ of `b`; otherwise
`none`. -/
def decode : Option Instance :=
  match (List.finRange S.card).filter (bigB S) with
  | [b] => some ⟨((List.finRange S.card).filter (smallB S)).map (cqOfC S), cqOfC S b⟩
  | _ => none

/-! The decoder computes the reading of `Spec.Holds`. -/

private theorem pos_iff (p : Fin S.card) : Pos p ↔ posB S p = true := Iff.rfl

private theorem rank_eq (p : Fin S.card) : rank p = rankC S p := by
  classical
  rw [rank, rankC, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext p'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true]
  rfl

private theorem binVal_eq {B : Fin S.card → Prop} {B' : Fin S.card → Bool}
    (h : ∀ p, B p ↔ B' p = true) : binVal B = binValC S B' := by
  classical
  rw [binVal, finsum_eq_sum_of_fintype, binValC]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [rank_eq]
  by_cases hp : Pos p ∧ B p
  · rw [ite_eq_left hp, ite_eq_left (by rw [Bool.and_eq_true, ← pos_iff, ← h]; exact hp)]
  · rw [ite_eq_right hp, ite_eq_right (by rw [Bool.and_eq_true, ← pos_iff, ← h]; exact hp)]

private theorem arity_eq (a : Fin S.card) : arity a = arityC S a := by
  classical
  rw [arity, arityC, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, hasArgB,
    Bool.or_eq_true, or_assoc]
  rfl

private theorem kindAt_eq {K : Fin S.card → Fin S.card → Prop}
    {K' : Fin S.card → Fin S.card → Bool} (h : ∀ a p, K a p ↔ K' a p = true) (a : Fin S.card)
    (j : ℕ) : KindAt K a j ↔ kindAtC S K' a j = true := by
  simp only [KindAt, kindAtC, decide_eq_true_eq, rank_eq, h]
  rfl

private theorem nameAt_eq (a : Fin S.card) (j : ℕ) : nameAt a j = nameAtC S a j := by
  refine binVal_eq S fun b => ?_
  simp only [decide_eq_true_eq, rank_eq]
  rfl

private theorem termAt_eq (a : Fin S.card) (j : ℕ) : termAt a j = termAtC S a j := by
  classical
  have hv := kindAt_eq S (K := ArgVar) (K' := varB S) (fun _ _ => Iff.rfl) a j
  have hc := kindAt_eq S (K := ArgCnst) (K' := cnstB S) (fun _ _ => Iff.rfl) a j
  have hm := kindAt_eq S (K := ArgMars) (K' := marsB S) (fun _ _ => Iff.rfl) a j
  unfold termAt termAtC
  by_cases h1 : KindAt ArgVar a j
  · rw [ite_eq_left h1, ite_eq_left (hv.mp h1), nameAt_eq]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hv.mpr h))]
    by_cases h2 : KindAt ArgCnst a j
    · rw [ite_eq_left h2, ite_eq_left (hc.mp h2), nameAt_eq]
    · rw [ite_eq_right h2, ite_eq_right (fun h => h2 (hc.mpr h))]
      by_cases h3 : KindAt ArgMars a j
      · rw [ite_eq_left h3, ite_eq_left (hm.mp h3)]
      · rw [ite_eq_right h3, ite_eq_right (fun h => h3 (hm.mpr h))]

private theorem atomOf_eq (a : Fin S.card) : atomOf a = atomOfC S a := by
  unfold atomOf atomOfC
  rw [binVal_eq S (B := RelBit a) (B' := relBitB S a) (fun _ => Iff.rfl)]
  congr 1
  rw [List.ofFn_inj']
  refine Sigma.ext (arity_eq S a) ?_
  refine (Fin.heq_fun_iff (arity_eq S a)).mpr fun j => ?_
  exact termAt_eq S a j

private theorem atomsOf_eq (q : Fin S.card) : atomsOf q = {α | α ∈ cqOfC S q} := by
  ext α
  simp only [atomsOf, cqOfC, Set.mem_ofPred_eq, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and, atomOf_eq]
  rfl

theorem decode_sound (I : Instance) (hI : I ∈ decode S) : IsYes I ↔ problem (Fin S.card) := by
  change IsYes I ↔ Holds (Fin S.card)
  unfold decode at hI
  split at hI
  · next b hb =>
    rw [Option.mem_def, Option.some.injEq] at hI
    subst hI
    have hbig : ∀ x, Big x ↔ x = b := fun x => by
      have := congrArg (fun l => x ∈ l) hb
      simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_singleton,
        eq_iff_iff] at this
      exact this
    refine (holds_iff_of_list _ b ((hbig b).mpr rfl) (fun b' h => (hbig b').mp h)
      (atomsOf_eq S b) _ ((List.nodup_finRange _).filter _) (fun q => ?_) (cqOfC S)
      (fun q _ => atomsOf_eq S q) rfl).symm
    simp only [List.mem_filter, List.mem_finRange, true_and]
    rfl
  · exact absurd hI (by simp)

private theorem list_eq_singleton {α : Type} {l : List α} {b : α} (hnd : l.Nodup)
    (h : ∀ x, x ∈ l ↔ x = b) : l = [b] := by
  rcases l with _ | ⟨x, t⟩
  · exact absurd ((h b).mpr rfl) (by simp)
  · have hx : x = b := (h x).mp (by simp)
    subst hx
    rcases t with _ | ⟨y, t'⟩
    · rfl
    · have hy : y = x := (h y).mp (by simp)
      subst hy
      simp at hnd

theorem decode_total (_hpos : 0 < S.card) (hW : wellFormed (Fin S.card)) :
    (decode S).isSome := by
  have hwf : WF (Fin S.card) := realize_wfSentence.mp hW
  obtain ⟨b, hb, hbu⟩ := hwf.2.1
  have hl : (List.finRange S.card).filter (bigB S) = [b] := by
    refine list_eq_singleton ((List.nodup_finRange _).filter _) fun x => ?_
    simp only [List.mem_filter, List.mem_finRange, true_and]
    exact ⟨hbu x, fun h => h ▸ hb⟩
  unfold decode
  rw [hl]
  rfl

end Decoder

/-- **The decoding** of well-formed structures into instances. -/
def decoding : Decoding L wellFormed IsYes problem where
  dec := decode
  sound := decode_sound
  total := decode_total

/-! ### Running the encoder and the decoder -/

section Examples

/-- The elements of an encoded universe, listed: CQ elements, atom elements, positions. -/
def univList (I : Instance) : List (Univ I) :=
  ((none :: (List.finRange I.small.length).map some).map Sum.inl) ++
  ((none :: (List.finRange I.small.length).map some).flatMap fun c =>
      (List.finRange (cqOf I c).length).map fun j => Sum.inr (Sum.inl ⟨c, j⟩)) ++
  ((List.finRange (size I)).map fun j => Sum.inr (Sum.inr j))

/-- The presentation of the encoding of `I` along the listing `l` of its elements. -/
def presentAlong (I : Instance) (l : List (Univ I)) : FinPresentation L where
  card := l.length
  relBool := fun R x => encoding.relBool I R fun i => l[x i]

/-- A sample instance: `Φ_s` has the three disjuncts `P₅(x₃, c₉, ♂) ∧ P₂(♀)`, the empty CQ and
`P₅(x₀, x₀, c₁₀₀₀)`; `φ_b` is `P₂(x₇) ∧ P₃₀₀()`. -/
def sample : Instance :=
  { small := [ [⟨5, [.var 3, .cnst 9, .mars]⟩, ⟨2, [.venus]⟩], [],
      [⟨5, [.var 0, .var 0, .cnst 1000]⟩] ],
    big := [⟨2, [.var 7]⟩, ⟨300, []⟩] }

set_option linter.hashCommand false in
#guard decode (presentAlong sample (univList sample)) == some sample

/-- The sample instance with the disjuncts of `Φ_s` and the atoms of each CQ in reverse order. -/
def sampleReversed : Instance :=
  { small := [ [⟨5, [.var 0, .var 0, .cnst 1000]⟩], [],
      [⟨2, [.venus]⟩, ⟨5, [.var 3, .cnst 9, .mars]⟩] ],
    big := [⟨300, []⟩, ⟨2, [.var 7]⟩] }

set_option linter.hashCommand false in
#guard decode (presentAlong sample (univList sample).reverse) == some sampleReversed

end Examples

end Spec

/-- **Theorem 2** of the paper: deciding `Φ_s ≤∀^nt φ_b`, for a Boolean UCQ `Φ_s` and a Boolean
CQ `φ_b`, is co-RE-hard (on well-formed structures). -/
def MainStatement : Prop := DescriptiveComplexity.coRE.Hard (Spec.wellFormed ⊓ Spec.problem)
