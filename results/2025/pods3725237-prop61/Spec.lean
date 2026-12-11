import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Exponential.Classes
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Numbers.BinEnum

/-!
# Containment of Boolean CRPQs `x –K→ y ⫅? ⋀_j x –L_j→ y`, on finite structures

The problems of `Problem.lean` (Proposition 6.1 of Figueira, Morvan, Romero,
*Minimizing Conjunctive Regular Path Queries*), stated with the
`DescriptiveComplexity` library.

An instance (the NFA for `K` and the NFAs for `L_1, …, L_p`) is encoded as a finite structure
of the vocabulary `FirstOrder.Language.crpqCont`:

* one element per NFA, marked `aut`; the NFA for `K` is also marked `isK`;
* one element per entry of the transition list of an NFA, related by `trans` to its NFA;
* one element per entry of the list of initial (resp. final) states of an NFA, related by
  `init` (resp. `final`) to its NFA;
* `w` bit positions, marked `pos` and linearly ordered by `le`, where `w` is the largest
  binary length of a number of the instance;
* every number of the instance written in binary on the positions: `bit x p` is bit `p` of
  the number of states of the NFA `x`, of the state of the initial or final entry `x`, or of
  the source state of the transition `x`; `lbit` and `tbit` carry the letter and the target
  state of a transition.

See `Spec.NOTES.md` for the choices made.
-/

namespace FirstOrder.Language

/-- The relational vocabulary of encoded containment instances: NFAs, their transition,
initial and final entries, and linearly ordered bit positions carrying the numbers in
binary. -/
fo_language crpqCont with cc where
  /-- `aut a`: the element `a` is an NFA of the instance. -/
  aut : 1
  /-- `isK a`: the element `a` is the NFA describing `K`. -/
  isK : 1
  /-- `trans t a`: the element `t` is an entry of the transition list of the NFA `a`. -/
  trans : 2
  /-- `init e a`: the element `e` is an entry of the list of initial states of the NFA `a`. -/
  init : 2
  /-- `final e a`: the element `e` is an entry of the list of final states of the NFA `a`. -/
  final : 2
  /-- `pos p`: the element `p` is a bit position. -/
  pos : 1
  /-- `le p p'`: the bit position `p` is at most the bit position `p'` (place values grow
  along the order). -/
  le : 2
  /-- `bit x p`: bit `p` is set in the number carried by `x`: the number of states of an NFA,
  the state of an initial or final entry, or the source state of a transition. -/
  bit : 2
  /-- `lbit t p`: bit `p` is set in the letter of the transition `t`. -/
  lbit : 2
  /-- `tbit t p`: bit `p` is set in the target state of the transition `t`. -/
  tbit : 2

end FirstOrder.Language

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

fo_predicates Language.crpqCont cc

/-- The vocabulary, for the alphabet with `q` letters. It does not depend on `q`: letters are
numbers, written in binary like the states. -/
abbrev L (_q : Problem.Param) : FirstOrder.Language := Language.crpqCont

instance (q : Problem.Param) : (L q).IsRelational :=
  inferInstanceAs Language.crpqCont.IsRelational

/-! ## Semantics on arbitrary structures -/

/-- The semantic core of the problem, over an arbitrary index type `ι` for the right-hand
atoms: the NFA for `K` is well formed (`wfK`) and describes `LK`, the `i`-th NFA of the
right-hand side is well formed (`wfL i`) and describes `Ls i`; conditions (1) and (2) hold,
and `x –LK→ y` is contained in `⋀_i x –(Ls i)→ y`, over all finite graph databases. -/
def SemYes (k : ℕ) {ι : Type*} (wfK : Prop) (LK : _root_.Language (Fin k)) (wfL : ι → Prop)
    (Ls : ι → _root_.Language (Fin k)) : Prop :=
  wfK ∧ (∀ i, wfL i) ∧ Problem.NonemptyNoEps LK ∧ (∀ i, Problem.NonemptyNoEps (Ls i)) ∧
    (¬ ∃ i, Problem.factorClosure (Ls i) = Problem.factorClosure {w | ∀ j, w ∈ Ls j}) ∧
    ∀ G : Problem.GraphDB k, (∃ u v, ∃ w ∈ LK, G.PathLabel u w v) →
      ∃ u v, ∀ i, ∃ w ∈ Ls i, G.PathLabel u w v

section Structure

variable {A : Type} [Language.crpqCont.Structure A]

/-- The number carried in binary by `x` through the bit relation `R`: the sum of
`2 ^ rank p` over the positions `p` with `R x p`, the rank being read off `le`. -/
noncomputable def num (R : A → A → Prop) (x : A) : ℕ :=
  binNum CCLe CCPos (R x)

/-- The NFA over `Fin k` described by the NFA element `a`: a transition `(p, c, q)` for every
transition entry of `a` with source `p`, letter `c` and target `q`, and the initial and final
states of its entries. -/
noncomputable def autNFA (k : ℕ) (a : A) : NFA (Fin k) ℕ where
  step p c := {q | ∃ t, CCTrans t a ∧ num CCBit t = p ∧ num CCLbit t = c.val ∧
    num CCTbit t = q}
  start := {q | ∃ e, CCInit e a ∧ num CCBit e = q}
  accept := {q | ∃ e, CCFinal e a ∧ num CCBit e = q}

/-- The NFA element `a` is well formed over the alphabet with `k` letters: every state of its
entries is smaller than its number of states, and every letter is smaller than `k`. -/
def AutWF (k : ℕ) (a : A) : Prop :=
  (∀ t, CCTrans t a → num CCBit t < num CCBit a ∧ num CCLbit t < k ∧
    num CCTbit t < num CCBit a) ∧
  (∀ e, CCInit e a → num CCBit e < num CCBit a) ∧
  (∀ e, CCFinal e a → num CCBit e < num CCBit a)

variable (A) in
/-- The yes-instances: there is exactly one NFA element marked `isK`, and, with `K` the
language of that NFA and `L_1, …, L_p` the languages of the other NFA elements, `SemYes`
holds. -/
def Holds (k : ℕ) : Prop :=
  ∃ a₀ : A, CCAut a₀ ∧ CCIsK a₀ ∧ (∀ a, CCAut a → CCIsK a → a = a₀) ∧
    SemYes k (AutWF k a₀) (autNFA k a₀).accepts
      (fun a : {a : A // CCAut a ∧ ¬ CCIsK a} => AutWF k a.1)
      (fun a : {a : A // CCAut a ∧ ¬ CCIsK a} => (autNFA k a.1).accepts)

end Structure

/-! ## Invariance -/

/-- `SemYes` only depends on the families up to a relation that is total in both directions
and relates indices with the same language and well-formedness. -/
theorem semYes_congr (k : ℕ) {ι ι' : Type*} (wfK : Prop) (LK : _root_.Language (Fin k))
    (wfL : ι → Prop) (Ls : ι → _root_.Language (Fin k)) (wfL' : ι' → Prop)
    (Ls' : ι' → _root_.Language (Fin k)) (R : ι → ι' → Prop) (h1 : ∀ i, ∃ i', R i i')
    (h2 : ∀ i', ∃ i, R i i') (hL : ∀ i i', R i i' → Ls i = Ls' i')
    (hW : ∀ i i', R i i' → (wfL i ↔ wfL' i')) :
    SemYes k wfK LK wfL Ls ↔ SemYes k wfK LK wfL' Ls' := by
  have hall : ∀ P : _root_.Language (Fin k) → Prop, (∀ i, P (Ls i)) ↔ ∀ i', P (Ls' i') := by
    intro P
    constructor
    · intro h i'
      obtain ⟨i, hi⟩ := h2 i'
      exact hL i i' hi ▸ h i
    · intro h i
      obtain ⟨i', hi⟩ := h1 i
      exact (hL i i' hi).symm ▸ h i'
  have hex : ∀ P : _root_.Language (Fin k) → Prop, (∃ i, P (Ls i)) ↔ ∃ i', P (Ls' i') := by
    intro P
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨i', hi'⟩ := h1 i
      exact ⟨i', hL i i' hi' ▸ hi⟩
    · rintro ⟨i', hi'⟩
      obtain ⟨i, hi⟩ := h2 i'
      exact ⟨i, (hL i i' hi).symm ▸ hi'⟩
  have hwf : (∀ i, wfL i) ↔ ∀ i', wfL' i' := by
    constructor
    · intro h i'
      obtain ⟨i, hi⟩ := h2 i'
      exact (hW i i' hi).mp (h i)
    · intro h i
      obtain ⟨i', hi⟩ := h1 i
      exact (hW i i' hi).mpr (h i')
  have hint : {w | ∀ j, w ∈ Ls j} = {w | ∀ j, w ∈ Ls' j} := by
    ext w
    exact hall (fun L => w ∈ L)
  unfold SemYes
  rw [hint, hwf, hall (fun L => Problem.NonemptyNoEps L),
    hex (fun L => Problem.factorClosure L = Problem.factorClosure {w | ∀ j, w ∈ Ls' j})]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun G =>
      imp_congr_right fun _ => exists_congr fun u => exists_congr fun v => ?_
  exact hall (fun L => ∃ w ∈ L, G.PathLabel u w v)

section Invariance

variable {A B : Type} [Language.crpqCont.Structure A] [Language.crpqCont.Structure B]
  (e : A ≃[Language.crpqCont] B)

include e in
theorem num_equiv (r : Language.crpqCont.Relations 2) (x : A) :
    num (fun a b : A => RelMap r ![a, b]) x = num (fun a b : B => RelMap r ![a, b]) (e x) := by
  unfold num
  exact binNum_equiv e.toEquiv (fun a b => relMap_equiv₂ e ccLe a b)
    (fun a => relMap_equiv₁ e ccPos a) (fun b => relMap_equiv₂ e r x b)

theorem aut_equiv (a : A) : CCAut a ↔ CCAut (e a) := relMap_equiv₁ e ccAut a

theorem isK_equiv (a : A) : CCIsK a ↔ CCIsK (e a) := relMap_equiv₁ e ccIsK a

include e in
theorem autNFA_equiv (k : ℕ) (a : A) : autNFA k a = autNFA k (e a) := by
  have hb : ∀ x, num CCBit x = num CCBit (e x) := num_equiv e ccBit
  have hl : ∀ x, num CCLbit x = num CCLbit (e x) := num_equiv e ccLbit
  have ht : ∀ x, num CCTbit x = num CCTbit (e x) := num_equiv e ccTbit
  have key : ∀ (r : Language.crpqCont.Relations 2) (P : A → Prop) (Q : B → Prop),
      (∀ x, P x ↔ Q (e x)) →
      ((∃ x : A, RelMap r ![x, a] ∧ P x) ↔ ∃ y : B, RelMap r ![y, e a] ∧ Q y) := by
    intro r P Q hPQ
    constructor
    · rintro ⟨x, hx, hp⟩
      exact ⟨e x, (relMap_equiv₂ e r x a).mp hx, (hPQ x).mp hp⟩
    · rintro ⟨y, hy, hq⟩
      refine ⟨e.symm y, (relMap_equiv₂ e r _ a).mpr (by simpa using hy), (hPQ _).mpr ?_⟩
      simpa using hq
  unfold autNFA
  congr 1
  · funext p c
    ext q
    exact key ccTrans _ _ fun x => by rw [hb, hl, ht]
  · ext q
    exact key ccInit _ _ fun x => by rw [hb]
  · ext q
    exact key ccFinal _ _ fun x => by rw [hb]

include e in
theorem autWF_equiv (k : ℕ) (a : A) : AutWF k a ↔ AutWF k (e a) := by
  have hb : ∀ x, num CCBit x = num CCBit (e x) := num_equiv e ccBit
  have hl : ∀ x, num CCLbit x = num CCLbit (e x) := num_equiv e ccLbit
  have ht : ∀ x, num CCTbit x = num CCTbit (e x) := num_equiv e ccTbit
  have key : ∀ (r : Language.crpqCont.Relations 2) (P : A → Prop) (Q : B → Prop),
      (∀ x, P x ↔ Q (e x)) →
      ((∀ x : A, RelMap r ![x, a] → P x) ↔ ∀ y : B, RelMap r ![y, e a] → Q y) := by
    intro r P Q hPQ
    constructor
    · intro h y hy
      have := (hPQ (e.symm y)).mp (h _ ((relMap_equiv₂ e r _ a).mpr (by simpa using hy)))
      simpa using this
    · intro h x hx
      exact (hPQ x).mpr (h _ ((relMap_equiv₂ e r x a).mp hx))
  unfold AutWF
  exact and_congr (key ccTrans _ _ fun x => by rw [hb, hl, ht, hb])
    (and_congr (key ccInit _ _ fun x => by rw [hb, hb]) (key ccFinal _ _ fun x => by rw [hb, hb]))

include e in
theorem holds_of_equiv (k : ℕ) (h : Holds A k) : Holds B k := by
  obtain ⟨a₀, haut, hK, huniq, hsem⟩ := h
  refine ⟨e a₀, (aut_equiv e a₀).mp haut, (isK_equiv e a₀).mp hK, fun b hb hbK => ?_, ?_⟩
  · have := huniq (e.symm b) ((aut_equiv e _).mpr (by simpa using hb))
      ((isK_equiv e _).mpr (by simpa using hbK))
    rw [← this]
    simp
  · rw [← autNFA_equiv e, ← autWF_equiv e]
    refine (semYes_congr k _ _ _ _ _ _ (fun a b => e a.1 = b.1) (fun a => ?_) (fun b => ?_)
      (fun a b hab => ?_) (fun a b hab => ?_)).mp hsem
    · exact ⟨⟨e a.1, (aut_equiv e _).mp a.2.1, fun h => a.2.2 ((isK_equiv e _).mpr h)⟩, rfl⟩
    · refine ⟨⟨e.symm b.1, (aut_equiv e _).mpr (by simpa using b.2.1),
        fun h => b.2.2 (by simpa using (isK_equiv e _).mp h)⟩, by simp⟩
    · rw [autNFA_equiv e, hab]
    · rw [autWF_equiv e, hab]

end Invariance

/-- The problem on finite structures, for the alphabet with `q` letters: the structure has
exactly one NFA element marked `isK`, and `Holds` holds. -/
def problem (q : Problem.Param) : DecisionProblem (L q) where
  Holds := fun A _ => Holds A q
  iso_invariant := fun e =>
    ⟨holds_of_equiv e q, holds_of_equiv e.symm q⟩

/-! ## The concrete problem, in the form of `SemYes` -/

/-- The concrete yes-instances are `SemYes`, the right-hand atoms indexed by the members of
the list of NFAs. -/
theorem isYes_iff (k : ℕ) (I : Problem.Instance) :
    Problem.IsYes k I ↔ SemYes k (I.K.WellFormed k) (I.K.lang k)
      (fun A : {A // A ∈ I.Ls} => A.1.WellFormed k) (fun A : {A // A ∈ I.Ls} => A.1.lang k) := by
  have hint : Problem.interLangs k I.Ls = {w | ∀ j : {A // A ∈ I.Ls}, w ∈ j.1.lang k} := by
    ext w
    simp [Problem.interLangs]
  have h1 : ∀ G : Problem.GraphDB k, (I.gamma1 k).Satisfies G ↔
      ∃ u v, ∃ w ∈ I.K.lang k, G.PathLabel u w v := by
    intro G
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨f Problem.varX, f Problem.varY, hf _ (List.mem_singleton_self _)⟩
    · rintro ⟨u, v, w, hw, hp⟩
      refine ⟨![u, v], fun α hα => ?_⟩
      have hα' : α = ⟨Problem.varX, I.K.lang k, Problem.varY⟩ := List.mem_singleton.mp hα
      subst hα'
      exact ⟨w, hw, hp⟩
  have h2 : ∀ G : Problem.GraphDB k, (I.gamma2 k).Satisfies G ↔
      ∃ u v, ∀ j : {A // A ∈ I.Ls}, ∃ w ∈ j.1.lang k, G.PathLabel u w v := by
    intro G
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨f Problem.varX, f Problem.varY, fun A => hf _ (List.mem_map_of_mem A.2)⟩
    · rintro ⟨u, v, h⟩
      refine ⟨![u, v], fun α hα => ?_⟩
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hα
      exact h ⟨A, hA⟩
  simp only [Problem.IsYes, Problem.Instance.Valid, Problem.BoolCRPQ.Contained, h1, h2, hint,
    SemYes, Subtype.forall, Subtype.exists, exists_prop, and_assoc]

/-- When the NFA element marked `isK` is known, `Holds` is `SemYes` for it. -/
theorem holds_iff {A : Type} [Language.crpqCont.Structure A] (k : ℕ) (a₀ : A) (haut : CCAut a₀)
    (hK : CCIsK a₀) (hu : ∀ a, CCAut a → CCIsK a → a = a₀) :
    Holds A k ↔ SemYes k (AutWF k a₀) (autNFA k a₀).accepts
      (fun a : {a : A // CCAut a ∧ ¬ CCIsK a} => AutWF k a.1)
      (fun a : {a : A // CCAut a ∧ ¬ CCIsK a} => (autNFA k a.1).accepts) :=
  ⟨fun ⟨a₁, h1, h2, _, hs⟩ => (hu a₁ h1 h2) ▸ hs, fun hs => ⟨a₀, haut, hK, hu, hs⟩⟩

/-! ## Well-formedness -/

/-- Well-formedness, kinds: every element is an NFA, a bit position, or an entry (of a
transition list, of a list of initial states, or of a list of final states) of some NFA. -/
noncomputable def wfKinds : Language.crpqCont.Sentence :=
  fo% ∀ x, ccAut(x) ∨ ccPos(x) ∨ (∃ a, ccTrans(x, a)) ∨ (∃ a, ccInit(x, a)) ∨
    (∃ a, ccFinal(x, a))

/-- Well-formedness, disjointness: no element has two kinds. -/
noncomputable def wfDisjoint : Language.crpqCont.Sentence :=
  fo% ∀ x a b, (ccAut(x) → ¬ ccPos(x) ∧ ¬ ccTrans(x, a) ∧ ¬ ccInit(x, a) ∧ ¬ ccFinal(x, a)) ∧
    (ccPos(x) → ¬ ccTrans(x, a) ∧ ¬ ccInit(x, a) ∧ ¬ ccFinal(x, a)) ∧
    (ccTrans(x, a) → ¬ ccInit(x, b) ∧ ¬ ccFinal(x, b)) ∧ (ccInit(x, a) → ¬ ccFinal(x, b))

/-- Well-formedness, owners: every entry is an entry of exactly one element, which is an
NFA. -/
noncomputable def wfOwner : Language.crpqCont.Sentence :=
  fo% ∀ x a b, (ccTrans(x, a) → ccAut(a)) ∧ (ccInit(x, a) → ccAut(a)) ∧
    (ccFinal(x, a) → ccAut(a)) ∧ (ccTrans(x, a) ∧ ccTrans(x, b) → a ≐ b) ∧
    (ccInit(x, a) ∧ ccInit(x, b) → a ≐ b) ∧ (ccFinal(x, a) ∧ ccFinal(x, b) → a ≐ b)

/-- Well-formedness, `K`: exactly one element is marked `isK`, and it is an NFA. -/
noncomputable def wfK : Language.crpqCont.Sentence :=
  fo% (∃ x, ccIsK(x)) ∧ ∀ x y, (ccIsK(x) → ccAut(x)) ∧ (ccIsK(x) ∧ ccIsK(y) → x ≐ y)

/-- Well-formedness, order: `le` relates bit positions only, and is a linear order on them. -/
noncomputable def wfOrder : Language.crpqCont.Sentence :=
  fo% ∀ x y z, (ccLe(x, y) → ccPos(x) ∧ ccPos(y)) ∧ (ccPos(x) → ccLe(x, x)) ∧
    (ccLe(x, y) ∧ ccLe(y, z) → ccLe(x, z)) ∧ (ccLe(x, y) ∧ ccLe(y, x) → x ≐ y) ∧
    (ccPos(x) ∧ ccPos(y) → ccLe(x, y) ∨ ccLe(y, x))

/-- Well-formedness, bits: bits are set at bit positions only; `bit` is carried by elements
that are not positions, `lbit` and `tbit` by transition entries. -/
noncomputable def wfBits : Language.crpqCont.Sentence :=
  fo% ∀ x p, (ccBit(x, p) → ccPos(p) ∧ ¬ ccPos(x)) ∧
    (ccLbit(x, p) → ccPos(p) ∧ ∃ a, ccTrans(x, a)) ∧
    (ccTbit(x, p) → ccPos(p) ∧ ∃ a, ccTrans(x, a))

/-- Well-formedness, width: there is a bit position, and unless it is the only one, the
largest bit position is set in some number. -/
noncomputable def wfWidth : Language.crpqCont.Sentence :=
  fo% (∃ p, ccPos(p)) ∧ ∀ p, ccPos(p) ∧ (∀ q, ccPos(q) → ccLe(q, p)) →
    (∀ q, ccPos(q) → q ≐ p) ∨ ∃ x, ccBit(x, p) ∨ ccLbit(x, p) ∨ ccTbit(x, p)

/-- The well-formedness condition: the structure is, up to isomorphism, the encoding of an
instance (see `Spec.NOTES.md`). -/
noncomputable def wfSentence (q : Problem.Param) : (L q).Sentence :=
  wfKinds ⊓ (wfDisjoint ⊓ (wfOwner ⊓ (wfK ⊓ (wfOrder ⊓ (wfBits ⊓ wfWidth)))))

/-- The well-formed structures. -/
noncomputable def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

theorem realize_wfK {A : Type} [Language.crpqCont.Structure A] :
    A ⊨ wfK ↔ (∃ x : A, CCIsK x) ∧
      ∀ x y : A, (CCIsK x → CCAut x) ∧ (CCIsK x ∧ CCIsK y → x = y) := by
  simp [wfK, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs, CCIsK, CCAut,
    Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi]

/-! ## The encoding -/

/-- The NFAs of an instance: the NFA for `K` (index `0`), then the NFAs for `L_1, …, L_p`
(indices `1, …, p`). -/
def auts (I : Problem.Instance) : List Problem.NFAData := I.K :: I.Ls

/-- The largest element of a list of natural numbers (`0` for the empty list). -/
def lmax : List ℕ → ℕ
  | [] => 0
  | x :: l => max x (lmax l)

/-- The numbers written in an NFA: its number of states, the source, letter and target of each
transition, and its initial and final states. -/
def nfaNums (A : Problem.NFAData) : List ℕ :=
  A.numStates :: ((A.transitions.flatMap fun t => [t.1, t.2.1, t.2.2]) ++ A.initial ++ A.final)

/-- The number of bit positions of the encoding: the largest binary length
(`Problem.bitLength`) of a number of the instance. -/
def width (I : Problem.Instance) : ℕ :=
  lmax (((auts I).flatMap nfaNums).map Problem.bitLength)

/-- The elements of the encoding of an instance: one per NFA, one per entry of each
transition list, of each list of initial states and of each list of final states, and one per
bit position. -/
inductive Pt (I : Problem.Instance) : Type
  /-- The `j`-th NFA (`j = 0` for `K`). -/
  | aut (j : Fin (auts I).length)
  /-- The `m`-th entry of the transition list of the `j`-th NFA. -/
  | tr (j : Fin (auts I).length) (m : Fin (auts I)[j].transitions.length)
  /-- The `m`-th entry of the list of initial states of the `j`-th NFA. -/
  | ini (j : Fin (auts I).length) (m : Fin (auts I)[j].initial.length)
  /-- The `m`-th entry of the list of final states of the `j`-th NFA. -/
  | fin (j : Fin (auts I).length) (m : Fin (auts I)[j].final.length)
  /-- The bit position of place value `2 ^ i`. -/
  | pos (i : Fin (width I))
  deriving DecidableEq

/-- The elements of the encoding, as a sum of finite types. -/
abbrev PtSum (I : Problem.Instance) : Type :=
  Fin (auts I).length ⊕ ((Σ j : Fin (auts I).length, Fin (auts I)[j].transitions.length) ⊕
    ((Σ j : Fin (auts I).length, Fin (auts I)[j].initial.length) ⊕
      ((Σ j : Fin (auts I).length, Fin (auts I)[j].final.length) ⊕ Fin (width I))))

/-- The elements of the encoding are the sum of their five kinds. -/
def ptEquiv (I : Problem.Instance) : Pt I ≃ PtSum I where
  toFun
    | .aut j => Sum.inl j
    | .tr j m => Sum.inr (Sum.inl ⟨j, m⟩)
    | .ini j m => Sum.inr (Sum.inr (Sum.inl ⟨j, m⟩))
    | .fin j m => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, m⟩)))
    | .pos i => Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))
  invFun
    | Sum.inl j => .aut j
    | Sum.inr (Sum.inl ⟨j, m⟩) => .tr j m
    | Sum.inr (Sum.inr (Sum.inl ⟨j, m⟩)) => .ini j m
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, m⟩))) => .fin j m
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr i))) => .pos i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with j | ⟨j, m⟩ | ⟨j, m⟩ | ⟨j, m⟩ | i <;> rfl

instance (I : Problem.Instance) : Fintype (Pt I) := Fintype.ofEquiv _ (ptEquiv I).symm

/-- The encoder: the relations of the encoding of an instance, as computations. -/
def encRel (I : Problem.Instance) : ∀ {n}, Language.crpqCont.Relations n → (Fin n → Pt I) → Bool
  | _, .aut => fun x => match x 0 with
    | .aut _ => true
    | _ => false
  | _, .isK => fun x => match x 0 with
    | .aut j => decide (j.val = 0)
    | _ => false
  | _, .trans => fun x => match x 0, x 1 with
    | .tr j _, .aut j' => decide (j = j')
    | _, _ => false
  | _, .init => fun x => match x 0, x 1 with
    | .ini j _, .aut j' => decide (j = j')
    | _, _ => false
  | _, .final => fun x => match x 0, x 1 with
    | .fin j _, .aut j' => decide (j = j')
    | _, _ => false
  | _, .pos => fun x => match x 0 with
    | .pos _ => true
    | _ => false
  | _, .le => fun x => match x 0, x 1 with
    | .pos i, .pos i' => decide (i ≤ i')
    | _, _ => false
  | _, .bit => fun x => match x 0, x 1 with
    | .aut j, .pos i => (auts I)[j].numStates.testBit i
    | .tr j m, .pos i => (auts I)[j].transitions[m].1.testBit i
    | .ini j m, .pos i => (auts I)[j].initial[m].testBit i
    | .fin j m, .pos i => (auts I)[j].final[m].testBit i
    | _, _ => false
  | _, .lbit => fun x => match x 0, x 1 with
    | .tr j m, .pos i => (auts I)[j].transitions[m].2.1.testBit i
    | _, _ => false
  | _, .tbit => fun x => match x 0, x 1 with
    | .tr j m, .pos i => (auts I)[j].transitions[m].2.2.testBit i
    | _, _ => false

/-- The structure encoding an instance. -/
@[reducible] def encStr (I : Problem.Instance) : Language.crpqCont.Structure (Pt I) where
  funMap f := isEmptyElim f
  RelMap R x := encRel I R x = true

/-! ## The encoded structure -/

section Encoded

attribute [local instance] encStr

variable {I : Problem.Instance}

theorem relMap_enc {n} (R : Language.crpqCont.Relations n) (x : Fin n → Pt I) :
    RelMap R x ↔ encRel I R x = true := Iff.rfl

theorem exists_fin_getElem {α : Type*} (l : List α) (P : α → Prop) :
    (∃ m : Fin l.length, P l[m]) ↔ ∃ x ∈ l, P x := by
  rw [List.exists_mem_iff_getElem]
  exact ⟨fun ⟨m, h⟩ => ⟨m.1, m.2, h⟩, fun ⟨m, hm, h⟩ => ⟨⟨m, hm⟩, h⟩⟩

theorem forall_fin_getElem {α : Type*} (l : List α) (P : α → Prop) :
    (∀ m : Fin l.length, P l[m]) ↔ ∀ x ∈ l, P x := by
  rw [List.forall_mem_iff_getElem]
  exact ⟨fun h m hm => h ⟨m, hm⟩, fun h m => h m.1 m.2⟩

theorem le_lmax {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ lmax l := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem lt_two_pow_width {A : Problem.NFAData} (hA : A ∈ auts I) {n : ℕ} (hn : n ∈ nfaNums A) :
    n < 2 ^ width I := by
  have h1 : Problem.bitLength n ≤ width I :=
    le_lmax (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨A, hA, hn⟩))
  have h2 : Nat.size n ≤ width I := (le_max_right _ _).trans h1
  exact Nat.size_le.mp h2

theorem numStates_mem (A : Problem.NFAData) : A.numStates ∈ nfaNums A := List.mem_cons_self

theorem trans_mem {A : Problem.NFAData} {t : ℕ × ℕ × ℕ} (ht : t ∈ A.transitions) :
    t.1 ∈ nfaNums A ∧ t.2.1 ∈ nfaNums A ∧ t.2.2 ∈ nfaNums A := by
  simp only [nfaNums, List.mem_cons, List.mem_append, List.mem_flatMap]
  exact ⟨Or.inr (Or.inl (Or.inl ⟨t, ht, by simp⟩)), Or.inr (Or.inl (Or.inl ⟨t, ht, by simp⟩)),
    Or.inr (Or.inl (Or.inl ⟨t, ht, by simp⟩))⟩

theorem initial_mem {A : Problem.NFAData} {x : ℕ} (hx : x ∈ A.initial) : x ∈ nfaNums A := by
  simp only [nfaNums, List.mem_cons, List.mem_append]
  exact Or.inr (Or.inl (Or.inr hx))

theorem final_mem {A : Problem.NFAData} {x : ℕ} (hx : x ∈ A.final) : x ∈ nfaNums A := by
  simp only [nfaNums, List.mem_cons, List.mem_append]
  exact Or.inr (Or.inr hx)

/-- The bit positions of the encoding, enumerated in increasing order. -/
theorem binEnum : BinEnum (CCLe (A := Pt I)) CCPos Pt.pos where
  injective _ _ h := Pt.pos.inj h
  posn_iff q := by cases q <;> simp [CCPos, relMap_enc, encRel]
  le_iff _ _ := by simp [CCLe, relMap_enc, encRel]

theorem num_aut (j : Fin (auts I).length) : num CCBit (Pt.aut j) = (auts I)[j].numStates :=
  binEnum.binNum_eq_of_testBit _ (lt_two_pow_width (List.getElem_mem _) (numStates_mem _)) _
    fun p => by simp [CCBit, relMap_enc, encRel]

theorem num_tr (j : Fin (auts I).length) (m : Fin (auts I)[j].transitions.length) :
    num CCBit (Pt.tr j m) = (auts I)[j].transitions[m].1 ∧
    num CCLbit (Pt.tr j m) = (auts I)[j].transitions[m].2.1 ∧
    num CCTbit (Pt.tr j m) = (auts I)[j].transitions[m].2.2 := by
  have h := trans_mem (List.getElem_mem (l := (auts I)[j].transitions) m.2)
  have hA := List.getElem_mem (l := auts I) j.2
  exact ⟨binEnum.binNum_eq_of_testBit _ (lt_two_pow_width hA h.1) _
      fun p => by simp [CCBit, relMap_enc, encRel],
    binEnum.binNum_eq_of_testBit _ (lt_two_pow_width hA h.2.1) _
      fun p => by simp [CCLbit, relMap_enc, encRel],
    binEnum.binNum_eq_of_testBit _ (lt_two_pow_width hA h.2.2) _
      fun p => by simp [CCTbit, relMap_enc, encRel]⟩

theorem num_ini (j : Fin (auts I).length) (m : Fin (auts I)[j].initial.length) :
    num CCBit (Pt.ini j m) = (auts I)[j].initial[m] :=
  binEnum.binNum_eq_of_testBit _ (lt_two_pow_width (List.getElem_mem _)
    (initial_mem (List.getElem_mem _))) _ fun p => by simp [CCBit, relMap_enc, encRel]

theorem num_fin (j : Fin (auts I).length) (m : Fin (auts I)[j].final.length) :
    num CCBit (Pt.fin j m) = (auts I)[j].final[m] :=
  binEnum.binNum_eq_of_testBit _ (lt_two_pow_width (List.getElem_mem _)
    (final_mem (List.getElem_mem _))) _ fun p => by simp [CCBit, relMap_enc, encRel]

theorem exists_tr (j : Fin (auts I).length) (P : Pt I → Prop) :
    (∃ t, CCTrans t (Pt.aut j) ∧ P t) ↔ ∃ m, P (Pt.tr j m) := by
  constructor
  · rintro ⟨t, ht, hp⟩
    cases t <;> simp [CCTrans, relMap_enc, encRel] at ht
    subst ht
    exact ⟨_, hp⟩
  · rintro ⟨m, hp⟩
    exact ⟨_, by simp [CCTrans, relMap_enc, encRel], hp⟩

theorem forall_tr (j : Fin (auts I).length) (P : Pt I → Prop) :
    (∀ t, CCTrans t (Pt.aut j) → P t) ↔ ∀ m, P (Pt.tr j m) := by
  constructor
  · intro h m
    exact h _ (by simp [CCTrans, relMap_enc, encRel])
  · intro h t ht
    cases t <;> simp [CCTrans, relMap_enc, encRel] at ht
    subst ht
    exact h _

theorem exists_ini (j : Fin (auts I).length) (P : Pt I → Prop) :
    (∃ t, CCInit t (Pt.aut j) ∧ P t) ↔ ∃ m, P (Pt.ini j m) := by
  constructor
  · rintro ⟨t, ht, hp⟩
    cases t <;> simp [CCInit, relMap_enc, encRel] at ht
    subst ht
    exact ⟨_, hp⟩
  · rintro ⟨m, hp⟩
    exact ⟨_, by simp [CCInit, relMap_enc, encRel], hp⟩

theorem forall_ini (j : Fin (auts I).length) (P : Pt I → Prop) :
    (∀ t, CCInit t (Pt.aut j) → P t) ↔ ∀ m, P (Pt.ini j m) := by
  constructor
  · intro h m
    exact h _ (by simp [CCInit, relMap_enc, encRel])
  · intro h t ht
    cases t <;> simp [CCInit, relMap_enc, encRel] at ht
    subst ht
    exact h _

theorem exists_fin (j : Fin (auts I).length) (P : Pt I → Prop) :
    (∃ t, CCFinal t (Pt.aut j) ∧ P t) ↔ ∃ m, P (Pt.fin j m) := by
  constructor
  · rintro ⟨t, ht, hp⟩
    cases t <;> simp [CCFinal, relMap_enc, encRel] at ht
    subst ht
    exact ⟨_, hp⟩
  · rintro ⟨m, hp⟩
    exact ⟨_, by simp [CCFinal, relMap_enc, encRel], hp⟩

theorem forall_fin (j : Fin (auts I).length) (P : Pt I → Prop) :
    (∀ t, CCFinal t (Pt.aut j) → P t) ↔ ∀ m, P (Pt.fin j m) := by
  constructor
  · intro h m
    exact h _ (by simp [CCFinal, relMap_enc, encRel])
  · intro h t ht
    cases t <;> simp [CCFinal, relMap_enc, encRel] at ht
    subst ht
    exact h _

/-- The NFA read off an encoded NFA element is the NFA of the instance. -/
theorem autNFA_aut (k : ℕ) (j : Fin (auts I).length) :
    autNFA k (Pt.aut j) = (auts I)[j].toNFA k := by
  unfold autNFA Problem.NFAData.toNFA
  congr 1
  · funext p c
    ext q
    simp only [Set.mem_ofPred_eq]
    rw [exists_tr]
    simp only [num_tr]
    refine (exists_fin_getElem _
      (fun t : ℕ × ℕ × ℕ => t.1 = p ∧ t.2.1 = c.val ∧ t.2.2 = q)).trans ⟨?_, ?_⟩
    · rintro ⟨⟨t1, t2, t3⟩, ht, h1, h2, h3⟩
      simp only at h1 h2 h3
      subst h1 h2 h3
      exact ht
    · intro h
      exact ⟨_, h, rfl, rfl, rfl⟩
  · ext q
    simp only [Set.mem_ofPred_eq]
    rw [exists_ini]
    simp only [num_ini]
    refine (exists_fin_getElem _ (fun x => x = q)).trans ?_
    simp
  · ext q
    simp only [Set.mem_ofPred_eq]
    rw [exists_fin]
    simp only [num_fin]
    refine (exists_fin_getElem _ (fun x => x = q)).trans ?_
    simp

/-- An encoded NFA element is well formed exactly when the NFA of the instance is. -/
theorem autWF_aut (k : ℕ) (j : Fin (auts I).length) :
    AutWF k (Pt.aut j) ↔ (auts I)[j].WellFormed k := by
  unfold AutWF Problem.NFAData.WellFormed
  rw [forall_tr, forall_ini, forall_fin]
  simp only [num_tr, num_ini, num_fin, num_aut]
  exact and_congr (forall_fin_getElem _ (fun t : ℕ × ℕ × ℕ => t.1 < _ ∧ t.2.1 < k ∧ t.2.2 < _))
    (and_congr (forall_fin_getElem _ (fun x => x < _)) (forall_fin_getElem _ (fun x => x < _)))

/-- The index of the NFA for `K`. -/
def kIdx (I : Problem.Instance) : Fin (auts I).length := ⟨0, by simp [auts]⟩

/-- The index of the NFA for `L_{j+1}`. -/
def succIdx (I : Problem.Instance) (j : Fin I.Ls.length) : Fin (auts I).length :=
  ⟨j.1 + 1, by simp [auts]⟩

theorem auts_kIdx : (auts I)[kIdx I] = I.K := rfl

theorem auts_succIdx (j : Fin I.Ls.length) : (auts I)[succIdx I j] = I.Ls[j] := rfl

theorem aut_iff (x : Pt I) : CCAut x ↔ ∃ j, x = Pt.aut j := by
  cases x <;> simp [CCAut, relMap_enc, encRel]

theorem isK_aut (j : Fin (auts I).length) : CCIsK (Pt.aut j) ↔ j.val = 0 := by
  simp [CCIsK, relMap_enc, encRel]

theorem unique_K (a : Pt I) (ha : CCAut a) (hK : CCIsK a) : a = Pt.aut (kIdx I) := by
  obtain ⟨j, rfl⟩ := (aut_iff a).mp ha
  rw [isK_aut] at hK
  congr 1
  exact Fin.ext hK

/-- **Faithfulness of the encoding**: the encoded structure is a yes-instance exactly when the
instance is. -/
theorem holds_enc (k : ℕ) : Holds (Pt I) k ↔ Problem.IsYes k I := by
  rw [holds_iff k (Pt.aut (kIdx I)) ((aut_iff _).mpr ⟨_, rfl⟩) ((isK_aut _).mpr rfl) unique_K,
    isYes_iff, autNFA_aut, autWF_aut]
  refine semYes_congr k _ _ _ _ _ _
    (fun x A => ∃ j : Fin I.Ls.length, x.1 = Pt.aut (succIdx I j) ∧ A.1 = I.Ls[j])
    (fun x => ?_) (fun A => ?_) (fun x A hxA => ?_) (fun x A hxA => ?_)
  · rcases x with ⟨y, hy, hnK⟩
    obtain ⟨j, rfl⟩ := (aut_iff y).mp hy
    rw [isK_aut] at hnK
    have hj : j.val - 1 < I.Ls.length := by
      have := j.2
      simp only [auts, List.length_cons] at this
      omega
    refine ⟨⟨I.Ls[j.val - 1], List.getElem_mem _⟩, ⟨j.val - 1, hj⟩, ?_, rfl⟩
    show Pt.aut j = Pt.aut (succIdx I ⟨j.val - 1, hj⟩)
    congr 1
    ext
    simp only [succIdx]
    omega
  · obtain ⟨A, hA⟩ := A
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hA
    exact ⟨⟨Pt.aut (succIdx I ⟨i, hi⟩), (aut_iff _).mpr ⟨_, rfl⟩,
      by rw [isK_aut]; simp [succIdx]⟩, ⟨i, hi⟩, rfl, rfl⟩
  · obtain ⟨j, hx, hA⟩ := hxA
    rw [hx, hA, autNFA_aut, auts_succIdx]
    rfl
  · obtain ⟨j, hx, hA⟩ := hxA
    rw [hx, hA, autWF_aut, auts_succIdx]

/-! ### The encoded structure is well formed -/

@[simp] theorem fin_cons_two {α : Type*} (a b c : α) (f : Fin 0 → α) :
    (Fin.cons a (Fin.cons b (Fin.cons c f)) : Fin 3 → α) 2 = c := rfl

theorem enc_wfKinds : Pt I ⊨ wfKinds := by
  simp [wfKinds, Sentence.Realize, Formula.realize_iAlls, Fin.forall_fin_succ_pi]
  intro x
  cases x
  · simp [relMap_enc, encRel]
  · rename_i j m
    exact Or.inr (Or.inr (Or.inl ⟨fun _ => Pt.aut j, by simp [relMap_enc, encRel]⟩))
  · rename_i j m
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨fun _ => Pt.aut j, by simp [relMap_enc, encRel]⟩)))
  · rename_i j m
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨fun _ => Pt.aut j, by simp [relMap_enc, encRel]⟩)))
  · simp [relMap_enc, encRel]

theorem enc_wfDisjoint : Pt I ⊨ wfDisjoint := by
  simp [wfDisjoint, Sentence.Realize, Formula.realize_iAlls, Fin.forall_fin_succ_pi]
  intro x a b
  cases x <;> cases a <;> cases b <;> simp [relMap_enc, encRel]

theorem enc_wfOwner : Pt I ⊨ wfOwner := by
  simp [wfOwner, Sentence.Realize, Formula.realize_iAlls, Fin.forall_fin_succ_pi]
  intro x a b
  cases x <;> cases a <;> cases b <;> simp [relMap_enc, encRel] <;> omega

theorem enc_wfK : Pt I ⊨ wfK := by
  rw [realize_wfK]
  refine ⟨⟨Pt.aut (kIdx I), (isK_aut _).mpr rfl⟩, fun x y => ⟨fun h => ?_, fun ⟨hx, hy⟩ => ?_⟩⟩
  · cases x <;> simp_all [CCIsK, CCAut, relMap_enc, encRel]
  · rw [unique_K x (by cases x <;> simp_all [CCIsK, CCAut, relMap_enc, encRel]) hx,
      unique_K y (by cases y <;> simp_all [CCIsK, CCAut, relMap_enc, encRel]) hy]

theorem enc_wfOrder : Pt I ⊨ wfOrder := by
  simp [wfOrder, Sentence.Realize, Formula.realize_iAlls, Fin.forall_fin_succ_pi]
  intro x y z
  cases x <;> cases y <;> cases z <;> simp [relMap_enc, encRel] <;> omega

theorem enc_wfBits : Pt I ⊨ wfBits := by
  simp [wfBits, Sentence.Realize, Formula.realize_iAlls, Fin.forall_fin_succ_pi]
  intro x p
  cases x <;> cases p <;> simp [relMap_enc, encRel]
  rename_i j m i
  exact ⟨fun _ => ⟨fun _ => Pt.aut j, by simp⟩, fun _ => ⟨fun _ => Pt.aut j, by simp⟩⟩

theorem lmax_zero_or_mem (l : List ℕ) : lmax l = 0 ∨ lmax l ∈ l := by
  induction l with
  | nil => exact Or.inl rfl
  | cons x l ih =>
    simp only [lmax]
    rcases le_total (lmax l) x with h | h
    · rw [max_eq_left h]
      exact Or.inr List.mem_cons_self
    · rw [max_eq_right h]
      exact ih.imp_right (List.mem_cons_of_mem _)

theorem one_le_width : 1 ≤ width I :=
  (le_max_left _ _).trans (le_lmax (List.mem_map_of_mem (List.mem_flatMap.mpr
    ⟨I.K, List.mem_cons_self, numStates_mem _⟩)))

theorem testBit_top {n W : ℕ} (h1 : 2 ^ W ≤ n) (h2 : n < 2 ^ (W + 1)) : n.testBit W = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
  have : n / 2 ^ W = 1 := Nat.div_eq_of_lt_le (by simpa using h1) (by rw [pow_succ] at h2; omega)
  rw [this]

/-- When there are several bit positions, the largest one is set in some number. -/
theorem exists_top (hW : 2 ≤ width I) :
    ∃ x : Pt I, CCBit x (Pt.pos ⟨width I - 1, by omega⟩) ∨
      CCLbit x (Pt.pos ⟨width I - 1, by omega⟩) ∨ CCTbit x (Pt.pos ⟨width I - 1, by omega⟩) := by
  have hmem : width I ∈ ((auts I).flatMap nfaNums).map Problem.bitLength :=
    (lmax_zero_or_mem _).resolve_left (by unfold width at hW; omega)
  obtain ⟨n, hn, hbl⟩ := List.mem_map.mp hmem
  have hsize : Nat.size n = width I := by
    simp only [Problem.bitLength] at hbl
    omega
  have hbit : n.testBit (width I - 1) = true := by
    refine testBit_top (Nat.lt_size.mp (by omega)) ?_
    rw [show width I - 1 + 1 = Nat.size n by omega]
    exact Nat.lt_size_self n
  obtain ⟨A, hA, hnA⟩ := List.mem_flatMap.mp hn
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hA
  simp only [nfaNums, List.mem_cons, List.mem_append, List.mem_flatMap] at hnA
  rcases hnA with rfl | ((⟨t, ht, htn⟩ | hi) | hf)
  · exact ⟨Pt.aut ⟨j, hj⟩, Or.inl (by simpa [CCBit, relMap_enc, encRel] using hbit)⟩
  · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp ht
    simp only [List.not_mem_nil, or_false] at htn
    rcases htn with rfl | rfl | rfl
    · exact ⟨Pt.tr ⟨j, hj⟩ ⟨m, hm⟩, Or.inl (by simpa [CCBit, relMap_enc, encRel] using hbit)⟩
    · exact ⟨Pt.tr ⟨j, hj⟩ ⟨m, hm⟩,
        Or.inr (Or.inl (by simpa [CCLbit, relMap_enc, encRel] using hbit))⟩
    · exact ⟨Pt.tr ⟨j, hj⟩ ⟨m, hm⟩,
        Or.inr (Or.inr (by simpa [CCTbit, relMap_enc, encRel] using hbit))⟩
  · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hi
    exact ⟨Pt.ini ⟨j, hj⟩ ⟨m, hm⟩, Or.inl (by simpa [CCBit, relMap_enc, encRel] using hbit)⟩
  · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hf
    exact ⟨Pt.fin ⟨j, hj⟩ ⟨m, hm⟩, Or.inl (by simpa [CCBit, relMap_enc, encRel] using hbit)⟩

theorem enc_wfWidth : Pt I ⊨ wfWidth := by
  simp only [wfWidth, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_zero_pi]
  simp only [Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_imp,
    Formula.realize_sup, Formula.realize_inf, Formula.realize_equal, Formula.realize_iAlls,
    Formula.realize_iExs, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  simp
  refine ⟨⟨Pt.pos ⟨0, one_le_width⟩, by simp [relMap_enc, encRel]⟩, fun p hp hmax => ?_⟩
  cases p <;> simp [relMap_enc, encRel] at hp
  rename_i i
  by_cases hW : width I = 1
  · left
    intro q hq
    generalize q 0 = r at hq ⊢
    cases r <;> simp [relMap_enc, encRel] at hq ⊢
    ext
    omega
  · right
    have hi : i.val = width I - 1 := by
      have h := hmax (fun _ => Pt.pos ⟨width I - 1, by have := one_le_width (I := I); omega⟩)
        (by simp [relMap_enc, encRel])
      simp [relMap_enc, encRel, Fin.le_def] at h
      have := i.2
      omega
    obtain ⟨x, hx⟩ := exists_top (I := I) (by have := one_le_width (I := I); omega)
    have hpi : Pt.pos i = Pt.pos ⟨width I - 1, by omega⟩ := by
      congr 1
      exact Fin.ext hi
    rw [hpi]
    exact ⟨fun _ => x, hx⟩

end Encoded

/-! ## Size bounds -/

section Size

theorem sum_map_le_sum_map {α : Type*} (l : List α) (f g : α → ℕ) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem sum_map_le_mul {α : Type*} (l : List α) (f : α → ℕ) (c : ℕ) (h : ∀ x ∈ l, f x ≤ c) :
    (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := h x List.mem_cons_self
    have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    omega

theorem length_le_sum_map {α : Type*} (l : List α) (f : α → ℕ) (h : ∀ x ∈ l, 1 ≤ f x) :
    l.length ≤ (l.map f).sum := by
  have := sum_map_le_sum_map l (fun _ => 1) f h
  simpa using this

theorem lmax_le {l : List ℕ} {b : ℕ} (h : ∀ x ∈ l, x ≤ b) : lmax l ≤ b := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    exact max_le (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem one_le_bitLength (n : ℕ) : 1 ≤ Problem.bitLength n := le_max_left _ _

/-- The number of elements contributed by an NFA: itself and its entries. -/
def cnt (A : Problem.NFAData) : ℕ :=
  1 + A.transitions.length + A.initial.length + A.final.length

theorem cnt_le_size (A : Problem.NFAData) : cnt A ≤ A.size := by
  have h1 := length_le_sum_map A.transitions
    (fun t => Problem.bitLength t.1 + Problem.bitLength t.2.1 + Problem.bitLength t.2.2)
    (fun t _ => by have := one_le_bitLength t.1; omega)
  have h2 := length_le_sum_map A.initial Problem.bitLength (fun x _ => one_le_bitLength x)
  have h3 := length_le_sum_map A.final Problem.bitLength (fun x _ => one_le_bitLength x)
  unfold cnt Problem.NFAData.size
  omega

theorem bitLength_le_size (A : Problem.NFAData) {n : ℕ} (hn : n ∈ nfaNums A) :
    Problem.bitLength n ≤ A.size := by
  unfold Problem.NFAData.size
  simp only [nfaNums, List.mem_cons, List.mem_append, List.mem_flatMap] at hn
  rcases hn with rfl | ((⟨t, ht, htn⟩ | hi) | hf)
  · omega
  · have h := List.le_sum_of_mem (List.mem_map_of_mem
      (f := fun t : ℕ × ℕ × ℕ =>
        Problem.bitLength t.1 + Problem.bitLength t.2.1 + Problem.bitLength t.2.2) ht)
    simp only [List.not_mem_nil, or_false] at htn
    rcases htn with rfl | rfl | rfl <;> omega
  · have h := List.le_sum_of_mem (List.mem_map_of_mem (f := Problem.bitLength) hi)
    omega
  · have h := List.le_sum_of_mem (List.mem_map_of_mem (f := Problem.bitLength) hf)
    omega

theorem size_eq (I : Problem.Instance) :
    Problem.size I = 1 + ((auts I).map Problem.NFAData.size).sum := by
  simp [Problem.size, auts]
  omega

theorem size_le_of_mem {I : Problem.Instance} {A : Problem.NFAData} (hA : A ∈ auts I) :
    A.size ≤ Problem.size I := by
  rw [size_eq]
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := Problem.NFAData.size) hA)
  omega

theorem width_le_size (I : Problem.Instance) : width I ≤ Problem.size I := by
  refine lmax_le fun x hx => ?_
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
  obtain ⟨A, hA, hnA⟩ := List.mem_flatMap.mp hn
  exact (bitLength_le_size A hnA).trans (size_le_of_mem hA)

theorem bitLength_le_width {I : Problem.Instance} {A : Problem.NFAData} (hA : A ∈ auts I)
    {n : ℕ} (hn : n ∈ nfaNums A) : Problem.bitLength n ≤ width I :=
  le_lmax (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨A, hA, hn⟩))

theorem size_le_cnt_mul {I : Problem.Instance} {A : Problem.NFAData} (hA : A ∈ auts I) :
    A.size ≤ cnt A * (3 * width I + 1) := by
  have hns := bitLength_le_width hA (numStates_mem A)
  have h1 := sum_map_le_mul A.transitions
    (fun t => Problem.bitLength t.1 + Problem.bitLength t.2.1 + Problem.bitLength t.2.2)
    (3 * width I) (fun t ht => by
      have h := trans_mem ht
      have := bitLength_le_width hA h.1
      have := bitLength_le_width hA h.2.1
      have := bitLength_le_width hA h.2.2
      omega)
  have h2 := sum_map_le_mul A.initial Problem.bitLength (width I)
    (fun x hx => bitLength_le_width hA (initial_mem hx))
  have h3 := sum_map_le_mul A.final Problem.bitLength (width I)
    (fun x hx => bitLength_le_width hA (final_mem hx))
  unfold Problem.NFAData.size cnt
  nlinarith

theorem card_pt (I : Problem.Instance) :
    Nat.card (Pt I) = ((auts I).map cnt).sum + width I := by
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (ptEquiv I)]
  simp only [PtSum, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
  have e1 := Fin.sum_univ_fun_getElem (auts I) (fun A => A.transitions.length)
  have e2 := Fin.sum_univ_fun_getElem (auts I) (fun A => A.initial.length)
  have e3 := Fin.sum_univ_fun_getElem (auts I) (fun A => A.final.length)
  simp only [Fin.getElem_fin] at e1 e2 e3 ⊢
  rw [e1, e2, e3]
  have : ((auts I).map cnt).sum = (auts I).length + ((auts I).map fun A => A.transitions.length).sum
      + ((auts I).map fun A => A.initial.length).sum + ((auts I).map fun A => A.final.length).sum := by
    unfold cnt
    induction (auts I) with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      omega
  omega

theorem card_le_size (I : Problem.Instance) : Nat.card (Pt I) ≤ 2 * (Problem.size I + 1) := by
  rw [card_pt]
  have h1 := sum_map_le_sum_map (auts I) cnt Problem.NFAData.size (fun A _ => cnt_le_size A)
  have h2 := width_le_size I
  have h3 := size_eq I
  omega

theorem size_le_card (I : Problem.Instance) :
    Problem.size I ≤ 4 * (Nat.card (Pt I) + 1) ^ 2 := by
  rw [card_pt, size_eq]
  have h1 := sum_map_le_sum_map (auts I) Problem.NFAData.size
    (fun A => cnt A * (3 * width I + 1)) (fun A hA => size_le_cnt_mul hA)
  rw [List.sum_map_mul_right] at h1
  generalize ((auts I).map cnt).sum = S at h1 ⊢
  generalize ((auts I).map Problem.NFAData.size).sum = T at h1 ⊢
  generalize width I = W at h1 ⊢
  have h2 : S * (3 * W + 1) + 1 ≤ 4 * (S + W + 1) ^ 2 := by
    have : S * (3 * W + 1) + 1 ≤ 4 * ((S + W + 1) * (S + W + 1)) := by nlinarith
    simpa [sq] using this
  omega

end Size

/-! ## The encoding, bundled -/

/-- The encoding of the instances, for the alphabet with `q` letters (see the module
docstring and `Spec.NOTES.md`). -/
def encoding (q : Problem.Param) : Encoding (L q) Problem.Instance where
  size := Problem.size
  Univ := Pt
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R => encRel I R
  card_le := Encoding.linear_bound (c := 2) fun I => card_le_size I
  le_card := ⟨4, 2, size_le_card⟩

theorem encoding_size (q : Problem.Param) : (encoding q).size = Problem.size := rfl

/-- The encoding is faithful: an instance is a yes-instance exactly when its encoding is
well formed and a yes-instance of `problem q`. -/
theorem faithful (q : Problem.Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := by
  intro I
  let : Language.crpqCont.Structure (Pt I) := encStr I
  have hwf : Pt I ⊨ wfSentence q := by
    simp only [wfSentence, Sentence.Realize, Formula.realize_inf]
    exact ⟨enc_wfKinds, enc_wfDisjoint, enc_wfOwner, enc_wfK, enc_wfOrder, enc_wfBits,
      enc_wfWidth⟩
  exact (holds_enc q).symm.trans ⟨fun h => ⟨hwf, h⟩, fun h => h.2⟩

/-! ## The decoding -/

section Decoder

variable (S : FinPresentation Language.crpqCont)

/-- The rank of a bit position of a presented structure, as a computation: the number of
positions strictly below it. -/
def rankB (p : Fin S.card) : ℕ :=
  (Finset.univ.filter fun r => S.relBool ccPos ![r] = true ∧ S.relBool ccLe ![r, p] = true ∧
    r ≠ p).card

/-- The number carried by `x` through the bit relation `R` in a presented structure, as a
computation. -/
def numB (R : Language.crpqCont.Relations 2) (x : Fin S.card) : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p => S.relBool ccPos ![p] = true ∧ S.relBool R ![x, p] = true),
    2 ^ rankB S p

/-- The elements of a presented structure satisfying a computed unary test, in increasing
order. -/
def elems (f : Fin S.card → Bool) : List (Fin S.card) := (List.finRange S.card).filter f

/-- The NFA read off the element `a` of a presented structure: its number of states, and the
transitions, initial states and final states of its entries, the entries in increasing
order. -/
def decNFA (a : Fin S.card) : Problem.NFAData where
  numStates := numB S ccBit a
  transitions := (elems S fun t => S.relBool ccTrans ![t, a]).map
    fun t => (numB S ccBit t, numB S ccLbit t, numB S ccTbit t)
  initial := (elems S fun e => S.relBool ccInit ![e, a]).map (numB S ccBit)
  final := (elems S fun e => S.relBool ccFinal ![e, a]).map (numB S ccBit)

/-- The NFA elements of a presented structure, in increasing order. -/
def autElems : List (Fin S.card) := elems S fun a => S.relBool ccAut ![a]

/-- The decoder: when exactly one NFA element is marked `isK`, its NFA is the NFA for `K`, and
the NFAs of the other NFA elements, in increasing order, are those for `L_1, …, L_p`;
otherwise `none`. -/
def decode : Option Problem.Instance :=
  match (autElems S).filter (fun a => S.relBool ccIsK ![a]) with
  | [a₀] => some ⟨decNFA S a₀,
      ((autElems S).filter fun a => !S.relBool ccIsK ![a]).map (decNFA S)⟩
  | _ => none

variable {S}

theorem mem_elems {f : Fin S.card → Bool} {a : Fin S.card} : a ∈ elems S f ↔ f a = true := by
  simp [elems]

theorem numB_eq (R : Language.crpqCont.Relations 2) (x : Fin S.card) :
    numB S R x = num (fun a b : Fin S.card => RelMap R ![a, b]) x := by
  classical
  unfold numB num binNum
  rw [show {p : Fin S.card | CCPos p ∧ RelMap R ![x, p]} =
      ↑(Finset.univ.filter fun p => S.relBool ccPos ![p] = true ∧ S.relBool R ![x, p] = true) by
    ext p
    simp [CCPos], finsum_mem_coe_finset]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold rankB bitRank
  rw [show {r : Fin S.card | CCPos r ∧ CCLe r p ∧ r ≠ p} =
      ↑(Finset.univ.filter fun r => S.relBool ccPos ![r] = true ∧ S.relBool ccLe ![r, p] = true ∧
        r ≠ p) by
    ext r
    simp [CCPos, CCLe], Set.ncard_coe_finset]

theorem decNFA_toNFA (k : ℕ) (a : Fin S.card) : (decNFA S a).toNFA k = autNFA k a := by
  unfold autNFA Problem.NFAData.toNFA decNFA
  congr 1
  · funext p c
    ext r
    simp only [Set.mem_ofPred_eq, List.mem_map, mem_elems, numB_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨t, ht, h1, h2, h3⟩
      exact ⟨t, ht, h1, h2, h3⟩
    · rintro ⟨t, ht, h1, h2, h3⟩
      exact ⟨t, ht, h1, h2, h3⟩
  · ext r
    simp only [Set.mem_ofPred_eq, List.mem_map, mem_elems, numB_eq]
    rfl
  · ext r
    simp only [Set.mem_ofPred_eq, List.mem_map, mem_elems, numB_eq]
    rfl

theorem decNFA_lang (k : ℕ) (a : Fin S.card) : (decNFA S a).lang k = (autNFA k a).accepts := by
  unfold Problem.NFAData.lang
  rw [decNFA_toNFA]

theorem decNFA_wf (k : ℕ) (a : Fin S.card) : (decNFA S a).WellFormed k ↔ AutWF k a := by
  unfold Problem.NFAData.WellFormed AutWF decNFA
  simp only [List.forall_mem_map, mem_elems, numB_eq]
  rfl

theorem decode_sound (k : ℕ) (I : Problem.Instance) (hI : I ∈ decode S) :
    Problem.IsYes k I ↔ Holds (Fin S.card) k := by
  unfold decode at hI
  split at hI
  · next a₀ hK =>
    rw [Option.mem_def, Option.some.injEq] at hI
    subst hI
    have ha₀ : a₀ ∈ (autElems S).filter (fun a => S.relBool ccIsK ![a]) := by
      rw [hK]
      exact List.mem_singleton_self _
    simp only [List.mem_filter, autElems, mem_elems] at ha₀
    have hu : ∀ a : Fin S.card, CCAut a → CCIsK a → a = a₀ := by
      intro a ha hka
      have : a ∈ (autElems S).filter (fun a => S.relBool ccIsK ![a]) := by
        simp only [List.mem_filter, autElems, mem_elems]
        exact ⟨ha, hka⟩
      rw [hK] at this
      exact List.mem_singleton.mp this
    rw [isYes_iff, holds_iff k a₀ ha₀.1 ha₀.2 hu]
    simp only [decNFA_lang]
    rw [decNFA_wf]
    refine semYes_congr k _ _ _ _ _ _ (fun A x => A.1 = decNFA S x.1)
      (fun A => ?_) (fun x => ?_) (fun A x hAx => ?_) (fun A x hAx => ?_)
    · obtain ⟨A, hA⟩ := A
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hA
      simp only [List.mem_filter, autElems, mem_elems, Bool.not_eq_true'] at ha
      exact ⟨⟨a, ha.1, fun h => by simp_all [CCIsK]⟩, rfl⟩
    · refine ⟨⟨decNFA S x.1, List.mem_map_of_mem ?_⟩, rfl⟩
      simp only [List.mem_filter, autElems, mem_elems, Bool.not_eq_true']
      exact ⟨x.2.1, by simpa [CCIsK] using x.2.2⟩
    · rw [hAx, decNFA_lang]
    · rw [hAx, decNFA_wf]
  · simp at hI

theorem list_eq_singleton {α : Type*} {l : List α} {x : α} (hnd : l.Nodup) (hx : x ∈ l)
    (h : ∀ y ∈ l, y = x) : l = [x] := by
  cases l with
  | nil => simp at hx
  | cons y l =>
    have hy := h y List.mem_cons_self
    subst hy
    cases l with
    | nil => rfl
    | cons z l =>
      have hz := h z (List.mem_cons_of_mem _ List.mem_cons_self)
      subst hz
      simp at hnd

theorem decode_total (q : Problem.Param) (_hpos : 0 < S.card)
    (hW : wellFormed q (Fin S.card)) : (decode S).isSome := by
  have hK : Fin S.card ⊨ wfK := by
    have h := hW
    simp only [wellFormed, DecisionProblem.ofSentence_holds, wfSentence, Sentence.Realize,
      Formula.realize_inf] at h
    exact h.2.2.2.1
  obtain ⟨⟨x, hx⟩, hrest⟩ := realize_wfK.mp hK
  have heq : (autElems S).filter (fun a => S.relBool ccIsK ![a]) = [x] := by
    refine list_eq_singleton ((List.nodup_finRange _).filter _ |>.filter _) ?_ ?_
    · simp only [List.mem_filter, autElems, mem_elems]
      exact ⟨(hrest x x).1 hx, hx⟩
    · intro y hy
      simp only [List.mem_filter, autElems, mem_elems] at hy
      exact (hrest y x).2 ⟨hy.2, hx⟩
  unfold decode
  rw [heq]
  rfl

end Decoder

/-- The computable decoding of well-formed structures into instances. -/
def decoding (q : Problem.Param) :
    Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec := decode
  sound := fun _ I hI => decode_sound q I hI
  total := fun _ hpos hW => decode_total q hpos hW

/-! ## A worked instance -/

section Example

/-- The elements of the encoding of an instance, listed: the NFAs, then the transition
entries, the initial entries, the final entries, and the bit positions. -/
def ptList (I : Problem.Instance) : List (Pt I) :=
  (List.finRange (auts I).length).map Pt.aut ++
  (List.finRange (auts I).length).flatMap (fun j => (List.finRange _).map (Pt.tr j)) ++
  (List.finRange (auts I).length).flatMap (fun j => (List.finRange _).map (Pt.ini j)) ++
  (List.finRange (auts I).length).flatMap (fun j => (List.finRange _).map (Pt.fin j)) ++
  (List.finRange (width I)).map Pt.pos

/-- The encoding of an instance, presented concretely along `ptList`. -/
def present (I : Problem.Instance) : FinPresentation Language.crpqCont where
  card := (ptList I).length
  relBool := fun R x => encRel I R (fun i => (ptList I).get (x i))

/-- A small instance: `K` and `L_1` over the letters `0, 1`, and `L_2` with five states. -/
def exampleInstance : Problem.Instance :=
  ⟨⟨2, [(0, 0, 1)], [0], [1]⟩,
    [⟨3, [(0, 0, 1), (1, 1, 2)], [0], [1, 2]⟩, ⟨5, [(4, 0, 4)], [4], [4]⟩]⟩

#guard Fintype.card (Pt exampleInstance) = 17
#guard width exampleInstance = 3
#guard (ptList exampleInstance).length = Fintype.card (Pt exampleInstance)
#guard decode (present exampleInstance) = some exampleInstance

end Example

end Spec

/-- **Proposition 6.1**: for some alphabet, the containment problem
`x –K→ y ⫅? ⋀_{j ∈ ⟦1,p⟧} x –L_j→ y`, restricted by conditions (1) and (2), is
ExpSpace-hard, on well-formed structures. -/
def MainStatement : Prop :=
  ∃ q, DescriptiveComplexity.EXPSPACE.Hard (Spec.wellFormed q ⊓ Spec.problem q)
