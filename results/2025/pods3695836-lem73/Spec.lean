import Problem
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Numbers.BinEnum
import DescriptiveComplexity.Hierarchy

/-!
# Lemma 7.3 (Amezian El Khalfioui & Wijsen) as a problem on finite structures

The concrete problem is `Problem.IsYes q` on `Problem.Instance`: given a database
instance over `S₁, S₂, T` and a multiset `X` of numbers, is `⟦GLB-CQA(g())⟧_db` a number
that is at most `F_AGG(X)`, for `g() := AGG(r) ← S₁(x, c₁), S₂(y, c₂), T(x, y, r)`?

This file gives the vocabulary `Spec.L q`, the problem `Spec.problem q` on finite
structures, the well-formedness sentence `Spec.wfSentence q`, the encoding
`Spec.encoding q` of concrete instances (with `Spec.encoding_size q` and
`Spec.faithful q`) and the decoding `Spec.decoding q`, and states the result as
`MainStatement`.

## The encoding

Every number is written in binary, over a block of *bit positions* linearly ordered by
`le`: the place value of a position is two to the number of positions below it
(`DescriptiveComplexity.binNum`). The universe of an encoded instance has

* one element per `S₁`-fact, marked by `s1`, and one per `S₂`-fact, marked by `s2`;
* one element per `T`-fact, marked by `t`;
* one element per entry of the list giving the multiset `X`, marked by `bnd` (an
  element of `X` with multiplicity `k` gives `k` elements);
* `size + 1` bit positions, marked by `pos`, ordered by `le`.

A fact element carries the binary digits of its first component in `fst` and of its
second component in `snd` (for a `T`-fact, of `x` and of `y`). A `T`-fact element or an
`X` element carries a rational `±n/d`: the binary digits of `n` in `num`, those of `d`
in `den`, and the sign in `neg`.
-/

open FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSimpArgs false

namespace Spec

/-- The relational vocabulary of the encoded instances. -/
fo_language glb with gc where
  /-- `pos p`: `p` is a bit position. -/
  pos : 1
  /-- `le p p'`: the order of the bit positions. -/
  le : 2
  /-- `s1 f`: `f` is an `S₁`-fact. -/
  s1 : 1
  /-- `s2 f`: `f` is an `S₂`-fact. -/
  s2 : 1
  /-- `t f`: `f` is a `T`-fact. -/
  t : 1
  /-- `bnd f`: `f` is an element of the multiset `X` of the bound `F_AGG(X)`. -/
  bnd : 1
  /-- `fst f p`: the bit at position `p` of the first component of the fact `f` is `1`. -/
  fst : 2
  /-- `snd f p`: the bit at position `p` of the second component of the fact `f` is `1`. -/
  snd : 2
  /-- `num f p`: the bit at position `p` of the absolute value of the numerator of the
  rational carried by `f` is `1`. -/
  num : 2
  /-- `den f p`: the bit at position `p` of the denominator of the rational carried by `f`
  is `1`. -/
  den : 2
  /-- `neg f`: the rational carried by `f` is negative. -/
  neg : 1

/-- The vocabulary of the problem for the fixed part `q` (the same for every `q`). -/
abbrev L (_q : Problem.Param) : Language := Spec.glb

instance (q : Problem.Param) : (L q).IsRelational :=
  inferInstanceAs (Spec.glb.IsRelational)

/-! ### Reading a structure -/

section Read

variable {A : Type} [Spec.glb.Structure A]

/-- `p` is a bit position. -/
def Pos (p : A) : Prop := RelMap gcPos ![p]

/-- The order of the bit positions. -/
def Le (p p' : A) : Prop := RelMap gcLe ![p, p']

/-- `f` is an `S₁`-fact. -/
def IsS1 (f : A) : Prop := RelMap gcS1 ![f]

/-- `f` is an `S₂`-fact. -/
def IsS2 (f : A) : Prop := RelMap gcS2 ![f]

/-- `f` is a `T`-fact. -/
def IsT (f : A) : Prop := RelMap gcT ![f]

/-- `f` is an element of the multiset `X`. -/
def IsBnd (f : A) : Prop := RelMap gcBnd ![f]

/-- The rational carried by `f` is negative. -/
def Neg (f : A) : Prop := RelMap gcNeg ![f]

/-- The bit `R f p` at position `p`, for a binary symbol `R`. -/
def Bit (R : Spec.glb.Relations 2) (f p : A) : Prop := RelMap R ![f, p]

/-- The natural number written in binary by the bits `R f ·` over the bit positions. -/
noncomputable def binRead (R : Spec.glb.Relations 2) (f : A) : ℕ :=
  binNum (Le (A := A)) Pos (Bit R f)

/-- The first component of the fact `f`. -/
noncomputable def fstVal (f : A) : ℕ := binRead gcFst f

/-- The second component of the fact `f`. -/
noncomputable def sndVal (f : A) : ℕ := binRead gcSnd f

open Classical in
/-- The rational `±n/d` carried by `f`: `n` written by `num`, `d` by `den`, the sign by
`neg`. -/
noncomputable def ratVal (f : A) : ℚ :=
  (if Neg f then -(binRead gcNum f : ℚ) else (binRead gcNum f : ℚ)) / (binRead gcDen f : ℚ)

end Read

/-- The structure `A` represents the concrete instance `I`: the `S₁`-facts of `I` are the
pairs of components of the `s1` elements, its `S₂`-facts those of the `s2` elements, its
`T`-facts the triples (components, rational) of the `t` elements, and every rational `r`
occurs in the list of `X` as many times as there are `bnd` elements carrying `r`. -/
def Represents (A : Type) [Spec.glb.Structure A] (I : Problem.Instance) : Prop :=
  (∀ a b : ℕ, (a, b) ∈ I.s₁ ↔ ∃ f : A, IsS1 f ∧ fstVal f = a ∧ sndVal f = b) ∧
  (∀ a b : ℕ, (a, b) ∈ I.s₂ ↔ ∃ f : A, IsS2 f ∧ fstVal f = a ∧ sndVal f = b) ∧
  (∀ (a b : ℕ) (r : ℚ), (a, b, r) ∈ I.t ↔
    ∃ f : A, IsT f ∧ fstVal f = a ∧ sndVal f = b ∧ ratVal f = r) ∧
  (∀ r : ℚ, I.bound.count r = Nat.card {f : A // IsBnd f ∧ ratVal f = r})

/-- The problem on structures: the structure is finite and represents a concrete
yes-instance. -/
def Holds (q : Problem.Param) (A : Type) [Spec.glb.Structure A] : Prop :=
  Finite A ∧ ∃ I : Problem.Instance, Represents A I ∧ Problem.IsYes q I

/-! ### Isomorphism invariance -/

section Iso

variable {A B : Type} [Spec.glb.Structure A] [Spec.glb.Structure B] (e : A ≃[Spec.glb] B)
include e

theorem binRead_equiv (R : Spec.glb.Relations 2) (f : A) :
    binRead R (e f) = binRead R f :=
  (binNum_equiv e.toEquiv (fun a b => relMap_equiv₂ e gcLe a b)
    (fun a => relMap_equiv₁ e gcPos a) (fun p => relMap_equiv₂ e R f p)).symm

theorem fstVal_equiv (f : A) : fstVal (e f) = fstVal f := binRead_equiv e _ f

theorem sndVal_equiv (f : A) : sndVal (e f) = sndVal f := binRead_equiv e _ f

theorem ratVal_equiv (f : A) : ratVal (e f) = ratVal f := by
  have h : Neg (e f) ↔ Neg f := (relMap_equiv₁ e gcNeg f).symm
  classical
  simp only [ratVal, binRead_equiv e]
  by_cases hn : Neg f
  · rw [ite_eq_left (h.mpr hn), ite_eq_left hn]
  · rw [ite_eq_right (fun h' => hn (h.mp h')), ite_eq_right hn]

theorem represents_of_equiv {I : Problem.Instance} (h : Represents A I) : Represents B I := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hS1 : ∀ f : A, IsS1 (e f) ↔ IsS1 f := fun f => (relMap_equiv₁ e gcS1 f).symm
  have hS2 : ∀ f : A, IsS2 (e f) ↔ IsS2 f := fun f => (relMap_equiv₁ e gcS2 f).symm
  have hT : ∀ f : A, IsT (e f) ↔ IsT f := fun f => (relMap_equiv₁ e gcT f).symm
  have hB : ∀ f : A, IsBnd (e f) ↔ IsBnd f := fun f => (relMap_equiv₁ e gcBnd f).symm
  refine ⟨fun a b => (h1 a b).trans ⟨?_, ?_⟩, fun a b => (h2 a b).trans ⟨?_, ?_⟩,
    fun a b r => (h3 a b r).trans ⟨?_, ?_⟩, fun r => (h4 r).trans ?_⟩
  · rintro ⟨f, hf, ha, hb⟩
    exact ⟨e f, (hS1 f).mpr hf, (fstVal_equiv e f).trans ha, (sndVal_equiv e f).trans hb⟩
  · rintro ⟨g, hg, ha, hb⟩
    refine ⟨e.symm g, ?_, ?_, ?_⟩
    · rw [← hS1, e.apply_symm_apply]; exact hg
    · rw [← fstVal_equiv e, e.apply_symm_apply]; exact ha
    · rw [← sndVal_equiv e, e.apply_symm_apply]; exact hb
  · rintro ⟨f, hf, ha, hb⟩
    exact ⟨e f, (hS2 f).mpr hf, (fstVal_equiv e f).trans ha, (sndVal_equiv e f).trans hb⟩
  · rintro ⟨g, hg, ha, hb⟩
    refine ⟨e.symm g, ?_, ?_, ?_⟩
    · rw [← hS2, e.apply_symm_apply]; exact hg
    · rw [← fstVal_equiv e, e.apply_symm_apply]; exact ha
    · rw [← sndVal_equiv e, e.apply_symm_apply]; exact hb
  · rintro ⟨f, hf, ha, hb, hr⟩
    exact ⟨e f, (hT f).mpr hf, (fstVal_equiv e f).trans ha, (sndVal_equiv e f).trans hb,
      (ratVal_equiv e f).trans hr⟩
  · rintro ⟨g, hg, ha, hb, hr⟩
    refine ⟨e.symm g, ?_, ?_, ?_, ?_⟩
    · rw [← hT, e.apply_symm_apply]; exact hg
    · rw [← fstVal_equiv e, e.apply_symm_apply]; exact ha
    · rw [← sndVal_equiv e, e.apply_symm_apply]; exact hb
    · rw [← ratVal_equiv e, e.apply_symm_apply]; exact hr
  · exact Nat.card_congr (e.toEquiv.subtypeEquiv fun f => by
      change _ ↔ IsBnd (e f) ∧ ratVal (e f) = r
      rw [hB, ratVal_equiv e])

theorem holds_of_equiv (q : Problem.Param) (h : Holds q A) : Holds q B := by
  obtain ⟨hfin, I, hI, hy⟩ := h
  exact ⟨e.toEquiv.finite_iff.mp hfin, I, represents_of_equiv e hI, hy⟩

end Iso

/-- The problem on finite structures, for the fixed part `q`: the structure represents
an instance (`Represents`) whose answer is yes (`Problem.IsYes q`). -/
def problem (q : Problem.Param) : DecisionProblem (L q) where
  Holds := fun A _ => Holds q A
  iso_invariant := fun e => ⟨holds_of_equiv e q, holds_of_equiv e.symm q⟩

/-! ### The represented instance is unique up to the order of the list of `X` -/

theorem isYes_congr (q : Problem.Param) {I J : Problem.Instance} (h1 : I.s₁ = J.s₁)
    (h2 : I.s₂ = J.s₂) (h3 : I.t = J.t) (hb : I.bound.Perm J.bound) :
    Problem.IsYes q I → Problem.IsYes q J := by
  obtain ⟨s1, s2, t, b⟩ := I
  obtain ⟨s1', s2', t', b'⟩ := J
  dsimp only at h1 h2 h3 hb
  subst h1 h2 h3
  have hm : Problem.Instance.boundMultiset ⟨s1, s2, t, b⟩ =
      Problem.Instance.boundMultiset ⟨s1, s2, t, b'⟩ :=
    Multiset.coe_eq_coe.mpr (hb.map _)
  rintro ⟨ht, hb0, v, hv, hle⟩
  exact ⟨ht, fun x hx => hb0 x (hb.mem_iff.mpr hx), v, hv, hm ▸ hle⟩

theorem represents_unique {A : Type} [Spec.glb.Structure A] {I J : Problem.Instance}
    (hI : Represents A I) (hJ : Represents A J) :
    I.s₁ = J.s₁ ∧ I.s₂ = J.s₂ ∧ I.t = J.t ∧ I.bound.Perm J.bound := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨a, b⟩
    exact (hI.1 a b).trans (hJ.1 a b).symm
  · ext ⟨a, b⟩
    exact (hI.2.1 a b).trans (hJ.2.1 a b).symm
  · ext ⟨a, b, r⟩
    exact (hI.2.2.1 a b r).trans (hJ.2.2.1 a b r).symm
  · exact List.perm_iff_count.mpr fun r => (hI.2.2.2 r).trans (hJ.2.2.2 r).symm

/-- On a finite structure representing `I`, the problem is the concrete question on `I`. -/
theorem isYes_iff_holds (q : Problem.Param) {A : Type} [Spec.glb.Structure A] [Finite A]
    {I : Problem.Instance} (hI : Represents A I) : Problem.IsYes q I ↔ Holds q A := by
  refine ⟨fun h => ⟨inferInstance, I, hI, h⟩, ?_⟩
  rintro ⟨-, J, hJ, hy⟩
  obtain ⟨h1, h2, h3, h4⟩ := represents_unique hJ hI
  exact isYes_congr q h1 h2 h3 h4 hy

/-! ### The encoder -/

/-- The universe of the encoding of `I`: its `S₁`-facts, its `S₂`-facts, its `T`-facts,
the indices of the list of `X`, and `size I + 1` bit positions. -/
abbrev Univ (I : Problem.Instance) : Type :=
  I.s₁ ⊕ I.s₂ ⊕ I.t ⊕ Fin I.bound.length ⊕ Fin (Problem.size I + 1)

/-- Decidable equality on the universe of an encoded instance. -/
instance (I : Problem.Instance) : DecidableEq (Univ I) :=
  have : DecidableEq (I.t ⊕ Fin I.bound.length ⊕ Fin (Problem.size I + 1)) := inferInstance
  inferInstanceAs (DecidableEq (I.s₁ ⊕ I.s₂ ⊕ I.t ⊕ Fin I.bound.length ⊕
    Fin (Problem.size I + 1)))

namespace Enc

variable (I : Problem.Instance)

/-- The first component of the fact carried by an element (`0` for the other elements). -/
def fstNat : Univ I → ℕ
  | .inl e => e.1.1
  | .inr (.inl e) => e.1.1
  | .inr (.inr (.inl e)) => e.1.1
  | _ => 0

/-- The second component of the fact carried by an element (`0` for the other elements). -/
def sndNat : Univ I → ℕ
  | .inl e => e.1.2
  | .inr (.inl e) => e.1.2
  | .inr (.inr (.inl e)) => e.1.2.1
  | _ => 0

/-- Whether an element carries a rational: a `T`-fact or an element of `X`. -/
def hasRat : Univ I → Bool
  | .inr (.inr (.inl _)) => true
  | .inr (.inr (.inr (.inl _))) => true
  | _ => false

/-- The rational carried by an element: the value of a `T`-fact, or the entry of the list
of `X` (`0` for the other elements). -/
def ratOf : Univ I → ℚ
  | .inr (.inr (.inl e)) => e.1.2.2
  | .inr (.inr (.inr (.inl i))) => I.bound.get i
  | _ => 0

/-- The denominator written for an element: that of its rational if it carries one, and
`0` (no bit set) otherwise. -/
def denNat (x : Univ I) : ℕ := if hasRat I x then (ratOf I x).den else 0

/-- The index of a bit position. -/
def posIdx : Univ I → Option (Fin (Problem.size I + 1))
  | .inr (.inr (.inr (.inr p))) => some p
  | _ => none

/-- The kind of an element: `0` for `S₁`-facts, `1` for `S₂`-facts, `2` for `T`-facts,
`3` for elements of `X`, `4` for bit positions. -/
def kind : Univ I → Fin 5
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr (.inl _))) => 3
  | .inr (.inr (.inr (.inr _))) => 4

/-- The bit of `n` at the bit position `p` (`false` if `p` is not a bit position). -/
def bitAt (n : ℕ) (p : Univ I) : Bool :=
  match posIdx I p with
  | some k => n.testBit k
  | none => false

/-- The relations of the encoding of `I`. -/
def relBool : ∀ {n}, Spec.glb.Relations n → (Fin n → Univ I) → Bool
  | _, .pos, x => (posIdx I (x 0)).isSome
  | _, .le, x =>
    match posIdx I (x 0), posIdx I (x 1) with
    | some p, some p' => decide (p ≤ p')
    | _, _ => false
  | _, .s1, x => decide (kind I (x 0) = 0)
  | _, .s2, x => decide (kind I (x 0) = 1)
  | _, .t, x => decide (kind I (x 0) = 2)
  | _, .bnd, x => decide (kind I (x 0) = 3)
  | _, .fst, x => bitAt I (fstNat I (x 0)) (x 1)
  | _, .snd, x => bitAt I (sndNat I (x 0)) (x 1)
  | _, .num, x => bitAt I (ratOf I (x 0)).num.natAbs (x 1)
  | _, .den, x => bitAt I (denNat I (x 0)) (x 1)
  | _, .neg, x => decide (ratOf I (x 0) < 0)

theorem natBits_pos (n : ℕ) : 1 ≤ Problem.natBits n := by
  unfold Problem.natBits; omega

theorem ratBits_pos (r : ℚ) : 1 ≤ Problem.ratBits r := by
  unfold Problem.ratBits; omega

theorem card_univ :
    Nat.card (Univ I) = I.s₁.card + I.s₂.card + I.t.card + I.bound.length +
      (Problem.size I + 1) := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
  omega

theorem card_le_size : I.s₁.card + I.s₂.card + I.t.card + I.bound.length ≤ Problem.size I := by
  have h1 := Finset.card_nsmul_le_sum I.s₁ (fun f => Problem.natBits f.1 + Problem.natBits f.2) 1
    (fun f _ => le_add_right (natBits_pos _))
  have h2 := Finset.card_nsmul_le_sum I.s₂ (fun f => Problem.natBits f.1 + Problem.natBits f.2) 1
    (fun f _ => le_add_right (natBits_pos _))
  have h3 := Finset.card_nsmul_le_sum I.t
    (fun f => Problem.natBits f.1 + Problem.natBits f.2.1 + Problem.ratBits f.2.2) 1
    (fun f _ => le_add_left (ratBits_pos _))
  have h4 := List.length_le_sum_of_one_le (I.bound.map Problem.ratBits)
    (fun x hx => by
      obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx
      exact ratBits_pos r)
  rw [List.length_map] at h4
  simp only [smul_eq_mul, mul_one] at h1 h2 h3
  unfold Problem.size
  omega

end Enc

/-- The encoding of concrete instances (independent of the fixed part). -/
def enc : Encoding Spec.glb Problem.Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R => Enc.relBool I R
  card_le := Encoding.linear_bound (c := 2) fun I => by
    have := Enc.card_le_size I
    rw [Enc.card_univ]
    omega
  le_card := Encoding.linear_bound (c := 1) fun I => by
    rw [Enc.card_univ]
    omega

/-! ### The encoded structure represents the instance -/

/-- The structure of the encoding of `I`, on `Univ I`. -/
instance (I : Problem.Instance) : Spec.glb.Structure (Univ I) := enc.str I

namespace Enc

variable {I : Problem.Instance}

theorem pos_def (x : Univ I) : Pos x ↔ (posIdx I x).isSome = true := Iff.rfl

theorem isS1_def (x : Univ I) : IsS1 x ↔ kind I x = 0 := decide_eq_true_iff

theorem isS2_def (x : Univ I) : IsS2 x ↔ kind I x = 1 := decide_eq_true_iff

theorem isT_def (x : Univ I) : IsT x ↔ kind I x = 2 := decide_eq_true_iff

theorem isBnd_def (x : Univ I) : IsBnd x ↔ kind I x = 3 := decide_eq_true_iff

/-- The bit position of index `k`. -/
def posPt (I : Problem.Instance) (k : Fin (Problem.size I + 1)) : Univ I :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))

theorem pos_iff (x : Univ I) : Pos x ↔ ∃ k, x = posPt I k := by
  rcases x with e | e | e | i | k <;> simp [pos_def, posIdx, posPt]

theorem le_posPt (k k' : Fin (Problem.size I + 1)) :
    Le (posPt I k) (posPt I k') ↔ k ≤ k' :=
  decide_eq_true_iff

theorem binEnum : BinEnum (Le (A := Univ I)) Pos (posPt I) where
  injective := fun a b h => by simpa [posPt] using h
  posn_iff := pos_iff
  le_iff := le_posPt

theorem binRead_eq (R : Spec.glb.Relations 2) (x : Univ I) (n : ℕ)
    (hn : n < 2 ^ (Problem.size I + 1))
    (hb : ∀ k : Fin (Problem.size I + 1), Bit R x (posPt I k) ↔ n.testBit k = true) :
    binRead R x = n :=
  binEnum.binNum_eq_of_testBit n hn _ hb

theorem lt_pow {n m : ℕ} (h : Problem.natBits n ≤ m) : n < 2 ^ (m + 1) :=
  lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by norm_num) (by unfold Problem.natBits at h; omega))

theorem s1_le (e : I.s₁) : Problem.natBits e.1.1 + Problem.natBits e.1.2 ≤ Problem.size I := by
  have := Finset.single_le_sum
    (f := fun f : ℕ × ℕ => Problem.natBits f.1 + Problem.natBits f.2)
    (fun _ _ => Nat.zero_le _) e.2
  unfold Problem.size
  omega

theorem s2_le (e : I.s₂) : Problem.natBits e.1.1 + Problem.natBits e.1.2 ≤ Problem.size I := by
  have := Finset.single_le_sum
    (f := fun f : ℕ × ℕ => Problem.natBits f.1 + Problem.natBits f.2)
    (fun _ _ => Nat.zero_le _) e.2
  unfold Problem.size
  omega

theorem t_le (e : I.t) :
    Problem.natBits e.1.1 + Problem.natBits e.1.2.1 + Problem.ratBits e.1.2.2 ≤
      Problem.size I := by
  have := Finset.single_le_sum
    (f := fun f : ℕ × ℕ × ℚ =>
      Problem.natBits f.1 + Problem.natBits f.2.1 + Problem.ratBits f.2.2)
    (fun _ _ => Nat.zero_le _) e.2
  unfold Problem.size
  omega

theorem bnd_le (i : Fin I.bound.length) : Problem.ratBits (I.bound.get i) ≤ Problem.size I := by
  have hmem : Problem.ratBits (I.bound.get i) ∈ I.bound.map Problem.ratBits :=
    List.mem_map_of_mem (List.get_mem _ _)
  have := List.single_le_sum (l := I.bound.map Problem.ratBits) (fun x _ => Nat.zero_le x) _ hmem
  unfold Problem.size
  omega

theorem fstNat_lt (x : Univ I) : fstNat I x < 2 ^ (Problem.size I + 1) := by
  rcases x with e | e | e | i | k
  · exact lt_pow (by have := s1_le e; change Problem.natBits e.1.1 ≤ _; omega)
  · exact lt_pow (by have := s2_le e; change Problem.natBits e.1.1 ≤ _; omega)
  · exact lt_pow (by have := t_le e; change Problem.natBits e.1.1 ≤ _; omega)
  · exact Nat.two_pow_pos _
  · exact Nat.two_pow_pos _

theorem sndNat_lt (x : Univ I) : sndNat I x < 2 ^ (Problem.size I + 1) := by
  rcases x with e | e | e | i | k
  · exact lt_pow (by have := s1_le e; change Problem.natBits e.1.2 ≤ _; omega)
  · exact lt_pow (by have := s2_le e; change Problem.natBits e.1.2 ≤ _; omega)
  · exact lt_pow (by have := t_le e; change Problem.natBits e.1.2.1 ≤ _; omega)
  · exact Nat.two_pow_pos _
  · exact Nat.two_pow_pos _

theorem ratBits_le (x : Univ I) (h : hasRat I x = true) :
    Problem.ratBits (ratOf I x) ≤ Problem.size I := by
  rcases x with e | e | e | i | k
  · cases h
  · cases h
  · have := t_le e
    change Problem.ratBits e.1.2.2 ≤ _
    omega
  · exact bnd_le i
  · cases h

theorem ratOf_of_not_hasRat (x : Univ I) (h : hasRat I x = false) : ratOf I x = 0 := by
  rcases x with e | e | e | i | k
  · rfl
  · rfl
  · cases h
  · cases h
  · rfl

theorem numNat_lt (x : Univ I) :
    (ratOf I x).num.natAbs < 2 ^ (Problem.size I + 1) := by
  cases h : hasRat I x
  · rw [ratOf_of_not_hasRat x h]
    exact Nat.two_pow_pos _
  · have := ratBits_le x h
    unfold Problem.ratBits at this
    exact lt_pow (by omega)

theorem denNat_lt (x : Univ I) : denNat I x < 2 ^ (Problem.size I + 1) := by
  unfold denNat
  cases h : hasRat I x
  · exact Nat.two_pow_pos _
  · have := ratBits_le x h
    unfold Problem.ratBits at this
    exact lt_pow (by simp only [ite_true]; omega)

theorem fstVal_enc (x : Univ I) : fstVal x = fstNat I x :=
  binRead_eq _ x _ (fstNat_lt x) fun _ => Iff.rfl

theorem sndVal_enc (x : Univ I) : sndVal x = sndNat I x :=
  binRead_eq _ x _ (sndNat_lt x) fun _ => Iff.rfl

theorem rat_recon (r : ℚ) :
    (if r < 0 then -(r.num.natAbs : ℚ) else (r.num.natAbs : ℚ)) / (r.den : ℚ) = r := by
  have key : (if r < 0 then -(r.num.natAbs : ℚ) else (r.num.natAbs : ℚ)) = (r.num : ℚ) := by
    rw [Nat.cast_natAbs]
    split_ifs with h
    · rw [abs_of_neg (Rat.num_neg.mpr h)]
      push_cast
      ring
    · rw [abs_of_nonneg (Rat.num_nonneg.mpr (not_lt.mp h))]
  rw [key]
  exact Rat.num_div_den r

theorem ratVal_enc (x : Univ I) : ratVal x = ratOf I x := by
  classical
  have hn : binRead gcNum x = (ratOf I x).num.natAbs :=
    binRead_eq _ x _ (numNat_lt x) fun _ => Iff.rfl
  have hd : binRead gcDen x = denNat I x :=
    binRead_eq _ x _ (denNat_lt x) fun _ => Iff.rfl
  have hneg : Neg x ↔ ratOf I x < 0 := decide_eq_true_iff
  unfold ratVal
  rw [hn, hd]
  rw [if_congr hneg rfl rfl]
  unfold denNat
  cases h : hasRat I x
  · rw [ratOf_of_not_hasRat x h]
    simp
  · simp only [ite_true]
    exact rat_recon _

theorem count_eq_card (l : List ℚ) (r : ℚ) :
    l.count r = Fintype.card {i : Fin l.length // l.get i = r} := by
  rw [Fintype.card_subtype]
  conv_lhs => rw [← List.map_get_finRange l]
  rw [List.count, List.countP_map, List.countP_eq_length_filter]
  change _ = ((List.finRange l.length).filter (fun i => decide (l.get i = r))).length
  congr 1

theorem represents_enc (I : Problem.Instance) : Represents (Univ I) I := by
  refine ⟨fun a b => ⟨?_, ?_⟩, fun a b => ⟨?_, ?_⟩, fun a b r => ⟨?_, ?_⟩, fun r => ?_⟩
  · intro h
    exact ⟨Sum.inl ⟨(a, b), h⟩, rfl, fstVal_enc _, sndVal_enc _⟩
  · rintro ⟨f, hf, rfl, rfl⟩
    rw [fstVal_enc, sndVal_enc]
    rcases f with e | e | e | i | k
    · exact e.2
    all_goals simp [isS1_def, isS2_def, isT_def, kind] at hf
  · intro h
    exact ⟨Sum.inr (Sum.inl ⟨(a, b), h⟩), rfl, fstVal_enc _, sndVal_enc _⟩
  · rintro ⟨f, hf, rfl, rfl⟩
    rw [fstVal_enc, sndVal_enc]
    rcases f with e | e | e | i | k
    · simp [isS1_def, isS2_def, isT_def, kind] at hf
    · exact e.2
    all_goals simp [isS1_def, isS2_def, isT_def, kind] at hf
  · intro h
    exact ⟨Sum.inr (Sum.inr (Sum.inl ⟨(a, b, r), h⟩)), rfl, fstVal_enc _, sndVal_enc _,
      ratVal_enc _⟩
  · rintro ⟨f, hf, rfl, rfl, rfl⟩
    rw [fstVal_enc, sndVal_enc, ratVal_enc]
    rcases f with e | e | e | i | k
    · simp [isS1_def, isS2_def, isT_def, kind] at hf
    · simp [isS1_def, isS2_def, isT_def, kind] at hf
    · exact e.2
    all_goals simp [isS1_def, isS2_def, isT_def, kind] at hf
  · rw [count_eq_card, ← Nat.card_eq_fintype_card]
    let g : {i : Fin I.bound.length // I.bound.get i = r} →
        {f : Univ I // IsBnd f ∧ ratVal f = r} :=
      fun i => ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl i.1))), rfl, by rw [ratVal_enc]; exact i.2⟩
    refine Nat.card_congr (Equiv.ofBijective g ⟨fun i j h => ?_, fun f => ?_⟩)
    · have := congrArg Subtype.val h
      simp only [g, Sum.inr.injEq, Sum.inl.injEq] at this
      exact Subtype.ext this
    · obtain ⟨f, hb, hr⟩ := f
      rw [ratVal_enc] at hr
      rcases f with e | e | e | i | k
      · simp [isBnd_def, kind] at hb
      · simp [isBnd_def, kind] at hb
      · simp [isBnd_def, kind] at hb
      · exact ⟨⟨i, hr⟩, rfl⟩
      · simp [isBnd_def, kind] at hb

end Enc

/-! ### Well-formedness -/

/-- The well-formedness condition, read on a structure: the order `le` is a linear order
on the bit positions, and every `T`-fact and every element of `X` has a nonzero
denominator (at least one bit of `den` set). -/
def WF (A : Type) [Spec.glb.Structure A] : Prop :=
  (∀ p : A, Pos p → Le p p) ∧
  (∀ p p' : A, Pos p → Pos p' → Le p p' → Le p' p → p = p') ∧
  (∀ p p' p'' : A, Pos p → Pos p' → Pos p'' → Le p p' → Le p' p'' → Le p p'') ∧
  (∀ p p' : A, Pos p → Pos p' → Le p p' ∨ Le p' p) ∧
  (∀ f : A, IsT f ∨ IsBnd f → ∃ p, Pos p ∧ Bit gcDen f p)

/-- The well-formedness sentence: `WF` as a first-order sentence. -/
noncomputable def wfSentence (_q : Problem.Param) : (L _q).Sentence :=
  fo% (∀ x, gcPos(x) → gcLe(x, x)) ∧
    (∀ x y, gcPos(x) → gcPos(y) → gcLe(x, y) → gcLe(y, x) → x ≐ y) ∧
    (∀ x y z, gcPos(x) → gcPos(y) → gcPos(z) → gcLe(x, y) → gcLe(y, z) → gcLe(x, z)) ∧
    (∀ x y, gcPos(x) → gcPos(y) → gcLe(x, y) ∨ gcLe(y, x)) ∧
    (∀ f, gcT(f) ∨ gcBnd(f) → ∃ x, gcPos(x) ∧ gcDen(f, x))

/-- The well-formed structures: those satisfying `wfSentence q`. -/
noncomputable def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

theorem realize_wfSentence (q : Problem.Param) (A : Type) [Spec.glb.Structure A] :
    A ⊨ wfSentence q ↔ WF A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_sup, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_rel₁,
    Formula.realize_rel₂, Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one]
  exact Iff.rfl

namespace Enc

variable {I : Problem.Instance}

theorem hasRat_of (f : Univ I) (h : IsT f ∨ IsBnd f) : hasRat I f = true := by
  rcases f with e | e | e | i | k <;> simp_all [isT_def, isBnd_def, kind, hasRat]

theorem wf_enc (I : Problem.Instance) : WF (Univ I) := by
  refine ⟨fun p hp => ?_, fun p p' hp hp' h1 h2 => ?_, fun p p' p'' hp hp' hp'' h1 h2 => ?_,
    fun p p' hp hp' => ?_, fun f hf => ?_⟩
  · obtain ⟨k, rfl⟩ := (pos_iff p).mp hp
    exact (le_posPt k k).mpr le_rfl
  · obtain ⟨k, rfl⟩ := (pos_iff p).mp hp
    obtain ⟨k', rfl⟩ := (pos_iff p').mp hp'
    rw [le_antisymm ((le_posPt k k').mp h1) ((le_posPt k' k).mp h2)]
  · obtain ⟨k, rfl⟩ := (pos_iff p).mp hp
    obtain ⟨k', rfl⟩ := (pos_iff p').mp hp'
    obtain ⟨k'', rfl⟩ := (pos_iff p'').mp hp''
    exact (le_posPt k k'').mpr (le_trans ((le_posPt k k').mp h1) ((le_posPt k' k'').mp h2))
  · obtain ⟨k, rfl⟩ := (pos_iff p).mp hp
    obtain ⟨k', rfl⟩ := (pos_iff p').mp hp'
    rcases le_total k k' with h | h
    · exact Or.inl ((le_posPt k k').mpr h)
    · exact Or.inr ((le_posPt k' k).mpr h)
  · have hr := hasRat_of f hf
    have hd : denNat I f = (ratOf I f).den := by simp [denNat, hr]
    have hb := ratBits_le f hr
    unfold Problem.ratBits Problem.natBits at hb
    have hlt : Nat.log2 (ratOf I f).den < Problem.size I + 1 := by omega
    refine ⟨posPt I ⟨_, hlt⟩, (pos_iff _).mpr ⟨_, rfl⟩, ?_⟩
    change (denNat I f).testBit (Nat.log2 (ratOf I f).den) = true
    rw [hd]
    exact Nat.testBit_log2 (ratOf I f).den_nz

end Enc

/-- The encoding of concrete instances, for the fixed part `q` (the same for every `q`). -/
def encoding (_q : Problem.Param) : Encoding (L _q) Problem.Instance := enc

theorem encoding_size (q : Problem.Param) : (encoding q).size = Problem.size := rfl

/-- The encoding is faithful: an encoded instance is well-formed, and it is a yes-instance
of `problem q` exactly when the concrete instance is a yes-instance. -/
theorem faithful (q : Problem.Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := fun I =>
  (isYes_iff_holds q (Enc.represents_enc I)).trans
    ⟨fun h => ⟨(realize_wfSentence q (Univ I)).mpr (Enc.wf_enc I), h⟩, And.right⟩

/-! ### The decoder -/

namespace Dec

variable (S : FinPresentation Spec.glb)

/-- A unary relation of the presented structure. -/
def rel1 (R : Spec.glb.Relations 1) (a : Fin S.card) : Bool := S.relBool R ![a]

/-- A binary relation of the presented structure. -/
def rel2 (R : Spec.glb.Relations 2) (a b : Fin S.card) : Bool := S.relBool R ![a, b]

/-- The rank of `p`: the number of bit positions strictly below it. -/
def rankB (p : Fin S.card) : ℕ :=
  (Finset.univ.filter fun p' => rel1 S gcPos p' = true ∧ rel2 S gcLe p' p = true ∧ p' ≠ p).card

/-- The number written in binary by the bits `R f ·`. -/
def readB (R : Spec.glb.Relations 2) (f : Fin S.card) : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p => rel1 S gcPos p = true ∧ rel2 S R f p = true),
    2 ^ rankB S p

/-- The rational `±n/d` carried by `f`. -/
def ratB (f : Fin S.card) : ℚ :=
  (if rel1 S gcNeg f then -(readB S gcNum f : ℚ) else (readB S gcNum f : ℚ)) /
    (readB S gcDen f : ℚ)

/-- The instance read off a presented structure. -/
def decodeInst : Problem.Instance where
  s₁ := (Finset.univ.filter fun f => rel1 S gcS1 f = true).image
    fun f => (readB S gcFst f, readB S gcSnd f)
  s₂ := (Finset.univ.filter fun f => rel1 S gcS2 f = true).image
    fun f => (readB S gcFst f, readB S gcSnd f)
  t := (Finset.univ.filter fun f => rel1 S gcT f = true).image
    fun f => (readB S gcFst f, readB S gcSnd f, ratB S f)
  bound := ((List.finRange S.card).filter fun f => rel1 S gcBnd f).map (ratB S)

theorem readB_eq (R : Spec.glb.Relations 2) (f : Fin S.card) :
    readB S R f = binRead R f := by
  unfold binRead binNum readB
  rw [show {p : Fin S.card | Pos p ∧ Bit R f p} =
      ↑(Finset.univ.filter fun p => rel1 S gcPos p = true ∧ rel2 S R f p = true) by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and]
    exact Iff.rfl, finsum_mem_coe_finset]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold bitRank rankB
  rw [show {p' : Fin S.card | Pos p' ∧ Le p' p ∧ p' ≠ p} =
      ↑(Finset.univ.filter fun p' => rel1 S gcPos p' = true ∧ rel2 S gcLe p' p = true ∧
        p' ≠ p) by
    ext p'
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and]
    exact Iff.rfl, Set.ncard_coe_finset]

theorem ratB_eq (f : Fin S.card) : ratB S f = ratVal f := by
  classical
  unfold ratB ratVal
  rw [readB_eq, readB_eq]
  have h : Neg f ↔ rel1 S gcNeg f = true := Iff.rfl
  by_cases hn : rel1 S gcNeg f = true
  · rw [ite_eq_left hn, ite_eq_left (h.mpr hn)]
  · rw [ite_eq_right hn, ite_eq_right (fun h' => hn (h.mp h'))]

theorem represents_dec : Represents (Fin S.card) (decodeInst S) := by
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b r => ?_, fun r => ?_⟩
  · simp only [decodeInst, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.mk.injEq, readB_eq]
    exact Iff.rfl
  · simp only [decodeInst, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.mk.injEq, readB_eq]
    exact Iff.rfl
  · simp only [decodeInst, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.mk.injEq, readB_eq, ratB_eq]
    exact Iff.rfl
  · classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [decodeInst, List.count, List.countP_map, List.countP_eq_length_filter,
      List.filter_filter]
    change _ = ((List.finRange S.card).filter
      (fun f => decide (IsBnd f ∧ ratVal f = r))).length
    rw [List.filter_map, List.length_map, List.filter_filter]
    congr 1
    refine List.filter_congr fun f _ => ?_
    simp only [Function.comp_apply, ratB_eq]
    by_cases hb : rel1 S gcBnd f = true
    · have : IsBnd f := hb
      simp only [hb, this, Bool.and_true, true_and]
      exact Bool.eq_iff_iff.mpr (by simp)
    · have : ¬ IsBnd f := hb
      simp [hb, this]

end Dec

/-- The decoder: every presented structure is read as the instance it represents. -/
def decode (S : FinPresentation Spec.glb) : Option Problem.Instance := some (Dec.decodeInst S)

/-- The decoding of presented structures into concrete instances. -/
def decoding (q : Problem.Param) :
    Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec := decode
  sound := fun S I hI => by
    have hI' : I = Dec.decodeInst S := (Option.some.inj hI).symm
    subst hI'
    exact isYes_iff_holds q (Dec.represents_dec S)
  total := fun _ _ _ => rfl

end Spec

/-- Lemma 7.3: for every aggregate operator with a bounded descending chain and all
constants `c₁`, `c₂`, the problem is NP-hard on well-formed structures. -/
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.NP.Hard (Spec.wellFormed q ⊓ Spec.problem q)
