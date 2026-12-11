import Problem
import CslibFrontier.Computability.Complexity.Classes.SharpP.Metric

/-!
# Statement of Theorem 6.1, item 2, in the setting of `cslib-frontier`

An instance of `Problem.count q` (the endogenous facts `Dⁿ`, the exogenous facts `Dˣ`, and the
fact `f`) is written as a bit string by `Spec.enc`; the answer, a natural number, is written in
binary by `Turing.MultiTapeTM.encNat`.

The bit string is a sequence of two-bit symbols:
* `[true, b]` is the binary digit `b`;
* `[false, false]` ends a natural number;
* `[false, true]` ends a sequence.

A natural number is the sequence of its binary digits (least significant first, `Nat.bits`)
followed by `[false, false]`. An integer is its sign digit (`true` for a negative number)
followed by its absolute value. A fact is its relation name followed by the sequence of its
constants. A finite set of facts is the sequence of its facts, in increasing order of their
encodings (lexicographic order on bit strings). An instance is the set `Dⁿ`, the set `Dˣ`, and
the fact `f`, in this order.

`MainStatement` (at top level) is the statement of the result.
-/

open Problem

namespace Spec

/-! ## The encoding -/

/-- A binary word written with the two-bit symbols: each digit `b` as `[true, b]`, followed by
the end marker `[false, false]`. -/
def encBits : List Bool → List Bool
  | [] => [false, false]
  | b :: l => true :: b :: encBits l

/-- A natural number: its binary digits, least significant first (`Nat.bits`), as a word. -/
def encN (n : ℕ) : List Bool := encBits n.bits

/-- An integer: the sign digit (`true` for a negative number), then the absolute value. -/
def encZ (z : ℤ) : List Bool := true :: decide (z < 0) :: encN z.natAbs

/-- A finite sequence: the codes of its elements one after the other, followed by the end
marker `[false, true]`. -/
def encSeq {α : Type} (e : α → List Bool) : List α → List Bool
  | [] => [false, true]
  | a :: l => e a ++ encSeq e l

/-- A fact `R(a₁, …, aₖ)`: the relation name `R`, then the sequence of constants `a₁, …, aₖ`. -/
def encFact (g : Fact) : List Bool := encN g.rel ++ encSeq encZ g.args

/-! ## Unique decodability -/

/-- `e` is prefix-injective: the code of an element followed by anything determines both. -/
def PrefixInj {α : Type} (e : α → List Bool) : Prop :=
  ∀ a b r s, e a ++ r = e b ++ s → a = b ∧ r = s

/-- Every code of `e` starts with a digit symbol or with the end marker `[false, false]`
of a natural number (never with the end marker `[false, true]` of a sequence). -/
def StartsWell {α : Type} (e : α → List Bool) : Prop :=
  ∀ a, ∃ t, e a = true :: t ∨ e a = false :: false :: t

lemma encBits_prefix : ∀ (l l' r s : List Bool),
    encBits l ++ r = encBits l' ++ s → l = l' ∧ r = s
  | [], [], r, s, h => by simpa [encBits] using h
  | [], b :: l', r, s, h => by simp [encBits] at h
  | b :: l, [], r, s, h => by simp [encBits] at h
  | b :: l, b' :: l', r, s, h => by
    simp only [encBits, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨hb, h⟩ := h
    obtain ⟨hl, hr⟩ := encBits_prefix l l' r s h
    exact ⟨by rw [hb, hl], hr⟩

lemma encN_prefixInj : PrefixInj encN := by
  intro a b r s h
  obtain ⟨hl, hr⟩ := encBits_prefix _ _ _ _ h
  exact ⟨Turing.MultiTapeTM.encNat.injective hl, hr⟩

lemma encBits_startsWell (l : List Bool) :
    ∃ t, encBits l = true :: t ∨ encBits l = false :: false :: t := by
  cases l with
  | nil => exact ⟨[], Or.inr rfl⟩
  | cons b l => exact ⟨b :: encBits l, Or.inl rfl⟩

lemma encN_startsWell : StartsWell encN := fun _ => encBits_startsWell _

lemma encZ_prefixInj : PrefixInj encZ := by
  intro a b r s h
  simp only [encZ, List.cons_append, List.cons.injEq, true_and] at h
  obtain ⟨hsign, h⟩ := h
  obtain ⟨habs, hr⟩ := encN_prefixInj _ _ _ _ h
  refine ⟨?_, hr⟩
  have hsign' : a < 0 ↔ b < 0 := by simpa using hsign
  omega

lemma encZ_startsWell : StartsWell encZ := fun _ => ⟨_, Or.inl rfl⟩

lemma encSeq_prefixInj {α : Type} {e : α → List Bool} (he : PrefixInj e)
    (hs : StartsWell e) : PrefixInj (encSeq e) := by
  intro l
  induction l with
  | nil =>
    intro l' r s h
    cases l' with
    | nil => simpa [encSeq] using h
    | cons b l' =>
      exfalso
      obtain ⟨t, ht | ht⟩ := hs b <;> simp [encSeq, ht] at h
  | cons a l ih =>
    intro l' r s h
    cases l' with
    | nil =>
      exfalso
      obtain ⟨t, ht | ht⟩ := hs a <;> simp [encSeq, ht] at h
    | cons b l' =>
      simp only [encSeq, List.append_assoc] at h
      obtain ⟨hab, h⟩ := he _ _ _ _ h
      obtain ⟨hl, hr⟩ := ih _ _ _ h
      exact ⟨by rw [hab, hl], hr⟩

lemma encFact_prefixInj : PrefixInj encFact := by
  intro a b r s h
  simp only [encFact, List.append_assoc] at h
  obtain ⟨hrel, h⟩ := encN_prefixInj _ _ _ _ h
  obtain ⟨hargs, hr⟩ := encSeq_prefixInj encZ_prefixInj encZ_startsWell _ _ _ _ h
  refine ⟨?_, hr⟩
  cases a; cases b
  simp_all

lemma encFact_startsWell : StartsWell encFact := by
  intro g
  obtain ⟨t, ht | ht⟩ := encN_startsWell g.rel
  · exact ⟨t ++ encSeq encZ g.args, Or.inl (by simp [encFact, ht])⟩
  · exact ⟨t ++ encSeq encZ g.args, Or.inr (by simp [encFact, ht])⟩

lemma encFact_injective : Function.Injective encFact := fun a b h =>
  (encFact_prefixInj a b [] [] (by simpa using h)).1

/-! ## Sets of facts and instances -/

/-- The order in which the facts of a set are written: the lexicographic order of their
codes `encFact`. -/
@[reducible] def factOrder : LinearOrder Fact := LinearOrder.lift' encFact encFact_injective

attribute [local instance] factOrder

/-- A finite set of facts: the sequence of its facts, in increasing order of their codes. -/
def encSet (s : Finset Fact) : List Bool := encSeq encFact (s.sort (· ≤ ·))

/-- An instance: the set `Dⁿ` of endogenous facts, the set `Dˣ` of exogenous facts, and the
fact `f`, one after the other. -/
def encInst (i : Instance) : List Bool := encSet i.endo ++ (encSet i.exo ++ encFact i.fact)

lemma encSet_prefixInj : PrefixInj encSet := by
  intro a b r s h
  obtain ⟨hl, hr⟩ := encSeq_prefixInj encFact_prefixInj encFact_startsWell _ _ _ _ h
  refine ⟨?_, hr⟩
  rw [← Finset.sort_toFinset a (· ≤ ·), ← Finset.sort_toFinset b (· ≤ ·), hl]

lemma encInst_injective : Function.Injective encInst := by
  intro a b h
  obtain ⟨hn, h⟩ := encSet_prefixInj _ _ _ _ h
  obtain ⟨hx, h⟩ := encSet_prefixInj _ _ _ _ h
  have hf := (encFact_prefixInj a.fact b.fact [] [] (by simpa using h)).1
  cases a; cases b
  simp_all

/-- The encoding of the instances as bit strings. -/
def enc : Instance ↪ List Bool := ⟨encInst, encInst_injective⟩

/-! ## Length of the encoding and size of the instance -/

lemma encBits_length (l : List Bool) : (encBits l).length = 2 * l.length + 2 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [encBits, ih]; ring

lemma encN_length (n : ℕ) : (encN n).length = 2 * Nat.size n + 2 := by
  rw [encN, encBits_length, Nat.size_eq_bits_len]

lemma encZ_length (z : ℤ) : (encZ z).length = 2 * intSize z + 2 := by
  simp [encZ, encN_length, intSize]; ring

lemma encSeq_length {α : Type} (e : α → List Bool) (l : List α) :
    (encSeq e l).length = (l.map fun a => (e a).length).sum + 2 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [encSeq, ih]; ring

lemma intSize_pos (z : ℤ) : 1 ≤ intSize z := by simp [intSize]

lemma sum_encZ_le (l : List ℤ) :
    (l.map fun z => (encZ z).length).sum ≤ 4 * (l.map intSize).sum := by
  induction l with
  | nil => simp
  | cons z l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := intSize_pos z
    have := encZ_length z
    omega

lemma le_sum_encZ (l : List ℤ) :
    (l.map intSize).sum ≤ (l.map fun z => (encZ z).length).sum := by
  induction l with
  | nil => simp
  | cons z l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := encZ_length z
    omega

lemma encFact_length_le (g : Fact) : (encFact g).length ≤ 6 * factSize g := by
  have h := sum_encZ_le g.args
  simp only [encFact, List.length_append, encN_length, encSeq_length, factSize]
  omega

lemma factSize_le_encFact (g : Fact) : factSize g ≤ (encFact g).length := by
  have h := le_sum_encZ g.args
  simp only [encFact, List.length_append, encN_length, encSeq_length, factSize]
  omega

lemma encSet_length (s : Finset Fact) :
    (encSet s).length = (∑ g ∈ s, (encFact g).length) + 2 := by
  rw [encSet, encSeq_length, ← List.sum_toFinset _ (Finset.sort_nodup s (· ≤ ·)),
    Finset.sort_toFinset]

lemma enc_length (i : Instance) :
    (enc i).length = ((∑ g ∈ i.endo, (encFact g).length) + 2) +
      (((∑ g ∈ i.exo, (encFact g).length) + 2) + (encFact i.fact).length) := by
  simp only [enc, Function.Embedding.coeFn_mk, encInst, List.length_append, encSet_length]

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨6, 1, fun i => ?_⟩
  have h1 : ∑ g ∈ i.endo, (encFact g).length ≤ ∑ g ∈ i.endo, 6 * factSize g :=
    Finset.sum_le_sum fun g _ => encFact_length_le g
  have h2 : ∑ g ∈ i.exo, (encFact g).length ≤ ∑ g ∈ i.exo, 6 * factSize g :=
    Finset.sum_le_sum fun g _ => encFact_length_le g
  have h3 := encFact_length_le i.fact
  rw [← Finset.mul_sum] at h1 h2
  rw [enc_length, Problem.size, pow_one]
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun i => ?_⟩
  have h1 : ∑ g ∈ i.endo, factSize g ≤ ∑ g ∈ i.endo, (encFact g).length :=
    Finset.sum_le_sum fun g _ => factSize_le_encFact g
  have h2 : ∑ g ∈ i.exo, factSize g ≤ ∑ g ∈ i.exo, (encFact g).length :=
    Finset.sum_le_sum fun g _ => factSize_le_encFact g
  have h3 := factSize_le_encFact i.fact
  rw [enc_length, Problem.size, pow_one]
  omega

end Spec

/-- **Theorem 6.1, item 2** (Standke, Kimelfeld): for every CQ `Q` without self-joins that is
not sq-hierarchical, there are a schema and a localized, polynomial-time computable value
function `τ` such that computing `Shapley(f, Dup ∘ τ ∘ Q)[D] · |Dⁿ|!` from the instance
`(Dⁿ, Dˣ, f)` (encoded by `Spec.enc`) is #P-hard under metric reductions, with the answer
written in binary. -/
def MainStatement : Prop :=
  ∀ c, ∃ q, Problem.caseOf q = c ∧
    Cslib.Complexity.SharpPMetricHard Spec.enc Turing.MultiTapeTM.encNat (Problem.count q)
