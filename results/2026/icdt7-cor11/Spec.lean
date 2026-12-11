import Problem
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Counting.Encoding
import DescriptiveComplexity.Counting.Restrict
import DescriptiveComplexity.Counting.Class
import DescriptiveComplexity.Numbers.BinEnum

/-!
# Corollary 11 of "The Importance of Parameters in Ranking Functions", as a statement

For each effect function `e ∈ {e_kτ, e_Ham, e_pos, e^k_top}` (the parameter `q`), the problem
`EXP⟨r_Sum, e⟩` for the uniform distribution on `{0,1}^m`, with the matrix written in binary, is
stated as a counting problem on finite structures of the vocabulary `Spec.matrixLang`:

* a structure has rows, columns and bit positions, a linear order (the row index, and the place
  values of the bit positions), a selected row (the row `i` of the local effects), and, for every
  entry `a / b`, the signs of `a` and `b` and the binary digits of `|a|` and `|b|`;
* `Spec.problem q` counts on a structure the natural number `Problem.count q` counts on an
  instance (`Spec.aCount`, read off the structure by `Spec.sCount`);
* `Spec.wfSentence q` cuts out the well-formed structures, `Spec.encoding q` writes an instance
  as a structure, and `Spec.decoding q` reads a well-formed structure back as an instance;
* `MainStatement` is the claim: on well-formed structures, each of these problems is `#P`-hard
  under one-call reductions.

The encoding is described in `Spec.NOTES.md`.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

/-! ## The vocabulary -/

/-- The relational vocabulary of an expected-effect instance: rows, columns and bit positions,
a linear order, the selected row, and the binary digits and signs of the numerator and the
denominator of every entry. -/
fo_language matrixLang with mx where
  /-- `row r`: `r` is a row of the matrix. -/
  row : 1
  /-- `col c`: `c` is a column of the matrix. -/
  col : 1
  /-- `pos p`: `p` is a bit position. -/
  pos : 1
  /-- `sel r`: `r` is the row `i` of the local effect functions. -/
  sel : 1
  /-- `le a b`: `a` is below `b` in the linear order, which orders the rows (the row index)
  and the bit positions (the place values). -/
  le : 2
  /-- `numNeg r c`: the numerator of the entry in row `r` and column `c` is negative. -/
  numNeg : 2
  /-- `denNeg r c`: the denominator of the entry in row `r` and column `c` is negative. -/
  denNeg : 2
  /-- `numBit r c p`: the bit of place value `2 ^ rank(p)` of the absolute value of the
  numerator of the entry in row `r` and column `c` is `1`. -/
  numBit : 3
  /-- `denBit r c p`: the bit of place value `2 ^ rank(p)` of the absolute value of the
  denominator of the entry in row `r` and column `c` is `1`. -/
  denBit : 3

fo_predicates Spec.matrixLang mx

/-- The vocabulary, the same for every effect function. -/
abbrev L (_ : Problem.Param) : Language := Spec.matrixLang

instance (q : Problem.Param) : (L q).IsRelational :=
  inferInstanceAs (Spec.matrixLang.IsRelational)

/-! ## The expected-effect count, on abstract rows and columns -/

section Abstract

variable {R C : Type}

/-- The `Sum` score `∑_c w_c · val(r, c)` of row `r` under the column weights `w`. -/
noncomputable def aScore (val : R → C → ℚ) (w : C → ℚ) (r : R) : ℚ :=
  ∑ᶠ c, w c * val r c

/-- The position (from `1`) of row `r` in the ranking by increasing score under the weights
`w`, ties being broken by the strict order `lt` on rows. -/
noncomputable def aRank (lt : R → R → Prop) (val : R → C → ℚ) (w : C → ℚ) (r : R) : ℕ :=
  1 + Nat.card {r' : R // aScore val w r' < aScore val w r ∨
    (aScore val w r' = aScore val w r ∧ lt r' r)}

/-- The weights of a `0/1` vector `u`. -/
def bitW (u : C → Fin 2) : C → ℚ := fun c => ((u c : ℕ) : ℚ)

/-- The number `Problem.count q`, for rows `R` ordered by the strict order `lt`, columns `C`,
entries `val` and selected rows `sel`, the vectors `u ∈ {0,1}^m` being the maps `C → Fin 2` and
`π₀` the ranking under the weights `1`:
* `e_kτ`: the sum over `u` of the number of pairs of rows ordered one way by `π₀` and the other
  way by `π_u`;
* `e_Ham`: the sum over `u` of the number of rows whose position differs in `π_u` and `π₀`;
* `e_pos`: the sum over `u` of the positions `π_u(i)` of the selected rows `i`;
* `e^k_top`: the number of `u` such that a selected row has position at most `k` in `π_u`. -/
noncomputable def aCount (q : Problem.Param) (lt : R → R → Prop) (sel : R → Prop)
    (val : R → C → ℚ) : ℕ :=
  match q with
  | .kendallTau => ∑ᶠ u : C → Fin 2, Nat.card {p : R × R //
      aRank lt val 1 p.1 < aRank lt val 1 p.2 ∧
        aRank lt val (bitW u) p.1 > aRank lt val (bitW u) p.2}
  | .hamming => ∑ᶠ u : C → Fin 2, Nat.card {r : R // aRank lt val (bitW u) r ≠ aRank lt val 1 r}
  | .position => ∑ᶠ u : C → Fin 2, ∑ᶠ r : {r : R // sel r}, aRank lt val (bitW u) r
  | .topK k => Nat.card {u : C → Fin 2 // ∃ r, sel r ∧ aRank lt val (bitW u) r ≤ (k : ℕ)}

variable {R' C' : Type} (eR : R ≃ R') (eC : C ≃ C') {lt : R → R → Prop} {sel : R → Prop}
  {val : R → C → ℚ} {lt' : R' → R' → Prop} {sel' : R' → Prop} {val' : R' → C' → ℚ}

private theorem aScore_congr (hval : ∀ r c, val r c = val' (eR r) (eC c)) (w : C → ℚ) (r : R) :
    aScore val w r = aScore val' (w ∘ eC.symm) (eR r) := by
  unfold aScore
  rw [← finsum_comp_equiv eC]
  simp [hval]

private theorem aRank_congr (hlt : ∀ a b, lt a b ↔ lt' (eR a) (eR b))
    (hval : ∀ r c, val r c = val' (eR r) (eC c)) (w : C → ℚ) (r : R) :
    aRank lt val w r = aRank lt' val' (w ∘ eC.symm) (eR r) := by
  unfold aRank
  congr 1
  refine Nat.card_congr (eR.subtypeEquiv fun r' => ?_)
  rw [aScore_congr eR eC hval, aScore_congr eR eC hval, hlt]

/-- The count does not depend on how rows and columns are named. -/
theorem aCount_congr (q : Problem.Param) (hlt : ∀ a b, lt a b ↔ lt' (eR a) (eR b))
    (hsel : ∀ a, sel a ↔ sel' (eR a)) (hval : ∀ r c, val r c = val' (eR r) (eC c)) :
    aCount q lt sel val = aCount q lt' sel' val' := by
  have hr := aRank_congr eR eC hlt hval
  let eU : (C → Fin 2) ≃ (C' → Fin 2) := eC.arrowCongr (Equiv.refl _)
  have hU : ∀ u : C → Fin 2, bitW u ∘ eC.symm = bitW (eU u) := fun u => rfl
  have h1 : (1 : C → ℚ) ∘ eC.symm = 1 := rfl
  cases q with
  | kendallTau =>
    simp only [aCount]
    rw [← finsum_comp_equiv eU]
    refine finsum_congr fun u => Nat.card_congr ((eR.prodCongr eR).subtypeEquiv fun p => ?_)
    simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, hr, h1, hU]
  | hamming =>
    simp only [aCount]
    rw [← finsum_comp_equiv eU]
    refine finsum_congr fun u => Nat.card_congr (eR.subtypeEquiv fun p => ?_)
    simp only [hr, h1, hU]
  | position =>
    simp only [aCount]
    rw [← finsum_comp_equiv eU]
    refine finsum_congr fun u => ?_
    rw [← finsum_comp_equiv (eR.subtypeEquiv hsel)]
    refine finsum_congr fun r => ?_
    simp only [Equiv.subtypeEquiv_apply, hr, hU]
  | topK k =>
    simp only [aCount]
    refine Nat.card_congr (eU.subtypeEquiv fun u => ?_)
    constructor
    · rintro ⟨r, hs, hk⟩
      exact ⟨eR r, (hsel r).mp hs, by rwa [hr, hU] at hk⟩
    · rintro ⟨r', hs, hk⟩
      refine ⟨eR.symm r', (hsel _).mpr (by simpa using hs), ?_⟩
      rw [hr, hU]
      simpa using hk

/-- Without rows, the count is `0`. -/
theorem aCount_of_isEmpty [IsEmpty R] (q : Problem.Param) :
    aCount q lt sel val = 0 := by
  cases q with
  | kendallTau => simp [aCount]
  | hamming => simp [aCount]
  | position =>
    simp only [aCount]
    exact finsum_eq_zero_of_forall_eq_zero fun u => finsum_of_isEmpty _
  | topK k => simp [aCount]

end Abstract

/-! ## The count of a concrete instance, as an abstract count -/

section Concrete

open Problem

private theorem card_fin_subtype (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    Nat.card {t : Fin n // P t} = ((Finset.range n).filter P).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp [ht, t.isLt]
  · intro a _ b _ h
    exact Fin.ext h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    exact ⟨⟨b, hb.1⟩, by simp [hb.2], rfl⟩

private theorem card_fin_pair_subtype (n : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P] :
    Nat.card {t : Fin n × Fin n // P (t.1, t.2)} =
      ((Finset.range n ×ˢ Finset.range n).filter P).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_bij (fun t _ => ((t.1 : ℕ), (t.2 : ℕ))) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp [ht, t.1.isLt, t.2.isLt]
  · intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hb
    exact ⟨(⟨b.1, hb.1.1⟩, ⟨b.2, hb.1.2⟩), by simp [hb.2], rfl⟩

variable (I : Instance)

/-- The abstract entries of a concrete instance. -/
noncomputable abbrev cVal : Fin (numRows I) → Fin (numCols I) → ℚ := fun t j => entry I t j

private theorem aScore_eq (w : Fin (numCols I) → ℚ) (w' : ℕ → ℚ)
    (hw : ∀ j : Fin (numCols I), w j = w' j) (t : Fin (numRows I)) :
    aScore (cVal I) w t = score I w' t := by
  rw [aScore, finsum_eq_sum_of_fintype, score, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ => by rw [hw]

private theorem aRank_eq (w : Fin (numCols I) → ℚ) (w' : ℕ → ℚ)
    (hw : ∀ j : Fin (numCols I), w j = w' j) (t : Fin (numRows I)) :
    aRank (fun a b => a < b) (cVal I) w t = rank I w' t := by
  rw [aRank, rank]
  congr 1
  rw [← card_fin_subtype]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun r => ?_)
  rw [aScore_eq I w w' hw, aScore_eq I w w' hw, Fin.lt_def]

private theorem aRank_bitW (u : Fin (numCols I) → Fin 2) (t : Fin (numRows I)) :
    aRank (fun a b => a < b) (cVal I) (bitW u) t = piU I u t :=
  aRank_eq I _ _ (fun j => by simp [bitW, weightOf]) t

private theorem aRank_one (t : Fin (numRows I)) :
    aRank (fun a b => a < b) (cVal I) 1 t = pi0 I t :=
  aRank_eq I _ _ (fun j => by simp [onesWeight]) t

/-- On a well-formed instance, `Problem.count` is the abstract count, rows being ordered by
their index and the selected row being the row of number `I.row`. -/
theorem count_eq_aCount (q : Param) (hI : wellFormed I = true) :
    count q I = aCount q (fun a b : Fin (numRows I) => a < b) (fun t => I.row = t.1 + 1)
      (cVal I) := by
  cases q with
  | kendallTau =>
    simp only [count, hI, ite_true, aCount, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [kendallTau, ← card_fin_pair_subtype]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_)
    simp only [aRank_bitW, aRank_one]
  | hamming =>
    simp only [count, hI, ite_true, aCount, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hamming, ← card_fin_subtype]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_)
    simp only [aRank_bitW, aRank_one]
  | position =>
    simp only [count, hI, ite_true, aCount, finsum_eq_sum_of_fintype]
    split_ifs with hr
    · refine Finset.sum_congr rfl fun u _ => ?_
      let _ : Unique {t : Fin (numRows I) // I.row = t.1 + 1} :=
        ⟨⟨⟨⟨I.row - 1, by omega⟩, by simp; omega⟩⟩, fun t => Subtype.ext (Fin.ext (by
          simp only; have := t.2; omega))⟩
      rw [Fintype.sum_unique, aRank_bitW]
      rfl
    · symm
      refine Finset.sum_eq_zero fun u _ => ?_
      have : IsEmpty {t : Fin (numRows I) // I.row = t.1 + 1} :=
        ⟨fun t => hr ⟨by omega, by have := t.2; have := t.1.isLt; omega⟩⟩
      exact Fintype.sum_empty _
  | topK k =>
    simp only [count, hI, ite_true, aCount]
    split_ifs with hr
    · rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun u => ?_)
      constructor
      · intro hk
        refine ⟨⟨I.row - 1, by omega⟩, by simp; omega, ?_⟩
        rw [aRank_bitW]
        exact hk
      · rintro ⟨t, ht, hk⟩
        rw [aRank_bitW] at hk
        rwa [ht, Nat.add_sub_cancel]
    · symm
      rw [Nat.card_eq_zero]
      left
      exact ⟨fun ⟨u, t, ht, _⟩ => hr ⟨by omega, by have := t.isLt; omega⟩⟩

end Concrete

/-! ## The problem on structures -/

section Structures

variable (A : Type) [Spec.matrixLang.Structure A]

/-- The rows of a structure. -/
abbrev Rows : Type := {a : A // MXRow a}

/-- The columns of a structure. -/
abbrev Cols : Type := {a : A // MXCol a}

variable {A}

open Classical in
/-- The integer with sign `neg` and absolute value written in binary by the set `bits` of
bit positions. -/
noncomputable def sInt (neg : Prop) (bits : A → Prop) : ℚ :=
  if neg then -((binNum MXLe MXPos bits : ℕ) : ℚ) else ((binNum MXLe MXPos bits : ℕ) : ℚ)

/-- The rational entry `a / b` in row `r` and column `c`. -/
noncomputable def sVal (r c : A) : ℚ :=
  sInt (MXNumNeg r c) (MXNumBit r c) / sInt (MXDenNeg r c) (MXDenBit r c)

/-- The strict order of rows: below in the linear order. -/
def sLt (r r' : Rows A) : Prop := MXLe r.1 r'.1 ∧ r.1 ≠ r'.1

/-- The selected rows. -/
def sSel (r : Rows A) : Prop := MXSel r.1

variable (A) in
/-- The count of a structure: `aCount` on its rows, ordered by the linear order, its columns,
its entries and its selected row. -/
noncomputable def sCount (q : Problem.Param) : ℕ :=
  aCount q (sLt (A := A)) sSel (fun (r : Rows A) (c : Cols A) => sVal r.1 c.1)

private theorem vec1 {α β : Type} (f : α → β) (a : α) : f ∘ ![a] = ![f a] := by
  funext i; fin_cases i; rfl

private theorem vec2 {α β : Type} (f : α → β) (a b : α) : f ∘ ![a, b] = ![f a, f b] := by
  funext i; fin_cases i <;> rfl

private theorem vec3 {α β : Type} (f : α → β) (a b c : α) :
    f ∘ ![a, b, c] = ![f a, f b, f c] := by
  funext i; fin_cases i <;> rfl

/-- The count transports along a bijection preserving every relation. -/
theorem sCount_congr (q : Problem.Param) {B : Type} [Spec.matrixLang.Structure B] (e : A ≃ B)
    (he : ∀ {n} (R : Spec.matrixLang.Relations n) (x : Fin n → A),
      RelMap R (e ∘ x) ↔ RelMap R x) :
    sCount A q = sCount B q := by
  have h1 : ∀ (R : Spec.matrixLang.Relations 1) (a : A), RelMap R ![e a] ↔ RelMap R ![a] :=
    fun R a => by rw [← vec1]; exact he R _
  have h2 : ∀ (R : Spec.matrixLang.Relations 2) (a b : A),
      RelMap R ![e a, e b] ↔ RelMap R ![a, b] :=
    fun R a b => by rw [← vec2]; exact he R _
  have h3 : ∀ (R : Spec.matrixLang.Relations 3) (a b c : A),
      RelMap R ![e a, e b, e c] ↔ RelMap R ![a, b, c] :=
    fun R a b c => by rw [← vec3]; exact he R _
  have hint : ∀ (Rn : Spec.matrixLang.Relations 2) (Rb : Spec.matrixLang.Relations 3) (r c : A),
      sInt (RelMap Rn ![r, c]) (fun p => RelMap Rb ![r, c, p]) =
        sInt (RelMap Rn ![e r, e c]) (fun p => RelMap Rb ![e r, e c, p]) := by
    intro Rn Rb r c
    have hb : binNum (MXLe (A := A)) MXPos (fun p => RelMap Rb ![r, c, p]) =
        binNum (MXLe (A := B)) MXPos (fun p => RelMap Rb ![e r, e c, p]) :=
      binNum_equiv e (fun a b => (h2 mxLe a b).symm) (fun a => (h1 mxPos a).symm)
        (fun p => (h3 Rb r c p).symm)
    unfold sInt
    rw [hb, propext (h2 Rn r c)]
  refine aCount_congr (e.subtypeEquiv fun a => (h1 mxRow a).symm)
    (e.subtypeEquiv fun a => (h1 mxCol a).symm) q ?_ ?_ ?_
  · intro a b
    change _ ∧ _ ↔ MXLe (e a.1) (e b.1) ∧ e a.1 ≠ e b.1
    rw [e.injective.ne_iff]
    exact and_congr (h2 mxLe a.1 b.1).symm Iff.rfl
  · intro a
    exact (h1 mxSel a.1).symm
  · intro r c
    change sVal r.1 c.1 = sVal (e r.1) (e c.1)
    exact congrArg₂ (· / ·) (hint mxNumNeg mxNumBit r.1 c.1) (hint mxDenNeg mxDenBit r.1 c.1)

end Structures

/-- The problem `EXP⟨r_Sum, e⟩` on finite structures, for the uniform distribution on
`{0,1}^m`: the count `sCount` of the structure. -/
noncomputable def problem (q : Problem.Param) : CountingProblem (L q) where
  Count A _ := sCount A q
  iso_invariant e := sCount_congr q e.toEquiv fun R x => e.map_rel R x

/-! ## Well-formedness -/

/-- The well-formedness condition: the order is linear; every element is exactly one of a row,
a column and a bit position; at most one element is selected, and it is a row; the signs and the
bits relate rows, columns and bit positions; every entry has a nonzero denominator. -/
noncomputable def wfSentence (_ : Problem.Param) : Spec.matrixLang.Sentence :=
  fo% (∀ x, mxLe(x, x)) ∧
    (∀ x y z, mxLe(x, y) → mxLe(y, z) → mxLe(x, z)) ∧
    (∀ x y, mxLe(x, y) → mxLe(y, x) → x ≐ y) ∧
    (∀ x y, mxLe(x, y) ∨ mxLe(y, x)) ∧
    (∀ x, (mxRow(x) ∧ ¬mxCol(x) ∧ ¬mxPos(x)) ∨ (¬mxRow(x) ∧ mxCol(x) ∧ ¬mxPos(x)) ∨
      (¬mxRow(x) ∧ ¬mxCol(x) ∧ mxPos(x))) ∧
    (∀ x, mxSel(x) → mxRow(x)) ∧
    (∀ x y, mxSel(x) → mxSel(y) → x ≐ y) ∧
    (∀ x y, mxNumNeg(x, y) → mxRow(x) ∧ mxCol(y)) ∧
    (∀ x y, mxDenNeg(x, y) → mxRow(x) ∧ mxCol(y)) ∧
    (∀ x y z, mxNumBit(x, y, z) → mxRow(x) ∧ mxCol(y) ∧ mxPos(z)) ∧
    (∀ x y z, mxDenBit(x, y, z) → mxRow(x) ∧ mxCol(y) ∧ mxPos(z)) ∧
    (∀ x y, mxRow(x) → mxCol(y) → ∃ z, mxPos(z) ∧ mxDenBit(x, y, z))

/-- The well-formed structures. -/
noncomputable def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

/-- The well-formedness condition, as a proposition. -/
def WF (A : Type) [Spec.matrixLang.Structure A] : Prop :=
  (∀ x : A, MXLe x x) ∧
  (∀ x y z : A, MXLe x y → MXLe y z → MXLe x z) ∧
  (∀ x y : A, MXLe x y → MXLe y x → x = y) ∧
  (∀ x y : A, MXLe x y ∨ MXLe y x) ∧
  (∀ x : A, (MXRow x ∧ ¬MXCol x ∧ ¬MXPos x) ∨ (¬MXRow x ∧ MXCol x ∧ ¬MXPos x) ∨
      (¬MXRow x ∧ ¬MXCol x ∧ MXPos x)) ∧
  (∀ x : A, MXSel x → MXRow x) ∧
  (∀ x y : A, MXSel x → MXSel y → x = y) ∧
  (∀ x y : A, MXNumNeg x y → MXRow x ∧ MXCol y) ∧
  (∀ x y : A, MXDenNeg x y → MXRow x ∧ MXCol y) ∧
  (∀ x y z : A, MXNumBit x y z → MXRow x ∧ MXCol y ∧ MXPos z) ∧
  (∀ x y z : A, MXDenBit x y z → MXRow x ∧ MXCol y ∧ MXPos z) ∧
  (∀ x y : A, MXRow x → MXCol y → ∃ z, MXPos z ∧ MXDenBit x y z)

private theorem fin_cons_two {α : Type} {n : ℕ} (x : α) (p : Fin (n + 2) → α) :
    (Fin.cons x p : Fin (n + 3) → α) 2 = p 1 := rfl

private theorem realize_vec3 {M α : Type} [Spec.matrixLang.Structure M] (v : α → M)
    (t₀ t₁ t₂ : Spec.matrixLang.Term α) :
    (fun i => Term.realize v (![t₀, t₁, t₂] i)) = ![t₀.realize v, t₁.realize v, t₂.realize v] := by
  funext i; fin_cases i <;> rfl

theorem realize_wfSentence (q : Problem.Param) (A : Type) [Spec.matrixLang.Structure A] :
    A ⊨ wfSentence q ↔ WF A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_sup, Formula.realize_not,
    Formula.realize_iAlls, Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂,
    Formula.realize_rel, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one, fin_cons_two,
    realize_vec3]
  exact Iff.rfl

/-! ## The encoding -/

section Encoding

open Problem

/-- The number of entries of the longest row. -/
def maxLen (I : Instance) : ℕ := (I.matrix.map List.length).foldr max 0

/-- The pair of integers of the entry in (0-based) row `t` and column `j`, and `(0, 0)` where
the row has no such entry. -/
def rawEntry (I : Instance) (t j : ℕ) : ℤ × ℤ := (I.matrix.getD t []).getD j (0, 0)

/-- The universe of the encoding of an instance: its rows, its columns (as many as the longest
row has entries), and `size I` bit positions. -/
abbrev Univ (I : Instance) : Type := Fin (numRows I) ⊕ Fin (maxLen I) ⊕ Fin (Problem.size I)

/-- The place of an element in the linear order: the rows by index, then the columns by index,
then the bit positions by place value. -/
def key (I : Instance) : Univ I → ℕ
  | .inl t => t
  | .inr (.inl j) => numRows I + j
  | .inr (.inr p) => numRows I + maxLen I + p

/-- The relations of the encoding of an instance. The selected row is the row of number
`I.row`, if there is one; signs and bits are those of the integers of `rawEntry`, the bit of
place value `2 ^ p` being written at the bit position `p`. -/
def encRel (I : Instance) : ∀ {n}, Spec.matrixLang.Relations n → (Fin n → Univ I) → Bool
  | _, .row, x => match x 0 with
    | .inl _ => true
    | _ => false
  | _, .col, x => match x 0 with
    | .inr (.inl _) => true
    | _ => false
  | _, .pos, x => match x 0 with
    | .inr (.inr _) => true
    | _ => false
  | _, .sel, x => match x 0 with
    | .inl t => I.row == t.1 + 1
    | _ => false
  | _, .le, x => decide (key I (x 0) ≤ key I (x 1))
  | _, .numNeg, x => match x 0, x 1 with
    | .inl t, .inr (.inl j) => decide ((rawEntry I t j).1 < 0)
    | _, _ => false
  | _, .denNeg, x => match x 0, x 1 with
    | .inl t, .inr (.inl j) => decide ((rawEntry I t j).2 < 0)
    | _, _ => false
  | _, .numBit, x => match x 0, x 1, x 2 with
    | .inl t, .inr (.inl j), .inr (.inr p) => (rawEntry I t j).1.natAbs.testBit p
    | _, _, _ => false
  | _, .denBit, x => match x 0, x 1, x 2 with
    | .inl t, .inr (.inl j), .inr (.inr p) => (rawEntry I t j).2.natAbs.testBit p
    | _, _, _ => false

private theorem foldr_max_le {l : List ℕ} {c : ℕ} (h : ∀ x ∈ l, x ≤ c) : l.foldr max 0 ≤ c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

private theorem le_foldr_max {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

private theorem length_le_maxLen (I : Instance) {r : List (ℤ × ℤ)} (hr : r ∈ I.matrix) :
    r.length ≤ maxLen I :=
  le_foldr_max (List.mem_map_of_mem hr)

/-- The part of the size counting the rows. -/
private theorem rowCost_le (I : Instance) {r : List (ℤ × ℤ)} (hr : r ∈ I.matrix) :
    1 + (r.map fun p => intBits p.1 + intBits p.2).sum ≤ Problem.size I := by
  unfold Problem.size
  have := List.le_sum_of_mem (List.mem_map_of_mem
    (f := fun r : List (ℤ × ℤ) => 1 + (r.map fun p => intBits p.1 + intBits p.2).sum) hr)
  omega

private theorem one_le_natBits (n : ℕ) : 1 ≤ natBits n := le_max_left _ _

private theorem length_le_rowCost (r : List (ℤ × ℤ)) :
    r.length ≤ (r.map fun p => intBits p.1 + intBits p.2).sum := by
  have := List.length_le_sum_of_one_le (r.map fun p => intBits p.1 + intBits p.2)
    (fun i hi => by
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hi
      unfold intBits; omega)
  simpa using this

private theorem numRows_le_size (I : Instance) : numRows I ≤ Problem.size I := by
  unfold numRows Problem.size
  have := List.length_le_sum_of_one_le
    (I.matrix.map fun r : List (ℤ × ℤ) => 1 + (r.map fun p => intBits p.1 + intBits p.2).sum)
    (fun i hi => by
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hi
      omega)
  simp only [List.length_map] at this
  omega

private theorem maxLen_le_size (I : Instance) : maxLen I ≤ Problem.size I :=
  foldr_max_le fun x hx => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    have := rowCost_le I hr
    have := length_le_rowCost r
    omega

private theorem one_le_size (I : Instance) : 1 ≤ Problem.size I := by
  unfold Problem.size
  have := one_le_natBits I.row
  omega

private theorem natAbs_lt_of_mem (I : Instance) {r : List (ℤ × ℤ)} (hr : r ∈ I.matrix)
    {p : ℤ × ℤ} (hp : p ∈ r) :
    p.1.natAbs < 2 ^ Problem.size I ∧ p.2.natAbs < 2 ^ Problem.size I := by
  have h1 := rowCost_le I hr
  have h2 := List.le_sum_of_mem (List.mem_map_of_mem
    (f := fun p : ℤ × ℤ => intBits p.1 + intBits p.2) hp)
  have hb : ∀ z : ℤ, intBits z ≤ Problem.size I → z.natAbs < 2 ^ Problem.size I := by
    intro z hz
    refine Nat.size_le.mp ?_
    have : Nat.size z.natAbs ≤ natBits z.natAbs := le_max_right _ _
    unfold intBits at hz
    omega
  exact ⟨hb _ (by omega), hb _ (by omega)⟩

private theorem rawEntry_cases (I : Instance) (t j : ℕ) :
    rawEntry I t j = (0, 0) ∨ ∃ r ∈ I.matrix, rawEntry I t j ∈ r := by
  unfold rawEntry
  by_cases ht : t < I.matrix.length
  · have hrow : I.matrix.getD t [] = I.matrix[t] := by
      simp [List.getD_eq_getElem?_getD, ht]
    rw [hrow]
    by_cases hj : j < I.matrix[t].length
    · have he : I.matrix[t].getD j (0, 0) = I.matrix[t][j] := by
        simp [List.getD_eq_getElem?_getD, hj]
      rw [he]
      exact Or.inr ⟨_, List.getElem_mem ht, List.getElem_mem hj⟩
    · left
      simp [List.getD_eq_getElem?_getD, hj]
  · have hrow : I.matrix.getD t [] = [] := by
      simp [List.getD_eq_getElem?_getD, ht]
    rw [hrow]
    left
    simp

private theorem rawEntry_lt (I : Instance) (t j : ℕ) :
    (rawEntry I t j).1.natAbs < 2 ^ Problem.size I ∧
      (rawEntry I t j).2.natAbs < 2 ^ Problem.size I := by
  rcases rawEntry_cases I t j with h | ⟨r, hr, hp⟩
  · rw [h]; exact ⟨Nat.two_pow_pos _, Nat.two_pow_pos _⟩
  · exact natAbs_lt_of_mem I hr hp

/-- The encoding of an instance, the same for every effect function. -/
def enc : Encoding Spec.matrixLang Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I => encRel I
  card_le := Encoding.linear_bound (c := 3) fun I => by
    have := numRows_le_size I
    have := maxLen_le_size I
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    omega
  le_card := Encoding.linear_bound (c := 1) fun I => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    omega

/-- The encoding of instances as structures. -/
def encoding (q : Param) : Encoding (L q) Instance := enc

theorem encoding_size (q : Param) : (encoding q).size = Problem.size := rfl

end Encoding

/-! ## Faithfulness -/

section Faithful

open Problem

variable (I : Instance)

/-- The element of the row of index `t`. -/
def rowPt (t : Fin (numRows I)) : enc.Univ I := Sum.inl t

/-- The element of the column of index `j`. -/
def colPt (j : Fin (maxLen I)) : enc.Univ I := Sum.inr (Sum.inl j)

/-- The bit position of place value `2 ^ p`. -/
def posPt (p : Fin (Problem.size I)) : enc.Univ I := Sum.inr (Sum.inr p)

variable {I}

private theorem pt_cases (x : enc.Univ I) :
    (∃ t, x = rowPt I t) ∨ (∃ j, x = colPt I j) ∨ ∃ p, x = posPt I p := by
  rcases x with t | j | p
  · exact Or.inl ⟨t, rfl⟩
  · exact Or.inr (Or.inl ⟨j, rfl⟩)
  · exact Or.inr (Or.inr ⟨p, rfl⟩)

private theorem le_iff_key (x y : enc.Univ I) : MXLe x y ↔ key I x ≤ key I y :=
  decide_eq_true_iff

private theorem key_injective : Function.Injective (key I) := by
  intro x y h
  rcases x with t | j | p <;> rcases y with t' | j' | p' <;> simp only [key] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · have := t.isLt; omega
  · have := t.isLt; omega
  · have := t'.isLt; omega
  · exact congrArg (fun j => Sum.inr (Sum.inl j)) (Fin.ext (by omega))
  · have := j.isLt; omega
  · have := t'.isLt; omega
  · have := j'.isLt; omega
  · exact congrArg (fun p => Sum.inr (Sum.inr p)) (Fin.ext (by omega))

private theorem sel_rowPt (t : Fin (numRows I)) : MXSel (rowPt I t) ↔ I.row = t.1 + 1 :=
  beq_iff_eq

private theorem wellFormed_iff :
    Problem.wellFormed I = true ↔ ∀ r ∈ I.matrix, r.length = numCols I ∧ ∀ p ∈ r, p.2 ≠ 0 := by
  simp [Problem.wellFormed, List.all_eq_true]

private theorem maxLen_eq (hI : Problem.wellFormed I = true) : maxLen I = numCols I := by
  refine le_antisymm (foldr_max_le fun x hx => ?_) ?_
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact ((wellFormed_iff.mp hI) r hr).1.le
  · unfold numCols
    rcases h : I.matrix with _ | ⟨r, rs⟩
    · simp
    · exact length_le_maxLen I (by rw [h]; simp)

private theorem getD_getD (t j : ℕ) (ht : t < I.matrix.length) (hj : j < I.matrix[t].length)
    (d : ℤ × ℤ) : (I.matrix.getD t []).getD j d = I.matrix[t][j] := by
  simp [List.getD_eq_getElem?_getD, ht, hj]

private theorem row_length (hI : Problem.wellFormed I = true) (t : ℕ) (ht : t < I.matrix.length) :
    I.matrix[t].length = numCols I :=
  ((wellFormed_iff.mp hI) _ (List.getElem_mem ht)).1

private theorem rawEntry_den_ne (hI : Problem.wellFormed I = true) (t : Fin (numRows I))
    (j : Fin (maxLen I)) : (rawEntry I t j).2 ≠ 0 := by
  have ht : (t : ℕ) < I.matrix.length := t.isLt
  have hj : (j : ℕ) < I.matrix[(t : ℕ)].length := by
    rw [row_length hI _ ht, ← maxLen_eq hI]; exact j.isLt
  unfold rawEntry
  rw [getD_getD _ _ ht hj]
  exact ((wellFormed_iff.mp hI) _ (List.getElem_mem ht)).2 _ (List.getElem_mem hj)

private theorem entry_eq (hI : Problem.wellFormed I = true) (t : Fin (numRows I))
    (j : Fin (numCols I)) : entry I t j = ratOf (rawEntry I t j) := by
  have ht : (t : ℕ) < I.matrix.length := t.isLt
  have hj : (j : ℕ) < I.matrix[(t : ℕ)].length := by
    rw [row_length hI _ ht]; exact j.isLt
  unfold entry rawEntry
  rw [getD_getD _ _ ht hj, getD_getD _ _ ht hj]

/-- The encoding of a well-formed instance is well-formed. -/
theorem enc_wf (hI : Problem.wellFormed I = true) : WF (enc.Univ I) := by
  refine ⟨fun x => (le_iff_key x x).mpr le_rfl, fun x y z hxy hyz => ?_,
    fun x y hxy hyx => ?_, fun x y => ?_, fun x => ?_, fun x hx => ?_, fun x y hx hy => ?_,
    fun x y h => ?_, fun x y h => ?_, fun x y z h => ?_, fun x y z h => ?_, fun x y hx hy => ?_⟩
  · exact (le_iff_key x z).mpr (le_trans ((le_iff_key x y).mp hxy) ((le_iff_key y z).mp hyz))
  · exact key_injective (le_antisymm ((le_iff_key x y).mp hxy) ((le_iff_key y x).mp hyx))
  · rw [le_iff_key, le_iff_key]; exact le_total _ _
  · rcases pt_cases x with ⟨t, rfl⟩ | ⟨j, rfl⟩ | ⟨p, rfl⟩
    · exact Or.inl ⟨rfl, Bool.noConfusion, Bool.noConfusion⟩
    · exact Or.inr (Or.inl ⟨Bool.noConfusion, rfl, Bool.noConfusion⟩)
    · exact Or.inr (Or.inr ⟨Bool.noConfusion, Bool.noConfusion, rfl⟩)
  · rcases pt_cases x with ⟨t, rfl⟩ | ⟨j, rfl⟩ | ⟨p, rfl⟩
    · rfl
    · exact Bool.noConfusion hx
    · exact Bool.noConfusion hx
  · rcases pt_cases x with ⟨t, rfl⟩ | ⟨j, rfl⟩ | ⟨p, rfl⟩ <;>
      try exact Bool.noConfusion hx
    rcases pt_cases y with ⟨t', rfl⟩ | ⟨j', rfl⟩ | ⟨p', rfl⟩ <;>
      try exact Bool.noConfusion hy
    rw [sel_rowPt] at hx hy
    exact congrArg (rowPt I) (Fin.ext (by omega))
  · rcases pt_cases x with ⟨t, rfl⟩ | ⟨j, rfl⟩ | ⟨p, rfl⟩ <;>
      rcases pt_cases y with ⟨t', rfl⟩ | ⟨j', rfl⟩ | ⟨p', rfl⟩ <;>
      first | exact Bool.noConfusion h | exact ⟨rfl, rfl⟩
  · rcases pt_cases x with ⟨t, rfl⟩ | ⟨j, rfl⟩ | ⟨p, rfl⟩ <;>
      rcases pt_cases y with ⟨t', rfl⟩ | ⟨j', rfl⟩ | ⟨p', rfl⟩ <;>
      first | exact Bool.noConfusion h | exact ⟨rfl, rfl⟩
  · rcases pt_cases x with ⟨t, rfl⟩ | ⟨j, rfl⟩ | ⟨p, rfl⟩ <;>
      rcases pt_cases y with ⟨t', rfl⟩ | ⟨j', rfl⟩ | ⟨p', rfl⟩ <;>
      rcases pt_cases z with ⟨t'', rfl⟩ | ⟨j'', rfl⟩ | ⟨p'', rfl⟩ <;>
      first | exact Bool.noConfusion h | exact ⟨rfl, rfl, rfl⟩
  · rcases pt_cases x with ⟨t, rfl⟩ | ⟨j, rfl⟩ | ⟨p, rfl⟩ <;>
      rcases pt_cases y with ⟨t', rfl⟩ | ⟨j', rfl⟩ | ⟨p', rfl⟩ <;>
      rcases pt_cases z with ⟨t'', rfl⟩ | ⟨j'', rfl⟩ | ⟨p'', rfl⟩ <;>
      first | exact Bool.noConfusion h | exact ⟨rfl, rfl, rfl⟩
  · rcases pt_cases x with ⟨t, rfl⟩ | ⟨j, rfl⟩ | ⟨p, rfl⟩ <;>
      try exact Bool.noConfusion hx
    rcases pt_cases y with ⟨t', rfl⟩ | ⟨j', rfl⟩ | ⟨p', rfl⟩ <;>
      try exact Bool.noConfusion hy
    have hne : (rawEntry I t j').2.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (rawEntry_den_ne hI t j')
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hne
    have hlt : i < Problem.size I := by
      have h1 := Nat.ge_two_pow_of_testBit hi
      have h2 := (rawEntry_lt I t j').2
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt h1 h2)
    exact ⟨posPt I ⟨i, hlt⟩, rfl, hi⟩

/-- An encoded structure that is well-formed comes from a well-formed instance. -/
theorem wellFormed_of_enc (h : WF (enc.Univ I)) : Problem.wellFormed I = true := by
  have hden : ∀ (t : Fin (numRows I)) (j : Fin (maxLen I)), (rawEntry I t j).2 ≠ 0 := by
    intro t j hz
    obtain ⟨z, -, hz'⟩ := h.2.2.2.2.2.2.2.2.2.2.2 (rowPt I t) (colPt I j) rfl rfl
    rcases pt_cases z with ⟨t', rfl⟩ | ⟨j', rfl⟩ | ⟨p, rfl⟩
    · exact Bool.noConfusion hz'
    · exact Bool.noConfusion hz'
    · have : (rawEntry I t j).2.natAbs.testBit p = true := hz'
      rw [hz] at this
      simp at this
  have hlen : ∀ (t : ℕ) (ht : t < I.matrix.length), I.matrix[t].length = maxLen I := by
    intro t ht
    refine le_antisymm (length_le_maxLen I (List.getElem_mem ht)) ?_
    by_contra hlt
    rw [not_le] at hlt
    have := hden ⟨t, ht⟩ ⟨I.matrix[t].length, hlt⟩
    simp [rawEntry, List.getD_eq_getElem?_getD, ht] at this
  rw [wellFormed_iff]
  intro r hr
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hr
  have hc : numCols I = maxLen I := by
    unfold numCols
    rcases hm : I.matrix with _ | ⟨r₀, rs⟩
    · simp [hm] at ht
    · have := hlen 0 (by rw [hm]; simp)
      simp only [hm, List.getElem_cons_zero] at this
      simpa using this
  refine ⟨by rw [hc, hlen t ht], fun p hp => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
  have := hden ⟨t, ht⟩ ⟨j, by rw [← hlen t ht]; exact hj⟩
  simpa [rawEntry, List.getD_eq_getElem?_getD, ht, hj] using this

/-- The rows of the encoding are enumerated by their index. -/
noncomputable def rowEquiv : Fin (numRows I) ≃ Rows (enc.Univ I) :=
  Equiv.ofBijective (fun t => ⟨rowPt I t, rfl⟩) ⟨fun t t' h =>
    Sum.inl_injective (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      rcases pt_cases x with ⟨t, rfl⟩ | ⟨j, rfl⟩ | ⟨p, rfl⟩
      · exact ⟨t, rfl⟩
      · exact Bool.noConfusion hx
      · exact Bool.noConfusion hx⟩

/-- The columns of the encoding of a well-formed instance are enumerated by their index. -/
noncomputable def colEquiv (hI : Problem.wellFormed I = true) :
    Fin (numCols I) ≃ Cols (enc.Univ I) :=
  Equiv.ofBijective (fun j => ⟨colPt I (Fin.cast (maxLen_eq hI).symm j), rfl⟩) ⟨fun j j' h => by
    have := Sum.inl_injective (Sum.inr_injective (congrArg Subtype.val h))
    exact Fin.ext (by simpa [Fin.ext_iff] using this), fun ⟨x, hx⟩ => by
      rcases pt_cases x with ⟨t, rfl⟩ | ⟨j, rfl⟩ | ⟨p, rfl⟩
      · exact Bool.noConfusion hx
      · exact ⟨Fin.cast (maxLen_eq hI) j, rfl⟩
      · exact Bool.noConfusion hx⟩

private theorem binEnum : BinEnum (MXLe (A := enc.Univ I)) MXPos (posPt I) where
  injective p p' h := Sum.inr_injective (Sum.inr_injective h)
  posn_iff q := by
    rcases pt_cases q with ⟨t, rfl⟩ | ⟨j, rfl⟩ | ⟨p, rfl⟩
    · exact iff_of_false Bool.noConfusion (fun ⟨p, hp⟩ => Sum.inl_ne_inr hp)
    · exact iff_of_false Bool.noConfusion (fun ⟨p, hp⟩ => Sum.inl_ne_inr (Sum.inr_injective hp))
    · exact iff_of_true rfl ⟨p, rfl⟩
  le_iff p p' := by
    rw [le_iff_key, Fin.le_def]
    simp only [posPt, key]
    omega

private theorem int_of_sign (z : ℤ) :
    (if z < 0 then -((z.natAbs : ℕ) : ℚ) else ((z.natAbs : ℕ) : ℚ)) = (z : ℚ) := by
  have h : ((z.natAbs : ℕ) : ℚ) = |(z : ℚ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [h]
  split_ifs with hz
  · rw [abs_of_neg (by exact_mod_cast hz), neg_neg]
  · rw [abs_of_nonneg (by exact_mod_cast (not_lt.mp hz))]

private theorem sInt_enc (t : Fin (numRows I)) (j : Fin (maxLen I))
    (Rn : Spec.matrixLang.Relations 2) (Rb : Spec.matrixLang.Relations 3) (f : ℤ × ℤ → ℤ)
    (hn : RelMap Rn ![rowPt I t, colPt I j] ↔ f (rawEntry I t j) < 0)
    (hb : ∀ p, RelMap Rb ![rowPt I t, colPt I j, posPt I p] ↔
      (f (rawEntry I t j)).natAbs.testBit p = true)
    (hlt : (f (rawEntry I t j)).natAbs < 2 ^ Problem.size I) :
    sInt (RelMap Rn ![rowPt I t, colPt I j]) (fun p => RelMap Rb ![rowPt I t, colPt I j, p]) =
      (f (rawEntry I t j) : ℚ) := by
  rw [← int_of_sign, ← binEnum.binNum_eq_of_testBit _ hlt
    (fun p => RelMap Rb ![rowPt I t, colPt I j, p]) hb, sInt]
  simp only [hn]

private theorem sVal_enc (t : Fin (numRows I)) (j : Fin (maxLen I)) :
    sVal (rowPt I t) (colPt I j) = ratOf (rawEntry I t j) := by
  unfold ratOf
  show sInt (RelMap mxNumNeg ![rowPt I t, colPt I j])
      (fun p => RelMap mxNumBit ![rowPt I t, colPt I j, p]) /
    sInt (RelMap mxDenNeg ![rowPt I t, colPt I j])
      (fun p => RelMap mxDenBit ![rowPt I t, colPt I j, p]) = _
  rw [sInt_enc t j mxNumNeg mxNumBit Prod.fst decide_eq_true_iff (fun _ => Iff.rfl)
      (rawEntry_lt I t j).1,
    sInt_enc t j mxDenNeg mxDenBit Prod.snd decide_eq_true_iff (fun _ => Iff.rfl)
      (rawEntry_lt I t j).2]

/-- On a well-formed instance, the problem counts what `Problem.count` counts. -/
theorem sCount_enc (q : Param) (hI : Problem.wellFormed I = true) :
    count q I = sCount (enc.Univ I) q := by
  rw [count_eq_aCount I q hI]
  refine aCount_congr (rowEquiv (I := I)) (colEquiv hI) q ?_ ?_ ?_
  · intro a b
    change a < b ↔ MXLe (rowPt I a) (rowPt I b) ∧ rowPt I a ≠ rowPt I b
    rw [le_iff_key]
    simp only [rowPt, key]
    constructor
    · intro h
      exact ⟨Fin.lt_def.mp h |>.le, fun he => absurd (Sum.inl_injective he) h.ne⟩
    · rintro ⟨h1, h2⟩
      exact Fin.lt_def.mpr (lt_of_le_of_ne h1 (fun he => h2 (congrArg Sum.inl (Fin.ext he))))
  · intro a
    exact (sel_rowPt a).symm
  · intro r c
    change entry I r c = sVal (rowPt I r) (colPt I _)
    rw [sVal_enc, entry_eq hI]
    rfl

end Faithful

/-- The encoding is faithful: on every instance, the problem restricted to the well-formed
structures counts what `Problem.count` counts. -/
theorem faithful (q : Problem.Param) :
    (encoding q).CountFaithful (Problem.count q) ((problem q).restrict (wfSentence q)) := by
  intro I
  by_cases hI : Problem.wellFormed I = true
  · have hW : (encoding q).Univ I ⊨ wfSentence q := (realize_wfSentence q _).mpr (enc_wf hI)
    rw [CountingProblem.restrict_of_realize _ _ _ hW]
    exact sCount_enc q hI
  · have hW : ¬ (encoding q).Univ I ⊨ wfSentence q := fun h =>
      hI (wellFormed_of_enc ((realize_wfSentence q _).mp h))
    rw [CountingProblem.restrict_of_not_realize _ _ _ hW]
    simp [Problem.count, hI]

/-! ## The decoder -/

section Decoder

open Problem

variable (S : FinPresentation Spec.matrixLang)

instance : DecidablePred (MXRow (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool mxRow ![a] = true))

instance : DecidablePred (MXCol (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool mxCol ![a] = true))

instance : DecidablePred (MXPos (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool mxPos ![a] = true))

instance : DecidablePred (MXSel (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool mxSel ![a] = true))

instance : DecidableRel (MXLe (A := Fin S.card)) :=
  fun a b => inferInstanceAs (Decidable (S.relBool mxLe ![a, b] = true))

instance : DecidableRel (MXNumNeg (A := Fin S.card)) :=
  fun a b => inferInstanceAs (Decidable (S.relBool mxNumNeg ![a, b] = true))

instance : DecidableRel (MXDenNeg (A := Fin S.card)) :=
  fun a b => inferInstanceAs (Decidable (S.relBool mxDenNeg ![a, b] = true))

instance (a b c : Fin S.card) : Decidable (MXNumBit a b c) :=
  inferInstanceAs (Decidable (S.relBool mxNumBit ![a, b, c] = true))

instance (a b c : Fin S.card) : Decidable (MXDenBit a b c) :=
  inferInstanceAs (Decidable (S.relBool mxDenBit ![a, b, c] = true))

set_option synthInstance.maxSize 2048 in
instance : Decidable (WF (Fin S.card)) := by
  unfold WF
  infer_instance

/-- The rows of a presentation, sorted by the linear order. -/
def rowsL : List (Fin S.card) :=
  ((List.finRange S.card).filter fun a => decide (MXRow a)).mergeSort
    fun a b => decide (MXLe a b)

/-- The columns of a presentation. -/
def colsL : List (Fin S.card) := (List.finRange S.card).filter fun a => decide (MXCol a)

/-- The number written in binary by a set of bit positions, as a computation. -/
def numB (b : Fin S.card → Prop) [DecidablePred b] : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p => MXPos p ∧ b p),
    2 ^ (Finset.univ.filter fun q => MXPos q ∧ MXLe q p ∧ q ≠ p).card

/-- The integer of sign `neg` and absolute value written by the set `b` of bit positions. -/
def intB (neg : Prop) [Decidable neg] (b : Fin S.card → Prop) [DecidablePred b] : ℤ :=
  if neg then -(numB S b : ℤ) else (numB S b : ℤ)

/-- The pair of integers of the entry in row `r` and column `c`. -/
def entryB (r c : Fin S.card) : ℤ × ℤ :=
  (intB S (MXNumNeg r c) (MXNumBit r c), intB S (MXDenNeg r c) (MXDenBit r c))

/-- The instance read off a presentation: the rows in the order of the presentation, each with
its entries in the order in which `colsL` lists the columns, and the number of the selected
row (`0` if no row is selected). -/
def decInst : Instance where
  matrix := (rowsL S).map fun r => (colsL S).map fun c => entryB S r c
  row := match (rowsL S).findIdx? (fun a => decide (MXSel a)) with
    | some t => t + 1
    | none => 0

/-- The decoder: the instance read off a well-formed presentation, and nothing otherwise. -/
def dec : Option Instance := if decide (WF (Fin S.card)) then some (decInst S) else none

variable {S}

private theorem numB_eq (b : Fin S.card → Prop) [DecidablePred b] :
    numB S b = binNum MXLe MXPos b := by
  rw [binNum, show {p | MXPos p ∧ b p} = ↑(Finset.univ.filter fun p => MXPos p ∧ b p) by
    ext p; simp, finsum_mem_coe_finset]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [bitRank, show {q | MXPos q ∧ MXLe q p ∧ q ≠ p}
    = ↑(Finset.univ.filter fun q => MXPos q ∧ MXLe q p ∧ q ≠ p) by ext q; simp,
    Set.ncard_coe_finset]

private theorem intB_eq (neg : Prop) [Decidable neg] (b : Fin S.card → Prop) [DecidablePred b] :
    ((intB S neg b : ℤ) : ℚ) = sInt neg b := by
  by_cases h : neg <;> simp [intB, sInt, h, numB_eq]

private theorem ratOf_entryB (r c : Fin S.card) : ratOf (entryB S r c) = sVal r c := by
  simp only [ratOf, entryB, intB_eq, sVal]

private theorem mem_rowsL (a : Fin S.card) : a ∈ rowsL S ↔ MXRow a := by
  rw [rowsL, (List.mergeSort_perm _ _).mem_iff]
  simp

private theorem nodup_rowsL : (rowsL S).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr ((List.nodup_finRange _).filter _)

private theorem mem_colsL (a : Fin S.card) : a ∈ colsL S ↔ MXCol a := by
  simp [colsL]

private theorem nodup_colsL : (colsL S).Nodup := (List.nodup_finRange _).filter _

private theorem lt_rowsL (hW : WF (Fin S.card)) (i j : ℕ) (hi : i < (rowsL S).length)
    (hj : j < (rowsL S).length) :
    i < j ↔ MXLe (rowsL S)[i] (rowsL S)[j] ∧ (rowsL S)[i] ≠ (rowsL S)[j] := by
  have hsort : (rowsL S).Pairwise fun a b => decide (MXLe a b) = true :=
    List.pairwise_mergeSort
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; exact hW.2.1 a b c hab hbc)
      (fun a b => by simpa using hW.2.2.2.1 a b) _
  have hne : ∀ {i j} (hi : i < (rowsL S).length) (hj : j < (rowsL S).length),
      (rowsL S)[i] = (rowsL S)[j] ↔ i = j := fun _ _ => nodup_rowsL.getElem_inj_iff
  have hle : ∀ i j (hi : i < (rowsL S).length) (hj : j < (rowsL S).length), i < j →
      MXLe (rowsL S)[i] (rowsL S)[j] := fun i j hi hj hij => by
    simpa using List.pairwise_iff_getElem.mp hsort i j hi hj hij
  constructor
  · intro h
    exact ⟨hle i j hi hj h, fun he => absurd ((hne hi hj).mp he) h.ne⟩
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy i j with h | rfl | h
    · exact h
    · exact absurd rfl h2
    · exact absurd (hW.2.2.1 _ _ h1 (hle j i hj hi h)) h2

private theorem row_decInst (hW : WF (Fin S.card)) (t : ℕ) (ht : t < (rowsL S).length) :
    (decInst S).row = t + 1 ↔ MXSel (rowsL S)[t] := by
  simp only [decInst]
  split
  · next k hk =>
    obtain ⟨hk', hsel, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hk
    simp only [decide_eq_true_eq] at hsel
    constructor
    · intro h
      obtain rfl : k = t := by omega
      exact hsel
    · intro h
      have := hW.2.2.2.2.2.2.1 _ _ h hsel
      rw [nodup_rowsL.getElem_inj_iff] at this
      omega
  · next hk =>
    have := List.findIdx?_eq_none_iff.mp hk _ (List.getElem_mem ht)
    simp only [decide_eq_false_iff_not] at this
    exact iff_of_false (by omega) this

private theorem numRows_decInst : numRows (decInst S) = (rowsL S).length := by
  simp [numRows, decInst]

private theorem numCols_decInst (h : 0 < (rowsL S).length) :
    numCols (decInst S) = (colsL S).length := by
  unfold numCols decInst
  rcases hr : rowsL S with _ | ⟨r, rs⟩
  · simp [hr] at h
  · simp

private theorem matrix_getElem (t : ℕ) (ht : t < (decInst S).matrix.length) :
    (decInst S).matrix[t] = (colsL S).map fun c => entryB S ((rowsL S)[t]'(by
      simpa [decInst] using ht)) c := by
  simp [decInst]

private theorem den_ne (hW : WF (Fin S.card)) (r c : Fin S.card) (hr : MXRow r) (hc : MXCol c) :
    (entryB S r c).2 ≠ 0 := by
  obtain ⟨z, hz, hb⟩ := hW.2.2.2.2.2.2.2.2.2.2.2 r c hr hc
  have hpos : 0 < numB S (MXDenBit r c) := by
    refine Finset.sum_pos (fun _ _ => by positivity) ⟨z, ?_⟩
    simp [hz, hb]
  simp only [entryB, intB]
  split_ifs <;> omega

private theorem wellFormed_decInst (hW : WF (Fin S.card)) :
    Problem.wellFormed (decInst S) = true := by
  simp only [Problem.wellFormed, List.all_eq_true, Bool.and_eq_true, beq_iff_eq,
    bne_iff_ne, ne_eq]
  intro r hr
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
  refine ⟨?_, fun p hp => ?_⟩
  · rw [numCols_decInst (List.length_pos_of_mem ha), List.length_map]
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
    exact den_ne hW a c ((mem_rowsL a).mp ha) ((mem_colsL c).mp hc)

private theorem rows_lt (t : Fin (numRows (decInst S))) : t.1 < (rowsL S).length := by
  rw [← numRows_decInst]; exact t.isLt

/-- The rows of the decoded instance are the rows of the presentation. -/
noncomputable def decRowEquiv : Fin (numRows (decInst S)) ≃ Rows (Fin S.card) :=
  Equiv.ofBijective
    (fun t => ⟨(rowsL S)[t.1]'(rows_lt t), (mem_rowsL _).mp (List.getElem_mem _)⟩)
    ⟨fun t t' h => Fin.ext (nodup_rowsL.getElem_inj_iff.mp (congrArg Subtype.val h)),
      fun ⟨a, ha⟩ => by
        obtain ⟨i, hi, he⟩ := List.getElem_of_mem ((mem_rowsL a).mpr ha)
        exact ⟨⟨i, by rw [numRows_decInst]; exact hi⟩, Subtype.ext he⟩⟩

private theorem cols_lt (h : 0 < (rowsL S).length) (j : Fin (numCols (decInst S))) :
    j.1 < (colsL S).length := by
  rw [← numCols_decInst h]; exact j.isLt

/-- The columns of the decoded instance are the columns of the presentation. -/
noncomputable def decColEquiv (h : 0 < (rowsL S).length) :
    Fin (numCols (decInst S)) ≃ Cols (Fin S.card) :=
  Equiv.ofBijective
    (fun j => ⟨(colsL S)[j.1]'(cols_lt h j), (mem_colsL _).mp (List.getElem_mem _)⟩)
    ⟨fun j j' h' => Fin.ext (nodup_colsL.getElem_inj_iff.mp (congrArg Subtype.val h')),
      fun ⟨a, ha⟩ => by
        obtain ⟨i, hi, he⟩ := List.getElem_of_mem ((mem_colsL a).mpr ha)
        exact ⟨⟨i, by rw [numCols_decInst h]; exact hi⟩, Subtype.ext he⟩⟩

private theorem entry_decInst (t : ℕ) (ht : t < (rowsL S).length) (j : ℕ)
    (hj : j < (colsL S).length) :
    entry (decInst S) t j = sVal (rowsL S)[t] (colsL S)[j] := by
  rw [← ratOf_entryB]
  simp [entry, decInst, List.getD_eq_getElem?_getD, ht, hj]

/-- The decoded instance has the count of the presentation. -/
theorem dec_sound (q : Param) (I : Instance) (hI : I ∈ dec S) :
    count q I = sCount (Fin S.card) q := by
  unfold dec at hI
  split_ifs at hI with hW
  · rw [Option.mem_def, Option.some_inj] at hI
    subst hI
    rw [decide_eq_true_eq] at hW
    rw [count_eq_aCount _ q (wellFormed_decInst hW)]
    by_cases hn : (rowsL S).length = 0
    · have : IsEmpty (Fin (numRows (decInst S))) := by
        rw [numRows_decInst, hn]; infer_instance
      have : IsEmpty (Rows (Fin S.card)) :=
        ⟨fun ⟨a, ha⟩ => by
          have := (mem_rowsL a).mpr ha
          rw [List.length_eq_zero_iff] at hn
          simp [hn] at this⟩
      rw [aCount_of_isEmpty, sCount, aCount_of_isEmpty]
    · have hpos : 0 < (rowsL S).length := Nat.pos_of_ne_zero hn
      refine aCount_congr decRowEquiv (decColEquiv hpos) q ?_ ?_ ?_
      · intro a b
        exact (Fin.lt_def).trans (lt_rowsL hW a b (rows_lt a) (rows_lt b))
      · intro a
        exact row_decInst hW a (rows_lt a)
      · intro r c
        exact entry_decInst r (rows_lt r) c (cols_lt hpos c)
  · simp at hI

theorem dec_total (S : FinPresentation Spec.matrixLang) (hW : WF (Fin S.card)) :
    (dec S).isSome := by
  simp [dec, hW]

end Decoder

/-- The decoding of well-formed structures into instances. -/
def decoding (q : Problem.Param) :
    CountDecoding (L q) (wellFormed q) (Problem.count q) (problem q) where
  dec := dec
  sound _ I hI := dec_sound q I hI
  total S _ hW := dec_total S ((realize_wfSentence q _).mp hW)

end Spec

/-- **Corollary 11**, for the uniform distribution on `{0,1}^m`: for each effect function,
`EXP⟨r_Sum, e⟩` on well-formed structures is `#P`-hard under one-call reductions. -/
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.SharpP.OneCallHard ((Spec.problem q).restrict (Spec.wfSentence q))
