import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Numbers.Unary

/-!
# MCS Assessment with `z = O(n)` on finite structures

The vocabulary `Spec.L`, the decision problem `Spec.problem` (MCS Assessment
read on a finite structure), the well-formedness sentence `Spec.wfSentence`,
the encoding `Spec.encoding` of `Problem.Instance`, its faithfulness, and the
decoding `Spec.decoding` of well-formed structures. `MainStatement` states
Corollary 3 of Buzzega, Conte, Kobayashi, Kurita, Punzi (PODS 2025).

A structure carries:

* string elements (`str`), each with its positions (`pos t p`), ordered by
  `lt`, every position labelled by a symbol element (`lab p s`, `sym s`);
* bit-position elements (`bpos`), ordered by `bitLt`, and the binary name of
  every symbol (`bit s j`: digit `j` of the symbol is `1`);
* a marked set (`thr`) whose cardinality `k` is the threshold in the form
  `z + 1`: the question is whether there are at least `k` maximal common
  subsequences, with `k ≤ n + 1`.

See `Spec.NOTES.md` for the encoding and its choices.
-/

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-! ### The vocabulary -/

/-- The relation symbols of the vocabulary of string sets. -/
inductive Rel : ℕ → Type
  /-- `str t`: `t` is an input string. -/
  | str : Rel 1
  /-- `pos t p`: `p` is a position of the string `t`. -/
  | pos : Rel 2
  /-- `lt p q`: position `p` comes strictly before position `q`. -/
  | lt : Rel 2
  /-- `lab p s`: position `p` carries the symbol `s`. -/
  | lab : Rel 2
  /-- `sym s`: `s` is a symbol of the alphabet. -/
  | sym : Rel 1
  /-- `bpos j`: `j` is a bit position. -/
  | bpos : Rel 1
  /-- `bit s j`: the binary digit of place `j` of the symbol `s` is `1`. -/
  | bit : Rel 2
  /-- `bitLt j j'`: bit position `j` has a smaller place value than `j'`. -/
  | bitLt : Rel 2
  /-- `thr c`: `c` belongs to the marked set whose cardinality is the
  threshold `z + 1`. -/
  | thr : Rel 1
  deriving DecidableEq

/-- The relational vocabulary of string sets with a threshold. -/
def L : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

instance : L.IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-! ### Reading the symbols off a structure -/

/-- The symbol `str`, at its arity. -/
def rStr : L.Relations 1 := Rel.str
/-- The symbol `pos`, at its arity. -/
def rPos : L.Relations 2 := Rel.pos
/-- The symbol `lt`, at its arity. -/
def rLt : L.Relations 2 := Rel.lt
/-- The symbol `lab`, at its arity. -/
def rLab : L.Relations 2 := Rel.lab
/-- The symbol `sym`, at its arity. -/
def rSym : L.Relations 1 := Rel.sym
/-- The symbol `bpos`, at its arity. -/
def rBpos : L.Relations 1 := Rel.bpos
/-- The symbol `bit`, at its arity. -/
def rBit : L.Relations 2 := Rel.bit
/-- The symbol `bitLt`, at its arity. -/
def rBitLt : L.Relations 2 := Rel.bitLt
/-- The symbol `thr`, at its arity. -/
def rThr : L.Relations 1 := Rel.thr

section Shorthands

variable {A : Type} [L.Structure A]

/-- `t` is a string. -/
def IsStr (t : A) : Prop := RelMap rStr ![t]
/-- `p` is a position of `t`. -/
def IsPos (t p : A) : Prop := RelMap rPos ![t, p]
/-- Position `p` precedes position `q`. -/
def Lt (p q : A) : Prop := RelMap rLt ![p, q]
/-- Position `p` carries symbol `s`. -/
def Lab (p s : A) : Prop := RelMap rLab ![p, s]
/-- `s` is a symbol. -/
def IsSym (s : A) : Prop := RelMap rSym ![s]
/-- `j` is a bit position. -/
def IsBpos (j : A) : Prop := RelMap rBpos ![j]
/-- Digit `j` of the binary name of symbol `s` is `1`. -/
def Bit (s j : A) : Prop := RelMap rBit ![s, j]
/-- Bit position `j` has a smaller place value than `j'`. -/
def BitLt (j j' : A) : Prop := RelMap rBitLt ![j, j']
/-- `c` is in the threshold set. -/
def IsThr (c : A) : Prop := RelMap rThr ![c]

end Shorthands

/-! ### The problem on structures -/

section Semantics

variable {A : Type} [L.Structure A]

/-- The list `X` of elements is a subsequence of the string `t`: there are
positions `p₀, …, p_{m-1}` of `t`, strictly increasing for `lt`, the position
`pᵢ` carrying the symbol `X[i]`. -/
def Embeds (t : A) (X : List A) : Prop :=
  ∃ f : Fin X.length → A, (∀ i, IsPos t (f i)) ∧ (∀ i j, i < j → Lt (f i) (f j)) ∧
    ∀ i, Lab (f i) (X.get i)

/-- `X` is a common subsequence of all strings of the structure. -/
def IsCommon (X : List A) : Prop := ∀ t, IsStr t → Embeds t X

/-- `X` is a maximal common subsequence: no common subsequence other than `X`
has `X` as a subsequence. -/
def IsMCS (X : List A) : Prop := IsCommon X ∧ ∀ Y, IsCommon Y → X.Sublist Y → Y = X

variable (A) in
/-- The threshold `k`, the cardinality of the marked set; it stands for
`z + 1`. -/
noncomputable def thrCard : ℕ := {c : A | IsThr c}.ncard

/-- The length of the string `t`: its number of positions. -/
noncomputable def strLen (t : A) : ℕ := {p : A | IsPos t p}.ncard

variable (A) in
/-- MCS Assessment on a structure, with threshold `k = z + 1`: the bound
`z ≤ n` reads `k ≤ 1 ∨ k ≤ |t| + 1` for some string `t`, and “more than `z`
MCSs” reads “at least `k` pairwise distinct MCSs”. -/
def Holds : Prop :=
  (thrCard A ≤ 1 ∨ ∃ t : A, IsStr t ∧ thrCard A ≤ strLen t + 1) ∧
    ∃ F : Finset (List A), thrCard A ≤ F.card ∧ ∀ X ∈ F, IsMCS X

end Semantics

section Invariance

variable {A B : Type} [L.Structure A] [L.Structure B]

private theorem embeds_map (e : A ≃[L] B) (t : A) (X : List A) :
    Embeds t X → Embeds (e t) (X.map e) := by
  rintro ⟨f, hpos, hlt, hlab⟩
  refine ⟨fun i => e (f (i.cast (by simp))), fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
  · exact (relMap_equiv₂ e rPos _ _).mp (hpos _)
  · exact (relMap_equiv₂ e rLt _ _).mp (hlt _ _ hij)
  · have := (relMap_equiv₂ e rLab _ _).mp (hlab (i.cast (by simp)))
    simpa [Lab] using this

private theorem holds_map (e : A ≃[L] B) : Holds A → Holds B := by
  have hstr : ∀ a, IsStr a ↔ IsStr (e a) := fun a => relMap_equiv₁ e rStr a
  have hcomm : ∀ X : List A, IsCommon X → IsCommon (X.map e) := by
    intro X hX t ht
    have := embeds_map e (e.symm t) X (hX _ ((hstr _).mpr (by simpa using ht)))
    simpa using this
  have hcomm' : ∀ Y : List B, IsCommon Y → IsCommon (Y.map e.symm) := by
    intro Y hY t ht
    have := embeds_map e.symm (e t) Y (hY _ ((hstr _).mp ht))
    simpa using this
  have hthr : thrCard A = thrCard B :=
    ncard_setOf_equiv e.toEquiv fun a => relMap_equiv₁ e rThr a
  have hlen : ∀ t, strLen t = strLen (e t) := fun t =>
    ncard_setOf_equiv e.toEquiv fun a => relMap_equiv₂ e rPos t a
  have hinj : Function.Injective (List.map e) := List.map_injective_iff.mpr e.injective
  rintro ⟨hn, F, hF, hmcs⟩
  refine ⟨?_, F.map ⟨_, hinj⟩, by simpa [← hthr] using hF, ?_⟩
  · rcases hn with h | ⟨t, ht, h⟩
    · exact Or.inl (hthr ▸ h)
    · exact Or.inr ⟨e t, (hstr t).mp ht, by rw [← hthr, ← hlen]; exact h⟩
  · intro Y hY
    obtain ⟨X, hX, rfl⟩ := Finset.mem_map.mp hY
    obtain ⟨hc, hmax⟩ := hmcs X hX
    refine ⟨hcomm X hc, fun Z hZ hsub => ?_⟩
    have h1 : Z.map e.symm = X := by
      refine hmax _ (hcomm' Z hZ) ?_
      have hid : (⇑e.symm ∘ ⇑e) = id := funext fun a => by simp
      have := hsub.map e.symm
      simpa [hid] using this
    rw [← h1]
    change Z = List.map e (List.map e.symm Z)
    rw [List.map_map]
    have hid' : (⇑e ∘ ⇑e.symm) = id := funext fun a => by simp
    simp [hid']

end Invariance

/-- MCS Assessment (Problem 4), with the restriction `z = O(n)` as the bound
`z ≤ n`, on finite structures of `Spec.L`: see `Spec.Holds`. -/
def problem : DecisionProblem L where
  Holds := fun A _ => Holds A
  iso_invariant := fun e => ⟨holds_map e, by
    intro h
    exact holds_map e.symm h⟩

/-! ### Well-formedness -/

section WellFormed

variable (A : Type) [L.Structure A]

/-- Well-formedness, as a Lean proposition: on the positions of each string,
`lt` is a strict linear order; each position of a string carries exactly one
label, and labels are symbols; on the bit positions, `bitLt` is a strict
linear order; distinct symbols have distinct binary names. -/
def WF : Prop :=
  (∀ t p : A, IsStr t → IsPos t p → ¬Lt p p) ∧
  (∀ t p q r : A, IsStr t → IsPos t p → IsPos t q → IsPos t r → Lt p q → Lt q r → Lt p r) ∧
  (∀ t p q : A, IsStr t → IsPos t p → IsPos t q → Lt p q ∨ p = q ∨ Lt q p) ∧
  (∀ t p : A, IsStr t → IsPos t p → ∃ s, Lab p s ∧ ∀ s', Lab p s' → s' = s) ∧
  (∀ p s : A, Lab p s → IsSym s) ∧
  (∀ j : A, IsBpos j → ¬BitLt j j) ∧
  (∀ j j' j'' : A, IsBpos j → IsBpos j' → IsBpos j'' → BitLt j j' → BitLt j' j'' →
    BitLt j j'') ∧
  (∀ j j' : A, IsBpos j → IsBpos j' → BitLt j j' ∨ j = j' ∨ BitLt j' j) ∧
  (∀ s s' : A, IsSym s → IsSym s' → s ≠ s' → ∃ j, IsBpos j ∧ ¬(Bit s j ↔ Bit s' j))

end WellFormed

/-- `lt` is irreflexive on the positions of each string. -/
def wfIrrefl : L.Sentence :=
  ∀' ∀' (rStr.boundedFormula₁ &0 ⟹ rPos.boundedFormula₂ &0 &1 ⟹
    ∼(rLt.boundedFormula₂ &1 &1))

/-- `lt` is transitive on the positions of each string. -/
def wfTrans : L.Sentence :=
  ∀' ∀' ∀' ∀' (rStr.boundedFormula₁ &0 ⟹ rPos.boundedFormula₂ &0 &1 ⟹
    rPos.boundedFormula₂ &0 &2 ⟹ rPos.boundedFormula₂ &0 &3 ⟹ rLt.boundedFormula₂ &1 &2 ⟹
      rLt.boundedFormula₂ &2 &3 ⟹ rLt.boundedFormula₂ &1 &3)

/-- `lt` is total on the positions of each string. -/
def wfTotal : L.Sentence :=
  ∀' ∀' ∀' (rStr.boundedFormula₁ &0 ⟹ rPos.boundedFormula₂ &0 &1 ⟹
    rPos.boundedFormula₂ &0 &2 ⟹
      (rLt.boundedFormula₂ &1 &2 ⊔ ((&1).bdEqual &2 ⊔ rLt.boundedFormula₂ &2 &1)))

/-- Each position of a string carries exactly one label. -/
def wfLabel : L.Sentence :=
  ∀' ∀' (rStr.boundedFormula₁ &0 ⟹ rPos.boundedFormula₂ &0 &1 ⟹
    ∃' (rLab.boundedFormula₂ &1 &2 ⊓ ∀' (rLab.boundedFormula₂ &1 &3 ⟹ (&3).bdEqual &2)))

/-- Labels are symbols. -/
def wfLabSym : L.Sentence :=
  ∀' ∀' (rLab.boundedFormula₂ &0 &1 ⟹ rSym.boundedFormula₁ &1)

/-- `bitLt` is irreflexive on the bit positions. -/
def wfBitIrrefl : L.Sentence :=
  ∀' (rBpos.boundedFormula₁ &0 ⟹ ∼(rBitLt.boundedFormula₂ &0 &0))

/-- `bitLt` is transitive on the bit positions. -/
def wfBitTrans : L.Sentence :=
  ∀' ∀' ∀' (rBpos.boundedFormula₁ &0 ⟹ rBpos.boundedFormula₁ &1 ⟹ rBpos.boundedFormula₁ &2 ⟹
    rBitLt.boundedFormula₂ &0 &1 ⟹ rBitLt.boundedFormula₂ &1 &2 ⟹ rBitLt.boundedFormula₂ &0 &2)

/-- `bitLt` is total on the bit positions. -/
def wfBitTotal : L.Sentence :=
  ∀' ∀' (rBpos.boundedFormula₁ &0 ⟹ rBpos.boundedFormula₁ &1 ⟹
    (rBitLt.boundedFormula₂ &0 &1 ⊔ ((&0).bdEqual &1 ⊔ rBitLt.boundedFormula₂ &1 &0)))

/-- Distinct symbols have distinct binary names. -/
def wfNames : L.Sentence :=
  ∀' ∀' (rSym.boundedFormula₁ &0 ⟹ rSym.boundedFormula₁ &1 ⟹ ∼((&0).bdEqual &1) ⟹
    ∃' (rBpos.boundedFormula₁ &2 ⊓
      ∼(rBit.boundedFormula₂ &0 &2 ⇔ rBit.boundedFormula₂ &1 &2)))

/-- The well-formedness sentence: the conjunction of the nine conditions of
`Spec.WF`. -/
def wfSentence : L.Sentence :=
  wfIrrefl ⊓ (wfTrans ⊓ (wfTotal ⊓ (wfLabel ⊓ (wfLabSym ⊓ (wfBitIrrefl ⊓ (wfBitTrans ⊓
    (wfBitTotal ⊓ wfNames)))))))

/-- The well-formed structures. -/
def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence

theorem realize_wfSentence {A : Type} [L.Structure A] : A ⊨ wfSentence ↔ WF A := by
  simp only [wfSentence, wfIrrefl, wfTrans, wfTotal, wfLabel, wfLabSym, wfBitIrrefl, wfBitTrans,
    wfBitTotal, wfNames, Sentence.Realize, Formula.Realize, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_imp,
    BoundedFormula.realize_not, BoundedFormula.realize_sup, BoundedFormula.realize_iff,
    BoundedFormula.realize_rel₁, BoundedFormula.realize_rel₂, BoundedFormula.realize_bdEqual]
  exact Iff.rfl

/-! ### Maximal common subsequences of a set of words -/

section Words

variable {σ τ : Type}

/-- `X` is a subsequence of every word of `Ws`. -/
def CommonOf (Ws : Set (List σ)) (X : List σ) : Prop := ∀ w ∈ Ws, X.Sublist w

/-- `X` is a maximal common subsequence of the words of `Ws`. -/
def MCSOf (Ws : Set (List σ)) (X : List σ) : Prop :=
  CommonOf Ws X ∧ ∀ Y, CommonOf Ws Y → X.Sublist Y → Y = X

/-- The words of `Ws` have at least `k` pairwise distinct maximal common
subsequences. -/
def CountGe (Ws : Set (List σ)) (k : ℕ) : Prop :=
  ∃ F : Finset (List σ), k ≤ F.card ∧ ∀ X ∈ F, MCSOf Ws X

theorem CountGe.mono {Ws : Set (List σ)} {k k' : ℕ} (h : CountGe Ws k) (hk : k' ≤ k) :
    CountGe Ws k' := by
  obtain ⟨F, hF, hm⟩ := h
  exact ⟨F, hk.trans hF, hm⟩

theorem countGe_empty [Nonempty σ] (k : ℕ) : CountGe (∅ : Set (List σ)) k ↔ k = 0 := by
  constructor
  · rintro ⟨F, hk, hF⟩
    rcases F.eq_empty_or_nonempty with rfl | ⟨X, hX⟩
    · simpa using hk
    · obtain ⟨a⟩ := ‹Nonempty σ›
      have := (hF X hX).2 (X ++ [a]) (by simp [CommonOf]) (List.sublist_append_left _ _)
      simp at this
  · rintro rfl
    exact ⟨∅, le_rfl, by simp⟩

private theorem map_inj_of_injOn {g : σ → τ} {D : Set σ} (hg : Set.InjOn g D) :
    ∀ {X Z : List σ}, (∀ a ∈ X, a ∈ D) → (∀ a ∈ Z, a ∈ D) → X.map g = Z.map g → X = Z
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: X, b :: Z, hX, hZ, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hg (hX a (by simp)) (hZ b (by simp)) h.1,
      map_inj_of_injOn hg (fun c hc => hX c (by simp [hc])) (fun c hc => hZ c (by simp [hc]))
        h.2]

private theorem sublist_of_map_sublist {g : σ → τ} {D : Set σ} (hg : Set.InjOn g D)
    {X w : List σ} (hX : ∀ a ∈ X, a ∈ D) (hw : ∀ a ∈ w, a ∈ D)
    (h : (X.map g).Sublist (w.map g)) : X.Sublist w := by
  obtain ⟨Z, hZ, hXZ⟩ := List.sublist_map_iff.mp h
  have := map_inj_of_injOn hg hX (fun a ha => hw a (hZ.subset ha)) hXZ
  exact this ▸ hZ

/-- The number of maximal common subsequences does not change when the words
are mapped letterwise by a map injective on the letters that occur. -/
theorem countGe_map (g : σ → τ) (Ws : Set (List σ)) (hne : Ws.Nonempty)
    (hg : Set.InjOn g {a | ∃ w ∈ Ws, a ∈ w}) (k : ℕ) :
    CountGe Ws k ↔ CountGe ((List.map g) '' Ws) k := by
  classical
  set D := {a | ∃ w ∈ Ws, a ∈ w}
  obtain ⟨w₀, hw₀⟩ := hne
  have hwD : ∀ w ∈ Ws, ∀ a ∈ w, a ∈ D := fun w hw a ha => ⟨w, hw, ha⟩
  have hXD : ∀ X, CommonOf Ws X → ∀ a ∈ X, a ∈ D := fun X hX a ha =>
    ⟨w₀, hw₀, (hX w₀ hw₀).subset ha⟩
  have hC1 : ∀ X, CommonOf Ws X → CommonOf ((List.map g) '' Ws) (X.map g) := by
    rintro X hX _ ⟨w, hw, rfl⟩
    exact (hX w hw).map g
  have hC2 : ∀ X', CommonOf ((List.map g) '' Ws) X' →
      ∃ X, X' = X.map g ∧ CommonOf Ws X := by
    intro X' hX'
    obtain ⟨X, hX, rfl⟩ := List.sublist_map_iff.mp (hX' _ ⟨w₀, hw₀, rfl⟩)
    refine ⟨X, rfl, fun w hw => ?_⟩
    exact sublist_of_map_sublist hg (fun a ha => hwD w₀ hw₀ a (hX.subset ha)) (hwD w hw)
      (hX' _ ⟨w, hw, rfl⟩)
  have hinj : ∀ X Y, CommonOf Ws X → CommonOf Ws Y → X.map g = Y.map g → X = Y :=
    fun X Y hX hY h => map_inj_of_injOn hg (hXD X hX) (hXD Y hY) h
  have hM1 : ∀ X, MCSOf Ws X → MCSOf ((List.map g) '' Ws) (X.map g) := by
    rintro X ⟨hX, hmax⟩
    refine ⟨hC1 X hX, fun Y' hY' hsub => ?_⟩
    obtain ⟨Y, rfl, hY⟩ := hC2 Y' hY'
    rw [hmax Y hY (sublist_of_map_sublist hg (hXD X hX) (hXD Y hY) hsub)]
  have hM2 : ∀ X', MCSOf ((List.map g) '' Ws) X' → ∃ X, X' = X.map g ∧ MCSOf Ws X := by
    rintro X' ⟨hX', hmax⟩
    obtain ⟨X, rfl, hX⟩ := hC2 X' hX'
    refine ⟨X, rfl, hX, fun Y hY hsub => ?_⟩
    exact hinj Y X hY hX (hmax _ (hC1 Y hY) (hsub.map g))
  constructor
  · rintro ⟨F, hk, hF⟩
    refine ⟨F.image (List.map g), ?_, ?_⟩
    · rw [Finset.card_image_of_injOn fun X hX Y hY h => hinj X Y (hF X hX).1 (hF Y hY).1 h]
      exact hk
    · intro X' hX'
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
      exact hM1 X (hF X hX)
  · rintro ⟨F', hk, hF'⟩
    let h : List τ → List σ := fun X' =>
      if hh : ∃ X, X' = X.map g ∧ MCSOf Ws X then hh.choose else []
    have hspec : ∀ X' ∈ F', X' = (h X').map g ∧ MCSOf Ws (h X') := by
      intro X' hX'
      have hh := hM2 X' (hF' X' hX')
      simp only [h, dite_eq_left hh]
      exact hh.choose_spec
    refine ⟨F'.image h, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn fun X hX Y hY hXY => by
        rw [(hspec X hX).1, (hspec Y hY).1]
        exact congrArg (List.map g) hXY]
      exact hk
    · intro X hX
      obtain ⟨X', hX', rfl⟩ := Finset.mem_image.mp hX
      exact (hspec X' hX').2

end Words

/-! ### Strings presented by words -/

section Present

variable {A : Type} [L.Structure A]

/-- The string `t` is presented by the word `w`: its positions are enumerated,
in `lt` order, by the indices of `w`, and position `i` carries exactly the
symbol `w[i]`. -/
def Presents (t : A) (w : List A) : Prop :=
  ∃ e : Fin w.length → A, (∀ p, IsPos t p ↔ ∃ i, e i = p) ∧
    (∀ i j, Lt (e i) (e j) ↔ i < j) ∧ ∀ i s, Lab (e i) s ↔ s = w.get i

theorem Presents.embeds_iff {t : A} {w : List A} (h : Presents t w) (X : List A) :
    Embeds t X ↔ X.Sublist w := by
  obtain ⟨e, hpos, hlt, hlab⟩ := h
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  constructor
  · rintro ⟨f, hf, hflt, hflab⟩
    have hg : ∀ i, ∃ j, e j = f i := fun i => (hpos _).mp (hf i)
    choose g hg using hg
    have hmono : StrictMono g := fun i j hij => by
      have := hflt i j hij
      rw [← hg i, ← hg j, hlt] at this
      exact this
    refine ⟨OrderEmbedding.ofStrictMono g hmono, fun i => ?_⟩
    have := hflab i
    rw [← hg i, hlab] at this
    exact this
  · rintro ⟨g, hg⟩
    refine ⟨fun i => e (g i), fun i => (hpos _).mpr ⟨_, rfl⟩, fun i j hij => ?_, fun i => ?_⟩
    · exact (hlt _ _).mpr (g.strictMono hij)
    · exact (hlab _ _).mpr (hg i)

theorem Presents.strLen_eq {t : A} {w : List A} (h : Presents t w) :
    strLen t = w.length := by
  obtain ⟨e, hpos, hlt, -⟩ := h
  have hinj : Function.Injective e := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · have := (hlt i j).mpr h
      rw [hij, hlt] at this
      exact absurd this (lt_irrefl _)
    · exact h
    · have := (hlt j i).mpr h
      rw [hij, hlt] at this
      exact absurd this (lt_irrefl _)
  have hset : {p : A | IsPos t p} = Set.range e := by
    ext p
    simp [hpos]
  rw [strLen, hset, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- When every string is presented by a word, the problem is MCS Assessment on
the set of these words. -/
theorem holds_iff_words (word : A → List A) (hw : ∀ t, IsStr t → Presents t (word t)) :
    Holds A ↔ (thrCard A ≤ 1 ∨ ∃ t, IsStr t ∧ thrCard A ≤ (word t).length + 1) ∧
      CountGe {w | ∃ t, IsStr t ∧ word t = w} (thrCard A) := by
  have hC : ∀ X, IsCommon X ↔ CommonOf {w | ∃ t, IsStr t ∧ word t = w} X := by
    intro X
    constructor
    · rintro hX _ ⟨t, ht, rfl⟩
      exact ((hw t ht).embeds_iff X).mp (hX t ht)
    · intro hX t ht
      exact ((hw t ht).embeds_iff X).mpr (hX _ ⟨t, ht, rfl⟩)
  have hM : ∀ X, IsMCS X ↔ MCSOf {w | ∃ t, IsStr t ∧ word t = w} X := by
    intro X
    simp only [IsMCS, MCSOf, hC]
  refine and_congr ?_ ?_
  · refine or_congr Iff.rfl (exists_congr fun t => ?_)
    constructor
    · rintro ⟨ht, h⟩
      exact ⟨ht, (hw t ht).strLen_eq ▸ h⟩
    · rintro ⟨ht, h⟩
      exact ⟨ht, (hw t ht).strLen_eq ▸ h⟩
  · simp only [CountGe, hM]

end Present

/-! ### The concrete side -/

section Concrete

open Problem

theorem isMCS_iff (S : Finset Str) (X : Str) : Problem.IsMCS S X ↔ MCSOf (↑S : Set Str) X :=
  Iff.rfl

theorem le_maxLen_iff (S : Finset Str) (k : ℕ) :
    k ≤ maxLen S + 1 ↔ k ≤ 1 ∨ ∃ X ∈ S, k ≤ X.length + 1 := by
  constructor
  · intro h
    by_cases hk : k ≤ 1
    · exact Or.inl hk
    · right
      have h1 : k - 1 ≤ S.sup List.length := by unfold maxLen at h; omega
      obtain ⟨X, hX, hle⟩ := (Finset.le_sup_iff (by simp; omega)).mp h1
      exact ⟨X, hX, by omega⟩
  · rintro (h | ⟨X, hX, h⟩)
    · omega
    · have : X.length ≤ maxLen S := Finset.le_sup (f := List.length) hX
      omega

/-- The concrete question with a threshold `k = z + 1`, `k` a natural
number. -/
theorem isYes_sub_one_iff (S : Finset Str) (k : ℕ) :
    IsYes ⟨S, (k : ℤ) - 1⟩ ↔ k ≤ maxLen S + 1 ∧ CountGe (↑S : Set Str) k := by
  unfold IsYes CountGe
  simp only [← isMCS_iff]
  refine and_congr (by omega) (exists_congr fun F => and_congr (by omega) Iff.rfl)

end Concrete

/-! ### The encoding -/

section Encoding

open Problem

/-- The alphabet of an instance: the symbols occurring in its strings. -/
def alphabet (I : Instance) : Finset ℕ := I.strings.biUnion fun X => X.toFinset

/-- The capped threshold, written in unary: `z + 1`, clamped to `[0, n + 2]`,
with `n` the maximum length of an input string. -/
def capThr (I : Instance) : ℕ := min (I.z + 1).toNat (maxLen I.strings + 2)

/-- The elements of the encoded structure of an instance: one per string, one
per position of a string, one per symbol of the alphabet, `size + 1` bit
positions, and `capThr` threshold elements. -/
inductive Elem (I : Instance) : Type
  /-- The string `t`. -/
  | str (t : {X // X ∈ I.strings})
  /-- Position `i` of the string `t`. -/
  | pos (t : {X // X ∈ I.strings}) (i : Fin t.1.length)
  /-- The symbol `a`. -/
  | sym (a : {a // a ∈ alphabet I})
  /-- Bit position `j`, of place value `2 ^ j`. -/
  | bpos (j : Fin (size I + 1))
  /-- A threshold element. -/
  | thr (c : Fin (capThr I))
  deriving DecidableEq

/-- The elements of an encoded structure, as a sum type. -/
def Elem.equivSum (I : Instance) : Elem I ≃
    {X // X ∈ I.strings} ⊕ (Σ t : {X // X ∈ I.strings}, Fin t.1.length) ⊕
      {a // a ∈ alphabet I} ⊕ Fin (size I + 1) ⊕ Fin (capThr I) where
  toFun
    | .str t => .inl t
    | .pos t i => .inr (.inl ⟨t, i⟩)
    | .sym a => .inr (.inr (.inl a))
    | .bpos j => .inr (.inr (.inr (.inl j)))
    | .thr c => .inr (.inr (.inr (.inr c)))
  invFun
    | .inl t => .str t
    | .inr (.inl ⟨t, i⟩) => .pos t i
    | .inr (.inr (.inl a)) => .sym a
    | .inr (.inr (.inr (.inl j))) => .bpos j
    | .inr (.inr (.inr (.inr c))) => .thr c
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with t | ⟨t, i⟩ | a | j | c <;> rfl

instance (I : Instance) : Fintype (Elem I) := Fintype.ofEquiv _ (Elem.equivSum I).symm

namespace Elem

variable {I : Instance}

/-- The encoded `str`. -/
def strB : Elem I → Bool
  | .str _ => true
  | _ => false

/-- The encoded `pos`. -/
def posB : Elem I → Elem I → Bool
  | .str t, .pos t' _ => decide (t = t')
  | _, _ => false

/-- The encoded `lt`: same string, smaller index. -/
def ltB : Elem I → Elem I → Bool
  | .pos t i, .pos t' i' => decide (t = t') && decide (i.1 < i'.1)
  | _, _ => false

/-- The encoded `lab`: the symbol at the position. -/
def labB : Elem I → Elem I → Bool
  | .pos t i, .sym a => decide (t.1.get i = a.1)
  | _, _ => false

/-- The encoded `sym`. -/
def symB : Elem I → Bool
  | .sym _ => true
  | _ => false

/-- The encoded `bpos`. -/
def bposB : Elem I → Bool
  | .bpos _ => true
  | _ => false

/-- The encoded `bit`: the binary digits of the symbol. -/
def bitB : Elem I → Elem I → Bool
  | .sym a, .bpos j => a.1.testBit j.1
  | _, _ => false

/-- The encoded `bitLt`: the order of place values. -/
def bitLtB : Elem I → Elem I → Bool
  | .bpos j, .bpos j' => decide (j.1 < j'.1)
  | _, _ => false

/-- The encoded `thr`. -/
def thrB : Elem I → Bool
  | .thr _ => true
  | _ => false

end Elem

/-- The encoder: the relations of the encoded structure of an instance. -/
def relBool (I : Instance) : ∀ {n}, Rel n → (Fin n → Elem I) → Bool
  | _, .str, x => Elem.strB (x 0)
  | _, .pos, x => Elem.posB (x 0) (x 1)
  | _, .lt, x => Elem.ltB (x 0) (x 1)
  | _, .lab, x => Elem.labB (x 0) (x 1)
  | _, .sym, x => Elem.symB (x 0)
  | _, .bpos, x => Elem.bposB (x 0)
  | _, .bit, x => Elem.bitB (x 0) (x 1)
  | _, .bitLt, x => Elem.bitLtB (x 0) (x 1)
  | _, .thr, x => Elem.thrB (x 0)

theorem card_elem (I : Instance) :
    Fintype.card (Elem I) = I.strings.card + (∑ X ∈ I.strings, X.length) +
      (alphabet I).card + (size I + 1) + capThr I := by
  rw [Fintype.card_congr (Elem.equivSum I)]
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_sigma, Fintype.card_fin]
  rw [Finset.sum_coe_sort I.strings List.length]
  ring

theorem sum_length_le_size (I : Instance) : (∑ X ∈ I.strings, X.length) ≤ size I := by
  unfold size
  have : ∀ X ∈ I.strings, X.length ≤ 1 + (X.map bits).sum := by
    intro X _
    have := List.length_le_sum_of_one_le (X.map bits) (by
      intro i hi
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hi
      unfold bits
      omega)
    simp only [List.length_map] at this
    omega
  have := Finset.sum_le_sum this
  omega

theorem card_strings_le_size (I : Instance) : I.strings.card ≤ size I := by
  unfold size
  have : I.strings.card ≤ ∑ X ∈ I.strings, (1 + (X.map bits).sum) := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun X _ => by omega
  omega

theorem card_alphabet_le (I : Instance) : (alphabet I).card ≤ ∑ X ∈ I.strings, X.length :=
  Finset.card_biUnion_le.trans (Finset.sum_le_sum fun X _ => List.toFinset_card_le X)

theorem maxLen_le_sum (S : Finset Str) : maxLen S ≤ ∑ X ∈ S, X.length :=
  Finset.sup_le fun _ hX => Finset.single_le_sum (f := List.length) (fun _ _ => Nat.zero_le _) hX

/-- The encoding of an instance: the universe `Spec.Elem I`, the relations
computed by `Spec.relBool`, and the declared size `Problem.size`. -/
def encoding : Encoding L Instance where
  size := size
  Univ := Elem
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R => relBool I R
  card_le := Encoding.linear_bound (c := 6) fun I => by
    rw [Nat.card_eq_fintype_card, card_elem]
    have h1 := sum_length_le_size I
    have h2 := card_strings_le_size I
    have h3 := card_alphabet_le I
    have h4 := maxLen_le_sum I.strings
    have h5 : capThr I ≤ maxLen I.strings + 2 := min_le_right _ _
    omega
  le_card := Encoding.linear_bound (c := 1) fun I => by
    rw [Nat.card_eq_fintype_card, card_elem]
    omega

theorem encoding_size : encoding.size = Problem.size := rfl

instance (I : Instance) : L.Structure (Elem I) := Encoding.str encoding I

end Encoding

/-! ### Faithfulness -/

section Faithful

open Problem

variable {I : Instance}

theorem isStr_elem (x : Elem I) : IsStr x ↔ x.strB = true := Iff.rfl
theorem isPos_elem (x y : Elem I) : IsPos x y ↔ x.posB y = true := Iff.rfl
theorem lt_elem (x y : Elem I) : Lt x y ↔ x.ltB y = true := Iff.rfl
theorem lab_elem (x y : Elem I) : Lab x y ↔ x.labB y = true := Iff.rfl
theorem isSym_elem (x : Elem I) : IsSym x ↔ x.symB = true := Iff.rfl
theorem isBpos_elem (x : Elem I) : IsBpos x ↔ x.bposB = true := Iff.rfl
theorem bit_elem (x y : Elem I) : Bit x y ↔ x.bitB y = true := Iff.rfl
theorem bitLt_elem (x y : Elem I) : BitLt x y ↔ x.bitLtB y = true := Iff.rfl
theorem isThr_elem (x : Elem I) : IsThr x ↔ x.thrB = true := Iff.rfl

theorem get_mem_alphabet (t : {X // X ∈ I.strings}) (i : Fin t.1.length) :
    t.1.get i ∈ alphabet I :=
  Finset.mem_biUnion.mpr ⟨t.1, t.2, List.mem_toFinset.mpr (List.get_mem _ _)⟩

theorem lt_two_pow_of_mem_alphabet {a : ℕ} (ha : a ∈ alphabet I) : a < 2 ^ size I := by
  obtain ⟨X, hX, haX⟩ := Finset.mem_biUnion.mp ha
  have h1 : bits a ≤ (X.map bits).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨a, List.mem_toFinset.mp haX, rfl⟩)
  have h2 : (X.map bits).sum ≤ size I := by
    unfold size
    have := Finset.single_le_sum (f := fun X : Str => 1 + (X.map bits).sum)
      (fun _ _ => Nat.zero_le _) hX
    omega
  calc a < 2 ^ bits a := Nat.lt_pow_succ_log_self (by norm_num) a
    _ ≤ 2 ^ size I := Nat.pow_le_pow_right (by norm_num) (h1.trans h2)

theorem wf_elem (I : Instance) : WF (Elem I) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t p ht hp
    rcases p with _ | ⟨t', i⟩ | _ | _ | _ <;>
      simp_all [isStr_elem, isPos_elem, lt_elem, Elem.strB, Elem.posB, Elem.ltB]
  · intro t p q r ht hp hq hr hpq hqr
    rcases p with _ | ⟨t₁, i₁⟩ | _ | _ | _ <;>
    rcases q with _ | ⟨t₂, i₂⟩ | _ | _ | _ <;>
    rcases r with _ | ⟨t₃, i₃⟩ | _ | _ | _ <;>
      simp only [lt_elem, Elem.ltB, Bool.false_eq_true] at hpq hqr ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpq hqr ⊢
    obtain ⟨rfl, h1⟩ := hpq
    obtain ⟨rfl, h2⟩ := hqr
    exact ⟨rfl, by omega⟩
  · intro t p q ht hp hq
    rcases t with t | _ | _ | _ | _ <;> simp [isStr_elem, Elem.strB] at ht
    rcases p with _ | ⟨t₁, i₁⟩ | _ | _ | _ <;> simp [isPos_elem, Elem.posB] at hp
    rcases q with _ | ⟨t₂, i₂⟩ | _ | _ | _ <;> simp [isPos_elem, Elem.posB] at hq
    subst hp hq
    simp only [lt_elem, Elem.ltB, decide_true, Bool.true_and, decide_eq_true_eq, Elem.pos.injEq,
      heq_eq_eq, true_and]
    omega
  · intro t p ht hp
    rcases t with t | _ | _ | _ | _ <;> simp [isStr_elem, Elem.strB] at ht
    rcases p with _ | ⟨t₁, i₁⟩ | _ | _ | _ <;> simp [isPos_elem, Elem.posB] at hp
    refine ⟨.sym ⟨t₁.1.get i₁, get_mem_alphabet t₁ i₁⟩, by simp [lab_elem, Elem.labB], ?_⟩
    intro s hs
    rcases s with _ | _ | ⟨a, ha⟩ | _ | _ <;> simp [lab_elem, Elem.labB] at hs
    simp [hs]
  · intro p s hps
    rcases p with _ | ⟨t₁, i₁⟩ | _ | _ | _ <;> rcases s with _ | _ | _ | _ | _ <;>
      simp_all [lab_elem, isSym_elem, Elem.labB, Elem.symB]
  · intro j hj
    rcases j with _ | _ | _ | _ | _ <;> simp_all [bitLt_elem, Elem.bitLtB]
  · intro j j' j'' hj hj' hj'' h1 h2
    rcases j with _ | _ | _ | _ | _ <;> rcases j' with _ | _ | _ | _ | _ <;>
    rcases j'' with _ | _ | _ | _ | _ <;> simp_all [bitLt_elem, Elem.bitLtB]; omega
  · intro j j' hj hj'
    rcases j with _ | _ | _ | j | _ <;> simp [isBpos_elem, Elem.bposB] at hj
    rcases j' with _ | _ | _ | j' | _ <;> simp [isBpos_elem, Elem.bposB] at hj'
    simp only [bitLt_elem, Elem.bitLtB, decide_eq_true_eq, Elem.bpos.injEq]
    omega
  · intro s s' hs hs' hne
    rcases s with _ | _ | ⟨a, ha⟩ | _ | _ <;> simp [isSym_elem, Elem.symB] at hs
    rcases s' with _ | _ | ⟨a', ha'⟩ | _ | _ <;> simp [isSym_elem, Elem.symB] at hs'
    have hne' : a ≠ a' := fun h => hne (by subst h; rfl)
    by_contra hcon
    push Not at hcon
    apply hne'
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < size I + 1
    · have := hcon (.bpos ⟨j, hj⟩) (by simp [isBpos_elem, Elem.bposB])
      simp only [bit_elem, Elem.bitB] at this
      exact Bool.eq_iff_iff.mpr this
    · have h1 := lt_two_pow_of_mem_alphabet ha
      have h2 := lt_two_pow_of_mem_alphabet ha'
      have hp : 2 ^ size I ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_eq_false_of_lt (h1.trans_le hp), Nat.testBit_eq_false_of_lt (h2.trans_le hp)]

/-- The word of a string element of an encoded structure: the symbol elements
of its letters. -/
def encWord (I : Instance) : Elem I → List (Elem I)
  | .str t => List.ofFn fun i : Fin t.1.length => .sym ⟨t.1.get i, get_mem_alphabet t i⟩
  | _ => []

theorem presents_encWord (x : Elem I) (hx : IsStr x) : Presents x (encWord I x) := by
  rcases x with t | _ | _ | _ | _ <;> simp [isStr_elem, Elem.strB] at hx
  have hlen : (encWord I (.str t)).length = t.1.length := by simp [encWord]
  refine ⟨fun i => .pos t (Fin.cast hlen i), fun p => ?_, fun i j => ?_, fun i s => ?_⟩
  · rcases p with _ | ⟨t', i'⟩ | _ | _ | _
    all_goals try (simp [isPos_elem, Elem.posB]; done)
    rw [isPos_elem]
    simp only [Elem.posB, decide_eq_true_eq]
    constructor
    · rintro rfl
      exact ⟨Fin.cast hlen.symm i', by simp⟩
    · rintro ⟨i, h⟩
      injection h
  · simp [lt_elem, Elem.ltB]
  · have hget : (encWord I (.str t)).get i =
        Elem.sym ⟨t.1.get (Fin.cast hlen i), get_mem_alphabet t _⟩ := by
      rw [List.get_eq_getElem]
      simp [encWord]
      rfl
    rw [hget]
    rcases s with _ | _ | ⟨a, ha⟩ | _ | _ <;> simp [lab_elem, Elem.labB]
    exact eq_comm

/-- Reading a symbol element back as a natural number. -/
def symVal : Elem I → ℕ
  | .sym a => a.1
  | _ => 0

theorem thrCard_elem (I : Instance) : thrCard (Elem I) = capThr I := by
  have hset : {c : Elem I | IsThr c} = Set.range Elem.thr := by
    ext c
    rcases c with _ | _ | _ | _ | c <;> simp [isThr_elem, Elem.thrB]
  have hinj : Function.Injective (Elem.thr (I := I)) := fun a b h => by cases h; rfl
  rw [thrCard, hset, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
    Fintype.card_fin]

theorem countGe_map' {σ τ : Type} [Nonempty σ] [Nonempty τ] (g : σ → τ) (Ws : Set (List σ))
    (hg : Set.InjOn g {a | ∃ w ∈ Ws, a ∈ w}) (k : ℕ) :
    CountGe Ws k ↔ CountGe ((List.map g) '' Ws) k := by
  rcases Ws.eq_empty_or_nonempty with rfl | hne
  · rw [Set.image_empty, countGe_empty, countGe_empty]
  · exact countGe_map g Ws hne hg k

theorem isYes_iff_capThr (I : Instance) :
    IsYes I ↔ capThr I ≤ maxLen I.strings + 1 ∧ CountGe (↑I.strings : Set Str) (capThr I) := by
  obtain ⟨S, z⟩ := I
  rcases lt_or_ge z 0 with hz | hz
  · have hk : capThr ⟨S, z⟩ = 0 := by
      show min (z + 1).toNat (maxLen S + 2) = 0
      rw [Int.toNat_eq_zero.mpr (by omega)]
      simp
    rw [hk]
    refine ⟨fun _ => ⟨Nat.zero_le _, ⟨∅, le_rfl, by simp⟩⟩, fun _ => ?_⟩
    exact ⟨by simp only; omega, ∅, by simp; omega, by simp⟩
  rcases le_or_gt z (maxLen S : ℤ) with hn | hn
  · have hk : (capThr ⟨S, z⟩ : ℤ) = z + 1 := by
      show ((min (z + 1).toNat (maxLen S + 2) : ℕ) : ℤ) = z + 1
      omega
    have hI : (⟨S, z⟩ : Instance) = ⟨S, (capThr ⟨S, z⟩ : ℤ) - 1⟩ := by
      rw [hk]
      simp
    rw [hI, isYes_sub_one_iff, ← hI]
  · have hk : capThr ⟨S, z⟩ = maxLen S + 2 := by
      show min (z + 1).toNat (maxLen S + 2) = maxLen S + 2
      omega
    have hm : maxLen ({ strings := S, z := z } : Instance).strings = maxLen S := rfl
    constructor
    · rintro ⟨h, -⟩
      change z ≤ (maxLen S : ℤ) at h
      omega
    · rintro ⟨h, -⟩
      rw [hk, hm] at h
      omega

theorem holds_elem (I : Instance) : Holds (Elem I) ↔ IsYes I := by
  rw [holds_iff_words (encWord I) presents_encWord, thrCard_elem, isYes_iff_capThr]
  have hne : Nonempty (Elem I) := ⟨.bpos 0⟩
  have himg : (List.map symVal) '' {w | ∃ t : Elem I, IsStr t ∧ encWord I t = w} =
      (↑I.strings : Set Str) := by
    ext X
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      rcases t with t | _ | _ | _ | _ <;> simp [isStr_elem, Elem.strB] at ht
      simp only [encWord, List.map_ofFn]
      have : (symVal ∘ fun i : Fin t.1.length =>
          (Elem.sym ⟨t.1.get i, get_mem_alphabet t i⟩ : Elem I)) = t.1.get := rfl
      rw [this, List.ofFn_get]
      exact t.2
    · intro hX
      refine ⟨encWord I (.str ⟨X, hX⟩), ⟨.str ⟨X, hX⟩, by simp [isStr_elem, Elem.strB], rfl⟩, ?_⟩
      simp only [encWord, List.map_ofFn]
      have : (symVal ∘ fun i : Fin X.length =>
          (Elem.sym ⟨X.get i, get_mem_alphabet ⟨X, hX⟩ i⟩ : Elem I)) = X.get := rfl
      rw [this, List.ofFn_get]
  have hinj : Set.InjOn symVal {a | ∃ w ∈ {w | ∃ t : Elem I, IsStr t ∧ encWord I t = w},
      a ∈ w} := by
    have hsym : ∀ a, (∃ w ∈ {w | ∃ t : Elem I, IsStr t ∧ encWord I t = w}, a ∈ w) →
        ∃ b, a = Elem.sym b := by
      rintro a ⟨_, ⟨t, ht, rfl⟩, ha⟩
      rcases t with t | _ | _ | _ | _ <;> simp [isStr_elem, Elem.strB] at ht
      simp only [encWord, List.mem_ofFn] at ha
      obtain ⟨i, rfl⟩ := ha
      exact ⟨_, rfl⟩
    intro a ha b hb hab
    obtain ⟨a', rfl⟩ := hsym a ha
    obtain ⟨b', rfl⟩ := hsym b hb
    simp only [symVal] at hab
    rw [Subtype.ext hab]
  rw [countGe_map' symVal _ hinj, himg, le_maxLen_iff]
  refine and_congr (or_congr Iff.rfl ?_) Iff.rfl
  constructor
  · rintro ⟨t, ht, h⟩
    rcases t with t | _ | _ | _ | _ <;> simp [isStr_elem, Elem.strB] at ht
    exact ⟨t.1, t.2, by simpa [encWord] using h⟩
  · rintro ⟨X, hX, h⟩
    exact ⟨.str ⟨X, hX⟩, by simp [isStr_elem, Elem.strB], by simpa [encWord] using h⟩

theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := by
  intro I
  change IsYes I ↔ (Elem I ⊨ wfSentence) ∧ Holds (Elem I)
  rw [realize_wfSentence, holds_elem]
  exact ⟨fun h => ⟨wf_elem I, h⟩, And.right⟩

end Faithful

/-! ### The decoding -/

section Decoding

open Problem

variable (S : FinPresentation L)

instance (t : Fin S.card) : Decidable (IsStr t) :=
  inferInstanceAs (Decidable (S.relBool rStr ![t] = true))
instance (t p : Fin S.card) : Decidable (IsPos t p) :=
  inferInstanceAs (Decidable (S.relBool rPos ![t, p] = true))
instance (p q : Fin S.card) : Decidable (Lt p q) :=
  inferInstanceAs (Decidable (S.relBool rLt ![p, q] = true))
instance (p s : Fin S.card) : Decidable (Lab p s) :=
  inferInstanceAs (Decidable (S.relBool rLab ![p, s] = true))
instance (s : Fin S.card) : Decidable (IsSym s) :=
  inferInstanceAs (Decidable (S.relBool rSym ![s] = true))
instance (j : Fin S.card) : Decidable (IsBpos j) :=
  inferInstanceAs (Decidable (S.relBool rBpos ![j] = true))
instance (s j : Fin S.card) : Decidable (Bit s j) :=
  inferInstanceAs (Decidable (S.relBool rBit ![s, j] = true))
instance (j j' : Fin S.card) : Decidable (BitLt j j') :=
  inferInstanceAs (Decidable (S.relBool rBitLt ![j, j'] = true))
instance (c : Fin S.card) : Decidable (IsThr c) :=
  inferInstanceAs (Decidable (S.relBool rThr ![c] = true))

set_option synthInstance.maxSize 2048 in
instance : Decidable (WF (Fin S.card)) := by
  unfold WF
  infer_instance

/-- The positions of the string `t`, in the order of `Fin`. -/
def posList (t : Fin S.card) : List (Fin S.card) :=
  (List.finRange S.card).filter fun p => decide (IsPos t p)

/-- The positions of the string `t`, sorted along `lt`. -/
def sortedPos (t : Fin S.card) : List (Fin S.card) :=
  ((posList S t).attach.mergeSort fun a b => decide (Lt a.1 b.1) || decide (a.1 = b.1)).map
    Subtype.val

/-- The label of a position: the first symbol it carries (the position itself
if it carries none). -/
def labelOf (p : Fin S.card) : Fin S.card :=
  ((List.finRange S.card).find? fun s => decide (Lab p s)).getD p

/-- The word of the string `t`: the labels of its positions in `lt` order. -/
def decWord (t : Fin S.card) : List (Fin S.card) := (sortedPos S t).map (labelOf S)

/-- The decoded strings: the words of the string elements, each label read as
its index in the presentation. -/
def decStrings : Finset Str :=
  (Finset.univ.filter fun t => IsStr t).image fun t => (decWord S t).map Fin.val

/-- The decoded threshold `k`, the size of the marked set. -/
def decThr : ℕ := (Finset.univ.filter fun c : Fin S.card => IsThr c).card

/-- The decoded instance: the decoded strings, and `z = k - 1`. -/
def decInstance : Instance := ⟨decStrings S, (decThr S : ℤ) - 1⟩

/-- The decoder: `none` on an empty or ill-formed presentation. -/
def decode : Option Instance :=
  if 0 < S.card ∧ WF (Fin S.card) then some (decInstance S) else none

variable {S}

theorem mem_sortedPos (t p : Fin S.card) : p ∈ sortedPos S t ↔ IsPos t p := by
  simp [sortedPos, (List.mergeSort_perm _ _).mem_iff, posList]

theorem nodup_sortedPos (t : Fin S.card) : (sortedPos S t).Nodup := by
  unfold sortedPos
  refine List.Nodup.map Subtype.val_injective ?_
  refine (List.mergeSort_perm _ _).nodup_iff.mpr ?_
  exact ((List.nodup_finRange _).filter _).attach

theorem pairwise_sortedPos (hwf : WF (Fin S.card)) (t : Fin S.card) (ht : IsStr t) :
    (sortedPos S t).Pairwise Lt := by
  obtain ⟨hirr, htr, htot, -⟩ := hwf
  have hmem : ∀ a : {x // x ∈ posList S t}, IsPos t a.1 := fun a => by
    have := a.2
    simp [posList] at this
    exact this
  have h1 := List.pairwise_mergeSort
    (le := fun a b : {x // x ∈ posList S t} => decide (Lt a.1 b.1) || decide (a.1 = b.1))
    (by
      intro a b c hab hbc
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hab hbc ⊢
      rcases hab with hab | hab <;> rcases hbc with hbc | hbc
      · exact Or.inl (htr t _ _ _ ht (hmem a) (hmem b) (hmem c) hab hbc)
      · exact Or.inl (hbc ▸ hab)
      · exact Or.inl (hab ▸ hbc)
      · exact Or.inr (hab.trans hbc))
    (by
      intro a b
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      rcases htot t _ _ ht (hmem a) (hmem b) with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl h))
    (posList S t).attach
  have h2 : (sortedPos S t).Pairwise fun a b => Lt a b ∨ a = b := by
    unfold sortedPos
    rw [List.pairwise_map]
    refine h1.imp ?_
    intro a b h
    simpa using h
  exact (h2.and (nodup_sortedPos t)).imp fun h => h.1.resolve_right h.2

theorem labelOf_spec (hwf : WF (Fin S.card)) {t p : Fin S.card} (ht : IsStr t)
    (hp : IsPos t p) (s : Fin S.card) : Lab p s ↔ s = labelOf S p := by
  obtain ⟨s₀, hs₀, huniq⟩ := hwf.2.2.2.1 t p ht hp
  have hl : labelOf S p = s₀ := by
    unfold labelOf
    cases h : (List.finRange S.card).find? fun s => decide (Lab p s) with
    | none =>
      exact absurd (List.find?_eq_none.mp h s₀ (List.mem_finRange _)) (by simpa using hs₀)
    | some s =>
      have := List.find?_some h
      simp only [decide_eq_true_eq] at this
      simpa using huniq s this
  rw [hl]
  exact ⟨huniq s, fun h => h ▸ hs₀⟩

theorem presents_decWord (hwf : WF (Fin S.card)) (t : Fin S.card) (ht : IsStr t) :
    Presents t (decWord S t) := by
  have hlen : (decWord S t).length = (sortedPos S t).length := by simp [decWord]
  have hpw := pairwise_sortedPos hwf t ht
  have hposi : ∀ i : Fin (sortedPos S t).length, IsPos t ((sortedPos S t).get i) := fun i =>
    (mem_sortedPos t _).mp (List.get_mem _ _)
  refine ⟨fun i => (sortedPos S t).get (Fin.cast hlen i), fun p => ?_, fun i j => ?_,
    fun i s => ?_⟩
  · rw [← mem_sortedPos t p, List.mem_iff_get]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨Fin.cast hlen.symm i, by simp⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, rfl⟩
  · constructor
    · intro h
      rcases lt_trichotomy i j with hij | hij | hij
      · exact hij
      · subst hij
        exact absurd h (hwf.1 t _ ht (hposi _))
      · have h' := hpw.rel_get_of_lt (a := Fin.cast hlen j) (b := Fin.cast hlen i) hij
        exact absurd (hwf.2.1 t _ _ _ ht (hposi _) (hposi _) (hposi _) h h') (hwf.1 t _ ht (hposi _))
    · intro hij
      exact hpw.rel_get_of_lt (a := Fin.cast hlen i) (b := Fin.cast hlen j) hij
  · have hget : (decWord S t).get i = labelOf S ((sortedPos S t).get (Fin.cast hlen i)) := by
      rw [List.get_eq_getElem]
      simp [decWord]
      rfl
    rw [hget]
    exact labelOf_spec hwf ht (hposi _) s

theorem thrCard_fin : thrCard (Fin S.card) = decThr S := by
  rw [thrCard, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  rfl

theorem decode_sound (I : Instance) (hI : I ∈ decode S) : IsYes I ↔ problem (Fin S.card) := by
  unfold decode at hI
  split_ifs at hI with h
  swap
  · exact absurd hI (by simp)
  rw [Option.mem_def, Option.some.injEq] at hI
  subst hI
  obtain ⟨hpos, hwf⟩ := h
  have hne : Nonempty (Fin S.card) := ⟨⟨0, hpos⟩⟩
  change IsYes ⟨decStrings S, (decThr S : ℤ) - 1⟩ ↔ Holds (Fin S.card)
  rw [isYes_sub_one_iff, holds_iff_words (decWord S) (presents_decWord hwf), thrCard_fin]
  have himg : (↑(decStrings S) : Set Str) =
      (List.map Fin.val) '' {w | ∃ t : Fin S.card, IsStr t ∧ decWord S t = w} := by
    ext X
    simp only [decStrings, Finset.coe_image, Finset.coe_filter, Set.mem_image, Set.mem_ofPred_eq,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t, ht, rfl⟩
  rw [himg, ← countGe_map' Fin.val _ Fin.val_injective.injOn, le_maxLen_iff]
  refine and_congr (or_congr Iff.rfl ?_) Iff.rfl
  simp only [decStrings, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, h⟩
    exact ⟨t, ht, by simpa using h⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨_, ⟨t, ht, rfl⟩, by simpa using h⟩

theorem decode_total (hpos : 0 < S.card) (hW : wellFormed (Fin S.card)) :
    (decode S).isSome := by
  have hwf : WF (Fin S.card) := realize_wfSentence.mp hW
  unfold decode
  rw [ite_eq_left ⟨hpos, hwf⟩]
  rfl

/-- The decoding of well-formed presented structures into instances. -/
def decoding : Decoding L wellFormed Problem.IsYes problem where
  dec := decode
  sound := fun _ I hI => decode_sound I hI
  total := fun _ hpos hW => decode_total hpos hW

end Decoding

end Spec

/-- Corollary 3: MCS Assessment is NP-hard, even if `z = O(n)` (here `z ≤ n`),
on well-formed structures. -/
def MainStatement : Prop := DescriptiveComplexity.NP.Hard (Spec.wellFormed ⊓ Spec.problem)
