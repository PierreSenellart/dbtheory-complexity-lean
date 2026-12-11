import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Numbers.BinEnum
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Hierarchy

/-!
# DiversityImplicit[δ_sum-min] (decision variant) on finite structures

Theorem 6.3 of Arenas, Merkl, Pichler, Riveros, "Towards Tractability of the Diversity of
Query Answers: Ultrametrics to the Rescue", stated with the DescriptiveComplexity library.

An instance `(I, k, th = thNum / thDen)` of `Problem.Instance` is represented by a finite
structure carrying a linear order `le`:

* the word `I` is the sequence of the bits `bit` read along the order on the elements marked
  `pos` (the `i`-th letter of `I` is carried by the `pos`-element with exactly `i`
  `pos`-elements below it);
* the numbers `k`, `|thNum|` and `thDen` are written in binary, every element being a bit
  position whose place value is `2 ^ rank`, the rank of an element being the number of
  elements strictly below it: `kBit`, `numBit` and `denBit` mark the bits equal to `1`;
* the sign of `thNum` is negative when some element is marked `neg`.

The well-formed structures (`wfSentence`) are those whose `le` is a linear order. The
problem `problem q` asks that `le` be a linear order and that the instance read off the
structure (`inst`) be a yes-instance of `Problem.IsYes q`.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

/-! ## The vocabulary -/

/-- The relation symbols, indexed by their arity. -/
inductive Rel : ℕ → Type where
  /-- `le a b`: the linear order of the structure. -/
  | le : Rel 2
  /-- `pos a`: `a` carries a letter of the word `I`. -/
  | pos : Rel 1
  /-- `bit a`: the letter carried by `a` is `true`. -/
  | bit : Rel 1
  /-- `kBit a`: the binary digit of `k` at the rank of `a` is `1`. -/
  | kBit : Rel 1
  /-- `numBit a`: the binary digit of `|thNum|` at the rank of `a` is `1`. -/
  | numBit : Rel 1
  /-- `neg a`: the numerator `thNum` of the threshold is negative. -/
  | neg : Rel 1
  /-- `denBit a`: the binary digit of `thDen` at the rank of `a` is `1`. -/
  | denBit : Rel 1
  deriving DecidableEq

/-- The relational language of encoded instances (it does not depend on the fixed part). -/
protected def Lang : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

instance : Spec.Lang.IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-- The vocabulary used for the fixed part `q`: the language `Spec.Lang`, for every `q`. -/
abbrev L (_q : Problem.Param) : FirstOrder.Language.{0, 0} := Spec.Lang

instance (q : Problem.Param) : (L q).IsRelational :=
  inferInstanceAs Spec.Lang.IsRelational

/-- The symbol `le`. -/
abbrev sLe : Spec.Lang.Relations 2 := Rel.le
/-- The symbol `pos`. -/
abbrev sPos : Spec.Lang.Relations 1 := Rel.pos
/-- The symbol `bit`. -/
abbrev sBit : Spec.Lang.Relations 1 := Rel.bit
/-- The symbol `kBit`. -/
abbrev sKBit : Spec.Lang.Relations 1 := Rel.kBit
/-- The symbol `numBit`. -/
abbrev sNumBit : Spec.Lang.Relations 1 := Rel.numBit
/-- The symbol `neg`. -/
abbrev sNeg : Spec.Lang.Relations 1 := Rel.neg
/-- The symbol `denBit`. -/
abbrev sDenBit : Spec.Lang.Relations 1 := Rel.denBit

section Predicates

variable {A : Type} [Spec.Lang.Structure A]

/-- The order relation of a structure. -/
def Le (a b : A) : Prop := RelMap sLe ![a, b]
/-- The `pos` relation of a structure. -/
def Pos (a : A) : Prop := RelMap sPos ![a]
/-- The `bit` relation of a structure. -/
def Bit (a : A) : Prop := RelMap sBit ![a]
/-- The `kBit` relation of a structure. -/
def KBit (a : A) : Prop := RelMap sKBit ![a]
/-- The `numBit` relation of a structure. -/
def NumBit (a : A) : Prop := RelMap sNumBit ![a]
/-- The `neg` relation of a structure. -/
def Neg (a : A) : Prop := RelMap sNeg ![a]
/-- The `denBit` relation of a structure. -/
def DenBit (a : A) : Prop := RelMap sDenBit ![a]

end Predicates

/-! ## The instance carried by a structure -/

section Read

variable (A : Type) [Spec.Lang.Structure A]

/-- The length of the word `I`: the number of `pos`-elements. -/
noncomputable def wordLen : ℕ := {a : A | Pos a}.ncard

open Classical in
/-- The `i`-th letter of the word `I`: whether the `pos`-element of rank `i` among the
`pos`-elements is marked `bit`. -/
noncomputable def letter (i : ℕ) : Bool :=
  decide (∃ p : A, Pos p ∧ bitRank Le Pos p = i ∧ Bit p)

/-- The word `I` carried by the structure. -/
noncomputable def word : List Bool := (List.range (wordLen A)).map (letter A)

/-- The number written in binary by a set `b` of elements, every element being a bit
position. -/
noncomputable def num (b : A → Prop) : ℕ := binNum (Le (A := A)) (fun _ => True) b

open Classical in
/-- The instance `(I, k, th)` carried by the structure. -/
noncomputable def inst : Problem.Instance where
  repr := word A
  k := num A KBit
  thNum := if ∃ a : A, Neg a then -(num A NumBit : ℤ) else (num A NumBit : ℤ)
  thDen := num A DenBit

end Read

/-! ## Isomorphism invariance -/

section Iso

variable {A B : Type} [Spec.Lang.Structure A] [Spec.Lang.Structure B] (e : A ≃[Spec.Lang] B)

include e

private theorem le_iff (a a' : A) : Le a a' ↔ Le (e a) (e a') := relMap_equiv₂ e sLe a a'

private theorem bitRank_iso (P : A → Prop) (P' : B → Prop) (hP : ∀ a, P a ↔ P' (e a)) (p : A) :
    bitRank (Le (A := A)) P p = bitRank (Le (A := B)) P' (e p) := by
  unfold bitRank
  refine ncard_setOf_equiv e.toEquiv fun q => ?_
  simp only [ne_eq]
  change P q ∧ Le q p ∧ ¬q = p ↔ P' (e q) ∧ Le (e q) (e p) ∧ ¬e q = e p
  rw [hP q, le_iff e, e.injective.eq_iff]

private theorem num_iso (b : A → Prop) (b' : B → Prop) (hb : ∀ a, b a ↔ b' (e a)) :
    num A b = num B b' :=
  binNum_equiv e.toEquiv (le_iff e) (fun _ => Iff.rfl) hb

private theorem inst_iso : inst A = inst B := by
  have hpos : ∀ a : A, Pos a ↔ Pos (e a) := fun a => relMap_equiv₁ e sPos a
  have hbit : ∀ a : A, Bit a ↔ Bit (e a) := fun a => relMap_equiv₁ e sBit a
  have hneg : ∀ a : A, Neg a ↔ Neg (e a) := fun a => relMap_equiv₁ e sNeg a
  have hlen : wordLen A = wordLen B := ncard_setOf_equiv e.toEquiv hpos
  have hletter : ∀ i, letter A i = letter B i := by
    intro i
    unfold letter
    rw [decide_eq_decide]
    constructor
    · rintro ⟨p, hp, hr, hb⟩
      exact ⟨e p, (hpos p).mp hp, (bitRank_iso e _ _ hpos p) ▸ hr, (hbit p).mp hb⟩
    · rintro ⟨p, hp, hr, hb⟩
      refine ⟨e.symm p, (hpos _).mpr (by simpa using hp), ?_, (hbit _).mpr (by simpa using hb)⟩
      rw [bitRank_iso e _ _ hpos]
      simpa using hr
  have hword : word A = word B := by
    unfold word
    rw [hlen]
    exact List.map_congr_left fun i _ => hletter i
  have hk : num A KBit = num B KBit := num_iso e _ _ fun a => relMap_equiv₁ e sKBit a
  have hn : num A NumBit = num B NumBit := num_iso e _ _ fun a => relMap_equiv₁ e sNumBit a
  have hd : num A DenBit = num B DenBit := num_iso e _ _ fun a => relMap_equiv₁ e sDenBit a
  have hng : (∃ a : A, Neg a) ↔ ∃ b : B, Neg b :=
    ⟨fun ⟨a, ha⟩ => ⟨e a, (hneg a).mp ha⟩,
      fun ⟨b, hb⟩ => ⟨e.symm b, (hneg _).mpr (by simpa using hb)⟩⟩
  unfold inst
  rw [hword, hk, hn, hd]
  congr 1
  by_cases h : ∃ a : A, Neg a
  · simp only [h, hng.mp h, ↓reduceIte]
  · simp only [h, mt hng.mpr h, ↓reduceIte]

private theorem linOrd_iso : IsLinOrd (Le (A := A)) ↔ IsLinOrd (Le (A := B)) :=
  ⟨IsLinOrd.of_equiv e.toEquiv (le_iff e),
    IsLinOrd.of_equiv e.symm.toEquiv (fun b b' => (le_iff e.symm b b'))⟩

end Iso

/-! ## The problem and its well-formed instances -/

/-- `DiversityImplicit[δ_sum-min]` (decision variant) for the fixed part `q`, on finite
structures: the order `le` is a linear order and the instance `inst A` read off the structure
is a yes-instance of `Problem.IsYes q`. -/
def problem (q : Problem.Param) : DecisionProblem (L q) where
  Holds := fun A _ => IsLinOrd (Le (A := A)) ∧ Problem.IsYes q (inst A)
  iso_invariant := fun e => and_congr (linOrd_iso e) (by rw [inst_iso e])

/-- Well-formedness: `le` is a linear order (reflexive, transitive, antisymmetric, total). -/
noncomputable def wfSentence (q : Problem.Param) : (L q).Sentence :=
  fo% (∀ x, sLe(x, x)) ∧ (∀ x y z, sLe(x, y) ∧ sLe(y, z) → sLe(x, z)) ∧
    (∀ x y, sLe(x, y) ∧ sLe(y, x) → x ≐ y) ∧ (∀ x y, sLe(x, y) ∨ sLe(y, x))

/-- The well-formed structures: those satisfying `wfSentence q`. -/
noncomputable def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

theorem realize_wfSentence (q : Problem.Param) {A : Type} [Spec.Lang.Structure A] :
    A ⊨ wfSentence q ↔ IsLinOrd (Le (A := A)) := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_iAlls, Formula.realize_inf,
    Formula.realize_imp, Formula.realize_sup, Formula.realize_rel₂, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨fun a => h1 ![a], fun a b c hab hbc => h2 ![a, b, c] ⟨hab, hbc⟩,
      fun a b hab hba => h3 ![a, b] ⟨hab, hba⟩, fun a b => h4 ![a, b]⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨fun i => h1 (i 0), fun i h => h2 _ _ _ h.1 h.2, fun i h => h3 _ _ h.1 h.2,
      fun i => h4 (i 0) (i 1)⟩

/-! ## The encoding -/

/-- The relations of the encoded instance `x`, on the universe `Fin (size x + 1)` ordered as
usual: `pos` marks the first `|I|` elements, the element `i` carries the `i`-th letter of `I`,
and the bits of `k`, `|thNum|` and `thDen` at the element `i` are their binary digits of
place value `2 ^ i`; `neg` marks every element when `thNum < 0`. -/
def relB (x : Problem.Instance) : ∀ {n}, Rel n → (Fin n → Fin (Problem.size x + 1)) → Bool
  | _, .le, v => decide (v 0 ≤ v 1)
  | _, .pos, v => decide ((v 0 : ℕ) < x.repr.length)
  | _, .bit, v => x.repr.getD (v 0) false
  | _, .kBit, v => x.k.testBit (v 0)
  | _, .numBit, v => x.thNum.natAbs.testBit (v 0)
  | _, .neg, _ => decide (x.thNum < 0)
  | _, .denBit, v => x.thDen.testBit (v 0)

/-- The encoding of instances: the universe of `x` is `Fin (size x + 1)`, with the relations
`relB x`. -/
def encoding (q : Problem.Param) : Encoding (L q) Problem.Instance where
  size := Problem.size
  Univ := fun x => Fin (Problem.size x + 1)
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun x {_} R v => relB x R v
  card_le := Encoding.linear_bound (c := 1) fun x => by
    simp [Nat.card_eq_fintype_card]
  le_card := Encoding.linear_bound (c := 1) fun x => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega

theorem encoding_size (q : Problem.Param) : (encoding q).size = Problem.size := rfl

section Enc

variable (x : Problem.Instance)

/-- The universe of the encoded instance `x`. -/
abbrev EncU (x : Problem.Instance) : Type := Fin (Problem.size x + 1)

/-- The structure of the encoded instance `x` (the one `encoding` puts on its universe). -/
instance encStr (x : Problem.Instance) : Spec.Lang.Structure (EncU x) where
  funMap f := isEmptyElim f
  RelMap R v := relB x R v = true

private theorem enc_le (a b : EncU x) :
    Le a b ↔ a ≤ b :=
  decide_eq_true_iff

private theorem enc_pos (a : EncU x) :
    Pos a ↔ (a : ℕ) < x.repr.length :=
  decide_eq_true_iff

private theorem enc_bit (a : EncU x) :
    Bit a ↔ x.repr.getD (a : ℕ) false = true :=
  Iff.rfl

private theorem enc_kBit (a : EncU x) :
    KBit a ↔ x.k.testBit (a : ℕ) = true :=
  Iff.rfl

private theorem enc_numBit (a : EncU x) :
    NumBit a ↔ x.thNum.natAbs.testBit (a : ℕ) = true :=
  Iff.rfl

private theorem enc_denBit (a : EncU x) :
    DenBit a ↔ x.thDen.testBit (a : ℕ) = true :=
  Iff.rfl

private theorem enc_neg (a : EncU x) : Neg a ↔ x.thNum < 0 :=
  decide_eq_true_iff

private theorem enc_linOrd : IsLinOrd (Le (A := EncU x)) := by
  refine ⟨fun a => ?_, fun a b c hab hbc => ?_, fun a b hab hba => ?_, fun a b => ?_⟩
  · exact (enc_le x a a).mpr le_rfl
  · exact (enc_le x a c).mpr (le_trans ((enc_le x a b).mp hab) ((enc_le x b c).mp hbc))
  · exact le_antisymm ((enc_le x a b).mp hab) ((enc_le x b a).mp hba)
  · rcases le_total a b with h | h
    · exact Or.inl ((enc_le x a b).mpr h)
    · exact Or.inr ((enc_le x b a).mpr h)

private theorem enc_num (b : EncU x → Prop) (w : ℕ) (hw : Nat.size w ≤ Problem.size x)
    (hb : ∀ a, b a ↔ w.testBit (a : ℕ) = true) :
    num (EncU x) b = w := by
  refine binNum_fin_of_testBit (N := Problem.size x + 1) (Le := Le (A := EncU x))
    (enc_le x) w ?_ b hb
  exact lt_of_lt_of_le (Nat.lt_size_self w) (Nat.pow_le_pow_right (by norm_num) (by omega))

private theorem len_le : x.repr.length ≤ Problem.size x := by
  unfold Problem.size
  omega

/-- The positions of the word, enumerated in increasing order. -/
private theorem enc_binEnum :
    BinEnum (Le (A := EncU x)) Pos
      (Fin.castLE (Nat.le_succ_of_le (len_le x)) : Fin x.repr.length → EncU x) where
  injective := Fin.castLE_injective _
  posn_iff a := by
    rw [enc_pos]
    exact ⟨fun h => ⟨⟨a, h⟩, rfl⟩, fun ⟨p, hp⟩ => hp ▸ p.2⟩
  le_iff p p' := by
    rw [enc_le]
    exact Iff.rfl

private theorem enc_wordLen : wordLen (EncU x) = x.repr.length := by
  unfold wordLen
  have : {a : EncU x | Pos a} = Set.range
      (Fin.castLE (Nat.le_succ_of_le (len_le x)) : Fin x.repr.length → EncU x) := by
    ext a
    rw [Set.mem_ofPred_eq, (enc_binEnum x).posn_iff, Set.mem_range]
    exact exists_congr fun _ => eq_comm
  rw [this, Set.ncard_range_of_injective (Fin.castLE_injective _), Nat.card_eq_fintype_card,
    Fintype.card_fin]

private theorem enc_word : word (EncU x) = x.repr := by
  unfold word
  rw [enc_wordLen]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  have hi : i < x.repr.length := h2
  unfold letter
  have he := enc_binEnum x
  refine Bool.eq_iff_iff.mpr ((@decide_eq_true_iff _ (Classical.propDecidable _)).trans ?_)
  constructor
  · rintro ⟨p, hp, hr, hb⟩
    obtain ⟨j, rfl⟩ := (he.posn_iff p).mp hp
    rw [he.bitRank_eq] at hr
    rw [enc_bit] at hb
    simp only [Fin.val_castLE, hr] at hb
    simpa [hi] using hb
  · intro hb
    refine ⟨Fin.castLE (Nat.le_succ_of_le (len_le x)) ⟨i, hi⟩, (he.posn_iff _).mpr ⟨_, rfl⟩,
      he.bitRank_eq _, ?_⟩
    rw [enc_bit]
    simpa [hi] using hb

private theorem size_le_k : Nat.size x.k ≤ Problem.size x := by
  unfold Problem.size
  omega

private theorem size_le_num : Nat.size x.thNum.natAbs ≤ Problem.size x := by
  unfold Problem.size
  omega

private theorem size_le_den : Nat.size x.thDen ≤ Problem.size x := by
  unfold Problem.size
  omega

private theorem enc_inst : inst (EncU x) = x := by
  have hk := enc_num x KBit x.k (size_le_k x) (enc_kBit x)
  have hn := enc_num x NumBit x.thNum.natAbs (size_le_num x) (enc_numBit x)
  have hd := enc_num x DenBit x.thDen (size_le_den x) (enc_denBit x)
  have hneg : (∃ a : EncU x, Neg a) ↔ x.thNum < 0 :=
    ⟨fun ⟨a, ha⟩ => (enc_neg x a).mp ha, fun h => ⟨0, (enc_neg x 0).mpr h⟩⟩
  obtain ⟨repr, k, thNum, thDen⟩ := x
  unfold inst
  rw [enc_word, hk, hn, hd]
  congr 1
  by_cases h : thNum < 0
  · simp only [hneg.mpr h, ↓reduceIte]
    omega
  · simp only [mt hneg.mp h, ↓reduceIte]
    omega

theorem faithful (q : Problem.Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := by
  intro x
  have hlin := enc_linOrd x
  change _ ↔ (EncU x ⊨ wfSentence q ∧ IsLinOrd (Le (A := EncU x)) ∧
    Problem.IsYes q (inst (EncU x)))
  rw [enc_inst x, realize_wfSentence]
  exact ⟨fun h => ⟨hlin, hlin, h⟩, fun h => h.2.2⟩

end Enc

/-! ## The decoding -/

section Decoder

variable (S : FinPresentation Spec.Lang)

instance decLe : DecidableRel (Le (A := Fin S.card)) :=
  fun a b => inferInstanceAs (Decidable (S.relBool sLe ![a, b] = true))
instance decPos : DecidablePred (Pos (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool sPos ![a] = true))
instance decBit : DecidablePred (Bit (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool sBit ![a] = true))
instance decKBit : DecidablePred (KBit (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool sKBit ![a] = true))
instance decNumBit : DecidablePred (NumBit (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool sNumBit ![a] = true))
instance decNeg : DecidablePred (Neg (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool sNeg ![a] = true))
instance decDenBit : DecidablePred (DenBit (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool sDenBit ![a] = true))

/-- Whether the presented `le` is a linear order. -/
def linB : Bool :=
  decide (∀ a b c : Fin S.card, Le a a ∧ (Le a b → Le b c → Le a c) ∧
    (Le a b → Le b a → a = b) ∧ (Le a b ∨ Le b a))

/-- The rank of `p` among the elements satisfying `P`: the number of them strictly below `p`. -/
def rankB (P : Fin S.card → Prop) [DecidablePred P] (p : Fin S.card) : ℕ :=
  (Finset.univ.filter fun r => P r ∧ Le r p ∧ r ≠ p).card

/-- The number written in binary by the set `b`, every element being a bit position. -/
def numB (b : Fin S.card → Prop) [DecidablePred b] : ℕ :=
  ∑ p ∈ Finset.univ.filter b, 2 ^ rankB S (fun _ => True) p

/-- The word read off the presentation. -/
def wordB : List Bool :=
  (List.range (Finset.univ.filter (Pos (A := Fin S.card))).card).map fun i =>
    decide (∃ p : Fin S.card, Pos p ∧ rankB S Pos p = i ∧ Bit p)

/-- The instance read off the presentation. -/
def instB : Problem.Instance where
  repr := wordB S
  k := numB S KBit
  thNum := if decide (∃ a : Fin S.card, Neg a) then -(numB S NumBit : ℤ) else (numB S NumBit : ℤ)
  thDen := numB S DenBit

/-- The decoder: the instance read off a presentation whose `le` is a linear order, and
`none` otherwise. -/
def decode (S : FinPresentation Spec.Lang) : Option Problem.Instance :=
  if linB S then some (instB S) else none

theorem linB_iff : linB S = true ↔ IsLinOrd (Le (A := Fin S.card)) := by
  rw [linB, decide_eq_true_iff]
  constructor
  · intro h
    exact ⟨fun a => (h a a a).1, fun a b c => (h a b c).2.1, fun a b => (h a b b).2.2.1,
      fun a b => (h a b b).2.2.2⟩
  · rintro ⟨hr, ht, ha, hto⟩ a b c
    exact ⟨hr a, ht a b c, ha a b, hto a b⟩

private theorem rankB_eq (P : Fin S.card → Prop) [DecidablePred P] (p : Fin S.card) :
    rankB S P p = bitRank Le P p := by
  rw [rankB, bitRank, show {r | P r ∧ Le r p ∧ r ≠ p}
    = ↑(Finset.univ.filter fun r => P r ∧ Le r p ∧ r ≠ p) by ext r; simp,
    Set.ncard_coe_finset]

private theorem numB_eq (b : Fin S.card → Prop) [DecidablePred b] :
    numB S b = num (Fin S.card) b := by
  rw [numB, num, binNum, show {p : Fin S.card | True ∧ b p} = ↑(Finset.univ.filter b) by
    ext p; simp, finsum_mem_coe_finset]
  exact Finset.sum_congr rfl fun p _ => by rw [rankB_eq]

private theorem wordB_eq : wordB S = word (Fin S.card) := by
  have hlen : (Finset.univ.filter (Pos (A := Fin S.card))).card = wordLen (Fin S.card) := by
    rw [wordLen, show {a : Fin S.card | Pos a} = ↑(Finset.univ.filter (Pos (A := Fin S.card))) by
      ext a; simp, Set.ncard_coe_finset]
  rw [wordB, word, hlen]
  refine List.map_congr_left fun i _ => ?_
  unfold letter
  refine Bool.eq_iff_iff.mpr ((decide_eq_true_iff).trans (Iff.trans ?_
    (@decide_eq_true_iff _ (Classical.propDecidable _)).symm))
  simp only [rankB_eq]

private theorem instB_eq : instB S = inst (Fin S.card) := by
  unfold instB inst
  rw [wordB_eq, numB_eq, numB_eq, numB_eq]
  congr 1
  by_cases h : ∃ a : Fin S.card, Neg a
  · simp only [h, decide_true, ↓reduceIte]
  · simp only [h, decide_false, ↓reduceIte, Bool.false_eq_true]

theorem decode_sound (q : Problem.Param) (S : FinPresentation (L q)) (i : Problem.Instance)
    (hi : i ∈ decode S) : Problem.IsYes q i ↔ problem q (Fin S.card) := by
  unfold decode at hi
  split at hi
  · next hlin =>
    rw [Option.mem_def, Option.some.injEq] at hi
    subst hi
    change _ ↔ IsLinOrd (Le (A := Fin S.card)) ∧ Problem.IsYes q (inst (Fin S.card))
    rw [instB_eq]
    exact ⟨fun h => ⟨(linB_iff S).mp hlin, h⟩, fun h => h.2⟩
  · exact absurd hi (by simp)

theorem decode_total (q : Problem.Param) (S : FinPresentation (L q)) (_hpos : 0 < S.card)
    (hW : wellFormed q (Fin S.card)) : (decode S).isSome := by
  have hlin : linB S = true :=
    (linB_iff S).mpr ((realize_wfSentence q).mp hW)
  unfold decode
  rw [hlin]
  rfl

end Decoder

/-- The decoding of well-formed structures into instances. -/
def decoding (q : Problem.Param) :
    Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec := decode
  sound := decode_sound q
  total := decode_total q

end Spec

/-- Theorem 6.3, decision variant: for some implicit schema and ultrametric admitting an
implicit ultrametric tree, `DiversityImplicit[δ_sum-min]` on well-formed structures is NP-hard. -/
def MainStatement : Prop :=
  ∃ q, DescriptiveComplexity.NP.Hard (Spec.wellFormed q ⊓ Spec.problem q)
