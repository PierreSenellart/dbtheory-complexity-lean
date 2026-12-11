import Problem
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Numbers.BinRel
import DescriptiveComplexity.Counting.Class
import DescriptiveComplexity.Counting.Encoding
import DescriptiveComplexity.Counting.Restrict

/-!
# MCS Counting on binary strings, on finite structures

The statement of Corollary 6 of "The Complexity of Maximal Common Subsequence
Enumeration" (Buzzega, Conte, Kobayashi, Kurita, Punzi): *MCS Counting is
#P-complete, even on binary strings*, for the counting problem `Problem.count`
of `Problem.lean`.

## The encoding

An instance `S = [S₁, …, S_k]` is written as the word
`# S₁ # S₂ ⋯ # S_k` over the alphabet `{0, 1, #}`, of length
`Σᵢ |Sᵢ| + k = Problem.size S`, and the word is presented as a finite
structure in the usual way: its universe is the set of its positions, `le` is
the order of the positions, `delim` marks the positions carrying `#`, and `one`
marks the positions carrying `1` (a position marked by neither carries `0`).

## The problem on structures

A delimiter `s` opens a string: the positions after `s` and before the next
delimiter (`Spec.InBlock`). A binary string `X` is a subsequence of the string
opened by `s` when there is an *arrangement* of `X` there: an increasing list of
positions of that string carrying the letters of `X` (`Spec.SubseqOf`). The
common subsequences and the maximal common subsequences are then defined as in
`Problem.lean`, with the strings of the instance being those opened by the
delimiters (`Spec.IsCommon`, `Spec.IsMCSOf`), and `Spec.problem` counts the
maximal common subsequences.

## Well-formedness

`Spec.wfSentence` says that the structure is a word over `{0, 1, #}` that
starts with a delimiter: `le` is a linear order, every position that is not a
delimiter has a delimiter before it, and no delimiter carries the letter `1`.

## Main declarations

* `Spec.L`, `Spec.problem`, `Spec.wfSentence`, `Spec.wellFormed`;
* `Spec.encoding`, with `Spec.encoding_size`, and `Spec.faithful`;
* `Spec.decoding`, the computable decoder `Spec.decode` with its proofs;
* `MainStatement`, the statement of Corollary 6.
-/

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-- The relational vocabulary of words over `{0, 1, #}`: the order of the
positions, the positions carrying the delimiter `#`, and the positions carrying
the letter `1`. -/
fo_language L with mcs where
  /-- `le x y`: the position `x` comes no later than the position `y`. -/
  le : 2
  /-- `delim x`: the position `x` carries the delimiter `#`. -/
  delim : 1
  /-- `one x`: the position `x` carries the letter `1`. -/
  one : 1

section Reading

variable {A : Type} [Spec.L.Structure A]

/-- The position `x` comes no later than the position `y`. -/
def Le (x y : A) : Prop := RelMap mcsLe ![x, y]

/-- The position `x` comes strictly before the position `y`. -/
def Lt (x y : A) : Prop := Le x y ∧ x ≠ y

/-- The position `x` carries the delimiter `#`. -/
def Delim (x : A) : Prop := RelMap mcsDelim ![x]

/-- The position `x` carries the letter `1` (`true`); a position of a string
that does not carry `1` carries `0` (`false`). -/
def One (x : A) : Prop := RelMap mcsOne ![x]

/-- The position `p` belongs to the string opened by the delimiter `s`: `p`
comes after `s`, and no delimiter lies after `s` and no later than `p`. -/
def InBlock (s p : A) : Prop := Delim s ∧ Lt s p ∧ ∀ q, Lt s q → Le q p → ¬Delim q

/-- An arrangement of the binary string `X` in the string opened by `s`: the
list `qs` of positions of that string is strictly increasing, and its
positions carry the letters of `X`, in order. -/
def IsArrangement (X : Problem.BinString) (s : A) (qs : List A) : Prop :=
  qs.Pairwise Lt ∧ (∀ q ∈ qs, InBlock s q) ∧ List.Forall₂ (fun q b => One q ↔ b = true) qs X

/-- The binary string `X` is a subsequence of the string opened by `s`: it has
an arrangement there. -/
def SubseqOf (X : Problem.BinString) (s : A) : Prop := ∃ qs, IsArrangement X s qs

end Reading

/-- `X` is a common subsequence of the strings of the structure: a
subsequence of the string opened by every delimiter. -/
def IsCommon (A : Type) [Spec.L.Structure A] (X : Problem.BinString) : Prop :=
  ∀ s : A, Delim s → SubseqOf X s

/-- `X` is a maximal common subsequence of the strings of the structure: a
common subsequence, and no supersequence of `X` other than `X` is one. -/
def IsMCSOf (A : Type) [Spec.L.Structure A] (X : Problem.BinString) : Prop :=
  IsCommon A X ∧ ∀ Y, Problem.IsSubseq X Y → IsCommon A Y → Y = X

/-- **Well-formedness**, as a first-order sentence: `le` is a linear order
(reflexive, transitive, antisymmetric, total), every position that is not a
delimiter has a delimiter before it (the word starts with `#`), and no
delimiter carries the letter `1`. -/
noncomputable def wfSentence : Spec.L.Sentence :=
  fo% (∀ x, mcsLe(x, x)) ∧ (∀ x y z, mcsLe(x, y) → mcsLe(y, z) → mcsLe(x, z)) ∧
    (∀ x y, mcsLe(x, y) → mcsLe(y, x) → x ≐ y) ∧ (∀ x y, mcsLe(x, y) ∨ mcsLe(y, x)) ∧
    (∀ x, ¬ mcsDelim(x) → ∃ y, mcsDelim(y) ∧ mcsLe(y, x)) ∧ (∀ x, mcsDelim(x) → ¬ mcsOne(x))

/-- The meaning of `Spec.wfSentence` (see `Spec.realize_wfSentence`). -/
def IsWF (A : Type) [Spec.L.Structure A] : Prop :=
  IsLinOrd (Le : A → A → Prop) ∧ (∀ x : A, ¬Delim x → ∃ y, Delim y ∧ Le y x) ∧
    ∀ x : A, Delim x → ¬One x

/-- A structure satisfies `Spec.wfSentence` exactly when it is `Spec.IsWF`. -/
theorem realize_wfSentence {A : Type} [Spec.L.Structure A] : A ⊨ wfSentence ↔ IsWF A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_not,
    Formula.realize_sup, Formula.realize_rel₂, Formula.realize_rel₁, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl]
  unfold IsWF IsLinOrd Le Delim One
  simp only [and_assoc]
  refine and_congr ⟨fun h a => h fun _ => a, fun h i => h (i 0)⟩
    (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))
  · exact ⟨fun h a b c => h ![a, b, c], fun h i => h (i 0) (i 1) (i 2)⟩
  · exact ⟨fun h a b => h ![a, b], fun h i => h (i 0) (i 1)⟩
  · exact ⟨fun h a b => h ![a, b], fun h i => h (i 0) (i 1)⟩
  · exact ⟨fun h a ha => let ⟨i, hi⟩ := h (fun _ => a) ha; ⟨i 0, hi⟩,
      fun h i hi => let ⟨b, hb⟩ := h (i 0) hi; ⟨fun _ => b, hb⟩⟩
  · exact ⟨fun h a => h fun _ => a, fun h i => h (i 0)⟩

/-! ### Isomorphism invariance -/

section Iso

variable {A B : Type} [Spec.L.Structure A] [Spec.L.Structure B] (e : A ≃[Spec.L] B)
include e

/-- The order transports along an isomorphism. -/
theorem le_map (x y : A) : Le x y ↔ Le (e x) (e y) := relMap_equiv₂ e _ x y

/-- The strict order transports along an isomorphism. -/
theorem lt_map (x y : A) : Lt x y ↔ Lt (e x) (e y) :=
  and_congr (le_map e x y) (not_congr e.injective.eq_iff.symm)

/-- The delimiters transport along an isomorphism. -/
theorem delim_map (x : A) : Delim x ↔ Delim (e x) := relMap_equiv₁ e _ x

/-- The letters transport along an isomorphism. -/
theorem one_map (x : A) : One x ↔ One (e x) := relMap_equiv₁ e _ x

/-- The positions of a string transport along an isomorphism. -/
theorem inBlock_map (s p : A) : InBlock s p ↔ InBlock (e s) (e p) := by
  unfold InBlock
  refine and_congr (delim_map e s) (and_congr (lt_map e s p) ?_)
  refine e.toEquiv.forall_congr fun {q} => ?_
  exact imp_congr (lt_map e s q) (imp_congr (le_map e q p) (not_congr (delim_map e q)))

/-- Arrangements transport along an isomorphism. -/
theorem isArrangement_map (X : Problem.BinString) (s : A) (qs : List A) :
    IsArrangement X s qs ↔ IsArrangement X (e s) (qs.map e) := by
  unfold IsArrangement
  rw [List.pairwise_map, List.forall_mem_map, List.forall₂_map_left_iff]
  refine and_congr ?_ (and_congr ?_ ?_)
  · exact ⟨fun h => h.imp fun {a b} => (lt_map e a b).mp,
      fun h => h.imp fun {a b} => (lt_map e a b).mpr⟩
  · exact forall₂_congr fun q _ => inBlock_map e s q
  · refine ⟨fun h => h.imp fun {q b} hq => (one_map e q).symm.trans hq,
      fun h => h.imp fun {q b} hq => (one_map e q).trans hq⟩

/-- Subsequences of a string transport along an isomorphism. -/
theorem subseqOf_map (X : Problem.BinString) (s : A) : SubseqOf X s ↔ SubseqOf X (e s) := by
  constructor
  · rintro ⟨qs, hqs⟩
    exact ⟨qs.map e, (isArrangement_map e X s qs).mp hqs⟩
  · rintro ⟨qs, hqs⟩
    refine ⟨qs.map e.symm, (isArrangement_map e X s _).mpr ?_⟩
    rwa [List.map_map, show (e ∘ e.symm) = id from funext e.apply_symm_apply, List.map_id]

/-- Common subsequences are the same in isomorphic structures. -/
theorem isCommon_map (X : Problem.BinString) : IsCommon A X ↔ IsCommon B X :=
  e.toEquiv.forall_congr fun {s} => imp_congr (delim_map e s) (subseqOf_map e X s)

/-- Maximal common subsequences are the same in isomorphic structures. -/
theorem isMCSOf_map (X : Problem.BinString) : IsMCSOf A X ↔ IsMCSOf B X :=
  and_congr (isCommon_map e X) (forall_congr' fun Y => imp_congr Iff.rfl
    (imp_congr (isCommon_map e Y) Iff.rfl))

end Iso

/-- **MCS Counting, on finite structures**: the number of maximal common
subsequences of the strings opened by the delimiters of the structure (`0` if
there are infinitely many). -/
noncomputable def problem : CountingProblem Spec.L where
  Count A _ := Set.ncard {X : Problem.BinString | IsMCSOf A X}
  iso_invariant e := congrArg Set.ncard (Set.ext fun X => isMCSOf_map e X)

/-- The well-formed structures, as a decision problem. -/
noncomputable def wellFormed : DecisionProblem Spec.L := DecisionProblem.ofSentence wfSentence

/-! ### Structures whose common subsequences are those of an instance -/

section Bridge

/-- When the common subsequences of a structure are those of an instance `l`,
the count of the structure is the number of MCSs of `l`. -/
theorem count_eq (A : Type) [Spec.L.Structure A] (l : Problem.Instance)
    (h : ∀ X, IsCommon A X ↔ Problem.IsCommonSubseq l X) : problem A = Problem.count l := by
  rw [Problem.count_eq_ncard]
  show Set.ncard _ = _
  congr 1
  ext X
  simp only [Set.mem_ofPred_eq, IsMCSOf, Problem.IsMCS, h]

/-- A list sorted by an irreflexive asymmetric relation, all of whose members
belong to another list sorted by it, is a sublist of the latter. -/
theorem sublist_of_pairwise {α : Type} {R : α → α → Prop} (hirr : ∀ a, ¬R a a)
    (hasymm : ∀ a b, R a b → R b a → False) :
    ∀ {qs ps : List α}, qs.Pairwise R → ps.Pairwise R → (∀ q ∈ qs, q ∈ ps) → qs.Sublist ps
  | [], ps, _, _, _ => List.nil_sublist ps
  | q :: _, [], _, _, h => absurd (h q List.mem_cons_self) List.not_mem_nil
  | q :: qs, p :: ps, hq, hp, h => by
    rw [List.pairwise_cons] at hq hp
    by_cases hqp : q = p
    · subst hqp
      refine (sublist_of_pairwise hirr hasymm hq.2 hp.2 fun x hx => ?_).cons_cons q
      rcases List.mem_cons.mp (h x (List.mem_cons_of_mem _ hx)) with hxq | hx'
      · exact absurd (hxq ▸ hq.1 x hx) (hirr x)
      · exact hx'
    · have hqin : q ∈ ps := (List.mem_cons.mp (h q List.mem_cons_self)).resolve_left hqp
      refine (sublist_of_pairwise hirr hasymm (List.pairwise_cons.mpr hq) hp.2
        fun x hx => ?_).cons p
      rcases List.mem_cons.mp (h x hx) with hxp | hx'
      · exfalso
        rcases List.mem_cons.mp hx with hxq | hx''
        · exact hqp (hxq.symm.trans hxp)
        · exact hasymm _ _ (hxp ▸ hq.1 _ hx'') (hp.1 _ hqin)
      · exact hx'

variable {A : Type} [Spec.L.Structure A]

/-- When the positions `qs` carry the letters of `X`, then `X` is what any
function `ltr` computing the letters reads on `qs`. -/
theorem eq_map_of_forall₂ (ltr : A → Bool) (hltr : ∀ p, One p ↔ ltr p = true)
    {qs : List A} {X : Problem.BinString}
    (h : List.Forall₂ (fun q b => One q ↔ b = true) qs X) : X = qs.map ltr := by
  induction h with
  | nil => rfl
  | @cons q b qs X hqb _ ih =>
    rw [List.map_cons, ← ih]
    congr 1
    exact Bool.eq_iff_iff.mpr (hqb.symm.trans (hltr q))

/-- When `ps` lists the positions of the string opened by `s` in increasing
order, `X` is a subsequence of that string exactly when it is a subsequence of
the letters carried by `ps`. -/
theorem subseqOf_iff (hanti : ∀ x y : A, Le x y → Le y x → x = y) {s : A} {ps : List A}
    (hsort : ps.Pairwise Lt) (hmem : ∀ p, p ∈ ps ↔ InBlock s p) (ltr : A → Bool)
    (hltr : ∀ p, One p ↔ ltr p = true) (X : Problem.BinString) :
    SubseqOf X s ↔ X.Sublist (ps.map ltr) := by
  have hirr : ∀ a : A, ¬Lt a a := fun a h => h.2 rfl
  have hasymm : ∀ a b : A, Lt a b → Lt b a → False := fun a b h1 h2 =>
    h1.2 (hanti a b h1.1 h2.1)
  constructor
  · rintro ⟨qs, hqs, hin, hlet⟩
    rw [eq_map_of_forall₂ ltr hltr hlet]
    exact (sublist_of_pairwise hirr hasymm hqs hsort fun q hq => (hmem q).mpr (hin q hq)).map ltr
  · intro h
    obtain ⟨qs, hsub, rfl⟩ := List.sublist_map_iff.mp h
    exact ⟨qs, hsort.sublist hsub, fun q hq => (hmem q).mp (hsub.subset hq),
      List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun q _ => hltr q)⟩

end Bridge

/-! ### The encoder -/

section Encoder

/-- The positions of the word `# S₁ # S₂ ⋯ # S_k` encoding the instance `S`:
`⟨j, 0⟩` is the delimiter opening the string `S_j`, and `⟨j, k + 1⟩` is the
position of its letter number `k`. -/
abbrev Cell (S : Problem.Instance) : Type := Σ j : Fin S.length, Fin ((S.get j).length + 1)

/-- The relations of the encoded word, as computations: the order is
lexicographic (strings in their order in `S`, the delimiter of a string before
its letters, the letters in order), the delimiters are the cells `⟨j, 0⟩`, and
the cell `⟨j, k + 1⟩` carries `1` when the letter number `k` of `S_j` is
`true`. -/
def cellRel (S : Problem.Instance) {n : ℕ} (R : Spec.L.Relations n) : (Fin n → Cell S) → Bool :=
  match n, R with
  | _, .le => fun x =>
    decide ((x 0).1 < (x 1).1 ∨ ((x 0).1 = (x 1).1 ∧ (x 0).2.val ≤ (x 1).2.val))
  | _, .delim => fun x => decide ((x 0).2.val = 0)
  | _, .one => fun x =>
    Fin.cases (motive := fun _ => Bool) false (fun k => (S.get (x 0).1).get k) (x 0).2

/-- The encoded word has `Problem.size S` positions. -/
theorem card_cell (S : Problem.Instance) : Nat.card (Cell S) = Problem.size S := by
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one, List.get_eq_getElem, Problem.size]
  rw [Fin.sum_univ_fun_getElem S List.length]

end Encoder

/-- **The encoding** of an instance as the word `# S₁ # S₂ ⋯ # S_k`, whose
positions are `Spec.Cell S` and whose relations are computed by
`Spec.cellRel`. Its universe has exactly `Problem.size S` elements. -/
def encoding : Encoding Spec.L Problem.Instance where
  size := Problem.size
  Univ := Cell
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun S {_} R => cellRel S R
  card_le := Encoding.linear_bound (c := 1) fun S => by rw [card_cell]; omega
  le_card := Encoding.linear_bound (c := 1) fun S => by rw [card_cell]; omega

/-- The declared size of the encoding is `Problem.size`. -/
theorem encoding_size : encoding.size = Problem.size := rfl

/-- The structure of the encoded instance on its positions. -/
@[instance_reducible]
instance cellStr (S : Problem.Instance) : Spec.L.Structure (Cell S) := encoding.str S

/-! ### Faithfulness -/

section Faithful

variable (S : Problem.Instance)

/-- The order of an encoded word is lexicographic. -/
theorem enc_le (x y : Cell S) :
    Le x y ↔ x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2.val ≤ y.2.val) :=
  decide_eq_true_iff

/-- The delimiters of an encoded word are the cells `⟨j, 0⟩`. -/
theorem enc_delim (x : Cell S) : Delim x ↔ x.2.val = 0 :=
  decide_eq_true_iff

/-- Two cells with the same coordinates are equal. -/
theorem cell_ext {x y : Cell S} (h1 : x.1 = y.1) (h2 : x.2.val = y.2.val) : x = y := by
  obtain ⟨j, a⟩ := x
  obtain ⟨j', b⟩ := y
  dsimp only at h1 h2
  subst h1
  exact Sigma.ext rfl (heq_of_eq (Fin.ext h2))

/-- The order of an encoded word is linear. -/
theorem enc_isLinOrd : IsLinOrd (Le : Cell S → Cell S → Prop) := by
  refine ⟨fun a => ?_, fun a b c h1 h2 => ?_, fun a b h1 h2 => ?_, fun a b => ?_⟩
  · exact (enc_le S a a).mpr (Or.inr ⟨rfl, le_rfl⟩)
  · rw [enc_le, Fin.lt_def, Fin.ext_iff] at h1 h2 ⊢
    omega
  · rw [enc_le, Fin.lt_def, Fin.ext_iff] at h1 h2
    have h3 : a.1.val = b.1.val := by omega
    exact cell_ext S (Fin.ext h3) (by omega)
  · rw [enc_le, enc_le, Fin.lt_def, Fin.lt_def, Fin.ext_iff, Fin.ext_iff]
    omega

/-- Encoded words are well-formed. -/
theorem enc_wf : IsWF (Cell S) := by
  refine ⟨enc_isLinOrd S, fun x _ => ⟨⟨x.1, 0⟩, (enc_delim S _).mpr rfl, ?_⟩, fun x hx => ?_⟩
  · exact (enc_le S _ _).mpr (Or.inr ⟨rfl, Nat.zero_le _⟩)
  · obtain ⟨j, k⟩ := x
    have hk : k = 0 := Fin.ext ((enc_delim S _).mp hx)
    subst hk
    exact Bool.false_ne_true

/-- The positions of the string opened by the delimiter `⟨j, 0⟩` are the
cells `⟨j, k + 1⟩`. -/
theorem enc_inBlock (j : Fin S.length) (p : Cell S) :
    InBlock (⟨j, 0⟩ : Cell S) p ↔ p.1 = j ∧ p.2.val ≠ 0 := by
  constructor
  · rintro ⟨_, ⟨hle, hne⟩, hbtw⟩
    rw [enc_le] at hle
    dsimp only at hle
    rcases hle with hlt | ⟨heq, _⟩
    · exfalso
      rw [Fin.lt_def] at hlt
      have hj : j.val + 1 < S.length := by have := p.1.isLt; omega
      let q : Cell S := ⟨⟨j.val + 1, hj⟩, 0⟩
      refine hbtw q ⟨(enc_le S _ _).mpr (Or.inl ?_), ?_⟩ ?_ ((enc_delim S q).mpr rfl)
      · rw [Fin.lt_def]
        simp [q]
      · intro h
        have := congrArg (fun x : Cell S => x.1.val) h
        simp [q] at this
      · rw [enc_le]
        rcases Nat.lt_or_ge (j.val + 1) p.1.val with h | h
        · exact Or.inl (by rw [Fin.lt_def]; exact h)
        · exact Or.inr ⟨Fin.ext (by simp [q]; omega), Nat.zero_le _⟩
    · refine ⟨heq.symm, fun h0 => hne (cell_ext S heq ?_)⟩
      simp [h0]
  · rintro ⟨hj, hk⟩
    refine ⟨(enc_delim S _).mpr rfl, ⟨(enc_le S _ _).mpr (Or.inr ⟨hj.symm, Nat.zero_le _⟩), ?_⟩,
      fun q ⟨hsq, hne⟩ hqp hq => hne ?_⟩
    · rintro rfl
      exact hk rfl
    rw [enc_le] at hsq hqp
    rw [enc_delim] at hq
    dsimp only at hsq
    have hq1 : q.1 = j := by
      rw [Fin.ext_iff] at hj
      simp only [Fin.ext_iff, Fin.lt_def] at hsq hqp
      apply Fin.ext
      omega
    exact cell_ext S hq1.symm (by simp [hq])

/-- The positions of the `j`-th string of an encoded instance, in order. -/
def encPositions (j : Fin S.length) : List (Cell S) :=
  List.ofFn fun k : Fin (S.get j).length => (⟨j, k.succ⟩ : Cell S)

/-- The positions of a string are listed in increasing order. -/
theorem encPositions_pairwise (j : Fin S.length) : (encPositions S j).Pairwise Lt := by
  rw [encPositions, List.pairwise_ofFn]
  intro a b hab
  refine ⟨(enc_le S _ _).mpr (Or.inr ⟨rfl, ?_⟩), fun h => ?_⟩
  · simp only [Fin.val_succ]
    rw [Fin.lt_def] at hab
    omega
  · have := congrArg (fun x : Cell S => x.2.val) h
    simp only [Fin.val_succ] at this
    rw [Fin.lt_def] at hab
    omega

/-- The list `Spec.encPositions S j` lists the positions of the string opened by
`⟨j, 0⟩`. -/
theorem mem_encPositions (j : Fin S.length) (p : Cell S) :
    p ∈ encPositions S j ↔ InBlock (⟨j, 0⟩ : Cell S) p := by
  rw [enc_inBlock, encPositions, List.mem_ofFn]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨rfl, by simp⟩
  · rintro ⟨hj, hk⟩
    obtain ⟨j', k⟩ := p
    dsimp only at hj hk
    subst hj
    refine ⟨k.pred (fun h => hk (by simp [h])), ?_⟩
    simp

/-- The letter carried by a position of an encoded instance. -/
def encLetter (x : Cell S) : Bool := encoding.relBool S mcsOne ![x]

/-- The letters carried by the positions of the string opened by `⟨j, 0⟩` are
those of `S_j`. -/
theorem map_encPositions (j : Fin S.length) :
    (encPositions S j).map (encLetter S) = S.get j := by
  rw [encPositions, List.map_ofFn]
  conv_rhs => rw [← List.ofFn_get (S.get j)]
  rfl

/-- The common subsequences of an encoded word are those of the instance. -/
theorem enc_isCommon (X : Problem.BinString) :
    IsCommon (Cell S) X ↔ Problem.IsCommonSubseq S X := by
  have hanti := (enc_isLinOrd S).2.2.1
  constructor
  · intro h Si hSi
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hSi
    have := (subseqOf_iff hanti (encPositions_pairwise S j) (mem_encPositions S j)
      (encLetter S) (fun _ => Iff.rfl) X).mp (h _ ((enc_delim S _).mpr rfl))
    rwa [map_encPositions] at this
  · intro h s hs
    obtain ⟨j, k⟩ := s
    have hk : k = 0 := Fin.ext ((enc_delim S _).mp hs)
    subst hk
    refine (subseqOf_iff hanti (encPositions_pairwise S j) (mem_encPositions S j)
      (encLetter S) (fun _ => Iff.rfl) X).mpr ?_
    rw [map_encPositions]
    exact h _ (List.get_mem S j)

end Faithful

/-- **The encoding is faithful**: the restricted problem counts, on the encoded
word of an instance, the MCSs of the instance. -/
theorem faithful : encoding.CountFaithful Problem.count (problem.restrict wfSentence) := fun S => by
  show Problem.count S = (problem.restrict wfSentence) (Cell S)
  rw [CountingProblem.restrict_of_realize _ _ _ (realize_wfSentence.mpr (enc_wf S))]
  exact (count_eq _ S (enc_isCommon S)).symm

/-! ### The decoder -/

section Decoder

variable (P : FinPresentation Spec.L)

/-- The presented order, as a computation. -/
def leB (a b : Fin P.card) : Bool := P.relBool mcsLe ![a, b]

/-- The presented delimiters, as a computation. -/
def delimB (a : Fin P.card) : Bool := P.relBool mcsDelim ![a]

/-- The presented letters `1`, as a computation. -/
def oneB (a : Fin P.card) : Bool := P.relBool mcsOne ![a]

/-- Is the presented order a linear order? -/
def linB : Bool :=
  decide ((∀ a, leB P a a = true) ∧
    (∀ a b c, leB P a b = true → leB P b c = true → leB P a c = true) ∧
    (∀ a b, leB P a b = true → leB P b a = true → a = b) ∧
    ∀ a b, leB P a b = true ∨ leB P b a = true)

/-- `Spec.linB` decides whether the presented order is linear. -/
theorem linB_iff : linB P = true ↔ IsLinOrd (Le : Fin P.card → Fin P.card → Prop) :=
  decide_eq_true_iff

/-- Does the position `p` belong to the string opened by the delimiter `s`? -/
def inBlockB (s p : Fin P.card) : Bool :=
  decide (delimB P s = true ∧ (leB P s p = true ∧ s ≠ p) ∧
    ∀ q, (leB P s q = true ∧ s ≠ q) → leB P q p = true → ¬delimB P q = true)

/-- `Spec.inBlockB` decides `Spec.InBlock`. -/
theorem inBlockB_iff (s p : Fin P.card) : inBlockB P s p = true ↔ InBlock s p :=
  decide_eq_true_iff

/-- The positions of the string opened by the delimiter `s`, sorted by the
presented order. -/
def positionsB (s : Fin P.card) : List (Fin P.card) :=
  ((List.finRange P.card).filter (inBlockB P s)).mergeSort (leB P)

/-- The string opened by the delimiter `s`. -/
def wordB (s : Fin P.card) : Problem.BinString := (positionsB P s).map (oneB P)

/-- The delimiters, sorted by the presented order. -/
def delimsB : List (Fin P.card) :=
  ((List.finRange P.card).filter (delimB P)).mergeSort (leB P)

/-- The strings of the presented word, one per delimiter, in the presented order. -/
def decodeList : Problem.Instance := (delimsB P).map (wordB P)

/-- **The decoder**: on a presentation whose order is linear, the strings it
spells; `none` otherwise. -/
def decode : Option Problem.Instance :=
  if linB P then some (decodeList P) else none

variable {P}

/-- Under a linear presented order, sorting a duplicate-free list gives a
strictly increasing list. -/
theorem pairwise_lt_mergeSort (hlin : IsLinOrd (Le : Fin P.card → Fin P.card → Prop))
    (l : List (Fin P.card)) (hl : l.Nodup) : (l.mergeSort (leB P)).Pairwise Lt := by
  have h1 := List.pairwise_mergeSort (le := leB P) (fun a b c => hlin.2.1 a b c)
    (fun a b => Bool.or_eq_true_iff.mpr (hlin.2.2.2 a b)) l
  have h2 : (l.mergeSort (leB P)).Nodup := (List.mergeSort_perm l (leB P)).nodup_iff.mpr hl
  exact h1.and h2

/-- `Spec.positionsB P s` lists the positions of the string opened by `s`. -/
theorem mem_positionsB (s p : Fin P.card) : p ∈ positionsB P s ↔ InBlock s p := by
  rw [positionsB, (List.mergeSort_perm _ _).mem_iff, List.mem_filter, inBlockB_iff]
  exact and_iff_right (List.mem_finRange p)

/-- `Spec.delimsB P` lists the delimiters. -/
theorem mem_delimsB (s : Fin P.card) : s ∈ delimsB P ↔ Delim s := by
  rw [delimsB, (List.mergeSort_perm _ _).mem_iff, List.mem_filter]
  exact and_iff_right (List.mem_finRange s)

/-- Under a linear presented order, the common subsequences of the presented
structure are those of the decoded instance. -/
theorem decode_isCommon (hlin : IsLinOrd (Le : Fin P.card → Fin P.card → Prop))
    (X : Problem.BinString) :
    IsCommon (Fin P.card) X ↔ Problem.IsCommonSubseq (decodeList P) X := by
  have key : ∀ s : Fin P.card, SubseqOf X s ↔ Problem.IsSubseq X (wordB P s) := fun s =>
    subseqOf_iff hlin.2.2.1
      (pairwise_lt_mergeSort hlin _ ((List.nodup_finRange P.card).filter _))
      (mem_positionsB s) (oneB P) (fun _ => Iff.rfl) X
  constructor
  · intro h Si hSi
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hSi
    exact (key s).mp (h s ((mem_delimsB s).mp hs))
  · intro h s hs
    exact (key s).mpr (h _ (List.mem_map.mpr ⟨s, (mem_delimsB s).mpr hs, rfl⟩))

end Decoder

/-- **The decoding**: every presented structure whose order is linear, in
particular every well-formed one, decodes to the instance whose strings it
spells, with the same number of maximal common subsequences. -/
def decoding : CountDecoding Spec.L wellFormed Problem.count problem where
  dec := decode
  sound := fun P i hi => by
    unfold decode at hi
    by_cases h : linB P = true
    · simp only [h, ↓reduceIte, Option.mem_def, Option.some.injEq] at hi
      subst hi
      exact (count_eq _ _ (decode_isCommon ((linB_iff P).mp h))).symm
    · simp [h] at hi
  total := fun P _ hW => by
    have hlin := (realize_wfSentence.mp hW).1
    simp [decode, (linB_iff P).mpr hlin]

end Spec

/-- **Corollary 6**: MCS Counting is #P-complete, even on binary strings, under
one-call reductions, on well-formed structures. -/
def MainStatement : Prop :=
  DescriptiveComplexity.SharpP.OneCallComplete (Spec.problem.restrict Spec.wfSentence)
