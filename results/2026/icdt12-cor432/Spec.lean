import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Exponential.Classes

/-!
# `MA^L_dec` for `L ∈ {Datalog, sp-Datalog}` on finite structures (Corollary 4.3, item 2)

An instance `⟨Q, I, a⟩` of `Problem.Instance` is encoded as a *word structure*: its universe
is the set of positions of a word over the finite alphabet `Spec.Tok`, with a strict linear order
`lt` on the positions and one unary relation per token. The word is the serialization
`Spec.ser` of the instance:

* every rule, the answer predicate, every fact and every entry of the tuple is a chunk starting
  with a marker token (`rule`, `ans`, `fact`, `tup`);
* inside a rule, the head symbol comes first, then one chunk per head variable (marker `hv`)
  and one chunk per body literal (marker giving the kind of the literal);
* inside a literal or a fact, the symbol comes first, then one chunk per argument (marker
  `var`, `const` or `arg`);
* variable names, constants and names of intensional symbols are written in binary (digit
  tokens `b0`, `b1`, least significant first); arities of intensional symbols and indices of
  extensional relations are written in unary (tally token `u`), after being capped at
  `Spec.bound q x = size x + |Σ|`: the encoder writes `min (bound q x) n` tally tokens.

The marker tokens have levels (`Spec.lvl`) and a chunk only contains tokens of higher level,
so a word is cut into chunks by `Spec.chunksAux` and read back by `Spec.parse`, which reads
every word (a token out of place is ignored).

* `Spec.wfSentence`: the structure is a word structure (`lt` is a strict linear order and every
  element carries exactly one token);
* `Spec.problem`: the structure is isomorphic to the word structure of a word whose reading
  `Spec.parse` is a yes-instance;
* `Spec.encoding`, `Spec.faithful`, `Spec.decoding`: the encoding, its faithfulness, and the
  decoder, which reads a presented word structure along its order.
-/

namespace Spec

open FirstOrder FirstOrder.Language DescriptiveComplexity

/-- Tokens. -/
inductive Tok : Type
  | b0 | b1 | u
  | rule | ans | fact | tup
  | hv | kEdb | kIdb | kEq | kNegEdb | kNeq
  | var | const | arg
  deriving DecidableEq, Repr

/-- All tokens. -/
def allToks : List Tok :=
  [.b0, .b1, .u, .rule, .ans, .fact, .tup, .hv, .kEdb, .kIdb, .kEq, .kNegEdb, .kNeq,
    .var, .const, .arg]

theorem mem_allToks (a : Tok) : a ∈ allToks := by cases a <;> decide

instance : Fintype Tok := Fintype.ofList allToks mem_allToks

/-- Relation symbols. -/
inductive Rel : ℕ → Type
  | lt : Rel 2
  | tok (a : Tok) : Rel 1

/-- The vocabulary. -/
protected def lang : Language := ⟨fun _ => Empty, Rel⟩

instance : Spec.lang.IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-- The order symbol. -/
abbrev ltR : Spec.lang.Relations 2 := Rel.lt

/-- The token symbols. -/
abbrev tokR (a : Tok) : Spec.lang.Relations 1 := Rel.tok a

/-- Word relations. -/
def wordRel (w : List Tok) : ∀ {n : ℕ}, Spec.lang.Relations n → (Fin n → Fin w.length) → Bool
  | _, .lt, x => decide (x 0 < x 1)
  | _, .tok a, x => decide (w.get (x 0) = a)

/-- Word structure. -/
@[instance_reducible]
def wordStr (w : List Tok) : Spec.lang.Structure (Fin w.length) where
  funMap f := isEmptyElim f
  RelMap R x := wordRel w R x = true

/-- The well-formedness sentence. -/
noncomputable def wordSentence : Spec.lang.Sentence :=
  (∀' ∼ (Relations.boundedFormula₂ ltR &0 &0)) ⊓
  ((∀' ∀' ∀' ((Relations.boundedFormula₂ ltR &0 &1) ⟹
      ((Relations.boundedFormula₂ ltR &1 &2) ⟹
        (Relations.boundedFormula₂ ltR &0 &2)))) ⊓
  ((∀' ∀' ((Term.bdEqual &0 &1) ⊔ ((Relations.boundedFormula₂ ltR &0 &1) ⊔
      (Relations.boundedFormula₂ ltR &1 &0)))) ⊓
  ((∀' BoundedFormula.iSup fun a : Tok => Relations.boundedFormula₁ (tokR a) &0) ⊓
  (∀' BoundedFormula.iInf fun p : {p : Tok × Tok // p.1 ≠ p.2} =>
        ∼ ((Relations.boundedFormula₁ (tokR p.1.1) &0) ⊓
          (Relations.boundedFormula₁ (tokR p.1.2) &0))))))

/-- Being a word structure. -/
def IsWord (A : Type) [Spec.lang.Structure A] : Prop :=
  (∀ x : A, ¬ Structure.RelMap ltR ![x, x]) ∧
  (∀ x y z : A, Structure.RelMap ltR ![x, y] →
    Structure.RelMap ltR ![y, z] →
    Structure.RelMap ltR ![x, z]) ∧
  (∀ x y : A, x = y ∨ Structure.RelMap ltR ![x, y] ∨
    Structure.RelMap ltR ![y, x]) ∧
  (∀ x : A, ∃ a, Structure.RelMap (tokR a) ![x]) ∧
  (∀ x : A, ∀ a b : Tok, a ≠ b →
    ¬ (Structure.RelMap (tokR a) ![x] ∧ Structure.RelMap (tokR b) ![x]))

theorem realize_wordSentence (A : Type) [Spec.lang.Structure A] :
    A ⊨ wordSentence ↔ IsWord A := by
  simp only [wordSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_not, BoundedFormula.realize_imp,
    BoundedFormula.realize_sup, BoundedFormula.realize_rel₂, BoundedFormula.realize_rel₁,
    BoundedFormula.realize_bdEqual, BoundedFormula.realize_iSup, BoundedFormula.realize_iInf,
    IsWord, Subtype.forall, Prod.forall]
  exact Iff.rfl

theorem isWord_wordStr (w : List Tok) : @IsWord (Fin w.length) (wordStr w) := by
  let := wordStr w
  refine ⟨fun x h => ?_, fun x y z h1 h2 => ?_, fun x y => ?_, fun x => ⟨w.get x, ?_⟩,
    fun x a b hab h => ?_⟩
  · have : x < x := of_decide_eq_true h
    exact lt_irrefl _ this
  · have h1' : x < y := of_decide_eq_true h1
    have h2' : y < z := of_decide_eq_true h2
    exact decide_eq_true (h1'.trans h2')
  · rcases lt_trichotomy x y with h | h | h
    · exact Or.inr (Or.inl (decide_eq_true h))
    · exact Or.inl h
    · exact Or.inr (Or.inr (decide_eq_true h))
  · exact decide_eq_true rfl
  · obtain ⟨h1, h2⟩ := h
    have h1' : w.get x = a := of_decide_eq_true h1
    have h2' : w.get x = b := of_decide_eq_true h2
    exact hab (h1'.symm.trans h2')

/-- Two word structures are isomorphic only when they spell the same word. -/
theorem eq_of_equiv {w w' : List Tok}
    (e : @Language.Equiv Spec.lang (Fin w.length) (Fin w'.length) (wordStr w) (wordStr w')) :
    w = w' := by
  let := wordStr w
  let := wordStr w'
  have hlt : ∀ i j : Fin w.length, e i < e j ↔ i < j := by
    intro i j
    have h := e.map_rel ltR ![i, j]
    have h' : (wordRel w' ltR (e ∘ ![i, j]) = true) ↔ (wordRel w ltR ![i, j] = true) := h
    simpa [wordRel] using h'
  let o : Fin w.length ≃o Fin w'.length :=
    { toEquiv := e.toEquiv
      map_rel_iff' := by
        intro a b
        change e a ≤ e b ↔ a ≤ b
        rw [← not_lt, ← not_lt, hlt] }
  have hlen : w.length = w'.length := by
    simpa using Fintype.card_congr e.toEquiv
  apply List.ext_get hlen
  intro n h1 h2
  have hv : ((e ⟨n, h1⟩ : Fin w'.length) : ℕ) = n := Fin.coe_orderIso_apply o ⟨n, h1⟩
  have h := e.map_rel (tokR (w.get ⟨n, h1⟩)) ![⟨n, h1⟩]
  have h' : (wordRel w' (tokR (w.get ⟨n, h1⟩)) (e ∘ ![⟨n, h1⟩]) = true) ↔
      (wordRel w (tokR (w.get ⟨n, h1⟩)) ![⟨n, h1⟩] = true) := h
  simp only [wordRel, Function.comp_apply, Matrix.cons_val_zero, decide_true, iff_true] at h'
  have h'' := of_decide_eq_true h'
  rw [← h'']
  congr 1
  exact Fin.ext hv

/-! ### Reading a word off a presented structure -/

section Presentation

variable (S : FinPresentation Spec.lang)

/-- The order of a presentation. -/
def ltB (i j : Fin S.card) : Bool := S.relBool ltR ![i, j]

/-- The token predicates of a presentation. -/
def tokB (a : Tok) (i : Fin S.card) : Bool := S.relBool (tokR a) ![i]

/-- The position of an element: the number of elements before it. -/
def rank (i : Fin S.card) : ℕ := (Finset.univ.filter (fun j => ltB S j i = true)).card

/-- The token carried by an element (the first one, in the order of `allToks`). -/
def tokAt (i : Fin S.card) : Tok := (allToks.find? (fun a => tokB S a i)).getD .b0

/-- The element at a position. -/
def elemAt (k : Fin S.card) : Fin S.card :=
  ((List.finRange S.card).find? (fun i => rank S i == k.val)).getD k

/-- The word spelled by a presentation, read along its order. -/
def wordOf : List Tok := List.ofFn (fun k : Fin S.card => tokAt S (elemAt S k))

/-- The computable check that a presentation is a word structure. -/
def wordCheck : Bool :=
  decide ((∀ i, ¬ ltB S i i = true) ∧
    (∀ i j k, ltB S i j = true → ltB S j k = true → ltB S i k = true) ∧
    (∀ i j, i = j ∨ ltB S i j = true ∨ ltB S j i = true) ∧
    (∀ i, ∃ a, tokB S a i = true) ∧
    (∀ i, ∀ a b : Tok, a ≠ b → ¬ (tokB S a i = true ∧ tokB S b i = true)))

theorem wordCheck_iff : wordCheck S = true ↔ @IsWord (Fin S.card) (FinPresentation.str S) := by
  simp only [wordCheck, decide_eq_true_eq, IsWord]
  exact Iff.rfl

variable {S}

theorem length_wordOf : (wordOf S).length = S.card := List.length_ofFn

section Word

variable (hW : @IsWord (Fin S.card) (FinPresentation.str S))
include hW

private theorem w_irrefl (i : Fin S.card) : ¬ ltB S i i = true := hW.1 i

private theorem w_trans {i j k : Fin S.card} (h1 : ltB S i j = true) (h2 : ltB S j k = true) :
    ltB S i k = true := hW.2.1 i j k h1 h2

private theorem w_total (i j : Fin S.card) : i = j ∨ ltB S i j = true ∨ ltB S j i = true :=
  hW.2.2.1 i j

private theorem w_tok (i : Fin S.card) : ∃ a, tokB S a i = true := hW.2.2.2.1 i

private theorem w_tokUnique {i : Fin S.card} {a b : Tok} (ha : tokB S a i = true)
    (hb : tokB S b i = true) : a = b := by
  by_contra hab
  exact hW.2.2.2.2 i a b hab ⟨ha, hb⟩

theorem rank_lt_rank {i j : Fin S.card} (h : ltB S i j = true) : rank S i < rank S j := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨i, by simpa using h, by simpa using w_irrefl hW i⟩
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact w_trans hW hk h

theorem rank_lt_card (i : Fin S.card) : rank S i < S.card := by
  have : rank S i < (Finset.univ : Finset (Fin S.card)).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
    exact ⟨i, Finset.mem_univ _, by simpa using w_irrefl hW i⟩
  simpa using this

theorem rank_lt_iff (i j : Fin S.card) : rank S i < rank S j ↔ ltB S i j = true := by
  refine ⟨fun h => ?_, rank_lt_rank hW⟩
  rcases w_total hW i j with hij | hij | hij
  · subst hij; exact absurd h (lt_irrefl _)
  · exact hij
  · exact absurd (rank_lt_rank hW hij) (lt_asymm h)

theorem rank_injective : Function.Injective (rank S) := by
  intro i j h
  rcases w_total hW i j with hij | hij | hij
  · exact hij
  · exact absurd h (rank_lt_rank hW hij).ne
  · exact absurd h (rank_lt_rank hW hij).ne'

theorem elemAt_rank (i : Fin S.card) : elemAt S ⟨rank S i, rank_lt_card hW i⟩ = i := by
  unfold elemAt
  cases h : (List.finRange S.card).find? (fun j => rank S j == rank S i) with
  | none =>
    rw [List.find?_eq_none] at h
    exact absurd (by simp) (h i (List.mem_finRange i))
  | some j =>
    have := List.find?_some h
    simp only [beq_iff_eq] at this
    exact rank_injective hW this

theorem tokAt_eq_iff (i : Fin S.card) (a : Tok) : tokAt S i = a ↔ tokB S a i = true := by
  unfold tokAt
  cases h : allToks.find? (fun b => tokB S b i) with
  | none =>
    rw [List.find?_eq_none] at h
    obtain ⟨b, hb⟩ := w_tok hW i
    exact absurd hb (h b (mem_allToks b))
  | some b =>
    have hb : tokB S b i = true := List.find?_some (p := fun b => tokB S b i) h
    simp only [Option.getD_some]
    exact ⟨fun hab => hab ▸ hb, fun ha => w_tokUnique hW hb ha⟩

/-- The renumbering of a presented word structure along its order. -/
noncomputable def rankEquiv : Fin S.card ≃ Fin (wordOf S).length :=
  Equiv.ofBijective (fun i => ⟨rank S i, (length_wordOf (S := S)).symm ▸ rank_lt_card hW i⟩) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j h => rank_injective hW (congrArg Fin.val h), by simp [length_wordOf]⟩)

theorem wordOf_get_rank (i : Fin S.card) :
    (wordOf S).get (rankEquiv hW i) = tokAt S i := by
  have h := elemAt_rank hW i
  simp only [wordOf, List.get_ofFn]
  convert congrArg (tokAt S) h using 2
  exact congrArg _ (Fin.ext rfl)

/-- A presented word structure is isomorphic to the word structure of its word. -/
noncomputable def wordEquiv :
    @Language.Equiv Spec.lang (Fin S.card) (Fin (wordOf S).length) (FinPresentation.str S)
      (wordStr (wordOf S)) :=
  letI := wordStr (wordOf S)
  { toEquiv := rankEquiv hW
    map_fun' := fun {_} f _ => isEmptyElim f
    map_rel' := fun {n} R x => by
      cases R with
      | lt =>
        change wordRel (wordOf S) ltR (rankEquiv hW ∘ x) = true ↔ S.relBool ltR x = true
        have hx : x = ![x 0, x 1] := by
          funext k; fin_cases k <;> rfl
        rw [hx]
        simp only [wordRel, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact decide_eq_true_iff.trans (rank_lt_iff hW (x 0) (x 1))
      | tok a =>
        change wordRel (wordOf S) (tokR a) (rankEquiv hW ∘ x) = true ↔ S.relBool (tokR a) x = true
        have hx : x = ![x 0] := by
          funext k; fin_cases k; rfl
        rw [hx]
        have h := wordOf_get_rank hW (x 0)
        simp only [wordRel, Function.comp_apply, Matrix.cons_val_zero, h, decide_eq_true_eq]
        exact tokAt_eq_iff hW _ _ }

end Word

end Presentation

/-! ### Serialization -/

open Problem

/-- The nesting level of a token: a token of level `k` starts a chunk of level `k`. -/
def lvl : Tok → ℕ
  | .rule | .ans | .fact | .tup => 0
  | .hv | .kEdb | .kIdb | .kEq | .kNegEdb | .kNeq => 1
  | .var | .const | .arg => 2
  | .b0 | .b1 | .u => 3

/-- Whether a token has level `k`. -/
def isLvl (k : ℕ) (t : Tok) : Bool := lvl t == k

/-- Splitting a word into chunks, each starting with a token satisfying `p`: the first
component is the prefix before the first such token, the second one the list of chunks. -/
def chunksAux (p : Tok → Bool) : List Tok → List Tok × List (List Tok)
  | [] => ([], [])
  | t :: w =>
    let r := chunksAux p w
    if p t then ([], (t :: r.1) :: r.2) else (t :: r.1, r.2)

theorem chunksAux_prefix (p : Tok → Bool) (pre w : List Tok) (h : ∀ t ∈ pre, p t = false) :
    chunksAux p (pre ++ w) = (pre ++ (chunksAux p w).1, (chunksAux p w).2) := by
  induction pre with
  | nil => rfl
  | cons t pre ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.cons_append, chunksAux, h.1, ih h.2]
    rfl

/-- A list of chunks of level `k`: each starts with a token of level `k`, followed by
tokens of higher level. -/
def GoodChunks (k : ℕ) (cs : List (List Tok)) : Prop :=
  ∀ c ∈ cs, ∃ t body, c = t :: body ∧ lvl t = k ∧ ∀ s ∈ body, k < lvl s

theorem chunksAux_good (k : ℕ) (cs : List (List Tok)) (h : GoodChunks k cs) (w : List Tok)
    (hw : (chunksAux (isLvl k) w).1 = []) :
    chunksAux (isLvl k) (cs.flatten ++ w) = ([], cs ++ (chunksAux (isLvl k) w).2) := by
  induction cs with
  | nil => simp only [List.flatten_nil, List.nil_append]; exact Prod.ext hw rfl
  | cons c cs ih =>
    obtain ⟨t, body, rfl, ht, hb⟩ := h c List.mem_cons_self
    have ih' := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    have hb' : ∀ s ∈ body, isLvl k s = false := fun s hs => by
      simp only [isLvl, beq_eq_false_iff_ne]; exact (hb s hs).ne'
    simp only [List.flatten_cons, List.cons_append, List.append_assoc, chunksAux, isLvl, ht,
      beq_self_eq_true, ite_true]
    rw [chunksAux_prefix _ _ _ hb', ih']
    simp

theorem chunksAux_flatten (k : ℕ) (cs : List (List Tok)) (h : GoodChunks k cs) :
    chunksAux (isLvl k) cs.flatten = ([], cs) := by
  have := chunksAux_good k cs h [] rfl
  simpa [chunksAux] using this

theorem chunksAux_pre_flatten (k : ℕ) (pre : List Tok) (hpre : ∀ s ∈ pre, k < lvl s)
    (cs : List (List Tok)) (h : GoodChunks k cs) :
    chunksAux (isLvl k) (pre ++ cs.flatten) = (pre, cs) := by
  rw [chunksAux_prefix _ _ _ (fun s hs => by
    simp only [isLvl, beq_eq_false_iff_ne]; exact (hpre s hs).ne'), chunksAux_flatten k cs h]
  simp

theorem GoodChunks.append {k : ℕ} {cs cs' : List (List Tok)} (h : GoodChunks k cs)
    (h' : GoodChunks k cs') : GoodChunks k (cs ++ cs') := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact h c hc
  · exact h' c hc

theorem GoodChunks.le {k : ℕ} {cs : List (List Tok)} (h : GoodChunks k cs) :
    ∀ s ∈ cs.flatten, k ≤ lvl s := by
  intro s hs
  obtain ⟨c, hc, hsc⟩ := List.mem_flatten.mp hs
  obtain ⟨t, body, rfl, ht, hb⟩ := h c hc
  rcases List.mem_cons.mp hsc with rfl | hs'
  · exact ht.ge
  · exact (hb s hs').le

theorem goodChunks_map {α : Type} (k : ℕ) (l : List α) (f : α → List Tok)
    (h : ∀ a, ∃ t body, f a = t :: body ∧ lvl t = k ∧ ∀ s ∈ body, k < lvl s) :
    GoodChunks k (l.map f) := by
  intro c hc
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hc
  exact h a

theorem filterMap_eq_map' {α β γ : Type} (l : List α) (f : α → γ) (sel : γ → Option β)
    (h : α → β) (hs : ∀ a, sel (f a) = some (h a)) : (l.map f).filterMap sel = l.map h := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hs, ih]

theorem filterMap_eq_nil' {α β γ : Type} (l : List α) (f : α → γ) (sel : γ → Option β)
    (hs : ∀ a, sel (f a) = none) : (l.map f).filterMap sel = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hs, ih]

/-! #### Numbers -/

/-- A binary digit as a token. -/
def tokOfBit (b : Bool) : Tok := if b then .b1 else .b0

/-- A token as a binary digit. -/
def bitOfTok : Tok → Option Bool
  | .b0 => some false
  | .b1 => some true
  | _ => none

/-- The number with the given binary digits, least significant first. -/
def ofBits : List Bool → ℕ
  | [] => 0
  | b :: l => Nat.bit b (ofBits l)

theorem ofBits_bits (n : ℕ) : ofBits n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [ofBits]
  | bit b n h ih => rw [Nat.bits_append_bit _ _ h]; simp [ofBits, ih]

/-- A number in binary, least significant digit first. -/
def serBin (n : ℕ) : List Tok := n.bits.map tokOfBit

/-- Reading a number in binary: the digit tokens of a word. -/
def parseBin (w : List Tok) : ℕ := ofBits (w.filterMap bitOfTok)

/-- A number in unary. -/
def serUn (k : ℕ) : List Tok := List.replicate k .u

/-- Reading a number in unary: the number of tally tokens of a word. -/
def parseUn (w : List Tok) : ℕ := w.count .u

theorem filterMap_serBin (n : ℕ) : (serBin n).filterMap bitOfTok = n.bits := by
  unfold serBin
  induction n.bits with
  | nil => rfl
  | cons b l ih => cases b <;> simp [tokOfBit, bitOfTok, ih]

theorem filterMap_serUn (k : ℕ) : (serUn k).filterMap bitOfTok = [] := by
  unfold serUn
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, bitOfTok]

theorem count_serBin (n : ℕ) : (serBin n).count .u = 0 := by
  unfold serBin
  induction n.bits with
  | nil => rfl
  | cons b l ih => cases b <;> simp [tokOfBit, ih]

theorem count_serUn (k : ℕ) : (serUn k).count .u = k := by
  simp [serUn]

theorem parseBin_serBin (n : ℕ) : parseBin (serBin n) = n := by
  simp [parseBin, filterMap_serBin, ofBits_bits]

theorem lvl_serBin (n : ℕ) : ∀ s ∈ serBin n, lvl s = 3 := by
  intro s hs
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hs
  cases b <;> rfl

theorem lvl_serUn (k : ℕ) : ∀ s ∈ serUn k, lvl s = 3 := by
  intro s hs
  rw [serUn, List.mem_replicate] at hs
  rw [hs.2]; rfl

/-! #### Symbols, terms, literals, rules, facts -/

/-- An intensional symbol: its name in binary, then its (capped) arity in unary. -/
def serSym (C : ℕ) (S : IdbSym) : List Tok := serBin S.name ++ serUn (min C S.arity)

/-- Reading an intensional symbol. -/
def parseSym (w : List Tok) : IdbSym := ⟨parseBin w, parseUn w⟩

/-- Capping at `C`. -/
def capF (C : ℕ) : ℕ → ℕ := fun a => min C a

@[simp] theorem capF_apply (C a : ℕ) : capF C a = min C a := rfl

/-- Capping the arity of an intensional symbol. -/
def capSym (g : ℕ → ℕ) (S : IdbSym) : IdbSym := ⟨S.name, g S.arity⟩

theorem parseSym_serSym (C : ℕ) (S : IdbSym) : parseSym (serSym C S) = capSym (capF C) S := by
  simp [parseSym, serSym, capSym, parseBin, parseUn, List.filterMap_append, filterMap_serBin,
    filterMap_serUn, ofBits_bits, count_serBin, count_serUn]

theorem lvl_serSym (C : ℕ) (S : IdbSym) : ∀ s ∈ serSym C S, 3 = lvl s := by
  intro s hs
  rcases List.mem_append.mp hs with hs | hs
  · exact (lvl_serBin _ s hs).symm
  · exact (lvl_serUn _ s hs).symm

/-- A term: its kind, then its name in binary. -/
def serTerm : Term → List Tok
  | .var x => .var :: serBin x
  | .const c => .const :: serBin c

/-- Reading a term chunk. -/
def selTerm : List Tok → Option Term
  | .var :: b => some (.var (parseBin b))
  | .const :: b => some (.const (parseBin b))
  | _ => none

theorem selTerm_serTerm (t : Term) : selTerm (serTerm t) = some t := by
  cases t <;> simp [serTerm, selTerm, parseBin_serBin]

theorem serTerm_good (t : Term) :
    ∃ a body, serTerm t = a :: body ∧ lvl a = 2 ∧ ∀ s ∈ body, 2 < lvl s := by
  cases t with
  | var x => exact ⟨_, _, rfl, rfl, fun s hs => by rw [lvl_serBin _ s hs]; decide⟩
  | const c => exact ⟨_, _, rfl, rfl, fun s hs => by rw [lvl_serBin _ s hs]; decide⟩

/-- A list of terms. -/
def serTerms (ts : List Term) : List Tok := (ts.map serTerm).flatten

/-- Reading a list of term chunks. -/
def parseTerms (cs : List (List Tok)) : List Term := cs.filterMap selTerm

theorem parseTerms_map (ts : List Term) : parseTerms (ts.map serTerm) = ts := by
  rw [parseTerms, filterMap_eq_map' ts serTerm selTerm id selTerm_serTerm, List.map_id]

theorem serTerms_good (ts : List Term) : GoodChunks 2 (ts.map serTerm) :=
  goodChunks_map 2 ts serTerm serTerm_good

/-- A literal: its kind, then its symbol, then its terms. -/
def serLit (C : ℕ) : Literal → List Tok
  | .edb R ts => .kEdb :: (serUn (min C R) ++ serTerms ts)
  | .idb S ts => .kIdb :: (serSym C S ++ serTerms ts)
  | .eq s t => .kEq :: serTerms [s, t]
  | .negEdb R ts => .kNegEdb :: (serUn (min C R) ++ serTerms ts)
  | .neq s t => .kNeq :: serTerms [s, t]

/-- The default term, standing for a missing argument of an (in)equality. -/
def dfltTerm : Term := .var 0

/-- Reading a literal chunk. -/
def selLit : List Tok → Option Literal
  | .kEdb :: b =>
    some (.edb (parseUn (chunksAux (isLvl 2) b).1) (parseTerms (chunksAux (isLvl 2) b).2))
  | .kIdb :: b =>
    some (.idb (parseSym (chunksAux (isLvl 2) b).1) (parseTerms (chunksAux (isLvl 2) b).2))
  | .kEq :: b =>
    some (.eq ((parseTerms (chunksAux (isLvl 2) b).2).getD 0 dfltTerm)
      ((parseTerms (chunksAux (isLvl 2) b).2).getD 1 dfltTerm))
  | .kNegEdb :: b =>
    some (.negEdb (parseUn (chunksAux (isLvl 2) b).1) (parseTerms (chunksAux (isLvl 2) b).2))
  | .kNeq :: b =>
    some (.neq ((parseTerms (chunksAux (isLvl 2) b).2).getD 0 dfltTerm)
      ((parseTerms (chunksAux (isLvl 2) b).2).getD 1 dfltTerm))
  | _ => none

/-- Capping the extensional indices and intensional arities of a literal. -/
def capLit (g : ℕ → ℕ) : Literal → Literal
  | .edb R ts => .edb (g R) ts
  | .idb S ts => .idb (capSym g S) ts
  | .eq s t => .eq s t
  | .negEdb R ts => .negEdb (g R) ts
  | .neq s t => .neq s t

theorem chunks_un_terms (k : ℕ) (ts : List Term) :
    chunksAux (isLvl 2) (serUn k ++ serTerms ts) = (serUn k, ts.map serTerm) :=
  chunksAux_pre_flatten 2 _ (fun s hs => by rw [lvl_serUn _ s hs]; decide) _ (serTerms_good ts)

theorem chunks_sym_terms (C : ℕ) (S : IdbSym) (ts : List Term) :
    chunksAux (isLvl 2) (serSym C S ++ serTerms ts) = (serSym C S, ts.map serTerm) :=
  chunksAux_pre_flatten 2 _ (fun s hs => by rw [← lvl_serSym C S s hs]; decide) _
    (serTerms_good ts)

theorem chunks_terms (ts : List Term) :
    chunksAux (isLvl 2) (serTerms ts) = ([], ts.map serTerm) :=
  chunksAux_flatten 2 _ (serTerms_good ts)

theorem selLit_serLit (C : ℕ) (l : Literal) : selLit (serLit C l) = some (capLit (capF C) l) := by
  cases l with
  | edb R ts => simp [serLit, selLit, capLit, chunks_un_terms, parseTerms_map, parseUn,
      count_serUn]
  | idb S ts => simp [serLit, selLit, capLit, chunks_sym_terms, parseTerms_map, parseSym_serSym]
  | eq s t => simp [serLit, selLit, capLit, chunks_terms, parseTerms, selTerm_serTerm]
  | negEdb R ts => simp [serLit, selLit, capLit, chunks_un_terms, parseTerms_map, parseUn,
      count_serUn]
  | neq s t => simp [serLit, selLit, capLit, chunks_terms, parseTerms, selTerm_serTerm]

theorem serLit_good (C : ℕ) (l : Literal) :
    ∃ a body, serLit C l = a :: body ∧ lvl a = 1 ∧ ∀ s ∈ body, 1 < lvl s := by
  have hT : ∀ ts : List Term, ∀ s ∈ serTerms ts, 1 < lvl s := fun ts s hs =>
    Nat.lt_of_lt_of_le (by decide) ((serTerms_good ts).le s hs)
  have hU : ∀ k, ∀ s ∈ serUn k, 1 < lvl s := fun k s hs => by rw [lvl_serUn _ s hs]; decide
  have hS : ∀ S, ∀ s ∈ serSym C S, 1 < lvl s := fun S s hs => by
    rw [← lvl_serSym C S s hs]; decide
  cases l with
  | edb R ts => exact ⟨_, _, rfl, rfl, fun s hs => (List.mem_append.mp hs).elim (hU _ s) (hT _ s)⟩
  | idb S ts => exact ⟨_, _, rfl, rfl, fun s hs => (List.mem_append.mp hs).elim (hS _ s) (hT _ s)⟩
  | eq s t => exact ⟨_, _, rfl, rfl, hT _⟩
  | negEdb R ts =>
    exact ⟨_, _, rfl, rfl, fun s hs => (List.mem_append.mp hs).elim (hU _ s) (hT _ s)⟩
  | neq s t => exact ⟨_, _, rfl, rfl, hT _⟩

/-- A head variable: a marker, then its name in binary. -/
def hvChunk (v : ℕ) : List Tok := .hv :: serBin v

/-- Reading a head-variable chunk. -/
def selHv : List Tok → Option ℕ
  | .hv :: b => some (parseBin b)
  | _ => none

theorem hvChunk_good (v : ℕ) :
    ∃ a body, hvChunk v = a :: body ∧ lvl a = 1 ∧ ∀ s ∈ body, 1 < lvl s :=
  ⟨_, _, rfl, rfl, fun s hs => by rw [lvl_serBin _ s hs]; decide⟩

/-- A rule: a marker, its head symbol, its head variables, its body literals. -/
def serRule (C : ℕ) (r : Rule) : List Tok :=
  .rule :: (serSym C r.headSym ++ (r.headVars.map hvChunk ++ r.body.map (serLit C)).flatten)

/-- Reading the content of a rule chunk. -/
def parseRuleBody (b : List Tok) : Rule :=
  ⟨parseSym (chunksAux (isLvl 1) b).1, (chunksAux (isLvl 1) b).2.filterMap selHv,
    (chunksAux (isLvl 1) b).2.filterMap selLit⟩

/-- Reading a rule chunk. -/
def selRule : List Tok → Option Rule
  | .rule :: b => some (parseRuleBody b)
  | _ => none

/-- Capping a rule. -/
def capRule (g : ℕ → ℕ) (r : Rule) : Rule :=
  ⟨capSym g r.headSym, r.headVars, r.body.map (capLit g)⟩

theorem selRule_serRule (C : ℕ) (r : Rule) : selRule (serRule C r) = some (capRule (capF C) r) := by
  have hgood : GoodChunks 1 (r.headVars.map hvChunk ++ r.body.map (serLit C)) :=
    (goodChunks_map 1 _ _ hvChunk_good).append (goodChunks_map 1 _ _ (serLit_good C))
  have hc := chunksAux_pre_flatten 1 (serSym C r.headSym)
    (fun s hs => by rw [← lvl_serSym C _ s hs]; decide) _ hgood
  have h1 : (r.body.map (serLit C)).filterMap selHv = [] :=
    filterMap_eq_nil' _ _ _ (fun l => by cases l <;> rfl)
  have h2 : (r.headVars.map hvChunk).filterMap selLit = [] :=
    filterMap_eq_nil' _ _ _ (fun v => rfl)
  have h3 : (r.headVars.map hvChunk).filterMap selHv = r.headVars := by
    rw [filterMap_eq_map' _ _ _ id (fun v => by simp [hvChunk, selHv, parseBin_serBin]),
      List.map_id]
  have h4 : (r.body.map (serLit C)).filterMap selLit = r.body.map (capLit (capF C)) :=
    filterMap_eq_map' _ _ _ _ (selLit_serLit C)
  simp only [serRule, selRule, parseRuleBody, hc, List.filterMap_append, h1, h2, h3, h4,
    List.append_nil, List.nil_append, parseSym_serSym, capRule]

theorem serRule_good (C : ℕ) (r : Rule) :
    ∃ a body, serRule C r = a :: body ∧ lvl a = 0 ∧ ∀ s ∈ body, 0 < lvl s := by
  have hgood : GoodChunks 1 (r.headVars.map hvChunk ++ r.body.map (serLit C)) :=
    (goodChunks_map 1 _ _ hvChunk_good).append (goodChunks_map 1 _ _ (serLit_good C))
  refine ⟨_, _, rfl, rfl, fun s hs => ?_⟩
  rcases List.mem_append.mp hs with hs | hs
  · rw [← lvl_serSym C _ s hs]; decide
  · exact Nat.lt_of_lt_of_le (by decide) (hgood.le s hs)

/-- An argument of a fact: a marker, then the constant in binary. -/
def argChunk (c : ℕ) : List Tok := .arg :: serBin c

/-- Reading an argument chunk. -/
def selArg : List Tok → Option ℕ
  | .arg :: b => some (parseBin b)
  | _ => none

theorem argChunk_good (c : ℕ) :
    ∃ a body, argChunk c = a :: body ∧ lvl a = 2 ∧ ∀ s ∈ body, 2 < lvl s :=
  ⟨_, _, rfl, rfl, fun s hs => by rw [lvl_serBin _ s hs]; decide⟩

/-- A fact: a marker, its (capped) relation index in unary, then its arguments. -/
def serFact (C : ℕ) (f : Fact) : List Tok :=
  .fact :: (serUn (min C f.1) ++ (f.2.map argChunk).flatten)

/-- Reading a fact chunk. -/
def selFact : List Tok → Option Fact
  | .fact :: b => some (parseUn (chunksAux (isLvl 2) b).1,
      (chunksAux (isLvl 2) b).2.filterMap selArg)
  | _ => none

/-- Capping the relation index of a fact. -/
def capFact (g : ℕ → ℕ) (f : Fact) : Fact := (g f.1, f.2)

theorem selFact_serFact (C : ℕ) (f : Fact) : selFact (serFact C f) = some (capFact (capF C) f) := by
  have hc := chunksAux_pre_flatten 2 (serUn (min C f.1))
    (fun s hs => by rw [lvl_serUn _ s hs]; decide) _ (goodChunks_map 2 f.2 _ argChunk_good)
  have h3 : (f.2.map argChunk).filterMap selArg = f.2 := by
    rw [filterMap_eq_map' _ _ _ id (fun v => by simp [argChunk, selArg, parseBin_serBin]),
      List.map_id]
  simp [serFact, selFact, hc, h3, parseUn, count_serUn, capFact]

theorem serFact_good (C : ℕ) (f : Fact) :
    ∃ a body, serFact C f = a :: body ∧ lvl a = 0 ∧ ∀ s ∈ body, 0 < lvl s := by
  refine ⟨_, _, rfl, rfl, fun s hs => ?_⟩
  rcases List.mem_append.mp hs with hs | hs
  · rw [lvl_serUn _ s hs]; decide
  · exact Nat.lt_of_lt_of_le (by decide) ((goodChunks_map 2 f.2 _ argChunk_good).le s hs)

/-- An entry of the tuple: a marker, then the constant in binary. -/
def tupChunk (c : ℕ) : List Tok := .tup :: serBin c

/-- Reading a tuple chunk. -/
def selTup : List Tok → Option ℕ
  | .tup :: b => some (parseBin b)
  | _ => none

/-- The answer predicate: a marker, then the symbol. -/
def ansChunk (C : ℕ) (S : IdbSym) : List Tok := .ans :: serSym C S

/-- Reading an answer-predicate chunk. -/
def selAns : List Tok → Option IdbSym
  | .ans :: b => some (parseSym b)
  | _ => none

/-! #### Instances -/

/-- Capping an instance: the function `g` is applied to every intensional arity and every
extensional relation index. -/
def capInst (g : ℕ → ℕ) (x : Instance) : Instance :=
  ⟨⟨x.query.rules.map (capRule g), capSym g x.query.ans⟩, x.inst.map (capFact g), x.tuple⟩

/-- The chunks of an instance: the rules, the answer predicate, the facts, the tuple. -/
def topChunks (C : ℕ) (x : Instance) : List (List Tok) :=
  x.query.rules.map (serRule C) ++ [ansChunk C x.query.ans] ++ x.inst.map (serFact C) ++
    x.tuple.map tupChunk

/-- The word of an instance, with the numbers written in unary capped at `C`. -/
def ser (C : ℕ) (x : Instance) : List Tok := (topChunks C x).flatten

/-- The default answer predicate, standing for a missing one. -/
def dfltSym : IdbSym := ⟨0, 0⟩

/-- Reading an instance off a word. Every word is read: the rules, facts and tuple entries are
the chunks starting with the corresponding marker, and the answer predicate is the first chunk
starting with its marker (`dfltSym` if there is none). -/
def parse (w : List Tok) : Instance :=
  ⟨⟨(chunksAux (isLvl 0) w).2.filterMap selRule,
      (((chunksAux (isLvl 0) w).2.findSome? selAns).getD dfltSym)⟩,
    (chunksAux (isLvl 0) w).2.filterMap selFact, (chunksAux (isLvl 0) w).2.filterMap selTup⟩

theorem topChunks_good (C : ℕ) (x : Instance) : GoodChunks 0 (topChunks C x) := by
  refine (((goodChunks_map 0 _ _ (serRule_good C)).append ?_).append
    (goodChunks_map 0 _ _ (serFact_good C))).append (goodChunks_map 0 _ _ ?_)
  · intro c hc
    rw [List.mem_singleton] at hc
    subst hc
    exact ⟨_, _, rfl, rfl, fun s hs => by rw [← lvl_serSym C _ s hs]; decide⟩
  · intro c
    exact ⟨_, _, rfl, rfl, fun s hs => by rw [lvl_serBin _ s hs]; decide⟩

theorem parse_ser (C : ℕ) (x : Instance) : parse (ser C x) = capInst (capF C) x := by
  have hc : (chunksAux (isLvl 0) (ser C x)).2 = topChunks C x := by
    rw [ser, chunksAux_flatten 0 _ (topChunks_good C x)]
  obtain ⟨⟨rules, ans⟩, inst, tuple⟩ := x
  have hr1 : (rules.map (serRule C)).filterMap selRule = rules.map (capRule (capF C)) :=
    filterMap_eq_map' _ _ _ _ (selRule_serRule C)
  have hr2 : (inst.map (serFact C)).filterMap selRule = [] :=
    filterMap_eq_nil' _ _ _ (fun _ => rfl)
  have hr3 : (tuple.map tupChunk).filterMap selRule = [] :=
    filterMap_eq_nil' _ _ _ (fun _ => rfl)
  have hf1 : (rules.map (serRule C)).filterMap selFact = [] :=
    filterMap_eq_nil' _ _ _ (fun _ => rfl)
  have hf2 : (inst.map (serFact C)).filterMap selFact = inst.map (capFact (capF C)) :=
    filterMap_eq_map' _ _ _ _ (selFact_serFact C)
  have hf3 : (tuple.map tupChunk).filterMap selFact = [] :=
    filterMap_eq_nil' _ _ _ (fun _ => rfl)
  have ht1 : (rules.map (serRule C)).filterMap selTup = [] :=
    filterMap_eq_nil' _ _ _ (fun _ => rfl)
  have ht2 : (inst.map (serFact C)).filterMap selTup = [] :=
    filterMap_eq_nil' _ _ _ (fun _ => rfl)
  have ht3 : (tuple.map tupChunk).filterMap selTup = tuple := by
    rw [filterMap_eq_map' _ _ _ id (fun v => by simp [tupChunk, selTup, parseBin_serBin]),
      List.map_id]
  have ha : (rules.map (serRule C)).findSome? selAns = none := by
    rw [List.findSome?_eq_none_iff]
    intro c hc
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hc
    rfl
  simp only [parse, hc, topChunks, List.filterMap_append, hr1, hr2, hr3, hf1, hf2, hf3, ht1,
    ht2, ht3, List.findSome?_append, ha, capInst]
  simp [ansChunk, selAns, selRule, selFact, selTup, parseSym_serSym]

/-! ### Capping does not change the answer -/

theorem one_le_numSize (n : ℕ) : 1 ≤ numSize n := le_max_left _ _

theorem length_lt_listSize {α : Type} (f : α → ℕ) (hf : ∀ a, 1 ≤ f a) (l : List α) :
    l.length < listSize f l := by
  unfold listSize
  have : l.length ≤ (l.map f).sum := by
    have h := List.length_le_sum_of_one_le (l.map f) (fun i hi => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hi; exact hf a)
    simpa using h
  omega

theorem le_listSize {α : Type} (f : α → ℕ) {l : List α} {a : α} (ha : a ∈ l) :
    f a ≤ listSize f l := by
  unfold listSize
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := f) ha)
  omega

theorem one_le_termSize (t : Problem.Term) : 1 ≤ t.size := by
  cases t <;> simp [Problem.Term.size]

/-- A property of every number of an instance that is written in unary: the arities of the
intensional symbols and the indices of the extensional relations. -/
def LitNums (P : ℕ → Prop) : Literal → Prop
  | .edb R _ => P R
  | .idb S _ => P S.arity
  | .eq _ _ => True
  | .negEdb R _ => P R
  | .neq _ _ => True

/-- `P` holds of every number of `x` that is written in unary. -/
def Nums (P : ℕ → Prop) (x : Instance) : Prop :=
  (∀ r ∈ x.query.rules, P r.headSym.arity ∧ ∀ l ∈ r.body, LitNums P l) ∧
  P x.query.ans.arity ∧ ∀ f ∈ x.inst, P f.1

theorem Nums.mono {P Q : ℕ → Prop} (hPQ : ∀ a, P a → Q a) {x : Instance} (h : Nums P x) :
    Nums Q x := by
  refine ⟨fun r hr => ⟨hPQ _ (h.1 r hr).1, fun l hl => ?_⟩, hPQ _ h.2.1,
    fun f hf => hPQ _ (h.2.2 f hf)⟩
  have := (h.1 r hr).2 l hl
  cases l <;> simp only [LitNums] at this ⊢ <;> exact hPQ _ this

theorem capInst_eq_self {g : ℕ → ℕ} {x : Instance} (h : Nums (fun a => g a = a) x) :
    capInst g x = x := by
  obtain ⟨⟨rules, ans⟩, inst, tuple⟩ := x
  obtain ⟨hr, ha, hf⟩ := h
  simp only [capInst, capSym, Instance.mk.injEq, Program.mk.injEq, and_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · conv_rhs => rw [← List.map_id rules]
    refine List.map_congr_left fun r hr' => ?_
    obtain ⟨h1, h2⟩ := hr r hr'
    simp only [capRule, capSym, h1, id]
    congr 1
    conv_rhs => rw [← List.map_id r.body]
    refine List.map_congr_left fun l hl => ?_
    have := h2 l hl
    cases l <;> simp_all [capLit, LitNums, capSym]
  · simp only at ha; rw [ha]
  · conv_rhs => rw [← List.map_id inst]
    refine List.map_congr_left fun f hf' => ?_
    simp [capFact, hf f hf']

theorem rule_size_le {x : Instance} {r : Rule} (hr : r ∈ x.query.rules) : r.size ≤ size x := by
  have h1 := le_listSize Rule.size hr
  simp only [size, Program.size]
  omega

theorem nums_of_isYes (q : Param) {B : ℕ} {g : ℕ → ℕ} {x : Instance}
    (hB : size x + q.schema.length ≤ B) (h : IsYes q (capInst g x)) :
    Nums (fun a => g a < B) x := by
  obtain ⟨hP, hF, hT, -⟩ := h
  have hlen : ∀ {k}, q.schema[g k]? ≠ none → g k < B := by
    intro k hk
    have : g k < q.schema.length := by simpa [List.getElem?_eq_none_iff] using hk
    omega
  refine ⟨fun r hr => ⟨?_, fun l hl => ?_⟩, ?_, fun f hf => ?_⟩
  · have hw := (hP (capRule g r) (List.mem_map_of_mem hr)).1
    simp only [capRule, capSym] at hw
    have := length_lt_listSize numSize one_le_numSize r.headVars
    have := rule_size_le hr
    simp only [Rule.size] at this
    omega
  · have hw := ((hP (capRule g r) (List.mem_map_of_mem hr)).2.1 (capLit g l)
      (by simp only [capRule]; exact List.mem_map_of_mem hl)).2
    have hl' := le_listSize Literal.size hl
    have hr' := rule_size_le hr
    simp only [Rule.size] at hr'
    cases l with
    | edb R ts =>
      obtain ⟨k, hk, -⟩ := hw
      exact hlen (by rw [hk]; simp)
    | idb S ts =>
      simp only [capLit, capSym, Literal.ArityOk] at hw
      have := length_lt_listSize Problem.Term.size one_le_termSize ts
      simp only [Literal.size] at hl'
      simp only [LitNums]
      omega
    | eq s t => trivial
    | negEdb R ts =>
      obtain ⟨k, hk, -⟩ := hw
      exact hlen (by rw [hk]; simp)
    | neq s t => trivial
  · simp only [capInst, capSym] at hT
    have := length_lt_listSize numSize one_le_numSize x.tuple
    simp only [size] at hB
    simp only
    omega
  · obtain ⟨k, hk, -⟩ := hF (capFact g f) (by
      simp only [capInst]; exact List.mem_map_of_mem hf)
    exact hlen (by simp only [capFact] at hk; rw [hk]; simp)

/-- **Capping does not change the answer**, as soon as the bound is at least the size of the
instance plus the number of extensional relations. -/
theorem isYes_capInst_iff (q : Param) {B : ℕ} {x : Instance}
    (hB : size x + q.schema.length ≤ B) :
    IsYes q (capInst (fun a => min B a) x) ↔ IsYes q x := by
  have key : ∀ a, min B a < B → min B a = a := fun a h => by omega
  constructor
  · intro h
    rwa [capInst_eq_self ((nums_of_isYes q hB h).mono key)] at h
  · intro h
    have hid : capInst id x = x := capInst_eq_self (Nums.mono (fun _ _ => rfl) (P := fun _ => True)
      ⟨fun _ _ => ⟨trivial, fun l _ => by cases l <;> trivial⟩, trivial, fun _ _ => trivial⟩)
    have hn := nums_of_isYes q hB (g := id) (hid.symm ▸ h)
    rwa [capInst_eq_self (hn.mono fun a ha => by simp only [id] at ha; omega)]

/-! ### Size bounds -/

theorem sum_le_mul {α : Type} (l : List α) (f h : α → ℕ) (c : ℕ)
    (H : ∀ a ∈ l, f a ≤ c * h a) : (l.map f).sum ≤ c * (l.map h).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add]
    have := H a List.mem_cons_self
    have := ih (fun b hb => H b (List.mem_cons_of_mem _ hb))
    omega

theorem length_flatten_map {α : Type} (l : List α) (f : α → List Tok) :
    (l.map f).flatten.length = (l.map fun a => (f a).length).sum := by
  simp [List.length_flatten, Function.comp_def]

theorem length_serBin (n : ℕ) : (serBin n).length = n.size := by
  simp [serBin, Nat.size_eq_bits_len]

theorem length_serBin_le (n : ℕ) : (serBin n).length ≤ numSize n := by
  rw [length_serBin]; exact le_max_right _ _

theorem numSize_le_length_serBin (n : ℕ) : numSize n ≤ (serBin n).length + 1 := by
  rw [length_serBin, numSize]; omega

theorem numSize_le_self_add_one (a : ℕ) : numSize a ≤ a + 1 := by
  have : a.size ≤ a := Nat.size_le.mpr Nat.lt_two_pow_self
  rw [numSize]; omega

theorem numSize_le_min (a B : ℕ) (h : numSize a ≤ B) : numSize a ≤ min B a + 1 := by
  have := numSize_le_self_add_one a
  omega

section Bounds

variable {C B : ℕ}

/-! #### The encoded word is not too long -/

theorem length_serSym_le (hg : ∀ a, min C a ≤ B) (S : IdbSym) :
    (serSym C S).length ≤ (B + 1) * S.size := by
  have h1 := length_serBin_le S.name
  have h2 := hg S.arity
  have h3 : numSize S.name ≤ (B + 1) * numSize S.name := Nat.le_mul_of_pos_left _ (by omega)
  have h4 : B + 1 ≤ (B + 1) * numSize S.arity := Nat.le_mul_of_pos_right _ (one_le_numSize _)
  simp only [serSym, List.length_append, serUn, List.length_replicate, IdbSym.size, mul_add]
  omega

theorem length_serTerm_le (t : Problem.Term) : (serTerm t).length ≤ t.size := by
  cases t with
  | var x => have := length_serBin_le x; simp [serTerm, Problem.Term.size]; omega
  | const c => have := length_serBin_le c; simp [serTerm, Problem.Term.size]; omega

theorem length_serTerms_le (ts : List Problem.Term) :
    (serTerms ts).length ≤ (ts.map Problem.Term.size).sum := by
  rw [serTerms, length_flatten_map]
  have := sum_le_mul ts (fun t => (serTerm t).length) Problem.Term.size 1
    (fun t _ => by rw [one_mul]; exact length_serTerm_le t)
  omega

theorem length_serLit_le (hg : ∀ a, min C a ≤ B) (l : Literal) :
    (serLit C l).length ≤ (B + 1) * l.size := by
  have hT : ∀ ts : List Problem.Term, (ts.map Problem.Term.size).sum ≤
      (B + 1) * (ts.map Problem.Term.size).sum := fun ts => Nat.le_mul_of_pos_left _ (by omega)
  cases l with
  | edb R ts =>
    have := length_serTerms_le ts; have := hT ts; have := hg R
    have : B + 1 ≤ (B + 1) * numSize R := Nat.le_mul_of_pos_right _ (one_le_numSize _)
    simp only [serLit, List.length_cons, List.length_append, serUn, List.length_replicate,
      Literal.size, listSize, mul_add, mul_one]
    omega
  | idb S ts =>
    have := length_serTerms_le ts; have := hT ts; have := length_serSym_le hg S
    simp only [serLit, List.length_cons, List.length_append, Literal.size, listSize, mul_add,
      mul_one]
    omega
  | eq s t =>
    have := length_serTerm_le s; have := length_serTerm_le t
    have : s.size + t.size ≤ (B + 1) * (s.size + t.size) := Nat.le_mul_of_pos_left _ (by omega)
    simp only [serLit, serTerms, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.length_cons, List.length_append, Literal.size,
      mul_add, mul_one] at *
    omega
  | negEdb R ts =>
    have := length_serTerms_le ts; have := hT ts; have := hg R
    have : B + 1 ≤ (B + 1) * numSize R := Nat.le_mul_of_pos_right _ (one_le_numSize _)
    simp only [serLit, List.length_cons, List.length_append, serUn, List.length_replicate,
      Literal.size, listSize, mul_add, mul_one]
    omega
  | neq s t =>
    have := length_serTerm_le s; have := length_serTerm_le t
    have : s.size + t.size ≤ (B + 1) * (s.size + t.size) := Nat.le_mul_of_pos_left _ (by omega)
    simp only [serLit, serTerms, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.length_cons, List.length_append, Literal.size,
      mul_add, mul_one] at *
    omega

theorem length_numChunks_le (hB : 1 ≤ B) (mark : Tok) (l : List ℕ) :
    ((l.map fun v => mark :: serBin v).flatten).length ≤ (B + 1) * (l.map numSize).sum := by
  rw [length_flatten_map]
  have h1 := sum_le_mul l (fun v => (mark :: serBin v).length) numSize 2 (fun v _ => by
    have := length_serBin_le v; have := one_le_numSize v; simp; omega)
  have h2 : 2 * (l.map numSize).sum ≤ (B + 1) * (l.map numSize).sum :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem length_serRule_le (hg : ∀ a, min C a ≤ B) (hB : 1 ≤ B) (r : Rule) :
    (serRule C r).length ≤ (B + 1) * r.size := by
  have h1 := length_serSym_le hg r.headSym
  have h2 := length_numChunks_le hB .hv r.headVars
  have h3 := sum_le_mul r.body (fun l => (serLit C l).length) Literal.size (B + 1)
    (fun l _ => length_serLit_le hg l)
  have h4 : (r.headVars.map hvChunk).flatten.length ≤ (B + 1) * (r.headVars.map numSize).sum :=
    h2
  simp only [serRule, List.length_cons, List.length_append, List.flatten_append,
    Rule.size, listSize, mul_add, mul_one, length_flatten_map] at *
  omega

theorem length_serFact_le (hg : ∀ a, min C a ≤ B) (hB : 1 ≤ B) (f : Fact) :
    (serFact C f).length ≤ (B + 1) * factSize f := by
  have h2 := length_numChunks_le hB .arg f.2
  have h3 := hg f.1
  have h4 : B + 1 ≤ (B + 1) * numSize f.1 := Nat.le_mul_of_pos_right _ (one_le_numSize _)
  have h5 : (f.2.map argChunk).flatten.length ≤ (B + 1) * (f.2.map numSize).sum := h2
  simp only [serFact, List.length_cons, List.length_append, serUn, List.length_replicate,
    factSize, listSize, mul_add, mul_one] at *
  omega

theorem length_ser_le (hg : ∀ a, min C a ≤ B) (hB : 1 ≤ B) (x : Instance) :
    (ser C x).length ≤ (B + 1) * size x := by
  have h1 := sum_le_mul x.query.rules (fun r => (serRule C r).length) Rule.size (B + 1)
    (fun r _ => length_serRule_le hg hB r)
  have h2 := length_serSym_le hg x.query.ans
  have h3 := sum_le_mul x.inst (fun f => (serFact C f).length) factSize (B + 1)
    (fun f _ => length_serFact_le hg hB f)
  have h4 := length_numChunks_le hB .tup x.tuple
  have h5 : (x.tuple.map tupChunk).flatten.length ≤ (B + 1) * (x.tuple.map numSize).sum := h4
  simp only [ser, topChunks, List.flatten_append, List.length_append, length_flatten_map,
    List.flatten_cons, List.flatten_nil, List.append_nil, ansChunk, List.length_cons, size,
    Program.size, listSize, mul_add, mul_one] at *
  omega

/-! #### The encoded word is not too short -/

theorem size_le_length_serSym (hg : ∀ a, numSize a ≤ B → numSize a ≤ min C a + 1) (S : IdbSym)
    (hS : S.size ≤ B) : S.size ≤ (serSym C S).length + 2 := by
  have h1 := numSize_le_length_serBin S.name
  have h2 := hg S.arity (by simp only [IdbSym.size] at hS; omega)
  simp only [serSym, List.length_append, serUn, List.length_replicate, IdbSym.size] at *
  omega

theorem size_le_length_serTerm (t : Problem.Term) : t.size ≤ 2 * (serTerm t).length := by
  cases t with
  | var x => have := numSize_le_length_serBin x; simp [serTerm, Problem.Term.size]; omega
  | const c => have := numSize_le_length_serBin c; simp [serTerm, Problem.Term.size]; omega

theorem size_le_length_serTerms (ts : List Problem.Term) :
    (ts.map Problem.Term.size).sum ≤ 2 * (serTerms ts).length := by
  rw [serTerms, length_flatten_map]
  exact sum_le_mul ts _ _ 2 (fun t _ => size_le_length_serTerm t)

theorem size_le_length_serLit (hg : ∀ a, numSize a ≤ B → numSize a ≤ min C a + 1) (l : Literal)
    (hl : l.size ≤ B) : l.size ≤ 4 * (serLit C l).length := by
  cases l with
  | edb R ts =>
    have := size_le_length_serTerms ts
    have := hg R (by simp only [Literal.size] at hl; omega)
    simp only [serLit, List.length_cons, List.length_append, serUn, List.length_replicate,
      Literal.size, listSize] at *
    omega
  | idb S ts =>
    have := size_le_length_serTerms ts
    have := size_le_length_serSym hg S (by simp only [Literal.size] at hl; omega)
    simp only [serLit, List.length_cons, List.length_append, Literal.size, listSize] at *
    omega
  | eq s t =>
    have := size_le_length_serTerm s; have := size_le_length_serTerm t
    simp only [serLit, serTerms, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.length_cons, List.length_append,
      Literal.size] at *
    omega
  | negEdb R ts =>
    have := size_le_length_serTerms ts
    have := hg R (by simp only [Literal.size] at hl; omega)
    simp only [serLit, List.length_cons, List.length_append, serUn, List.length_replicate,
      Literal.size, listSize] at *
    omega
  | neq s t =>
    have := size_le_length_serTerm s; have := size_le_length_serTerm t
    simp only [serLit, serTerms, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.length_cons, List.length_append,
      Literal.size] at *
    omega

theorem size_le_length_numChunks (mark : Tok) (l : List ℕ) :
    (l.map numSize).sum ≤ ((l.map fun v => mark :: serBin v).flatten).length := by
  rw [length_flatten_map]
  have := sum_le_mul l numSize (fun v => (mark :: serBin v).length) 1 (fun v _ => by
    have := numSize_le_length_serBin v; simp; omega)
  omega

theorem size_le_length_serRule (hg : ∀ a, numSize a ≤ B → numSize a ≤ min C a + 1) (r : Rule)
    (hr : r.size ≤ B) : r.size ≤ 4 * (serRule C r).length := by
  have h1 := size_le_length_serSym hg r.headSym (by simp only [Rule.size] at hr; omega)
  have h2 := size_le_length_numChunks .hv r.headVars
  have h3 := sum_le_mul r.body Literal.size (fun l => (serLit C l).length) 4
    (fun l hl => size_le_length_serLit hg l
      ((le_listSize Literal.size hl).trans (by simp only [Rule.size] at hr; omega)))
  have h4 : (r.headVars.map numSize).sum ≤ (r.headVars.map hvChunk).flatten.length := h2
  simp only [serRule, List.length_cons, List.length_append, List.flatten_append,
    Rule.size, listSize, length_flatten_map] at *
  omega

theorem size_le_length_serFact (hg : ∀ a, numSize a ≤ B → numSize a ≤ min C a + 1) (f : Fact)
    (hf : factSize f ≤ B) : factSize f ≤ 2 * (serFact C f).length := by
  have h2 := size_le_length_numChunks .arg f.2
  have h3 := hg f.1 (by simp only [factSize] at hf; omega)
  have h5 : (f.2.map numSize).sum ≤ (f.2.map argChunk).flatten.length := h2
  simp only [serFact, List.length_cons, List.length_append, serUn, List.length_replicate,
    factSize, listSize] at *
  omega

theorem size_le_length_ser (hg : ∀ a, numSize a ≤ B → numSize a ≤ min C a + 1) (x : Instance)
    (hx : size x ≤ B) : size x ≤ 4 * (ser C x).length + 5 := by
  have h1 := sum_le_mul x.query.rules Rule.size (fun r => (serRule C r).length) 4
    (fun r hr => size_le_length_serRule hg r ((rule_size_le hr).trans hx))
  have h2 := size_le_length_serSym hg x.query.ans (by simp only [size, Program.size] at hx; omega)
  have h3 := sum_le_mul x.inst factSize (fun f => (serFact C f).length) 2
    (fun f hf => size_le_length_serFact hg f
      ((le_listSize factSize hf).trans (by simp only [size] at hx; omega)))
  have h4 := size_le_length_numChunks .tup x.tuple
  have h5 : (x.tuple.map numSize).sum ≤ (x.tuple.map tupChunk).flatten.length := h4
  simp only [ser, topChunks, List.flatten_append, List.length_append, length_flatten_map,
    List.flatten_cons, List.flatten_nil, List.append_nil, ansChunk, List.length_cons, size,
    Program.size, listSize] at *
  omega

end Bounds

/-! ### The vocabulary, the problem, well-formedness -/

/-- The vocabulary: word structures over the alphabet `Tok`, i.e. a binary relation `lt` (the
order of the positions) and one unary relation per token. It does not depend on `q`. -/
abbrev L (_q : Param) : Language := Spec.lang

instance (q : Param) : (L q).IsRelational := inferInstanceAs Spec.lang.IsRelational

/-- The semantics of a structure: it is isomorphic to the word structure of a word `w` whose
reading `parse w` is a yes-instance of `MA_dec`. -/
def ProblemHolds (q : Param) (A : Type) [Spec.lang.Structure A] : Prop :=
  ∃ w : List Tok, Nonempty (@Language.Equiv Spec.lang A (Fin w.length) _ (wordStr w)) ∧
    IsYes q (parse w)

theorem problemHolds_iso (q : Param) {A B : Type} [Spec.lang.Structure A]
    [Spec.lang.Structure B] (e : A ≃[Spec.lang] B) : ProblemHolds q A ↔ ProblemHolds q B := by
  constructor
  · rintro ⟨w, ⟨f⟩, h⟩
    let := wordStr w
    exact ⟨w, ⟨f.comp e.symm⟩, h⟩
  · rintro ⟨w, ⟨f⟩, h⟩
    let := wordStr w
    exact ⟨w, ⟨f.comp e⟩, h⟩

/-- **The problem `MA_dec` on finite structures** (for the query language and the EDB schema
given by `q`): the structure is a word structure whose word, read by `parse`, is a
yes-instance. -/
def problem (q : Param) : DecisionProblem (L q) where
  Holds := fun A _ => ProblemHolds q A
  iso_invariant := fun e => problemHolds_iso q e

/-- The well-formedness sentence: `lt` is a strict linear order, and every element carries
exactly one token. -/
noncomputable def wfSentence (_q : Param) : (L q).Sentence := wordSentence

/-- Well-formed structures: the word structures. -/
noncomputable def wellFormed (q : Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

/-! ### The encoding -/

/-- The bound at which the numbers written in unary are capped: the size of the instance plus
the number of extensional relations of the schema. -/
def bound (q : Param) (x : Instance) : ℕ := size x + q.schema.length

theorem one_le_size (x : Instance) : 1 ≤ size x := by
  simp only [size, listSize]; omega

/-- **The encoding** of an instance: the word structure of `ser (bound q x) x`. -/
def encoding (q : Param) : Encoding (L q) Instance where
  size := Problem.size
  Univ x := Fin (ser (bound q x) x).length
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool x := wordRel (ser (bound q x) x)
  card_le := ⟨q.schema.length + 1, 2, fun x => by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    have h := length_ser_le (C := bound q x) (B := bound q x)
      (fun a => min_le_left _ _) (by have := one_le_size x; simp only [bound]; omega) x
    have hb : bound q x = size x + q.schema.length := rfl
    rw [hb] at h ⊢
    have h2 : (size x + q.schema.length + 1) * size x ≤
        ((q.schema.length + 1) * (size x + 1)) * (size x + 1) :=
      Nat.mul_le_mul (by nlinarith) (by omega)
    have h3 : ((q.schema.length + 1) * (size x + 1)) * (size x + 1) =
        (q.schema.length + 1) * (size x + 1) ^ 2 := by ring
    omega⟩
  le_card := ⟨9, 1, fun x => by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, pow_one]
    have h := size_le_length_ser (C := bound q x) (B := bound q x)
      (fun a ha => numSize_le_min a _ ha) x (by simp only [bound]; omega)
    omega⟩

theorem encoding_size (q : Param) : (encoding q).size = Problem.size := rfl

theorem isYes_parse_ser (q : Param) (x : Instance) :
    IsYes q (parse (ser (bound q x) x)) ↔ IsYes q x := by
  rw [parse_ser]
  exact isYes_capInst_iff q (le_refl _)

/-- **The encoding is faithful**: an instance is a yes-instance of `MA_dec` exactly when its
encoding is a well-formed yes-instance of `problem q`. -/
theorem faithful (q : Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := by
  intro x
  constructor
  · intro h
    refine ⟨(realize_wordSentence _).mpr (isWord_wordStr (ser (bound q x) x)), ?_⟩
    exact ⟨ser (bound q x) x,
      ⟨@Language.Equiv.refl Spec.lang _ (wordStr (ser (bound q x) x))⟩,
      (isYes_parse_ser q x).mpr h⟩
  · rintro ⟨-, w, ⟨e⟩, hy⟩
    have hw : ser (bound q x) x = w := eq_of_equiv (w := ser (bound q x) x) e
    subst hw
    exact (isYes_parse_ser q x).mp hy

/-! ### The decoding -/

/-- The decoder: a presented structure that is a word structure is read along its order, and
its word is read by `parse`; any other structure is junk. -/
def decode (S : FinPresentation Spec.lang) : Option Instance :=
  if wordCheck S then some (parse (wordOf S)) else none

/-- **The decoding** of well-formed structures into instances. -/
def decoding (q : Param) : Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec := decode
  sound := by
    intro S i hi
    unfold decode at hi
    split at hi
    · next hc =>
      have hW := (wordCheck_iff S).mp hc
      rw [Option.mem_def, Option.some.injEq] at hi
      subst hi
      constructor
      · intro h
        exact ⟨wordOf S, ⟨wordEquiv hW⟩, h⟩
      · rintro ⟨w, ⟨e⟩, hy⟩
        let := wordStr (wordOf S)
        let := wordStr w
        have hw : wordOf S = w := eq_of_equiv (e.comp (wordEquiv hW).symm)
        subst hw
        exact hy
    · simp at hi
  total := by
    intro S _ hW
    have hc : wordCheck S = true :=
      (wordCheck_iff S).mpr ((realize_wordSentence _).mp hW)
    simp [decode, hc]

end Spec

/-- **Corollary 4.3, item 2** of Comer and Tannen: for every query language (Datalog or
semi-positive Datalog) and every extensional schema, the missing answer decision problem
`MA_dec`, on well-formed structures, is EXPTIME-complete. -/
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.EXPTIME.Complete (Spec.wellFormed q ⊓ Spec.problem q)
