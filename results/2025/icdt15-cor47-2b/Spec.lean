import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Difference
import DescriptiveComplexity.Syntax

/-!
# ⪯^cod-generalization-verification with a bounded number of examples, on finite structures

Statement of Corollary 4.7(2), second sentence, of "Query Repairs" (ten Cate, Kolaitis, Lutz):
⪯^cod-generalization-verification is DP-complete for a bounded number of input examples.
The concrete problems are those of `Problem.lean`, one for each bound `b : Problem.Param`.

## The encoding (see `Spec.NOTES.md`)

An instance is written over a universe of *positions* `0, …, M - 1`, with `M = size + 1`,
linearly ordered by `lt`. Every piece of the instance is indexed by positions:
* a natural number (relation name, value, variable) is written in binary, by the set of
  positions `j` whose bit `j` is `1`;
* the length of a list is written in unary, by the set of positions `< length`, and its
  `i`-th entry is attached to position `i`;
* the examples of `E⁺` (resp. `E⁻`) are listed in a canonical order (sorted by a computable
  key) and indexed by positions, as are the facts of each example.
Relations come in two copies, indexed by a Boolean: for the queries, `true` is `q` and
`false` is `q'`; for the examples, `true` is `E⁺` and `false` is `E⁻`.

## The problem

A structure is read back as a concrete instance through the *ranks* of its elements in the
order `lt` (the rank of `a` is the number of elements below it): the reading only looks at
the relations through the tuples of ranks they contain (`Spec.readTab`), and decodes these
tables (`Spec.decodeT`) exactly as the computable decoder does on presented structures whose
elements have distinct ranks. The problem holds on a finite structure when the instance it
reads is a yes-instance.
-/

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-! ## Vocabulary -/

/-- The relation symbols. A Boolean `s` selects the query (`true`: `q`, `false`: `q'`), a
Boolean `p` selects the examples (`true`: positive, `false`: negative). All arguments are
positions. -/
inductive Rel : ℕ → Type
  /-- `lt(x, y)`: position `x` comes before position `y`. -/
  | lt : Rel 2
  /-- `headLen s (i)`: `i` is smaller than the length of the head (answer variables). -/
  | headLen (s : Bool) : Rel 1
  /-- `headBit s (i, j)`: bit `j` of the `i`-th answer variable is `1`. -/
  | headBit (s : Bool) : Rel 2
  /-- `bodyLen s (i)`: `i` is smaller than the number of atoms of the body. -/
  | bodyLen (s : Bool) : Rel 1
  /-- `atomName s (i, j)`: bit `j` of the relation name of the `i`-th atom is `1`. -/
  | atomName (s : Bool) : Rel 2
  /-- `atomArity s (i, k)`: `k` is smaller than the number of arguments of the `i`-th atom. -/
  | atomArity (s : Bool) : Rel 2
  /-- `atomArg s (i, k, j)`: bit `j` of the `k`-th argument of the `i`-th atom is `1`. -/
  | atomArg (s : Bool) : Rel 3
  /-- `ex p (e)`: `e` is smaller than the number of examples. -/
  | ex (p : Bool) : Rel 1
  /-- `fact p (e, f)`: `f` is smaller than the number of facts of the `e`-th example. -/
  | fact (p : Bool) : Rel 2
  /-- `factName p (e, f, j)`: bit `j` of the relation name of the `f`-th fact of the `e`-th
  example is `1`. -/
  | factName (p : Bool) : Rel 3
  /-- `factArity p (e, f, k)`: `k` is smaller than the number of arguments of the `f`-th fact
  of the `e`-th example. -/
  | factArity (p : Bool) : Rel 3
  /-- `factArg p (e, f, k, j)`: bit `j` of the `k`-th argument of the `f`-th fact of the
  `e`-th example is `1`. -/
  | factArg (p : Bool) : Rel 4
  /-- `tupLen p (e, k)`: `k` is smaller than the length of the tuple of the `e`-th example. -/
  | tupLen (p : Bool) : Rel 2
  /-- `tupBit p (e, k, j)`: bit `j` of the `k`-th entry of the tuple of the `e`-th example
  is `1`. -/
  | tupBit (p : Bool) : Rel 3

/-- The vocabulary (the same for every bound). -/
abbrev L (_ : Problem.Param) : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

instance (q : Problem.Param) : (L q).IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-! ## Tables and their decoding -/

/-- A relation table indexed by natural numbers: which tuples of indices are in which
relation. -/
abbrev Tab : Type := (k : ℕ) → Rel k → (Fin k → ℕ) → Bool

/-- The number whose bit `j` is `b j`, for `j < M`. -/
def num (M : ℕ) (b : ℕ → Bool) : ℕ := ∑ j ∈ Finset.range M, if b j then 2 ^ j else 0

/-- The list whose entries are `ent i` for the indices `i < M` with `len i`, in order. -/
def lst {α : Type} (M : ℕ) (len : ℕ → Bool) (ent : ℕ → α) : List α :=
  ((List.range M).filter len).map ent

/-- The finite set of the `ent i`, for the indices `i < M` with `mem i`. -/
def fset {α : Type} [DecidableEq α] (M : ℕ) (mem : ℕ → Bool) (ent : ℕ → α) :
    Finset α :=
  ((Finset.range M).filter fun i => mem i).image ent

/-- Decoding of the query `s` from a table on `M` positions. -/
def decodeCQ (M : ℕ) (T : Tab) (s : Bool) : Problem.CQ where
  head := lst M (fun i => T 1 (.headLen s) ![i]) fun i =>
    num M fun j => T 2 (.headBit s) ![i, j]
  body := lst M (fun i => T 1 (.bodyLen s) ![i]) fun i =>
    (num M fun j => T 2 (.atomName s) ![i, j],
      lst M (fun k => T 2 (.atomArity s) ![i, k]) fun k =>
        num M fun j => T 3 (.atomArg s) ![i, k, j])

/-- Decoding of the `f`-th fact of the `e`-th example of side `p`. -/
def decodeFact (M : ℕ) (T : Tab) (p : Bool) (e f : ℕ) : Problem.Fact :=
  (num M fun j => T 3 (.factName p) ![e, f, j],
    lst M (fun k => T 3 (.factArity p) ![e, f, k]) fun k =>
      num M fun j => T 4 (.factArg p) ![e, f, k, j])

/-- Decoding of the `e`-th example of side `p`. -/
def decodeEx (M : ℕ) (T : Tab) (p : Bool) (e : ℕ) : Problem.DataExample :=
  (fset M (fun f => T 2 (.fact p) ![e, f]) (decodeFact M T p e),
    lst M (fun k => T 2 (.tupLen p) ![e, k]) fun k => num M fun j => T 3 (.tupBit p) ![e, k, j])

/-- Decoding of a whole instance from a table on `M` positions. -/
def decodeT (M : ℕ) (T : Tab) : Problem.Instance where
  q := decodeCQ M T true
  E := ⟨fset M (fun e => T 1 (.ex true) ![e]) (decodeEx M T true),
    fset M (fun e => T 1 (.ex false) ![e]) (decodeEx M T false)⟩
  q' := decodeCQ M T false

/-! ## Canonical lists of facts and examples -/

/-- A fact as a nonempty list: its relation name followed by its arguments. -/
def factKey (f : Problem.Fact) : List ℕ := f.1 :: f.2

/-- Inverse of `factKey`. -/
def unFactKey (l : List ℕ) : Problem.Fact := (l.headD 0, l.tail)

theorem unFactKey_factKey (f : Problem.Fact) : unFactKey (factKey f) = f := rfl

/-- The elements of a finite set, listed in the increasing order of a key with a left
inverse. -/
def sortBy {α β : Type} [DecidableEq β] [LinearOrder β] (key : α → β) (g : β → α)
    (S : Finset α) : List α :=
  ((S.image key).sort (· ≤ ·)).map g

theorem mem_sortBy {α β : Type} [DecidableEq β] [LinearOrder β] {key : α → β} {g : β → α}
    (hg : ∀ a, g (key a) = a) (S : Finset α) (x : α) : x ∈ sortBy key g S ↔ x ∈ S := by
  simp only [sortBy, List.mem_map, Finset.mem_sort, Finset.mem_image]
  constructor
  · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩
    rwa [hg]
  · intro hx
    exact ⟨key x, ⟨x, hx, rfl⟩, hg x⟩

theorem length_sortBy {α β : Type} [DecidableEq β] [LinearOrder β] {key : α → β} {g : β → α}
    (hg : ∀ a, g (key a) = a) (S : Finset α) : (sortBy key g S).length = S.card := by
  simp only [sortBy, List.length_map, Finset.length_sort]
  exact Finset.card_image_of_injective S fun a b h => by rw [← hg a, h, hg b]

theorem nodup_sortBy {α β : Type} [DecidableEq β] [LinearOrder β] {key : α → β} {g : β → α}
    (hg : ∀ a, g (key a) = a) (S : Finset α) : (sortBy key g S).Nodup := by
  refine (Finset.sort_nodup _ _).map_on ?_
  intro b hb b' hb' h
  simp only [Finset.mem_sort, Finset.mem_image] at hb hb'
  obtain ⟨a, -, rfl⟩ := hb
  obtain ⟨a', -, rfl⟩ := hb'
  rw [hg, hg] at h
  rw [h]

/-- The facts of a database, in increasing order of `factKey` (lexicographic). -/
def factList (I : Problem.DB) : List Problem.Fact := sortBy factKey unFactKey I

/-- An example as a list of lists: its tuple followed by the sorted keys of its facts. -/
def exKey (d : Problem.DataExample) : List (List ℕ) :=
  d.2 :: (factList d.1).map factKey

/-- Inverse of `exKey`. -/
def unExKey (l : List (List ℕ)) : Problem.DataExample :=
  ((l.tail.map unFactKey).toFinset, l.headD [])

theorem unExKey_exKey (d : Problem.DataExample) : unExKey (exKey d) = d := by
  obtain ⟨I, a⟩ := d
  simp only [unExKey, exKey, List.tail_cons, List.headD_cons, List.map_map]
  congr 1
  ext f
  simp only [List.mem_toFinset, List.mem_map, Function.comp_apply, unFactKey_factKey,
    exists_eq_right]
  exact mem_sortBy unFactKey_factKey I f

/-- The examples of a finite set of examples, in increasing order of `exKey`. -/
def exList (S : Finset Problem.DataExample) : List Problem.DataExample :=
  sortBy exKey unExKey S

/-! ## The encoder -/

/-- The query selected by `s`: `q` for `true`, `q'` for `false`. -/
def cqOf (x : Problem.Instance) : Bool → Problem.CQ
  | true => x.q
  | false => x.q'

/-- The examples selected by `p`: `E⁺` for `true`, `E⁻` for `false`. -/
def exOf (x : Problem.Instance) : Bool → Finset Problem.DataExample
  | true => x.E.pos
  | false => x.E.neg

/-- Bit `j` of an optional number (`false` for `none`). -/
def optBit (o : Option ℕ) (j : ℕ) : Bool :=
  match o with
  | some n => n.testBit j
  | none => false

/-- The `i`-th atom of the body of the query `s`. -/
def atomAt (x : Problem.Instance) (s : Bool) (i : ℕ) : Option Problem.Atom :=
  (cqOf x s).body[i]?

/-- The `e`-th example of side `p`, in the canonical order. -/
def exAt (x : Problem.Instance) (p : Bool) (e : ℕ) : Option Problem.DataExample :=
  (exList (exOf x p))[e]?

/-- The `f`-th fact of the `e`-th example of side `p`, in the canonical orders. -/
def factAt (x : Problem.Instance) (p : Bool) (e f : ℕ) : Option Problem.Fact :=
  (exAt x p e).bind fun d => (factList d.1)[f]?

/-- The relation table of the encoding of an instance `x`, on the positions
`0, …, size x`. -/
def tbl (x : Problem.Instance) : Tab
  | _, .lt, r => decide (r 0 < r 1 ∧ r 1 < Problem.size x + 1)
  | _, .headLen s, r => ((cqOf x s).head[r 0]?).isSome
  | _, .headBit s, r => optBit (cqOf x s).head[r 0]? (r 1)
  | _, .bodyLen s, r => (atomAt x s (r 0)).isSome
  | _, .atomName s, r => optBit ((atomAt x s (r 0)).map Prod.fst) (r 1)
  | _, .atomArity s, r => ((atomAt x s (r 0)).bind fun a => a.2[r 1]?).isSome
  | _, .atomArg s, r => optBit ((atomAt x s (r 0)).bind fun a => a.2[r 1]?) (r 2)
  | _, .ex p, r => (exAt x p (r 0)).isSome
  | _, .fact p, r => (factAt x p (r 0) (r 1)).isSome
  | _, .factName p, r => optBit ((factAt x p (r 0) (r 1)).map Prod.fst) (r 2)
  | _, .factArity p, r => ((factAt x p (r 0) (r 1)).bind fun a => a.2[r 2]?).isSome
  | _, .factArg p, r => optBit ((factAt x p (r 0) (r 1)).bind fun a => a.2[r 2]?) (r 3)
  | _, .tupLen p, r => ((exAt x p (r 0)).bind fun d => d.2[r 1]?).isSome
  | _, .tupBit p, r => optBit ((exAt x p (r 0)).bind fun d => d.2[r 1]?) (r 2)

/-- The encoding: the universe is the set of positions `0, …, size x`, and a tuple of
positions is in a relation when the tuple of their indices is in the table `tbl x`. -/
def encoding (q : Problem.Param) : Encoding (L q) Problem.Instance where
  size := Problem.size
  Univ x := Fin (Problem.size x + 1)
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool x {n} R v := tbl x n R fun j => (v j).val
  card_le := Encoding.linear_bound (c := 1) fun x => by simp
  le_card := Encoding.linear_bound (c := 1) fun x => by simp; omega

theorem encoding_size (q : Problem.Param) : (encoding q).size = Problem.size := rfl

/-! ## Size bounds -/

section Bounds

open Problem

theorem lt_two_pow_of_bits {n B : ℕ} (h : bits n ≤ B) : n < 2 ^ B :=
  Nat.size_le.mp ((le_max_left _ _).trans h)

theorem length_le_listSize (l : List ℕ) : l.length ≤ listSize l := by
  unfold listSize
  exact (List.length_le_sum_of_one_le _ (by simp)).trans_eq' (by simp)

theorem bits_le_listSize {l : List ℕ} {n : ℕ} (h : n ∈ l) : bits n ≤ listSize l := by
  unfold listSize
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun n => bits n + 1) h)
  omega

theorem bits_le_factSize (f : ℕ × List ℕ) : bits f.1 ≤ factSize f := by
  unfold factSize; omega

theorem listSize_le_factSize (f : ℕ × List ℕ) : listSize f.2 ≤ factSize f := by
  unfold factSize; omega

/-- The bounds on a fact or atom: its name, its arity and its arguments. -/
def FactBounded (B : ℕ) (f : ℕ × List ℕ) : Prop :=
  bits f.1 ≤ B ∧ f.2.length ≤ B ∧ ∀ n ∈ f.2, bits n ≤ B

theorem factBounded_of_le {B : ℕ} {f : ℕ × List ℕ} (h : factSize f ≤ B) : FactBounded B f :=
  ⟨(bits_le_factSize f).trans h, (length_le_listSize _).trans ((listSize_le_factSize f).trans h),
    fun _ hn => (bits_le_listSize hn).trans ((listSize_le_factSize f).trans h)⟩

/-- The bounds on a query. -/
def CQBounded (B : ℕ) (c : CQ) : Prop :=
  c.head.length ≤ B ∧ (∀ n ∈ c.head, bits n ≤ B) ∧ c.body.length ≤ B ∧
    ∀ a ∈ c.body, FactBounded B a

theorem cqBounded_of_le {B : ℕ} {c : CQ} (h : cqSize c ≤ B) : CQBounded B c := by
  unfold cqSize at h
  have hb : (c.body.map factSize).sum ≤ B := by omega
  have hh : listSize c.head ≤ B := by omega
  refine ⟨(length_le_listSize _).trans hh, fun _ hn => (bits_le_listSize hn).trans hh, ?_,
    fun a ha => factBounded_of_le ((List.le_sum_of_mem (List.mem_map_of_mem ha)).trans hb)⟩
  refine le_trans ?_ hb
  have := List.length_le_sum_of_one_le (c.body.map factSize) (by
    simp only [List.mem_map]
    rintro _ ⟨a, -, rfl⟩
    unfold factSize; omega)
  simpa using this

/-- The bounds on a data example. -/
def ExBounded (B : ℕ) (d : DataExample) : Prop :=
  d.1.card ≤ B ∧ d.2.length ≤ B ∧ (∀ n ∈ d.2, bits n ≤ B) ∧ ∀ f ∈ d.1, FactBounded B f

theorem exBounded_of_le {B : ℕ} {d : DataExample} (h : exampleSize d ≤ B) : ExBounded B d := by
  unfold exampleSize at h
  have hf : ∑ f ∈ d.1, factSize f ≤ B := by omega
  have ht : listSize d.2 ≤ B := by omega
  refine ⟨?_, (length_le_listSize _).trans ht, fun _ hn => (bits_le_listSize hn).trans ht,
    fun f hf' => factBounded_of_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hf').trans hf)⟩
  refine le_trans ?_ hf
  simpa using Finset.card_nsmul_le_sum d.1 factSize 1 (fun f _ => by unfold factSize; omega)

theorem cqBounded_cqOf (x : Instance) (s : Bool) : CQBounded (size x) (cqOf x s) := by
  apply cqBounded_of_le
  cases s <;> simp only [cqOf, size] <;> omega

theorem exOf_bounded (x : Instance) (p : Bool) :
    (exOf x p).card ≤ size x ∧ ∀ d ∈ exOf x p, ExBounded (size x) d := by
  have hs : ∑ d ∈ exOf x p, exampleSize d ≤ size x := by
    cases p <;> simp only [exOf, size] <;> omega
  refine ⟨le_trans ?_ hs, fun d hd =>
    exBounded_of_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hd).trans hs)⟩
  simpa using Finset.card_nsmul_le_sum (exOf x p) exampleSize 1
    (fun d _ => by unfold exampleSize; omega)

end Bounds

/-! ## Decoding the table of an encoding -/

section RoundTrip

theorem num_testBit (M n : ℕ) (h : n < 2 ^ M) : num M (fun j => n.testBit j) = n := by
  induction M generalizing n with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at h
    simp [num, h]
  | succ M ih =>
    have h2 : n / 2 < 2 ^ M := by rw [pow_succ] at h; omega
    have ih' := ih (n / 2) h2
    unfold num at ih' ⊢
    rw [Finset.sum_range_succ']
    have hs : ∀ j ∈ Finset.range M, (if n.testBit (j + 1) then 2 ^ (j + 1) else 0) =
        2 * (if (n / 2).testBit j then 2 ^ j else 0) := by
      intro j _
      rw [Nat.testBit_add_one]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hs, ← Finset.mul_sum, ih']
    simp only [Nat.testBit_zero]
    by_cases hn : n % 2 = 1 <;> simp [hn] <;> omega

theorem num_optBit_some (M n : ℕ) (h : n < 2 ^ M) : num M (fun j => optBit (some n) j) = n :=
  num_testBit M n h

theorem range_filter_lt (M n : ℕ) (h : n ≤ M) :
    (List.range M).filter (fun i => decide (i < n)) = List.range n := by
  induction M with
  | zero =>
    obtain rfl : n = 0 := by omega
    simp
  | succ M ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | h'
    · exact List.filter_eq_self.mpr (by simp)
    · rw [List.range_succ, List.filter_append, ih (by omega)]
      simp [show ¬ M < n by omega]

theorem isSome_getElem?_eq {α : Type} (l : List α) (i : ℕ) :
    l[i]?.isSome = decide (i < l.length) := by
  by_cases h : i < l.length <;> simp [h]

theorem lst_eq {α : Type} (M : ℕ) (l : List α) (ent : ℕ → α) (hl : l.length ≤ M)
    (he : ∀ i (h : i < l.length), ent i = l[i]) :
    lst M (fun i => (l[i]?).isSome) ent = l := by
  have hf : (List.range M).filter (fun i => (l[i]?).isSome) = List.range l.length := by
    rw [← range_filter_lt M l.length hl]
    refine List.filter_congr fun i _ => ?_
    by_cases h : i < l.length <;> simp [h]
  unfold lst
  rw [hf]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact he i h2

theorem fset_eq {α : Type} [DecidableEq α] (M : ℕ) (l : List α) (S : Finset α)
    (hS : ∀ y, y ∈ l ↔ y ∈ S) (ent : ℕ → α) (hl : l.length ≤ M)
    (he : ∀ i (h : i < l.length), ent i = l[i]) :
    fset M (fun i => (l[i]?).isSome) ent = S := by
  ext y
  simp only [fset, Finset.mem_image, Finset.mem_filter, Finset.mem_range, isSome_getElem?]
  rw [← hS, List.mem_iff_getElem]
  constructor
  · rintro ⟨i, ⟨-, hi⟩, rfl⟩
    exact ⟨i, hi, (he i hi).symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, ⟨by omega, hi⟩, he i hi⟩

variable (x : Problem.Instance)

theorem decodeCQ_tbl (s : Bool) : decodeCQ (Problem.size x + 1) (tbl x) s = cqOf x s := by
  obtain ⟨hhl, hhb, hbl, hab⟩ := cqBounded_cqOf x s
  have hM : ∀ n, Problem.bits n ≤ Problem.size x → n < 2 ^ (Problem.size x + 1) := fun n h =>
    (lt_two_pow_of_bits h).trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
  unfold decodeCQ
  congr 1
  · refine lst_eq _ _ _ (by omega) fun i hi => ?_
    simp only [tbl, Matrix.cons_val_zero, Matrix.cons_val_one, List.getElem?_eq_getElem hi]
    exact num_optBit_some _ _ (hM _ (hhb _ (List.getElem_mem hi)))
  · refine lst_eq _ _ _ (by omega) fun i hi => ?_
    obtain ⟨hn, hal, hargs⟩ := hab _ (List.getElem_mem hi)
    have hat : atomAt x s i = some (cqOf x s).body[i] := List.getElem?_eq_getElem hi
    simp only [tbl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, hat, Option.map_some, Option.bind_some]
    refine Prod.ext (num_optBit_some _ _ (hM _ hn)) ?_
    refine lst_eq _ _ _ (by omega) fun k hk => ?_
    simp only [List.getElem?_eq_getElem hk]
    exact num_optBit_some _ _ (hM _ (hargs _ (List.getElem_mem hk)))

theorem two_pow_bound {n : ℕ} (h : Problem.bits n ≤ Problem.size x) :
    n < 2 ^ (Problem.size x + 1) :=
  (lt_two_pow_of_bits h).trans (Nat.pow_lt_pow_right (by norm_num) (by omega))

theorem mem_exOf_of_exAt {p : Bool} {e : ℕ} {d : Problem.DataExample}
    (h : exAt x p e = some d) : d ∈ exOf x p :=
  (mem_sortBy unExKey_exKey _ d).mp (List.mem_of_getElem? h)

theorem decodeFact_tbl (p : Bool) (e f : ℕ) (d : Problem.DataExample) (hd : exAt x p e = some d)
    (hf : f < (factList d.1).length) :
    decodeFact (Problem.size x + 1) (tbl x) p e f = (factList d.1)[f] := by
  have hfa : factAt x p e f = some (factList d.1)[f] := by
    simp only [factAt, hd, Option.bind_some, List.getElem?_eq_getElem hf]
  have hmem : (factList d.1)[f] ∈ d.1 := (mem_sortBy unFactKey_factKey _ _).mp (List.getElem_mem hf)
  obtain ⟨hn, hal, hargs⟩ := ((exOf_bounded x p).2 d (mem_exOf_of_exAt x hd)).2.2.2 _ hmem
  unfold decodeFact
  simp only [tbl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hfa, Option.map_some,
    Option.bind_some]
  refine Prod.ext (num_optBit_some _ _ (two_pow_bound x hn)) ?_
  refine lst_eq _ _ _ (by omega) fun k hk => ?_
  simp only [List.getElem?_eq_getElem hk]
  exact num_optBit_some _ _ (two_pow_bound x (hargs _ (List.getElem_mem hk)))

theorem decodeEx_tbl (p : Bool) (e : ℕ) (he : e < (exList (exOf x p)).length) :
    decodeEx (Problem.size x + 1) (tbl x) p e = (exList (exOf x p))[e] := by
  set d := (exList (exOf x p))[e] with hd_def
  have hd : exAt x p e = some d := List.getElem?_eq_getElem he
  obtain ⟨hc, htl, htb, -⟩ := (exOf_bounded x p).2 d (mem_exOf_of_exAt x hd)
  unfold decodeEx
  refine Prod.ext ?_ ?_
  · simp only [tbl, Matrix.cons_val_zero, Matrix.cons_val_one, factAt, hd, Option.bind_some]
    refine fset_eq _ (factList d.1) d.1 (mem_sortBy unFactKey_factKey _) _ ?_ fun f hf => ?_
    · rw [factList, length_sortBy unFactKey_factKey]; omega
    · exact decodeFact_tbl x p e f d hd hf
  · simp only [tbl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, hd,
      Option.bind_some]
    refine lst_eq _ _ _ (by omega) fun k hk => ?_
    simp only [List.getElem?_eq_getElem hk]
    exact num_optBit_some _ _ (two_pow_bound x (htb _ (List.getElem_mem hk)))

theorem decodeExs_tbl (p : Bool) :
    fset (Problem.size x + 1) (fun e => tbl x 1 (.ex p) ![e]) (decodeEx (Problem.size x + 1) (tbl x) p)
      = exOf x p := by
  simp only [tbl, Matrix.cons_val_zero, exAt]
  refine fset_eq _ _ _ (mem_sortBy unExKey_exKey _) _ ?_ fun e he => decodeEx_tbl x p e he
  exact ((length_sortBy unExKey_exKey _).trans_le (exOf_bounded x p).1).trans (Nat.le_succ _)

/-- Decoding the table of the encoding of `x` gives back `x`. -/
theorem decodeT_tbl : decodeT (Problem.size x + 1) (tbl x) = x := by
  have h1 := decodeCQ_tbl x true
  have h2 := decodeCQ_tbl x false
  have h3 := decodeExs_tbl x true
  have h4 := decodeExs_tbl x false
  obtain ⟨q, ⟨pos, neg⟩, q'⟩ := x
  simp only [decodeT]
  rw [h1, h2, h3, h4]
  rfl

end RoundTrip

/-! ## Reading a structure, and the problem -/

section Reading

variable (q : Problem.Param) (A : Type) [(L q).Structure A]

/-- The rank of an element: the number of elements below it in `lt`. -/
noncomputable def rank (a : A) : ℕ :=
  Nat.card {b : A // RelMap (L := L q) Rel.lt ![b, a]}

/-- The tuple of indices `r` is in the relation `R` of the structure: some tuple of elements
with these ranks is in `R`. -/
def HoldsAt (k : ℕ) (R : Rel k) (r : Fin k → ℕ) : Prop :=
  ∃ v : Fin k → A, (∀ j, rank q A (v j) = r j) ∧ RelMap (L := L q) R v

open Classical in
/-- The relation table of a structure, indexed by ranks. -/
noncomputable def readTab : Tab := fun k R r => decide (HoldsAt q A k R r)

/-- The concrete instance read from a structure: its table decoded on `Nat.card A`
positions. -/
noncomputable def readInst : Problem.Instance := decodeT (Nat.card A) (readTab q A)

variable {q A}

theorem rank_iso {B : Type} [(L q).Structure B] (e : A ≃[L q] B) (a : A) :
    rank q B (e a) = rank q A a := by
  unfold rank
  refine Nat.card_congr (Equiv.subtypeEquiv e.toEquiv.symm fun b => ?_)
  rw [relMap_equiv₂ (L := L q) e Rel.lt (e.toEquiv.symm b) a]
  have hb : e (e.toEquiv.symm b) = b := e.toEquiv.apply_symm_apply b
  rw [hb]

theorem holdsAt_iso {B : Type} [(L q).Structure B] (e : A ≃[L q] B) (k : ℕ) (R : Rel k)
    (r : Fin k → ℕ) : HoldsAt q A k R r ↔ HoldsAt q B k R r := by
  constructor
  · rintro ⟨v, hv, hR⟩
    refine ⟨e ∘ v, fun j => ?_, ?_⟩
    · simp only [Function.comp_apply, rank_iso e, hv]
    · exact (e.map_rel (L := L q) R v).mpr hR
  · rintro ⟨v, hv, hR⟩
    refine ⟨e.symm ∘ v, fun j => ?_, ?_⟩
    · rw [← hv j, Function.comp_apply, ← rank_iso e, Language.Equiv.apply_symm_apply]
    · refine (e.symm.map_rel (L := L q) R v).mpr hR

theorem readInst_iso {B : Type} [(L q).Structure B] (e : A ≃[L q] B) :
    readInst q A = readInst q B := by
  unfold readInst
  rw [Nat.card_congr e.toEquiv]
  congr 1
  funext k R r
  unfold readTab
  exact decide_eq_decide.mpr (holdsAt_iso e k R r)

end Reading

/-- The problem for the bound `q`: the structure is finite and the instance read from it is
a yes-instance. -/
def problem (q : Problem.Param) : DecisionProblem (L q) where
  Holds A _ := Finite A ∧ Problem.IsYes q (readInst q A)
  iso_invariant e := by
    rw [readInst_iso e]
    exact and_congr_left' ⟨fun _ => Finite.of_equiv _ e.toEquiv,
      fun _ => Finite.of_equiv _ e.toEquiv.symm⟩

/-! ## Well-formedness -/

section Sentences

variable {L' : FirstOrder.Language.{0, 0}}

/-- `lt` is a strict linear order. -/
noncomputable def linSentence (lt : L'.Relations 2) : L'.Sentence :=
  (fo% ∀ x, ¬ lt(x, x)) ⊓ (fo% ∀ x y z, lt(x, y) ∧ lt(y, z) → lt(x, z)) ⊓
    (fo% ∀ x y, lt(x, y) ∨ x ≐ y ∨ lt(y, x))

/-- The unary relation `U` is downward closed for `lt`. -/
noncomputable def prefix1 (lt : L'.Relations 2) (U : L'.Relations 1) : L'.Sentence :=
  fo% ∀ x y, U(y) ∧ lt(x, y) → U(x)

/-- The binary relation `rB` is downward closed for `lt` in its last argument. -/
noncomputable def prefix2 (lt : L'.Relations 2) (rB : L'.Relations 2) : L'.Sentence :=
  fo% ∀ a x y, rB(a, y) ∧ lt(x, y) → rB(a, x)

/-- The ternary relation `rC` is downward closed for `lt` in its last argument. -/
noncomputable def prefix3 (lt : L'.Relations 2) (rC : L'.Relations 3) : L'.Sentence :=
  fo% ∀ a b x y, rC(a, b, y) ∧ lt(x, y) → rC(a, b, x)

/-- Every pair in `rB` has its first element in `U`. -/
noncomputable def supp21 (rB : L'.Relations 2) (U : L'.Relations 1) : L'.Sentence :=
  fo% ∀ a b, rB(a, b) → U(a)

/-- Every triple in `rC` has its first two elements in `rB`. -/
noncomputable def supp32 (rC : L'.Relations 3) (rB : L'.Relations 2) : L'.Sentence :=
  fo% ∀ a b c, rC(a, b, c) → rB(a, b)

/-- Every quadruple in `rD` has its first three elements in `rC`. -/
noncomputable def supp43 (rD : L'.Relations 4) (rC : L'.Relations 3) : L'.Sentence :=
  fo% ∀ a b c d, rD(a, b, c, d) → rC(a, b, c)

variable {A : Type} [L'.Structure A]

theorem realize_linSentence_of (lt : L'.Relations 2)
    (h1 : ∀ x : A, ¬ RelMap lt ![x, x])
    (h2 : ∀ x y z : A, RelMap lt ![x, y] → RelMap lt ![y, z] → RelMap lt ![x, z])
    (h3 : ∀ x y : A, RelMap lt ![x, y] ∨ x = y ∨ RelMap lt ![y, x]) :
    A ⊨ linSentence lt := by
  simp only [linSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_not, Formula.realize_sup, Formula.realize_rel₂,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr]
  exact ⟨⟨fun i => h1 (i 0), fun i h => h2 _ _ _ h.1 h.2⟩, fun i => h3 (i 0) (i 1)⟩

theorem realize_prefix1_of (lt : L'.Relations 2) (U : L'.Relations 1)
    (h : ∀ x y : A, RelMap U ![y] → RelMap lt ![x, y] → RelMap U ![x]) :
    A ⊨ prefix1 lt U := by
  simp only [prefix1, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_rel₁, Formula.realize_rel₂, Term.realize_var,
    Sum.elim_inr]
  exact fun i hi => h _ _ hi.1 hi.2

theorem realize_prefix2_of (lt : L'.Relations 2) (rB : L'.Relations 2)
    (h : ∀ a x y : A, RelMap rB ![a, y] → RelMap lt ![x, y] → RelMap rB ![a, x]) :
    A ⊨ prefix2 lt rB := by
  simp only [prefix2, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_rel₂, Term.realize_var, Sum.elim_inr]
  exact fun i hi => h _ _ _ hi.1 hi.2

theorem realize_prefix3_of (lt : L'.Relations 2) (rC : L'.Relations 3)
    (h : ∀ a b x y : A, RelMap rC ![a, b, y] → RelMap lt ![x, y] → RelMap rC ![a, b, x]) :
    A ⊨ prefix3 lt rC := by
  simp only [prefix3, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_rel, Formula.realize_rel₂, Term.realize_var,
    Sum.elim_inr]
  intro i hi
  have := h (i 0) (i 1) (i 2) (i 3) (by convert hi.1 using 2 with j; fin_cases j <;> rfl) hi.2
  convert this using 2 with j; fin_cases j <;> rfl

theorem realize_supp21_of (rB : L'.Relations 2) (U : L'.Relations 1)
    (h : ∀ a b : A, RelMap rB ![a, b] → RelMap U ![a]) : A ⊨ supp21 rB U := by
  simp only [supp21, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_rel₁, Formula.realize_rel₂, Term.realize_var, Sum.elim_inr]
  exact fun i hi => h _ _ hi

theorem realize_supp32_of (rC : L'.Relations 3) (rB : L'.Relations 2)
    (h : ∀ a b c : A, RelMap rC ![a, b, c] → RelMap rB ![a, b]) : A ⊨ supp32 rC rB := by
  simp only [supp32, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_rel, Formula.realize_rel₂, Term.realize_var, Sum.elim_inr]
  intro i hi
  exact h (i 0) (i 1) (i 2) (by convert hi using 2 with j; fin_cases j <;> rfl)

theorem realize_supp43_of (rD : L'.Relations 4) (rC : L'.Relations 3)
    (h : ∀ a b c d : A, RelMap rD ![a, b, c, d] → RelMap rC ![a, b, c]) : A ⊨ supp43 rD rC := by
  simp only [supp43, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_rel]
  intro i hi
  have := h (i 0) (i 1) (i 2) (i 3) (by convert hi using 2 with j; fin_cases j <;> rfl)
  convert this using 2 with j; fin_cases j <;> rfl


theorem realize_inf_of {φ ψ : L'.Sentence} (h1 : A ⊨ φ) (h2 : A ⊨ ψ) : A ⊨ φ ⊓ ψ := by
  simp only [Sentence.Realize, Formula.realize_inf] at h1 h2 ⊢
  exact ⟨h1, h2⟩

end Sentences

/-! ### Distinct examples and distinct facts -/

section Distinct

variable (q : Problem.Param)

/-- `ex p`, as a relation symbol of `L q`. -/
abbrev rEx (p : Bool) : (L q).Relations 1 := Rel.ex p
/-- `fact p`, as a relation symbol of `L q`. -/
abbrev rFact (p : Bool) : (L q).Relations 2 := Rel.fact p
/-- `factName p`, as a relation symbol of `L q`. -/
abbrev rFactName (p : Bool) : (L q).Relations 3 := Rel.factName p
/-- `factArity p`, as a relation symbol of `L q`. -/
abbrev rFactArity (p : Bool) : (L q).Relations 3 := Rel.factArity p
/-- `factArg p`, as a relation symbol of `L q`. -/
abbrev rFactArg (p : Bool) : (L q).Relations 4 := Rel.factArg p
/-- `tupLen p`, as a relation symbol of `L q`. -/
abbrev rTupLen (p : Bool) : (L q).Relations 2 := Rel.tupLen p
/-- `tupBit p`, as a relation symbol of `L q`. -/
abbrev rTupBit (p : Bool) : (L q).Relations 3 := Rel.tupBit p

/-- The `f`-th fact of the `e`-th example and the `f'`-th fact of the `e'`-th example (of
side `p`) have the same bits of relation name, the same arity, and the same bits of
arguments. -/
noncomputable def sameFactF {α : Type} (p : Bool) (e f e' f' : α) : (L q).Formula α :=
  fo%[e, f, e', f'] (∀ j, (rFactName q p)(e, f, j) ↔ (rFactName q p)(e', f', j)) ∧
    (∀ k, (rFactArity q p)(e, f, k) ↔ (rFactArity q p)(e', f', k)) ∧
    (∀ k j, (rFactArg q p)(e, f, k, j) ↔ (rFactArg q p)(e', f', k, j))

/-- The `e`-th and the `e'`-th examples (of side `p`) have the same facts (each fact of one
is the same as some fact of the other) and the same tuple. -/
noncomputable def sameExF {α : Type} (p : Bool) (e e' : α) : (L q).Formula α :=
  fo%[e, e'] (∀ f, (rFact q p)(e, f) → ∃ g, (rFact q p)(e', g) ∧ (sameFactF q p)⟨e, f, e', g⟩) ∧
    (∀ g, (rFact q p)(e', g) → ∃ f, (rFact q p)(e, f) ∧ (sameFactF q p)⟨e, f, e', g⟩) ∧
    (∀ k, (rTupLen q p)(e, k) ↔ (rTupLen q p)(e', k)) ∧
    (∀ k j, (rTupBit q p)(e, k, j) ↔ (rTupBit q p)(e', k, j))

/-- The facts of each example (of side `p`) are pairwise distinct. -/
noncomputable def distinctFacts (p : Bool) : (L q).Sentence :=
  fo% ∀ e f g, (rFact q p)(e, f) ∧ (rFact q p)(e, g) ∧ (sameFactF q p)⟨e, f, e, g⟩ → f ≐ g

/-- The examples (of side `p`) are pairwise distinct. -/
noncomputable def distinctExamples (p : Bool) : (L q).Sentence :=
  fo% ∀ e e', (rEx q p)(e) ∧ (rEx q p)(e') ∧ (sameExF q p)⟨e, e'⟩ → e ≐ e'

variable {q} {A : Type} [(L q).Structure A]

/-- The meaning of `sameFactF`. -/
def SameFact (q : Problem.Param) {A : Type} [(L q).Structure A] (p : Bool) (a b c d : A) : Prop :=
  (∀ j, RelMap (rFactName q p) ![a, b, j] ↔ RelMap (rFactName q p) ![c, d, j]) ∧
    (∀ k, RelMap (rFactArity q p) ![a, b, k] ↔ RelMap (rFactArity q p) ![c, d, k]) ∧
    (∀ k j, RelMap (rFactArg q p) ![a, b, k, j] ↔ RelMap (rFactArg q p) ![c, d, k, j])

/-- The meaning of `sameExF`. -/
def SameEx (q : Problem.Param) {A : Type} [(L q).Structure A] (p : Bool) (a c : A) : Prop :=
  (∀ f, RelMap (rFact q p) ![a, f] → ∃ g, RelMap (rFact q p) ![c, g] ∧ SameFact q p a f c g) ∧
    (∀ g, RelMap (rFact q p) ![c, g] → ∃ f, RelMap (rFact q p) ![a, f] ∧ SameFact q p a f c g) ∧
    (∀ k, RelMap (rTupLen q p) ![a, k] ↔ RelMap (rTupLen q p) ![c, k]) ∧
    (∀ k j, RelMap (rTupBit q p) ![a, k, j] ↔ RelMap (rTupBit q p) ![c, k, j])

theorem fun_vecCons {α β : Type} {n : ℕ} (g : α → β) (a : α) (u : Fin n → α) :
    (fun j => g (Matrix.vecCons a u j)) = Matrix.vecCons (g a) (fun j => g (u j)) := by
  funext j
  exact Fin.cases rfl (fun _ => rfl) j

theorem fun_vecEmpty {α β : Type} (g : α → β) :
    (fun j => g ((Matrix.vecEmpty : Fin 0 → α) j)) = ![] :=
  funext fun j => Fin.elim0 j

theorem realize_sameFactF {α : Type} (p : Bool) (e f e' f' : α) (v : α → A) :
    (sameFactF q p e f e' f').Realize v ↔ SameFact q p (v e) (v f) (v e') (v f') := by
  simp only [sameFactF, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_iff,
    Formula.realize_rel, Term.realize_var, fun_vecCons, fun_vecEmpty, Sum.elim_inl, Sum.elim_inr]
  exact and_congr ⟨fun h a => h fun _ => a, fun h i => h (i 0)⟩
    (and_congr ⟨fun h a => h fun _ => a, fun h i => h (i 0)⟩
      ⟨fun h a b => h ![a, b], fun h i => h (i 0) (i 1)⟩)

theorem realize_sameExF {α : Type} (p : Bool) (e e' : α) (v : α → A) :
    (sameExF q p e e').Realize v ↔ SameEx q p (v e) (v e') := by
  simp only [sameExF, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_iff, Formula.realize_rel, Formula.realize_rel₂,
    realize_sameFactF, Term.realize_var, fun_vecCons, fun_vecEmpty, Sum.elim_inl, Sum.elim_inr]
  refine and_congr ⟨fun h f hf => ?_, fun h i hi => ?_⟩ (and_congr ⟨fun h g hg => ?_,
    fun h i hi => ?_⟩ (and_congr ⟨fun h a => h fun _ => a, fun h i => h (i 0)⟩
      ⟨fun h a b => h ![a, b], fun h i => h (i 0) (i 1)⟩))
  · obtain ⟨i', h1, h2⟩ := h (fun _ => f) hf
    exact ⟨i' 0, h1, h2⟩
  · obtain ⟨g, h1, h2⟩ := h (i 0) hi
    exact ⟨fun _ => g, h1, h2⟩
  · obtain ⟨i', h1, h2⟩ := h (fun _ => g) hg
    exact ⟨i' 0, h1, h2⟩
  · obtain ⟨f, h1, h2⟩ := h (i 0) hi
    exact ⟨fun _ => f, h1, h2⟩

theorem realize_distinctFacts_of (p : Bool)
    (h : ∀ e f g : A, RelMap (rFact q p) ![e, f] → RelMap (rFact q p) ![e, g] →
      SameFact q p e f e g → f = g) : A ⊨ distinctFacts q p := by
  simp only [distinctFacts, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_rel₂, realize_sameFactF, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr]
  exact fun i hi => h _ _ _ hi.1 hi.2.1 hi.2.2

theorem realize_distinctExamples_of (p : Bool)
    (h : ∀ e e' : A, RelMap (rEx q p) ![e] → RelMap (rEx q p) ![e'] → SameEx q p e e' → e = e') :
    A ⊨ distinctExamples q p := by
  simp only [distinctExamples, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_rel₁, realize_sameExF, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr]
  exact fun i hi => h _ _ hi.1 hi.2.1 hi.2.2

end Distinct

/-- Well-formedness of the query `s`: the lengths of its head, of its body and of the
argument lists of its atoms are marked by downward-closed sets of positions, and bits and
arguments are only attached to existing entries. -/
noncomputable def wfQuery (q : Problem.Param) (s : Bool) : (L q).Sentence :=
  prefix1 (L' := L q) Rel.lt (Rel.headLen s) ⊓ prefix1 (L' := L q) Rel.lt (Rel.bodyLen s) ⊓
    prefix2 (L' := L q) Rel.lt (Rel.atomArity s) ⊓
    supp21 (L' := L q) (Rel.headBit s) (Rel.headLen s) ⊓
    supp21 (L' := L q) (Rel.atomName s) (Rel.bodyLen s) ⊓
    supp21 (L' := L q) (Rel.atomArity s) (Rel.bodyLen s) ⊓
    supp32 (L' := L q) (Rel.atomArg s) (Rel.atomArity s)

/-- Well-formedness of the examples of side `p`: the number of examples, the numbers of facts,
the arities of facts and the lengths of tuples are marked by downward-closed sets of
positions, facts, bits and arguments are only attached to existing entries, the facts of each
example are pairwise distinct, and the examples are pairwise distinct. -/
noncomputable def wfExamples (q : Problem.Param) (p : Bool) : (L q).Sentence :=
  prefix1 (L' := L q) Rel.lt (Rel.ex p) ⊓ prefix2 (L' := L q) Rel.lt (Rel.fact p) ⊓
    prefix3 (L' := L q) Rel.lt (Rel.factArity p) ⊓ prefix2 (L' := L q) Rel.lt (Rel.tupLen p) ⊓
    supp21 (L' := L q) (Rel.fact p) (Rel.ex p) ⊓
    supp32 (L' := L q) (Rel.factName p) (Rel.fact p) ⊓
    supp32 (L' := L q) (Rel.factArity p) (Rel.fact p) ⊓
    supp43 (L' := L q) (Rel.factArg p) (Rel.factArity p) ⊓
    supp21 (L' := L q) (Rel.tupLen p) (Rel.ex p) ⊓
    supp32 (L' := L q) (Rel.tupBit p) (Rel.tupLen p) ⊓
    distinctFacts q p ⊓ distinctExamples q p

/-- The well-formedness sentence: `lt` is a strict linear order, and both queries and both
sets of examples are well formed. -/
noncomputable def wfSentence (q : Problem.Param) : (L q).Sentence :=
  linSentence (L' := L q) Rel.lt ⊓ wfQuery q true ⊓ wfQuery q false ⊓ wfExamples q true ⊓
    wfExamples q false

/-- The well-formed structures. -/
noncomputable def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

/-! ## Faithfulness of the encoding -/

section Faithful

theorem isSome_of_optBit {o : Option ℕ} {j : ℕ} (h : optBit o j = true) : o.isSome = true := by
  cases o <;> simp_all [optBit]

theorem isSome_of_bind {β γ : Type} {o : Option β} {g : β → Option γ}
    (h : (o.bind g).isSome = true) : o.isSome = true := by
  cases o <;> simp_all

theorem prefix_bind {β γ : Type} (o : Option β) (g : β → List γ) {a b : ℕ} (hab : a < b)
    (h : (o.bind fun d => (g d)[b]?).isSome = true) : (o.bind fun d => (g d)[a]?).isSome = true := by
  cases o with
  | none => simp at h
  | some d =>
    simp only [Option.bind_some, isSome_getElem?_eq, decide_eq_true_eq] at h ⊢
    omega

theorem prefix_list {γ : Type} (l : List γ) {a b : ℕ} (hab : a < b)
    (h : (l[b]?).isSome = true) : (l[a]?).isSome = true := by
  simp only [isSome_getElem?_eq, decide_eq_true_eq] at h ⊢
  omega

theorem testBit_lt {n j M : ℕ} (hn : n < 2 ^ M) (h : n.testBit j = true) : j < M := by
  by_contra hj
  rw [Nat.testBit_lt_two_pow (hn.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
  exact Bool.false_ne_true h

theorem optBit_lt {o : Option ℕ} {j M : ℕ} (hb : ∀ n, o = some n → n < 2 ^ M)
    (h : optBit o j = true) : j < M := by
  cases o with
  | none => simp [optBit] at h
  | some n => exact testBit_lt (hb n rfl) h

theorem lt_of_getElem?_eq_some {γ : Type} {l : List γ} {i : ℕ} {a : γ} (h : l[i]? = some a) :
    i < l.length := by
  by_contra hi
  rw [List.getElem?_eq_none (by omega)] at h
  cases h

variable (x : Problem.Instance)

theorem atomAt_some {s : Bool} {i : ℕ} {a : Problem.Atom} (h : atomAt x s i = some a) :
    a ∈ (cqOf x s).body ∧ i < Problem.size x + 1 :=
  ⟨List.mem_of_getElem? h, by
    have := lt_of_getElem?_eq_some h
    have := (cqBounded_cqOf x s).2.2.1
    omega⟩

theorem exAt_some {p : Bool} {e : ℕ} {d : Problem.DataExample} (h : exAt x p e = some d) :
    d ∈ exOf x p ∧ e < Problem.size x + 1 :=
  ⟨mem_exOf_of_exAt x h, by
    have := lt_of_getElem?_eq_some h
    have := (exOf_bounded x p).1
    rw [exList, length_sortBy unExKey_exKey] at *
    omega⟩

theorem factAt_some {p : Bool} {e f : ℕ} {g : Problem.Fact} (h : factAt x p e f = some g) :
    ∃ d, exAt x p e = some d ∧ d ∈ exOf x p ∧ g ∈ d.1 ∧ e < Problem.size x + 1 ∧
      f < Problem.size x + 1 := by
  unfold factAt at h
  cases hd : exAt x p e with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd, Option.bind_some] at h
    obtain ⟨hdm, he⟩ := exAt_some x hd
    refine ⟨d, rfl, hdm, (mem_sortBy unFactKey_factKey _ _).mp (List.mem_of_getElem? h), he, ?_⟩
    have := lt_of_getElem?_eq_some h
    have := ((exOf_bounded x p).2 d hdm).1
    rw [factList, length_sortBy unFactKey_factKey] at *
    omega

theorem bind_getElem?_some {β : Type} {o : Option β} {g : β → List ℕ} {k : ℕ}
    (h : ((o.bind fun d => (g d)[k]?).isSome = true)) :
    ∃ d, o = some d ∧ k < (g d).length := by
  cases o with
  | none => simp at h
  | some d =>
    simp only [Option.bind_some, isSome_getElem?_eq, decide_eq_true_eq] at h
    exact ⟨d, rfl, h⟩

theorem bind_getElem?_bit {β : Type} {o : Option β} {g : β → List ℕ} {k j M : ℕ}
    (hb : ∀ d, o = some d → ∀ n ∈ g d, n < 2 ^ M)
    (h : optBit (o.bind fun d => (g d)[k]?) j = true) :
    ∃ d, o = some d ∧ k < (g d).length ∧ j < M := by
  cases o with
  | none => simp [optBit] at h
  | some d =>
    simp only [Option.bind_some] at h
    have hk := isSome_of_optBit h
    simp only [isSome_getElem?_eq, decide_eq_true_eq] at hk
    exact ⟨d, rfl, hk, optBit_lt (fun n hn => hb d rfl n (List.mem_of_getElem? hn)) h⟩

theorem map_fst_bit {β : Type} {o : Option (ℕ × β)} {j M : ℕ}
    (hb : ∀ d, o = some d → d.1 < 2 ^ M) (h : optBit (o.map Prod.fst) j = true) :
    ∃ d, o = some d ∧ j < M := by
  cases o with
  | none => simp [optBit] at h
  | some d => exact ⟨d, rfl, optBit_lt (fun n hn => by simp at hn; rw [← hn]; exact hb d rfl) h⟩

/-- The table of an encoding only relates positions `≤ size x`. -/
theorem tbl_support (k : ℕ) (R : Rel k) (r : Fin k → ℕ) (h : tbl x k R r = true) :
    ∀ j, r j < Problem.size x + 1 := by
  have hM : ∀ {n : ℕ}, Problem.bits n ≤ Problem.size x → n < 2 ^ (Problem.size x + 1) :=
    fun hn => two_pow_bound x hn
  cases R with
  | lt =>
    simp only [tbl, decide_eq_true_eq] at h
    intro j; fin_cases j <;> simp <;> omega
  | headLen s =>
    simp only [tbl, isSome_getElem?_eq, decide_eq_true_eq] at h
    have := (cqBounded_cqOf x s).1
    intro j; fin_cases j; simp; omega
  | headBit s =>
    simp only [tbl] at h
    have h0 := isSome_of_optBit h
    simp only [isSome_getElem?_eq, decide_eq_true_eq] at h0
    have h1 := optBit_lt (fun n hn => hM ((cqBounded_cqOf x s).2.1 n (List.mem_of_getElem? hn))) h
    have := (cqBounded_cqOf x s).1
    intro j; fin_cases j <;> simp <;> omega
  | bodyLen s =>
    simp only [tbl] at h
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h
    have := (atomAt_some x ha).2
    intro j; fin_cases j; simpa
  | atomName s =>
    simp only [tbl] at h
    obtain ⟨a, ha, hj⟩ := map_fst_bit (fun a ha =>
      hM ((cqBounded_cqOf x s).2.2.2 a (atomAt_some x ha).1).1) h
    have := (atomAt_some x ha).2
    intro j; fin_cases j <;> simp <;> omega
  | atomArity s =>
    simp only [tbl] at h
    obtain ⟨a, ha, hk⟩ := bind_getElem?_some h
    have := (atomAt_some x ha).2
    have := ((cqBounded_cqOf x s).2.2.2 a (atomAt_some x ha).1).2.1
    intro j; fin_cases j <;> simp <;> omega
  | atomArg s =>
    simp only [tbl] at h
    obtain ⟨a, ha, hk, hj⟩ := bind_getElem?_bit (fun a ha n hn =>
      hM (((cqBounded_cqOf x s).2.2.2 a (atomAt_some x ha).1).2.2 n hn)) h
    have := (atomAt_some x ha).2
    have := ((cqBounded_cqOf x s).2.2.2 a (atomAt_some x ha).1).2.1
    intro j; fin_cases j <;> simp <;> omega
  | ex p =>
    simp only [tbl] at h
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h
    have := (exAt_some x hd).2
    intro j; fin_cases j; simpa
  | fact p =>
    simp only [tbl] at h
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨d, -, -, -, he, hf⟩ := factAt_some x hg
    intro j; fin_cases j <;> simp <;> omega
  | factName p =>
    simp only [tbl] at h
    obtain ⟨g, hg, hj⟩ := map_fst_bit (fun g hg => by
      obtain ⟨d, -, hd, hgd, -⟩ := factAt_some x hg
      exact hM (((exOf_bounded x p).2 d hd).2.2.2 g hgd).1) h
    obtain ⟨d, -, -, -, he, hf⟩ := factAt_some x hg
    intro j; fin_cases j <;> simp <;> omega
  | factArity p =>
    simp only [tbl] at h
    obtain ⟨g, hg, hk⟩ := bind_getElem?_some h
    obtain ⟨d, -, hd, hgd, he, hf⟩ := factAt_some x hg
    have := (((exOf_bounded x p).2 d hd).2.2.2 g hgd).2.1
    intro j; fin_cases j <;> simp <;> omega
  | factArg p =>
    simp only [tbl] at h
    obtain ⟨g, hg, hk, hj⟩ := bind_getElem?_bit (fun g hg n hn => by
      obtain ⟨d, -, hd, hgd, -⟩ := factAt_some x hg
      exact hM ((((exOf_bounded x p).2 d hd).2.2.2 g hgd).2.2 n hn)) h
    obtain ⟨d, -, hd, hgd, he, hf⟩ := factAt_some x hg
    have := (((exOf_bounded x p).2 d hd).2.2.2 g hgd).2.1
    intro j; fin_cases j <;> simp <;> omega
  | tupLen p =>
    simp only [tbl] at h
    obtain ⟨d, hd, hk⟩ := bind_getElem?_some h
    have := (exAt_some x hd).2
    have := ((exOf_bounded x p).2 d (exAt_some x hd).1).2.1
    intro j; fin_cases j <;> simp <;> omega
  | tupBit p =>
    simp only [tbl] at h
    obtain ⟨d, hd, hk, hj⟩ := bind_getElem?_bit (fun d hd n hn =>
      hM (((exOf_bounded x p).2 d (exAt_some x hd).1).2.2.1 n hn)) h
    have := (exAt_some x hd).2
    have := ((exOf_bounded x p).2 d (exAt_some x hd).1).2.1
    intro j; fin_cases j <;> simp <;> omega

theorem isSome_of_optBit_map {β : Type} {o : Option (ℕ × β)} {j : ℕ}
    (h : optBit (o.map Prod.fst) j = true) : o.isSome = true := by
  cases o <;> simp_all [optBit]

variable (q : Problem.Param)

theorem enc_relMap {n : ℕ} (R : Rel n) (v : Fin n → (encoding q).Univ x) :
    RelMap (L := L q) R v ↔ tbl x n R (fun j => (v j : Fin (Problem.size x + 1)).val) = true :=
  Iff.rfl

theorem card_val_lt (n : ℕ) (a : Fin n) : Nat.card {b : Fin n // b.val < a.val} = a.val := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Fin.card_Iio]
  congr 1
  ext b
  simp

theorem rank_enc (a : (encoding q).Univ x) :
    rank q ((encoding q).Univ x) a = (a : Fin (Problem.size x + 1)).val := by
  unfold rank
  have e : {b : (encoding q).Univ x // RelMap (L := L q) Rel.lt ![b, a]} ≃
      {b : Fin (Problem.size x + 1) // b.val < (a : Fin (Problem.size x + 1)).val} :=
    Equiv.subtypeEquivRight fun b => by
      rw [enc_relMap]
      simp only [tbl, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨fun h => (of_decide_eq_true h).1,
        fun h => decide_eq_true ⟨h, (a : Fin (Problem.size x + 1)).isLt⟩⟩
  exact (Nat.card_congr e).trans (card_val_lt _ a)

/-- Reading the encoding of `x` gives back `x`. -/
theorem readInst_enc : readInst q ((encoding q).Univ x) = x := by
  unfold readInst
  have hc : Nat.card ((encoding q).Univ x) = Problem.size x + 1 := Nat.card_eq_fintype_card.trans
    (Fintype.card_fin _)
  have ht : readTab q ((encoding q).Univ x) = tbl x := by
    funext k R r
    unfold readTab
    have hh : HoldsAt q ((encoding q).Univ x) k R r ↔ tbl x k R r = true := by
      constructor
      · rintro ⟨v, hv, hR⟩
        have hr : (fun j => (v j : Fin (Problem.size x + 1)).val) = r :=
          funext fun j => (rank_enc x q (v j)).symm.trans (hv j)
        rw [enc_relMap, hr] at hR
        exact hR
      · intro h
        let v : Fin k → (encoding q).Univ x := fun j =>
          (⟨r j, tbl_support x k R r h j⟩ : Fin (Problem.size x + 1))
        refine ⟨v, fun j => rank_enc x q _, ?_⟩
        rw [enc_relMap]
        exact h
    classical
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact hh
  rw [hc, ht]
  exact decodeT_tbl x

theorem lt_of_tbl {m n : ℕ} (h : tbl x 2 Rel.lt ![m, n] = true) : m < n :=
  (of_decide_eq_true h).1

theorem nodup_getElem?_inj {α : Type} {l : List α} (hl : l.Nodup) {i j : ℕ} {a : α}
    (hi : l[i]? = some a) (hj : l[j]? = some a) : i = j := by
  rw [List.getElem?_eq_some_iff] at hi hj
  obtain ⟨hi, rfl⟩ := hi
  obtain ⟨hj, h⟩ := hj
  exact ((hl.getElem_inj_iff).mp h).symm

theorem num_eq_of_bits {M n n' : ℕ} (hn : n < 2 ^ M) (hn' : n' < 2 ^ M)
    (h : ∀ j < M, n.testBit j = n'.testBit j) : n = n' := by
  rw [← num_testBit M n hn, ← num_testBit M n' hn']
  unfold num
  exact Finset.sum_congr rfl fun j hj => by simp only [h j (Finset.mem_range.mp hj)]

theorem list_eq_of_bits {M : ℕ} {l l' : List ℕ} (hl : l.length < M) (hl' : l'.length < M)
    (hb : ∀ n ∈ l, n < 2 ^ M) (hb' : ∀ n ∈ l', n < 2 ^ M)
    (hlen : ∀ k < M, (l[k]?).isSome = (l'[k]?).isSome)
    (hbit : ∀ k < M, ∀ j < M, optBit l[k]? j = optBit l'[k]? j) : l = l' := by
  have hlen' : l.length = l'.length := by
    rcases lt_trichotomy l.length l'.length with h | h | h
    · have := hlen l.length hl
      simp only [isSome_getElem?_eq] at this
      simp [h] at this
    · exact h
    · have := hlen l'.length hl'
      simp only [isSome_getElem?_eq] at this
      simp [h] at this
  apply List.ext_getElem hlen'
  intro k hk hk'
  refine num_eq_of_bits (hb _ (List.getElem_mem hk)) (hb' _ (List.getElem_mem hk')) fun j hj => ?_
  have := hbit k (by omega) j hj
  rwa [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk'] at this

theorem tbl_fact (p : Bool) (a b : ℕ) : tbl x 2 (Rel.fact p) ![a, b] = (factAt x p a b).isSome :=
  rfl
theorem tbl_ex (p : Bool) (a : ℕ) : tbl x 1 (Rel.ex p) ![a] = (exAt x p a).isSome := rfl
theorem tbl_factName (p : Bool) (a b j : ℕ) :
    tbl x 3 (Rel.factName p) ![a, b, j] = optBit ((factAt x p a b).map Prod.fst) j := rfl
theorem tbl_factArity (p : Bool) (a b k : ℕ) :
    tbl x 3 (Rel.factArity p) ![a, b, k] = ((factAt x p a b).bind fun g => g.2[k]?).isSome := rfl
theorem tbl_factArg (p : Bool) (a b k j : ℕ) :
    tbl x 4 (Rel.factArg p) ![a, b, k, j] = optBit ((factAt x p a b).bind fun g => g.2[k]?) j :=
  rfl
theorem tbl_tupLen (p : Bool) (a k : ℕ) :
    tbl x 2 (Rel.tupLen p) ![a, k] = ((exAt x p a).bind fun d => d.2[k]?).isSome := rfl
theorem tbl_tupBit (p : Bool) (a k j : ℕ) :
    tbl x 3 (Rel.tupBit p) ![a, k, j] = optBit ((exAt x p a).bind fun d => d.2[k]?) j := rfl

section EncSentences

variable {x q}

theorem vec_val1 (a : (encoding q).Univ x) :
    (fun j => ((![a] j : (encoding q).Univ x) : Fin (Problem.size x + 1)).val) =
      ![(a : Fin (Problem.size x + 1)).val] := by
  funext j; fin_cases j; rfl

theorem vec_val2 (a b : (encoding q).Univ x) :
    (fun j => ((![a, b] j : (encoding q).Univ x) : Fin (Problem.size x + 1)).val) =
      ![(a : Fin (Problem.size x + 1)).val, (b : Fin (Problem.size x + 1)).val] := by
  funext j; fin_cases j <;> rfl

theorem vec_val3 (a b c : (encoding q).Univ x) :
    (fun j => ((![a, b, c] j : (encoding q).Univ x) : Fin (Problem.size x + 1)).val) =
      ![(a : Fin (Problem.size x + 1)).val, (b : Fin (Problem.size x + 1)).val,
        (c : Fin (Problem.size x + 1)).val] := by
  funext j; fin_cases j <;> rfl

theorem vec_val4 (a b c d : (encoding q).Univ x) :
    (fun j => ((![a, b, c, d] j : (encoding q).Univ x) : Fin (Problem.size x + 1)).val) =
      ![(a : Fin (Problem.size x + 1)).val, (b : Fin (Problem.size x + 1)).val,
        (c : Fin (Problem.size x + 1)).val, (d : Fin (Problem.size x + 1)).val] := by
  funext j; fin_cases j <;> rfl

/-- The position with index `n`. -/
def mkPos (n : ℕ) (h : n < Problem.size x + 1) : (encoding q).Univ x :=
  (⟨n, h⟩ : Fin (Problem.size x + 1))

theorem enc_rel1 (R : Rel 1) (a : (encoding q).Univ x) :
    RelMap (L := L q) R ![a] ↔ tbl x 1 R ![(a : Fin (Problem.size x + 1)).val] = true := by
  rw [enc_relMap, vec_val1]

theorem enc_rel2 (R : Rel 2) (a b : (encoding q).Univ x) :
    RelMap (L := L q) R ![a, b] ↔ tbl x 2 R ![(a : Fin (Problem.size x + 1)).val,
      (b : Fin (Problem.size x + 1)).val] = true := by
  rw [enc_relMap, vec_val2]

theorem enc_rel3 (R : Rel 3) (a b c : (encoding q).Univ x) :
    RelMap (L := L q) R ![a, b, c] ↔ tbl x 3 R ![(a : Fin (Problem.size x + 1)).val,
      (b : Fin (Problem.size x + 1)).val, (c : Fin (Problem.size x + 1)).val] = true := by
  rw [enc_relMap, vec_val3]

theorem enc_rel4 (R : Rel 4) (a b c d : (encoding q).Univ x) :
    RelMap (L := L q) R ![a, b, c, d] ↔ tbl x 4 R ![(a : Fin (Problem.size x + 1)).val,
      (b : Fin (Problem.size x + 1)).val, (c : Fin (Problem.size x + 1)).val,
      (d : Fin (Problem.size x + 1)).val] = true := by
  rw [enc_relMap, vec_val4]

theorem factBounded_of_factAt {p : Bool} {a b : ℕ} {g : Problem.Fact}
    (h : factAt x p a b = some g) : FactBounded (Problem.size x) g := by
  obtain ⟨d, -, hd, hgd, -⟩ := factAt_some x h
  exact ((exOf_bounded x p).2 d hd).2.2.2 g hgd

/-- In an encoding, two facts related by `SameFact` are equal. -/
theorem enc_sameFact (p : Bool) (a b c d : (encoding q).Univ x) {g g' : Problem.Fact}
    (hg : factAt x p (a : Fin (Problem.size x + 1)).val (b : Fin (Problem.size x + 1)).val = some g)
    (hg' : factAt x p (c : Fin (Problem.size x + 1)).val (d : Fin (Problem.size x + 1)).val =
      some g')
    (hs : SameFact q p a b c d) : g = g' := by
  obtain ⟨hn, hal, hargs⟩ := factBounded_of_factAt hg
  obtain ⟨hn', hal', hargs'⟩ := factBounded_of_factAt hg'
  obtain ⟨h1, h2, h3⟩ := hs
  refine Prod.ext (num_eq_of_bits (two_pow_bound x hn) (two_pow_bound x hn') fun j hj => ?_) ?_
  · have := h1 (mkPos j hj)
    rw [enc_rel3, enc_rel3, tbl_factName, tbl_factName, hg, hg'] at this
    exact Bool.eq_iff_iff.mpr this
  · refine list_eq_of_bits (by omega) (by omega) (fun n hn => two_pow_bound x (hargs n hn))
      (fun n hn => two_pow_bound x (hargs' n hn)) (fun k hk => ?_) (fun k hk j hj => ?_)
    · have := h2 (mkPos k hk)
      rw [enc_rel3, enc_rel3, tbl_factArity, tbl_factArity, hg, hg'] at this
      exact Bool.eq_iff_iff.mpr this
    · have := h3 (mkPos k hk) (mkPos j hj)
      rw [enc_rel4, enc_rel4, tbl_factArg, tbl_factArg, hg, hg'] at this
      exact Bool.eq_iff_iff.mpr this

theorem enc_distinctFacts (p : Bool) : (encoding q).Univ x ⊨ distinctFacts q p := by
  refine realize_distinctFacts_of p fun e f g h1 h2 hs => ?_
  rw [enc_rel2, tbl_fact] at h1 h2
  obtain ⟨g1, hg1⟩ := Option.isSome_iff_exists.mp h1
  obtain ⟨g2, hg2⟩ := Option.isSome_iff_exists.mp h2
  have heq := enc_sameFact p e f e g hg1 hg2 hs
  subst heq
  unfold factAt at hg1 hg2
  cases hd : exAt x p (e : Fin (Problem.size x + 1)).val with
  | none => rw [hd] at hg1; cases hg1
  | some d =>
    rw [hd, Option.bind_some] at hg1 hg2
    exact Fin.ext (nodup_getElem?_inj (nodup_sortBy unFactKey_factKey _) hg1 hg2)

theorem enc_distinctExamples (p : Bool) : (encoding q).Univ x ⊨ distinctExamples q p := by
  refine realize_distinctExamples_of p fun e e' h1 h2 hs => ?_
  rw [enc_rel1, tbl_ex] at h1 h2
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h1
  obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.mp h2
  obtain ⟨hs1, hs2, hs3, hs4⟩ := hs
  -- a fact of one example is a fact of the other
  have transfer : ∀ (a a' : (encoding q).Univ x) (da da' : Problem.DataExample),
      exAt x p (a : Fin (Problem.size x + 1)).val = some da →
      exAt x p (a' : Fin (Problem.size x + 1)).val = some da' →
      (∀ f, RelMap (rFact q p) ![a, f] →
        ∃ g, RelMap (rFact q p) ![a', g] ∧ (SameFact q p a f a' g ∨ SameFact q p a' g a f)) →
      ∀ g ∈ da.1, g ∈ da'.1 := by
    intro a a' da da' ha ha' hall g hg
    obtain ⟨f, hf, rfl⟩ : ∃ f, ∃ h : f < (factList da.1).length, (factList da.1)[f] = g :=
      List.mem_iff_getElem.mp ((mem_sortBy unFactKey_factKey _ _).mpr hg)
    have hfM : f < Problem.size x + 1 := by
      have := ((exOf_bounded x p).2 da (mem_exOf_of_exAt x ha)).1
      have hlen : (factList da.1).length = da.1.card := length_sortBy unFactKey_factKey _
      omega
    have hfa : factAt x p (a : Fin (Problem.size x + 1)).val f = some (factList da.1)[f] := by
      simp only [factAt, ha, Option.bind_some, List.getElem?_eq_getElem hf]
    obtain ⟨gpos, hgpos, hsame⟩ := hall (mkPos f hfM) (by
      rw [enc_rel2, tbl_fact]
      exact Option.isSome_iff_exists.mpr ⟨_, hfa⟩)
    rw [enc_rel2, tbl_fact] at hgpos
    obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.mp hgpos
    have heq : (factList da.1)[f] = g' := by
      rcases hsame with hsame | hsame
      · exact enc_sameFact p a (mkPos f hfM) a' gpos hfa hg' hsame
      · exact (enc_sameFact p a' gpos a (mkPos f hfM) hg' hfa hsame).symm
    rw [heq]
    unfold factAt at hg'
    rw [ha', Option.bind_some] at hg'
    exact (mem_sortBy unFactKey_factKey _ _).mp (List.mem_of_getElem? hg')
  have hdd : d = d' := by
    refine Prod.ext (Finset.ext fun g => ⟨transfer e e' d d' hd hd' (fun f hf => ?_) g,
      transfer e' e d' d hd' hd (fun f hf => ?_) g⟩) ?_
    · obtain ⟨g, hg, hsame⟩ := hs1 f hf
      exact ⟨g, hg, Or.inl hsame⟩
    · obtain ⟨g, hg, hsame⟩ := hs2 f hf
      exact ⟨g, hg, Or.inr hsame⟩
    · have hbd := (exOf_bounded x p).2 d (mem_exOf_of_exAt x hd)
      have hbd' := (exOf_bounded x p).2 d' (mem_exOf_of_exAt x hd')
      refine list_eq_of_bits (by have := hbd.2.1; omega) (by have := hbd'.2.1; omega)
        (fun n hn => two_pow_bound x (hbd.2.2.1 n hn))
        (fun n hn => two_pow_bound x (hbd'.2.2.1 n hn)) (fun k hk => ?_) (fun k hk j hj => ?_)
      · have := hs3 (mkPos k hk)
        rw [enc_rel2, enc_rel2, tbl_tupLen, tbl_tupLen, hd, hd'] at this
        exact Bool.eq_iff_iff.mpr this
      · have := hs4 (mkPos k hk) (mkPos j hj)
        rw [enc_rel3, enc_rel3, tbl_tupBit, tbl_tupBit, hd, hd'] at this
        exact Bool.eq_iff_iff.mpr this
  subst hdd
  exact Fin.ext (nodup_getElem?_inj (nodup_sortBy unExKey_exKey _) hd hd')

theorem enc_lin : (encoding q).Univ x ⊨ linSentence (L' := L q) Rel.lt := by
  apply realize_linSentence_of
  · intro a h
    rw [enc_relMap, vec_val2] at h
    exact lt_irrefl _ (lt_of_tbl x h)
  · intro a b c h1 h2
    rw [enc_relMap, vec_val2] at h1 h2 ⊢
    exact decide_eq_true ⟨(lt_of_tbl x h1).trans (lt_of_tbl x h2),
      (c : Fin (Problem.size x + 1)).isLt⟩
  · intro a b
    rw [enc_relMap, enc_relMap, vec_val2, vec_val2]
    rcases lt_trichotomy (a : Fin (Problem.size x + 1)).val (b : Fin (Problem.size x + 1)).val
      with h | h | h
    · exact Or.inl (decide_eq_true ⟨h, (b : Fin (Problem.size x + 1)).isLt⟩)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (decide_eq_true ⟨h, (a : Fin (Problem.size x + 1)).isLt⟩))

theorem enc_prefix1 (U : Rel 1)
    (h : ∀ m n : ℕ, tbl x 1 U ![n] = true → m < n → tbl x 1 U ![m] = true) :
    (encoding q).Univ x ⊨ prefix1 (L' := L q) Rel.lt U := by
  apply realize_prefix1_of
  intro a b h1 h2
  rw [enc_relMap, vec_val1] at h1 ⊢
  rw [enc_relMap, vec_val2] at h2
  exact h _ _ h1 (lt_of_tbl x h2)

theorem enc_prefix2 (rB : Rel 2)
    (h : ∀ a m n : ℕ, tbl x 2 rB ![a, n] = true → m < n → tbl x 2 rB ![a, m] = true) :
    (encoding q).Univ x ⊨ prefix2 (L' := L q) Rel.lt rB := by
  apply realize_prefix2_of
  intro a b c h1 h2
  rw [enc_relMap, vec_val2] at h1 h2 ⊢
  exact h _ _ _ h1 (lt_of_tbl x h2)

theorem enc_prefix3 (rC : Rel 3)
    (h : ∀ a b m n : ℕ, tbl x 3 rC ![a, b, n] = true → m < n → tbl x 3 rC ![a, b, m] = true) :
    (encoding q).Univ x ⊨ prefix3 (L' := L q) Rel.lt rC := by
  apply realize_prefix3_of
  intro a b c d h1 h2
  rw [enc_relMap, vec_val3] at h1 ⊢
  rw [enc_relMap, vec_val2] at h2
  exact h _ _ _ _ h1 (lt_of_tbl x h2)

theorem enc_supp21 (rB : Rel 2) (U : Rel 1)
    (h : ∀ a b : ℕ, tbl x 2 rB ![a, b] = true → tbl x 1 U ![a] = true) :
    (encoding q).Univ x ⊨ supp21 (L' := L q) rB U := by
  apply realize_supp21_of
  intro a b h1
  rw [enc_relMap, vec_val2] at h1
  rw [enc_relMap, vec_val1]
  exact h _ _ h1

theorem enc_supp32 (rC : Rel 3) (rB : Rel 2)
    (h : ∀ a b c : ℕ, tbl x 3 rC ![a, b, c] = true → tbl x 2 rB ![a, b] = true) :
    (encoding q).Univ x ⊨ supp32 (L' := L q) rC rB := by
  apply realize_supp32_of
  intro a b c h1
  rw [enc_relMap, vec_val3] at h1
  rw [enc_relMap, vec_val2]
  exact h _ _ _ h1

theorem enc_supp43 (rD : Rel 4) (rC : Rel 3)
    (h : ∀ a b c d : ℕ, tbl x 4 rD ![a, b, c, d] = true → tbl x 3 rC ![a, b, c] = true) :
    (encoding q).Univ x ⊨ supp43 (L' := L q) rD rC := by
  apply realize_supp43_of
  intro a b c d h1
  rw [enc_relMap, vec_val4] at h1
  rw [enc_relMap, vec_val3]
  exact h _ _ _ _ h1

theorem enc_wfQuery (s : Bool) : (encoding q).Univ x ⊨ wfQuery q s := by
  refine realize_inf_of (realize_inf_of (realize_inf_of (realize_inf_of (realize_inf_of
    (realize_inf_of ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact enc_prefix1 _ fun m n h hmn => prefix_list (cqOf x s).head hmn h
  · exact enc_prefix1 _ fun m n h hmn => prefix_list (cqOf x s).body hmn h
  · exact enc_prefix2 _ fun a m n h hmn => prefix_bind (atomAt x s a) (fun c => c.2) hmn h
  · exact enc_supp21 _ _ fun a b h => isSome_of_optBit h
  · exact enc_supp21 _ _ fun a b h => isSome_of_optBit_map h
  · exact enc_supp21 _ _ fun a b h => isSome_of_bind h
  · exact enc_supp32 _ _ fun a b c h => isSome_of_optBit h

theorem enc_wfExamples (p : Bool) : (encoding q).Univ x ⊨ wfExamples q p := by
  refine realize_inf_of (realize_inf_of (realize_inf_of (realize_inf_of (realize_inf_of
    (realize_inf_of (realize_inf_of (realize_inf_of (realize_inf_of (realize_inf_of
    (realize_inf_of ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact enc_prefix1 _ fun m n h hmn => prefix_list (exList (exOf x p)) hmn h
  · exact enc_prefix2 _ fun a m n h hmn =>
      prefix_bind (exAt x p a) (fun d => factList d.1) hmn h
  · exact enc_prefix3 _ fun a b m n h hmn => prefix_bind (factAt x p a b) (fun g => g.2) hmn h
  · exact enc_prefix2 _ fun a m n h hmn => prefix_bind (exAt x p a) (fun d => d.2) hmn h
  · exact enc_supp21 _ _ fun a b h => isSome_of_bind (g := fun d => (factList d.1)[b]?) h
  · exact enc_supp32 _ _ fun a b c h => isSome_of_optBit_map h
  · exact enc_supp32 _ _ fun a b c h => isSome_of_bind h
  · exact enc_supp43 _ _ fun a b c d h => isSome_of_optBit h
  · exact enc_supp21 _ _ fun a b h => isSome_of_bind h
  · exact enc_supp32 _ _ fun a b c h => isSome_of_optBit h
  · exact enc_distinctFacts p
  · exact enc_distinctExamples p

/-- Encodings are well formed. -/
theorem enc_wf : wellFormed q ((encoding q).Univ x) :=
  realize_inf_of (realize_inf_of (realize_inf_of (realize_inf_of enc_lin (enc_wfQuery true))
    (enc_wfQuery false)) (enc_wfExamples true)) (enc_wfExamples false)

end EncSentences

end Faithful

/-- The encoding is faithful: an instance is a yes-instance exactly when its encoding is a
well-formed yes-instance of the problem on structures. -/
theorem faithful (q : Problem.Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := by
  intro x
  change _ ↔ wellFormed q ((encoding q).Univ x) ∧ (Finite _ ∧ Problem.IsYes q (readInst q _))
  rw [readInst_enc x q]
  exact ⟨fun h => ⟨enc_wf, inferInstance, h⟩, fun h => h.2.2⟩

/-! ## The decoder -/

section Decoder

variable {q : Problem.Param} (S : FinPresentation (L q))

/-- The rank of an element of a presented structure: the number of elements below it in
`lt`. -/
def presRank (a : Fin S.card) : ℕ :=
  (Finset.univ.filter fun b => S.relBool (Rel.lt : (L q).Relations 2) ![b, a]).card

/-- The first element (in the order of `Fin S.card`) whose rank, given by `rk`, is `r`, if
there is one. -/
def presInv (rk : Fin S.card → ℕ) (r : ℕ) : Option (Fin S.card) :=
  (List.finRange S.card).find? fun a => rk a == r

/-- The relation table of a presented structure, indexed by the ranks `rk`, for each arity
of the vocabulary (`1` to `4`): every index of `r` is the rank of an element, and the tuple of
the first elements of these ranks is in the relation. -/
def presTab (rk : Fin S.card → ℕ) : Tab
  | 1, R, r =>
    match presInv S rk (r 0) with
    | some a => S.relBool (R : (L q).Relations 1) ![a]
    | none => false
  | 2, R, r =>
    match presInv S rk (r 0), presInv S rk (r 1) with
    | some a, some b => S.relBool (R : (L q).Relations 2) ![a, b]
    | _, _ => false
  | 3, R, r =>
    match presInv S rk (r 0), presInv S rk (r 1), presInv S rk (r 2) with
    | some a, some b, some c => S.relBool (R : (L q).Relations 3) ![a, b, c]
    | _, _, _ => false
  | 4, R, r =>
    match presInv S rk (r 0), presInv S rk (r 1), presInv S rk (r 2), presInv S rk (r 3) with
    | some a, some b, some c, some d => S.relBool (R : (L q).Relations 4) ![a, b, c, d]
    | _, _, _, _ => false
  | _, _, _ => false

/-- Whether distinct elements have distinct ranks: every element is the first one of its
rank. -/
def ranksDistinct (rk : Fin S.card → ℕ) : Bool :=
  (List.finRange S.card).all fun a => presInv S rk (rk a) == some a

/-- The decoder: compute the ranks of the elements once; if distinct elements have distinct
ranks, decode the table of the presented structure on `S.card` positions, and otherwise
fail. -/
def decode : Option Problem.Instance :=
  let ranks := Array.ofFn (presRank S)
  let rk : Fin S.card → ℕ := fun a => ranks[a.val]'(by simp [ranks])
  if ranksDistinct S rk then some (decodeT S.card (presTab S rk)) else none

theorem decode_eq : decode S = if ranksDistinct S (presRank S) then
    some (decodeT S.card (presTab S (presRank S))) else none := by
  simp only [decode, Array.getElem_ofFn]

theorem rank_pres (a : Fin S.card) : rank q (Fin S.card) a = presRank S a := by
  unfold rank presRank
  change Nat.card {b : Fin S.card // S.relBool (Rel.lt : (L q).Relations 2) ![b, a] = true} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem presInv_spec {rk : Fin S.card → ℕ} {r : ℕ} {a : Fin S.card}
    (h : presInv S rk r = some a) : rk a = r := by
  have := List.find?_some h
  simpa using this

theorem presInv_rank {rk : Fin S.card → ℕ} (h : ranksDistinct S rk = true) (a : Fin S.card) :
    presInv S rk (rk a) = some a := by
  unfold ranksDistinct at h
  rw [List.all_eq_true] at h
  simpa using h a (List.mem_finRange a)

theorem ranksDistinct_of_inj {rk : Fin S.card → ℕ} (hinj : Function.Injective rk) :
    ranksDistinct S rk = true := by
  unfold ranksDistinct
  rw [List.all_eq_true]
  intro a _
  have hs : (presInv S rk (rk a)).isSome = true := by
    unfold presInv
    rw [List.find?_isSome]
    exact ⟨a, List.mem_finRange a, by simp⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
  rw [hb, hinj (presInv_spec S hb)]
  simp

/-- The meaning of a row of the table: some tuple of elements, each the first of the rank
given by `r`, is in the relation. -/
def TabRow (rk : Fin S.card → ℕ) (k : ℕ) (R : Rel k) (r : Fin k → ℕ) : Prop :=
  ∃ v : Fin k → Fin S.card, (∀ j, presInv S rk (r j) = some (v j)) ∧
    S.relBool (R : (L q).Relations k) v = true

theorem tabRow_some {rk : Fin S.card → ℕ} {k : ℕ} {R : Rel k} {r : Fin k → ℕ}
    (w : Fin k → Fin S.card) (hw : ∀ j, presInv S rk (r j) = some (w j)) :
    TabRow S rk k R r ↔ S.relBool (R : (L q).Relations k) w = true := by
  constructor
  · rintro ⟨v, hv, h⟩
    have : v = w := funext fun j => Option.some.inj ((hv j).symm.trans (hw j))
    rwa [← this]
  · exact fun h => ⟨w, hw, h⟩

theorem tabRow_none {rk : Fin S.card → ℕ} {k : ℕ} {R : Rel k} {r : Fin k → ℕ}
    (j : Fin k) (hj : presInv S rk (r j) = none) : ¬ TabRow S rk k R r := by
  rintro ⟨v, hv, -⟩
  rw [hv j] at hj
  exact Option.some_ne_none _ hj

theorem presTab_iff (rk : Fin S.card → ℕ) (k : ℕ) (R : Rel k) (r : Fin k → ℕ) :
    presTab S rk k R r = true ↔ TabRow S rk k R r := by
  cases R with
  | lt | headBit _ | atomName _ | atomArity _ | fact _ | tupLen _ =>
    simp only [presTab]
    rcases h0 : presInv S rk (r 0) with _ | a
    · simpa using tabRow_none S 0 h0
    rcases h1 : presInv S rk (r 1) with _ | b
    · simpa using tabRow_none S 1 h1
    exact (tabRow_some S ![a, b] (by intro j; fin_cases j <;> simpa)).symm
  | headLen _ | bodyLen _ | ex _ =>
    simp only [presTab]
    rcases h0 : presInv S rk (r 0) with _ | a
    · simpa using tabRow_none S 0 h0
    exact (tabRow_some S ![a] (by intro j; fin_cases j; simpa)).symm
  | atomArg _ | factName _ | factArity _ | tupBit _ =>
    simp only [presTab]
    rcases h0 : presInv S rk (r 0) with _ | a
    · simpa using tabRow_none S 0 h0
    rcases h1 : presInv S rk (r 1) with _ | b
    · simpa using tabRow_none S 1 h1
    rcases h2 : presInv S rk (r 2) with _ | c
    · simpa using tabRow_none S 2 h2
    exact (tabRow_some S ![a, b, c] (by intro j; fin_cases j <;> simpa)).symm
  | factArg _ =>
    simp only [presTab]
    rcases h0 : presInv S rk (r 0) with _ | a
    · simpa using tabRow_none S 0 h0
    rcases h1 : presInv S rk (r 1) with _ | b
    · simpa using tabRow_none S 1 h1
    rcases h2 : presInv S rk (r 2) with _ | c
    · simpa using tabRow_none S 2 h2
    rcases h3 : presInv S rk (r 3) with _ | d
    · simpa using tabRow_none S 3 h3
    exact (tabRow_some S ![a, b, c, d] (by intro j; fin_cases j <;> simpa)).symm

theorem readInst_pres (h : ranksDistinct S (presRank S) = true) :
    readInst q (Fin S.card) = decodeT S.card (presTab S (presRank S)) := by
  unfold readInst
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  congr 1
  funext k R r
  unfold readTab
  classical
  rw [Bool.eq_iff_iff, decide_eq_true_iff, presTab_iff]
  unfold HoldsAt TabRow
  simp only [rank_pres]
  constructor
  · rintro ⟨v, hv, hR⟩
    exact ⟨v, fun j => by rw [← hv j, presInv_rank S h], hR⟩
  · rintro ⟨v, hv, hR⟩
    exact ⟨v, fun j => presInv_spec S (hv j), hR⟩

/-- On a structure where `lt` is a strict linear order, distinct elements have distinct
ranks. -/
theorem presRank_inj (hwf : wellFormed q (Fin S.card)) : Function.Injective (presRank S) := by
  have hlin : Fin S.card ⊨ linSentence (L' := L q) Rel.lt := by
    have h := (DecisionProblem.ofSentence_holds _ _).mp hwf
    simp only [wfSentence, Sentence.Realize, Formula.realize_inf] at h
    exact h.1.1.1.1
  simp only [linSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_not, Formula.realize_sup, Formula.realize_rel₂,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr] at hlin
  obtain ⟨⟨hirr, htr⟩, htot⟩ := hlin
  have irr : ∀ a : Fin S.card, ¬ S.relBool (Rel.lt : (L q).Relations 2) ![a, a] = true :=
    fun a => hirr fun _ => a
  have tr : ∀ a b c : Fin S.card, S.relBool (Rel.lt : (L q).Relations 2) ![a, b] = true →
      S.relBool (Rel.lt : (L q).Relations 2) ![b, c] = true →
      S.relBool (Rel.lt : (L q).Relations 2) ![a, c] = true :=
    fun a b c h1 h2 => htr ![a, b, c] ⟨h1, h2⟩
  have tot : ∀ a b : Fin S.card, S.relBool (Rel.lt : (L q).Relations 2) ![a, b] = true ∨ a = b ∨
      S.relBool (Rel.lt : (L q).Relations 2) ![b, a] = true :=
    fun a b => htot ![a, b]
  have lt_rank : ∀ a b : Fin S.card, S.relBool (Rel.lt : (L q).Relations 2) ![a, b] = true →
      presRank S a < presRank S b := by
    intro a b hab
    unfold presRank
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, by simp [hab], by simp [irr a]⟩
    · intro c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun hc => tr c a b hc hab
  intro a b hab
  rcases tot a b with h | h | h
  · exact absurd hab (lt_rank a b h).ne
  · exact h
  · exact absurd hab (lt_rank b a h).ne'

end Decoder

/-- The decoding: a presented structure whose elements have distinct ranks is read as the
instance its table decodes to; other presented structures are rejected. -/
def decoding (q : Problem.Param) :
    Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec := decode
  sound S i hi := by
    rw [decode_eq] at hi
    split_ifs at hi with h
    · rw [Option.mem_def, Option.some.injEq] at hi
      subst hi
      change _ ↔ Finite _ ∧ Problem.IsYes q (readInst q _)
      rw [readInst_pres S h]
      exact ⟨fun h => ⟨inferInstance, h⟩, fun h => h.2⟩
    · exact absurd hi (by simp)
  total S _ hwf := by
    rw [decode_eq]
    simp only [ranksDistinct_of_inj S (presRank_inj S hwf), ↓reduceIte, Option.isSome_some]

/-! ## Tests: the encoder and the decoder run -/

section Tests

set_option linter.hashCommand false

/-- A small instance: `q(x) :− R₁(x, y)`, one positive example `({R₁(5, 6), R₂(5)}, (5))`,
one negative example `({R₁(6, 6)}, (6))`, and `q' = q`. -/
def testInst : Problem.Instance :=
  ⟨⟨[0], [(1, [0, 3])]⟩,
    ⟨{(({(1, [5, 6]), (2, [5])} : Finset Problem.Fact), [5])},
      {(({(1, [6, 6])} : Finset Problem.Fact), [6])}⟩,
    ⟨[0], [(1, [0, 3])]⟩⟩

/-- The presentation of the encoding of an instance. -/
def presOf (q : Problem.Param) (x : Problem.Instance) : FinPresentation (L q) :=
  ⟨Problem.size x + 1, fun R v => (encoding q).relBool x R v⟩

/-- Decoding the encoding of `x` gives back `x`. -/
def roundTrip (q : Problem.Param) (x : Problem.Instance) : Bool :=
  decide (decode (presOf q x) = some x)

#guard roundTrip 2 testInst
#guard tbl testInst 3 (.atomArg true) ![0, 1, 0]
#guard tbl testInst 3 (.atomArg true) ![0, 1, 1]
#guard !tbl testInst 3 (.atomArg true) ![0, 1, 2]
#guard tbl testInst 1 (.ex true) ![0] && !tbl testInst 1 (.ex true) ![1]
#guard tbl testInst 2 (.fact true) ![0, 1] && !tbl testInst 2 (.fact true) ![0, 2]
#guard tbl testInst 2 (.fact false) ![0, 0] && !tbl testInst 2 (.fact false) ![0, 1]

end Tests

end Spec

open DescriptiveComplexity in
/-- Corollary 4.7(2), second sentence: for every bound on the number of examples,
⪯^cod-generalization-verification (on well-formed structures) is in DP, and for some bound
it is DP-hard. -/
def MainStatement : Prop :=
  (∀ q, (Spec.wellFormed q ⊓ Spec.problem q) ∈ DescriptiveComplexity.DP) ∧
  (∃ q, DescriptiveComplexity.DP.Hard (Spec.wellFormed q ⊓ Spec.problem q))
