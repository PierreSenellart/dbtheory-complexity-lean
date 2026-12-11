import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Exponential.Classes

/-!
# `⪯^cod`-specialization-existence on finite structures

An annotated CQ `(q, E)` of `Problem.Instance` is encoded as a *word structure*: the
universe is the set of positions of a string over a small alphabet, ordered by `lt`, and
unary predicates give the letter at each position. The string lists, in order,

* a query delimiter, the answer variables of `q` (each a binary number), and the atoms of
  the body of `q`;
* for each positive example, a positive-example delimiter, its tuple and its facts;
* for each negative example, a negative-example delimiter, its tuple and its facts;

where an atom or fact is an atom delimiter followed by its relation symbol and its
arguments, each a binary number. A number `n` is written as its `Problem.bitLen n` binary
digits, most significant first, one position per digit; the first digit of each number
carries the mark `start`, and digits equal to `1` carry the mark `one`. The string has
exactly `Problem.size (q, E)` positions.
-/

namespace FirstOrder.Language

/-- The vocabulary of word structures encoding annotated CQs. -/
fo_language cqWord with cw where
  /-- `lt x y`: position `x` comes before position `y`. -/
  lt : 2
  /-- `qry x`: position `x` holds the query delimiter. -/
  qry : 1
  /-- `atm x`: position `x` holds an atom delimiter (body atom or fact). -/
  atm : 1
  /-- `pos x`: position `x` holds a positive-example delimiter. -/
  pos : 1
  /-- `neg x`: position `x` holds a negative-example delimiter. -/
  neg : 1
  /-- `start x`: position `x` holds the first binary digit of a number. -/
  start : 1
  /-- `one x`: position `x` holds a binary digit equal to `1`. -/
  one : 1

end FirstOrder.Language

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity Problem

/-- The relational vocabulary of the encoding. -/
abbrev L : Language := Language.cqWord

/-! ### The serialization -/

/-- The four delimiters of the serialization. -/
inductive Delim where
  | qry
  | atm
  | pos
  | neg
  deriving DecidableEq, Repr

/-- A letter of the serialization: a delimiter, or a binary digit `val`, with `start`
telling whether it is the first digit of its number. -/
inductive Sym where
  | delim (d : Delim)
  | bit (start val : Bool)
  deriving DecidableEq, Repr

/-- The binary digits of `n`, most significant first, without leading zeros (`[false]`
for `0`). -/
def toBits (n : ℕ) : List Bool :=
  ((List.range (Nat.log 2 n + 1)).reverse).map (fun i => n.testBit i)

/-- The number written by a list of binary digits, most significant first. -/
def ofBits (l : List Bool) : ℕ := l.foldl (fun a b => 2 * a + b.toNat) 0

/-- The letters writing the number `n`: its binary digits, the first one marked as the
start of a number. -/
def serNum (n : ℕ) : List Sym :=
  match toBits n with
  | [] => []
  | b :: bs => Sym.bit true b :: bs.map (Sym.bit false)

/-- A block of the serialization: a delimiter followed by a list of numbers. -/
abbrev Block : Type := Delim × List ℕ

/-- The letters of a block. -/
def serBlock (b : Block) : List Sym := Sym.delim b.1 :: b.2.flatMap serNum

/-- The block of an atom `R(t₁, …, tₙ)`: the atom delimiter, then `R, t₁, …, tₙ`. -/
def atomBlock (α : Atom) : Block := (Delim.atm, α.rel :: α.args)

/-- The blocks of an example: its delimiter (`pos` or `neg`) with its tuple, then one
block per fact. -/
def exampleBlocks (d : Delim) (e : DataExample) : List Block :=
  (d, e.tuple) :: e.facts.map atomBlock

/-- The blocks of an annotated CQ: the query delimiter with the answer variables, one
block per body atom, then the positive examples, then the negative examples. -/
def blocks (x : Instance) : List Block :=
  ((Delim.qry, x.query.head) :: x.query.body.map atomBlock) ++
    x.pos.flatMap (exampleBlocks Delim.pos) ++ x.neg.flatMap (exampleBlocks Delim.neg)

/-- The serialization of an annotated CQ. -/
def serialize (x : Instance) : List Sym := (blocks x).flatMap serBlock

/-! ### Reading a serialization back -/

/-- A lexical item: a delimiter or a number. -/
inductive Item where
  | delim (d : Delim)
  | num (n : ℕ)

/-- The lexer: groups the digits of each number; `c` is the number being read. -/
def lexAux : Option ℕ → List Sym → List Item
  | c, [] => c.toList.map Item.num
  | c, Sym.bit false v :: r => lexAux (some (2 * c.getD 0 + v.toNat)) r
  | c, Sym.bit true v :: r => c.toList.map Item.num ++ lexAux (some v.toNat) r
  | c, Sym.delim d :: r => c.toList.map Item.num ++ Item.delim d :: lexAux none r

/-- One step of the grouping of items into blocks (from the right). -/
def segStep : Item → List ℕ × List Block → List ℕ × List Block
  | .num n, (ns, bs) => (n :: ns, bs)
  | .delim d, (ns, bs) => ([], (d, ns) :: bs)

/-- The state of the reading of blocks (from the right): the atoms read since the last
delimiter of a query or an example, the examples and the query read so far. -/
structure ReadState where
  atoms : List Atom
  pos : List DataExample
  neg : List DataExample
  query : CQ

/-- One step of the reading of blocks (from the right). -/
def readStep (b : Block) (s : ReadState) : ReadState :=
  match b with
  | (.atm, ns) => { s with atoms := ⟨ns.headD 0, ns.tail⟩ :: s.atoms }
  | (.pos, ns) => { s with atoms := [], pos := ⟨s.atoms, ns⟩ :: s.pos }
  | (.neg, ns) => { s with atoms := [], neg := ⟨s.atoms, ns⟩ :: s.neg }
  | (.qry, ns) => { s with atoms := [], query := ⟨ns, s.atoms⟩ }

/-- The initial reading state. -/
def ReadState.init : ReadState := ⟨[], [], [], ⟨[], []⟩⟩

/-- The annotated CQ read from a string (meaningful on serializations only). -/
def parse (w : List Sym) : Instance :=
  let s := ((lexAux none w).foldr segStep ([], [])).2.foldr readStep ReadState.init
  ⟨s.query, s.pos, s.neg⟩

/-! ### Properties of the serialization -/

section Bits

theorem toBits_lt (n : ℕ) (h : n < 2) : toBits n = [decide (n % 2 = 1)] := by
  have hl : Nat.log 2 n = 0 := Nat.log_of_lt h
  simp [toBits, hl, Nat.testBit_zero]

theorem toBits_ge (n : ℕ) (h : ¬ n < 2) :
    toBits n = toBits (n / 2) ++ [decide (n % 2 = 1)] := by
  have hl := Nat.log_of_one_lt_of_le (b := 2) (n := n) (by norm_num) (by omega)
  rw [toBits, toBits, hl, List.range_succ_eq_map, List.reverse_cons, List.map_append,
    List.map_reverse, List.map_reverse, List.map_map]
  congr 2
  · apply List.map_congr_left
    intro i _
    simp [Function.comp, Nat.testBit_succ]
  · simp [Nat.testBit_zero]

theorem ofBits_append (l : List Bool) (b : Bool) :
    ofBits (l ++ [b]) = 2 * ofBits l + b.toNat := by
  simp [ofBits, List.foldl_append]

theorem ofBits_toBits (n : ℕ) : ofBits (toBits n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 2
    · rw [toBits_lt n h]
      interval_cases n <;> simp [ofBits]
    · rw [toBits_ge n h, ofBits_append, ih (n / 2) (by omega)]
      rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;> simp [h2] <;> omega

theorem length_toBits (n : ℕ) : (toBits n).length = bitLen n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 2
    · rw [toBits_lt n h, bitLen]
      interval_cases n <;> simp
    · have hl := Nat.log_of_one_lt_of_le (b := 2) (n := n) (by norm_num) (by omega)
      rw [toBits_ge n h, List.length_append, ih (n / 2) (by omega), bitLen, bitLen, hl]
      rfl

/-- The leading digit is `1`, except for the single digit of `0`. -/
theorem toBits_head (n : ℕ) :
    ∃ b bs, toBits n = b :: bs ∧ (b = false → bs = []) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 2
    · exact ⟨_, [], toBits_lt n h, fun _ => rfl⟩
    · obtain ⟨b, bs, hb, hb0⟩ := ih (n / 2) (by omega)
      refine ⟨b, bs ++ [decide (n % 2 = 1)], by rw [toBits_ge n h, hb]; rfl, fun hf => ?_⟩
      exfalso
      have h2 : 2 ≤ n := by omega
      have hpos : 0 < n / 2 := by omega
      have := ofBits_toBits (n / 2)
      rw [hb, hf, hb0 hf] at this
      simp [ofBits] at this
      omega

theorem serNum_eq (n : ℕ) :
    ∃ b bs, serNum n = Sym.bit true b :: bs.map (Sym.bit false) ∧ (b = false → bs = []) ∧
      ofBits (b :: bs) = n := by
  obtain ⟨b, bs, hb, hb0⟩ := toBits_head n
  refine ⟨b, bs, by rw [serNum, hb], hb0, by rw [← hb, ofBits_toBits]⟩

theorem length_serNum (n : ℕ) : (serNum n).length = bitLen n := by
  rw [← length_toBits, serNum]
  split <;> simp_all

end Bits

section Lexer

/-- The strings whose first letter, if any, is not a non-initial digit. -/
def StartsClean (l : List Sym) : Prop := ∀ b ∈ l.head?, ∀ v, b ≠ Sym.bit false v

theorem lexAux_conts (k : ℕ) (bs : List Bool) (r : List Sym) :
    lexAux (some k) (bs.map (Sym.bit false) ++ r) =
      lexAux (some (bs.foldl (fun a b => 2 * a + b.toNat) k)) r := by
  induction bs generalizing k with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons, List.cons_append, lexAux, Option.getD_some]; exact ih _

theorem lexAux_flush (k : ℕ) (r : List Sym) (hr : StartsClean r) :
    lexAux (some k) r = Item.num k :: lexAux none r := by
  match r, hr with
  | [], _ => rfl
  | Sym.bit true v :: r, _ => simp [lexAux]
  | Sym.bit false v :: r, hr => exact absurd rfl (hr _ rfl v)
  | Sym.delim d :: r, _ => simp [lexAux]

theorem lexAux_serNum (n : ℕ) (r : List Sym) (hr : StartsClean r) :
    lexAux none (serNum n ++ r) = Item.num n :: lexAux none r := by
  obtain ⟨b, bs, h, -, hof⟩ := serNum_eq n
  rw [h, List.cons_append, lexAux, lexAux_conts, lexAux_flush _ _ hr]
  simp only [Option.toList_none, List.map_nil, List.nil_append]
  congr 2
  rw [← hof, ofBits, List.foldl_cons]
  simp

theorem startsClean_flatMap_serNum (ns : List ℕ) (r : List Sym) (hr : StartsClean r) :
    StartsClean (ns.flatMap serNum ++ r) := by
  cases ns with
  | nil => simpa using hr
  | cons n ns =>
    obtain ⟨b, bs, h, -⟩ := serNum_eq n
    simp [h, StartsClean]

theorem lexAux_nums (ns : List ℕ) (r : List Sym) (hr : StartsClean r) :
    lexAux none (ns.flatMap serNum ++ r) = ns.map Item.num ++ lexAux none r := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [List.flatMap_cons, List.append_assoc,
      lexAux_serNum _ _ (startsClean_flatMap_serNum _ _ hr), ih]
    rfl

/-- The items of a block. -/
def blockItems (b : Block) : List Item := Item.delim b.1 :: b.2.map Item.num

theorem lexAux_blocks (B : List Block) :
    lexAux none (B.flatMap serBlock) = B.flatMap blockItems := by
  induction B with
  | nil => rfl
  | cons b B ih =>
    have hc : StartsClean (B.flatMap serBlock) := by
      cases B with
      | nil => simp [StartsClean]
      | cons b' B => simp [serBlock, StartsClean]
    rw [List.flatMap_cons, List.flatMap_cons, serBlock, List.cons_append, lexAux,
      lexAux_nums _ _ hc, ih]
    simp [blockItems]

theorem segments_blocks (B : List Block) :
    (B.flatMap blockItems).foldr segStep ([], []) = ([], B) := by
  induction B with
  | nil => rfl
  | cons b B ih =>
    have hn : ∀ (ns : List ℕ) (s : List ℕ × List Block),
        (ns.map Item.num).foldr segStep s = (ns ++ s.1, s.2) := by
      intro ns s
      induction ns with
      | nil => rfl
      | cons n ns ihn => simp only [List.map_cons, List.foldr_cons, ihn]; rfl
    rw [List.flatMap_cons, List.foldr_append, ih, blockItems, List.foldr_cons, hn]
    simp [segStep]

end Lexer

section Reader

theorem readStep_atoms (as : List Atom) (s : ReadState) :
    (as.map atomBlock).foldr readStep s = { s with atoms := as ++ s.atoms } := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons, List.foldr_cons, ih]
    obtain ⟨r, args⟩ := a
    rfl

theorem readStep_pos (es : List DataExample) (s : ReadState) (hs : s.atoms = []) :
    (es.flatMap (exampleBlocks Delim.pos)).foldr readStep s =
      { s with pos := es ++ s.pos } := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons, List.foldr_append, ih, exampleBlocks, List.foldr_cons,
      readStep_atoms]
    simp [readStep, hs]

theorem readStep_neg (es : List DataExample) (s : ReadState) (hs : s.atoms = []) :
    (es.flatMap (exampleBlocks Delim.neg)).foldr readStep s =
      { s with neg := es ++ s.neg } := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons, List.foldr_append, ih, exampleBlocks, List.foldr_cons,
      readStep_atoms]
    simp [readStep, hs]

/-- Reading a serialization back gives the annotated CQ. -/
theorem parse_serialize (x : Instance) : parse (serialize x) = x := by
  simp only [parse, serialize, lexAux_blocks, segments_blocks, blocks, List.foldr_append]
  rw [readStep_neg _ _ rfl, readStep_pos _ _ rfl, List.foldr_cons, readStep_atoms]
  obtain ⟨⟨h, b⟩, p, n⟩ := x
  simp [readStep, ReadState.init]

end Reader

/-! ### The size of the serialization -/

section Size

theorem length_serBlock (b : Block) : (serBlock b).length = 1 + (b.2.map bitLen).sum := by
  obtain ⟨d, ns⟩ := b
  simp only [serBlock, List.length_cons]
  induction ns with
  | nil => simp
  | cons n ns ih => simp [List.flatMap_cons, length_serNum] at ih ⊢; omega

theorem length_flatMap_serBlock (B : List Block) :
    (B.flatMap serBlock).length = (B.map fun b => 1 + (b.2.map bitLen).sum).sum := by
  induction B with
  | nil => rfl
  | cons b B ih => simp [List.flatMap_cons, length_serBlock, ih]

theorem length_atoms (as : List Atom) :
    ((as.map atomBlock).flatMap serBlock).length = (as.map Atom.size).sum := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.flatMap_cons, List.length_append, ih, List.sum_cons,
      length_serBlock, atomBlock, Atom.size]
    simp
    omega

theorem length_examples (d : Delim) (es : List DataExample) :
    ((es.flatMap (exampleBlocks d)).flatMap serBlock).length =
      (es.map DataExample.size).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.flatMap_append, List.length_append, ih, List.map_cons,
      List.sum_cons, exampleBlocks, length_serBlock, length_atoms,
      DataExample.size]
    omega

/-- The serialization of an annotated CQ has exactly `Problem.size` letters. -/
theorem length_serialize (x : Instance) : (serialize x).length = Problem.size x := by
  simp only [serialize, blocks, List.flatMap_append, List.flatMap_cons, List.length_append,
    length_examples, length_atoms, length_serBlock, Problem.size, CQ.size]

end Size

/-! ### The encoding -/

/-- The unary marks carried by a letter. -/
def Sym.flag : Sym → L.Relations 1 → Bool
  | .delim d, .qry => d == .qry
  | .delim d, .atm => d == .atm
  | .delim d, .pos => d == .pos
  | .delim d, .neg => d == .neg
  | .delim _, .start => false
  | .delim _, .one => false
  | .bit _ _, .qry => false
  | .bit _ _, .atm => false
  | .bit _ _, .pos => false
  | .bit _ _, .neg => false
  | .bit s _, .start => s
  | .bit _ v, .one => v

/-- The relations of the word structure of a string `w`: `lt` is the order of positions,
and each unary relation holds at the positions whose letter carries the mark. -/
def wordRel (w : List Sym) : ∀ {n}, L.Relations n → (Fin n → Fin w.length) → Bool
  | _, .lt, v => decide (v 0 < v 1)
  | _, .qry, v => (w.get (v 0)).flag cwQry
  | _, .atm, v => (w.get (v 0)).flag cwAtm
  | _, .pos, v => (w.get (v 0)).flag cwPos
  | _, .neg, v => (w.get (v 0)).flag cwNeg
  | _, .start, v => (w.get (v 0)).flag cwStart
  | _, .one, v => (w.get (v 0)).flag cwOne

/-- **The encoding**: an annotated CQ is encoded by the word structure of its
serialization, whose universe is the set of its `Problem.size` positions. -/
def encoding : Encoding L Instance where
  size := Problem.size
  Univ x := Fin (serialize x).length
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool x {_} R := wordRel (serialize x) R
  card_le := ⟨1, 1, fun x => by simp [length_serialize]⟩
  le_card := ⟨1, 1, fun x => by simp [length_serialize]⟩

theorem encoding_size : encoding.size = Problem.size := rfl

/-! ### The problem on finite structures -/

/-- **The problem**: the structure is isomorphic to the encoding of an annotated CQ that
is a yes-instance of `⪯^cod`-specialization-existence. -/
def problem : DecisionProblem L where
  Holds A _ := ∃ x, IsYes x ∧ Nonempty (A ≃[L] encoding.Univ x)
  iso_invariant e :=
    ⟨fun ⟨x, h, ⟨f⟩⟩ => ⟨x, h, ⟨f.comp e.symm⟩⟩, fun ⟨x, h, ⟨f⟩⟩ => ⟨x, h, ⟨f.comp e⟩⟩⟩

/-! ### The decoder -/

section Decoder

variable (S : FinPresentation L)

/-- The letter whose marks are the given ones. -/
def ofFlags (q a p n s o : Bool) : Sym :=
  if q then .delim .qry else if a then .delim .atm else if p then .delim .pos
  else if n then .delim .neg else .bit s o

theorem ofFlags_flag (s : Sym) :
    ofFlags (s.flag cwQry) (s.flag cwAtm) (s.flag cwPos) (s.flag cwNeg) (s.flag cwStart)
      (s.flag cwOne) = s := by
  rcases s with (_ | _ | _ | _) | ⟨_ | _, _ | _⟩ <;> rfl

/-- The letter at an element of a presented structure, read from its marks. -/
def symAt (i : Fin S.card) : Sym :=
  ofFlags (S.relBool cwQry ![i]) (S.relBool cwAtm ![i]) (S.relBool cwPos ![i])
    (S.relBool cwNeg ![i]) (S.relBool cwStart ![i]) (S.relBool cwOne ![i])

/-- The rank of an element: the number of elements before it. -/
def rank (i : Fin S.card) : ℕ :=
  (Finset.univ.filter fun j => S.relBool cwLt ![j, i]).card

/-- The string read from a presented structure: the letters of the elements by rank. -/
def wordOf : List Sym :=
  List.ofFn fun k : Fin S.card =>
    match (List.finRange S.card).find? (fun i => rank S i == k.val) with
    | some i => symAt S i
    | none => Sym.delim .qry

/-- The unary relations of the vocabulary. -/
def unaryRels : List (L.Relations 1) := [cwQry, cwAtm, cwPos, cwNeg, cwStart, cwOne]

/-- The presented structure is, through the rank, the word structure of the
serialization of `x`. -/
def check (x : Instance) : Bool :=
  decide (S.card = (serialize x).length) &&
  decide (∀ i, rank S i < S.card) &&
  decide (∀ i j, rank S i = rank S j → i = j) &&
  decide (∀ i j, S.relBool cwLt ![i, j] = decide (rank S i < rank S j)) &&
  decide (∀ i, ∀ R ∈ unaryRels,
    S.relBool R ![i] = ((serialize x).getD (rank S i) (Sym.delim .qry)).flag R)

/-- **The decoder**: read the string of the presented structure and parse it; if the
structure is the encoding of the result, return it, and otherwise return `none`. -/
def decode : Option Instance :=
  if check S (parse (wordOf S)) then some (parse (wordOf S)) else none

end Decoder

/-! ### Isomorphisms with encodings -/

section Iso

theorem wordRel_lt (w : List Sym) (a b : Fin w.length) :
    wordRel w cwLt ![a, b] = decide (a < b) := rfl

theorem wordRel_unary (w : List Sym) (R : L.Relations 1) (a : Fin w.length) :
    wordRel w R ![a] = (w.get a).flag R := by
  cases R <;> rfl

theorem vec_two {α : Type} (v : Fin 2 → α) : v = ![v 0, v 1] := by
  funext j; fin_cases j <;> rfl

theorem vec_one {α : Type} (v : Fin 1 → α) : v = ![v 0] := by
  funext j; fin_cases j; rfl

/-- A presented structure isomorphic to the encoding of `y` is read back as `y`, and
passes the check against `y`. -/
theorem of_iso (S : FinPresentation L) (y : Instance) (f : Fin S.card ≃[L] encoding.Univ y) :
    parse (wordOf S) = y ∧ check S y = true := by
  let g : Fin S.card → Fin (serialize y).length := fun i => f i
  have hlt : ∀ i j, S.relBool cwLt ![i, j] = decide (g i < g j) := by
    intro i j
    have h := relMap_equiv₂ f cwLt i j
    rw [FinPresentation.relMap_iff, Encoding.relMap_iff] at h
    rw [Bool.eq_iff_iff, h]
    exact Iff.rfl
  have hfl : ∀ i (R : L.Relations 1), S.relBool R ![i] = ((serialize y).get (g i)).flag R := by
    intro i R
    have h := relMap_equiv₁ f R i
    rw [FinPresentation.relMap_iff, Encoding.relMap_iff] at h
    rw [Bool.eq_iff_iff, h, ← wordRel_unary]
    exact Iff.rfl
  have hcard : S.card = (serialize y).length := by
    have h : Fintype.card (Fin S.card) = Fintype.card (Fin (serialize y).length) :=
      Fintype.card_congr f.toEquiv
    simpa using h
  have ginj : Function.Injective g := fun i j h => f.injective h
  have hrank : ∀ i, rank S i = g i := by
    intro i
    have h1 : (Finset.univ.filter fun j => S.relBool cwLt ![j, i]) =
        Finset.univ.filter fun j => g j < g i := by
      ext j; simp [hlt]
    rw [rank, h1, Finset.card_equiv (t := Finset.univ.filter fun k => k < g i) f.toEquiv
      (fun j => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Iff.rfl), Finset.filter_gt_eq_Iio, Fin.card_Iio]
  have hword : wordOf S = serialize y := by
    apply List.ext_getElem (by simp [wordOf, hcard])
    intro k hk1 hk2
    simp only [wordOf, List.getElem_ofFn]
    split
    · next i hi =>
      have hp := List.find?_some hi
      simp only [beq_iff_eq, hrank] at hp
      simp only [symAt, hfl]
      rw [ofFlags_flag]
      simp only [List.get_eq_getElem, hp]
    · next hi =>
      exfalso
      let a : encoding.Univ y := (⟨k, hk2⟩ : Fin (serialize y).length)
      have h2 : g (f.symm a) = ⟨k, hk2⟩ := f.apply_symm_apply a
      have hr : rank S (f.symm a) = k := by rw [hrank, h2]
      exact List.find?_eq_none.mp hi (f.symm a) (List.mem_finRange _) (by simp [hr])
  refine ⟨by rw [hword, parse_serialize], ?_⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨hcard, fun i => by rw [hrank, hcard]; exact (g i).2⟩,
    fun i j h => ginj (Fin.ext (by rw [← hrank, ← hrank, h]))⟩, fun i j => ?_⟩, fun i R _ => ?_⟩
  · rw [hlt, hrank, hrank]; rfl
  · rw [hfl, hrank, List.getD_eq_getElem _ _ (g i).2]; rfl

/-- A presented structure that passes the check against `x` is isomorphic to the
encoding of `x`. -/
theorem iso_of_check (S : FinPresentation L) (x : Instance) (h : check S x = true) :
    Nonempty (Fin S.card ≃[L] encoding.Univ x) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hcard, hlt⟩, hinj⟩, hord⟩, hfl⟩ := h
  let g : Fin S.card → Fin (serialize x).length := fun i => ⟨rank S i, hcard ▸ hlt i⟩
  have ginj : Function.Injective g := fun i j hij => hinj i j (congrArg Fin.val hij)
  have gbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨ginj, by simp [hcard]⟩
  let e : Fin S.card ≃ encoding.Univ x := Equiv.ofBijective g gbij
  refine ⟨⟨e, fun f => isEmptyElim f, ?_⟩⟩
  have hun : ∀ R : L.Relations 1, R ∈ unaryRels → ∀ v : Fin 1 → Fin S.card,
      (wordRel (serialize x) R (g ∘ v) = true ↔ S.relBool R v = true) := by
    intro R hR v
    rw [vec_one v]
    have hv : g ∘ ![v 0] = ![g (v 0)] := by funext j; fin_cases j; rfl
    rw [hv, wordRel_unary, hfl (v 0) R hR, List.getD_eq_getElem _ _ (hcard ▸ hlt (v 0))]
    rfl
  intro n R v
  change wordRel (serialize x) R (g ∘ v) = true ↔ S.relBool R v = true
  cases R with
  | lt =>
    rw [vec_two v, hord]
    simp [wordRel, g, Fin.lt_def]
  | _ => exact hun _ (by unfold unaryRels; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)) v

/-- The presentation of the encoding of `x`. -/
def presOf (x : Instance) : FinPresentation L := ⟨(serialize x).length, wordRel (serialize x)⟩

/-- The presentation of the encoding of `x` is the encoding of `x`. -/
def presIso (x : Instance) : Fin (presOf x).card ≃[L] encoding.Univ x :=
  { toEquiv := Equiv.refl _
    map_fun' := fun f => isEmptyElim f
    map_rel' := fun _ _ => Iff.rfl }

/-- Isomorphic encodings encode the same annotated CQ. -/
theorem eq_of_iso {x y : Instance} (f : encoding.Univ x ≃[L] encoding.Univ y) : x = y :=
  (of_iso (presOf x) x (presIso x)).1.symm.trans (of_iso (presOf x) y (f.comp (presIso x))).1

end Iso

/-! ### Well-formedness -/

/-- `x` is a binary digit: it holds no delimiter. -/
def bitF {α : Type} (x : α) : L.Formula α :=
  fo%[x] ¬ cwQry(x) ∧ ¬ cwAtm(x) ∧ ¬ cwPos(x) ∧ ¬ cwNeg(x)

/-- `y` immediately follows `x`. -/
noncomputable def succF {α : Type} (x y : α) : L.Formula α :=
  fo%[x, y] cwLt(x, y) ∧ ∀ z, ¬ (cwLt(x, z) ∧ cwLt(z, y))

/-- `lt` is a strict linear order. -/
noncomputable def wfOrder : L.Sentence :=
  fo% (∀ x, ¬ cwLt(x, x)) ∧ (∀ x y z, cwLt(x, y) ∧ cwLt(y, z) → cwLt(x, z)) ∧
    (∀ x y, cwLt(x, y) ∨ x ≐ y ∨ cwLt(y, x))

/-- The query delimiter is at the first position, and only there. -/
noncomputable def wfQuery : L.Sentence :=
  fo% (∃ x, cwQry(x)) ∧ ∀ x, cwQry(x) ↔ ∀ y, ¬ cwLt(y, x)

/-- Each position holds a single letter: at most one delimiter, and the marks `start`
and `one` only on digits. -/
noncomputable def wfLetters : L.Sentence :=
  fo% ∀ x, (cwAtm(x) → ¬ cwQry(x)) ∧ (cwPos(x) → ¬ cwQry(x) ∧ ¬ cwAtm(x)) ∧
    (cwNeg(x) → ¬ cwQry(x) ∧ ¬ cwAtm(x) ∧ ¬ cwPos(x)) ∧ (cwStart(x) → bitF⟨x⟩) ∧
    (cwOne(x) → bitF⟨x⟩)

/-- An atom delimiter is immediately followed by the first digit of a number (its
relation symbol). -/
noncomputable def wfAtoms : L.Sentence :=
  fo% ∀ x, cwAtm(x) → ∃ y, succF⟨x, y⟩ ∧ cwStart(y)

/-- A digit that does not start a number immediately follows a digit. -/
noncomputable def wfDigits : L.Sentence :=
  fo% ∀ y, bitF⟨y⟩ ∧ ¬ cwStart(y) → ∃ x, succF⟨x, y⟩ ∧ bitF⟨x⟩

/-- No leading zero: a number starting with the digit `0` has no further digit. -/
noncomputable def wfLeading : L.Sentence :=
  fo% ∀ x y, succF⟨x, y⟩ ∧ cwStart(x) ∧ ¬ cwOne(x) → ¬ (bitF⟨y⟩ ∧ ¬ cwStart(y))

/-- The positive examples come before the negative examples. -/
noncomputable def wfExamples : L.Sentence :=
  fo% ∀ x y, cwNeg(x) ∧ cwPos(y) → ¬ cwLt(x, y)

/-- **Well-formedness**: the structure is the word structure of a string of the form
`q N* (a N N*)* (p N* (a N N*)*)* (n N* (a N N*)*)*`, where `q`, `a`, `p`, `n` are the
query, atom, positive-example and negative-example delimiters and `N` is a number
written in binary without leading zeros. -/
noncomputable def wfSentence : L.Sentence :=
  wfOrder ⊓ wfQuery ⊓ wfLetters ⊓ wfAtoms ⊓ wfDigits ⊓ wfLeading ⊓ wfExamples

/-- The well-formed structures. -/
noncomputable def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence


/-! ### The serialization is well-formed -/

section WordFacts

/-- The constraints between consecutive letters of a serialization. -/
def Rel (a b : Sym) : Prop :=
  (a = .delim .atm → ∃ v, b = .bit true v) ∧
  ((∃ v, b = .bit false v) → ∃ s v, a = .bit s v) ∧
  (a = .bit true false → ∀ v, b ≠ .bit false v)

/-- Strings whose consecutive letters satisfy `Rel`, that do not start with a non-initial
digit and do not end with an atom delimiter. -/
def Good (l : List Sym) : Prop :=
  l.IsChain Rel ∧ StartsClean l ∧ ∀ a ∈ l.getLast?, a ≠ .delim .atm

theorem good_nil : Good [] := ⟨List.IsChain.nil, by simp [StartsClean], by simp⟩

theorem good_append {l₁ l₂ : List Sym} (h₁ : Good l₁) (h₂ : Good l₂) : Good (l₁ ++ l₂) := by
  obtain ⟨c1, s1, e1⟩ := h₁
  obtain ⟨c2, s2, e2⟩ := h₂
  refine ⟨List.IsChain.append c1 c2 ?_, ?_, ?_⟩
  · intro a ha b hb
    have hb' : ∀ v, b ≠ .bit false v := s2 b hb
    have ha' : a ≠ .delim .atm := e1 a ha
    exact ⟨fun h => absurd h ha', fun ⟨v, hv⟩ => absurd hv (hb' v), fun _ v hv => hb' v hv⟩
  · cases l₁ with
    | nil => simpa using s2
    | cons a l => simpa [StartsClean] using s1
  · intro a ha
    rw [List.getLast?_append] at ha
    cases h : l₂.getLast? with
    | none => rw [h] at ha; exact e1 a (by simpa using ha)
    | some c => rw [h] at ha; exact e2 a (by simpa [h] using ha)

theorem good_flatMap {β : Type} (B : List β) (f : β → List Sym) (h : ∀ b ∈ B, Good (f b)) :
    Good (B.flatMap f) := by
  induction B with
  | nil => exact good_nil
  | cons b B ih =>
    rw [List.flatMap_cons]
    exact good_append (h b (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem mem_serNum {n : ℕ} {s : Sym} (h : s ∈ serNum n) : ∃ st v, s = .bit st v := by
  obtain ⟨b, bs, hs, -⟩ := serNum_eq n
  rw [hs] at h
  simp only [List.mem_cons, List.mem_map] at h
  rcases h with h | ⟨v, -, hv⟩
  · exact ⟨_, _, h⟩
  · exact ⟨_, _, hv.symm⟩

theorem good_serNum (n : ℕ) : Good (serNum n) := by
  obtain ⟨b, bs, hs, h0, -⟩ := serNum_eq n
  refine ⟨?_, ?_, ?_⟩
  · rw [hs, List.isChain_cons, List.isChain_map]
    refine ⟨?_, ?_⟩
    · intro y hy
      cases bs with
      | nil => simp at hy
      | cons c cs =>
        simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy
        refine ⟨by simp, fun _ => ⟨_, _, rfl⟩, fun hb => ?_⟩
        cases (Sym.bit.inj hb).2
        exact absurd (h0 rfl) (by simp)
    · rw [List.isChain_iff_getElem]
      intro i hi
      exact ⟨by simp, fun _ => ⟨_, _, rfl⟩, by simp⟩
  · rw [hs]; simp [StartsClean]
  · intro a ha
    obtain ⟨st, v, rfl⟩ := mem_serNum (List.mem_of_getLast? ha)
    simp

theorem good_serBlock (b : Block) (hb : b.1 = .atm → b.2 ≠ []) : Good (serBlock b) := by
  obtain ⟨d, ns⟩ := b
  have hrest : Good (ns.flatMap serNum) := good_flatMap ns serNum fun n _ => good_serNum n
  obtain ⟨c, -, e⟩ := hrest
  refine ⟨?_, by simp [serBlock, StartsClean], ?_⟩
  · rw [serBlock, List.isChain_cons]
    refine ⟨?_, c⟩
    intro y hy
    cases ns with
    | nil => simp at hy
    | cons n ns =>
      obtain ⟨b0, bs, hs, -⟩ := serNum_eq n
      simp only [List.flatMap_cons, hs, List.cons_append, List.head?_cons, Option.mem_def,
        Option.some.injEq] at hy
      subst hy
      exact ⟨fun _ => ⟨_, rfl⟩, fun ⟨v, hv⟩ => by simp at hv, fun h => by simp at h⟩
  · intro a ha
    simp only [serBlock, List.getLast?_cons, Option.mem_def, Option.some.injEq] at ha
    cases h : (ns.flatMap serNum).getLast? with
    | none =>
      rw [h] at ha
      simp only [Option.getD_none] at ha
      subst ha
      intro hd
      cases hd
      have : ns = [] := by
        cases ns with
        | nil => rfl
        | cons n ns =>
          obtain ⟨b0, bs, hs, -⟩ := serNum_eq n
          simp [hs] at h
      exact hb rfl this
    | some c' =>
      rw [h] at ha
      simp only [Option.getD_some] at ha
      subst ha
      exact e _ h

theorem mem_serBlock {b : Block} {s : Sym} (h : s ∈ serBlock b) :
    s = .delim b.1 ∨ ∃ st v, s = .bit st v := by
  simp only [serBlock, List.mem_cons, List.mem_flatMap] at h
  rcases h with h | ⟨n, -, hn⟩
  · exact Or.inl h
  · exact Or.inr (mem_serNum hn)

/-- The blocks after the first one. -/
def restBlocks (x : Instance) : List Block :=
  x.query.body.map atomBlock ++ x.pos.flatMap (exampleBlocks Delim.pos) ++
    x.neg.flatMap (exampleBlocks Delim.neg)

theorem blocks_eq (x : Instance) : blocks x = (Delim.qry, x.query.head) :: restBlocks x := by
  simp [blocks, restBlocks]

theorem mem_restBlocks {x : Instance} {b : Block} (h : b ∈ restBlocks x) :
    (∃ α, b = atomBlock α) ∨ b.1 = .pos ∨ b.1 = .neg := by
  simp only [restBlocks, List.mem_append, List.mem_map, List.mem_flatMap, exampleBlocks,
    List.mem_cons] at h
  rcases h with (⟨α, -, rfl⟩ | ⟨e, -, rfl | ⟨α, -, rfl⟩⟩) | ⟨e, -, rfl | ⟨α, -, rfl⟩⟩
  · exact Or.inl ⟨α, rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl ⟨α, rfl⟩
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl ⟨α, rfl⟩

theorem good_serialize (x : Instance) : Good (serialize x) := by
  rw [serialize, blocks_eq]
  refine good_flatMap _ _ fun b hb => good_serBlock b ?_
  simp only [List.mem_cons] at hb
  rcases hb with rfl | hb
  · simp
  · rcases mem_restBlocks hb with ⟨α, rfl⟩ | h | h
    · simp [atomBlock]
    · simp [h]
    · simp [h]

theorem serialize_eq (x : Instance) :
    serialize x = .delim .qry :: (x.query.head.flatMap serNum ++
      (restBlocks x).flatMap serBlock) := by
  rw [serialize, blocks_eq, List.flatMap_cons, serBlock]
  rfl

theorem qry_not_mem_tail (x : Instance) :
    Sym.delim .qry ∉ x.query.head.flatMap serNum ++ (restBlocks x).flatMap serBlock := by
  simp only [List.mem_append, List.mem_flatMap, not_or, not_exists, not_and]
  refine ⟨fun n _ h => ?_, fun b hb h => ?_⟩
  · obtain ⟨st, v, h'⟩ := mem_serNum h
    cases h'
  · rcases mem_serBlock h with h' | ⟨st, v, h'⟩
    · rcases mem_restBlocks hb with ⟨α, rfl⟩ | h | h <;> simp_all [atomBlock]
    · cases h'

/-- The blocks of the query and of the positive examples. -/
def frontBlocks (x : Instance) : List Block :=
  ((Delim.qry, x.query.head) :: x.query.body.map atomBlock) ++
    x.pos.flatMap (exampleBlocks Delim.pos)

theorem serialize_split (x : Instance) :
    serialize x = (frontBlocks x).flatMap serBlock ++
      (x.neg.flatMap (exampleBlocks Delim.neg)).flatMap serBlock := by
  rw [serialize, blocks, frontBlocks, List.flatMap_append]

theorem neg_not_mem_front (x : Instance) :
    Sym.delim .neg ∉ (frontBlocks x).flatMap serBlock := by
  simp only [List.mem_flatMap, not_exists, not_and]
  intro b hb h
  rcases mem_serBlock h with h' | ⟨st, v, h'⟩
  · simp only [frontBlocks, List.mem_append, List.mem_cons, List.mem_map, List.mem_flatMap,
      exampleBlocks] at hb
    rcases hb with (rfl | ⟨α, -, rfl⟩) | ⟨e, -, rfl | ⟨α, -, rfl⟩⟩ <;>
      simp_all [atomBlock]
  · cases h'

theorem pos_not_mem_back (x : Instance) :
    Sym.delim .pos ∉ (x.neg.flatMap (exampleBlocks Delim.neg)).flatMap serBlock := by
  simp only [List.mem_flatMap, not_exists, not_and]
  intro b hb h
  rcases mem_serBlock h with h' | ⟨st, v, h'⟩
  · simp only [exampleBlocks, List.mem_cons, List.mem_map] at hb
    rcases hb with ⟨e, -, rfl | ⟨α, -, rfl⟩⟩ <;> simp_all [atomBlock]
  · cases h'

/-- The facts on the letters of a string that make its word structure well-formed. -/
structure WordFacts (w : List Sym) : Prop where
  pos0 : 0 < w.length
  first : ∀ h : 0 < w.length, w[0] = .delim .qry
  qry_eq : ∀ i (h : i < w.length), w[i] = .delim .qry → i = 0
  rel : ∀ i (h : i + 1 < w.length), Rel w[i] w[i + 1]
  atm_lt : ∀ i (h : i < w.length), w[i] = .delim .atm → i + 1 < w.length
  neg_pos : ∀ i j (hi : i < w.length) (hj : j < w.length), w[i] = .delim .neg →
    w[j] = .delim .pos → j < i

theorem wordFacts_serialize (x : Instance) : WordFacts (serialize x) := by
  have hg := good_serialize x
  generalize hw : serialize x = w at hg
  obtain ⟨A, B, hAB, hA, hB⟩ : ∃ A B, w = A ++ B ∧ Sym.delim .neg ∉ A ∧ Sym.delim .pos ∉ B :=
    ⟨_, _, hw ▸ serialize_split x, neg_not_mem_front x, pos_not_mem_back x⟩
  obtain ⟨t, ht, hq⟩ : ∃ t, w = .delim .qry :: t ∧ Sym.delim .qry ∉ t :=
    ⟨_, hw ▸ serialize_eq x, qry_not_mem_tail x⟩
  refine ⟨by simp [ht], fun _ => by simp [ht], ?_, ?_, ?_, ?_⟩
  · intro i h hi
    subst ht
    cases i with
    | zero => rfl
    | succ i =>
      exfalso
      simp only [List.getElem_cons_succ] at hi
      exact hq (hi ▸ List.getElem_mem _)
  · exact List.isChain_iff_getElem.mp hg.1
  · intro i h hi
    by_contra hc
    have hi' : i = w.length - 1 := by omega
    have hl : w.getLast? = some w[i] := by
      rw [List.getLast?_eq_getElem?]; simp [hi']
    exact hg.2.2 _ hl hi
  · intro i j hi hj h1 h2
    subst hAB
    have hiA : A.length ≤ i := by
      by_contra hc
      rw [List.getElem_append_left (by omega)] at h1
      exact hA (h1 ▸ List.getElem_mem _)
    have hjA : j < A.length := by
      by_contra hc
      rw [List.getElem_append_right (by omega)] at h2
      exact hB (h2 ▸ List.getElem_mem _)
    omega

end WordFacts

/-! ### Well-formed strings are serializations -/

section Converse

theorem ofBits_true_pos (l : List Bool) : 1 ≤ ofBits (true :: l) := by
  have : ∀ (l : List Bool) (a : ℕ), 1 ≤ a →
      1 ≤ l.foldl (fun a b => 2 * a + b.toNat) a := by
    intro l
    induction l with
    | nil => intro a h; exact h
    | cons c l ih => intro a h; exact ih (2 * a + c.toNat) (by omega)
  exact this l (2 * 0 + true.toNat) (by simp)

/-- A list of digits without leading zero is the binary expansion of the number it
writes. -/
theorem toBits_ofBits (b : Bool) (bs : List Bool) (h : b = false → bs = []) :
    toBits (ofBits (b :: bs)) = b :: bs := by
  induction bs using List.reverseRecOn with
  | nil => cases b <;> simp [ofBits, toBits_lt]
  | append_singleton bs c ih =>
    have hb : b = true := by
      cases b
      · exact absurd (h rfl) (by simp)
      · rfl
    subst hb
    have h1 := ofBits_true_pos bs
    have e1 : (2 * ofBits (true :: bs) + c.toNat) / 2 = ofBits (true :: bs) := by
      cases c <;> simp; omega
    have e2 : decide ((2 * ofBits (true :: bs) + c.toNat) % 2 = 1) = c := by
      cases c <;> simp
    rw [← List.cons_append, ofBits_append, toBits_ge _ (by cases c <;> simp <;> omega), e1, e2,
      ih (fun h => by cases h)]

theorem serNum_ofBits (b : Bool) (bs : List Bool) (h : b = false → bs = []) :
    serNum (ofBits (b :: bs)) = Sym.bit true b :: bs.map (Sym.bit false) := by
  rw [serNum, toBits_ofBits b bs h]

/-- The state of the right-to-left reading of a string: the digits of the number being
read, the numbers, atoms and examples read since the last delimiter of each kind. -/
structure RState where
  bits : List Bool
  nums : List ℕ
  atoms : List Atom
  pos : List DataExample
  neg : List DataExample

/-- One step of the right-to-left reading. -/
def rstep : Sym → RState → RState
  | .bit false v, s => { s with bits := v :: s.bits }
  | .bit true v, s => { s with bits := [], nums := ofBits (v :: s.bits) :: s.nums }
  | .delim .atm, s => { s with nums := [], atoms := ⟨s.nums.headD 0, s.nums.tail⟩ :: s.atoms }
  | .delim .pos, s => { s with nums := [], atoms := [], pos := ⟨s.atoms, s.nums⟩ :: s.pos }
  | .delim .neg, s => { s with nums := [], atoms := [], neg := ⟨s.atoms, s.nums⟩ :: s.neg }
  | .delim .qry, s => s

/-- The right-to-left reading of a string. -/
def run (r : List Sym) : RState := r.foldr rstep ⟨[], [], [], [], []⟩

/-- The blocks of the atoms and examples of a reading state. -/
def RState.blocks (s : RState) : List Block :=
  s.atoms.map atomBlock ++ s.pos.flatMap (exampleBlocks Delim.pos) ++
    s.neg.flatMap (exampleBlocks Delim.neg)

/-- The string a reading state stands for. -/
def RState.ser (s : RState) : List Sym :=
  s.bits.map (Sym.bit false) ++ (s.nums.flatMap serNum ++ s.blocks.flatMap serBlock)

/-- The local conditions at a letter `s` followed by the string `r`. -/
def Ok (s : Sym) (r : List Sym) : Prop :=
  (∀ b ∈ r.head?, Rel s b) ∧ (s = .delim .atm → r ≠ []) ∧
    (s = .delim .neg → Sym.delim .pos ∉ r) ∧ s ≠ .delim .qry

/-- The local conditions at every letter of a string. -/
def AllOk : List Sym → Prop
  | [] => True
  | s :: r => Ok s r ∧ AllOk r

theorem head_blocks (B : List Block) :
    ∀ b ∈ (B.flatMap serBlock).head?, ∃ d, b = .delim d := by
  cases B with
  | nil => simp
  | cons b B => simp [serBlock]

theorem bits_nil_of_rel {s : Sym} {st : RState} (hs : ∀ v, s ≠ .bit true v)
    (hst : ∀ c ∈ st.ser.head?, Rel s c) (hbit : ∀ st' v, s ≠ .bit st' v ∨ st' = true) :
    st.bits = [] := by
  cases hb : st.bits with
  | nil => rfl
  | cons c cs =>
    exfalso
    have hr := hst (.bit false c) (by simp [RState.ser, hb])
    obtain ⟨st', v, hv⟩ := hr.2.1 ⟨c, rfl⟩
    rcases hbit st' v with h | h
    · exact h hv
    · subst h; exact hs v hv

theorem ser_run : ∀ r : List Sym, AllOk r → (run r).ser = r
  | [], _ => by simp [run, RState.ser, RState.blocks]
  | s :: r, ⟨hs, hr⟩ => by
    have ih := ser_run r hr
    obtain ⟨hrel, hatm, hneg, hqry⟩ := hs
    change (rstep s (run r)).ser = s :: r
    generalize run r = st at ih ⊢
    subst ih
    have hdel : ∀ d, s = .delim d → st.bits = [] := by
      rintro d rfl
      exact bits_nil_of_rel (fun v h => by cases h) hrel (fun _ _ => Or.inl (by simp))
    match s with
    | .bit false v => simp [rstep, RState.ser]; rfl
    | .bit true v =>
      have hcan : v = false → st.bits = [] := by
        rintro rfl
        cases hb : st.bits with
        | nil => rfl
        | cons c cs =>
          exfalso
          exact (hrel (.bit false c) (by simp [RState.ser, hb])).2.2 rfl c rfl
      simp only [rstep, RState.ser, List.flatMap_cons, serNum_ofBits v st.bits hcan,
        List.map_nil, List.nil_append, List.cons_append, List.append_assoc]
      rfl
    | .delim .atm =>
      have hb := hdel _ rfl
      have hn : st.nums ≠ [] := by
        intro hn
        have hne := hatm rfl
        obtain ⟨c, l', hc⟩ := List.ne_nil_iff_exists_cons.mp hne
        obtain ⟨d, hd⟩ := head_blocks st.blocks c
          (by simp [RState.ser, hb, hn] at hc; simp [hc])
        obtain ⟨v, hv⟩ := (hrel c (by simp [hc])).1 rfl
        rw [hd] at hv; cases hv
      obtain ⟨n, ns, hns⟩ := List.ne_nil_iff_exists_cons.mp hn
      simp [rstep, RState.ser, RState.blocks, hb, hns, atomBlock, serBlock]
    | .delim .pos =>
      have hb := hdel _ rfl
      simp [rstep, RState.ser, RState.blocks, hb, exampleBlocks, serBlock]
    | .delim .neg =>
      have hb := hdel _ rfl
      have hp : st.pos = [] := by
        cases hp : st.pos with
        | nil => rfl
        | cons e es =>
          exfalso
          apply hneg rfl
          simp [RState.ser, RState.blocks, hp, exampleBlocks, serBlock]
      simp [rstep, RState.ser, RState.blocks, hb, hp, exampleBlocks, serBlock]
    | .delim .qry => exact absurd rfl hqry

theorem allOk_of_index (r : List Sym)
    (h : ∀ i (hi : i < r.length), Ok r[i] (r.drop (i + 1))) : AllOk r := by
  induction r with
  | nil => trivial
  | cons s r ih =>
    exact ⟨h 0 (by simp), ih fun i hi => h (i + 1) (by simp; omega)⟩

/-- **A string with the word facts is a serialization.** -/
theorem exists_serialize (w : List Sym) (hw : WordFacts w) : ∃ x, serialize x = w := by
  obtain ⟨t, rfl⟩ : ∃ t, w = .delim .qry :: t := by
    cases w with
    | nil => exact absurd hw.pos0 (by simp)
    | cons s t => exact ⟨t, by rw [← hw.first (by simp)]; rfl⟩
  have hok : AllOk t := by
    apply allOk_of_index
    intro i hi
    have hi' : i + 1 < (Sym.delim .qry :: t).length := by simpa using hi
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro b hb
      rw [List.head?_drop] at hb
      obtain ⟨hb1, rfl⟩ := List.getElem?_eq_some_iff.mp hb
      have := hw.rel (i + 1) (by simpa using hb1)
      simpa using this
    · intro ha
      have := hw.atm_lt (i + 1) hi' (by simpa using ha)
      simp at this
      simp; omega
    · intro hn hp
      obtain ⟨j, hj, hjp⟩ := List.getElem_of_mem hp
      rw [List.getElem_drop] at hjp
      have := hw.neg_pos (i + 1) (i + 1 + j + 1) hi' (by simp at hj ⊢; omega) (by simpa using hn)
        (by simpa using hjp)
      omega
    · intro hq
      have := hw.qry_eq (i + 1) hi' (by simpa using hq)
      omega
  have hser := ser_run t hok
  have hb : (run t).bits = [] := by
    refine bits_nil_of_rel (s := .delim .qry) (fun v h => by cases h) ?_
      (fun _ _ => Or.inl (by simp))
    intro c hc
    rw [hser] at hc
    have := hw.rel 0 (by
      cases t with
      | nil => simp at hc
      | cons _ _ => simp)
    cases t with
    | nil => simp at hc
    | cons a t => simp at hc; subst hc; simpa using this
  refine ⟨⟨⟨(run t).nums, (run t).atoms⟩, (run t).pos, (run t).neg⟩, ?_⟩
  rw [serialize_eq]
  congr 1
  conv_rhs => rw [← hser]
  simp [RState.ser, RState.blocks, restBlocks, hb]

end Converse

/-! ### Encodings satisfy the well-formedness sentence -/

section Realize

theorem flag_qry (s : Sym) : s.flag cwQry = true ↔ s = .delim .qry := by
  rcases s with (_ | _ | _ | _) | ⟨_ | _, _ | _⟩ <;> simp [Sym.flag]

theorem flag_atm (s : Sym) : s.flag cwAtm = true ↔ s = .delim .atm := by
  rcases s with (_ | _ | _ | _) | ⟨_ | _, _ | _⟩ <;> simp [Sym.flag]

theorem flag_pos (s : Sym) : s.flag cwPos = true ↔ s = .delim .pos := by
  rcases s with (_ | _ | _ | _) | ⟨_ | _, _ | _⟩ <;> simp [Sym.flag]

theorem flag_neg (s : Sym) : s.flag cwNeg = true ↔ s = .delim .neg := by
  rcases s with (_ | _ | _ | _) | ⟨_ | _, _ | _⟩ <;> simp [Sym.flag]

theorem flag_start (s : Sym) : s.flag cwStart = true ↔ ∃ v, s = .bit true v := by
  rcases s with (_ | _ | _ | _) | ⟨_ | _, _ | _⟩ <;> simp [Sym.flag]

theorem flag_one (s : Sym) : s.flag cwOne = true ↔ ∃ st, s = .bit st true := by
  rcases s with (_ | _ | _ | _) | ⟨_ | _, _ | _⟩ <;> simp [Sym.flag]

/-- The word structure of a string. -/
def wordPres (w : List Sym) : FinPresentation L := ⟨w.length, wordRel w⟩

variable {w : List Sym}

theorem word_lt (a b : Fin (wordPres w).card) :
    RelMap cwLt ![a, b] ↔ a < b := by
  rw [FinPresentation.relMap_iff]
  exact decide_eq_true_iff

theorem word_un (R : L.Relations 1) (a : Fin (wordPres w).card) :
    RelMap R ![a] ↔ (w[a.val]'a.2).flag R = true := by
  rw [FinPresentation.relMap_iff]
  exact Iff.of_eq (congrArg (· = true) (wordRel_unary w R a))

theorem fin_succ {n : ℕ} (a b : Fin n) :
    (a < b ∧ ∀ i : Fin 1 → Fin n, ¬ (a < i 0 ∧ i 0 < b)) ↔ b.val = a.val + 1 := by
  constructor
  · rintro ⟨hab, h⟩
    by_contra hc
    exact h (fun _ => ⟨a.val + 1, by omega⟩) ⟨by rw [Fin.lt_def]; simp, by
      rw [Fin.lt_def] at hab ⊢; simp; omega⟩
  · intro h
    refine ⟨by rw [Fin.lt_def]; omega, fun i hi => ?_⟩
    rw [Fin.lt_def, Fin.lt_def] at hi
    omega

/-- Unfolds the realization of a conjunct of `wfSentence` on a word structure. -/
macro "wf_simp" : tactic => `(tactic| simp only [wfOrder, wfQuery, wfLetters, wfAtoms,
  wfDigits, wfLeading, wfExamples, bitF, succF, Sentence.Realize, Formula.realize_iAlls,
  Formula.realize_iExs, Formula.realize_imp, Formula.realize_inf, Formula.realize_sup,
  Formula.realize_iff, Formula.realize_not, Formula.realize_rel₁, Formula.realize_rel₂,
  Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl, word_lt, word_un,
  flag_qry, flag_atm, flag_pos, flag_neg, flag_start, flag_one, fin_succ])

theorem realize_wfOrder : Fin (wordPres w).card ⊨ wfOrder := by
  wf_simp
  exact ⟨fun i => lt_irrefl _, fun i h => h.1.trans h.2, fun i => lt_trichotomy _ _⟩

theorem realize_wfQuery (hw : WordFacts w) : Fin (wordPres w).card ⊨ wfQuery := by
  wf_simp
  refine ⟨⟨fun _ => ⟨0, hw.pos0⟩, hw.first _⟩, fun i => ?_⟩
  generalize i 0 = a
  obtain ⟨k, hk⟩ := a
  constructor
  · intro h j hj
    have := hw.qry_eq k hk h
    rw [Fin.lt_def] at hj
    simp at hj
    omega
  · intro h
    have hk0 : k = 0 := by
      by_contra hc
      exact h (fun _ => ⟨0, hw.pos0⟩) (by rw [Fin.lt_def]; simp; omega)
    subst hk0
    exact hw.first _

theorem realize_wfLetters : Fin (wordPres w).card ⊨ wfLetters := by
  wf_simp
  intro i
  generalize i 0 = a
  obtain ⟨k, hk⟩ := a
  generalize w[k] = s
  rcases s with (_ | _ | _ | _) | ⟨_ | _, _ | _⟩ <;> simp

theorem realize_wfAtoms (hw : WordFacts w) : Fin (wordPres w).card ⊨ wfAtoms := by
  wf_simp
  intro i
  generalize i 0 = a
  obtain ⟨k, hk⟩ := a
  intro h
  have hk1 := hw.atm_lt k hk h
  exact ⟨fun _ => ⟨k + 1, hk1⟩, rfl, (hw.rel k hk1).1 h⟩

theorem realize_wfDigits (hw : WordFacts w) : Fin (wordPres w).card ⊨ wfDigits := by
  wf_simp
  intro i
  generalize i 0 = a
  obtain ⟨k, hk⟩ := a
  rintro ⟨hb, hs⟩
  have hc : ∃ v, w[k] = .bit false v := by
    revert hb hs
    generalize w[k] = s
    rcases s with (_ | _ | _ | _) | ⟨_ | _, _ | _⟩ <;> simp
  cases k with
  | zero => obtain ⟨v, hv⟩ := hc; cases hv.symm.trans (hw.first _)
  | succ m =>
    obtain ⟨st, v, hv⟩ := (hw.rel m hk).2.1 hc
    have hm : m < w.length := Nat.lt_of_succ_lt hk
    have hbit : ¬ w[m] = .delim .qry ∧ ¬ w[m] = .delim .atm ∧ ¬ w[m] = .delim .pos ∧
        ¬ w[m] = .delim .neg := by
      rw [hv]; simp
    exact ⟨fun _ => ⟨m, by omega⟩, rfl, hbit⟩

theorem realize_wfLeading (hw : WordFacts w) : Fin (wordPres w).card ⊨ wfLeading := by
  wf_simp
  intro i
  generalize i 0 = a
  generalize i 1 = b
  obtain ⟨k, hk⟩ := a
  obtain ⟨m, hm⟩ := b
  rintro ⟨hsucc, ⟨v, hv⟩, hone⟩ ⟨hb, hs⟩
  simp only at hsucc
  subst hsucc
  have hv0 : v = false := by
    cases v
    · rfl
    · exact absurd ⟨true, hv⟩ hone
  subst hv0
  have hc : ∃ v, w[k + 1] = .bit false v := by
    revert hb hs
    generalize w[k + 1] = s
    rcases s with (_ | _ | _ | _) | ⟨_ | _, _ | _⟩ <;> simp
  obtain ⟨v', hv'⟩ := hc
  exact (hw.rel k hm).2.2 hv v' hv'

theorem realize_wfExamples (hw : WordFacts w) : Fin (wordPres w).card ⊨ wfExamples := by
  wf_simp
  intro i
  generalize i 0 = a
  generalize i 1 = b
  obtain ⟨k, hk⟩ := a
  obtain ⟨m, hm⟩ := b
  rintro ⟨h1, h2⟩ h
  rw [Fin.lt_def] at h
  have := hw.neg_pos k m hk hm h1 h2
  simp at h
  omega

theorem realize_wfSentence (hw : WordFacts w) : Fin (wordPres w).card ⊨ wfSentence := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf]
  exact ⟨⟨⟨⟨⟨⟨realize_wfOrder, realize_wfQuery hw⟩, realize_wfLetters⟩, realize_wfAtoms hw⟩,
    realize_wfDigits hw⟩, realize_wfLeading hw⟩, realize_wfExamples hw⟩

end Realize

/-! ### Well-formed structures are encodings -/

section WFConverse

variable (S : FinPresentation L)

/-- The conditions of `wfSentence` on a presented structure, unfolded. -/
structure WFFacts : Prop where
  irrefl : ∀ a, ¬ S.relBool cwLt ![a, a] = true
  trans : ∀ a b c, S.relBool cwLt ![a, b] = true → S.relBool cwLt ![b, c] = true →
    S.relBool cwLt ![a, c] = true
  total : ∀ a b, S.relBool cwLt ![a, b] = true ∨ a = b ∨ S.relBool cwLt ![b, a] = true
  qry_ex : ∃ a, S.relBool cwQry ![a] = true
  qry_min : ∀ a, S.relBool cwQry ![a] = true ↔ ∀ b, ¬ S.relBool cwLt ![b, a] = true
  letters : ∀ a, (S.relBool cwAtm ![a] = true → ¬ S.relBool cwQry ![a] = true) ∧
    (S.relBool cwPos ![a] = true → ¬ S.relBool cwQry ![a] = true ∧
      ¬ S.relBool cwAtm ![a] = true) ∧
    (S.relBool cwNeg ![a] = true → ¬ S.relBool cwQry ![a] = true ∧
      ¬ S.relBool cwAtm ![a] = true ∧ ¬ S.relBool cwPos ![a] = true) ∧
    (S.relBool cwStart ![a] = true → ¬ S.relBool cwQry ![a] = true ∧
      ¬ S.relBool cwAtm ![a] = true ∧ ¬ S.relBool cwPos ![a] = true ∧
      ¬ S.relBool cwNeg ![a] = true) ∧
    (S.relBool cwOne ![a] = true → ¬ S.relBool cwQry ![a] = true ∧
      ¬ S.relBool cwAtm ![a] = true ∧ ¬ S.relBool cwPos ![a] = true ∧
      ¬ S.relBool cwNeg ![a] = true)
  atoms : ∀ a, S.relBool cwAtm ![a] = true → ∃ b, (S.relBool cwLt ![a, b] = true ∧
    ∀ c, ¬ (S.relBool cwLt ![a, c] = true ∧ S.relBool cwLt ![c, b] = true)) ∧
    S.relBool cwStart ![b] = true
  digits : ∀ b, (¬ S.relBool cwQry ![b] = true ∧ ¬ S.relBool cwAtm ![b] = true ∧
    ¬ S.relBool cwPos ![b] = true ∧ ¬ S.relBool cwNeg ![b] = true) ∧
    ¬ S.relBool cwStart ![b] = true → ∃ a, (S.relBool cwLt ![a, b] = true ∧
    ∀ c, ¬ (S.relBool cwLt ![a, c] = true ∧ S.relBool cwLt ![c, b] = true)) ∧
    (¬ S.relBool cwQry ![a] = true ∧ ¬ S.relBool cwAtm ![a] = true ∧
      ¬ S.relBool cwPos ![a] = true ∧ ¬ S.relBool cwNeg ![a] = true)
  leading : ∀ a b, (S.relBool cwLt ![a, b] = true ∧
    ∀ c, ¬ (S.relBool cwLt ![a, c] = true ∧ S.relBool cwLt ![c, b] = true)) →
    S.relBool cwStart ![a] = true → ¬ S.relBool cwOne ![a] = true →
    ¬ ((¬ S.relBool cwQry ![b] = true ∧ ¬ S.relBool cwAtm ![b] = true ∧
      ¬ S.relBool cwPos ![b] = true ∧ ¬ S.relBool cwNeg ![b] = true) ∧
      ¬ S.relBool cwStart ![b] = true)
  examples : ∀ a b, S.relBool cwNeg ![a] = true → S.relBool cwPos ![b] = true →
    ¬ S.relBool cwLt ![a, b] = true

/-- Unfolds the realization of a conjunct of `wfSentence` on a presented structure. -/
macro "wf_simp'" : tactic => `(tactic| simp only [wfOrder, wfQuery, wfLetters, wfAtoms,
  wfDigits, wfLeading, wfExamples, bitF, succF, Sentence.Realize, Formula.realize_iAlls,
  Formula.realize_iExs, Formula.realize_imp, Formula.realize_inf, Formula.realize_sup,
  Formula.realize_iff, Formula.realize_not, Formula.realize_rel₁, Formula.realize_rel₂,
  Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
  FinPresentation.relMap_iff] at *)

theorem wfFacts_of_realize (h : Fin S.card ⊨ wfSentence) : WFFacts S := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf] at h
  obtain ⟨⟨⟨⟨⟨⟨hO, hQ⟩, hL⟩, hA⟩, hD⟩, hLd⟩, hE⟩ := h
  have hO' : Fin S.card ⊨ wfOrder := hO
  have hQ' : Fin S.card ⊨ wfQuery := hQ
  have hL' : Fin S.card ⊨ wfLetters := hL
  have hA' : Fin S.card ⊨ wfAtoms := hA
  have hD' : Fin S.card ⊨ wfDigits := hD
  have hLd' : Fin S.card ⊨ wfLeading := hLd
  have hE' : Fin S.card ⊨ wfExamples := hE
  clear hO hQ hL hA hD hLd hE
  wf_simp'
  obtain ⟨o1, o2, o3⟩ := hO'
  obtain ⟨⟨q0, hq0⟩, q1⟩ := hQ'
  refine ⟨fun a => o1 ![a], fun a b c h1 h2 => o2 ![a, b, c] ⟨h1, h2⟩, fun a b => o3 ![a, b],
    ⟨q0 0, hq0⟩, fun a => ⟨fun h b hb => (q1 ![a]).mp h ![b] hb,
      fun h => (q1 ![a]).mpr fun j => h (j 0)⟩, fun a => hL' ![a], fun a ha => ?_,
    fun b hb => ?_, fun a b h1 h2 h3 => hLd' ![a, b] ⟨⟨h1.1, fun j => h1.2 (j 0)⟩, h2, h3⟩,
    fun a b h1 h2 => hE' ![a, b] ⟨h1, h2⟩⟩
  · obtain ⟨j, ⟨h1, h2⟩, h3⟩ := hA' ![a] ha
    exact ⟨j 0, ⟨h1, fun c => h2 ![c]⟩, h3⟩
  · obtain ⟨j, ⟨h1, h2⟩, h3⟩ := hD' ![b] hb
    exact ⟨j 0, ⟨h1, fun c => h2 ![c]⟩, h3⟩

variable {S}

theorem rank_lt_rank (hf : WFFacts S) {a b : Fin S.card} (h : S.relBool cwLt ![a, b] = true) :
    rank S a < rank S b := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_of_subset (fun c hc => ?_) |>.mpr ⟨a, ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact hf.trans _ _ _ hc h
  · simpa using h
  · simpa using hf.irrefl a

theorem rank_lt_card (hf : WFFacts S) (a : Fin S.card) : rank S a < S.card := by
  have : rank S a < (Finset.univ : Finset (Fin S.card)).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset (Finset.subset_univ _) |>.mpr ⟨a, by simp, ?_⟩
    simpa using hf.irrefl a
  simpa using this

theorem lt_iff_rank (hf : WFFacts S) (a b : Fin S.card) :
    S.relBool cwLt ![a, b] = true ↔ rank S a < rank S b := by
  refine ⟨rank_lt_rank hf, fun h => ?_⟩
  rcases hf.total a b with h' | rfl | h'
  · exact h'
  · omega
  · have := rank_lt_rank hf h'; omega

theorem rank_injective (hf : WFFacts S) : Function.Injective (rank S) := by
  intro a b h
  rcases hf.total a b with h' | h' | h'
  · have := rank_lt_rank hf h'; omega
  · exact h'
  · have := rank_lt_rank hf h'; omega

theorem rank_surj (hf : WFFacts S) (k : ℕ) (hk : k < S.card) : ∃ a, rank S a = k := by
  let g : Fin S.card → Fin S.card := fun a => ⟨rank S a, rank_lt_card hf a⟩
  have hg : Function.Injective g := fun a b h => rank_injective hf (congrArg Fin.val h)
  obtain ⟨a, ha⟩ := (Finite.injective_iff_surjective.mp hg) ⟨k, hk⟩
  exact ⟨a, congrArg Fin.val ha⟩

theorem succ_iff_rank (hf : WFFacts S) (a b : Fin S.card) :
    (S.relBool cwLt ![a, b] = true ∧
      ∀ c, ¬ (S.relBool cwLt ![a, c] = true ∧ S.relBool cwLt ![c, b] = true)) ↔
    rank S b = rank S a + 1 := by
  simp only [lt_iff_rank hf]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hc
    obtain ⟨c, hc'⟩ := rank_surj hf (rank S a + 1) (by have := rank_lt_card hf b; omega)
    exact h2 c ⟨by omega, by omega⟩
  · intro h
    exact ⟨by omega, fun c hc => by omega⟩

theorem ofFlags_flags : ∀ q a p n s o : Bool, (a = true → q = false) →
    (p = true → q = false ∧ a = false) → (n = true → q = false ∧ a = false ∧ p = false) →
    (s = true → q = false ∧ a = false ∧ p = false ∧ n = false) →
    (o = true → q = false ∧ a = false ∧ p = false ∧ n = false) →
    (ofFlags q a p n s o).flag cwQry = q ∧ (ofFlags q a p n s o).flag cwAtm = a ∧
    (ofFlags q a p n s o).flag cwPos = p ∧ (ofFlags q a p n s o).flag cwNeg = n ∧
    (ofFlags q a p n s o).flag cwStart = s ∧ (ofFlags q a p n s o).flag cwOne = o := by
  intro q a p n s o
  cases q <;> cases a <;> cases p <;> cases n <;> cases s <;> cases o <;> simp [ofFlags, Sym.flag]

theorem flag_symAt (hf : WFFacts S) (a : Fin S.card) (R : L.Relations 1) :
    S.relBool R ![a] = (symAt S a).flag R := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf.letters a
  have := ofFlags_flags (S.relBool cwQry ![a]) (S.relBool cwAtm ![a]) (S.relBool cwPos ![a])
    (S.relBool cwNeg ![a]) (S.relBool cwStart ![a]) (S.relBool cwOne ![a])
    (by simpa using h1) (by simpa using h2) (by simpa using h3) (by simpa using h4)
    (by simpa using h5)
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := this
  cases R with
  | qry => exact e1.symm
  | atm => exact e2.symm
  | pos => exact e3.symm
  | neg => exact e4.symm
  | start => exact e5.symm
  | one => exact e6.symm

theorem length_wordOf : (wordOf S).length = S.card := by simp [wordOf]

theorem wordOf_rank (hf : WFFacts S) (a : Fin S.card) (h : rank S a < (wordOf S).length) :
    (wordOf S)[rank S a] = symAt S a := by
  simp only [wordOf, List.getElem_ofFn]
  split
  · next i hi =>
    have hp := List.find?_some hi
    simp only [beq_iff_eq] at hp
    rw [rank_injective hf hp]
  · next hi =>
    exact absurd (by simp) (List.find?_eq_none.mp hi a (List.mem_finRange _))

/-- The letters of the string of a well-formed structure satisfy the word facts. -/
theorem wordFacts_wordOf (hf : WFFacts S) : WordFacts (wordOf S) := by
  have hlen := length_wordOf (S := S)
  have elt : ∀ k (hk : k < (wordOf S).length), ∃ a, rank S a = k ∧
      (wordOf S)[k] = symAt S a := by
    intro k hk
    obtain ⟨a, ha⟩ := rank_surj hf k (hlen ▸ hk)
    subst ha
    exact ⟨a, rfl, wordOf_rank hf a hk⟩
  have fl : ∀ a (R : L.Relations 1), S.relBool R ![a] = true ↔ (symAt S a).flag R = true :=
    fun a R => by rw [flag_symAt hf]
  have minimal : ∀ a, S.relBool cwQry ![a] = true → rank S a = 0 := by
    intro a ha
    by_contra hc
    obtain ⟨b, hb⟩ := rank_surj hf 0 (by have := rank_lt_card hf a; omega)
    exact (hf.qry_min a).mp ha b ((lt_iff_rank hf b a).mpr (by omega))
  have isBit : ∀ a, (¬ S.relBool cwQry ![a] = true ∧ ¬ S.relBool cwAtm ![a] = true ∧
      ¬ S.relBool cwPos ![a] = true ∧ ¬ S.relBool cwNeg ![a] = true) →
      ∃ st v, symAt S a = .bit st v := by
    intro a ⟨h1, h2, h3, h4⟩
    simp only [symAt, ofFlags]
    simp only [Bool.not_eq_true] at h1 h2 h3 h4
    simp [h1, h2, h3, h4]
  have bitOf : ∀ a st v, symAt S a = .bit st v → (¬ S.relBool cwQry ![a] = true ∧
      ¬ S.relBool cwAtm ![a] = true ∧ ¬ S.relBool cwPos ![a] = true ∧
      ¬ S.relBool cwNeg ![a] = true) ∧ (S.relBool cwStart ![a] = true ↔ st = true) ∧
      (S.relBool cwOne ![a] = true ↔ v = true) := by
    intro a st v h
    simp only [fl, h]
    simp [Sym.flag]
  obtain ⟨q0, hq0⟩ := hf.qry_ex
  have hpos : 0 < (wordOf S).length := by
    rw [hlen]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) q0.2
  refine ⟨hpos, fun h => ?_, fun k hk hq => ?_, fun k hk => ?_, fun k hk ha => ?_,
    fun i j hi hj hn hp => ?_⟩
  · obtain ⟨a, ha, hw⟩ := elt 0 h
    rw [hw]
    have hq : S.relBool cwQry ![a] = true :=
      (hf.qry_min a).mpr fun b hb => by have := (lt_iff_rank hf b a).mp hb; omega
    simp [symAt, ofFlags, hq]
  · obtain ⟨a, rfl, hw⟩ := elt k hk
    rw [hw] at hq
    exact minimal a ((fl a cwQry).mpr (by rw [hq]; rfl))
  · obtain ⟨a, ha, hwa⟩ := elt k (by omega)
    obtain ⟨b, hb, hwb⟩ := elt (k + 1) hk
    have hsucc := (succ_iff_rank hf a b).mpr (by omega)
    rw [hwa, hwb]
    refine ⟨fun hat => ?_, fun ⟨v, hv⟩ => ?_, fun hat v hv => ?_⟩
    · obtain ⟨b', hs', hst⟩ := hf.atoms a ((fl a cwAtm).mpr (by rw [hat]; rfl))
      have : b' = b := rank_injective hf (by rw [(succ_iff_rank hf a b').mp hs']; omega)
      subst this
      exact (flag_start _).mp ((fl _ _).mp hst)
    · obtain ⟨hbit, hst, -⟩ := bitOf b false v hv
      obtain ⟨a', hs', hbit'⟩ := hf.digits b ⟨hbit, by simpa using hst⟩
      have : a' = a := rank_injective hf (by have := (succ_iff_rank hf a' b).mp hs'; omega)
      subst this
      exact isBit _ hbit'
    · obtain ⟨-, hst, hone⟩ := bitOf a true false hat
      obtain ⟨hbit, hst', -⟩ := bitOf b false v hv
      exact hf.leading a b hsucc (hst.mpr rfl) (by simpa using hone)
        ⟨hbit, by simpa using hst'⟩
  · obtain ⟨a, rfl, hw⟩ := elt k hk
    rw [hw] at ha
    obtain ⟨b, hs, -⟩ := hf.atoms a ((fl a cwAtm).mpr (by rw [ha]; rfl))
    have := (succ_iff_rank hf a b).mp hs
    have := rank_lt_card hf b
    omega
  · obtain ⟨a, rfl, hwa⟩ := elt i hi
    obtain ⟨b, rfl, hwb⟩ := elt j hj
    rw [hwa] at hn
    rw [hwb] at hp
    have h1 := hf.examples a b ((fl a cwNeg).mpr (by rw [hn]; rfl))
      ((fl b cwPos).mpr (by rw [hp]; rfl))
    rw [lt_iff_rank hf] at h1
    have hne : rank S a ≠ rank S b := fun h => by
      rw [rank_injective hf h, hp] at hn; cases hn
    omega

/-- **A well-formed presented structure passes the check** against the annotated CQ
parsed from its string. -/
theorem check_of_wellFormed (h : wellFormed (Fin S.card)) :
    check S (parse (wordOf S)) = true := by
  have hf := wfFacts_of_realize S h
  obtain ⟨x, hx⟩ := exists_serialize _ (wordFacts_wordOf hf)
  have hser : serialize (parse (wordOf S)) = wordOf S := by rw [← hx, parse_serialize]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, hser, length_wordOf]
  refine ⟨⟨⟨⟨trivial, rank_lt_card hf⟩, fun i j h => rank_injective hf h⟩, fun i j => ?_⟩,
    fun i R _ => ?_⟩
  · rw [Bool.eq_iff_iff, lt_iff_rank hf, decide_eq_true_iff]
  · rw [List.getD_eq_getElem _ _ (by rw [length_wordOf]; exact rank_lt_card hf i),
      wordOf_rank hf, flag_symAt hf]

end WFConverse

/-! ### Faithfulness and decoding -/

/-- Encodings are well-formed. -/
theorem wellFormed_encoding (x : Instance) : wellFormed (encoding.Univ x) := by
  rw [wellFormed, DecisionProblem.ofSentence_holds]
  have h : Fin (wordPres (serialize x)).card ⊨ wfSentence :=
    realize_wfSentence (wordFacts_serialize x)
  exact (StrongHomClass.realize_sentence (presIso x) wfSentence).mp h

/-- **Faithfulness**: an annotated CQ is a yes-instance exactly when its encoding is a
well-formed yes-instance of `problem`. -/
theorem faithful : encoding.Faithful IsYes (wellFormed ⊓ problem) := by
  intro x
  constructor
  · intro h
    exact ⟨wellFormed_encoding x, x, h, ⟨Language.Equiv.refl L _⟩⟩
  · rintro ⟨-, y, hy, ⟨f⟩⟩
    rwa [eq_of_iso f]

/-- **Well-formedness defines the encodings**: a finite nonempty structure is well-formed
exactly when it is isomorphic to the encoding of an annotated CQ. -/
theorem wellFormed_iff (A : Type) [L.Structure A] [Finite A] [Nonempty A] :
    wellFormed A ↔ ∃ x, Nonempty (A ≃[L] encoding.Univ x) := by
  constructor
  · intro h
    have : Fintype A := Fintype.ofFinite A
    let g := FinPresentation.equivOfStructure (L := L) A
    have hW : wellFormed (Fin (FinPresentation.ofStructure (L := L) A).card) :=
      (wellFormed.iso_invariant g).mp h
    obtain ⟨f⟩ := iso_of_check _ _ (check_of_wellFormed hW)
    exact ⟨_, ⟨f.comp g⟩⟩
  · rintro ⟨x, ⟨f⟩⟩
    exact (wellFormed.iso_invariant f).mpr (wellFormed_encoding x)

/-- **The decoding** of presented structures into annotated CQs: `decode` reads the
string of the structure, parses it, and returns the result when the structure is its
encoding, which is the case for every well-formed structure, and `none` otherwise. -/
def decoding : Decoding L wellFormed IsYes problem where
  dec := decode
  sound S i hi := by
    unfold decode at hi
    split at hi
    · next hc =>
      obtain rfl : parse (wordOf S) = i := Option.some.inj hi
      obtain ⟨g⟩ := iso_of_check S _ hc
      constructor
      · intro h
        exact ⟨_, h, ⟨g⟩⟩
      · rintro ⟨y, hy, ⟨f⟩⟩
        rwa [eq_of_iso (f.comp g.symm)]
    · cases hi
  total S _ hW := by
    unfold decode
    rw [check_of_wellFormed hW]
    rfl

end Spec

open DescriptiveComplexity in
/-- **Corollary 4.15 (1)**: `⪯^cod`-specialization-existence is EXPTIME-complete. -/
def MainStatement : Prop := DescriptiveComplexity.EXPTIME.Complete (Spec.wellFormed ⊓ Spec.problem)
