import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Exponential.Classes
import DescriptiveComplexity.Syntax

/-!
# Non-redundancy of (U)CRPQs as a problem on finite structures

An instance (a UCRPQ, `Problem.Instance`) is written as a word over the finite
alphabet `Spec.Sym`, and this word is presented as a finite *word structure*:
its universe is the set of positions, the binary relation `lt` is the order of
positions, and one unary relation per letter marks the positions carrying that
letter. Every natural number of the instance (variable, state, letter of an
automaton) is written in binary, most significant bit first, on as many
positions as `Problem.bits` counts for it, so the word has the length of the
instance up to a constant factor.

See `Spec.NOTES.md` for the description of the encoding and of its choices.
-/

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-! ## The alphabet -/

/-- The role of a number in an instance: an output variable (`out`), the
source and target variables of an atom (`src`, `tgt`), an initial or final
state of the automaton of an atom (`init`, `fin`), and the three components
`(p, a, q)` of one of its transitions (`tsrc`, `tlab`, `tdst`). -/
inductive Kind where
  | out | src | tgt | init | fin | tsrc | tlab | tdst
  deriving DecidableEq, Repr

/-- The letters of the words encoding instances.
* `start` is the first letter of every word;
* `disj` opens a disjunct (a CRPQ);
* `num k first b` is a binary digit `b` of a number of role `k`; `first`
  marks the most significant digit, which also marks the beginning of the
  number. -/
inductive Sym where
  | start
  | disj
  | num (k : Kind) (first : Bool) (b : Bool)
  deriving DecidableEq, Repr

/-- All roles. -/
def allKinds : List Kind := [.out, .src, .tgt, .init, .fin, .tsrc, .tlab, .tdst]

theorem mem_allKinds (k : Kind) : k ∈ allKinds := by cases k <;> decide

instance : Fintype Kind := Fintype.ofList allKinds mem_allKinds

/-- All letters. -/
def allSyms : List Sym :=
  [Sym.start, Sym.disj] ++ allKinds.flatMap fun k =>
    [Sym.num k true false, Sym.num k true true, Sym.num k false false, Sym.num k false true]

theorem mem_allSyms (s : Sym) : s ∈ allSyms := by
  rcases s with _ | _ | ⟨k, f, b⟩
  · decide
  · decide
  · cases k <;> cases f <;> cases b <;> decide

instance : Fintype Sym := Fintype.ofList allSyms mem_allSyms

/-! ## The vocabulary -/

/-- The relation symbols, by arity: the order `lt` of positions, and one unary
symbol per letter. -/
inductive Rel : ℕ → Type where
  | lt : Rel 2
  | sym : Sym → Rel 1
  deriving DecidableEq

/-- The vocabulary of word structures over `Sym`. -/
def Lang : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

instance : Lang.IsRelational := fun _ => ⟨fun f => f.elim⟩

/-- The vocabulary, for each value of the fixed part (it does not depend on
it). -/
abbrev L (_ : Problem.Param) : FirstOrder.Language.{0, 0} := Lang

instance (q : Problem.Param) : (L q).IsRelational := inferInstanceAs Lang.IsRelational

/-- The order symbol. -/
abbrev ltR : Lang.Relations 2 := Rel.lt

/-- The symbol of a letter. -/
abbrev symR (s : Sym) : Lang.Relations 1 := Rel.sym s

section Shorthands

variable {A : Type} [Lang.Structure A]

/-- `LT x y`: position `x` comes before position `y`. -/
def LT (x y : A) : Prop := RelMap ltR ![x, y]

/-- `IsSym s x`: position `x` carries the letter `s`. -/
def IsSym (s : Sym) (x : A) : Prop := RelMap (symR s) ![x]

end Shorthands

/-! ## Writing an instance as a word -/

/-- The binary digits of a number, most significant first; `[false]` for `0`.
A number `n > 0` has `Nat.size n` digits, digit `i` (from the least significant
one) being `Nat.testBit n i`. -/
def msb (n : ℕ) : List Bool :=
  if n = 0 then [false] else ((List.range (Nat.size n)).map fun i => n.testBit i).reverse

/-- A number of role `k`, written in binary: its most significant digit is
marked `first`. -/
def serNum (k : Kind) (n : ℕ) : List Sym :=
  match msb n with
  | [] => []
  | b :: rest => Sym.num k true b :: rest.map (Sym.num k false)

/-- The tokens of an instance: the start, the opening of a disjunct, and the
numbers with their roles. -/
inductive Tok where
  | start
  | disj
  | num (k : Kind) (v : ℕ)
  deriving DecidableEq, Repr

/-- The letters of a token. -/
def serTok : Tok → List Sym
  | .start => [Sym.start]
  | .disj => [Sym.disj]
  | .num k v => serNum k v

/-- The tokens of an atom `x —A→ y`: `x`, `y`, the initial states of `A`, its
final states, and its transitions `(p, a, q)`, in the order of their lists. -/
def toksAtom (a : Problem.Atom) : List Tok :=
  [Tok.num .src a.src, Tok.num .tgt a.tgt] ++ a.lang.initial.map (Tok.num .init) ++
    a.lang.final.map (Tok.num .fin) ++
    a.lang.trans.flatMap fun t => [Tok.num .tsrc t.1, Tok.num .tlab t.2.1, Tok.num .tdst t.2.2]

/-- The tokens of a CRPQ: the opening of a disjunct, the output variables, and
the atoms, in the order of their lists. -/
def toksCRPQ (γ : Problem.CRPQ) : List Tok :=
  Tok.disj :: (γ.outputs.map (Tok.num .out) ++ γ.atoms.flatMap toksAtom)

/-- The tokens of an instance: the start, then its disjuncts in order. -/
def toks (Γ : Problem.Instance) : List Tok :=
  Tok.start :: Γ.flatMap toksCRPQ

/-- The word encoding an instance. -/
def ser (Γ : Problem.Instance) : List Sym :=
  (toks Γ).flatMap serTok

/-! ## Reading a word back -/

/-- The list of the value of an option, if any. -/
def optList {α : Type} : Option α → List α
  | none => []
  | some a => [a]

/-- A further binary digit `b` of the token being read, if it is a number. -/
def extendTok (b : Bool) : Option Tok → Option Tok
  | some (.num k v) => some (.num k (2 * v + b.toNat))
  | t => t

/-- Tokenizer step. The state is the list of the tokens read completely and
the token being read, if any. The start, the opening of a disjunct, and the
first digit of a number begin a new token; a further digit extends the token
being read. -/
def tokStep : List Tok × Option Tok → Sym → List Tok × Option Tok
  | (ts, c), .start => (ts ++ optList c, some Tok.start)
  | (ts, c), .disj => (ts ++ optList c, some Tok.disj)
  | (ts, c), .num k true b => (ts ++ optList c, some (Tok.num k b.toNat))
  | (ts, c), .num _ false b => (ts, extendTok b c)

/-- The tokens of a state of the tokenizer: the tokens read completely, then
the token being read. -/
def flush (s : List Tok × Option Tok) : List Tok := s.1 ++ optList s.2

/-- The tokens of a word. -/
def tokenize (w : List Sym) : List Tok := flush (w.foldl tokStep ([], none))

/-- The state of the reader of a list of tokens, which reads the tokens from
the last one to the first one: the disjuncts read completely (`done`), and,
for the disjunct being read, its output variables (`outs`), its atoms read
completely (`atoms`), and, for the atom being read, its target (`tgt`), the
initial and final states (`inits`, `fins`) and the transitions read completely
(`trans`) of its automaton, and the letter (`lab`) and the target state
(`dst`) of the transition being read. -/
structure RState where
  done : List Problem.CRPQ
  outs : List ℕ
  atoms : List Problem.Atom
  tgt : ℕ
  inits : List ℕ
  fins : List ℕ
  trans : List (ℕ × ℕ × ℕ)
  lab : ℕ
  dst : ℕ

/-- The state of the reader before any token. -/
def RState.empty : RState := ⟨[], [], [], 0, [], [], [], 0, 0⟩

/-- Reader step, for a token read before (to the left of) the tokens already
read. The first token of an item (a transition, an atom, a disjunct) completes
it; its components are reset. -/
def buildStep : Tok → RState → RState
  | .start, s => s
  | .disj, s => { s with done := ⟨s.outs, s.atoms⟩ :: s.done, outs := [], atoms := [] }
  | .num .out v, s => { s with outs := v :: s.outs }
  | .num .src v, s =>
    { s with
      atoms := ⟨v, ⟨s.inits, s.fins, s.trans⟩, s.tgt⟩ :: s.atoms
      tgt := 0
      inits := []
      fins := []
      trans := [] }
  | .num .tgt v, s => { s with tgt := v }
  | .num .init v, s => { s with inits := v :: s.inits }
  | .num .fin v, s => { s with fins := v :: s.fins }
  | .num .tsrc v, s => { s with trans := (v, s.lab, s.dst) :: s.trans, lab := 0, dst := 0 }
  | .num .tlab v, s => { s with lab := v }
  | .num .tdst v, s => { s with dst := v }

/-- The instance read from a list of tokens. -/
def build (ts : List Tok) : Problem.Instance := (ts.foldr buildStep RState.empty).done

/-- The instance read from a word. -/
def parse (w : List Sym) : Problem.Instance := build (tokenize w)

/-! ### Reading back the word of an instance -/

theorem msb_eq (n : ℕ) : msb n = if n < 2 then [n == 1] else msb (n / 2) ++ [n % 2 == 1] := by
  split_ifs with h
  · interval_cases n <;> decide
  · have hs : n.size = (n / 2).size + 1 := by
      have h1 : Nat.bit (n % 2 == 1) (n / 2) = n := by
        rw [Nat.bit_val]
        rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;> simp [h2] <;> omega
      have h2 : Nat.bit (n % 2 == 1) (n / 2) ≠ 0 := by rw [h1]; omega
      have := Nat.size_bit h2
      rw [h1] at this
      exact this
    have hn : n ≠ 0 := by omega
    have hn2 : n / 2 ≠ 0 := by omega
    simp only [msb, hn, hn2, ite_false, hs, List.range_succ_eq_map, List.map_cons,
      List.map_map, List.reverse_cons]
    congr 2
    · apply List.map_congr_left
      intro i _
      simp [Nat.testBit_succ]
    · rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;> simp [h2]

theorem foldl_msb (n : ℕ) :
    (msb n).foldl (fun v b => 2 * v + b.toNat) 0 = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [msb_eq]
    split_ifs with h
    · interval_cases n <;> rfl
    · rw [List.foldl_append, ih (n / 2) (by omega)]
      simp only [List.foldl_cons, List.foldl_nil]
      rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;> simp [h2] <;> omega

theorem msb_pos {n : ℕ} (hn : 0 < n) : ∃ rest, msb n = true :: rest := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [msb_eq]
    split_ifs with h
    · exact ⟨[], by interval_cases n; rfl⟩
    · obtain ⟨r, hr⟩ := ih (n / 2) (by omega) (by omega)
      exact ⟨r ++ [n % 2 == 1], by rw [hr]; rfl⟩

theorem msb_zero : msb 0 = [false] := by rw [msb_eq]; rfl

theorem length_msb (n : ℕ) : (msb n).length = Problem.bits n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [msb_eq]
    split_ifs with h
    · interval_cases n <;> decide
    · rw [List.length_append, ih (n / 2) (by omega)]
      have hs : n.size = (n / 2).size + 1 := by
        have h1 : Nat.bit (n % 2 == 1) (n / 2) = n := by
          rw [Nat.bit_val]
          rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;> simp [h2] <;> omega
        have h2 : Nat.bit (n % 2 == 1) (n / 2) ≠ 0 := by rw [h1]; omega
        have := Nat.size_bit h2
        rw [h1] at this
        exact this
      have hp : 0 < (n / 2).size := Nat.size_pos.mpr (by omega)
      simp only [Problem.bits, hs, List.length_singleton]
      omega

theorem foldl_tokStep_serNum (ts : List Tok) (c : Option Tok) (k : Kind) (n : ℕ) :
    (serNum k n).foldl tokStep (ts, c) = (ts ++ optList c, some (Tok.num k n)) := by
  unfold serNum
  have key : ∀ (rest : List Bool) (v : ℕ) (ts : List Tok),
      (rest.map (Sym.num k false)).foldl tokStep (ts, some (Tok.num k v)) =
        (ts, some (Tok.num k (rest.foldl (fun v b => 2 * v + b.toNat) v))) := by
    intro rest
    induction rest with
    | nil => intro v ts; rfl
    | cons b rest ih =>
      intro v ts
      simp only [List.map_cons, List.foldl_cons]
      exact ih _ _
  have h := foldl_msb n
  cases hm : msb n with
  | nil => simp [hm] at h; subst h; simp [msb_zero] at hm
  | cons b rest =>
    rw [hm] at h
    simp only [List.foldl_cons]
    rw [show tokStep (ts, c) (Sym.num k true b) = (ts ++ optList c, some (Tok.num k b.toNat))
      from rfl, key]
    simp only [List.foldl_cons] at h
    rw [show 2 * 0 + b.toNat = b.toNat by omega] at h
    rw [h]

theorem foldl_tokStep_serTok (ts : List Tok) (c : Option Tok) (t : Tok) :
    (serTok t).foldl tokStep (ts, c) = (ts ++ optList c, some t) := by
  cases t with
  | start => rfl
  | disj => rfl
  | num k v => exact foldl_tokStep_serNum ts c k v

theorem tokenize_flatMap (ts : List Tok) (c : Option Tok) (l : List Tok) :
    flush ((l.flatMap serTok).foldl tokStep (ts, c)) = ts ++ optList c ++ l := by
  induction l generalizing ts c with
  | nil => simp [flush]
  | cons t l ih =>
    rw [List.flatMap_cons, List.foldl_append, foldl_tokStep_serTok, ih]
    simp [optList]

theorem tokenize_ser (Γ : Problem.Instance) : tokenize (ser Γ) = toks Γ := by
  simpa [tokenize, ser, optList] using tokenize_flatMap [] none (toks Γ)

/-- Reading the transitions of an automaton adds them to the state. -/
theorem build_trans (D : List Problem.CRPQ) (O : List ℕ) (A : List Problem.Atom) (g : ℕ)
    (I F : List ℕ) (R T : List (ℕ × ℕ × ℕ)) :
    (T.flatMap fun t => [Tok.num .tsrc t.1, Tok.num .tlab t.2.1, Tok.num .tdst t.2.2]).foldr
        buildStep ⟨D, O, A, g, I, F, R, 0, 0⟩ = ⟨D, O, A, g, I, F, T ++ R, 0, 0⟩ := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    rw [List.flatMap_cons, List.foldr_append, ih]
    simp [buildStep]

theorem build_fins (D : List Problem.CRPQ) (O : List ℕ) (A : List Problem.Atom) (g : ℕ)
    (I F F' : List ℕ) (R : List (ℕ × ℕ × ℕ)) :
    (F'.map (Tok.num .fin)).foldr buildStep ⟨D, O, A, g, I, F, R, 0, 0⟩ =
      ⟨D, O, A, g, I, F' ++ F, R, 0, 0⟩ := by
  induction F' with
  | nil => rfl
  | cons v F' ih => rw [List.map_cons, List.foldr_cons, ih]; simp [buildStep]

theorem build_inits (D : List Problem.CRPQ) (O : List ℕ) (A : List Problem.Atom) (g : ℕ)
    (I I' F : List ℕ) (R : List (ℕ × ℕ × ℕ)) :
    (I'.map (Tok.num .init)).foldr buildStep ⟨D, O, A, g, I, F, R, 0, 0⟩ =
      ⟨D, O, A, g, I' ++ I, F, R, 0, 0⟩ := by
  induction I' with
  | nil => rfl
  | cons v I' ih => rw [List.map_cons, List.foldr_cons, ih]; simp [buildStep]

theorem build_atom (D : List Problem.CRPQ) (O : List ℕ) (A : List Problem.Atom)
    (a : Problem.Atom) :
    (toksAtom a).foldr buildStep ⟨D, O, A, 0, [], [], [], 0, 0⟩ =
      ⟨D, O, a :: A, 0, [], [], [], 0, 0⟩ := by
  obtain ⟨s, ⟨I, F, T⟩, t⟩ := a
  simp only [toksAtom, List.foldr_append]
  rw [build_trans, build_fins, build_inits]
  simp only [List.append_nil]
  rfl

theorem build_atoms (D : List Problem.CRPQ) (O : List ℕ) (A l : List Problem.Atom) :
    (l.flatMap toksAtom).foldr buildStep ⟨D, O, A, 0, [], [], [], 0, 0⟩ =
      ⟨D, O, l ++ A, 0, [], [], [], 0, 0⟩ := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.foldr_append, ih, build_atom]; rfl

theorem build_outs (D : List Problem.CRPQ) (O l : List ℕ) (A : List Problem.Atom) :
    (l.map (Tok.num .out)).foldr buildStep ⟨D, O, A, 0, [], [], [], 0, 0⟩ =
      ⟨D, l ++ O, A, 0, [], [], [], 0, 0⟩ := by
  induction l with
  | nil => rfl
  | cons v l ih => rw [List.map_cons, List.foldr_cons, ih]; rfl

theorem build_crpq (D : List Problem.CRPQ) (γ : Problem.CRPQ) :
    (toksCRPQ γ).foldr buildStep ⟨D, [], [], 0, [], [], [], 0, 0⟩ =
      ⟨γ :: D, [], [], 0, [], [], [], 0, 0⟩ := by
  obtain ⟨os, as⟩ := γ
  simp only [toksCRPQ, List.foldr_cons, List.foldr_append]
  rw [build_atoms, build_outs]
  simp only [List.append_nil]
  rfl

theorem build_crpqs (D l : Problem.Instance) :
    (l.flatMap toksCRPQ).foldr buildStep ⟨D, [], [], 0, [], [], [], 0, 0⟩ =
      ⟨l ++ D, [], [], 0, [], [], [], 0, 0⟩ := by
  induction l with
  | nil => rfl
  | cons γ l ih => rw [List.flatMap_cons, List.foldr_append, ih, build_crpq]; rfl

/-- Reading the word of an instance gives the instance back. -/
theorem parse_ser (Γ : Problem.Instance) : parse (ser Γ) = Γ := by
  rw [parse, tokenize_ser, build, toks, List.foldr_cons, RState.empty, build_crpqs]
  simp [buildStep]

theorem ser_injective : Function.Injective ser := fun Γ Γ' h => by
  rw [← parse_ser Γ, ← parse_ser Γ', h]

/-! ## Sizes -/

theorem length_serNum (k : Kind) (n : ℕ) : (serNum k n).length = Problem.bits n := by
  unfold serNum
  have := length_msb n
  cases h : msb n with
  | nil => have := le_max_left 1 n.size; simp [h, Problem.bits] at *; omega
  | cons b rest => simp_all

theorem len_nums (k : Kind) (l : List ℕ) :
    ((l.map (Tok.num k)).flatMap serTok).length = (l.map Problem.bits).sum := by
  induction l with
  | nil => rfl
  | cons v l ih => simp only [List.map_cons, List.flatMap_cons, List.length_append, ih,
      List.sum_cons, serTok, length_serNum]

theorem len_trans (T : List (ℕ × ℕ × ℕ)) :
    ((T.flatMap fun t => [Tok.num .tsrc t.1, Tok.num .tlab t.2.1, Tok.num .tdst t.2.2]).flatMap
        serTok).length =
      (T.map fun x => Problem.bits x.1 + Problem.bits x.2.1 + Problem.bits x.2.2).sum := by
  induction T with
  | nil => rfl
  | cons v l ih =>
    simp only [List.flatMap_cons, List.flatMap_append, List.length_append, ih, List.map_cons,
      List.sum_cons, serTok, length_serNum, List.flatMap_nil, List.append_nil]
    omega

/-- The number of letters of an atom. -/
def wAtom (a : Problem.Atom) : ℕ := ((toksAtom a).flatMap serTok).length

/-- The number of letters of a CRPQ. -/
def wCRPQ (γ : Problem.CRPQ) : ℕ := ((toksCRPQ γ).flatMap serTok).length

theorem len_atoms (l : List Problem.Atom) :
    ((l.flatMap toksAtom).flatMap serTok).length = (l.map wAtom).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.flatMap_append, List.length_append, ih,
      List.map_cons, List.sum_cons, wAtom]

theorem len_crpqs (l : Problem.Instance) :
    ((l.flatMap toksCRPQ).flatMap serTok).length = (l.map wCRPQ).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.flatMap_append, List.length_append, ih,
      List.map_cons, List.sum_cons, wCRPQ]

theorem wAtom_add_two (a : Problem.Atom) : wAtom a + 2 = a.size := by
  obtain ⟨s, ⟨I, F, T⟩, t⟩ := a
  simp only [wAtom, toksAtom, List.flatMap_append, List.length_append, len_nums, len_trans,
    Problem.Atom.size, Problem.NFA.size, List.flatMap_cons, List.flatMap_nil, serTok,
    length_serNum, List.append_nil]
  omega

theorem bits_pos (n : ℕ) : 1 ≤ Problem.bits n := le_max_left _ _

theorem two_le_wAtom (a : Problem.Atom) : 2 ≤ wAtom a := by
  have h := wAtom_add_two a
  have h1 := bits_pos a.src
  have h2 := bits_pos a.tgt
  simp only [Problem.Atom.size, Problem.NFA.size] at h
  omega

theorem wCRPQ_eq (γ : Problem.CRPQ) :
    wCRPQ γ = 1 + (γ.outputs.map Problem.bits).sum + (γ.atoms.map wAtom).sum := by
  obtain ⟨os, as⟩ := γ
  simp only [wCRPQ, toksCRPQ, List.flatMap_cons, List.flatMap_append, List.length_append,
    len_nums, len_atoms, serTok, List.length_singleton]
  omega

theorem length_ser (Γ : Problem.Instance) : (ser Γ).length = 1 + (Γ.map wCRPQ).sum := by
  simp only [ser, toks, List.flatMap_cons, List.length_append, len_crpqs, serTok,
    List.length_singleton]

theorem wCRPQ_le (γ : Problem.CRPQ) : wCRPQ γ ≤ γ.size := by
  rw [wCRPQ_eq, Problem.CRPQ.size]
  have : (γ.atoms.map wAtom).sum ≤ (γ.atoms.map Problem.Atom.size).sum :=
    List.sum_le_sum fun a _ => by have := wAtom_add_two a; omega
  omega

theorem le_wCRPQ (γ : Problem.CRPQ) : γ.size ≤ 3 * wCRPQ γ := by
  rw [wCRPQ_eq, Problem.CRPQ.size]
  have h : (γ.atoms.map Problem.Atom.size).sum ≤ (γ.atoms.map fun a => 3 * wAtom a).sum :=
    List.sum_le_sum fun a _ => by have := wAtom_add_two a; have := two_le_wAtom a; omega
  rw [List.sum_map_mul_left] at h
  omega

theorem length_ser_le (Γ : Problem.Instance) : (ser Γ).length ≤ Problem.size Γ := by
  rw [length_ser, Problem.size]
  have : (Γ.map wCRPQ).sum ≤ (Γ.map Problem.CRPQ.size).sum :=
    List.sum_le_sum fun γ _ => wCRPQ_le γ
  omega

theorem size_le_length_ser (Γ : Problem.Instance) : Problem.size Γ ≤ 3 * (ser Γ).length := by
  rw [length_ser, Problem.size]
  have h : (Γ.map Problem.CRPQ.size).sum ≤ (Γ.map fun γ => 3 * wCRPQ γ).sum :=
    List.sum_le_sum fun γ _ => le_wCRPQ γ
  rw [List.sum_map_mul_left] at h
  omega

/-! ## Word structures -/

/-- `Spells A w`: the structure `A` is the word structure of `w`, up to
isomorphism. Its elements are in bijection `e` with the positions of `w`,
`lt` is the order of positions, and a position carries a letter `s` exactly
when `w` has the letter `s` there. -/
def Spells (A : Type) [Lang.Structure A] (w : List Sym) : Prop :=
  ∃ e : A ≃ Fin w.length, (∀ x y, LT x y ↔ e x < e y) ∧ ∀ x s, IsSym s x ↔ w.get (e x) = s

section Spells

variable {A B : Type} [Lang.Structure A] [Lang.Structure B]

theorem LT_map (φ : A ≃[Lang] B) (x y : A) : LT (φ x) (φ y) ↔ LT x y := by
  have h := φ.map_rel ltR ![x, y]
  have hc : (φ ∘ ![x, y]) = ![φ x, φ y] := by
    ext i; fin_cases i <;> rfl
  rw [hc] at h
  exact h

theorem IsSym_map (φ : A ≃[Lang] B) (s : Sym) (x : A) : IsSym s (φ x) ↔ IsSym s x := by
  have h := φ.map_rel (symR s) ![x]
  have hc : (φ ∘ ![x]) = ![φ x] := by
    ext i; fin_cases i; rfl
  rw [hc] at h
  exact h

theorem Spells.map (φ : A ≃[Lang] B) {w : List Sym} (h : Spells A w) : Spells B w := by
  obtain ⟨e, hlt, hs⟩ := h
  refine ⟨φ.symm.toEquiv.trans e, fun x y => ?_, fun x s => ?_⟩
  · change LT x y ↔ e (φ.symm x) < e (φ.symm y)
    rw [← hlt, ← LT_map φ]
    simp
  · change IsSym s x ↔ w.get (e (φ.symm x)) = s
    rw [← hs, ← IsSym_map φ]
    simp

theorem spells_iff_of_equiv (φ : A ≃[Lang] B) (w : List Sym) : Spells A w ↔ Spells B w :=
  ⟨Spells.map φ, Spells.map φ.symm⟩

/-- In a word structure, the position of an element is the number of elements
before it. -/
theorem Spells.card_lt {w : List Sym} {e : A ≃ Fin w.length} (hlt : ∀ x y, LT x y ↔ e x < e y)
    (x : A) : Nat.card {y // LT y x} = (e x).val := by
  have h1 : Nat.card {y // LT y x} = Nat.card {k : Fin w.length // k.val < (e x).val} :=
    Nat.card_congr (e.subtypeEquiv fun y => by rw [hlt, Fin.lt_def])
  rw [h1, Nat.card_eq_fintype_card, Fintype.card_fin_lt_of_le (e x).isLt.le]

/-- A structure spells at most one word. -/
theorem Spells.unique {w w' : List Sym} (h : Spells A w) (h' : Spells A w') : w = w' := by
  obtain ⟨e, hlt, hs⟩ := h
  obtain ⟨e', hlt', hs'⟩ := h'
  have hv : ∀ x, (e x).val = (e' x).val := fun x => by
    rw [← Spells.card_lt hlt, ← Spells.card_lt hlt']
  have hlen : w.length = w'.length := by
    have := Fintype.card_congr (e.symm.trans e')
    simpa using this
  apply List.ext_getElem hlen
  intro k hk hk'
  set x := e.symm ⟨k, hk⟩
  have hx : (e x).val = k := by simp [x]
  have h1 : IsSym (w.get (e x)) x := (hs x _).mpr rfl
  rw [hs'] at h1
  have h2 : e' x = ⟨k, hk'⟩ := Fin.ext (by rw [← hv, hx])
  have h3 : e x = ⟨k, hk⟩ := Fin.ext hx
  rw [h2, h3] at h1
  simpa using h1.symm

end Spells

/-! ## The syntax of words -/

/-- What a letter may end: the start, the opening of a disjunct, or a number
of a given role. -/
inductive Ex where
  | start
  | disj
  | num (k : Kind)
  deriving DecidableEq

/-- What a letter ends. -/
def exitOf : Sym → Ex
  | .start => .start
  | .disj => .disj
  | .num k _ _ => .num k

/-- `canFollow e k`: a number of role `k` may come right after `e`. -/
def canFollow : Ex → Kind → Bool
  | .disj, .out | .disj, .src => true
  | .num .out, .out | .num .out, .src => true
  | .num .src, .tgt => true
  | .num .tgt, .init | .num .tgt, .fin | .num .tgt, .tsrc | .num .tgt, .src => true
  | .num .init, .init | .num .init, .fin | .num .init, .tsrc | .num .init, .src => true
  | .num .fin, .fin | .num .fin, .tsrc | .num .fin, .src => true
  | .num .tsrc, .tlab => true
  | .num .tlab, .tdst => true
  | .num .tdst, .tsrc | .num .tdst, .src => true
  | _, _ => false

/-- `endsItem e`: a disjunct may be opened, or the word may end, right after
`e`. -/
def endsItem : Ex → Bool
  | .start | .disj => true
  | .num .out | .num .tgt | .num .init | .num .fin | .num .tdst => true
  | _ => false

/-- `allowed s t`: the letter `t` may come right after the letter `s`. A
further digit of a number continues a number of the same role whose first
digit is not a leading `0`. -/
def allowed (s t : Sym) : Bool :=
  match t with
  | .start => false
  | .disj => endsItem (exitOf s)
  | .num k true _ => canFollow (exitOf s) k
  | .num k false _ =>
    match s with
    | .num k' f b => k' == k && (!f || b)
    | _ => false

/-- `lastOK s`: a word may end with the letter `s`. -/
def lastOK (s : Sym) : Bool := endsItem (exitOf s)

/-- The last letter of `a :: l`. -/
def lastOr : Sym → List Sym → Sym
  | a, [] => a
  | _, b :: l => lastOr b l

theorem lastOr_append (a : Sym) (l₁ l₂ : List Sym) :
    lastOr a (l₁ ++ l₂) = lastOr (lastOr a l₁) l₂ := by
  induction l₁ generalizing a with
  | nil => rfl
  | cons b l ih => exact ih b

theorem lastOr_map {α : Type} (f : α → Sym) (a : Sym) (c : α) (l : List α) :
    ∃ d, lastOr a ((c :: l).map f) = f d := by
  induction l generalizing a c with
  | nil => exact ⟨c, rfl⟩
  | cons d l ih => exact ih (f c) d

/-- Every two consecutive letters of `a :: l` are `allowed`. -/
def chainOK : Sym → List Sym → Bool
  | _, [] => true
  | a, b :: l => allowed a b && chainOK b l

theorem chainOK_append (a : Sym) (l₁ l₂ : List Sym) :
    chainOK a (l₁ ++ l₂) = (chainOK a l₁ && chainOK (lastOr a l₁) l₂) := by
  induction l₁ generalizing a with
  | nil => simp [chainOK, lastOr]
  | cons b l ih => simp [chainOK, ih, lastOr, Bool.and_assoc]

theorem chainOK_getElem {a : Sym} {l : List Sym} (h : chainOK a l = true) (i : ℕ)
    (hi : i + 1 < (a :: l).length) : allowed (a :: l)[i] (a :: l)[i + 1] = true := by
  induction l generalizing a i with
  | nil => simp at hi
  | cons b l ih =>
    simp only [chainOK, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := ih h.2 i (by simpa using hi)
      simpa using this

theorem getElem_length_cons (a : Sym) (l : List Sym) :
    (a :: l)[l.length] = lastOr a l := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simpa [lastOr] using ih b

/-- The letters of the tokens `ts`, read after a letter ending one of `P`,
satisfy `chainOK` and end one of `Q`. -/
def StepT (P Q : List Ex) (ts : List Tok) : Prop :=
  ∀ a, exitOf a ∈ P → chainOK a (ts.flatMap serTok) = true ∧
    exitOf (lastOr a (ts.flatMap serTok)) ∈ Q

theorem StepT.append {P Q R : List Ex} {t₁ t₂ : List Tok} (h₁ : StepT P Q t₁)
    (h₂ : StepT Q R t₂) : StepT P R (t₁ ++ t₂) := by
  intro a ha
  obtain ⟨c₁, e₁⟩ := h₁ a ha
  obtain ⟨c₂, e₂⟩ := h₂ _ e₁
  rw [List.flatMap_append, chainOK_append, lastOr_append, c₁, c₂]
  exact ⟨rfl, e₂⟩

theorem StepT.mono {P P' Q Q' : List Ex} {ts : List Tok} (h : StepT P Q ts)
    (hP : ∀ e ∈ P', e ∈ P) (hQ : ∀ e ∈ Q, e ∈ Q') : StepT P' Q' ts := fun a ha =>
  let ⟨c, e⟩ := h a (hP _ ha)
  ⟨c, hQ _ e⟩

theorem StepT.nil (P : List Ex) : StepT P P [] := fun _ ha => ⟨rfl, ha⟩

theorem StepT.flatMap {α : Type} {P : List Ex} (f : α → List Tok) (l : List α)
    (h : ∀ x ∈ l, StepT P P (f x)) : StepT P P (l.flatMap f) := by
  induction l with
  | nil => exact StepT.nil P
  | cons x l ih =>
    rw [List.flatMap_cons]
    exact (h x (by simp)).append (ih fun y hy => h y (by simp [hy]))

theorem StepT.map {α : Type} {P : List Ex} (f : α → Tok) (l : List α)
    (h : ∀ x ∈ l, StepT P P [f x]) : StepT P P (l.map f) := by
  have : ∀ l' : List α, l'.map f = l'.flatMap fun x => [f x] := by
    intro l'
    induction l' with
    | nil => rfl
    | cons x l' ih => simp [ih]
  rw [this l]
  exact StepT.flatMap _ l h

theorem chainOK_digits (k : Kind) (f b : Bool) (rest : List Bool) (hb : rest = [] ∨ (!f || b)) :
    chainOK (Sym.num k f b) (rest.map (Sym.num k false)) = true := by
  induction rest generalizing f b with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.map_cons, chainOK, Bool.and_eq_true]
    refine ⟨?_, ih false c (Or.inr rfl)⟩
    simp only [allowed, beq_self_eq_true, Bool.true_and]
    simpa using hb

theorem StepT.num {P Q : List Ex} (k : Kind) (v : ℕ) (hP : ∀ e ∈ P, canFollow e k = true)
    (hQ : Ex.num k ∈ Q) : StepT P Q [Tok.num k v] := by
  intro a ha
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, serTok]
  unfold serNum
  cases hm : msb v with
  | nil =>
    have h1 := length_msb v
    have h2 := bits_pos v
    rw [hm] at h1
    simp at h1
    omega
  | cons b rest =>
    simp only [chainOK, Bool.and_eq_true]
    refine ⟨⟨by simpa [allowed] using hP _ ha, chainOK_digits k true b rest ?_⟩, ?_⟩
    · rcases Nat.eq_zero_or_pos v with h0 | h0
      · subst h0; rw [msb_zero] at hm; cases hm; exact Or.inl rfl
      · obtain ⟨r, hr⟩ := msb_pos h0
        rw [hr] at hm; cases hm; exact Or.inr rfl
    · cases rest with
      | nil => simpa [exitOf, lastOr] using hQ
      | cons c rest =>
        obtain ⟨d, hd⟩ := lastOr_map (Sym.num k false) (Sym.num k true b) c rest
        simp only [lastOr]
        rw [hd]
        simpa [exitOf] using hQ

theorem StepT.disj {P Q : List Ex} (hP : ∀ e ∈ P, endsItem e = true) (hQ : Ex.disj ∈ Q) :
    StepT P Q [Tok.disj] := by
  intro a ha
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, serTok, chainOK,
    Bool.and_true]
  exact ⟨by simpa [allowed] using hP _ ha, by simpa [exitOf, lastOr] using hQ⟩

/-- What may come before an atom, and what an atom may end. -/
def preAtom : List Ex := [.disj, .num .out, .num .tgt, .num .init, .num .fin, .num .tdst]

/-- What may come before a disjunct, and what a disjunct may end. -/
def preCRPQ : List Ex :=
  [.start, .disj, .num .out, .num .tgt, .num .init, .num .fin, .num .tdst]

theorem stepT_atom (a : Problem.Atom) : StepT preAtom preAtom (toksAtom a) := by
  let S1 : List Ex := [.num .src]
  let S2 : List Ex := [.num .tgt, .num .init]
  let S3 : List Ex := [.num .tgt, .num .init, .num .fin]
  let S4 : List Ex := [.num .tgt, .num .init, .num .fin, .num .tdst]
  have h1 : StepT preAtom S1 [Tok.num .src a.src] := StepT.num _ _ (by decide) (by decide)
  have h2 : StepT S1 S2 [Tok.num .tgt a.tgt] := StepT.num _ _ (by decide) (by decide)
  have h3 : StepT S2 S2 (a.lang.initial.map (Tok.num .init)) :=
    StepT.map _ _ fun _ _ => StepT.num _ _ (by decide) (by decide)
  have h4 : StepT S3 S3 (a.lang.final.map (Tok.num .fin)) :=
    StepT.map _ _ fun _ _ => StepT.num _ _ (by decide) (by decide)
  have h5 : StepT S4 S4 (a.lang.trans.flatMap fun t => [Tok.num .tsrc t.1, Tok.num .tlab t.2.1,
      Tok.num .tdst t.2.2]) := by
    refine StepT.flatMap _ _ fun t _ => ?_
    have g1 : StepT S4 [.num .tsrc] [Tok.num .tsrc t.1] := StepT.num _ _ (by decide) (by decide)
    have g2 : StepT [.num .tsrc] [.num .tlab] [Tok.num .tlab t.2.1] :=
      StepT.num _ _ (by decide) (by decide)
    have g3 : StepT [.num .tlab] S4 [Tok.num .tdst t.2.2] := StepT.num _ _ (by decide) (by decide)
    exact (g1.append g2).append g3
  have h4' : StepT S2 S3 (a.lang.final.map (Tok.num .fin)) :=
    StepT.mono (P' := S2) (Q' := S3) h4 (by decide) (fun e he => he)
  have h5' : StepT S3 preAtom (a.lang.trans.flatMap fun t => [Tok.num .tsrc t.1,
      Tok.num .tlab t.2.1, Tok.num .tdst t.2.2]) :=
    StepT.mono (P' := S3) (Q' := preAtom) h5 (by decide) (by decide)
  exact (((h1.append h2).append h3).append h4').append h5'

theorem stepT_crpq (γ : Problem.CRPQ) : StepT preCRPQ preCRPQ (toksCRPQ γ) := by
  have h1 : StepT preCRPQ [.disj, .num .out] [Tok.disj] := StepT.disj (by decide) (by decide)
  have h2 : StepT [.disj, .num .out] [.disj, .num .out] (γ.outputs.map (Tok.num .out)) :=
    StepT.map _ _ fun _ _ => StepT.num _ _ (by decide) (by decide)
  have h3 : StepT preAtom preAtom (γ.atoms.flatMap toksAtom) :=
    StepT.flatMap _ _ fun a _ => stepT_atom a
  have h3' : StepT [.disj, .num .out] preCRPQ (γ.atoms.flatMap toksAtom) :=
    StepT.mono (P' := [.disj, .num .out]) (Q' := preCRPQ) h3 (by decide) (by decide)
  exact h1.append (h2.append h3')

theorem ser_eq_cons (Γ : Problem.Instance) :
    ser Γ = Sym.start :: (Γ.flatMap toksCRPQ).flatMap serTok := by
  simp [ser, toks, serTok]

/-! ### Words of the syntax are words of instances -/

/-- The value of a list of binary digits, most significant first. -/
def binVal (l : List Bool) : ℕ := l.foldl (fun v b => 2 * v + b.toNat) 0

theorem le_foldl_bin (l : List Bool) (v : ℕ) : v ≤ l.foldl (fun v b => 2 * v + b.toNat) v := by
  induction l generalizing v with
  | nil => exact le_refl _
  | cons b l ih => exact le_trans (show v ≤ 2 * v + b.toNat by omega) (ih _)

theorem msb_binVal (ds : List Bool) : msb (binVal (true :: ds)) = true :: ds := by
  induction ds using List.reverseRecOn with
  | nil => rw [binVal, msb_eq]; rfl
  | append_singleton ds c ih =>
    have hm : 1 ≤ binVal (true :: ds) := by
      have := le_foldl_bin ds 1
      simpa [binVal] using this
    have hv : binVal (true :: (ds ++ [c])) = 2 * binVal (true :: ds) + c.toNat := by
      simp [binVal, List.foldl_append]
    rw [hv, msb_eq]
    split_ifs with hlt
    · omega
    have h1 : (2 * binVal (true :: ds) + c.toNat) / 2 = binVal (true :: ds) := by
      cases c <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    have h2 : ((2 * binVal (true :: ds) + c.toNat) % 2 == 1) = c := by
      cases c <;> simp
    rw [h1, h2, ih]
    rfl

/-- `isCont s`: the letter `s` is a digit of a number other than its first
one. -/
def isCont : Sym → Bool
  | .num _ false _ => true
  | _ => false

theorem split_digits (k : Kind) (l : List Sym) :
    ∃ (ds : List Bool) (l' : List Sym), l = ds.map (Sym.num k false) ++ l' ∧ ∀ c ∈ l'.head?, ∀ b, c ≠ Sym.num k false b := by
  induction l with
  | nil => exact ⟨[], [], rfl, by simp⟩
  | cons c l ih =>
    by_cases hc : ∃ b, c = Sym.num k false b
    · obtain ⟨b, rfl⟩ := hc
      obtain ⟨ds, l', h1, h2⟩ := ih
      exact ⟨b :: ds, l', by simp [h1], h2⟩
    · push Not at hc
      exact ⟨[], c :: l, rfl, by simpa using hc⟩

theorem lastOr_digits (k : Kind) (f b : Bool) (ds : List Bool) :
    ∃ f' b', lastOr (Sym.num k f b) (ds.map (Sym.num k false)) = Sym.num k f' b' := by
  cases ds with
  | nil => exact ⟨f, b, rfl⟩
  | cons d ds =>
    obtain ⟨d', hd⟩ := lastOr_map (Sym.num k false) (Sym.num k f b) d ds
    exact ⟨false, d', hd⟩

/-- What a token ends. -/
def tokExit : Tok → Ex
  | .start => .start
  | .disj => .disj
  | .num k _ => .num k

/-- `tokAllowed e t`: the token `t` may come right after `e`. -/
def tokAllowed (e : Ex) : Tok → Bool
  | .start => false
  | .disj => endsItem e
  | .num k _ => canFollow e k

/-- Every token of `ts` is allowed after the previous one (`e` before the
first). -/
def tokChain : Ex → List Tok → Bool
  | _, [] => true
  | e, t :: ts => tokAllowed e t && tokChain (tokExit t) ts

/-- What the last token of `ts` ends (`e` if there is none). -/
def tokLast : Ex → List Tok → Ex
  | e, [] => e
  | _, t :: ts => tokLast (tokExit t) ts

theorem exists_tokens (n : ℕ) : ∀ (l : List Sym) (a : Sym), l.length ≤ n →
    chainOK a l = true → (∀ c ∈ l.head?, isCont c = false) →
    ∃ ts, l = ts.flatMap serTok ∧ tokChain (exitOf a) ts = true ∧
      tokLast (exitOf a) ts = exitOf (lastOr a l) := by
  induction n with
  | zero =>
    intro l a hl _ _
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨[], rfl, rfl, rfl⟩
  | succ n ih =>
    intro l a hl hc hh
    cases l with
    | nil => exact ⟨[], rfl, rfl, rfl⟩
    | cons c l =>
      simp only [chainOK, Bool.and_eq_true] at hc
      obtain ⟨hac, hcl⟩ := hc
      rcases c with _ | _ | ⟨k, f, b⟩
      · simp [allowed] at hac
      · have hh' : ∀ c ∈ l.head?, isCont c = false := by
          intro c hc'
          cases l with
          | nil => simp at hc'
          | cons d l =>
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc'
            subst hc'
            simp only [chainOK, Bool.and_eq_true] at hcl
            rcases d with _ | _ | ⟨k, f, b⟩ <;> try rfl
            cases f
            · simp [allowed] at hcl
            · rfl
        obtain ⟨ts, h1, h2, h3⟩ := ih l Sym.disj (by simp at hl; omega) hcl hh'
        refine ⟨Tok.disj :: ts, by simp [h1, serTok], ?_, ?_⟩
        · simp only [tokChain, Bool.and_eq_true]
          exact ⟨by simpa [tokAllowed, allowed] using hac, h2⟩
        · simpa [tokLast, tokExit, lastOr, exitOf] using h3
      · cases f
        · simp [isCont] at hh
        obtain ⟨ds, l', rfl, hsp⟩ := split_digits k l
        rw [chainOK_append] at hcl
        simp only [Bool.and_eq_true] at hcl
        obtain ⟨hds, hl'⟩ := hcl
        obtain ⟨f', b', hz⟩ := lastOr_digits k true b ds
        rw [hz] at hl'
        have hcan : b = true ∨ ds = [] := by
          cases b
          · cases ds with
            | nil => exact Or.inr rfl
            | cons d ds => simp [chainOK, allowed] at hds
          · exact Or.inl rfl
        have hser : serNum k (binVal (b :: ds)) = Sym.num k true b :: ds.map (Sym.num k false) := by
          rcases hcan with rfl | rfl
          · unfold serNum; rw [msb_binVal]
          · cases b
            · unfold serNum
              rw [show binVal [false] = 0 from rfl, msb_zero]
            · unfold serNum; rw [msb_binVal]
        have hh' : ∀ c ∈ l'.head?, isCont c = false := by
          intro c hc'
          cases l' with
          | nil => simp at hc'
          | cons d l' =>
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc'
            subst hc'
            simp only [chainOK, Bool.and_eq_true] at hl'
            rcases d with _ | _ | ⟨k'', f'', b''⟩ <;> try rfl
            cases f''
            · have hk : k = k'' := by
                have := hl'.1
                simp only [allowed, Bool.and_eq_true, beq_iff_eq] at this
                exact this.1
              subst hk
              exact absurd rfl (hsp _ (by simp) b'')
            · rfl
        obtain ⟨ts, h1, h2, h3⟩ := ih l' _ (by simp at hl; omega) hl' hh'
        refine ⟨Tok.num k (binVal (b :: ds)) :: ts, ?_, ?_, ?_⟩
        · simp [serTok, hser, h1]
        · simp only [tokChain, Bool.and_eq_true]
          exact ⟨by simpa [tokAllowed, allowed] using hac, by simpa [tokExit, exitOf] using h2⟩
        · change tokLast (exitOf (Sym.num k f' b')) ts =
            exitOf (lastOr (Sym.num k true b) (ds.map (Sym.num k false) ++ l'))
          rw [h3, lastOr_append, hz]

/-- A list of tokens that is a valid continuation of `e`, and may end the
word. -/
def Valid (e : Ex) (ts : List Tok) : Prop :=
  tokChain e ts = true ∧ endsItem (tokLast e ts) = true

theorem tokChain_append (e : Ex) (A B : List Tok) :
    tokChain e (A ++ B) = (tokChain e A && tokChain (tokLast e A) B) := by
  induction A generalizing e with
  | nil => simp [tokChain, tokLast]
  | cons t A ih => simp [tokChain, tokLast, ih, Bool.and_assoc]

theorem tokLast_append (e : Ex) (A B : List Tok) :
    tokLast e (A ++ B) = tokLast (tokLast e A) B := by
  induction A generalizing e with
  | nil => rfl
  | cons t A ih => exact ih _

theorem Valid.drop {e : Ex} {A B : List Tok} (h : Valid e (A ++ B)) : Valid (tokLast e A) B := by
  obtain ⟨h1, h2⟩ := h
  rw [tokChain_append, Bool.and_eq_true] at h1
  rw [tokLast_append] at h2
  exact ⟨h1.2, h2⟩

theorem Valid.cons {e : Ex} {t : Tok} {ts : List Tok} (h : Valid e (t :: ts)) :
    tokAllowed e t = true ∧ Valid (tokExit t) ts := by
  obtain ⟨h1, h2⟩ := h
  simp only [tokChain, Bool.and_eq_true] at h1
  exact ⟨h1.1, h1.2, h2⟩

theorem Valid.head {e : Ex} {ts : List Tok} (h : Valid e ts) :
    ∀ t ∈ ts.head?, tokAllowed e t = true := by
  intro t ht
  cases ts with
  | nil => simp at ht
  | cons t' ts =>
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ht
    subst ht
    exact h.cons.1

theorem Valid.forced {k k' : Kind} (hk : endsItem (.num k) = false)
    (hf : ∀ j, canFollow (.num k) j = true → j = k') {ts : List Tok} (h : Valid (.num k) ts) :
    ∃ v ts', ts = Tok.num k' v :: ts' := by
  cases ts with
  | nil => exact absurd h.2 (by simp [tokLast, hk])
  | cons t ts =>
    have ht := h.cons.1
    rcases t with _ | _ | ⟨j, v⟩
    · simp [tokAllowed] at ht
    · simp [tokAllowed, hk] at ht
    · exact ⟨v, ts, by rw [hf j ht]⟩

theorem split_run (k : Kind) (ts : List Tok) :
    ∃ (vs : List ℕ) (rest : List Tok), ts = vs.map (Tok.num k) ++ rest ∧ ∀ t ∈ rest.head?, ∀ v, t ≠ Tok.num k v := by
  induction ts with
  | nil => exact ⟨[], [], rfl, by simp⟩
  | cons t ts ih =>
    by_cases ht : ∃ v, t = Tok.num k v
    · obtain ⟨v, rfl⟩ := ht
      obtain ⟨vs, rest, h1, h2⟩ := ih
      exact ⟨v :: vs, rest, by simp [h1], h2⟩
    · push Not at ht
      exact ⟨[], t :: ts, rfl, by simpa using ht⟩

theorem tokLast_run (e : Ex) (k : Kind) (vs : List ℕ) :
    tokLast e (vs.map (Tok.num k)) = if vs = [] then e else .num k := by
  induction vs generalizing e with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, tokLast, tokExit, ih]
    simp

/-- The tokens of a transition. -/
def triple (t : ℕ × ℕ × ℕ) : List Tok :=
  [Tok.num .tsrc t.1, Tok.num .tlab t.2.1, Tok.num .tdst t.2.2]

theorem split_trans (n : ℕ) : ∀ (ts : List Tok) (e : Ex), ts.length ≤ n → Valid e ts →
    ∃ T rest, ts = T.flatMap triple ++ rest ∧ (∀ t ∈ rest.head?, ∀ v, t ≠ Tok.num .tsrc v) ∧
      tokLast e (T.flatMap triple) = if T = [] then e else .num .tdst := by
  induction n with
  | zero =>
    intro ts e hl _
    have : ts = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨[], [], rfl, by simp, rfl⟩
  | succ n ih =>
    intro ts e hl h
    by_cases ht : ∃ p ts₁, ts = Tok.num .tsrc p :: ts₁
    · obtain ⟨p, ts₁, rfl⟩ := ht
      have h1 := h.cons.2
      obtain ⟨a, ts₂, rfl⟩ := h1.forced (k' := .tlab) (by decide) (by decide)
      have h2 := h1.cons.2
      obtain ⟨b, ts₃, rfl⟩ := h2.forced (k' := .tdst) (by decide) (by decide)
      have h3 := h2.cons.2
      obtain ⟨T, rest, h4, h5, h6⟩ := ih ts₃ _ (by simp at hl; omega) h3
      refine ⟨(p, a, b) :: T, rest, by simp [h4, triple], h5, ?_⟩
      rw [List.flatMap_cons, tokLast_append]
      simp only [tokExit] at h6
      change tokLast (.num .tdst) (T.flatMap triple) = _
      rw [h6]
      simp
    · push Not at ht
      refine ⟨[], ts, by simp, ?_, rfl⟩
      intro t htt v hv
      subst hv
      cases ts with
      | nil => simp at htt
      | cons t' ts =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at htt
        exact ht v ts (by rw [htt])

theorem atom_follow : ∀ (bT bF bI : Bool) (j : Kind),
    canFollow (cond bT (cond bF (cond bI (.num .tgt) (.num .init)) (.num .fin)) (.num .tdst)) j =
      true → j ≠ .tsrc → (bT = true → j ≠ .fin) → (bT = true → bF = true → j ≠ .init) →
      j = .src := by
  decide

theorem split_atom (e : Ex) (s : ℕ) (ts : List Tok)
    (h : Valid e (Tok.num .src s :: ts)) :
    ∃ a rest, Tok.num .src s :: ts = toksAtom a ++ rest ∧
      (∀ t ∈ rest.head?, tokExit t = .disj ∨ tokExit t = .num .src) ∧
      tokLast e (toksAtom a) ∈ preAtom := by
  have h1 := h.cons.2
  obtain ⟨t, ts₂, rfl⟩ := h1.forced (k' := .tgt) (by decide) (by decide)
  have h2 := h1.cons.2
  simp only [tokExit] at h2
  obtain ⟨I, ts₃, rfl, hI⟩ := split_run .init ts₂
  have h3 := h2.drop
  rw [tokLast_run] at h3
  obtain ⟨F, ts₄, rfl, hF⟩ := split_run .fin ts₃
  have h4 := h3.drop
  rw [tokLast_run] at h4
  obtain ⟨T, rest, rfl, hT, hTl⟩ := split_trans _ ts₄ _ le_rfl h4
  have h5 := h4.drop
  rw [hTl] at h5
  refine ⟨⟨s, ⟨I, F, T⟩, t⟩, rest, ?_, ?_, ?_⟩
  · simp only [toksAtom, List.append_assoc, List.cons_append, List.nil_append]
    rfl
  · intro x hx
    have hx' := h5.head x hx
    have hxT := hT x hx
    rcases x with _ | _ | ⟨j, v⟩
    · simp [tokAllowed] at hx'
    · exact Or.inl rfl
    · simp only [tokExit, Ex.num.injEq, reduceCtorEq, false_or]
      have hxF : T.isEmpty = true → j ≠ .fin := fun hT0 hj => by
        rw [List.isEmpty_iff] at hT0
        subst hT0 hj; exact hF _ (by simpa using hx) v rfl
      have hxI : T.isEmpty = true → F.isEmpty = true → j ≠ .init := fun hT0 hF0 hj => by
        rw [List.isEmpty_iff] at hT0 hF0
        subst hT0 hF0 hj; exact hI _ (by simpa using hx) v rfl
      have hxs : j ≠ .tsrc := fun hj => by subst hj; exact hxT v rfl
      have hc : canFollow (cond T.isEmpty (cond F.isEmpty (cond I.isEmpty (.num .tgt) (.num .init))
          (.num .fin)) (.num .tdst)) j = true := by
        cases T <;> cases F <;> cases I <;> simpa [tokAllowed, tokExit] using hx'
      exact atom_follow _ _ _ j hc hxs hxF hxI
  · have : tokLast e (toksAtom ⟨s, ⟨I, F, T⟩, t⟩) =
        if T = [] then (if F = [] then (if I = [] then .num .tgt else .num .init) else .num .fin)
        else .num .tdst := by
      simp only [toksAtom, tokLast_append, tokLast_run]
      rw [show tokLast e [Tok.num .src s, Tok.num .tgt t] = .num .tgt from rfl]
      rw [show (T.flatMap fun t => [Tok.num .tsrc t.1, Tok.num .tlab t.2.1, Tok.num .tdst t.2.2])
        = T.flatMap triple from rfl, hTl]
    rw [this]
    split_ifs <;> decide

theorem split_atoms (n : ℕ) : ∀ (ts : List Tok) (e : Ex), ts.length ≤ n → e ∈ preAtom →
    Valid e ts → (∀ t ∈ ts.head?, tokExit t = .disj ∨ tokExit t = .num .src) →
    ∃ (as : List Problem.Atom) (rest : List Tok), ts = as.flatMap toksAtom ++ rest ∧
      (∀ t ∈ rest.head?, tokExit t = .disj) ∧
      tokLast e (as.flatMap toksAtom) ∈ preAtom := by
  induction n with
  | zero =>
    intro ts e hl he _ _
    have : ts = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨[], [], rfl, by simp, he⟩
  | succ n ih =>
    intro ts e hl he h hh
    cases ts with
    | nil => exact ⟨[], [], rfl, by simp, he⟩
    | cons t ts =>
      rcases hh t rfl with hd | hs
      · exact ⟨[], t :: ts, rfl, by simpa using hd, he⟩
      · rcases t with _ | _ | ⟨j, v⟩
        · simp [tokExit] at hs
        · simp [tokExit] at hs
        · simp only [tokExit, Ex.num.injEq] at hs
          subst hs
          obtain ⟨a, rest, heq, hr, hl'⟩ := split_atom e v ts h
          have hv : Valid (tokLast e (toksAtom a)) rest := by rw [heq] at h; exact h.drop
          have hlen : rest.length ≤ n := by
            have h2 : 2 ≤ (toksAtom a).length := by simp [toksAtom]
            have := congrArg List.length heq
            simp only [List.length_cons, List.length_append] at this hl
            omega
          obtain ⟨as, rest', h1, h2, h3⟩ := ih rest _ hlen hl' hv hr
          refine ⟨a :: as, rest', by rw [heq, h1]; simp, h2, ?_⟩
          rw [List.flatMap_cons, tokLast_append]
          exact h3

theorem crpq_follow : ∀ (b : Bool) (j : Kind),
    canFollow (cond b .disj (.num .out)) j = true → j ≠ .out → j = .src := by
  decide

theorem split_crpqs (n : ℕ) : ∀ (ts : List Tok) (e : Ex), ts.length ≤ n →
    Valid e ts → (∀ t ∈ ts.head?, tokExit t = .disj) →
    ∃ Γ : Problem.Instance, ts = Γ.flatMap toksCRPQ := by
  induction n with
  | zero =>
    intro ts e hl _ _
    have : ts = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨[], rfl⟩
  | succ n ih =>
    intro ts e hl h hh
    cases ts with
    | nil => exact ⟨[], rfl⟩
    | cons t ts₁ =>
      have ht := hh t rfl
      rcases t with _ | _ | ⟨j, v⟩
      · simp [tokExit] at ht
      · have h1 := h.cons.2
        simp only [tokExit] at h1
        obtain ⟨os, ts₂, rfl, hos⟩ := split_run .out ts₁
        have h2 := h1.drop
        rw [tokLast_run] at h2
        have hpre : (if os = [] then Ex.disj else .num .out) ∈ preAtom := by
          split_ifs <;> decide
        have hh2 : ∀ t ∈ ts₂.head?, tokExit t = .disj ∨ tokExit t = .num .src := by
          intro x hx
          have hx' := h2.head x hx
          rcases x with _ | _ | ⟨j, v⟩
          · simp [tokAllowed] at hx'
          · exact Or.inl rfl
          · simp only [tokExit, Ex.num.injEq, reduceCtorEq, false_or]
            have hjo : j ≠ .out := fun hj => by subst hj; exact hos _ hx v rfl
            have hc : canFollow (cond os.isEmpty .disj (.num .out)) j = true := by
              cases os <;> simpa [tokAllowed] using hx'
            exact crpq_follow _ j hc hjo
        obtain ⟨as, rest, rfl, hr, hl'⟩ := split_atoms _ ts₂ _ le_rfl hpre h2 hh2
        have h3 := h2.drop
        obtain ⟨Γ, hΓ⟩ := ih rest _ (by simp at hl; omega) h3 hr
        exact ⟨⟨os, as⟩ :: Γ, by simp [toksCRPQ, hΓ]⟩
      · simp [tokExit] at ht

theorem chainOK_of_getElem {a : Sym} {l : List Sym}
    (h : ∀ i (hi : i + 1 < (a :: l).length), allowed (a :: l)[i] (a :: l)[i + 1] = true) :
    chainOK a l = true := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    simp only [chainOK, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by simp), ih fun i hi => ?_⟩
    have := h (i + 1) (by simpa using hi)
    simp only [List.getElem_cons_succ] at this ⊢
    exact this

/-- Every word of the syntax is the word of an instance. -/
theorem exists_ser_of_syntax (rest : List Sym) (hc : chainOK Sym.start rest = true)
    (hl : lastOK (lastOr Sym.start rest) = true) : ∃ Γ, ser Γ = Sym.start :: rest := by
  have hh : ∀ c ∈ rest.head?, isCont c = false := by
    intro c hc'
    cases rest with
    | nil => simp at hc'
    | cons d rest =>
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc'
      subst hc'
      simp only [chainOK, Bool.and_eq_true] at hc
      rcases d with _ | _ | ⟨k, f, b⟩ <;> try rfl
      cases f
      · simp [allowed] at hc
      · rfl
  obtain ⟨ts, h1, h2, h3⟩ := exists_tokens _ rest Sym.start le_rfl hc hh
  simp only [exitOf] at h2 h3
  have hv : Valid .start ts := ⟨h2, by rw [h3]; exact hl⟩
  have hd : ∀ t ∈ ts.head?, tokExit t = .disj := by
    intro t ht
    have := hv.head t ht
    rcases t with _ | _ | ⟨j, v⟩
    · simp [tokAllowed] at this
    · rfl
    · simp [tokAllowed, canFollow] at this
  obtain ⟨Γ, hΓ⟩ := split_crpqs _ ts _ le_rfl hv hd
  exact ⟨Γ, by rw [ser_eq_cons, ← hΓ, ← h1]⟩

/-- The word of an instance satisfies the syntax of words. -/
theorem ser_syntax (Γ : Problem.Instance) :
    chainOK Sym.start ((Γ.flatMap toksCRPQ).flatMap serTok) = true ∧
      lastOK (lastOr Sym.start ((Γ.flatMap toksCRPQ).flatMap serTok)) = true := by
  obtain ⟨h1, h2⟩ := StepT.flatMap (P := preCRPQ) toksCRPQ Γ (fun γ _ => stepT_crpq γ)
    Sym.start (by decide)
  refine ⟨h1, ?_⟩
  unfold lastOK
  generalize exitOf _ = e at h2
  revert e
  decide

/-! ## The problem -/

/-- The problem on finite structures: the structure is the word structure of
the word `ser Γ` of a yes-instance `Γ` (for the class of queries `q`). -/
def problem (q : Problem.Param) : DecisionProblem (L q) where
  Holds A _ := ∃ Γ, Problem.IsYes q Γ ∧ Spells A (ser Γ)
  iso_invariant φ := exists_congr fun Γ => and_congr Iff.rfl (spells_iff_of_equiv φ (ser Γ))

/-! ## The encoding -/

/-- The relations of the word structure of `w` on its positions. -/
def wordRel (w : List Sym) : ∀ {n}, Rel n → (Fin n → Fin w.length) → Bool
  | _, .lt, x => decide (x 0 < x 1)
  | _, .sym s, x => decide (w.get (x 0) = s)

/-- The encoding of an instance: the word structure of its word `ser Γ`. -/
def encoding (q : Problem.Param) : Encoding (L q) Problem.Instance where
  size := Problem.size
  Univ Γ := Fin (ser Γ).length
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool Γ {_} R x := wordRel (ser Γ) R x
  card_le := Encoding.linear_bound (c := 1) fun Γ => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    have := length_ser_le Γ
    omega
  le_card := Encoding.linear_bound (c := 3) fun Γ => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    have := size_le_length_ser Γ
    omega

theorem encoding_size (q : Problem.Param) : (encoding q).size = Problem.size := rfl

section EncodingFacts

variable (q : Problem.Param) (Γ : Problem.Instance)

theorem encoding_LT (x y : (encoding q).Univ Γ) :
    LT x y ↔ @LT.lt (Fin (ser Γ).length) _ x y := by
  change wordRel (ser Γ) Rel.lt ![x, y] = true ↔ _
  exact decide_eq_true_iff

theorem encoding_IsSym (s : Sym) (x : (encoding q).Univ Γ) :
    IsSym s x ↔ (ser Γ).get x = s := by
  change wordRel (ser Γ) (Rel.sym s) ![x] = true ↔ _
  exact decide_eq_true_iff

theorem encoding_spells : Spells ((encoding q).Univ Γ) (ser Γ) :=
  ⟨Equiv.refl _, encoding_LT q Γ, fun x s => encoding_IsSym q Γ s x⟩

theorem encoding_problem_iff : problem q ((encoding q).Univ Γ) ↔ Problem.IsYes q Γ := by
  constructor
  · rintro ⟨Γ', hy, hs⟩
    have := ser_injective (Spells.unique hs (encoding_spells q Γ))
    rwa [this] at hy
  · exact fun hy => ⟨Γ, hy, encoding_spells q Γ⟩

end EncodingFacts

/-! ## The decoder -/

section Decoder

variable (S : FinPresentation Lang)

/-- The number of elements before `x` in a presented structure. -/
def rank (x : Fin S.card) : ℕ := (Finset.univ.filter fun y => S.relBool ltR ![y, x]).card

/-- The letter carried by an element (the first one found, `start` if
none). -/
def symOf (x : Fin S.card) : Sym := (allSyms.find? fun s => S.relBool (symR s) ![x]).getD .start

/-- The letter carried by an element with `k` elements before it. -/
def atRank (k : ℕ) : Sym :=
  match (List.finRange S.card).find? (fun x => rank S x == k) with
  | some x => symOf S x
  | none => .start

/-- The word read along the order of a presented structure. -/
def candidate : List Sym := (List.range S.card).map (atRank S)

/-- Check that a presented structure is the word structure of `w`, the
position of an element being its rank. -/
def checkWord (w : List Sym) : Bool :=
  decide (w.length = S.card ∧ (∀ x y : Fin S.card, rank S x = rank S y → x = y) ∧
    (∀ x : Fin S.card, rank S x < S.card) ∧
    (∀ x y : Fin S.card, S.relBool ltR ![x, y] = true ↔ rank S x < rank S y) ∧
    (∀ (x : Fin S.card) (s : Sym), S.relBool (symR s) ![x] = true ↔ w[rank S x]? = some s))

/-- The word spelled by a presented structure, if it is a word structure. -/
def readWord : Option (List Sym) :=
  if checkWord S (candidate S) then some (candidate S) else none

theorem rank_eq_natCard (x : Fin S.card) : rank S x = Nat.card {y : Fin S.card // LT y x} := by
  have : {y : Fin S.card // LT y x} = {y // S.relBool ltR ![y, x] = true} := rfl
  rw [this, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

theorem readWord_sound {w : List Sym} (h : readWord S = some w) : Spells (Fin S.card) w := by
  unfold readWord at h
  split at h
  · next hc =>
    cases h
    obtain ⟨hlen, hinj, hlt, hord, hsym⟩ := of_decide_eq_true hc
    set w := candidate S
    let f : Fin S.card → Fin w.length := fun x => ⟨rank S x, hlen ▸ hlt x⟩
    have hb : Function.Bijective f := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun x y hxy => hinj x y (congrArg Fin.val hxy), by simp [hlen]⟩
    refine ⟨Equiv.ofBijective f hb, fun x y => ?_, fun x s => ?_⟩
    · change S.relBool ltR ![x, y] = true ↔ _
      rw [hord]
      rfl
    · change S.relBool (symR s) ![x] = true ↔ _
      rw [hsym, List.getElem?_eq_getElem (hlen ▸ hlt x)]
      simp [f]
  · cases h

theorem readWord_complete {w : List Sym} (h : Spells (Fin S.card) w) : readWord S = some w := by
  obtain ⟨e, hlt, hs⟩ := h
  have hr : ∀ x, rank S x = (e x).val := fun x => by
    rw [rank_eq_natCard, Spells.card_lt hlt]
  have hlen : w.length = S.card := by
    have := Fintype.card_congr e
    simpa using this.symm
  have hcand : candidate S = w := by
    apply List.ext_getElem (by simp [candidate, hlen])
    intro k hk hk'
    simp only [candidate, List.getElem_map, List.getElem_range]
    unfold atRank
    split
    · next x hx =>
      have hxk : (e x).val = k := by
        have := List.find?_some hx
        simpa [hr] using this
      have he : e x = ⟨k, hk'⟩ := Fin.ext hxk
      unfold symOf
      cases hf : allSyms.find? (fun s => S.relBool (symR s) ![x]) with
      | none =>
        exfalso
        have := List.find?_eq_none.mp hf (w.get (e x)) (mem_allSyms _)
        exact this ((hs x _).mpr rfl)
      | some s =>
        have hsx : IsSym s x := by have := List.find?_some hf; exact this
        rw [hs, he] at hsx
        simpa using hsx.symm
    · next hx =>
      exfalso
      have := List.find?_eq_none.mp hx (e.symm ⟨k, hk'⟩) (List.mem_finRange _)
      simp [hr] at this
  have hcheck : checkWord S w = true := by
    refine decide_eq_true ⟨hlen, fun x y hxy => ?_, fun x => ?_, fun x y => ?_, fun x s => ?_⟩
    · rw [hr, hr] at hxy
      exact e.injective (Fin.ext hxy)
    · rw [hr]; have := (e x).isLt; omega
    · rw [hr, hr]
      exact (hlt x y).trans Fin.lt_def
    · rw [hr, List.getElem?_eq_getElem (e x).isLt, Option.some_inj]
      exact hs x s
  unfold readWord
  simp [hcand, hcheck]

/-- The decoder: read the word spelled by the presented structure and parse
it; `none` when the structure is not the word structure of the word of an
instance. -/
def decode : Option Problem.Instance :=
  match readWord S with
  | none => none
  | some w => if ser (parse w) = w then some (parse w) else none

theorem decode_sound (q : Problem.Param) (Γ : Problem.Instance) (h : Γ ∈ decode S) :
    Problem.IsYes q Γ ↔ problem q (Fin S.card) := by
  obtain ⟨w, hr, hs, rfl⟩ : ∃ w, readWord S = some w ∧ ser (parse w) = w ∧ Γ = parse w := by
    unfold decode at h
    split at h
    · cases h
    · next w hr =>
      split at h
      · next hs => exact ⟨w, hr, hs, by simpa using h.symm⟩
      · cases h
  constructor
  · intro hy
    exact ⟨parse w, hy, by rw [hs]; exact readWord_sound S hr⟩
  · rintro ⟨Γ', hy, hsp⟩
    have := readWord_complete S hsp
    rw [hr] at this
    cases this
    rwa [parse_ser]

theorem decode_of_spells {Γ : Problem.Instance} (h : Spells (Fin S.card) (ser Γ)) :
    decode S = some Γ := by
  unfold decode
  rw [readWord_complete S h]
  simp [parse_ser]

end Decoder

/-! ## Well-formedness -/

/-- The formula `⊤` or `⊥`, according to a Boolean. -/
noncomputable def boolF {α : Type} (b : Bool) : Lang.Formula α := if b then ⊤ else ⊥

theorem realize_boolF {α M : Type} [Lang.Structure M] (b : Bool) (v : α → M) :
    (boolF b).Realize v ↔ b = true := by
  cases b <;> simp [boolF]

/-- Well-formedness: the structure is the word structure of a word of the
syntax of instances. There is a position carrying `start`; `lt` is a strict
linear order; every position carries exactly one letter; the first position
carries `start`; the last letter may end a word; any two consecutive letters
are `allowed`. -/
noncomputable def wfSentence (q : Problem.Param) : (L q).Sentence :=
  fo% (∃ x, (symR Sym.start)(x)) ∧
    (∀ x, ¬ ltR(x, x)) ∧
    (∀ x y z, ltR(x, y) ∧ ltR(y, z) → ltR(x, z)) ∧
    (∀ x y, ltR(x, y) ∨ x ≐ y ∨ ltR(y, x)) ∧
    (∀ x, ⋁ s : Sym, (symR s)(x)) ∧
    (∀ x, ⋀ s : Sym, ⋀ t : Sym, (symR s)(x) ∧ (symR t)(x) → !(boolF (s == t))) ∧
    (∀ x, (∀ y, ¬ ltR(y, x)) → (symR Sym.start)(x)) ∧
    (∀ x, (∀ y, ¬ ltR(x, y)) → ⋀ s : Sym, (symR s)(x) → !(boolF (lastOK s))) ∧
    (∀ x y, ltR(x, y) ∧ (∀ z, ¬ (ltR(x, z) ∧ ltR(z, y))) →
      ⋀ s : Sym, ⋀ t : Sym, (symR s)(x) ∧ (symR t)(y) → !(boolF (allowed s t)))

/-- The well-formed structures. -/
noncomputable def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

/-- The condition expressed by `wfSentence`, on the relations of a
structure. -/
def WordSyntax (A : Type) [Lang.Structure A] : Prop :=
  (∃ a : A, IsSym Sym.start a) ∧
    (∀ a : A, ¬ LT a a) ∧
    (∀ a b c : A, LT a b ∧ LT b c → LT a c) ∧
    (∀ a b : A, LT a b ∨ a = b ∨ LT b a) ∧
    (∀ a : A, ∃ s, IsSym s a) ∧
    (∀ (a : A) (s t : Sym), IsSym s a ∧ IsSym t a → (s == t) = true) ∧
    (∀ a : A, (∀ b, ¬ LT b a) → IsSym Sym.start a) ∧
    (∀ a : A, (∀ b, ¬ LT a b) → ∀ s, IsSym s a → lastOK s = true) ∧
    (∀ a b : A, (LT a b ∧ ∀ c, ¬ (LT a c ∧ LT c b)) →
      ∀ s t, IsSym s a ∧ IsSym t b → allowed s t = true)

theorem realize_wfSentence (q : Problem.Param) (A : Type) [Lang.Structure A] :
    A ⊨ wfSentence q ↔ WordSyntax A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_imp, Formula.realize_not, Formula.realize_sup,
    Formula.realize_rel₁, Formula.realize_rel₂, Term.realize_var, Formula.realize_iInf,
    Formula.realize_iSup, Formula.realize_equal, realize_boolF, Sum.elim_inr, Sum.elim_inl,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi,
    Fin.cons_zero, Fin.cons_one, Fin.isValue]
  simp only [← LT.eq_1, ← IsSym.eq_1]
  exact Iff.rfl

/-- A structure spelling a word of the syntax of instances satisfies
`WordSyntax`. -/
theorem wordSyntax_of_spells {A : Type} [Lang.Structure A] (w rest : List Sym) (h : Spells A w)
    (hw : w = Sym.start :: rest) (hc : chainOK Sym.start rest = true)
    (hl : lastOK (lastOr Sym.start rest) = true) : WordSyntax A := by
  obtain ⟨e, hLT, hSym⟩ := h
  subst hw
  have h0 : ∀ x : Fin (Sym.start :: rest).length, x.val = 0 →
      (Sym.start :: rest).get x = Sym.start := fun x hx => by
    obtain ⟨x, hx'⟩ := x
    simp only at hx
    subst hx
    rfl
  refine ⟨⟨e.symm ⟨0, by simp⟩, (hSym _ _).mpr (h0 _ (by simp))⟩, fun a => by simp [hLT],
    fun a b c ⟨h1, h2⟩ => (hLT _ _).mpr (((hLT _ _).mp h1).trans ((hLT _ _).mp h2)),
    fun a b => ?_, fun a => ⟨_, (hSym a _).mpr rfl⟩,
    fun a s t ⟨h1, h2⟩ => by rw [hSym] at h1 h2; rw [← h1, ← h2]; exact beq_self_eq_true _,
    fun a ha => ?_, fun a ha s hs => ?_, fun a b ⟨hab, hbetween⟩ s t ⟨hs, ht⟩ => ?_⟩
  · rw [hLT, hLT]
    rcases lt_trichotomy (e a) (e b) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (e.injective h))
    · exact Or.inr (Or.inr h)
  · rw [hSym]
    apply h0
    by_contra hne
    exact ha (e.symm ⟨0, by simp⟩)
      ((hLT _ _).mpr (by
        rw [Equiv.apply_symm_apply]; exact Fin.lt_def.mpr (show (0 : ℕ) < (e a).val by omega)))
  · rw [hSym] at hs
    subst hs
    have hlast : (e a).val = rest.length := by
      by_contra hne
      have := (e a).isLt
      simp only [List.length_cons] at this
      exact ha (e.symm ⟨(e a).val + 1, by simp; omega⟩)
        ((hLT _ _).mpr (by rw [Equiv.apply_symm_apply]; exact Fin.lt_def.mpr (by simp)))
    have : e a = ⟨rest.length, by simp⟩ := Fin.ext hlast
    rw [this]
    simpa [getElem_length_cons] using hl
  · rw [hSym] at hs ht
    subst hs ht
    have hab' := (hLT _ _).mp hab
    have hb : (e b).val = (e a).val + 1 := by
      by_contra hne
      have hlt := Fin.lt_def.mp hab'
      exact hbetween (e.symm ⟨(e a).val + 1, by have := (e b).isLt; omega⟩)
        ⟨(hLT _ _).mpr (by rw [Equiv.apply_symm_apply]; exact Fin.lt_def.mpr (by simp)),
          (hLT _ _).mpr (by rw [Equiv.apply_symm_apply]; exact Fin.lt_def.mpr (by simp; omega))⟩
    have := chainOK_getElem hc (e a).val (by rw [← hb]; exact (e b).isLt)
    simp only [List.get_eq_getElem]
    convert this using 2
    simp [hb]

/-- A finite structure satisfying `WordSyntax` spells a word of the syntax of
instances. -/
theorem spells_of_wordSyntax {A : Type} [Lang.Structure A] [Finite A] (h : WordSyntax A) :
    ∃ rest, Spells A (Sym.start :: rest) ∧ chainOK Sym.start rest = true ∧
      lastOK (lastOr Sym.start rest) = true := by
  classical
  have := Fintype.ofFinite A
  obtain ⟨⟨a₀, -⟩, hirr, htr, htri, hex, huniq, hfirst, hlast, hsucc⟩ := h
  let rank : A → ℕ := fun x => (Finset.univ.filter fun y => LT y x).card
  have rank_lt : ∀ x y, LT x y → rank x < rank y := fun x y hxy => by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨x, by simp [hxy], by simp [hirr]⟩
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact htr _ _ _ ⟨hz, hxy⟩
  have lt_iff : ∀ x y, LT x y ↔ rank x < rank y := fun x y => by
    refine ⟨rank_lt x y, fun hr => ?_⟩
    rcases htri x y with h | rfl | h
    · exact h
    · omega
    · have := rank_lt _ _ h; omega
  have rank_inj : Function.Injective rank := fun x y hxy => by
    rcases htri x y with h | h | h
    · have := rank_lt _ _ h; omega
    · exact h
    · have := rank_lt _ _ h; omega
  have rank_bound : ∀ x, rank x < Fintype.card A := fun x => by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    exact ⟨x, Finset.mem_univ _, by simp [hirr]⟩
  let n := Fintype.card A
  let f : A → Fin n := fun x => ⟨rank x, rank_bound x⟩
  have hf : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun x y hxy => rank_inj (congrArg Fin.val hxy), by simp [n]⟩
  let e := Equiv.ofBijective f hf
  have he : ∀ x, (e x).val = rank x := fun _ => rfl
  have hrank : ∀ k : Fin n, rank (e.symm k) = k.val := fun k => by
    rw [← he, Equiv.apply_symm_apply]
  let sym : A → Sym := fun x => Classical.choose (hex x)
  have hsym : ∀ x, IsSym (sym x) x := fun x => Classical.choose_spec (hex x)
  have hsym_iff : ∀ x s, IsSym s x ↔ sym x = s := fun x s =>
    ⟨fun hs => (beq_iff_eq.mp (huniq x _ _ ⟨hsym x, hs⟩)), fun h => h ▸ hsym x⟩
  let w : List Sym := List.ofFn fun k : Fin n => sym (e.symm k)
  have hwlen : w.length = n := List.length_ofFn
  have hwi : ∀ i (hi : i < w.length), w[i] = sym (e.symm ⟨i, hwlen ▸ hi⟩) := fun i hi => by
    simp [w]
  have hspells : Spells A w := by
    refine ⟨e.trans (finCongr hwlen.symm), fun x y => ?_, fun x s => ?_⟩
    · rw [lt_iff, Fin.lt_def]
      rfl
    · rw [hsym_iff]
      simp only [Equiv.trans_apply, List.get_eq_getElem, finCongr_apply, Fin.val_cast]
      rw [hwi]
      simp
  have hpos : 0 < w.length := by
    rw [hwlen]; exact Fintype.card_pos_iff.mpr ⟨a₀⟩
  have hw0 : w[0] = Sym.start := by
    rw [hwi, ← hsym_iff]
    apply hfirst
    intro y hy
    have := rank_lt _ _ hy
    rw [hrank] at this
    simp at this
  obtain ⟨c, rest, hw⟩ : ∃ c rest, w = c :: rest := by
    cases hw' : w with
    | nil => rw [hw'] at hpos; simp at hpos
    | cons c rest => exact ⟨c, rest, rfl⟩
  have hc : c = Sym.start := by
    have : w[0] = c := by simp [hw]
    rw [← this, hw0]
  subst hc
  refine ⟨rest, hw ▸ hspells, chainOK_of_getElem fun i hi => ?_, ?_⟩
  · have hi' : i + 1 < w.length := by rw [hw]; exact hi
    have h1 : (Sym.start :: rest)[i] = w[i] := by simp [hw]
    have h2 : (Sym.start :: rest)[i + 1] = w[i + 1] := by simp [hw]
    rw [h1, h2, hwi, hwi]
    refine hsucc _ _ ⟨?_, ?_⟩ _ _ ⟨hsym _, hsym _⟩
    · rw [lt_iff, hrank, hrank]; simp
    · rintro z ⟨hz1, hz2⟩
      have := rank_lt _ _ hz1
      have := rank_lt _ _ hz2
      rw [hrank] at *
      simp only at *
      omega
  · have hl' : rest.length < w.length := by rw [hw]; simp
    rw [← getElem_length_cons]
    have h1 : (Sym.start :: rest)[rest.length] = w[rest.length] := by simp [hw]
    rw [h1, hwi]
    unfold lastOK
    apply hlast _ _ _ (hsym _)
    intro y hy
    have := rank_lt _ _ hy
    have := rank_bound y
    rw [hrank] at *
    simp only [n] at *
    have : w.length = rest.length + 1 := by rw [hw]; simp
    omega

/-- **Well-formedness is exact**: a finite structure is well formed exactly
when it is the word structure of the word of an instance. -/
theorem wellFormed_iff (q : Problem.Param) (A : Type) [Lang.Structure A] [Finite A] :
    wellFormed q A ↔ ∃ Γ, Spells A (ser Γ) := by
  rw [wellFormed, DecisionProblem.ofSentence_holds, realize_wfSentence]
  constructor
  · intro h
    obtain ⟨rest, hs, hc, hl⟩ := spells_of_wordSyntax h
    obtain ⟨Γ, hΓ⟩ := exists_ser_of_syntax rest hc hl
    exact ⟨Γ, hΓ ▸ hs⟩
  · rintro ⟨Γ, hs⟩
    obtain ⟨hc, hl⟩ := ser_syntax Γ
    exact wordSyntax_of_spells (ser Γ) _ hs (ser_eq_cons Γ) hc hl

/-- Every encoding is well formed. -/
theorem wellFormed_encoding (q : Problem.Param) (Γ : Problem.Instance) :
    wellFormed q ((encoding q).Univ Γ) := by
  rw [wellFormed_iff]
  exact ⟨Γ, encoding_spells q Γ⟩

/-! ## Faithfulness and decoding -/

/-- The encoding is faithful: an instance is a yes-instance exactly when its
encoding is a well-formed yes-instance of `problem q`. -/
theorem faithful (q : Problem.Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := fun Γ => by
  rw [DecisionProblem.min_holds]
  exact ⟨fun h => ⟨wellFormed_encoding q Γ, (encoding_problem_iff q Γ).mpr h⟩,
    fun h => (encoding_problem_iff q Γ).mp h.2⟩

/-- The decoder returns an instance on every well-formed presented
structure. -/
theorem decode_total (q : Problem.Param) (S : FinPresentation Lang)
    (hW : wellFormed q (Fin S.card)) : (decode S).isSome := by
  obtain ⟨Γ, hΓ⟩ := (wellFormed_iff q (Fin S.card)).mp hW
  rw [decode_of_spells S hΓ]
  rfl

/-- The decoder returns an instance exactly on the well-formed presented
structures. -/
theorem decode_isSome_iff (q : Problem.Param) (S : FinPresentation Lang) :
    (decode S).isSome ↔ wellFormed q (Fin S.card) := by
  refine ⟨fun h => ?_, decode_total q S⟩
  obtain ⟨Γ, hΓ⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨w, hr, hs, rfl⟩ : ∃ w, readWord S = some w ∧ ser (parse w) = w ∧ Γ = parse w := by
    unfold decode at hΓ
    split at hΓ
    · cases hΓ
    · next w hr =>
      split at hΓ
      · next hs => exact ⟨w, hr, hs, by simpa using hΓ.symm⟩
      · cases hΓ
  exact (wellFormed_iff q _).mpr ⟨parse w, by rw [hs]; exact readWord_sound S hr⟩

/-- The decoding: a presented structure is read as the instance whose word it
spells. -/
def decoding (q : Problem.Param) :
    Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec := decode
  sound S Γ h := decode_sound S q Γ h
  total S _ hW := decode_total q S hW

/-! ## Examples -/

/-- A UCRPQ with two disjuncts: `(x₀, x₅) ← x₀ —A→ x₅ ∧ x₅ —∅→ x₀` and
`(x₃, x₃) ← ⊤`. -/
def example₁ : Problem.Instance :=
  [⟨[0, 5], [⟨0, ⟨[1], [2, 0], [(1, 7, 2), (2, 0, 2)]⟩, 5⟩, ⟨5, ⟨[], [], []⟩, 0⟩]⟩, ⟨[3, 3], []⟩]

/-- The word structure of `ser Γ`, presented with its positions in reverse
order: the element `x` stands for the position `|ser Γ| - 1 - x`. -/
def reversedPres (Γ : Problem.Instance) : FinPresentation Lang where
  card := (ser Γ).length
  relBool := fun {_} R x =>
    match R with
    | Rel.lt => decide ((x 1).val < (x 0).val)
    | Rel.sym s => decide ((ser Γ).getD ((ser Γ).length - 1 - (x 0).val) Sym.start = s)

/-- A presented structure that is not well formed: three positions, all
carrying `start`. -/
def startsOnly : FinPresentation Lang where
  card := 3
  relBool := fun {_} R x =>
    match R with
    | Rel.lt => decide ((x 0).val < (x 1).val)
    | Rel.sym s => decide (s = Sym.start)

#guard (ser example₁).length == 34 && Problem.size example₁ == 38
#guard parse (ser example₁) == example₁
#guard decode (reversedPres example₁) == some example₁
#guard decode (reversedPres []) == some []
#guard decode startsOnly == none

end Spec

/-- **Proposition 3.3**: testing whether a CRPQ, and whether a UCRPQ, is
non-redundant is ExpSpace-complete. For each class of queries `q`, the
well-formed word structures of yes-instances form an EXPSPACE-complete
problem. -/
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.EXPSPACE.Complete (Spec.wellFormed q ⊓ Spec.problem q)
