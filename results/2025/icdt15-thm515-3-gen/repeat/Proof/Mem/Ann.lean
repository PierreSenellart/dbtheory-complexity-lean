import Proof.Mem.Seg
import Spec

/-!
# The annotated string encoding

Each token of `Spec.serialize x` is annotated with its block, its location in the block
(head, tuple slot, or symbol or argument of an atom), its digit index, and the value of its
number.
-/

namespace Mem

open Spec

/-- Locations in a block. -/
inductive Loc where
  | head
  | tup (j : ℕ)
  | sym (a : ℕ)
  | arg (a m : ℕ)
  deriving DecidableEq

/-- Annotations of tokens. -/
structure Ann where
  tok : Tok
  blk : ℕ
  loc : Loc
  dig : ℕ
  val : ℕ

/-- The atom part of a location (`0` for the head and the tuple). -/
def Loc.aid : Loc → ℕ
  | .head => 0
  | .tup _ => 0
  | .sym a => a + 1
  | .arg a _ => a + 1

def numA (k : Kind) (c : Ctx) (n i : ℕ) (l : Loc) : List Ann :=
  (numToks k c n).mapIdx fun d t => ⟨t, i, l, d, n⟩

def headA (k : Kind) (i : ℕ) : Ann := ⟨.head k, i, .head, 0, 0⟩

def tupA (k : Kind) (i : ℕ) : ℕ → List ℕ → List Ann
  | _, [] => []
  | j, n :: t => numA k .tup n i (.tup j) ++ tupA k i (j + 1) t

def argA (k : Kind) (i a : ℕ) : ℕ → List ℕ → List Ann
  | _, [] => []
  | m, n :: t => numA k .arg n i (.arg a m) ++ argA k i a (m + 1) t

def atomA (k : Kind) (i a : ℕ) (at' : Problem.Atom) : List Ann :=
  numA k .sym at'.1 i (.sym a) ++ argA k i a 0 at'.2

def atomsA (k : Kind) (i : ℕ) : ℕ → List Problem.Atom → List Ann
  | _, [] => []
  | a, at' :: ats => atomA k i a at' ++ atomsA k i (a + 1) ats

def blockA (i : ℕ) (kb : Kind × Block) : List Ann :=
  headA kb.1 i :: (tupA kb.1 i 0 kb.2.1 ++ atomsA kb.1 i 0 kb.2.2)

def blocksA : ℕ → List (Kind × Block) → List Ann
  | _, [] => []
  | i, kb :: bs => blockA i kb ++ blocksA (i + 1) bs

/-- The annotated encoding. -/
def ann (x : Problem.Instance) : List Ann := blocksA 0 (toBlocks x)

/-! ### Tokens -/

theorem numA_tok (k : Kind) (c : Ctx) (n i : ℕ) (l : Loc) :
    (numA k c n i l).map Ann.tok = numToks k c n := by
  apply List.ext_getElem (by simp [numA])
  intro j h1 h2
  simp [numA]

theorem tupA_tok (k : Kind) (i : ℕ) : ∀ j t, (tupA k i j t).map Ann.tok = t.flatMap (numToks k .tup)
  | _, [] => rfl
  | j, n :: t => by simp [tupA, numA_tok, tupA_tok k i (j + 1) t]

theorem argA_tok (k : Kind) (i a : ℕ) : ∀ m t, (argA k i a m t).map Ann.tok = t.flatMap (numToks k .arg)
  | _, [] => rfl
  | m, n :: t => by simp [argA, numA_tok, argA_tok k i a (m + 1) t]

theorem atomA_tok (k : Kind) (i a : ℕ) (at' : Problem.Atom) :
    (atomA k i a at').map Ann.tok = atomToks k at' := by
  simp [atomA, atomToks, numA_tok, argA_tok]

theorem atomsA_tok (k : Kind) (i : ℕ) : ∀ a ats, (atomsA k i a ats).map Ann.tok =
    ats.flatMap (atomToks k)
  | _, [] => rfl
  | a, at' :: ats => by simp [atomsA, atomA_tok, atomsA_tok k i (a + 1) ats]

theorem blockA_tok (i : ℕ) (kb : Kind × Block) : (blockA i kb).map Ann.tok = blockToks kb.1 kb.2 := by
  simp [blockA, blockToks, headA, tupA_tok, atomsA_tok]

theorem blocksA_tok : ∀ i bs, (blocksA i bs).map Ann.tok = blocksToks bs
  | _, [] => rfl
  | i, kb :: bs => by simp [blocksA, blockA_tok, blocksA_tok (i + 1) bs, blocksToks]

theorem ann_tok (x : Problem.Instance) : (ann x).map Ann.tok = serialize x := blocksA_tok 0 _

theorem length_ann (x : Problem.Instance) : (ann x).length = (serialize x).length := by
  rw [← ann_tok, List.length_map]

/-! ### Token predicates -/

def isHd : Tok → Bool
  | .head _ => true
  | _ => false

def isLd : Tok → Bool
  | .lead _ _ _ => true
  | _ => false

def isTupLd : Tok → Bool
  | .lead _ .tup _ => true
  | _ => false

def isSymLd : Tok → Bool
  | .lead _ .sym _ => true
  | _ => false

def isArgLd : Tok → Bool
  | .lead _ .arg _ => true
  | _ => false

/-- Starts of blocks, of atom segments, of numbers. -/
def startB (a : Ann) : Bool := isHd a.tok
def startA (a : Ann) : Bool := isHd a.tok || isSymLd a.tok
def startN (a : Ann) : Bool := isHd a.tok || isLd a.tok

end Mem
