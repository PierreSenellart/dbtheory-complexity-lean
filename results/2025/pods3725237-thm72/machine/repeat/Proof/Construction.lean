import Proof.Sym
import Proof.PartA

/-!
# The automata encoding runs of an exponential-space machine

A run of the machine `M` on the input `x` is encoded by the word

  `▷ C₀ H₀ C₁ H₁ ⋯ C_T H_T`

where `H_t` is the header of the configuration at time `t` and `C_t` lists its `S = 2 ^ N`
work cells, each as a content letter followed by the `N` bits (least significant first) of the
cell number. The cell number `v` stands for position `v - 2 ^ (N - 1)` of every work tape.

* `K` checks the initial configuration and that the last header is accepting.
* The chains `F` describe errors that a single polynomial-size automaton can detect: wrong
  block structure, wrong counters, wrong header transitions, wrong symbols read.
* The chains `G j` describe a wrong cell update between two consecutive configurations at the
  cells with the same number, comparing only bit `j` of the two cell numbers. A factor lies in
  all the `G j` exactly when the cell numbers agree.

As in the paper (Proposition 6.1, from Figueira's Lemma 8), the instance asks whether every
word of `K` has a factor in `⋂ⱼ (G j ∪ F)`.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PartB

open Turing Chains Ltr

variable {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

/-! ## Letter classes -/

/-- Predicates on letters. -/
abbrev Pred (k : ℕ) (Q : Type) := Ltr k Q → Prop

def IsBit : Pred k Q
  | .bit _ => True
  | _ => False

def IsContent : Pred k Q
  | .content _ => True
  | _ => False

def IsHeader : Pred k Q
  | .header _ => True
  | _ => False

def IsStart : Pred k Q
  | .start => True
  | _ => False

/-- Delimiters of configurations: the start marker and headers. -/
def IsDelim : Pred k Q := fun s => IsStart s ∨ IsHeader s

/-- Letters inside a configuration. -/
def IsInner : Pred k Q := fun s => IsBit s ∨ IsContent s

def pFalse : Pred k Q := fun _ => False

/-- Steps reading exactly one letter of each class, with no loops. -/
def fixedS (ps : List (Pred k Q)) : List (Pred k Q × Pred k Q) := ps.map fun p => (p, pFalse)

/-! ## The machine-dependent functions -/

section Machine

variable (M : MultiTapeTM k Bool Q) (x : List Bool)

/-- The successor of the state, input head position and output view recorded in a header. -/
noncomputable def hstep (h : Hdr k Q) : Option Q × ℕ × OutView :=
  match h.state with
  | none => (none, h.ip, h.out)
  | some q =>
    let a := M.tr q (inputAt x h.ip) h.reads
    (a.state, moveInputPosNat x.length h.ip a.inputTape, h.out.push a.output)

/-- The content of a cell after a step, from the header of the configuration and the contents of
the cell and its left and right neighbours (`none` at the ends of the window). -/
noncomputable def upd (h : Hdr k Q) (L : Option (Content k)) (c : Content k)
    (R : Option (Content k)) : Content k :=
  match h.state with
  | none => c
  | some q =>
    let a := M.tr q (inputAt x h.ip) h.reads
    fun i =>
      (if (c i).2 then ((a.workTapes i).1).getD (c i).1 else (c i).1,
       decide (((a.workTapes i).2 = 0 ∧ (c i).2 = true) ∨
         ((a.workTapes i).2 = 1 ∧ ∃ l, L = some l ∧ (l i).2 = true) ∨
         ((a.workTapes i).2 = -1 ∧ ∃ r, R = some r ∧ (r i).2 = true)))

/-- The initial header. -/
def h0 : Hdr k Q := ⟨some M.q₀, 1, .empty, fun _ => none⟩

end Machine

/-- A blank cell without a head. -/
def blank0 : Content k := fun _ => (none, false)

/-- A blank cell with every head. -/
def blank1 : Content k := fun _ => (none, true)

/-- Accepting headers. -/
def IsAcc : Pred k Q := fun s => ∃ h : Hdr k Q, s = .header h ∧ h.state = none ∧ h.out = .one true

/-! ## The chains over letters -/

section Chains

variable (M : MultiTapeTM k Bool Q) (x : List Bool) (N : ℕ)

/-- The chain `K`. -/
def kSteps : List (Pred k Q × Pred k Q) :=
  [(fun s => s = .start, fun s => IsBit s ∨ s = .content blank0),
   (fun s => s = .content blank1, pFalse)] ++
  fixedS (List.replicate (N - 1) (fun s => s = .bit false)) ++
  [(fun s => s = .bit true, fun s => IsBit s ∨ s = .content blank0),
   (fun s => s = .header (h0 M), fun s => IsBit s ∨ IsContent s ∨ IsHeader s),
   (IsAcc, pFalse)]

/-- Bad structure: a delimiter not followed by a content. -/
def fS1 : List (Pred k Q × Pred k Q) := fixedS [IsDelim, fun s => ¬ IsContent s]

/-- Bad structure: a content followed by fewer than `N` bits. -/
def fS2 (i : ℕ) : List (Pred k Q × Pred k Q) :=
  fixedS ([IsContent] ++ List.replicate i IsBit ++ [fun s => ¬ IsBit s])

/-- Bad structure: a content followed by more than `N` bits, or by the start marker. -/
def fS3 : List (Pred k Q × Pred k Q) :=
  fixedS ([IsContent] ++ List.replicate N IsBit ++ [fun s => IsBit s ∨ IsStart s])

/-- Bad counter: the first cell of a configuration is not numbered `0`. -/
def fC1 (i : ℕ) : List (Pred k Q × Pred k Q) :=
  fixedS ([IsDelim, IsContent] ++ List.replicate i IsBit ++ [fun s => s = .bit true])

/-- Bad counter: the last cell of a configuration is not numbered `2 ^ N - 1`. -/
def fC2 (i : ℕ) : List (Pred k Q × Pred k Q) :=
  fixedS ([IsContent] ++ List.replicate i IsBit ++ [fun s => s = .bit false] ++
    List.replicate (N - 1 - i) IsBit ++ [IsHeader])

/-- Bad counter: a cell numbered `2 ^ N - 1` followed by a cell. -/
def fOv : List (Pred k Q × Pred k Q) :=
  fixedS ([IsContent] ++ List.replicate N (fun s => s = .bit true) ++ [IsContent])

/-- Bad increment, when bit `i` is the lowest zero bit: bit `j < i` of the next number is `1`. -/
def fIncA (i j : ℕ) : List (Pred k Q × Pred k Q) :=
  fixedS ([IsContent] ++ List.replicate i (fun s => s = .bit true) ++ [fun s => s = .bit false] ++
    List.replicate (N - 1 - i) IsBit ++ [IsContent] ++ List.replicate j IsBit ++
    [fun s => s = .bit true])

/-- Bad increment, when bit `i` is the lowest zero bit: bit `i` of the next number is `0`. -/
def fIncB (i : ℕ) : List (Pred k Q × Pred k Q) :=
  fixedS ([IsContent] ++ List.replicate i (fun s => s = .bit true) ++ [fun s => s = .bit false] ++
    List.replicate (N - 1 - i) IsBit ++ [IsContent] ++ List.replicate i IsBit ++
    [fun s => s = .bit false])

/-- Bad increment, when bit `i` is the lowest zero bit: bit `j > i` changes. -/
def fIncC (i j : ℕ) (β : Bool) : List (Pred k Q × Pred k Q) :=
  fixedS ([IsContent] ++ List.replicate i (fun s => s = .bit true) ++ [fun s => s = .bit false] ++
    List.replicate (j - i - 1) IsBit ++ [fun s => s = .bit β] ++ List.replicate (N - 1 - j) IsBit ++
    [IsContent] ++ List.replicate j IsBit ++ [fun s => s = .bit (!β)])

/-- Bad symbol read by head `i` (declared `≠ σ` while the cell under the head holds `σ`). -/
def fRead (i : Fin k) (σ : Option Bool) : List (Pred k Q × Pred k Q) :=
  [(fun s => ∃ c : Content k, s = .content c ∧ (c i).2 = true ∧ (c i).1 = σ, IsInner),
   (fun s => ∃ h : Hdr k Q, s = .header h ∧ h.reads i ≠ σ, pFalse)]

/-- Bad header transition from the header `h`. -/
def fHdr (h : Hdr k Q) : List (Pred k Q × Pred k Q) :=
  [(fun s => s = .header h, IsInner),
   (fun s => ∃ h' : Hdr k Q, s = .header h' ∧ (h'.state, h'.ip, h'.out) ≠ hstep M x h, pFalse)]

/-- Left part of a cell-update error: the left neighbour and its bits, or a delimiter. -/
def leftS (L : Option (Content k)) : List (Pred k Q × Pred k Q) :=
  match L with
  | some cl => fixedS ([fun (s : Ltr k Q) => s = .content cl] ++ List.replicate N IsBit)
  | none => fixedS [IsDelim]

/-- Bits of a cell number with bit `j` equal to `β`. -/
def bitsS (j : ℕ) (β : Bool) : List (Pred k Q × Pred k Q) :=
  fixedS (List.replicate j IsBit ++ [fun s => s = .bit β] ++ List.replicate (N - 1 - j) IsBit)

/-- Right part of a cell-update error: the right neighbour or not, then the header. -/
def rightS (h : Hdr k Q) (R : Option (Content k)) : List (Pred k Q × Pred k Q) :=
  match R with
  | some cr => [(fun (s : Ltr k Q) => s = .content cr, IsInner),
      (fun (s : Ltr k Q) => s = .header h, IsInner)]
  | none => [(fun (s : Ltr k Q) => s = .header h, IsInner)]

/-- A cell-update error comparing bit `j` of the cell numbers. -/
def gSteps (j : ℕ) (β : Bool) (L : Option (Content k)) (cv : Content k) (R : Option (Content k))
    (h : Hdr k Q) : List (Pred k Q × Pred k Q) :=
  leftS N L ++ [(fun s => s = .content cv, pFalse)] ++ bitsS N j β ++ rightS h R ++
    [(fun s => ∃ c' : Content k, s = .content c' ∧ c' ≠ upd M x h L cv R, pFalse)] ++ bitsS N j β

/-- All valid headers. -/
noncomputable def allHdrs (k : ℕ) (Q : Type) [Fintype Q] (n : ℕ) : List (Hdr k Q) :=
  (List.range (n + 2)).flatMap fun ip => (allCores k Q).map fun c => Hdr.ofCore c ip

/-- Optional contents. -/
noncomputable def optContents (k : ℕ) : List (Option (Content k)) :=
  none :: (allContents k).map some

/-- All the `F` chains, as steps over letters. -/
noncomputable def fSpecs : List (List (Pred k Q × Pred k Q)) :=
  [fS1, fS3 N, fOv N] ++
  (List.range N).map fS2 ++
  (List.range N).map fC1 ++
  (List.range N).map (fC2 N) ++
  (List.range N).map fIncB' ++
  (List.range N).flatMap (fun i => (List.range i).map (fIncA N i)) ++
  (List.range N).flatMap (fun i => (List.range N).flatMap fun j =>
    if i < j then [fIncC N i j false, fIncC N i j true] else []) ++
  (Finset.univ : Finset (Fin k)).toList.flatMap (fun i => [fRead i none, fRead i (some false),
    fRead i (some true)]) ++
  (allHdrs k Q x.length).map (fHdr M x)
where fIncB' (i : ℕ) := fIncB N i

/-- All the `G j` chains, as steps over letters. -/
noncomputable def gSpecs (j : ℕ) : List (List (Pred k Q × Pred k Q)) :=
  [false, true].flatMap fun β => (optContents k).flatMap fun L => (allContents k).flatMap fun cv =>
    (optContents k).flatMap fun R => (allHdrs k Q x.length).map fun h =>
      gSteps M x N j β L cv R h

/-! ## The automata -/

/-- The stride of the chain blocks. -/
def stride (N : ℕ) : ℕ := 4 * N + 10

/-- The automaton `K`. -/
noncomputable def autK : Problem.NFAData :=
  union (stride N) [schain x.length pFalse (kSteps M N)]

/-- The automaton `G j ∪ F`. -/
noncomputable def autL (j : ℕ) : Problem.NFAData :=
  union (stride N) ((gSpecs M x N j ++ fSpecs M x N).map (schain x.length pFalse))

/-- The automata `G j ∪ F` for `j < N`. -/
noncomputable def autLs : List Problem.NFAData := (List.range N).map (autL M x N)

/-- The alphabet size. -/
noncomputable def alpha (k : ℕ) (Q : Type) [Fintype Q] (x : List Bool) : ℕ := n₀ k Q x.length

/-- **The reduction**, from a machine and an input to an instance of variable minimization. -/
noncomputable def reduce : Problem.Instance :=
  PartA.inst (alpha k Q x) (autK M x N) (autLs M x N)

end Chains

end PartB
