import Problem
import Coding
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# NP-completeness of LearningTreeTransformations with `s = 1`: the statement

The encoding `Spec.enc` of `Problem.Instance` as bit strings, its decoder `Spec.dec`, and the
statement `MainStatement` of Theorem 4, item 1 of Neider, Sabellek, Schmidt, Vehlken and Zeume,
"Learning Tree Pattern Transformations": the decision version of LearningTreeTransformations
with `s ≝ 1` is NP-complete.

A tree is written as its preorder list of tokens `(label, number of children)`; a token is encoded
by `encPair encNat encNat`, a tree by `encList` of its tokens, and an instance by
`encPair (encList (encPair encTree encTree)) encNat` of its list of pairs and its bound `r`.
-/

namespace Spec

open Problem Turing.MultiTapeTM Coding

/-! ### Trees as token lists -/

mutual
/-- Preorder serialization of a tree: each node contributes the token
`(label, number of children)`, followed by the tokens of its children in order. -/
def toks : OTree ℕ → List (ℕ × ℕ)
  | .node a cs => (a, cs.length) :: toksL cs

/-- Concatenated preorder serializations of a list of trees. -/
def toksL : List (OTree ℕ) → List (ℕ × ℕ)
  | [] => []
  | c :: cs => toks c ++ toksL cs
end

/-- One call of the work-list serializer: the work list holds the trees still to be written,
first one first. The call writes the token `(label, number of children)` of the root of the
first tree and replaces that tree by its children. -/
def serializeStep (rec : List (OTree ℕ) → Budget (List (ℕ × ℕ))) :
    List (OTree ℕ) → Budget (List (ℕ × ℕ))
  | [] => pure []
  | .node a cs :: rest => do
    let r ← rec (cs ++ rest)
    pure ((a, cs.length) :: r)

/-- The preorder serialization of a list of trees (`toksL`), computed with a work list on a
budget. -/
def serializeB : List (OTree ℕ) → Budget (List (ℕ × ℕ)) := Budget.fix serializeStep

/-- The preorder serialization of the tree `t` (`toks t`), computed with the budget `n`; the
empty list if the budget does not suffice (it suffices when `n` exceeds the number of nodes of
`t`, `serialize_eq`). -/
def serialize (n : ℕ) (t : OTree ℕ) : List (ℕ × ℕ) :=
  (Budget.run (serializeB [t]) n).getD []

/-! ### Encodings -/

/-- A token `(label, number of children)`: both numbers in binary (`encNat`), as a framed pair. -/
def encTok : ℕ × ℕ ↪ List Bool := encPair encNat encNat

/-- The encoding of the list of example pairs, each tree given by its token list, and of `r`:
the list is framed element by element (`encList`), each element being the framed token list of
the first tree followed by the token list of the second; after framing that list, `r` follows in
binary (`encNat`). -/
def encTokTuple : List (List (ℕ × ℕ) × List (ℕ × ℕ)) × ℕ ↪ List Bool :=
  encPair (encList (encPair (encList encTok) (encList encTok))) encNat

/-- The size of an instance (`Problem.size`), which bounds the number of nodes of each of its
trees; it is the budget of the serialization of the trees. -/
def budget : Instance → ℕ := Problem.size

/-- The encoding of an instance: `encTokTuple` of the list of its example pairs, each tree
replaced by its preorder token list (computed with the budget `size i + 1`, which suffices), and
of `r`. -/
def encode (i : Instance) : List Bool :=
  encTokTuple
    (i.pairs.map (fun p => (serialize (budget i + 1) p.1, serialize (budget i + 1) p.2)), i.r)

/-! ### Decoder -/

/-- Reads a frame: the payload of the frame at the front of the word and the rest of the word. -/
def unframe : List Bool → Option (List Bool × List Bool)
  | false :: rest => some ([], rest)
  | true :: b :: rest => (unframe rest).map (fun q => (b :: q.1, q.2))
  | _ => none

/-- Puts a bit in front of the first word of a list of words. -/
def consHead (b : Bool) : List (List Bool) → List (List Bool)
  | [] => [[b]]
  | f :: fs => (b :: f) :: fs

/-- Reads a concatenation of frames: the list of their payloads. -/
def frames : List Bool → List (List Bool)
  | [] => []
  | false :: rest => [] :: frames rest
  | true :: b :: rest => consHead b (frames rest)
  | [true] => []

/-- Reads a number written in binary, least significant bit first. -/
def decNat : List Bool → ℕ
  | [] => 0
  | b :: l => Nat.bit b (decNat l)

/-- Reads a token `(label, number of children)`. -/
def decTok (w : List Bool) : Option (ℕ × ℕ) :=
  (unframe w).map (fun q => (decNat q.1, decNat q.2))

/-- The state of the machine that builds trees from their tokens: the stack of the trees built
so far, the node being built (its label, the number of children that it still takes from the
stack, and the children taken so far, last one first), and the tokens still to be read. -/
abbrev BState := List (OTree ℕ) × Option (ℕ × ℕ × List (OTree ℕ)) × List (ℕ × ℕ)

/-- One call of the machine that builds trees from tokens read in reversed preorder: a token
`(a, k)` starts a node labelled `a` with `k` children; the children are then taken one by one
from the top of the stack; the finished node is pushed on the stack. With no token left, the
result is the stack. -/
def buildStep (rec : BState → Budget (List (OTree ℕ))) : BState → Budget (List (OTree ℕ))
  | (stack, some (a, 0, acc), ts) => rec (.node a acc.reverse :: stack, none, ts)
  | (c :: stack, some (a, k + 1, acc), ts) => rec (stack, some (a, k, c :: acc), ts)
  | ([], some (_, _ + 1, _), _) => Budget.fail
  | (stack, none, (a, k) :: ts) => rec (stack, some (a, k, []), ts)
  | (stack, none, []) => pure stack

/-- The machine that builds trees from tokens, on a budget. -/
def buildB : BState → Budget (List (OTree ℕ)) := Budget.fix buildStep

/-- The trees built from the token list `ts` (in preorder) with the budget `n`. -/
def build (n : ℕ) (ts : List (ℕ × ℕ)) : Option (List (OTree ℕ)) :=
  Budget.run (buildB ([], none, ts.reverse)) n

/-- Reads a tree: the framed tokens of its preorder serialization. -/
def decTree (w : List Bool) : Option (OTree ℕ) := do
  let ts ← (frames w).mapM decTok
  match build (3 * ts.length + 1) ts with
  | some [t] => some t
  | _ => none

/-- Reads an example pair: the framed encoding of the first tree, then that of the second. -/
def decPair (w : List Bool) : Option (OTree ℕ × OTree ℕ) := do
  let q ← unframe w
  let t₁ ← decTree q.1
  let t₂ ← decTree q.2
  pure (t₁, t₂)

/-- The decoder: reads the framed list of the example pairs, then `r` in binary. -/
def dec (w : List Bool) : Option Instance := do
  let q ← unframe w
  let ps ← (frames q.1).mapM decPair
  pure ⟨ps, decNat q.2⟩

/-! ### The serializer computes `toks` -/

theorem toksL_append (l₁ l₂ : List (OTree ℕ)) : toksL (l₁ ++ l₂) = toksL l₁ ++ toksL l₂ := by
  induction l₁ with
  | nil => simp [toksL]
  | cons c l ih => simp [toksL, ih]

theorem toksL_singleton (t : OTree ℕ) : toksL [t] = toks t := by simp [toksL]

theorem serializeB_fixAux (N : ℕ) : ∀ (ws : List (OTree ℕ)) (k m : ℕ),
    (toksL ws).length = N →
      (Budget.fixAux serializeStep (k + N + 1) ws).raw (m + N + 1) = some (toksL ws, m) := by
  induction N with
  | zero =>
    intro ws k m h
    cases ws with
    | nil => rfl
    | cons t rest => cases t; simp [toksL, toks] at h
  | succ N ih =>
    intro ws k m h
    cases ws with
    | nil => simp [toksL] at h
    | cons t rest =>
      obtain ⟨a, cs⟩ := t
      have h' : (toksL (cs ++ rest)).length = N := by
        simp only [toksL, toks, toksL_append, List.cons_append, List.length_cons,
          List.length_append] at h ⊢
        omega
      rw [show k + (N + 1) + 1 = (k + N + 1) + 1 by omega,
        show m + (N + 1) + 1 = (m + N + 1) + 1 by omega, Budget.raw_fixAux_succ]
      simp only [serializeStep, Budget.raw_bind, ih _ k m h', Budget.raw_pure]
      simp [toksL, toks, toksL_append]

theorem serialize_eq (n : ℕ) (t : OTree ℕ) (h : (toks t).length < n) :
    serialize n t = toks t := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + (toks t).length + 1 := ⟨n - (toks t).length - 1, by omega⟩
  have := serializeB_fixAux (toks t).length [t] k k (by rw [toksL_singleton])
  simp only [serialize, serializeB, Budget.run, Budget.raw_fix, this, toksL_singleton,
    Option.map_some, Option.getD_some]

mutual
theorem toks_length_le : ∀ t : OTree ℕ, (toks t).length ≤ t.size
  | .node a cs => by
    have := toksL_length_le cs
    simp only [toks, List.length_cons, OTree.size]
    omega

theorem toksL_length_le : ∀ cs : List (OTree ℕ), (toksL cs).length ≤ (cs.map OTree.size).sum
  | [] => by simp [toksL]
  | c :: cs => by
    have h1 := toks_length_le c
    have h2 := toksL_length_le cs
    simp only [toksL, List.length_append, List.map_cons, List.sum_cons]
    omega
end

theorem size_le_of_mem {i : Instance} {p : OTree ℕ × OTree ℕ} (hp : p ∈ i.pairs) :
    p.1.size + p.2.size ≤ Problem.size i := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun p : OTree ℕ × OTree ℕ =>
    p.1.size + p.2.size) hp)
  simp only [Problem.size]
  omega

theorem encode_eq (i : Instance) :
    encode i = encTokTuple (i.pairs.map (fun p => (toks p.1, toks p.2)), i.r) := by
  unfold encode
  congr 2
  apply List.map_congr_left
  intro p hp
  have h := size_le_of_mem hp
  have h1 := toks_length_le p.1
  have h2 := toks_length_le p.2
  rw [serialize_eq _ _ (by simp only [budget]; omega),
    serialize_eq _ _ (by simp only [budget]; omega)]

/-! ### The decoder inverts the encoder -/

theorem unframe_frame (x y : List Bool) : unframe (frame x ++ y) = some (x, y) := by
  induction x with
  | nil => simp [frame_nil, unframe]
  | cons b x ih => simp [frame_cons, unframe, ih]

theorem frames_frame (x y : List Bool) : frames (frame x ++ y) = x :: frames y := by
  induction x with
  | nil => simp [frame_nil, frames]
  | cons b x ih => simp [frame_cons, frames, ih, consHead]

theorem frames_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    frames (encList e l) = l.map e := by
  induction l with
  | nil => simp [frames]
  | cons a l ih => simp [encList_cons, frames_frame, ih]

theorem decNat_bits (n : ℕ) : decNat n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [decNat]
  | bit b n h ih => rw [Nat.bits_append_bit n b h, decNat, ih]

theorem decTok_encTok (p : ℕ × ℕ) : decTok (encTok p) = some p := by
  simp [decTok, encTok, encPair_apply, unframe_frame, decNat_bits]

theorem mapM_map_of_inv {α β : Type} (l : List α) (e : α → β) (d : β → Option α)
    (h : ∀ x ∈ l, d (e x) = some x) : (l.map e).mapM d = some l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.mapM_cons, h a (by simp),
      ih (fun x hx => h x (by simp [hx]))]
    rfl

/-- The number of calls of the machine `buildStep` that build a tree from its tokens. -/
def nsteps : OTree ℕ → ℕ
  | .node _ cs => (cs.map nsteps).sum + cs.length + 2

theorem nsteps_node (a : ℕ) (cs : List (OTree ℕ)) :
    nsteps (.node a cs) = (cs.map nsteps).sum + cs.length + 2 := by
  rw [nsteps]

theorem buildStep_none_cons (g : BState → Budget (List (OTree ℕ))) (stack) (a k : ℕ) (ts) :
    buildStep g (stack, none, (a, k) :: ts) = g (stack, some (a, k, []), ts) := rfl

theorem buildStep_pop (g : BState → Budget (List (OTree ℕ))) (c : OTree ℕ) (stack) (a k : ℕ)
    (acc ts) :
    buildStep g (c :: stack, some (a, k + 1, acc), ts) = g (stack, some (a, k, c :: acc), ts) :=
  rfl

theorem buildStep_done (g : BState → Budget (List (OTree ℕ))) (stack) (a : ℕ) (acc ts) :
    buildStep g (stack, some (a, 0, acc), ts) = g (.node a acc.reverse :: stack, none, ts) := by
  rfl

theorem build_pop (a : ℕ) (more : List (ℕ × ℕ)) (stack : List (OTree ℕ)) (j : ℕ) :
    ∀ (cs acc : List (OTree ℕ)) (k m : ℕ),
      (Budget.fixAux buildStep (k + cs.length) (cs ++ stack, some (a, cs.length + j, acc), more)).raw
          (m + cs.length) =
        (Budget.fixAux buildStep k (stack, some (a, j, cs.reverse ++ acc), more)).raw m
  | [], acc, k, m => by simp
  | c :: cs, acc, k, m => by
    rw [List.length_cons, show k + (cs.length + 1) = (k + cs.length) + 1 by omega,
      show m + (cs.length + 1) = (m + cs.length) + 1 by omega,
      show (cs.length + 1) + j = (cs.length + j) + 1 by omega, List.cons_append,
      Budget.raw_fixAux_succ, buildStep_pop, build_pop a more stack j cs (c :: acc) k m]
    simp

mutual
theorem build_tree : ∀ (t : OTree ℕ) (stack : List (OTree ℕ)) (more : List (ℕ × ℕ)) (k m : ℕ),
    (Budget.fixAux buildStep (k + nsteps t) (stack, none, (toks t).reverse ++ more)).raw
        (m + nsteps t) =
      (Budget.fixAux buildStep k (t :: stack, none, more)).raw m
  | .node a cs, stack, more, k, m => by
    have hf := build_forest cs stack ((a, cs.length) :: more) (k + cs.length + 2)
      (m + cs.length + 2)
    rw [show k + cs.length + 2 + (cs.map nsteps).sum = k + nsteps (.node a cs) by
        rw [nsteps_node]; omega,
      show m + cs.length + 2 + (cs.map nsteps).sum = m + nsteps (.node a cs) by
        rw [nsteps_node]; omega] at hf
    rw [toks, List.reverse_cons, List.append_assoc, List.singleton_append, hf,
      show k + cs.length + 2 = (k + cs.length + 1) + 1 by omega,
      show m + cs.length + 2 = (m + cs.length + 1) + 1 by omega,
      Budget.raw_fixAux_succ, buildStep_none_cons,
      show k + cs.length + 1 = (k + 1) + cs.length by omega,
      show m + cs.length + 1 = (m + 1) + cs.length by omega]
    have hp := build_pop a more stack 0 cs [] (k + 1) (m + 1)
    simp only [Nat.add_zero] at hp
    rw [hp, Budget.raw_fixAux_succ, buildStep_done]
    simp

theorem build_forest : ∀ (cs stack : List (OTree ℕ)) (more : List (ℕ × ℕ)) (k m : ℕ),
    (Budget.fixAux buildStep (k + (cs.map nsteps).sum) (stack, none, (toksL cs).reverse ++ more)).raw
        (m + (cs.map nsteps).sum) =
      (Budget.fixAux buildStep k (cs ++ stack, none, more)).raw m
  | [], stack, more, k, m => by simp [toksL]
  | c :: cs, stack, more, k, m => by
    have ht := build_tree c (cs ++ stack) more k m
    have hf := build_forest cs stack ((toks c).reverse ++ more) (k + nsteps c) (m + nsteps c)
    rw [List.map_cons, List.sum_cons, toksL, List.reverse_append, List.append_assoc,
      show k + (nsteps c + (cs.map nsteps).sum) = k + nsteps c + (cs.map nsteps).sum by omega,
      show m + (nsteps c + (cs.map nsteps).sum) = m + nsteps c + (cs.map nsteps).sum by omega,
      hf, ht, List.cons_append]
end

mutual
theorem nsteps_le : ∀ t : OTree ℕ, nsteps t + 1 ≤ 3 * (toks t).length
  | .node a cs => by
    have := nstepsL_le cs
    rw [nsteps_node, toks, List.length_cons]
    omega

theorem nstepsL_le : ∀ cs : List (OTree ℕ),
    (cs.map nsteps).sum + cs.length ≤ 3 * (toksL cs).length
  | [] => by simp [toksL]
  | c :: cs => by
    have h1 := nsteps_le c
    have h2 := nstepsL_le cs
    simp only [List.map_cons, List.sum_cons, List.length_cons, toksL, List.length_append]
    omega
end

theorem build_toks (t : OTree ℕ) : build (3 * (toks t).length + 1) (toks t) = some [t] := by
  have hle := nsteps_le t
  obtain ⟨j, hj⟩ : ∃ j, 3 * (toks t).length + 1 = (j + 1) + nsteps t :=
    ⟨3 * (toks t).length - nsteps t, by omega⟩
  have h := build_tree t [] [] (j + 1) (j + 1)
  rw [List.append_nil] at h
  simp only [build, buildB, Budget.run, Budget.raw_fix, hj, h, Budget.raw_fixAux_succ]
  rfl

theorem decTree_encTree (t : OTree ℕ) : decTree (encList encTok (toks t)) = some t := by
  have h := mapM_map_of_inv (toks t) encTok decTok (fun x _ => decTok_encTok x)
  simp only [decTree, frames_encList, h, Option.bind_eq_bind, Option.bind_some, build_toks]

theorem decPair_enc (p : OTree ℕ × OTree ℕ) :
    decPair (encPair (encList encTok) (encList encTok) (toks p.1, toks p.2)) = some p := by
  simp [decPair, encPair_apply, unframe_frame, decTree_encTree]

theorem dec_encode (i : Instance) : dec (encode i) = some i := by
  rw [encode_eq]
  have h := mapM_map_of_inv i.pairs
    (fun p => encPair (encList encTok) (encList encTok) (toks p.1, toks p.2)) decPair
    (fun p _ => decPair_enc p)
  simp only [encPair_apply, List.mapM_map, Function.comp_def] at h
  simp [dec, encTokTuple, encPair_apply, unframe_frame, frames_encList, Function.comp_def, h,
    decNat_bits]

/-! ### The encoding -/

/-- The encoding of instances of LearningTreeTransformations as bit strings (`encode`; it is
injective since `dec` inverts it). -/
def enc : Instance ↪ List Bool :=
  ⟨encode, fun a b h => Option.some_injective _ (by rw [← dec_encode a, ← dec_encode b, h])⟩

theorem dec_enc : ∀ i : Problem.Instance, Spec.dec (Spec.enc i) = some i := dec_encode

/-! ### The encoding in terms of encoded trees -/

mutual
theorem toks_append_inj :
    ∀ (t t' : OTree ℕ) (x y : List (ℕ × ℕ)), toks t ++ x = toks t' ++ y → t = t' ∧ x = y
  | .node a cs, .node a' cs', x, y, h => by
    simp only [toks, List.cons_append, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, hl⟩, h⟩ := h
    obtain ⟨rfl, rfl⟩ := toksL_append_inj cs cs' x y hl h
    exact ⟨rfl, rfl⟩

theorem toksL_append_inj :
    ∀ (cs cs' : List (OTree ℕ)) (x y : List (ℕ × ℕ)), cs.length = cs'.length →
      toksL cs ++ x = toksL cs' ++ y → cs = cs' ∧ x = y
  | [], [], x, y, _, h => by simpa [toksL] using h
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | c :: cs, c' :: cs', x, y, hl, h => by
    simp only [toksL, List.append_assoc] at h
    obtain ⟨rfl, h'⟩ := toks_append_inj c c' _ _ h
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    obtain ⟨rfl, rfl⟩ := toksL_append_inj cs cs' x y hl h'
    exact ⟨rfl, rfl⟩
end

theorem toks_injective : Function.Injective toks := fun t t' h =>
  (toks_append_inj t t' [] [] (by simpa using h)).1

/-- A tree: the framed list of the tokens of its preorder serialization. -/
def encTree : OTree ℕ ↪ List Bool :=
  ⟨fun t => encList encTok (toks t), fun _ _ h => toks_injective ((encList encTok).injective h)⟩

/-- An instance as the pair of its list of example pairs and its bound `r`. -/
def toTuple (i : Instance) : List (OTree ℕ × OTree ℕ) × ℕ := (i.pairs, i.r)

/-- The encoding of instances in terms of `encTree`: the list of example pairs, each pair encoded
as the framed encoding of its first tree followed by the encoding of its second tree, framed
element by element (`encList`); then, after framing that list, the bound `r` in binary. -/
def encTuple : List (OTree ℕ × OTree ℕ) × ℕ ↪ List Bool :=
  encPair (encList (encPair encTree encTree)) encNat

theorem encList_pairs (l : List (OTree ℕ × OTree ℕ)) :
    encList (encPair (encList encTok) (encList encTok)) (l.map (fun p => (toks p.1, toks p.2))) =
      encList (encPair encTree encTree) l := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [List.map_cons, encList_cons, ih]; rfl

theorem enc_eq (i : Instance) : enc i = encTuple (toTuple i) := by
  show encode i = _
  rw [encode_eq]
  simp only [encTokTuple, encTuple, toTuple, encPair_apply, encList_pairs]

/-! ### Size bounds -/

theorem length_encTok (p : ℕ × ℕ) :
    (encTok p).length = 2 * Nat.size p.1 + 1 + Nat.size p.2 := by
  simp [encTok, Nat.size_eq_bits_len]

theorem size_le_self (n : ℕ) : Nat.size n ≤ n :=
  Nat.size_le.2 n.lt_two_pow_self

theorem one_le_size (t : OTree ℕ) : 1 ≤ t.size := by
  cases t; simp [OTree.size]; omega

mutual
theorem encTree_upper :
    ∀ t : OTree ℕ, (encList encTok (toks t)).length + 2 ≤ 5 * t.size
  | .node a cs => by
    have h := encTreeL_upper cs
    have h1 := size_le_self cs.length
    simp only [toks, encList_cons, List.length_append, length_frame, length_encTok,
      OTree.size] at h ⊢
    omega

theorem encTreeL_upper :
    ∀ cs : List (OTree ℕ), (encList encTok (toksL cs)).length + 2 * cs.length ≤
      5 * (cs.map OTree.size).sum
  | [] => by simp [toksL]
  | c :: cs => by
    have h1 := encTree_upper c
    have h2 := encTreeL_upper cs
    simp only [toksL, encList_append, List.length_append, List.length_cons, List.map_cons,
      List.sum_cons] at h1 h2 ⊢
    omega
end

mutual
theorem encTree_lower :
    ∀ t : OTree ℕ, t.size ≤ (encList encTok (toks t)).length
  | .node a cs => by
    have h := encTreeL_lower cs
    simp only [toks, encList_cons, List.length_append, length_frame, length_encTok,
      OTree.size] at h ⊢
    omega

theorem encTreeL_lower :
    ∀ cs : List (OTree ℕ), (cs.map OTree.size).sum ≤ (encList encTok (toksL cs)).length
  | [] => by simp [toksL]
  | c :: cs => by
    have h1 := encTree_lower c
    have h2 := encTreeL_lower cs
    simp only [toksL, encList_append, List.length_append, List.map_cons, List.sum_cons]
    omega
end

theorem length_encTree_le (t : OTree ℕ) : (encTree t).length ≤ 5 * t.size := by
  have := encTree_upper t
  change (encList encTok (toks t)).length ≤ 5 * t.size
  omega

theorem size_le_length_encTree (t : OTree ℕ) : t.size ≤ (encTree t).length :=
  encTree_lower t

theorem length_encPairs_le (l : List (OTree ℕ × OTree ℕ)) :
    (encList (encPair encTree encTree) l).length ≤
      23 * (l.map (fun p => p.1.size + p.2.size)).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have h1 := length_encTree_le p.1
    have h2 := length_encTree_le p.2
    have h3 := one_le_size p.1
    simp only [encList_cons, List.length_append, length_frame, length_encPair, List.map_cons,
      List.sum_cons]
    omega

theorem size_le_length_encPairs (l : List (OTree ℕ × OTree ℕ)) :
    (l.map (fun p => p.1.size + p.2.size)).sum ≤
      (encList (encPair encTree encTree) l).length := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have h1 := size_le_length_encTree p.1
    have h2 := size_le_length_encTree p.2
    simp only [encList_cons, List.length_append, length_frame, length_encPair, List.map_cons,
      List.sum_cons]
    omega

theorem length_enc (i : Instance) :
    (enc i).length = 2 * (encList (encPair encTree encTree) i.pairs).length + 1 + Nat.size i.r := by
  rw [enc_eq]
  simp only [encTuple, toTuple, length_encPair, encNat_apply, Nat.size_eq_bits_len]

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨46, 1, fun i => ?_⟩
  have h := length_encPairs_le i.pairs
  rw [length_enc]
  simp only [Problem.size, pow_one]
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun i => ?_⟩
  have h := size_le_length_encPairs i.pairs
  rw [length_enc]
  simp only [Problem.size, pow_one]
  omega

end Spec

/-- **Theorem 4, item 1** (Neider, Sabellek, Schmidt, Vehlken, Zeume, "Learning Tree Pattern
Transformations"): the decision version of LearningTreeTransformations with the number of steps
fixed to `s ≝ 1`, with the example pairs and the bound `r` as input, is NP-complete, for the
encoding `Spec.enc` of its instances. -/
def MainStatement : Prop := Cslib.Complexity.NPComplete Spec.enc {i | Problem.IsYes i}
