import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import Coding

/-!
# Encoding of the instances of LearningTreeTransformations (`s = 3`, `r = 2`) as bit strings

An instance (a list of pairs of `ℕ`-labelled ordered trees) is encoded with the standard
encodings of cslib-frontier:

* a tree is first flattened into the list of its nodes in preorder, each node given as the
  token `(label, number of children)` (`Spec.flat`);
* a token is encoded by `encPair encNat encNat` (framed binary label, then binary arity);
* a tree is the `encList` of its tokens (`Spec.encTree`);
* an instance is `encList (encPair encTree encTree)` of its list of pairs (`Spec.enc`).

The encoding length and `Problem.size` are linearly related (`Spec.enc_length_le`,
`Spec.size_le_enc`). The decoder `Spec.dec` reads a code back into the instance
(`Spec.dec_enc`); its recursions that are not structural are written with `Coding.Budget.fix`.
-/

namespace Spec

open Problem Turing.MultiTapeTM

mutual
/-- Preorder list of the nodes of a tree, each node given by its label and its number of
children. -/
def flat : Tree → List (ℕ × ℕ)
  | .node a cs => (a, cs.length) :: flatList cs

/-- Concatenation of the preorder lists `flat` of a list of trees. -/
def flatList : List Tree → List (ℕ × ℕ)
  | [] => []
  | c :: cs => flat c ++ flatList cs
end

@[simp] theorem flat_node (a : ℕ) (cs : List Tree) :
    flat (.node a cs) = (a, cs.length) :: flatList cs := by
  simp [flat]

@[simp] theorem flatList_nil : flatList [] = [] := by simp [flatList]

@[simp] theorem flatList_cons (c : Tree) (cs : List Tree) :
    flatList (c :: cs) = flat c ++ flatList cs := by
  simp [flatList]

mutual
/-- The preorder token list of a tree is uniquely readable: it determines the tree and is
prefix-free. -/
theorem flat_append_inj : ∀ (t t' : Tree) (u u' : List (ℕ × ℕ)),
    flat t ++ u = flat t' ++ u' → t = t' ∧ u = u'
  | .node a cs, .node a' cs', u, u', h => by
    simp only [flat_node, List.cons_append, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, hl⟩, h⟩ := h
    obtain ⟨rfl, rfl⟩ := flatList_append_inj cs cs' u u' hl h
    exact ⟨rfl, rfl⟩

/-- The concatenated token lists of two lists of trees of the same length are uniquely
readable. -/
theorem flatList_append_inj : ∀ (cs cs' : List Tree) (u u' : List (ℕ × ℕ)),
    cs.length = cs'.length → flatList cs ++ u = flatList cs' ++ u' → cs = cs' ∧ u = u'
  | [], [], u, u', _, h => by simpa using h
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | c :: cs, c' :: cs', u, u', hl, h => by
    simp only [flatList_cons, List.append_assoc] at h
    obtain ⟨rfl, h'⟩ := flat_append_inj c c' _ _ h
    obtain ⟨rfl, rfl⟩ := flatList_append_inj cs cs' u u' (by simpa using hl) h'
    exact ⟨rfl, rfl⟩
end

theorem flat_injective : Function.Injective flat := fun t t' h =>
  (flat_append_inj t t' [] [] (by simpa using h)).1

/-- Encoding of a node token `(label, number of children)`: the framed binary label followed by
the binary number of children. -/
def encToken : ℕ × ℕ ↪ List Bool := encPair encNat encNat

/-- Encoding of a tree: the list encoding of its preorder token list `flat`. -/
def encTree : Tree ↪ List Bool :=
  ⟨fun t => encList encToken (flat t), fun _ _ h => flat_injective ((encList encToken).injective h)⟩

/-- Encoding of an instance: the list encoding of its example pairs, a pair being encoded as the
framed encoding of its source tree followed by the encoding of its target tree. -/
def enc : Problem.Instance ↪ List Bool := encList (encPair encTree encTree)

/-! ## Length bounds -/

theorem length_encNat_le_bitLength (n : ℕ) : (encNat n).length ≤ bitLength n := by
  have := length_encNat_le_log2 (le_refl n)
  rw [Nat.log2_eq_log_two] at this
  simpa [bitLength] using this

theorem bitLength_le_length_encNat (n : ℕ) : bitLength n ≤ (encNat n).length + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [bitLength]
  · have h : Nat.log 2 n < Nat.size n := Nat.lt_size.mpr (Nat.pow_log_le_self 2 hn.ne')
    rw [encNat_apply, Nat.size_eq_bits_len]
    simp only [bitLength]
    omega

theorem length_encNat_le_self (k : ℕ) : (encNat k).length ≤ k :=
  length_encNat_le_of_lt_two_pow Nat.lt_two_pow_self

theorem length_encToken (a k : ℕ) :
    (encToken (a, k)).length = 2 * (encNat a).length + 1 + (encNat k).length := by
  simp [encToken, length_frame]

mutual
theorem length_encList_flat_le : ∀ t : Tree,
    (encList encToken (flat t)).length + 2 ≤ 8 * t.size bitLength
  | .node a cs => by
    have ih := length_encList_flatList_le cs
    have h1 := length_encNat_le_bitLength a
    have h2 := length_encNat_le_self cs.length
    have h3 := length_encToken a cs.length
    simp only [flat_node, encList_cons, List.length_append, length_frame, OTree.size]
    omega

theorem length_encList_flatList_le : ∀ cs : List Tree,
    (encList encToken (flatList cs)).length + 2 * cs.length ≤ 8 * OTree.sizeList bitLength cs
  | [] => by simp [OTree.sizeList]
  | c :: cs => by
    have ih₁ := length_encList_flat_le c
    have ih₂ := length_encList_flatList_le cs
    simp only [flatList_cons, encList_append, List.length_append, List.length_cons,
      OTree.sizeList]
    omega
end

mutual
theorem size_le_length_encList_flat : ∀ t : Tree,
    t.size bitLength ≤ (encList encToken (flat t)).length
  | .node a cs => by
    have ih := size_le_length_encList_flatList cs
    have h1 := bitLength_le_length_encNat a
    have h3 := length_encToken a cs.length
    simp only [flat_node, encList_cons, List.length_append, length_frame, OTree.size]
    omega

theorem size_le_length_encList_flatList : ∀ cs : List Tree,
    OTree.sizeList bitLength cs ≤ (encList encToken (flatList cs)).length
  | [] => by simp [OTree.sizeList]
  | c :: cs => by
    have ih₁ := size_le_length_encList_flat c
    have ih₂ := size_le_length_encList_flatList cs
    simp only [flatList_cons, encList_append, List.length_append, OTree.sizeList]
    omega
end

theorem length_encTree (t : Tree) : (encTree t).length = (encList encToken (flat t)).length := rfl

theorem length_enc_cons (p : Tree × Tree) (I : Problem.Instance) :
    (enc (p :: I)).length =
      2 * (2 * (encTree p.1).length + 1 + (encTree p.2).length) + 1 + (enc I).length := by
  simp [enc, length_frame]

theorem size_cons (p : Tree × Tree) (I : Problem.Instance) :
    Problem.size (p :: I) = 1 + p.1.size bitLength + p.2.size bitLength + Problem.size I := by
  simp [Problem.size]

theorem length_enc_le_size (I : Problem.Instance) : (enc I).length ≤ 32 * Problem.size I := by
  induction I with
  | nil => simp [enc, Problem.size]
  | cons p I ih =>
    have h₁ := length_encList_flat_le p.1
    have h₂ := length_encList_flat_le p.2
    rw [length_enc_cons, size_cons, length_encTree, length_encTree]
    omega

theorem size_le_length_enc (I : Problem.Instance) : Problem.size I ≤ (enc I).length := by
  induction I with
  | nil => simp [enc, Problem.size]
  | cons p I ih =>
    have h₁ := size_le_length_encList_flat p.1
    have h₂ := size_le_length_encList_flat p.2
    rw [length_enc_cons, size_cons, length_encTree, length_encTree]
    omega

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d :=
  ⟨32, 1, fun i => by have := length_enc_le_size i; rw [pow_one]; omega⟩

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d :=
  ⟨1, 1, fun i => by have := size_le_length_enc i; rw [pow_one]; omega⟩


/-! ## Decoder

`Spec.dec` reads a bit string back into an instance, layer by layer:

* `Spec.splitFrame` reads the framed word at the start of a word and returns it with what
  follows it;
* `Spec.frames` cuts a word into the framed words it is made of (the inverse of `encList`);
* `Spec.decToken` reads a node token, `Spec.natOfBits` a binary number;
* `Spec.parseStep` reads, from a preorder token list, a given number of trees, returning them
  with the number of tokens read;
* `Spec.decTree` reads a tree, `Spec.decPair` an example pair.
-/

open Coding

/-- The framed word at the start of a word, and what follows it (`none` if the word does not
start with a framed word). -/
def splitFrame : List Bool → Option (List Bool × List Bool)
  | true :: b :: v => (splitFrame v).map fun p => (b :: p.1, p.2)
  | false :: v => some ([], v)
  | _ => none

/-- One step of `Spec.frames`: read a framed word, then the rest; stop when no framed word
can be read. -/
def framesStep (self : List Bool → Budget (List (List Bool))) (w : List Bool) :
    Budget (List (List Bool)) :=
  match splitFrame w with
  | none => pure []
  | some (x, r) => do
    let xs ← self r
    pure (x :: xs)

/-- The list of the framed words of which a word is the concatenation. -/
def frames (w : List Bool) : Option (List (List Bool)) :=
  Budget.run (Budget.fix framesStep w) (w.length + 1)

/-- The number written in binary, least significant bit first, by a word. -/
def natOfBits (w : List Bool) : ℕ := w.foldr Nat.bit 0

/-- Decoding of a node token `(label, number of children)`. -/
def decToken (x : List Bool) : Option (ℕ × ℕ) := do
  let (a, k) ← splitFrame x
  pure (natOfBits a, natOfBits k)

/-- One step of the reading of a preorder token list: `(k, ts)` reads `k` trees from the
start of `ts`, and returns them with the number of tokens read. -/
def parseStep (self : ℕ × List (ℕ × ℕ) → Budget (List Tree × ℕ)) :
    ℕ × List (ℕ × ℕ) → Budget (List Tree × ℕ)
  | (0, _) => pure ([], 0)
  | (_ + 1, []) => Budget.fail
  | (k + 1, (a, m) :: ts) => do
    let (cs, n₁) ← self (m, ts)
    let (rest, n₂) ← self (k, ts.drop n₁)
    pure (.node a cs :: rest, n₁ + n₂ + 1)

/-- Decoding of a tree: its framed tokens, read as one tree in preorder. -/
def decTree (e : List Bool) : Option Tree := do
  let fs ← frames e
  let toks ← fs.mapM decToken
  match Budget.run (Budget.fix parseStep (1, toks)) (2 * toks.length + 1) with
  | some ([t], _) => some t
  | _ => none

/-- Decoding of an example pair: the framed source tree, then the target tree. -/
def decPair (x : List Bool) : Option (Tree × Tree) := do
  let (e₁, e₂) ← splitFrame x
  let t₁ ← decTree e₁
  let t₂ ← decTree e₂
  pure (t₁, t₂)

/-- Decoding of an instance: its framed example pairs. -/
def dec (w : List Bool) : Option Problem.Instance := do
  let fs ← frames w
  fs.mapM decPair

/-! ### Correctness of the decoder -/

theorem splitFrame_frame_append (x u : List Bool) : splitFrame (frame x ++ u) = some (x, u) := by
  induction x with
  | nil => simp [splitFrame]
  | cons b x ih => simp [splitFrame, ih]

theorem splitFrame_nil : splitFrame [] = none := by simp [splitFrame]

theorem framesStep_nil (self : List Bool → Budget (List (List Bool))) :
    framesStep self [] = pure [] := by
  simp [framesStep, splitFrame_nil]

theorem framesStep_frame_append (self : List Bool → Budget (List (List Bool)))
    (x r : List Bool) :
    framesStep self (frame x ++ r) = (do let xs ← self r; pure (x :: xs)) := by
  simp [framesStep, splitFrame_frame_append]

theorem fixAux_framesStep {α : Type} (e : α ↪ List Bool) : ∀ (xs : List α) (k m : ℕ),
    xs.length + 1 ≤ k →
    (Budget.fixAux framesStep k (encList e xs)).raw (xs.length + 1 + m) = some (xs.map e, m)
  | [], k, m, hk => by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [show [].length + 1 + m = m + 1 by simp; omega]
    simp [Budget.raw_fixAux_succ, framesStep_nil]
  | x :: xs, k, m, hk => by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [show (x :: xs).length + 1 + m = (xs.length + 1 + m) + 1 by simp; omega]
    rw [encList_cons, Budget.raw_fixAux_succ, framesStep_frame_append, Budget.raw_bind,
      fixAux_framesStep e xs k m (by simp at hk; omega)]
    simp

theorem frames_encList {α : Type} (e : α ↪ List Bool) (xs : List α) :
    frames (encList e xs) = some (xs.map e) := by
  have hlen : xs.length ≤ (encList e xs).length := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [length_frame]; omega
  unfold frames
  rw [Budget.run_eq_some]
  refine ⟨(encList e xs).length - xs.length, ?_⟩
  rw [Budget.raw_fix, show (encList e xs).length + 1 =
    xs.length + 1 + ((encList e xs).length - xs.length) by omega]
  exact fixAux_framesStep e xs _ _ (by omega)

theorem mapM_map_of_inv {α β : Type} (f : β → Option α) (g : α → β)
    (h : ∀ a, f (g a) = some a) : ∀ xs : List α, (xs.map g).mapM f = some xs
  | [] => rfl
  | x :: xs => by simp [List.mapM_cons, h, mapM_map_of_inv f g h xs]

theorem natOfBits_bits (n : ℕ) : natOfBits n.bits = n := ofBits_bits n

theorem decToken_encToken (p : ℕ × ℕ) : decToken (encToken p) = some p := by
  obtain ⟨a, k⟩ := p
  simp [decToken, encToken, splitFrame_frame_append, natOfBits_bits]

theorem fixAux_parseStep : ∀ (cs : List Tree) (rest : List (ℕ × ℕ)) (k m : ℕ),
    2 * (flatList cs).length + 1 ≤ k →
    (Budget.fixAux parseStep k (cs.length, flatList cs ++ rest)).raw
        (2 * (flatList cs).length + 1 + m) = some ((cs, (flatList cs).length), m)
  | [], rest, k, m, hk => by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [show 2 * (flatList []).length + 1 + m = m + 1 by simp; omega]
    simp [Budget.raw_fixAux_succ, parseStep]
  | .node a ch :: cs, rest, k, m, hk => by
    have e : (flatList (.node a ch :: cs)).length =
        (flatList ch).length + (flatList cs).length + 1 := by
      simp only [flatList_cons, flat_node, List.length_cons, List.length_append]; omega
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [e, show 2 * ((flatList ch).length + (flatList cs).length + 1) + 1 + m =
      (2 * (flatList ch).length + 1 + (2 * (flatList cs).length + 1 + m)) + 1 by omega]
    have h₁ := fixAux_parseStep ch (flatList cs ++ rest) k (2 * (flatList cs).length + 1 + m)
      (by omega)
    have h₂ := fixAux_parseStep cs rest k m (by omega)
    simp only [flatList_cons, flat_node, List.cons_append, List.append_assoc, List.length_cons,
      Budget.raw_fixAux_succ, parseStep, Budget.raw_bind]
    rw [h₁]
    simp only [List.drop_left]
    rw [h₂]
    simp only [Budget.raw_pure]
termination_by cs => (flatList cs).length
decreasing_by
  all_goals simp only [flatList_cons, flat_node, List.length_cons, List.length_append]; omega

theorem decTree_encTree (t : Tree) : decTree (encTree t) = some t := by
  have hp := fixAux_parseStep [t] [] (2 * (flatList [t]).length + 1) 0 le_rfl
  have hf : flatList [t] = flat t := by simp
  rw [hf] at hp
  simp only [List.append_nil, List.length_singleton, Nat.add_zero] at hp
  have hr : Budget.run (Budget.fix parseStep (1, flat t)) (2 * (flat t).length + 1) =
      some ([t], (flat t).length) := by
    rw [Budget.run, Budget.raw_fix, hp]; rfl
  simp [decTree, show encTree t = encList encToken (flat t) from rfl, frames_encList,
    mapM_map_of_inv decToken encToken decToken_encToken, hr]

theorem decPair_encPair (p : Tree × Tree) : decPair (encPair encTree encTree p) = some p := by
  obtain ⟨t₁, t₂⟩ := p
  simp [decPair, splitFrame_frame_append, decTree_encTree]

theorem dec_enc : ∀ i : Problem.Instance, dec (enc i) = some i := by
  intro i
  simp only [dec, show enc i = encList (encPair encTree encTree) i from rfl, frames_encList]
  simp [mapM_map_of_inv decPair (encPair encTree encTree) decPair_encPair]

end Spec

/-- Proposition 7: the decision version of LearningTreeTransformations with `s = 3`, `r = 2`
and binary example trees is NP-hard under polynomial-time many-one reductions, for the encoding
`Spec.enc` of instances. -/
def MainStatement : Prop := Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes i}
