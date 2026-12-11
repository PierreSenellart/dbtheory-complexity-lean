import Problem
import Coding
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits

/-!
# Statement of Proposition 5 (Neider, Sabellek, Schmidt, Vehlken, Zeume)

An encoding `Spec.enc` of the instances of `Problem` (LearningTreeTransformations, decision
version, `s = 1`, binary trees over a binary alphabet) as bit strings, its polynomial relation to
`Problem.size`, and the statement `MainStatement` that the set of yes-instances is NP-hard.

## The encoding

* A tree `node a [c₁, …, cₖ]` is written in preorder with explicit brackets:
  `true, a, ⟨c₁⟩, …, ⟨cₖ⟩, false`, where `⟨cⱼ⟩` is the encoding of `cⱼ`. The bit `true` opens a
  node, the next bit is its label, and `false` closes it, so each node takes exactly 3 bits.
* An instance with pairs `(t₁, t₁⋆), …, (tₙ, tₙ⋆)` and bound `r` is encoded as
  `⟨t₁⟩ ⟨t₁⋆⟩ ⋯ ⟨tₙ⟩ ⟨tₙ⋆⟩ false ⟨r⟩`, where `⟨r⟩ = Turing.MultiTapeTM.encNat r = r.bits` is the
  binary representation of `r`, least significant bit first, with no leading zeros.

## The decoder

`Spec.dec` inverts `Spec.enc` (`Spec.dec_enc`). It parses the list of trees at the start of the
word with `parseForest`, a recursion written with `Coding.Budget.fix` and run with a budget of
recursive calls equal to the length of the word, checks the separator bit `false`, pairs up the
trees (`unpairTrees`), and reads `r` from the rest of the word (`bitsToNat`).
-/

namespace Spec

open Problem Problem.OTree

mutual
/-- Bracketed preorder encoding of a tree over `Bool`: `true`, the root label, the encodings of
the children in order, then `false`. -/
def encTree : OTree Bool → List Bool
  | .node a cs => true :: a :: (encForest cs ++ [false])

/-- Concatenation of the encodings of the trees of a list. -/
def encForest : List (OTree Bool) → List Bool
  | [] => []
  | t :: ts => encTree t ++ encForest ts
end

/-- The trees of a list of example pairs, in order: `t₁, t₁⋆, …, tₙ, tₙ⋆`. -/
def pairTrees : List (STree × STree) → List STree
  | [] => []
  | p :: ps => p.1 :: p.2 :: pairTrees ps

/-- The bit string of an instance: the encodings of all its trees (`t₁, t₁⋆, …, tₙ, tₙ⋆`),
the separator bit `false`, and the binary representation `encNat r` of the bound `r`. -/
def encode (I : Instance) : List Bool :=
  encForest (pairTrees I.pairs) ++ false :: Turing.MultiTapeTM.encNat I.r

/-! ## Injectivity -/

mutual
/-- The tree encoding is prefix-free: a tree encoding followed by any bits determines the tree
and the remaining bits. -/
theorem encTree_append_inj : ∀ (t t' : OTree Bool) (r r' : List Bool),
    encTree t ++ r = encTree t' ++ r' → t = t' ∧ r = r'
  | .node a cs, .node a' cs', r, r', h => by
    simp only [encTree, List.cons_append, List.append_assoc, List.nil_append,
      List.cons.injEq] at h
    obtain ⟨-, ha, hf⟩ := h
    obtain ⟨hc, hr⟩ := encForest_append_inj cs cs' r r' hf
    exact ⟨by rw [ha, hc], hr⟩

/-- A forest encoding followed by the bit `false` determines the forest and the remaining
bits. -/
theorem encForest_append_inj : ∀ (cs cs' : List (OTree Bool)) (r r' : List Bool),
    encForest cs ++ false :: r = encForest cs' ++ false :: r' → cs = cs' ∧ r = r'
  | [], [], r, r', h => by simpa [encForest] using h
  | [], .node a cs :: _, r, r', h => by simp [encForest, encTree] at h
  | .node a cs :: _, [], r, r', h => by simp [encForest, encTree] at h
  | c :: cs, c' :: cs', r, r', h => by
    simp only [encForest, List.append_assoc] at h
    obtain ⟨hc, ht⟩ := encTree_append_inj c c' _ _ h
    obtain ⟨hcs, hr⟩ := encForest_append_inj cs cs' r r' ht
    exact ⟨by rw [hc, hcs], hr⟩
end

/-- The list of pairs is determined by the list of its trees. -/
theorem pairTrees_injective : Function.Injective pairTrees := by
  intro l l' h
  induction l generalizing l' with
  | nil => cases l' <;> simp_all [pairTrees]
  | cons p ps ih =>
    cases l' with
    | nil => simp [pairTrees] at h
    | cons p' ps' =>
      simp only [pairTrees, List.cons.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      rw [Prod.ext h1 h2, ih h3]

/-- The encoding of instances is injective. -/
theorem encode_injective : Function.Injective encode := by
  rintro ⟨ps, r⟩ ⟨ps', r'⟩ h
  obtain ⟨h1, h2⟩ := encForest_append_inj _ _ _ _ h
  have h1' : ps = ps' := pairTrees_injective h1
  have h2' : r = r' := Turing.MultiTapeTM.encNat.injective h2
  rw [h1', h2']

/-- The encoding of instances as bit strings (see the module docstring). -/
def enc : Problem.Instance ↪ List Bool := ⟨encode, encode_injective⟩

/-! ## Length -/

mutual
/-- A tree is encoded with 3 bits per node. -/
theorem length_encTree : ∀ t : OTree Bool, (encTree t).length = 3 * numNodes t
  | .node a cs => by
    simp only [encTree, List.length_cons, List.length_append, List.length_nil,
      length_encForest cs, numNodes]
    ring

/-- A forest is encoded with 3 bits per node. -/
theorem length_encForest : ∀ cs : List (OTree Bool), (encForest cs).length = 3 * numNodesList cs
  | [] => by simp [encForest, numNodesList]
  | t :: ts => by
    simp only [encForest, List.length_append, length_encTree t, length_encForest ts,
      numNodesList]
    ring
end

/-- The trees of the pairs take 3 bits per node. -/
theorem length_encForest_pairTrees (ps : List (STree × STree)) :
    (encForest (pairTrees ps)).length =
      3 * (ps.map fun p => numNodes p.1 + numNodes p.2).sum := by
  induction ps with
  | nil => simp [pairTrees, encForest]
  | cons p ps ih =>
    simp only [pairTrees, encForest, List.length_append, length_encTree, List.map_cons,
      List.sum_cons] at ih ⊢
    rw [ih]
    ring

/-- Exact length of the encoding of an instance: 3 bits per node, the separator bit, and the
`Nat.size r` bits of `r`. -/
theorem length_enc (I : Problem.Instance) :
    (enc I).length = 3 * (I.pairs.map fun p => numNodes p.1 + numNodes p.2).sum + 1 +
      Nat.size I.r := by
  change (encode I).length = _
  simp only [encode, List.length_append, List.length_cons, length_encForest_pairTrees,
    Turing.MultiTapeTM.encNat_apply, ← Nat.size_eq_bits_len]
  ring

/-- The encoding has length linear in `Problem.size`. -/
theorem enc_length_le :
    ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d :=
  ⟨3, 1, fun i => by rw [length_enc]; simp only [Problem.size, pow_one]; omega⟩

/-- `Problem.size` is at most the length of the encoding. -/
theorem size_le_enc :
    ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d :=
  ⟨1, 1, fun i => by rw [length_enc]; simp only [Problem.size, pow_one]; omega⟩

/-! ## Decoding -/

/-- One step of the parser of a list of trees, for `Coding.Budget.fix`. On a word that starts
with `true, a`, it parses the children (a list of trees, by the recursive call `rec`), checks
that the bit after them is the closing bit `false`, parses the trees that follow (by a second
recursive call), and returns the list `node a cs :: ts` with the number of bits read. On any
other word it returns the empty list and reads nothing. -/
def parseStep (rec : List Bool → Coding.Budget (List (OTree Bool) × ℕ)) :
    List Bool → Coding.Budget (List (OTree Bool) × ℕ)
  | true :: a :: rest => do
    let (cs, k) ← rec rest
    match rest.drop k with
    | false :: _ => do
      let (ts, m) ← rec (rest.drop (k + 1))
      pure (.node a cs :: ts, k + m + 3)
    | _ => Coding.Budget.fail
  | _ => pure ([], 0)

/-- The parser of a list of trees encoded by `encForest`: the list of trees at the start of the
word, and the number of bits that they take. -/
def parseForest (l : List Bool) : Coding.Budget (List (OTree Bool) × ℕ) :=
  Coding.Budget.fix parseStep l

/-- The list of pairs `(t₁, t₁⋆), …, (tₙ, tₙ⋆)` from the list `t₁, t₁⋆, …, tₙ, tₙ⋆`
(inverse of `pairTrees`); `none` for a list of odd length. -/
def unpairTrees : List STree → Option (List (STree × STree))
  | [] => some []
  | t :: t' :: ts =>
    match unpairTrees ts with
    | some ps => some ((t, t') :: ps)
    | none => none
  | [_] => none

/-- The number whose binary representation, least significant bit first, is the word
(inverse of `Nat.bits`). -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => Nat.bit b (bitsToNat bs)

/-- The decoder: parses the list of trees at the start of the word, with a budget of recursive
calls equal to the length of the word, checks that the separator bit `false` follows, pairs up
the trees, and reads `r` from the rest of the word. -/
def dec (l : List Bool) : Option Problem.Instance :=
  match (parseForest l).run l.length with
  | some (ts, k) =>
    match l.drop k with
    | false :: rest =>
      match unpairTrees ts with
      | some ps => some ⟨ps, bitsToNat rest⟩
      | none => none
    | _ => none
  | none => none

/-- The number of recursive calls that the parser makes on the encoding of a list of trees. -/
def parseCalls (cs : List (OTree Bool)) : ℕ := 2 * numNodesList cs + 1

/-- On the encoding of a list of trees `cs` followed by `false`, the parser with a recursion
depth and a budget of at least `parseCalls cs` returns `cs` and the length of its encoding, and
spends exactly `parseCalls cs` units of the budget. -/
theorem parseStep_fixAux : ∀ (cs : List (OTree Bool)) (k n : ℕ) (r : List Bool),
    parseCalls cs ≤ k → parseCalls cs ≤ n →
    (Coding.Budget.fixAux parseStep k (encForest cs ++ false :: r)).raw n =
      some ((cs, (encForest cs).length), n - parseCalls cs)
  | [], k, n, r, hk, hn => by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [parseCalls] at hk; omega⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp [parseCalls] at hn; omega⟩
    simp [encForest, parseStep, parseCalls, numNodesList]
  | .node a cs :: ts, k, n, r, hk, hn => by
    have hc : parseCalls (.node a cs :: ts) = 1 + parseCalls cs + parseCalls ts := by
      simp only [parseCalls, numNodesList, numNodes]; ring
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have h1 := parseStep_fixAux cs k n (encForest ts ++ false :: r) (by omega) (by omega)
    have h2 := parseStep_fixAux ts k (n - parseCalls cs) r (by omega) (by omega)
    have e : encForest (.node a cs :: ts) ++ false :: r =
        true :: a :: (encForest cs ++ false :: (encForest ts ++ false :: r)) := by
      simp [encForest, encTree]
    rw [e, Coding.Budget.raw_fixAux_succ]
    simp only [parseStep, Coding.Budget.raw_bind, h1, List.drop_left']
    have e2 : (encForest cs ++ false :: (encForest ts ++ false :: r)).drop
        ((encForest cs).length + 1) = encForest ts ++ false :: r := by
      rw [List.drop_append]; simp
    simp only [e2, h2, Coding.Budget.raw_pure]
    refine congrArg some (Prod.ext ?_ ?_)
    · simp [encForest, encTree]; omega
    · simp only; omega
termination_by cs => sizeOf cs
decreasing_by
  · simp_wf; omega
  · simp_wf

/-- With the length of the word as budget, the parser reads back a list of trees followed by
`false`. -/
theorem parseForest_run (cs : List (OTree Bool)) (r : List Bool) :
    (parseForest (encForest cs ++ false :: r)).run (encForest cs ++ false :: r).length =
      some (cs, (encForest cs).length) := by
  have hl : parseCalls cs ≤ (encForest cs ++ false :: r).length := by
    simp [parseCalls, length_encForest]; omega
  rw [Coding.Budget.run_eq_some]
  exact ⟨_, parseStep_fixAux cs _ _ r hl hl⟩

/-- `unpairTrees` inverts `pairTrees`. -/
theorem unpairTrees_pairTrees (ps : List (STree × STree)) :
    unpairTrees (pairTrees ps) = some ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [pairTrees, unpairTrees, ih]

/-- `bitsToNat` inverts `Nat.bits`. -/
theorem bitsToNat_bits (n : ℕ) : bitsToNat n.bits = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · rfl
      · rw [Nat.bit0_bits m (by omega), bitsToNat, ih m (by omega)]; simp [Nat.bit]
    · rw [Nat.bit1_bits, bitsToNat, ih m (by omega)]; simp [Nat.bit]

/-- The decoder inverts the encoding. -/
theorem dec_enc : ∀ i : Problem.Instance, dec (enc i) = some i := by
  rintro ⟨ps, r⟩
  change dec (encForest (pairTrees ps) ++ false :: Turing.MultiTapeTM.encNat r) = _
  rw [dec, parseForest_run]
  simp [unpairTrees_pairTrees, bitsToNat_bits]

end Spec

/-- Proposition 5: the decision version of LearningTreeTransformations, with `s = 1` fixed and
binary trees over a binary alphabet, is NP-hard (under polynomial-time many-one reductions, for
the encoding `Spec.enc` of its instances). -/
def MainStatement : Prop := Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes i}
