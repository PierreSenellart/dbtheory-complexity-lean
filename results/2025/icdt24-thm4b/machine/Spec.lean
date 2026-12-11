import Problem
import Coding
import CslibFrontier.Computability.Complexity.Reduction

/-!
# Statement of Theorem 4, item 2 (`s = 3`, `r = 2`)

An encoding `Spec.enc` of `Problem.Instance` (lists of pairs of `ℕ`-labelled ordered trees)
as bit strings, polynomially related to `Problem.size` in both directions, a decoder
`Spec.dec` that inverts it, and the statement `MainStatement`: the yes-instances of the
decision version of LearningTreeTransformations with `s = 3` and `r = 2` form an
NP-complete problem under this encoding.

The encoding is prefix-free at every level:
* a natural number `n` is written as its binary digits `n.bits` (least significant first),
  each digit `b` preceded by a `true` marker, followed by a terminating `false`;
* a tree `node a cs` is the code of `a`, followed by the code of each child preceded by
  `true`, followed by a terminating `false`;
* an instance is, for each pair `(t, t⋆)`, a `true` followed by the codes of `t` and `t⋆`,
  followed by a terminating `false`.

The codes of trees and of lists of trees are given twice: by the mutual structural
recursion `codeTree`/`codeForest`, which is the reference definition, and by the
computation `encTree`/`encForest` used by the encoder, a recursion on a budget
(`Coding.Budget.fix`) that is proved equal to it.
-/

namespace Spec

open Problem Coding

/-! ## The code -/

/-- Code of a list of bits: each bit `b` becomes `[true, b]`, and a final `false` ends it. -/
def encBits : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: encBits bs

/-- Code of a natural number: the code of its binary digits `Nat.bits` (least significant
first). -/
def encNat (n : ℕ) : List Bool := encBits n.bits

mutual
/-- Code of a tree (reference definition): the code of the root label, then the code of
the list of children. -/
def codeTree : Problem.Tree ℕ → List Bool
  | Problem.Tree.node a cs => encNat a ++ codeForest cs
/-- Code of a list of trees (reference definition): each tree preceded by `true`, and a
final `false` ends it. -/
def codeForest : List (Problem.Tree ℕ) → List Bool
  | [] => [false]
  | c :: cs => true :: (codeTree c ++ codeForest cs)
end

/-- Code of a list of pairs of trees (reference definition): each pair preceded by `true`
and given as the code of its first tree followed by the code of its second tree; a final
`false` ends it. -/
def codePairs : List (Problem.Tree ℕ × Problem.Tree ℕ) → List Bool
  | [] => [false]
  | pr :: ps => true :: (codeTree pr.1 ++ codeTree pr.2 ++ codePairs ps)

/-! ## The encoder -/

/-- One step of the computation of the code of a list of trees: the code of
`node a ds :: cs` is `true`, the code of `a`, the code of `ds`, and the code of `cs`. -/
def encForestF (rec : List (Problem.Tree ℕ) → Budget (List Bool)) :
    List (Problem.Tree ℕ) → Budget (List Bool) := fun cs =>
  match cs with
  | [] => pure [false]
  | Problem.Tree.node a ds :: cs => do
    let x ← rec ds
    let y ← rec cs
    pure (true :: (encNat a ++ (x ++ y)))

/-- The size `Problem.size I` of an instance, written as the sum of the image of `[I]` under
`Problem.size` (see `Spec.Bound.instSize_le`). -/
def instSize (I : Instance) : ℕ := (List.map Problem.size [I]).sum

/-- Code of a tree, as computed by the encoder: the code of the label of the root, then the
code of the list of children, computed on the budget `instSize ⟨[(t, t)]⟩`, the size of the
instance with the single pair `(t, t)`, which is more than the number of steps that it
takes. -/
def encTree (t : Problem.Tree ℕ) : List Bool :=
  match t with
  | Problem.Tree.node a ds =>
    encNat a ++ ((Budget.fix encForestF ds).run (instSize ⟨[(t, t)]⟩)).getD []

/-- Code of a list of pairs of trees, as computed by the encoder. -/
def encPairs : List (Problem.Tree ℕ × Problem.Tree ℕ) → List Bool
  | [] => [false]
  | pr :: ps => true :: (encTree pr.1 ++ encTree pr.2 ++ encPairs ps)

/-- Code of an instance: the code of its list of pairs. -/
def encode (I : Instance) : List Bool := encPairs I.pairs

/-! ## The decoder -/

/-- Reads the code of a natural number at the start of a word: the number and the number
of bits read. -/
def decNat : List Bool → Option (ℕ × ℕ)
  | false :: _ => some (0, 1)
  | true :: b :: r =>
    match decNat r with
    | some p => some (Nat.bit b p.1, p.2 + 2)
    | none => none
  | _ => none

/-- One step of the reading of the code of a list of trees at the start of a word: the list
and the number of bits read. -/
def decForestF (rec : List Bool → Budget (List (Problem.Tree ℕ) × ℕ)) :
    List Bool → Budget (List (Problem.Tree ℕ) × ℕ) := fun w =>
  match w with
  | false :: _ => pure ([], 1)
  | true :: r => do
    let p ← Budget.ofOption (decNat r)
    let x ← rec (r.drop p.2)
    let y ← rec ((r.drop p.2).drop x.2)
    pure (Problem.Tree.node p.1 x.1 :: y.1, p.2 + x.2 + y.2 + 1)
  | [] => Budget.fail

/-- Reads the code of a tree at the start of a word: the tree and the number of bits read.
The list of children is read on a budget of the length of the rest of the word. -/
def decTree (w : List Bool) : Option (Problem.Tree ℕ × ℕ) := do
  let p ← decNat w
  let x ← (Budget.fix decForestF (w.drop p.2)).run (w.drop p.2).length
  pure (Problem.Tree.node p.1 x.1, p.2 + x.2)

/-- One step of the reading of the code of a list of pairs of trees at the start of a word:
the list and the number of bits read. -/
def decPairsF (rec : List Bool → Budget (List (Problem.Tree ℕ × Problem.Tree ℕ) × ℕ)) :
    List Bool → Budget (List (Problem.Tree ℕ × Problem.Tree ℕ) × ℕ) := fun w =>
  match w with
  | false :: _ => pure ([], 1)
  | true :: r => do
    let p ← Budget.ofOption (decTree r)
    let q ← Budget.ofOption (decTree (r.drop p.2))
    let s ← rec ((r.drop p.2).drop q.2)
    pure ((p.1, q.1) :: s.1, p.2 + q.2 + s.2 + 1)
  | [] => Budget.fail

/-- The decoder: reads a list of pairs of trees, on a budget of the length of the word, and
succeeds when the whole word was read. -/
def dec (w : List Bool) : Option Problem.Instance :=
  match (Budget.fix decPairsF w).run w.length with
  | some p => if p.2 = w.length then some ⟨p.1⟩ else none
  | none => none

/-! ## The encoder computes the code -/

/-- Number of steps of `encForestF` and of `decForestF` on a list of trees. -/
def calls (cs : List (Problem.Tree ℕ)) : ℕ := 2 * Problem.Tree.weightList (fun _ => 0) cs + 1

theorem calls_cons (a : ℕ) (ds cs : List (Problem.Tree ℕ)) :
    calls (Problem.Tree.node a ds :: cs) = calls ds + calls cs + 1 := by
  simp only [calls, Problem.Tree.weightList, Problem.Tree.weight]
  omega

theorem encForest_raw : ∀ (k m : ℕ) (cs : List (Problem.Tree ℕ)), calls cs ≤ m → m ≤ k →
    (Budget.fixAux encForestF k cs).raw m = some (codeForest cs, m - calls cs)
  | 0, m, cs, h1, h2 => by simp [calls] at h1; omega
  | k + 1, 0, cs, h1, _ => by simp [calls] at h1
  | k + 1, m + 1, [], _, _ => by
    simp [Budget.raw_fixAux_succ, encForestF, codeForest, calls, Problem.Tree.weightList]
  | k + 1, m + 1, Problem.Tree.node a ds :: cs, h1, h2 => by
    rw [calls_cons] at h1
    have e1 := encForest_raw k m ds (by omega) (by omega)
    have e2 := encForest_raw k (m - calls ds) cs (by omega) (by omega)
    simp only [Budget.raw_fixAux_succ, encForestF, Budget.raw_bind, e1, e2, Budget.raw_pure,
      codeForest, codeTree, calls_cons, List.append_assoc, Option.some.injEq, Prod.mk.injEq,
      true_and]
    omega

mutual
theorem weight_le : ∀ t : Problem.Tree ℕ,
    Problem.Tree.weight (fun _ => 0) t ≤ Problem.Tree.weight Nat.size t
  | Problem.Tree.node a cs => by
    have := weightList_le cs
    simp only [Problem.Tree.weight]
    omega
theorem weightList_le : ∀ cs : List (Problem.Tree ℕ),
    Problem.Tree.weightList (fun _ => 0) cs ≤ Problem.Tree.weightList Nat.size cs
  | [] => by simp [Problem.Tree.weightList]
  | c :: cs => by
    have := weight_le c
    have := weightList_le cs
    simp only [Problem.Tree.weightList]
    omega
end

theorem instSize_eq (I : Instance) : instSize I = Problem.size I := by
  simp [instSize]

namespace Bound

/-- `instSize I` is at most the size of `I` (it is equal to it). -/
theorem instSize_le : ∀ I : Instance, instSize I ≤ Problem.size I :=
  fun I => (instSize_eq I).le

end Bound

theorem encTree_eq (t : Problem.Tree ℕ) : encTree t = codeTree t := by
  obtain ⟨a, ds⟩ := t
  have hw := weight_le (Problem.Tree.node a ds)
  have hb : calls ds ≤ instSize ⟨[(Problem.Tree.node a ds, Problem.Tree.node a ds)]⟩ := by
    rw [instSize_eq]
    simp only [Problem.size, calls, Problem.Tree.weight, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at hw ⊢
    omega
  simp only [encTree, Budget.run, Budget.raw_fix, encForest_raw _ _ ds hb le_rfl,
    Option.map_some, Option.getD_some, codeTree]

theorem encPairs_eq (ps : List (Problem.Tree ℕ × Problem.Tree ℕ)) :
    encPairs ps = codePairs ps := by
  induction ps with
  | nil => rfl
  | cons pr ps ih => simp only [encPairs, codePairs, encTree_eq, ih]

/-! ## Injectivity -/

theorem encBits_prefix : ∀ (l l' r r' : List Bool),
    encBits l ++ r = encBits l' ++ r' → l = l' ∧ r = r'
  | [], [], r, r', h => by simpa [encBits] using h
  | [], _ :: _, _, _, h => by simp [encBits] at h
  | _ :: _, [], _, _, h => by simp [encBits] at h
  | b :: bs, b' :: bs', r, r', h => by
    simp only [encBits, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨hb, h⟩ := h
    obtain ⟨h1, h2⟩ := encBits_prefix bs bs' r r' h
    exact ⟨by rw [hb, h1], h2⟩

theorem encNat_prefix {n n' : ℕ} {r r' : List Bool}
    (h : encNat n ++ r = encNat n' ++ r') : n = n' ∧ r = r' := by
  obtain ⟨h1, h2⟩ := encBits_prefix _ _ _ _ h
  refine ⟨?_, h2⟩
  apply Nat.digits.injective 2
  rw [Nat.digits_two_eq_bits, Nat.digits_two_eq_bits, h1]

mutual
theorem codeTree_prefix : ∀ (t t' : Problem.Tree ℕ) (r r' : List Bool),
    codeTree t ++ r = codeTree t' ++ r' → t = t' ∧ r = r'
  | Problem.Tree.node a cs, Problem.Tree.node a' cs', r, r', h => by
    simp only [codeTree, List.append_assoc] at h
    obtain ⟨rfl, h1⟩ := encNat_prefix h
    obtain ⟨rfl, h2⟩ := codeForest_prefix cs cs' r r' h1
    exact ⟨rfl, h2⟩
theorem codeForest_prefix : ∀ (cs cs' : List (Problem.Tree ℕ)) (r r' : List Bool),
    codeForest cs ++ r = codeForest cs' ++ r' → cs = cs' ∧ r = r'
  | [], [], r, r', h => by simpa [codeForest] using h
  | [], _ :: _, _, _, h => by simp [codeForest] at h
  | _ :: _, [], _, _, h => by simp [codeForest] at h
  | c :: cs, c' :: cs', r, r', h => by
    simp only [codeForest, List.cons_append, List.cons.injEq, true_and,
      List.append_assoc] at h
    obtain ⟨rfl, h1⟩ := codeTree_prefix c c' _ _ h
    obtain ⟨rfl, h2⟩ := codeForest_prefix cs cs' r r' h1
    exact ⟨rfl, h2⟩
end

theorem codePairs_injective : Function.Injective codePairs := by
  intro ps
  induction ps with
  | nil =>
    intro ps' h
    cases ps' with
    | nil => rfl
    | cons _ _ => simp [codePairs] at h
  | cons pr ps ih =>
    intro ps' h
    cases ps' with
    | nil => simp [codePairs] at h
    | cons pr' ps' =>
      simp only [codePairs, List.cons.injEq, true_and, List.append_assoc] at h
      obtain ⟨h1, h⟩ := codeTree_prefix _ _ _ _ h
      obtain ⟨h2, h⟩ := codeTree_prefix _ _ _ _ h
      rw [ih h, Prod.ext h1 h2]

theorem encode_eq (I : Instance) : encode I = codePairs I.pairs := encPairs_eq I.pairs

theorem encode_injective : Function.Injective encode := by
  rintro ⟨ps⟩ ⟨ps'⟩ h
  rw [encode_eq, encode_eq] at h
  have : ps = ps' := codePairs_injective h
  rw [this]

/-- The encoding of instances as bit strings. -/
def enc : Problem.Instance ↪ List Bool := ⟨encode, encode_injective⟩

/-! ## Size bounds -/

theorem encBits_length (l : List Bool) : (encBits l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b bs ih => simp [encBits, ih]; ring

theorem encNat_length (n : ℕ) : (encNat n).length = 2 * n.size + 1 := by
  rw [encNat, encBits_length, Nat.size_eq_bits_len]

mutual
theorem codeTree_length_le : ∀ t : Problem.Tree ℕ,
    (codeTree t).length + 1 ≤ 3 * t.weight Nat.size ∧ t.weight Nat.size ≤ (codeTree t).length
  | Problem.Tree.node a cs => by
    have := codeForest_length_le cs
    simp only [codeTree, Problem.Tree.weight, List.length_append, encNat_length]
    omega
theorem codeForest_length_le : ∀ cs : List (Problem.Tree ℕ),
    (codeForest cs).length ≤ 3 * Problem.Tree.weightList Nat.size cs + 1 ∧
      Problem.Tree.weightList Nat.size cs ≤ (codeForest cs).length
  | [] => by simp [codeForest, Problem.Tree.weightList]
  | c :: cs => by
    have := codeTree_length_le c
    have := codeForest_length_le cs
    simp only [codeForest, Problem.Tree.weightList, List.length_cons, List.length_append]
    omega
end

theorem codePairs_length_le (ps : List (Problem.Tree ℕ × Problem.Tree ℕ)) :
    (codePairs ps).length ≤ 3 * size ⟨ps⟩ + 1 ∧ size ⟨ps⟩ ≤ (codePairs ps).length := by
  induction ps with
  | nil => simp [codePairs, size]
  | cons pr ps ih =>
    have h1 := codeTree_length_le pr.1
    have h2 := codeTree_length_le pr.2
    simp only [size, List.map_cons, List.sum_cons] at ih ⊢
    simp only [codePairs, List.length_cons, List.length_append]
    omega

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨3, 1, fun ⟨ps⟩ => ?_⟩
  have := (codePairs_length_le ps).1
  simp only [enc, Function.Embedding.coeFn_mk, encode_eq, pow_one]
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun ⟨ps⟩ => ?_⟩
  have := (codePairs_length_le ps).2
  simp only [enc, Function.Embedding.coeFn_mk, encode_eq, pow_one]
  omega

/-! ## The decoder inverts the encoder -/

theorem foldr_bit_bits : ∀ n : ℕ, n.bits.foldr Nat.bit 0 = n :=
  Nat.binaryRec' (by simp) fun b n h ih => by
    rw [Nat.bits_append_bit n b h, List.foldr_cons, ih]

theorem decNat_encBits (rest : List Bool) : ∀ l : List Bool,
    decNat (encBits l ++ rest) = some (l.foldr Nat.bit 0, 2 * l.length + 1)
  | [] => by simp [encBits, decNat]
  | b :: bs => by
    simp only [encBits, List.cons_append, decNat, decNat_encBits rest bs, List.foldr_cons,
      List.length_cons, Option.some.injEq, Prod.mk.injEq, true_and]
    ring

theorem decNat_encNat (n : ℕ) (rest : List Bool) :
    decNat (encNat n ++ rest) = some (n, (encNat n).length) := by
  rw [encNat, decNat_encBits, foldr_bit_bits, encBits_length]

theorem decForest_raw : ∀ (k m : ℕ) (cs : List (Problem.Tree ℕ)) (rest : List Bool),
    calls cs ≤ m → m ≤ k →
    (Budget.fixAux decForestF k (codeForest cs ++ rest)).raw m =
      some ((cs, (codeForest cs).length), m - calls cs)
  | 0, m, cs, _, h1, h2 => by simp [calls] at h1; omega
  | k + 1, 0, cs, _, h1, _ => by simp [calls] at h1
  | k + 1, m + 1, [], rest, _, _ => by
    simp [Budget.raw_fixAux_succ, decForestF, codeForest, calls, Problem.Tree.weightList]
  | k + 1, m + 1, Problem.Tree.node a ds :: cs, rest, h1, h2 => by
    rw [calls_cons] at h1
    have e1 := decForest_raw k m ds (codeForest cs ++ rest) (by omega) (by omega)
    have e2 := decForest_raw k (m - calls ds) cs rest (by omega) (by omega)
    have hd1 : (encNat a ++ (codeForest ds ++ (codeForest cs ++ rest))).drop
        (encNat a).length = codeForest ds ++ (codeForest cs ++ rest) := List.drop_left
    have hd2 : (codeForest ds ++ (codeForest cs ++ rest)).drop (codeForest ds).length =
        codeForest cs ++ rest := List.drop_left
    simp only [Budget.raw_fixAux_succ, decForestF, codeForest, codeTree, List.append_assoc,
      List.cons_append, decNat_encNat, Budget.raw_bind, Budget.raw_ofOption_some, hd1, e1,
      hd2, e2, Budget.raw_pure, calls_cons, List.length_cons, List.length_append]
    simp only [Option.some.injEq, Prod.mk.injEq, true_and]
    omega

theorem calls_le_length : ∀ cs : List (Problem.Tree ℕ), calls cs ≤ (codeForest cs).length
  | [] => by simp [codeForest, calls, Problem.Tree.weightList]
  | Problem.Tree.node a ds :: cs => by
    have := calls_le_length ds
    have := calls_le_length cs
    rw [calls_cons]
    simp only [codeForest, codeTree, List.length_cons, List.length_append, encNat_length]
    omega

theorem decTree_codeTree (t : Problem.Tree ℕ) (rest : List Bool) :
    decTree (codeTree t ++ rest) = some (t, (codeTree t).length) := by
  obtain ⟨a, ds⟩ := t
  have hd1 : (encNat a ++ (codeForest ds ++ rest)).drop (encNat a).length =
      codeForest ds ++ rest := List.drop_left
  have hb : calls ds ≤ (codeForest ds ++ rest).length := by
    have := calls_le_length ds
    simp only [List.length_append]
    omega
  simp only [decTree, codeTree, List.append_assoc, decNat_encNat, Option.bind_eq_bind,
    Option.bind_some, hd1, Budget.run, Budget.raw_fix]
  rw [decForest_raw _ _ ds rest hb le_rfl]
  simp

theorem decPairs_raw : ∀ (k m : ℕ) (ps : List (Problem.Tree ℕ × Problem.Tree ℕ))
    (rest : List Bool), ps.length + 1 ≤ m → m ≤ k →
    (Budget.fixAux decPairsF k (codePairs ps ++ rest)).raw m =
      some ((ps, (codePairs ps).length), m - (ps.length + 1))
  | 0, m, ps, _, h1, h2 => by omega
  | k + 1, 0, ps, _, h1, _ => by omega
  | k + 1, m + 1, [], rest, _, _ => by
    simp [Budget.raw_fixAux_succ, decPairsF, codePairs]
  | k + 1, m + 1, (t, t') :: ps, rest, h1, h2 => by
    simp only [List.length_cons] at h1
    have e := decPairs_raw k m ps rest (by omega) (by omega)
    have hd1 : (codeTree t ++ (codeTree t' ++ (codePairs ps ++ rest))).drop
        (codeTree t).length = codeTree t' ++ (codePairs ps ++ rest) := List.drop_left
    have hd2 : (codeTree t' ++ (codePairs ps ++ rest)).drop (codeTree t').length =
        codePairs ps ++ rest := List.drop_left
    simp only [Budget.raw_fixAux_succ, decPairsF, codePairs, List.append_assoc,
      List.cons_append, decTree_codeTree, Budget.raw_bind, Budget.raw_ofOption_some, hd1, hd2,
      e, Budget.raw_pure, List.length_cons, List.length_append]
    simp only [Option.some.injEq, Prod.mk.injEq, true_and]
    omega

theorem codePairs_length_pos (ps : List (Problem.Tree ℕ × Problem.Tree ℕ)) :
    ps.length + 1 ≤ (codePairs ps).length := by
  induction ps with
  | nil => simp [codePairs]
  | cons pr ps ih => simp only [codePairs, List.length_cons, List.length_append]; omega

theorem dec_enc : ∀ i : Problem.Instance, dec (enc i) = some i := by
  rintro ⟨ps⟩
  have h := decPairs_raw _ _ ps [] (codePairs_length_pos ps) le_rfl
  rw [List.append_nil] at h
  simp only [enc, Function.Embedding.coeFn_mk, encode_eq, dec, Budget.run, Budget.raw_fix, h,
    Option.map_some, ite_true]

end Spec

/-- Theorem 4, item 2: the decision version of LearningTreeTransformations with `s = 3` and
`r = 2` fixed is NP-complete, for the encoding `Spec.enc` of its instances. -/
def MainStatement : Prop := Cslib.Complexity.NPComplete Spec.enc {i | Problem.IsYes i}
