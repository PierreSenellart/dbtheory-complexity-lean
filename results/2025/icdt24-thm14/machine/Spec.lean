import Problem
import CslibFrontier.Computability.Complexity.Reduction
import Coding

/-!
# Statement of Theorem 14: NP-hardness of testing tree pattern transformations

Instances of `Problem` (two tree patterns with interval variables and two `ℕ`-labelled trees)
are encoded as bit strings by `Spec.enc`. The encoding is a self-delimiting preorder
serialization of each of the four trees, concatenated:

* a natural number `n` is written as the bits of `n` (least significant first, `Nat.bits`),
  each bit `b` doubled into `true, b`, followed by the terminator `false, false`
  (`Spec.natCode`, of length `2 * Nat.size n + 2`);
* a pattern label is a two-bit kind tag (`lab` = `00`, `nvar` = `01`, `tvar` = `10`,
  `ivar` = `11`) followed by the code of its index (`Spec.plabelCode`);
* a tree `node a cs` is `true`, the code of `a`, the codes of the children in order, and
  `false` (`Spec.encTree`);
* an instance is the codes of `body`, `head`, `source` and `target`, in this order
  (`Spec.encode`).

`Spec.enc_length_le` and `Spec.size_le_enc` show that the length of the encoding and
`Problem.size` are polynomially (in fact linearly) related.

`Spec.dec` decodes a word by reading it from left to right. Its reader of lists of trees is
a recursion on a budget (`Coding.Budget.fix`), started with the length of the word.
`Spec.dec_enc` shows that `Spec.dec` is a left inverse of `Spec.enc`.
-/

namespace Spec

open Problem

/-! ### Natural numbers -/

/-- Each bit `b` of a list becomes the pair `true, b`. -/
def bitsCode (l : List Bool) : List Bool := l.flatMap (fun b => [true, b])

/-- Self-delimiting binary code of a natural number: its bits (`Nat.bits`, least significant
first), each doubled by `bitsCode`, then the terminator `false, false`. -/
def natCode (n : ℕ) : List Bool := bitsCode n.bits ++ [false, false]

theorem bitsCode_prefix :
    ∀ (l l' r r' : List Bool),
      bitsCode l ++ false :: false :: r = bitsCode l' ++ false :: false :: r' → l = l' ∧ r = r'
  | [], [], r, r', h => by simpa [bitsCode] using h
  | [], _ :: _, _, _, h => by simp [bitsCode] at h
  | _ :: _, [], _, _, h => by simp [bitsCode] at h
  | b :: l, b' :: l', r, r', h => by
    simp only [bitsCode, List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq,
      true_and] at h
    obtain ⟨rfl, h1⟩ := h
    obtain ⟨rfl, rfl⟩ := bitsCode_prefix l l' r r' h1
    exact ⟨rfl, rfl⟩

theorem bits_injective : Function.Injective Nat.bits := by
  intro n m h
  rw [← Nat.digits_inj_iff (b := 2), Nat.digits_two_eq_bits, Nat.digits_two_eq_bits, h]

theorem natCode_prefix (n m : ℕ) (r r' : List Bool) (h : natCode n ++ r = natCode m ++ r') :
    n = m ∧ r = r' := by
  simp only [natCode, List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨h1, h2⟩ := bitsCode_prefix _ _ _ _ h
  exact ⟨bits_injective h1, h2⟩

theorem length_bitsCode (l : List Bool) : (bitsCode l).length = 2 * l.length := by
  induction l with
  | nil => simp [bitsCode]
  | cons b l ih =>
    simp only [bitsCode, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

theorem length_natCode (n : ℕ) : (natCode n).length = 2 * Nat.size n + 2 := by
  simp [natCode, length_bitsCode, Nat.size_eq_bits_len]

/-! ### Pattern labels -/

/-- Code of a pattern label: a two-bit tag for its kind, then the code of its index. -/
def plabelCode : PLabel → List Bool
  | .lab a => false :: false :: natCode a
  | .nvar x => false :: true :: natCode x
  | .tvar X => true :: false :: natCode X
  | .ivar Z => true :: true :: natCode Z

theorem plabelCode_prefix (l l' : PLabel) (r r' : List Bool)
    (h : plabelCode l ++ r = plabelCode l' ++ r') : l = l' ∧ r = r' := by
  cases l <;> cases l' <;>
    simp only [plabelCode, List.cons_append, List.cons.injEq, Bool.false_eq_true,
      Bool.true_eq_false, true_and, false_and, and_false] at h <;>
    (obtain ⟨rfl, rfl⟩ := natCode_prefix _ _ _ _ h; exact ⟨rfl, rfl⟩)

theorem length_plabelCode (l : PLabel) : (plabelCode l).length = 2 * l.bits + 4 := by
  cases l <;> simp [plabelCode, PLabel.bits, length_natCode]

/-! ### Trees -/

variable {α : Type}

mutual
  /-- Preorder code of a tree, given a code `lc` of its labels: `true`, the code of the root
  label, the codes of the children in order, then `false`. -/
  def encTree (lc : α → List Bool) : OTree α → List Bool
    | .node a cs => true :: (lc a ++ (encForest lc cs ++ [false]))

  /-- Concatenation of the codes of a list of trees. -/
  def encForest (lc : α → List Bool) : List (OTree α) → List Bool
    | [] => []
    | c :: cs => encTree lc c ++ encForest lc cs
end

mutual
  theorem encTree_prefix {lc : α → List Bool}
      (hlc : ∀ a a' r r', lc a ++ r = lc a' ++ r' → a = a' ∧ r = r') :
      ∀ (t t' : OTree α) (r r' : List Bool),
        encTree lc t ++ r = encTree lc t' ++ r' → t = t' ∧ r = r'
    | .node a cs, .node a' cs', r, r', h => by
      simp only [encTree, List.cons_append, List.append_assoc, List.cons.injEq, true_and,
        List.nil_append] at h
      obtain ⟨rfl, h1⟩ := hlc _ _ _ _ h
      obtain ⟨rfl, h2⟩ := encForest_prefix hlc cs cs' r r' h1
      exact ⟨rfl, h2⟩

  theorem encForest_prefix {lc : α → List Bool}
      (hlc : ∀ a a' r r', lc a ++ r = lc a' ++ r' → a = a' ∧ r = r') :
      ∀ (cs cs' : List (OTree α)) (r r' : List Bool),
        encForest lc cs ++ false :: r = encForest lc cs' ++ false :: r' → cs = cs' ∧ r = r'
    | [], [], r, r', h => by simpa [encForest] using h
    | [], .node _ _ :: _, _, _, h => by simp [encForest, encTree] at h
    | .node _ _ :: _, [], _, _, h => by simp [encForest, encTree] at h
    | c :: cs, c' :: cs', r, r', h => by
      simp only [encForest, List.append_assoc] at h
      obtain ⟨rfl, h1⟩ := encTree_prefix hlc c c' _ _ h
      obtain ⟨rfl, rfl⟩ := encForest_prefix hlc cs cs' r r' h1
      exact ⟨rfl, rfl⟩
end

mutual
  theorem length_encTree (lc : α → List Bool) :
      ∀ t : OTree α, (encTree lc t).length = OTree.weight (fun a => 2 + (lc a).length) t
    | .node a cs => by
      simp only [encTree, OTree.weight, List.length_cons, List.length_append,
        length_encForest lc cs, List.length_nil]
      omega

  theorem length_encForest (lc : α → List Bool) :
      ∀ cs : List (OTree α),
        (encForest lc cs).length = OTree.weightList (fun a => 2 + (lc a).length) cs
    | [] => by simp [encForest, OTree.weightList]
    | c :: cs => by
      simp only [encForest, OTree.weightList, List.length_append, length_encTree lc c,
        length_encForest lc cs]
end

mutual
  theorem weight_le_mul {w w' : α → ℕ} {k : ℕ} (hw : ∀ a, w a ≤ k * w' a) :
      ∀ t : OTree α, OTree.weight w t ≤ k * OTree.weight w' t
    | .node a cs => by
      have h1 := hw a
      have h2 := weightList_le_mul hw cs
      simp only [OTree.weight, mul_add]
      exact Nat.add_le_add h1 h2

  theorem weightList_le_mul {w w' : α → ℕ} {k : ℕ} (hw : ∀ a, w a ≤ k * w' a) :
      ∀ cs : List (OTree α),
      OTree.weightList w cs ≤ k * OTree.weightList w' cs
    | [] => by simp [OTree.weightList]
    | c :: cs => by
      have h1 := weight_le_mul hw c
      have h2 := weightList_le_mul hw cs
      simp only [OTree.weightList, mul_add]
      exact Nat.add_le_add h1 h2
end

/-! ### Instances -/

/-- Code of an instance: the codes of `body`, `head` (pattern labels coded by `plabelCode`),
`source` and `target` (labels coded by `natCode`), concatenated in this order. -/
def encode (i : Instance) : List Bool :=
  encTree plabelCode i.body ++
    (encTree plabelCode i.head ++ (encTree natCode i.source ++ encTree natCode i.target))

theorem encode_injective : Function.Injective encode := by
  rintro ⟨b, h, s, t⟩ ⟨b', h', s', t'⟩ e
  simp only [encode] at e
  obtain ⟨rfl, e1⟩ := encTree_prefix plabelCode_prefix _ _ _ _ e
  obtain ⟨rfl, e2⟩ := encTree_prefix plabelCode_prefix _ _ _ _ e1
  obtain ⟨rfl, e3⟩ := encTree_prefix natCode_prefix _ _ _ _ e2
  rw [← List.append_nil (encTree natCode t), ← List.append_nil (encTree natCode t')] at e3
  obtain ⟨rfl, -⟩ := encTree_prefix natCode_prefix _ _ _ _ e3
  rfl

/-- The encoding of instances as bit strings. -/
def enc : Problem.Instance ↪ List Bool := ⟨encode, encode_injective⟩

theorem length_enc (i : Instance) :
    (enc i).length =
      OTree.weight (fun l => 2 + (plabelCode l).length) i.body +
      OTree.weight (fun l => 2 + (plabelCode l).length) i.head +
      OTree.weight (fun a => 2 + (natCode a).length) i.source +
      OTree.weight (fun a => 2 + (natCode a).length) i.target := by
  simp only [enc, Function.Embedding.coeFn_mk, encode, List.length_append, length_encTree]
  omega

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨6, 1, fun i => ?_⟩
  have hp : ∀ l : PLabel, 2 + (plabelCode l).length ≤ 6 * (1 + l.bits) := by
    intro l; rw [length_plabelCode]; omega
  have hn : ∀ a : ℕ, 2 + (natCode a).length ≤ 6 * (1 + Nat.size a) := by
    intro a; rw [length_natCode]; omega
  have h1 := weight_le_mul hp i.body
  have h2 := weight_le_mul hp i.head
  have h3 := weight_le_mul hn i.source
  have h4 := weight_le_mul hn i.target
  rw [length_enc, pow_one]
  unfold Problem.size
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun i => ?_⟩
  have hp : ∀ l : PLabel, 1 + l.bits ≤ 1 * (2 + (plabelCode l).length) := by
    intro l; rw [length_plabelCode]; omega
  have hn : ∀ a : ℕ, 1 + Nat.size a ≤ 1 * (2 + (natCode a).length) := by
    intro a; rw [length_natCode]; omega
  have h1 := weight_le_mul hp i.body
  have h2 := weight_le_mul hp i.head
  have h3 := weight_le_mul hn i.source
  have h4 := weight_le_mul hn i.target
  rw [length_enc, pow_one]
  unfold Problem.size
  omega

/-! ### Decoder

`dec` reads a word from left to right and is a left inverse of `enc`. Each
reader returns the value that it reads together with the number of bits that
it reads; the caller goes on with the word with that many bits dropped. -/

/-- Reads a code `natCode n` at the front of a word: returns `n` and the
length of the code. A pair `true, b` is a bit `b` (least significant first);
the pair `false, false` ends the number. -/
def decNat : List Bool → Option (ℕ × ℕ)
  | false :: false :: _ => some (0, 2)
  | true :: b :: r =>
    match decNat r with
    | some (n, k) => some (Nat.bit b n, k + 2)
    | none => none
  | _ => none

/-- Reads a code `plabelCode l` at the front of a word: returns `l` and the
length of the code. -/
def decPLabel : List Bool → Option (PLabel × ℕ)
  | false :: false :: r =>
    match decNat r with
    | some (n, k) => some (.lab n, k + 2)
    | none => none
  | false :: true :: r =>
    match decNat r with
    | some (n, k) => some (.nvar n, k + 2)
    | none => none
  | true :: false :: r =>
    match decNat r with
    | some (n, k) => some (.tvar n, k + 2)
    | none => none
  | true :: true :: r =>
    match decNat r with
    | some (n, k) => some (.ivar n, k + 2)
    | none => none
  | _ => none

/-- One step of the reader of a list of trees followed by `false`, given a
reader `ld` of labels and the reader `rec` itself for the recursive calls:
on `true`, a label, the list of the children (up to its `false`), and the
rest of the list; on `false`, the empty list. Returns the list of trees and
the number of bits read, the final `false` included. -/
def forestStep {α : Type} (ld : List Bool → Option (α × ℕ))
    (rec : List Bool → Coding.Budget (List (OTree α) × ℕ)) (w : List Bool) :
    Coding.Budget (List (OTree α) × ℕ) :=
  match w with
  | true :: r => do
    let (a, k1) ← Coding.Budget.ofOption (ld r)
    let (cs, k2) ← rec (r.drop k1)
    let (rest, k3) ← rec ((r.drop k1).drop k2)
    pure (OTree.node a cs :: rest, k1 + k2 + k3 + 1)
  | false :: _ => pure ([], 1)
  | [] => Coding.Budget.fail

/-- Reader of a list of trees followed by `false` (the code `encForest lc cs`
followed by `false`), as a recursion on a budget. -/
def decForest {α : Type} (ld : List Bool → Option (α × ℕ)) (w : List Bool) :
    Coding.Budget (List (OTree α) × ℕ) :=
  Coding.Budget.fix (forestStep ld) w

/-- Reads a code `encTree lc t` at the front of a word, given a reader `ld`
of the codes `lc` of labels: returns `t` and the length of the code. The
reader of the children is started with the length of the word as budget. -/
def decTree {α : Type} (ld : List Bool → Option (α × ℕ)) (w : List Bool) :
    Option (OTree α × ℕ) :=
  match w with
  | true :: r =>
    match ld r with
    | some (a, k1) =>
      match Coding.Budget.run (decForest ld (r.drop k1)) w.length with
      | some (cs, k2) => some (OTree.node a cs, k1 + k2 + 1)
      | none => none
    | none => none
  | _ => none

/-- The decoder: reads the codes of `body`, `head`, `source` and `target` in
this order. -/
def dec (w : List Bool) : Option Problem.Instance :=
  match decTree decPLabel w with
  | some (b, k1) =>
    match decTree decPLabel (w.drop k1) with
    | some (h, k2) =>
      match decTree decNat ((w.drop k1).drop k2) with
      | some (s, k3) =>
        match decTree decNat (((w.drop k1).drop k2).drop k3) with
        | some (t, _) => some ⟨b, h, s, t⟩
        | none => none
      | none => none
    | none => none
  | none => none

/-! ### The decoder inverts the encoder -/

theorem decNat_bitsCode (l : List Bool) (r : List Bool) :
    decNat (bitsCode l ++ false :: false :: r) = some (l.foldr Nat.bit 0, 2 * l.length + 2) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [bitsCode, List.flatMap_cons, List.cons_append, List.nil_append] at ih ⊢
    rw [decNat, ih]
    simp only [List.foldr_cons, List.length_cons, Option.some.injEq, Prod.mk.injEq, true_and]
    omega

theorem foldr_bit_bits (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih => rw [Nat.bits_append_bit _ _ h, List.foldr_cons, ih]

theorem decNat_natCode (n : ℕ) (r : List Bool) :
    decNat (natCode n ++ r) = some (n, (natCode n).length) := by
  have := decNat_bitsCode n.bits r
  simp only [natCode, List.append_assoc, List.cons_append, List.nil_append, foldr_bit_bits]
    at this ⊢
  rw [this, List.length_append, length_bitsCode]
  rfl

theorem decPLabel_plabelCode (l : PLabel) (r : List Bool) :
    decPLabel (plabelCode l ++ r) = some (l, (plabelCode l).length) := by
  cases l <;>
    simp only [plabelCode, List.cons_append, decPLabel, decNat_natCode, List.length_cons]

section

variable {α : Type} {lc : α → List Bool} {ld : List Bool → Option (α × ℕ)}

theorem forest_spec (hld : ∀ a r, ld (lc a ++ r) = some (a, (lc a).length)) :
    ∀ (d : ℕ) (cs : List (OTree α)) (r : List Bool) (n : ℕ),
      OTree.weightList (fun _ => 2) cs + 1 ≤ d →
      OTree.weightList (fun _ => 2) cs + 1 ≤ n →
      (Coding.Budget.fixAux (forestStep ld) d (encForest lc cs ++ false :: r)).raw n =
        some ((cs, (encForest lc cs).length + 1), n - (OTree.weightList (fun _ => 2) cs + 1)) := by
  intro d
  induction d with
  | zero => intro cs r n hd; omega
  | succ d ih =>
    intro cs r n hd hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Coding.Budget.raw_fixAux_succ]
    cases cs with
    | nil => simp [encForest, forestStep, OTree.weightList]
    | cons c cs =>
      obtain ⟨a, ch⟩ := c
      simp only [OTree.weightList, OTree.weight] at hd hn
      have e : encForest lc (OTree.node a ch :: cs) ++ false :: r =
          true :: (lc a ++ (encForest lc ch ++ false :: (encForest lc cs ++ false :: r))) := by
        simp [encForest, encTree]
      rw [e]
      have h1 := ih ch (encForest lc cs ++ false :: r) n (by omega) (by omega)
      have h2 := ih cs r (n - (OTree.weightList (fun _ => 2) ch + 1)) (by omega) (by omega)
      simp only [forestStep, Coding.Budget.raw_bind, hld, Coding.Budget.raw_ofOption_some,
        List.drop_left, h1]
      rw [show encForest lc ch ++ false :: (encForest lc cs ++ false :: r) =
          (encForest lc ch ++ [false]) ++ (encForest lc cs ++ false :: r) by simp,
        List.drop_left' (by simp), h2]
      simp only [Coding.Budget.raw_pure, encForest, encTree, List.length_append,
        List.length_cons, List.length_nil, Option.some.injEq, Prod.mk.injEq, true_and,
        OTree.weightList, OTree.weight]
      omega

theorem decTree_encTree (hld : ∀ a r, ld (lc a ++ r) = some (a, (lc a).length))
    (t : OTree α) (r : List Bool) :
    decTree ld (encTree lc t ++ r) = some (t, (encTree lc t).length) := by
  obtain ⟨a, ch⟩ := t
  have hw : OTree.weightList (fun _ => 2) ch ≤ 1 * OTree.weightList (fun a => 2 + (lc a).length) ch :=
    weightList_le_mul (fun a => by omega) ch
  rw [← length_encForest] at hw
  have h := forest_spec hld (encTree lc (OTree.node a ch) ++ r).length ch r
    (encTree lc (OTree.node a ch) ++ r).length
    (by simp [encTree]; omega) (by simp [encTree]; omega)
  simp only [encTree, List.cons_append, List.append_assoc, List.nil_append] at h ⊢
  simp only [decTree, hld, List.drop_left, decForest, Coding.Budget.run, Coding.Budget.raw_fix]
  rw [h]
  simp only [Option.map_some, List.length_cons, List.length_append, List.length_nil]

end

theorem dec_enc : ∀ i : Problem.Instance, dec (enc i) = some i := by
  rintro ⟨b, h, s, t⟩
  have ht := decTree_encTree (lc := natCode) (ld := decNat) decNat_natCode t []
  rw [List.append_nil] at ht
  simp only [enc, Function.Embedding.coeFn_mk, encode, dec,
    decTree_encTree decPLabel_plabelCode, decTree_encTree decNat_natCode, List.drop_left, ht]

end Spec

/-- Theorem 14: testing whether a tree pattern transformation with interval variables, in which
each interval variable occurs at most once in the body and at most once in the head, transforms
a tree into a tree is NP-hard, for the encoding `Spec.enc` of instances. -/
def MainStatement : Prop := Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes i}
