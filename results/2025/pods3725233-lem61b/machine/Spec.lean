import Problem
import CslibFrontier.Computability.Complexity.Classes.NP
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Encoding of the instances of `Problem` as bit strings, and the statement of Lemma 6.1

An instance `⟨n, entries⟩` is first sent to its *raw form*: the natural number `n` together with,
for each entry `(X, Y, 2^c, num, den)` in order, the characteristic vectors of `X` and `Y`
(lists of `n` Booleans, the `j`-th being whether `j ∈ X`, resp. `j ∈ Y`), and the natural
numbers `2^c`, `num`, `den`. The raw form is then encoded with the library's encodings:
`n` in unary (`encUnary`), each characteristic vector as itself (`encBits`), each number in
binary (`encNat`), tuples with `encPair` and the list of entries with `encList`.

The decoder `Spec.dec` reads a bit string back: it cuts it into framed words (`Spec.frames`),
takes `n` as the length of the first one, and reads each of the following ones as an entry
(`Spec.decodeEntry`), whose components are cut off one framed word at a time
(`Spec.splitFrame`). `Spec.dec_enc` states that it inverts `Spec.enc`.
-/

namespace Spec

open Turing.MultiTapeTM

/-- The raw form of one entry: characteristic vectors of `X` and `Y`, then `2^c`, `num`, `den`. -/
abbrev RawEntry : Type := List Bool × List Bool × ℕ × ℕ × ℕ

/-- The raw form of an instance: `n` and the raw forms of its entries, in order. -/
abbrev RawInstance : Type := ℕ × List RawEntry

/-- The characteristic vector of a set of variables `X ⊆ Fin n`: `n` Booleans, the `j`-th being
`true` iff `j ∈ X`. -/
def charVec {n : ℕ} (X : Finset (Fin n)) : List Bool :=
  List.ofFn fun j : Fin n => decide (j ∈ X)

/-- The raw form of an entry. -/
def rawEntry {n : ℕ} (e : Problem.Entry n) : RawEntry :=
  (charVec e.constraint.X, charVec e.constraint.Y, e.constraint.bound, e.num, e.den)

/-- The raw form of an instance. -/
def rawInstance (I : Problem.Instance) : RawInstance :=
  (I.n, I.entries.map rawEntry)

/-- The encoding of a raw entry: the two characteristic vectors as themselves and the three
numbers in binary, as a right-nested tuple of framed components. -/
def encRawEntry : RawEntry ↪ List Bool :=
  encPair encBits (encPair encBits (encPair encNat (encPair encNat encNat)))

/-- The encoding of a raw instance: `n` in unary, framed, followed by the list of the encoded
raw entries, each framed. -/
def encRawInstance : RawInstance ↪ List Bool :=
  encPair encUnary (encList encRawEntry)

theorem charVec_injective {n : ℕ} : Function.Injective (charVec (n := n)) := by
  intro X Y h
  have h' := List.ofFn_injective h
  ext j
  simpa using congrFun h' j

theorem length_charVec {n : ℕ} (X : Finset (Fin n)) : (charVec X).length = n := by
  simp [charVec]

theorem rawEntry_injective {n : ℕ} : Function.Injective (rawEntry (n := n)) := by
  rintro ⟨⟨X, Y, b⟩, p, q⟩ ⟨⟨X', Y', b'⟩, p', q'⟩ h
  simp only [rawEntry, Prod.mk.injEq] at h
  obtain ⟨hX, hY, rfl, rfl, rfl⟩ := h
  rw [charVec_injective hX, charVec_injective hY]

theorem rawInstance_injective : Function.Injective rawInstance := by
  rintro ⟨n, es⟩ ⟨n', es'⟩ h
  simp only [rawInstance, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  rw [(List.map_injective_iff.2 rawEntry_injective) h]

/-- The encoding of instances: the raw form, encoded by `encRawInstance`. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun I => encRawInstance (rawInstance I), fun _ _ h =>
    rawInstance_injective (encRawInstance.injective h)⟩

/-- The contribution of an entry to `Problem.size`. -/
def entrySize (n : ℕ) (e : Problem.Entry n) : ℕ :=
  1 + (e.constraint.X.card + e.constraint.Y.card) * Nat.size n
    + Nat.size e.constraint.bound + Nat.size e.num + Nat.size e.den

theorem size_eq (I : Problem.Instance) :
    Problem.size I = I.n + (I.entries.map (entrySize I.n)).sum := rfl

/-- The length of the encoded entry inside the encoded list. -/
def entryLen (n : ℕ) (e : Problem.Entry n) : ℕ :=
  2 * (encRawEntry (rawEntry e)).length + 1

theorem entryLen_eq {n : ℕ} (e : Problem.Entry n) :
    entryLen n e = 2 * (2 * n + 1 + (2 * n + 1 + (2 * Nat.size e.constraint.bound + 1
      + (2 * Nat.size e.num + 1 + Nat.size e.den)))) + 1 := by
  simp [entryLen, encRawEntry, rawEntry, length_charVec, Nat.size_eq_bits_len]

theorem length_enc (I : Problem.Instance) :
    (enc I).length = 2 * I.n + 1 + (I.entries.map (entryLen I.n)).sum := by
  change (encRawInstance (rawInstance I)).length = _
  simp only [encRawInstance, rawInstance, length_encPair, encUnary_apply, List.length_replicate,
    length_encList, List.map_map]
  rfl

theorem size_le_self (n : ℕ) : Nat.size n ≤ n := Nat.size_le.2 n.lt_two_pow_self

theorem card_le {n : ℕ} (X : Finset (Fin n)) : X.card ≤ n := by
  simpa using X.card_le_univ

theorem entryLen_le {n : ℕ} (e : Problem.Entry n) :
    entryLen n e ≤ 11 * (n + 1) * entrySize n e := by
  rw [entryLen_eq]
  unfold entrySize
  set a := (e.constraint.X.card + e.constraint.Y.card) * Nat.size n
  set b := Nat.size e.constraint.bound
  set c := Nat.size e.num
  set d := Nat.size e.den
  nlinarith [Nat.zero_le (n * (a + b + c + d))]

theorem entrySize_le {n : ℕ} (e : Problem.Entry n) :
    entrySize n e ≤ (n + 1) * entryLen n e := by
  rw [entryLen_eq]
  unfold entrySize
  have h1 := card_le e.constraint.X
  have h2 := card_le e.constraint.Y
  have h3 := size_le_self n
  have h4 : (e.constraint.X.card + e.constraint.Y.card) * Nat.size n ≤ 2 * n * n := by
    calc _ ≤ (n + n) * n := Nat.mul_le_mul (by omega) h3
      _ = 2 * n * n := by ring
  set b := Nat.size e.constraint.bound
  set c := Nat.size e.num
  set d := Nat.size e.den
  nlinarith [Nat.zero_le (n * (b + c + d))]

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨13, 2, fun I => ?_⟩
  rw [length_enc, size_eq]
  set S := (I.entries.map (entrySize I.n)).sum
  have hsum : (I.entries.map (entryLen I.n)).sum ≤ 11 * (I.n + 1) * S := by
    calc (I.entries.map (entryLen I.n)).sum
        ≤ (I.entries.map fun e => 11 * (I.n + 1) * entrySize I.n e).sum :=
          List.sum_le_sum (fun e _ => entryLen_le e)
      _ = 11 * (I.n + 1) * S := by rw [List.sum_map_mul_left]
  nlinarith [Nat.zero_le (I.n * S)]

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨2, 2, fun I => ?_⟩
  rw [length_enc, size_eq]
  set L := (I.entries.map (entryLen I.n)).sum
  have hsum : (I.entries.map (entrySize I.n)).sum ≤ (I.n + 1) * L := by
    calc (I.entries.map (entrySize I.n)).sum
        ≤ (I.entries.map fun e => (I.n + 1) * entryLen I.n e).sum :=
          List.sum_le_sum (fun e _ => entrySize_le e)
      _ = (I.n + 1) * L := by rw [List.sum_map_mul_left]
  nlinarith [Nat.zero_le (I.n * L)]


/-! ### Bounds used by the lint of running time -/

namespace Bound

/-- The number of variables is at most the size of the instance. -/
theorem n_le_size : ∀ I : Problem.Instance, I.n ≤ Problem.size I := fun _ =>
  Nat.le_add_right _ _

end Bound

/-! ### The decoder -/

/-- The framed word at the start of a bit string, and what follows it. A frame writes each
bit `b` as `true, b` and ends with `false`. -/
def splitFrame : List Bool → List Bool × List Bool
  | true :: b :: v =>
    match splitFrame v with
    | (w, r) => (b :: w, r)
  | false :: v => ([], v)
  | _ => ([], [])

/-- The framed words of a concatenation of framed words, in order. -/
def frames : List Bool → List (List Bool)
  | true :: b :: v =>
    match frames v with
    | w :: ws => (b :: w) :: ws
    | [] => [[b]]
  | false :: v => [] :: frames v
  | _ => []

/-- The natural number whose binary digits, least significant first, are the given bits. -/
def ofBitsList : List Bool → ℕ
  | [] => 0
  | b :: l => Nat.bit b (ofBitsList l)

/-- The set of variables of `Fin n` whose characteristic vector is the given list. -/
def setOfCharVec (n : ℕ) (v : List Bool) : Finset (Fin n) :=
  Finset.univ.filter fun j => v.getD j.val false = true

/-- The entry over `Fin n` encoded by a bit string (the inverse of `encRawEntry ∘ rawEntry`). -/
def decodeEntry (n : ℕ) (w : List Bool) : Problem.Entry n :=
  match splitFrame w with
  | (x, r₁) =>
    match splitFrame r₁ with
    | (y, r₂) =>
      match splitFrame r₂ with
      | (b, r₃) =>
        match splitFrame r₃ with
        | (p, q) =>
          { constraint := { X := setOfCharVec n x, Y := setOfCharVec n y, bound := ofBitsList b }
            num := ofBitsList p
            den := ofBitsList q }

/-- The decoder: the first framed word gives `n` (its length), each of the following framed
words gives an entry. -/
def dec (w : List Bool) : Option Problem.Instance :=
  match frames w with
  | [] => none
  | u :: es => some ⟨u.length, es.map (decodeEntry u.length)⟩

theorem splitFrame_frame_append (w r : List Bool) :
    splitFrame (frame w ++ r) = (w, r) := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [splitFrame, ih]

theorem frames_frame_append (w r : List Bool) :
    frames (frame w ++ r) = w :: frames r := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [frames, ih]

theorem frames_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    frames (encList e l) = l.map e := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [encList_cons, frames_frame_append, ih, List.map_cons]

theorem ofBitsList_bits (m : ℕ) : ofBitsList (Nat.bits m) = m := by
  induction m using Nat.binaryRec' with
  | zero => simp [ofBitsList]
  | bit b m h ih => rw [Nat.bits_append_bit m b h, ofBitsList, ih]

theorem setOfCharVec_charVec {n : ℕ} (X : Finset (Fin n)) : setOfCharVec n (charVec X) = X := by
  ext j
  simp [setOfCharVec, charVec, List.getD_eq_getElem?_getD]

theorem decodeEntry_enc {n : ℕ} (e : Problem.Entry n) :
    decodeEntry n (encRawEntry (rawEntry e)) = e := by
  obtain ⟨⟨X, Y, b⟩, p, q⟩ := e
  simp only [decodeEntry, encRawEntry, rawEntry, encPair_apply, encBits_apply, encNat_apply,
    splitFrame_frame_append, setOfCharVec_charVec, ofBitsList_bits]

theorem dec_enc : ∀ i : Problem.Instance, dec (enc i) = some i := by
  rintro ⟨n, es⟩
  change dec (encRawInstance (rawInstance ⟨n, es⟩)) = _
  simp only [dec, encRawInstance, rawInstance, encPair_apply, frames_frame_append,
    frames_encList, encUnary_apply, List.map_map]
  rw [List.length_replicate, Option.some.injEq, Problem.Instance.mk.injEq]
  refine ⟨rfl, heq_of_eq ?_⟩
  conv_rhs => rw [← List.map_id es]
  exact List.map_congr_left fun e _ => decodeEntry_enc e

end Spec

open Cslib.Complexity in
/-- Lemma 6.1, second sentence: under the promise `λ δ̂ ∈ Δ(DC)` for some `λ > 1`, deciding
`δ̂ ∉ Δ(DC)` is NP-complete. Some set that agrees with the yes-instances on the instances
satisfying the promise is in `NP`, and every such set is NP-hard, all with respect to
`Spec.enc`. -/
def MainStatement : Prop :=
  (∃ S : Set Problem.Instance, S ∈ NP Spec.enc ∧
      ∀ i, Problem.Promise i → (i ∈ S ↔ Problem.IsYes i)) ∧
  (∀ S : Set Problem.Instance, (∀ i, Problem.Promise i → (i ∈ S ↔ Problem.IsYes i)) →
      NPHard Spec.enc S)
