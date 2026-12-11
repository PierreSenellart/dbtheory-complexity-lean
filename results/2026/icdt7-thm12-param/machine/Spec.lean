import Problem
import CslibFrontier.Computability.Complexity.Classes.SharpP.Metric

/-!
# Statement of Theorem 12 (first claim, `k` a parameter) as #P-hardness

Standke, Tziavelis, Gatterbauer, Kimelfeld, *The Importance of Parameters in Ranking
Functions* (ICDT 2026), Theorem 12, first claim, with `k` a parameter: for each ranking
function `r ∈ {r^asc_Max, r_Sum, r_Lex}` and each fixed `k ≥ 1`, the problem
`EXP⟨r, e^k_top⟩`, restricted to matrices with entries in `{0, 1}` and to the uniform
distribution on `{0, 1}^m`, is #P-hard. The problem is `Problem.count q`, the natural number
`2^m · (E + 1)` that determines the expectation `E` (see `Problem.NOTES.md`).

## Encoding of instances

An instance (matrix `M` with `{0, 1}` entries as a list of rows, and row number `i`) is
written as a bit string, with every data bit preceded by the marker `true`:

* an entry `b` of a row is written `true, b`;
* the end of a row is written `false, false`;
* the end of the matrix is written `false, true`;
* then the binary digits of `i` (least significant first, `Nat.bits`), each written
  `true, b`, up to the end of the string.

## Decoding

`dec` reads a word back into an instance by one structural recursion over the word
(`decAux`), which consumes two bits per step, and then reads the binary digits of the row
number (`bitsToNat`). `dec_enc` states that it inverts `enc`.
-/

namespace Spec

/-- Each bit `b` of the list written as the pair `true, b`. -/
def encBits : List Bool → List Bool
  | [] => []
  | b :: l => true :: b :: encBits l

/-- A row: its entries, each as `true, b`, then the end-of-row marker `false, false`. -/
def encRow (r : List Bool) : List Bool :=
  encBits r ++ [false, false]

/-- The matrix: its rows in order, then the end-of-matrix marker `false, true`. -/
def encRows : List (List Bool) → List Bool
  | [] => [false, true]
  | r :: M => encRow r ++ encRows M

/-- The encoding of an instance: the matrix, then the binary digits of the row number,
least significant first, each as `true, b`. -/
def encode (x : Problem.Instance) : List Bool :=
  encRows x.matrix ++ encBits x.row.bits

lemma encBits_length (l : List Bool) : (encBits l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [encBits, ih]; ring

lemma encBits_inj : ∀ {l l' : List Bool}, encBits l = encBits l' → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [encBits] at h
  | _ :: _, [], h => by simp [encBits] at h
  | b :: l, b' :: l', h => by
    simp only [encBits, List.cons.injEq, true_and] at h
    rw [h.1, encBits_inj h.2]

lemma encBits_append_false_inj : ∀ {l l' : List Bool} {s s' : List Bool},
    encBits l ++ false :: s = encBits l' ++ false :: s' → l = l' ∧ s = s'
  | [], [], _, _, h => by simpa [encBits] using h
  | [], _ :: _, _, _, h => by simp [encBits] at h
  | _ :: _, [], _, _, h => by simp [encBits] at h
  | b :: l, b' :: l', s, s', h => by
    simp only [encBits, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨h1, h2⟩ := encBits_append_false_inj h.2
    exact ⟨by rw [h.1, h1], h2⟩

lemma encRows_append_inj : ∀ {M M' : List (List Bool)} {t t' : List Bool},
    encRows M ++ t = encRows M' ++ t' → M = M' ∧ t = t'
  | [], [], _, _, h => by simpa [encRows] using h
  | [], [] :: _, _, _, h => by simp [encRows, encRow, encBits] at h
  | [], (_ :: _) :: _, _, _, h => by simp [encRows, encRow, encBits] at h
  | [] :: _, [], _, _, h => by simp [encRows, encRow, encBits] at h
  | (_ :: _) :: _, [], _, _, h => by simp [encRows, encRow, encBits] at h
  | r :: M, r' :: M', t, t', h => by
    simp only [encRows, encRow, List.append_assoc, List.cons_append, List.nil_append] at h
    obtain ⟨h1, h2⟩ := encBits_append_false_inj h
    simp only [List.cons.injEq, true_and] at h2
    obtain ⟨h3, h4⟩ := encRows_append_inj h2
    exact ⟨by rw [h1, h3], h4⟩

lemma encode_injective : Function.Injective encode := by
  intro x y h
  obtain ⟨M, i⟩ := x
  obtain ⟨M', i'⟩ := y
  obtain ⟨h1, h2⟩ := encRows_append_inj h
  have : i = i' := Turing.MultiTapeTM.encNat.injective (encBits_inj h2)
  subst h1; subst this; rfl

/-- The encoding of the instances as bit strings. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨encode, encode_injective⟩

lemma encRows_length (M : List (List Bool)) :
    (encRows M).length = 2 * (M.map List.length).sum + 2 * M.length + 2 := by
  induction M with
  | nil => rfl
  | cons r M ih => simp [encRows, encRow, encBits_length, ih]; ring

lemma enc_length (x : Problem.Instance) :
    (enc x).length = 2 * (x.matrix.map List.length).sum + 2 * x.numRows + 2
      + 2 * Nat.size x.row := by
  simp [enc, encode, encRows_length, encBits_length, Nat.size_eq_bits_len,
    Problem.Instance.numRows]

lemma numCols_le (x : Problem.Instance) :
    x.numCols ≤ (x.matrix.map List.length).sum := by
  unfold Problem.Instance.numCols
  cases x.matrix with
  | nil => simp
  | cons r M => simp

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨2, 1, fun x => ?_⟩
  rw [enc_length]
  unfold Problem.size
  rw [pow_one]
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨2, 1, fun x => ?_⟩
  rw [enc_length]
  have := numCols_le x
  unfold Problem.size
  rw [pow_one]
  omega

/-! ## Decoding -/

/-- What a suffix of a code word is read as, by `decAux`: `num l` for the digits `l` of the
row number alone (the suffix `encBits l`), `mat M l` for rows `M` followed by the
end-of-matrix marker and the digits `l` (the suffix `encRows M ++ encBits l`). -/
inductive Parse where
  | num (l : List Bool)
  | mat (M : List (List Bool)) (l : List Bool)

/-- Reads a word as a suffix of a code word, two bits at a time, from the right: `true, b` is a
data bit, added to the digits of the row number or to the first row; `false, false` starts a
new (empty) first row; `false, true` is the end-of-matrix marker. `none` if the word is not
such a suffix. -/
def decAux : List Bool → Option Parse
  | [] => some (.num [])
  | true :: b :: rest =>
    match decAux rest with
    | some (.num l) => some (.num (b :: l))
    | some (.mat (r :: M) l) => some (.mat ((b :: r) :: M) l)
    | _ => none
  | false :: false :: rest =>
    match decAux rest with
    | some (.mat M l) => some (.mat ([] :: M) l)
    | _ => none
  | false :: true :: rest =>
    match decAux rest with
    | some (.num l) => some (.mat [] l)
    | _ => none
  | [_] => none

/-- The number with the binary digits `l`, least significant first. -/
def bitsToNat (l : List Bool) : ℕ := l.foldr Nat.bit 0

/-- The decoder: the instance whose code is the word, if there is one. -/
def dec (w : List Bool) : Option Problem.Instance :=
  match decAux w with
  | some (.mat M l) => some ⟨M, bitsToNat l⟩
  | _ => none

lemma decAux_encBits (l : List Bool) : decAux (encBits l) = some (.num l) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [encBits, decAux, ih]

lemma decAux_encBits_append (r : List Bool) (s : List Bool) (M : List (List Bool))
    (l : List Bool) (h : decAux s = some (.mat M l)) :
    decAux (encBits r ++ false :: false :: s) = some (.mat (r :: M) l) := by
  induction r with
  | nil => simp [encBits, decAux, h]
  | cons b r ih => simp [encBits, decAux, ih]

lemma decAux_encRows (M : List (List Bool)) (l : List Bool) :
    decAux (encRows M ++ encBits l) = some (.mat M l) := by
  induction M with
  | nil => simp [encRows, decAux, decAux_encBits]
  | cons r M ih =>
    simp only [encRows, encRow, List.append_assoc, List.cons_append, List.nil_append]
    exact decAux_encBits_append r _ M l ih

lemma bitsToNat_bits (n : ℕ) : bitsToNat n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
    rw [Nat.bits_append_bit n b hn]
    simp only [bitsToNat, List.foldr_cons] at ih ⊢
    rw [ih]

theorem dec_enc : ∀ i : Problem.Instance, dec (enc i) = some i := by
  intro ⟨M, i⟩
  simp [dec, enc, encode, decAux_encRows, bitsToNat_bits]

end Spec

/-- Theorem 12 (first claim, `k` a parameter): for every value of the fixed part (the ranking
function `r ∈ {r^asc_Max, r_Sum, r_Lex}` and `k ≥ 1`), the problem `EXP⟨r, e^k_top⟩` on
`{0, 1}`-matrices with the uniform distribution on `{0, 1}^m`, as the natural number
`Problem.count q`, is #P-hard under metric (one-query) polynomial-time reductions. -/
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.SharpPMetricHard Spec.enc Turing.MultiTapeTM.encNat (Problem.count q)
