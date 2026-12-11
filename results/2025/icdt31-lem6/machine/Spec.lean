import Problem
import Coding
import CslibFrontier.Computability.Complexity.Classes.LogSpace

/-!
# Statement of Lemma 6 (second sentence) of Artale, Gnatenko, Ryzhikov, Zakharyaschev

For every 2-counter machine `M` that keeps its counters non-negative and does not halt, the
answering problem of the query `(π_M, G)` in data complexity (`Problem.IsYes M`) is NL-hard under
logspace many-one reductions, with respect to the bit-string encoding `Spec.enc` of instances.

The encoding `Spec.enc` is a self-delimiting binary encoding:

* a natural number `k` is written in binary, least significant bit first, each bit `b` preceded
  by the marker `true`, and the whole terminated by `false` (`natCode`);
* an integer is a sign bit (`true` for negative) followed by the code of its absolute value
  (`intCode`);
* a relation symbol is two bits (`relCode`); a fact is its relation followed by its two
  objects (`factCode`);
* a list is the codes of its elements, each preceded by `true`, terminated by `false`
  (`listCode`);
* an instance is the code of `start`, of the list of slices (each slice a list of facts), of
  `obj`, and of `time`, concatenated in this order.

The decoder `Spec.dec` reads these codes from the left. The parsers of the recursive codes
(`decNat` for `natCode`, `decList` for `listCode`) are written with `Coding.Budget.fix`, and
`dec` runs the parser of instances with a budget equal to the length of the word. It accepts a
word only when the whole word is read, and `Spec.dec_enc` states that it inverts `Spec.enc`.
-/

namespace Spec

open Problem

/-! ## Codes -/

/-- Self-delimiting binary code of a natural number: least significant bit first, every bit
preceded by `true`, terminated by `false`. -/
def natCode (k : ℕ) : List Bool :=
  if h : k = 0 then [false] else true :: (k % 2 == 1) :: natCode (k / 2)
termination_by k
decreasing_by omega

/-- Code of an integer: a sign bit (`true` for negative integers) followed by the code of the
absolute value. -/
def intCode (z : ℤ) : List Bool :=
  decide (z < 0) :: natCode z.natAbs

/-- Code of a relation symbol: `T ↦ 00`, `U₁ ↦ 10`, `U₂ ↦ 11`. -/
def relCode : EDB → List Bool
  | .T => [false, false]
  | .U .one => [true, false]
  | .U .two => [true, true]

/-- Code of a ground atom `R(d₁, d₂)`: the code of `R`, then those of `d₁` and `d₂`. -/
def factCode (f : Fact) : List Bool :=
  relCode f.rel ++ (natCode f.arg₁ ++ natCode f.arg₂)

/-- Code of a list: each element's code preceded by `true`, the whole terminated by `false`. -/
def listCode {α : Type} (c : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: (c x ++ listCode c xs)

/-- Code of a slice (a list of ground atoms). -/
def sliceCode (s : List Fact) : List Bool := listCode factCode s

/-- Code of an instance: `start`, the list of slices, `obj`, `time`. -/
def instCode (i : Instance) : List Bool :=
  intCode i.start ++ (listCode sliceCode i.slices ++ (natCode i.obj ++ intCode i.time))

/-! ## Unique decodability -/

/-- A code is uniquely decodable from the left: a code word followed by anything determines the
code word and the rest. -/
def UniqPrefix {α : Type} (c : α → List Bool) : Prop :=
  ∀ a b r r', c a ++ r = c b ++ r' → a = b ∧ r = r'

lemma natCode_zero : natCode 0 = [false] := by
  rw [natCode]; simp

lemma natCode_pos {k : ℕ} (h : k ≠ 0) :
    natCode k = true :: (k % 2 == 1) :: natCode (k / 2) := by
  rw [natCode]; simp [h]

lemma natCode_uniq : UniqPrefix natCode := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b r r' h
    rcases Nat.eq_zero_or_pos a with ha | ha <;> rcases Nat.eq_zero_or_pos b with hb | hb
    · subst ha; subst hb; simpa [natCode_zero] using h
    · subst ha; rw [natCode_zero, natCode_pos (k := b) (by omega)] at h; simp at h
    · subst hb; rw [natCode_zero, natCode_pos (k := a) (by omega)] at h; simp at h
    · rw [natCode_pos (k := a) (by omega), natCode_pos (k := b) (by omega)] at h
      simp only [List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨hbit, h⟩ := h
      obtain ⟨h1, h2⟩ := ih (a / 2) (by omega) (b / 2) r r' h
      refine ⟨?_, h2⟩
      have : a % 2 = b % 2 := by
        rcases Nat.mod_two_eq_zero_or_one a with h3 | h3 <;>
          rcases Nat.mod_two_eq_zero_or_one b with h4 | h4 <;> simp_all
      omega

lemma intCode_uniq : UniqPrefix intCode := by
  intro a b r r' h
  simp only [intCode, List.cons_append, List.cons.injEq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := natCode_uniq _ _ _ _ h2
  refine ⟨?_, h4⟩
  by_cases ha : a < 0 <;> by_cases hb : b < 0 <;> simp_all <;> omega

lemma relCode_uniq : UniqPrefix relCode := by
  intro a b r r' h
  rcases a with _ | ⟨_ | _⟩ <;> rcases b with _ | ⟨_ | _⟩ <;> simp_all [relCode]

lemma factCode_uniq : UniqPrefix factCode := by
  intro a b r r' h
  simp only [factCode, List.append_assoc] at h
  obtain ⟨h1, h⟩ := relCode_uniq _ _ _ _ h
  obtain ⟨h2, h⟩ := natCode_uniq _ _ _ _ h
  obtain ⟨h3, h⟩ := natCode_uniq _ _ _ _ h
  refine ⟨?_, h⟩
  cases a; cases b; simp_all

lemma listCode_uniq {α : Type} {c : α → List Bool} (hc : UniqPrefix c) :
    UniqPrefix (listCode c) := by
  intro a
  induction a with
  | nil =>
    intro b r r' h
    cases b with
    | nil => simpa [listCode] using h
    | cons y ys => simp [listCode] at h
  | cons x xs ih =>
    intro b r r' h
    cases b with
    | nil => simp [listCode] at h
    | cons y ys =>
      simp only [listCode, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
      obtain ⟨h1, h⟩ := hc _ _ _ _ h
      obtain ⟨h2, h⟩ := ih _ _ _ h
      exact ⟨by rw [h1, h2], h⟩

lemma instCode_injective : Function.Injective instCode := by
  intro a b h
  have h' : instCode a ++ [] = instCode b ++ [] := by simpa using h
  simp only [instCode, List.append_assoc] at h'
  obtain ⟨h1, h'⟩ := intCode_uniq _ _ _ _ h'
  obtain ⟨h2, h'⟩ := listCode_uniq (listCode_uniq factCode_uniq) _ _ _ _ h'
  obtain ⟨h3, h'⟩ := natCode_uniq _ _ _ _ h'
  obtain ⟨h4, _⟩ := intCode_uniq _ _ _ _ h'
  cases a; cases b; simp_all

/-- The encoding of instances as bit strings. -/
def enc : Problem.Instance ↪ List Bool := ⟨instCode, instCode_injective⟩

/-! ## Length bounds -/

lemma size_of_pos {k : ℕ} (h : k ≠ 0) : Nat.size k = Nat.size (k / 2) + 1 := by
  have hk : Nat.bit (k % 2 == 1) (k / 2) = k := by
    rw [Nat.bit_val]
    rcases Nat.mod_two_eq_zero_or_one k with h3 | h3 <;> simp [h3] <;> omega
  have := Nat.size_bit (b := k % 2 == 1) (n := k / 2) (by rw [hk]; exact h)
  rw [hk] at this
  exact this

lemma natCode_length (k : ℕ) : (natCode k).length = 2 * Nat.size k + 1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp [natCode_zero]
    · rw [natCode_pos (by omega), size_of_pos (by omega)]
      simp only [List.length_cons]
      rw [ih (k / 2) (by omega)]
      ring

lemma natCode_length_le (k : ℕ) : (natCode k).length ≤ 3 * natBits k := by
  rw [natCode_length]; unfold natBits; omega

lemma natBits_le (k : ℕ) : natBits k ≤ (natCode k).length := by
  rw [natCode_length]; unfold natBits; omega

lemma intCode_length_le (z : ℤ) : (intCode z).length ≤ 3 * intBits z := by
  have := natCode_length_le z.natAbs
  simp only [intCode, List.length_cons, intBits]; omega

lemma intBits_le (z : ℤ) : intBits z ≤ (intCode z).length := by
  have := natBits_le z.natAbs
  simp only [intCode, List.length_cons, intBits]; omega

lemma relCode_length (R : EDB) : (relCode R).length = 2 := by
  rcases R with _ | ⟨_ | _⟩ <;> rfl

lemma factCode_length_le (f : Fact) : (factCode f).length ≤ 3 * factSize f := by
  have := natCode_length_le f.arg₁
  have := natCode_length_le f.arg₂
  simp only [factCode, List.length_append, relCode_length, factSize]; omega

lemma factSize_le (f : Fact) : factSize f ≤ (factCode f).length := by
  have := natBits_le f.arg₁
  have := natBits_le f.arg₂
  simp only [factCode, List.length_append, relCode_length, factSize]; omega

lemma listCode_length {α : Type} (c : α → List Bool) (l : List α) :
    (listCode c l).length = (l.map fun x => 1 + (c x).length).sum + 1 := by
  induction l with
  | nil => simp [listCode]
  | cons x xs ih => simp [listCode, ih]; omega

lemma sum_le_sum_of_le {α : Type} (f g : α → ℕ) (l : List α) (h : ∀ x, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons]; have := h x; omega

lemma sum_mul {α : Type} (k : ℕ) (f : α → ℕ) (l : List α) :
    (l.map fun x => k * f x).sum = k * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma sliceCode_length_le (s : List Fact) :
    (sliceCode s).length ≤ 4 * (1 + (s.map factSize).sum) := by
  rw [sliceCode, listCode_length]
  have h1 := sum_le_sum_of_le (fun x => 1 + (factCode x).length) (fun x => 4 * factSize x) s
    (fun x => by have := factCode_length_le x; simp only [factSize] at *; omega)
  rw [sum_mul] at h1
  omega

lemma sliceSize_le (s : List Fact) :
    1 + (s.map factSize).sum ≤ (sliceCode s).length := by
  rw [sliceCode, listCode_length]
  have h1 := sum_le_sum_of_le factSize (fun x => 1 + (factCode x).length) s
    (fun x => by have := factSize_le x; omega)
  omega

lemma slicesCode_length_le (l : List (List Fact)) :
    (listCode sliceCode l).length ≤ 5 * (l.map fun s => 1 + (s.map factSize).sum).sum + 1 := by
  rw [listCode_length]
  have h1 := sum_le_sum_of_le (fun x => 1 + (sliceCode x).length)
    (fun s => 5 * (1 + (s.map factSize).sum)) l
    (fun x => by have := sliceCode_length_le x; omega)
  rw [sum_mul] at h1
  omega

lemma slicesSize_le (l : List (List Fact)) :
    (l.map fun s => 1 + (s.map factSize).sum).sum ≤ (listCode sliceCode l).length := by
  rw [listCode_length]
  have h1 := sum_le_sum_of_le (fun s => 1 + (s.map factSize).sum)
    (fun x => 1 + (sliceCode x).length) l
    (fun x => by have := sliceSize_le x; omega)
  omega

lemma enc_length_le_size (i : Instance) : (enc i).length ≤ 5 * Problem.size i + 1 := by
  have h1 := intCode_length_le i.start
  have h2 := slicesCode_length_le i.slices
  have h3 := natCode_length_le i.obj
  have h4 := intCode_length_le i.time
  show (instCode i).length ≤ _
  simp only [instCode, List.length_append, Problem.size]
  omega

lemma size_le_enc_length (i : Instance) : Problem.size i ≤ (enc i).length := by
  have h1 := intBits_le i.start
  have h2 := slicesSize_le i.slices
  have h3 := natBits_le i.obj
  have h4 := intBits_le i.time
  show _ ≤ (instCode i).length
  simp only [instCode, List.length_append, Problem.size]
  omega

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d :=
  ⟨5, 1, fun i => by have := enc_length_le_size i; rw [pow_one]; omega⟩

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d :=
  ⟨1, 1, fun i => by have := size_le_enc_length i; rw [pow_one]; omega⟩

/-! ## Decoder -/

open Coding

/-- One step of the decoder of `natCode`, with `rec` for the recursive call: `false` ends the
number, `true` is followed by the next bit (least significant first). -/
def decNatF (rec : List Bool → Budget (ℕ × List Bool)) (w : List Bool) :
    Budget (ℕ × List Bool) :=
  match w with
  | false :: r => pure (0, r)
  | true :: b :: r => do
      let (k, r') ← rec r
      pure (2 * k + b.toNat, r')
  | _ => Budget.fail

/-- Decoder of `natCode`: reads a code of a natural number at the front of a word, and returns
the number and the rest of the word. -/
def decNat : List Bool → Budget (ℕ × List Bool) := Budget.fix decNatF

/-- Decoder of `intCode`: a sign bit, then the code of the absolute value. -/
def decInt (w : List Bool) : Budget (ℤ × List Bool) :=
  match w with
  | s :: r => do
      let (k, r') ← decNat r
      pure (if s then -(k : ℤ) else (k : ℤ), r')
  | [] => Budget.fail

/-- Decoder of `relCode`. -/
def decRel : List Bool → Option (EDB × List Bool)
  | false :: false :: r => some (.T, r)
  | true :: false :: r => some (.U .one, r)
  | true :: true :: r => some (.U .two, r)
  | _ => none

/-- Decoder of `factCode`. -/
def decFact (w : List Bool) : Budget (Fact × List Bool) := do
  let (R, r1) ← Budget.ofOption (decRel w)
  let (a, r2) ← decNat r1
  let (b, r3) ← decNat r2
  pure (⟨R, a, b⟩, r3)

/-- One step of the decoder of `listCode c`, given a decoder `p` of `c` and `rec` for the
recursive call: `false` ends the list, `true` is followed by an element. -/
def decListF {α : Type} (p : List Bool → Budget (α × List Bool))
    (rec : List Bool → Budget (List α × List Bool)) (w : List Bool) :
    Budget (List α × List Bool) :=
  match w with
  | false :: r => pure ([], r)
  | true :: r => do
      let (x, r1) ← p r
      let (xs, r2) ← rec r1
      pure (x :: xs, r2)
  | [] => Budget.fail

/-- Decoder of `listCode c`, given a decoder `p` of `c`. -/
def decList {α : Type} (p : List Bool → Budget (α × List Bool)) :
    List Bool → Budget (List α × List Bool) :=
  Budget.fix (decListF p)

/-- Decoder of `sliceCode`. -/
def decSlice (w : List Bool) : Budget (List Fact × List Bool) := decList decFact w

/-- Decoder of `instCode`, reading an instance at the front of a word. -/
def decInst (w : List Bool) : Budget (Instance × List Bool) := do
  let (s, r1) ← decInt w
  let (sl, r2) ← decList decSlice r1
  let (o, r3) ← decNat r2
  let (t, r4) ← decInt r3
  pure (⟨s, sl, o, t⟩, r4)

/-- The decoder: runs `decInst` with a budget equal to the length of the word, and accepts
when the whole word is read. -/
def dec (w : List Bool) : Option Problem.Instance :=
  match (decInst w).run w.length with
  | some (i, []) => some i
  | _ => none

/-! ## Correctness of the decoder -/

/-- `p` decodes the code `c`, spending `cost x` units of budget on the code of `x`, and
`cost x` is at most the length of the code of `x`. -/
def Parses {α : Type} (p : List Bool → Budget (α × List Bool)) (c : α → List Bool)
    (cost : α → ℕ) : Prop :=
  (∀ x, cost x ≤ (c x).length) ∧
    ∀ x r n, (p (c x ++ r)).raw (n + cost x) = some ((x, r), n)

lemma decNat_fixAux (k : ℕ) : ∀ (r : List Bool) (n kk : ℕ), Nat.size k + 1 ≤ kk →
    (Budget.fixAux decNatF kk (natCode k ++ r)).raw (n + (Nat.size k + 1)) =
      some ((k, r), n) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro r n kk hkk
    obtain ⟨kk, rfl⟩ : ∃ j, kk = j + 1 := ⟨kk - 1, by omega⟩
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp [natCode_zero, decNatF]
    · rw [natCode_pos (by omega), size_of_pos (by omega)] at *
      rw [show n + (Nat.size (k / 2) + 1 + 1) = (n + (Nat.size (k / 2) + 1)) + 1 by omega,
        Budget.raw_fixAux_succ]
      simp only [List.cons_append, decNatF, Budget.raw_bind]
      rw [ih (k / 2) (by omega) r n kk (by omega)]
      simp only [Budget.raw_pure, Option.some.injEq, Prod.mk.injEq, and_true]
      rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h] <;> omega

lemma decNat_parses : Parses decNat natCode (fun k => Nat.size k + 1) := by
  refine ⟨fun k => by dsimp only; rw [natCode_length]; omega, fun k r n => ?_⟩
  dsimp only
  rw [decNat, Budget.raw_fix]
  exact decNat_fixAux k r n _ (by omega)

lemma decInt_parses : Parses decInt intCode (fun z => Nat.size z.natAbs + 1) := by
  refine ⟨fun z => by simp [intCode, natCode_length]; omega, fun z r n => ?_⟩
  have h := decNat_parses.2 z.natAbs r n
  beta_reduce at h ⊢
  simp only [intCode, List.cons_append, decInt, Budget.raw_bind, h, Budget.raw_pure]
  by_cases hz : z < 0
  · simp only [hz, decide_true, ite_true, Option.some.injEq, Prod.mk.injEq, and_true]
    rw [Int.ofNat_natAbs_of_nonpos hz.le, neg_neg]
  · simp only [hz, decide_false, Bool.false_eq_true, ite_false, Option.some.injEq,
      Prod.mk.injEq, and_true]
    exact Int.natAbs_of_nonneg (by omega)

lemma decRel_relCode (R : EDB) (r : List Bool) : decRel (relCode R ++ r) = some (R, r) := by
  rcases R with _ | ⟨_ | _⟩ <;> rfl

/-- The budget spent by `decFact` on the code of a fact. -/
def factCost (f : Fact) : ℕ := (Nat.size f.arg₁ + 1) + (Nat.size f.arg₂ + 1)

lemma decFact_parses : Parses decFact factCode factCost := by
  refine ⟨fun f => ?_, fun f r n => ?_⟩
  · simp [factCode, factCost, natCode_length, relCode_length]; omega
  · have h1 := decNat_parses.2 f.arg₁ (natCode f.arg₂ ++ r) (n + (Nat.size f.arg₂ + 1))
    have h2 := decNat_parses.2 f.arg₂ r n
    beta_reduce at h1 h2
    simp only [factCode, factCost, List.append_assoc, decFact, Budget.raw_bind,
      decRel_relCode, Budget.raw_ofOption_some]
    rw [show n + (Nat.size f.arg₁ + 1 + (Nat.size f.arg₂ + 1)) =
      n + (Nat.size f.arg₂ + 1) + (Nat.size f.arg₁ + 1) by omega, h1]
    simp only [h2, Budget.raw_pure]

/-- The budget spent by `decList p` on the code of a list, when `p` spends `cost x` on the
code of `x`. -/
def listCost {α : Type} (cost : α → ℕ) : List α → ℕ
  | [] => 1
  | x :: xs => 1 + cost x + listCost cost xs

lemma length_lt_listCost {α : Type} (cost : α → ℕ) (l : List α) :
    l.length < listCost cost l := by
  induction l with
  | nil => simp [listCost]
  | cons x xs ih => simp [listCost]; omega

lemma decList_fixAux {α : Type} {p : List Bool → Budget (α × List Bool)} {c : α → List Bool}
    {cost : α → ℕ} (hp : Parses p c cost) (l : List α) :
    ∀ (r : List Bool) (n kk : ℕ), l.length + 1 ≤ kk →
      (Budget.fixAux (decListF p) kk (listCode c l ++ r)).raw (n + listCost cost l) =
        some ((l, r), n) := by
  induction l with
  | nil =>
    intro r n kk hkk
    obtain ⟨kk, rfl⟩ : ∃ j, kk = j + 1 := ⟨kk - 1, by omega⟩
    simp [listCode, listCost, decListF]
  | cons x xs ih =>
    intro r n kk hkk
    obtain ⟨kk, rfl⟩ : ∃ j, kk = j + 1 := ⟨kk - 1, by simp at hkk; omega⟩
    rw [show n + listCost cost (x :: xs) = (n + listCost cost xs + cost x) + 1 by
      simp [listCost]; omega, Budget.raw_fixAux_succ]
    simp only [listCode, List.cons_append, List.append_assoc, decListF, Budget.raw_bind]
    rw [hp.2 x (listCode c xs ++ r) (n + listCost cost xs)]
    simp only
    rw [ih r n kk (by simp at hkk; omega)]
    simp only [Budget.raw_pure]

lemma decList_parses {α : Type} {p : List Bool → Budget (α × List Bool)} {c : α → List Bool}
    {cost : α → ℕ} (hp : Parses p c cost) : Parses (decList p) (listCode c) (listCost cost) := by
  refine ⟨fun l => ?_, fun l r n => ?_⟩
  · rw [listCode_length]
    induction l with
    | nil => simp [listCost]
    | cons x xs ih => simp only [listCost, List.map_cons, List.sum_cons]; have := hp.1 x; omega
  · rw [decList, Budget.raw_fix]
    exact decList_fixAux hp l r n _ (by have := length_lt_listCost cost l; omega)

lemma decSlice_parses : Parses decSlice sliceCode (listCost factCost) := by
  have h := decList_parses decFact_parses
  exact ⟨h.1, h.2⟩

/-- The budget spent by `decInst` on the code of an instance. -/
def instCost (i : Instance) : ℕ :=
  (Nat.size i.start.natAbs + 1) + listCost (listCost factCost) i.slices +
    (Nat.size i.obj + 1) + (Nat.size i.time.natAbs + 1)

lemma decInst_parses : Parses decInst instCode instCost := by
  have hs := decList_parses decSlice_parses
  refine ⟨fun i => ?_, fun i r n => ?_⟩
  · have := decInt_parses.1 i.start
    have := hs.1 i.slices
    have := decNat_parses.1 i.obj
    have := decInt_parses.1 i.time
    simp only [instCode, instCost, List.length_append] at *
    omega
  · have h4 := decInt_parses.2 i.time r n
    have h3 := decNat_parses.2 i.obj (intCode i.time ++ r) (n + (Nat.size i.time.natAbs + 1))
    have h2 := hs.2 i.slices (natCode i.obj ++ (intCode i.time ++ r))
      (n + (Nat.size i.time.natAbs + 1) + (Nat.size i.obj + 1))
    have h1 := decInt_parses.2 i.start (listCode sliceCode i.slices ++
      (natCode i.obj ++ (intCode i.time ++ r)))
      (n + (Nat.size i.time.natAbs + 1) + (Nat.size i.obj + 1) +
        listCost (listCost factCost) i.slices)
    beta_reduce at h1 h2 h3 h4
    simp only [instCode, instCost, List.append_assoc, decInst, Budget.raw_bind]
    rw [show n + (Nat.size i.start.natAbs + 1 + listCost (listCost factCost) i.slices +
        (Nat.size i.obj + 1) + (Nat.size i.time.natAbs + 1)) =
      n + (Nat.size i.time.natAbs + 1) + (Nat.size i.obj + 1) +
        listCost (listCost factCost) i.slices + (Nat.size i.start.natAbs + 1) by omega, h1]
    simp only [h2, h3, h4, Budget.raw_pure]

theorem dec_enc : ∀ i : Problem.Instance, dec (enc i) = some i := by
  intro i
  have h := decInst_parses.2 i [] ((instCode i).length - instCost i)
  rw [Nat.sub_add_cancel (decInst_parses.1 i), List.append_nil] at h
  show dec (instCode i) = some i
  unfold dec
  rw [(Budget.run_eq_some).2 ⟨_, h⟩]

end Spec

/-- **Lemma 6, second sentence** (Artale, Gnatenko, Ryzhikov, Zakharyaschev): for every 2-counter
machine `M` that does not halt (with non-negative counters along its computation), answering the
query `(π_M, G)` in data complexity is NL-hard under logspace many-one reductions, with instances
encoded by `Spec.enc`. -/
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.LogSpaceHard @Cslib.Complexity.NL Spec.enc {i | Problem.IsYes q i}
