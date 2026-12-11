import Problem
import Coding
import CslibFrontier.Computability.Complexity.Classes.Oracle.Counting
import CslibFrontier.Computability.Complexity.Reduction.ManyOne

/-!
# Statement of Proposition 7.3 (claim on `q`) of "Shapley Revisited"

`Spec.enc` encodes an instance `(Dn, Dx, α)` of `SVC_q^R` as a bit string. The encoding is
built from self-delimiting codes:

* `bitsCode w` writes each bit `b` of the string `w` as the pair `true, b`, and ends with `false`;
* `natCode n` is `bitsCode` of the little-endian binary digits `Nat.bits n` of `n`;
* `listCode e l` writes each element `a` of `l` as `true` followed by `e a`, and ends with `false`;
* `factCode R(c₁, …, c_k)` is `natCode R` followed by `listCode natCode [c₁, …, c_k]`;
* `setCode D` is `listCode bitsCode` applied to the codes of the facts of `D`, sorted in
  lexicographic order (so the code of a finite set does not depend on a choice of order);
* `enc (Dn, Dx, α)` is `setCode Dn ++ setCode Dx ++ factCode α`.

The length of `enc I` and `Problem.size I` are within constant factors of each other.

`Spec.dec` is a decoder: it reads a bit string from left to right with parsers of these codes,
and `Spec.dec_enc` states that it inverts `Spec.enc`. The lists are read by a recursion on a
budget (`Coding.Budget.fix`), started with the length of the input as its budget.
-/

namespace Spec

open Problem

/-! ## Self-delimiting codes -/

/-- A code is *prefix-injective* when a code word followed by anything determines both the
encoded value and what follows it. -/
def PrefixInj {α : Type} (e : α → List Bool) : Prop :=
  ∀ a b s t, e a ++ s = e b ++ t → a = b ∧ s = t

/-- Self-delimiting code of a bit string: each bit `b` becomes `true, b`; the end is `false`. -/
def bitsCode (w : List Bool) : List Bool :=
  w.flatMap (fun b => [true, b]) ++ [false]

/-- Self-delimiting code of a list: each element `a` becomes `true` followed by `e a`; the end
is `false`. -/
def listCode {α : Type} (e : α → List Bool) (l : List α) : List Bool :=
  l.flatMap (fun a => true :: e a) ++ [false]

/-- Code of a natural number: the self-delimiting code of its little-endian binary digits. -/
def natCode (n : ℕ) : List Bool := bitsCode n.bits

/-- Code of a fact `R(c₁, …, c_k)`: the code of `R` followed by the code of the list of its
constants. -/
def factCode (f : Fact) : List Bool := natCode f.rel ++ listCode natCode f.args

/-- Code of a finite set of facts: the codes of its facts, sorted lexicographically, written as
a self-delimiting list of self-delimiting bit strings. -/
def setCode (D : Finset Fact) : List Bool :=
  listCode bitsCode ((D.image factCode).sort (· ≤ ·))

/-- Code of an instance `(Dn, Dx, α)`. -/
def encode (I : Instance) : List Bool := setCode I.endo ++ setCode I.exo ++ factCode I.alpha

/-! ## Injectivity -/

theorem bitsCode_prefixInj : PrefixInj bitsCode := by
  intro a
  induction a with
  | nil =>
    intro b s t h
    cases b with
    | nil => simpa [bitsCode] using h
    | cons x b => simp [bitsCode] at h
  | cons x a ih =>
    intro b s t h
    cases b with
    | nil => simp [bitsCode] at h
    | cons y b =>
      simp only [bitsCode, List.flatMap_cons, List.cons_append, List.nil_append,
        List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨hxy, h⟩ := h
      have := ih b s t (by simpa [bitsCode, List.append_assoc] using h)
      exact ⟨by rw [hxy, this.1], this.2⟩

theorem listCode_prefixInj {α : Type} {e : α → List Bool} (he : PrefixInj e) :
    PrefixInj (listCode e) := by
  intro a
  induction a with
  | nil =>
    intro b s t h
    cases b with
    | nil => simpa [listCode] using h
    | cons x b => simp [listCode] at h
  | cons x a ih =>
    intro b s t h
    cases b with
    | nil => simp [listCode] at h
    | cons y b =>
      simp only [listCode, List.flatMap_cons, List.cons_append, List.append_assoc,
        List.cons.injEq, true_and] at h
      obtain ⟨hxy, h⟩ := he x y _ _ h
      have := ih b s t (by simpa [listCode, List.append_assoc] using h)
      exact ⟨by rw [hxy, this.1], this.2⟩

theorem natCode_prefixInj : PrefixInj natCode := by
  intro a b s t h
  obtain ⟨h1, h2⟩ := bitsCode_prefixInj _ _ _ _ h
  exact ⟨Turing.MultiTapeTM.encNat.injective h1, h2⟩

theorem factCode_prefixInj : PrefixInj factCode := by
  intro a b s t h
  simp only [factCode, List.append_assoc] at h
  obtain ⟨h1, h⟩ := natCode_prefixInj _ _ _ _ h
  obtain ⟨h2, h3⟩ := listCode_prefixInj natCode_prefixInj _ _ _ _ h
  exact ⟨by cases a; cases b; simp_all, h3⟩

theorem factCode_injective : Function.Injective factCode := fun a b h =>
  (factCode_prefixInj a b [] [] (by simpa using h)).1

theorem setCode_prefixInj : PrefixInj setCode := by
  intro a b s t h
  obtain ⟨h1, h2⟩ := listCode_prefixInj bitsCode_prefixInj _ _ _ _ h
  refine ⟨?_, h2⟩
  have h3 := congrArg List.toFinset h1
  rw [Finset.sort_toFinset, Finset.sort_toFinset] at h3
  exact Finset.image_injective factCode_injective h3

theorem encode_injective : Function.Injective encode := by
  intro a b h
  simp only [encode, List.append_assoc] at h
  obtain ⟨h1, h⟩ := setCode_prefixInj _ _ _ _ h
  obtain ⟨h2, h⟩ := setCode_prefixInj _ _ _ _ h
  have h3 := factCode_injective (by simpa using h)
  cases a; cases b; simp_all

/-- The encoding of the instances of `SVC_q^R` as bit strings. -/
def enc : Instance ↪ List Bool := ⟨encode, encode_injective⟩

/-! ## Length bounds -/

theorem bitsCode_length (w : List Bool) : (bitsCode w).length = 2 * w.length + 1 := by
  induction w with
  | nil => simp [bitsCode]
  | cons x w ih =>
    simp only [bitsCode, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

theorem listCode_length {α : Type} (e : α → List Bool) (l : List α) :
    (listCode e l).length = (l.map fun a => (e a).length + 1).sum + 1 := by
  induction l with
  | nil => simp [listCode]
  | cons x l ih =>
    simp only [listCode, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem natCode_length (n : ℕ) : (natCode n).length = 2 * (Nat.digits 2 n).length + 1 := by
  rw [natCode, bitsCode_length, Nat.digits_two_eq_bits, List.length_map]

theorem natCode_length_le (n : ℕ) : (natCode n).length ≤ 3 * bitLength n := by
  rw [natCode_length, bitLength]; omega

theorem bitLength_le_natCode (n : ℕ) : bitLength n ≤ (natCode n).length := by
  rw [natCode_length, bitLength]; omega

theorem one_le_bitLength (n : ℕ) : 1 ≤ bitLength n := le_max_left _ _

theorem factCode_length_le (f : Fact) : (factCode f).length ≤ 4 * f.size := by
  rw [factCode, List.length_append, listCode_length, Fact.size]
  have h1 := natCode_length_le f.rel
  have h2 : (f.args.map fun a => (natCode a).length + 1).sum ≤
      (f.args.map fun a => 4 * bitLength a).sum := by
    apply List.sum_le_sum
    intro a _
    have := natCode_length_le a
    have := one_le_bitLength a
    omega
  have h3 : (f.args.map fun a => 4 * bitLength a).sum = 4 * (f.args.map bitLength).sum := by
    rw [List.sum_map_mul_left]
  omega

theorem size_le_factCode (f : Fact) : f.size ≤ (factCode f).length := by
  rw [factCode, List.length_append, listCode_length, Fact.size]
  have h1 := bitLength_le_natCode f.rel
  have h2 : (f.args.map bitLength).sum ≤ (f.args.map fun a => (natCode a).length + 1).sum := by
    apply List.sum_le_sum
    intro a _
    have := bitLength_le_natCode a
    omega
  omega

theorem setCode_length (D : Finset Fact) :
    (setCode D).length = ∑ f ∈ D, (2 * (factCode f).length + 2) + 1 := by
  rw [setCode, listCode_length]
  congr 1
  have hperm := ((Finset.sort_perm_toList (D.image factCode) (· ≤ ·)).map
    (fun a => (bitsCode a).length + 1)).sum_eq
  rw [hperm, Finset.sum_map_toList, Finset.sum_image (fun x _ y _ h => factCode_injective h)]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [bitsCode_length]

theorem setCode_length_le (D : Finset Fact) :
    (setCode D).length ≤ 10 * D.sum Fact.size + 1 := by
  rw [setCode_length, Finset.mul_sum]
  have : ∑ f ∈ D, (2 * (factCode f).length + 2) ≤ ∑ f ∈ D, 10 * f.size := by
    apply Finset.sum_le_sum
    intro f _
    have := factCode_length_le f
    have : 1 ≤ f.size := by rw [Fact.size]; omega
    omega
  omega

theorem sum_size_le_setCode (D : Finset Fact) : D.sum Fact.size ≤ (setCode D).length := by
  rw [setCode_length]
  have : D.sum Fact.size ≤ ∑ f ∈ D, (2 * (factCode f).length + 2) := by
    apply Finset.sum_le_sum
    intro f _
    have := size_le_factCode f
    omega
  omega

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨10, 1, fun i => ?_⟩
  change (encode i).length ≤ _
  rw [encode, List.length_append, List.length_append, Problem.size, pow_one]
  have := setCode_length_le i.endo
  have := setCode_length_le i.exo
  have := factCode_length_le i.alpha
  nlinarith

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun i => ?_⟩
  change _ ≤ 1 * ((encode i).length + 1) ^ 1
  rw [encode, List.length_append, List.length_append, Problem.size, pow_one]
  have := sum_size_le_setCode i.endo
  have := sum_size_le_setCode i.exo
  have := size_le_factCode i.alpha
  omega

/-! ## Decoding

The decoder reads a code word from left to right. A *parser* takes a bit string, reads a code
word at its front, and returns the value that the code word encodes together with the rest of the
string (`none` when there is no code word at the front). -/

/-- Parser of `bitsCode`: reads pairs `true, b` until a `false`. -/
def parseBits : List Bool → Option (List Bool × List Bool)
  | false :: r => some ([], r)
  | true :: b :: r =>
    match parseBits r with
    | some (w, r') => some (b :: w, r')
    | none => none
  | _ => none

/-- The natural number whose little-endian binary digits are the given bits. -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: l => Nat.bit b (bitsToNat l)

/-- Parser of `natCode`. -/
def parseNat (w : List Bool) : Option (ℕ × List Bool) :=
  match parseBits w with
  | some (bs, r) => some (bitsToNat bs, r)
  | none => none

/-- One step of the parser of `listCode e`, given a parser `p` of `e` and the parser `rec` of
the rest of the list: reads one element (after a `true`) or the end of the list (a `false`). -/
def parseListStep {α : Type} (p : List Bool → Option (α × List Bool))
    (rec : List Bool → Coding.Budget (List α × List Bool)) (w : List Bool) :
    Coding.Budget (List α × List Bool) :=
  match w with
  | false :: r => pure ([], r)
  | true :: r => do
    let (a, r₁) ← Coding.Budget.ofOption (p r)
    let (l, r₂) ← rec r₁
    pure (a :: l, r₂)
  | [] => Coding.Budget.fail

/-- Parser of `listCode e`, given a parser `p` of `e`, as a recursion on a budget: each call
reads one element or the end of the list. -/
def parseListB {α : Type} (p : List Bool → Option (α × List Bool)) :
    List Bool → Coding.Budget (List α × List Bool) :=
  Coding.Budget.fix fun rec w => parseListStep p rec w

/-- Parser of `listCode e`, given a parser `p` of `e`: `parseListB` started with the length of
the input as its budget. -/
def parseList {α : Type} (p : List Bool → Option (α × List Bool)) (w : List Bool) :
    Option (List α × List Bool) :=
  Coding.Budget.run (parseListB p w) w.length

/-- Parser of `factCode`. -/
def parseFact (w : List Bool) : Option (Fact × List Bool) :=
  match parseNat w with
  | some (rel, r) =>
    match parseList parseNat r with
    | some (args, r') => some (⟨rel, args⟩, r')
    | none => none
  | none => none

/-- Parser of `setCode`: reads the list of code words, decodes each of them as a fact, and
gathers the facts into a finite set. -/
def parseSet (w : List Bool) : Option (Finset Fact × List Bool) :=
  match parseList parseBits w with
  | some (codes, r) => some ((codes.filterMap fun c => (parseFact c).map Prod.fst).toFinset, r)
  | none => none

/-- The decoder: reads `setCode Dn`, `setCode Dx` and `factCode α`, and succeeds when nothing is
left after them. -/
def dec (w : List Bool) : Option Instance :=
  match parseSet w with
  | some (endo, r₁) =>
    match parseSet r₁ with
    | some (exo, r₂) =>
      match parseFact r₂ with
      | some (alpha, r₃) => if r₃.isEmpty then some ⟨endo, exo, alpha⟩ else none
      | none => none
    | none => none
  | none => none

/-! ## Correctness of the decoder -/

/-- A parser `p` reads the code `e`. -/
def Reads {α : Type} (p : List Bool → Option (α × List Bool)) (e : α → List Bool) : Prop :=
  ∀ a s, p (e a ++ s) = some (a, s)

theorem parseBits_reads : Reads parseBits bitsCode := by
  intro a s
  induction a with
  | nil => simp [bitsCode, parseBits]
  | cons b a ih =>
    simp only [bitsCode, List.flatMap_cons, List.cons_append, List.nil_append,
      List.append_assoc] at ih ⊢
    rw [parseBits, ih]

theorem bitsToNat_bits (n : ℕ) : bitsToNat n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [bitsToNat]
  | bit b n h ih => rw [Nat.bits_append_bit _ _ h, bitsToNat, ih]

theorem parseNat_reads : Reads parseNat natCode := by
  intro a s
  rw [parseNat, natCode, parseBits_reads]
  dsimp only
  rw [bitsToNat_bits]

theorem parseListB_raw {α : Type} {p : List Bool → Option (α × List Bool)}
    {e : α → List Bool} (hp : Reads p e) (l : List α) (s : List Bool) :
    ∀ k m, l.length + 1 ≤ k → l.length + 1 ≤ m →
      (Coding.Budget.fixAux (fun rec w => parseListStep p rec w) k (listCode e l ++ s)).raw m =
        some ((l, s), m - (l.length + 1)) := by
  induction l with
  | nil =>
    intro k m hk hm
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp [listCode, parseListStep]
  | cons a l ih =>
    intro k m hk hm
    simp only [List.length_cons] at hk hm
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have h1 : listCode e (a :: l) ++ s = true :: (e a ++ (listCode e l ++ s)) := by
      simp [listCode, List.append_assoc]
    rw [h1, Coding.Budget.raw_fixAux_succ, parseListStep.eq_2]
    simp only [Coding.Budget.raw_bind, hp a (listCode e l ++ s),
      Coding.Budget.raw_ofOption_some]
    rw [ih k m (by omega) (by omega)]
    simp only [Coding.Budget.raw_pure, List.length_cons]
    congr 2
    omega

theorem listCode_length_ge {α : Type} (e : α → List Bool) (l : List α) :
    l.length + 1 ≤ (listCode e l).length := by
  rw [listCode_length]
  have : l.length ≤ (l.map fun a => (e a).length + 1).sum := by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  omega

theorem parseList_reads {α : Type} {p : List Bool → Option (α × List Bool)}
    {e : α → List Bool} (hp : Reads p e) : Reads (parseList p) (listCode e) := by
  intro l s
  have hl := listCode_length_ge e l
  rw [parseList, parseListB, Coding.Budget.run_eq_some, Coding.Budget.raw_fix]
  exact ⟨_, parseListB_raw hp l s _ _ (by simp; omega) (by simp; omega)⟩

theorem parseFact_reads : Reads parseFact factCode := by
  intro a s
  rw [parseFact, factCode, List.append_assoc, parseNat_reads]
  dsimp only
  rw [parseList_reads parseNat_reads]

theorem parseSet_reads : Reads parseSet setCode := by
  intro D s
  rw [parseSet, setCode, parseList_reads parseBits_reads]
  simp only [Option.some.injEq, Prod.mk.injEq, and_true]
  ext f
  simp only [List.mem_toFinset, List.mem_filterMap, Finset.mem_sort, Finset.mem_image,
    Option.map_eq_some_iff]
  constructor
  · rintro ⟨c, ⟨g, hg, rfl⟩, ⟨x, hx, rfl⟩⟩
    have := parseFact_reads g []
    rw [List.append_nil] at this
    rw [this, Option.some.injEq] at hx
    rw [← hx]; exact hg
  · intro hf
    refine ⟨factCode f, ⟨f, hf, rfl⟩, ⟨(f, []), ?_, rfl⟩⟩
    simpa using parseFact_reads f []

theorem dec_enc : ∀ i : Problem.Instance, dec (enc i) = some i := by
  intro i
  change dec (encode i) = some i
  have h := parseFact_reads i.alpha []
  rw [List.append_nil] at h
  rw [dec, encode, List.append_assoc, parseSet_reads]
  dsimp only
  rw [parseSet_reads]
  dsimp only
  rw [h]
  rfl

end Spec

/-- Proposition 7.3 of the paper, claim on `q`: there is a CQ `q` such that `SVC_q^R` is
`#P`-hard, under polynomial-time Turing reductions with oracle access to the bits of
`|Dn|! · Sh(Dn, ξ^R_{q,Dx}, α)` (`Problem.count q`), the instances being encoded by `Spec.enc`. -/
def MainStatement : Prop :=
  ∀ c, ∃ q, Problem.caseOf q = c ∧
    Cslib.Complexity.HardUnder (fun enc f g => Cslib.Complexity.ComputableInPolyTimeWithOracle (Cslib.Complexity.bitGraph Spec.enc g) f enc Turing.MultiTapeTM.encNat) @Cslib.Complexity.SharpP (Problem.count q)
