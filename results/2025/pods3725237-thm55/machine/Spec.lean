import Problem
import Coding
import CslibFrontier.Computability.Complexity.Classes.PH.Reduction

/-!
# Statement of Theorem 5.5: minimization of UCRPQ(SRE) is Π^p_2-complete

Figueira, Morvan, Romero, *Minimizing Conjunctive Regular Path Queries*, Theorem 5.5 (with
footnote 12): the minimization problem for UCRPQs, on input instances that are UCRPQ(SRE),
is Π^p_2-complete.

Instances of `Problem.Instance` are encoded as bit strings by `Spec.enc`, a prefix-free
encoding built from:

* `Spec.encNat`: a natural number in binary (`Nat.bits`), least significant bit first, each bit
  preceded by the marker `true`, and terminated by `false` (`Spec.encDigits`);
* `Spec.encList`: each element preceded by the marker `true`, the list terminated by `false`;
* a tag bit for each constructor of `Problem.SREFactor`;
* concatenation for tuples (structures and triples);
* the alphabet `A : Finset ℕ` as its elements in increasing order (`Finset.sort`).

The encoded length and `Problem.size` are within constant factors of each other
(`Spec.enc_length_le`, `Spec.size_le_enc`).

`Spec.dec` decodes a word: each decoder reads a code at the start of a word and returns the
value with the rest of the word. The decoder of lists, `Spec.decList`, is a recursion on a budget
(`Coding.Budget.fix`) of the length of the word plus one. `Spec.dec_enc` shows that `Spec.dec`
inverts `Spec.enc`.
-/

namespace Spec

open Problem

/-! ## Prefix-free codes -/

/-- A code `e` is prefix-free (and injective): `e a ++ r = e b ++ s` forces `a = b` and
`r = s`. -/
def PrefixFree {α : Type} (e : α → List Bool) : Prop :=
  ∀ a b r s, e a ++ r = e b ++ s → a = b ∧ r = s

/-- Code of a word of binary digits: each digit `b` written as `[true, b]`, the word terminated
by `false`. -/
def encDigits : List Bool → List Bool
  | [] => [false]
  | b :: l => true :: b :: encDigits l

/-- Binary code of a natural number: its binary digits `Nat.bits n`, least significant first,
coded by `encDigits` (each bit `b` written as `[true, b]`, terminated by `false`). -/
def encNat (n : ℕ) : List Bool := encDigits n.bits

/-- Code of a list: each element's code preceded by `true`, the list terminated by `false`. -/
def encList {α : Type} (e : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: l => true :: (e x ++ encList e l)

/-- Code of an SRE factor: tag `false` then the letter for `a⁺`; tag `true` then the list of
letters for `a₁ + ⋯ + aₘ`. -/
def encFactor : SREFactor → List Bool
  | .plus a => false :: encNat a
  | .alt as => true :: encList encNat as

/-- Code of an SRE: the list of its factors. -/
def encSRE (s : SRE) : List Bool := encList encFactor s

/-- Code of an atom `x —s→ y`: the codes of `x`, `s`, `y` in turn. -/
def encAtom (t : ℕ × SRE × ℕ) : List Bool := encNat t.1 ++ encSRE t.2.1 ++ encNat t.2.2

/-- Code of a CRPQ over SREs: the list of output variables, then the list of atoms. -/
def encCRPQ (γ : CRPQ SRE) : List Bool := encList encNat γ.outputs ++ encList encAtom γ.atoms

/-- Code of an alphabet: the list of its letters in increasing order. -/
def encAlphabet (A : Finset ℕ) : List Bool := encList encNat (A.sort (· ≤ ·))

/-- Code of an instance: alphabet, arity, list of disjuncts, bound `k`, in turn. -/
def encInstance (i : Instance) : List Bool :=
  encAlphabet i.alphabet ++ encNat i.query.arity ++ encList encCRPQ i.query.disjuncts ++
    encNat i.k

/-! ## Prefix-freeness -/

theorem encNat_zero : encNat 0 = [false] := by
  simp [encNat, encDigits]

theorem bits_of_ne_zero {n : ℕ} (h : n ≠ 0) : n.bits = (n % 2 == 1) :: (n / 2).bits := by
  obtain ⟨m, b, hb, rfl⟩ : ∃ m b, b < 2 ∧ n = 2 * m + b := ⟨n / 2, n % 2, by omega, by omega⟩
  have hm : (2 * m + b) / 2 = m := by omega
  have hr : (2 * m + b) % 2 = b := by omega
  rw [hm, hr]
  interval_cases b
  · rw [Nat.add_zero, Nat.bit0_bits _ (by omega)]; rfl
  · rw [Nat.bit1_bits]; rfl

theorem encNat_pos {n : ℕ} (h : n ≠ 0) :
    encNat n = true :: (n % 2 == 1) :: encNat (n / 2) := by
  simp only [encNat, bits_of_ne_zero h, encDigits]

theorem prefixFree_encNat : PrefixFree encNat := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b r s h
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      rcases Nat.eq_zero_or_pos b with hb | hb
      · subst hb; simpa [encNat_zero] using h
      · rw [encNat_zero, encNat_pos hb.ne'] at h; simp at h
    · rcases Nat.eq_zero_or_pos b with hb | hb
      · subst hb; rw [encNat_zero, encNat_pos ha.ne'] at h; simp at h
      · rw [encNat_pos ha.ne', encNat_pos hb.ne'] at h
        simp only [List.cons_append, List.cons.injEq, true_and] at h
        obtain ⟨hbit, hrest⟩ := h
        obtain ⟨hdiv, hrs⟩ := ih (a / 2) (by omega) (b / 2) r s hrest
        refine ⟨?_, hrs⟩
        have h1 : a % 2 = b % 2 := by
          rcases Nat.mod_two_eq_zero_or_one a with h | h <;>
            rcases Nat.mod_two_eq_zero_or_one b with h' | h' <;> simp_all
        omega

theorem prefixFree_encList {α : Type} {e : α → List Bool} (he : PrefixFree e) :
    PrefixFree (encList e) := by
  intro a
  induction a with
  | nil =>
    intro b r s h
    cases b with
    | nil => simpa [encList] using h
    | cons y l => simp [encList] at h
  | cons x l ih =>
    intro b r s h
    cases b with
    | nil => simp [encList] at h
    | cons y m =>
      simp only [encList, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
      obtain ⟨hxy, h⟩ := he x y _ _ h
      obtain ⟨hlm, hrs⟩ := ih m r s h
      exact ⟨by rw [hxy, hlm], hrs⟩

theorem prefixFree_append {α β : Type} {e : α → List Bool} {f : β → List Bool}
    (he : PrefixFree e) (hf : PrefixFree f) :
    PrefixFree (fun p : α × β => e p.1 ++ f p.2) := by
  intro a b r s h
  simp only [List.append_assoc] at h
  obtain ⟨h1, h⟩ := he _ _ _ _ h
  obtain ⟨h2, hrs⟩ := hf _ _ _ _ h
  exact ⟨Prod.ext h1 h2, hrs⟩

theorem prefixFree_encFactor : PrefixFree encFactor := by
  intro a b r s h
  cases a with
  | plus x =>
    cases b with
    | plus y =>
      simp only [encFactor, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := prefixFree_encNat _ _ _ _ h
      exact ⟨by rw [h1], h2⟩
    | alt l => simp [encFactor] at h
  | alt l =>
    cases b with
    | plus y => simp [encFactor] at h
    | alt m =>
      simp only [encFactor, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := prefixFree_encList prefixFree_encNat _ _ _ _ h
      exact ⟨by rw [h1], h2⟩

theorem prefixFree_encSRE : PrefixFree encSRE := prefixFree_encList prefixFree_encFactor

theorem prefixFree_encAtom : PrefixFree encAtom := by
  have h := prefixFree_append prefixFree_encNat
    (prefixFree_append prefixFree_encSRE prefixFree_encNat)
  intro a b r s hab
  apply h a b r s
  simpa [encAtom, List.append_assoc] using hab

theorem prefixFree_encCRPQ : PrefixFree encCRPQ := by
  have h := prefixFree_append (prefixFree_encList prefixFree_encNat)
    (prefixFree_encList prefixFree_encAtom)
  intro a b r s hab
  obtain ⟨h1, h2⟩ := h (a.outputs, a.atoms) (b.outputs, b.atoms) r s hab
  simp only [Prod.mk.injEq] at h1
  cases a; cases b
  simp_all

theorem prefixFree_encAlphabet : PrefixFree encAlphabet := by
  intro a b r s h
  obtain ⟨h1, h2⟩ := prefixFree_encList prefixFree_encNat _ _ _ _ h
  refine ⟨?_, h2⟩
  rw [← Finset.sort_toFinset a (· ≤ ·), ← Finset.sort_toFinset b (· ≤ ·), h1]

theorem prefixFree_encInstance : PrefixFree encInstance := by
  have h := prefixFree_append prefixFree_encAlphabet
    (prefixFree_append prefixFree_encNat
      (prefixFree_append (prefixFree_encList prefixFree_encCRPQ) prefixFree_encNat))
  intro a b r s hab
  obtain ⟨h1, h2⟩ := h (a.alphabet, a.query.arity, a.query.disjuncts, a.k)
    (b.alphabet, b.query.arity, b.query.disjuncts, b.k) r s
    (by simpa [encInstance, List.append_assoc] using hab)
  simp only [Prod.mk.injEq] at h1
  obtain ⟨A, ⟨n, D⟩, k⟩ := a
  obtain ⟨B, ⟨m, E⟩, l⟩ := b
  simp_all

/-- The encoding of instances as bit strings. -/
def enc : Problem.Instance ↪ List Bool where
  toFun := encInstance
  inj' a b h := (prefixFree_encInstance a b [] [] (by simpa using h)).1

theorem enc_apply (i : Problem.Instance) : enc i = encInstance i := rfl

/-! ## Length bounds -/

theorem bits_pos (n : ℕ) : 1 ≤ bits n := by simp [bits]

theorem bits_of_two_le {n : ℕ} (h : 2 ≤ n) : bits n = bits (n / 2) + 1 := by
  simp only [bits]
  rw [Nat.log_of_one_lt_of_le (by norm_num) h]

theorem encNat_length_le (n : ℕ) : (encNat n).length ≤ 3 * bits n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · simp [encNat_zero, bits]
      · rw [encNat_pos (by norm_num)]; simp [encNat_zero, bits]
    · rw [encNat_pos (by omega), bits_of_two_le h]
      have := ih (n / 2) (by omega)
      simp only [List.length_cons]
      omega

theorem bits_le_encNat_length (n : ℕ) : bits n ≤ (encNat n).length := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · simp [encNat_zero, bits]
      · rw [encNat_pos (by norm_num)]; simp [encNat_zero, bits]
    · rw [encNat_pos (by omega), bits_of_two_le h]
      have := ih (n / 2) (by omega)
      simp only [List.length_cons]
      omega

theorem encList_length {α : Type} (e : α → List Bool) (l : List α) :
    (encList e l).length = (l.map (fun x => (e x).length)).sum + l.length + 1 := by
  induction l with
  | nil => simp [encList]
  | cons x l ih => simp [encList, ih]; omega

theorem sum_le_sum_of_le {α : Type} {f g : α → ℕ} (l : List α) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem sum_map_mul {α : Type} (c : ℕ) (f : α → ℕ) (l : List α) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, Nat.mul_add]

theorem length_le_sum {α : Type} (f : α → ℕ) (l : List α) (h : ∀ x ∈ l, 1 ≤ f x) :
    l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    omega

/-- Upper bound on the length of a list code, from a linear bound on its elements' codes. -/
theorem encList_length_le {α : Type} (e : α → List Bool) (s : α → ℕ) (c : ℕ) (l : List α)
    (h : ∀ x ∈ l, (e x).length ≤ c * s x) (hs : ∀ x ∈ l, 1 ≤ s x) :
    (encList e l).length ≤ (c + 1) * (l.map s).sum + 1 := by
  rw [encList_length]
  have h1 := sum_le_sum_of_le l h
  rw [sum_map_mul] at h1
  have h2 := length_le_sum s l hs
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Lower bound on the length of a list code, from lower bounds on its elements' codes. -/
theorem le_encList_length {α : Type} (e : α → List Bool) (s : α → ℕ) (l : List α)
    (h : ∀ x ∈ l, s x ≤ (e x).length) :
    (l.map s).sum + l.length + 1 ≤ (encList e l).length := by
  rw [encList_length]
  have := sum_le_sum_of_le l h
  omega

theorem SREFactor.size_pos (f : SREFactor) : 1 ≤ f.size := by
  cases f <;> simp only [SREFactor.size] <;> omega

theorem encFactor_length_le (f : SREFactor) : (encFactor f).length ≤ 3 * f.size := by
  cases f with
  | plus a =>
    have := encNat_length_le a
    simp only [encFactor, List.length_cons, SREFactor.size]
    omega
  | alt as =>
    have := encList_length_le encNat bits 3 as (fun x _ => encNat_length_le x)
      (fun x _ => bits_pos x)
    have h2 := encList_length encNat as
    have h3 := sum_le_sum_of_le as (fun x _ => encNat_length_le x)
    rw [sum_map_mul] at h3
    simp only [encFactor, List.length_cons, SREFactor.size]
    omega

theorem le_encFactor_length (f : SREFactor) : f.size ≤ (encFactor f).length := by
  cases f with
  | plus a =>
    have := bits_le_encNat_length a
    simp only [encFactor, List.length_cons, SREFactor.size]
    omega
  | alt as =>
    have := le_encList_length encNat bits as (fun x _ => bits_le_encNat_length x)
    simp only [encFactor, List.length_cons, SREFactor.size]
    omega

theorem SRE.size_pos (s : SRE) : 1 ≤ SRE.size s := by
  simp [SRE.size]

theorem encSRE_length_le (s : SRE) : (encSRE s).length ≤ 4 * SRE.size s := by
  have := encList_length_le encFactor SREFactor.size 3 s (fun x _ => encFactor_length_le x)
    (fun x _ => SREFactor.size_pos x)
  simp only [encSRE, SRE.size]
  omega

theorem le_encSRE_length (s : SRE) : SRE.size s ≤ (encSRE s).length := by
  have := le_encList_length encFactor SREFactor.size s (fun x _ => le_encFactor_length x)
  simp only [encSRE, SRE.size]
  omega

/-- Size of an atom, as counted in `Problem.CRPQ.size`. -/
def atomSize (t : ℕ × SRE × ℕ) : ℕ := bits t.1 + SRE.size t.2.1 + bits t.2.2

theorem encAtom_length_le (t : ℕ × SRE × ℕ) : (encAtom t).length ≤ 4 * atomSize t := by
  have := encNat_length_le t.1
  have := encNat_length_le t.2.2
  have := encSRE_length_le t.2.1
  simp only [encAtom, atomSize, List.length_append]
  omega

theorem le_encAtom_length (t : ℕ × SRE × ℕ) : atomSize t ≤ (encAtom t).length := by
  have := bits_le_encNat_length t.1
  have := bits_le_encNat_length t.2.2
  have := le_encSRE_length t.2.1
  simp only [encAtom, atomSize, List.length_append]
  omega

theorem atomSize_pos (t : ℕ × SRE × ℕ) : 1 ≤ atomSize t := by
  have := bits_pos t.1
  simp only [atomSize]
  omega

theorem CRPQ.size_pos (γ : CRPQ SRE) : 1 ≤ CRPQ.size γ := by
  simp only [CRPQ.size]
  omega

theorem encCRPQ_length_le (γ : CRPQ SRE) : (encCRPQ γ).length ≤ 5 * CRPQ.size γ := by
  have h1 := encList_length_le encNat bits 3 γ.outputs (fun x _ => encNat_length_le x)
    (fun x _ => bits_pos x)
  have h2 := encList_length_le encAtom atomSize 4 γ.atoms (fun x _ => encAtom_length_le x)
    (fun x _ => atomSize_pos x)
  have h3 : CRPQ.size γ = 1 + (γ.outputs.map bits).sum + (γ.atoms.map atomSize).sum := rfl
  simp only [encCRPQ, List.length_append]
  omega

theorem le_encCRPQ_length (γ : CRPQ SRE) : CRPQ.size γ ≤ (encCRPQ γ).length := by
  have h1 := le_encList_length encNat bits γ.outputs (fun x _ => bits_le_encNat_length x)
  have h2 := le_encList_length encAtom atomSize γ.atoms (fun x _ => le_encAtom_length x)
  have h3 : CRPQ.size γ = 1 + (γ.outputs.map bits).sum + (γ.atoms.map atomSize).sum := rfl
  simp only [encCRPQ, List.length_append]
  omega

theorem sum_alphabet (A : Finset ℕ) :
    ∑ a ∈ A, bits a = ((A.sort (· ≤ ·)).map bits).sum := by
  conv_lhs => rw [← Finset.sort_toFinset A (· ≤ ·)]
  exact List.sum_toFinset _ (Finset.sort_nodup A (· ≤ ·))

theorem encInstance_length_le (i : Instance) :
    (encInstance i).length ≤ 6 * (Problem.size i + 1) := by
  have h1 := encList_length_le encNat bits 3 (i.alphabet.sort (· ≤ ·))
    (fun x _ => encNat_length_le x) (fun x _ => bits_pos x)
  have h2 := encList_length_le encCRPQ CRPQ.size 5 i.query.disjuncts
    (fun x _ => encCRPQ_length_le x) (fun x _ => CRPQ.size_pos x)
  have h3 := encNat_length_le i.query.arity
  have h4 := encNat_length_le i.k
  have h5 := sum_alphabet i.alphabet
  simp only [encInstance, encAlphabet, List.length_append, Problem.size]
  omega

theorem le_encInstance_length (i : Instance) : Problem.size i ≤ (encInstance i).length := by
  have h1 := le_encList_length encNat bits (i.alphabet.sort (· ≤ ·))
    (fun x _ => bits_le_encNat_length x)
  have h2 := le_encList_length encCRPQ CRPQ.size i.query.disjuncts
    (fun x _ => le_encCRPQ_length x)
  have h3 := bits_le_encNat_length i.query.arity
  have h4 := bits_le_encNat_length i.k
  have h5 := sum_alphabet i.alphabet
  have h6 := Finset.length_sort (s := i.alphabet) (· ≤ ·)
  simp only [encInstance, encAlphabet, List.length_append, Problem.size]
  omega

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d :=
  ⟨6, 1, fun i => by simpa [enc_apply] using encInstance_length_le i⟩

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d :=
  ⟨1, 1, fun i => by
    have := le_encInstance_length i
    rw [enc_apply, pow_one, one_mul]
    omega⟩

/-! ## Decoding

Each decoder reads a code at the start of a word and returns the decoded value with the rest of
the word, or `none` when the word does not start with a code. -/

/-- Decoder of `encNat`: `false` is `0`; `true, b` followed by the code of `m` is `2m + b`. -/
def decNat : List Bool → Option (ℕ × List Bool)
  | false :: r => some (0, r)
  | true :: b :: r => match decNat r with
    | none => none
    | some (m, r') => some (2 * m + b.toNat, r')
  | _ => none

/-- One step of the decoder of `encList`: `false` ends the list; `true` is followed by the
code of an element, read by `p`, then by the code of the rest of the list, read by `rec`. -/
def listStep {α : Type} (p : List Bool → Option (α × List Bool))
    (rec : List Bool → Coding.Budget (List α × List Bool)) :
    List Bool → Coding.Budget (List α × List Bool)
  | false :: r => pure ([], r)
  | true :: r => Coding.Budget.ofOption (p r) >>= fun xr =>
      rec xr.2 >>= fun ys => pure (xr.1 :: ys.1, ys.2)
  | [] => Coding.Budget.fail

/-- Decoder of `encList`, with `p` the decoder of the elements: one step per element and one
for the end of the list, on a budget of the length of the word plus one. -/
def decList {α : Type} (p : List Bool → Option (α × List Bool)) (w : List Bool) :
    Option (List α × List Bool) :=
  (Coding.Budget.fix (listStep p) w).run (w.length + 1)

/-- Decoder of `encFactor`. -/
def decFactor : List Bool → Option (SREFactor × List Bool)
  | false :: r => (decNat r).map fun ar => (.plus ar.1, ar.2)
  | true :: r => (decList decNat r).map fun ar => (.alt ar.1, ar.2)
  | [] => none

/-- Decoder of `encSRE`. -/
def decSRE (w : List Bool) : Option (SRE × List Bool) := decList decFactor w

/-- Decoder of `encAtom`. -/
def decAtom (w : List Bool) : Option ((ℕ × SRE × ℕ) × List Bool) :=
  (decNat w).bind fun xr => (decSRE xr.2).bind fun sr =>
    (decNat sr.2).map fun yr => ((xr.1, sr.1, yr.1), yr.2)

/-- Decoder of `encCRPQ`. -/
def decCRPQ (w : List Bool) : Option (CRPQ SRE × List Bool) :=
  (decList decNat w).bind fun orr =>
    (decList decAtom orr.2).map fun ar => (⟨orr.1, ar.1⟩, ar.2)

/-- Decoder of `encAlphabet`: the set of the letters of the list. -/
def decAlphabet (w : List Bool) : Option (Finset ℕ × List Bool) :=
  (decList decNat w).map fun lr => (lr.1.toFinset, lr.2)

/-- Decoder of `encInstance`. -/
def decInstance (w : List Bool) : Option (Instance × List Bool) :=
  (decAlphabet w).bind fun ar => (decNat ar.2).bind fun nr =>
    (decList decCRPQ nr.2).bind fun dr => (decNat dr.2).map fun kr =>
      (⟨ar.1, ⟨nr.1, dr.1⟩, kr.1⟩, kr.2)

/-- The decoder: the instance whose code is the whole word, if there is one. -/
def dec (w : List Bool) : Option Problem.Instance :=
  match decInstance w with
  | some (i, []) => some i
  | _ => none

/-! ### Correctness of the decoders -/

/-- `p` reads the codes of `e`: on a code followed by any word, it returns the value and that
word. -/
def Reads {α : Type} (p : List Bool → Option (α × List Bool)) (e : α → List Bool) : Prop :=
  ∀ x r, p (e x ++ r) = some (x, r)

theorem reads_decNat : Reads decNat encNat := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro r
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [encNat_zero, decNat]
    · rw [encNat_pos h.ne']
      simp only [List.cons_append, decNat, ih (n / 2) (by omega) r]
      congr
      rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;> simp [h2] <;> omega

theorem fixAux_listStep {α : Type} {p : List Bool → Option (α × List Bool)}
    {e : α → List Bool} (hp : Reads p e) (l : List α) (r : List Bool) (k m : ℕ)
    (hk : l.length + 1 ≤ k) (hm : l.length + 1 ≤ m) :
    (Coding.Budget.fixAux (listStep p) k (encList e l ++ r)).raw m =
      some ((l, r), m - (l.length + 1)) := by
  induction l generalizing k m with
  | nil =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hm; omega⟩
    simp [encList, listStep]
  | cons x l ih =>
    simp only [List.length_cons] at hk hm
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [encList, List.cons_append, Coding.Budget.raw_fixAux_succ, listStep,
      Coding.Budget.raw_bind, List.append_assoc, hp x, Coding.Budget.raw_ofOption_some,
      ih k m (by omega) (by omega), Coding.Budget.raw_pure, List.length_cons]
    congr 2
    omega

theorem reads_decList {α : Type} {p : List Bool → Option (α × List Bool)}
    {e : α → List Bool} (hp : Reads p e) : Reads (decList p) (encList e) := by
  intro l r
  have hlen : l.length + 1 ≤ (encList e l ++ r).length := by
    rw [List.length_append, encList_length]; omega
  unfold decList Coding.Budget.run
  rw [Coding.Budget.raw_fix, fixAux_listStep hp l r _ _ (by omega) (by omega)]
  rfl

theorem reads_decFactor : Reads decFactor encFactor := by
  intro f r
  cases f with
  | plus a => simp [encFactor, decFactor, reads_decNat a r]
  | alt as => simp [encFactor, decFactor, reads_decList reads_decNat as r]

theorem reads_decSRE : Reads decSRE encSRE := reads_decList reads_decFactor

theorem reads_decAtom : Reads decAtom encAtom := by
  intro t r
  obtain ⟨x, s, y⟩ := t
  simp [encAtom, decAtom, List.append_assoc, reads_decNat x, reads_decSRE s, reads_decNat y]

theorem reads_decCRPQ : Reads decCRPQ encCRPQ := by
  intro γ r
  obtain ⟨os, as⟩ := γ
  simp [encCRPQ, decCRPQ, List.append_assoc, reads_decList reads_decNat os,
    reads_decList reads_decAtom as]

theorem reads_decAlphabet : Reads decAlphabet encAlphabet := by
  intro A r
  simp [encAlphabet, decAlphabet, reads_decList reads_decNat _ r]

theorem reads_decInstance : Reads decInstance encInstance := by
  intro i r
  obtain ⟨A, ⟨n, D⟩, k⟩ := i
  simp [encInstance, decInstance, List.append_assoc, reads_decAlphabet A,
    reads_decNat n, reads_decList reads_decCRPQ D, reads_decNat k]

theorem dec_enc : ∀ i : Problem.Instance, dec (enc i) = some i := by
  intro i
  have h := reads_decInstance i []
  rw [List.append_nil] at h
  simp [dec, enc_apply, h]

end Spec

/-- **Theorem 5.5** (Figueira, Morvan, Romero): the minimization problem for UCRPQs, on input
instances that are UCRPQ(SRE), is Π^p_2-complete, under polynomial-time many-one reductions,
with instances encoded by `Spec.enc`. -/
def MainStatement : Prop := Cslib.Complexity.PiPComplete 2 Spec.enc {i | Problem.IsYes i}
