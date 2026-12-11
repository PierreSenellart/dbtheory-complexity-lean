import Problem
import CslibFrontier.Computability.Complexity.Classes.PH.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary

/-!
# Encoding of the instances of CRPQ / UCRPQ minimization over SREs

`Spec.enc` encodes a `Problem.Instance` as a bit string, built from the library's
encodings of `Turing.MultiTapeTM`:

* natural numbers that are written in binary in `Problem.size` (letters, variables,
  the bound `k`) use `encNat` (little-endian binary);
* the alphabet size, which `Problem.size` counts in unary, uses `encUnary`;
* lists use `encList` (concatenation of framed elements);
* tuples use `encPair` (framed first component followed by the second);
* the two kinds of SRE factors use `encSum` (one tag bit).

`Spec.enc_length_le` and `Spec.size_le_enc` show that the encoding length and
`Problem.size` are linearly related.
-/

namespace Spec

open Turing.MultiTapeTM Problem

/-! ## The encoding -/

/-- An SRE factor as a sum: `a⁺` is `inl a`, `a₁ + ⋯ + aₘ` is `inr [a₁, …, aₘ]`. -/
def factorEquiv : SREFactor ≃ ℕ ⊕ List ℕ where
  toFun
    | .plus a => .inl a
    | .alt as => .inr as
  invFun
    | .inl a => .plus a
    | .inr as => .alt as
  left_inv f := by cases f <;> rfl
  right_inv s := by cases s <;> rfl

/-- SRE factors: a tag bit, then the letter in binary (`a⁺`) or the list of letters in
binary (`a₁ + ⋯ + aₘ`). -/
def encFactor : SREFactor ↪ List Bool :=
  factorEquiv.toEmbedding.trans (encSum encNat (encList encNat))

/-- SREs: the list of their factors. -/
def encSRE : SRE ↪ List Bool := encList encFactor

/-- An atom as the triple (source, label, target). -/
def atomEquiv : SREAtom ≃ ℕ × SRE × ℕ where
  toFun α := (α.src, α.label, α.tgt)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Atoms: source variable in binary, SRE label, target variable in binary. -/
def encAtom : SREAtom ↪ List Bool :=
  atomEquiv.toEmbedding.trans (encPair encNat (encPair encSRE encNat))

/-- An input CRPQ as the pair (output variables, atoms). -/
def crpqEquiv : SRECRPQ ≃ List ℕ × List SREAtom where
  toFun q := (q.outputs, q.atoms)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Input CRPQs: the list of output variables in binary, then the list of atoms. -/
def encCRPQ : SRECRPQ ↪ List Bool :=
  crpqEquiv.toEmbedding.trans (encPair (encList encNat) (encList encAtom))

/-- An instance as the triple (alphabet size, list of disjuncts, bound). -/
def instEquiv : Instance ≃ ℕ × List SRECRPQ × ℕ where
  toFun I := (I.alphabetSize, I.query, I.k)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Instances: the alphabet size in unary, the list of disjuncts of the query, and the
bound `k` in binary. -/
def enc : Instance ↪ List Bool :=
  instEquiv.toEmbedding.trans (encPair encUnary (encPair (encList encCRPQ) encNat))

/-! ## Lengths -/

theorem length_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    (encList e l).length = (l.map fun x => 2 * (e x).length + 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [length_frame, ih]

theorem sum_map_le_mul {α : Type} (l : List α) (f g : α → ℕ) (K : ℕ)
    (h : ∀ x ∈ l, f x ≤ K * g x) : (l.map f).sum ≤ K * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    omega

theorem length_encNat (m : ℕ) : (encNat m).length = m.size := by
  simp [Nat.size_eq_bits_len]

theorem encNat_le_bitLen (m : ℕ) : 2 * (encNat m).length + 1 ≤ 3 * bitLen m := by
  rw [length_encNat]
  have : m.size ≤ Nat.log 2 m + 1 := Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by norm_num) m)
  simp only [bitLen]
  omega

theorem bitLen_le_encNat (m : ℕ) : bitLen m ≤ 2 * (encNat m).length + 1 := by
  rw [length_encNat]
  have : Nat.log 2 m ≤ m.size := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · exact (Nat.log_lt_of_lt_pow hm.ne' (Nat.lt_size_self m)).le
  simp only [bitLen]
  omega

theorem bitLen_le_encNat' (m : ℕ) : bitLen m ≤ (encNat m).length + 1 := by
  rw [length_encNat]
  have : Nat.log 2 m < m.size ∨ m = 0 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · exact .inl (Nat.log_lt_of_lt_pow hm.ne' (Nat.lt_size_self m))
  simp only [bitLen]
  rcases this with h | rfl
  · omega
  · simp

theorem encFactor_le (f : SREFactor) : 2 * (encFactor f).length + 1 ≤ 6 * f.size := by
  cases f with
  | plus a =>
    have := encNat_le_bitLen a
    simp only [encNat_apply] at this
    simp [encFactor, factorEquiv, SREFactor.size]
    omega
  | alt as =>
    have := sum_map_le_mul as (fun x => 2 * (encNat x).length + 1) bitLen 3
      (fun x _ => encNat_le_bitLen x)
    simp only [encFactor, factorEquiv, SREFactor.size, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Equiv.coe_fn_mk, encSum_inr, List.length_cons, length_encList]
    simp only [encNat_apply] at this ⊢
    omega

theorem le_encFactor (f : SREFactor) : f.size ≤ 2 * (encFactor f).length + 1 := by
  cases f with
  | plus a =>
    have := bitLen_le_encNat' a
    simp only [encNat_apply] at this
    simp [encFactor, factorEquiv, SREFactor.size]
    omega
  | alt as =>
    have := sum_map_le_mul as bitLen (fun x => 2 * (encNat x).length + 1) 1
      (fun x _ => by simpa using bitLen_le_encNat x)
    simp only [encFactor, factorEquiv, SREFactor.size, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Equiv.coe_fn_mk, encSum_inr, List.length_cons, length_encList]
    simp only [encNat_apply] at this ⊢
    omega

theorem encSRE_le (e : SRE) : 2 * (encSRE e).length + 1 ≤ 12 * sreSize e := by
  have := sum_map_le_mul e (fun x => 2 * (encFactor x).length + 1) SREFactor.size 6
    (fun x _ => encFactor_le x)
  simp only [encSRE, length_encList, sreSize]
  omega

theorem le_encSRE (e : SRE) : sreSize e ≤ 2 * (encSRE e).length + 1 := by
  have := sum_map_le_mul e SREFactor.size (fun x => 2 * (encFactor x).length + 1) 1
    (fun x _ => by simpa using le_encFactor x)
  simp only [encSRE, length_encList, sreSize]
  omega

theorem length_encAtom (α : SREAtom) :
    (encAtom α).length = 2 * (encNat α.src).length + 1 +
      (2 * (encSRE α.label).length + 1 + (encNat α.tgt).length) := by
  simp only [encAtom, atomEquiv, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    Equiv.coe_fn_mk, length_encPair]

theorem encAtom_le (α : SREAtom) : 2 * (encAtom α).length + 1 ≤ 24 * α.size := by
  have h1 := encNat_le_bitLen α.src
  have h2 := encNat_le_bitLen α.tgt
  have h3 := encSRE_le α.label
  rw [length_encAtom]
  simp only [SREAtom.size]
  omega

theorem le_encAtom (α : SREAtom) : α.size ≤ 2 * (encAtom α).length + 1 := by
  have h1 := bitLen_le_encNat' α.src
  have h2 := bitLen_le_encNat' α.tgt
  have h3 := le_encSRE α.label
  rw [length_encAtom]
  simp only [SREAtom.size]
  omega

theorem length_encCRPQ (q : SRECRPQ) :
    (encCRPQ q).length = 2 * (encList encNat q.outputs).length + 1 +
      (encList encAtom q.atoms).length := by
  simp only [encCRPQ, crpqEquiv, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    Equiv.coe_fn_mk, length_encPair]

theorem encCRPQ_le (q : SRECRPQ) : 2 * (encCRPQ q).length + 1 ≤ 48 * q.size := by
  have h1 := sum_map_le_mul q.outputs (fun x => 2 * (encNat x).length + 1) bitLen 3
    (fun x _ => encNat_le_bitLen x)
  have h2 := sum_map_le_mul q.atoms (fun x => 2 * (encAtom x).length + 1) SREAtom.size 24
    (fun x _ => encAtom_le x)
  rw [length_encCRPQ, length_encList, length_encList]
  simp only [SRECRPQ.size]
  omega

theorem le_encCRPQ (q : SRECRPQ) : q.size ≤ 2 * (encCRPQ q).length + 1 := by
  have h1 := sum_map_le_mul q.outputs bitLen (fun x => 2 * (encNat x).length + 1) 1
    (fun x _ => by simpa using bitLen_le_encNat x)
  have h2 := sum_map_le_mul q.atoms SREAtom.size (fun x => 2 * (encAtom x).length + 1) 1
    (fun x _ => by simpa using le_encAtom x)
  rw [length_encCRPQ, length_encList, length_encList]
  simp only [SRECRPQ.size]
  omega

theorem length_enc (I : Instance) :
    (enc I).length = 2 * I.alphabetSize + 1 +
      (2 * (encList encCRPQ I.query).length + 1 + (encNat I.k).length) := by
  simp only [enc, instEquiv, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    Equiv.coe_fn_mk, length_encPair, encUnary_apply, List.length_replicate]

theorem enc_le (I : Instance) : (enc I).length ≤ 96 * size I := by
  have h1 := sum_map_le_mul I.query (fun x => 2 * (encCRPQ x).length + 1) SRECRPQ.size 48
    (fun x _ => encCRPQ_le x)
  have h2 := encNat_le_bitLen I.k
  rw [length_enc, length_encList]
  simp only [size]
  omega

theorem le_enc (I : Instance) : size I ≤ (enc I).length + 1 := by
  have h1 := sum_map_le_mul I.query SRECRPQ.size (fun x => 2 * (encCRPQ x).length + 1) 1
    (fun x _ => by simpa using le_encCRPQ x)
  have h2 := bitLen_le_encNat' I.k
  rw [length_enc, length_encList]
  simp only [size]
  omega

/-! ## Polynomial relation between encoding length and size -/

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d :=
  ⟨96, 1, fun i => by have := enc_le i; rw [pow_one]; omega⟩

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d :=
  ⟨1, 1, fun i => by have := le_enc i; rw [pow_one]; omega⟩

end Spec

/-- **Corollary 6.4, item 3** (Figueira, Morvan, Romero): for each of the two problems,
CRPQ minimization and UCRPQ minimization, restricted to input queries over simple regular
expressions, the set of yes-instances is `Π^p_2`-hard under polynomial-time many-one
reductions, for the encoding `Spec.enc`. -/
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.PiPHard 2 Spec.enc {i | Problem.IsYes q i}
