import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Complexity.Classes.EXPSPACE
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat

/-!
# Statement of Proposition 3.10 of "Minimizing Conjunctive Regular Path Queries"

Testing whether a (U)CRPQ is strongly minimal is ExpSpace-hard, for both classes of queries
(`Problem.Param.crpq` and `Problem.Param.ucrpq`).

Instances are encoded as bit strings with the library's standard encodings: natural numbers in
binary (`encNat`), lists as the concatenation of their framed elements (`encList`), pairs as the
framed first component followed by the second (`encPair`), and structures as the tuple of their
fields (`encOfEquiv`).
-/

namespace Spec

open Turing.MultiTapeTM

/-! ## The encoding -/

/-- A transition `(p, a, q)`: the triple of its numbers in binary. -/
def encTrans : ℕ × ℕ × ℕ ↪ List Bool := encPair encNat (encPair encNat encNat)

/-- An NFA as the tuple of its fields. -/
def nfaEquiv : Problem.NFAData ≃ List ℕ × List ℕ × List (ℕ × ℕ × ℕ) where
  toFun A := (A.initial, A.final, A.trans)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- An NFA: its lists of initial states, final states and transitions. -/
def encNFA : Problem.NFAData ↪ List Bool :=
  encOfEquiv nfaEquiv (encPair (encList encNat) (encPair (encList encNat) (encList encTrans)))

/-- An atom as the tuple of its fields. -/
def atomEquiv : Problem.AtomData ≃ ℕ × Problem.NFAData × ℕ where
  toFun e := (e.src, e.lang, e.tgt)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- An atom: its source variable, its NFA and its target variable. -/
def encAtom : Problem.AtomData ↪ List Bool :=
  encOfEquiv atomEquiv (encPair encNat (encPair encNFA encNat))

/-- A CRPQ as the tuple of its fields. -/
def crpqEquiv : Problem.CRPQData ≃ List ℕ × List Problem.AtomData where
  toFun γ := (γ.out, γ.atoms)
  invFun t := ⟨t.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A CRPQ: its output tuple and its list of atoms. -/
def encCRPQ : Problem.CRPQData ↪ List Bool :=
  encOfEquiv crpqEquiv (encPair (encList encNat) (encList encAtom))

/-- A UCRPQ as its list of disjuncts. -/
def ucrpqEquiv : Problem.UCRPQData ≃ List Problem.CRPQData where
  toFun Γ := Γ.disjuncts
  invFun l := ⟨l⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encoding of instances: a UCRPQ as the list of its disjuncts. -/
def enc : Problem.Instance ↪ List Bool := encOfEquiv ucrpqEquiv (encList encCRPQ)

/-! ## Encoding length and instance size -/

private theorem sum_le_mul {α : Type*} (l : List α) (f g : α → ℕ) (c : ℕ)
    (h : ∀ x ∈ l, f x ≤ c * g x) : (l.map f).sum ≤ c * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    omega

private theorem len_encNat (n : ℕ) : (encNat n).length = Nat.size n := by
  simp [Nat.size_eq_bits_len]

private theorem len_listNat (l : List ℕ) :
    (encList encNat l).length = (l.map fun n => 2 * Nat.size n + 1).sum := by
  rw [length_encList]; simp [Nat.size_eq_bits_len]

private theorem listNat_upper (l : List ℕ) :
    (encList encNat l).length ≤ 2 * Problem.listSize l := by
  rw [len_listNat, Problem.listSize]
  have := sum_le_mul l (fun n => 2 * Nat.size n + 1) Problem.numSize 2
    (fun x _ => by simp only [Problem.numSize]; omega)
  omega

private theorem listNat_lower (l : List ℕ) :
    Problem.listSize l ≤ (encList encNat l).length + 1 := by
  rw [len_listNat, Problem.listSize]
  have := sum_le_mul l Problem.numSize (fun n => 2 * Nat.size n + 1) 1
    (fun x _ => by simp only [Problem.numSize]; omega)
  omega

/-- Size of a transition, as counted in `Problem.NFAData.size`. -/
private def transSize (t : ℕ × ℕ × ℕ) : ℕ :=
  Problem.numSize t.1 + Problem.numSize t.2.1 + Problem.numSize t.2.2 + 1

private theorem len_encTrans (t : ℕ × ℕ × ℕ) :
    (encTrans t).length = 2 * Nat.size t.1 + 1 + (2 * Nat.size t.2.1 + 1 + Nat.size t.2.2) := by
  simp [encTrans, Nat.size_eq_bits_len]

private theorem trans_upper (t : ℕ × ℕ × ℕ) : 2 * (encTrans t).length + 1 ≤ 5 * transSize t := by
  rw [len_encTrans]; simp only [transSize, Problem.numSize]; omega

private theorem trans_lower (t : ℕ × ℕ × ℕ) : transSize t ≤ 2 * (2 * (encTrans t).length + 1) := by
  rw [len_encTrans]; simp only [transSize, Problem.numSize]; omega

private theorem len_encNFA (A : Problem.NFAData) :
    (encNFA A).length = 2 * (encList encNat A.initial).length + 1 +
      (2 * (encList encNat A.final).length + 1 +
        (A.trans.map fun t => 2 * (encTrans t).length + 1).sum) := by
  simp only [encNFA, encOfEquiv_apply, length_encPair, length_encList encTrans]
  rfl

private theorem nfa_upper (A : Problem.NFAData) : (encNFA A).length ≤ 5 * A.size := by
  rw [len_encNFA]
  have h1 := listNat_upper A.initial
  have h2 := listNat_upper A.final
  have h3 := sum_le_mul A.trans (fun t => 2 * (encTrans t).length + 1) transSize 5
    (fun t _ => trans_upper t)
  have e : A.size = Problem.listSize A.initial + Problem.listSize A.final +
      (A.trans.map transSize).sum + 1 := rfl
  omega

private theorem nfa_lower (A : Problem.NFAData) : A.size ≤ 3 * ((encNFA A).length + 1) := by
  rw [len_encNFA]
  have h1 := listNat_lower A.initial
  have h2 := listNat_lower A.final
  have h3 := sum_le_mul A.trans transSize (fun t => 2 * (encTrans t).length + 1) 2
    (fun t _ => trans_lower t)
  have e : A.size = Problem.listSize A.initial + Problem.listSize A.final +
      (A.trans.map transSize).sum + 1 := rfl
  omega

private theorem len_encAtom (e : Problem.AtomData) :
    (encAtom e).length = 2 * Nat.size e.src + 1 + (2 * (encNFA e.lang).length + 1 +
      Nat.size e.tgt) := by
  simp only [encAtom, encOfEquiv_apply, length_encPair, len_encNat]
  rfl

private theorem atom_upper (e : Problem.AtomData) : (encAtom e).length ≤ 10 * e.size := by
  rw [len_encAtom]
  have := nfa_upper e.lang
  simp only [Problem.AtomData.size, Problem.numSize]
  omega

private theorem atom_lower (e : Problem.AtomData) : e.size ≤ 3 * ((encAtom e).length + 1) := by
  rw [len_encAtom]
  have := nfa_lower e.lang
  simp only [Problem.AtomData.size, Problem.numSize]
  omega

private theorem len_encCRPQ (γ : Problem.CRPQData) :
    (encCRPQ γ).length = 2 * (encList encNat γ.out).length + 1 +
      (γ.atoms.map fun e => 2 * (encAtom e).length + 1).sum := by
  simp only [encCRPQ, encOfEquiv_apply, length_encPair, length_encList encAtom]
  rfl

private theorem crpq_upper (γ : Problem.CRPQData) : (encCRPQ γ).length ≤ 21 * γ.size := by
  rw [len_encCRPQ]
  have h1 := listNat_upper γ.out
  have h3 := sum_le_mul γ.atoms (fun e => 2 * (encAtom e).length + 1) Problem.AtomData.size 21
    (fun e _ => by have := atom_upper e; simp only [Problem.AtomData.size] at this ⊢; omega)
  simp only [Problem.CRPQData.size]
  omega

private theorem crpq_lower (γ : Problem.CRPQData) : γ.size ≤ 3 * ((encCRPQ γ).length + 1) := by
  rw [len_encCRPQ]
  have h1 := listNat_lower γ.out
  have h3 := sum_le_mul γ.atoms Problem.AtomData.size (fun e => 2 * (encAtom e).length + 1) 3
    (fun e _ => by have := atom_lower e; omega)
  simp only [Problem.CRPQData.size]
  omega

private theorem len_enc (Γ : Problem.Instance) :
    (enc Γ).length = (Γ.disjuncts.map fun γ => 2 * (encCRPQ γ).length + 1).sum := by
  simp only [enc, encOfEquiv_apply, length_encList encCRPQ]
  rfl

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨43, 1, fun Γ => ?_⟩
  rw [len_enc, pow_one]
  have h := sum_le_mul Γ.disjuncts (fun γ => 2 * (encCRPQ γ).length + 1) Problem.CRPQData.size 43
    (fun γ _ => by
      have := crpq_upper γ
      have : 1 ≤ γ.size := by simp only [Problem.CRPQData.size]; omega
      omega)
  simp only [Problem.size]
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨3, 1, fun Γ => ?_⟩
  rw [len_enc, pow_one]
  have h := sum_le_mul Γ.disjuncts Problem.CRPQData.size (fun γ => 2 * (encCRPQ γ).length + 1) 3
    (fun γ _ => by have := crpq_lower γ; omega)
  simp only [Problem.size]
  omega

end Spec

/-- Proposition 3.10: for each class of queries (CRPQs and UCRPQs), testing whether a query of
the class is strongly minimal is ExpSpace-hard under polynomial-time many-one reductions, with
instances encoded by `Spec.enc`. -/
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.PolyTimeHard @Cslib.Complexity.EXPSPACE Spec.enc {i | Problem.IsYes q i}
