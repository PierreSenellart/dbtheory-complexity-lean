import Problem
import CslibFrontier.Computability.Complexity.Classes.EXP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Words

/-!
# Statement of Corollary 4.15 (1): `⪯^cod`-specialization-existence is ExpTime-complete

`Spec.enc` encodes an annotated CQ (`Problem.Instance`) as a bit string with the encodings
of the library: each structure is identified with the tuple of its fields (`encOfEquiv`),
numbers are written in binary (`encNat`), pairs with `encPair` and lists with `encList`.
Its length is linear in `Problem.size` in both directions (`Spec.enc_length_le`,
`Spec.size_le_enc`). `MainStatement` says that the yes-instances of `Problem.IsYes` are
complete for `EXP` under polynomial-time many-one reductions, with respect to this encoding.
-/

namespace Spec

open Problem Turing.MultiTapeTM

/-! ## The encoding -/

/-- An atom is the pair of its relation symbol and its list of arguments. -/
def atomEquiv : Atom ≃ ℕ × List ℕ where
  toFun a := (a.rel, a.args)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A CQ is the pair of its list of answer variables and its list of body atoms. -/
def cqEquiv : CQ ≃ List ℕ × List Atom where
  toFun q := (q.head, q.body)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A data example is the pair of its list of facts and its tuple. -/
def dataExampleEquiv : DataExample ≃ List Atom × List ℕ where
  toFun e := (e.facts, e.tuple)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- An annotated CQ is the triple of its query, its positive examples and its negative
examples. -/
def instanceEquiv : Instance ≃ CQ × List DataExample × List DataExample where
  toFun x := (x.query, x.pos, x.neg)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Code of an atom / fact: the pair (relation symbol in binary, list of arguments in
binary). -/
def encAtom : Atom ↪ List Bool := encOfEquiv atomEquiv (encPair encNat (encList encNat))

/-- Code of a CQ: the pair (list of answer variables, list of body atoms). -/
def encCQ : CQ ↪ List Bool := encOfEquiv cqEquiv (encPair (encList encNat) (encList encAtom))

/-- Code of a data example: the pair (list of facts, tuple). -/
def encDataExample : DataExample ↪ List Bool :=
  encOfEquiv dataExampleEquiv (encPair (encList encAtom) (encList encNat))

/-- The encoding of annotated CQs as bit strings: the triple (query, positive examples,
negative examples), written as nested pairs. -/
def enc : Problem.Instance ↪ List Bool :=
  encOfEquiv instanceEquiv
    (encPair encCQ (encPair (encList encDataExample) (encList encDataExample)))

/-! ## Length bounds -/

theorem length_encList_le {α : Type} (f : α ↪ List Bool) (g : α → ℕ) (K : ℕ) (l : List α)
    (h : ∀ a ∈ l, 2 * (f a).length + 1 ≤ K * g a) :
    (encList f l).length ≤ K * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [encList_cons, List.length_append, length_frame, List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    rw [Nat.mul_add]
    omega

theorem le_length_encList {α : Type} (f : α ↪ List Bool) (g : α → ℕ) (l : List α)
    (h : ∀ a ∈ l, g a ≤ 2 * (f a).length + 1) :
    (l.map g).sum ≤ (encList f l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [encList_cons, List.length_append, length_frame, List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    omega

theorem length_encNat_le (n : ℕ) : (encNat n).length ≤ bitLen n := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le, bitLen]
  exact Nat.lt_pow_succ_log_self (by norm_num) n

theorem bitLen_le_length_encNat (n : ℕ) : bitLen n ≤ (encNat n).length + 1 := by
  rw [encNat_apply, Nat.size_eq_bits_len, bitLen]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : Nat.log 2 n < n.size := Nat.log_lt_of_lt_pow hn.ne' (Nat.lt_size_self n)
    omega

theorem bitLen_pos (n : ℕ) : 1 ≤ bitLen n := by simp [bitLen]

theorem length_encAtom (α : Atom) :
    (encAtom α).length = 2 * (encNat α.rel).length + 1 + (encList encNat α.args).length := by
  simp [encAtom, atomEquiv]

theorem length_encCQ (q : CQ) :
    (encCQ q).length =
      2 * (encList encNat q.head).length + 1 + (encList encAtom q.body).length := by
  simp [encCQ, cqEquiv]

theorem length_encDataExample (e : DataExample) :
    (encDataExample e).length =
      2 * (encList encAtom e.facts).length + 1 + (encList encNat e.tuple).length := by
  simp [encDataExample, dataExampleEquiv]

theorem length_enc (x : Instance) :
    (enc x).length = 2 * (encCQ x.query).length + 1 +
      (2 * (encList encDataExample x.pos).length + 1 +
        (encList encDataExample x.neg).length) := by
  simp [enc, instanceEquiv]

theorem length_encAtom_le (α : Atom) : (encAtom α).length ≤ 3 * α.size := by
  have h1 := length_encNat_le α.rel
  have h2 := length_encList_le encNat bitLen 3 α.args
    (fun a _ => by have := length_encNat_le a; have := bitLen_pos a; omega)
  rw [length_encAtom, Atom.size]
  omega

theorem le_length_encAtom (α : Atom) : α.size ≤ (encAtom α).length + 1 := by
  have h1 := bitLen_le_length_encNat α.rel
  have h2 := le_length_encList encNat bitLen α.args
    (fun a _ => by have := bitLen_le_length_encNat a; omega)
  rw [length_encAtom, Atom.size]
  omega

theorem atom_size_pos (α : Atom) : 1 ≤ α.size := by simp only [Atom.size]; omega

theorem length_encCQ_le (q : CQ) : (encCQ q).length ≤ 7 * q.size := by
  have h1 := length_encList_le encNat bitLen 3 q.head
    (fun a _ => by have := length_encNat_le a; have := bitLen_pos a; omega)
  have h2 := length_encList_le encAtom Atom.size 7 q.body
    (fun a _ => by have := length_encAtom_le a; have := atom_size_pos a; omega)
  rw [length_encCQ, CQ.size]
  omega

theorem le_length_encCQ (q : CQ) : q.size ≤ (encCQ q).length + 1 := by
  have h1 := le_length_encList encNat bitLen q.head
    (fun a _ => by have := bitLen_le_length_encNat a; omega)
  have h2 := le_length_encList encAtom Atom.size q.body
    (fun a _ => by have := le_length_encAtom a; omega)
  rw [length_encCQ, CQ.size]
  omega

theorem length_encDataExample_le (e : DataExample) :
    (encDataExample e).length ≤ 15 * e.size := by
  have h1 := length_encList_le encAtom Atom.size 7 e.facts
    (fun a _ => by have := length_encAtom_le a; have := atom_size_pos a; omega)
  have h2 := length_encList_le encNat bitLen 3 e.tuple
    (fun a _ => by have := length_encNat_le a; have := bitLen_pos a; omega)
  rw [length_encDataExample, DataExample.size]
  omega

theorem le_length_encDataExample (e : DataExample) :
    e.size ≤ (encDataExample e).length + 1 := by
  have h1 := le_length_encList encAtom Atom.size e.facts
    (fun a _ => by have := le_length_encAtom a; omega)
  have h2 := le_length_encList encNat bitLen e.tuple
    (fun a _ => by have := bitLen_le_length_encNat a; omega)
  rw [length_encDataExample, DataExample.size]
  omega

theorem dataExample_size_pos (e : DataExample) : 1 ≤ e.size := by
  simp only [DataExample.size]; omega

theorem cq_size_pos (q : CQ) : 1 ≤ q.size := by simp only [CQ.size]; omega

theorem length_enc_le (x : Instance) : (enc x).length ≤ 93 * size x := by
  have h0 := length_encCQ_le x.query
  have h0' := cq_size_pos x.query
  have h1 := length_encList_le encDataExample DataExample.size 31 x.pos
    (fun a _ => by have := length_encDataExample_le a; have := dataExample_size_pos a; omega)
  have h2 := length_encList_le encDataExample DataExample.size 31 x.neg
    (fun a _ => by have := length_encDataExample_le a; have := dataExample_size_pos a; omega)
  rw [length_enc, size]
  omega

theorem le_length_enc (x : Instance) : size x ≤ (enc x).length := by
  have h0 := le_length_encCQ x.query
  have h1 := le_length_encList encDataExample DataExample.size x.pos
    (fun a _ => by have := le_length_encDataExample a; omega)
  have h2 := le_length_encList encDataExample DataExample.size x.neg
    (fun a _ => by have := le_length_encDataExample a; omega)
  rw [length_enc, size]
  omega

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d :=
  ⟨93, 1, fun i => by have := length_enc_le i; rw [pow_one]; omega⟩

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d :=
  ⟨1, 1, fun i => by have := le_length_enc i; rw [pow_one]; omega⟩

end Spec

/-- Corollary 4.15 (1) of ten Cate, Kolaitis, Lutz, *Query Repairs* (ICDT 2025):
`⪯^cod`-specialization-existence is ExpTime-complete, i.e. the set of yes-instances is in
`EXP` and every problem in `EXP` reduces to it by a polynomial-time many-one reduction, with
annotated CQs encoded by `Spec.enc`. -/
def MainStatement : Prop :=
  Cslib.Complexity.PolyTimeComplete @Cslib.Complexity.EXP Spec.enc {i | Problem.IsYes i}
