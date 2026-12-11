import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Theorem 10 of Baccaert, Vandevoort, Ketsman (ICDT 2026): Schedulability is NP-complete

Instances of `Problem.Instance` are encoded as bit strings by composing the library's standard
encodings (`Turing.MultiTapeTM.encPair`, `encList`, `encBool`, `encNat`):

* an operation `o` is the pair `(type(o) = W, obj(o))`, encoded as
  `encPair encBool encNat`: the framed type bit followed by the binary digits of the object;
* a transaction is a list of operations, encoded with `encList` (concatenation of the framed
  encoded operations);
* the transaction set is a list of transactions, again encoded with `encList`;
* an instance is the pair `(txns, k)`, encoded with `encPair`: the framed encoded transaction
  list followed by the binary digits of `k` (`encNat`, little-endian).

The encoded length and `Problem.size` are linearly related in both directions
(`Spec.enc_length_le`, `Spec.size_le_enc`).
-/

namespace Spec

open Turing.MultiTapeTM

/-- The bit of an operation type: `true` for a write `W`, `false` for a read `R`. -/
def typeBit : Problem.OpType → Bool
  | Problem.OpType.R => false
  | Problem.OpType.W => true

/-- The operation type of a bit: `W` for `true`, `R` for `false`. -/
def bitType : Bool → Problem.OpType
  | false => Problem.OpType.R
  | true => Problem.OpType.W

/-- Operations as pairs (is it a write?, object). -/
def opEquiv : Problem.Operation ≃ Bool × ℕ where
  toFun o := (typeBit o.type, o.obj)
  invFun p := ⟨bitType p.1, p.2⟩
  left_inv o := by
    rcases o with ⟨t, n⟩
    cases t <;> rfl
  right_inv p := by
    rcases p with ⟨b, n⟩
    cases b <;> rfl

/-- Encoding of an operation: the framed type bit (`true` for a write) followed by the binary
digits of the object, least significant first. -/
def encOp : Problem.Operation ↪ List Bool :=
  opEquiv.toEmbedding.trans (encPair encBool encNat)

/-- Instances as pairs (transaction list, bound). -/
def instEquiv : Problem.Instance ≃ List Problem.Transaction × ℕ where
  toFun I := (I.txns, I.k)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Encoding of an instance: the framed `encList (encList encOp)` encoding of the list of
transactions, followed by the binary digits of `k`, least significant first. -/
def enc : Problem.Instance ↪ List Bool :=
  instEquiv.toEmbedding.trans (encPair (encList (encList encOp)) encNat)

/-! ### Length computations -/

theorem enc_apply (I : Problem.Instance) :
    enc I = frame (encList (encList encOp) I.txns) ++ I.k.bits := rfl

theorem length_encNat (n : ℕ) : (encNat n).length = n.size := by
  simp [Nat.size_eq_bits_len]

theorem size_le_bitLength (n : ℕ) : n.size ≤ Problem.bitLength n := by
  unfold Problem.bitLength
  rw [Nat.size_le]
  exact Nat.lt_pow_succ_log_self (by norm_num) n

theorem bitLength_le_size (n : ℕ) : Problem.bitLength n ≤ n.size + 1 := by
  unfold Problem.bitLength
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : Nat.log 2 n < n.size := Nat.log_lt_of_lt_pow (by omega) (Nat.lt_size_self n)
    omega

theorem length_encOp (o : Problem.Operation) : (encOp o).length = 3 + o.obj.size := by
  show (encPair encBool encNat (opEquiv o)).length = _
  rw [length_encPair]
  simp [opEquiv, Nat.size_eq_bits_len]

theorem length_encTxn (t : Problem.Transaction) :
    (encList encOp t).length = (t.map (fun o => 7 + 2 * o.obj.size)).sum := by
  rw [length_encList]
  congr 1
  apply List.map_congr_left
  intro o _
  rw [length_encOp]
  omega

theorem length_enc (I : Problem.Instance) :
    (enc I).length =
      2 * (I.txns.map (fun t => 2 * (t.map (fun o => 7 + 2 * o.obj.size)).sum + 1)).sum
        + 1 + I.k.size := by
  show (encPair (encList (encList encOp)) encNat (I.txns, I.k)).length = _
  rw [length_encPair, length_encList, length_encNat]
  simp only [length_encTxn]

/-! ### Polynomial relation between `enc` and `Problem.size` -/

theorem sum_map_le {α : Type*} (l : List α) (f g : α → ℕ) (h : ∀ a, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum :=
  List.sum_le_sum (fun a _ => h a)

theorem sum_map_mul {α : Type*} (l : List α) (f : α → ℕ) (c : ℕ) :
    (l.map (fun a => c * f a)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.mul_add]

theorem length_enc_le_size (I : Problem.Instance) : (enc I).length ≤ 29 * Problem.size I := by
  rw [length_enc]
  unfold Problem.size
  have hk := size_le_bitLength I.k
  have hk1 : 1 ≤ Problem.bitLength I.k := by unfold Problem.bitLength; omega
  have htx :
      (I.txns.map (fun t => 2 * (t.map (fun o => 7 + 2 * o.obj.size)).sum + 1)).sum ≤
        14 * (I.txns.map
          (fun t => 1 + (t.map (fun o => 1 + Problem.bitLength o.obj)).sum)).sum := by
    rw [← sum_map_mul]
    apply sum_map_le
    intro t
    have : (t.map (fun o => 7 + 2 * o.obj.size)).sum ≤
        7 * (t.map (fun o => 1 + Problem.bitLength o.obj)).sum := by
      rw [← sum_map_mul]
      apply sum_map_le
      intro o
      have := size_le_bitLength o.obj
      omega
    omega
  omega

theorem size_le_length_enc (I : Problem.Instance) : Problem.size I ≤ (enc I).length + 1 := by
  rw [length_enc]
  unfold Problem.size
  have hk := bitLength_le_size I.k
  have htx :
      (I.txns.map (fun t => 1 + (t.map (fun o => 1 + Problem.bitLength o.obj)).sum)).sum ≤
        (I.txns.map (fun t => 2 * (t.map (fun o => 7 + 2 * o.obj.size)).sum + 1)).sum := by
    apply sum_map_le
    intro t
    have : (t.map (fun o => 1 + Problem.bitLength o.obj)).sum ≤
        (t.map (fun o => 7 + 2 * o.obj.size)).sum := by
      apply sum_map_le
      intro o
      have := bitLength_le_size o.obj
      omega
    omega
  omega

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d :=
  ⟨29, 1, fun i => by have := length_enc_le_size i; rw [pow_one]; omega⟩

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d :=
  ⟨1, 1, fun i => by have := size_le_length_enc i; rw [pow_one, one_mul]; exact this⟩

end Spec

/-- Theorem 10: `Schedulability` is NP-complete, for the encoding `Spec.enc` of its instances. -/
def MainStatement : Prop := Cslib.Complexity.NPComplete Spec.enc {i | Problem.IsYes i}
