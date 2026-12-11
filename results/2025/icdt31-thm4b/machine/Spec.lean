import Problem
import CslibFrontier.Computability.Complexity.Classes.LogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary

/-!
# Answering linear datalog^○◇ queries is NL-complete (data complexity): statement

Encoding of the instances of `Problem` as bit strings, built from the library's encodings:
binary natural numbers (`encNat`), binary sign-magnitude integers (`encIntBin`), framed pairs
(`encPair`) and lists of framed elements (`encList`, `encBits`). A slice of a temporal database, a
finite set of ground atoms, is written as the list of the codes of its atoms in increasing
lexicographic order, without repetition.
-/

namespace Spec

open Turing.MultiTapeTM

/-! ## The encoding -/

/-- The fields of a ground atom: relation name, relation arity, arguments. -/
def atomFields (a : Problem.GroundAtom) : ℕ × ℕ × List ℕ :=
  (a.rel.name, a.rel.arity, a.args)

theorem atomFields_injective : Function.Injective atomFields := by
  rintro ⟨⟨n, k⟩, l⟩ ⟨⟨n', k'⟩, l'⟩ h
  simp only [atomFields, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

/-- A ground atom `R(d₁, …, dₘ)`: the framed binary name of `R`, the framed binary arity of
`R`, then the list of the binary arguments, each framed. -/
def encAtom : Problem.GroundAtom ↪ List Bool :=
  ⟨fun a => encPair encNat (encPair encNat (encList encNat)) (atomFields a),
    fun _ _ h => atomFields_injective
      ((encPair encNat (encPair encNat (encList encNat))).injective h)⟩

/-- The codes of the atoms of a slice, sorted in increasing lexicographic order (`false < true`,
a proper prefix first), without repetition. -/
def sliceCodes (S : Finset Problem.GroundAtom) : List (List Bool) :=
  (S.map encAtom).sort (· ≤ ·)

theorem sliceCodes_injective : Function.Injective sliceCodes := by
  intro S T h
  have h' : S.map encAtom = T.map encAtom := by
    ext w
    rw [← Finset.mem_sort (· ≤ ·), ← Finset.mem_sort (s := T.map encAtom) (· ≤ ·)]
    exact iff_of_eq (congrArg (w ∈ ·) h)
  exact Finset.map_injective encAtom h'

/-- A slice (a finite set of ground atoms): the list of the codes of its atoms in increasing
lexicographic order, each code framed. -/
def encSlice : Finset Problem.GroundAtom ↪ List Bool :=
  ⟨fun S => encList encBits (sliceCodes S),
    fun _ _ h => sliceCodes_injective ((encList encBits).injective h)⟩

/-- The fields of an instance: first timestamp, slices, tuple, timestamp. -/
def instFields (i : Problem.Instance) : ℤ × List (Finset Problem.GroundAtom) × List ℕ × ℤ :=
  (i.db.start, i.db.slices, i.tuple, i.time)

theorem instFields_injective : Function.Injective instFields := by
  rintro ⟨⟨s, l⟩, t, z⟩ ⟨⟨s', l'⟩, t', z'⟩ h
  simp only [instFields, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- The encoding of the instances: the framed first timestamp `l` of the database (binary,
sign-magnitude), the framed list of its slices `D_l, …, D_r` in order (each framed), the framed
tuple `d̄` (a list of framed binary numbers), and the timestamp `ℓ` (binary, sign-magnitude). -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun i => encPair encIntBin (encPair (encList encSlice) (encPair (encList encNat) encIntBin))
      (instFields i),
    fun _ _ h => instFields_injective
      ((encPair encIntBin (encPair (encList encSlice)
        (encPair (encList encNat) encIntBin))).injective h)⟩

/-! ## Length of the encoding -/

theorem length_frame (w : List Bool) : (frame w).length = 2 * w.length + 1 := by
  simp [frame, List.length_flatMap]
  ring

theorem length_encNat (n : ℕ) : (encNat n).length = Nat.size n := by
  simp [Nat.size_eq_bits_len]

theorem length_encAtom (a : Problem.GroundAtom) :
    (encAtom a).length = (2 * Nat.size a.rel.name + 1) + (2 * Nat.size a.rel.arity + 1) +
      (a.args.map fun n => 2 * Nat.size n + 1).sum := by
  simp only [encAtom, Function.Embedding.coeFn_mk, encPair_apply, atomFields, List.length_append,
    length_frame, length_encNat, length_encList]
  omega

theorem bits_le_length_encAtom (a : Problem.GroundAtom) :
    a.bits ≤ (encAtom a).length := by
  rw [length_encAtom]
  simp only [Problem.GroundAtom.bits]
  have : (a.args.map Problem.natBits).sum ≤ (a.args.map fun n => 2 * Nat.size n + 1).sum :=
    List.sum_le_sum (fun n _ => by simp only [Problem.natBits]; omega)
  simp only [Problem.natBits] at *
  omega

theorem length_encAtom_le (a : Problem.GroundAtom) :
    (encAtom a).length ≤ 2 * a.bits := by
  rw [length_encAtom]
  simp only [Problem.GroundAtom.bits]
  have : (a.args.map fun n => 2 * Nat.size n + 1).sum ≤
      (a.args.map fun n => 2 * Problem.natBits n).sum :=
    List.sum_le_sum (fun n _ => by simp only [Problem.natBits]; omega)
  rw [List.sum_map_mul_left] at this
  simp only [Problem.natBits] at *
  omega

theorem one_le_bits (a : Problem.GroundAtom) : 1 ≤ a.bits := by
  simp only [Problem.GroundAtom.bits, Problem.natBits]
  omega

theorem sum_sort_map {β : Type} (T : Finset β) (r : β → β → Prop) [DecidableRel r]
    [IsTrans β r] [Std.Antisymm r] [Std.Total r] (g : β → ℕ) :
    ((T.sort r).map g).sum = T.sum g := by
  rw [Finset.sum, ← Finset.sort_eq T r, Multiset.map_coe, Multiset.sum_coe]

theorem length_encSlice (S : Finset Problem.GroundAtom) :
    (encSlice S).length = S.sum fun a => 2 * (encAtom a).length + 1 := by
  simp only [encSlice, Function.Embedding.coeFn_mk, length_encList, encBits_apply, sliceCodes]
  rw [sum_sort_map, Finset.sum_map]

theorem slice_le (S : Finset Problem.GroundAtom) :
    1 + S.sum Problem.GroundAtom.bits ≤ 2 * (encSlice S).length + 1 := by
  rw [length_encSlice]
  have : S.sum Problem.GroundAtom.bits ≤ S.sum fun a => 2 * (encAtom a).length + 1 :=
    Finset.sum_le_sum fun a _ => by have := bits_le_length_encAtom a; omega
  omega

theorem length_encSlice_le (S : Finset Problem.GroundAtom) :
    2 * (encSlice S).length + 1 ≤ 10 * (1 + S.sum Problem.GroundAtom.bits) := by
  rw [length_encSlice]
  have h : (S.sum fun a => 2 * (encAtom a).length + 1) ≤ S.sum fun a => 5 * a.bits :=
    Finset.sum_le_sum fun a _ => by
      have h1 := length_encAtom_le a
      have h2 := one_le_bits a
      omega
  have h' : (S.sum fun a => 5 * a.bits) = 5 * S.sum Problem.GroundAtom.bits :=
    (Finset.mul_sum S _ 5).symm
  omega

theorem length_enc (i : Problem.Instance) :
    (enc i).length =
      (2 * (Nat.size i.db.start.natAbs + 1) + 1) +
      (2 * (i.db.slices.map fun S => 2 * (encSlice S).length + 1).sum + 1) +
      (2 * (i.tuple.map fun n => 2 * Nat.size n + 1).sum + 1) +
      (Nat.size i.time.natAbs + 1) := by
  simp only [enc, Function.Embedding.coeFn_mk, encPair_apply, instFields, List.length_append,
    length_frame, length_encIntBin, length_encList, length_encNat]
  omega

/-- The encoding is at most linearly longer than `Problem.size`. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨30, 1, fun i => ?_⟩
  rw [length_enc, pow_one]
  simp only [Problem.size, Problem.intBits]
  have h1 : (i.db.slices.map fun S => 2 * (encSlice S).length + 1).sum ≤
      (i.db.slices.map fun S => 10 * (1 + S.sum Problem.GroundAtom.bits)).sum :=
    List.sum_le_sum fun S _ => length_encSlice_le S
  rw [List.sum_map_mul_left] at h1
  have h2 : (i.tuple.map fun n => 2 * Nat.size n + 1).sum ≤
      (i.tuple.map fun n => 2 * Problem.natBits n).sum :=
    List.sum_le_sum fun n _ => by simp only [Problem.natBits]; omega
  rw [List.sum_map_mul_left] at h2
  omega

/-- `Problem.size` is at most linear in the length of the encoding. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun i => ?_⟩
  rw [length_enc, pow_one, one_mul]
  simp only [Problem.size, Problem.intBits]
  have h1 : (i.db.slices.map fun S => 1 + S.sum Problem.GroundAtom.bits).sum ≤
      (i.db.slices.map fun S => 2 * (encSlice S).length + 1).sum :=
    List.sum_le_sum fun S _ => slice_le S
  have h2 : (i.tuple.map Problem.natBits).sum ≤
      (i.tuple.map fun n => 2 * Nat.size n + 1).sum :=
    List.sum_le_sum fun n _ => by simp only [Problem.natBits]; omega
  omega

end Spec

/-! ## The statement

Theorem 4, second claim (Artale, Gnatenko, Ryzhikov, Zakharyaschev), for linear queries in data
complexity: for every linear datalog^○◇ query `(π, G)`, answering it is in `NL`, and for some
linear query `(π, G)`, answering it is `NL`-hard under logspace many-one reductions; instances
are encoded by `Spec.enc`. -/

open Cslib.Complexity in
def MainStatement : Prop :=
  (∀ q, {i | Problem.IsYes q i} ∈ NL Spec.enc) ∧
  (∃ q, LogSpaceHard NL Spec.enc {i | Problem.IsYes q i})
