import Problem
import CslibFrontier.Computability.Complexity.Reduction

/-!
# Statement of Theorem 6.1: `RES_set(L)` is NP-complete

An instance `(D, k)` of `RES_set(L)` is encoded as a bit string: the facts of `D`, listed in
increasing lexicographic order of `(tail, label, head)`, each fact being the triple of the binary
representations of its three numbers, followed by the binary representation of `k`. The building
blocks are the library's encodings `encNat` (little-endian binary), `encPair` (framed first
component followed by the second) and `encList` (concatenation of framed elements).
-/

namespace Spec

open Turing.MultiTapeTM

/-- A fact `(v, a, v')` seen in the lexicographic order on `(tail, label, head)`. -/
def factLex : Problem.Fact ↪ Lex (ℕ × Lex (ℕ × ℕ)) :=
  ⟨fun f => toLex (f.1, toLex f.2), fun f g h => by
    simp only [toLex_inj, Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2⟩

/-- The fact corresponding to an element of the lexicographic order (inverse of `factLex`). -/
def ofFactLex (x : Lex (ℕ × Lex (ℕ × ℕ))) : Problem.Fact :=
  ((ofLex x).1, ofLex (ofLex x).2)

@[simp] theorem ofFactLex_factLex (f : Problem.Fact) : ofFactLex (factLex f) = f := rfl

/-- The facts of a database, listed without repetition in increasing lexicographic order of
`(tail, label, head)`. -/
def sortedFacts (D : Finset Problem.Fact) : List Problem.Fact :=
  ((D.map factLex).sort (· ≤ ·)).map ofFactLex

theorem mem_sortedFacts {D : Finset Problem.Fact} {f : Problem.Fact} :
    f ∈ sortedFacts D ↔ f ∈ D := by
  simp only [sortedFacts, List.mem_map, Finset.mem_sort, Finset.mem_map]
  constructor
  · rintro ⟨x, ⟨g, hg, rfl⟩, rfl⟩
    simpa using hg
  · intro h
    exact ⟨factLex f, ⟨f, h, rfl⟩, rfl⟩

theorem nodup_sortedFacts (D : Finset Problem.Fact) : (sortedFacts D).Nodup := by
  refine (Finset.sort_nodup _ _).map_on ?_
  intro x hx y hy h
  simp only [Finset.mem_sort, Finset.mem_map] at hx hy
  obtain ⟨f, -, rfl⟩ := hx
  obtain ⟨g, -, rfl⟩ := hy
  simp only [ofFactLex_factLex] at h
  rw [h]

theorem sortedFacts_injective : Function.Injective sortedFacts := by
  intro D D' h
  ext f
  rw [← mem_sortedFacts, h, mem_sortedFacts]

/-- Encoding of a fact `(v, a, v')`: the binary representations of `v`, `a` and `v'`, combined
with the library's pair encoding. -/
def encFact : Problem.Fact ↪ List Bool := encPair encNat (encPair encNat encNat)

/-- The instance `(D, k)` as the pair (list of its facts in lexicographic order, `k`). -/
def toPair : Problem.Instance ↪ List Problem.Fact × ℕ :=
  ⟨fun I => (sortedFacts I.db, I.k), fun I J h => by
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    cases I; cases J
    simp only at h1 h2
    rw [sortedFacts_injective h1, h2]⟩

@[simp] theorem toPair_apply (I : Problem.Instance) : toPair I = (sortedFacts I.db, I.k) := rfl

/-- Encoding of an instance `(D, k)`: the list of the facts of `D` in lexicographic order, each
encoded by `encFact`, paired with `k` in binary. -/
def enc : Problem.Instance ↪ List Bool :=
  toPair.trans (encPair (encList encFact) encNat)

/-! ### Length of the encoding -/

theorem length_encNat (n : ℕ) : (encNat n).length = Problem.bits n - 1 := by
  simp [Problem.bits, Nat.size_eq_bits_len]

theorem length_encFact (f : Problem.Fact) :
    (encFact f).length + 3 =
      2 * Problem.bits f.1 + 2 * Problem.bits f.2.1 + Problem.bits f.2.2 := by
  simp only [encFact, length_encPair, length_encNat]
  simp only [Problem.bits]
  omega

theorem length_encList_facts (l : List Problem.Fact) :
    (encList encFact l).length = (l.map fun f => 2 * (encFact f).length + 1).sum := by
  induction l with
  | nil => simp
  | cons f l ih =>
    simp only [encList_cons, List.length_append, ih, List.map_cons, List.sum_cons]
    simp [frame]
    ring

theorem sum_sortedFacts (D : Finset Problem.Fact) (g : Problem.Fact → ℕ) :
    ((sortedFacts D).map g).sum = ∑ f ∈ D, g f := by
  rw [← List.sum_toFinset g (nodup_sortedFacts D)]
  congr 1
  ext f
  simp [mem_sortedFacts]

theorem length_enc (I : Problem.Instance) :
    (enc I).length =
      2 * (∑ f ∈ I.db, (2 * (encFact f).length + 1)) + 1 + (Problem.bits I.k - 1) := by
  simp only [enc, Function.Embedding.trans_apply, length_encPair, toPair_apply,
    length_encList_facts, sum_sortedFacts, length_encNat]

theorem enc_length_le :
    ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨10, 1, fun I => ?_⟩
  rw [length_enc, pow_one, Problem.size]
  have hsum : ∑ f ∈ I.db, (2 * (encFact f).length + 1) ≤
      ∑ f ∈ I.db, 4 * (Problem.bits f.1 + Problem.bits f.2.1 + Problem.bits f.2.2) :=
    Finset.sum_le_sum fun f _ => by have := length_encFact f; omega
  rw [← Finset.mul_sum] at hsum
  omega

theorem size_le_enc :
    ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨2, 1, fun I => ?_⟩
  rw [length_enc, pow_one, Problem.size]
  have hsum : ∑ f ∈ I.db, (Problem.bits f.1 + Problem.bits f.2.1 + Problem.bits f.2.2) ≤
      ∑ f ∈ I.db, (2 * (encFact f).length + 1) :=
    Finset.sum_le_sum fun f _ => by
      have := length_encFact f
      have h1 : 1 ≤ Problem.bits f.1 := Nat.le_add_left _ _
      have h2 : 1 ≤ Problem.bits f.2.1 := Nat.le_add_left _ _
      have h3 : 1 ≤ Problem.bits f.2.2 := Nat.le_add_left _ _
      omega
  omega

end Spec

/-- **Theorem 6.1.** For every reduced finite language `L` that contains a word with a repeated
letter (over a finite alphabet `Σ`), `RES_set(L)` is NP-complete. -/
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.NPComplete Spec.enc {i | Problem.IsYes q i}
