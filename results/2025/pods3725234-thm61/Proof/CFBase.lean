import Proof.CFWf
import Proof.CFChar

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# Well-formed structures: bit positions and entries

In a well-formed structure the bit positions are enumerated in order (`WF.eq`), the successor
of the `i`-th one is the `(i+1)`-th (`WF.succP_iff`), and every decoded number is the plain sum
of its place values (`WF.natVal_eq`).
-/

namespace CF

open FirstOrder Language Structure DescriptiveComplexity Spec Sys
open Classical

/-- An enumeration of the positions of a relation that is a linear order on them. -/
theorem exists_binEnum_on {A : Type} [Finite A] {Le : A → A → Prop} {Posn : A → Prop}
    (hrefl : ∀ a, Posn a → Le a a) (htrans : ∀ a b c, Le a b ∧ Le b c → Le a c)
    (hanti : ∀ a b, Le a b ∧ Le b a → a = b) (htot : ∀ a b, Posn a ∧ Posn b → Le a b ∨ Le b a) :
    ∃ (N : ℕ) (e : Fin N → A), BinEnum Le Posn e := by
  let S := {a // Posn a}
  have : Fintype S := Fintype.ofFinite S
  have hS : IsLinOrd (fun a b : S => Le a.1 b.1) :=
    ⟨fun a => hrefl _ a.2, fun a b c h1 h2 => htrans _ _ _ ⟨h1, h2⟩,
      fun a b h1 h2 => Subtype.ext (hanti _ _ ⟨h1, h2⟩), fun a b => htot _ _ ⟨a.2, b.2⟩⟩
  let _ : LinearOrder S := hS.toLinearOrder
  let iso := monoEquivOfFin S (k := Fintype.card S) rfl
  refine ⟨Fintype.card S, fun v => (iso v).1, ⟨?_, ?_, ?_⟩⟩
  · intro v v' h
    exact iso.injective (Subtype.ext h)
  · intro q
    constructor
    · intro hq
      exact ⟨iso.symm ⟨q, hq⟩, by simp⟩
    · rintro ⟨p, rfl⟩
      exact (iso p).2
  · intro p p'
    exact iso.le_iff_le

/-- The data of a well-formed structure. -/
structure WF (A : Type) [Spec.cfLang.Structure A] where
  core : CoreWF A
  shape : ShapeWF A
  /-- The number of bit positions. -/
  P : ℕ
  /-- Their enumeration. -/
  eq : Fin P → A
  hen : BinEnum (CFLe (A := A)) CFBitpos eq
  /-- The query point. -/
  x₀ : A
  hx₀ : ∀ a, CFQuery a ↔ a = x₀

namespace WF

variable {A : Type} [Spec.cfLang.Structure A] [Finite A]

/-- A well-formed structure has its data. -/
theorem nonempty (hc : CoreWF A) (hs : ShapeWF A) : Nonempty (WF A) := by
  obtain ⟨N, e, he⟩ := exists_binEnum_on (Le := CFLe (A := A)) (Posn := CFBitpos)
    hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1
  obtain ⟨x, hx, hxu⟩ := hc.1
  exact ⟨⟨hc, hs, N, e, he, x, fun a => ⟨hxu a, fun h => h ▸ hx⟩⟩⟩

variable (W : WF A)
include W

theorem sorts : Sorts A := ⟨fun a ha hn => (W.shape.2.1 a).1 ha |>.1 hn⟩

theorem pos_not_query {a : A} (h : CFPos a) : ¬ CFQuery a := ((W.shape.2.1 a).1 h).2.1
theorem neg_not_query {a : A} (h : CFNeg a) : ¬ CFQuery a := ((W.shape.2.1 a).2.1 h).1
theorem pos_not_coord {a : A} (h : CFPos a) : ¬ CFCoord a := ((W.shape.2.1 a).1 h).2.2.1
theorem neg_not_coord {a : A} (h : CFNeg a) : ¬ CFCoord a := ((W.shape.2.1 a).2.1 h).2.1
theorem query_not_coord {a : A} (h : CFQuery a) : ¬ CFCoord a := ((W.shape.2.1 a).2.2.1 h).1
theorem pt_not_coord {a : A} (h : CFPos a ∨ CFNeg a ∨ CFQuery a) : ¬ CFCoord a := by
  rcases h with h | h | h
  · exact W.pos_not_coord h
  · exact W.neg_not_coord h
  · exact W.query_not_coord h

theorem bitpos_of_denBit {p c b : A} (h : CFDenBit p c b) : CFBitpos b := (W.shape.2.2.2.2.2.2.2.2.2.2.1 p c b h).2
theorem bitpos_of_numBit {p c b : A} (h : CFNumBit p c b) : CFBitpos b := (W.shape.2.2.2.2.2.2.2.2.2.1 p c b h).2
theorem bitpos_of_ellNum {b : A} (h : CFEllNum b) : CFBitpos b := W.shape.2.2.2.2.2.2.2.2.2.2.2.1 b h
theorem bitpos_of_ellDen {b : A} (h : CFEllDen b) : CFBitpos b := W.shape.2.2.2.2.2.2.2.2.2.2.2.2.1 b h

theorem entry_of {p c : A} (hp : CFPos p ∨ CFNeg p ∨ CFQuery p) (hc : CFCoord c) : CFEntry p c :=
  W.core.2.2 p c ⟨hp, hc⟩

theorem exists_denBit {p c : A} (hp : CFPos p ∨ CFNeg p ∨ CFQuery p) (hc : CFCoord c) :
    ∃ b, CFDenBit p c b := W.shape.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p c (W.entry_of hp hc)

theorem exists_ellDen : ∃ b : A, CFEllDen b := W.shape.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- Decoded numbers as sums along the enumeration. -/
theorem natVal_eq (b : A → Prop) : Spec.natVal b = ∑ i : Fin W.P, if b (W.eq i) then 2 ^ (i : ℕ) else 0 := by
  rw [Spec.natVal, W.hen.binNum_eq_sum]

theorem natVal_pos {b : A → Prop} {q : A} (hq : b q) (hb : CFBitpos q) : 0 < Spec.natVal b := by
  rw [W.natVal_eq]
  obtain ⟨i, rfl⟩ := (W.hen.posn_iff q).mp hb
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨i, Finset.mem_univ _, by simp [hq]⟩

theorem le_iff (i j : Fin W.P) : CFLe (W.eq i) (W.eq j) ↔ i ≤ j := W.hen.le_iff i j

theorem succP_iff (i : Fin W.P) (q : A) :
    SuccP (W.eq i) q ↔ ∃ h : (i : ℕ) + 1 < W.P, q = W.eq ⟨i + 1, h⟩ := by
  constructor
  · rintro ⟨-, hq, hle, hne, hnot⟩
    obtain ⟨j, rfl⟩ := (W.hen.posn_iff q).mp hq
    have hij : i ≤ j := (W.le_iff i j).mp hle
    have hij' : i ≠ j := fun h => hne (h ▸ rfl)
    have hlt : (i : ℕ) < j := lt_of_le_of_ne hij (fun h => hij' (Fin.ext h))
    refine ⟨by omega, ?_⟩
    by_contra hcon
    have hj1 : (i : ℕ) + 1 < j := by
      rcases Nat.lt_or_ge ((i : ℕ) + 1) j with h | h
      · exact h
      · exfalso; apply hcon; congr 1; exact Fin.ext (by simp; omega)
    have hk : (i : ℕ) + 1 < W.P := by omega
    rcases hnot (W.eq ⟨i + 1, hk⟩) ((W.hen.posn_iff _).mpr ⟨_, rfl⟩)
      ((W.le_iff _ _).mpr (by simp [Fin.le_def])) ((W.le_iff _ _).mpr (by simp [Fin.le_def]; omega))
      with h | h
    · have := congrArg (fun x => x) (W.hen.injective h)
      simp [Fin.ext_iff] at this
    · have := W.hen.injective h
      simp [Fin.ext_iff] at this
      omega
  · rintro ⟨h, rfl⟩
    refine ⟨(W.hen.posn_iff _).mpr ⟨_, rfl⟩, (W.hen.posn_iff _).mpr ⟨_, rfl⟩,
      (W.le_iff _ _).mpr (by simp [Fin.le_def]), fun h' => ?_, fun r hr h1 h2 => ?_⟩
    · have := W.hen.injective h'
      simp [Fin.ext_iff] at this
    · obtain ⟨j, rfl⟩ := (W.hen.posn_iff r).mp hr
      have h1' := (W.le_iff _ _).mp h1
      have h2' := (W.le_iff _ _).mp h2
      simp only [Fin.le_def] at h1' h2'
      rcases Nat.lt_or_ge (i : ℕ) j with h3 | h3
      · right; congr 1; exact Fin.ext (by simp; omega)
      · left; congr 1; exact Fin.ext (by omega)

end WF

end CF
