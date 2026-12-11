import Proof.HardDatalog
import Spec

/-!
# Identifiers of wires and the canonical listing of the database

The identifier of wire `v` (for a width `L` with `v < 2 ^ L`) is the number whose binary digits,
least significant first, are the `L` digits of `v`, most significant first, followed by a `1`.
Their codes are therefore sorted in the order of the wires, so the canonical listing of the
database of a circuit (`Spec.factWords`) is the `Meta` fact followed by the wire facts in the order
of the wires.
-/

namespace Problem.Hard

open Turing.MultiTapeTM

/-- One step of the digit reversal. -/
def revStep (p : ℕ × ℕ) : ℕ × ℕ := (p.1 / 2, 2 * p.2 + p.1 % 2)

/-- The identifier of `v` for the width `L`. -/
def idOf (L v : ℕ) : ℕ := (revStep^[L] (v, 1)).2

/-- The `L` lowest binary digits of `x`, most significant first. -/
def msb : ℕ → ℕ → List Bool
  | 0, _ => []
  | L + 1, x => msb L (x / 2) ++ [decide (x % 2 = 1)]

theorem length_msb (L x : ℕ) : (msb L x).length = L := by
  induction L generalizing x with
  | zero => rfl
  | succ L ih => simp [msb, ih]

theorem bits_iter (L : ℕ) : ∀ x acc, acc ≠ 0 →
    (revStep^[L] (x, acc)).2.bits = msb L x ++ acc.bits := by
  induction L with
  | zero => intro x acc _; simp [msb]
  | succ L ih =>
    intro x acc hacc
    rw [Function.iterate_succ_apply]
    simp only [revStep]
    rw [ih _ _ (by omega)]
    have hb : (2 * acc + x % 2).bits = decide (x % 2 = 1) :: acc.bits := by
      have := Nat.bits_append_bit acc (decide (x % 2 = 1)) (fun h => absurd h hacc)
      rw [Nat.bit_val] at this
      rw [← this]
      congr 1
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
    rw [hb]
    simp [msb]

theorem bits_idOf (L v : ℕ) : (idOf L v).bits = msb L v ++ [true] := by
  rw [idOf, bits_iter L v 1 one_ne_zero]
  rfl

/-! ### Lexicographic comparisons -/

theorem lex_append_of_length {a b c d : List Bool} (hl : a.length = b.length) (h : a < b) :
    a ++ c < b ++ d := by
  induction h with
  | nil => simp at hl
  | rel h => exact List.Lex.rel h
  | cons _ ih => exact List.Lex.cons (ih (by simpa using hl))

theorem lex_prefix (P : List Bool) {u u' : List Bool} (h : u < u') : P ++ u < P ++ u' := by
  induction P with
  | nil => exact h
  | cons a P ih => exact List.Lex.cons ih

theorem msb_lt : ∀ (L : ℕ) {v w : ℕ}, v < w → w < 2 ^ L → msb L v < msb L w
  | 0, v, w, hvw, hw => by simp at hw; omega
  | L + 1, v, w, hvw, hw => by
    simp only [msb]
    rcases Nat.lt_or_ge (v / 2) (w / 2) with h | h
    · exact lex_append_of_length (by simp [length_msb])
        (msb_lt L h (by rw [pow_succ] at hw; omega))
    · have he : v / 2 = w / 2 := by omega
      have hv : v % 2 = 0 := by omega
      have hw' : w % 2 = 1 := by omega
      rw [he, hv, hw']
      exact lex_prefix _ (List.Lex.rel (by decide))

theorem doubled_lt {x y : List Bool} (hl : x.length = y.length) (h : x < y) (r r' : List Bool) :
    doubled x ++ r < doubled y ++ r' := by
  induction h with
  | nil => simp at hl
  | rel h =>
    simp only [doubled, List.flatMap_cons, List.cons_append, List.singleton_append]
    exact List.Lex.cons (List.Lex.rel h)
  | cons _ ih =>
    simp only [doubled, List.flatMap_cons, List.cons_append, List.singleton_append]
    exact List.Lex.cons (List.Lex.cons (ih (by simpa using hl)))

theorem frame_eq (z : List Bool) : frame z = doubled z ++ [false] := rfl

theorem idOf_inj {L u v : ℕ} (hu : u < 2 ^ L) (hv : v < 2 ^ L) (h : idOf L u = idOf L v) :
    u = v := by
  by_contra hne
  have hb := congrArg Nat.bits h
  rw [bits_idOf, bits_idOf] at hb
  have hb' := List.append_cancel_right hb
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact (lt_irrefl _ (hb' ▸ msb_lt L hlt hv))
  · exact (lt_irrefl _ (hb' ▸ msb_lt L hlt hu))

/-! ### The canonical listing -/

/-- The fields encoding of a fact. -/
theorem encFact_apply (f : Fact) :
    Spec.encFact f = frame (encNat f.pred.name) ++
      (frame (encNat f.pred.arity) ++ encList encNat f.args) := rfl

theorem encFact_meta_lt_w (C : Circ) (v : ℕ) : Spec.encFact (metaFact C) < Spec.encFact (wFact C v) := by
  rw [encFact_apply, encFact_apply]
  simp only [metaFact, wFact, pMeta, pW, encNat_apply]
  have h0 : (0 : ℕ).bits = [] := rfl
  have h1 : (1 : ℕ).bits = [true] := rfl
  rw [h0, h1]
  simp only [frame, List.flatMap_nil, List.nil_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.cons_append, List.singleton_append]
  exact List.Lex.rel (by decide)

theorem encFact_w_lt (C : Circ) {L : ℕ} (hid : C.id = idOf L) {u v : ℕ} (huv : u < v)
    (hv : v < 2 ^ L) : Spec.encFact (wFact C u) < Spec.encFact (wFact C v) := by
  rw [encFact_apply, encFact_apply]
  simp only [wFact, encList_cons, encNat_apply, hid, bits_idOf, frame_eq]
  simp only [List.append_assoc]
  repeat (first | exact doubled_lt (by simp [length_msb]) (msb_lt L huv hv) _ _ |
    refine lex_prefix _ ?_)
  rw [doubled_append (msb L u) [true], doubled_append (msb L v) [true], List.append_assoc,
    List.append_assoc]
  exact doubled_lt (by simp [length_msb]) (msb_lt L huv hv) _ _

/-- The codes of the facts of the database, in the order of the wires. -/
def codes (C : Circ) : List (List Bool) :=
  Spec.encFact (metaFact C) :: (List.range C.total).map fun v => Spec.encFact (wFact C v)

theorem pairwise_codes (C : Circ) {L : ℕ} (hid : C.id = idOf L) (hL : C.total < 2 ^ L) :
    (codes C).Pairwise (· < ·) := by
  rw [codes, List.pairwise_cons, List.pairwise_map]
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
    exact encFact_meta_lt_w C v
  · refine (List.pairwise_lt_range).imp_of_mem fun {u v} _ hv huv => ?_
    exact encFact_w_lt C hid huv (by simp at hv; omega)

theorem factWords_db (C : Circ) {L : ℕ} (hid : C.id = idOf L) (hL : C.total < 2 ^ L) :
    Spec.factWords (db C) = codes C := by
  unfold Spec.factWords
  have hp := pairwise_codes C hid hL
  have hnd : (codes C).Nodup := hp.imp ne_of_lt
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ h1 h2 => le_antisymm h1 h2)
    (Finset.pairwise_sort _ _) (hp.imp le_of_lt) ?_
  refine List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup _ _) hnd ?_
  rw [Finset.sort_toFinset]
  ext x
  simp only [Finset.mem_map, List.mem_toFinset, codes, List.mem_cons, List.mem_map,
    List.mem_range, mem_db]
  constructor
  · rintro ⟨f, hf | ⟨v, hv, rfl⟩, rfl⟩
    · exact Or.inl (by rw [hf])
    · exact Or.inr ⟨v, hv, rfl⟩
  · rintro (rfl | ⟨v, hv, rfl⟩)
    · exact ⟨metaFact C, Or.inl rfl, rfl⟩
    · exact ⟨wFact C v, Or.inr ⟨v, hv, rfl⟩, rfl⟩

/-- The fact listed at position `j`: the `Meta` fact, then the wire facts. -/
def factAt (C : Circ) : ℕ → Fact
  | 0 => metaFact C
  | v + 1 => wFact C v

/-- The encoding of the database of a circuit: its framed canonical listing. -/
theorem encFactSet_db (C : Circ) {L : ℕ} (hid : C.id = idOf L) (hL : C.total < 2 ^ L) :
    Spec.encFactSet (db C) =
      ((List.range (C.total + 1)).map fun j => frame (Spec.encFact (factAt C j))).flatten := by
  change encList encBits (Spec.factWords (db C)) = _
  rw [factWords_db C hid hL, codes, List.range_succ_eq_map]
  simp only [encList_cons, encBits_apply, List.map_cons, List.flatten_cons, List.map_map]
  congr 1
  induction (List.range C.total) with
  | nil => rfl
  | cons v l ih =>
    simp only [List.map_cons, encList_cons, encBits_apply, List.flatten_cons, ih]
    rfl

/-- **The encoded instance of a circuit.** -/
theorem enc_inst (C : Circ) {L : ℕ} (hid : C.id = idOf L) (hL : C.total < 2 ^ L) :
    Spec.enc (inst C) =
      doubled (((List.range (C.total + 1)).map fun j => frame (Spec.encFact (factAt C j))).flatten)
        ++ [false, false] ++
        ((List.range (C.total + 1)).map fun j => frame (Spec.encFact (factAt C j))).flatten := by
  change frame (Spec.encFactSet (db C)) ++ (frame (encList encNat []) ++ Spec.encFactSet (db C))
    = _
  rw [encFactSet_db C hid hL, frame_eq]
  simp

end Problem.Hard
