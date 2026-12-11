import Proof.EdgeB
import CslibFrontier.Algorithms.Reachability.Savitch
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Foundations.Relation.RelatesWithinSteps

/-!
# Nodes as words of fixed width

Every field of a node is written in `gB T` bits, most significant first, so a node is a word of
`nW T = nF T * gB T` bits. Savitch's midpoint recursion on these words decides the abstract graph.
-/

namespace Memb

open Problem Hard Cslib.BitString

variable (T : Instance)

def gB : ℕ := Nat.size (VB T)

def nW : ℕ := nF T * gB T

def encodeField (B n : ℕ) : List Bool := List.replicate (B - n.size) false ++ n.bits.reverse

def encodeW (u : List ℕ) : List Bool := u.flatMap (encodeField (gB T))

def decodeW (w : List Bool) : List ℕ :=
  (List.range (nF T)).map fun f => binaryValue ((w.drop (f * gB T)).take (gB T))

def edgeW (a b : List Bool) : Bool :=
  edgeB T.numClocks (DD T) (KK T) (slotNames T) T.trans (decodeW T a) (decodeW T b)

noncomputable def startW : List Bool := encodeW T (nstart T)

noncomputable def accW : List Bool := encodeW T (nacc T)

variable {T}

theorem length_encodeField {B n : ℕ} (h : n < 2 ^ B) : (encodeField B n).length = B := by
  have : n.size ≤ B := Nat.size_le.mpr h
  have := Nat.size_eq_bits_len n
  simp only [encodeField, List.length_append, List.length_replicate, List.length_reverse]
  omega

theorem binaryValue_encodeField (B n : ℕ) : binaryValue (encodeField B n) = n := by
  rw [encodeField, binaryValue_append, binaryValue_reverse_bits]
  have : binaryValue (List.replicate (B - n.size) false) = 0 := by
    induction (B - n.size) with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, binaryValue_cons, ih]; simp
  rw [this]; simp

theorem flatMap_drop_take {l : List ℕ} {g : ℕ → List Bool} {B : ℕ}
    (hg : ∀ n ∈ l, (g n).length = B) (f : ℕ) (hf : f < l.length) :
    ((l.flatMap g).drop (f * B)).take B = g (l[f]) := by
  induction l generalizing f with
  | nil => simp at hf
  | cons a l ih =>
    rw [List.flatMap_cons]
    have ha := hg a (by simp)
    cases f with
    | zero =>
      simp only [zero_mul, List.drop_zero, List.getElem_cons_zero]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    | succ f =>
      rw [show (f + 1) * B = (g a).length + f * B by rw [ha]; ring,
        ← List.drop_drop, List.drop_left]
      simp only [List.getElem_cons_succ]
      exact ih (fun n hn => hg n (by simp [hn])) f (by simpa using hf)

theorem fields_lt {u : List ℕ} (hu : GoodN T u) : ∀ n ∈ u, n < 2 ^ gB T := by
  intro n hn
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hn
  have := hu.2 i
  simp only [fld, List.getD_eq_getElem _ _ hi] at this
  exact lt_of_le_of_lt this (Nat.lt_size_self _)

theorem decode_encode {u : List ℕ} (hu : GoodN T u) :
    decodeW T (encodeW T u) = u ∧ (encodeW T u).length = nW T := by
  have hlen : ∀ n ∈ u, (encodeField (gB T) n).length = gB T :=
    fun n hn => length_encodeField (fields_lt hu n hn)
  constructor
  · apply List.ext_getElem
    · simp [decodeW, hu.1]
    · intro f h1 h2
      simp only [decodeW, List.getElem_map, List.getElem_range, encodeW]
      rw [flatMap_drop_take hlen f h2, binaryValue_encodeField]
  · simp only [encodeW, nW, List.length_flatMap]
    rw [List.map_congr_left hlen]
    simp [hu.1, Nat.mul_comm]

theorem edgeW_encode (hT : T.WellFormed) {u v : List ℕ} (hu : GoodN T u) (hv : GoodN T v)
    (h : NEdge T u v) : edgeW T (encodeW T u) (encodeW T v) = true := by
  unfold edgeW
  rw [(decode_encode hu).1, (decode_encode hv).1]
  exact (edgeB_iff hT u v).mpr h

/-- **The word graph decides joint reachability.** -/
theorem reflTransGen_words_iff (hT : T.WellFormed) :
    Relation.ReflTransGen (fun a b => a.length = nW T ∧ b.length = nW T ∧ edgeW T a b = true)
      (startW T) (accW T) ↔ JReach T := by
  constructor
  · intro h
    have h' : Relation.ReflTransGen (NEdge T) (decodeW T (startW T)) (decodeW T (accW T)) :=
      Relation.ReflTransGen.lift (p := NEdge T) (decodeW T)
        (fun a b (hab : a.length = nW T ∧ b.length = nW T ∧ edgeW T a b = true) =>
          (edgeB_iff hT _ _).mp hab.2.2) _ _ h
    rw [startW, accW, (decode_encode (goodN_nstart hT)).1, (decode_encode goodN_nacc).1] at h'
    exact jreach_of_path hT h'
  · intro h
    exact Relation.ReflTransGen.lift
      (p := fun a b => a.length = nW T ∧ b.length = nW T ∧ edgeW T a b = true) (encodeW T)
      (fun u v (huv : NEdge T u v ∧ GoodN T u ∧ GoodN T v) =>
        (⟨(decode_encode huv.2.1).2, (decode_encode huv.2.2).2,
          edgeW_encode hT huv.2.1 huv.2.2 huv.1⟩ :
          (encodeW T u).length = nW T ∧ (encodeW T v).length = nW T ∧
            edgeW T (encodeW T u) (encodeW T v) = true)) _ _
      (path_of_jreach hT h)

theorem length_startW (hT : T.WellFormed) : (startW T).length = nW T :=
  (decode_encode (goodN_nstart hT)).2

theorem length_accW : (accW T).length = nW T := (decode_encode goodN_nacc).2

/-- Words of a fixed width are few. -/
theorem encard_words_le (w : ℕ) (a : List Bool) (ha : a.length = w)
    (r : List Bool → List Bool → Prop) (hr : ∀ x y, r x y → y.length = w) :
    {x | Relation.ReflTransGen r a x}.encard ≤ 2 ^ w + 1 := by
  have hsub : {x | Relation.ReflTransGen r a x} ⊆ ((enumList w).toFinset : Set (List Bool)) := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    simp only [Finset.coe_sort_coe, List.coe_toFinset, Set.mem_setOf_eq, mem_enumList]
    induction hx with
    | refl => exact ha
    | tail _ hst _ => exact hr _ _ hst
  calc {x | Relation.ReflTransGen r a x}.encard ≤ (((enumList w).toFinset : Set (List Bool))).encard :=
        Set.encard_le_encard hsub
    _ = ((enumList w).toFinset.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ ((enumList w).length : ℕ∞) := by exact_mod_cast List.toFinset_card_le _
    _ = (2 ^ w : ℕ) := by rw [length_enumList]
    _ ≤ 2 ^ w + 1 := by push_cast; exact le_self_add

/-- **Savitch's recursion on the words decides joint reachability.** -/
theorem reach_iff_jreach (hT : T.WellFormed) :
    Cslib.Reachability.reach (edgeW T) (nW T) (nW T) (startW T) (accW T) = true ↔ JReach T := by
  rw [Cslib.Reachability.reach_iff (length_startW hT) length_accW, ← reflTransGen_words_iff hT]
  constructor
  · exact fun h => h.reflTransGen
  · intro h
    exact h.relatesWithinSteps_of_encard_le
      (encard_words_le (nW T) (startW T) (length_startW hT) _ (fun x y hxy => hxy.2.1))

end Memb
