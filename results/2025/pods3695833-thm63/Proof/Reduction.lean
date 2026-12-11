import Proof.Interp
import Proof.Param

/-!
# Correctness of the reduction

For a finite, nonempty, linearly ordered CNF structure `A`, the structure interpreted by
`redInterp` is well formed and carries the instance `(encode N cls, 2 ^ N + 1, 0, 1)`, where
`N = |A|` and `cls` lists the clauses (one per element; the elements which are not clauses
give clauses satisfied by every assignment). Since `|⟦encode N cls⟧| = 2 ^ N + #models`,
there is a subset of `2 ^ N + 1` elements (of diversity at least `0`) iff the formula is
satisfiable.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity SatOcc

section General

theorem isLinOrd_le' {α : Type} [LinearOrder α] : IsLinOrd (· ≤ · : α → α → Prop) :=
  ⟨fun _ => le_rfl, fun _ _ _ => le_trans, fun _ _ => le_antisymm, le_total⟩

/-- Reading the word along an enumeration of the positions. -/
theorem word_of_enum {M : Type} [Spec.Lang.Structure M] (L : List M)
    (h : BinEnum (Spec.Le (A := M)) Spec.Pos (fun i : Fin L.length => L[i])) :
    Spec.word M = L.map (fun e => @decide (Spec.Bit e) (Classical.propDecidable _)) := by
  have hlen : Spec.wordLen M = L.length := by
    unfold Spec.wordLen
    have : {a : M | Spec.Pos a} = Set.range (fun i : Fin L.length => L[i]) := by
      ext a
      rw [Set.mem_setOf_eq, h.posn_iff, Set.mem_range]
      exact exists_congr fun _ => eq_comm
    rw [this, Set.ncard_range_of_injective h.injective, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  unfold Spec.word
  rw [hlen]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  unfold Spec.letter
  have hi : i < L.length := by simpa using h2
  refine Bool.eq_iff_iff.mpr ?_
  rw [@decide_eq_true_iff _ (Classical.propDecidable _),
    @decide_eq_true_iff _ (Classical.propDecidable _)]
  constructor
  · rintro ⟨p, hp, hr, hb⟩
    obtain ⟨j, rfl⟩ := (h.posn_iff p).mp hp
    rw [h.bitRank_eq] at hr
    subst hr
    exact hb
  · intro hb
    refine ⟨L[i], (h.posn_iff _).mpr ⟨⟨i, hi⟩, rfl⟩, ?_, hb⟩
    exact h.bitRank_eq ⟨i, hi⟩

end General

variable {A : Type} [Language.sat.Structure A] [LinearOrder A]

/-! ### The order -/

theorem isLinOrd_keyLe : IsLinOrd (keyLe (A := A)) :=
  isLinOrd_lexRel isLinOrd_le' (isLinOrd_lexRel isLinOrd_le'
    (isLinOrd_lexRel isLinOrd_le' isLinOrd_le'))

/-- The key of an element of the output. -/
def keyM (e : redInterp.Map A) : Fin 2 × A × Fin 2 × A := key (A := A) e

theorem key_injective : Function.Injective (keyM (A := A)) := by
  rintro ⟨t, w⟩ ⟨t', w'⟩ h
  simp only [keyM, key, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have ht : t = t' := by cases t <;> cases t' <;> simp_all [grp, sub]
  subst ht
  have hw : w = w' := by
    funext i; fin_cases i
    · exact h2
    · exact h4
  rw [hw]

theorem le_iff' (e e' : redInterp.Map A) :
    Spec.Le e e' ↔ keyLe (keyM e) (keyM e') := by
  obtain ⟨t, w⟩ := e
  obtain ⟨t', w'⟩ := e'
  exact le_iff t t' w w'

theorem isLinOrd_map : IsLinOrd (Spec.Le (A := redInterp.Map A)) :=
  isLinOrd_of_key isLinOrd_keyLe keyM key_injective le_iff'

/-- Strict comparison of keys. -/
def keyLt (k k' : Fin 2 × A × Fin 2 × A) : Prop := keyLe k k' ∧ k ≠ k'

theorem keyLt_iff (g g' : Fin 2) (a a' : A) (s s' : Fin 2) (b b' : A) :
    keyLt (g, a, s, b) (g', a', s', b') ↔
      g < g' ∨ (g = g' ∧ (a < a' ∨ (a = a' ∧ (s < s' ∨ (s = s' ∧ b < b'))))) := by
  simp only [keyLt, keyLe, lexRel, ne_eq, Prod.mk.injEq, lt_iff_le_and_ne]
  tauto

/-! ### The elements in increasing order, and the positions of the word -/

variable [Fintype A]

/-- The elements of `A`, in increasing order. -/
noncomputable def es (A : Type) [LinearOrder A] [Fintype A] : List A :=
  (Finset.univ : Finset A).sort (· ≤ ·)

theorem mem_es (x : A) : x ∈ es A := by
  simp [es, Finset.mem_sort]

theorem es_length : (es A).length = Fintype.card A := by
  simp [es, Finset.length_sort]

theorem es_sorted : (es A).Pairwise (· < ·) := by
  have h1 := Finset.pairwise_sort (Finset.univ : Finset A) (· ≤ ·)
  have h2 := Finset.sort_nodup (Finset.univ : Finset A) (· ≤ ·)
  exact (h1.and h2).imp fun h => lt_of_le_of_ne h.1 h.2

/-- A tuple of the output. -/
def mk (t : RT) (a b : A) : redInterp.Map A := (t, ![a, b])

@[simp] theorem key_mk (t : RT) (a b : A) : keyM (mk t a b) = (grp t, a, sub t, b) := rfl

theorem eq_mk (e : redInterp.Map A) : e = mk e.1 (e.2 0) (e.2 1) := by
  obtain ⟨t, w⟩ := e
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i <;> rfl

theorem mk_inj {t t' : RT} {a a' b b' : A} : mk t a b = mk t' a' b' ↔ t = t' ∧ a = a' ∧ b = b' := by
  constructor
  · intro h
    have := key_injective.eq_iff.mpr h
    simp only [key_mk, Prod.mk.injEq] at this
    obtain ⟨h1, h2, h3, h4⟩ := this
    refine ⟨?_, h2, h4⟩
    cases t <;> cases t' <;> simp_all [grp, sub]
  · rintro ⟨rfl, rfl, rfl⟩; rfl

variable [Nonempty A]

/-- The minimum of `A`. -/
noncomputable def m0 (A : Type) [LinearOrder A] [Fintype A] [Nonempty A] : A :=
  (Finset.univ : Finset A).min' Finset.univ_nonempty

theorem m0_le (z : A) : m0 A ≤ z := Finset.min'_le _ _ (Finset.mem_univ z)

theorem isMin_iff (x : A) : (∀ z, x ≤ z) ↔ x = m0 A :=
  ⟨fun h => le_antisymm (h _) (m0_le x), fun h z => h ▸ m0_le z⟩

/-- The positions of the word, in increasing order. -/
noncomputable def Lp (A : Type) [Language.sat.Structure A] [LinearOrder A] [Fintype A]
    [Nonempty A] : List (redInterp.Map A) :=
  (es A).flatMap (fun c => (es A).map (mk .P c) ++ (es A).map (mk .Q c)) ++
    (es A).map (fun x => mk .T x (m0 A))

theorem Lp_sorted :
    (Lp A).Pairwise (fun e e' : redInterp.Map A => keyLt (keyM e) (keyM e')) := by
  have hes := es_sorted (A := A)
  unfold Lp
  rw [List.pairwise_append, List.pairwise_flatMap, List.pairwise_map]
  refine ⟨⟨fun c _ => ?_, ?_⟩, ?_, ?_⟩
  · rw [List.pairwise_append, List.pairwise_map, List.pairwise_map]
    refine ⟨hes.imp fun h => ?_, hes.imp fun h => ?_, ?_⟩
    · simp [keyLt_iff, grp, sub, h]
    · simp [keyLt_iff, grp, sub, h]
    · simp [keyLt_iff, grp, sub]
  · refine hes.imp fun h => ?_
    simp only [List.mem_append, List.mem_map]
    rintro _ (⟨x, _, rfl⟩ | ⟨x, _, rfl⟩) _ (⟨y, _, rfl⟩ | ⟨y, _, rfl⟩) <;>
      simp [keyLt_iff, grp, sub, h]
  · refine hes.imp fun h => ?_
    simp [keyLt_iff, grp, sub, h]
  · simp only [List.mem_flatMap, List.mem_append, List.mem_map]
    rintro _ ⟨c, _, ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩⟩ _ ⟨y, _, rfl⟩ <;> simp [keyLt_iff, grp, sub]

theorem mem_Lp (t : RT) (a b : A) : mk t a b ∈ Lp A ↔ (t = .T → b = m0 A) := by
  simp only [Lp, List.mem_append, List.mem_flatMap, List.mem_map, mk_inj]
  cases t <;> simp [mem_es, eq_comm]

theorem Lp_binEnum :
    BinEnum (Spec.Le (A := redInterp.Map A)) Spec.Pos (fun i : Fin (Lp A).length => (Lp A)[i]) where
  injective := by
    have hnd : (Lp A).Nodup := (Lp_sorted).imp fun h he => h.2 (congrArg keyM he)
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  posn_iff q := by
    refine (pos_iff q.1 q.2).trans ?_
    have : (q.1 = .T → ∀ z, q.2 1 ≤ z) ↔ q ∈ Lp A := by
      have := mem_Lp q.1 (q.2 0) (q.2 1)
      rw [← eq_mk q] at this
      rw [this]
      simp [isMin_iff]
    rw [this, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, h⟩; exact ⟨⟨i, hi⟩, h.symm⟩
    · rintro ⟨i, h⟩; exact ⟨i, i.2, h.symm⟩
  le_iff p p' := by
    rw [le_iff']
    have hs := List.pairwise_iff_getElem.mp (Lp_sorted (A := A))
    rcases lt_trichotomy p p' with h | h | h
    · exact ⟨fun _ => h.le, fun _ => (hs p p' p.2 p'.2 h).1⟩
    · subst h; exact ⟨fun _ => le_rfl, fun _ => isLinOrd_keyLe.1 _⟩
    · refine ⟨fun hle => absurd h (not_lt.mpr ?_), fun hle => absurd h (not_lt.mpr hle)⟩
      have h2 := hs p' p p'.2 p.2 h
      exact (h2.2 (isLinOrd_keyLe.2.2.1 _ _ h2.1 hle)).elim

/-! ### The word -/

open Classical in
/-- The clauses of the formula: one per element `c`, with the letters `x occurs positively in
`c` (or `c` is not a clause)` and `x occurs negatively in `c` (or `c` is not a clause)`. -/
noncomputable def clsOf (A : Type) [Language.sat.Structure A] [LinearOrder A] [Fintype A] :
    List Proof.Clause :=
  (es A).map (fun c => ((es A).map (fun x => decide (PosIn c x ∨ ¬ IsCl c)),
    (es A).map (fun x => decide (NegIn c x ∨ ¬ IsCl c))))

omit [Nonempty A] in
theorem clsOf_valid [Nonempty A] : Valid (Fintype.card A) (clsOf A) := by
  refine ⟨Fintype.card_pos, fun c hc => ?_⟩
  simp only [clsOf, List.mem_map] at hc
  obtain ⟨x, _, rfl⟩ := hc
  simp [es_length]

theorem es_eq_cons : ∃ es', es A = m0 A :: es' ∧ ∀ x ∈ es', m0 A < x := by
  have hs := es_sorted (A := A)
  cases h : es A with
  | nil => have := mem_es (m0 A); rw [h] at this; simp at this
  | cons a es' =>
    rw [h, List.pairwise_cons] at hs
    have ha : a = m0 A := by
      have hm := mem_es (m0 A)
      rw [h, List.mem_cons] at hm
      rcases hm with hm | hm
      · exact hm.symm
      · exact absurd (hs.1 _ hm) (not_lt.mpr (m0_le a))
    subst ha
    exact ⟨es', rfl, hs.1⟩

theorem bit_mk (t : RT) (a b : A) :
    Spec.Bit (mk t a b) ↔ match t with
      | .P => PosIn a b ∨ ¬ IsCl a
      | .Q => NegIn a b ∨ ¬ IsCl a
      | .T => a ≠ m0 A := by
  have := bit_iff (A := A) t ![a, b]
  cases t
  · exact this
  · exact this
  · exact this.trans (not_congr (isMin_iff a))

theorem word_eq : Spec.word (redInterp.Map A) = encode (Fintype.card A) (clsOf A) := by
  rw [word_of_enum (Lp A) Lp_binEnum]
  obtain ⟨es', hes, hlt⟩ := es_eq_cons (A := A)
  have hlen : es'.length = Fintype.card A - 1 := by
    have := es_length (A := A); rw [hes] at this; simp at this; omega
  simp only [Lp, encode, flat, clsOf, List.map_append, List.map_flatMap, List.map_map,
    List.flatMap_map]
  congr 1
  · refine List.flatMap_congr fun c _ => ?_
    congr 1
    · refine List.map_congr_left fun x _ => ?_
      simp only [Function.comp]
      exact decide_eq_decide.mpr (bit_mk _ _ _)
    · refine List.map_congr_left fun x _ => ?_
      simp only [Function.comp]
      exact decide_eq_decide.mpr (bit_mk _ _ _)
  · conv_lhs => rw [hes]
    rw [List.map_cons, ← hlen]
    congr 1
    · simp only [Function.comp]
      rw [@decide_eq_false_iff_not _ (Classical.propDecidable _), bit_mk]
      simp
    · refine List.eq_replicate_iff.mpr ⟨by simp, fun b hb => ?_⟩
      simp only [List.mem_map, Function.comp] at hb
      obtain ⟨x, hx, rfl⟩ := hb
      rw [@decide_eq_true_iff _ (Classical.propDecidable _), bit_mk]
      exact (hlt x hx).ne'

/-! ### The numbers -/

instance : Finite (redInterp.Map A) := FOInterpretation.map_finite redInterp A

theorem exists_mk (q : redInterp.Map A) : ∃ t a b, q = mk t a b := ⟨_, _, _, eq_mk q⟩

/-- The bottom element of the output. -/
noncomputable def pP (A : Type) [Language.sat.Structure A] [LinearOrder A] [Fintype A]
    [Nonempty A] : redInterp.Map A := mk .P (m0 A) (m0 A)

/-- The element of rank `N` of the output. -/
noncomputable def pQ (A : Type) [Language.sat.Structure A] [LinearOrder A] [Fintype A]
    [Nonempty A] : redInterp.Map A := mk .Q (m0 A) (m0 A)

theorem pP_ne_pQ : pP A ≠ pQ A := by
  simp [pP, pQ, mk_inj]

theorem fin2_le_zero {g : Fin 2} (h : g ≤ 0) : g = 0 := Fin.le_zero_iff.mp h

theorem keyLe_bot {g s : Fin 2} {a b : A} (h : keyLe (g, a, s, b) (0, m0 A, 0, m0 A)) :
    g = 0 ∧ a = m0 A ∧ s = 0 ∧ b = m0 A := by
  simp only [keyLe, lexRel] at h
  rcases h with ⟨h1, h2⟩ | ⟨rfl, ⟨h1, h2⟩ | ⟨rfl, ⟨h1, h2⟩ | ⟨rfl, h1⟩⟩⟩
  · exact absurd (fin2_le_zero h1) h2
  · exact absurd (le_antisymm h1 (m0_le a)) h2
  · exact absurd (fin2_le_zero h1) h2
  · exact ⟨rfl, rfl, rfl, le_antisymm h1 (m0_le b)⟩

theorem keyLe_Q {g s : Fin 2} {a b : A} (h : keyLe (g, a, s, b) (0, m0 A, 1, m0 A)) :
    g = 0 ∧ a = m0 A ∧ (s = 0 ∨ (s = 1 ∧ b = m0 A)) := by
  simp only [keyLe, lexRel] at h
  rcases h with ⟨h1, h2⟩ | ⟨rfl, ⟨h1, h2⟩ | ⟨rfl, ⟨h1, h2⟩ | ⟨rfl, h1⟩⟩⟩
  · exact absurd (fin2_le_zero h1) h2
  · exact absurd (le_antisymm h1 (m0_le a)) h2
  · refine ⟨rfl, rfl, Or.inl ?_⟩
    revert h1 h2; revert s; decide
  · exact ⟨rfl, rfl, Or.inr ⟨rfl, le_antisymm h1 (m0_le b)⟩⟩

theorem rank_pP : bitRank (Spec.Le (A := redInterp.Map A)) (fun _ => True) (pP A) = 0 := by
  unfold bitRank
  rw [Set.ncard_eq_zero]
  ext q
  simp only [Set.mem_setOf_eq, true_and, Set.mem_empty_iff_false, iff_false, not_and]
  intro hle hne
  apply hne
  rw [le_iff'] at hle
  apply key_injective
  rw [eq_mk q] at hle ⊢
  simp only [key_mk, pP] at hle ⊢
  obtain ⟨h1, h2, h3, h4⟩ := keyLe_bot hle
  rw [h1, h2, h3, h4]
  rfl

theorem rank_pQ : bitRank (Spec.Le (A := redInterp.Map A)) (fun _ => True) (pQ A) =
    Fintype.card A := by
  unfold bitRank
  have : {q | (fun _ => True) q ∧ Spec.Le q (pQ A) ∧ q ≠ pQ A} =
      Set.range (fun x : A => mk .P (m0 A) x) := by
    ext q
    simp only [Set.mem_setOf_eq, true_and, Set.mem_range]
    rw [le_iff']
    constructor
    · rintro ⟨hle, hne⟩
      rw [eq_mk q] at hle hne
      simp only [key_mk, pQ] at hle
      obtain ⟨h1, h2, h3⟩ := keyLe_Q hle
      refine ⟨q.2 1, ?_⟩
      rw [eq_mk q, mk_inj]
      refine ⟨?_, h2.symm, rfl⟩
      rcases h3 with h3 | ⟨h3, h4⟩
      · cases ht : q.1 <;> simp_all [grp, sub]
      · exfalso; apply hne
        rw [pQ, mk_inj]
        refine ⟨?_, h2, h4⟩
        cases ht : q.1 <;> simp_all [grp, sub]
    · rintro ⟨x, rfl⟩
      refine ⟨?_, by simp [pQ, mk_inj]⟩
      simp [key_mk, pQ, keyLe, lexRel, grp, sub]
  rw [this, Set.ncard_range_of_injective (fun x y h => (mk_inj.mp h).2.2),
    Nat.card_eq_fintype_card]

theorem kBit_mk (t : RT) (a b : A) :
    Spec.KBit (mk t a b) ↔ t ≠ .T ∧ a = m0 A ∧ b = m0 A :=
  (kBit_iff t ![a, b]).trans (and_congr Iff.rfl (and_congr (isMin_iff a) (isMin_iff b)))

theorem denBit_mk (t : RT) (a b : A) :
    Spec.DenBit (mk t a b) ↔ t = .P ∧ a = m0 A ∧ b = m0 A :=
  (denBit_iff t ![a, b]).trans (and_congr Iff.rfl (and_congr (isMin_iff a) (isMin_iff b)))

theorem kBit_set : {p : redInterp.Map A | (fun _ => True) p ∧ Spec.KBit p} = {pP A, pQ A} := by
  ext q
  obtain ⟨t, a, b, rfl⟩ := exists_mk q
  simp only [Set.mem_setOf_eq, true_and, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [kBit_mk, pP, pQ, mk_inj, mk_inj]
  cases t <;> simp

theorem denBit_set : {p : redInterp.Map A | (fun _ => True) p ∧ Spec.DenBit p} = {pP A} := by
  ext q
  obtain ⟨t, a, b, rfl⟩ := exists_mk q
  simp only [Set.mem_setOf_eq, true_and, Set.mem_singleton_iff]
  rw [denBit_mk, pP, mk_inj]

omit [Fintype A] [Nonempty A] in
theorem numBit_set : {p : redInterp.Map A | (fun _ => True) p ∧ Spec.NumBit p} = ∅ := by
  ext q
  exact ⟨fun h => numBit_iff q h.2, fun h => h.elim⟩

theorem inst_eq : Spec.inst (redInterp.Map A) =
    ⟨encode (Fintype.card A) (clsOf A), 2 ^ Fintype.card A + 1, 0, 1⟩ := by
  have hk : Spec.num (redInterp.Map A) Spec.KBit = 2 ^ Fintype.card A + 1 := by
    unfold Spec.num binNum
    rw [kBit_set, finsum_mem_pair pP_ne_pQ, rank_pP, rank_pQ]
    ring
  have hd : Spec.num (redInterp.Map A) Spec.DenBit = 1 := by
    unfold Spec.num binNum
    rw [denBit_set, finsum_mem_singleton, rank_pP]
    rfl
  have hn : Spec.num (redInterp.Map A) Spec.NumBit = 0 := by
    unfold Spec.num binNum
    rw [numBit_set, finsum_mem_empty]
  have hneg : ¬ ∃ a : redInterp.Map A, Spec.Neg a := fun ⟨a, ha⟩ => neg_iff a ha
  unfold Spec.inst
  rw [word_eq, hk, hd, hn, if_neg hneg]
  rfl

end Proof
