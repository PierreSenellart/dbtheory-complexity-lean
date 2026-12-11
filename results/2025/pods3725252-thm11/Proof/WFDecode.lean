import Proof.Chain
import Proof.Align

/-!
# Well-formed structures, decoded

On a finite structure satisfying `wfSentence`, the positions of every string element
and the digits of every element form chains (`posList`, `digList`); every element
encodes the number `symAt` read along its digits, every string element spells the
word `wordOf` read along its positions, and the structure represents the instance
`instM` whose strings are these words.
-/

namespace AMProof

open FirstOrder Language Structure Spec Problem

variable {M : Type} [Spec.L.Structure M]

/-- The semantic content of `wfSentence` used here. -/
structure WFProps (M : Type) [Spec.L.Structure M] : Prop where
  kinds : ∀ x : M, ¬ (IsSStr x ∧ IsZStr x)
  posOwner : ∀ s p : M, PosOf s p → (IsSStr s ∨ IsZStr s) ∧ ¬ IsSStr p ∧ ¬ IsZStr p
  posUnique : ∀ s t p : M, PosOf s p → PosOf t p → s = t
  digitOwner : ∀ p b : M, DigitOf p b →
    (∃ s, PosOf s p) ∧ ¬ IsSStr b ∧ ¬ IsZStr b ∧ ¬ ∃ s, PosOf s b
  digitUnique : ∀ p q b : M, DigitOf p b → DigitOf q b → p = q
  posLtOwner : ∀ p q : M, PosLt p q → ∃ s, PosOf s p ∧ PosOf s q
  posLtIrrefl : ∀ p : M, ¬ PosLt p p
  posLtTrans : ∀ p q r : M, PosLt p q → PosLt q r → PosLt p r
  posLtTotal : ∀ s p q : M, PosOf s p → PosOf s q → p = q ∨ PosLt p q ∨ PosLt q p
  digitLtOwner : ∀ b c : M, DigitLt b c → ∃ p, DigitOf p b ∧ DigitOf p c
  digitLtIrrefl : ∀ b : M, ¬ DigitLt b b
  digitLtTrans : ∀ b c d : M, DigitLt b c → DigitLt c d → DigitLt b d
  digitLtTotal : ∀ p b c : M, DigitOf p b → DigitOf p c → b = c ∨ DigitLt b c ∨ DigitLt c b
  oneDigit : ∀ b : M, IsOne b → ∃ p, DigitOf p b
  topOne : ∀ p b : M, DigitOf p b → (∀ c, DigitOf p c → ¬ DigitLt b c) → IsOne b

/-- The `fo%` sentences, read on an arbitrary structure. -/
local macro "wf_unfold" : tactic => `(tactic| (
  simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_not, Formula.realize_rel₂,
    Formula.realize_rel₁, Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    Formula.realize_iExs, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero]))

theorem wfProps_of (h : M ⊨ wfSentence) : WFProps M := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, -⟩, h7⟩, h8⟩, h9⟩ := h
  unfold wfStrKinds at h1; unfold wfPosOwner at h2; unfold wfPosUnique at h3
  unfold wfDigitOwner at h4; unfold wfDigitUnique at h5; unfold wfPosOrder at h7
  unfold wfDigitOrder at h8; unfold wfDigitValues at h9
  simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_not, Formula.realize_rel₂,
    Formula.realize_rel₁, Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    Formula.realize_iExs, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero] at h1 h2 h3 h4 h5 h7 h8 h9
  exact ⟨h1, h2, fun s t p hs ht => h3 s t p ⟨hs, ht⟩, h4, fun p q b hp hq => h5 p q b ⟨hp, hq⟩,
    h7.1, h7.2.1, fun p q r h h' => h7.2.2.1 p q r ⟨h, h'⟩,
    fun s p q hp hq => h7.2.2.2 s p q ⟨hp, hq⟩, h8.1, h8.2.1,
    fun b c d h h' => h8.2.2.1 b c d ⟨h, h'⟩, fun p b c hb hc => h8.2.2.2 p b c ⟨hb, hc⟩,
    h9.1, fun p b hb hmax => h9.2 p b ⟨hb, hmax⟩⟩

variable (hw : WFProps M)
include hw

theorem posLt_asymm : ∀ p q : M, PosLt p q → ¬ PosLt q p :=
  fun p q h h' => hw.posLtIrrefl p (hw.posLtTrans p q p h h')

theorem digitLt_asymm : ∀ b c : M, DigitLt b c → ¬ DigitLt c b :=
  fun b c h h' => hw.digitLtIrrefl b (hw.digitLtTrans b c b h h')

variable [Finite M]

theorem exists_posChain (s : M) : ∃ l, IsChain PosLt (PosOf s) l :=
  exists_isChain PosLt (PosOf s) (fun p q r _ _ _ => hw.posLtTrans p q r)
    (fun p q hp hq hne => (hw.posLtTotal s p q hp hq).resolve_left hne)

theorem exists_digChain (p : M) : ∃ l, IsChain DigitLt (DigitOf p) l :=
  exists_isChain DigitLt (DigitOf p) (fun b c d _ _ _ => hw.digitLtTrans b c d)
    (fun b c hb hc hne => (hw.digitLtTotal p b c hb hc).resolve_left hne)

omit hw [Finite M] in
/-- The number with the given binary digits, least significant first. -/
def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: bs => Nat.bit b (bitsVal bs)

omit hw [Finite M] in
theorem testBit_bitsVal : ∀ (bs : List Bool) (j : ℕ), (bitsVal bs).testBit j = bs.getD j false
  | [], j => by simp [bitsVal]
  | b :: bs, 0 => by simp [bitsVal]
  | b :: bs, j + 1 => by
    rw [bitsVal, Nat.testBit_bit_succ, testBit_bitsVal bs j]
    simp

omit hw [Finite M] in
theorem size_bitsVal : ∀ (bs : List Bool), (bs = [] ∨ bs.getLast? = some true) →
    (bitsVal bs).size = bs.length
  | [], _ => by simp [bitsVal]
  | [b], h => by
    have : b = true := by simpa using h
    subst this
    simp [bitsVal]
  | b :: b' :: bs, h => by
    have h' : (b' :: bs).getLast? = some true := by
      rcases h with h | h
      · simp at h
      · rwa [List.getLast?_cons_cons] at h
    have ih := size_bitsVal (b' :: bs) (Or.inr h')
    have hne : bitsVal (b' :: bs) ≠ 0 := by
      intro h0
      rw [h0, Nat.size_zero] at ih
      simp at ih
    rw [List.length_cons, ← ih]
    exact Nat.size_bit (by simp [Nat.bit_eq_zero_iff, hne])

omit hw [Finite M] in
/-- The positions of a string element, in order. -/
noncomputable def posList (s : M) : List M :=
  open Classical in if h : ∃ l, IsChain PosLt (PosOf s) l then Classical.choose h else []

omit hw [Finite M] in
/-- The digits of an element, in order. -/
noncomputable def digList (p : M) : List M :=
  open Classical in if h : ∃ l, IsChain DigitLt (DigitOf p) l then Classical.choose h else []

omit hw [Finite M] in
/-- The number encoded by the digits of an element. -/
noncomputable def symAt' (p : M) : ℕ :=
  open Classical in bitsVal ((digList p).map fun b => decide (IsOne b))

omit hw [Finite M] in
/-- The word spelled by a string element. -/
noncomputable def wordOf (s : M) : Str := (posList s).map symAt'

theorem posList_chain (s : M) : IsChain PosLt (PosOf s) (posList s) := by
  have h := exists_posChain hw s
  simp only [posList, dif_pos h]
  exact Classical.choose_spec h

theorem digList_chain (p : M) : IsChain DigitLt (DigitOf p) (digList p) := by
  have h := exists_digChain hw p
  simp only [digList, dif_pos h]
  exact Classical.choose_spec h

theorem length_digList (p : M) : (digList p).length = (symAt' p).size := by
  classical
  rw [symAt', size_bitsVal, List.length_map]
  rcases List.eq_nil_or_concat (digList p) with h | ⟨L, b, h⟩
  · left; simp [h]
  · right
    have hc := digList_chain hw p
    have hb : b ∈ digList p := by rw [h]; simp
    have hone : IsOne b := by
      refine hw.topOne p b ((hc.2 b).mp hb) fun c hcd hlt => ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((hc.2 c).mpr hcd)
      have hlast : b = (digList p)[(digList p).length - 1]'(by rw [h]; simp) := by
        simp [h]
      rw [hlast, chain_rel_iff (digitLt_asymm hw) hc.1] at hlt
      omega
    rw [h, List.map_concat]
    simp [hone]

theorem isOne_digList (p : M) (j : ℕ) (hj : j < (digList p).length) :
    IsOne (digList p)[j] ↔ (symAt' p).testBit j = true := by
  classical
  rw [symAt', testBit_bitsVal, List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

theorem encodes_symAt' (p : M) : Encodes p (symAt' p) :=
  encodes_of_list (digList_chain hw p).1 (digitLt_asymm hw) (fun b => ((digList_chain hw p).2 b).symm)
    (length_digList hw p) (isOne_digList hw p)

theorem spells_wordOf (s : M) : Spells s (wordOf s) :=
  spells_of_list (posList_chain hw s).1 (posLt_asymm hw) (fun q => ((posList_chain hw s).2 q).symm)
    (by simp [wordOf]) fun i hi => by
      simp only [wordOf, List.getElem_map]
      exact encodes_symAt' hw _

omit hw in
/-- The instance a finite structure is read as. -/
noncomputable def instM (M : Type) [Spec.L.Structure M] [Finite M] : Instance :=
  ⟨((Set.toFinite {s : M | IsSStr s}).image wordOf).toFinset,
    ((Set.toFinite {s : M | IsZStr s}).image wordOf).toFinset⟩

omit hw in
theorem mem_instM_S {w : Str} : w ∈ (instM M).S ↔ ∃ s : M, IsSStr s ∧ wordOf s = w := by
  simp [instM]

omit hw in
theorem mem_instM_Z {w : Str} : w ∈ (instM M).Z ↔ ∃ s : M, IsZStr s ∧ wordOf s = w := by
  simp [instM]

theorem represents_instM : Represents M (instM M) := by
  constructor
  · intro w
    rw [mem_instM_S]
    constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, spells_wordOf hw s⟩
    · rintro ⟨s, hs, hsp⟩; exact ⟨s, hs, (spells_wordOf hw s).unique hsp⟩
  · intro w
    rw [mem_instM_Z]
    constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, spells_wordOf hw s⟩
    · rintro ⟨s, hs, hsp⟩; exact ⟨s, hs, (spells_wordOf hw s).unique hsp⟩

theorem holds_iff_isYes : Spec.Holds M ↔ IsYes (instM M) :=
  holds_iff_of_represents (represents_instM hw)

omit hw [Finite M] in
/-- Equality of the symbols of two positions, given a digit alignment. -/
def EqS (N : M → M → Prop) (p q : M) : Prop :=
  (∀ b, DigitOf p b → ∃ c, DigitOf q c ∧ N b c) ∧ (∀ c, DigitOf q c → ∃ b, DigitOf p b ∧ N b c) ∧
    ∀ b c, DigitOf p b → DigitOf q c → N b c → (IsOne b ↔ IsOne c)

theorem eqS_iff {N : M → M → Prop} {p q : M}
    (hN : RA N (DigitOf p) (DigitOf q) DigitLt DigitLt) : EqS N p q ↔ symAt' p = symAt' q := by
  have hp := digList_chain hw p
  have hq := digList_chain hw q
  have hal := (ra_iff (digitLt_asymm hw) (digitLt_asymm hw) hp hq).mp hN
  have e1 : ∀ x, DigitOf p x → ∃ i, ∃ hi : i < (digList p).length, (digList p)[i] = x :=
    fun x hx => List.mem_iff_getElem.mp ((hp.2 x).mpr hx)
  have e2 : ∀ y, DigitOf q y → ∃ j, ∃ hj : j < (digList q).length, (digList q)[j] = y :=
    fun y hy => List.mem_iff_getElem.mp ((hq.2 y).mpr hy)
  have m1 : ∀ i (hi : i < (digList p).length), DigitOf p (digList p)[i] :=
    fun i hi => (hp.2 _).mp (List.getElem_mem _)
  have m2 : ∀ j (hj : j < (digList q).length), DigitOf q (digList q)[j] :=
    fun j hj => (hq.2 _).mp (List.getElem_mem _)
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hle1 : (digList p).length ≤ (digList q).length := by
      by_contra hlt
      push Not at hlt
      obtain ⟨c, hc, hN'⟩ := h1 _ (m1 ((digList q).length) hlt)
      obtain ⟨j, hj, rfl⟩ := e2 c hc
      have := (hal _ _ hlt hj).mp hN'
      omega
    have hle2 : (digList q).length ≤ (digList p).length := by
      by_contra hlt
      push Not at hlt
      obtain ⟨b, hb, hN'⟩ := h2 _ (m2 ((digList p).length) hlt)
      obtain ⟨i, hi, rfl⟩ := e1 b hb
      have := (hal _ _ hi hlt).mp hN'
      omega
    have hsize : (symAt' p).size = (symAt' q).size := by
      rw [← length_digList hw p, ← length_digList hw q]; omega
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < (digList p).length
    · have hj' : j < (digList q).length := by omega
      have := h3 _ _ (m1 j hj) (m2 j hj') ((hal j j hj hj').mpr rfl)
      rw [isOne_digList hw p j hj, isOne_digList hw q j hj'] at this
      exact Bool.eq_iff_iff.mpr this
    · have hp' : (symAt' p).size ≤ j := by rw [← length_digList hw p]; omega
      have hq' : (symAt' q).size ≤ j := by rw [← hsize]; exact hp'
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (Nat.lt_size_self _)
          (Nat.pow_le_pow_right two_pos hp')),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (Nat.lt_size_self _)
          (Nat.pow_le_pow_right two_pos hq'))]
  · intro he
    have hlen : (digList p).length = (digList q).length := by
      rw [length_digList hw p, length_digList hw q, he]
    refine ⟨fun b hb => ?_, fun c hc => ?_, fun b c hb hc hN' => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := e1 b hb
      exact ⟨_, m2 i (by omega), (hal i i hi (by omega)).mpr rfl⟩
    · obtain ⟨j, hj, rfl⟩ := e2 c hc
      exact ⟨_, m1 j (by omega), (hal j j (by omega) hj).mpr rfl⟩
    · obtain ⟨i, hi, rfl⟩ := e1 b hb
      obtain ⟨j, hj, rfl⟩ := e2 c hc
      have := (hal i j hi hj).mp hN'
      subst this
      rw [isOne_digList hw p i hi, isOne_digList hw q i hj, he]

end AMProof
