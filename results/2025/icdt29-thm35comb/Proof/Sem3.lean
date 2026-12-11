import Proof.Sem2

/-!
# Structure of rules, and substitutions read from a frame
-/

namespace FCD

open Spec Problem

variable {l : List Token}

section WithGrammar

variable (hg : GrammarOK l) (hn : 0 < l.length)
include hg

/-- The previous marker of a position. -/
theorem prev_marker {i : ℕ} (hi : i < l.length) (hi0 : 0 < i) :
    ∃ j, j < i ∧ (kk l j).IsMarker = true ∧ ∀ z, j < z → z < i → (kk l z).IsMarker = false := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases hm : (kk l i).IsMarker = true
    · exact ⟨i, by omega, hm, fun z h1 h2 => by omega⟩
    · rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0
        rw [g_first hg (by omega)] at hm; exact absurd rfl hm
      · obtain ⟨j, hj1, hj2, hj3⟩ := ih (by omega) h0
        refine ⟨j, by omega, hj2, fun z h1 h2 => ?_⟩
        rcases Nat.lt_or_ge z i with h | h
        · exact hj3 z h1 h
        · rw [show z = i by omega]; simpa using hm

theorem prev_marker_next {i j : ℕ} (hi : i < l.length) (hj : j < i) (hjm : (kk l j).IsMarker = true)
    (hz : ∀ z, j < z → z < i → (kk l z).IsMarker = false) (him : (kk l i).IsMarker = true) :
    Kind.MarkerNext (kk l j) (kk l i) = true := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have h1 := g_marker hg hi him
  rcases Nat.eq_or_lt_of_le (show j ≤ k by omega) with h | h
  · subst h; rwa [isMarker_base_eq _ hjm] at h1
  · have hd : k < digEnd l j := by
      unfold digEnd
      rw [firstFrom_skip' (c := k + 1) (by omega) (by omega)
        (fun z hz1 hz2 => hz z (by omega) (by omega))]
      exact le_firstFrom (by omega)
    rw [g_run hg k h hd, isMarker_base_eq _ hjm] at h1
    exact h1

omit hg in
theorem mn_sym_prev : ∀ κ κ', isSymK κ' = true → Kind.MarkerNext κ κ' = true →
    κ = .eqAtom ∨ isSymK κ = true := by decide

omit hg in
theorem mn_arg_prev : ∀ κ, Kind.MarkerNext κ .arg = true → κ = .relAtom ∨ κ = .arg := by decide

theorem inAtom_trans {a j s : ℕ} (h1 : InAtom l a j) (h2 : j < s) (hs : s < l.length)
    (h3 : ∀ z, j < z → z < s → (kk l z).IsMarker = false) (h4 : isAtomEndK (kk l s) = false) :
    InAtom l a s := by
  refine ⟨h1.1, by have := h1.2.1; omega, hs, fun z hz1 hz2 => ?_⟩
  rcases Nat.lt_or_ge j z with h | h
  · rcases Nat.lt_or_ge z s with h' | h'
    · have := h3 z h h'
      cases he : isAtomEndK (kk l z)
      · rfl
      · rw [atomEnd_isMarker _ he] at this; exact absurd this (by decide)
    · rw [show z = s by omega]; exact h4
  · exact h1.2.2.2 z hz1 h

/-- A symbol marker inside a rule lies in a pattern equation of the rule. -/
theorem sym_in_eqAtom : ∀ (s : ℕ) {r : ℕ}, InRule l r s → isSymK (kk l s) = true →
    ∃ a, InRule l r a ∧ kk l a = .eqAtom ∧ InAtom l a s := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro r hrs hsym
    have hsl := inRule_lt hrs
    obtain ⟨j, hj1, hj2, hj3⟩ := prev_marker hg hsl (by have := hrs.2.1; omega)
    have hmn := prev_marker_next hg hsl hj1 hj2 hj3 (symK_isMarker _ hsym)
    have hrj : r < j := by
      rcases Nat.lt_or_ge r j with h | h
      · exact h
      · exfalso
        rcases Nat.eq_or_lt_of_le h with h' | h'
        · subst h'
          rw [hrs.1] at hmn; revert hmn hsym; cases kk l s <;> decide
        · have := hj3 r h' hrs.2.1
          rw [hrs.1] at this; exact absurd this (by decide)
    have hrj' : InRule l r j := ⟨hrs.1, hrj, by omega, fun z hz1 hz2 => hrs.2.2.2 z hz1 (by omega)⟩
    have hnot : isAtomEndK (kk l s) = false := by revert hsym; cases kk l s <;> decide
    rcases mn_sym_prev _ _ hsym hmn with h | h
    · refine ⟨j, hrj', h, ⟨by rw [h]; rfl, hj1, hsl, fun z hz1 hz2 => ?_⟩⟩
      rcases Nat.lt_or_ge z s with h' | h'
      · have := hj3 z hz1 h'
        cases he : isAtomEndK (kk l z)
        · rfl
        · rw [atomEnd_isMarker _ he] at this; exact absurd this (by decide)
      · rw [show z = s by omega]; exact hnot
    · obtain ⟨a, ha1, ha2, ha3⟩ := ih j hj1 hrj' h
      exact ⟨a, ha1, ha2, inAtom_trans hg ha3 hj1 hsl hj3 hnot⟩

/-- An argument marker inside a rule lies in a relation atom of the rule. -/
theorem arg_in_relAtom : ∀ (s : ℕ) {r : ℕ}, InRule l r s → kk l s = .arg →
    ∃ a, InRule l r a ∧ kk l a = .relAtom ∧ InAtom l a s := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro r hrs hsa
    have hsl := inRule_lt hrs
    obtain ⟨j, hj1, hj2, hj3⟩ := prev_marker hg hsl (by have := hrs.2.1; omega)
    have hmn := prev_marker_next hg hsl hj1 hj2 hj3 (by rw [hsa]; rfl)
    rw [hsa] at hmn
    have hrj : r < j := by
      rcases Nat.lt_or_ge r j with h | h
      · exact h
      · exfalso
        rcases Nat.eq_or_lt_of_le h with h' | h'
        · subst h'
          rw [hrs.1] at hmn; exact absurd hmn (by decide)
        · have := hj3 r h' hrs.2.1
          rw [hrs.1] at this; exact absurd this (by decide)
    have hrj' : InRule l r j := ⟨hrs.1, hrj, by omega, fun z hz1 hz2 => hrs.2.2.2 z hz1 (by omega)⟩
    have hnot : isAtomEndK (kk l s) = false := by rw [hsa]; rfl
    rcases mn_arg_prev _ hmn with h | h
    · refine ⟨j, hrj', h, ⟨by rw [h]; rfl, hj1, hsl, fun z hz1 hz2 => ?_⟩⟩
      rcases Nat.lt_or_ge z s with h' | h'
      · have := hj3 z hz1 h'
        cases he : isAtomEndK (kk l z)
        · rfl
        · rw [atomEnd_isMarker _ he] at this; exact absurd this (by decide)
      · rw [show z = s by omega]; exact hnot
    · obtain ⟨a, ha1, ha2, ha3⟩ := ih j hj1 hrj' h
      exact ⟨a, ha1, ha2, inAtom_trans hg ha3 hj1 hsl hj3 hnot⟩

omit hg in
theorem inRule_of_inAtom {r a s : ℕ} (h1 : InRule l r a) (h2 : InAtom l a s) : InRule l r s := by
  refine ⟨h1.1, by have := h1.2.1; have := h2.2.1; omega, h2.2.2.1, fun z hz1 hz2 => ?_⟩
  rcases Nat.lt_or_ge a z with h | h
  · have := h2.2.2.2 z h hz2
    unfold isAtomEndK at this
    rw [Bool.or_eq_false_iff] at this; exact this.2
  · exact h1.2.2.2 z hz1 h

end WithGrammar

/-! ### Words of slots and substitutions of frames -/

open Classical in
/-- The word held by a slot of a frame. -/
noncomputable def slotWord (l : List Token) (Th : ℕ → ℕ → ℕ → Prop) (o : ℕ) : List ℕ :=
  if h : ∃ i i', ∃ hi' : i' < (bnds l).length, ∃ _ : i ≤ i', Th o ((bnds l)[i]'(by omega)) ((bnds l)[i'])
  then wf l (Classical.choose h) (Classical.choose (Classical.choose_spec h))
  else []

open Classical in
/-- The substitution of the frame of rule `r`. -/
noncomputable def theta (l : List Token) (Th : ℕ → ℕ → ℕ → Prop) (r : ℕ) (x : ℕ) : List ℕ :=
  if h : ∃ o, o < l.length ∧ InRule l r o ∧ kp l isVSlotK o ∧ nameAt l o = x
  then slotWord l Th (Classical.choose h)
  else if x = nameAt l 0 then wordL l else []

section WithGrammar

variable (hg : GrammarOK l) (hn : 0 < l.length)
include hg hn

theorem funTh_get {Th : ℕ → ℕ → ℕ → Prop} {o : ℕ} (h : FunTh l Th o) :
    ∃ i i', ∃ hi' : i' < (bnds l).length, ∃ _ : i ≤ i',
      Th o ((bnds l)[i]'(by omega)) ((bnds l)[i']) := by
  obtain ⟨b, -, b', -, hT, hle, -⟩ := h
  obtain ⟨i, hi, rfl⟩ := bd_get hg hn (bd_of_bLe hle).1
  obtain ⟨i', hi', rfl⟩ := bd_get hg hn (bd_of_bLe hle).2
  exact ⟨i, i', hi', (bLe_get hg hn hi hi').mp hle, hT⟩

theorem slotWord_eq {Th : ℕ → ℕ → ℕ → Prop} {o i i' : ℕ} (hF : FunTh l Th o)
    (hi' : i' < (bnds l).length) (hii : i ≤ i') (hT : Th o ((bnds l)[i]'(by omega)) ((bnds l)[i'])) :
    slotWord l Th o = wf l i i' := by
  have hex : ∃ i i', ∃ hi' : i' < (bnds l).length, ∃ _ : i ≤ i',
      Th o ((bnds l)[i]'(by omega)) ((bnds l)[i']) := ⟨i, i', hi', hii, hT⟩
  unfold slotWord
  rw [dif_pos hex]
  obtain ⟨hj', hjj, hT'⟩ := Classical.choose_spec (Classical.choose_spec hex)
  obtain ⟨b, -, b', -, -, -, huniq⟩ := hF
  have e1 := huniq _ (bnds_lt hg hn (by omega)) _ (bnds_lt hg hn hi') hT
  have e2 := huniq _ (bnds_lt hg hn (by omega)) _ (bnds_lt hg hn hj') hT'
  have h1 := bnds_get_inj hg hn (by omega) (by omega) (e2.1.trans e1.1.symm)
  have h2 := bnds_get_inj hg hn hj' hi' (e2.2.trans e1.2.symm)
  exact congrArg₂ (wf l) h1 h2

theorem wf_infix (i i' : ℕ) : wf l i i' <:+: wordL l := by
  unfold wf
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

end WithGrammar

end FCD
