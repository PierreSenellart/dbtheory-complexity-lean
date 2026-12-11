import Spec
import Proof.UpperCorrect

/-!
# Size bounds for the naive evaluation algorithm
-/

namespace FCProof.Upper

open Turing Turing.MultiTapeTM Problem Spec FCProof

theorem length_encNat_succ_le (c : ℕ) : (encNat (c + 1)).length ≤ (encNat c).length + 1 := by
  rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  exact Nat.size_le.mpr (by rw [pow_succ]; have := Nat.lt_size_self c; omega)

theorem length_encList_le_of_forall {α : Type} (e : α ↪ List Bool) (B : ℕ) :
    ∀ (l : List α), (∀ a ∈ l, (e a).length ≤ B) → (encList e l).length ≤ l.length * (2 * B + 1)
  | [], _ => by simp
  | a :: l, h => by
    have h1 := h a (by simp)
    have ih := length_encList_le_of_forall e B l fun b hb => h b (by simp [hb])
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    nlinarith

theorem length_encList_infix {α : Type} (e : α ↪ List Bool) {v w : List α} (h : v <:+: w) :
    (encList e v).length ≤ (encList e w).length := by
  obtain ⟨s, t, rfl⟩ := h
  simp only [encList_append, List.length_append]
  omega

theorem le_sum_map {α : Type} (f : α → ℕ) {l : List α} {a : α} (h : a ∈ l) :
    f a ≤ (l.map f).sum :=
  List.le_sum_of_mem (List.mem_map_of_mem h)

theorem length_le_sum_bits (l : List ℕ) : l.length ≤ (l.map bits).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; have := one_le_bits a; omega

theorem length_le_sum_psymSize (l : List PSym) : l.length ≤ (l.map psymSize).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; have := one_le_psymSize a; omega

theorem length_patternVars_le (α : Pattern) : (patternVars α).length ≤ α.length := by
  unfold patternVars; exact List.length_filterMap_le _ _

theorem length_atomVars_le (φ : Atom) : (atomVars φ).length ≤ atomSize φ := by
  cases φ with
  | eq x α =>
    have := length_patternVars_le α
    have := length_le_sum_psymSize α
    simp only [atomVars, atomSize, List.length_cons]; omega
  | rel R args =>
    have := length_le_sum_bits args
    simp only [atomVars, atomSize]; omega

theorem length_flatMap_atomVars_le (l : List Atom) :
    (l.flatMap atomVars).length ≤ (l.map atomSize).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    have := length_atomVars_le a; omega

theorem length_ruleVars_le (ρ : Rule) : (ruleVars ρ).length ≤ ruleSize ρ := by
  have := length_flatMap_atomVars_le ρ.body
  have := length_le_sum_bits ρ.headArgs
  simp only [ruleVars, List.length_append, ruleSize]; omega

theorem ruleSize_le_programSize {P : Program} {ρ : Rule} (h : ρ ∈ P.rules) :
    ruleSize ρ ≤ programSize P := by
  have := le_sum_map ruleSize h
  simp only [programSize]; omega

theorem length_rules_le (P : Program) : P.rules.length ≤ programSize P := by
  have : P.rules.length ≤ (P.rules.map ruleSize).sum := by
    generalize P.rules = l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]; have := one_le_ruleSize a; omega
  simp only [programSize]; omega

theorem ruleAt_cases (P : Program) (c : ℕ) : ruleAt P c ∈ P.rules ∨ ruleAt P c = dfltRule := by
  unfold ruleAt
  rw [List.getD_eq_getElem?_getD]
  cases h : P.rules[ruleIdx P c]? with
  | none => right; rfl
  | some ρ => left; exact List.mem_of_getElem? h

theorem length_encNat_head_le (P : Program) (c : ℕ) :
    (encNat (ruleAt P c).head).length ≤ programSize P := by
  rcases ruleAt_cases P c with h | h
  · have := length_encNat_le (ruleAt P c).head
    have := ruleSize_le_programSize h
    simp only [ruleSize] at this; omega
  · rw [h]; simp [dfltRule, encNat_apply]

theorem length_headArgs_le (P : Program) (c : ℕ) :
    (ruleAt P c).headArgs.length ≤ programSize P := by
  rcases ruleAt_cases P c with h | h
  · have := length_le_sum_bits (ruleAt P c).headArgs
    have := ruleSize_le_programSize h
    simp only [ruleSize] at this; omega
  · rw [h]; simp [dfltRule]

/-- The bound on one fact. -/
def factBound (I : Instance) : ℕ :=
  2 * programSize I.program + 1 + programSize I.program * (2 * (3 * size I) + 1)

theorem length_factAt_le (I : Instance) (c : ℕ) :
    (encPair encNat (encList (encList encNat)) (factAt I.program I.word c)).length ≤
      factBound I := by
  rw [length_encPair]
  unfold factAt
  simp only [length_frame]
  have h1 := length_encNat_head_le I.program c
  have hw : (encList encNat I.word).length ≤ 3 * size I := by
    have := length_encList_encNat_le I.word; simp only [size]; omega
  have h2 := length_encList_le_of_forall (encList encNat) (3 * size I)
    ((ruleAt I.program c).headArgs.map (substAt I.program I.word c)) (by
      intro v hv
      simp only [List.mem_map] at hv
      obtain ⟨x, -, rfl⟩ := hv
      exact (length_encList_infix encNat ((isWSubst_substAt I.program I.word c).2 x)).trans hw)
  have h3 := length_headArgs_le I.program c
  simp only [List.length_map] at h2
  have : (ruleAt I.program c).headArgs.length * (2 * (3 * size I) + 1) ≤
      programSize I.program * (2 * (3 * size I) + 1) := Nat.mul_le_mul_right _ h3
  unfold factBound
  omega

theorem length_stepFn_le (I : Instance) (s : State) :
    (encPair (encList (encPair encNat (encList (encList encNat)))) encNat
      (stepFn I.program I.word s)).length ≤
    (encPair (encList (encPair encNat (encList (encList encNat)))) encNat s).length +
      (4 * factBound I + 3) := by
  have hf := length_factAt_le I s.2
  have hc := length_encNat_succ_le s.2
  unfold stepFn
  split_ifs
  · simp only [length_encPair, length_frame, encList_append, List.length_append, encList_cons,
      encList_nil, List.append_nil] at hf ⊢
    omega
  · simp only [length_encPair]
    omega

end FCProof.Upper
