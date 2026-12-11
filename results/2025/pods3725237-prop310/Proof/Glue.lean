import Proof.InterpTok
import Proof.NFALang
import Proof.Encode

/-!
# Gluing: the languages of the hard query
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Spec
open scoped Classical

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-! ### Codes are injective -/

theorem code_inj {q q' : Tag × A} (hq : q ∈ posPairs A) (hq' : q' ∈ posPairs A)
    (h : code A q = code A q') : q = q' := by
  unfold code at h
  have := Nat.pow_right_injective (le_refl 2) h
  rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hq),
    ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hq')]
  simp only [this]

/-- The code of a letter. -/
noncomputable def cLet (l : LTag × A) : ℕ := codeL A l.1 l.2

theorem cLet_inj {l l' : LTag × A} (hl : OkL l) (hl' : OkL l') (h : cLet l = cLet l') : l = l' := by
  have := code_inj (mem_posPairs_L hl) (mem_posPairs_L hl') h
  simp only [Prod.mk.injEq, Tag.posL.injEq] at this
  exact Prod.ext this.1 this.2

/-! ### The automata of the query -/

theorem nfaData_initial (κ : Kind) (j : A) :
    (nfaData A κ j).initial = (initList κ).map (fun s => codeS A s (amin A)) := by
  delta nfaData; dsimp only
theorem nfaData_final (κ : Kind) (j : A) :
    (nfaData A κ j).final = (finalList κ).map (fun s => codeS A s (amin A)) := by
  delta nfaData; dsimp only
theorem nfaData_trans (κ : Kind) (j : A) :
    (nfaData A κ j).trans = (transList A κ j).map (fun τ => (codeS A τ.1.tags.1 τ.2.1,
      codeL A τ.1.tags.2.1 τ.2.2.1, codeS A τ.1.tags.2.2 τ.2.2.2)) := by
  delta nfaData; dsimp only
theorem mem_nfa_start {κ : Kind} {j : A} {q : STag × A} :
    q ∈ (nfa A κ j).start ↔ q.1 ∈ inits κ ∧ q.2 = amin A := Iff.rfl
theorem mem_nfa_accept {κ : Kind} {j : A} {q : STag × A} :
    q ∈ (nfa A κ j).accept ↔ q.1 ∈ finals κ ∧ q.2 = amin A := Iff.rfl

theorem nfaData_lang (κ : Kind) (j : A) (w : List ℕ) :
    w ∈ (nfaData A κ j).lang ↔ ∃ w0 ∈ (nfa A κ j).accepts, w = w0.map cLet := by
  refine lang_transfer (nfa A κ j) (nfaData A κ j) (fun s => codeS A s.1 s.2) cLet OkS
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ w
  · intro s s' hs hs' h
    have := code_inj (mem_posPairs_S hs) (mem_posPairs_S hs') h
    simp only [Prod.mk.injEq, Tag.posS.injEq] at this
    exact Prod.ext this.1 this.2
  · intro q
    rw [nfaData_initial, List.mem_map]
    simp only [mem_nfa_start]
    constructor
    · rintro ⟨s, hs, rfl⟩
      unfold initList at hs
      rw [List.mem_filter, decide_eq_true_iff] at hs
      exact ⟨(s, amin A), ⟨hs.2, rfl⟩, by dsimp only⟩
    · intro h
      obtain ⟨⟨s, a⟩, ⟨hs, ha⟩, hq⟩ := h
      simp only at ha hq hs
      subst ha
      refine ⟨s, ?_, hq.symm⟩
      unfold initList
      rw [List.mem_filter, decide_eq_true_iff]
      exact ⟨mem_stagList s, hs⟩
  · intro q
    rw [nfaData_final, List.mem_map]
    simp only [mem_nfa_accept]
    constructor
    · rintro ⟨s, hs, rfl⟩
      unfold finalList at hs
      rw [List.mem_filter, decide_eq_true_iff] at hs
      exact ⟨(s, amin A), ⟨hs.2, rfl⟩, by dsimp only⟩
    · intro h
      obtain ⟨⟨s, a⟩, ⟨hs, ha⟩, hq⟩ := h
      simp only at ha hq hs
      subst ha
      refine ⟨s, ?_, hq.symm⟩
      unfold finalList
      rw [List.mem_filter, decide_eq_true_iff]
      exact ⟨mem_stagList s, hs⟩
  · intro q a r
    rw [nfaData_trans, List.mem_map]
    constructor
    · rintro ⟨⟨n, p, l, r'⟩, hτ, he⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := mem_transList.1 hτ
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact ⟨(n.tags.1, p), (n.tags.2.1, l), (n.tags.2.2, r'), ⟨n, h1, rfl, h2, h3, h4, h5⟩,
        by dsimp only, by dsimp only [cLet], by dsimp only⟩
    · intro h
      obtain ⟨⟨s1, s2⟩, ⟨l1, l2⟩, ⟨r1, r2⟩, ⟨n, h1, htags, h2, h3, h4, h5⟩, hq, ha, hr⟩ := h
      simp only at hq ha hr
      have e1 : n.tags.1 = s1 := by rw [htags]
      have e2 : n.tags.2.1 = l1 := by rw [htags]
      have e3 : n.tags.2.2 = r1 := by rw [htags]
      refine ⟨⟨n, s2, l2, r2⟩, mem_transList.2 ⟨h1, ?_, ?_, ?_, h5⟩, ?_⟩
      · rw [e1]; exact h2
      · rw [e2]; exact h3
      · rw [e3]; exact h4
      · rw [hq, ha, hr]
        simp only [e1, e2, e3, cLet]
  · rintro s ⟨-, hs⟩; exact Or.inr hs
  · rintro s ⟨-, hs⟩; exact Or.inr hs
  · rintro s l s' ⟨n, -, -, h1, -, h2, -⟩; exact ⟨h1, h2⟩

/-! ### The language of `K` -/

theorem lang_K (w : List (LTag × A)) :
    w ∈ (nfa A .K (amin A)).accepts ↔ ∃ v ∈ K0 A, w = hashL A :: (v ++ [hashL A]) := by
  constructor
  · intro hw
    obtain ⟨⟨q1, q2⟩, ⟨hq1, rfl⟩, ⟨r1, r2⟩, ⟨hr1, rfl⟩, hp⟩ := accepts_iff.1 hw
    simp only [inits, finals, List.mem_singleton] at hq1 hr1
    subst hq1 hr1
    cases hp with
    | cons hst hrest =>
      obtain ⟨rfl, rfl⟩ := K_step_kS hst
      rename_i w'
      rcases List.eq_nil_or_concat w' with rfl | ⟨w'', a, rfl⟩
      · cases hrest
      · rw [List.concat_eq_append] at hrest ⊢
        obtain ⟨m, hm, hlast⟩ := NPath.append_iff.1 hrest
        obtain ⟨rfl, rfl⟩ := K_step_to_kF (NPath.single.1 hlast)
        exact ⟨w'', hm, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    refine accepts_iff.2 ⟨(.kS, amin A), ⟨by simp [inits], rfl⟩, (.kF, amin A),
      ⟨by simp [finals], rfl⟩, ?_⟩
    refine .cons (mkStep .kh1 rfl rfl (okS_amin _) (okL_amin _) (okS_amin _) trivial)
      (hv.snoc (mkStep .kh2 rfl rfl (okS_amin _) (okL_amin _) (okS_amin _) trivial))

/-! ### The words of the automata `L_j` -/

/-- The letter `@_j`. -/
noncomputable def atLetter (κ : Kind) (j : A) : LTag × A :=
  if κ = .Ls then (.atS, amin A) else (.atD, j)

theorem L_run_clean {κ : Kind} (hκ : κ ≠ .K) {j : A} :
    ∀ {q : STag × A} {w : List (LTag × A)} {r : STag × A}, q.1 ≠ .aS →
      NPath (nfa A κ j) q w r → ∀ ℓ ∈ w, ℓ.1 ≠ .hash ∧ ℓ.1 ≠ .atS ∧ ℓ.1 ≠ .atD := by
  intro q w r hq hp
  induction hp with
  | nil => intro ℓ hℓ; simp at hℓ
  | @cons q r' s a w hst hrest ih =>
    intro ℓ hℓ
    obtain ⟨n, happ, htags, -⟩ := hst
    obtain ⟨q1, q2⟩ := q
    obtain ⟨r1, r2⟩ := r'
    obtain ⟨a1, a2⟩ := a
    simp only at hq
    have hnext : r1 ≠ .aS := by
      cases n <;> simp only [Rule.tags, Prod.mk.injEq] at htags <;> obtain ⟨-, -, rfl⟩ := htags <;>
        simp
    rcases List.mem_cons.1 hℓ with rfl | hℓ
    · cases n <;> simp only [Rule.tags, Prod.mk.injEq] at htags <;> obtain ⟨rfl, rfl, rfl⟩ := htags <;>
        (cases κ <;> simp_all [Rule.applies, Rule.isK, Rule.isGs, Rule.isGa])
    · exact ih hnext ℓ hℓ

theorem L_words {κ : Kind} (hκ : κ ≠ .K) {j : A} {w : List (LTag × A)}
    (hw : w ∈ (nfa A κ j).accepts) :
    w = [atLetter κ j] ∨ (w ≠ [] ∧ ∀ ℓ ∈ w, ℓ.1 ≠ .hash ∧ ℓ.1 ≠ .atS ∧ ℓ.1 ≠ .atD) := by
  obtain ⟨⟨q1, q2⟩, ⟨hq1, rfl⟩, ⟨r1, r2⟩, ⟨hr1, rfl⟩, hp⟩ := accepts_iff.1 hw
  by_cases haS : q1 = .aS
  · subst haS
    left
    cases hp with
    | nil => cases κ <;> simp [finals] at hr1
    | @cons _ r' _ a w' hst hrest =>
      obtain ⟨n, happ, htags, -, hl, -, hsem⟩ := hst
      obtain ⟨r1', r2'⟩ := r'
      obtain ⟨a1, a2⟩ := a
      cases n <;> simp only [Rule.tags, Prod.mk.injEq, reduceCtorEq, false_and, and_false]
        at htags
      all_goals obtain ⟨-, rfl, rfl⟩ := htags
      all_goals cases hrest with
        | nil =>
          cases κ <;> simp_all [Rule.applies, Rule.isK, Rule.isGs, Rule.isGa, atLetter, OkL,
            LTag.coord, Rule.sem]
        | cons hst' _ =>
          obtain ⟨n', -, htags', -⟩ := hst'
          cases n' <;> simp [Rule.tags] at htags'
  · right
    refine ⟨?_, L_run_clean hκ haS hp⟩
    rintro rfl
    cases hp
    cases κ
    · exact hκ rfl
    all_goals simp only [inits, finals, List.mem_cons, List.mem_nil_iff, or_false] at hq1 hr1
    all_goals rcases hq1 with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
      simp at hr1

end Proof
