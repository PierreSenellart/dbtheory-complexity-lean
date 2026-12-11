import Proof.Mem.Defs
import Proof.Mem.PolyTime

/-!
# Sizes of the states of the game
-/

open Turing.MultiTapeTM Problem

namespace Mem

section Generic

variable {α : Type*} (e : α ↪ List Bool)

theorem len_le_of_mem {l : List α} {a : α} (h : a ∈ l) :
    (e a).length ≤ (encList e l).length := by
  have h1 := sum_length_le_length_encList e l
  have h2 := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a => (e a).length) h)
  omega

theorem length_le_encList (l : List α) : l.length ≤ (encList e l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

theorem encList_infix_le {l l' : List α} (h : l <:+: l') :
    (encList e l).length ≤ (encList e l').length := by
  obtain ⟨a, b, rfl⟩ := h
  simp only [length_encList, List.map_append, List.sum_append]
  omega

theorem encList_le_of_forall {l : List α} {M : ℕ} (h : ∀ a ∈ l, (e a).length ≤ M) :
    (encList e l).length ≤ l.length * (2 * M + 1) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    nlinarith

end Generic


/-- A bound on the encoded length of the facts of an instance of encoded length `N`. -/
def factBound (N : ℕ) : ℕ := 2 * N + 1 + N * (2 * N + 1)

section Instance

variable (I : Instance)

theorem word_le : (encList encNat I.word).length ≤ (Spec.enc I).length := by
  rw [Spec.enc_apply, length_encPair]; dsimp only; omega

theorem program_le : (Spec.encProgram I.program).length ≤ (Spec.enc I).length := by
  rw [Spec.enc_apply, length_encPair]; dsimp only; omega

theorem rules_le : (encList Spec.encRule I.program.rules).length ≤ (Spec.enc I).length := by
  have := program_le I
  rw [Spec.encProgram_apply] at this
  simp only [length_encPair] at this
  omega

theorem rule_le {r : Rule} (hr : r ∈ I.program.rules) :
    (Spec.encRule r).length ≤ (Spec.enc I).length :=
  (len_le_of_mem _ hr).trans (rules_le I)

/-- The size facts of a rule of the program, or of the default rule. -/
theorem rule_bounds {r : Rule} (hr : r ∈ I.program.rules ∨ r = dfltRule) :
    (encNat r.headRel).length ≤ (Spec.enc I).length ∧ r.headArgs.length ≤ (Spec.enc I).length ∧
      ∀ R ys, Atom.rel R ys ∈ r.body →
        (encNat R).length ≤ (Spec.enc I).length ∧ ys.length ≤ (Spec.enc I).length := by
  rcases hr with hr | rfl
  · have h := rule_le I hr
    rw [Spec.encRule_apply] at h
    simp only [length_encPair] at h
    have h2 := length_le_encList encNat r.headArgs
    refine ⟨by omega, by omega, fun R ys hR => ?_⟩
    have h3 := len_le_of_mem Spec.encAtom hR
    rw [Spec.encAtom_apply] at h3
    simp only [Spec.atomBits, List.length_cons, length_encPair] at h3
    have h4 := length_le_encList encNat ys
    omega
  · simp [dfltRule, encNat_apply]

theorem moveRule_mem (n : ℕ) (x : List Bool) :
    moveRule n I x ∈ I.program.rules ∨ moveRule n I x = dfltRule := by
  unfold moveRule
  rw [List.getD_eq_getElem?_getD]
  rcases h : I.program.rules[(nums (width n) (slots n) x).getD 0 0]? with _ | r
  · exact Or.inr rfl
  · exact Or.inl (List.mem_of_getElem? h)

theorem encFact_le {R : ℕ} {ts : List Word} (hR : (encNat R).length ≤ (Spec.enc I).length)
    (hlen : ts.length ≤ (Spec.enc I).length) (hts : ∀ t ∈ ts, t <:+: I.word) :
    (encFact (R, ts)).length ≤ factBound (Spec.enc I).length := by
  have hw := word_le I
  have h := encList_le_of_forall (encList encNat) (l := ts) (M := (Spec.enc I).length)
    fun t ht => (encList_infix_le _ (hts t ht)).trans hw
  simp only [length_encPair, factBound]
  have : ts.length * (2 * (Spec.enc I).length + 1) ≤
      (Spec.enc I).length * (2 * (Spec.enc I).length + 1) := Nat.mul_le_mul_right _ hlen
  omega

theorem stepSide_le (n : ℕ) (x : List Bool) {s : Fact} (hs : s ∈ stepSide n I x) :
    (encFact s).length ≤ factBound (Spec.enc I).length := by
  unfold stepSide sideFacts at hs
  simp only [List.mem_flatMap] at hs
  obtain ⟨⟨a, k⟩, hk, hs⟩ := hs
  split_ifs at hs with hkd
  · simp at hs
  have ha : a ∈ (moveRule n I x).body := List.fst_mem_of_mem_zipIdx hk
  unfold relFact at hs
  cases a with
  | eq _ _ => simp [atomView] at hs
  | rel R ys =>
    simp only [atomView, Sum.elim_inr, List.mem_singleton] at hs
    subst hs
    obtain ⟨-, -, hb⟩ := rule_bounds I (moveRule_mem I n x)
    obtain ⟨h1, h2⟩ := hb R ys ha
    exact encFact_le I h1 (by simpa using h2) fun t ht => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 ht
      exact substV_infix _ _ _ _ _

theorem decodeFact_le (n : ℕ) (x : List Bool) :
    (encOF (decodeFact n I x)).length ≤ factBound (Spec.enc I).length + 1 := by
  unfold decodeFact
  split_ifs
  · rw [encOption_some, List.length_cons]
    obtain ⟨h1, h2, -⟩ := rule_bounds I (moveRule_mem I n x)
    have := encFact_le I h1 (by simpa [factArgs] using h2)
      (ts := factArgs I.word (nums (width n) (slots n) x) (moveRule n I x).headArgs.length)
      fun t ht => by
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 ht
        exact fac_infix _ _ _
    omega
  · simp [encOption_none]

end Instance

end Mem
