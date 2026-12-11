import Proof.Verifier
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat

/-!
# Membership in coNP

For every bound `b`, the complement of `IsYes b` has a polynomial-time verifier: a certificate is
a homomorphism from the product `e_q × Π E⁺` to a negative example (Theorem 4.4 and Corollary 4.5
of the paper); ill-formed inputs, inputs with too many examples, and inputs whose product is not
safe are accepted outright.
-/

namespace ProofQR

open Problem Turing.MultiTapeTM Cslib.Complexity

theorem length_view_pos (x : Instance) : (view x).2.1.length = x.pos.card := by
  simp [view, length_sortedElems]

theorem length_view_neg (x : Instance) : (view x).2.2.length = x.neg.card := by
  simp [view, length_sortedElems]

theorem hm_exView_iff {b : List Fact} {hd : List ℕ} (d : DataExample) :
    Hm b hd (· ∈ (exView d).1) (exView d).2 ↔ Hm b hd (· ∈ d.1) d.2 :=
  ⟨fun H => H.mono fun _ hf => (mem_sortedElems _ _ _).mp hf,
    fun H => H.mono fun _ hf => (mem_sortedElems _ _ _).mpr hf⟩

/-- The yes-instances, in terms of the checks of the verifier. -/
theorem isYes_iff (b : ℕ) (x : Instance) :
    IsYes b x ↔ (view x).2.1.length + (view x).2.2.length ≤ b ∧ wfB (view x) = true ∧
      safeB (Pv b (view x)) = true ∧
      ∀ s ∈ (view x).2.2, ¬ Hm (Pv b (view x)).1 (Pv b (view x)).2 (· ∈ s.1) s.2 := by
  rw [length_view_pos, length_view_neg, wfB_iff, safeB_iff]
  unfold IsYes
  refine and_congr_right fun hcard => and_congr_right fun hwf => ?_
  have hP : Pv b (view x) = prodP x (view x).2.1 := by
    unfold Pv prodP
    rw [iterProd_eq_foldl]
    · rfl
    · rw [length_view_pos]; omega
  rw [hP, gen_iff hwf]
  · refine and_congr_right fun _ => ?_
    constructor
    · intro H s hs
      obtain ⟨d, hd, rfl⟩ := (mem_view_list _ _).mp hs
      rw [hm_exView_iff]
      exact H d hd
    · intro H d hd
      have := H (exView d) ((mem_view_list _ _).mpr ⟨d, hd, rfl⟩)
      rwa [hm_exView_iff] at this
  · intro s hs
    obtain ⟨d, hd, rfl⟩ := (mem_view_list _ _).mp hs
    exact ⟨d, hd, rep_exView d⟩
  · intro d hd
    exact ⟨exView d, (mem_view_list _ _).mpr ⟨d, hd, rfl⟩, rep_exView d⟩

/-! ### Length bounds -/

theorem le_encList {α : Type} (e : α ↪ List Bool) {a : α} {l : List α} (h : a ∈ l) :
    (e a).length ≤ (encList e l).length := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

theorem len_pairs (g : ℕ → ℕ) (M : ℕ) :
    ∀ V : List ℕ, (∀ a ∈ V, (encNat (g a)).length ≤ M) →
      (encList (encPair encNat encNat) (V.map fun a => (a, g a))).length ≤
        (encList encNat V).length * (2 * M + 3)
  | [], _ => by simp
  | a :: V, hV => by
    have ih := len_pairs g M V (fun a' ha' => hV a' (by simp [ha']))
    have ha := hV a (by simp)
    simp only [List.map_cons, encList_cons, List.length_append, length_frame, length_encPair]
    have : 2 * (2 * (encNat a).length + 1 + (encNat (g a)).length) + 1 ≤
        (2 * (encNat a).length + 1) * (2 * M + 3) := by
      have h1 : (2 * (encNat a).length + 1) * (2 * M + 3) =
          4 * (encNat a).length * M + 6 * (encNat a).length + 2 * M + 3 := by ring
      rw [h1]
      have : 0 ≤ (encNat a).length * M := Nat.zero_le _
      omega
    nlinarith

theorem length_hm_value {x : Instance} {s : Ex} (hs : s ∈ (view x).2.2) {n : ℕ}
    (hn : n ∈ s.2 ∨ ∃ g ∈ s.1, n ∈ g.2) :
    (encNat n).length ≤ (Spec.enc x).length := by
  rw [← encView_view]
  have h1 : (encEx s).length ≤ (encView (view x)).length := by
    refine (le_encList encEx hs).trans ?_
    refine (length_le_encPair_right (encList encEx) (encList encEx) (view x).2).trans ?_
    exact length_le_encPair_right _ _ (view x)
  refine le_trans ?_ h1
  rcases hn with hn | ⟨g, hg, hn⟩
  · exact (le_encList encNat hn).trans (length_le_encPair_right _ _ s)
  · refine (le_encList encNat hn).trans ?_
    refine (length_le_encPair_right encNat (encList encNat) g).trans ?_
    exact (le_encList encF hg).trans (length_le_encPair_left _ _ s)

/-! ### The theorem -/

/-- Witnesses are lists of pairs. -/
abbrev encW : List (ℕ × ℕ) ↪ List Bool := encList (encPair encNat encNat)

def decW : Decoder encW := Decoder.list (Decoder.pair Decoder.nat Decoder.nat)

theorem compl_mem_NP (b : ℕ) : {i | IsYes b i}ᶜ ∈ NP Spec.enc := by
  obtain ⟨Q, hQ⟩ := (valsPv_poly b).exists_polynomial_eval_length_le Polynomial.X
  have hview : ComputableInPolyTime (fun p : Instance × List (ℕ × ℕ) => (view p.1, p.2))
      (encPair Spec.enc encW) (encPair encView encW) :=
    ComputableInPolyTime.of_eq fun p => by
      change frame (encView (view p.1)) ++ encW p.2 = frame (Spec.enc p.1) ++ encW p.2
      rw [encView_view]
  refine mem_NP_of_check (p := Q * (Polynomial.C 2 * Polynomial.X + Polynomial.C 3)) decW
    (check := fun p => check b (view p.1, p.2)) ((check_poly b).comp hview) ?_ ?_
  · intro x w hc hyes
    have hyes : IsYes b x := hyes
    rw [isYes_iff] at hyes
    obtain ⟨h1, h2, h3, h4⟩ := hyes
    simp only [check, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
    rcases hc with ((hc | hc) | hc) | hc
    · exact hc h1
    · rw [h2] at hc; exact Bool.noConfusion hc
    · rw [h3] at hc; exact Bool.noConfusion hc
    · obtain ⟨s, hs, H⟩ := homB_sound hc
      exact h4 s hs H
  · intro x hx
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hx
    by_cases hpre : (view x).2.1.length + (view x).2.2.length ≤ b ∧ wfB (view x) = true ∧
        safeB (Pv b (view x)) = true
    · obtain ⟨h1, h2, h3⟩ := hpre
      have : ¬ ∀ s ∈ (view x).2.2, ¬ Hm (Pv b (view x)).1 (Pv b (view x)).2 (· ∈ s.1) s.2 :=
        fun H => hx ((isYes_iff b x).mpr ⟨h1, h2, h3, H⟩)
      push Not at this
      obtain ⟨s, hs, h, hh, hb⟩ := this
      refine ⟨(vals (Pv b (view x))).map fun a => (a, h a), ?_, ?_⟩
      · simp only [check, Bool.or_eq_true]
        exact Or.inr (homB_complete hs hh hb)
      · have hval : ∀ a ∈ vals (Pv b (view x)), (encNat (h a)).length ≤ (Spec.enc x).length := by
          intro a ha
          apply length_hm_value hs
          simp only [vals, List.mem_append, List.mem_flatMap] at ha
          rcases ha with ha | ⟨f, hf, ha⟩
          · left; rw [← hh]; exact List.mem_map_of_mem ha
          · right; exact ⟨_, hb f hf, List.mem_map_of_mem ha⟩
        refine (len_pairs h _ _ hval).trans ?_
        have hL := hQ (view x)
        rw [Polynomial.eval_X, encView_view] at hL
        simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
        exact Nat.mul_le_mul_right _ hL
    · refine ⟨[], ?_, by simp⟩
      simp only [check, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      by_cases h1 : (view x).2.1.length + (view x).2.2.length ≤ b
      · by_cases h2 : wfB (view x) = true
        · have h3 : safeB (Pv b (view x)) = false := by
            simpa using fun h3 => hpre ⟨h1, h2, h3⟩
          exact Or.inl (Or.inr h3)
        · exact Or.inl (Or.inl (Or.inr (by simpa using h2)))
      · exact Or.inl (Or.inl (Or.inl h1))

theorem mem_coNP (b : ℕ) : {i | IsYes b i} ∈ coNP Spec.enc := compl_mem_NP b

end ProofQR
