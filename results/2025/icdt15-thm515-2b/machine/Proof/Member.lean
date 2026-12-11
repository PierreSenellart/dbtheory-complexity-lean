import Proof.Check
import Proof.Repair

/-!
# Membership in coNP

For each bound `b`, the complement of `{i | IsYes b i}` has a polynomial-time verifier: a
certificate is either irrelevant (ill-formed input, too many examples, or an unsafe product), or
the index of a negative example together with a homomorphism from the expansion of the product of
the positive examples into it.
-/

open Turing.MultiTapeTM Problem Cslib.Complexity

namespace Proof

/-! ### Lengths of encodings -/

theorem length_encPair' {α β : Type} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool) (p : α × β) :
    (encPair e₁ e₂ p).length = 2 * (e₁ p.1).length + 1 + (e₂ p.2).length := by
  show (frame (e₁ p.1) ++ e₂ p.2).length = _
  rw [List.length_append, length_frame]

theorem len_le_encList_of_mem {α : Type} (e : α ↪ List Bool) {l : List α} {a : α} (h : a ∈ l) :
    (e a).length ≤ (encList e l).length := by
  rw [Spec.length_encList]
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun x => 2 * (e x).length + 1) h)
  omega

theorem length_le_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList e l).length := by
  rw [Spec.length_encList]
  have : ∀ x ∈ l.map (fun x => 2 * (e x).length + 1), 1 ≤ x := by
    intro x hx; simp only [List.mem_map] at hx; obtain ⟨y, -, rfl⟩ := hx; omega
  have := List.length_le_sum_of_one_le _ this
  simpa using this

theorem neg_len_le (r : RInst) : r.2.2.length ≤ (encRInst r).length := by
  have h1 := length_le_encList encREx r.2.2
  have h2 : (encRInst r).length = _ := length_encPair' Spec.encCQ (encPair (encList encREx) (encList encREx)) r
  have h3 := length_encPair' (encList encREx) (encList encREx) r.2
  omega

theorem negval_le (r : RInst) {ρ : REx} (hρ : ρ ∈ r.2.2) {a : Atom} (ha : a ∈ ρ.1) {v : ℕ}
    (hv : v ∈ a.args) : (encNat v).length ≤ (encRInst r).length := by
  have h1 := len_le_encList_of_mem encNat hv
  have h2 : (encList encNat a.args).length ≤ (Spec.encAtom a).length := by
    rw [Spec.length_encAtom]; omega
  have h3 := len_le_encList_of_mem Spec.encAtom ha
  have h4 : (encREx ρ).length = _ := length_encPair' (encList Spec.encAtom) (encList encNat) ρ
  have h5 := len_le_encList_of_mem encREx hρ
  have h6 : (encRInst r).length = _ := length_encPair' Spec.encCQ (encPair (encList encREx) (encList encREx)) r
  have h7 := length_encPair' (encList encREx) (encList encREx) r.2
  omega

/-! ### The verifier on instances -/

noncomputable def V (b : ℕ) (p : Instance × W) : Bool := check b (raw p.1, p.2)

theorem V_pt (b : ℕ) : ComputableInPolyTime (V b) (encPair Spec.enc encW) encBool := by
  have h : ComputableInPolyTime (fun p : Instance × W => (raw p.1, p.2)) (encPair Spec.enc encW)
      (encPair encRInst encW) := ComputableInPolyTime.of_eq fun p => by
    simp only [encPair, Function.Embedding.coeFn_mk, enc_eq]
  exact (check_pt b).comp h

def adomList (b : ℕ) (r : RInst) : List (List ℕ) := (prodFacts b r).flatMap (·.2)

theorem adomList_pt (b : ℕ) : ComputableInPolyTime (adomList b) encRInst (encList (encList encNat)) := by
  have := prodFacts_pt b
  unfold adomList; polytime

theorem safeB_iff (n : ℕ) (r : RInst) :
    safeB n r = true ↔ ∀ c ∈ piT n r, ∃ f ∈ prodFacts n r, c ∈ f.2 := by
  simp [safeB]

theorem check_iff (b : ℕ) (r : RInst) (w : W) : check b (r, w) = true ↔
    ¬ ((cook r).WellFormed ∧ r.2.1.length + r.2.2.length ≤ b) ∨
      ¬ (∀ c ∈ piT b r, ∃ f ∈ prodFacts b r, c ∈ f.2) ∨
      (w.1 < r.2.2.length ∧ GoodH (lookup w.2) (piT b r) (r.2.2.getD w.1 default) (prodFacts b r)) := by
  rw [← safeB_iff, ← wfB_iff, ← all_factOK_iff]
  simp only [check, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq,
    Bool.and_eq_false_iff, decide_eq_false_iff_not]
  constructor
  · rintro ((h | h) | h)
    · rcases h with h | h
      · left; intro hh; simp [hh.1] at h
      · left; intro hh; exact h hh.2
    · right; left; simp [h]
    · right; right; exact h
  · rintro (h | h | h)
    · left; left
      by_cases h1 : wfB r = true
      · right; intro h2; exact h ⟨h1, h2⟩
      · left; simpa using h1
    · left; right; simpa using h
    · right; exact h

theorem raw_numExamples (x : Instance) :
    (raw x).2.1.length + (raw x).2.2.length = x.numExamples := by
  rw [raw_pos_length, raw_neg_length]; rfl

theorem sound (b : ℕ) (x : Instance) (w : W) (hV : V b (x, w) = true) : x ∉ {i | IsYes b i} := by
  intro hyes
  obtain ⟨hwf, hnum, hfit⟩ := (isYes_iff b x).1 hyes
  rw [← cook_raw x] at hwf hfit
  have hn : (raw x).2.1.length ≤ b := by
    have := raw_numExamples x; unfold Instance.numExamples at this hnum; omega
  obtain ⟨hs, hng⟩ := (key b (raw x) hn hwf).1 hfit
  replace hV := (check_iff b (raw x) w).1 hV
  rcases hV with h | h | ⟨hj, hg⟩
  · exact h ⟨hwf, by rw [raw_numExamples]; exact hnum⟩
  · exact h hs
  · exact hng _ (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj) _ hg

theorem complete (b : ℕ) (P : Polynomial ℕ)
    (hP : ∀ r, (encList (encList encNat) (adomList b r)).length ≤ P.eval (encRInst r).length)
    (x : Instance) (hx : x ∉ {i | IsYes b i}) :
    ∃ w, V b (x, w) = true ∧
      (encW w).length ≤ (2 * Polynomial.X + 1 + P * (2 * Polynomial.X + 3)).eval (Spec.enc x).length := by
  set r := raw x with hr
  have hsmall : (encW (0, [])).length ≤
      (2 * Polynomial.X + 1 + P * (2 * Polynomial.X + 3)).eval (Spec.enc x).length := by
    simp [encW, length_encPair']
    omega
  replace hx : ¬ (x.WellFormed ∧ x.numExamples ≤ b ∧
      ∃ q', x.Candidate q' ∧ q'.Fits x.pos x.neg) := fun h => hx ((isYes_iff b x).2 h)
  by_cases hc : x.WellFormed ∧ x.numExamples ≤ b
  · have hfit : ¬ ∃ q', x.Candidate q' ∧ q'.Fits x.pos x.neg := fun h => hx ⟨hc.1, hc.2, h⟩
    have hwf := hc.1
    rw [← cook_raw x] at hwf hfit
    have hn : r.2.1.length ≤ b := by
      have := raw_numExamples x; rw [← hr] at this; unfold Instance.numExamples at this hc; omega
    rw [key b r hn hwf] at hfit
    by_cases hs : ∀ c ∈ piT b r, ∃ f ∈ prodFacts b r, c ∈ f.2
    · have : ∃ ρ ∈ r.2.2, ∃ h, GoodH h (piT b r) ρ (prodFacts b r) := by
        by_contra hcon
        push_neg at hcon
        exact hfit ⟨hs, fun ρ hρ h hg => hcon ρ hρ h hg⟩
      obtain ⟨ρ, hρ, h, hg⟩ := this
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hρ
      let hl := (adomList b r).map (fun c => (c, h c))
      have hA : ∀ f ∈ prodFacts b r, ∀ c ∈ f.2, c ∈ adomList b r := by
        intro f hf c hc
        simp only [adomList, List.mem_flatMap]
        exact ⟨f, hf, hc⟩
      refine ⟨(j, hl), ?_, ?_⟩
      · refine (check_iff b (raw x) _).2 ?_
        right; right
        refine ⟨hj, ?_⟩
        rw [List.getD_eq_getElem _ _ hj]
        exact goodH_congr (fun f hf c hc => (lookup_map _ h (hA f hf c hc)).symm) hg
      · -- size of the certificate
        set M := (Spec.enc x).length with hM
        have hMr : (encRInst r).length = M := by rw [hM, enc_eq]
        have hval : ∀ c ∈ adomList b r, (encNat (h c)).length ≤ M := by
          intro c hc
          simp only [adomList, List.mem_flatMap] at hc
          obtain ⟨f, hf, hcf⟩ := hc
          obtain ⟨a, ha, hva⟩ := goodH_value hg hf hcf
          rw [← hMr]
          exact negval_le r (List.getElem_mem hj) ha hva
        have hlen : (encList (encPair (encList encNat) encNat) hl).length ≤
            (encList (encList encNat) (adomList b r)).length * (2 * M + 3) := by
          rw [Spec.length_encList, Spec.length_encList, List.map_map, ← List.sum_map_mul_right]
          apply List.sum_le_sum
          intro c hc
          have := hval c hc
          simp only [Function.comp_apply, length_encPair']
          nlinarith
        have hjM : j ≤ M := by have := neg_len_le r; omega
        have := hP r
        rw [hMr] at this
        have hu : (encUnary j).length = j := List.length_replicate
        rw [length_encPair', hu]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_ofNat, Polynomial.eval_one]
        nlinarith
    · refine ⟨(0, []), ?_, hsmall⟩
      refine (check_iff b (raw x) _).2 ?_
      right; left; exact hs
  · refine ⟨(0, []), ?_, hsmall⟩
    refine (check_iff b (raw x) _).2 ?_
    rw [cook_raw, raw_numExamples]
    left; exact hc

theorem mem_coNP (b : Param) : {i | IsYes b i} ∈ coNP Spec.enc := by
  rw [Cslib.Complexity.mem_coNP]
  obtain ⟨P, hP⟩ := (adomList_pt (b : ℕ)).exists_polynomial_eval_length_le Polynomial.X
  simp only [Polynomial.eval_X] at hP
  have D : Decoder encW :=
    Decoder.pair Decoder.unary (Decoder.list (Decoder.pair (Decoder.list Decoder.nat) Decoder.nat))
  exact mem_NP_of_check D (V_pt b) (fun x w h => sound b x w h)
    (fun x hx => complete b P hP x hx)

end Proof
