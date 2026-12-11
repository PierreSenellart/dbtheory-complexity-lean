import Proof.Sizes

/-!
# The width of the states of the search
-/

open Turing.MultiTapeTM Problem

namespace Proof.Search

variable (w : List ℕ)

/-- The size of the encoded word. -/
def cw : ℕ := (encList encNat w).length

/-- A bound on goals. -/
def Gb (n : ℕ) : ℕ := 2 * n + 1 + n * (2 * cw w + 1)

/-- The bound on the stack height. -/
def Nmax (n : ℕ) : ℕ := n * (n + 1) + 1

/-- An auxiliary bound. -/
def SzAux (n : ℕ) : ℕ := Nmax n * (2 * Gb w n + 1) + n * (2 * (2 * n + 1 + cw w) + 1)

/-- A bound on states. -/
def Sz (n : ℕ) : ℕ := 2 * SzAux w n + 3 * n + 3

/-- The width of the vertices. -/
def Wb (n : ℕ) : ℕ := 2 * Sz w n + 1

/-- Goals of bounded size. -/
def GoodGoal (n : ℕ) (g : Goal) : Prop :=
  g.1.bits.length ≤ n ∧ g.2.length ≤ n ∧ ∀ v ∈ g.2, v <:+: w

/-- Substitutions of bounded size. -/
def GoodA (n : ℕ) (A : List (ℕ × List ℕ)) : Prop :=
  A.length ≤ n ∧ ∀ p ∈ A, p.1.bits.length ≤ n ∧ p.2 <:+: w

/-- States of bounded size. -/
def GoodSt (n : ℕ) (s : St) : Prop :=
  (∀ g ∈ s.1, GoodGoal w n g) ∧ s.1.length ≤ Nmax n ∧ GoodA w n s.2.1 ∧ s.2.2.1 ≤ n ∧
    s.2.2.2 ≤ n

variable {w}

theorem infix_enc_le {v : List ℕ} (h : v <:+: w) : (encList encNat v).length ≤ cw w :=
  length_encList_sublist _ h.sublist

theorem goal_size {n : ℕ} {g : Goal} (h : GoodGoal w n g) : (encGoal g).length ≤ Gb w n := by
  obtain ⟨h1, h2, h3⟩ := h
  have := length_encList_le (encList encNat) g.2 (b := cw w) fun v hv => infix_enc_le (h3 v hv)
  have h4 := Nat.mul_le_mul_right (2 * cw w + 1) h2
  simp only [length_encPair, encNat_apply, Gb]
  omega

theorem st_size {n : ℕ} {s : St} (h : GoodSt w n s) : (encSt s).length ≤ Sz w n := by
  obtain ⟨h1, h2, ⟨h3, h4⟩, h5, h6⟩ := h
  have hs := length_encList_le encGoal s.1 (b := Gb w n) fun g hg => goal_size (h1 g hg)
  have hA := length_encList_le (encPair encNat (encList encNat)) s.2.1 (b := 2 * n + 1 + cw w)
    fun p hp => by
      have := infix_enc_le (h4 p hp).2
      have := (h4 p hp).1
      simp only [length_encPair, encNat_apply]; omega
  have e1 := Nat.mul_le_mul_right (2 * Gb w n + 1) h2
  have e2 := Nat.mul_le_mul_right (2 * (2 * n + 1 + cw w) + 1) h3
  simp only [length_encPair, encUnary_apply, List.length_replicate, Sz, SzAux]
  omega

theorem st_width {n : ℕ} {s : St} (h : GoodSt w n s) : 2 * (encSt s).length + 1 ≤ Wb w n := by
  have := st_size h
  unfold Wb; omega

theorem goodSt_final (n : ℕ) : GoodSt w n finalSt := by
  refine ⟨by simp [finalSt], by simp [finalSt], ⟨by simp [finalSt], by simp [finalSt]⟩, ?_, ?_⟩ <;>
    simp [finalSt]

theorem goodSt_init (P : Program) : GoodSt w (Spec.enc P).length (initSt P) := by
  refine ⟨?_, by simp [initSt, Nmax], ⟨by simp [initSt], by simp [initSt]⟩, ?_, ?_⟩
  · simp only [initSt, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact ⟨ans_bits_le P, by simp, by simp⟩
  all_goals simp [initSt]

theorem Gb_pt : ComputableInPolyTime (Gb w) encUnary encUnary := by
  unfold Gb; polytime

theorem Nmax_pt : ComputableInPolyTime Nmax encUnary encUnary := by
  unfold Nmax; polytime

theorem Sz_pt : ComputableInPolyTime (Sz w) encUnary encUnary := by
  have h1 := Gb_pt (w := w)
  have h2 := Nmax_pt
  have h3 : ComputableInPolyTime (fun n => Nmax n * (2 * Gb w n + 1)) encUnary encUnary := by
    polytime
  have h4 : ComputableInPolyTime (fun n : ℕ => n * (2 * (2 * n + 1 + cw w) + 1)) encUnary
      encUnary := by
    polytime
  have h5 : ComputableInPolyTime (SzAux w) encUnary encUnary := by
    unfold SzAux; polytime
  unfold Sz
  polytime

theorem Wb_pt : ComputableInPolyTime (fun P : Program => Wb w (Spec.enc P).length) Spec.enc
    encUnary := by
  have := ComputableInPolyTime.encoding_length Spec.enc
  have h : ComputableInPolyTime (Wb w) encUnary encUnary := by
    have := Sz_pt (w := w)
    unfold Wb; polytime
  exact h.comp this

end Proof.Search
