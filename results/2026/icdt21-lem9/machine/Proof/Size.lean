import Proof.Witness
import Proof.Poly

open Turing.MultiTapeTM

namespace Proof
open Problem Spec

variable {q : Instance}

theorem le_encList_of_mem {α : Type} (e : α ↪ List Bool) {l : List α} {x : α} (hx : x ∈ l) :
    2 * (e x).length + 1 ≤ (encList e l).length := by
  rw [length_encList']
  exact List.le_sum_of_mem (List.mem_map_of_mem (f := fun a => 2 * (e a).length + 1) hx)

theorem encList_le {α : Type} (e : α ↪ List Bool) (K : ℕ) :
    ∀ l : List α, (∀ x ∈ l, (e x).length ≤ K) → (encList e l).length ≤ l.length * (2 * K + 1)
  | [], _ => by simp
  | x :: l, h => by
    have h1 := h x (by simp)
    have h2 := encList_le e K l (fun y hy => h y (by simp [hy]))
    rw [length_encList'] at h2 ⊢
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

theorem length_le_encList {α : Type} (e : α ↪ List Bool) :
    ∀ l : List α, l.length ≤ (encList e l).length
  | [] => by simp
  | x :: l => by
    have := length_le_encList e l
    rw [length_encList'] at this ⊢
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- Weight of a list of terms. -/
def tw (l : List Term) : ℕ := (l.map fun t => 2 * (encTerm t).length + 1).sum

theorem tw_append (l l' : List Term) : tw (l ++ l') = tw l + tw l' := by
  simp [tw]

theorem tw_flatMap {α : Type} (e : α ↪ List Bool) (g : α → List Term) :
    ∀ l : List α, (∀ x ∈ l, tw (g x) ≤ 2 * (e x).length + 1) →
      tw (l.flatMap g) ≤ (encList e l).length
  | [], _ => by simp [tw]
  | x :: l, h => by
    have h1 := h x (by simp)
    have h2 := tw_flatMap e g l (fun y hy => h y (by simp [hy]))
    rw [length_encList'] at h2 ⊢
    simp only [List.flatMap_cons, tw_append, List.map_cons, List.sum_cons]
    omega

theorem tw_args (a : Atom) : tw a.args ≤ 2 * (encAtom a).length + 1 := by
  rw [length_encAtom, length_encList']
  simp only [tw]
  omega

theorem tw_pair (e : Term × Term) : tw [e.1, e.2] ≤ 2 * (encTermPair e).length + 1 := by
  rw [length_encTermPair]
  simp only [tw, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

theorem tw_negConj (B : List Atom) :
    tw (B.flatMap Atom.args) ≤ 2 * (encList encAtom B).length + 1 := by
  have := tw_flatMap encAtom Atom.args B (fun a _ => tw_args a)
  omega

theorem tw_allTerms : tw (allTerms q) ≤ (enc q).length := by
  have h1 := tw_flatMap encAtom (fun a => a.args) q.posAtoms (fun a _ => tw_args a)
  have h2 := tw_flatMap encTermPair (fun e => [e.1, e.2]) q.eqs (fun e _ => tw_pair e)
  have h3 := tw_flatMap encTermPair (fun e => [e.1, e.2]) q.neqs (fun e _ => tw_pair e)
  have h4 := tw_flatMap (encList encAtom) (fun B => B.flatMap Atom.args) q.negConj
    (fun B _ => tw_negConj B)
  rw [length_enc]
  simp only [allTerms, posTerms, tw_append]
  omega

theorem encTerm_le {t : Term} (ht : t ∈ allTerms q) : (encTerm t).length ≤ (enc q).length := by
  have h := tw_allTerms (q := q)
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun t => 2 * (encTerm t).length + 1) ht)
  simp only [tw] at h
  omega

theorem tw_ge_length : ∀ l : List Term, l.length ≤ tw l
  | [] => by simp [tw]
  | t :: l => by
    have := tw_ge_length l
    simp only [tw, List.map_cons, List.sum_cons, List.length_cons] at this ⊢
    omega

theorem allTerms_length_le : (allTerms q).length ≤ (enc q).length :=
  (tw_ge_length _).trans tw_allTerms

theorem encAtom_le {a : Atom} (ha : a ∈ q.posAtoms) : (encAtom a).length ≤ (enc q).length := by
  have := le_encList_of_mem encAtom ha
  rw [length_enc]; omega

theorem negConj_le {B : List Atom} (hB : B ∈ q.negConj) :
    (encList encAtom B).length ≤ (enc q).length := by
  have := le_encList_of_mem (encList encAtom) hB
  rw [length_enc]; omega

theorem negConj_args_le {B : List Atom} (hB : B ∈ q.negConj) :
    (B.flatMap Atom.args).length ≤ (enc q).length := by
  have h1 := tw_ge_length (B.flatMap Atom.args)
  have h2 := tw_flatMap encAtom Atom.args B (fun a _ => tw_args a)
  have h3 := negConj_le hB
  omega

theorem one_le_enc : 1 ≤ (enc q).length := by
  rw [length_enc]; omega

theorem mem_allTerms_of_posTerms {t : Term} (ht : t ∈ posTerms q) : t ∈ allTerms q := by
  simp [allTerms, ht]

theorem mem_allTerms_of_negConj {B : List Atom} (hB : B ∈ q.negConj) {a : Atom} (ha : a ∈ B)
    {t : Term} (ht : t ∈ a.args) : t ∈ allTerms q := by
  simp only [allTerms, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨B, hB, a, ha, ht⟩

theorem pathOf_bound {s t : Term} (hs : s ∈ allTerms q) :
    (pathOf q s t).length ≤ (enc q).length ∧
      ∀ x ∈ pathOf q s t, (encTerm x).length ≤ (enc q).length := by
  have hsub : ∀ x ∈ pathOf q s t, x ∈ allTerms q := by
    intro x hx
    rcases pathOf_mem s t x hx with rfl | hx
    · exact hs
    · exact mem_allTerms_of_posTerms hx
  refine ⟨?_, fun x hx => encTerm_le (hsub x hx)⟩
  exact ((pathOf_nodup s t).subperm hsub).length_le.trans allTerms_length_le

/-- The size bound on witnesses. -/
theorem encW_le (n : ℕ) (w : W)
    (h1 : (encTerm w.1.1).length ≤ n) (h2 : (encTerm w.1.2).length ≤ n)
    (h3 : (encList encAtom w.2.1).length ≤ n)
    (h4 : w.2.2.1.length ≤ n) (h5 : ∀ x ∈ w.2.2.1, (encTerm x.1).length ≤ n ∧
      (encTerm x.2).length ≤ n)
    (h6 : w.2.2.2.1.length ≤ n) (h7 : ∀ p ∈ w.2.2.2.1, (encAtom p).length ≤ n)
    (h8 : w.2.2.2.2.length ≤ n)
    (h9 : ∀ P ∈ w.2.2.2.2, P.length ≤ n ∧ ∀ t ∈ P, (encTerm t).length ≤ n) :
    (encW w).length ≤ 100 * (n + 1) ^ 3 := by
  obtain ⟨⟨s, t⟩, B, G, ps, paths⟩ := w
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hG := encList_le (encPair encTerm encTerm) (3 * n + 1) G (fun x hx => by
    have := h5 x hx; simp only [length_encPair]; omega)
  have hps := encList_le encAtom n ps h7
  have hP : ∀ P ∈ paths, (encList encTerm P).length ≤ n * (2 * n + 1) := fun P hP =>
    (encList_le encTerm n P (h9 P hP).2).trans (Nat.mul_le_mul_right _ (h9 P hP).1)
  have hpaths := encList_le (encList encTerm) (n * (2 * n + 1)) paths hP
  simp only [encW, length_encPair]
  have e1 : G.length * (2 * (3 * n + 1) + 1) ≤ n * (2 * (3 * n + 1) + 1) :=
    Nat.mul_le_mul_right _ h4
  have e2 : ps.length * (2 * n + 1) ≤ n * (2 * n + 1) := Nat.mul_le_mul_right _ h6
  have e3 : paths.length * (2 * (n * (2 * n + 1)) + 1) ≤ n * (2 * (n * (2 * n + 1)) + 1) :=
    Nat.mul_le_mul_right _ h8
  nlinarith

end Proof
