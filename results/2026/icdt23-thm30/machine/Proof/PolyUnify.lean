import Proof.Prims

/-!
# Polynomial time of the unification and the unfoldings
-/

open Turing.MultiTapeTM

namespace Problem

local notation "ET" => Spec.encTerm
local notation "EA" => Spec.encAtom

theorem length_le_encList {α : Type} (e : α ↪ List Bool) {l : List α} {a : α} (ha : a ∈ l) :
    (e a).length ≤ (encList e l).length := by
  rw [Spec.length_encList]
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a => 2 * (e a).length + 1) ha)
  omega

theorem length_encList_le_mul {α : Type} (e : α ↪ List Bool) (l : List α) (M : ℕ)
    (h : ∀ a ∈ l, (e a).length ≤ M) : (encList e l).length ≤ l.length * (2 * M + 1) := by
  rw [Spec.length_encList]
  have := List.sum_le_length_nsmul (l.map fun a => 2 * (e a).length + 1) (2 * M + 1) (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    have := h a ha
    omega)
  simpa using this

theorem pt_sub1 : ComputableInPolyTime (fun p : (Term × Term) × Term => sub1 p.1.1 p.1.2 p.2)
    (encPair (encPair ET ET) ET) ET := by
  unfold sub1
  fun_prop

theorem pt_img : ComputableInPolyTime (fun p : (List Term × List Term) × Term => img p.1.1 p.1.2 p.2)
    (encPair (encPair (encList ET) (encList ET)) ET) ET := by
  unfold img
  fun_prop

@[fun_prop] theorem pt_img' {γ : Type} {encIn : γ ↪ List Bool} {T st : γ → List Term} {u : γ → Term}
    (hT : ComputableInPolyTime T encIn (encList ET))
    (hst : ComputableInPolyTime st encIn (encList ET))
    (hu : ComputableInPolyTime u encIn ET) :
    ComputableInPolyTime (fun x => img (T x) (st x) (u x)) encIn ET :=
  pt_img.comp ((hT.prod hst).prod hu)

@[fun_prop] theorem pt_sub1' {γ : Type} {encIn : γ ↪ List Bool} {v r u : γ → Term}
    (hv : ComputableInPolyTime v encIn ET) (hr : ComputableInPolyTime r encIn ET)
    (hu : ComputableInPolyTime u encIn ET) :
    ComputableInPolyTime (fun x => sub1 (v x) (r x) (u x)) encIn ET :=
  pt_sub1.comp ((hv.prod hr).prod hu)

theorem pt_ustep : ComputableInPolyTime
    (fun p : (List Term × (Bool × List Term)) × (Term × Term) => ustep p.1.1 p.1.2 p.2)
    (encPair (encPair (encList ET) (encPair encBool (encList ET))) (encPair ET ET))
    (encPair encBool (encList ET)) := by
  unfold ustep
  fun_prop

theorem img_mem_or (T₀ st : List Term) (u : Term) : img T₀ st u ∈ st ∨ img T₀ st u = u := by
  unfold img
  cases h : (T₀.zip st).find? (fun p => decide (p.1 = u)) with
  | none => right; rfl
  | some p =>
    left
    have := List.mem_of_find?_eq_some h
    exact (List.of_mem_zip this).2

theorem ustep_inv (T₀ : List Term) (S : Term → Prop) (st : Bool × List Term) (e : Term × Term)
    (hst : ∀ t ∈ st.2, S t) (he1 : S e.1) (he2 : S e.2) :
    (ustep T₀ st e).2.length = st.2.length ∧ ∀ t ∈ (ustep T₀ st e).2, S t := by
  have himg : ∀ u, S u → S (img T₀ st.2 u) := by
    intro u hu
    rcases img_mem_or T₀ st.2 u with h | h
    · exact hst _ h
    · rw [h]; exact hu
  have hsub : ∀ v r, S r → ∀ t ∈ st.2.map (sub1 v r), S t := by
    intro v r hr t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    unfold sub1
    split_ifs
    · exact hr
    · exact hst u hu
  unfold ustep
  split_ifs
  · exact ⟨rfl, hst⟩
  · exact ⟨by simp, hsub _ _ (himg _ he2)⟩
  · exact ⟨by simp, hsub _ _ (himg _ he1)⟩
  · exact ⟨rfl, hst⟩
  · exact ⟨rfl, hst⟩

theorem pt_unifyL : ComputableInPolyTime (fun x : List Term × List (Term × Term) => unifyL x.1 x.2)
    (encPair (encList ET) (encList (encPair ET ET))) (encPair encBool (encList ET)) := by
  let encIn := encPair (encList ET) (encList (encPair ET ET))
  have h := ComputableInPolyTime.foldlWith_spec (encIn := encIn) (encA := encPair ET ET)
    (encL := encList (encPair ET ET)) (encB := encPair encBool (encList ET))
    (encP := encList ET) (par := fun x => x.1) (list := fun x => x.2)
    (init := fun x => (true, x.1)) (step := ustep) (by fun_prop) (by fun_prop) (by fun_prop)
    pt_ustep
    (fun x _ st => st.2.length = x.1.length ∧
      ∀ t ∈ st.2, (ET t).length ≤ (encIn x).length)
    (fun x => ⟨rfl, fun t ht => ?_⟩)
    (fun x consumed st e hpre hinv => ?_)
    (size := fun x => 3 + x.1.length * (2 * (encIn x).length + 1)) ?_
    (fun x consumed st _ hinv => ?_)
  · simpa [unifyL] using h.1
  · -- base
    calc (ET t).length ≤ (encList ET x.1).length := length_le_encList _ ht
      _ ≤ (encIn x).length := by simp [encIn, length_encPair]; omega
  · -- preservation
    have he : e ∈ x.2 := hpre.subset (by simp)
    have hbound : (encPair ET ET e).length ≤ (encIn x).length :=
      (length_le_encList _ he).trans (by simp [encIn, length_encPair])
    have h1 : (ET e.1).length ≤ (encIn x).length := by
      simp [length_encPair] at hbound; omega
    have h2 : (ET e.2).length ≤ (encIn x).length := by
      simp [length_encPair] at hbound; omega
    obtain ⟨hl, hS⟩ := ustep_inv x.1 (fun t => (ET t).length ≤ (encIn x).length) st e
      hinv.2 h1 h2
    exact ⟨hl.trans hinv.1, hS⟩
  · refine PolyBounded.of_forall_le 3 2 fun x => ?_
    have hl : x.1.length ≤ (encIn x).length :=
      (length_le_length_encList ET x.1).trans (by simp [encIn, length_encPair]; omega)
    nlinarith
  · have := length_encList_le_mul ET st.2 _ hinv.2
    rw [hinv.1] at this
    have hb : (encBool st.1).length = 1 := rfl
    rw [length_encPair, hb]
    omega

end Problem
