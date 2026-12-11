import Proof.ChecksSpec

/-!
# Encoded sizes of the parts of an instance
-/

namespace Memb

open Turing.MultiTapeTM Problem

theorem length_le_encList_of_mem {α : Type} (e : α ↪ List Bool) {l : List α} {a : α}
    (ha : a ∈ l) : 2 * (e a).length + 1 ≤ (encList e l).length := by
  rw [length_encList]
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 ha with rfl | ha
    · omega
    · have := ih ha; omega

theorem length_le_encList' {α : Type} (e : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList e l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

section
variable (x : Instance)

theorem encCQ_le : (Spec.encCQ x.query).length ≤ (Spec.enc x).length := by
  rw [Spec.length_enc]; omega

theorem body_le : (encList Spec.encAtom x.query.body).length ≤ (Spec.enc x).length := by
  have := encCQ_le x; rw [Spec.length_encCQ] at this; omega

theorem answer_le : (encList encNat x.query.answer).length ≤ (Spec.enc x).length := by
  have := encCQ_le x; rw [Spec.length_encCQ] at this; omega

theorem pos_le : (encList Spec.encDataExample x.pos).length ≤ (Spec.enc x).length := by
  rw [Spec.length_enc]; omega

theorem neg_le : (encList Spec.encDataExample x.neg).length ≤ (Spec.enc x).length := by
  rw [Spec.length_enc]; omega

theorem bound_le : x.bound ≤ (Spec.enc x).length := by
  rw [Spec.length_enc]; omega

theorem ex_le {e : DataExample} (he : e ∈ x.pos ++ x.neg) :
    (Spec.encDataExample e).length ≤ (Spec.enc x).length := by
  rcases List.mem_append.1 he with he | he
  · have := length_le_encList_of_mem Spec.encDataExample he; have := pos_le x; omega
  · have := length_le_encList_of_mem Spec.encDataExample he; have := neg_le x; omega

/-- Every atom of the input (query or example) is encoded within the input. -/
theorem atom_le {f : Atom} (hf : f ∈ x.query.body ∨ ∃ e ∈ x.pos ++ x.neg, f ∈ e.facts) :
    (Spec.encAtom f).length ≤ (Spec.enc x).length := by
  rcases hf with hf | ⟨e, he, hf⟩
  · have := length_le_encList_of_mem Spec.encAtom hf; have := body_le x; omega
  · have := length_le_encList_of_mem Spec.encAtom hf
    have h2 := ex_le x he
    rw [Spec.length_encDataExample] at h2
    omega

theorem tuple_le {e : DataExample} (he : e ∈ x.pos ++ x.neg) :
    (encList encNat e.tuple).length ≤ (Spec.enc x).length := by
  have h2 := ex_le x he
  rw [Spec.length_encDataExample] at h2
  omega

end

theorem size_le_of_mem_atom {f : Atom} {u : ℕ} (hu : u ∈ f.2) : u.size ≤ (Spec.encAtom f).length := by
  have := length_le_encList_of_mem encNat hu
  rw [Spec.length_encAtom, ← Spec.length_encNat]
  omega

theorem size_sym_le (f : Atom) : f.1.size ≤ (Spec.encAtom f).length := by
  rw [Spec.length_encAtom]; omega

theorem arity_le (f : Atom) : f.2.length ≤ (Spec.encAtom f).length := by
  have := length_le_encList' encNat f.2
  rw [Spec.length_encAtom]; omega

end Memb
