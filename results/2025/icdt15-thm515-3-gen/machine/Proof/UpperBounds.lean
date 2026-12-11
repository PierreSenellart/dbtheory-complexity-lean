import Proof.UpperChar
import Proof.UpperTools

set_option linter.unusedSimpArgs false

/-!
# Encoding-length bounds
-/

namespace Upper

open Problem Turing.MultiTapeTM

theorem len_encNat (n : ℕ) : (encNat n).length = Nat.size n := by
  simp [Nat.size_eq_bits_len]

theorem elem_le_encList {γ : Type} (e : γ ↪ List Bool) {l : List γ} {a : γ} (h : a ∈ l) :
    (e a).length ≤ (encList e l).length := by
  rw [length_encList]
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a => 2 * (e a).length + 1) h)
  omega

theorem length_le_encList {γ : Type} (e : γ ↪ List Bool) (l : List γ) :
    l.length ≤ (encList e l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

theorem encList_le_of_forall {γ : Type} (e : γ ↪ List Bool) (l : List γ) (c : ℕ)
    (h : ∀ a ∈ l, (e a).length ≤ c) : (encList e l).length ≤ l.length * (2 * c + 1) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    nlinarith

theorem encList_mono_sublist {γ : Type} (e : γ ↪ List Bool) {l l' : List γ} (h : l.Sublist l') :
    (encList e l).length ≤ (encList e l').length := by
  rw [length_encList, length_encList]
  exact (h.map _).sum_le_sum (fun _ _ => Nat.zero_le _)

/-! ## Atoms -/

theorem len_encAtom (α : Atom) :
    (Spec.encAtom α).length = 2 * Nat.size α.1 + 1 + (encList encNat α.2).length := by
  simp [Spec.encAtom, length_encPair, Nat.size_eq_bits_len]

theorem size_fst_le_encAtom (α : Atom) : Nat.size α.1 ≤ (Spec.encAtom α).length := by
  rw [len_encAtom]; omega

theorem size_arg_le_encAtom {α : Atom} {v : ℕ} (h : v ∈ α.2) :
    Nat.size v ≤ (Spec.encAtom α).length := by
  rw [len_encAtom, ← len_encNat]
  have := elem_le_encList encNat h
  omega

theorem arity_le_encAtom (α : Atom) : α.2.length ≤ (Spec.encAtom α).length := by
  rw [len_encAtom]
  have := length_le_encList encNat α.2
  omega

theorem encAtom_le (α : Atom) (s : ℕ) (h1 : Nat.size α.1 ≤ s) (h2 : ∀ v ∈ α.2, Nat.size v ≤ s) :
    (Spec.encAtom α).length ≤ (α.2.length + 1) * (2 * s + 1) := by
  rw [len_encAtom]
  have := encList_le_of_forall encNat α.2 s (fun v hv => by rw [len_encNat]; exact h2 v hv)
  nlinarith

/-- Variables of a list of atoms are bounded by its encoding. -/
theorem size_var_le {C : List Atom} {v : ℕ} (h : v ∈ vars C) :
    Nat.size v ≤ (encList Spec.encAtom C).length := by
  obtain ⟨α, hα, hv⟩ := mem_vars.mp h
  exact (size_arg_le_encAtom hv).trans (elem_le_encList _ hα)

theorem length_vars_le (C : List Atom) : (vars C).length ≤ (encList Spec.encAtom C).length := by
  induction C with
  | nil => simp [vars]
  | cons α C ih =>
    simp only [vars, List.flatMap_cons, List.length_append] at ih ⊢
    rw [encList_cons, List.length_append, length_frame]
    have := arity_le_encAtom α
    omega

theorem size_le_encListNat {l : List ℕ} {v : ℕ} (h : v ∈ l) :
    Nat.size v ≤ (encList encNat l).length := by
  rw [← len_encNat]; exact elem_le_encList _ h

/-! ## CQs and instances -/

theorem len_encCQ (q : CQ) :
    (Spec.encCQ q).length =
      2 * (encList encNat q.answer).length + 1 + (encList Spec.encAtom q.body).length := by
  simp [Spec.encCQ_apply, Spec.encCQFields, length_encPair]

theorem len_encExample (e : DataExample) :
    (Spec.encExample e).length =
      2 * (encList Spec.encAtom e.facts).length + 1 + (encList encNat e.tuple).length := by
  simp [Spec.encExample_apply, Spec.encExampleFields, length_encPair]

theorem len_enc (x : Instance) :
    (Spec.enc x).length = 2 * (Spec.encCQ x.query).length + 1 +
      (2 * (encList Spec.encExample x.pos).length + 1 +
        (2 * (encList Spec.encExample x.neg).length + 1 + (Spec.encCQ x.candidate).length)) := by
  simp [Spec.enc, Spec.encInstance_apply, Spec.encInstanceFields, length_encPair]

theorem query_le_enc (x : Instance) : (Spec.encCQ x.query).length ≤ (Spec.enc x).length := by
  rw [len_enc]; omega

theorem cand_le_enc (x : Instance) : (Spec.encCQ x.candidate).length ≤ (Spec.enc x).length := by
  rw [len_enc]; omega

theorem body_le_encCQ (q : CQ) : (encList Spec.encAtom q.body).length ≤ (Spec.encCQ q).length := by
  rw [len_encCQ]; omega

theorem answer_le_encCQ (q : CQ) : (encList encNat q.answer).length ≤ (Spec.encCQ q).length := by
  rw [len_encCQ]; omega

/-- Every atom of the annotated CQ is bounded by the encoding of the instance. -/
theorem annotated_le_enc {x : Instance} {α : Atom} (h : α ∈ annotatedAtoms x) :
    (Spec.encAtom α).length ≤ (Spec.enc x).length := by
  simp only [annotatedAtoms, List.mem_append, List.mem_flatten, List.mem_map] at h
  rw [len_enc]
  rcases h with (h | ⟨l, ⟨e, he, rfl⟩, hα⟩) | ⟨l, ⟨e, he, rfl⟩, hα⟩
  · have := elem_le_encList Spec.encAtom h
    have := body_le_encCQ x.query
    omega
  · have h1 := elem_le_encList Spec.encAtom hα
    have h2 := elem_le_encList Spec.encExample he
    have h3 := len_encExample e
    omega
  · have h1 := elem_le_encList Spec.encAtom hα
    have h2 := elem_le_encList Spec.encExample he
    have h3 := len_encExample e
    omega

theorem schema_le_enc {x : Instance} {s : ℕ × ℕ} (h : s ∈ schema x) :
    Nat.size s.1 ≤ (Spec.enc x).length ∧ s.2 ≤ (Spec.enc x).length := by
  simp only [schema, List.mem_map] at h
  obtain ⟨α, hα, rfl⟩ := h
  have := annotated_le_enc hα
  exact ⟨(size_fst_le_encAtom α).trans this, (arity_le_encAtom α).trans this⟩

/-- Numbers occurring in the query. -/
def qvars (x : Instance) : List ℕ := vars x.query.body ++ x.query.answer

theorem size_qvars_le {x : Instance} {v : ℕ} (h : v ∈ qvars x) :
    Nat.size v ≤ (Spec.enc x).length := by
  rcases List.mem_append.mp h with h | h
  · exact (size_var_le h).trans ((body_le_encCQ _).trans (query_le_enc x))
  · exact (size_le_encListNat h).trans ((answer_le_encCQ _).trans (query_le_enc x))

theorem length_qvars_le (x : Instance) : (qvars x).length ≤ 2 * (Spec.enc x).length := by
  simp only [qvars, List.length_append]
  have h1 := (length_vars_le x.query.body).trans ((body_le_encCQ _).trans (query_le_enc x))
  have h2 := (length_le_encList encNat x.query.answer).trans
    ((answer_le_encCQ _).trans (query_le_enc x))
  omega

theorem size_add_le (m K : ℕ) : Nat.size (m + K) ≤ Nat.size m + K := by
  apply Nat.size_le.mpr
  have h1 := Nat.lt_size_self m
  have h2 : K + 1 ≤ 2 ^ K := Nat.lt_two_pow_self
  have h3 : 1 ≤ 2 ^ m.size := Nat.one_le_two_pow
  rw [pow_add]
  nlinarith

end Upper
