import Proof.UpNorm
import Spec

/-!
# Encoding-length bounds
-/

namespace Up

open Problem Turing.MultiTapeTM Spec

lemma length_le_encList_of_mem' {α : Type} (e : α ↪ List Bool) {l : List α} {a : α} (h : a ∈ l) :
    (e a).length ≤ (encList e l).length := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

lemma length_le_encList' {α : Type} (e : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList e l).length := by
  induction l with
  | nil => simp
  | cons b l ih => simp only [encList_cons, List.length_append, length_frame, List.length_cons]; omega

lemma encList_le {α : Type} (e : α ↪ List Bool) {l : List α} {K B : ℕ} (hl : l.length ≤ K)
    (hb : ∀ a ∈ l, (e a).length ≤ B) : (encList e l).length ≤ K * (2 * B + 1) := by
  induction l generalizing K with
  | nil => simp
  | cons a l ih =>
    simp only [encList_cons, List.length_append, length_frame]
    simp only [List.length_cons] at hl
    have h1 := hb a List.mem_cons_self
    have h2 := ih (K := K - 1) (by omega) (fun b hb' => hb b (List.mem_cons_of_mem _ hb'))
    have : K * (2 * B + 1) = (K - 1) * (2 * B + 1) + (2 * B + 1) := by
      obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
      simp [Nat.add_mul]
    omega

/-- The encoding of a repetition-free sublist is no longer. -/
lemma encList_le_of_subset {α : Type} (e : α ↪ List Bool) {l l' : List α} (hl : l.Nodup)
    (h : l ⊆ l') : (encList e l).length ≤ (encList e l').length := by
  have hs : l.Subperm l' := List.subperm_of_subset hl h
  have key : ∀ m : List α, (encList e m).length = (m.map fun a => 2 * (e a).length + 1).sum := by
    intro m; induction m with
    | nil => simp
    | cons a m ih => simp [ih]
  rw [key, key]
  obtain ⟨l₂, hperm, hsub⟩ := hs
  rw [← (hperm.map (fun a => 2 * (e a).length + 1)).sum_eq]
  exact (hsub.map _).sum_le_sum (fun _ _ => Nat.zero_le _)

lemma length_encNat_le_self (m : ℕ) : (encNat m).length ≤ m := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
  exact Nat.lt_two_pow_self

lemma length_encNat_mono {a b : ℕ} (h : a ≤ b) : (encNat a).length ≤ (encNat b).length := by
  rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  exact Nat.size_le_size h

lemma length_encNat_add_le (M N : ℕ) : (encNat (M + N)).length ≤ (encNat M).length + N + 1 := by
  rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len, Nat.size_le]
  have h1 := Nat.lt_size_self M
  have h2 : N < 2 ^ N := Nat.lt_two_pow_self
  have h3 : 2 ^ M.size ≤ 2 ^ (M.size + N) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ N ≤ 2 ^ (M.size + N) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ]
  omega

lemma length_encAtom_le (f : Atom) {B : ℕ} (hr : (encNat f.rel).length ≤ B)
    (ha : ∀ v ∈ f.args, (encNat v).length ≤ B) (hl : f.args.length ≤ B) :
    (encAtom f).length ≤ 2 * B + 1 + B * (2 * B + 1) := by
  rw [length_encAtom, ← encNat_apply]
  have := encList_le encNat hl ha
  omega

/-! ### Atoms and numbers occurring in an instance -/

/-- All atoms occurring in an instance (including the example facts). -/
lemma length_le_enc_query_atom (x : Instance) {f : Atom} (hf : f ∈ x.query.body) :
    (encAtom f).length ≤ (enc x).length := by
  have h1 := length_le_encList_of_mem' encAtom hf
  have h2 := length_encCQ x.query
  have h3 := length_enc x
  omega

lemma length_le_enc_cand_atom (x : Instance) {f : Atom} (hf : f ∈ x.candidate.body) :
    (encAtom f).length ≤ (enc x).length := by
  have h1 := length_le_encList_of_mem' encAtom hf
  have h2 := length_encCQ x.candidate
  have h3 := length_enc x
  omega

lemma length_le_enc_example_atom (x : Instance) {e : DataExample} (he : e ∈ x.pos ++ x.neg)
    {f : Atom} (hf : f ∈ e.facts) : (encAtom f).length ≤ (enc x).length := by
  have h1 := length_le_encList_of_mem' encAtom hf
  have h2 := length_encDataExample e
  have h3 := length_enc x
  rcases List.mem_append.1 he with he | he
  · have := length_le_encList_of_mem' encDataExample he; omega
  · have := length_le_encList_of_mem' encDataExample he; omega

lemma length_le_enc_query_head (x : Instance) :
    (encList encNat x.query.head).length ≤ (enc x).length := by
  have h2 := length_encCQ x.query
  have h3 := length_enc x
  omega

lemma length_le_enc_cand_head (x : Instance) :
    (encList encNat x.candidate.head).length ≤ (enc x).length := by
  have h2 := length_encCQ x.candidate
  have h3 := length_enc x
  omega

lemma length_le_enc_cand_body (x : Instance) :
    (encList encAtom x.candidate.body).length ≤ (enc x).length := by
  have h2 := length_encCQ x.candidate
  have h3 := length_enc x
  omega

lemma length_le_enc_query_body (x : Instance) :
    (encList encAtom x.query.body).length ≤ (enc x).length := by
  have h2 := length_encCQ x.query
  have h3 := length_enc x
  omega

lemma atom_parts_le {f : Atom} : (encNat f.rel).length ≤ (encAtom f).length ∧
    f.args.length ≤ (encAtom f).length ∧ ∀ v ∈ f.args, (encNat v).length ≤ (encAtom f).length := by
  rw [length_encAtom, ← encNat_apply]
  have h1 := length_le_encList' encNat f.args
  refine ⟨by omega, by omega, fun v hv => ?_⟩
  have := length_le_encList_of_mem' encNat hv
  omega

/-- Relation symbols of the schema have short names and small arities. -/
lemma schema_bound (x : Instance) {f : Atom} (hf : f.sig ∈ schema x.query x.pos x.neg) :
    (encNat f.rel).length ≤ (enc x).length ∧ f.args.length ≤ (enc x).length := by
  simp only [schema, List.mem_append, List.mem_map, List.mem_flatMap] at hf
  obtain ⟨g, hgx, hg⟩ : ∃ g, (encAtom g).length ≤ (enc x).length ∧ g.sig = f.sig := by
    rcases hf with ⟨g, hg, e⟩ | ⟨e', he', g, hg, e⟩
    · exact ⟨g, length_le_enc_query_atom x hg, e⟩
    · exact ⟨g, length_le_enc_example_atom x (List.mem_append.2 he') hg, e⟩
  simp only [Atom.sig, Prod.mk.injEq] at hg
  obtain ⟨h1, h2, -⟩ := atom_parts_le (f := g)
  rw [hg.1] at h1; rw [hg.2] at h2
  exact ⟨by omega, by omega⟩

end Up
