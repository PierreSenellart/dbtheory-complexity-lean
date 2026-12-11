import Proof.Member
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder

/-!
# `MA^PJ_bound ∈ NP` for every schema
-/

open Turing.MultiTapeTM Cslib.Complexity Problem

namespace MAProof

theorem encList_le_mul {α : Type} (e : α ↪ List Bool) (l : List α) (B : ℕ)
    (h : ∀ a ∈ l, 2 * (e a).length + 1 ≤ B) : (encList e l).length ≤ l.length * B := by
  rw [length_encList]
  have := List.sum_le_length_nsmul (l.map fun a => 2 * (e a).length + 1) B (by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    exact h a ha)
  simpa using this

theorem enc_parts (x : Instance) :
    (Spec.encQuery x.query).length ≤ (Spec.enc x).length ∧
    (encList Spec.encFact x.db).length ≤ (Spec.enc x).length ∧
    (encList encNat x.tuple).length ≤ (Spec.enc x).length := by
  simp only [Spec.enc, Spec.encInstance_apply, Spec.encInstanceFields, length_encPair]
  omega

theorem query_parts (q : Query) :
    (encList encNat q.head).length ≤ (Spec.encQuery q).length ∧
    (encList Spec.encFact q.body).length ≤ (Spec.encQuery q).length ∧
    (encList encNat q.head).length + (encList Spec.encFact q.body).length ≤
      (Spec.encQuery q).length := by
  simp only [Spec.encQuery_apply, Spec.encQueryFields, length_encPair]
  omega

theorem fact_part (f : Fact) : (encList encNat f.2).length ≤ (Spec.encFact f).length := by
  simp only [Spec.encFact, length_encPair]
  omega

theorem encNat_vars_le (x : Instance) {v : ℕ} (hv : v ∈ vars x) :
    (encNat v).length ≤ (Spec.enc x).length := by
  have h1 := (enc_parts x).1
  have h2 := query_parts x.query
  rcases List.mem_append.1 hv with hv | hv
  · exact (length_le_encList_of_mem encNat hv).trans (h2.1.trans h1)
  · obtain ⟨α, hα, hv⟩ := List.mem_flatMap.1 hv
    exact (length_le_encList_of_mem encNat hv).trans ((fact_part α).trans
      ((length_le_encList_of_mem Spec.encFact hα).trans (h2.2.1.trans h1)))

theorem encNat_consts_le (x : Instance) {c : ℕ} (hc : c ∈ consts x) :
    (encNat c).length ≤ (Spec.enc x).length := by
  have h1 := enc_parts x
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨f, hf, hc⟩ := List.mem_flatMap.1 hc
    exact (length_le_encList_of_mem encNat hc).trans ((fact_part f).trans
      ((length_le_encList_of_mem Spec.encFact hf).trans h1.2.1))
  · exact (length_le_encList_of_mem encNat hc).trans h1.2.2

theorem length_vars_le (x : Instance) : (vars x).length ≤ (Spec.enc x).length := by
  have h1 := (enc_parts x).1
  have h2 := query_parts x.query
  have hh := length_le_encList encNat x.query.head
  have hb : (x.query.body.flatMap (·.2)).length ≤ (encList Spec.encFact x.query.body).length := by
    rw [List.length_flatMap]
    refine le_trans ?_ (sum_length_le_length_encList Spec.encFact _)
    exact List.sum_le_sum fun α _ =>
      (length_le_encList encNat α.2).trans (fact_part α)
  simp only [vars, List.length_append]
  omega

theorem witness_length_le (x : Instance) (g : ℕ → ℕ) (hg : ∀ v, g v = 0 ∨ g v ∈ consts x) :
    (encList (encPair encNat encNat) (witnessOf x g)).length ≤
      (6 * Polynomial.X ^ 2 + 3 * Polynomial.X : Polynomial ℕ).eval (Spec.enc x).length := by
  set N := (Spec.enc x).length
  have hB : ∀ p ∈ witnessOf x g, 2 * (encPair encNat encNat p).length + 1 ≤ 6 * N + 3 := by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp
    have h1 := encNat_vars_le x hv
    have h2 : (encNat (g v)).length ≤ N := by
      rcases hg v with h | h
      · rw [h]; simp [encNat_apply]
      · exact encNat_consts_le x h
    simp only [length_encPair]
    omega
  have hlen : (witnessOf x g).length ≤ N := by
    simpa [witnessOf] using length_vars_le x
  refine (encList_le_mul _ _ _ hB).trans ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_ofNat]
  nlinarith

theorem mem_NP (Sig : Param) : {i | IsYes Sig i} ∈ NP Spec.enc :=
  mem_NP_of_check (p := 6 * Polynomial.X ^ 2 + 3 * Polynomial.X)
    ((Decoder.nat.pair Decoder.nat).list) (check_poly Sig.arities)
    (fun x w h => check_sound Sig x w h)
    (fun x hx => by
      obtain ⟨g, hg, hcheck⟩ := check_witnessOf Sig x hx
      exact ⟨witnessOf x g, hcheck, witness_length_le x g hg⟩)

end MAProof
