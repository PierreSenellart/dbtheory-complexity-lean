import Proof.UpPoly

/-!
# Upper bound, part 8: sizes of certificates
-/

namespace Problem.Up

open Turing.MultiTapeTM

/-! ### Generic bounds on encoded lengths -/

lemma encList_le {α : Type} (e : α ↪ List Bool) (l : List α) (B : ℕ)
    (h : ∀ a ∈ l, (e a).length ≤ B) : (encList e l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    nlinarith

lemma encNat_len (n : ℕ) : (encNat n).length = n.size := Spec.encNat_length n

lemma encNatList_le (l : List ℕ) (L : ℕ) (h : ∀ v ∈ l, v.size ≤ L) :
    (encList encNat l).length ≤ l.length * (2 * L + 1) :=
  encList_le encNat l L fun v hv => by rw [encNat_len]; exact h v hv

lemma encMap_le {K V : List ℕ} {m : Map} (hm : Small K V m) (L : ℕ)
    (hK : ∀ v ∈ K, v.size ≤ L) (hV : ∀ v ∈ V, v.size ≤ L) :
    (encMap m).length ≤ K.length * (6 * L + 3) := by
  have := encList_le (encPair encNat encNat) m (3 * L + 1) fun pr hpr => by
    rw [length_encPair, encNat_len, encNat_len]
    have := hK _ (hm.1 pr hpr).1
    have := hV _ (hm.1 pr hpr).2
    omega
  calc (encMap m).length ≤ m.length * (2 * (3 * L + 1) + 1) := this
    _ ≤ K.length * (6 * L + 3) := by
      have := hm.2
      nlinarith

lemma encRA_le (a : RA) (L A : ℕ) (h1 : a.1.size ≤ L) (h2 : a.2.length ≤ A)
    (h3 : ∀ v ∈ a.2, v.size ≤ L) : (encRA a).length ≤ 2 * L + 1 + A * (2 * L + 1) := by
  rw [length_encPair, encNat_len]
  have := encNatList_le a.2 L h3
  have : a.2.length * (2 * L + 1) ≤ A * (2 * L + 1) := Nat.mul_le_mul_right _ h2
  omega

/-! ### Reverse bounds: numbers of a certificate are bounded by its length -/

lemma adomR_le_enc (F : List RA) :
    (∀ v ∈ adomR F, v.size ≤ (encList encRA F).length) ∧
      (adomR F).length ≤ (encList encRA F).length := by
  induction F with
  | nil => simp [adomR]
  | cons a F ih =>
    have hl := length_encList encNat a.2
    have hs : ∀ v ∈ a.2, v.size ≤ (encList encNat a.2).length := fun v hv => by
      rw [hl]
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun b => 2 * (encNat b).length + 1) hv)
      rw [encNat_len] at this
      omega
    have hlen : a.2.length ≤ (encList encNat a.2).length := by
      rw [hl]
      have : ∀ l : List ℕ, l.length ≤ (l.map fun b => 2 * (encNat b).length + 1).sum := by
        intro l; induction l with
        | nil => simp
        | cons b l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
      exact this a.2
    simp only [adomR, List.flatMap_cons, encList_cons, List.length_append, length_frame,
      length_encPair] at ih ⊢
    refine ⟨fun v hv => ?_, by omega⟩
    rcases List.mem_append.1 hv with hv | hv
    · have := hs v hv; omega
    · have := ih.1 v hv; omega

/-! ### Sizes of the instance -/

lemma size_le_enc (x : Instance) : Problem.size x ≤ (Spec.enc x).length + 1 := by
  rw [Spec.enc_length]
  have h1 := Spec.encCQ_lower x.query
  have h2 := Spec.sum_le_encList_length Spec.encEx Problem.exampleSize Spec.encEx_lower x.pos
  have h3 := Spec.sum_le_encList_length Spec.encEx Problem.exampleSize Spec.encEx_lower x.neg
  have h4 := Spec.encCQ_lower x.candidate
  unfold Problem.size
  omega

variable {r : RawInst}

lemma length_exs_le (l : List RawEx) : l.length ≤ ((l.map exOf).map exampleSize).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have : 1 ≤ exampleSize (exOf e) := by unfold exampleSize; omega
    omega

lemma length_posR_le : (posR r).length ≤ sz r := by
  have := length_exs_le (posR r); rw [size_eq]; omega

lemma length_negR_le : (negR r).length ≤ sz r := by
  have := length_exs_le (negR r); rw [size_eq]; omega

lemma length_le_numsF (F : List RA) : F.length ≤ (numsF F).length := by
  induction F with
  | nil => simp [numsF]
  | cons a F ih => simp [numsF] at ih ⊢; omega

lemma args_le_numsF {F : List RA} {a : RA} (h : a ∈ F) : a.2.length ≤ (numsF F).length := by
  induction F with
  | nil => simp at h
  | cons b F ih =>
    simp only [numsF, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

lemma adomR_le_numsF (F : List RA) : (adomR F).length ≤ (numsF F).length := by
  induction F with
  | nil => simp [adomR, numsF]
  | cons a F ih =>
    simp only [adomR, numsF, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega

lemma allNums_len_parts :
    (qh r).length + (numsF (qb r)).length + (ch r).length + (numsF (cb r)).length ≤ sz r := by
  have := allNums_bound (r := r)
  simp only [allNums, List.length_append] at this
  omega

lemma num_size {v : ℕ} (h : v ∈ allNums r) : v.size ≤ sz r :=
  size_le_of_bitLen_le (allNums_bound.1 v h)

lemma size_lt_add {u a b : ℕ} (h : u < 2 ^ a + b) : u.size ≤ a + b := by
  rw [Nat.size_le]
  calc u < 2 ^ a + b := h
    _ ≤ 2 ^ a * 2 ^ b := by
      have : b < 2 ^ b := Nat.lt_two_pow_self
      have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      nlinarith
    _ = 2 ^ (a + b) := (pow_add 2 a b).symm

lemma numsF_ex_len {e : RawEx} (he : e ∈ posR r ++ negR r) : (numsF e.1).length ≤ sz r := by
  have h := allNums_bound (r := r)
  have : (e.2 ++ numsF e.1).length ≤
      ((posR r ++ negR r).flatMap fun e => e.2 ++ numsF e.1).length := by
    rw [List.length_flatMap]
    exact List.le_sum_of_mem (List.mem_map_of_mem (f := fun e : RawEx => (e.2 ++ numsF e.1).length) he)
  simp only [allNums, List.length_append] at h this
  omega

/-- The atoms of the input, whose numbers are bounded by the size. -/
lemma inputAtom_bound {F : List RA} (hF : ∀ v ∈ numsF F, v ∈ allNums r)
    (hlen : (numsF F).length ≤ sz r) {a : RA} (ha : a ∈ F) :
    a.1.size ≤ sz r ∧ a.2.length ≤ sz r ∧ ∀ v ∈ a.2, v.size ≤ sz r := by
  refine ⟨num_size (hF _ (rel_mem_numsF ha)), (args_le_numsF ha).trans hlen,
    fun v hv => num_size (hF _ ?_)⟩
  simp only [numsF, List.mem_flatMap, List.mem_cons]; exact ⟨a, ha, .inr hv⟩

lemma adomR_len_le (F : List RA) (A : ℕ) (h : ∀ a ∈ F, a.2.length ≤ A) :
    (adomR F).length ≤ F.length * A := by
  induction F with
  | nil => simp [adomR]
  | cons a F ih =>
    simp only [adomR, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    nlinarith

lemma symOcc_bound {a : RA} (h : symOccR r a = true) : a.1.size ≤ sz r ∧ a.2.length ≤ sz r := by
  simp only [symOccR, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨b, hb, h1, h2⟩ | ⟨e, he, b, hb, h1, h2⟩
  · have := inputAtom_bound (F := qb r) (fun v hv => qb_sub hv)
      (by have := allNums_len_parts (r := r); omega) hb
    exact ⟨h1 ▸ this.1, h2 ▸ this.2.1⟩
  · have := inputAtom_bound (F := e.1) (fun v hv => ex_sub he (List.mem_append_right _ hv))
      (numsF_ex_len he) hb
    exact ⟨h1 ▸ this.1, h2 ▸ this.2.1⟩

/-- The existential certificate built by `checkC_complete` is small. -/
theorem cert1_le_aux {c : Cert1} (hc : Small1 r c) (T : ℕ) (hT : sz r + 1 ≤ T) :
    (encCert1 c).length ≤ 1000 * T ^ 5 := by
  obtain ⟨B, C₁, C₂, f₁, f₂, P⟩ := c
  obtain ⟨hC₁, hC₁l, hC₂, hC₂l, hBl, hBsym, hBargs, hf₁, hf₂, hPl, hP⟩ := hc
  simp only at hC₁ hC₁l hC₂ hC₂l hBl hBsym hBargs hf₁ hf₂ hPl hP
  have hT1 : 1 ≤ T := by omega
  have p12 : T ≤ T ^ 2 := by nlinarith
  have p23 : T ^ 2 ≤ T ^ 3 := by nlinarith
  have p34 : T ^ 3 ≤ T ^ 4 := by nlinarith
  have p45 : T ^ 4 ≤ T ^ 5 := by nlinarith
  have hparts := allNums_len_parts (r := r)
  have hqbl := length_le_numsF (qb r)
  have hcbl := length_le_numsF (cb r)
  have hqba := adomR_le_numsF (qb r)
  have hcba := adomR_le_numsF (cb r)
  have hpos := length_posR_le (r := r)
  -- the body `B`
  have hBlen : B.length ≤ 3 * T := by omega
  have hBar : ∀ a ∈ B, a.2.length ≤ T := fun a ha => by
    have := (symOcc_bound (hBsym a ha)).2; omega
  have hBad : (adomR B).length ≤ 3 * T ^ 2 := by
    have h1 := adomR_len_le B T hBar
    have h2 : B.length * T ≤ 3 * T * T := Nat.mul_le_mul_right _ hBlen
    have e : 3 * T * T = 3 * T ^ 2 := by ring
    omega
  have hBnum : ∀ u ∈ adomR B, u.size ≤ 4 * T ^ 2 := fun u hu => by
    have := size_lt_add (hBargs u hu)
    omega
  have hBenc : (encList encRA B).length ≤ 111 * T ^ 4 := by
    have h := encList_le encRA B (18 * T ^ 3) fun a ha => by
      have hs := symOcc_bound (hBsym a ha)
      have := encRA_le a (4 * T ^ 2) T (by omega) (by omega)
        (fun v hv => hBnum v (by simp only [adomR, List.mem_flatMap]; exact ⟨a, ha, hv⟩))
      have e : 2 * (4 * T ^ 2) + 1 + T * (2 * (4 * T ^ 2) + 1) = 8 * T ^ 3 + 8 * T ^ 2 + T + 1 := by
        ring
      omega
    have h2 : B.length * (2 * (18 * T ^ 3) + 1) ≤ 3 * T * (2 * (18 * T ^ 3) + 1) :=
      Nat.mul_le_mul_right _ hBlen
    have e : 3 * T * (2 * (18 * T ^ 3) + 1) = 108 * T ^ 4 + 3 * T := by ring
    omega
  -- the cores
  have hCenc : ∀ C F, (∀ a ∈ C, a ∈ F) → C.length ≤ F.length →
      (∀ v ∈ numsF F, v ∈ allNums r) → (numsF F).length ≤ sz r →
      (encList encRA C).length ≤ 13 * T ^ 3 := by
    intro C F hCF hCl hF hFl
    have h := encList_le encRA C (6 * T ^ 2) fun a ha => by
      have hb := inputAtom_bound hF hFl (hCF a ha)
      have := encRA_le a T T (by omega) (by omega) (fun v hv => by have := hb.2.2 v hv; omega)
      have e : 2 * T + 1 + T * (2 * T + 1) = 2 * T ^ 2 + 3 * T + 1 := by ring
      omega
    have hCT : C.length ≤ T := by have := length_le_numsF F; omega
    have h2 : C.length * (2 * (6 * T ^ 2) + 1) ≤ T * (2 * (6 * T ^ 2) + 1) :=
      Nat.mul_le_mul_right _ hCT
    have e : T * (2 * (6 * T ^ 2) + 1) = 12 * T ^ 3 + T := by ring
    omega
  have hC₁enc := hCenc C₁ (qb r) hC₁ hC₁l (fun v hv => qb_sub hv) (by omega)
  have hC₂enc := hCenc C₂ (cb r) hC₂ hC₂l (fun v hv => cb_sub hv) (by omega)
  -- the maps onto the cores
  have hf₁enc := encMap_le hf₁ T (fun v hv => by
    rcases List.mem_append.1 hv with hv | hv
    · have := num_size (qh_sub hv); omega
    · have := num_size (qb_sub (adomR_subset_numsF hv)); omega)
    (fun v hv => by have := num_size hv; omega)
  have hf₂enc := encMap_le hf₂ T (fun v hv => by
    rcases List.mem_append.1 hv with hv | hv
    · have := num_size (ch_sub hv); omega
    · have := num_size (cb_sub (adomR_subset_numsF hv)); omega)
    (fun v hv => by have := num_size hv; omega)
  simp only [List.length_append] at hf₁enc hf₂enc
  have hf₁' : (encMap f₁).length ≤ 9 * T ^ 2 := by
    have hk : (qh r).length + (adomR (qb r)).length ≤ T := by omega
    have h2 := Nat.mul_le_mul_right (6 * T + 3) hk
    have e : T * (6 * T + 3) = 6 * T ^ 2 + 3 * T := by ring
    omega
  have hf₂' : (encMap f₂).length ≤ 9 * T ^ 2 := by
    have hk : (ch r).length + (adomR (cb r)).length ≤ T := by omega
    have h2 := Nat.mul_le_mul_right (6 * T + 3) hk
    have e : T * (6 * T + 3) = 6 * T ^ 2 + 3 * T := by ring
    omega
  -- the maps into the positive examples
  have hPenc : (encList encMap P).length ≤ 217 * T ^ 5 := by
    have h := encList_le encMap P (108 * T ^ 4) fun pm hpm => by
      have := encMap_le (hP pm hpm) (4 * T ^ 2) (fun v hv => by
        rcases List.mem_append.1 hv with hv | hv
        · have := num_size (qh_sub hv); omega
        · exact hBnum v hv)
        (fun v hv => by have := num_size hv; omega)
      simp only [List.length_append] at this
      have hk : (qh r).length + (adomR B).length ≤ 4 * T ^ 2 := by omega
      have h2 := Nat.mul_le_mul_right (6 * (4 * T ^ 2) + 3) hk
      have e : 4 * T ^ 2 * (6 * (4 * T ^ 2) + 3) = 96 * T ^ 4 + 12 * T ^ 2 := by ring
      omega
    have hPT : P.length ≤ T := by omega
    have h2 := Nat.mul_le_mul_right (2 * (108 * T ^ 4) + 1) hPT
    have e : T * (2 * (108 * T ^ 4) + 1) = 216 * T ^ 5 + T := by ring
    omega
  simp only [length_encPair]
  omega

theorem cert1_le {c : Cert1} (hc : Small1 r c) :
    (encCert1 c).length ≤ 1000 * (sz r + 1) ^ 5 := cert1_le_aux hc _ le_rfl

/-- Universal certificates that are small in the sense of `Small2` have small encodings. -/
theorem cert2_le {c : Cert1} {d : Cert2} (hd : Small2 r c d) :
    (encCert2 d).length ≤
      11 * ((sz r + (encCert1 c).length) * (6 * (sz r + (encCert1 c).length) + 3)) +
        2 * (sz r + (encCert1 c).length) + 5 := by
  obtain ⟨B, C₁, C₂, f₁, f₂, P⟩ := c
  obtain ⟨h₁, h₂, h₃, j, g, m⟩ := d
  obtain ⟨hh₁, hh₂, hh₃, hj, hg, hm⟩ := hd
  simp only at hh₁ hh₂ hh₃ hj hg hm
  set S := sz r
  set M := (encCert1 (B, C₁, C₂, f₁, f₂, P)).length
  set U := S + M
  have hparts := allNums_len_parts (r := r)
  have hneg := length_negR_le (r := r)
  have hM : M = 2 * (encList encRA B).length + 1 + (2 * (encList encRA C₁).length + 1 +
      (2 * (encList encRA C₂).length + 1 + (2 * (encMap f₁).length + 1 +
        (2 * (encMap f₂).length + 1 + (encList encMap P).length)))) := by
    simp only [M, length_encPair]
  have hA := adomR_le_enc B
  have hA₁ := adomR_le_enc C₁
  have hA₂ := adomR_le_enc C₂
  have hnum : ∀ v ∈ allNums r, v.size ≤ U := fun v hv => by have := num_size hv; omega
  have hqh : ∀ v ∈ qh r, v.size ≤ U := fun v hv => hnum v (qh_sub hv)
  have hch : ∀ v ∈ ch r, v.size ≤ U := fun v hv => hnum v (ch_sub hv)
  have happ : ∀ (t : List ℕ) (F : List RA), (∀ v ∈ t, v.size ≤ U) → t.length ≤ S →
      (∀ v ∈ adomR F, v.size ≤ (encList encRA F).length) → (encList encRA F).length ≤ M →
      (adomR F).length ≤ (encList encRA F).length →
      (∀ v ∈ t ++ adomR F, v.size ≤ U) ∧ (t ++ adomR F).length ≤ U := by
    intro t F ht htl hF hFM hFl
    refine ⟨fun v hv => ?_, by simp only [List.length_append]; omega⟩
    rcases List.mem_append.1 hv with hv | hv
    · exact ht v hv
    · have := hF v hv; omega
  have hk₁ := happ (qh r) C₁ hqh (by omega) hA₁.1 (by omega) hA₁.2
  have hk₂ := happ (ch r) C₂ hch (by omega) hA₂.1 (by omega) hA₂.2
  have hkB := happ (qh r) B hqh (by omega) hA.1 (by omega) hA.2
  have hm₁ := encMap_le hh₁ U hk₁.1 hk₁.1
  have hm₂ := encMap_le hh₂ U hk₂.1 hk₂.1
  have hm₃ := encMap_le hh₃ U hkB.1 hkB.1
  have hmg := encMap_le hg U hkB.1 hnum
  have hmm := encMap_le hm U hk₂.1 hk₁.1
  have b₁ : (encMap h₁).length ≤ U * (6 * U + 3) := hm₁.trans (Nat.mul_le_mul_right _ hk₁.2)
  have b₂ : (encMap h₂).length ≤ U * (6 * U + 3) := hm₂.trans (Nat.mul_le_mul_right _ hk₂.2)
  have b₃ : (encMap h₃).length ≤ U * (6 * U + 3) := hm₃.trans (Nat.mul_le_mul_right _ hkB.2)
  have bg : (encMap g).length ≤ U * (6 * U + 3) := hmg.trans (Nat.mul_le_mul_right _ hkB.2)
  have bm : (encMap m).length ≤ U * (6 * U + 3) := hmm.trans (Nat.mul_le_mul_right _ hk₂.2)
  simp only [length_encPair, encUnary_apply, List.length_replicate]
  generalize U * (6 * U + 3) = W at *
  omega

end Problem.Up
