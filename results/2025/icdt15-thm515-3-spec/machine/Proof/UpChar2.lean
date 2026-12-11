import Proof.UpChar

/-!
# The `∃∀` characterization: bounds and the main equivalence
-/

namespace Up

open Problem Turing.MultiTapeTM Spec

lemma valL_mem {x : Instance} {w : W1} (hg : Good1 x w) :
    valL w.1 w.2.1 w.2.2 ∈ editDistValues x.query x.candidate := by
  obtain ⟨C₁, C₂, π⟩ := w
  obtain ⟨hn1, hn2, hc1, hc2, hv⟩ := hg
  obtain ⟨ρ, hρh, hρC⟩ := exists_perm_of_validRen hv
  have hinj : Set.InjOn (lk π) {v | v ∈ varsL C₂} := by
    simp only [validRen, Bool.and_eq_true] at hv
    exact (injOnCheck_iff.1 hv.1).mono (fun v hv => by simp at hv ⊢; exact .inl hv)
  have hnd : (C₂.map (mapL π)).Nodup :=
    List.Nodup.map_on (fun f hf g hg e => mapL_injOn hinj hf hg e) hn2
  refine ⟨C₁.toFinset, C₂.toFinset, ρ, coreOfL_iff.1 hc1, coreOfL_iff.1 hc2, hρh, ?_⟩
  simp only [valL]
  rw [sdCard_eq hn1 hnd, hρC]

/-! ### Bounds -/

lemma length_varsL_le (l : List Atom) : (varsL l).length ≤ (encList encAtom l).length := by
  induction l with
  | nil => simp [varsL]
  | cons f l ih =>
    simp only [varsL, List.flatMap_cons, List.length_append, encList_cons, length_frame] at ih ⊢
    have := (atom_parts_le (f := f)).2.1
    omega

lemma Fq_bound (x : Instance) {v : ℕ} (hv : v ∈ Fq x.query) :
    (encNat v).length ≤ (enc x).length := by
  simp only [Fq, Finset.mem_union, mem_fvars, List.mem_toFinset, CQ.canonFacts] at hv
  rcases hv with ⟨f, hf, hvf⟩ | hv
  · exact ((atom_parts_le (f := f)).2.2 v hvf).trans (length_le_enc_query_atom x hf)
  · exact (length_le_encList_of_mem' encNat hv).trans (length_le_enc_query_head x)

lemma Fq_sup_bound (x : Instance) : (encNat ((Fq x.query).sup id)).length ≤ (enc x).length := by
  rcases (Fq x.query).eq_empty_or_nonempty with h | h
  · rw [h]; simp
  · obtain ⟨v, hv, e⟩ := Finset.exists_mem_eq_sup _ h id
    rw [e]; exact Fq_bound x hv

/-- Bound on a renamed variable. -/
lemma renamed_bound (x : Instance) {u K : ℕ}
    (h : u ∈ Fq x.query ∨ ((Fq x.query).sup id < u ∧ u ≤ (Fq x.query).sup id + K)) :
    (encNat u).length ≤ (enc x).length + K + 1 := by
  rcases h with h | ⟨-, h⟩
  · have := Fq_bound x h; omega
  · have := length_encNat_add_le ((Fq x.query).sup id) K
    have := Fq_sup_bound x
    have := length_encNat_mono h
    omega

lemma card_fvars_le (D : Finset Atom) {A : ℕ} (hA : ∀ f ∈ D, f.args.length ≤ A) :
    (fvars D).card ≤ D.card * A := by
  unfold fvars
  calc (D.biUnion fun f => f.args.toFinset).card ≤ ∑ f ∈ D, f.args.toFinset.card :=
        Finset.card_biUnion_le
    _ ≤ D.card • A := Finset.sum_le_card_nsmul _ _ _
        (fun f hf => (List.toFinset_card_le _).trans (hA f hf))
    _ = D.card * A := smul_eq_mul _ _

lemma poly1 (L a b V e : ℕ) (ha : a ≤ L) (hb : b ≤ L) (hV : V ≤ 2 * L) (he : e ≤ 5 * L + 2) :
    2 * a + 1 + (2 * b + 1 + V * (2 * e + 1)) ≤ 1000 * (L + 1) ^ 5 := by
  have h1 : V * (2 * e + 1) ≤ (2 * L) * (2 * (5 * L + 2) + 1) := Nat.mul_le_mul hV (by omega)
  have h2 : (L + 1) ^ 2 ≤ (L + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (2 * L) * (2 * (5 * L + 2) + 1) + 4 * L + 4 ≤ 1000 * (L + 1) ^ 2 := by nlinarith
  omega

lemma poly2 (L a n B : ℕ) (ha : a ≤ L) (hn : n ≤ 3 * L) (hB : B ≤ 3 * (L + 1) ^ 2) :
    2 * a + 1 + n * (2 * (2 * B + 1 + B * (2 * B + 1)) + 1) ≤ 1000 * (L + 1) ^ 5 := by
  have hy : 1 ≤ L + 1 := by omega
  set y := L + 1 with hydef
  have h1 : n * (2 * (2 * B + 1 + B * (2 * B + 1)) + 1) ≤
      (3 * y) * (2 * (2 * (3 * y ^ 2) + 1 + (3 * y ^ 2) * (2 * (3 * y ^ 2) + 1)) + 1) := by
    gcongr <;> omega
  have h2 : (3 * y) * (2 * (2 * (3 * y ^ 2) + 1 + (3 * y ^ 2) * (2 * (3 * y ^ 2) + 1)) + 1) =
      108 * y ^ 5 + 54 * y ^ 3 + 9 * y := by ring
  have h3 : y ≤ y ^ 5 := by
    calc y = y ^ 1 := (pow_one y).symm
      _ ≤ y ^ 5 := Nat.pow_le_pow_right hy (by norm_num)
  have h4 : y ^ 3 ≤ y ^ 5 := Nat.pow_le_pow_right hy (by norm_num)
  omega

/-- The certificate of the existential block is short. -/
theorem bound1 (x : Instance) (C₁ C₂ : Finset Atom) (σ : Equiv.Perm ℕ)
    (hC₁ : C₁ ⊆ x.query.canonFacts) (hC₂ : C₂ ⊆ x.candidate.canonFacts)
    (hσ : ∀ v ∈ fvars C₂ ∪ x.candidate.head.toFinset, σ v ∈ Fq x.query ∨
      ((Fq x.query).sup id < σ v ∧
        σ v ≤ (Fq x.query).sup id + (fvars C₂ ∪ x.candidate.head.toFinset).card)) :
    (encW1 (C₁.toList, C₂.toList, graph σ (varsL C₂.toList ++ x.candidate.head))).length ≤
      N1 x := by
  set L := (enc x).length
  have ha : (encList encAtom C₁.toList).length ≤ L :=
    (encList_le_of_subset encAtom (Finset.nodup_toList _)
      (fun f hf => by simpa [CQ.canonFacts] using hC₁ (Finset.mem_toList.1 hf))).trans
      (length_le_enc_query_body x)
  have hb : (encList encAtom C₂.toList).length ≤ L :=
    (encList_le_of_subset encAtom (Finset.nodup_toList _)
      (fun f hf => by simpa [CQ.canonFacts] using hC₂ (Finset.mem_toList.1 hf))).trans
      (length_le_enc_cand_body x)
  set V := varsL C₂.toList ++ x.candidate.head
  have hV : V.length ≤ 2 * L := by
    have := length_varsL_le C₂.toList
    have := length_le_encList' encNat x.candidate.head
    have := length_le_enc_cand_head x
    simp only [V, List.length_append]; omega
  have hVvars : ∀ v ∈ V, (encNat v).length ≤ L := by
    intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · obtain ⟨f, hf, hvf⟩ := mem_varsL.1 hv
      have hf' : f ∈ x.candidate.body := by simpa [CQ.canonFacts] using hC₂ (Finset.mem_toList.1 hf)
      exact ((atom_parts_le (f := f)).2.2 v hvf).trans (length_le_enc_cand_atom x hf')
    · exact (length_le_encList_of_mem' encNat hv).trans (length_le_enc_cand_head x)
  have hK : (fvars C₂ ∪ x.candidate.head.toFinset).card ≤ 2 * L := by
    refine le_trans (Finset.card_le_card ?_) ((List.toFinset_card_le V).trans hV)
    intro v hv
    simp only [Finset.mem_union, mem_fvars, List.mem_toFinset] at hv
    simp only [List.mem_toFinset, V, List.mem_append, mem_varsL, Finset.mem_toList]
    tauto
  have he : ∀ p ∈ graph σ V, (encPair encNat encNat p).length ≤ 5 * L + 2 := by
    intro p hp
    simp only [graph, List.mem_map] at hp
    obtain ⟨v, hv, rfl⟩ := hp
    rw [length_encPair]
    dsimp only
    have h1 := hVvars v hv
    have hvS : v ∈ fvars C₂ ∪ x.candidate.head.toFinset := by
      simp only [Finset.mem_union, mem_fvars, List.mem_toFinset]
      rcases List.mem_append.1 hv with hv | hv
      · obtain ⟨f, hf, hvf⟩ := mem_varsL.1 hv
        exact .inl ⟨f, Finset.mem_toList.1 hf, hvf⟩
      · exact .inr hv
    have h2 := renamed_bound x (hσ v hvS)
    omega
  have hπ := encList_le (encPair encNat encNat) (l := graph σ V) (K := V.length) (B := 5 * L + 2)
    (by simp [graph]) he
  have hπ' : (encList (encPair encNat encNat) (graph σ V)).length ≤
      (2 * L) * (2 * (5 * L + 2) + 1) := hπ.trans (Nat.mul_le_mul_right _ hV)
  simp only [encW1, length_encPair]
  have := poly1 L _ _ (2 * L) (5 * L + 2) ha hb le_rfl le_rfl
  show _ ≤ 1000 * (L + 1) ^ 5
  omega

/-- The challenge of the universal block built from a competitor is short. -/
theorem bound2 (x : Instance) {r : CQ}
    (hr : InLanguage (schema x.query x.pos x.neg) x.query.head.length r)
    (D₁ D₂ : Finset Atom) (σ : Equiv.Perm ℕ)
    (hD₁ : D₁ ⊆ x.query.canonFacts) (hD₂ : D₂ ⊆ r.canonFacts)
    (hcard : D₂.card ≤ 3 * (enc x).length)
    (hσ : ∀ v ∈ fvars D₂ ∪ r.head.toFinset, σ v ∈ Fq x.query ∨
      ((Fq x.query).sup id < σ v ∧
        σ v ≤ (Fq x.query).sup id + (fvars D₂ ∪ r.head.toFinset).card)) :
    (encW2 (D₁.toList, (D₂.image (Atom.map σ)).toList)).length ≤ N2 x := by
  set L := (enc x).length
  have ha : (encList encAtom D₁.toList).length ≤ L :=
    (encList_le_of_subset encAtom (Finset.nodup_toList _)
      (fun f hf => by simpa [CQ.canonFacts] using hD₁ (Finset.mem_toList.1 hf))).trans
      (length_le_enc_query_body x)
  have hsch : ∀ f ∈ D₂, (encNat f.rel).length ≤ L ∧ f.args.length ≤ L := fun f hf =>
    schema_bound x (hr.2.2.2 f (by simpa [CQ.canonFacts] using hD₂ hf))
  have hhead : r.head.length ≤ L := by
    rw [hr.1]
    exact (length_le_encList' encNat _).trans (length_le_enc_query_head x)
  have hK : (fvars D₂ ∪ r.head.toFinset).card ≤ 3 * L * L + L := by
    refine (Finset.card_union_le _ _).trans ?_
    have := card_fvars_le D₂ (A := L) (fun f hf => (hsch f hf).2)
    have := Nat.mul_le_mul_right L hcard
    have := List.toFinset_card_le r.head
    omega
  set B := L + (3 * L * L + L) + 1
  have hB : B ≤ 3 * (L + 1) ^ 2 := by simp only [B]; nlinarith
  have hatoms : ∀ f ∈ (D₂.image (Atom.map σ)).toList, (encAtom f).length ≤
      2 * B + 1 + B * (2 * B + 1) := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 (Finset.mem_toList.1 hf)
    apply length_encAtom_le
    · simp only [Atom.map_rel]; have := (hsch g hg).1; omega
    · intro v hv
      simp only [Atom.map_args, List.mem_map] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      have := renamed_bound x (hσ u (Finset.mem_union_left _ (mem_fvars.2 ⟨g, hg, hu⟩)))
      omega
    · simp only [Atom.map_args, List.length_map]; have := (hsch g hg).2; omega
  have hlen : (D₂.image (Atom.map σ)).toList.length ≤ 3 * L := by
    rw [Finset.length_toList]; exact (Finset.card_image_le).trans hcard
  have h2 := encList_le encAtom hlen hatoms
  simp only [encW2, length_encPair]
  have := poly2 L _ (3 * L) B ha le_rfl hB
  show _ ≤ 1000 * (L + 1) ^ 5
  omega

end Up
