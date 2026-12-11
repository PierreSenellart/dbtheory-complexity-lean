import Proof.Bound
import Proof.PolyTime

/-! Membership in NP. -/

namespace PT

open Problem Turing.MultiTapeTM Cslib.Complexity

theorem encList_sublist {δ : Type} (e : δ ↪ List Bool) {l₁ l₂ : List δ} (h : l₁.Sublist l₂) :
    (encList e l₁).length ≤ (encList e l₂).length := by
  induction h with
  | slnil => simp
  | cons a _ ih => rw [encList_cons]; simp only [List.length_append, length_frame]; omega
  | cons_cons a _ ih => rw [encList_cons, encList_cons]; simp only [List.length_append, length_frame]; omega

/-- A good certificate for a pair. -/
def Good (Γ : List Transformation) (p : OTree ℕ × OTree ℕ) (c : Cert) : Prop :=
  (∃ ρ ∈ Γ, c.1 = encRhoN ρ) ∧ certRest (Spec.toks p.1, Spec.toks p.2) c = true ∧
    (encCert c).length ≤
      200 * ((encList encTok (gtoks p.1)).length + (encList encTok (gtoks p.2)).length + 1) ^ 2

theorem good_exists {Γ : List Transformation} (hval : ∀ ρ ∈ Γ, ρ.IsValid)
    {p : OTree ℕ × OTree ℕ} (hexp : Explains Γ s p.1 p.2) (hne : Spec.toks p.1 ≠ Spec.toks p.2) :
    ∃ c, Good Γ p c := by
  obtain ⟨k, hk, hs⟩ := hexp
  have hk1 : k ≤ 1 := hk
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk1 with rfl | rfl
  · exact absurd (congrArg Spec.toks hs) hne
  · obtain ⟨t'', ⟨ρ, hρ, htr⟩, hs'⟩ := hs
    have ht'' : t'' = p.2 := hs'
    subst ht''
    obtain ⟨v, β, A, B, -, -, hA, h2, hrest⟩ := cert_exists (hval ρ hρ) htr
    exact ⟨mkCert ρ A B β, ⟨ρ, hρ, rfl⟩, hrest, mkCert_bound (hval ρ hρ) hA h2⟩

noncomputable def pick (Γ : List Transformation) (p : OTree ℕ × OTree ℕ) : Cert :=
  open Classical in if h : ∃ c, Good Γ p c then h.choose else default

theorem pick_good {Γ : List Transformation} {p : OTree ℕ × OTree ℕ} (h : ∃ c, Good Γ p c) :
    Good Γ p (pick Γ p) := by
  simp only [pick, h, dite_true]
  exact h.choose_spec

theorem E_le (i : Instance) {p : OTree ℕ × OTree ℕ} (hp : p ∈ i.pairs) :
    (encList encTok (gtoks p.1)).length + (encList encTok (gtoks p.2)).length ≤
      (Spec.enc i).length := by
  rw [enc_eq_tokI]
  have hm : (Spec.toks p.1, Spec.toks p.2) ∈ (tokI i).1 := List.mem_map.2 ⟨p, hp, rfl⟩
  have := le_encList_of_mem (encPair (encList encTok) (encList encTok)) hm
  rw [length_encPair] at this
  simp only [encTI, length_encPair, toks_eq_gtoks] at this ⊢
  omega

theorem pairs_le (i : Instance) : i.pairs.length ≤ (Spec.enc i).length := by
  rw [enc_eq_tokI]
  have := length_le_encList (encPair (encList encTok) (encList encTok)) (tokI i).1
  simp only [encTI, length_encPair]
  simp only [tokI, List.length_map] at this ⊢
  omega

/-- **Completeness.** Every member has an accepted witness of polynomial length. -/
theorem complete (i : Instance) (h : IsYes i) : ∃ w : W, check (tokI i, w) = true ∧
    (encW w).length ≤ 1300 * ((Spec.enc i).length + 1) ^ 3 := by
  obtain ⟨Γ, hlen, hval, hexp⟩ := h
  set NI := i.pairs.filter (fun p => decide (Spec.toks p.1 ≠ Spec.toks p.2))
  set C := NI.map (pick Γ)
  set G := (C.map Prod.fst).dedup
  have hgood : ∀ p ∈ NI, Good Γ p (pick Γ p) := by
    intro p hp
    simp only [NI, List.mem_filter, decide_eq_true_eq] at hp
    exact pick_good (good_exists hval (hexp p hp.1) hp.2)
  have hGΓ : ∀ g ∈ G, ∃ ρ ∈ Γ, g = encRhoN ρ := by
    intro g hg
    simp only [G, List.mem_dedup, C, List.map_map, List.mem_map, Function.comp_apply] at hg
    obtain ⟨p, hp, rfl⟩ := hg
    exact (hgood p hp).1
  set n := (Spec.enc i).length
  have hC : ∀ c ∈ C, (encCert c).length ≤ 200 * (n + 1) ^ 2 := by
    intro c hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
    have hb := (hgood p hp).2.2
    have hE := E_le i (List.mem_filter.1 hp).1
    exact hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  have hClen : C.length ≤ n := by
    simp only [C, NI, List.length_map]
    exact (List.length_filter_le _ _).trans (pairs_le i)
  refine ⟨(G, C), ?_, ?_⟩
  · simp only [check, tokI, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, List.any_eq_true, List.mem_map]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have hsub : G ⊆ Γ.map encRhoN := fun g hg => by
        obtain ⟨ρ, hρ, rfl⟩ := hGΓ g hg
        exact List.mem_map_of_mem hρ
      have := ((List.nodup_dedup _).subperm hsub).length_le
      simp only [List.length_map] at this
      exact decide_eq_true (this.trans hlen)
    · intro g hg
      obtain ⟨ρ, hρ, rfl⟩ := hGΓ g hg
      exact rhoOK_encRhoN (hval ρ hρ)
    · rintro pr ⟨p, hp, rfl⟩
      by_cases heq : Spec.toks p.1 = Spec.toks p.2
      · exact Or.inl heq
      · right
        have hpNI : p ∈ NI := List.mem_filter.2 ⟨hp, by simpa using heq⟩
        refine ⟨pick Γ p, List.mem_map_of_mem hpNI, ?_⟩
        rw [certOK_eq, Bool.and_eq_true]
        refine ⟨List.any_eq_true.2 ⟨(pick Γ p).1, ?_, by simp⟩, (hgood p hpNI).2.1⟩
        simp only [G, List.mem_dedup]
        exact List.mem_map_of_mem (List.mem_map_of_mem hpNI)
  · have h1 : (encList encCert C).length ≤ C.length * (2 * (200 * (n + 1) ^ 2) + 1) :=
      encList_le_of_forall _ _ _ hC
    have h2 : (encList encRho G).length ≤ C.length * (2 * (200 * (n + 1) ^ 2) + 1) := by
      refine (encList_sublist encRho (List.dedup_sublist _)).trans ?_
      have := encList_le_of_forall encRho (C.map Prod.fst) (200 * (n + 1) ^ 2) (by
        intro g hg
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hg
        have := hC c hc
        rw [length_encPair] at this
        omega)
      simpa using this
    simp only [encW, length_encPair]
    have h3 := Nat.mul_le_mul_right (2 * (200 * (n + 1) ^ 2) + 1) hClen
    have hsq : (n + 1) ^ 3 = (n + 1) * (n + 1) ^ 2 := by ring
    rw [hsq]
    nlinarith

/-- A decoder for the witnesses. -/
def decW : Decoder encW :=
  Decoder.pair (Decoder.list (Decoder.pair (Decoder.list (Decoder.pair (Decoder.pair Decoder.nat
    Decoder.nat) Decoder.nat)) (Decoder.list (Decoder.pair (Decoder.pair Decoder.nat Decoder.nat)
    Decoder.nat))))
    (Decoder.list (Decoder.pair
      (Decoder.pair (Decoder.list (Decoder.pair (Decoder.pair Decoder.nat Decoder.nat) Decoder.nat))
        (Decoder.list (Decoder.pair (Decoder.pair Decoder.nat Decoder.nat) Decoder.nat)))
      (Decoder.pair (Decoder.pair (Decoder.list (Decoder.pair Decoder.nat Decoder.nat))
        (Decoder.list (Decoder.pair Decoder.nat Decoder.nat)))
        (Decoder.pair (Decoder.list (Decoder.pair Decoder.nat Decoder.nat))
          (Decoder.list (Decoder.pair Decoder.nat
            (Decoder.list (Decoder.pair Decoder.nat Decoder.nat))))))))

/-- **Membership in NP.** -/
theorem mem_NP : {i | IsYes i} ∈ NP Spec.enc := by
  refine mem_NP_of_check (p := 1300 * (Polynomial.X + 1) ^ 3) decW checkI_pt
    (fun i w h => sound i w h) (fun i hi => ?_)
  obtain ⟨w, hw, hlen⟩ := complete i hi
  exact ⟨w, hw, by simpa using hlen⟩

end PT
