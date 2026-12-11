import Proof.DiamCount

/-!
# The weighted Hamiltonian paths of the diamond graph count the permutations
-/

namespace Proof

open Problem

namespace Diam

variable {R : List (ℕ × ℕ)} {n : ℕ} {cd : Node → ℕ}

instance (p : List Fact) : DecidableRel (usedOf cd p) := fun x y =>
  (inferInstance : Decidable (cdE cd (x, y) ∈ p))

instance : DecidablePred (Good R (n := n)) := fun σ => by unfold Good; infer_instance

lemma row_of_isEdge {r a : ℕ} {y : Node} (h : IsEdge R (.row r a) y) : r < R.length ∧ a ≤ 8 := by
  cases y <;> simp only [IsEdge] at h <;> omega

theorem eq_canon (hcd : Function.Injective cd) (hR : InRange R n) (hnd : R.Nodup) {p : List Fact}
    (hp : SWin (Hs R cd) (cd (.top 0)) (cd .fin) p)
    (hlen : p.length = 10 * R.length + 2 * n + 1) (hT : tsCount R cd p = n) :
    ∃ σ : Equiv.Perm (Fin n), Good R σ ∧ p = (canon R (dirOf R σ)).map (cdE cd) := by
  have h := ham_of_long hcd hR hp hlen
  have hT' : ((Finset.range R.length).filter fun r => usedOf cd p (.top r) (.row r 0)).card = n :=
    hT
  obtain ⟨σ, hgood, hdir⟩ := exists_perm h hR hnd hT'
  have hcanon := canon_swin hcd (distinct_dirOf hR hnd σ)
  refine ⟨σ, hgood, sw_eq_of_subset hcanon.1 hp.1 ?_⟩
  -- the rows
  have hrowT : ∀ r < R.length, dirOf R σ r = true →
      Fwd (usedOf cd p) R r ∧ usedOf cd p (.row r 2) (.cu (rU R r)) ∧
        usedOf cd p (.row r 5) (.cv (rV R r)) := by
    intro r hr hd
    have hu := (hdir r hr).2 hd
    refine ⟨?_, detour_u h hR hT' hr hu, detour_v h hR hT' hr hu⟩
    rcases row_cases h hr with hf | hb
    · exact hf
    · exact absurd (h.su hu hb.1) (by simp)
  have hrowF : ∀ r < R.length, dirOf R σ r = false → Bwd (usedOf cd p) r := by
    intro r hr hd
    rcases row_cases h hr with hf | hb
    · rw [(hdir r hr).1 hf.1] at hd; exact absurd hd (by simp)
    · exact hb
  intro f hf
  obtain ⟨x, y, he, rfl⟩ := mem_Hs.1 (hp.2 f hf)
  have hu : usedOf cd p x y := hf
  rw [List.mem_map_of_injective (cdE_injective hcd)]
  cases x with
  | top r =>
    rcases out_top he with rfl | rfl | ⟨rfl, rfl⟩
    · have hr : r < R.length := by simp only [IsEdge] at he; exact he.2.1
      have hd := (hdir r hr).1 hu
      exact mem_canon.2 (Or.inl ⟨r, hr, by simp [seg, hd, segT]⟩)
    · have hr : r < R.length := by simp only [IsEdge] at he; exact he.2.1
      cases hd : dirOf R σ r
      · exact mem_canon.2 (Or.inl ⟨r, hr, by simp [seg, hd, segF]⟩)
      · exact absurd (h.su hu ((hdir r hr).2 hd)) (by simp)
    · exact mem_canon.2 (Or.inr rfl)
  | row r a =>
    obtain ⟨hr, ha⟩ := row_of_isEdge he
    cases hd : dirOf R σ r
    · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := hrowF r hr hd
      have hm : ∀ z, (Node.row r a, z) ∈ segF r → (Node.row r a, z) ∈ canon R (dirOf R σ) :=
        fun z hz => mem_canon.2 (Or.inl ⟨r, hr, by simp only [seg, hd]; exact hz⟩)
      interval_cases a
      · obtain rfl := h.su hu b10; exact hm _ (by simp [segF])
      · obtain rfl := h.su hu b9; exact hm _ (by simp [segF])
      · obtain rfl := h.su hu b8; exact hm _ (by simp [segF])
      · obtain rfl := h.su hu b7; exact hm _ (by simp [segF])
      · obtain rfl := h.su hu b6; exact hm _ (by simp [segF])
      · obtain rfl := h.su hu b5; exact hm _ (by simp [segF])
      · obtain rfl := h.su hu b4; exact hm _ (by simp [segF])
      · obtain rfl := h.su hu b3; exact hm _ (by simp [segF])
      · obtain rfl := h.su hu b2; exact hm _ (by simp [segF])
    · obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩, du, dv⟩ := hrowT r hr hd
      have hm : ∀ z, (Node.row r a, z) ∈ segT R r → (Node.row r a, z) ∈ canon R (dirOf R σ) :=
        fun z hz => mem_canon.2 (Or.inl ⟨r, hr, by simp only [seg, hd]; exact hz⟩)
      interval_cases a
      · obtain rfl := h.su hu a2; exact hm _ (by simp [segT])
      · obtain rfl := h.su hu a3; exact hm _ (by simp [segT])
      · obtain rfl := h.su hu du; exact hm _ (by simp [segT])
      · obtain rfl := h.su hu a5; exact hm _ (by simp [segT])
      · obtain rfl := h.su hu a6; exact hm _ (by simp [segT])
      · obtain rfl := h.su hu dv; exact hm _ (by simp [segT])
      · obtain rfl := h.su hu a8; exact hm _ (by simp [segT])
      · obtain rfl := h.su hu a9; exact hm _ (by simp [segT])
      · obtain rfl := h.su hu a10; exact hm _ (by simp [segT])
  | cu i =>
    obtain ⟨r, hr, hri, rfl⟩ := out_cu he
    obtain ⟨x', hx'⟩ := h.pe _ (cu_mem (hri ▸ (hR r hr).1)) (by simp)
    obtain ⟨r0, hr0, hr0i, rfl⟩ := in_cu (h.edge hx')
    rw [← hr0i] at hx'
    have hF := fwd_of_u h hr0 hx'
    rcases hF.2.2.2.1 with h3 | ⟨-, h3⟩
    · exact absurd (h.su hx' h3) (by simp)
    · rw [← hr0i] at hu
      have := h.su hu h3
      simp only [Node.row.injEq, and_true] at this
      subst this
      have hd := (hdir r hr0).1 hF.1
      rw [← hr0i]
      exact mem_canon.2 (Or.inl ⟨r, hr0, by simp [seg, hd, segT]⟩)
  | cv j =>
    obtain ⟨r, hr, hrj, rfl⟩ := out_cv he
    obtain ⟨x', hx'⟩ := h.pe _ (cv_mem (hrj ▸ (hR r hr).2)) (by simp)
    obtain ⟨r0, hr0, hr0j, rfl⟩ := in_cv (h.edge hx')
    rw [← hr0j] at hx'
    have hF := fwd_of_v h hr0 hx'
    rcases hF.2.2.2.2.2.2.1 with h6 | ⟨-, h6⟩
    · exact absurd (h.su hx' h6) (by simp)
    · rw [← hr0j] at hu
      have := h.su hu h6
      simp only [Node.row.injEq, and_true] at this
      subst this
      have hd := (hdir r hr0).1 hF.1
      rw [← hr0j]
      exact mem_canon.2 (Or.inl ⟨r, hr0, by simp [seg, hd, segT]⟩)
  | fin => exact (not_out_fin he).elim

/-- **The weighted simple walks of the diamond graph count the supported permutations.** -/
theorem card_good (hcd : Function.Injective cd) (hR : InRange R n) (hnd : R.Nodup) (U : ℕ)
    (hU : R.length + n < U) :
    ((swFin (Hs R cd) (cd (.top 0)) (cd .fin)).filter
      (fun p => (p.map (wf cd U)).sum = U * (10 * R.length + 2 * n + 1) + n)).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => Good R σ).card := by
  classical
  symm
  refine Finset.card_bij (fun σ _ => (canon R (dirOf R σ)).map (cdE cd)) ?_ ?_ ?_
  · intro σ hσ
    rw [Finset.mem_filter] at hσ ⊢
    have hc := canon_swin hcd (distinct_dirOf hR hnd σ)
    refine ⟨mem_swFin.2 hc, ?_⟩
    rw [weight_eq hcd hc.1.nodup hc.2, tsCount_canon hcd, List.length_map, length_canon,
      card_dirOf hR hnd hσ.2]
  · intro σ₁ _ σ₂ _ he
    have he' := List.map_injective_iff.2 (cdE_injective hcd) he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
    ext i
    rename_i hσ₁ hσ₂
    obtain ⟨r, hr, hu, hv⟩ := exists_idx (hσ₁ i)
    have h1 : dirOf R σ₁ r = true := by simp [dirOf, sig, hu, hv]
    have h2 := (mem_canon_ts.1 (he' ▸ mem_canon_ts.2 ⟨hr, h1⟩)).2
    simp only [dirOf, decide_eq_true_eq, sig, hu, i.2, dif_pos] at h2
    rw [h2, hv]
  · intro p hp
    rw [Finset.mem_filter, mem_swFin] at hp
    obtain ⟨hsw, hw⟩ := hp
    rw [weight_eq hcd hsw.1.nodup hsw.2] at hw
    have hT := tsCount_le (R := R) (cd := cd) p
    have hlen : p.length = 10 * R.length + 2 * n + 1 := by
      have := congrArg (· / U) hw
      rwa [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)] at this
    have hT' : tsCount R cd p = n := by
      rw [hlen] at hw; omega
    obtain ⟨σ, hgood, rfl⟩ := eq_canon hcd hR hnd hsw hlen hT'
    exact ⟨σ, by simp [hgood], rfl⟩

end Diam

end Proof
