import Proof.Database

/-!
# Counting the simple walks of the database
-/

namespace Proof

open Problem

namespace DB

variable {c d : ℕ} {αs βs γs : List ℕ} {Hs' : Finset Fact} {Lay : Fact → ℕ} {s0 t0 : ℕ}

lemma mem_Kskel {e : Fact} :
    e ∈ Kskel c d Hs' s0 t0 ↔ e = aE c d s0 ∨ e = gE c d t0 ∨ e ∈ Hs' := by
  simp [Kskel]

lemma Kskel_ends (hS : SkelOK Hs' Lay c d) {e : Fact} (he : e ∈ Kskel c d Hs' s0 t0) :
    (e.src = c ∨ ∃ h, e.src = vH (off c d) h) ∧ (e.tgt = d ∨ ∃ h, e.tgt = vH (off c d) h) := by
  rcases mem_Kskel.1 he with rfl | rfl | he
  · exact ⟨Or.inl rfl, Or.inr ⟨s0, rfl⟩⟩
  · exact ⟨Or.inr ⟨t0, rfl⟩, Or.inl rfl⟩
  · exact ⟨Or.inr (hS.src e he), Or.inr (hS.tgt e he)⟩

/-- Vertices of the skeleton are not inner vertices. -/
lemma notInner {z : ℕ} (hz : z = c ∨ z = d ∨ ∃ h, z = vH (off c d) h) :
    NotInt (off c d) z ∧ (∀ j, z ≠ vA (off c d) j) ∧ (∀ j, z ≠ vG (off c d) j) := by
  rcases hz with rfl | rfl | ⟨h, rfl⟩
  · exact ⟨notInt_of_lt c_lt, fun _ => c_ne_vA, fun _ => c_ne_vG⟩
  · exact ⟨notInt_of_lt d_lt, fun _ => d_ne_vA, fun _ => d_ne_vG⟩
  · exact ⟨notInt_vH h, fun _ => vH_ne_vA, fun _ => vH_ne_vG⟩

lemma not_mem_Ig (hS : SkelOK Hs' Lay c d) {e : Fact} (he : e ∈ Kskel c d Hs' s0 t0) {z : ℕ}
    (hz : z = c ∨ z = d ∨ ∃ h, z = vH (off c d) h) : z ∉ Ig c d αs βs γs s0 t0 Lay e := by
  obtain ⟨h1, h2, h3⟩ := notInner hz
  rcases mem_Kskel.1 he with rfl | rfl | he
  · rw [Ig_aE]; rintro ⟨j, -, -, rfl⟩; exact h2 j rfl
  · rw [Ig_gE]; rintro ⟨j, -, -, rfl⟩; exact h3 j rfl
  · rw [Ig_H hS he]
    rintro (⟨ℓ, -, -, rfl⟩ | ⟨ℓ, b, i, -, -, -, -, rfl⟩)
    · exact h1.1 _ _ rfl
    · exact h1.2 _ _ _ _ rfl

variable (c d αs βs γs) in
/-- The top-level gadget substitution. -/
noncomputable def gTop (hα : αs ≠ []) (hβ : βs ≠ []) (hγ : γs ≠ [])
    (hS : SkelOK Hs' Lay c d) : Gadgets :=
  Gadgets.ofTouch (Kskel c d Hs' s0 t0) (Fg c d αs βs γs s0 t0 Lay) (Ig c d αs βs γs s0 t0 Lay)
    (by
      intro e he g hg
      rcases mem_Kskel.1 he with rfl | rfl | he
      · rw [Fg_aE, List.mem_toFinset, mem_aPath] at hg
        obtain ⟨i, hi, rfl⟩ := hg
        rw [Ig_aE]
        simp only [Fact.src, Fact.tgt, aE]
        refine ⟨?_, ?_⟩
        · by_cases h0 : i = 0
          · left; simp [aV, h0]
          · right; exact ⟨i, by omega, hi, by simp [aV, h0, show i ≠ αs.length by omega]⟩
        · by_cases h1 : i + 1 = αs.length
          · left; simp only [aV]; rw [if_neg (by omega), if_pos h1]
          · right; exact ⟨i + 1, by omega, by omega, by simp [aV, h1]⟩
      · rw [Fg_gE, List.mem_toFinset, mem_gPath] at hg
        obtain ⟨i, hi, rfl⟩ := hg
        rw [Ig_gE]
        simp only [Fact.src, Fact.tgt, gE]
        refine ⟨?_, ?_⟩
        · by_cases h0 : i = 0
          · left; simp [gV, h0]
          · right; exact ⟨i, by omega, hi, by simp [gV, h0, show i ≠ γs.length by omega]⟩
        · by_cases h1 : i + 1 = γs.length
          · left; simp only [gV]; rw [if_neg (by omega), if_pos h1]
          · right; exact ⟨i + 1, by omega, by omega, by simp [gV, h1]⟩
      · rw [Fg_H hS he, List.mem_toFinset] at hg
        rw [Ig_H hS he]
        exact ⟨(gadget_facts hg).1, (gadget_facts hg).2.1⟩)
    (by
      intro e he e' he'
      have hends := Kskel_ends hS he'
      refine ⟨not_mem_Ig hS he ?_, not_mem_Ig hS he ?_⟩
      · rcases hends.1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rcases hends.2 with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h))
    (by
      intro e he e' he' x hx hx'
      rcases mem_Kskel.1 he with rfl | rfl | he <;>
        rcases mem_Kskel.1 he' with rfl | rfl | he'
      all_goals first
        | rfl
        | skip
      all_goals
        first
        | (rw [Ig_aE] at hx; rw [Ig_gE] at hx'
           obtain ⟨j, -, -, rfl⟩ := hx; obtain ⟨j', -, -, h⟩ := hx'; exact absurd h vA_ne_vG)
        | (rw [Ig_gE] at hx; rw [Ig_aE] at hx'
           obtain ⟨j, -, -, rfl⟩ := hx; obtain ⟨j', -, -, h⟩ := hx'; exact absurd h.symm vA_ne_vG)
        | (rw [Ig_aE] at hx; rw [Ig_H hS he'] at hx'
           obtain ⟨j, -, -, rfl⟩ := hx
           rcases hx' with ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, _, h⟩
           · exact absurd h.symm vX_ne_vA
           · exact absurd h.symm vY_ne_vA)
        | (rw [Ig_H hS he] at hx; rw [Ig_aE] at hx'
           obtain ⟨j, -, -, rfl⟩ := hx'
           rcases hx with ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, _, h⟩
           · exact absurd h.symm vX_ne_vA
           · exact absurd h.symm vY_ne_vA)
        | (rw [Ig_gE] at hx; rw [Ig_H hS he'] at hx'
           obtain ⟨j, -, -, rfl⟩ := hx
           rcases hx' with ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, _, h⟩
           · exact absurd h.symm vX_ne_vG
           · exact absurd h.symm vY_ne_vG)
        | (rw [Ig_H hS he] at hx; rw [Ig_gE] at hx'
           obtain ⟨j, -, -, rfl⟩ := hx'
           rcases hx with ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, _, h⟩
           · exact absurd h.symm vX_ne_vG
           · exact absurd h.symm vY_ne_vG)
        | (rw [Ig_H hS he] at hx; rw [Ig_H hS he'] at hx'
           have hpair : Nat.pair e.src e.tgt = Nat.pair e'.src e'.tgt := by
             rcases hx with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ <;>
               rcases hx' with ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, _, h⟩
             · exact (vX_inj.1 h).1
             · exact absurd h vX_ne_vY
             · exact absurd h.symm vX_ne_vY
             · exact (vY_inj.1 h).1
           rw [Nat.pair_eq_pair] at hpair
           have h1 := hS.rel e he
           have h2 := hS.rel e' he'
           exact Prod.ext (h1.trans h2.symm) (Prod.ext hpair.1 hpair.2)))
    (by
      intro e he g hg
      rcases mem_Kskel.1 he with rfl | rfl | he
      · rw [Fg_aE, List.mem_toFinset, mem_aPath] at hg
        obtain ⟨i, hi, rfl⟩ := hg
        rw [Ig_aE]
        simp only [Fact.src, Fact.tgt, Set.mem_ofPred_eq]
        by_cases h0 : i = 0
        · by_cases h1 : i + 1 = αs.length
          · right; right
            refine ⟨by simp [aV, h0, aE, Fact.src], by
              simp only [aE, Fact.tgt, aV]; rw [if_neg (by omega), if_pos h1], ?_⟩
            intro e' he' hs _
            rcases mem_Kskel.1 he' with rfl | rfl | he'
            · rfl
            · exact absurd hs.symm c_ne_vH
            · obtain ⟨x, hx⟩ := hS.src e' he'; exact absurd (hs.symm.trans hx) c_ne_vH
          · right; left
            exact ⟨i + 1, by omega, by omega, by simp [aV, h1]⟩
        · left
          exact ⟨i, by omega, hi, by simp [aV, h0, show i ≠ αs.length by omega]⟩
      · rw [Fg_gE, List.mem_toFinset, mem_gPath] at hg
        obtain ⟨i, hi, rfl⟩ := hg
        rw [Ig_gE]
        simp only [Fact.src, Fact.tgt, Set.mem_ofPred_eq]
        by_cases h0 : i = 0
        · by_cases h1 : i + 1 = γs.length
          · right; right
            refine ⟨by simp [gV, h0, gE, Fact.src], by
              simp only [gE, Fact.tgt, gV]; rw [if_neg (by omega), if_pos h1], ?_⟩
            intro e' he' _ ht
            rcases mem_Kskel.1 he' with rfl | rfl | he'
            · exact absurd ht d_ne_vH.symm
            · rfl
            · obtain ⟨x, hx⟩ := hS.tgt e' he'; exact absurd (ht.symm.trans hx) d_ne_vH
          · right; left
            exact ⟨i + 1, by omega, by omega, by simp [gV, h1]⟩
        · left
          exact ⟨i, by omega, hi, by simp [gV, h0, show i ≠ γs.length by omega]⟩
      · rw [Fg_H hS he, List.mem_toFinset] at hg
        rw [Ig_H hS he]
        rcases (gadget_facts hg).2.2.1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h))
    (by
      intro e he
      rcases mem_Kskel.1 he with rfl | rfl | he
      · exact c_ne_vH
      · exact fun h => d_ne_vH h.symm
      · exact hS.loop e he)

end DB

end Proof
