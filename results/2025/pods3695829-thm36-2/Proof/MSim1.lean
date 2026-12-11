import Proof.MRel

open FirstOrder Language Structure DescriptiveComplexity Problem Spec
open Classical

set_option linter.unusedSectionVars false

namespace Mem

variable {q : Param} {A : Type} [(L q).Structure A] [Inhabited A]

theorem fact_def (F : Frame q A) : factN F.σ F.y = F.fact := rfl
theorem inst_def (F : Frame q A) (a : RAtom) : instN F.σ F.y a = ginst F.h a := rfl

theorem fr_of_mem {ρ : MSt q A} {s : State q A} (h : Enc ρ s) {G : Frame q A} (hG : G ∈ s.1) :
    FrR ρ G.σ ⟨G.j, Nat.lt_succ_of_le (h.bound G hG)⟩ G.y :=
  (h.fr _ _ _).mpr ⟨G, hG, rfl, rfl, rfl⟩

theorem fact_ne_of_pre {pre : List (Frame q A)} {F G : Frame q A}
    (hnd : ((pre ++ [F]).map Frame.fact).Nodup) (hG : G ∈ pre) : G.fact ≠ F.fact := by
  intro he
  rw [List.map_append, List.nodup_append] at hnd
  exact hnd.2.2 _ (List.mem_map_of_mem hG) _ (by simp) he

theorem same_ne_of_pre {pre : List (Frame q A)} {F G : Frame q A}
    (hnd : ((pre ++ [F]).map Frame.fact).Nodup) (hG : G ∈ pre) : ¬ (G.σ = F.σ ∧ G.y = F.y) := by
  rintro ⟨h1, h2⟩
  apply fact_ne_of_pre hnd hG
  rw [← fact_def, ← fact_def, h1, h2]

/-- The top frame is the last one. -/
theorem top_last {ρ : MSt q A} {s : State q A} (h : Enc ρ s) {F : Frame q A} (hF : F ∈ s.1)
    (htop : ∀ σ2 y2, ¬ AncR ρ F.σ σ2 F.y y2) : s.1 = s.1.dropLast ++ [F] := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hF
  have hlast : k + 1 = s.1.length := by
    by_contra hne
    have hk2 : s.1.length - 1 < s.1.length := by omega
    exact htop _ _ ((h.anc _ _ _ _).mpr ⟨k, s.1.length - 1, hk, hk2, by omega, rfl, rfl, rfl, rfl⟩)
  conv_lhs => rw [← List.dropLast_append_getLast (List.ne_nil_of_mem hF)]
  congr 2
  rw [List.getLast_eq_getElem]
  congr 1; omega

theorem getElem_pre {pre : List (Frame q A)} {F : Frame q A} {k : ℕ} (hk : k < pre.length)
    (hk' : k < (pre ++ [F]).length) : (pre ++ [F])[k] = pre[k] := List.getElem_append_left hk

/-- Removing the last frame. -/
theorem fr_pop {ρ ρ' : MSt q A} {s : State q A} (h : Enc ρ s) {pre : List (Frame q A)}
    {F : Frame q A} (hs : s.1 = pre ++ [F])
    (hfr : ∀ σ2 j2 z, FrR ρ' σ2 j2 z ↔ FrR ρ σ2 j2 z ∧ ¬(σ2 = F.σ ∧ z = F.y)) :
    ∀ σ2 j2 z, FrR ρ' σ2 j2 z ↔ ∃ G ∈ pre, G.σ = σ2 ∧ G.j = j2.val ∧ G.y = z := by
  have hnd := h.nodup; rw [hs] at hnd
  intro σ2 j2 z
  rw [hfr, h.fr, hs]
  constructor
  · rintro ⟨⟨G, hG, h1, h2, h3⟩, hne⟩
    rcases List.mem_append.mp hG with hG | hG
    · exact ⟨G, hG, h1, h2, h3⟩
    · simp at hG; subst hG; exact absurd ⟨h1.symm, h3.symm⟩ hne
  · rintro ⟨G, hG, h1, h2, h3⟩
    refine ⟨⟨G, List.mem_append_left _ hG, h1, h2, h3⟩, fun ⟨e1, e2⟩ => ?_⟩
    exact same_ne_of_pre hnd hG ⟨h1.trans e1, h3.trans e2⟩

theorem anc_pop {ρ ρ' : MSt q A} {s : State q A} (h : Enc ρ s) {pre : List (Frame q A)}
    {F : Frame q A} (hs : s.1 = pre ++ [F])
    (hanc : ∀ σ1 σ2 z1 z2, AncR ρ' σ1 σ2 z1 z2 ↔ AncR ρ σ1 σ2 z1 z2 ∧ ¬(σ2 = F.σ ∧ z2 = F.y)) :
    ∀ σ1 σ2 z1 z2, AncR ρ' σ1 σ2 z1 z2 ↔ ∃ (k1 k2 : ℕ) (h1 : k1 < pre.length)
      (h2 : k2 < pre.length), k1 < k2 ∧ pre[k1].σ = σ1 ∧ pre[k1].y = z1 ∧
        pre[k2].σ = σ2 ∧ pre[k2].y = z2 := by
  have hnd := h.nodup; rw [hs] at hnd
  intro σ1 σ2 z1 z2
  rw [hanc, h.anc]
  constructor
  · rintro ⟨⟨k1, k2, hk1, hk2, hlt, e1, e2, e3, e4⟩, hne⟩
    simp only [hs] at hk1 hk2 e1 e2 e3 e4
    have hk2' : k2 < pre.length := by
      by_contra hc
      have : k2 = pre.length := by simp at hk2; omega
      subst this
      simp at e3 e4
      exact hne ⟨e3.symm, e4.symm⟩
    refine ⟨k1, k2, by omega, hk2', hlt, ?_, ?_, ?_, ?_⟩
    · rwa [List.getElem_append_left (by omega)] at e1
    · rwa [List.getElem_append_left (by omega)] at e2
    · rwa [List.getElem_append_left hk2'] at e3
    · rwa [List.getElem_append_left hk2'] at e4
  · rintro ⟨k1, k2, hk1, hk2, hlt, e1, e2, e3, e4⟩
    refine ⟨⟨k1, k2, by rw [hs]; simp; omega, by rw [hs]; simp; omega, hlt, ?_, ?_, ?_, ?_⟩,
      fun ⟨f1, f2⟩ => ?_⟩
    · simp only [hs]; rw [List.getElem_append_left hk1]; exact e1
    · simp only [hs]; rw [List.getElem_append_left hk1]; exact e2
    · simp only [hs]; rw [List.getElem_append_left hk2]; exact e3
    · simp only [hs]; rw [List.getElem_append_left hk2]; exact e4
    · exact same_ne_of_pre hnd (List.getElem_mem hk2) ⟨e3.trans f1, e4.trans f2⟩

end Mem
