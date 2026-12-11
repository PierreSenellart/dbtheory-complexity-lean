import Proof.MSim2

open FirstOrder Language Structure DescriptiveComplexity Problem Spec
open Classical

set_option linter.unusedSectionVars false

namespace Mem

variable {q : Param} {A : Type} [(L q).Structure A] [Inhabited A]

theorem fr_rest {ρ : MSt q A} {s : State q A} (h : Enc ρ s) {pre : List (Frame q A)}
    {F : Frame q A} (hs : s.1 = pre ++ [F]) (σ2 : Prog q) (j2 : Fin (σ2.1.body.length + 1))
    (z : Fin (NN q) → A) :
    (FrR ρ σ2 j2 z ∧ ¬(σ2 = F.σ ∧ z = F.y)) ↔ ∃ G ∈ pre, G.σ = σ2 ∧ G.j = j2.val ∧ G.y = z := by
  have hnd := h.nodup; rw [hs] at hnd
  rw [h.fr, hs]
  constructor
  · rintro ⟨⟨G, hG, h1, h2, h3⟩, hne⟩
    rcases List.mem_append.mp hG with hG | hG
    · exact ⟨G, hG, h1, h2, h3⟩
    · simp at hG; subst hG; exact absurd ⟨h1.symm, h3.symm⟩ hne
  · rintro ⟨G, hG, h1, h2, h3⟩
    refine ⟨⟨G, List.mem_append_left _ hG, h1, h2, h3⟩, fun ⟨e1, e2⟩ => ?_⟩
    exact same_ne_of_pre hnd hG ⟨h1.trans e1, h3.trans e2⟩

theorem enc_anc_iff {ρ : MSt q A} {s : State q A} (h : Enc ρ s) (σ1 σ2 : Prog q)
    (z1 z2 : Fin (NN q) → A) : AncR ρ σ1 σ2 z1 z2 ↔ AncIdx s.1 σ1 σ2 z1 z2 := h.anc _ _ _ _

theorem sy_next (pre : List (Frame q A)) (F : Frame q A) :
    (pre ++ [F.next]).map (fun G => (G.σ, G.y)) = (pre ++ [F]).map (fun G => (G.σ, G.y)) := by
  simp [Frame.next]

theorem mem_frame_iff {ρ : MSt q A} {s : State q A} (h : Enc ρ s) (σ1 : Prog q)
    (z1 : Fin (NN q) → A) : (∃ H ∈ s.1, H.σ = σ1 ∧ H.y = z1) ↔ ∃ j1, FrR ρ σ1 j1 z1 := by
  constructor
  · rintro ⟨H, hH, rfl, rfl⟩; exact ⟨_, fr_of_mem h hH⟩
  · rintro ⟨j1, hj1⟩
    obtain ⟨H, hH, e1, -, e3⟩ := (h.fr _ _ _).mp hj1
    exact ⟨H, hH, e1, e3⟩

variable {N : ℕ} {e : Fin N → A}

/-- **Forward simulation**: a relational step is a step of the machine. -/
theorem sim_fwd [Finite A] (he : BinEnum (LeRel q) (IsPos q) e) {ρ ρ' : MSt q A}
    {s : State q A} (h : Enc ρ s) (hst : RStep ρ ρ') :
    ∃ s', Enc ρ' s' ∧ AStep q (sInst q A) s s' := by
  obtain ⟨σ, j, y, hfr, htop, hcase⟩ := hst
  obtain ⟨F, hF, e1, e2, e3⟩ := (h.fr σ j y).mp hfr
  subst e1 e3
  have hs := top_last h hF htop
  set pre := s.1.dropLast with hpre
  have hnd := h.nodup; rw [hs] at hnd
  have hmem : ∀ G ∈ pre, G ∈ s.1 := fun G hG => by rw [hs]; exact List.mem_append_left _ hG
  rcases hcase with ⟨hj, hpop⟩ | ⟨hj, ⟨hidb, hpush⟩ | ⟨hnidb, hleaf⟩⟩
  · -- pop
    obtain ⟨hfr', hanc', hcnt'⟩ := hpop
    refine ⟨(pre, s.2), ⟨fun G hG => h.bound G (hmem G hG), ?_, fun σ2 j2 z => ?_,
      fun σ1 σ2 z1 z2 => ?_, fun p c x hc => h.cpos p c x ((hcnt' p c x).mp hc), fun p c => ?_,
      h.csupp⟩, pre, F, hs, Or.inl ⟨by omega, rfl, rfl⟩⟩
    · rw [List.map_append] at hnd; exact (List.nodup_append.mp hnd).1
    · rw [hfr']; exact fr_rest h hs σ2 j2 z
    · rw [hanc', enc_anc_iff h, hs, ancIdx_snoc]
      constructor
      · rintro ⟨h1 | ⟨e1, e2, -⟩, hne⟩
        · exact h1
        · exact absurd ⟨e1, e2⟩ hne
      · intro h1
        refine ⟨Or.inl h1, fun ⟨f1, f2⟩ => ?_⟩
        obtain ⟨k1, k2, hk1, hk2, hlt, -, -, g1, g2⟩ := h1
        exact same_ne_of_pre hnd (List.getElem_mem hk2) ⟨g1.trans f1, g2.trans f2⟩
    · rw [← h.cval p c]; exact binNum_congr fun x => hcnt' p c x
  · -- push
    obtain ⟨σ', y', hfe, hbase, hnot, hfr', hanc', hcnt'⟩ := hpush
    let F' : Frame q A := ⟨σ', y', 0⟩
    have ha : F.σ.1.body[F.j]? = some (F.σ.1.body[j.val]) := by
      rw [e2]; exact List.getElem?_eq_getElem hj
    have hnot' : ginst F.h (F.σ.1.body[j.val]) ∉ s.1.map Frame.fact := by
      intro hm
      obtain ⟨G, hG, hGf⟩ := List.mem_map.mp hm
      exact hnot G.σ _ G.y (fr_of_mem h hG) hGf
    refine ⟨(pre ++ [F.next, F'], s.2), ⟨?_, ?_, fun σ2 j2 z => ?_, fun σ1 σ2 z1 z2 => ?_,
      fun p c x hc => h.cpos p c x ((hcnt' p c x).mp hc), fun p c => ?_, h.csupp⟩,
      pre, F, hs, Or.inr ⟨_, ha, Or.inl ⟨hidb, hbase, hnot', F', rfl, hfe, rfl, rfl⟩⟩⟩
    · intro G hG
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hG
      rcases hG with hG | rfl | rfl
      · exact h.bound G (hmem G hG)
      · simp only [Frame.next]; omega
      · simp [F']
    · have : (pre ++ [F.next, F']).map Frame.fact = (pre ++ [F]).map Frame.fact ++ [F'.fact] := by
        simp
      rw [this, List.nodup_append]
      refine ⟨hnd, by simp, ?_⟩
      intro a ha b hb hab
      simp only [List.mem_singleton] at hb
      subst hb
      rw [← hs] at ha
      rw [hab] at ha
      exact hnot' (by rw [← inst_def]; rw [← hfe]; exact ha)
    · rw [hfr', fr_rest h hs σ2 j2 z]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (⟨G, hG, h1⟩ | ⟨f1, f2, f3⟩ | ⟨f1, f2, f3⟩)
        · exact ⟨G, Or.inl hG, h1⟩
        · exact ⟨F.next, Or.inr (Or.inl rfl), f1.symm, by simp [Frame.next, f2, e2], f3.symm⟩
        · exact ⟨F', Or.inr (Or.inr rfl), f1.symm, f2.symm, f3.symm⟩
      · rintro ⟨G, hG | rfl | rfl, f1, f2, f3⟩
        · exact Or.inl ⟨G, hG, f1, f2, f3⟩
        · exact Or.inr (Or.inl ⟨f1.symm, by simp [Frame.next] at f2; omega, f3.symm⟩)
        · exact Or.inr (Or.inr ⟨f1.symm, f2.symm, f3.symm⟩)
    · show AncR ρ' σ1 σ2 z1 z2 ↔ AncIdx (pre ++ [F.next, F']) σ1 σ2 z1 z2
      rw [hanc', enc_anc_iff h, show pre ++ [F.next, F'] = (pre ++ [F.next]) ++ [F'] by simp,
        ancIdx_snoc, ancIdx_congr (sy_next pre F), ← hs, ← mem_frame_iff h]
      have : (∃ H ∈ pre ++ [F.next], H.σ = σ1 ∧ H.y = z1) ↔ ∃ H ∈ s.1, H.σ = σ1 ∧ H.y = z1 := by
        rw [hs]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨H, hH | rfl, h1, h2⟩
          · exact ⟨H, Or.inl hH, h1, h2⟩
          · exact ⟨F, Or.inr rfl, h1, h2⟩
        · rintro ⟨H, hH | rfl, h1, h2⟩
          · exact ⟨H, Or.inl hH, h1, h2⟩
          · exact ⟨H.next, Or.inr rfl, h1, h2⟩
      rw [this]
    · rw [← h.cval p c]; exact binNum_congr fun x => hcnt' p c x
  · -- leaf
    obtain ⟨hdb, hbag, hbase, ⟨x0, hx0, hcf⟩, hfr', hanc', hcnt'⟩ := hleaf
    set a := F.σ.1.body[j.val] with ha_def
    set β := instN F.σ F.y a with hβ
    have ha : F.σ.1.body[F.j]? = some a := by rw [e2]; exact List.getElem?_eq_getElem hj
    obtain ⟨hp, c0, hc0, hcx0⟩ := hcf
    have hβeq : (⟨β.pred, List.ofFn c0⟩ : GFact A) = β := by
      rw [hc0]
    have hval : binNum (LeRel q) (IsPos q) (CntR ρ ⟨β.pred, hp⟩ c0) = s.2 β := by
      rw [h.cval]; exact congrArg s.2 hβeq
    have hposβ : 0 < s.2 β := hval ▸ binNum_pos he hx0 hcx0
    have hvalF : binNum (LeRel q) (IsPos q) (CntF ρ β) = s.2 β := by
      rw [← hval]; exact binNum_congr fun x => CntF_iff hp hc0 x
    refine ⟨(pre ++ [F.next], Function.update s.2 β (s.2 β - 1)), ⟨?_, ?_, fun σ2 j2 z => ?_,
      fun σ1 σ2 z1 z2 => ?_, fun p c x hc => ?_, fun p c => ?_, fun γ hγ => ?_⟩,
      pre, F, hs, Or.inr ⟨a, ha, Or.inr ⟨hnidb, hbase, hdb, hbag, hposβ, rfl, rfl⟩⟩⟩
    · intro G hG
      simp only [List.mem_append, List.mem_singleton] at hG
      rcases hG with hG | rfl
      · exact h.bound G (hmem G hG)
      · simp only [Frame.next]; omega
    · have : (pre ++ [F.next]).map Frame.fact = (pre ++ [F]).map Frame.fact := by simp
      rw [this]; exact hnd
    · rw [hfr', fr_rest h hs σ2 j2 z]
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro (⟨G, hG, h1⟩ | ⟨f1, f2, f3⟩)
        · exact ⟨G, Or.inl hG, h1⟩
        · exact ⟨F.next, Or.inr rfl, f1.symm, by simp [Frame.next, f2, e2], f3.symm⟩
      · rintro ⟨G, hG | rfl, f1, f2, f3⟩
        · exact Or.inl ⟨G, hG, f1, f2, f3⟩
        · exact Or.inr ⟨f1.symm, by simp [Frame.next] at f2; omega, f3.symm⟩
    · show AncR ρ' σ1 σ2 z1 z2 ↔ AncIdx (pre ++ [F.next]) σ1 σ2 z1 z2
      rw [hanc', enc_anc_iff h, ancIdx_congr (sy_next pre F), ← hs]
    · rcases (hcnt' p c x).mp hc with ⟨-, hd⟩ | ⟨-, hc'⟩
      · exact hd.1
      · exact h.cpos p c x hc'
    · show binNum _ _ (CntR ρ' p c) = Function.update s.2 β (s.2 β - 1) ⟨p.1, List.ofFn c⟩
      by_cases hpc : p.1 = β.pred ∧ List.ofFn c = β.args
      · have hγ : (⟨p.1, List.ofFn c⟩ : GFact A) = β := by
          show _ = (⟨β.pred, β.args⟩ : GFact A)
          simp only [GFact.mk.injEq]; exact hpc
        rw [hγ, Function.update_self]
        rw [binNum_congr (b' := Dec (LeRel q) (IsPos q) (CntF ρ β)) fun x => by
          rw [hcnt' p c x]
          exact ⟨fun h => h.elim (fun h => h.2) (fun h => absurd hpc h.1),
            fun h => Or.inl ⟨hpc, h⟩⟩]
        rw [binNum_dec he (hvalF ▸ hposβ), hvalF]
      · have hγ : (⟨p.1, List.ofFn c⟩ : GFact A) ≠ β := by
          intro he'; apply hpc; rw [← he']; exact ⟨rfl, rfl⟩
        rw [Function.update_of_ne hγ, ← h.cval p c]
        exact binNum_congr fun x => by
          rw [hcnt' p c x]
          exact ⟨fun h => h.elim (fun h => absurd h.1 hpc) (fun h => h.2),
            fun h => Or.inr ⟨hpc, h⟩⟩
    · change Function.update s.2 β (s.2 β - 1) γ ≠ 0 at hγ
      apply h.csupp
      intro h0
      by_cases hγβ : γ = β
      · subst hγβ; rw [Function.update_self] at hγ; omega
      · rw [Function.update_of_ne hγβ] at hγ; exact hγ h0

end Mem
