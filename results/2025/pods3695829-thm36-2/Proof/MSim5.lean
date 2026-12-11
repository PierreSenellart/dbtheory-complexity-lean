import Proof.MSim4

open FirstOrder Language Structure DescriptiveComplexity Problem Spec
open Classical

set_option linter.unusedSectionVars false

namespace Mem

variable {q : Param} {A : Type} [(L q).Structure A] [Inhabited A] {N : ℕ} {e : Fin N → A}

section Iff

variable {ρ : MSt q A} {s : State q A} (h : Enc ρ s) {pre : List (Frame q A)} {F : Frame q A}
  (hs : s.1 = pre ++ [F])
include h hs

theorem fr_push_iff (F' : Frame q A) (σ2 : Prog q) (j2 : Fin (σ2.1.body.length + 1))
    (z : Fin (NN q) → A) :
    (∃ G ∈ pre ++ [F.next, F'], G.σ = σ2 ∧ G.j = j2.val ∧ G.y = z) ↔
      (FrR ρ σ2 j2 z ∧ ¬(σ2 = F.σ ∧ z = F.y)) ∨ (σ2 = F.σ ∧ j2.val = F.j + 1 ∧ z = F.y) ∨
        (σ2 = F'.σ ∧ j2.val = F'.j ∧ z = F'.y) := by
  rw [fr_rest h hs σ2 j2 z]
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨G, hG | rfl | rfl, f1, f2, f3⟩
    · exact Or.inl ⟨G, hG, f1, f2, f3⟩
    · exact Or.inr (Or.inl ⟨f1.symm, by simp [Frame.next] at f2; omega, f3.symm⟩)
    · exact Or.inr (Or.inr ⟨f1.symm, f2.symm, f3.symm⟩)
  · rintro (⟨G, hG, h1⟩ | ⟨f1, f2, f3⟩ | ⟨f1, f2, f3⟩)
    · exact ⟨G, Or.inl hG, h1⟩
    · exact ⟨F.next, Or.inr (Or.inl rfl), f1.symm, by simp [Frame.next, f2], f3.symm⟩
    · exact ⟨F', Or.inr (Or.inr rfl), f1.symm, f2.symm, f3.symm⟩

theorem fr_leaf_iff (σ2 : Prog q) (j2 : Fin (σ2.1.body.length + 1)) (z : Fin (NN q) → A) :
    (∃ G ∈ pre ++ [F.next], G.σ = σ2 ∧ G.j = j2.val ∧ G.y = z) ↔
      (FrR ρ σ2 j2 z ∧ ¬(σ2 = F.σ ∧ z = F.y)) ∨ (σ2 = F.σ ∧ j2.val = F.j + 1 ∧ z = F.y) := by
  rw [fr_rest h hs σ2 j2 z]
  simp only [List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨G, hG | rfl, f1, f2, f3⟩
    · exact Or.inl ⟨G, hG, f1, f2, f3⟩
    · exact Or.inr ⟨f1.symm, by simp [Frame.next] at f2; omega, f3.symm⟩
  · rintro (⟨G, hG, h1⟩ | ⟨f1, f2, f3⟩)
    · exact ⟨G, Or.inl hG, h1⟩
    · exact ⟨F.next, Or.inr rfl, f1.symm, by simp [Frame.next, f2], f3.symm⟩

theorem anc_pop_iff (σ1 σ2 : Prog q) (z1 z2 : Fin (NN q) → A) :
    AncIdx pre σ1 σ2 z1 z2 ↔ AncR ρ σ1 σ2 z1 z2 ∧ ¬(σ2 = F.σ ∧ z2 = F.y) := by
  have hnd := h.nodup; rw [hs] at hnd
  rw [enc_anc_iff h, hs, ancIdx_snoc]
  constructor
  · intro h1
    refine ⟨Or.inl h1, fun ⟨f1, f2⟩ => ?_⟩
    obtain ⟨k1, k2, hk1, hk2, hlt, -, -, g1, g2⟩ := h1
    exact same_ne_of_pre hnd (List.getElem_mem hk2) ⟨g1.trans f1, g2.trans f2⟩
  · rintro ⟨h1 | ⟨e1, e2, -⟩, hne⟩
    · exact h1
    · exact absurd ⟨e1, e2⟩ hne

theorem anc_push_iff (F' : Frame q A) (σ1 σ2 : Prog q) (z1 z2 : Fin (NN q) → A) :
    AncIdx (pre ++ [F.next, F']) σ1 σ2 z1 z2 ↔ AncR ρ σ1 σ2 z1 z2 ∨
      (σ2 = F'.σ ∧ z2 = F'.y ∧ ∃ j1, FrR ρ σ1 j1 z1) := by
  rw [enc_anc_iff h, show pre ++ [F.next, F'] = (pre ++ [F.next]) ++ [F'] by simp,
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

theorem anc_leaf_iff (σ1 σ2 : Prog q) (z1 z2 : Fin (NN q) → A) :
    AncIdx (pre ++ [F.next]) σ1 σ2 z1 z2 ↔ AncR ρ σ1 σ2 z1 z2 := by
  rw [enc_anc_iff h, ancIdx_congr (sy_next pre F), ← hs]

end Iff

end Mem

namespace Mem

variable {q : Param} {A : Type} [(L q).Structure A] [Inhabited A] {N : ℕ} {e : Fin N → A}

/-- **Backward simulation**: a step of the machine is a relational step. -/
theorem sim_bwd [Finite A] (he : BinEnum (LeRel q) (IsPos q) e) {ρ : MSt q A}
    {s s' : State q A} (h : Enc ρ s) (hst : AStep q (sInst q A) s s') :
    Enc (canon e s') s' ∧ RStep ρ (canon e s') := by
  obtain ⟨pre, F, hs, hcase⟩ := hst
  have hnd := h.nodup; rw [hs] at hnd
  have hF : F ∈ s.1 := by rw [hs]; simp
  have hmem : ∀ G ∈ pre, G ∈ s.1 := fun G hG => by rw [hs]; exact List.mem_append_left _ hG
  have hFb := h.bound F hF
  have hfr := fr_of_mem h hF
  have htop := top_of_last h hs
  have hlt := enc_lt he h
  rcases hcase with ⟨hj, hs1, hs2⟩ | ⟨a, ha, hpush | hleaf⟩
  · -- pop
    refine ⟨enc_canon he s' (fun G hG => h.bound G (hmem G (hs1 ▸ hG)))
      (by rw [hs1]; rw [List.map_append] at hnd; exact (List.nodup_append.mp hnd).1)
      (fun γ hγ => h.csupp γ (hs2 ▸ hγ)) (fun γ => hs2 ▸ hlt γ), F.σ, _, F.y, hfr, htop,
      Or.inl ⟨hj, fun σ2 j2 z => ?_, fun σ1 σ2 z1 z2 => ?_, fun p c x => ?_⟩⟩
    · rw [canon_fr, hs1]; exact (fr_rest h hs σ2 j2 z).symm
    · rw [canon_anc, hs1]; exact anc_pop_iff h hs σ1 σ2 z1 z2
    · rw [canon_cnt, hs2, ← canon_cnt (e := e)]; exact canon_cnt_iff he h p c x
  · -- push
    obtain ⟨hidb, hbase, hnot, F', hF'j, hF'f, hs1, hs2⟩ := hpush
    have hjlt : F.j < F.σ.1.body.length := (List.getElem?_eq_some_iff.mp ha).1
    have haeq : F.σ.1.body[F.j] = a := (List.getElem?_eq_some_iff.mp ha).2
    refine ⟨enc_canon he s' ?_ ?_ (fun γ hγ => h.csupp γ (hs2 ▸ hγ)) (fun γ => hs2 ▸ hlt γ),
      F.σ, ⟨F.j, by omega⟩, F.y, hfr, htop, Or.inr ⟨hjlt, Or.inl ⟨by rw [haeq]; exact hidb, ?_⟩⟩⟩
    · intro G hG
      rw [hs1] at hG
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hG
      rcases hG with hG | rfl | rfl
      · exact h.bound G (hmem G hG)
      · simp only [Frame.next]; omega
      · simp [hF'j]
    · rw [hs1]
      have : (pre ++ [F.next, F']).map Frame.fact = (pre ++ [F]).map Frame.fact ++ [F'.fact] := by
        simp
      rw [this, List.nodup_append]
      refine ⟨hnd, by simp, ?_⟩
      intro b hb c hc hbc
      simp only [List.mem_singleton] at hc
      subst hc
      rw [← hs, hbc, hF'f] at hb
      exact hnot hb
    · simp only [haeq]
      refine ⟨F'.σ, F'.y, hF'f, hbase, fun σ2 j2 z hz hfe => ?_, fun σ2 j2 z => ?_,
        fun σ1 σ2 z1 z2 => ?_, fun p c x => ?_⟩
      · obtain ⟨G, hG, g1, -, g3⟩ := (h.fr _ _ _).mp hz
        apply hnot
        rw [← g1, ← g3] at hfe
        exact List.mem_map.mpr ⟨G, hG, hfe⟩
      · rw [canon_fr, hs1, fr_push_iff h hs F' σ2 j2 z, hF'j]
      · rw [canon_anc, hs1]; exact anc_push_iff h hs F' σ1 σ2 z1 z2
      · rw [canon_cnt, hs2, ← canon_cnt (e := e)]; exact canon_cnt_iff he h p c x
  · -- leaf
    obtain ⟨hnidb, hbase, hdb, hbag, hpos, hs1, hs2⟩ := hleaf
    have hjlt : F.j < F.σ.1.body.length := (List.getElem?_eq_some_iff.mp ha).1
    have haeq : F.σ.1.body[F.j] = a := (List.getElem?_eq_some_iff.mp ha).2
    set β := ginst F.h a with hβ
    have hupd : ∀ γ, s'.2 γ ≤ s.2 γ := by
      intro γ; rw [hs2]
      by_cases hγ : γ = β
      · subst hγ; rw [Function.update_self]; omega
      · rw [Function.update_of_ne hγ]
    obtain ⟨hp, hl⟩ := h.csupp β (by omega)
    let c0 : Fin (arity q β.pred) → A := fun i => β.args.get (Fin.cast hl.symm i)
    have hc0 : List.ofFn c0 = β.args :=
      List.ext_getElem (by simp [hl]) (fun n h1 h2 => by simp [c0])
    have hβeq : (⟨β.pred, List.ofFn c0⟩ : GFact A) = β := by rw [hc0]
    have hval : binNum (LeRel q) (IsPos q) (CntR ρ ⟨β.pred, hp⟩ c0) = s.2 β := by
      rw [h.cval]; exact congrArg s.2 hβeq
    have hvalF : binNum (LeRel q) (IsPos q) (CntF ρ β) = s.2 β := by
      rw [← hval]; exact binNum_congr fun x => CntF_iff hp hc0 x
    refine ⟨enc_canon he s' ?_ ?_ (fun γ hγ => h.csupp γ (by have := hupd γ; omega))
      (fun γ => lt_of_le_of_lt (hupd γ) (hlt γ)),
      F.σ, ⟨F.j, by omega⟩, F.y, hfr, htop, Or.inr ⟨hjlt, Or.inr ⟨by rw [haeq]; exact hnidb, ?_⟩⟩⟩
    · intro G hG
      rw [hs1] at hG
      simp only [List.mem_append, List.mem_singleton] at hG
      rcases hG with hG | rfl
      · exact h.bound G (hmem G hG)
      · simp only [Frame.next]; omega
    · rw [hs1]
      have : (pre ++ [F.next]).map Frame.fact = (pre ++ [F]).map Frame.fact := by simp
      rw [this]; exact hnd
    · simp only [haeq]
      obtain ⟨x0, hx0, hb0⟩ := exists_bit he (hval ▸ hpos : 0 < binNum (LeRel q) (IsPos q)
        (CntR ρ ⟨β.pred, hp⟩ c0))
      refine ⟨hdb, hbag, hbase, ⟨x0, hx0, ⟨hp, c0, hc0, hb0⟩⟩, fun σ2 j2 z => ?_,
        fun σ1 σ2 z1 z2 => ?_, fun p c x => ?_⟩
      · rw [canon_fr, hs1, fr_leaf_iff h hs σ2 j2 z]
      · rw [canon_anc, hs1]; exact anc_leaf_iff h hs σ1 σ2 z1 z2
      · show CntR (canon e s') p c x ↔ ((p.1 = β.pred ∧ List.ofFn c = β.args) ∧
          Dec (LeRel q) (IsPos q) (CntF ρ β) x) ∨
          (¬(p.1 = β.pred ∧ List.ofFn c = β.args) ∧ CntR ρ p c x)
        by_cases hpc : p.1 = β.pred ∧ List.ofFn c = β.args
        · have hγ : (⟨p.1, List.ofFn c⟩ : GFact A) = β := by
            show _ = (⟨β.pred, β.args⟩ : GFact A)
            simp only [GFact.mk.injEq]; exact hpc
          have hdec := binNum_dec he (hvalF ▸ hpos)
          rw [canon_cnt, hs2, hγ, Function.update_self]
          constructor
          · rintro ⟨i, rfl, hb⟩
            refine Or.inl ⟨hpc, ?_⟩
            rw [bit_iff_testBit he (Dec (LeRel q) (IsPos q) (CntF ρ β)) i, hdec, hvalF]; exact hb
          · rintro (⟨-, hd⟩ | ⟨hn, -⟩)
            · obtain ⟨i, rfl⟩ := (he.posn_iff x).mp hd.1
              refine ⟨i, rfl, ?_⟩
              rw [← hvalF, ← hdec]; exact (bit_iff_testBit he _ i).mp hd
            · exact absurd hpc hn
        · have hγ : (⟨p.1, List.ofFn c⟩ : GFact A) ≠ β := by
            intro he'; apply hpc; rw [← he']; exact ⟨rfl, rfl⟩
          rw [canon_cnt, hs2, Function.update_of_ne hγ, ← canon_cnt (e := e) s p c x,
            canon_cnt_iff he h p c x]
          exact ⟨fun h => Or.inr ⟨hpc, h⟩, fun h => h.elim (fun h => absurd h.1 hpc) (fun h => h.2)⟩

end Mem
