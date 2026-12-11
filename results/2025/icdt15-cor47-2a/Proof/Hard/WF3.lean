import Proof.Hard.WF2

/-!
# Hardness, part 9: arguments of atoms and facts
-/

namespace HWF

open Classical DescriptiveComplexity FirstOrder Language Structure Grid Tile HSpec Spec HInterp

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- The index kind of an argument position. -/
def posK (p : Fin 2) : IK := if p = 0 then .p0 else .p1

theorem posOf_posK (p : Fin 2) : posOf (posK p) = some p := by
  fin_cases p <;> rfl

theorem posK_of_posOf {k : IK} {p : Fin 2} (h : posOf k = some p) : k = posK p := by
  cases k <;> simp [posOf] at h <;> subst h <;> rfl

/-- Reading `ArgS` at an index of a known position. -/
theorem argS_iff {τ : OT} {w : Fin 4 → A} {k : IK} {τn : OT} {wn : Fin 4 → A} :
    ArgS τ w (.idx k) τn wn ↔ ∃ p ν o, posOf k = some p ∧ argSpec τ p = some (ν, o) ∧
      τn = .num ν ∧ ∀ c, o = some c → wn 0 = w (ix c) := by
  simp only [ArgS]
  rcases hp : posOf k with _ | p
  · simp
  · rcases hs : argSpec τ p with _ | ⟨ν, o⟩
    · simp [hs]
    · simp [hs]

theorem argS_not_idx {τ : OT} {w : Fin 4 → A} {τi τn : OT} {wn : Fin 4 → A}
    (h : ArgS τ w τi τn wn) : ∃ k, τi = .idx k := by
  cases τi <;> simp [ArgS] at h
  exact ⟨_, rfl⟩

theorem arg_sorts (a i n : Out A) (h : Arg a i n) :
    (QAtom a ∨ CAtom a ∨ Fct a) ∧ Idx i ∧ Num n := by
  rw [arg_iff] at h
  rw [qatom_iff, catom_iff, fct_iff, num_iff, idx_iff]
  obtain ⟨k, hk⟩ := argS_not_idx h
  rw [hk] at h
  obtain ⟨p, ν, o, -, hs, hn, -⟩ := argS_iff.mp h
  refine ⟨?_, by rw [hk]; trivial, by rw [hn]; trivial⟩
  revert hs; generalize a.1.1 = τ; intro hs
  cases τ <;> simp [argSpec] at hs <;> simp [OT.isQA, OT.isCA, OT.isFct]

theorem argSpec_jv {τ : OT} {p : Fin 2} {ν : NK} {o : Option ℕ}
    (h : argSpec τ p = some (ν, o)) : ν.np ≠ 0 → ∃ c, o = some c := by
  intro hν
  cases τ with
  | qa σ =>
    simp only [argSpec] at h; split_ifs at h; simp at h
    obtain ⟨rfl, rfl⟩ := h; simp [NK.np] at hν
  | ca σ f1 f2 =>
    simp only [argSpec] at h; split_ifs at h <;> simp at h <;> exact ⟨_, h.2.symm⟩
  | fj σ f1 f2 =>
    simp only [argSpec] at h; split_ifs at h <;> simp at h <;> exact ⟨_, h.2.symm⟩
  | fi σ x1 y1 x2 y2 cs =>
    simp only [argSpec] at h
    split_ifs at h with h1 h2 <;> simp at h <;> obtain ⟨rfl, rfl⟩ := h <;> simp [NK.np] at hν
  | _ => simp [argSpec] at h

theorem argSpec_np {τ : OT} {p : Fin 2} {ν : NK} {o : Option ℕ}
    (h : argSpec τ p = some (ν, o)) : ν.np ≤ 1 := by
  cases τ <;> simp only [argSpec] at h <;> (try split_ifs at h) <;> simp at h <;>
    (try obtain ⟨rfl, -⟩ := h) <;> (try split_ifs) <;> simp [NK.np]

theorem arg_fun (a i n n' : Out A) (h : Arg a i n) (h' : Arg a i n') : n = n' := by
  rw [arg_iff] at h h'
  obtain ⟨k, hk⟩ := argS_not_idx h
  rw [hk] at h h'
  obtain ⟨p, ν, o, hp, hs, hn, ho⟩ := argS_iff.mp h
  obtain ⟨p', ν', o', hp', hs', hn', ho'⟩ := argS_iff.mp h'
  rw [hp] at hp'
  cases hp'
  rw [hs] at hs'
  cases hs'
  apply out_ext (hn.trans hn'.symm)
  intro c hc
  rw [hn] at hc
  simp only [OT.np] at hc
  have hν : ν.np ≠ 0 := by omega
  obtain ⟨c', rfl⟩ := argSpec_jv hs hν
  have hc0 : c = 0 := by
    have := argSpec_np hs
    exact Fin.ext (by simp; omega)
  subst hc0
  rw [ho c' rfl, ho' c' rfl]

/-- The argument at a position of an atom exists. -/
theorem arg_exists (a : Out A) (p : Fin 2) {ν : NK} {o : Option ℕ}
    (hs : argSpec a.1.1 p = some (ν, o)) : ∃ n : Out A, Arg a (idxE (posK p) (m0 A)) n := by
  have hc := (condD_of a).2
  suffices ∃ τn wn, ∃ h : condD τn wn, ArgS a.1.1 a.1.2 (.idx (posK p)) τn wn by
    obtain ⟨τn, wn, h, h'⟩ := this
    exact ⟨mkE τn wn h, (arg_iff _ _ _).mpr h'⟩
  revert hs hc
  generalize a.1.1 = τ
  generalize a.1.2 = w
  intro hs hc
  simp only [argS_iff, posOf_posK]
  cases τ with
  | qa σ =>
    have h1 : p.1 < σ.ar := by by_contra hn; simp [argSpec, hn] at hs
    refine ⟨.num .xv, tupN 0 ![w 0, w 0, w 0, w 0], ⟨tupN_nrm _ _, trivial⟩, p, .xv, none,
      rfl, by simp [argSpec, h1], rfl, by simp⟩
  | ca σ f1 f2 =>
    have h1 : p.1 < σ.ar := by by_contra hn; simp [argSpec, hn] at hs
    have htile : WTTile (w (ix (σ.np + p.1))) := by
      fin_cases p
      · simpa using hc.2.2.1
      · have : σ.ar = 2 := by simp at h1; cases σ <;> simp_all [SK.ar]
        simpa using hc.2.2.2.1 this
    refine ⟨.num (.jv (if p = 0 then f1 else f2)), tupN 1 ![w (ix (σ.np + p.1)), w 0, w 0, w 0],
      ⟨tupN_nrm _ _, ⟨hc.2.1, ?_⟩⟩, p, .jv (if p = 0 then f1 else f2), some (σ.np + p.1),
      rfl, by simp [argSpec, h1], rfl, ?_⟩
    · rw [tupN_lt (by simp [NK.np])]; exact htile
    · intro c hcc
      simp at hcc
      subst hcc
      rw [tupN_lt (by simp [NK.np])]
      rfl
  | fj σ f1 f2 =>
    have h1 : p.1 < σ.ar := by by_contra hn; simp [argSpec, hn] at hs
    have hc' := hc.2
    have hle := SK.np_le σ
    have htile : WTTile (w (ix (1 + σ.np + p.1))) := by
      fin_cases p
      · have := hc'.2.2.1
        simp only [shift] at this
        convert this using 2
        ext; simp [ix]; omega
      · have h2 : σ.ar = 2 := by simp at h1; cases σ <;> simp_all [SK.ar]
        have := hc'.2.2.2.1 h2
        simp only [shift] at this
        convert this using 2
        ext; simp [ix]; omega
    refine ⟨.num (.jv (if p = 0 then f1 else f2)),
      tupN 1 ![w (ix (1 + σ.np + p.1)), w 0, w 0, w 0],
      ⟨tupN_nrm _ _, ⟨hc'.2.1, ?_⟩⟩, p, .jv (if p = 0 then f1 else f2), some (1 + σ.np + p.1),
      rfl, by simp [argSpec, h1], rfl, ?_⟩
    · rw [tupN_lt (by simp [NK.np])]; exact htile
    · intro c hcc
      simp at hcc
      subst hcc
      rw [tupN_lt (by simp [NK.np])]
      rfl
  | fi σ x1 y1 x2 y2 cs =>
    have h1 : p.1 < σ.ar := by by_contra hn; simp [argSpec, hn] at hs
    refine ⟨.num (if p = 0 then .iv x1 y1 else .iv x2 y2), tupN 0 ![w 0, w 0, w 0, w 0],
      ⟨?_, ?_⟩, p, (if p = 0 then .iv x1 y1 else .iv x2 y2), none, rfl, by simp [argSpec, h1],
      rfl, by simp⟩
    · intro k _
      simp only [tupN, Nat.not_lt_zero, if_false]
      exact m0_min
    · split_ifs <;> exact ⟨w 0, hc.1⟩
  | _ => simp [argSpec] at hs

theorem key_p1_lt {k : IK} (h : k.key < IK.p1.key) : k = .p0 := by
  apply IK.key_inj
  simp only [IK.key] at h ⊢
  omega

theorem argSpec_zero {τ : OT} {x : NK × Option ℕ} (h : argSpec τ 1 = some x) :
    ∃ y, argSpec τ 0 = some y := by
  cases τ with
  | qa σ =>
    have h1 : (1 : Fin 2).1 < σ.ar := by by_contra hn; simp [argSpec] at h; simp at hn; omega
    exact ⟨_, if_pos (by simp at h1 ⊢; omega)⟩
  | ca σ f1 f2 =>
    have h1 : (1 : Fin 2).1 < σ.ar := by by_contra hn; simp [argSpec] at h; simp at hn; omega
    exact ⟨_, if_pos (by simp at h1 ⊢; omega)⟩
  | fj σ f1 f2 =>
    have h1 : (1 : Fin 2).1 < σ.ar := by by_contra hn; simp [argSpec] at h; simp at hn; omega
    exact ⟨_, if_pos (by simp at h1 ⊢; omega)⟩
  | fi σ x1 y1 x2 y2 cs =>
    have h1 : (1 : Fin 2).1 < σ.ar := by by_contra hn; simp [argSpec] at h; simp at hn; omega
    exact ⟨_, if_pos (by simp at h1 ⊢; omega)⟩
  | _ => simp [argSpec] at h

theorem arg_down (a i n j : Out A) (h : Arg a i n) (hj : Lt j i) : ∃ n' : Out A, Arg a j n' := by
  rw [arg_iff] at h
  rw [lt_iff] at hj
  obtain ⟨k, hk⟩ := argS_not_idx h
  rw [hk] at h hj
  obtain ⟨p, ν, o, hp, hs, -, -⟩ := argS_iff.mp h
  have hkp := posK_of_posOf hp
  obtain ⟨k', hk'⟩ : ∃ k', j.1.1 = .idx k' := by
    revert hj; generalize j.1.1 = τ; intro hj; cases τ <;> simp [LtS] at hj; exact ⟨_, rfl⟩
  rw [hk'] at hj
  simp only [LtS] at hj
  have hp01 : p = 0 ∨ p = 1 := by fin_cases p <;> simp
  subst hkp
  rcases hp01 with rfl | rfl
  · exfalso
    rcases hj with hj | ⟨rfl, hnp, -⟩
    · simp [posK, IK.key] at hj
    · simp [posK, IK.np] at hnp
  · have hk'0 : k' = .p0 := by
      rcases hj with hj | ⟨rfl, hnp, -⟩
      · exact key_p1_lt hj
      · simp [posK, IK.np] at hnp
    subst hk'0
    obtain ⟨y, hs0⟩ := argSpec_zero hs
    obtain ⟨n', hn'⟩ := arg_exists a 0 hs0
    refine ⟨n', ?_⟩
    rw [arg_iff] at hn' ⊢
    rw [hk']
    exact hn'

/-! ### Facts -/

theorem factOf_sorts (f e : Out A) (h : FactOf f e) : Fct f ∧ Ex e := by
  rw [factOf_iff] at h
  rw [fct_iff, ex_iff]
  refine ⟨h.1, ?_⟩
  rw [h.2.1]; trivial

theorem factOf_fun (f e e' : Out A) (h : FactOf f e) (h' : FactOf f e') : e = e' := by
  rw [factOf_iff] at h h'
  apply out_ext (h.2.1.trans h'.2.1.symm)
  intro k hk
  rw [h.2.1] at hk
  simp only [OT.np] at hk
  have : k = 0 := Fin.ext (by omega)
  subst this
  exact h.2.2.symm.trans h'.2.2

theorem fact_dig (f : Out A) (hf : f.1.1.isFct) : WTDig (f.1.2 0) := by
  have hc := (condD_of f).2
  revert hf hc; generalize f.1.1 = τ; intro hf hc
  cases τ <;> simp [OT.isFct] at hf
  · exact hc.1
  · exact hc.1

theorem fact_has_ex (f : Out A) (hf : Fct f) : ∃ e : Out A, FactOf f e := by
  rw [fct_iff] at hf
  refine ⟨mkE .ex (tupN 1 ![f.1.2 0, f.1.2 0, f.1.2 0, f.1.2 0]) ⟨tupN_nrm _ _, ?_⟩, ?_⟩
  · show WTDig (tupN 1 _ 0)
    rw [tupN_lt (by simp [OT.np])]; exact fact_dig f hf
  · rw [factOf_iff]
    refine ⟨hf, rfl, ?_⟩
    show _ = tupN 1 _ 0
    rw [tupN_lt (by simp [OT.np])]; rfl

end HWF
