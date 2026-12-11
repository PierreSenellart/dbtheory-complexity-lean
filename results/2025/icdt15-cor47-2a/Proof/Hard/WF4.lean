import Proof.Hard.WF3

/-!
# Hardness, part 10: the produced structure is well-formed (end)
-/

namespace HWF

open Classical DescriptiveComplexity FirstOrder Language Structure Grid Tile HSpec Spec HInterp

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

theorem tup_eq (e e' : Out A) (hnp : e.1.1.np = e'.1.1.np)
    (h : ∀ k : Fin 4, k.1 < e.1.1.np → e.1.2 k = e'.1.2 k) : e.1.2 = e'.1.2 := by
  funext k
  by_cases hk : k.1 < e.1.1.np
  · exact h k hk
  · exact isMin_eq ((condD_of e).1 k (by omega)) ((condD_of e').1 k (by rw [← hnp]; omega))

theorem caseCond_unique {σ : SK} {cs cs' : Fin 3} {d p p' : A} (hsym : symCond σ p p')
    (h : caseCond σ cs d p p') (h' : caseCond σ cs' d p p') : cs = cs' := by
  have lt_irr : ∀ x : A, ¬Lt' WTLe x x := fun x hx => hx.2 hx.1
  have lt_asy : ∀ x y : A, Lt' WTLe x y → ¬Lt' WTLe y x := fun x y hxy hyx => hxy.2 hyx.1
  cases σ with
  | F =>
    simp only [caseCond] at h h'
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rcases h' with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;>
      first | rfl | exact absurd h h' | exact absurd h' h
  | R1 =>
    simp only [caseCond] at h h'
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rcases h' with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;>
      first | rfl | exact absurd h h' | exact absurd h' h
  | R2 =>
    have hne : p ≠ p' := fun e => lt_irr p (e ▸ hsym.2.2.2)
    simp only [caseCond] at h h'
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      rcases h' with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;>
      first
        | rfl
        | exact absurd (h.symm.trans h') hne.symm
        | exact absurd (h'.symm.trans h) hne.symm
        | exact absurd h' h.2
        | exact absurd h' h.1
        | exact absurd h h'.2
        | exact absurd h h'.1
  | H =>
    simp only [caseCond] at h h'
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      rcases h' with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;>
      first
        | rfl
        | (subst h; exact absurd h' (lt_irr _))
        | (subst h'; exact absurd h (lt_irr _))
        | exact absurd h' (lt_asy _ _ h)
  | V =>
    simp only [caseCond] at h h'
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      rcases h' with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;>
      first
        | rfl
        | (subst h; exact absurd h' (lt_irr _))
        | (subst h'; exact absurd h (lt_irr _))
        | exact absurd h' (lt_asy _ _ h)
  | W =>
    simp only [caseCond] at h h'
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      rcases h' with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;>
      first
        | rfl
        | (subst h; exact absurd h' (lt_irr _))
        | (subst h'; exact absurd h (lt_irr _))
        | exact absurd h' (lt_asy _ _ h)
  | _ => simp only [caseCond] at h h'; rw [h, h']

theorem valid_unary {σ : SK} {x1 y1 x2 y2 : Bool} {cs : Fin 3} (har : σ.ar = 1)
    (h : valid σ x1 y1 x2 y2 cs) : x2 = false ∧ y2 = false := by
  cases σ <;> simp_all [valid, SK.ar]

theorem fct_relSpec {τ : OT} (h : τ.isFct) : ∃ σ, relSpec τ = some (σ, 1) := by
  cases τ <;> simp [OT.isFct] at h <;> simp [relSpec]

/-- Two facts with the same arguments have the same kinds of arguments. -/
theorem arg_match (f f' : Out A) (ha : ∀ i n : Out A, Arg f i n ↔ Arg f' i n) (p : Fin 2)
    {ν : NK} {o : Option ℕ} (hs : argSpec f.1.1 p = some (ν, o)) :
    ∃ o', argSpec f'.1.1 p = some (ν, o') ∧
      ∀ c c', o = some c → o' = some c' → f.1.2 (ix c) = f'.1.2 (ix c') := by
  obtain ⟨n, hn⟩ := arg_exists f p hs
  have hn' := (ha _ _).mp hn
  rw [arg_iff] at hn hn'
  change ArgS _ _ (.idx (posK p)) _ _ at hn hn'
  obtain ⟨p1, ν1, o1, hp1, hs1, hn1, ho1⟩ := argS_iff.mp hn
  obtain ⟨p2, ν2, o2, hp2, hs2, hn2, ho2⟩ := argS_iff.mp hn'
  rw [posOf_posK] at hp1 hp2
  cases hp1
  cases hp2
  rw [hs] at hs1
  cases hs1
  refine ⟨o2, ?_, fun c c' hc hc' => (ho1 c hc).symm.trans (ho2 c' hc')⟩
  rw [hs2]
  rw [hn1] at hn2
  cases hn2
  rfl

theorem fct_cases {τ : OT} (h : τ.isFct) : (∃ σ f1 f2, τ = .fj σ f1 f2) ∨
    (∃ σ x1 y1 x2 y2 cs, τ = .fi σ x1 y1 x2 y2 cs) := by
  cases τ <;> simp [OT.isFct] at h
  · exact Or.inl ⟨_, _, _, rfl⟩
  · exact Or.inr ⟨_, _, _, _, _, _, rfl⟩

theorem facts_distinct (f f' e : Out A) (hf : FactOf f e) (hf' : FactOf f' e)
    (hr : ∀ n : Out A, Rel f n ↔ Rel f' n) (ha : ∀ i n : Out A, Arg f i n ↔ Arg f' i n) :
    f = f' := by
  rw [factOf_iff] at hf hf'
  have hw0 : f.1.2 0 = f'.1.2 0 := hf.2.2.trans hf'.2.2.symm
  obtain ⟨n0, hn0⟩ := rel_exists f (Or.inr (Or.inr ((fct_iff f).mpr hf.1)))
  have hn0' := (hr n0).mp hn0
  rw [rel_iff] at hn0 hn0'
  obtain ⟨σ, hsσ⟩ := fct_relSpec hf.1
  obtain ⟨σ', hsσ'⟩ := fct_relSpec hf'.1
  simp only [RelS, hsσ, hsσ'] at hn0 hn0'
  have hσ : σ = σ' := by
    have := hn0.1.symm.trans hn0'.1
    cases this; rfl
  subst hσ
  have hpar : ∀ k : Fin 4, k.1 < σ.np → f.1.2 (ix (1 + k.1)) = f'.1.2 (ix (1 + k.1)) :=
    fun k hk => (hn0.2 k hk).symm.trans (hn0'.2 k hk)
  have hcf := (condD_of f).2
  have hcf' := (condD_of f').2
  have hle := SK.np_le σ
  have har : σ.ar = 1 ∨ σ.ar = 2 := by cases σ <;> simp [SK.ar]
  have har0 : (0 : Fin 2).1 < σ.ar := by rcases har with h | h <;> simp [h]
  have key := arg_match f f' ha
  rcases fct_cases hf.1 with ⟨σ1, f1, f2, hT⟩ | ⟨σ1, x1, y1, x2, y2, cs, hT⟩ <;>
  rcases fct_cases hf'.1 with ⟨σ2, f1', f2', hT'⟩ | ⟨σ2, x1', y1', x2', y2', cs', hT'⟩ <;>
    rw [hT] at hsσ hcf key <;> rw [hT'] at hsσ' hcf' key <;>
    simp only [relSpec, Option.some.injEq, Prod.mk.injEq] at hsσ hsσ' <;>
    obtain ⟨hσ1, -⟩ := hsσ <;> obtain ⟨hσ2, -⟩ := hsσ' <;> subst σ1 <;> subst σ2
  -- fj / fj
  · obtain ⟨o', h1, h2⟩ := key 0 (ν := .jv f1) (o := some (1 + σ.np)) (by simp only [argSpec, if_pos har0]; simp)
    simp only [argSpec, if_pos har0] at h1
    simp only [Option.some.injEq, Prod.mk.injEq, NK.jv.injEq, if_true] at h1
    obtain ⟨hf1, ho'⟩ := h1
    subst hf1
    have ht1 := h2 _ _ rfl (by rw [← ho'])
    have hf2 : f2 = f2' ∧ (σ.ar = 2 →
        f.1.2 (ix (1 + σ.np + 1)) = f'.1.2 (ix (1 + σ.np + 1))) := by
      rcases har with h | h
      · exact ⟨(hcf.2.2.2.2.2.2 h).trans (hcf'.2.2.2.2.2.2 h).symm, fun h' => by omega⟩
      · have har1 : (1 : Fin 2).1 < σ.ar := by simp [h]
        obtain ⟨o'', h3, h4⟩ := key 1 (ν := .jv f2) (o := some (1 + σ.np + 1))
          (by simp only [argSpec, if_pos har1]; simp)
        simp only [argSpec, if_pos har1] at h3
        simp only [Option.some.injEq, Prod.mk.injEq, NK.jv.injEq] at h3
        obtain ⟨hf2, ho''⟩ := h3
        have hf2' : f2' = f2 := by
          have h01 : ¬((1 : Fin 2) = 0) := by decide
          simpa [h01] using hf2
        exact ⟨hf2'.symm, fun _ => h4 _ _ rfl (by rw [← ho'']; simp)⟩
    obtain ⟨rfl, ht2⟩ := hf2
    apply Subtype.ext
    apply Prod.ext (hT.trans hT'.symm)
    apply tup_eq f f' (by rw [hT, hT'])
    intro k hk
    rw [hT] at hk
    simp only [OT.np] at hk
    by_cases hk0 : k.1 = 0
    · have : k = 0 := Fin.ext hk0
      subst this; exact hw0
    by_cases hk1 : k.1 ≤ σ.np
    · have := hpar ⟨k.1 - 1, by omega⟩ (by simp; omega)
      convert this using 2 <;> ext <;> simp [ix] <;> omega
    by_cases hk2 : k.1 = 1 + σ.np
    · convert ht1 using 2 <;> ext <;> simp [ix] <;> omega
    · have h2 : σ.ar = 2 := by omega
      convert ht2 h2 using 2 <;> ext <;> simp [ix] <;> omega
  -- fj / fi
  · obtain ⟨o', h1, -⟩ := key 0 (ν := .jv f1) (o := some (1 + σ.np)) (by simp only [argSpec, if_pos har0]; simp)
    simp only [argSpec, if_pos har0] at h1
    simp at h1
  -- fi / fj
  · obtain ⟨o', h1, -⟩ := key 0 (ν := .iv x1 y1) (o := none) (by simp only [argSpec, if_pos har0]; simp)
    simp only [argSpec, if_pos har0] at h1
    simp at h1
  -- fi / fi
  · obtain ⟨o', h1, -⟩ := key 0 (ν := .iv x1 y1) (o := none) (by simp only [argSpec, if_pos har0]; simp)
    simp only [argSpec, if_pos har0] at h1
    simp only [Option.some.injEq, Prod.mk.injEq, NK.iv.injEq, if_true] at h1
    obtain ⟨⟨rfl, rfl⟩, -⟩ := h1
    have h2 : x2 = x2' ∧ y2 = y2' := by
      rcases har with h | h
      · obtain ⟨a1, a2⟩ := valid_unary h hcf.2.2.1
        obtain ⟨b1, b2⟩ := valid_unary h hcf'.2.2.1
        exact ⟨a1.trans b1.symm, a2.trans b2.symm⟩
      · have har1 : (1 : Fin 2).1 < σ.ar := by simp [h]
        obtain ⟨o'', h3, -⟩ := key 1 (ν := .iv x2 y2) (o := none) (by simp only [argSpec, if_pos har1]; simp)
        simp only [argSpec, if_pos har1] at h3
        have h01 : ¬((1 : Fin 2) = 0) := by decide
        simp only [h01, if_false, Option.some.injEq, Prod.mk.injEq, NK.iv.injEq] at h3
        exact ⟨h3.1.1.symm, h3.1.2.symm⟩
    obtain ⟨rfl, rfl⟩ := h2
    have hw : f.1.2 = f'.1.2 := by
      apply tup_eq f f' (by rw [hT, hT']; rfl)
      intro k hk
      rw [hT] at hk
      simp only [OT.np] at hk
      by_cases hk0 : k.1 = 0
      · have : k = 0 := Fin.ext hk0
        subst this; exact hw0
      · have := hpar ⟨k.1 - 1, by omega⟩ (by simp; omega)
        convert this using 2 <;> ext <;> simp [ix] <;> omega
    have hcs : cs = cs' := by
      have c1 := hcf.2.2.2
      have c2 := hcf'.2.2.2
      rw [← hw] at c2
      exact caseCond_unique hcf.2.1 c1 c2
    subst hcs
    exact Subtype.ext (Prod.ext (hT.trans hT'.symm) hw)

end HWF
