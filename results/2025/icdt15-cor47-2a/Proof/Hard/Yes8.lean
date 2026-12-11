import Proof.Hard.Yes7

/-!
# Hardness, part 19: product facts with a fact of `J`
-/

namespace HYes

open Classical DescriptiveComplexity FirstOrder Language Structure Grid Tile HSpec Spec HInterp
  HWF SY

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

theorem caCond_tupN (σ : SK) (f1 f2 : Bool) (u : Fin 4 → A) :
    caCond σ f1 f2 (tupN (σ.np + σ.ar) u) ↔ caCond σ f1 f2 u := by
  cases σ <;> simp [caCond, tupN, SK.np, SK.ar, jrel, symCond]

theorem symCond_congr {σ : SK} {q1 q2 q1' q2' : A} (h1 : 1 ≤ σ.np → q1 = q1')
    (h2 : 2 ≤ σ.np → q2 = q2') : symCond σ q1 q2 ↔ symCond σ q1' q2' := by
  cases σ <;> simp_all [symCond, SK.np]

theorem caseCond_congr {σ : SK} {cs : Fin 3} {d q1 q2 q1' q2' : A} (h1 : 1 ≤ σ.np → q1 = q1')
    (h2 : 2 ≤ σ.np → q2 = q2') : caseCond σ cs d q1 q2 ↔ caseCond σ cs d q1' q2' := by
  cases σ <;> simp_all [caseCond, SK.np]

theorem jrel_unary {σ : SK} (h : σ.ar = 1) {f1 f2 f2' : Bool} {p t1 t2 t2' : A} :
    jrel σ f1 f2 p t1 t2 ↔ jrel σ f1 f2' p t1 t2' := by
  cases σ <;> simp_all [jrel, SK.ar]

section PF

variable {F : Out A → Out A → Prop} (hPF : IsPF F) {a0 : Out A} {σ : SK}
  (ha0 : QAtom a0) (hT0 : a0.1.1 = .qa σ) (hFa0 : F a0 a0)
include hPF ha0 hT0 hFa0

theorem pf_fact {k f : Out A} (hk : Ex k) (hf : F k f) : FactOf f k :=
  ((hPF.1 k f hf).resolve_right (fun h => qatom_not_ex _ h.1 hk)).2

theorem pf_q {a : Out A} (ha : QAtom a) (hFa : F a a) : a = a0 :=
  hPF.2.2.2.2.1 a a0 ha ha0 hFa hFa0

theorem argvec_q {i : Out A} {q : Fin 2} (hi : i.1.1 = .idx (posK q)) (hq : q.1 < σ.ar)
    {k n : Out A} : (Num k ∧ k = n ∧ ∃ a, QAtom a ∧ F a a ∧ Arg a i n) ↔
      (Num k ∧ k = n ∧ k.1.1 = .num .xv) := by
  apply and_congr_right; intro _; apply and_congr_right; intro hkn
  subst hkn
  constructor
  · rintro ⟨a, ha, hFa, han⟩
    rw [pf_q hPF ha0 hT0 hFa0 ha hFa, arg_qa _ _ _ hT0] at han
    rw [han.2]; rfl
  · intro hx
    exact ⟨a0, ha0, hFa0, (arg_qa _ _ _ hT0).mpr ⟨⟨q, hq, hi⟩, eq_xvE k hx⟩⟩

theorem fact_shape {k f : Out A} (hk : Ex k) (hf : F k f) :
    ((∃ g1 g2, f.1.1 = .fj σ g1 g2) ∨ (∃ b1 b2 b3 b4 cs, f.1.1 = .fi σ b1 b2 b3 b4 cs)) ∧
      ∀ j : Fin 4, j.1 < σ.np → f.1.2 (ix (1 + j.1)) = a0.1.2 (ix (0 + j.1)) := by
  have hfo := pf_fact hPF ha0 hT0 hFa0 hk hf
  rw [factOf_iff] at hfo
  obtain ⟨σ', hs'⟩ := fct_relSpec hfo.1
  have hs0 : relSpec a0.1.1 = some (σ, 0) := by rw [hT0]; rfl
  have hsr : SameRel f a0 := hPF.2.2.2.2.2 k f a0 a0 hf hFa0
  have hσ := sym_of_sameRel f a0 hs' hs0 hsr
  subst hσ
  refine ⟨?_, fun j hj => ?_⟩
  · rcases fct_cases hfo.1 with ⟨σ1, g1, g2, hT⟩ | ⟨σ1, b1, b2, b3, b4, cs, hT⟩
    · rw [hT] at hs'; simp [relSpec] at hs'; subst hs'; exact Or.inl ⟨g1, g2, hT⟩
    · rw [hT] at hs'; simp [relSpec] at hs'; subst hs'; exact Or.inr ⟨_, _, _, _, _, hT⟩
  · obtain ⟨n, hn⟩ := rel_exists a0 (Or.inl ha0)
    have hn' := (hsr n).mpr hn
    rw [rel_iff] at hn hn'
    simp only [RelS, hs0, hs'] at hn hn'
    exact (hn'.2 j hj).symm.trans (hn.2 j hj)

theorem caseB (τ' : (A → Prop) → (A → Prop) → A × Bool)
    (hJ : ∃ k, Ex k ∧ ∃ f, F k f ∧ ∃ g1 g2, f.1.1 = .fj σ g1 g2) :
    ∃ c, CAtom c ∧ (∀ a, QAtom a → F a a → SameRel a c ∧ SameAr a c) ∧
      ∀ i, (∃ a n, QAtom a ∧ F a a ∧ Arg a i n) → Arg c i (hOf τ' (argvec F i)) := by
  set JK0 : Out A → Prop := fun k => Ex k ∧ ∃ f, F k f ∧ ∃ g1 g2, f.1.1 = .fj σ g1 g2
  have hJK : ∀ q : Fin 2, q.1 < σ.ar → ∀ i : Out A, i.1.1 = .idx (posK q) →
      JK (argvec F i) = JK0 := by
    intro q hq i hi
    funext k
    apply propext
    constructor
    · rintro ⟨hk, n, (⟨-, f, hf, hfn⟩ | ⟨hnum, -⟩), b, hb⟩
      · refine ⟨hk, f, hf, ?_⟩
        rcases (fact_shape hPF ha0 hT0 hFa0 hk hf).1 with h | ⟨b1, b2, b3, b4, cs, hT⟩
        · exact h
        · rw [arg_iff, hi, hT] at hfn
          obtain ⟨p1, ν, o, hp1, hs, hn, -⟩ := argS_iff.mp hfn
          rw [posOf_posK] at hp1; cases hp1
          simp only [argSpec, if_pos hq, Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨rfl, rfl⟩ := hs
          rw [hn] at hb
          split_ifs at hb <;> simp at hb
      · exact absurd hk (num_not_ex k hnum)
    · rintro ⟨hk, f, hf, g1, g2, hg⟩
      obtain ⟨n, hn⟩ := arg_exists f q (ν := .jv (if q = 0 then g1 else g2))
        (o := some (1 + σ.np + q.1)) (by rw [hg]; simp [argSpec, hq])
      refine ⟨hk, n, Or.inl ⟨hk, f, hf, ?_⟩, ?_⟩
      · rw [arg_iff] at hn ⊢; rw [hi]; exact hn
      · rw [arg_iff] at hn
        change ArgS _ _ (.idx (posK q)) _ _ at hn
        obtain ⟨p1, ν, o, hp1, hs, hnn, -⟩ := argS_iff.mp hn
        rw [posOf_posK] at hp1; cases hp1
        rw [hg] at hs
        simp only [argSpec, if_pos hq, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        exact ⟨_, hnn⟩
  have hk0 : JK0 (Classical.epsilon JK0) := Classical.epsilon_spec hJ
  set k0 := Classical.epsilon JK0
  obtain ⟨hk0ex, f0, hf0, g1, g2, hg0⟩ := hk0
  have hcond := (condD_of f0).2
  rw [hg0] at hcond
  have hpar := (fact_shape hPF ha0 hT0 hFa0 hk0ex hf0).2
  have hle := SK.np_le σ
  have hnar : σ.np + σ.ar ≤ 3 := by cases σ <;> simp [SK.np, SK.ar]
  let c : Out A := mkE (.ca σ g1 g2) (tupN (σ.np + σ.ar) (shift f0.1.2))
    ⟨tupN_nrm _ _, (caCond_tupN σ g1 g2 _).mpr hcond.2⟩
  have hs0 : relSpec a0.1.1 = some (σ, 0) := by rw [hT0]; rfl
  have hsc : relSpec c.1.1 = some (σ, 0) := rfl
  have hctup : ∀ m : ℕ, m < σ.np + σ.ar → c.1.2 (ix m) = f0.1.2 (ix (1 + m)) := by
    intro m hm
    show tupN (σ.np + σ.ar) (shift f0.1.2) (ix m) = _
    rw [tupN_lt (by simp [ix]; omega)]
    simp only [shift]
    rw [show ix ((ix m).1 + 1) = ix (1 + m) from by ext; simp [ix]; omega]
  refine ⟨c, (catom_iff c).mpr trivial, fun a ha hFa => ?_, fun i hi => ?_⟩
  · rw [pf_q hPF ha0 hT0 hFa0 ha hFa]
    refine ⟨fun n => ?_, sameAr_of _ _ hs0 hsc⟩
    rw [rel_iff, rel_iff]
    refine relS_congr hs0 hsc (fun j hj => ?_) _ _
    rw [show 0 + j.1 = j.1 from by omega, hctup j.1 (by omega), hpar j hj]
    simp
  · obtain ⟨a, n, ha, hFa, han⟩ := hi
    rw [pf_q hPF ha0 hT0 hFa0 ha hFa, arg_qa _ _ _ hT0] at han
    obtain ⟨⟨q, hq, hiq⟩, -⟩ := han
    have hJ' : ∃ k, JK (argvec F i) k := by
      rw [hJK q hq i hiq]; exact hJ
    obtain ⟨nq, hnq⟩ := arg_exists f0 q (ν := .jv (if q = 0 then g1 else g2))
      (o := some (1 + σ.np + q.1)) (by rw [hg0]; simp [argSpec, hq])
    have hnq' : Arg f0 i nq := by rw [arg_iff] at hnq ⊢; rw [hiq]; exact hnq
    have heps : Classical.epsilon (JK (argvec F i)) = k0 := by rw [hJK q hq i hiq]
    have hval : hOf τ' (argvec F i) = nq := by
      apply hOf_J τ' hJ'
      · rw [heps]; exact Or.inl ⟨hk0ex, f0, hf0, hnq'⟩
      · intro n' hn'
        rw [heps] at hn'
        rcases hn' with ⟨-, f, hf, hfn⟩ | ⟨hnum, -⟩
        · rw [hPF.2.2.1 k0 f f0 hf hf0] at hfn
          exact arg_fun f0 i n' nq hfn hnq'
        · exact absurd hk0ex (num_not_ex _ hnum)
    rw [hval]
    rw [arg_iff, hg0] at hnq'
    rw [hiq] at hnq'
    obtain ⟨p1, ν, o, hp1, hs, hnn, ho⟩ := argS_iff.mp hnq'
    rw [posOf_posK] at hp1; cases hp1
    simp only [argSpec, if_pos hq, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    rw [arg_iff, hiq]
    refine argS_iff.mpr ⟨q, _, some (σ.np + q.1), posOf_posK q,
      by show argSpec (.ca σ g1 g2) q = _; simp [argSpec, hq], hnn, fun c' hc' => ?_⟩
    simp only [Option.some.injEq] at hc'
    subst hc'
    rw [ho _ rfl, hctup _ (by omega), Nat.add_assoc]

end PF

end HYes
