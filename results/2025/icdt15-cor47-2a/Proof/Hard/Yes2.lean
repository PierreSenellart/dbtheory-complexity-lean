import Proof.Hard.Yes1

/-!
# Hardness, part 13: the candidate fits every example
-/

namespace HYes

open Classical DescriptiveComplexity FirstOrder Language Structure Grid Tile HSpec Spec HInterp
  HWF SY

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- A tuple with one more coordinate in front. -/
def cons4 (d : A) (w : Fin 4 → A) : Fin 4 → A := ![d, w 0, w 1, w 2]

theorem cons4_ix {d : A} {w : Fin 4 → A} {m : ℕ} (hm : m ≤ 2) :
    cons4 d w (ix (1 + m)) = w (ix m) := by
  interval_cases m <;> rfl

theorem caCond_congr {σ : SK} {f1 f2 : Bool} {u u' : Fin 4 → A} (h0 : u 0 = u' 0)
    (h1 : u 1 = u' 1) (h2 : u 2 = u' 2) : caCond σ f1 f2 u ↔ caCond σ f1 f2 u' := by
  cases σ <;> simp only [caCond, jrel, symCond, SK.np, SK.ar, ix_0, ix_1, ix_2, ix_3, h0, h1, h2,
    zero_add, Nat.reduceAdd] <;> simp

/-- The fact of the example of `d` copying an atom of `q'`. -/
noncomputable def fjE (σ : SK) (f1 f2 : Bool) (d : A) (w : Fin 4 → A) (hd : WTDig d)
    (hc : condD (.ca σ f1 f2) w) : Out A :=
  mkE (.fj σ f1 f2) (cons4 d w) ⟨by
    intro k hk
    simp only [OT.np] at hk
    have hle := SK.np_le σ
    have har : 1 ≤ σ.ar := by cases σ <;> simp [SK.ar]
    have hk2 : k.1 = 2 ∨ k.1 = 3 := by omega
    rcases hk2 with hk2 | hk2
    · have : k = 2 := Fin.ext hk2
      subst this
      exact hc.1 1 (by simp [OT.np]; omega)
    · have : k = 3 := Fin.ext hk2
      subst this
      exact hc.1 2 (by simp [OT.np]; omega), hd, by
    exact (caCond_congr (u := shift (cons4 d w)) (u' := w) rfl rfl rfl).mpr hc.2⟩

theorem sfits_out : SFits (A := Out A) := by
  intro e he
  refine ⟨id, fun c hc => ?_, fun i n h => absurd h (chead_iff i n)⟩
  rw [ex_iff] at he
  have hd : WTDig (e.1.2 0) := by
    have := (condD_of e).2
    revert he this; generalize e.1.1 = τ; intro he h; cases τ <;> simp [OT.isEx] at he
    exact h
  rw [catom_iff] at hc
  obtain ⟨σ, f1, f2, hT⟩ : ∃ σ f1 f2, c.1.1 = .ca σ f1 f2 := by
    revert hc; generalize c.1.1 = τ; intro hc; cases τ <;> simp [OT.isCA] at hc
    exact ⟨_, _, _, rfl⟩
  have hcD : condD (.ca σ f1 f2) c.1.2 := by rw [← hT]; exact condD_of c
  let f := fjE σ f1 f2 (e.1.2 0) c.1.2 hd hcD
  have hs : relSpec c.1.1 = some (σ, 0) := by rw [hT]; rfl
  have hs' : relSpec f.1.1 = some (σ, 1) := rfl
  have hle := SK.np_le σ
  refine ⟨f, ?_, fun n => ?_, sameAr_of _ _ hs hs', fun i n hin => ?_⟩
  · rw [factOf_iff]
    refine ⟨trivial, ?_, rfl⟩
    revert he; generalize e.1.1 = τ; intro he; cases τ <;> simp [OT.isEx] at he; rfl
  · rw [rel_iff, rel_iff]
    refine relS_congr hs hs' (fun k hk => ?_) _ _
    show c.1.2 (ix (0 + k.1)) = cons4 (e.1.2 0) c.1.2 (ix (1 + k.1))
    rw [cons4_ix (by omega), zero_add]
  · change Arg f i n
    rw [arg_iff] at hin ⊢
    obtain ⟨k, hk⟩ := argS_not_idx hin
    rw [hk] at hin ⊢
    obtain ⟨p, ν, o, hp, has, hn, ho⟩ := argS_iff.mp hin
    rw [hT] at has
    have h1 : p.1 < σ.ar := by
      by_contra hh; simp [argSpec, hh] at has
    simp only [argSpec, if_pos h1, Option.some.injEq, Prod.mk.injEq] at has
    obtain ⟨rfl, rfl⟩ := has
    refine argS_iff.mpr ⟨p, _, some (1 + σ.np + p.1), hp, by
      show argSpec (.fj σ f1 f2) p = _; simp [argSpec, h1], hn, fun c' hc' => ?_⟩
    simp only [Option.some.injEq] at hc'
    subst hc'
    rw [ho _ rfl]
    show _ = cons4 (e.1.2 0) c.1.2 (ix (1 + σ.np + p.1))
    have : σ.np + p.1 ≤ 2 := by
      have : σ.np + σ.ar ≤ 3 := by cases σ <;> simp [SK.np, SK.ar]
      omega
    rw [add_assoc, cons4_ix this]

end HYes
