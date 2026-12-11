import Proof.Mem.FOSEq3

/-!
# First-order shaped conditions: injections, and the kernel
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Mem

open Problem

variable {W : Type} [Fintype W] [DecidableEq W] [Inhabited W]

namespace PD

variable (P : PD W) (hP : P.Good)

include hP

open Classical in
theorem mem_Sstar_inl (r1 : R1 W) (t : W) :
    Sum.inl t ∈ P.Sstar r1 ↔ P.intf.InS0 P.hq P.hc r1.c1 r1.c2 r1.rs t := by
  simp only [Sstar, Finset.mem_union, Finset.mem_map, Function.Embedding.inl_apply,
    Function.Embedding.inr_apply, Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false,
    exists_eq_right, Finset.mem_filter, P.side_ids, Intf.InS0, intf_ial, P.hitP_iff hP r1.c2]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, fun ⟨a, ha1, ha2, ha3⟩ => h3 ⟨a, ⟨ha1, ha2⟩, ha3⟩⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, fun ⟨a, ⟨ha1, ha2⟩, ha3⟩ => h3 ⟨a, ha1, ha2, ha3⟩⟩

open Classical in
theorem mem_Sstar_inr (r1 : R1 W) (a : W) :
    Sum.inr a ∈ P.Sstar r1 ↔ P.intf.InS1 P.hq P.hc r1.c1 r1.c2 r1.rs a := by
  simp only [Sstar, Finset.mem_union, Finset.mem_map, Function.Embedding.inl_apply,
    Function.Embedding.inr_apply, Sum.inr.injEq, reduceCtorEq, and_false, exists_false, false_or,
    exists_eq_right, Finset.mem_filter, P.side_ids, Intf.InS1, intf_ial, P.hitP_iff hP r1.c2]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, fun ⟨t, ht1, ht2, ht3⟩ => h3 ⟨t, ⟨ht1, ht2⟩, ht3⟩⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, fun ⟨t, ⟨ht1, ht2⟩, ht3⟩ => h3 ⟨t, ht1, ht2, ht3⟩⟩

open Classical in
theorem mem_Srep_inl (r1 : R1 W) (r2 : R2 W) (hr : Rep.OK P r2.rep) (t : W) :
    Sum.inl t ∈ P.Srep r1 r2 ↔ P.intf.InT0 P.hq r1.c1 r2.rep r2.Rho t := by
  simp only [Srep, Finset.mem_union, Finset.mem_map, Function.Embedding.inl_apply,
    Function.Embedding.inr_apply, Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false,
    exists_eq_right, Finset.mem_filter, P.side_ids, Intf.InT0, intf_ial]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, h2, fun ⟨a1, a2, ha, hh⟩ => h3 ⟨(a1, a2), by simp [Rep.side, ha], ?_⟩⟩
    exact (P.hitR_iff hP hr r2.Rho (a1, a2) ha t).mp hh
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, fun ⟨a, ha, hh⟩ => h3 ⟨a.1, a.2, ?_, ?_⟩⟩
    · simpa [Rep.side] using ha
    · exact (P.hitR_iff hP hr r2.Rho a (by simpa [Rep.side] using ha) t).mpr hh

open Classical in
theorem mem_Srep_inr (r1 : R1 W) (r2 : R2 W) (hr : Rep.OK P r2.rep) (a1 a2 : W) :
    Sum.inr (a1, a2) ∈ P.Srep r1 r2 ↔ P.intf.InT1 P.hq r1.c1 r2.rep r2.Rho a1 a2 := by
  simp only [Srep, Finset.mem_union, Finset.mem_map, Function.Embedding.inl_apply,
    Function.Embedding.inr_apply, Sum.inr.injEq, reduceCtorEq, and_false, exists_false, false_or,
    exists_eq_right, Finset.mem_filter, P.side_ids, Intf.InT1, intf_ial]
  constructor
  · rintro ⟨h1, h2⟩
    have ha : r2.rep.At a1 a2 := by simpa [Rep.side] using h1
    refine ⟨ha, fun ⟨t, ht1, ht2, hh⟩ => h2 ⟨t, ⟨ht1, ht2⟩, ?_⟩⟩
    exact (P.hitR_iff hP hr r2.Rho (a1, a2) ha t).mp hh
  · rintro ⟨ha, h2⟩
    refine ⟨by simp [Rep.side, ha], fun ⟨t, ⟨ht1, ht2⟩, hh⟩ => h2 ⟨t, ht1, ht2, ?_⟩⟩
    exact (P.hitR_iff hP hr r2.Rho (a1, a2) ha t).mpr hh

theorem existsInj_iff (r1 : R1 W) (r2 : R2 W) (hr : Rep.OK P r2.rep) :
    (∃ F, InjRel (· ∈ P.Sstar r1) (· ∈ P.Srep r1 r2) F) ↔
      ∃ G, P.intf.InjP P.hq P.hc r1.c1 r1.c2 r1.rs r2.rep r2.Rho G := by
  have s0 := P.mem_Sstar_inl hP r1
  have s1 := P.mem_Sstar_inr hP r1
  have t0 := P.mem_Srep_inl hP r1 r2 hr
  have t1 := P.mem_Srep_inr hP r1 r2 hr
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨⟨fun t y => F (.inl t) (.inl y), fun t a1 a2 => F (.inl t) (.inr (a1, a2)),
      fun t y => F (.inr t) (.inl y), fun t a1 a2 => F (.inr t) (.inr (a1, a2))⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨y, hy, hxy⟩ := hF.total (.inl t) ((s0 t).mpr ht)
      rcases y with y | ⟨a1, a2⟩
      · exact Or.inl ⟨y, (t0 y).mp hy, hxy⟩
      · exact Or.inr ⟨a1, a2, (t1 a1 a2).mp hy, hxy⟩
    · intro t ht
      obtain ⟨y, hy, hxy⟩ := hF.total (.inr t) ((s1 t).mpr ht)
      rcases y with y | ⟨a1, a2⟩
      · exact Or.inl ⟨y, (t0 y).mp hy, hxy⟩
      · exact Or.inr ⟨a1, a2, (t1 a1 a2).mp hy, hxy⟩
    · intro t ht
      have hx := (s0 t).mpr ht
      refine ⟨fun y y' h h' => ?_, fun y a1 a2 h h' => ?_, fun a1 a2 a1' a2' h h' => ?_⟩
      · exact Sum.inl_injective (hF.func _ _ _ hx h h')
      · exact Sum.inl_ne_inr (hF.func _ _ _ hx h h')
      · have := Sum.inr_injective (hF.func _ _ _ hx h h'); simp_all
    · intro t ht
      have hx := (s1 t).mpr ht
      refine ⟨fun y y' h h' => ?_, fun y a1 a2 h h' => ?_, fun a1 a2 a1' a2' h h' => ?_⟩
      · exact Sum.inl_injective (hF.func _ _ _ hx h h')
      · exact Sum.inl_ne_inr (hF.func _ _ _ hx h h')
      · have := Sum.inr_injective (hF.func _ _ _ hx h h'); simp_all
    · intro t t' y ht ht' h h'
      exact Sum.inl_injective (hF.inj _ _ _ ((s0 t).mpr ht) ((s0 t').mpr ht') h h')
    · intro t t' y ht ht' h h'
      exact Sum.inr_injective (hF.inj _ _ _ ((s1 t).mpr ht) ((s1 t').mpr ht') h h')
    · intro t t' y ht ht' h h'
      exact Sum.inl_ne_inr (hF.inj _ _ _ ((s0 t).mpr ht) ((s1 t').mpr ht') h h')
    · intro t t' a1 a2 ht ht' h h'
      exact Sum.inl_injective (hF.inj _ _ _ ((s0 t).mpr ht) ((s0 t').mpr ht') h h')
    · intro t t' a1 a2 ht ht' h h'
      exact Sum.inr_injective (hF.inj _ _ _ ((s1 t).mpr ht) ((s1 t').mpr ht') h h')
    · intro t t' a1 a2 ht ht' h h'
      exact Sum.inl_ne_inr (hF.inj _ _ _ ((s0 t).mpr ht) ((s1 t').mpr ht') h h')
  · rintro ⟨G, htot0, htot1, hf0, hf1, hi00, hi11, hi01, hj00, hj11, hj01⟩
    let F : W ⊕ W → W ⊕ (W × W) → Prop := fun x y => match x, y with
      | .inl t, .inl y => G.f00 t y
      | .inl t, .inr a => G.f01 t a.1 a.2
      | .inr t, .inl y => G.f10 t y
      | .inr t, .inr a => G.f11 t a.1 a.2
    refine ⟨F, ⟨?_, ?_, ?_⟩⟩
    · rintro (t | t) hx
      · rcases htot0 t ((s0 t).mp hx) with ⟨y, hy, h⟩ | ⟨a1, a2, hy, h⟩
        · exact ⟨.inl y, (t0 y).mpr hy, h⟩
        · exact ⟨.inr (a1, a2), (t1 a1 a2).mpr hy, h⟩
      · rcases htot1 t ((s1 t).mp hx) with ⟨y, hy, h⟩ | ⟨a1, a2, hy, h⟩
        · exact ⟨.inl y, (t0 y).mpr hy, h⟩
        · exact ⟨.inr (a1, a2), (t1 a1 a2).mpr hy, h⟩
    · rintro (t | t) (y | ⟨a1, a2⟩) (y' | ⟨a1', a2'⟩) hx h h'
      · rw [(hf0 t ((s0 t).mp hx)).1 y y' h h']
      · exact absurd h' ((hf0 t ((s0 t).mp hx)).2.1 y a1' a2' h)
      · exact absurd h ((hf0 t ((s0 t).mp hx)).2.1 y' a1 a2 h')
      · obtain ⟨rfl, rfl⟩ := (hf0 t ((s0 t).mp hx)).2.2 a1 a2 a1' a2' h h'; rfl
      · rw [(hf1 t ((s1 t).mp hx)).1 y y' h h']
      · exact absurd h' ((hf1 t ((s1 t).mp hx)).2.1 y a1' a2' h)
      · exact absurd h ((hf1 t ((s1 t).mp hx)).2.1 y' a1 a2 h')
      · obtain ⟨rfl, rfl⟩ := (hf1 t ((s1 t).mp hx)).2.2 a1 a2 a1' a2' h h'; rfl
    · rintro (t | t) (t' | t') (y | ⟨a1, a2⟩) hx hx' h h'
      · rw [hi00 t t' y ((s0 t).mp hx) ((s0 t').mp hx') h h']
      · rw [hj00 t t' a1 a2 ((s0 t).mp hx) ((s0 t').mp hx') h h']
      · exact absurd h' (hi01 t t' y ((s0 t).mp hx) ((s1 t').mp hx') h)
      · exact absurd h' (hj01 t t' a1 a2 ((s0 t).mp hx) ((s1 t').mp hx') h)
      · exact absurd h (hi01 t' t y ((s0 t').mp hx') ((s1 t).mp hx) h')
      · exact absurd h (hj01 t' t a1 a2 ((s0 t').mp hx') ((s1 t).mp hx) h')
      · rw [hi11 t t' y ((s1 t).mp hx) ((s1 t').mp hx') h h']
      · rw [hj11 t t' a1 a2 ((s1 t).mp hx) ((s1 t').mp hx') h h']

/-! ### The kernel -/

theorem exists_psi_iff_fo (r1 : R1 W) (r2 : R2 W) :
    (∃ r3 : R3 W, P.Psi r1 r2 r3) ↔ ∃ r3 : Intf.R3' W, P.intf.PsiFO P.hq P.hc r1 r2 r3 := by
  classical
  have hA : (WellFormed P.inst ∧ InLanguage P.inst P.inst.candidate) ∧
      (P.NoDupAt P.hq r1.c1 ∧ P.NoDupAt P.hc r1.c2 ∧
        HomRel P.SQ (P.side P.hq r1.c1) r1.h1 ∧ HomRel P.SC (P.side P.hc r1.c2) r1.h2 ∧
        (∀ e ∈ P.pos, HomRel P.SC (P.SE e) (r1.hp e)) ∧ HomRel P.SC P.SQ r1.hcq ∧
        RenRel P.val (fun _ => True) P.val P.QArg r1.rs ∧ P.RsAns r1.rs) ∧
      ((HomRel (P.side P.hq r1.c1) (P.side P.hq r1.c1) r2.e1 → Surj (P.side P.hq r1.c1) r2.e1) ∧
        (HomRel (P.side P.hc r1.c2) (P.side P.hc r1.c2) r2.e2 → Surj (P.side P.hc r1.c2) r2.e2) ∧
        (∀ e ∈ P.neg, ¬ HomRel P.SC (P.SE e) (r2.hn e))) ↔
      P.intf.BaseP P.hq P.hc ∧
      (P.intf.NoDupP P.hq r1.c1 ∧ P.intf.NoDupP P.hc r1.c2 ∧
        P.intf.HomP P.hq (fun _ => True) P.hq r1.c1 r1.h1 ∧
        P.intf.HomP P.hc (fun _ => True) P.hc r1.c2 r1.h2 ∧
        (∀ e, P.intf.ip e → P.intf.HomP P.hc (fun _ => True) e (fun _ => True) (r1.hp e)) ∧
        P.intf.HomP P.hc (fun _ => True) P.hq (fun _ => True) r1.hcq ∧
        P.intf.RenP P.hq r1.rs ∧ P.intf.RsAnsP P.hq P.hc r1.rs) ∧
      ((P.intf.HomP P.hq r1.c1 P.hq r1.c1 r2.e1 → P.intf.SurjP P.hq r1.c1 r2.e1) ∧
        (P.intf.HomP P.hc r1.c2 P.hc r1.c2 r2.e2 → P.intf.SurjP P.hc r1.c2 r2.e2) ∧
        (∀ e, P.intf.inn e → ¬ P.intf.HomP P.hc (fun _ => True) e (fun _ => True) (r2.hn e))) := by
    simp only [P.baseP_iff hP, P.noDupP_iff hP, P.homP_iff hP, P.surjP_iff hP, P.renP_iff hP,
      P.rsAnsP_iff hP, intf_ip, intf_inn]
  by_cases hr : Rep.OK P r2.rep
  · have hE : (¬ Rep.OK P r2.rep ∨ (∃ e ∈ P.pos, ¬ HomRel (Rep.side P r2.rep) (P.SE e) (r2.Hp e)) ∨
        ¬ HomRel (Rep.side P r2.rep) P.SQ r2.Hc ∨
        ¬ RenRel (Rep.rvar P r2.rep) (Rep.OccOK P r2.rep) P.val P.QArg r2.Rho ∨
        ¬ P.RhoAns r2.rep r2.Rho) ↔
        (¬ P.intf.RepOK P.hq r2.rep ∨ (∃ e, P.intf.ip e ∧ ¬ P.intf.HomR P.hq r2.rep e (r2.Hp e)) ∨
          ¬ P.intf.HomR P.hq r2.rep P.hq r2.Hc ∨ ¬ P.intf.RenR P.hq r2.rep r2.Rho ∨
          ¬ P.intf.RhoAnsR P.hq r2.rep r2.Rho) := by
      simp only [P.repOK_iff hP, P.homR_iff hP hr, P.renR_iff hP hr, P.rhoAnsR_iff hP, intf_ip]
    have hW : (∃ r3 : R3 W, (∃ e ∈ P.neg, HomRel (Rep.side P r2.rep) (P.SE e) (r3.Hn e)) ∨
        (HomRel (Rep.side P r2.rep) (Rep.side P r2.rep) r3.N ∧ ¬ Surj (Rep.side P r2.rep) r3.N) ∨
        InjRel (· ∈ P.Sstar r1) (· ∈ P.Srep r1 r2) r3.F) ↔
        (∃ r3 : Intf.R3' W, (∃ e, P.intf.inn e ∧ P.intf.HomR P.hq r2.rep e (r3.Hn e)) ∨
          (P.intf.HomRR P.hq r2.rep r3.N ∧ ¬ P.intf.SurjR r2.rep r3.N) ∨
          P.intf.InjP P.hq P.hc r1.c1 r1.c2 r1.rs r2.rep r2.Rho r3.F) := by
      have e1 := P.existsN_iff hP hr
      have e2 := P.existsInj_iff hP r1 r2 hr
      constructor
      · rintro ⟨r3, h | h | h⟩
        · refine ⟨⟨r3.Hn, fun _ _ => False, ⟨fun _ _ => False, fun _ _ _ => False,
            fun _ _ => False, fun _ _ _ => False⟩⟩, Or.inl ?_⟩
          obtain ⟨e, he, hH⟩ := h
          exact ⟨e, he, (P.homR_iff hP hr _ _).mpr hH⟩
        · obtain ⟨N, hN⟩ := e1.mp ⟨r3.N, h⟩
          exact ⟨⟨fun _ _ _ => False, N, ⟨fun _ _ => False, fun _ _ _ => False,
            fun _ _ => False, fun _ _ _ => False⟩⟩, Or.inr (Or.inl hN)⟩
        · obtain ⟨G, hG⟩ := e2.mp ⟨r3.F, h⟩
          exact ⟨⟨fun _ _ _ => False, fun _ _ => False, G⟩, Or.inr (Or.inr hG)⟩
      · rintro ⟨r3, h | h | h⟩
        · refine ⟨⟨r3.Hn, fun _ _ => False, fun _ _ => False⟩, Or.inl ?_⟩
          obtain ⟨e, he, hH⟩ := h
          exact ⟨e, he, (P.homR_iff hP hr _ _).mp hH⟩
        · obtain ⟨N, hN⟩ := e1.mpr ⟨r3.N, h⟩
          exact ⟨⟨fun _ _ _ => False, N, fun _ _ => False⟩, Or.inr (Or.inl hN)⟩
        · obtain ⟨F, hF⟩ := e2.mpr ⟨r3.F, h⟩
          exact ⟨⟨fun _ _ _ => False, fun _ _ => False, F⟩, Or.inr (Or.inr hF)⟩
    simp only [Psi, Intf.PsiFO]
    constructor
    · rintro ⟨r3, h1, h2, h3, h4⟩
      obtain ⟨h1', h2', h3'⟩ := hA.mp ⟨h1, h2, h3⟩
      rcases h4 with h4 | h4
      · exact ⟨⟨fun _ _ _ => False, fun _ _ => False, ⟨fun _ _ => False, fun _ _ _ => False,
          fun _ _ => False, fun _ _ _ => False⟩⟩, h1', h2', h3', Or.inl (hE.mp h4)⟩
      · obtain ⟨r3', h⟩ := hW.mp ⟨r3, h4⟩
        exact ⟨r3', h1', h2', h3', Or.inr h⟩
    · rintro ⟨r3, h1, h2, h3, h4⟩
      obtain ⟨h1', h2', h3'⟩ := hA.mpr ⟨h1, h2, h3⟩
      rcases h4 with h4 | h4
      · exact ⟨⟨fun _ _ _ => False, fun _ _ => False, fun _ _ => False⟩, h1', h2', h3',
          Or.inl (hE.mpr h4)⟩
      · obtain ⟨r3', h⟩ := hW.mpr ⟨r3, h4⟩
        exact ⟨r3', h1', h2', h3', Or.inr h⟩
  · have hr' : ¬ P.intf.RepOK P.hq r2.rep := fun h => hr ((P.repOK_iff hP r2.rep).mp h)
    simp only [Psi, Intf.PsiFO]
    constructor
    · rintro ⟨r3, h1, h2, h3, -⟩
      obtain ⟨h1', h2', h3'⟩ := hA.mp ⟨h1, h2, h3⟩
      exact ⟨⟨fun _ _ _ => False, fun _ _ => False, ⟨fun _ _ => False, fun _ _ _ => False,
          fun _ _ => False, fun _ _ _ => False⟩⟩, h1', h2', h3', Or.inl (Or.inl hr')⟩
    · rintro ⟨r3, h1, h2, h3, -⟩
      obtain ⟨h1', h2', h3'⟩ := hA.mpr ⟨h1, h2, h3⟩
      exact ⟨⟨fun _ _ _ => False, fun _ _ => False, fun _ _ => False⟩, h1', h2', h3',
        Or.inl (Or.inl hr)⟩

/-- **The semantic characterization, first-order shaped.** -/
theorem isYes_iff_fo (hW : 2 ≤ Fintype.card W) :
    IsYes P.inst ↔ ∃ r1 : R1 W, ∀ r2 : R2 W, ∃ r3 : Intf.R3' W,
      P.intf.PsiFO P.hq P.hc r1 r2 r3 := by
  rw [P.isYes_iff_psi hP hW]
  simp only [P.exists_psi_iff_fo hP]

end PD

end Mem
