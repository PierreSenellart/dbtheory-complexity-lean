import Proof.HardSem

/-!
# The reduction from SAT-UNSAT: the two key equivalences, and correctness
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Hard

variable {A : Type} [Language.satPair.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

/-! ## More distinctness -/

section Ne

variable {σ σ' s s' : Bool} {c c' v w : A}

theorem vZ_ne_vX : vZ A σ c ≠ vX A σ' v := box_ne (by simp) (by simp) (x := fun _ => c) rfl (by simp)
theorem vZ_ne_vO : vZ A σ c ≠ vO A s c' w := box_ne (by simp) (by simp) (x := fun _ => c) rfl (by simp)
theorem vZ_ne_vT : vZ A σ c ≠ vT A := box_ne (by simp) (by simp) (x := fun _ => c) rfl (by simp)
theorem vZ_ne_vF : vZ A σ c ≠ vF A := box_ne (by simp) (by simp) (x := fun _ => c) rfl (by simp)
theorem vX_ne_vO : vX A σ v ≠ vO A s c' w := box_ne (by simp) (by simp) (x := fun _ => v) rfl (by simp)
theorem vX_ne_vT : vX A σ v ≠ vT A := box_ne (by simp) (by simp) (x := fun _ => v) rfl (by simp)
theorem vX_ne_vF : vX A σ v ≠ vF A := box_ne (by simp) (by simp) (x := fun _ => v) rfl (by simp)
theorem vO_ne_vT : vO A s c w ≠ vT A :=
  box_ne (by simp) (by simp) (x := ![c, w, c]) ⟨rfl, rfl⟩ (by simp)
theorem vO_ne_vF : vO A s c w ≠ vF A :=
  box_ne (by simp) (by simp) (x := ![c, w, c]) ⟨rfl, rfl⟩ (by simp)
theorem vZ_ne_zero : vZ A σ c ≠ 0 := box_ne_zero (by simp) (by simp) (x := fun _ => c) rfl
theorem vX_ne_zero : vX A σ v ≠ 0 := box_ne_zero (by simp) (by simp) (x := fun _ => v) rfl
theorem vO_ne_zero : vO A s c w ≠ 0 := box_ne_zero (by simp) (by simp) (x := ![c, w, c]) ⟨rfl, rfl⟩
theorem vT_ne_zero : vT A ≠ 0 :=
  box_ne_zero (by simp) (by simp) (x := fun _ => Classical.arbitrary A) trivial
theorem vF_ne_zero : vF A ≠ 0 :=
  box_ne_zero (by simp) (by simp) (x := fun _ => Classical.arbitrary A) trivial

end Ne

theorem atomSpec_mk (s : Bool) (t : HT) (x : Fin 3 → A) (h : Dom t x) :
    atomSpec s (tg (mk t x h)) (cr (mk t x h)) = atomSpec s t x := rfl

/-- Satisfiability of side `σ`, in terms of `Cl` and `Lit`. -/
def SatSide (A : Type) [Language.satPair.Structure A] (σ : Bool) : Prop :=
  ∃ ν : A → Prop, ∀ c : A, Cl σ c → ∃ w s, Lit σ s c w ∧ (ν w ↔ s = true)

omit [LinearOrder A] [Finite A] [Nonempty A] in
theorem satWith_iff (σ : Bool) :
    SatWith A (clSym σ) (litSym σ true) (litSym σ false) ↔ SatSide A σ := by
  unfold SatWith SatSide Cl Lit
  refine exists_congr fun ν => forall_congr' fun c => imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨x, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨x, true, h1, by simp [h2]⟩
    · exact ⟨x, false, h1, by simp [h2]⟩
  · rintro ⟨w, s, h1, h2⟩
    cases s
    · exact ⟨w, Or.inr ⟨h1, by simpa using h2⟩⟩
    · exact ⟨w, Or.inl ⟨h1, by simpa using h2⟩⟩

theorem occP_of_lit {σ s : Bool} {c w : A} (h : Lit σ s c w) : OccP σ c w := by
  cases s
  · exact Or.inr h
  · exact Or.inl h

/-! ## `q ⊆ q'`, i.e. `q' → q`… and `q → q'` iff `φ₁` is satisfiable -/

theorem hom_iff_sat1 :
    Problem.CQHom (Spec.eCQ 1 (Out A) true) (Spec.eCQ 1 (Out A) false) ↔ SatSide A true := by
  classical
  constructor
  · rintro ⟨g, hb, -⟩
    refine ⟨fun v => g (vX A true v) = vT A, fun c hc => ?_⟩
    have e1 : atomSpec true (.qcl true) (fun _ => c) = (nmCl A true c, [vZ A true c]) := by
      have : RealA true (.qcl true) (fun _ : Fin 3 => c) := ⟨Or.inl rfl, hc⟩
      simp [atomSpec, this, realAtom]
    have h1 := hb _ ((mem_body _ _).mpr ⟨mk (.qcl true) (fun _ => c) (dom_of_ne (by simp) (by simp) _), rfl⟩)
    rw [atomSpec_mk, e1] at h1
    simp only [List.map_cons, List.map_nil] at h1
    obtain ⟨a', ha'⟩ := (mem_body _ _).mp h1
    rcases inv_atom_cl ha' with ⟨ht, -, -, hr⟩ | ⟨-, s', -, -, hargs, hlit⟩
    · rw [ht] at hr
      simp [RealA] at hr
    set w := cr a' 1
    simp only [List.cons.injEq, and_true] at hargs
    have e2 : atomSpec true (.qocc true) ![c, w, c] =
        (nmOcc A true c w, [vZ A true c, vX A true w]) := by
      have : RealA true (.qocc true) ![c, w, c] := ⟨Or.inl rfl, hc, occP_of_lit hlit⟩
      simp [atomSpec, this, realAtom]
    have h2 := hb _ ((mem_body _ _).mpr ⟨mk (.qocc true) ![c, w, c] (dom_of_ne (by simp) (by simp) _), rfl⟩)
    rw [atomSpec_mk, e2] at h2
    simp only [List.map_cons, List.map_nil] at h2
    obtain ⟨a'', ha''⟩ := (mem_body _ _).mp h2
    rcases inv_atom_occ ha'' with ⟨ht, -, -, -, hr⟩ | ⟨-, s'', t'', -, -, -, hargs', -, himp⟩
    · rw [ht] at hr
      simp [RealA] at hr
    simp only [List.cons.injEq, and_true] at hargs'
    obtain ⟨hz, hx⟩ := hargs'
    rw [hargs] at hz
    obtain ⟨hs, -, hw⟩ := vO_inj hz
    rw [← hs] at himp
    have ht := himp hw.symm
    rw [ht] at hx
    refine ⟨w, s', hlit, ?_⟩
    simp only [hx]
    cases s'
    · simp [vT_ne_vF.symm]
    · simp
  · rintro ⟨ν, hν⟩
    have hch : ∀ c, ∃ w s, Cl true c → Lit true s c w ∧ (ν w ↔ s = true) := fun c => by
      by_cases hc : Cl true c
      · obtain ⟨w, s, h⟩ := hν c hc
        exact ⟨w, s, fun _ => h⟩
      · exact ⟨c, true, fun h => absurd h hc⟩
    choose wc sc hcs using hch
    let g : ℕ → ℕ := fun n =>
      if h : ∃ c, vZ A true c = n then vO A (sc h.choose) h.choose (wc h.choose)
      else if h' : ∃ v, vX A true v = n then (if ν h'.choose then vT A else vF A) else n
    have gz : ∀ c, g (vZ A true c) = vO A (sc c) c (wc c) := by
      intro c
      have h : ∃ c', vZ A true c' = vZ A true c := ⟨c, rfl⟩
      simp only [g, dif_pos h]
      rw [(vZ_inj h.choose_spec).2]
    have gx : ∀ v, g (vX A true v) = if ν v then vT A else vF A := by
      intro v
      have hz : ¬ ∃ c, vZ A true c = vX A true v := fun ⟨c, h⟩ => vZ_ne_vX h
      have h : ∃ v', vX A true v' = vX A true v := ⟨v, rfl⟩
      simp only [g, dif_neg hz, dif_pos h]
      rw [(vX_inj h.choose_spec).2]
    have gfix : ∀ n, (∀ c, vZ A true c ≠ n) → (∀ v, vX A true v ≠ n) → g n = n := by
      intro n h1 h2
      have hz : ¬ ∃ c, vZ A true c = n := fun ⟨c, h⟩ => h1 c h
      have hx : ¬ ∃ v, vX A true v = n := fun ⟨v, h⟩ => h2 v h
      simp only [g, dif_neg hz, dif_neg hx]
    have g0 : g 0 = 0 := gfix 0 (fun _ => vZ_ne_zero) (fun _ => vX_ne_zero)
    have gzf : ∀ c, g (vZ A false c) = vZ A false c := fun c =>
      gfix _ (fun c' h => by simpa using (vZ_inj h).1) (fun _ h => vZ_ne_vX h.symm)
    have gxf : ∀ v, g (vX A false v) = vX A false v := fun v =>
      gfix _ (fun _ h => vZ_ne_vX h) (fun v' h => by simpa using (vX_inj h).1)
    have go : ∀ s c w, g (vO A s c w) = vO A s c w := fun s c w =>
      gfix _ (fun _ h => vZ_ne_vO h) (fun _ h => vX_ne_vO h)
    have gt : g (vT A) = vT A := gfix _ (fun _ h => vZ_ne_vT h) (fun _ h => vX_ne_vT h)
    have gf : g (vF A) = vF A := gfix _ (fun _ h => vZ_ne_vF h) (fun _ h => vX_ne_vF h)
    refine ⟨g, fun β hβ => ?_, by simp [head_nil]⟩
    obtain ⟨a, rfl⟩ := (mem_body _ _).mp hβ
    rw [mem_body]
    by_cases hr : RealA true (tg a) (cr a)
    · rw [atomSpec, if_pos hr]
      generalize ht : tg a = t at hr ⊢
      generalize hx : cr a = x at hr ⊢
      cases t with
      | qocc σ =>
        cases σ with
        | true =>
          obtain ⟨-, hcl, -⟩ := hr
          set c := x 0
          set v := x 1
          obtain ⟨hl, hν'⟩ := hcs c hcl
          refine ⟨mk (.docc (sc c) (decide (ν v))) ![c, v, wc c] (dom_of_ne (by simp) (by simp) _), ?_⟩
          have hr' : RealA false (.docc (sc c) (decide (ν v))) ![c, v, wc c] := by
            refine ⟨hl, fun h => ?_⟩
            simp only [Matrix.cons_val] at h
            rw [← h]
            cases hs : sc c <;> simp_all
          rw [atomSpec_mk, atomSpec, if_pos hr']
          simp [realAtom, gz, gx, c, v]
        | false =>
          refine ⟨a, ?_⟩
          have hr' : RealA false (tg a) (cr a) := by rw [ht, hx]; exact ⟨Or.inr rfl, hr.2⟩
          rw [atomSpec, if_pos hr', ht, hx]
          simp [realAtom, gzf, gxf]
      | qcl σ =>
        cases σ with
        | true =>
          obtain ⟨-, hcl⟩ := hr
          set c := x 0
          obtain ⟨hl, -⟩ := hcs c hcl
          refine ⟨mk (.dcl (sc c)) ![c, wc c, c] (dom_of_ne (by simp) (by simp) _), ?_⟩
          have hr' : RealA false (.dcl (sc c)) ![c, wc c, c] := hl
          rw [atomSpec_mk, atomSpec, if_pos hr']
          simp [realAtom, gz, c]
        | false =>
          refine ⟨a, ?_⟩
          have hr' : RealA false (tg a) (cr a) := by rw [ht, hx]; exact ⟨Or.inr rfl, hr.2⟩
          rw [atomSpec, if_pos hr', ht, hx]
          simp [realAtom, gzf]
      | docc s t =>
        refine ⟨a, ?_⟩
        have hr' : RealA false (tg a) (cr a) := by rw [ht, hx]; exact hr
        rw [atomSpec, if_pos hr', ht, hx]
        cases t <;> simp [realAtom, go, gt, gf]
      | dcl s =>
        refine ⟨a, ?_⟩
        have hr' : RealA false (tg a) (cr a) := by rw [ht, hx]; exact hr
        rw [atomSpec, if_pos hr', ht, hx]
        simp [realAtom, go]
      | _ => exact absurd hr (by simp [RealA])
    · refine ⟨e0, ?_⟩
      have h0 : ¬ RealA false (tg (e0 : Out A)) (cr (e0 : Out A)) := by simp [tg_e0, RealA]
      rw [atomSpec, atomSpec, if_neg hr, if_neg h0]
      simp [g0]


theorem factSpec_mk (t : HT) (x : Fin 3 → A) (h : Dom t x) [Decidable (RealF t x)] :
    factSpec (mk t x h) = if RealF t x then realFact t x else (0, [jk A (mk t x h)]) := by
  unfold factSpec
  simp only [tg_mk, cr_mk]
  congr 1

theorem factSpec_real {t : HT} {x : Fin 3 → A} (h : Dom t x) (hr : RealF t x) :
    factSpec (mk t x h) = realFact t x := by
  classical
  rw [factSpec_mk, if_pos hr]

section Ne2

variable {σ s s' : Bool} {c c' v w : A}

theorem vO_ne_vZ : vO A s c w ≠ vZ A σ c' := fun h => vZ_ne_vO h.symm
theorem vO_ne_vX : vO A s c w ≠ vX A σ v := fun h => vX_ne_vO h.symm
theorem vT_ne_vZ : vT A ≠ vZ A σ c' := fun h => vZ_ne_vT h.symm
theorem vT_ne_vX : vT A ≠ vX A σ v := fun h => vX_ne_vT h.symm
theorem vF_ne_vZ : vF A ≠ vZ A σ c' := fun h => vZ_ne_vF h.symm
theorem vF_ne_vX : vF A ≠ vX A σ v := fun h => vX_ne_vF h.symm

end Ne2

/-! ## `q'` holds on the negative example iff `φ₂` is satisfiable -/

theorem eval_iff_sat2 :
    [] ∈ (Spec.eCQ 1 (Out A) false).eval (Spec.eEx 1 (Out A) false e0).1 ↔ SatSide A false := by
  classical
  constructor
  · rintro ⟨h, hb, -⟩
    refine ⟨fun v => h (vX A false v) = wT A false, fun c hc => ?_⟩
    have e1 : atomSpec false (.qcl false) (fun _ => c) = (nmCl A false c, [vZ A false c]) := by
      have : RealA false (.qcl false) (fun _ : Fin 3 => c) := ⟨Or.inr rfl, hc⟩
      simp [atomSpec, this, realAtom]
    have h1 := hb _ ((mem_body _ _).mpr ⟨mk (.qcl false) (fun _ => c) (dom_of_ne (by simp) (by simp) _), rfl⟩)
    rw [atomSpec_mk, e1] at h1
    simp only [List.map_cons, List.map_nil] at h1
    obtain ⟨f, hf⟩ := (mem_N _).mp h1
    obtain ⟨s', -, -, hargs, hlit⟩ := inv_fact_cl hf
    set w := cr f 1
    simp only [List.cons.injEq, and_true] at hargs
    have e2 : atomSpec false (.qocc false) ![c, w, c] =
        (nmOcc A false c w, [vZ A false c, vX A false w]) := by
      have : RealA false (.qocc false) ![c, w, c] := ⟨Or.inr rfl, hc, occP_of_lit hlit⟩
      simp [atomSpec, this, realAtom]
    have h2 := hb _ ((mem_body _ _).mpr ⟨mk (.qocc false) ![c, w, c] (dom_of_ne (by simp) (by simp) _), rfl⟩)
    rw [atomSpec_mk, e2] at h2
    simp only [List.map_cons, List.map_nil] at h2
    obtain ⟨f', hf'⟩ := (mem_N _).mp h2
    obtain ⟨s'', t'', -, -, -, hargs', -, himp⟩ := inv_fact_occ hf'
    simp only [List.cons.injEq, and_true] at hargs'
    obtain ⟨hz, hx⟩ := hargs'
    rw [hargs] at hz
    obtain ⟨-, hs, -, hw⟩ := wO_inj hz
    rw [← hs] at himp
    have ht := himp hw.symm
    rw [ht] at hx
    refine ⟨w, s', hlit, ?_⟩
    simp only [hx]
    cases s'
    · simp [wT_ne_wF.symm]
    · simp
  · rintro ⟨ν, hν⟩
    have hch : ∀ c, ∃ w s, Cl false c → Lit false s c w ∧ (ν w ↔ s = true) := fun c => by
      by_cases hc : Cl false c
      · obtain ⟨w, s, h⟩ := hν c hc
        exact ⟨w, s, fun _ => h⟩
      · exact ⟨c, true, fun h => absurd h hc⟩
    choose wc sc hcs using hch
    let h : ℕ → ℕ := fun n =>
      if n = 0 then jk A e0
      else if hz : ∃ c, vZ A false c = n then wO A false (sc hz.choose) hz.choose (wc hz.choose)
      else if hx : ∃ v, vX A false v = n then (if ν hx.choose then wT A false else wF A false)
      else if ho : ∃ p : Bool × A × A, vO A p.1 p.2.1 p.2.2 = n then
        wO A true ho.choose.1 ho.choose.2.1 ho.choose.2.2
      else if n = vT A then wT A true
      else if n = vF A then wF A true else 0
    have h0 : h 0 = jk A e0 := by simp [h]
    have hz : ∀ c, h (vZ A false c) = wO A false (sc c) c (wc c) := by
      intro c
      have e : ∃ c', vZ A false c' = vZ A false c := ⟨c, rfl⟩
      simp only [h, if_neg vZ_ne_zero, dif_pos e]
      rw [(vZ_inj e.choose_spec).2]
    have hx : ∀ v, h (vX A false v) = if ν v then wT A false else wF A false := by
      intro v
      have nz : ¬ ∃ c, vZ A false c = vX A false v := fun ⟨c, e⟩ => vZ_ne_vX e
      have e : ∃ v', vX A false v' = vX A false v := ⟨v, rfl⟩
      simp only [h, if_neg vX_ne_zero, dif_neg nz, dif_pos e]
      rw [(vX_inj e.choose_spec).2]
    have ho : ∀ s c w, h (vO A s c w) = wO A true s c w := by
      intro s c w
      have nz : ¬ ∃ c', vZ A false c' = vO A s c w := fun ⟨c', e⟩ => vZ_ne_vO e
      have nx : ¬ ∃ v, vX A false v = vO A s c w := fun ⟨v, e⟩ => vX_ne_vO e
      have e : ∃ p : Bool × A × A, vO A p.1 p.2.1 p.2.2 = vO A s c w := ⟨(s, c, w), rfl⟩
      simp only [h, if_neg vO_ne_zero, dif_neg nz, dif_neg nx, dif_pos e]
      obtain ⟨e1, e2, e3⟩ := vO_inj e.choose_spec
      rw [e1, e2, e3]
    have hT : h (vT A) = wT A true := by
      have nz : ¬ ∃ c', vZ A false c' = vT A := fun ⟨c', e⟩ => vZ_ne_vT e
      have nx : ¬ ∃ v, vX A false v = vT A := fun ⟨v, e⟩ => vX_ne_vT e
      have no : ¬ ∃ p : Bool × A × A, vO A p.1 p.2.1 p.2.2 = vT A := fun ⟨p, e⟩ => vO_ne_vT e
      simp only [h, if_neg vT_ne_zero, dif_neg nz, dif_neg nx, dif_neg no, if_true]
    have hF : h (vF A) = wF A true := by
      have nz : ¬ ∃ c', vZ A false c' = vF A := fun ⟨c', e⟩ => vZ_ne_vF e
      have nx : ¬ ∃ v, vX A false v = vF A := fun ⟨v, e⟩ => vX_ne_vF e
      have no : ¬ ∃ p : Bool × A × A, vO A p.1 p.2.1 p.2.2 = vF A := fun ⟨p, e⟩ => vO_ne_vF e
      simp only [h, if_neg vF_ne_zero, dif_neg nz, dif_neg nx, dif_neg no,
        if_neg vT_ne_vF.symm, if_true]
    refine ⟨h, fun β hβ => ?_, by simp [head_nil]⟩
    obtain ⟨a, rfl⟩ := (mem_body _ _).mp hβ
    rw [mem_N]
    by_cases hr : RealA false (tg a) (cr a)
    · rw [atomSpec, if_pos hr]
      generalize ht : tg a = t at hr ⊢
      generalize hxa : cr a = x at hr ⊢
      cases t with
      | qocc σ =>
        obtain ⟨hσ, hcl, -⟩ := hr
        obtain rfl : σ = false := by simpa using hσ
        set c := x 0
        set v := x 1
        obtain ⟨hl, hν'⟩ := hcs c hcl
        have hr' : RealF (.focc false (sc c) (decide (ν v))) ![c, v, wc c] := by
          refine ⟨hl, fun e => ?_⟩
          simp only [Matrix.cons_val] at e
          rw [← e]
          cases hs : sc c <;> simp_all
        refine ⟨mk (.focc false (sc c) (decide (ν v))) ![c, v, wc c] (dom_of_ne (by simp) (by simp) _), ?_⟩
        rw [factSpec_real _ hr']
        simp [realAtom, realFact, hz, hx, c, v]
      | qcl σ =>
        obtain ⟨hσ, hcl⟩ := hr
        obtain rfl : σ = false := by simpa using hσ
        set c := x 0
        obtain ⟨hl, -⟩ := hcs c hcl
        have hr' : RealF (.fcl false (sc c)) ![c, wc c, mn] := ⟨hl, isMin_mn⟩
        refine ⟨mk (.fcl false (sc c)) ![c, wc c, mn] (dom_of_ne (by simp) (by simp) _), ?_⟩
        rw [factSpec_real _ hr']
        simp [realAtom, realFact, hz, c]
      | docc s t =>
        have hr' : RealF (.focc true s t) x := hr
        refine ⟨mk (.focc true s t) x (dom_of_ne (by simp) (by simp) _), ?_⟩
        rw [factSpec_real _ hr']
        cases t <;> simp [realAtom, realFact, ho, hT, hF]
      | dcl s =>
        have hr' : RealF (.fcl true s) ![x 0, x 1, mn] := ⟨hr, isMin_mn⟩
        refine ⟨mk (.fcl true s) ![x 0, x 1, mn] (dom_of_ne (by simp) (by simp) _), ?_⟩
        rw [factSpec_real _ hr']
        simp [realAtom, realFact, ho]
      | _ => exact absurd hr (by simp [RealA])
    · refine ⟨e0, ?_⟩
      have hn : ¬ RealF (tg (e0 : Out A)) (cr (e0 : Out A)) := by simp [tg_e0, RealF]
      rw [factSpec, if_neg hn, atomSpec, if_neg hr]
      simp [h0]


/-! ## Correctness -/

theorem isYes_iff :
    Problem.IsYes 1 (Spec.eInst 1 (Out A)) ↔ SatSide A true ∧ ¬ SatSide A false := by
  classical
  have hq : (Spec.eInst 1 (Out A)).q = Spec.eCQ 1 (Out A) true := rfl
  have hq' : (Spec.eInst 1 (Out A)).q' = Spec.eCQ 1 (Out A) false := rfl
  have hpos : (Spec.eInst 1 (Out A)).E.pos = ∅ := eExs_true
  have hneg : (Spec.eInst 1 (Out A)).E.neg = {Spec.eEx 1 (Out A) false e0} := eExs_false
  have hsafe : ∀ s, (Spec.eCQ 1 (Out A) s).Safe := fun s y hy => by
    rw [head_nil] at hy
    simp at hy
  have harity : (Spec.eCQ 1 (Out A) false).arity = (Spec.eCQ 1 (Out A) true).arity := by
    simp [Problem.CQ.arity, head_nil]
  have hwf : Problem.WellFormed (Spec.eInst 1 (Out A)) := by
    refine ⟨hsafe true, hsafe false, harity, fun e he => ?_⟩
    rw [hpos, hneg] at he
    simp only [Finset.empty_union, Finset.mem_singleton] at he
    subst he
    rw [N_tuple, hq]
    simp [Problem.CQ.arity, head_nil]
  have hnum : (Spec.eInst 1 (Out A)).numExamples ≤ 1 := by
    simp [Problem.Instance.numExamples, hpos, hneg]
  unfold Problem.IsYes
  rw [Problem.isCodGeneralization_iff _ _ _ (Fin.elim0 : Fin 0 → Problem.DataExample)
    (fun e => by rw [hpos]; simp), Problem.prodHom_zero, hq, hq', hom_iff_sat1]
  have hcand : Problem.Candidate (Spec.eCQ 1 (Out A) true) (Spec.eInst 1 (Out A)).E
      (Spec.eCQ 1 (Out A) false) := by
    refine ⟨hsafe false, harity, ?_⟩
    rintro s ⟨α, hα, rfl⟩
    exact Or.inl ⟨α, body_subset α hα, rfl⟩
  have hcont : Problem.Contained (Spec.eCQ 1 (Out A) true) (Spec.eCQ 1 (Out A) false) :=
    Problem.contained_iff_hom.mpr ⟨id, fun β hβ => by simpa using body_subset β hβ,
      by simp [head_nil]⟩
  have hfits : Problem.Fits (Spec.eCQ 1 (Out A) false) (Spec.eInst 1 (Out A)).E ↔
      ¬ SatSide A false := by
    rw [← eval_iff_sat2]
    constructor
    · intro h
      have := h.2 _ (by rw [hneg]; exact Finset.mem_singleton_self _)
      rwa [N_tuple] at this
    · intro h
      refine ⟨fun e he => by rw [hpos] at he; simp at he, fun e he => ?_⟩
      rw [hneg, Finset.mem_singleton] at he
      subst he
      rwa [N_tuple]
  rw [hfits]
  tauto

end Hard
