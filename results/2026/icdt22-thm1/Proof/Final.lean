import Proof.Struct

/-!
# Languages of the output structure, and the reduction
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Thm1

open FirstOrder Language Structure DescriptiveComplexity Spec

variable {A : Type} [Language.transSys.Structure A] [LinearOrder A]

/-- The letter read off a symbol element. -/
def toL (b : BB A) : LTag × A :=
  ((match tg b with
    | .inl ℓ => ℓ
    | _ => .start), co b)

theorem toL_of {b : BB A} {ℓ : LTag} (h : tg b = .inl ℓ) : toL b = (ℓ, co b) := by
  simp [toL, h]

theorem run_inv (f : Fam) (x : A) : ∀ (u : List (LTag × A)) (σ0 : St) (y0 : A),
    σ0.fam = f → (f.ownerSame = true → y0 = x) → DomP σ0.dom y0 → ∀ σ y,
      runL (σ0, y0) u = some (σ, y) → σ.fam = f ∧ (f.ownerSame = true → y = x) ∧ DomP σ.dom y
  | [], σ0, y0, h1, h2, h3, σ, y, h => by
      simp only [runL_nil, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨h1, h2, h3⟩
  | a :: u, σ0, y0, h1, h2, h3, σ, y, h => by
      rw [runL_cons] at h
      cases hs : stepL (σ0, y0) a with
      | none => rw [hs] at h; simp at h
      | some t =>
          rw [hs] at h
          simp only [Option.bind_some] at h
          obtain ⟨sel, hδ, hco⟩ := stepL_some hs
          refine run_inv f x u t.1 t.2 ((δ_some hδ).1.trans h1) ?_ ?_ σ y h
          · intro ho
            rcases δ_sel hδ with ⟨rfl, -⟩ | ⟨rfl, -, hF⟩
            · rw [hco]; exact h2 ho
            · rw [← h1, hF] at ho; simp [Fam.ownerSame] at ho
          · rcases δ_sel hδ with ⟨rfl, hd | hd⟩ | ⟨rfl, hd, -⟩
            · rw [hd, hco]; exact h3
            · rw [hd]; trivial
            · rw [hd]; trivial

theorem breach_snoc (v : BB A) (w : List (BB A)) (a : BB A) :
    breach v (w ++ [a]) = bstep v (breach v w) a := by
  simp [breach, List.foldl_append]

theorem mem_breach (v : BB A) (f : Fam) (hv : tg v = .inr (.inl f)) (w : List (BB A)) :
    (∀ a ∈ w, RVSym a) → ∀ s, s ∈ breach v w ↔
      ∃ σ, tg s = .inr (.inr σ) ∧ runL (f.init, co v) (w.map toL) = some (σ, co s) := by
  have hdv : DomP f.init.dom (co v) := by
    have := dom_of v; rw [hv] at this; rw [init_dom]; exact this
  induction w using List.reverseRecOn with
  | nil =>
      intro _ s
      simp only [breach, List.foldl_nil, Set.mem_ofPred_eq, List.map_nil, runL_nil,
        Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨σ, hs, hσ⟩ := (init_iff s).1 h1
        obtain ⟨σ', f', hs', hv', hf, ho⟩ := (stateOf_iff s v).1 h2
        rw [hs] at hs'; rw [hv] at hv'
        simp only [Sum.inr.injEq, Sum.inl.injEq] at hs' hv'
        subst hs' hv'
        refine ⟨σ, hs, by rw [hσ, hf], ?_⟩
        cases ho' : σ.fam.ownerSame
        · have h1 := dom_of s
          rw [hs, tagDom, hσ, init_dom, fam_dom_min _ ho'] at h1
          have h2 := dom_of v
          rw [hv, tagDom] at h2
          rw [hf] at ho'
          rw [fam_dom_min _ ho'] at h2
          exact min_unique h2 h1
        · rw [hf] at ho'; exact ho ho'
      · rintro ⟨σ, hs, rfl, hco⟩
        refine ⟨(init_iff s).2 ⟨_, hs, by rw [init_fam]⟩, (stateOf_iff s v).2
          ⟨_, f, hs, hv, init_fam f, fun _ => hco⟩⟩
  | append_singleton w a ih =>
      intro hw t
      have ih := ih (fun b hb => hw b (List.mem_append_left _ hb))
      have hsa : ∃ ℓ, tg a = .inl ℓ := (sym_iff a).1 (hw a (by simp))
      rw [breach_snoc, List.map_append, List.map_singleton, runL_concat]
      simp only [bstep, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨s, hsK, hT, hSt⟩
        obtain ⟨σ, hs, hrun⟩ := (ih s).1 hsK
        obtain ⟨σ1, ℓ, σ', hs1, ha, ht, hstep⟩ := (trans_iff s a t).1 hT
        rw [hs] at hs1
        simp only [Sum.inr.injEq] at hs1
        subst hs1
        refine ⟨σ', ht, ?_⟩
        rw [hrun, Option.bind_some, toL_of ha]
        exact hstep
      · rintro ⟨σ', ht, hrun⟩
        cases hr : runL (f.init, co v) (w.map toL) with
        | none => rw [hr] at hrun; simp at hrun
        | some p =>
            rw [hr, Option.bind_some] at hrun
            obtain ⟨σ, y⟩ := p
            obtain ⟨-, -, hd⟩ := run_inv f (co v) _ f.init (co v) (init_fam f) (fun _ => rfl)
              hdv σ y hr
            let s : BB A := mkB (.inr (.inr σ)) y hd
            have hsK : s ∈ breach v w := (ih s).2 ⟨σ, rfl, hr⟩
            obtain ⟨ℓ, ha⟩ := hsa
            rw [toL_of ha] at hrun
            refine ⟨s, hsK, (trans_iff s a t).2 ⟨σ, ℓ, σ', rfl, ha, ht, hrun⟩, ?_⟩
            obtain ⟨hf, ho, -⟩ := run_inv f (co v) (w.map toL ++ [toL a]) f.init (co v)
              (init_fam f) (fun _ => rfl) hdv σ' (co t) (by
                rw [runL_concat, hr, Option.bind_some, toL_of ha]; exact hrun)
            exact (stateOf_iff t v).2 ⟨σ', f, ht, hv, hf, fun h => (ho h).symm⟩

theorem bacc_iff (v : BB A) (f : Fam) (hv : tg v = .inr (.inl f)) (w : List (BB A))
    (hw : ∀ a ∈ w, RVSym a) : BAcc v w ↔ AccL f (co v) (w.map toL) := by
  have hdv : DomP f.init.dom (co v) := by
    have := dom_of v; rw [hv] at this; rw [init_dom]; exact this
  constructor
  · rintro ⟨s, hs, hfin⟩
    obtain ⟨σ, hσ, hrun⟩ := (mem_breach v f hv w hw s).1 hs
    obtain ⟨σ', hσ', hf⟩ := (final_iff s).1 hfin
    rw [hσ] at hσ'
    simp only [Sum.inr.injEq] at hσ'
    subst hσ'
    exact ⟨_, hrun, hf⟩
  · rintro ⟨⟨σ, y⟩, hrun, hf⟩
    obtain ⟨-, -, hd⟩ := run_inv f (co v) _ f.init (co v) (init_fam f) (fun _ => rfl) hdv σ y hrun
    exact ⟨mkB (.inr (.inr σ)) y hd, (mem_breach v f hv w hw _).2 ⟨σ, rfl, hrun⟩,
      (final_iff _).2 ⟨σ, rfl, hf⟩⟩

/-! ### The criterion for the output structure -/

section Final

variable [Finite A] [Nonempty A]

theorem exists_minA : ∃ m0 : A, IsMinA m0 := by
  obtain ⟨m, hm⟩ := Finite.exists_min (id : A → A)
  exact ⟨m, hm⟩

instance : Finite (BB A) := RelFOInterpretation.mapRel_finite _ _

theorem sym_eq_of_toL {b b' : BB A} (hb : RVSym b) (hb' : RVSym b') (h : toL b = toL b') :
    b = b' := by
  obtain ⟨ℓ, hℓ⟩ := (sym_iff b).1 hb
  obtain ⟨ℓ', hℓ'⟩ := (sym_iff b').1 hb'
  rw [toL_of hℓ, toL_of hℓ'] at h
  simp only [Prod.mk.injEq] at h
  exact BB.ext (by rw [hℓ, hℓ', h.1]) h.2

theorem toL_sym (b : BB A) (hb : RVSym b) : tg b = .inl (toL b).1 := by
  obtain ⟨ℓ, hℓ⟩ := (sym_iff b).1 hb
  rw [toL_of hℓ, hℓ]

/-- The marker elements. -/
def mk0 {m0 : A} (hm0 : IsMinA m0) (t : Tag) (ht : tagDom t = .min) : BB A :=
  mkB t m0 (by rw [ht]; exact hm0)

theorem eq_mk0 {m0 : A} (hm0 : IsMinA m0) {t : Tag} (ht : tagDom t = .min) {b : BB A}
    (hb : tg b = t) : b = mk0 hm0 t ht :=
  BB.ext hb (co_of_min_dom hm0 b (by rw [hb, ht]))

theorem problem_BB_iff (q : Problem.Param) : problem q (BB A) ↔ ¬ SuccinctReachable A := by
  classical
  obtain ⟨m0, hm0⟩ := exists_minA (A := A)
  let qB := mk0 hm0 (.inr (.inl .Q)) rfl
  let stB := mk0 hm0 (.inl .start) rfl
  let enB := mk0 hm0 (.inl .stop) rfl
  have hst : RVSym stB := (sym_iff _).2 ⟨_, rfl⟩
  have hen : RVSym enB := (sym_iff _).2 ⟨_, rfl⟩
  have hne : stB ≠ enB := fun h => by
    have := congrArg tg h
    simp [stB, enB, mk0] at this
  have htoLst : toL stB = (.start, m0) := toL_of rfl
  have htoLen : toL enB = (.stop, m0) := toL_of rfl
  -- inner symbols are those with a `Γ` letter
  have hinner : ∀ b : BB A, BInner stB enB b ↔ RVSym b ∧ IsSymT (toL b).1 := by
    intro b
    constructor
    · rintro ⟨hb, h1, h2⟩
      refine ⟨hb, fun h => h1 ?_, fun h => h2 ?_⟩
      · exact eq_mk0 hm0 rfl (by rw [toL_sym b hb, h])
      · exact eq_mk0 hm0 rfl (by rw [toL_sym b hb, h])
    · rintro ⟨hb, h1, h2⟩
      refine ⟨hb, fun h => h1 ?_, fun h => h2 ?_⟩
      · rw [h, htoLst]
      · rw [h, htoLen]
  have hmapw : ∀ u : List (BB A),
      (stB :: (u ++ [enB])).map toL = (.start, m0) :: (u.map toL ++ [(.stop, m0)]) := by
    intro u; simp [htoLst, htoLen]
  have hQ : ∀ w : List (BB A), (∀ a ∈ w, RVSym a) →
      (BAcc qB w ↔ ∃ u, w = stB :: (u ++ [enB]) ∧ ∀ a ∈ u, BInner stB enB a) := by
    intro w hw
    rw [bacc_iff qB .Q rfl w hw, accQ_iff]
    constructor
    · rintro ⟨a, uL, b, hw', ha, hb, hu⟩
      obtain ⟨a', l1, rfl, ha', hl1⟩ := List.map_eq_cons_iff.1 hw'
      obtain ⟨u, l2, rfl, hu', hl2⟩ := List.map_eq_append_iff.1 hl1
      obtain ⟨b', rfl, hb'⟩ := List.map_eq_singleton_iff.1 hl2
      have hwa : ∀ c ∈ a' :: (u ++ [b']), RVSym c := hw
      refine ⟨u, ?_, fun c hc => (hinner c).2 ⟨hwa c (by simp [hc]), ?_⟩⟩
      · have e1 : a' = stB := eq_mk0 hm0 rfl (by
          rw [toL_sym a' (hwa a' (by simp)), ha', ha])
        have e2 : b' = enB := eq_mk0 hm0 rfl (by
          rw [toL_sym b' (hwa b' (by simp)), hb', hb])
        rw [e1, e2]
      · exact hu _ (by rw [← hu']; exact List.mem_map_of_mem hc)
    · rintro ⟨u, rfl, hu⟩
      refine ⟨_, u.map toL, _, hmapw u, rfl, rfl, fun c hc => ?_⟩
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
      exact ((hinner b).1 (hu b hb)).2
  have hV : ∀ v : BB A, RVView v → ∀ w : List (BB A), (∀ a ∈ w, RVSym a) →
      BAcc v w → BAcc qB w := by
    intro v hv w hw hacc
    obtain ⟨f, hf, -⟩ := (view_iff v).1 hv
    rw [bacc_iff v f hf w hw] at hacc
    rw [bacc_iff qB .Q rfl w hw, accQ_iff]
    exact acc_shape hacc
  rw [problem_iff q (wf_BB hm0) qB stB enB ((query_iff _).2 rfl) hst hen hne hQ hV]
  -- the enumeration
  have : Fintype A := Fintype.ofFinite A
  let xs : List A := (Finset.univ : Finset A).sort (· ≤ ·)
  have hE : Enum xs := by
    refine ⟨((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp
      fun h => lt_of_le_of_ne h.1 h.2, fun x => ?_⟩
    simp [xs]
  rw [← core hE m0 m0 m0]
  constructor
  · intro h uL huL
    -- lift the letters to elements
    have hlift : ∀ uL : List (LTag × A), (∀ a ∈ uL, IsSymT a.1) →
        ∃ u : List (BB A), (∀ a ∈ u, BInner stB enB a) ∧ u.map toL = uL := by
      intro uL huL
      induction uL with
      | nil => exact ⟨[], by simp, rfl⟩
      | cons a uL ih =>
          obtain ⟨u, hu, hmap⟩ := ih fun c hc => huL c (List.mem_cons_of_mem _ hc)
          obtain ⟨ℓ, y⟩ := a
          have ha := huL _ List.mem_cons_self
          have hd : DomP (tagDom (.inl ℓ)) y := by
            cases ℓ with
            | start => exact absurd rfl ha.1
            | stop => exact absurd rfl ha.2
            | sym k b => trivial
          refine ⟨mkB (.inl ℓ) y hd :: u, ?_, by simp [hmap, toL_of]⟩
          intro c hc
          rcases List.mem_cons.1 hc with rfl | hc
          · exact (hinner _).2 ⟨(sym_iff _).2 ⟨ℓ, rfl⟩, by rw [toL_of rfl]; exact ha⟩
          · exact hu c hc
    obtain ⟨u, hu, rfl⟩ := hlift uL huL
    obtain ⟨v, hv, hacc⟩ := h u hu
    have hsyms : ∀ a ∈ stB :: (u ++ [enB]), RVSym a := by
      intro a ha
      rw [mem_wrap] at ha
      rcases ha with rfl | ha | rfl
      · exact hst
      · exact (hu a ha).1
      · exact hen
    obtain ⟨f, hf, hfQ⟩ := (view_iff v).1 hv
    rw [bacc_iff v f hf _ hsyms, hmapw] at hacc
    have hdv := dom_of v
    rw [hf] at hdv
    cases f with
    | Q => exact absurd rfl hfQ
    | F =>
        left
        rwa [co_of_min_dom hm0 v (by rw [hf]; rfl)] at hacc
    | C g => exact Or.inr (Or.inl ⟨g, co v, hdv, hacc⟩)
    | L g => exact Or.inr (Or.inr ⟨g, co v, hacc⟩)
  · intro h u hu
    have hsyms : ∀ a ∈ stB :: (u ++ [enB]), RVSym a := by
      intro a ha
      rw [mem_wrap] at ha
      rcases ha with rfl | ha | rfl
      · exact hst
      · exact (hu a ha).1
      · exact hen
    have huL : ∀ a ∈ u.map toL, IsSymT a.1 := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact ((hinner b).1 (hu b hb)).2
    rcases h (u.map toL) huL with hF | ⟨g, c, hc, hC⟩ | ⟨g, z, hL⟩
    · let v := mk0 hm0 (.inr (.inl .F)) rfl
      refine ⟨v, (view_iff v).2 ⟨.F, rfl, by simp⟩, ?_⟩
      rw [bacc_iff v .F rfl _ hsyms, hmapw]
      exact hF
    · let v : BB A := mkB (.inr (.inl (.C g))) c hc
      refine ⟨v, (view_iff v).2 ⟨.C g, rfl, by simp⟩, ?_⟩
      rw [bacc_iff v (.C g) rfl _ hsyms, hmapw]
      exact hC
    · let v : BB A := mkB (.inr (.inl (.L g))) z trivial
      refine ⟨v, (view_iff v).2 ⟨.L g, rfl, by simp⟩, ?_⟩
      rw [bacc_iff v (.L g) rfl _ hsyms, hmapw]
      exact hL

end Final

end Thm1
