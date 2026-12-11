import Proof.Mem.Sem

/-!
# The certificate and `AbsYes`: the semantic conditions
-/

set_option linter.unusedSectionVars false

namespace EDF.Mem
open Problem Spec FirstOrder Language

variable {A : Type} [L.Structure A] [Finite A] (hwf : WFCore A)

section NoQ
include hwf

theorem symOf_eq_iff {a a' : A} (ha : ∃ s, EFSym a s) (ha' : ∃ s, EFSym a' s) :
    symOf a' = symOf a ↔ SameSym a a' := by
  constructor
  · intro h; exact ⟨symOf a, symOf_spec ha, h ▸ symOf_spec ha'⟩
  · rintro ⟨s, hs, hs'⟩; rw [symOf_eq hwf hs, symOf_eq hwf hs']

theorem qf_sym {a : A} (h : QF a) : ∃ s, EFSym a s := by
  obtain ⟨e, he, -, hf⟩ := h; exact exists_sym' hwf hf he

end NoQ

variable (hnb : ∀ a : A, ¬ EFBad a)
  {q0 : A} (hq0 : EFEx q0 ∧ EFQuery q0) {t0 : List A} (ht0 : RepTupB q0 t0)
include hwf hnb hq0 ht0

theorem query_eq {e : A} (he : EFEx e) (hq : EFQuery e) : e = q0 := by
  obtain ⟨e₀, -, -, hu⟩ := hwf.2.2.2.2.1
  rw [hu e he hq, hu q0 hq0.1 hq0.2]

theorem qf_iff {a : A} : QF a ↔ EFFactOf a q0 :=
  ⟨fun ⟨e, he, hq, hf⟩ => query_eq hwf hnb hq0 ht0 he hq ▸ hf, fun h => ⟨q0, hq0.1, hq0.2, h⟩⟩

theorem qt_iff {m w : A} : QT m w ↔ EFTup q0 m w :=
  ⟨fun ⟨e, he, hq, hf⟩ => query_eq hwf hnb hq0 ht0 he hq ▸ hf, fun h => ⟨q0, hq0.1, hq0.2, h⟩⟩

/-- The tuple of the query, mapped. -/
theorem t0_map_iff {W : Type} {e : A} (he : EFEx e) {t : List W} (R : A → W → Prop)
    (ht : ∀ i w, t[i]? = some w ↔ ∃ m, rk m = i ∧ R m w)
    (hR : ∀ m w, R m w → ∃ w', EFTup e m w') (h : A → W) :
    t0.map h = t ↔ ∀ m w, QT m w → R m (h w) := by
  rw [tuple_map_iff hwf hq0.1 he ht0 R ht hR h]
  exact forall_congr' fun m => forall_congr' fun w =>
    imp_congr_left (qt_iff hwf hnb hq0 ht0).symm

theorem t0_self_iff (h : A → A) : t0.map h = t0 ↔ ∀ m w, QT m w → h w = w := by
  rw [t0_map_iff hwf hnb hq0 ht0 hq0.1 (fun m w => EFTup q0 m w) (repTupB_get ht0)
    (fun m w h => ⟨w, h⟩) h]
  refine forall_congr' fun m => forall_congr' fun w => ⟨fun H hq => ?_, fun H hq => ?_⟩
  · have hq' := (qt_iff hwf hnb hq0 ht0).1 hq
    exact tup_fun hwf (H hq) hq'
  · rw [H hq]; exact (qt_iff hwf hnb hq0 ht0).1 hq

theorem atoms_sysEx_q0 : (sysEx q0).atoms = (FactsB q0 : Set (GAtom A)) := atoms_sysEx hwf hnb hq0.1

theorem mem_gadom_C1 {C1 : A → Prop} (hC : ∀ a, C1 a → QF a) {v : A} :
    v ∈ gadom (sysC1 C1).atoms ↔ ∃ a m, C1 a ∧ EFArg a m v :=
  Sys.mem_gadom_good hwf (good_sysC1 hwf hnb hC)

/-! ### The homomorphism from the query to `C₁` -/

theorem homH_iff {C1 : A → Prop} (hC : ∀ a, C1 a → QF a) :
    (∃ H, HOK C1 H) ↔ GHomTo (FactsB q0) t0 (sysC1 C1).atoms t0 := by
  classical
  have hS := good_sysEx hwf hnb hq0.1
  have hT := good_sysC1 hwf hnb hC
  rw [← atoms_sysEx_q0 hwf hnb hq0 ht0]
  constructor
  · rintro ⟨H, hfun, htot, hhom, hfix⟩
    let h : A → A := fun w => if hx : ∃ w', H w w' then Classical.choose hx else w
    have hH : ∀ w, QV w → H w (h w) := by
      intro w hw
      obtain hx := htot w hw
      simp only [h, dite_eq_left hx]; exact Classical.choose_spec hx
    refine ⟨h, (Sys.hom_iff hwf hS hT h).2 fun (a : A) ha => ?_, ?_⟩
    · have hqa : QF a := (qf_iff hwf hnb hq0 ht0).2 ha
      obtain ⟨a', hC1, hsame, htr⟩ := hhom a hqa
      refine ⟨a', hC1, (symOf_eq_iff hwf (qf_sym hwf hqa) (qf_sym hwf (hC a' hC1))).2 hsame,
        fun m w hw => htr m w (h w) hw (hH w (Or.inl ⟨a, m, hqa, hw⟩))⟩
    · rw [t0_self_iff hwf hnb hq0 ht0]
      intro m w hq
      exact hfun w _ _ (hH w (Or.inr ⟨m, hq⟩)) (hfix m w hq)
  · rintro ⟨h, hh1, hh2⟩
    refine ⟨fun w w' => h w = w', fun w w1 w2 h1 h2 => h1.symm.trans h2,
      fun w _ => ⟨_, rfl⟩, fun a ha => ?_, ?_⟩
    · obtain ⟨a', hC1, hsym, htr⟩ := (Sys.hom_iff hwf hS hT h).1 hh1 a
        ((qf_iff hwf hnb hq0 ht0).1 ha)
      exact ⟨a', hC1, (symOf_eq_iff hwf (qf_sym hwf ha) (qf_sym hwf (hC a' hC1))).1 hsym,
        fun m w w' hw hw' => hw' ▸ htr m w hw⟩
    · exact (t0_self_iff hwf hnb hq0 ht0 h).1 hh2

/-! ### `C₁` is a core -/

theorem coreC1_iff {C1 : A → Prop} (hC : ∀ a, C1 a → QF a) :
    (∀ K, C1CoreOK C1 K) ↔ GIsCore (sysC1 C1).atoms t0 := by
  classical
  have hT := good_sysC1 hwf hnb hC
  constructor
  · intro HK h ⟨hh1, hh2⟩ v hv
    have hprem := HK (fun u v => h u = v) ⟨fun w w1 w2 h1 h2 => h1.symm.trans h2,
      fun w _ => ⟨_, rfl⟩, fun a ha => ?_, fun m w hq => (t0_self_iff hwf hnb hq0 ht0 h).1 hh2 m w hq⟩
    · rw [mem_gadom_C1 hwf hnb hq0 ht0 hC] at hv
      obtain ⟨u, hu, hu'⟩ := hprem v hv
      exact ⟨u, (mem_gadom_C1 hwf hnb hq0 ht0 hC).2 hu, hu'⟩
    · obtain ⟨a', hC1, hsym, htr⟩ := (Sys.hom_iff hwf hT hT h).1 hh1 a ha
      exact ⟨a', hC1, (symOf_eq_iff hwf (qf_sym hwf (hC a ha)) (qf_sym hwf (hC a' hC1))).1 hsym,
        fun m w w' hw hw' => hw' ▸ htr m w hw⟩
  · intro hcore K ⟨hfun, htot, hhom, hfix⟩ w hw
    let h : A → A := fun w => if hx : ∃ w', K w w' then Classical.choose hx else w
    have hK : ∀ w, ((∃ a m, C1 a ∧ EFArg a m w) ∨ ∃ m, QT m w) → K w (h w) := by
      intro w hw
      obtain hx := htot w hw
      simp only [h, dite_eq_left hx]; exact Classical.choose_spec hx
    have hhom' : GIsHom (sysC1 C1).atoms t0 (sysC1 C1).atoms t0 h := by
      refine ⟨(Sys.hom_iff hwf hT hT h).2 fun (a : A) ha => ?_, ?_⟩
      · obtain ⟨a', hC1, hsame, htr⟩ := hhom a ha
        exact ⟨a', hC1, (symOf_eq_iff hwf (qf_sym hwf (hC a ha)) (qf_sym hwf (hC a' hC1))).2 hsame,
          fun m w hw => htr m w (h w) hw (hK w (Or.inl ⟨a, m, ha, hw⟩))⟩
      · rw [t0_self_iff hwf hnb hq0 ht0]
        intro m w hq
        exact hfun w _ _ (hK w (Or.inr ⟨m, hq⟩)) (hfix m w hq)
    obtain ⟨u, hu, hu'⟩ := hcore h hhom' w ((mem_gadom_C1 hwf hnb hq0 ht0 hC).2 hw)
    have hu2 := (mem_gadom_C1 hwf hnb hq0 ht0 hC).1 hu
    exact ⟨u, hu2, hu' ▸ hK u (Or.inl hu2)⟩

/-! ### `Q` -/

section QPart
variable {C1 : A → Prop} {D : QData A} (hS : D.Struct C1)
include hS

theorem mem_gadom_Q {v : A ⊕ ℕ} : v ∈ gadom (sysQ D).atoms ↔ ∃ t, D.VarQ t ∧ v = tau t := by
  rw [Sys.mem_gadom_good hwf (good_sysQ hwf hnb hS)]
  constructor
  · rintro ⟨a | b, m, hx, hr⟩
    · obtain ⟨w, hw, rfl⟩ := hr
      exact ⟨diag w, Or.inl ⟨a, m, w, hx, hw, rfl⟩, (tau_diag w).symm⟩
    · obtain ⟨t, ht, rfl⟩ := hr
      exact ⟨t, Or.inr ⟨b, m, hx, ht⟩, rfl⟩
  · rintro ⟨t, ⟨a, m, w, ha, hw, rfl⟩ | ⟨b, m, hb, ht⟩, rfl⟩
    · exact ⟨Sum.inl a, m, ha, w, hw, tau_diag w⟩
    · exact ⟨Sum.inr b, m, hb, t, ht, rfl⟩

theorem symN_of {b s : A} (hb : D.New b) (hs : D.NSym b s) : symN D b = s :=
  hS.2.2.2.2.1 b _ _ (symN_spec ⟨s, hs⟩) hs

theorem symOf_eq_symN_iff {a b : A} (ha : ∃ s, EFSym a s) (hb : D.New b) :
    symOf a = symN D b ↔ ∃ s, EFSym a s ∧ D.NSym b s := by
  obtain ⟨s₀, hs₀, -⟩ := hS.2.2.2.1 b hb
  constructor
  · intro h; exact ⟨symOf a, symOf_spec ha, h ▸ symN_spec ⟨s₀, hs₀⟩⟩
  · rintro ⟨s, hs, hs'⟩; rw [symOf_eq hwf hs, symN_of hwf hnb hq0 ht0 hS hb hs']

theorem tq_self_iff (h : A ⊕ ℕ → A ⊕ ℕ) :
    (t0.map Sum.inl).map h = t0.map Sum.inl ↔ ∀ m w, QT m w → h (Sum.inl w) = Sum.inl w := by
  rw [List.map_map]
  rw [t0_map_iff hwf hnb hq0 ht0 hq0.1 (fun m v => ∃ w, EFTup q0 m w ∧ v = Sum.inl w)
    (fun i v => ?_) (fun m v ⟨w, hw, _⟩ => ⟨w, hw⟩) (h ∘ Sum.inl)]
  · refine forall_congr' fun m => forall_congr' fun w => ⟨fun H hq => ?_, fun H hq => ?_⟩
    · obtain ⟨w', hw', he⟩ := H hq
      have := tup_fun hwf ((qt_iff hwf hnb hq0 ht0).1 hq) hw'
      rw [← this] at he; exact he
    · exact ⟨w, (qt_iff hwf hnb hq0 ht0).1 hq, H hq⟩
  · simp only [List.getElem?_map, Option.map_eq_some_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨m, hm, ht⟩ := (repTupB_get ht0 i w).1 hw
      exact ⟨m, hm, w, ht, rfl⟩
    · rintro ⟨m, hm, w, ht, rfl⟩
      exact ⟨w, (repTupB_get ht0 i w).2 ⟨m, hm, ht⟩, rfl⟩

theorem tq_ex_iff {e : A} (he : EFEx e) {te : List A} (hte : RepTupB e te) (h : A ⊕ ℕ → A) :
    (t0.map Sum.inl).map h = te ↔ ∀ m w, QT m w → EFTup e m (h (Sum.inl w)) := by
  rw [List.map_map]
  exact t0_map_iff hwf hnb hq0 ht0 he (fun m w => EFTup e m w) (repTupB_get hte)
    (fun m w h => ⟨w, h⟩) (h ∘ Sum.inl)

theorem coreQ_iff (hsafe : D.SafeOK) :
    (∀ KQ, D.QCoreOK KQ) ↔ GIsCore (sysQ D).atoms (t0.map Sum.inl) := by
  classical
  have : Nonempty A := ⟨q0⟩
  have hQ := good_sysQ hwf hnb hS
  have hMsym : ∀ a, D.M a → ∃ s, EFSym a s := fun a ha =>
    qf_sym hwf (hS.1 a (hS.2.1 a ha))
  constructor
  · intro HK h ⟨hh1, hh2⟩ v hv
    let KQ : T3 A → T3 A → Prop := fun t t' => D.VarQ t' ∧ tau t' = h (tau t)
    have htot : ∀ t, D.VarQ t → ∃ t', KQ t t' := by
      intro t ht
      obtain ⟨t', ht', he⟩ := (mem_gadom_Q hwf hnb hq0 ht0 hS).1
        (GIsHom.mapsTo_adom ⟨hh1, hh2⟩ ((mem_gadom_Q hwf hnb hq0 ht0 hS).2 ⟨t, ht, rfl⟩))
      exact ⟨t', ht', he.symm⟩
    have hhom := (Sys.hom_iff hwf hQ hQ h).1 hh1
    have hprem := HK KQ ⟨fun t t1 t2 h1 h2 => tau_inj (h1.2.trans h2.2.symm), htot, ?_, ?_, ?_⟩
    · rw [mem_gadom_Q hwf hnb hq0 ht0 hS] at hv
      obtain ⟨t, ht, rfl⟩ := hv
      obtain ⟨u, hu, -, hut⟩ := hprem t ht
      exact ⟨tau u, (mem_gadom_Q hwf hnb hq0 ht0 hS).2 ⟨u, hu, rfl⟩, hut.symm⟩
    · intro a ha
      obtain ⟨y, hy, hsy, htr⟩ := hhom (Sum.inl a) ha
      rcases y with a' | b'
      · refine Or.inl ⟨a', hy, (symOf_eq_iff hwf (hMsym a ha) (hMsym a' hy)).1 hsy, ?_⟩
        rintro m w t' hw ⟨-, ht'⟩
        obtain ⟨w', hw', he⟩ := htr m _ ⟨w, hw, rfl⟩
        rw [← tau_diag w, ← ht'] at he
        exact ⟨w', hw', tau_eq_inl.1 he⟩
      · refine Or.inr ⟨b', hy, (symOf_eq_symN_iff hwf hnb hq0 ht0 hS (hMsym a ha) hy).1 hsy.symm, ?_⟩
        rintro m w t' hw ⟨-, ht'⟩
        obtain ⟨t'', ht'', he⟩ := htr m _ ⟨w, hw, rfl⟩
        rw [← tau_diag w, ← ht'] at he
        rw [tau_inj he]; exact ht''
    · intro b hb
      obtain ⟨y, hy, hsy, htr⟩ := hhom (Sum.inr b) hb
      rcases y with a' | b'
      · refine Or.inl ⟨a', hy, ?_, ?_⟩
        · obtain ⟨s, h1, h2⟩ := (symOf_eq_symN_iff hwf hnb hq0 ht0 hS (hMsym a' hy) hb).1 hsy
          exact ⟨s, h2, h1⟩
        · rintro m t t' ht ⟨-, ht'⟩
          obtain ⟨w', hw', he⟩ := htr m _ ⟨t, ht, rfl⟩
          rw [← ht'] at he
          exact ⟨w', hw', tau_eq_inl.1 he⟩
      · refine Or.inr ⟨b', hy, ?_, ?_⟩
        · obtain ⟨s, hs, -⟩ := hS.2.2.2.1 b' hy
          refine ⟨s, ?_, hs⟩
          have : symN D b = s := by
            have := symN_of hwf hnb hq0 ht0 hS hy hs
            exact hsy.symm.trans this
          rw [← this]; exact symN_spec ⟨_, (hS.2.2.2.1 b hb).choose_spec.1⟩
        · rintro m t t' ht ⟨-, ht'⟩
          obtain ⟨t'', ht'', he⟩ := htr m _ ⟨t, ht, rfl⟩
          rw [← ht'] at he
          rw [tau_inj he]; exact ht''
    · intro m w hq
      refine ⟨hsafe m w hq, ?_⟩
      rw [tau_diag]
      exact ((tq_self_iff hwf hnb hq0 ht0 hS h).1 hh2 m w hq).symm
  · intro hcore KQ ⟨hfun, htot, hM, hN, hfix⟩ t ht
    let h : A ⊕ ℕ → A ⊕ ℕ := fun v =>
      if ∃ t', KQ (Function.invFun tau v) t' then
        tau (Classical.epsilon (KQ (Function.invFun tau v))) else v
    have hKQ : ∀ t t', KQ t t' → h (tau t) = tau t' := by
      intro t t' hk
      have key : Function.invFun tau (tau t) = t := Function.leftInverse_invFun tau_inj t
      simp only [h, key, if_pos (⟨t', hk⟩ : ∃ t', KQ t t')]
      exact congrArg tau (hfun t _ _ (Classical.epsilon_spec ⟨t', hk⟩) hk)
    have hhom : GIsHom (sysQ D).atoms (t0.map Sum.inl) (sysQ D).atoms (t0.map Sum.inl) h := by
      refine ⟨(Sys.hom_iff hwf hQ hQ h).2 ?_, (tq_self_iff hwf hnb hq0 ht0 hS h).2 ?_⟩
      · rintro (a | b) hx
        · rcases hM a hx with ⟨a', ha', hsame, htr⟩ | ⟨b', hb', hss, htr⟩
          · refine ⟨Sum.inl a', ha', (symOf_eq_iff hwf (hMsym a hx) (hMsym a' ha')).2 hsame, ?_⟩
            rintro m _ ⟨w, hw, rfl⟩
            obtain ⟨t', ht'⟩ := htot (diag w) (Or.inl ⟨a, m, w, hx, hw, rfl⟩)
            obtain ⟨w', hw', rfl⟩ := htr m w t' hw ht'
            exact ⟨w', hw', by rw [← tau_diag w, hKQ _ _ ht', tau_diag]⟩
          · refine ⟨Sum.inr b', hb',
              ((symOf_eq_symN_iff hwf hnb hq0 ht0 hS (hMsym a hx) hb').2 hss).symm, ?_⟩
            rintro m _ ⟨w, hw, rfl⟩
            obtain ⟨t', ht'⟩ := htot (diag w) (Or.inl ⟨a, m, w, hx, hw, rfl⟩)
            exact ⟨t', htr m w t' hw ht', by rw [← tau_diag w, hKQ _ _ ht']⟩
        · rcases hN b hx with ⟨a', ha', ⟨s, h1, h2⟩, htr⟩ | ⟨b', hb', ⟨s, h1, h2⟩, htr⟩
          · refine ⟨Sum.inl a', ha',
              (symOf_eq_symN_iff hwf hnb hq0 ht0 hS (hMsym a' ha') hx).2 ⟨s, h2, h1⟩, ?_⟩
            rintro m _ ⟨t, ht, rfl⟩
            obtain ⟨t', ht'⟩ := htot t (Or.inr ⟨b, m, hx, ht⟩)
            obtain ⟨w', hw', rfl⟩ := htr m t t' ht ht'
            exact ⟨w', hw', by rw [hKQ _ _ ht', tau_diag]⟩
          · refine ⟨Sum.inr b', hb', ?_, ?_⟩
            · show symN D b' = symN D b
              rw [symN_of hwf hnb hq0 ht0 hS hb' h2, symN_of hwf hnb hq0 ht0 hS hx h1]
            · rintro m _ ⟨t, ht, rfl⟩
              obtain ⟨t', ht'⟩ := htot t (Or.inr ⟨b, m, hx, ht⟩)
              exact ⟨t', htr m t t' ht ht', hKQ _ _ ht'⟩
      · intro m w hq
        rw [← tau_diag w, hKQ _ _ (hfix m w hq)]
    obtain ⟨u, hu, hu'⟩ := hcore h hhom (tau t) ((mem_gadom_Q hwf hnb hq0 ht0 hS).2 ⟨t, ht, rfl⟩)
    obtain ⟨u', hu'Q, rfl⟩ := (mem_gadom_Q hwf hnb hq0 ht0 hS).1 hu
    obtain ⟨t'', ht''⟩ := htot u' hu'Q
    rw [hKQ _ _ ht''] at hu'
    exact ⟨u', hu'Q, tau_inj hu' ▸ ht''⟩

theorem safe_iff : D.SafeOK ↔ ∀ v ∈ t0, Sum.inl v ∈ gadom (sysQ D).atoms := by
  constructor
  · intro H v hv
    obtain ⟨m, hm⟩ := (mem_of_repTupB ht0).1 hv
    exact (mem_gadom_Q hwf hnb hq0 ht0 hS).2
      ⟨diag v, H m v ((qt_iff hwf hnb hq0 ht0).2 hm), (tau_diag v).symm⟩
  · intro H m w hq
    obtain ⟨t, ht, he⟩ := (mem_gadom_Q hwf hnb hq0 ht0 hS).1
      (H w ((mem_of_repTupB ht0).2 ⟨m, (qt_iff hwf hnb hq0 ht0).1 hq⟩))
    rw [← tau_diag w] at he
    rw [tau_inj he]; exact ht

theorem homE_iff (hsafe : D.SafeOK) {e : A} (he : EFEx e) {te : List A} (hte : RepTupB e te) :
    (∃ g, D.HomE g e) ↔ GHomTo (sysQ D).atoms (t0.map Sum.inl) (FactsB e) te := by
  classical
  have : Nonempty A := ⟨q0⟩
  have hQ := good_sysQ hwf hnb hS
  have hE := good_sysEx hwf hnb he
  have hMsym : ∀ a, D.M a → ∃ s, EFSym a s := fun a ha =>
    qf_sym hwf (hS.1 a (hS.2.1 a ha))
  have hEsym : ∀ a, EFFactOf a e → ∃ s, EFSym a s := fun a ha => exists_sym' hwf ha he
  rw [← atoms_sysEx hwf hnb he]
  constructor
  · rintro ⟨g, hfun, htot, hM, hN, htup⟩
    let h : A ⊕ ℕ → A := fun v =>
      if ∃ w, g (Function.invFun tau v) w then Classical.epsilon (g (Function.invFun tau v))
      else q0
    have hg : ∀ t w, g t w → h (tau t) = w := by
      intro t w hk
      have key : Function.invFun tau (tau t) = t := Function.leftInverse_invFun tau_inj t
      simp only [h, key, if_pos (⟨w, hk⟩ : ∃ w, g t w)]
      exact hfun t _ _ (Classical.epsilon_spec ⟨w, hk⟩) hk
    refine ⟨h, (Sys.hom_iff hwf hQ hE h).2 ?_, (tq_ex_iff hwf hnb hq0 ht0 hS he hte h).2 ?_⟩
    · rintro (a | b) hx
      · obtain ⟨a', ha', hsame, htr⟩ := hM a hx
        refine ⟨a', ha', (symOf_eq_iff hwf (hMsym a hx) (hEsym a' ha')).2 hsame, ?_⟩
        rintro m _ ⟨w, hw, rfl⟩
        obtain ⟨w', hw'⟩ := htot (diag w) (Or.inl ⟨a, m, w, hx, hw, rfl⟩)
        have := hg _ _ hw'
        rw [tau_diag] at this
        rw [this]; exact htr m w w' hw hw'
      · obtain ⟨a', ha', ⟨s, h1, h2⟩, htr⟩ := hN b hx
        refine ⟨a', ha', (symOf_eq_symN_iff hwf hnb hq0 ht0 hS (hEsym a' ha') hx).2 ⟨s, h2, h1⟩, ?_⟩
        rintro m _ ⟨t, ht, rfl⟩
        obtain ⟨w', hw'⟩ := htot t (Or.inr ⟨b, m, hx, ht⟩)
        rw [hg _ _ hw']; exact htr m t w' ht hw'
    · intro m w hq
      obtain ⟨w', hw'⟩ := htot (diag w) (hsafe m w hq)
      have := hg _ _ hw'
      rw [tau_diag] at this
      rw [this]; exact htup m w w' hq hw'
  · rintro ⟨h, hh1, hh2⟩
    have hhom := (Sys.hom_iff hwf hQ hE h).1 hh1
    refine ⟨fun t w => D.VarQ t ∧ w = h (tau t), fun t w w' h1 h2 => h1.2.trans h2.2.symm,
      fun t ht => ⟨_, ht, rfl⟩, fun a ha => ?_, fun b hb => ?_, ?_⟩
    · obtain ⟨y, hy, hsy, htr⟩ := hhom (Sum.inl a) ha
      refine ⟨y, hy, (symOf_eq_iff hwf (hMsym a ha) (hEsym y hy)).1 hsy, ?_⟩
      rintro m w w' hw ⟨-, rfl⟩
      rw [tau_diag]; exact htr m _ ⟨w, hw, rfl⟩
    · obtain ⟨y, hy, hsy, htr⟩ := hhom (Sum.inr b) hb
      obtain ⟨s, h1, h2⟩ := (symOf_eq_symN_iff hwf hnb hq0 ht0 hS (hEsym y hy) hb).1 hsy
      refine ⟨y, hy, ⟨s, h2, h1⟩, ?_⟩
      rintro m t w' ht ⟨-, rfl⟩
      exact htr m _ ⟨t, ht, rfl⟩
    · rintro m w w' hq ⟨-, rfl⟩
      rw [tau_diag]
      exact (tq_ex_iff hwf hnb hq0 ht0 hS he hte h).1 hh2 m w hq

end QPart

end EDF.Mem
