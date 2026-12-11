import Proof.HFwd3

open FirstOrder Language Structure DescriptiveComplexity Problem Spec
open Classical

set_option linter.unusedSectionVars false

namespace Hard

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A]

def SatKey (c : A) (g : GFact (Cst A)) : Prop :=
  ((g.pred = 19 ∨ g.pred = 20) ∧ ∃ y m, IsOcc c y m ∧ g.args.head? = some (.oc c y m)) ∨
    ((g.pred = 18 ∨ g.pred = 21) ∧ g.args.head? = some (.cl c))

def SL (τ : A → Prop) (b : GFact (Cst A)) : Prop :=
  (b.pred = 4 ∨ b.pred = 5 ∨ b.pred = 6) ∨ 10 ≤ b.pred ∨ WitOK τ b

def SatOK (τ : A → Prop) (c : A) (T : GTree (Cst A)) : Prop :=
  (absInst A).IsPT qH T ∧ T.label = ⟨4, [.cl c]⟩ ∧ GNonRec T ∧ (∀ b, GOccurs b T → SL τ b) ∧
    (∀ g, HDb g → T.leaves.count g = if SatKey c g then 1 else 0)

theorem hdb_occ_of_head {g : GFact (Cst A)} (hg : HDb g) (hp : g.pred = 19 ∨ g.pred = 20)
    {c y : A} {m : Bool} (hh : g.args.head? = some (.oc c y m)) : IsOcc c y m := by
  obtain ⟨p, l⟩ := g
  simp only at hp hh
  rcases hp with rfl | rfl
  · obtain ⟨c', x', n', u, rfl, ho, -⟩ := hdb19.mp hg
    simp at hh; obtain ⟨rfl, rfl, rfl⟩ := hh; exact ho
  · obtain ⟨c', x', n', rfl, ho⟩ := hdb20.mp hg
    simp at hh; obtain ⟨rfl, rfl, rfl⟩ := hh; exact ho

theorem sat_exists [Finite A] (hwf : QsatWf A) (τ : A → Prop) {c : A}
    (hsat : ∃ x n, LitTrue τ c x n) : ∃ T, SatOK τ c T := by
  obtain ⟨x, n, hlit⟩ := hsat
  obtain ⟨y, m, hfirst⟩ := ocFirst_exists hlit.1
  have hfle : ∀ y' m', IsOcc c y' m' → OLe y m y' m' := by
    intro y' m' ho
    by_contra hne
    unfold OLe at hne
    push Not at hne
    rcases olt_total (fun h => hne.2 h.1 h.2) with h | h
    · exact hne.1 h
    · exact hfirst.2 y' m' ho h
  obtain ⟨Ts, hpt, hl, hnr, hlab, hcnt⟩ :=
    sc_exists hwf τ y m hfirst.1 ⟨x, n, hfle x n hlit.1, hlit⟩
  have h18 : HDb (⟨18, [.cl c, .oc c y m]⟩ : GFact (Cst A)) := .occf c y m hfirst
  let h : ℕ → Cst A := fun v => if v = 2 then .cl c else .oc c y m
  refine ⟨.node ⟨4, [.cl c]⟩ [.node ⟨18, [.cl c, .oc c y m]⟩ [], Ts], ?_, rfl, ?_, ?_, ?_⟩
  · refine .step _ _ r12 h ⟨har4, by simpa using inDom_cl hfirst.1.1⟩ (by simp) r12_mem
      (by simp [ginst, r12, h]) ?_ ?_
    · simp [ginst, r12, h, hl]
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact pt_leaf h18
      · exact hpt
  · refine .node _ _ ?_ ?_
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · rw [occ_leaf]; simp
      · intro ho
        rcases hlab _ ho with ⟨y', m', -, he | he⟩ | he | he | ⟨w, k, he, -⟩ <;> simp at he
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact nonrec_leaf _
      · exact hnr
  · intro b hb
    rw [occ_node] at hb
    rcases hb with rfl | ⟨t, ht, hb⟩
    · exact Or.inl (Or.inl rfl)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · rw [occ_leaf] at hb; subst hb; exact Or.inr (Or.inl (by simp))
      · rcases hlab b hb with ⟨y', m', -, rfl | rfl⟩ | rfl | h | h
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inr rfl))
        · exact Or.inl (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
  · intro g hg
    rw [count_node _ _ (by simp)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, count_leaf,
      hcnt g hg]
    rw [leaf_eq_iff hwf h18 hg]
    refine ind2 ?_ ?_
    · unfold SatKey Key
      constructor
      · rintro (⟨hp, y', m', ho, hh⟩ | ⟨hp | hp, hh⟩)
        · exact Or.inr (Or.inl ⟨hp, y', m', geU_oc.mpr (hfle y' m' ho), hh⟩)
        · exact Or.inl ⟨hp, hh⟩
        · exact Or.inr (Or.inr ⟨hp, hh⟩)
      · rintro (⟨hp, hh⟩ | ⟨hp, y', m', -, hh⟩ | ⟨hp, hh⟩)
        · exact Or.inr ⟨Or.inl hp, hh⟩
        · exact Or.inl ⟨hp, y', m', hdb_occ_of_head hg hp hh, hh⟩
        · exact Or.inr ⟨Or.inr hp, hh⟩
    · rintro ⟨⟨hp, -⟩, (⟨hp' | hp', -⟩ | ⟨hp', -⟩)⟩ <;> rw [hp] at hp' <;> simp at hp'

def GeC (u : Cst A) (d : A) : Prop := ∃ c, u = .cl c ∧ c ≤ d

def ChkKey (u : Cst A) (g : GFact (Cst A)) : Prop :=
  g.pred = 17 ∨ ∃ d, GeC u d ∧ IsCl d ∧ (SatKey d g ∨ (g.pred = 16 ∧ g.args.head? = some (.cl d)))

def ChkOK (τ : A → Prop) (u : Cst A) (T : GTree (Cst A)) : Prop :=
  (absInst A).IsPT qH T ∧ T.label = ⟨3, [u]⟩ ∧ GNonRec T ∧
    (∀ b, GOccurs b T → CL τ b ∧ ∀ d, b = ⟨3, [.cl d]⟩ → GeC u d) ∧
    (∀ g, HDb g → T.leaves.count g = if ChkKey u g then 1 else 0)

theorem chk_end (hwf : QsatWf A) (τ : A → Prop) :
    ChkOK τ (.e : Cst A) (.node ⟨3, [.e]⟩ [.node ⟨17, [.e]⟩ [] ]) := by
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · refine .step _ _ r11 (fun _ => .e) ⟨har3, by simpa using inDom_e⟩ (by simp) r11_mem
      (by simp [ginst, r11]) (by simp [ginst, r11]) ?_
    intro t ht; simp at ht; subst ht; exact pt_leaf .chke
  · refine .node _ _ ?_ ?_
    · intro t ht; simp at ht; subst ht; rw [occ_leaf]; simp
    · intro t ht; simp at ht; subst ht; exact nonrec_leaf _
  · intro b hb
    rw [occ_node] at hb
    rcases hb with rfl | ⟨t, ht, hb⟩
    · exact ⟨Or.inl (Or.inl rfl), fun d hd => by simp at hd⟩
    · simp at ht; subst ht; rw [occ_leaf] at hb; subst hb
      exact ⟨Or.inr (Or.inl (by simp)), fun d hd => by simp at hd⟩
  · intro g hg
    rw [count_node _ _ (by simp)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, count_leaf]
    rw [leaf_eq_iff hwf .chke hg]
    congr 1
    apply propext
    unfold ChkKey GeC
    constructor
    · rintro ⟨h, -⟩; exact Or.inl h
    · rintro (h | ⟨d, ⟨c, hc, -⟩, -⟩)
      · refine ⟨h, ?_⟩
        obtain ⟨p, l⟩ := g
        simp only at h; subst h
        rw [hdb17.mp hg]
      · simp at hc

theorem satKey_unique {d d' : A} {g : GFact (Cst A)} (h : SatKey d g) (h' : SatKey d' g) :
    d = d' := by
  rcases h with ⟨-, y, m, -, hh⟩ | ⟨-, hh⟩ <;> rcases h' with ⟨-, y', m', -, hh'⟩ | ⟨-, hh'⟩ <;>
    rw [hh] at hh' <;> simp at hh' <;> first | exact hh'.1 | exact hh'

end Hard

namespace Hard

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A]

theorem chk_step (hwf : QsatWf A) {τ : A → Prop} {d : A} (hd : IsCl d) {u' : Cst A}
    (hnext : ClNext d u') {Ts T' : GTree (Cst A)} (hs : SatOK τ d Ts) (hT' : ChkOK τ u' T') :
    ChkOK τ (.cl d) (.node ⟨3, [.cl d]⟩ [.node ⟨16, [.cl d, u']⟩ [], Ts, T']) := by
  obtain ⟨spt, sl, snr, slab, scnt⟩ := hs
  obtain ⟨hpt, hl, hnr, hlab, hcnt⟩ := hT'
  have h16 : HDb (⟨16, [.cl d, u']⟩ : GFact (Cst A)) := .chkn d u' hd hnext
  have hgt : ∀ d', GeC u' d' → d < d' := by
    rintro d' ⟨c, rfl, hc⟩
    rcases hnext with ⟨c', hc', hs⟩ | ⟨he, -⟩
    · simp only [Cst.cl.injEq] at hc'; subst hc'; exact lt_of_lt_of_le hs.2.2.1 hc
    · simp at he
  let h : ℕ → Cst A := fun v => if v = 2 then .cl d else u'
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · refine .step _ _ r10 h ⟨har3, by simpa using inDom_cl hd⟩ (by simp) r10_mem
      (by simp [ginst, r10, h]) ?_ ?_
    · simp [ginst, r10, h, hl, sl]
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact pt_leaf h16
      · exact spt
      · exact hpt
  · refine .node _ _ ?_ ?_
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · rw [occ_leaf]; simp
      · intro ho
        rcases slab _ ho with (h | h | h) | h | ⟨w, k, he, -⟩ <;> first | simp at h | simp at he
      · intro ho
        exact lt_irrefl d (hgt d ((hlab _ ho).2 d rfl))
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact nonrec_leaf _
      · exact snr
      · exact hnr
  · intro b hb
    rw [occ_node] at hb
    rcases hb with rfl | ⟨t, ht, hb⟩
    · refine ⟨Or.inl (Or.inl rfl), fun d' hd' => ?_⟩
      simp only [GFact.mk.injEq, List.cons.injEq, Cst.cl.injEq, and_true, true_and] at hd'
      exact ⟨d, rfl, hd' ▸ le_rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · rw [occ_leaf] at hb; subst hb
        exact ⟨Or.inr (Or.inl (by simp)), fun d' hd' => by simp at hd'⟩
      · refine ⟨?_, fun d' hd' => ?_⟩
        · rcases slab b hb with h | h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        · subst hd'
          rcases slab _ hb with (h | h | h) | h | ⟨w, k, he, -⟩ <;> first | simp at h | simp at he
      · refine ⟨(hlab b hb).1, fun d' hd' => ?_⟩
        exact ⟨d, rfl, (hgt d' ((hlab b hb).2 d' hd')).le⟩
  · intro g hg
    rw [count_node _ _ (by simp)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, count_leaf,
      hcnt g hg, scnt g hg, ← add_assoc]
    rw [leaf_eq_iff hwf h16 hg]
    refine ind3 ?_ ?_ ?_ ?_
    · unfold ChkKey
      constructor
      · rintro (h17 | ⟨d', ⟨c, hc, hle⟩, hd', hk⟩)
        · exact Or.inr (Or.inr (Or.inl h17))
        · simp only [Cst.cl.injEq] at hc; subst hc
          rcases eq_or_lt_of_le hle with rfl | hlt
          · rcases hk with hk | hk
            · exact Or.inr (Or.inl hk)
            · exact Or.inl hk
          · rcases hnext with ⟨c', rfl, hs⟩ | ⟨rfl, hmax⟩
            · exact Or.inr (Or.inr (Or.inr ⟨d', ⟨c', rfl, hs.2.2.2 d' hd' hlt⟩, hd', hk⟩))
            · exact absurd (hmax.2 d' hd') (not_le.mpr hlt)
      · rintro (hk | hk | h17 | ⟨d', hge, hd', hk⟩)
        · exact Or.inr ⟨d, ⟨d, rfl, le_rfl⟩, hd, Or.inr hk⟩
        · exact Or.inr ⟨d, ⟨d, rfl, le_rfl⟩, hd, Or.inl hk⟩
        · exact Or.inl h17
        · exact Or.inr ⟨d', ⟨d, rfl, (hgt d' hge).le⟩, hd', hk⟩
    · rintro ⟨⟨hp, -⟩, (⟨hp' | hp', -⟩ | ⟨hp' | hp', -⟩)⟩ <;> rw [hp] at hp' <;> simp at hp'
    · rintro ⟨⟨hp, hh⟩, h17 | ⟨d', hge, -, hk⟩⟩
      · rw [hp] at h17; simp at h17
      · rcases hk with (⟨hp' | hp', -⟩ | ⟨hp' | hp', -⟩) | ⟨-, hh'⟩
        · rw [hp] at hp'; simp at hp'
        · rw [hp] at hp'; simp at hp'
        · rw [hp] at hp'; simp at hp'
        · rw [hp] at hp'; simp at hp'
        · rw [hh] at hh'; simp at hh'; subst hh'; exact lt_irrefl _ (hgt _ hge)
    · rintro ⟨hk, h17 | ⟨d', hge, -, hk' | ⟨hp, -⟩⟩⟩
      · rcases hk with ⟨hp | hp, -⟩ | ⟨hp | hp, -⟩ <;> rw [hp] at h17 <;> simp at h17
      · have := satKey_unique hk hk'; subst this; exact lt_irrefl _ (hgt _ hge)
      · rcases hk with ⟨hp' | hp', -⟩ | ⟨hp' | hp', -⟩ <;> rw [hp] at hp' <;> simp at hp'

theorem chk_exists [Finite A] (hwf : QsatWf A) (τ : A → Prop)
    (hall : ∀ d, IsCl d → ∃ x n, LitTrue τ d x n) : ∀ d, IsCl d → ∃ T, ChkOK τ (.cl d) T := by
  intro d
  refine (wellFounded_gt (α := A)).induction
    (C := fun d => IsCl d → ∃ T, ChkOK τ (.cl d) T) d ?_
  intro d ih hd
  obtain ⟨Ts, hs⟩ := sat_exists hwf τ (hall d hd)
  obtain ⟨u', hnext⟩ := clNext_exists hd
  rcases hnext with ⟨d', rfl, hsucc⟩ | ⟨rfl, hmax⟩
  · obtain ⟨T', hT'⟩ := ih d' hsucc.2.2.1 hsucc.2.1
    exact ⟨_, chk_step hwf hd (Or.inl ⟨d', rfl, hsucc⟩) hs hT'⟩
  · exact ⟨_, chk_step hwf hd (Or.inr ⟨rfl, hmax⟩) hs (chk_end hwf τ)⟩

theorem chk_start [Finite A] (hwf : QsatWf A) (τ : A → Prop)
    (hall : ∀ d, IsCl d → ∃ x n, LitTrue τ d x n) {u : Cst A} (hu : ClStart u) :
    ∃ T, ChkOK τ u T := by
  rcases hu with ⟨c, rfl, hc⟩ | ⟨rfl, -⟩
  · exact chk_exists hwf τ hall c hc.1
  · exact ⟨_, chk_end hwf τ⟩

end Hard
