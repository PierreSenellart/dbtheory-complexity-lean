import Proof.Walk

/-!
# Completeness of the walk

A derivation of `Ans()` gives a run of the walk. The goals are processed depth first, the
goal of a rule body whose symbol is mutually recursive with the head (there is at most one,
by linearity) last. Levels (`lvl`, the number of symbols reachable from a symbol) decrease
strictly along the stack of frames with pending goals, so a rule is never needed for a new
frame while its frame still has pending goals.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

open FirstOrder Language Structure DescriptiveComplexity Problem

namespace FCProof

open Classical

variable {A : Type} [Language.fcProgram.Structure A] [Fintype A] [Nonempty A]

section Count

variable (hw : WF A)
include hw

theorem cntA_eq_card (P : A → Prop) : cntA P = (Finset.univ.filter P).card := by
  rw [cntA, ← List.toFinset_card_of_nodup (nodup_ordList hw P)]
  congr 1
  ext a
  simp [mem_ordList hw]

theorem cntA_le {P Q : A → Prop} (h : ∀ a, P a → Q a) : cntA P ≤ cntA Q := by
  rw [cntA_eq_card hw, cntA_eq_card hw]
  exact Finset.card_le_card fun a ha => by simp only [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, h a ha.2⟩

theorem cntA_lt {P Q : A → Prop} (h : ∀ a, P a → Q a) (h' : ∃ a, Q a ∧ ¬ P a) :
    cntA P < cntA Q := by
  rw [cntA_eq_card hw, cntA_eq_card hw]
  obtain ⟨b, hb, hb'⟩ := h'
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_of_subset (fun a ha => ?_) |>.mpr ⟨b, by simpa using hb, by simpa using hb'⟩
  simp only [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, h a ha.2⟩

end Count

/-- The level of a symbol: the number of symbols reachable from it. -/
noncomputable def lvl (x : A) : ℕ := cntA (fun y => Relation.ReflTransGen DepA x y)

theorem lvl_le (hw : WF A) {x y : A} (h : DepA x y) : lvl y ≤ lvl x :=
  cntA_le hw fun z hz => Relation.ReflTransGen.head h hz

theorem lvl_lt (hw : WF A) {x y : A} (h : DepA x y) (hn : ¬ MR x y) : lvl y < lvl x := by
  refine cntA_lt hw (fun z hz => Relation.ReflTransGen.head h hz) ⟨x, Relation.ReflTransGen.refl, ?_⟩
  intro hyx
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hyx with he | ht
  · subst he
    exact hn ⟨.single h, .single h⟩
  · exact hn ⟨.single h, ht⟩

/-! ### Building states -/

/-- The prefix of the image of the pattern of the owner of `p`, up to `p`. -/
noncomputable def pfx (θ : A → List ℕ) (p : A) : List ℕ :=
  ((memL (theF (Mem p))).take (gidx p + 1)).flatMap (imgP θ)

/-- The state after a step: the goal `a` is replaced by the relation atoms of `r'`, whose frame
gets the values `θ`. -/
noncomputable def mkStep (w : List ℕ) (ρ : WRec A (nF w)) (a r' : A) (θ : A → List ℕ) :
    WRec A (nF w) where
  pend b := (ρ.pend b ∧ b ≠ a) ∨ (InBody b r' ∧ IsRelAtom b)
  th i r'' v := if r'' = r' then fac w i = θ v else ρ.th i r'' v
  pv i p := fac w i = pfx θ p
  corr := ρ.corr
  rch := ρ.rch

/-- The values of the frame of `r` are total and functional on variables. -/
def ThOK (w : List ℕ) (ρ : WRec A (nF w)) (r : A) : Prop :=
  (∀ v, IsVar v → ∃ i, ρ.th i r v) ∧ (∀ v i j, ρ.th i r v → ρ.th j r v → i = j)

section Build

variable (w : List ℕ) (hw : WF A)
include hw

theorem take_flatMap_prefix {l : List A} {f : A → List ℕ} (m : ℕ) :
    (l.take m).flatMap f <+: l.flatMap f := by
  conv_rhs => rw [← List.take_append_drop m l]
  rw [List.flatMap_append]
  exact List.prefix_append _ _

theorem pfx_succ {θ : A → List ℕ} {o : A} {m : ℕ} (hm : m + 1 < (memL o).length) :
    ((memL o).take (m + 1 + 1)).flatMap (imgP θ) =
      ((memL o).take (m + 1)).flatMap (imgP θ) ++ imgP θ ((memL o)[m + 1]) := by
  rw [List.take_succ (i := m + 1), List.getElem?_eq_getElem hm, List.flatMap_append]
  simp

theorem pfx_eq {θ : A → List ℕ} {p o : A} (h : Mem p o) :
    pfx θ p = ((memL o).take (gidx p + 1)).flatMap (imgP θ) := by
  rw [pfx, theF_mem hw h]

theorem frameOK_of {ρ : WRec A (nF w)} {r : A} {θ : A → List ℕ}
    (hth : ∀ i v, ρ.th i r v ↔ fac w i = θ v) (hpv : ∀ i p, ρ.pv i p ↔ fac w i = pfx θ p)
    (hf : ∀ v, θ v <:+: w) (hu : ∀ u, IsUniv u → θ u = w)
    (heq : ∀ a, InBody a r → IsEqAtom a → ∀ x, EqLhs a x → θ x = imgA θ a) :
    FrameOK w ρ r := by
  refine ⟨fun v _ => ?_, fun v i j hi hj => ?_, fun u hu' => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := exists_fac (hf v)
    exact ⟨i, (hth i v).mpr hi⟩
  · exact fac_inj (((hth i v).mp hi).trans ((hth j v).mp hj).symm)
  · rw [hth, fac_iW, hu u hu']
  intro c hc he x hx
  have hθx := heq c hc he x hx
  have hao : IsRule c ∨ IsEqAtom c ∨ IsRelAtom c := Or.inr (Or.inl he)
  have hmem : ∀ p, Mem p c ↔ PosOf p c := fun p => by
    rw [← mem_memL hw, memL_eq_posL hw hao, mem_posL hw]
  have himg : imgA θ c = (memL c).flatMap (imgP θ) := by
    rw [imgA_eq, memL_eq_posL hw hao]
  have hpfx_inf : ∀ p, Mem p c → pfx θ p <:+: w := fun p hp => by
    rw [pfx_eq hw hp]
    refine ((take_flatMap_prefix hw _).trans ?_).isInfix.trans (hf x)
    rw [hθx, himg]
  -- image of a single position
  have himgP : ∀ p, Mem p c → ∀ l, fac w l = imgP θ p → Img w ρ r l p := by
    intro p hp l hl
    by_cases hv : ∃ v, PosVar p v
    · obtain ⟨v, hv'⟩ := hv
      refine Or.inl ⟨v, hv', (hth l v).mpr ?_⟩
      rw [hl, imgP, if_pos ⟨v, hv'⟩, theF_posVar hw hv']
    · refine Or.inr ⟨by push Not at hv; exact hv, ?_⟩
      rw [hl, imgP, if_neg hv]
      rfl
  refine ⟨fun hnp => ?_, fun p hp => ?_, fun p i hp hi => ?_⟩
  · rw [hth, fac_iE, hθx, himg]
    have : memL c = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro p hp'
      exact hnp p ((hmem p).mp ((mem_memL hw).mp hp'))
    rw [this]; rfl
  · obtain ⟨i, hi⟩ := exists_fac (hpfx_inf p ((hmem p).mpr hp))
    exact ⟨i, (hpv i p).mpr hi⟩
  · have hp' : Mem p c := (hmem p).mpr hp
    have hi' := (hpv i p).mp hi
    rw [pfx_eq hw hp'] at hi'
    refine ⟨fun hf0 => ?_, fun p' hs => ?_, fun hl => ?_⟩
    · have h0 := ((first_iff hw).mp hf0).2
      rw [h0] at hi'
      refine himgP p hp' i ?_
      rw [hi']
      have hlt := gidx_lt hw hp'
      rw [List.take_succ, List.take_zero, List.nil_append, List.getElem?_eq_getElem (by omega)]
      have : (memL c)[0] = p := by
        have := getElem_gidx hw hp'
        simp only [h0] at this
        exact this
      simp [this]
    · obtain ⟨o, hp'o, hpo, he'⟩ := (succ_iff hw).mp hs
      have hoc : o = c := mem_owner_unique hw hpo hp'
      subst hoc
      have hlt := gidx_lt hw hp'
      have hinf2 : imgP θ p <:+: w := by
        refine List.IsInfix.trans ?_ (hpfx_inf p hp')
        rw [pfx_eq hw hp', he', pfx_succ hw (by omega)]
        have : (memL o)[gidx p' + 1] = p := by
          have := getElem_gidx hw hp'
          simp only [he'] at this
          exact this
        rw [this]
        exact (List.suffix_append _ _).isInfix
      obtain ⟨j, hj⟩ := exists_fac (hpfx_inf p' hp'o)
      obtain ⟨l, hl⟩ := exists_fac hinf2
      refine ⟨j, l, (hpv j p').mpr hj, himgP p hp' l hl, ?_⟩
      rw [hj, hl, hi', pfx_eq hw hp'o, he', pfx_succ hw (by omega)]
      have : (memL o)[gidx p' + 1] = p := by
        have := getElem_gidx hw hp'
        simp only [he'] at this
        exact this
      rw [this]
    · obtain ⟨o, hpo, hlen⟩ := (last_iff hw).mp hl
      have hoc : o = c := mem_owner_unique hw hpo hp'
      subst hoc
      rw [hth, hi', hlen, List.take_length, hθx, himg]

end Build


/-! ### The depth-first run -/

/-- The symbol of a relation atom. -/
noncomputable def symOf (b : A) : A := theF (AtomSym b)

/-- From a state where the goal `a` (of symbol `s`, with tuple `t`) is pending, the walk can
remove it, keeping the frames of the other pending goals. -/
def GoalOK (w : List ℕ) (s : A) (t : List (List ℕ)) : Prop :=
  ∀ (ρ : WRec A (nF w)) (a r : A),
    ρ.pend a → InBody a r → AtomSym a s → argT (thF w ρ r) a = t →
    (∀ x y, ρ.corr x y ↔ CorrT x y) →
    (∀ b rb, ρ.pend b → InBody b rb → ThOK w ρ rb) →
    (∀ b rb hb, ρ.pend b → b ≠ a → InBody b rb → HeadSym rb hb → lvl s < lvl hb) →
    ∃ σ, Relation.ReflTransGen (StepL w) ρ σ ∧ (∀ b, σ.pend b ↔ ρ.pend b ∧ b ≠ a) ∧
      (∀ x y, σ.corr x y ↔ CorrT x y) ∧
      (∀ b rb, σ.pend b → InBody b rb → ∀ i v, σ.th i rb v ↔ ρ.th i rb v)

section Main

variable (w : List ℕ) (hw : WF A)
include hw

theorem thF_of_iff {ρ : WRec A (nF w)} {r : A} {θ : A → List ℕ}
    (hth : ∀ i v, ρ.th i r v ↔ fac w i = θ v) (hf : ∀ v, θ v <:+: w) (v : A) :
    thF w ρ r v = θ v := by
  obtain ⟨i, hi⟩ := exists_fac (hf v)
  rw [thF_eq w hw (fun i j h1 h2 => fac_inj (((hth i v).mp h1).trans ((hth j v).mp h2).symm))
    ((hth i v).mpr hi), hi]

theorem th_iff_of_ok {ρ : WRec A (nF w)} {r v : A} (hok : ThOK w ρ r) (hv : IsVar v)
    (i : Fin (nF w)) : ρ.th i r v ↔ fac w i = thF w ρ r v := by
  obtain ⟨i0, hi0⟩ := hok.1 v hv
  rw [thF_eq w hw (hok.2 v) hi0]
  exact ⟨fun h => by rw [hok.2 v i i0 h hi0], fun h => by rw [fac_inj h]; exact hi0⟩

theorem thOK_congr {ρ σ : WRec A (nF w)} {r : A} (h : ∀ i v, σ.th i r v ↔ ρ.th i r v)
    (hok : ThOK w ρ r) : ThOK w σ r :=
  ⟨fun v hv => let ⟨i, hi⟩ := hok.1 v hv; ⟨i, (h i v).mpr hi⟩,
    fun v i j hi hj => hok.2 v i j ((h i v).mp hi) ((h j v).mp hj)⟩

theorem inBody_unique {b r r' : A} (h : InBody b r) (h' : InBody b r') : r = r' := by
  obtain ⟨y, -, hu⟩ := hw.fun_inBody b (hw.typ_inBody b r h).1
  rw [hu r h, hu r' h']

theorem headSym_unique {r s s' : A} (h : HeadSym r s) (h' : HeadSym r s') : s = s' := by
  obtain ⟨y, -, hu⟩ := hw.fun_headSym r (hw.typ_headSym r s h).1
  rw [hu s h, hu s' h']

theorem loop {r' s : A} (hr' : IsRule r') (hs : HeadSym r' s) (θ' : A → List ℕ)
    (hC : ∀ b, InBody b r' → IsRelAtom b → GoalOK w (symOf b) (argT θ' b)) :
    ∀ (L : List A) (ρ : WRec A (nF w)) (Others : A → Prop),
      L.Nodup → (∀ b ∈ L, InBody b r' ∧ IsRelAtom b) →
      (∀ b, ρ.pend b ↔ Others b ∨ b ∈ L) → (∀ b, Others b → b ∉ L) →
      (L ≠ [] → ∀ v, thF w ρ r' v = θ' v) →
      (∀ x y, ρ.corr x y ↔ CorrT x y) →
      (∀ b rb, ρ.pend b → InBody b rb → ThOK w ρ rb) →
      (∀ b rb hb, Others b → InBody b rb → HeadSym rb hb → lvl s < lvl hb) →
      (∀ b ∈ L, lvl (symOf b) ≤ lvl s) → L.Pairwise (fun b _ => lvl (symOf b) < lvl s) →
      ∃ σ, Relation.ReflTransGen (StepL w) ρ σ ∧ (∀ b, σ.pend b ↔ Others b) ∧
        (∀ x y, σ.corr x y ↔ CorrT x y) ∧
        (∀ b rb, σ.pend b → InBody b rb → ∀ i v, σ.th i rb v ↔ ρ.th i rb v) := by
  intro L
  induction L with
  | nil =>
    intro ρ Others _ _ hp _ _ hc _ _ _ _
    exact ⟨ρ, .refl, fun b => by simpa using hp b, hc, fun _ _ _ _ _ _ => Iff.rfl⟩
  | cons b L' ih =>
    intro ρ Others hnd hL hp hO hθ hc hok hlv hle hpw
    have hbL := hL b List.mem_cons_self
    have hb_pend : ρ.pend b := (hp b).mpr (Or.inr List.mem_cons_self)
    have hθ' := hθ (List.cons_ne_nil _ _)
    have harg : argT (thF w ρ r') b = argT θ' b := by
      rw [argT, argT]
      exact List.map_congr_left fun p _ => hθ' _
    obtain ⟨σ1, hr1, hp1, hc1, hth1⟩ := hC b hbL.1 hbL.2 ρ b r' hb_pend hbL.1
      (atomSym_theF hw hbL.2) harg hc hok (by
        intro b' rb hb hpb' hne hb'rb hrb
        rcases (hp b').mp hpb' with ho | hm
        · exact lt_of_le_of_lt (hle b List.mem_cons_self) (hlv b' rb hb ho hb'rb hrb)
        · have hm' : b' ∈ L' := (List.mem_cons.mp hm).resolve_left hne
          have := (hL b' hm).1
          rw [inBody_unique hw hb'rb this] at hrb
          rw [← headSym_unique hw hs hrb]
          exact List.rel_of_pairwise_cons hpw hm')
    have hnd' := (List.nodup_cons.mp hnd)
    obtain ⟨σ, hr, hpσ, hcσ, hthσ⟩ := ih σ1 Others hnd'.2 (fun b' hb' => hL b' (List.mem_cons_of_mem _ hb'))
      (fun b' => by
        rw [hp1, hp]
        constructor
        · rintro ⟨h | h, hne⟩
          · exact Or.inl h
          · exact Or.inr ((List.mem_cons.mp h).resolve_left hne)
        · rintro (h | h)
          · exact ⟨Or.inl h, fun he => hO b' h (he ▸ List.mem_cons_self)⟩
          · exact ⟨Or.inr (List.mem_cons_of_mem _ h), fun he => hnd'.1 (he ▸ h)⟩)
      (fun b' hb' hb'L => hO b' hb' (List.mem_cons_of_mem _ hb'L))
      (fun hne v => by
        obtain ⟨b'', hb''⟩ := List.exists_mem_of_ne_nil _ hne
        have hpend1 : σ1.pend b'' := (hp1 b'').mpr ⟨(hp b'').mpr (Or.inr (List.mem_cons_of_mem _ hb'')),
          fun he => hnd'.1 (he ▸ hb'')⟩
        have heq1 := hth1 b'' r' hpend1 (hL b'' (List.mem_cons_of_mem _ hb'')).1
        rw [← hθ' v]
        unfold thF
        simp only [heq1])
      hc1
      (fun b' rb hpb' hb'rb => by
        have hpb'' : ρ.pend b' := ((hp1 b').mp hpb').1
        exact thOK_congr w hw (hth1 b' rb hpb' hb'rb) (hok b' rb hpb'' hb'rb))
      hlv (fun b' hb' => hle b' (List.mem_cons_of_mem _ hb')) (List.pairwise_cons.mp hpw).2
    refine ⟨σ, hr1.trans hr, hpσ, hcσ, fun b' rb hpb' hb'rb i v => ?_⟩
    rw [hthσ b' rb hpb' hb'rb]
    have hpb'1 : σ1.pend b' := by
      rw [hp1, hp]
      have ho := (hpσ b').mp hpb'
      exact ⟨Or.inl ho, fun he => hO b' ho (he ▸ List.mem_cons_self)⟩
    exact hth1 b' rb hpb'1 hb'rb i v

/-- The relation atoms of `r'`, the one mutually recursive with the head (if any) last. -/
noncomputable def goalList (r' s : A) : List A :=
  (ordList (fun b => InBody b r' ∧ IsRelAtom b)).filter (fun b => ¬ MR s (symOf b)) ++
  (ordList (fun b => InBody b r' ∧ IsRelAtom b)).filter (fun b => MR s (symOf b))

theorem mem_goalList {r' s b : A} : b ∈ goalList r' s ↔ InBody b r' ∧ IsRelAtom b := by
  rw [goalList, List.mem_append, List.mem_filter, List.mem_filter, mem_ordList hw]
  by_cases h : MR s (symOf b) <;> simp [h]

theorem nodup_goalList (r' s : A) : (goalList r' s).Nodup := by
  rw [goalList]
  have := List.filter_append_perm (fun b => decide ¬ MR s (symOf b))
    (ordList (fun b => InBody b r' ∧ IsRelAtom b))
  refine (this.nodup_iff).mpr (nodup_ordList hw _) |> fun h => ?_
  convert h using 3
  funext b
  simp

theorem goalList_props (hlin : LinR A) {r' s : A} (hr' : IsRule r') (hs : HeadSym r' s) :
    (∀ b ∈ goalList r' s, lvl (symOf b) ≤ lvl s) ∧
      (goalList r' s).Pairwise (fun b _ => lvl (symOf b) < lvl s) := by
  have hdep : ∀ b, InBody b r' → IsRelAtom b → DepA s (symOf b) := fun b hb hrb =>
    ⟨r', b, hr', hs, hb, hrb, atomSym_theF hw hrb⟩
  refine ⟨fun b hb => ?_, ?_⟩
  · have := (mem_goalList hw).mp hb
    exact lvl_le hw (hdep b this.1 this.2)
  · rw [goalList, List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · refine List.Pairwise.imp_of_mem (R := fun _ _ => True) (fun {b _} hb _ _ => ?_)
        (List.pairwise_of_forall (fun _ _ => trivial))
      rw [List.mem_filter, mem_ordList hw] at hb
      exact lvl_lt hw (hdep b hb.1.1 hb.1.2) (by simpa using hb.2)
    · have hnd := (nodup_ordList hw (fun b => InBody b r' ∧ IsRelAtom b)).filter
        (fun b => decide (MR s (symOf b)))
      refine List.Pairwise.imp_of_mem (fun {b b'} hb hb' hne => ?_) hnd
      rw [List.mem_filter, mem_ordList hw] at hb hb'
      exfalso
      exact hlin r' b b' s (symOf b) (symOf b') hr' hb.1.1 hb'.1.1 hne hb.1.2 hb'.1.2 hs
        (atomSym_theF hw hb.1.2) (atomSym_theF hw hb'.1.2) ⟨by simpa using hb.2, by simpa using hb'.2⟩
    · intro b hb _ _
      rw [List.mem_filter, mem_ordList hw] at hb
      exact lvl_lt hw (hdep b hb.1.1 hb.1.2) (by simpa using hb.2)

theorem goalOK_of_derivedA (hlin : LinR A) {s : A} {t : List (List ℕ)} (h : DerivedA w s t) :
    GoalOK w s t := by
  induction h with
  | mk r' s hr' hs θ' hu hf heq hrel ih =>
    intro ρ a r hpa har has harg hcorr hok hlvl
    have hcorrE : ρ.corr = CorrT := funext fun x => funext fun y => propext (hcorr x y)
    have hra : IsRelAtom a := (hw.typ_atomSym a s has).1
    have hnot : ∀ b, ρ.pend b → InBody b r' → b = a := fun b hpb hb => by
      by_contra hne
      exact lt_irrefl _ (hlvl b r' s hpb hne hb hs)
    let σ0 := mkStep w ρ a r' θ'
    have hth0 : ∀ i v, σ0.th i r' v ↔ fac w i = θ' v := fun i v => by
      simp [σ0, mkStep]
    have hF0 : FrameOK w σ0 r' := frameOK_of w hw hth0 (fun i p => Iff.rfl) hf hu heq
    have hokr : ThOK w ρ r := hok a r hpa har
    -- the head of `r'` matches the goal
    have hmatch := (map_eq_iff_corr hw (fun p => thF w ρ r (varOf p)) (fun p => θ' (varOf p))).mp
      (by
        have := harg
        rw [argT, argT, ← memL_eq_posL hw (Or.inr (Or.inr hra)),
          ← memL_eq_posL hw (Or.inl hr')] at this
        exact this)
    obtain ⟨hlen, hval⟩ := hmatch
    obtain ⟨hl1, hl2⟩ := (length_eq_iff_corr hw).mp hlen
    have hmemA : ∀ p, Mem p a ↔ PosOf p a := fun p => by
      rw [← mem_memL hw, memL_eq_posL hw (Or.inr (Or.inr hra)), mem_posL hw]
    have hmemR : ∀ p, Mem p r' ↔ PosOf p r' := fun p => by
      rw [← mem_memL hw, memL_eq_posL hw (Or.inl hr'), mem_posL hw]
    have hstep : StepL w ρ σ0 := by
      refine ⟨hcorrE ▸ corrOK_corrT hw, a, r, r', s, hpa, har, hr', has, hs, hnot, hF0,
        fun p hp => ?_, fun p' hp' => ?_, fun p p' v v' hp hp' hc hv hv' i => ?_,
        fun b => Iff.rfl, fun r'' v i hne => ?_⟩
      · obtain ⟨y, hy, hc⟩ := hl1 p ((hmemA p).mpr hp)
        exact ⟨y, (hmemR y).mp hy, (hcorr p y).mpr hc⟩
      · obtain ⟨x, hx, hc⟩ := hl2 p' ((hmemR p').mpr hp')
        exact ⟨x, (hmemA x).mp hx, (hcorr x p').mpr hc⟩
      · rw [hth0, th_iff_of_ok w hw hokr (hw.typ_posVar p v hv).2]
        have := hval p p' ((hmemA p).mpr hp) ((hmemR p').mpr hp') ((hcorr p p').mp hc)
        rw [theF_posVar hw hv, theF_posVar hw hv'] at this
        rw [this]
      · simp only [σ0, mkStep, if_neg hne]
    have hprops := goalList_props hw hlin hr' hs
    obtain ⟨σ, hr, hpσ, hcσ, hthσ⟩ := loop w hw hr' hs θ'
      (fun b hb hrb => ih b hb hrb _ (atomSym_theF hw hrb))
      (goalList r' s) σ0 (fun b => ρ.pend b ∧ b ≠ a) (nodup_goalList hw r' s)
      (fun b hb => (mem_goalList hw).mp hb)
      (fun b => by rw [mem_goalList hw]; rfl)
      (fun b ⟨hpb, hne⟩ hbL => hne (hnot b hpb ((mem_goalList hw).mp hbL).1))
      (fun _ v => thF_of_iff w hw hth0 hf v)
      hcorr
      (fun b rb hpb hbrb => by
        by_cases hrb : rb = r'
        · subst hrb; exact ⟨hF0.1, hF0.2.1⟩
        · have hpb' : ρ.pend b := by
            rcases hpb with ⟨h, -⟩ | ⟨h, -⟩
            · exact h
            · exact absurd (inBody_unique hw hbrb h) hrb
          exact thOK_congr w hw (fun i v => by simp only [σ0, mkStep, if_neg hrb])
            (hok b rb hpb' hbrb))
      (fun b rb hb ⟨hpb, hne⟩ hbrb hrb => hlvl b rb hb hpb hne hbrb hrb)
      hprops.1 hprops.2
    refine ⟨σ, Relation.ReflTransGen.head hstep hr, hpσ, hcσ, fun b rb hpb hbrb i v => ?_⟩
    rw [hthσ b rb hpb hbrb]
    have ⟨hpb', hne⟩ := (hpσ b).mp hpb
    have hrb : rb ≠ r' := fun he => hne (hnot b hpb' (he ▸ hbrb))
    simp only [σ0, mkStep, if_neg hrb]

end Main


end FCProof

namespace FCProof

open Classical

variable {A : Type} [Language.fcProgram.Structure A] [Fintype A] [Nonempty A]

section Final

variable (hw : WF A)
include hw

theorem sameCnt_iff {C : A → A → Prop} (hC : CorrOK C) {o1 o2 : A} :
    SameCnt C o1 o2 ↔ (memL o1).length = (memL o2).length := by
  rw [length_eq_iff_corr hw, SameCnt]
  simp only [corrOK_iff hw hC]

theorem cnt_decl {d : A} (hd : IsDecl d) : (memL d).length = cntA (UnitOf · d) := by
  rw [memL_eq_units hw (Or.inl hd)]; rfl

theorem cnt_owner {o : A} (ho : IsRule o ∨ IsEqAtom o ∨ IsRelAtom o) :
    (memL o).length = cntA (PosOf · o) := by
  rw [memL_eq_posL hw ho]; rfl

theorem boolF_iff {C : A → A → Prop} (hC : CorrOK C) (k : ℕ) : BoolF k C ↔ BoolR A k := by
  unfold BoolF BoolR
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun r => imp_congr_right fun hr => ?_))
  refine and_congr ?_ (and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_)))
  · refine exists_congr fun d => exists_congr fun s => ?_
    constructor
    · rintro ⟨hd, hs, hh, hc⟩
      exact ⟨hd, hs, hh, by rw [← cnt_decl hw hd, ← cnt_owner hw (Or.inl hr), ← sameCnt_iff hw hC]; exact hc⟩
    · rintro ⟨hd, hs, hh, hc⟩
      exact ⟨hd, hs, hh, by rw [sameCnt_iff hw hC, cnt_decl hw hd, cnt_owner hw (Or.inl hr)]; exact hc⟩
  · refine forall_congr' fun a => imp_congr_right fun _ => imp_congr_right fun _ =>
      forall_congr' fun p => imp_congr_right fun _ => imp_congr_right fun _ => ?_
    rw [atLeast_iff hw]
    omega
  · refine forall_congr' fun a => imp_congr_right fun _ => imp_congr_right fun hra =>
      exists_congr fun d => exists_congr fun s => ?_
    constructor
    · rintro ⟨hd, hs, hh, hc⟩
      exact ⟨hd, hs, hh, by
        rw [← cnt_decl hw hd, ← cnt_owner hw (Or.inr (Or.inr hra)), ← sameCnt_iff hw hC]; exact hc⟩
    · rintro ⟨hd, hs, hh, hc⟩
      exact ⟨hd, hs, hh, by
        rw [sameCnt_iff hw hC, cnt_decl hw hd, cnt_owner hw (Or.inr (Or.inr hra))]; exact hc⟩

omit hw in
theorem linR_of_linF {R : A → A → Prop} (h : LinF R) : LinR A := by
  obtain ⟨hdep, htr, hlin⟩ := h
  have hsub : ∀ x y, Relation.TransGen DepA x y → R x y := by
    intro x y hxy
    induction hxy with
    | single h => exact hdep _ _ h
    | tail _ h ih => exact htr _ _ _ ih (hdep _ _ h)
  intro r a b h sa sb hr ha hb hab hra hrb hh has hbs ⟨⟨m1, m2⟩, ⟨m3, m4⟩⟩
  exact hlin r a b h sa sb hr ha hb hab hra hrb hh has hbs
    ⟨hsub _ _ m1, hsub _ _ m2, hsub _ _ m3, hsub _ _ m4⟩

omit hw in
theorem linF_of_linR (h : LinR A) : LinF (Relation.TransGen (DepA (A := A))) :=
  ⟨fun _ _ h => .single h, fun _ _ _ h1 h2 => h1.trans h2,
    fun r a b hh sa sb hr ha hb hab hra hrb hhs has hbs ⟨m1, m2, m3, m4⟩ =>
      h r a b hh sa sb hr ha hb hab hra hrb hhs has hbs ⟨⟨m1, m2⟩, ⟨m3, m4⟩⟩⟩

theorem exists_run (w : List ℕ) (k : ℕ) (hlin : LinR A) (hbool : BoolR A k) {s : A}
    (hs : IsAns s) {t : List (List ℕ)} (hd : DerivedA w s t) (ht : t = []) :
    ∃ ρ σ : WRec A (nF w), SrcL w k ρ ∧ TgtL w σ ∧ Relation.ReflTransGen (StepL w) ρ σ := by
  cases hd with
  | mk r0 s hr0 hs0 θ0 hu hf heq hrel =>
    let ρ0 : WRec A (nF w) :=
      { pend := fun b => InBody b r0 ∧ IsRelAtom b
        th := fun i r v => r = r0 ∧ fac w i = θ0 v
        pv := fun i p => fac w i = pfx θ0 p
        corr := CorrT
        rch := Relation.TransGen DepA }
    have hth0 : ∀ i v, ρ0.th i r0 v ↔ fac w i = θ0 v := fun i v => by simp [ρ0]
    have hF0 : FrameOK w ρ0 r0 := frameOK_of w hw hth0 (fun i p => Iff.rfl) hf hu heq
    have hnp : ∀ p, ¬ PosOf p r0 := by
      rw [argT, List.map_eq_nil_iff, posL, ordList_eq_nil hw] at ht
      exact ht
    have hprops := goalList_props hw hlin hr0 hs0
    obtain ⟨σ, hr, hpσ, -, -⟩ := loop w hw hr0 hs0 θ0
      (fun b hb hrb => goalOK_of_derivedA w hw hlin (hrel b hb hrb _ (atomSym_theF hw hrb)))
      (goalList r0 s) ρ0 (fun _ => False) (nodup_goalList hw r0 s)
      (fun b hb => (mem_goalList hw).mp hb)
      (fun b => by rw [mem_goalList hw]; simp [ρ0])
      (fun b h => h.elim)
      (fun _ v => thF_of_iff w hw hth0 hf v)
      (fun _ _ => Iff.rfl)
      (fun b rb hpb hbrb => by
        have : rb = r0 := inBody_unique hw hbrb hpb.1
        subst this; exact ⟨hF0.1, hF0.2.1⟩)
      (fun _ _ _ h => h.elim) hprops.1 hprops.2
    refine ⟨ρ0, σ, ⟨hw, corrOK_corrT hw, (boolF_iff hw (corrOK_corrT hw) k).mpr hbool,
      linF_of_linR hlin, r0, s, hr0, hs0, hs, hnp, hF0, fun a => Iff.rfl⟩,
      fun a h => (hpσ a).mp h, hr⟩

theorem walk_iff (w : List ℕ) (k : ℕ) :
    (BoolR A k ∧ LinR A ∧ ∃ s : A, IsAns s ∧ DerivedA w s []) ↔
      ∃ ρ σ : WRec A (nF w), SrcL w k ρ ∧ TgtL w σ ∧ Relation.ReflTransGen (StepL w) ρ σ := by
  constructor
  · rintro ⟨hb, hl, s, hs, hd⟩
    exact exists_run hw w k hl hb hs hd rfl
  · rintro ⟨ρ, σ, ⟨-, hC, hB, hL, hI⟩, ht, hr⟩
    exact ⟨(boolF_iff hw hC k).mp hB, linR_of_linF hL,
      accepts_of_src w hw (semL_of_reach w hw hr ht) hI⟩

end Final

end FCProof
