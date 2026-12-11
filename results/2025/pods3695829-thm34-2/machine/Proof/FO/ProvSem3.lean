import Proof.FO.ProvSem2

/-!
# Semantics of the derivability formula: steps, exits, start, and the main equivalence
-/

namespace WM.FO
open Problem Turing.MultiTapeTM Cslib.Logic.FO

variable {q : Param} {i : Instance}

local notation "MI" => WS (Spec.enc i) (two_le_length_enc i)

theorem deriv_base {X : Set Fact} {f : Fact} (h : Deriv q.program i.database X f) :
    f ∈ base i.database q.program := by
  cases h with
  | leaf _ _ h3 => exact h3
  | rule _ hb _ => exact hb

theorem leaf_of_mem {X : Set Fact} {inX : F (Fin 2)} {pa : MI} (C : XSpec q i X inX pa)
    {f : Fact} (hf : f ∈ X) : Deriv q.program i.database X f := by
  have hfD := C.hXD hf
  obtain ⟨hpred, hwf⟩ := C.hD f hfD
  exact .leaf hf hfD ⟨hpred.1, hwf, fun c hc => ⟨f, hfD, hc⟩⟩

theorem head_base {σ : Rule} (hσ : σ ∈ q.program) (h : Var → Const)
    (hdom : ∀ x ∈ vars σ, h x ∈ dom i.database) :
    σ.head.subst h ∈ base i.database q.program := by
  obtain ⟨-, hhwf, -, -⟩ := q.wellFormed σ hσ
  refine ⟨⟨σ, hσ, Or.inl rfl⟩, ?_, fun c hc => ?_⟩
  · simp only [Atom.WellFormed, subst_eq, List.length_map]; exact hhwf
  · simp only [subst_eq, List.mem_map] at hc
    obtain ⟨x, hx, rfl⟩ := hc
    exact hdom x (head_var_mem hx)

/-- Applying a rule whose extensional atoms are in `X` and whose intensional atoms (if any)
are all `b` with `b.subst h` derivable. -/
theorem deriv_apply {X : Set Fact} {inX : F (Fin 2)} {pa : MI} (C : XSpec q i X inX pa)
    {σ : Rule} (hσ : σ ∈ q.program) (h : Var → Const)
    (hdom : ∀ x ∈ vars σ, h x ∈ dom i.database)
    (hedb : ∀ a ∈ edbAtoms q σ, a.subst h ∈ X)
    (hidb : ∀ b, idbAtom q σ = some b → Deriv q.program i.database X (b.subst h)) :
    Deriv q.program i.database X (σ.head.subst h) := by
  refine .rule hσ (head_base hσ h hdom) fun a ha => ?_
  by_cases hai : a.pred ∈ idbL q
  · exact hidb a (idbAtom_eq q hσ ha hai)
  · exact leaf_of_mem C (hedb a ((mem_edbAtoms q).mpr ⟨ha, hai⟩))

/-- The bindings of an environment. -/
theorem env_body {σ : Rule} (pa : MI) (us : Fin (W q) → MI) (ys : Fin (V σ) → MI) :
    (Sum.elim (Sum.elim ![pa] us) ys : RC q σ → MI) (Sum.inl (Sum.inl 0)) = pa := rfl

theorem factOf_args {us : Fin (W q) → MI} {k j : ℕ} (hj : j < (predOf q k).arity) :
    (factOf q i us k).args[j]'(by simp [factOf, hj]) = valOf i (us (uArg q j)) := by
  simp [factOf]

/-- The head of a rule applied by `ruleBody_sound` is the fact of the state. -/
theorem subst_eq_factOf {σ : Rule} (hσ : σ ∈ q.program) (b : Atom Var) (hb : b ∈ σ.body)
    (hbi : b.pred ∈ idbL q) (h : Var → Const) (us' : Fin (W q) → MI)
    (heq : ∀ j (hj : j < b.args.length), valOf i (us' (uArg q j)) = h b.args[j]) :
    b.subst h = factOf q i us' (idx q b.pred) := by
  obtain ⟨-, -, hbwf, -⟩ := q.wellFormed σ hσ
  have hw := hbwf b hb
  unfold factOf
  rw [predOf_idx q hbi, subst_eq]
  congr 1
  apply List.ext_getElem (by simp [hw.symm])
  intro j h1 h2
  simp only [List.length_map] at h1
  simp only [List.getElem_map, List.getElem_range]
  exact (heq j h1).symm


theorem comp_step_env {σ : Rule} (pa : MI) (us us' : Fin (W q) → MI) (ys : Fin (V σ) → MI) :
    (Sum.elim (Sum.elim ![pa] (TC.pair us us')) ys ∘
      Sum.elim (Sum.elim (fun _ => Sum.inl (Sum.inl 0)) fun j => Sum.inl (lft j)) Sum.inr :
        RC q σ → MI) = Sum.elim (Sum.elim ![pa] us) ys := by
  funext x
  rcases x with (x | j) | k
  · fin_cases x; rfl
  · simp [elim_lft]
  · rfl

theorem good_hot {us : Fin (W q) → MI} {k k' : ℕ} (hg : Good q i us k) (hh : Hot q i us k') :
    k = k' := hot_unique q i hg.2.1 hh hg.1

/-- **A step backward preserves derivability.** -/
theorem step_sound {X : Set Fact} {inX : F (Fin 2)} {pa : MI} (C : XSpec q i X inX pa)
    {us us' : Fin (W q) → MI} {k : ℕ}
    (hs : Sat (MI) (stepF q inX) (Sum.elim ![pa] (TC.pair us us'))) (hg : Good q i us k) :
    ∃ k', Good q i us' k' ∧ (Deriv q.program i.database X (factOf q i us' k') →
      Deriv q.program i.database X (factOf q i us k)) := by
  simp only [stepF, sat_disjL] at hs
  obtain ⟨σ, hσr, hm⟩ := hs
  have hσ := (mem_rules q).mp hσr
  obtain ⟨-, -, hbwf, -⟩ := q.wellFormed σ hσ
  rcases hb : idbAtom q σ with _ | b
  · rw [hb] at hm; exact absurd hm (sat_falseF _)
  · rw [hb] at hm
    obtain ⟨hbσ, hbi⟩ := idbAtom_spec q hb
    simp only [sat_exsF, sat_andF, sat_ap, comp_step_env, sat_oneHotF, sat_conjL, List.mem_range,
      comp_vec1, comp_vec2, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, elim_rgt] at hm
    obtain ⟨ys, hbody, hhot', hargs⟩ := hm
    have hhh : Hot q i us (idx q σ.head.pred) := by
      have := hbody
      simp only [ruleBodyF, sat_andF, sat_oneHotF] at this
      exact this.1
    have hk := good_hot hg hhh
    subst hk
    have hgood : ∀ j < σ.head.pred.arity, DC q i (us (uArg q j)) := fun j hj =>
      hg.2.2 j (by rwa [predOf_idx q (head_mem_idbL q hσ)])
    obtain ⟨-, hhead, hvars, hedb⟩ :=
      ruleBody_sound C hσ (Sum.elim (Sum.elim ![pa] us) ys) rfl hbody hgood
    simp only [Sum.elim_inl, Sum.elim_inr] at hhead hvars hedb
    refine ⟨idx q b.pred, ⟨idx_lt q hbi, ?_, fun j hj => ?_⟩, fun hd' => ?_⟩
    · convert hhot' using 1
      funext j; simp
    · rw [predOf_idx q hbi] at hj
      exact (hargs j (by rw [hbwf b hbσ]; exact hj)).2
    · rw [← hhead]
      refine deriv_apply C hσ _ (fun x hx => (hvars x hx).2) hedb (fun b' hb' => ?_)
      rw [hb] at hb'
      cases hb'
      rw [subst_eq_factOf hσ b hbσ hbi _ us' (fun j hj => ?_)]
      · exact hd'
      · have h1 := (hargs j hj).1
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj] at h1
        simp only [Option.getD_some] at h1
        rw [eq44 q i (hargs j hj).2 (hvars _ (body_var_mem hbσ (List.getElem_mem hj))).1] at h1
        exact h1


/-- **An exit is derivable.** -/
theorem exit_sound {X : Set Fact} {inX : F (Fin 2)} {pa : MI} (C : XSpec q i X inX pa)
    {us : Fin (W q) → MI} {k : ℕ}
    (hs : Sat (MI) (exitF q inX) (Sum.elim ![pa] us)) (hg : Good q i us k) :
    Deriv q.program i.database X (factOf q i us k) := by
  simp only [exitF, sat_disjL] at hs
  obtain ⟨σ, hσr, hm⟩ := hs
  have hσ := (mem_rules q).mp hσr
  rcases hb : idbAtom q σ with _ | b
  · rw [hb] at hm
    simp only [sat_exsF] at hm
    obtain ⟨ys, hbody⟩ := hm
    have hhh : Hot q i us (idx q σ.head.pred) := by
      have := hbody
      simp only [ruleBodyF, sat_andF, sat_oneHotF] at this
      exact this.1
    have hk := good_hot hg hhh
    subst hk
    have hgood : ∀ j < σ.head.pred.arity, DC q i (us (uArg q j)) := fun j hj =>
      hg.2.2 j (by rwa [predOf_idx q (head_mem_idbL q hσ)])
    obtain ⟨-, hhead, hvars, hedb⟩ :=
      ruleBody_sound C hσ (Sum.elim (Sum.elim ![pa] us) ys) rfl hbody hgood
    simp only [Sum.elim_inl, Sum.elim_inr] at hhead hvars hedb
    rw [← hhead]
    refine deriv_apply C hσ _ (fun x hx => (hvars x hx).2) hedb (fun b' hb' => ?_)
    rw [hb] at hb'; cases hb'
  · rw [hb] at hm; exact absurd hm (sat_falseF _)

/-- **The start is the answer fact.** -/
theorem start_sound {pa : MI} {us : Fin (W q) → MI}
    (hs : Sat (MI) (startF q) (Sum.elim ![pa] us)) :
    Good q i us (idx q q.answer) ∧ factOf q i us (idx q q.answer) = ⟨q.answer, i.tuple⟩ := by
  have hR := (mem_idbL q).mpr q.answer_idb
  simp only [startF, sat_andF, sat_oneHotF, sat_exsF, sat_ap, sat_conjL, List.mem_finRange,
    true_implies, comp_vec1, comp_vec2, Function.comp_apply, Sum.elim_inl, Sum.elim_inr] at hs
  obtain ⟨hhot, ts, htup, hargs⟩ := hs
  have hhot' : Hot q i us (idx q q.answer) := by
    convert hhot using 1
    funext j; rfl
  have htup' := (sat_TupleF i _ ts).mp (by convert htup using 1; funext j; rfl)
  obtain ⟨hlen, hpos⟩ := htup'
  have hT : FramesAt (Spec.enc i) (T0 i + 1) 2 (i.tuple.map encNat) := (layoutT i).inner
  have hframe : ∀ j : Fin q.answer.arity,
      FrameAt (Spec.enc i) (ts j).val 2 (encNat (i.tuple[j.val]'(by omega))) := by
    intro j
    have := hT.get (j := j.val) (by simp; omega)
    rw [hpos j]; simpa using this
  have hval : ∀ j : Fin q.answer.arity, valOf i (us (uArg q j)) = i.tuple[j.val]'(by omega) := by
    intro j
    exact (eq42 q i (hargs j).2 (hframe j)).mp (hargs j).1
  refine ⟨⟨idx_lt q hR, hhot', fun j hj => ?_⟩, ?_⟩
  · rw [predOf_idx q hR] at hj
    exact (hargs ⟨j, hj⟩).2
  · unfold factOf
    rw [predOf_idx q hR]
    congr 1
    apply List.ext_getElem (by simp [hlen])
    intro j h1 h2
    simp only [List.getElem_map, List.getElem_range]
    simp only [List.length_map, List.length_range] at h1
    exact hval ⟨j, h1⟩


theorem valOf_of_factOf {us : Fin (W q) → MI} {k : ℕ} {f : Fact} (hf : factOf q i us k = f)
    {j : ℕ} (hj : j < (predOf q k).arity) :
    ∃ hj' : j < f.args.length, valOf i (us (uArg q j)) = f.args[j] := by
  subst hf
  exact ⟨by simp [factOf, hj], by simp [factOf]⟩

theorem hus_of {σ : Rule} (hσ : σ ∈ q.program) (h : Var → Const) {us : Fin (W q) → MI}
    (hg : Good q i us (idx q σ.head.pred))
    (hf : factOf q i us (idx q σ.head.pred) = σ.head.subst h) :
    ∀ j (hj : j < σ.head.args.length), DC q i (us (uArg q j)) ∧
      valOf i (us (uArg q j)) = h σ.head.args[j] := by
  obtain ⟨-, hhwf, -, -⟩ := q.wellFormed σ hσ
  intro j hj
  have hj' : j < (predOf q (idx q σ.head.pred)).arity := by
    rw [predOf_idx q (head_mem_idbL q hσ), ← hhwf]; exact hj
  refine ⟨hg.2.2 j hj', ?_⟩
  obtain ⟨_, e⟩ := valOf_of_factOf hf hj'
  rw [e]; simp [subst_eq]

theorem step_complete {X : Set Fact} {inX : F (Fin 2)} {pa : MI} (C : XSpec q i X inX pa)
    {σ : Rule} (hσ : σ ∈ q.program) {b : Atom Var} (hb : idbAtom q σ = some b)
    (h : Var → Const) (us us' : Fin (W q) → MI)
    (hg : Good q i us (idx q σ.head.pred)) (hf : factOf q i us (idx q σ.head.pred) = σ.head.subst h)
    (hg' : Good q i us' (idx q b.pred)) (hf' : factOf q i us' (idx q b.pred) = b.subst h)
    (hdom : ∀ x ∈ vars σ, h x ∈ dom i.database) (hedb : ∀ a ∈ edbAtoms q σ, a.subst h ∈ X) :
    Sat (MI) (stepF q inX) (Sum.elim ![pa] (TC.pair us us')) := by
  obtain ⟨hbσ, hbi⟩ := idbAtom_spec q hb
  obtain ⟨-, -, hbwf, -⟩ := q.wellFormed σ hσ
  have hbw := hbwf b hbσ
  simp only [stepF, sat_disjL]
  refine ⟨σ, (mem_rules q).mpr hσ, ?_⟩
  rw [hb]
  simp only [sat_exsF, sat_andF, sat_ap, comp_step_env, sat_oneHotF, sat_conjL, List.mem_range,
    comp_vec1, comp_vec2, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, elim_rgt]
  refine ⟨fun k => cpos q i (h k.val), ruleBody_complete C hσ h us hg.2.1 (hus_of hσ h hg hf)
    hdom hedb, ?_, fun j hj => ?_⟩
  · convert hg'.2.1 using 1; funext j; simp
  · have hx : b.args[j] ∈ vars σ := body_var_mem hbσ (List.getElem_mem hj)
    have hj' : j < (predOf q (idx q b.pred)).arity := by
      rw [predOf_idx q hbi, ← hbw]; exact hj
    obtain ⟨_, e⟩ := valOf_of_factOf hf' hj'
    have hc := cpos_spec q i C.hD (hdom _ hx)
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    simp only [Option.getD_some]
    rw [fv_val hx]
    refine ⟨?_, hg'.2.2 j hj'⟩
    rw [eq44 q i (hg'.2.2 j hj') hc.1, e, hc.2]
    simp [subst_eq]

theorem exit_complete {X : Set Fact} {inX : F (Fin 2)} {pa : MI} (C : XSpec q i X inX pa)
    {σ : Rule} (hσ : σ ∈ q.program) (hb : idbAtom q σ = none)
    (h : Var → Const) (us : Fin (W q) → MI)
    (hg : Good q i us (idx q σ.head.pred)) (hf : factOf q i us (idx q σ.head.pred) = σ.head.subst h)
    (hdom : ∀ x ∈ vars σ, h x ∈ dom i.database) (hedb : ∀ a ∈ edbAtoms q σ, a.subst h ∈ X) :
    Sat (MI) (exitF q inX) (Sum.elim ![pa] us) := by
  simp only [exitF, sat_disjL]
  refine ⟨σ, (mem_rules q).mpr hσ, ?_⟩
  rw [hb]
  simp only [sat_exsF]
  exact ⟨_, ruleBody_complete C hσ h us hg.2.1 (hus_of hσ h hg hf) hdom hedb⟩

/-- The step relation on states. -/
def StepR (inX : F (Fin 2)) (pa : MI) (us us' : Fin (W q) → MI) : Prop :=
  Sat (MI) (stepF q inX) (Sum.elim ![pa] (TC.pair us us'))

theorem deriv_vars {σ : Rule} (hσ : σ ∈ q.program) {h : Var → Const} {X : Set Fact}
    (hhead : σ.head.subst h ∈ base i.database q.program)
    (hbody : ∀ a ∈ σ.body, Deriv q.program i.database X (a.subst h)) :
    ∀ x ∈ vars σ, h x ∈ dom i.database := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hhead.2.2 _ (by simp [subst_eq]; exact ⟨x, hx, rfl⟩)
  · obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
    exact (deriv_base (hbody a ha)).2.2 _ (by simp [subst_eq]; exact ⟨x, hxa, rfl⟩)

/-- **Every derivation of an intensional fact gives a closure path to an exit.** -/
theorem reach_exit {X : Set Fact} {inX : F (Fin 2)} {pa : MI} (C : XSpec q i X inX pa)
    {f : Fact} (hd : Deriv q.program i.database X f) :
    f.pred ∈ idbL q → ∀ us, Good q i us (idx q f.pred) → factOf q i us (idx q f.pred) = f →
      ∃ us', Relation.ReflTransGen (StepR (q := q) inX pa) us us' ∧
        Sat (MI) (exitF q inX) (Sum.elim ![pa] us') := by
  induction hd with
  | leaf hX _ _ =>
    intro hi
    exfalso
    have := (C.hD _ (C.hXD hX)).1
    exact this.2 ((mem_idbL q).mp hi)
  | @rule σ h hσ hhead hbody ih =>
    intro _ us hg hf
    have hdom := deriv_vars hσ hhead hbody
    have hedb : ∀ a ∈ edbAtoms q σ, a.subst h ∈ X := fun a ha => by
      obtain ⟨haσ, hai⟩ := (mem_edbAtoms q).mp ha
      exact (hbody a haσ).mem_of_not_idb (fun h' => hai ((mem_idbL q).mpr h'))
    have hk : idx q (σ.head.subst h).pred = idx q σ.head.pred := rfl
    rw [hk] at hg hf
    rcases hb : idbAtom q σ with _ | b
    · exact ⟨us, .refl, exit_complete C hσ hb h us hg hf hdom hedb⟩
    · obtain ⟨hbσ, hbi⟩ := idbAtom_spec q hb
      obtain ⟨-, -, hbwf, -⟩ := q.wellFormed σ hσ
      have hbd := deriv_base (hbody b hbσ)
      obtain ⟨hg', hf'⟩ := mkState_good q i C.hD (f := b.subst h) hbi
        (by simp only [subst_eq, List.length_map]; exact hbwf b hbσ) hbd.2.2
      obtain ⟨us'', hpath, hexit⟩ := ih b hbσ hbi _ hg' hf'
      exact ⟨us'', .head (step_complete C hσ hb h us _ hg hf hg' hf' hdom hedb) hpath, hexit⟩


theorem sat_provF_iff (inX : F (Fin 2)) (pa : MI) :
    Sat (MI) (provF q inX) ![pa] ↔ ∃ us us' : Fin (W q) → MI,
      Sat (MI) (startF q) (Sum.elim ![pa] us) ∧
      Relation.ReflTransGen (StepR (q := q) inX pa) us us' ∧
      Sat (MI) (exitF q inX) (Sum.elim ![pa] us') := by
  have e1 : ∀ xs : Fin (2 * W q) → MI,
      (Sum.elim ![pa] xs ∘ Sum.elim (fun _ => Sum.inl 0) fun j => lft j) =
        Sum.elim ![pa] (TC.left xs) := by
    intro xs; funext x; rcases x with x | j
    · fin_cases x; rfl
    · rfl
  have e2 : ∀ xs : Fin (2 * W q) → MI,
      (Sum.elim ![pa] xs ∘ Sum.elim (fun _ => Sum.inl 0) fun j => rgt j) =
        Sum.elim ![pa] (TC.right xs) := by
    intro xs; funext x; rcases x with x | j
    · fin_cases x; rfl
    · rfl
  have e3 : ∀ (xs : Fin (2 * W q) → MI) (as bs : Fin (W q) → MI),
      (Sum.elim (Sum.elim ![pa] xs) (TC.pair as bs) ∘
        Sum.elim (fun _ => Sum.inl (Sum.inl 0)) Sum.inr) = Sum.elim ![pa] (TC.pair as bs) := by
    intro xs as bs; funext x; rcases x with x | j
    · fin_cases x; rfl
    · rfl
  simp only [provF, sat_exsF, sat_andF, sat_ap, sat_tcK, e1, e2, e3]
  constructor
  · rintro ⟨xs, h1, h2, h3⟩
    refine ⟨TC.left xs, TC.right xs, h1, ?_, h3⟩
    have ha : (Sum.elim ![pa] xs ∘ fun j => lft j) = TC.left xs := by funext j; rfl
    have hb : (Sum.elim ![pa] xs ∘ fun j => rgt j) = TC.right xs := by funext j; rfl
    rw [ha, hb] at h2; exact h2
  · rintro ⟨us, us', h1, h2, h3⟩
    refine ⟨TC.pair us us', by simpa using h1, ?_, by simpa using h3⟩
    have ha : (Sum.elim ![pa] (TC.pair us us') ∘ fun j => lft j) = us := by
      funext j; exact elim_lft _ us us' j
    have hb : (Sum.elim ![pa] (TC.pair us us') ∘ fun j => rgt j) = us' := by
      funext j; exact elim_rgt _ us us' j
    rw [ha, hb]; exact h2

theorem start_complete (hD : DatabaseOver i.database (edb q.program))
    (ht : i.tuple.length = q.answer.arity) (htdom : ∀ c ∈ i.tuple, c ∈ dom i.database)
    (pa : MI) :
    Sat (MI) (startF q) (Sum.elim ![pa] (mkState q i (idx q q.answer) i.tuple)) ∧
      Good q i (mkState q i (idx q q.answer) i.tuple) (idx q q.answer) ∧
      factOf q i (mkState q i (idx q q.answer) i.tuple) (idx q q.answer) = ⟨q.answer, i.tuple⟩ := by
  have hsz := size_MI i
  have hR := (mem_idbL q).mpr q.answer_idb
  obtain ⟨hg, hf⟩ := mkState_good q i hD (f := ⟨q.answer, i.tuple⟩) hR ht htdom
  refine ⟨?_, hg, hf⟩
  set us := mkState q i (idx q q.answer) i.tuple
  have hT : FramesAt (Spec.enc i) (T0 i + 1) 2 (i.tuple.map encNat) := (layoutT i).inner
  have hlt : ∀ j : Fin q.answer.arity, off (T0 i + 1) 2 (i.tuple.map encNat) j < (MI).size := by
    intro j
    have := (hT.get (j := j.val) (by simp; omega)).lt_length; omega
  simp only [startF, sat_andF, sat_oneHotF, sat_exsF, sat_ap, sat_conjL, List.mem_finRange,
    true_implies, comp_vec1, comp_vec2, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
  refine ⟨by convert hg.2.1 using 1; funext j; rfl, fun j => ⟨_, hlt j⟩, ?_, fun j => ?_⟩
  · rw [show (Sum.elim (Sum.elim ![pa] us) (fun j => (⟨_, hlt j⟩ : MI)) ∘ Sum.inr) =
      (fun j => (⟨_, hlt j⟩ : MI)) from rfl, sat_TupleF]
    exact ⟨ht, fun j => rfl⟩
  · have hj : j.val < (predOf q (idx q q.answer)).arity := by rw [predOf_idx q hR]; exact j.isLt
    refine ⟨?_, hg.2.2 j hj⟩
    have hfr := hT.get (j := j.val) (by simp; omega)
    simp only [List.getElem_map] at hfr
    rw [eq42 q i (hg.2.2 j hj) hfr]
    obtain ⟨_, e⟩ := valOf_of_factOf hf hj
    exact e

/-- **The derivability formula is correct.** -/
theorem provF_iff {X : Set Fact} {inX : F (Fin 2)} {pa : MI} (C : XSpec q i X inX pa)
    (ht : i.tuple.length = q.answer.arity) (htdom : ∀ c ∈ i.tuple, c ∈ dom i.database) :
    Sat (MI) (provF q inX) ![pa] ↔
      Deriv q.program i.database X ⟨q.answer, i.tuple⟩ := by
  rw [sat_provF_iff]
  constructor
  · rintro ⟨us, us', hs, hpath, he⟩
    obtain ⟨hg, hf⟩ := start_sound hs
    rw [← hf]
    clear hs hf
    revert hg
    generalize idx q q.answer = k
    induction hpath using Relation.ReflTransGen.head_induction_on generalizing k with
    | refl => exact fun hg => exit_sound C he hg
    | head hstep _ ih =>
      intro hg
      obtain ⟨k', hg', himp⟩ := step_sound C hstep hg
      exact himp (ih k' hg')
  · intro hd
    obtain ⟨hs, hg, hf⟩ := start_complete C.hD ht htdom pa
    obtain ⟨us', hpath, he⟩ := reach_exit C hd ((mem_idbL q).mpr q.answer_idb) _ hg hf
    exact ⟨_, us', hs, hpath, he⟩

end WM.FO
