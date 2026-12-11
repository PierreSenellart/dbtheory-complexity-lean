import Proof.ConvF
import Proof.MainSim
import DescriptiveComplexity.ImmermanSzelepcsenyi

/-!
# The walk, and membership in NL
-/

namespace Proof

open Spec Problem FirstOrder Language Structure DescriptiveComplexity Relation

set_option autoImplicit false

variable {q : Param}

section Global

variable {α : Type}

/-- A sentence of `L q`, as a formula of the ordered vocabulary. -/
noncomputable def liftS (φ : (L q).Sentence) : (Lq q).Formula α :=
  ((LHom.sumInl : L q →ᴸ Lq q).onSentence φ).relabel Empty.elim

/-- The global conditions: well-formedness, no junk element, two time points. -/
noncomputable def globalF : (Lq q).Formula α :=
  liftS (wfSentence q) ⊓ all1 (∼ (r1F .junk none)) ⊓
    ex1 (ex1 (r1F .tm none ⊓ r1F .tm (some none) ⊓ ∼ (eqF none (some none))))

variable {A : Type} [(L q).Structure A] [LinearOrder A] {v : α → A}

theorem realize_liftS (φ : (L q).Sentence) : (liftS (α := α) φ).Realize v ↔ A ⊨ φ := by
  rw [liftS, Formula.realize_relabel]
  have : (v ∘ Empty.elim : Empty → A) = default := funext fun e => e.elim
  rw [this]
  exact LHom.realize_onSentence A _ φ

theorem two_le_tmCount_iff [Finite A] : 2 ≤ tmCount q A ↔
    ∃ t t' : A, Rel1 (q := q) .tm t ∧ Rel1 (q := q) .tm t' ∧ t ≠ t' := by
  unfold tmCount
  rw [show (2 ≤ Nat.card {t : A // Rel1 (q := q) .tm t}) ↔ 1 < Nat.card {t : A // Rel1 (q := q) .tm t}
    from Iff.rfl, Finite.one_lt_card_iff_nontrivial]
  constructor
  · intro h
    obtain ⟨⟨t, ht⟩, ⟨t', ht'⟩, hne⟩ := h.exists_pair_ne
    exact ⟨t, t', ht, ht', fun he => hne (Subtype.ext he)⟩
  · rintro ⟨t, t', ht, ht', hne⟩
    exact ⟨⟨t, ht⟩, ⟨t', ht'⟩, fun he => hne (congrArg Subtype.val he)⟩

theorem realize_globalF [Finite A] : (globalF (q := q) (α := α)).Realize v ↔
    A ⊨ wfSentence q ∧ (∀ x : A, ¬ Rel1 (q := q) .junk x) ∧ 2 ≤ tmCount q A := by
  rw [two_le_tmCount_iff]
  simp only [globalF, Formula.realize_inf, realize_liftS, realize_all1, Formula.realize_not,
    realize_r1F, realize_ex1, realize_eqF, elim_none, elim_some]
  constructor
  · rintro ⟨⟨h1, h2⟩, t, t', ⟨ht', ht⟩, hne⟩
    exact ⟨h1, h2, t, t', ht, ht', fun he => hne he.symm⟩
  · rintro ⟨h1, h2, t, t', ht, ht', hne⟩
    exact ⟨⟨h1, h2⟩, t, t', ⟨ht', ht⟩, fun he => hne he.symm⟩

end Global

/-! ## The start of the main phase -/

section Start

variable {α : Type}

/-- The object `o` is named by the `i`-th entry of the tuple. -/
noncomputable def tupF (i : Fin (goalArity q)) (o : α) : (Lq q).Formula α :=
  r1F .obj o ⊓ all1 ((r2F .objBit (some o) none).iff (r1F (.tupleBit i) none))

theorem ar_cG : ar q (cG q) = goalArity q := by
  unfold ar goalArity; rw [idbR_cG]

/-- The first main mode: the goal, at offset `0`. -/
noncomputable def startMM : MM q := ⟨none, cG q, .inl ⟨KK q, by omega⟩⟩

/-- The step from the end of the conversion phase to the start of the main phase. -/
noncomputable def startF (s s' : Slot q → α) : (Lq q).Formula α :=
  r1F .tm (s tS) ⊓ eqF (s' tS) (s tS) ⊓
    Formula.iInf fun i : Fin (ar q (cG q)) =>
      tupF (Fin.cast (ar_cG (q := q)) i) (s' (oSl (cG q) i)) ⊓ inDomF (s' (oSl (cG q) i))

variable {A : Type} [(L q).Structure A] [LinearOrder A] [Finite A] {v : α → A}
variable (hW : WF q A) {I : Instance} (hI : Presents q A I)
include hW hI

theorem realize_tupF (i : Fin (goalArity q)) (o : α) {w : Fin (goalArity q) → ℕ}
    (hw : ∀ i, BitVal q (Rel1 (q := q) (A := A) (.tupleBit i)) (w i)) :
    (tupF i o).Realize v ↔ Rel1 (q := q) .obj (v o) ∧ name (q := q) (v o) = w i := by
  simp only [tupF, Formula.realize_inf, realize_r1F, realize_all1, Formula.realize_iff,
    realize_r2F, elim_none, elim_some]
  refine and_congr_right fun _ => ?_
  rw [name_eq_iff hW (hw i) (fun p hp => hW.numDom (.inl (some i)) p hp)]

theorem realize_startF (X Y : Slot q → A) {w : Fin (goalArity q) → ℕ}
    (hw : ∀ i, BitVal q (Rel1 (q := q) (A := A) (.tupleBit i)) (w i)) :
    (startF Sum.inl Sum.inr).Realize (Sum.elim X Y) ↔
      Rel1 (q := q) .tm (X tS) ∧ Y tS = X tS ∧
      ∀ i : Fin (ar q (cG q)), Rel1 (q := q) .obj (Y (oSl (cG q) i)) ∧
        name (q := q) (Y (oSl (cG q) i)) = w (Fin.cast ar_cG i) ∧
        I.db.InDomain (name (q := q) (Y (oSl (cG q) i))) := by
  simp only [startF, Formula.realize_inf, realize_r1F, realize_eqF, Formula.realize_iInf,
    realize_tupF hW hI _ _ hw, realize_inDomF hW hI, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, fun i => ⟨(h3 i).1.1, (h3 i).1.2, (h3 i).2.2⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun i => ⟨⟨(h3 i).1, (h3 i).2.1⟩, (h3 i).1, (h3 i).2.2⟩⟩

end Start

end Proof

namespace Proof

open Spec Problem FirstOrder Language Structure DescriptiveComplexity Relation

set_option autoImplicit false

variable {q : Param}

/-! ## The capacity of the counters -/

section Capacity

variable {A : Type} [(L q).Structure A] [LinearOrder A] [Finite A]
variable (hW : WF q A) {I : Instance} (hI : Presents q A I)
include hW hI

theorem domF_card_lt (hn : 1 ≤ tmCount q A) : (domF I.db).card + 1 ≤ Nat.card A := by
  classical
  have := Fintype.ofFinite A
  have h1 : domF I.db ⊆ (Finset.univ.filter fun o : A => Rel1 (q := q) .obj o).image (name (q := q)) := by
    intro d hd
    obtain ⟨o, ho, hn', -⟩ := (inDomain_iff hW hI).mp (mem_domF.mp hd)
    exact Finset.mem_image.mpr ⟨o, by simpa using ho, hn'⟩
  have h2 := (Finset.card_le_card h1).trans Finset.card_image_le
  obtain ⟨t, ht, -⟩ := hW.tmOrd.exists_rk (i := 0) (by unfold tmCount at hn; exact hn)
  have h3 : (Finset.univ.filter fun o : A => Rel1 (q := q) .obj o) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
    refine ⟨t, Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun ho => (hW.sorts t).2.2.2.2.1 ⟨ho, ht⟩
  have h4 := Finset.card_lt_card h3
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h4
  omega

theorem winB_le_cap (hn : 2 ≤ tmCount q A) : winB q.1.prog I.db ≤ cap A (mB q) := by
  rw [cap_eq]
  have hN := domF_card_lt hW hI (by omega)
  have hNt : tmCount q A ≤ Nat.card A := Finite.card_subtype_le _
  set N := Nat.card A
  set M := (domF I.db).card + 1
  set c := stConst q.1.prog
  set a := aB q
  have hs : (statesF q.1.prog I.db).card ≤ c * N ^ a :=
    (card_statesF (π := q.1.prog) (D := I.db)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  set s := (statesF q.1.prog I.db).card
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hpa : N ^ a ≤ N ^ (2 * a) := Nat.pow_le_pow_right (by omega) (by omega)
  have hcc : c ^ 2 + c ≤ 2 ^ (2 * c ^ 2) := by
    rcases Nat.eq_zero_or_pos c with h | h
    · simp [h]
    · have : c ≤ c ^ 2 := by nlinarith
      have := Nat.lt_two_pow_self (n := 2 * c ^ 2)
      omega
  have h2N : 2 ^ (2 * c ^ 2) ≤ N ^ (2 * c ^ 2) := Nat.pow_le_pow_left hN2 _
  unfold winB mB
  calc s ^ 2 + s ≤ (c * N ^ a) ^ 2 + c * N ^ a := Nat.add_le_add (Nat.pow_le_pow_left hs 2) hs
    _ = c ^ 2 * N ^ (2 * a) + c * N ^ a := by ring
    _ ≤ c ^ 2 * N ^ (2 * a) + c * N ^ (2 * a) := by gcongr
    _ = (c ^ 2 + c) * N ^ (2 * a) := by ring
    _ ≤ N ^ (2 * c ^ 2) * N ^ (2 * a) := Nat.mul_le_mul_right _ (hcc.trans h2N)
    _ = N ^ (2 * a + 2 * c ^ 2) := by ring

end Capacity

end Proof

namespace Proof

open Spec Problem FirstOrder Language Structure DescriptiveComplexity Relation

set_option autoImplicit false

variable {q : Param}

/-! ## The walk -/

section Walk

variable (q) in
/-- The modes of the walk. -/
abbrev Mode : Type := CM ⊕ MM q

variable (q) in
/-- The number of coordinates of the walk. -/
def kk : ℕ := aB q + (mB q + 4)

/-- The coordinates, numbered. -/
def eS : Slot q ≃ Fin (kk q) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv

open Classical in
/-- The step formulas, on named coordinates. -/
noncomputable def stepS : Mode q → Mode q → (Lq q).Formula (Slot q ⊕ Slot q)
  | .inl cm, .inl cm' => convStepF cm cm' Sum.inl Sum.inr
  | .inl .Done, .inr μ' => ifF (μ' = startMM) (startF Sum.inl Sum.inr)
  | .inl _, .inr _ => ⊥
  | .inr μ, .inr μ' => stepMF μ μ' Sum.inl Sum.inr
  | .inr _, .inl _ => ⊥

/-- The source formulas. -/
noncomputable def srcS : Mode q → (Lq q).Formula (Slot q)
  | .inl (.H false) => globalF ⊓ posMaxF pS ⊓ firstF tS
  | .inl .Done => globalF ⊓ noPosF ⊓ firstF tS
  | _ => ⊥

/-- The target formulas. -/
noncomputable def tgtS : Mode q → (Lq q).Formula (Slot q)
  | .inr μ => accMF μ id
  | _ => ⊥

variable (q) in
/-- **The walk deciding the answering problem for `q`.** -/
noncomputable abbrev walk : TCSpec (L q) where
  Mode := Mode q
  k := kk q
  step μ μ' := (stepS μ μ').relabel (Sum.map eS eS)
  src μ := (srcS μ).relabel eS
  tgt μ := (tgtS μ).relabel eS

variable {A : Type} [(L q).Structure A] [LinearOrder A]

theorem walk_step (a b : (walk q).Node A) :
    (walk q).Step a b ↔ (stepS a.1 b.1).Realize (Sum.elim (a.2 ∘ eS) (b.2 ∘ eS)) := by
  unfold TCSpec.Step
  change ((stepS a.1 b.1).relabel (Sum.map eS eS)).Realize _ ↔ _
  rw [Formula.realize_relabel, Sum.elim_comp_map]

theorem walk_src (a : (walk q).Node A) : (walk q).IsSrc a ↔ (srcS a.1).Realize (a.2 ∘ eS) := by
  unfold TCSpec.IsSrc
  change ((srcS a.1).relabel eS).Realize _ ↔ _
  rw [Formula.realize_relabel]

theorem walk_tgt (a : (walk q).Node A) : (walk q).IsTgt a ↔ (tgtS a.1).Realize (a.2 ∘ eS) := by
  unfold TCSpec.IsTgt
  change ((tgtS a.1).relabel eS).Realize _ ↔ _
  rw [Formula.realize_relabel]

/-- The node with named coordinates. -/
abbrev toNode (μ : Mode q) (X : Slot q → A) : (walk q).Node A := (μ, X ∘ eS.symm)

theorem comp_symm (X : Slot q → A) : (X ∘ eS.symm) ∘ eS = X := by
  funext s; simp

theorem walk_step_named (μ μ' : Mode q) (X Y : Slot q → A) :
    (walk q).Step (toNode μ X) (toNode μ' Y) ↔ (stepS μ μ').Realize (Sum.elim X Y) := by
  rw [walk_step]
  change (stepS μ μ').Realize (Sum.elim ((X ∘ eS.symm) ∘ eS) ((Y ∘ eS.symm) ∘ eS)) ↔ _
  rw [comp_symm, comp_symm]

theorem walk_src_named (μ : Mode q) (X : Slot q → A) :
    (walk q).IsSrc (toNode μ X) ↔ (srcS μ).Realize X := by
  rw [walk_src]
  change (srcS μ).Realize ((X ∘ eS.symm) ∘ eS) ↔ _
  rw [comp_symm]

theorem walk_tgt_named (μ : Mode q) (X : Slot q → A) :
    (walk q).IsTgt (toNode μ X) ↔ (tgtS μ).Realize X := by
  rw [walk_tgt]
  change (tgtS μ).Realize ((X ∘ eS.symm) ∘ eS) ↔ _
  rw [comp_symm]

end Walk

theorem presents_exists {A : Type} [(L q).Structure A] [Finite A] : ∃ I, Presents q A I := by
  have := Fintype.ofFinite A
  exact ⟨dInst (FinPresentation.ofStructure (L := L q) A),
    Presents.map (FinPresentation.equivOfStructure (L := L q) A).symm (d_presents _)⟩

end Proof

namespace Proof

open Spec Problem FirstOrder Language Structure DescriptiveComplexity Relation

set_option autoImplicit false

variable {q : Param}

section Correct

variable {A : Type} [(L q).Structure A] [LinearOrder A] [Finite A]

omit [LinearOrder A] in
theorem cnt_pos_zero (h : ∀ a : A, ¬ Rel1 (q := q) .pos a) :
    cnt (Rel1 (q := q) (A := A) .pos) = 0 := by
  unfold cnt
  rw [Nat.card_eq_zero]
  left
  exact ⟨fun ⟨a, ha⟩ => h a ha⟩

omit [LinearOrder A] in
theorem no_pos_of_cnt (h : cnt (Rel1 (q := q) (A := A) .pos) = 0) : ∀ a : A, ¬ Rel1 (q := q) .pos a := by
  intro a ha
  unfold cnt at h
  rw [Nat.card_eq_zero] at h
  rcases h with h | h
  · exact h.false ⟨a, ha⟩
  · exact not_finite {a : A // Rel1 (q := q) .pos a}

/-- The initial node of the derivation graph. -/
def u0 (I : Instance) : Nd := (.goal ⟨q.1.goal, I.tuple⟩, I.time)

/-- The invariant of the walk. -/
def WInv (I : Instance) (a : (walk q).Node A) : Prop :=
  match a.1 with
  | .inl cm => InvC cm (a.2 ∘ eS)
  | .inr μ => ValidM I μ (a.2 ∘ eS) ∧ I.db.InTem I.time ∧ (∀ d ∈ I.tuple, I.db.InDomain d) ∧
      ReflTransGen (Step q.1.prog I.db) (u0 (q := q) I) (dec I μ (a.2 ∘ eS))

variable (hW : WF q A) {I : Instance} (hI : Presents q A I)
include hW hI

omit [LinearOrder A] hW in
theorem overEDB_atoms (hW : WF q A) :
    ∀ S ∈ I.db.slices, ∀ a ∈ S, IsEDB q.1.prog a.rel ∧ a.args.length = a.rel.arity := by
  intro S hS a ha
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hS
  obtain ⟨r, x, -, -, -, rfl⟩ := (atomAt_iff hW hI).mp ((hI.slice j S hj a).mp ha)
  exact ⟨(mem_edbList q _).mp (List.getElem_mem _), by simp only [List.length_ofFn]⟩

theorem start_facts {X Y : Slot q → A} (hX : InvC CM.Done X)
    {w : Fin (goalArity q) → ℕ} (hw : ∀ i, BitVal q (Rel1 (q := q) (A := A) (.tupleBit i)) (w i))
    (htu : I.tuple = List.ofFn w)
    (h : (startF Sum.inl Sum.inr).Realize (Sum.elim X Y)) :
    ValidM I startMM Y ∧ dec I startMM Y = u0 (q := q) I ∧ I.db.InTem I.time ∧
      ∀ d ∈ I.tuple, I.db.InDomain d := by
  rw [realize_startF hW hI X Y hw] at h
  obtain ⟨ht, hYt, hobj⟩ := h
  obtain ⟨hXt, hpre⟩ := hX
  rw [pre_zero hI] at hpre
  have hlen : (I.db.slices.length : ℤ) = tmCount q A := by rw [tmCount_eq hW hI]
  have h0 := tix_nonneg (q := q) (X tS)
  have h1 := tix_lt hW hXt
  refine ⟨⟨fun i => ⟨(hobj i).1, (hobj i).2.2⟩, fun δ _ => hYt ▸ ht⟩, ?_, ⟨by omega, by omega⟩, ?_⟩
  · simp only [dec, u0, startMM, skSt, relIdx]
    rw [hYt]
    refine Prod.ext ?_ (by simp only; omega)
    simp only [St.goal.injEq, gAtom, GroundAtom.mk.injEq, idbR_cG, true_and, htu]
    apply List.ext_getElem
    · simp [ar_cG]
    · intro n hn1 hn2
      simp only [List.getElem_ofFn]
      exact (hobj ⟨n, by simpa using hn1⟩).2.1
  · intro d hd
    rw [htu, List.mem_ofFn] at hd
    obtain ⟨j, rfl⟩ := hd
    have := (hobj (Fin.cast ar_cG.symm j)).2
    rw [this.1] at this
    simpa using this.2

theorem winv_step (a b : (walk q).Node A) (ha : WInv I a) (h : (walk q).Step a b)
    (hn : 2 ≤ tmCount q A) : WInv I b := by
  obtain ⟨μa, x⟩ := a
  obtain ⟨μb, y⟩ := b
  rw [walk_step] at h
  cases μa with
  | inl cm =>
    cases μb with
    | inl cm' => exact conv_sound hW cm cm' _ _ ha h
    | inr μ' =>
      cases cm with
      | Done =>
        simp only [stepS, realize_ifF] at h
        obtain ⟨rfl, h⟩ := h
        obtain ⟨w, hw, htu⟩ := hI.tuple
        obtain ⟨hv, hdec, htem, hdom⟩ := start_facts hW hI ha hw htu h
        refine ⟨hv, htem, hdom, ?_⟩
        change ReflTransGen _ _ (dec I startMM (y ∘ eS))
        rw [hdec]
      | H b => cases b <;> simp [stepS] at h
      | Dbl δ => simp [stepS] at h
  | inr μ =>
    cases μb with
    | inl cm' => simp [stepS] at h
    | inr μ' =>
      simp only [stepS] at h
      rw [realize_stepMF hW hI (by omega)] at h
      obtain ⟨-, hv', hs⟩ := h
      obtain ⟨-, htem, hdom, hr⟩ := ha
      exact ⟨hv', htem, hdom, hr.tail ((step_iff _ _).mpr hs)⟩

end Correct

end Proof

namespace Proof

open Spec Problem FirstOrder Language Structure DescriptiveComplexity Relation

set_option autoImplicit false

variable {q : Param}

section Final

variable {A : Type} [(L q).Structure A] [LinearOrder A] [Finite A]

theorem goal_isIDB : IsIDB q.1.prog q.1.goal := q.2.1.2

/-- **Soundness of the walk.** -/
theorem walk_sound (h : (walk q).Accepts A) : (wellFormed q ⊓ problem q) A := by
  obtain ⟨⟨μu, xu⟩, v, hu, hv, huv⟩ := h
  rw [walk_src] at hu
  rw [walk_tgt] at hv
  -- the global conditions
  have hglob : A ⊨ wfSentence q ∧ (∀ x : A, ¬ Rel1 (q := q) .junk x) ∧ 2 ≤ tmCount q A := by
    rcases μu with cm | μ
    · cases cm with
      | H b =>
        cases b with
        | false =>
          simp only [srcS, Formula.realize_inf] at hu
          exact (realize_globalF).mp hu.1.1
        | true => simp [srcS] at hu
      | Dbl δ => simp [srcS] at hu
      | Done =>
        simp only [srcS, Formula.realize_inf] at hu
        exact (realize_globalF).mp hu.1.1
    · simp [srcS] at hu
  obtain ⟨hwf, hnj, hn⟩ := hglob
  have hW := wf_of hwf
  obtain ⟨I, hI⟩ := presents_exists (q := q) (A := A)
  -- the invariant holds at the source
  have h0 : WInv I (μu, xu) := by
    rcases μu with cm | μ
    · cases cm with
      | H b =>
        cases b with
        | false =>
          simp only [srcS, Formula.realize_inf, realize_posMaxF hW, realize_firstF hW,
            Function.comp_apply] at hu
          obtain ⟨⟨-, hp, hpr⟩, ht, ht0⟩ := hu
          refine ⟨hp, ht, ?_⟩
          change Pre A (posRank q A (xu (eS pS)) + 1) = tix (q := q) (xu (eS tS))
          rw [hpr, pre_top hW]
          simp [tix, ht0]
        | true => simp [srcS] at hu
      | Dbl δ => simp [srcS] at hu
      | Done =>
        simp only [srcS, Formula.realize_inf, realize_noPosF, realize_firstF hW,
          Function.comp_apply] at hu
        obtain ⟨⟨-, hnp⟩, ht, ht0⟩ := hu
        refine ⟨ht, ?_⟩
        change Pre A 0 = tix (q := q) (xu (eS tS))
        have := pre_top (q := q) hW
        rw [cnt_pos_zero hnp] at this
        rw [this]
        simp [tix, ht0]
    · simp [srcS] at hu
  -- along the walk
  have hinv : WInv I v := by
    clear hv
    induction huv with
    | refl => exact h0
    | tail _ hst ih => exact winv_step hW hI _ _ ih hst hn
  -- at the target
  obtain ⟨μv, xv⟩ := v
  rcases μv with cm | μ
  · simp [tgtS] at hv
  · simp only [tgtS] at hv
    rw [realize_accMF hW hI] at hv
    obtain ⟨-, hacc⟩ := hv
    obtain ⟨-, htem, hdom, hr⟩ := hinv
    have hder : Derivable q.1.prog I.db (u0 (q := q) I) := ⟨_, hr, by simpa using hacc⟩
    obtain ⟨w, hw, htu⟩ := hI.tuple
    have hwfr : ∀ r ∈ q.1.prog, r.head.args.length = r.head.rel.arity := fun r hr => (q.2.1.1 r hr).1
    have hlin : ∀ r ∈ q.1.prog, r.IsLinear q.1.prog := q.2.2
    have hD := overEDB_atoms hI hW
    refine ⟨hwf, hnj, I, hI, ⟨⟨by rw [← tmCount_eq hW hI]; exact hn, hD⟩, by rw [htu]; simp,
      hdom, htem, ?_⟩⟩
    exact (entails_iff_derivable hwfr hlin hD goal_isIDB _).mpr hder

/-- The steps of the conversion phase are steps of the walk. -/
theorem cstep_walk {a b : CM × (Slot q → A)} (h : CStep a b) :
    (walk q).Step (toNode (.inl a.1) a.2) (toNode (.inl b.1) b.2) := by
  rw [walk_step_named]
  exact h

variable (hW : WF q A) {I : Instance} (hI : Presents q A I)
include hW hI

/-- Lifting a path of the window to the walk. -/
theorem lift_main (hn : 2 ≤ tmCount q A) {u v : Nd}
    (h : ReflTransGen (StepW q.1.prog I.db (opsBound q.1.prog + winB q.1.prog I.db)) u v)
    {μ : MM q} {X : Slot q → A} (hX : ValidM I μ X) (hd : dec I μ X = u) :
    ∃ (μ' : MM q) (X' : Slot q → A), ValidM I μ' X' ∧ dec I μ' X' = v ∧
      ReflTransGen (walk q).Step (toNode (.inr μ) X) (toNode (.inr μ') X') := by
  have hcap := winB_le_cap hW hI hn
  induction h with
  | refl => exact ⟨μ, X, hX, hd, ReflTransGen.refl⟩
  | @tail w v' _ hst ih =>
    obtain ⟨μ', X', hX', hd', hr⟩ := ih
    obtain ⟨hs, -, hgv, -, -, hv1, hv2⟩ := hst
    have hKK : (KK q : ℤ) = opsBound q.1.prog := rfl
    have hcap' : (winB q.1.prog I.db : ℤ) ≤ cap A (mB q) := by exact_mod_cast hcap
    obtain ⟨μ'', X'', hX'', hd''⟩ := enc_exists hW hI (by omega) hgv (by push_cast at hv1; omega)
      (by push_cast at hv2; omega)
    refine ⟨μ'', X'', hX'', hd'', hr.tail ?_⟩
    rw [walk_step_named]
    simp only [stepS]
    rw [realize_stepMF hW hI (by omega)]
    refine ⟨hX', hX'', ?_⟩
    rw [Sum.elim_comp_inl, Sum.elim_comp_inr, hd', hd'']
    exact (step_iff _ _).mp hs

end Final

end Proof

namespace Proof

open Spec Problem FirstOrder Language Structure DescriptiveComplexity Relation

set_option autoImplicit false

variable {q : Param}

section Complete

variable {A : Type} [(L q).Structure A] [LinearOrder A] [Finite A]

/-- **Completeness of the walk.** -/
theorem walk_complete (h : (wellFormed q ⊓ problem q) A) : (walk q).Accepts A := by
  classical
  obtain ⟨hwf, hnj, I, hI, hy⟩ := h
  have hW := wf_of hwf
  obtain ⟨⟨hlen2, hD⟩, htl, hdom, htem, hent⟩ := hy
  have hn : 2 ≤ tmCount q A := by rw [tmCount_eq hW hI]; exact hlen2
  have hpre0 := pre_zero (q := q) (A := A) hI
  obtain ⟨hs1, hs2⟩ := htem
  have hlen : (I.db.slices.length : ℤ) = tmCount q A := by rw [tmCount_eq hW hI]
  have hP0 : 0 ≤ Pre (q := q) A 0 ∧ Pre (q := q) A 0 < tmCount q A := by
    rw [hpre0]; constructor <;> omega
  obtain ⟨t0, ht0, ht0r⟩ := hW.tmOrd.exists_rk (i := 0) (by change 0 < tmCount q A; omega)
  have ht0r' : tmIndex q A t0 = 0 := ht0r
  -- the conversion phase
  obtain ⟨a0, x', hsrc, hx', hx'i, hreach⟩ : ∃ (a0 : (walk q).Node A) (x' : A),
      (walk q).IsSrc a0 ∧ Rel1 (q := q) .tm x' ∧ tix (q := q) x' = Pre (q := q) A 0 ∧
      ReflTransGen (walk q).Step a0 (toNode (.inl .Done) (mkC (q := q) x' t0 t0 t0)) := by
    by_cases hw : cnt (Rel1 (q := q) (A := A) .pos) = 0
    · refine ⟨toNode (.inl .Done) (mkC (q := q) t0 t0 t0 t0), t0, ?_, ht0, ?_, ReflTransGen.refl⟩
      · rw [walk_src_named]
        simp only [srcS, Formula.realize_inf, realize_globalF, realize_noPosF, realize_firstF hW,
          mkC_t]
        exact ⟨⟨⟨hwf, hnj, hn⟩, no_pos_of_cnt hw⟩, ht0, ht0r'⟩
      · have := pre_top (q := q) hW
        rw [hw] at this
        rw [this]
        simp [tix, ht0r']
    · obtain ⟨pm, hpm, hpmr⟩ := hW.posOrd.exists_rk (i := cnt (Rel1 (q := q) (A := A) .pos) - 1)
        (by omega)
      have hpmr' : posRank q A pm + 1 = cnt (Rel1 (q := q) (A := A) .pos) := by
        change posRank q A pm = _ at hpmr; omega
      obtain ⟨x', hx', hx'i, hr⟩ := conv_reach hW hn hP0.1 hP0.2 t0 ⟨ht0, ht0r'⟩ pm ⟨hpm, hpmr'⟩
      refine ⟨toNode (.inl (.H false)) (mkC (q := q) t0 pm t0 t0), x', ?_, hx', hx'i, ?_⟩
      · rw [walk_src_named]
        simp only [srcS, Formula.realize_inf, realize_globalF, realize_posMaxF hW,
          realize_firstF hW, mkC_t, mkC_p]
        exact ⟨⟨⟨hwf, hnj, hn⟩, hpm, hpmr'⟩, ht0, ht0r'⟩
      · exact ReflTransGen.lift (fun a : CM × (Slot q → A) => toNode (.inl a.1) a.2)
          (fun a b h => cstep_walk h) _ _ hr
  -- the start of the main phase
  obtain ⟨w, hw, htu⟩ := hI.tuple
  have hobj : ∀ j : Fin (goalArity q), ∃ o : A, Rel1 (q := q) .obj o ∧ name (q := q) o = w j ∧
      I.db.InDomain (name (q := q) o) := by
    intro j
    have hm : w j ∈ I.tuple := by rw [htu, List.mem_ofFn]; exact ⟨j, rfl⟩
    obtain ⟨o, ho, hon, -⟩ := (inDomain_iff hW hI).mp (hdom _ hm)
    exact ⟨o, ho, hon, hon ▸ hdom _ hm⟩
  choose oj hoj using hobj
  let fo : Fin (aB q) → A := fun i =>
    if h : (i : ℕ) < goalArity q then oj ⟨i, h⟩ else x'
  let Y : Slot q → A := Sum.elim fo (Sum.elim (fun _ => x') (fun _ => x'))
  have hstartF : (startF Sum.inl Sum.inr).Realize (Sum.elim (mkC (q := q) x' t0 t0 t0) Y) := by
    rw [realize_startF hW hI _ _ hw]
    refine ⟨hx', rfl, fun i => ?_⟩
    have hi : (i : ℕ) < goalArity q := lt_of_lt_of_eq i.isLt ar_cG
    have : Y (oSl (cG q) i) = oj ⟨i, hi⟩ := by
      change fo _ = _
      simp only [fo]
      rw [dif_pos hi]
    rw [this]
    exact ⟨(hoj _).1, (hoj _).2.1, (hoj _).2.2⟩
  have hInvDone : InvC CM.Done (mkC (q := q) x' t0 t0 t0) := ⟨hx', hx'i.symm⟩
  obtain ⟨hvY, hdY, -, -⟩ := start_facts hW hI hInvDone hw htu hstartF
  have hstep : (walk q).Step (toNode (.inl .Done) (mkC (q := q) x' t0 t0 t0))
      (toNode (.inr startMM) Y) := by
    rw [walk_step_named]
    simp only [stepS, realize_ifF]
    exact ⟨by trivial, hstartF⟩
  -- the main phase
  have hwfr : ∀ r ∈ q.1.prog, r.head.args.length = r.head.rel.arity :=
    fun r hr => (q.2.1.1 r hr).1
  have hwfb : ∀ r ∈ q.1.prog, ∀ b ∈ r.body, b.atom.args.length = b.atom.rel.arity :=
    fun r hr => (q.2.1.1 r hr).2.1
  have hlin : ∀ r ∈ q.1.prog, r.IsLinear q.1.prog := q.2.2
  have hder := (entails_iff_derivable hwfr hlin hD goal_isIDB _).mp hent
  have hgood : GoodS q.1.prog I.db (u0 (q := q) I).1 := ⟨goal_isIDB, hdom, htl⟩
  obtain ⟨v, hrv, hacc⟩ := derivable_window hwfb hgood (by simp only [u0, lo]; omega)
    (by simp only [u0, hi]; omega) hder
  obtain ⟨μ', X', hX', hd', hr'⟩ := lift_main hW hI hn hrv hvY hdY
  refine ⟨a0, toNode (.inr μ') X', hsrc, ?_, (hreach.tail hstep).trans hr'⟩
  rw [walk_tgt_named]
  simp only [tgtS]
  rw [realize_accMF hW hI, Function.comp_id, hd']
  exact ⟨hX', hacc⟩

end Complete

/-- **Membership in NL**: answering a linear datalog^○◇ query is in NL for data
complexity. -/
theorem mem_NL (q : Param) : (wellFormed q ⊓ problem q) ∈ NL :=
  (tcDefinable_iff_mem_NL _).mp ⟨walk q, fun A _ _ _ _ => ⟨walk_complete, walk_sound⟩⟩

end Proof
