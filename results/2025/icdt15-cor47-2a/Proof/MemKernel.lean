import Proof.MemReal

/-!
# Membership, part 4: the kernel and NEXPTIME membership

The kernel guesses one binary relation `H` on the points of the expansion, the
homomorphism from the product into the candidate, and checks it first-order.
-/

namespace Member

open FirstOrder Language Structure DescriptiveComplexity Spec SY

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-- The vocabulary of the kernel. -/
abbrev KL : FirstOrder.Language.{0, 0} := mLang.sum bb.lang

/-- A symbol of the expanded vocabulary, in the kernel. -/
abbrev kS {m : ℕ} (r : mLang.Relations m) : KL.Relations m := Sum.inl r

/-- The guessed relation. -/
abbrev kH : KL.Relations 2 := Sum.inr bsym

/-- The kernel. -/
noncomputable def K : KL.Sentence :=
  fo% (∀ p, (kS sGood)(p)) ∧ (∃ p, (kS sContOK)(p)) ∧
    (∀ e, (kS sEx)(e) → ∃ p, (kS sFitOK)(e, p)) ∧
    (∀ R, ∃ c, (kS sIsElt)(c) ∧ kH(R, c)) ∧
    (∀ R c c', kH(R, c) → kH(R, c') → c ≐ c') ∧
    (∀ F, (kS sIsPF)(F) → ∃ c, (kS sCatom)(c) ∧ (∀ a, (kS sFaa)(F, a) → (kS sSameRA)(a, c)) ∧
      ∀ i, (kS sHasQArg)(F, i) → ∀ R, (kS sArgV)(F, i, R) → ∀ c', kH(R, c') →
        (kS sArg)(c, i, c')) ∧
    ∀ i, (kS sHasQHead)(i) → ∀ R, (kS sHeadV)(i, R) → ∀ c', kH(R, c') → (kS sChead)(i, c')

variable {A : Type} [Spec.L.Structure A] [LinearOrder A]

attribute [local instance] mStr

/-- What the kernel says of a guessed relation. -/
def KP (H : X.Map A → X.Map A → Prop) : Prop :=
  (∀ p : X.Map A, RelMap sGood ![p]) ∧ (∃ p : X.Map A, RelMap sContOK ![p]) ∧
    (∀ e : X.Map A, RelMap sEx ![e] → ∃ p : X.Map A, RelMap sFitOK ![e, p]) ∧
    (∀ R : X.Map A, ∃ c : X.Map A, RelMap sIsElt ![c] ∧ H R c) ∧
    (∀ R c c' : X.Map A, H R c → H R c' → c = c') ∧
    (∀ F : X.Map A, RelMap sIsPF ![F] → ∃ c : X.Map A, RelMap sCatom ![c] ∧
      (∀ a : X.Map A, RelMap sFaa ![F, a] → RelMap sSameRA ![a, c]) ∧
      ∀ i : X.Map A, RelMap sHasQArg ![F, i] → ∀ R : X.Map A, RelMap sArgV ![F, i, R] →
        ∀ c' : X.Map A, H R c' → RelMap sArg ![c, i, c']) ∧
    ∀ i : X.Map A, RelMap sHasQHead ![i] → ∀ R : X.Map A, RelMap sHeadV ![i, R] →
      ∀ c' : X.Map A, H R c' → RelMap sChead ![i, c']

/-- The structure of the kernel at a guess. -/
@[reducible]
noncomputable def kStr (ρ : bb.Assignment (X.Map A)) : KL.Structure (X.Map A) :=
  @sumStructure mLang bb.lang (X.Map A) (mStr A) (bb.structure ρ)

theorem rm_kS {m : ℕ} (ρ : bb.Assignment (X.Map A)) (r : mLang.Relations m)
    (xs : Fin m → X.Map A) :
    @RelMap KL (X.Map A) (kStr ρ) m (kS r) xs ↔ @RelMap mLang (X.Map A) (mStr A) m r xs :=
  Iff.rfl

theorem rm_kH (ρ : bb.Assignment (X.Map A)) (p q : X.Map A) :
    @RelMap KL (X.Map A) (kStr ρ) 2 kH ![p, q] ↔ ρ () ![p, q] := by
  show ρ () _ ↔ _
  refine iff_of_eq (congrArg _ (funext fun j => ?_))
  fin_cases j <;> rfl

theorem realize_K (ρ : bb.Assignment (X.Map A)) :
    @Sentence.Realize KL (X.Map A) (kStr ρ) K ↔ KP (fun p q => ρ () ![p, q]) := by
  simp only [K, Sentence.Realize, Formula.realize_iExs, Formula.realize_iAlls,
    Formula.realize_inf, Formula.realize_imp, Formula.realize_iff, Formula.realize_sup,
    Formula.realize_rel₁, Formula.realize_rel₂, realize_rel₃, Formula.realize_equal,
    Term.realize_var, rm_kS, rm_kH, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero,
    Fin.cons_one, cons_two', cons_three', Sum.elim_inr, Sum.elim_inl]
  unfold KP
  exact Iff.rfl

/-! ### The kernel holds iff the structure is a yes-instance -/

section Correct

variable [Finite A] [Nonempty A]

theorem graph_contOK {g : A → A} (hg : ∀ c, CAtom c → ∃ a, QAtom a ∧ MapsTo g c a)
    (hh : ∀ i n, CHead i n → QHead i (g n)) : ContOK (fun n m => m = g n) := by
  refine ⟨fun n _ => ⟨g n, rfl⟩, fun n m m' h1 h2 => h1.trans h2.symm, fun c hc => ?_,
    fun i n m h1 h2 => h2 ▸ hh i n h1⟩
  obtain ⟨a, ha, hr, har, hargs⟩ := hg c hc
  exact ⟨a, ha, hr, har, fun i n m h1 h2 => h2 ▸ hargs i n h1⟩

theorem kp_of_sYes (hW : WFProp A) (hS : SYes (A := A)) :
    ∃ H : X.Map A → X.Map A → Prop, KP H := by
  obtain ⟨hswf, hlang, hfits, hcont, h, hPF, hPH⟩ := hS
  refine ⟨fun R c => c = eltPt (h (Rp R)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    exact (rm_good p).mpr ((realize_goodS A).mpr ⟨hW, hswf, hlang⟩)
  · obtain ⟨g, hg, hh⟩ := hcont
    refine ⟨asgPt (fun n m => m = g n), (rm_contOK _).mpr ?_⟩
    rw [rp_asgPt]
    exact graph_contOK hg hh
  · intro e he
    obtain ⟨hte, x, hx, hex⟩ := (rm_ex e).mp he
    obtain ⟨y, rfl⟩ := eq_eltPt hte
    rw [eltPt_diag] at hx
    subst hx
    obtain ⟨g, hg, hh⟩ := hfits x hex
    refine ⟨asgPt (fun n m => m = g n), (rm_fitOK _ _).mpr ⟨rfl, x, by simp, hex, ?_⟩⟩
    rw [rp_asgPt]
    refine ⟨fun n _ => ⟨g n, rfl⟩, fun n m m' h1 h2 => h1.trans h2.symm, fun c hc => ?_,
      fun i n m h1 h2 => h2 ▸ hh i n h1⟩
    obtain ⟨f, hf, hr, har, hargs⟩ := hg c hc
    exact ⟨f, hf, hr, har, fun i n m h1 h2 => h2 ▸ hargs i n h1⟩
  · intro R
    exact ⟨eltPt (h (Rp R)), (rm_isElt _).mpr rfl, rfl⟩
  · intro R c c' h1 h2
    exact h1.trans h2.symm
  · intro F hF
    have hF' := (rm_isPF F).mp hF
    obtain ⟨c0, hc0, hca, hcarg⟩ := hPF (Rp F) hF'
    refine ⟨eltPt c0, (rm_catom _).mpr ⟨rfl, c0, by simp, hc0⟩, fun a ha => ?_,
      fun i hi R hR c' hc' => ?_⟩
    · obtain ⟨hta, a0, ha0, hqa, hFa⟩ := (rm_faa F a).mp ha
      obtain ⟨a1, rfl⟩ := eq_eltPt hta
      rw [eltPt_diag] at ha0
      subst ha0
      obtain ⟨hr, har⟩ := hca a0 hqa hFa
      exact (rm_sameRA _ _).mpr ⟨⟨rfl, rfl⟩, a0, c0, by simp, by simp, hr, har⟩
    · obtain ⟨hti, i0, hi0, hq⟩ := (rm_hasQArg F i).mp hi
      obtain ⟨i1, rfl⟩ := eq_eltPt hti
      rw [eltPt_diag] at hi0
      subst hi0
      obtain ⟨-, i2, hi2, hR'⟩ := (rm_argV F (eltPt i0) R).mp hR
      rw [eltPt_diag] at hi2
      subst hi2
      have hRe : Rp R = argvec (Rp F) i2 := by
        funext k n
        exact propext (hR' k n)
      subst hc'
      rw [hRe]
      exact (rm_arg _ _ _).mpr ⟨⟨rfl, rfl, rfl⟩, c0, i2, _, by simp, by simp, by simp,
        hcarg i2 hq⟩
  · intro i hi R hR c' hc'
    obtain ⟨hti, i0, hi0, hq⟩ := (rm_hasQHead i).mp hi
    obtain ⟨i1, rfl⟩ := eq_eltPt hti
    rw [eltPt_diag] at hi0
    subst hi0
    obtain ⟨-, i2, hi2, hR'⟩ := (rm_headV (eltPt i0) R).mp hR
    rw [eltPt_diag] at hi2
    subst hi2
    have hRe : Rp R = headvec i2 := by
      funext k n
      exact propext (hR' k n)
    subst hc'
    rw [hRe]
    exact (rm_chead _ _).mpr ⟨⟨rfl, rfl⟩, i2, _, by simp, by simp, hPH i2 hq⟩

open Classical in
/-- The function a functional relation is. -/
noncomputable def funOf (G : A → A → Prop) (n : A) : A :=
  if h : ∃ m, G n m then Classical.choose h else n

theorem funOf_spec {G : A → A → Prop} {n : A} (h : ∃ m, G n m) : G n (funOf G n) := by
  rw [funOf, dif_pos h]
  exact Classical.choose_spec h

theorem sYes_of_kp {H : X.Map A → X.Map A → Prop} (hK : KP H) :
    WFProp A ∧ SYes (A := A) := by
  obtain ⟨k1, ⟨p, k2⟩, k3, k4, k5, k6, k7⟩ := hK
  obtain ⟨x0⟩ := (inferInstance : Nonempty A)
  obtain ⟨hW, hswf, hlang⟩ := (realize_goodS A).mp ((rm_good (eltPt x0)).mp (k1 _))
  refine ⟨hW, hswf, hlang, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨q, hq⟩ := k3 (eltPt e) ((rm_ex _).mpr ⟨rfl, e, by simp, he⟩)
    obtain ⟨-, e', he', -, hn, -, hc, hh⟩ := (rm_fitOK _ _).mp hq
    rw [eltPt_diag] at he'
    subst he'
    refine ⟨funOf (Rp q), fun c hc' => ?_, fun i n hin => ?_⟩
    · obtain ⟨f, hf, hr, har, hargs⟩ := hc c hc'
      refine ⟨f, hf, hr, har, fun i n hin => hargs i n _ hin (funOf_spec (hn n ?_))⟩
      exact (Read.c18 hW _ _ _ hin).2.2
    · exact hh i n _ hin (funOf_spec (hn n (Read.c15 hW _ _ hin).2))
  · obtain ⟨hn, -, hc, hh⟩ := (rm_contOK p).mp k2
    refine ⟨funOf (Rp p), fun c hc' => ?_, fun i n hin => ?_⟩
    · obtain ⟨a, ha, hr, har, hargs⟩ := hc c hc'
      refine ⟨a, ha, hr, har, fun i n hin => hargs i n _ hin (funOf_spec (hn n ?_))⟩
      exact (Read.c18 hW _ _ _ hin).2.2
    · exact hh i n _ hin (funOf_spec (hn n (Read.c15 hW _ _ hin).2))
  · have hc : ∀ R : A → A → Prop, ∃ x, H (asgPt R) (eltPt x) := by
      intro R
      obtain ⟨c, hc1, hc2⟩ := k4 (asgPt R)
      obtain ⟨x, rfl⟩ := eq_eltPt ((rm_isElt c).mp hc1)
      exact ⟨x, hc2⟩
    choose h hh using hc
    refine ⟨h, fun F hF => ?_, fun i hi => ?_⟩
    · obtain ⟨c, hc1, hc2, hc3⟩ := k6 (asgPt F) ((rm_isPF _).mpr hF)
      obtain ⟨hct, c0, hc0, hcc⟩ := (rm_catom c).mp hc1
      obtain ⟨c1, rfl⟩ := eq_eltPt hct
      rw [eltPt_diag] at hc0
      subst hc0
      refine ⟨c0, hcc, fun a ha hFa => ?_, fun i hi => ?_⟩
      · obtain ⟨-, x, y, hx, hy, hr, har⟩ :=
          (rm_sameRA _ _).mp (hc2 (eltPt a) ((rm_faa _ _).mpr ⟨rfl, a, by simp, ha, hFa⟩))
        rw [eltPt_diag] at hx hy
        subst hx hy
        exact ⟨hr, har⟩
      · obtain ⟨a, n, ha, hFa, han⟩ := hi
        have h1 := hc3 (eltPt i) ((rm_hasQArg _ _).mpr ⟨rfl, i, by simp, a, n, ha, hFa, han⟩)
          (asgPt (argvec F i)) ((rm_argV _ _ _).mpr ⟨rfl, i, by simp, fun k n => Iff.rfl⟩)
          _ (hh _)
        obtain ⟨-, x, y, z, hx, hy, hz, hxyz⟩ := (rm_arg _ _ _).mp h1
        rw [eltPt_diag] at hx hy hz
        subst hx hy hz
        exact hxyz
    · have h1 := k7 (eltPt i) ((rm_hasQHead _).mpr ⟨rfl, i, by simp, hi⟩)
        (asgPt (headvec i)) ((rm_headV _ _).mpr ⟨rfl, i, by simp, fun k n => Iff.rfl⟩) _ (hh _)
      obtain ⟨-, x, y, hx, hy, hxy⟩ := (rm_chead _ _).mp h1
      rw [eltPt_diag] at hx hy
      subst hx hy
      exact hxy

end Correct

/-! ### Membership -/

/-- The problem the kernel defines on the expanded vocabulary. -/
noncomputable def Q : DecisionProblem mLang where
  Holds B _ := SORealize mLang B [bb] K true
  iso_invariant e := sorealize_iso e _ _ _

theorem Q_mem : Q ∈ NP := ⟨[bb], rfl, K, fun _ _ _ _ => Iff.rfl⟩

theorem mem_NEXPTIME : (wellFormed ⊓ problem) ∈ NEXPTIME := by
  refine ⟨X, Q, Q_mem, fun A _ _ _ _ => ?_⟩
  rw [Char.holds_iff]
  change _ ↔ ∃ ρ : bb.Assignment (X.Map A), @Sentence.Realize KL (X.Map A) (kStr ρ) K
  constructor
  · rintro ⟨hW, hS⟩
    obtain ⟨H, hH⟩ := kp_of_sYes hW hS
    refine ⟨fun _ v => H (v 0) (v 1), (realize_K _).mpr ?_⟩
    exact hH
  · rintro ⟨ρ, hρ⟩
    exact sYes_of_kp ((realize_K ρ).mp hρ)

end Member
