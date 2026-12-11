import Proof.Counts

/-!
# The constraints: each big count dominates its small partner, with equality iff a semantic
condition holds in `D'`
-/

namespace Proof

open Problem DescriptiveComplexity FinSat

section Constraint

variable {A : Type} [FirstOrder.Language.finsat.Structure A] [Finite A] (a0 : A)
  (els : List A) (rn : Sym A → ℕ) (D : Str)

/-- Satisfaction of a monomial (without `z0`). -/
def Sat (t : MT) (ii : Fin 5 → A) (f : RK × A → D.Dom) : Prop :=
  ∀ α ∈ mono0 a0 els rn t ii, α.HoldsF D f

/-- Being `♂` outside the guarded variables. -/
def Off (t : MT) (ii : Fin 5 → A) (f : RK × A → D.Dom) : Prop :=
  ∀ v, ¬ GV a0 t ii v → f v = D.mars

open Classical in
/-- An assignment built from its parts, `♂` elsewhere. -/
noncomputable def mkF (vX : A → D.Dom) (y y2 z : D.Dom) (vW : A → D.Dom) :
    RK × A → D.Dom
  | (.X, b) => vX b
  | (.W, b) => vW b
  | (.Y, b) => if b = a0 then y else D.mars
  | (.Y2, b) => if b = a0 then y2 else D.mars
  | (.Z, b) => if b = a0 then z else D.mars
  | (.Z0, _) => D.mars

@[simp] theorem mkF_X (vX : A → D.Dom) (y y2 z : D.Dom) (vW : A → D.Dom) (b : A) :
    mkF a0 D vX y y2 z vW (.X, b) = vX b := rfl
@[simp] theorem mkF_W (vX : A → D.Dom) (y y2 z : D.Dom) (vW : A → D.Dom) (b : A) :
    mkF a0 D vX y y2 z vW (.W, b) = vW b := rfl
@[simp] theorem mkF_Y (vX : A → D.Dom) (y y2 z : D.Dom) (vW : A → D.Dom) :
    mkF a0 D vX y y2 z vW (.Y, a0) = y := by simp [mkF]
@[simp] theorem mkF_Y2 (vX : A → D.Dom) (y y2 z : D.Dom) (vW : A → D.Dom) :
    mkF a0 D vX y y2 z vW (.Y2, a0) = y2 := by simp [mkF]
@[simp] theorem mkF_Z (vX : A → D.Dom) (y y2 z : D.Dom) (vW : A → D.Dom) :
    mkF a0 D vX y y2 z vW (.Z, a0) = z := by simp [mkF]

/-- `mkF` is `♂` outside `X`, `W`, `(Y, a0)`, `(Y2, a0)`, `(Z, a0)`. -/
theorem mkF_off (vX : A → D.Dom) (y y2 z : D.Dom) (vW : A → D.Dom) (v : RK × A)
    (h1 : v.1 ≠ .X) (h2 : v.1 ≠ .W) (h3 : v ≠ (.Y, a0)) (h4 : v ≠ (.Y2, a0))
    (h5 : v ≠ (.Z, a0)) : mkF a0 D vX y y2 z vW v = D.mars := by
  obtain ⟨r, b⟩ := v
  cases r <;> simp_all [mkF]

/-- The generic inclusion pair: the small monomial is the big one with one more condition. -/
theorem incl_pair {s b : MT} {ii : Fin 5 → A} (hels : a0 ∈ els) (hmb : mex a0 b ii)
    (hms : mex a0 s ii) (hgv : ∀ v, GV a0 s ii v ↔ GV a0 b ii v)
    (E : (RK × A → D.Dom) → Prop)
    (hsem : ∀ f, Sat a0 els rn D s ii f ↔ Sat a0 els rn D b ii f ∧ E f) :
    c0 a0 els rn D s ii ≤ c0 a0 els rn D b ii ∧
      (c0 a0 els rn D s ii = c0 a0 els rn D b ii ↔
        ∀ f, Sat a0 els rn D b ii f → Off a0 D b ii f → E f) := by
  have hoff : ∀ f, Off a0 D s ii f ↔ Off a0 D b ii f := fun f => by
    simp only [Off, hgv]
  rw [c0_eq a0 els rn D hels s ii hms, c0_eq a0 els rn D hels b ii hmb]
  change Nat.card {f // Sat a0 els rn D s ii f ∧ Off a0 D s ii f} ≤
      Nat.card {f // Sat a0 els rn D b ii f ∧ Off a0 D b ii f} ∧
    (Nat.card {f // Sat a0 els rn D s ii f ∧ Off a0 D s ii f} =
      Nat.card {f // Sat a0 els rn D b ii f ∧ Off a0 D b ii f} ↔ _)
  have himp : ∀ f, (Sat a0 els rn D s ii f ∧ Off a0 D s ii f) →
      (Sat a0 els rn D b ii f ∧ Off a0 D b ii f) := fun f h =>
    ⟨((hsem f).mp h.1).1, (hoff f).mp h.2⟩
  refine ⟨card_le_of_imp himp, ?_⟩
  rw [card_eq_iff_of_imp himp]
  constructor
  · intro h f hf ho
    exact ((hsem f).mp (h f ⟨hf, ho⟩).1).2
  · intro h f ⟨hf, ho⟩
    exact ⟨(hsem f).mpr ⟨hf, h f hf ho⟩, (hoff f).mpr ho⟩

theorem off_mkF (t : MT) (ii : Fin 5 → A) (vX : A → D.Dom) (y y2 z : D.Dom) (vW : A → D.Dom)
    (hX : ∀ a, ¬ GV a0 t ii (.X, a) → vX a = D.mars)
    (hW : ∀ a, ¬ GV a0 t ii (.W, a) → vW a = D.mars)
    (hY : ¬ GV a0 t ii (.Y, a0) → y = D.mars) (hY2 : ¬ GV a0 t ii (.Y2, a0) → y2 = D.mars)
    (hZ : ¬ GV a0 t ii (.Z, a0) → z = D.mars) :
    Off a0 D t ii (mkF a0 D vX y y2 z vW) := by
  classical
  rintro ⟨r, b⟩ hv
  cases r with
  | X => exact hX b hv
  | W => exact hW b hv
  | Y => by_cases hb : b = a0
         · subst hb; simpa using hY hv
         · simp [mkF, hb]
  | Y2 => by_cases hb : b = a0
          · subst hb; simpa using hY2 hv
          · simp [mkF, hb]
  | Z => by_cases hb : b = a0
         · subst hb; simpa using hZ hv
         · simp [mkF, hb]
  | Z0 => rfl

/-! ### The inclusion pairs -/

variable (ii : Fin 5 → A)

/-- All values in `U`. -/
def Uall (v : A → D.Dom) : Prop := ∀ a, uD els rn D (v a)

macro "off_tac" : tactic => `(tactic| (
  apply off_mkF <;> intros <;>
    simp_all [gv_bRoot, gv_bAnd, gv_bOr, gv_bAll, gv_bEx, gv_bPos, gv_bEq, gv_bNeg, gv_bNeq,
      gv_bNode1, gv_bNode2, gv_sNode]))

theorem pair_root (hels : a0 ∈ els) (hm : mex a0 .bRoot ii) :
    c0 a0 els rn D .sRoot ii ≤ c0 a0 els rn D .bRoot ii ∧
      (c0 a0 els rn D .sRoot ii = c0 a0 els rn D .bRoot ii ↔
        ∀ v : A → D.Dom, Uall els rn D v → tD els rn D (ii 0) v) := by
  obtain ⟨h1, h2⟩ := incl_pair a0 els rn D (s := .sRoot) hels hm hm
    (fun v => by rw [gv_sRoot, gv_bRoot]) (fun f => tD els rn D (ii 0) fun a => f (.X, a))
    (fun f => by simp only [Sat, sem_sRoot, sem_bRoot])
  refine ⟨h1, h2.trans ⟨fun h v hv => ?_, fun h f hf _ => ?_⟩⟩
  · exact h (mkF a0 D v D.mars D.mars D.mars (fun _ => D.mars))
      ((sem_bRoot a0 els rn D ii _).mpr hv) (by off_tac)
  · exact h _ ((sem_bRoot a0 els rn D ii f).mp hf)

theorem pair_and (hels : a0 ∈ els) (hm : mex a0 .bAnd ii) :
    c0 a0 els rn D .sAnd ii ≤ c0 a0 els rn D .bAnd ii ∧
      (c0 a0 els rn D .sAnd ii = c0 a0 els rn D .bAnd ii ↔
        ∀ (v : A → D.Dom) d, Uall els rn D v → uD els rn D d →
          sD els rn D .and (ii 0) (ii 0) (ii 0) v d → tD els rn D (ii 1) v) := by
  obtain ⟨h1, h2⟩ := incl_pair a0 els rn D (s := .sAnd) hels hm hm
    (fun v => by rw [gv_sAnd, gv_bAnd]) (fun f => tD els rn D (ii 1) fun a => f (.X, a))
    (fun f => by simp only [Sat, sem_sAnd, sem_bAnd]; tauto)
  refine ⟨h1, h2.trans ⟨fun h v d hv hd hs => ?_, fun h f hf _ => ?_⟩⟩
  · exact h (mkF a0 D v d D.mars D.mars (fun _ => D.mars))
      ((sem_bAnd a0 els rn D ii _).mpr ⟨hv, by simpa using hd, by simpa using hs⟩) (by off_tac)
  · obtain ⟨hv, hd, hs⟩ := (sem_bAnd a0 els rn D ii f).mp hf
    exact h _ _ hv hd hs

theorem pair_or (hels : a0 ∈ els) (hm : mex a0 .bOr ii) :
    c0 a0 els rn D .sOr ii ≤ c0 a0 els rn D .bOr ii ∧
      (c0 a0 els rn D .sOr ii = c0 a0 els rn D .bOr ii ↔
        ∀ (v : A → D.Dom) d, Uall els rn D v → uD els rn D d →
          sD els rn D .or (ii 0) (ii 1) (ii 0) v d → tD els rn D (ii 1) v) := by
  obtain ⟨h1, h2⟩ := incl_pair a0 els rn D (s := .sOr) hels hm hm
    (fun v => by rw [gv_sOr, gv_bOr]) (fun f => tD els rn D (ii 1) fun a => f (.X, a))
    (fun f => by simp only [Sat, sem_sOr, sem_bOr]; tauto)
  refine ⟨h1, h2.trans ⟨fun h v d hv hd hs => ?_, fun h f hf _ => ?_⟩⟩
  · exact h (mkF a0 D v d D.mars D.mars (fun _ => D.mars))
      ((sem_bOr a0 els rn D ii _).mpr ⟨hv, by simpa using hd, by simpa using hs⟩) (by off_tac)
  · obtain ⟨hv, hd, hs⟩ := (sem_bOr a0 els rn D ii f).mp hf
    exact h _ _ hv hd hs

open Classical in
theorem pair_all (hels : a0 ∈ els) (hm : mex a0 .bAll ii) :
    c0 a0 els rn D .sAll ii ≤ c0 a0 els rn D .bAll ii ∧
      (c0 a0 els rn D .sAll ii = c0 a0 els rn D .bAll ii ↔
        ∀ (v : A → D.Dom) d z, Uall els rn D v → uD els rn D d → uD els rn D z →
          sD els rn D .all (ii 0) (ii 0) (ii 0) v d →
          tD els rn D (ii 2) (fun p => if p = ii 1 then z else v p)) := by
  obtain ⟨h1, h2⟩ := incl_pair a0 els rn D (s := .sAll) hels hm hm
    (fun v => by rw [gv_sAll, gv_bAll])
    (fun f => tD els rn D (ii 2) fun p => f (if p = ii 1 then (.Z, a0) else (.X, p)))
    (fun f => by simp only [Sat, sem_sAll, sem_bAll]; tauto)
  refine ⟨h1, h2.trans ⟨fun h v d z hv hd hz hs => ?_, fun h f hf _ => ?_⟩⟩
  · have := h (mkF a0 D v d D.mars z (fun _ => D.mars))
      ((sem_bAll a0 els rn D ii _).mpr ⟨hv, by simpa using hd, by simpa using hz,
        by simpa using hs⟩) (by off_tac)
    convert this using 2
    split_ifs <;> simp
  · obtain ⟨hv, hd, hz, hs⟩ := (sem_bAll a0 els rn D ii f).mp hf
    convert h _ _ _ hv hd hz hs using 2
    split_ifs <;> rfl

open Classical in
theorem pair_ex (hels : a0 ∈ els) (hm : mex a0 .bEx ii) :
    c0 a0 els rn D .sEx ii ≤ c0 a0 els rn D .bEx ii ∧
      (c0 a0 els rn D .sEx ii = c0 a0 els rn D .bEx ii ↔
        ∀ (v : A → D.Dom) d, Uall els rn D v → uD els rn D d →
          sD els rn D .ex (ii 0) (ii 1) (ii 2) v d →
          tD els rn D (ii 2) (fun p => if p = ii 1 then d else v p)) := by
  obtain ⟨h1, h2⟩ := incl_pair a0 els rn D (s := .sEx) hels hm hm
    (fun v => by rw [gv_sEx, gv_bEx])
    (fun f => tD els rn D (ii 2) fun p => f (if p = ii 1 then (.Y, a0) else (.X, p)))
    (fun f => by simp only [Sat, sem_sEx, sem_bEx]; tauto)
  refine ⟨h1, h2.trans ⟨fun h v d hv hd hs => ?_, fun h f hf _ => ?_⟩⟩
  · have := h (mkF a0 D v d D.mars D.mars (fun _ => D.mars))
      ((sem_bEx a0 els rn D ii _).mpr ⟨hv, by simpa using hd, by simpa using hs⟩) (by off_tac)
    convert this using 2
    split_ifs <;> simp
  · obtain ⟨hv, hd, hs⟩ := (sem_bEx a0 els rn D ii f).mp hf
    convert h _ _ hv hd hs using 2
    split_ifs <;> rfl

theorem pair_pos (hels : a0 ∈ els) (hm : mex a0 .bPos ii) :
    c0 a0 els rn D .sPos ii ≤ c0 a0 els rn D .bPos ii ∧
      (c0 a0 els rn D .sPos ii = c0 a0 els rn D .bPos ii ↔
        ∀ (v : A → D.Dom) d, Uall els rn D v → uD els rn D d →
          sD els rn D .pos (ii 0) (ii 1) (ii 0) v d →
          rD els rn D (ii 1) (fun p => v (argSel (ii 0) p))) := by
  obtain ⟨h1, h2⟩ := incl_pair a0 els rn D (s := .sPos) hels hm hm
    (fun v => by rw [gv_sPos, gv_bPos])
    (fun f => rD els rn D (ii 1) fun p => f (.X, argSel (ii 0) p))
    (fun f => by simp only [Sat, sem_sPos, sem_bPos]; tauto)
  refine ⟨h1, h2.trans ⟨fun h v d hv hd hs => ?_, fun h f hf _ => ?_⟩⟩
  · exact h (mkF a0 D v d D.mars D.mars (fun _ => D.mars))
      ((sem_bPos a0 els rn D ii _).mpr ⟨hv, by simpa using hd, by simpa using hs⟩) (by off_tac)
  · obtain ⟨hv, hd, hs⟩ := (sem_bPos a0 els rn D ii f).mp hf
    exact h _ _ hv hd hs

/-! ### Equality and disequality literals: merging two variables -/

open Classical in
/-- The renaming sending `X (ii 2)` to `X (ii 1)`. -/
noncomputable def σeq (w : RK × A) : RK × A :=
  if w = (.X, ii 2) then (.X, ii 1) else w

open Classical in
theorem aarg_sEq (p : A) : aarg a0 .sEq .mSel ii a0 p = σeq ii (.X, p) := by
  simp [aarg, σeq]

open Classical in
theorem aarg_bNeq (p : A) : aarg a0 .bNeq .mSel ii a0 p = σeq ii (.X, p) := by
  simp [aarg, σeq]

open Classical in
theorem σeq_X (a : A) : σeq ii (.X, a) = (.X, if a = ii 2 then ii 1 else a) := by
  classical
  unfold σeq; split_ifs with h1 h2 h2 <;> simp_all

theorem σeq_ne (w : RK × A) (h : w.1 ≠ .X) : σeq ii w = w := by
  classical
  unfold σeq; rw [if_neg]; rintro rfl; exact h rfl

open Classical in
theorem uall_σ (f : RK × A → D.Dom) :
    Uall els rn D (fun a => f (σeq ii (.X, a))) ↔
      ∀ a, (a ≠ ii 2 ∨ ii 1 = ii 2) → uD els rn D (f (.X, a)) := by
  classical
  simp only [Uall, σeq_X]
  constructor
  · intro h a ha
    have := h a
    rcases ha with ha | ha
    · rwa [if_neg ha] at this
    · split_ifs at this with h'
      · rwa [ha, ← h'] at this
      · exact this
  · intro h a
    split_ifs with h'
    · by_cases h12 : ii 1 = ii 2
      · exact h _ (Or.inr h12)
      · exact h _ (Or.inl h12)
    · exact h a (Or.inl h')

theorem sat_sEq_iff (f : RK × A → D.Dom) :
    Sat a0 els rn D .sEq ii f ↔ Sat a0 els rn D .bEq ii (f ∘ σeq ii) := by
  simp only [Sat, sem_sEq, sem_bEq, Function.comp_apply, σeq_ne ii (.Y, a0) (by simp),
    aarg_sEq]
  rw [← uall_σ]
  rfl

theorem sem_bNeq' (f : RK × A → D.Dom) :
    Sat a0 els rn D .bNeq ii f ↔ Uall els rn D (fun a => f (σeq ii (.X, a))) ∧
      uD els rn D (f (.Y, a0)) ∧
      sD els rn D .neq (ii 0) (ii 1) (ii 2) (fun a => f (σeq ii (.X, a))) (f (.Y, a0)) := by
  simp only [Sat, sem_bNeq, aarg_bNeq]
  rw [← uall_σ]

theorem pair_eq (hels : a0 ∈ els) (hm : mex a0 .bEq ii) :
    c0 a0 els rn D .sEq ii ≤ c0 a0 els rn D .bEq ii ∧
      (c0 a0 els rn D .sEq ii = c0 a0 els rn D .bEq ii ↔
        ∀ (v : A → D.Dom) d, Uall els rn D v → uD els rn D d →
          sD els rn D .eq (ii 0) (ii 1) (ii 2) v d → v (ii 1) = v (ii 2)) := by
  classical
  have hms : mex a0 .sEq ii := hm
  rw [c0_eq a0 els rn D hels _ ii hms, c0_eq a0 els rn D hels _ ii hm]
  change Nat.card {f // Sat a0 els rn D .sEq ii f ∧ Off a0 D .sEq ii f} ≤
      Nat.card {f // Sat a0 els rn D .bEq ii f ∧ Off a0 D .bEq ii f} ∧
    (Nat.card {f // Sat a0 els rn D .sEq ii f ∧ Off a0 D .sEq ii f} =
      Nat.card {f // Sat a0 els rn D .bEq ii f ∧ Off a0 D .bEq ii f} ↔ _)
  have hoff : ∀ f, Off a0 D .sEq ii f → Off a0 D .bEq ii (f ∘ σeq ii) := by
    intro f hf w hw
    rw [gv_bEq] at hw
    rw [Function.comp_apply, σeq_ne ii w (fun h => hw (Or.inl h))]
    exact hf w (by rw [gv_sEq]; tauto)
  let ι : {f // Sat a0 els rn D .sEq ii f ∧ Off a0 D .sEq ii f} →
      {f // Sat a0 els rn D .bEq ii f ∧ Off a0 D .bEq ii f} :=
    fun f => ⟨f.1 ∘ σeq ii, (sat_sEq_iff a0 els rn D ii f.1).mp f.2.1, hoff f.1 f.2.2⟩
  have hinj : Function.Injective ι := by
    intro f f' hff
    have h := congrArg Subtype.val hff
    refine Subtype.ext (funext fun w => ?_)
    by_cases hw : GV a0 .sEq ii w
    · have hσ : σeq ii w = w := by
        rw [gv_sEq] at hw
        obtain ⟨r, b⟩ := w
        rcases hw with ⟨rfl, hb⟩ | hw
        · rw [σeq_X]; split_ifs with h1
          · subst h1; simp only [ne_eq, not_true_eq_false, false_or] at hb; rw [hb]
          · rfl
        · rw [σeq_ne]; rw [hw]; simp
      have := congrFun h w
      simpa [ι, hσ] using this
    · rw [f.2.2 w hw, f'.2.2 w hw]
  refine ⟨Nat.card_le_card_of_injective ι hinj, ⟨fun heq v d hv hd hs => ?_, fun h => ?_⟩⟩
  · have hsurj : Function.Surjective ι :=
      (Function.Injective.bijective_of_nat_card_le hinj heq.symm.le).2
    let g := mkF a0 D v d D.mars D.mars (fun _ => D.mars)
    have hg : Sat a0 els rn D .bEq ii g ∧ Off a0 D .bEq ii g :=
      ⟨(sem_bEq a0 els rn D ii g).mpr ⟨hv, by simpa [g] using hd, by simpa [g] using hs⟩,
        by off_tac⟩
    obtain ⟨f, hf⟩ := hsurj ⟨g, hg⟩
    have e1 : σeq ii (.X, ii 1) = (.X, ii 1) := by rw [σeq_X]; split_ifs <;> simp_all
    have e2 : σeq ii (.X, ii 2) = (.X, ii 1) := by rw [σeq_X]; simp
    have h1 := congrFun (congrArg Subtype.val hf) (.X, ii 1)
    have h2 := congrFun (congrArg Subtype.val hf) (.X, ii 2)
    simp only [ι, Function.comp_apply, e1, e2, g, mkF_X] at h1 h2
    exact h1.symm.trans h2
  · -- surjectivity, hence a bijection
    have hsurj : Function.Surjective ι := by
      rintro ⟨g, hg, hgo⟩
      have hg' := (sem_bEq a0 els rn D ii g).mp hg
      have h12 : g (.X, ii 1) = g (.X, ii 2) := h _ _ hg'.1 hg'.2.1 hg'.2.2
      let f : RK × A → D.Dom := fun w => if w = (.X, ii 2) ∧ ii 1 ≠ ii 2 then D.mars else g w
      have hfg : f ∘ σeq ii = g := by
        funext w
        simp only [Function.comp_apply, f]
        by_cases hw : w.1 = .X
        · obtain ⟨r, b⟩ := w
          simp only at hw; subst hw
          rw [σeq_X]
          split_ifs with h1 h2 h2 <;> simp_all
        · rw [σeq_ne ii w hw, if_neg]
          rintro ⟨rfl, -⟩; exact hw rfl
      refine ⟨⟨f, (sat_sEq_iff a0 els rn D ii f).mpr (hfg ▸ hg), fun w hw => ?_⟩,
        Subtype.ext hfg⟩
      rw [gv_sEq] at hw
      simp only [f]
      split_ifs with h1
      · rfl
      · refine hgo w ?_
        rw [gv_bEq]
        obtain ⟨r, b⟩ := w
        intro hc
        rcases hc with hc | hc
        · simp only at hc; subst hc
          refine hw (Or.inl ⟨rfl, ?_⟩)
          by_cases hb : b = ii 2
          · right; by_contra h12; exact h1 ⟨by rw [hb], h12⟩
          · left; exact hb
        · exact hw (Or.inr hc)
    exact Nat.card_congr (Equiv.ofBijective ι ⟨hinj, hsurj⟩)

theorem pair_neq (hels : a0 ∈ els) (hm : mex a0 .bNeq ii) :
    c0 a0 els rn D .bNeq ii = 0 ↔
      ∀ (v : A → D.Dom) d, Uall els rn D v → uD els rn D d →
        sD els rn D .neq (ii 0) (ii 1) (ii 2) v d → v (ii 1) ≠ v (ii 2) := by
  classical
  rw [c0_eq a0 els rn D hels _ ii hm]
  change Nat.card {f // Sat a0 els rn D .bNeq ii f ∧ Off a0 D .bNeq ii f} = 0 ↔ _
  rw [Finite.card_eq_zero_iff]
  simp only [isEmpty_subtype, not_and]
  constructor
  · intro h v d hv hd hs heq
    let f := mkF a0 D (fun a => if a = ii 2 ∧ ii 1 ≠ ii 2 then D.mars else v a) d D.mars D.mars
      (fun _ => D.mars)
    have hfv : (fun a => f (σeq ii (.X, a))) = v := by
      funext a
      simp only [f, σeq_X, mkF_X]
      split_ifs with h1 h2 h2 <;> simp_all
    refine h f ((sem_bNeq' a0 els rn D ii f).mpr ⟨?_, by simpa [f] using hd, ?_⟩) ?_
    · rw [hfv]; exact hv
    · rw [hfv]; simpa [f] using hs
    · apply off_mkF <;> intros <;> simp_all [gv_bNeq]
  · intro h f hf _
    obtain ⟨hv, hd, hs⟩ := (sem_bNeq' a0 els rn D ii f).mp hf
    refine h _ _ hv hd hs ?_
    simp only [σeq_X, if_pos rfl]
    split_ifs <;> simp_all

open Classical in
theorem pair_neg (hels : a0 ∈ els) (hm : mex a0 .bNeg ii) :
    c0 a0 els rn D .bNeg ii = 0 ↔
      ∀ (v : A → D.Dom) d (w : A → D.Dom), Uall els rn D v → uD els rn D d →
        (∀ a, ¬ HasArgAt (ii 0) a → uD els rn D (w a)) →
        sD els rn D .neg (ii 0) (ii 1) (ii 0) v d →
        ¬ rD els rn D (ii 1) (fun p => if HasArgAt (ii 0) p then v (argSel (ii 0) p) else w p) := by
  rw [c0_eq a0 els rn D hels _ ii hm]
  change Nat.card {f // Sat a0 els rn D .bNeg ii f ∧ Off a0 D .bNeg ii f} = 0 ↔ _
  rw [Finite.card_eq_zero_iff]
  simp only [isEmpty_subtype, not_and]
  constructor
  · intro h v d w hv hd hw hs hr
    let f := mkF a0 D v d D.mars D.mars (fun a => if HasArgAt (ii 0) a then D.mars else w a)
    refine h f ((sem_bNeg a0 els rn D ii f).mpr ⟨hv, fun a ha => ?_, by simpa [f] using hd,
      by simpa [f] using hs, ?_⟩) ?_
    · simpa [f, ha] using hw a ha
    · convert hr using 2
      rename_i p
      split_ifs with hp <;> simp [f, hp]
    · apply off_mkF <;> intros <;> simp_all [gv_bNeg]
  · intro h f hf _
    obtain ⟨hv, hw, hd, hs, hr⟩ := (sem_bNeg a0 els rn D ii f).mp hf
    refine h (fun a => f (.X, a)) _ (fun a => f (.W, a)) hv hd hw hs ?_
    convert hr using 2
    rename_i p
    split_ifs <;> rfl

end Constraint

end Proof
