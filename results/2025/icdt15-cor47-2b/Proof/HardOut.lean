import Proof.HardInterp

/-!
# The reduction from SAT-UNSAT: the output is well formed
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Hard

section Out

variable {A : Type} [Language.satPair.Structure A] [LinearOrder A]

theorem isMin_eq {a b : A} (ha : IsMin a) (hb : IsMin b) : a = b :=
  le_antisymm (ha b) (hb a)

theorem dom_mk {t : HT} {x : Fin 3 → A} (h : Dom t x) : (interp.domFormula t).Realize x := by
  rw [show interp.domFormula t = domF t id from rfl, realize_domF]
  exact h

/-- The position with tag `t` and coordinates `x`. -/
def mk (t : HT) (x : Fin 3 → A) (h : Dom t x) : Out A := ⟨(t, x), dom_mk h⟩

@[simp] theorem mk_val (t : HT) (x : Fin 3 → A) (h : Dom t x) : (mk t x h).1 = (t, x) := rfl

@[simp] theorem tg_mk (t : HT) (x : Fin 3 → A) (h : Dom t x) : tg (mk t x h) = t := rfl
@[simp] theorem cr_mk (t : HT) (x : Fin 3 → A) (h : Dom t x) : cr (mk t x h) = x := rfl

theorem out_ext {p q : Out A} (h1 : tg p = tg q) (h2 : cr p = cr q) : p = q :=
  Subtype.ext (Prod.ext h1 h2)

theorem cr_eq_of_p0 {p q : Out A} (hp : tg p = .p0) (hq : tg q = .p0) : cr p = cr q := by
  have dp := dom_out p
  have dq := dom_out q
  rw [hp] at dp
  rw [hq] at dq
  funext j
  exact isMin_eq (dp j) (dq j)

theorem cr_eq_of_p1 {p q : Out A} (hp : tg p = .p1) (hq : tg q = .p1) : cr p = cr q := by
  have dp := dom_out p
  have dq := dom_out q
  rw [hp] at dp
  rw [hq] at dq
  funext j
  exact isMin_eq (dp j) (dq j)

theorem eq_of_p0 {p q : Out A} (hp : tg p = .p0) (hq : tg q = .p0) : p = q :=
  out_ext (hp.trans hq.symm) (cr_eq_of_p0 hp hq)

theorem eq_of_p1 {p q : Out A} (hp : tg p = .p1) (hq : tg q = .p1) : p = q :=
  out_ext (hp.trans hq.symm) (cr_eq_of_p1 hp hq)

theorem linLt : Spec.LinLt 1 (Out A) := by
  let o := (tagTupleOrder : LinearOrder (HT × (Fin 3 → A)))
  have key : ∀ x y : Out A, Spec.Lt 1 x y ↔ @LT.lt _ o.toLT x.1 y.1 := fun x y => by
    refine (o_lt x y).trans ?_
    rw [tagTupleLe_iff_le]
    exact (@lt_iff_le_and_ne _ o.toPartialOrder _ _).symm
  refine ⟨fun x h => ?_, fun x y z h1 h2 => ?_, fun x y => ?_⟩
  · exact @lt_irrefl _ o.toPreorder _ ((key x x).mp h)
  · exact (key x z).mpr (@lt_trans _ o.toPreorder _ _ _ ((key x y).mp h1) ((key y z).mp h2))
  · rcases @lt_trichotomy _ o x.1 y.1 with h | h | h
    · exact Or.inl ((key x y).mpr h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr ((key y x).mpr h))

theorem tag_lt_of_lt {x y : Out A} (h : Spec.Lt 1 x y) : tg x < tg y ∨ tg x = tg y := by
  have h := (o_lt x y).mp h
  rcases h.1 with h' | ⟨h', -⟩
  · exact Or.inl h'
  · exact Or.inr h'

theorem not_lt_p0 {x y : Out A} (hy : tg y = .p0) : ¬ Spec.Lt 1 x y := by
  intro h
  rcases tag_lt_of_lt h with h' | h'
  · rw [hy, HT.lt_iff] at h'
    simp [HT.code] at h'
  · exact linLt.irrefl y (eq_of_p0 (h'.trans hy) hy ▸ h)

theorem tag_of_lt_p1 {x y : Out A} (hy : tg y = .p1) (h : Spec.Lt 1 x y) : tg x = .p0 := by
  rcases tag_lt_of_lt h with h' | h'
  · rw [hy, HT.lt_iff] at h'
    cases hx : tg x <;> simp_all [HT.code]
  · exact absurd (eq_of_p1 (h'.trans hy) hy ▸ h) (linLt.irrefl y)

theorem p0_lt {x y : Out A} (hx : tg x = .p0) (hy : tg y ≠ .p0) : Spec.Lt 1 x y := by
  rcases linLt.total x y with h | h | h
  · exact h
  · exact absurd (h ▸ hx) hy
  · exact absurd h (not_lt_p0 hx)

theorem p1_lt {x y : Out A} (hx : tg x = .p1) (hy0 : tg y ≠ .p0) (hy1 : tg y ≠ .p1) :
    Spec.Lt 1 x y := by
  rcases linLt.total x y with h | h | h
  · exact h
  · exact absurd (h ▸ hx) hy1
  · exact absurd (tag_of_lt_p1 hx h) hy0

variable [Finite A] [Nonempty A]

omit [Language.satPair.Structure A] in
theorem exists_min : ∃ m : A, IsMin m := by
  obtain ⟨m, hm⟩ := Finite.exists_min (id : A → A)
  exact ⟨m, hm⟩

/-- The least element of the input. -/
noncomputable def mn : A := Classical.choose (exists_min (A := A))

theorem isMin_mn : IsMin (mn (A := A)) := Classical.choose_spec exists_min

/-- The position of rank `0`. -/
noncomputable def e0 : Out A := mk .p0 (fun _ => mn) fun _ => isMin_mn

/-- The position of rank `1`. -/
noncomputable def e1 : Out A := mk .p1 (fun _ => mn) fun _ => isMin_mn

instance : Nonempty (Out A) := ⟨e0⟩

instance : Finite (Out A) := Subtype.finite

theorem eq_e0 {p : Out A} (h : tg p = .p0) : p = e0 := eq_of_p0 h rfl

theorem eq_e1 {p : Out A} (h : tg p = .p1) : p = e1 := eq_of_p1 h rfl

theorem rank_e0 : Spec.rank 1 (Out A) e0 = 0 := by
  unfold Spec.rank
  rw [Nat.card_eq_zero]
  left
  exact ⟨fun ⟨b, hb⟩ => not_lt_p0 rfl hb⟩

theorem rank_e1 : Spec.rank 1 (Out A) e1 = 1 := by
  unfold Spec.rank
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨e0, p0_lt rfl (show HT.p1 ≠ HT.p0 by decide)⟩, fun ⟨b, hb⟩ => ?_⟩
  exact Subtype.ext (eq_e0 (tag_of_lt_p1 rfl hb))

theorem elt_zero : Spec.elt (A := Out A) 1 0 = e0 := by
  have := Spec.elt_rank linLt (e0 : Out A)
  rwa [rank_e0] at this

theorem elt_one : Spec.elt (A := Out A) 1 1 = e1 := by
  have := Spec.elt_rank linLt (e1 : Out A)
  rwa [rank_e1] at this

theorem rank_lt_two_iff (k : Out A) : Spec.rank 1 (Out A) k < 2 ↔ tg k = .p0 ∨ tg k = .p1 := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have := Spec.rank_lt_of_lt linLt (p1_lt (x := e1) rfl hc.1 hc.2)
    rw [rank_e1] at this
    omega
  · rintro (h | h)
    · rw [eq_e0 h, rank_e0]; omega
    · rw [eq_e1 h, rank_e1]; omega

theorem rank_lt_one_iff (k : Out A) : Spec.rank 1 (Out A) k < 1 ↔ tg k = .p0 := by
  constructor
  · intro h
    by_contra hc
    have := Spec.rank_lt_of_lt linLt (p0_lt (x := e0) rfl hc)
    rw [rank_e0] at this
    omega
  · intro h
    rw [eq_e0 h, rank_e0]; omega

theorem two_le_card : 2 ≤ Nat.card (Out A) := by
  have := Spec.rank_lt_card linLt (e1 : Out A)
  rw [rank_e1] at this
  omega

/-! ## Well-formedness -/

theorem distinct_facts {p : Bool} {e f g : Out A} (hf : RelMap (L := Spec.L 1) (Spec.Rel.fact p) ![e, f])
    (hs : Spec.SameFact 1 p e f e g) : f = g := by
  obtain ⟨hp, he⟩ := (o_fact p e f).mp hf
  subst hp
  obtain ⟨hn, ha, hg⟩ := hs
  have hN : ∀ x y : Out A, RelMap (L := Spec.L 1) (Spec.Rel.factName false) ![e, x, y] ↔ RealF (tg x) (cr x) ∧
      NameF (tg x) (cr x) (tg y) (cr y) := fun x y => by
    rw [o_factName]; simp [he]
  have hA : ∀ x k : Out A, RelMap (L := Spec.L 1) (Spec.Rel.factArity false) ![e, x, k] ↔
      tg k = .p0 ∨ (tg k = .p1 ∧ RealF (tg x) (cr x) ∧ BinF (tg x)) := fun x k => by
    rw [o_factArity]; simp [he]
  have hG0 : ∀ x y : Out A, RelMap (L := Spec.L 1) (Spec.Rel.factArg false) ![e, x, e0, y] ↔
      (RealF (tg x) (cr x) ∧ Arg0F (tg x) (cr x) (tg y) (cr y)) ∨
        (¬ RealF (tg x) (cr x) ∧ y = x) := fun x y => by
    have h0 : tg (e0 : Out A) = .p0 := rfl
    rw [o_factArg]; simp [he, h0]
  have hG1 : ∀ x y : Out A, RelMap (L := Spec.L 1) (Spec.Rel.factArg false) ![e, x, e1, y] ↔
      RealF (tg x) (cr x) ∧ BinF (tg x) ∧ Arg1F (tg x) (cr x) (tg y) (cr y) := fun x y => by
    have h1 : tg (e1 : Out A) = .p1 := rfl
    rw [o_factArg]; simp [he, h1]
  have n' : ∀ y, (RealF (tg f) (cr f) ∧ NameF (tg f) (cr f) (tg y) (cr y)) ↔
      (RealF (tg g) (cr g) ∧ NameF (tg g) (cr g) (tg y) (cr y)) := fun y =>
    (hN f y).symm.trans ((hn y).trans (hN g y))
  have a' : ∀ k, (tg k = .p0 ∨ (tg k = .p1 ∧ RealF (tg f) (cr f) ∧ BinF (tg f))) ↔
      (tg k = .p0 ∨ (tg k = .p1 ∧ RealF (tg g) (cr g) ∧ BinF (tg g))) := fun k =>
    (hA f k).symm.trans ((ha k).trans (hA g k))
  have g0 : ∀ y, ((RealF (tg f) (cr f) ∧ Arg0F (tg f) (cr f) (tg y) (cr y)) ∨
        (¬ RealF (tg f) (cr f) ∧ y = f)) ↔
      ((RealF (tg g) (cr g) ∧ Arg0F (tg g) (cr g) (tg y) (cr y)) ∨
        (¬ RealF (tg g) (cr g) ∧ y = g)) := fun y =>
    (hG0 f y).symm.trans ((hg e0 y).trans (hG0 g y))
  have g1 : ∀ y, (RealF (tg f) (cr f) ∧ BinF (tg f) ∧ Arg1F (tg f) (cr f) (tg y) (cr y)) ↔
      (RealF (tg g) (cr g) ∧ BinF (tg g) ∧ Arg1F (tg g) (cr g) (tg y) (cr y)) := fun y =>
    (hG1 f y).symm.trans ((hg e1 y).trans (hG1 g y))
  -- a name witness for a real fact
  have hname : ∀ x : Out A, RealF (tg x) (cr x) → ∃ y : Out A, NameF (tg x) (cr x) (tg y) (cr y) := by
    intro x hx
    obtain ⟨⟨t, c⟩, hd⟩ := x
    cases t with
    | focc σ s t => exact ⟨mk (.qocc σ) c trivial, rfl, rfl, rfl⟩
    | fcl σ s => exact ⟨mk (.qcl σ) c trivial, rfl, rfl⟩
    | _ => exact absurd hx (by simp [RealF])
  have hreal : RealF (tg f) (cr f) ↔ RealF (tg g) (cr g) := by
    constructor
    · intro h
      obtain ⟨y, hy⟩ := hname f h
      exact ((n' y).mp ⟨h, hy⟩).1
    · intro h
      obtain ⟨y, hy⟩ := hname g h
      exact ((n' y).mpr ⟨h, hy⟩).1
  by_cases hrf : RealF (tg f) (cr f)
  swap
  · have := (g0 f).mp (Or.inr ⟨hrf, rfl⟩)
    rcases this with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact absurd (hreal.mpr h1) hrf
    · exact h2
  have hrg := hreal.mp hrf
  obtain ⟨⟨tf, cf⟩, hdf⟩ := f
  obtain ⟨⟨tg', cg⟩, hdg⟩ := g
  simp only [tg, cr] at *
  cases tf with
  | focc σ s t =>
    cases tg' with
    | focc σ' s' t' =>
      have h1 := ((n' (mk (.qocc σ) cf trivial)).mp ⟨hrf, rfl, rfl, rfl⟩).2
      have h2 := (g0 (mk (.wo σ s) ![cf 0, cf 2, cf 0] trivial)).mp
        (Or.inl ⟨hrf, rfl, rfl, rfl⟩)
      have h3 := ((g1 (mk (if t then .wt σ else .wf σ) cf (by cases t <;> trivial))).mp ⟨hrf, trivial, rfl⟩).2.2
      simp only [mk, NameF, Arg0F, Arg1F, HT.qocc.injEq, HT.wo.injEq] at h1 h2 h3
      rcases h2 with ⟨-, ⟨rfl, rfl⟩, h20, h21⟩ | ⟨h, -⟩
      · obtain ⟨_, h10, h11⟩ := h1
        have ht : t = t' := by cases t <;> cases t' <;> simp_all
        subst ht
        refine Subtype.ext (Prod.ext rfl (funext fun j => ?_))
        fin_cases j
        · exact h10
        · exact h11
        · simpa using h21
      · exact absurd hrg h
    | fcl σ' s' =>
      have h1 : tg (e1 : Out A) = .p1 := rfl
      have := (a' e1).mp (Or.inr ⟨h1, hrf, trivial⟩)
      simp [h1, BinF] at this
    | _ => exact absurd hrg (by simp [RealF])
  | fcl σ s =>
    cases tg' with
    | focc σ' s' t' =>
      have h1 : tg (e1 : Out A) = .p1 := rfl
      have := (a' e1).mpr (Or.inr ⟨h1, hrg, trivial⟩)
      simp [h1, BinF] at this
    | fcl σ' s' =>
      have h1 := ((n' (mk (.qcl σ) cf trivial)).mp ⟨hrf, rfl, rfl⟩).2
      have h2 := (g0 (mk (.wo σ s) ![cf 0, cf 1, cf 0] trivial)).mp
        (Or.inl ⟨hrf, rfl, rfl, rfl⟩)
      simp only [mk, NameF, Arg0F, HT.qcl.injEq, HT.wo.injEq] at h1 h2
      rcases h2 with ⟨-, ⟨rfl, rfl⟩, h20, h21⟩ | ⟨h, -⟩
      · obtain ⟨-, h10⟩ := h1
        refine Subtype.ext (Prod.ext rfl (funext fun j => ?_))
        fin_cases j
        · exact h10
        · simpa using h21
        · exact isMin_eq hrf.2 hrg.2
      · exact absurd hrg h
    | _ => exact absurd hrg (by simp [RealF])
  | _ => exact absurd hrf (by simp [RealF])

theorem wf_out : Spec.wellFormed 1 (Out A) := by
  have hpre2 : ∀ x y : Out A, Spec.Lt 1 x y → (tg y = .p0 ∨ tg y = .p1) →
      (tg x = .p0 ∨ tg x = .p1) := by
    rintro x y h (hy | hy)
    · exact absurd h (not_lt_p0 hy)
    · exact Or.inl (tag_of_lt_p1 hy h)
  have hlin : Out A ⊨ Spec.linSentence (L' := Spec.L 1) Spec.Rel.lt :=
    Spec.realize_linSentence_of _ linLt.irrefl linLt.trans linLt.total
  have hq : ∀ s, Out A ⊨ Spec.wfQuery 1 s := by
    intro s
    refine Spec.realize_inf_of (Spec.realize_inf_of (Spec.realize_inf_of
      (Spec.realize_inf_of (Spec.realize_inf_of (Spec.realize_inf_of ?_ ?_) ?_) ?_) ?_) ?_) ?_
    · exact Spec.realize_prefix1_of _ _ fun x y h => absurd h (o_headLen s y)
    · exact Spec.realize_prefix1_of _ _ fun x y _ _ => o_bodyLen s x
    · refine Spec.realize_prefix2_of _ _ fun a x y h hxy => ?_
      have h' := (o_atomArity s a y).mp h
      rw [o_atomArity]
      rcases h' with h' | ⟨h', hr⟩
      · exact absurd hxy (not_lt_p0 h')
      · exact Or.inl (tag_of_lt_p1 h' hxy)
    · exact Spec.realize_supp21_of _ _ fun a b h => absurd h (o_headBit s a b)
    · exact Spec.realize_supp21_of _ _ fun a b _ => o_bodyLen s a
    · exact Spec.realize_supp21_of _ _ fun a b _ => o_bodyLen s a
    · refine Spec.realize_supp32_of _ _ fun a b c h => ?_
      rw [o_atomArg] at h
      rw [o_atomArity]
      rcases h.2 with ⟨h1, -⟩ | ⟨h1, h2, -⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, h.1, h2⟩
  have hex : ∀ p, Out A ⊨ Spec.wfExamples 1 p := by
    intro p
    refine Spec.realize_inf_of (Spec.realize_inf_of (Spec.realize_inf_of (Spec.realize_inf_of
      (Spec.realize_inf_of (Spec.realize_inf_of (Spec.realize_inf_of (Spec.realize_inf_of
      (Spec.realize_inf_of (Spec.realize_inf_of (Spec.realize_inf_of ?_ ?_) ?_) ?_) ?_) ?_) ?_)
      ?_) ?_) ?_) ?_) ?_
    · refine Spec.realize_prefix1_of _ _ fun x y h hxy => ?_
      exact absurd hxy (not_lt_p0 ((o_ex p y).mp h).2)
    · refine Spec.realize_prefix2_of _ _ fun a x y h hxy => ?_
      rw [o_fact] at h ⊢
      exact h
    · refine Spec.realize_prefix3_of _ _ fun a b x y h hxy => ?_
      rw [o_factArity] at h ⊢
      refine ⟨h.1, h.2.1, ?_⟩
      rcases h.2.2 with h' | ⟨h', -⟩
      · exact absurd hxy (not_lt_p0 h')
      · exact Or.inl (tag_of_lt_p1 h' hxy)
    · exact Spec.realize_prefix2_of _ _ fun a x y h _ => absurd h (o_tupLen p a y)
    · refine Spec.realize_supp21_of _ _ fun a b h => ?_
      rw [o_fact] at h
      rw [o_ex]
      exact h
    · refine Spec.realize_supp32_of _ _ fun a b c h => ?_
      rw [o_factName] at h
      rw [o_fact]
      exact ⟨h.1, h.2.1⟩
    · refine Spec.realize_supp32_of _ _ fun a b c h => ?_
      rw [o_factArity] at h
      rw [o_fact]
      exact ⟨h.1, h.2.1⟩
    · refine Spec.realize_supp43_of _ _ fun a b c d h => ?_
      rw [o_factArg] at h
      rw [o_factArity]
      refine ⟨h.1, h.2.1, ?_⟩
      rcases h.2.2 with ⟨h1, -⟩ | ⟨h1, h2, h3, -⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, h2, h3⟩
    · exact Spec.realize_supp21_of _ _ fun a b h => absurd h (o_tupLen p a b)
    · exact Spec.realize_supp32_of _ _ fun a b c h => absurd h (o_tupBit p a b c)
    · exact Spec.realize_distinctFacts_of p fun e f g hf hg hs => distinct_facts hf hs
    · refine Spec.realize_distinctExamples_of p fun e e' he he' _ => ?_
      exact (eq_e0 ((o_ex p e).mp he).2).trans (eq_e0 ((o_ex p e').mp he').2).symm
  exact Spec.realize_inf_of (Spec.realize_inf_of (Spec.realize_inf_of (Spec.realize_inf_of
    hlin (hq true)) (hq false)) (hex true)) (hex false)

end Out

end Hard
