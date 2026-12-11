import Proof.Interp
import Proof.Comb

/-!
# Correctness of the hardness interpretation

On the interpreted structure, a valid repair `S` is described by the set `U₁` of vertices
whose `R`-fact it adds and the set `U₂` of arcs whose `T`-fact it adds; the satisfying
assignments of `Q` over `S` are exactly the tuples `w ∈ Γ` with `w(A) ∈ U₁`, `w(B) ∈ U₂`
and `w(A) ∈ w(B)` (the paper's "every satisfying assignment corresponds to a tuple
`w ∈ Γ`, uniquely determined by its `A` and `B` values").
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace ProofHard

open FirstOrder Language Structure Spec ProofComb
open DescriptiveComplexity (minF realize_minF MGAdj MGMarked FOInterpretation)
open scoped Classical

variable {q : Problem.Param} (W : Wit q)
variable {V : Type} [Language.markedGraph.Structure V] [LinearOrder V]

omit [Language.markedGraph.Structure V] [LinearOrder V] in
theorem fin2_eta (f : Fin 2 → V) : f = ![f 0, f 1] := by
  funext j
  fin_cases j <;> rfl

theorem dom_r (c : Bool) (f : Fin 2 → V) : Dom W W.r c f ↔ c = false ∧ f 0 = f 1 := by
  have h1 : HA W W.r := W.har
  have h2 : ¬HB W W.r := W.hbr
  unfold Dom
  cases c <;> simp [h1, h2]

theorem dom_t (c : Bool) (f : Fin 2 → V) : Dom W W.t c f ↔ c = false ∧ Arc f := by
  have h1 : ¬HA W W.t := W.hat
  have h2 : HB W W.t := W.hbt
  unfold Dom
  cases c <;> simp [h1, h2]

theorem dom_s (c : Bool) (f : Fin 2 → V) : Dom W W.s c f ↔ Arc f := by
  have h1 : HA W W.s := W.has
  have h2 : HB W W.s := W.hbs
  unfold Dom
  simp [h1, h2]

theorem isFct_iff (t : Tg q) (f : Fin 2 → V) :
    IsFct (q := q) (A := (interp W).Map V) (t, f) ↔ ∃ i c, t = .fct i c ∧ Dom W i c f := by
  unfold IsFct
  rw [inD_iff, inDr_iff]
  constructor
  · rintro (⟨i, c, h, -, hd⟩ | ⟨i, c, h, -, hd⟩) <;> exact ⟨i, c, h, hd⟩
  · rintro ⟨i, c, h, hd⟩
    by_cases hr : IsRep W i
    · exact Or.inr ⟨i, c, h, hr, hd⟩
    · exact Or.inl ⟨i, c, h, hr, hd⟩

/-- The `R`-fact of the vertex `u`. -/
def rF (u : V) : (interp W).Map V := (Tg.fct W.r false, ![u, u])
/-- The `T`-fact of the arc `p`. -/
def tF (p : V × V) : (interp W).Map V := (Tg.fct W.t false, ![p.1, p.2])
/-- The value element of the vertex `u`. -/
def vE (u : V) : (interp W).Map V := (Tg.vtx, ![u, u])
/-- The value element of the arc `p`. -/
def eE (p : V × V) : (interp W).Map V := (Tg.edg, ![p.1, p.2])
/-- The value element of the constant `m`. -/
def cE (m : V) : (interp W).Map V := (Tg.cst, ![m, m])

/-- The assignment of `Γ` with `A ↦ x.1`, `B ↦ x.2`, and the constant `m` elsewhere. -/
def canon (m : V) (x : V × (V × V)) : Var q → (interp W).Map V :=
  fun y => if y = W.a then vE W x.1 else if y = W.b then eE W x.2 else cE W m

theorem canon_a (m : V) (x : V × (V × V)) : canon W m x W.a = vE W x.1 := by
  simp [canon]

theorem canon_b (m : V) (x : V × (V × V)) : canon W m x W.b = eE W x.2 := by
  simp [canon, (Wit.a_ne_b W).symm]

theorem canon_o (m : V) (x : V × (V × V)) {y : Var q} (ha : y ≠ W.a) (hb : y ≠ W.b) :
    canon W m x y = cE W m := by
  simp [canon, ha, hb]

theorem canon_injective (m : V) : Function.Injective (canon W m) := by
  intro x x' h
  have ha := congrFun h W.a
  have hb := congrFun h W.b
  rw [canon_a, canon_a] at ha
  rw [canon_b, canon_b] at hb
  have h1 := congrFun (Prod.mk.inj ha).2 0
  have h2 := congrFun (Prod.mk.inj hb).2 0
  have h3 := congrFun (Prod.mk.inj hb).2 1
  simp at h1 h2 h3
  ext <;> assumption

variable (S : Set ((interp W).Map V))

/-- The vertices whose `R`-fact is in `S`. -/
def U1 [Fintype V] : Finset V := Finset.univ.filter fun u => rF W u ∈ S
/-- The arcs whose `T`-fact is in `S`. -/
def U2 [Fintype V] : Finset (V × V) := Finset.univ.filter fun p => tF W p ∈ S


theorem argS_a (c : Bool) (f : Fin 2 → V) (t' : Tg q) (f' : Fin 2 → V) :
    ArgS W W.a c f t' f' ↔ t' = .vtx ∧ f' 0 = f (rl c) ∧ f' 1 = f (rl c) := by
  simp [ArgS]

theorem argS_b (c : Bool) (f : Fin 2 → V) (t' : Tg q) (f' : Fin 2 → V) :
    ArgS W W.b c f t' f' ↔ t' = .edg ∧ f' 0 = f 0 ∧ f' 1 = f 1 := by
  simp [ArgS, (Wit.a_ne_b W).symm]

theorem argS_o {y : Var q} (ha : y ≠ W.a) (hb : y ≠ W.b) (c : Bool) (f : Fin 2 → V) (t' : Tg q)
    (f' : Fin 2 → V) : ArgS W y c f t' f' ↔ t' = .cst ∧ IsMin (f' 0) ∧ IsMin (f' 1) := by
  simp [ArgS, ha, hb]

variable {W S}

theorem sat_get (hSF : ∀ x ∈ S, IsFct (q := q) x) {w : Var q → (interp W).Map V}
    (hw : Satisfies q S w) (i : q.1.Atom) :
    ∃ c f, ((Tg.fct i c, f) : (interp W).Map V) ∈ S ∧ Dom W i c f ∧
      ∀ y : Var q, y.1 ∈ q.1.atomVars i → ArgS W y c f (w y).1 (w y).2 := by
  obtain ⟨⟨t, f⟩, hx, hl, ha⟩ := hw i
  obtain ⟨c, rfl⟩ := (lab_iff W i t f).mp hl
  obtain ⟨i', c', he, hd⟩ := (isFct_iff W _ f).mp (hSF _ hx)
  cases he
  refine ⟨c, f, hx, hd, fun y hy => ?_⟩
  obtain ⟨i'', c'', he, hA⟩ := (arg_iff W y _ f (w y).1 (w y).2).mp (ha y hy)
  cases he
  exact hA

theorem isMin_eq {m m' : V} (hm : IsMin m) (hm' : IsMin m') : m' = m :=
  le_antisymm (hm' m) (hm m')

theorem sat_imp [Fintype V] (hSF : ∀ x ∈ S, IsFct (q := q) x) {m : V} (hm : IsMin m)
    {w : Var q → (interp W).Map V} (hw : Satisfies q S w) :
    ∃ x ∈ NSet (U1 W S) (U2 W S), w = canon W m x := by
  obtain ⟨c1, f1, h1S, h1d, h1a⟩ := sat_get hSF hw W.r
  obtain ⟨c2, f2, h2S, h2d, h2a⟩ := sat_get hSF hw W.t
  obtain ⟨c3, f3, -, h3d, h3a⟩ := sat_get hSF hw W.s
  rw [dom_r] at h1d
  obtain ⟨rfl, h1e⟩ := h1d
  rw [dom_t] at h2d
  obtain ⟨rfl, -⟩ := h2d
  have ha1 := (argS_a W _ _ _ _).mp (h1a W.a W.har)
  have hb2 := (argS_b W _ _ _ _).mp (h2a W.b W.hbt)
  have ha3 := (argS_a W _ _ _ _).mp (h3a W.a W.has)
  have hb3 := (argS_b W _ _ _ _).mp (h3a W.b W.hbs)
  simp only [rl] at ha1
  simp only [Bool.false_eq_true, ite_false] at ha1
  refine ⟨(f1 0, (f2 0, f2 1)), ?_, ?_⟩
  · simp only [NSet, U1, U2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have : rF W (f1 0) = ((Tg.fct W.r false, f1) : (interp W).Map V) := by
        simp only [rF]
        rw [fin2_eta f1, ← h1e]
        rfl
      rw [this]
      exact h1S
    · have : tF W (f2 0, f2 1) = ((Tg.fct W.t false, f2) : (interp W).Map V) := by
        simp only [tF]
        rw [← fin2_eta f2]
      rw [this]
      exact h2S
    · have hu : f1 0 = f3 (rl c3) := ha1.2.1.symm.trans ha3.2.1
      have h30 : f3 0 = f2 0 := hb3.2.1.symm.trans hb2.2.1
      have h31 : f3 1 = f2 1 := hb3.2.2.symm.trans hb2.2.2
      cases c3
      · left
        simp only [rl, Bool.false_eq_true, ite_false] at hu
        exact hu.trans h30
      · right
        simp only [rl, ite_true] at hu
        exact hu.trans h31
  · funext y
    by_cases hya : y = W.a
    · subst hya
      rw [canon_a]
      refine Prod.ext ha1.1 ?_
      rw [fin2_eta (w W.a).2, ha1.2.1, ha1.2.2]
      rfl
    by_cases hyb : y = W.b
    · subst hyb
      rw [canon_b]
      refine Prod.ext hb2.1 ?_
      rw [fin2_eta (w W.b).2, hb2.2.1, hb2.2.2]
      rfl
    rw [canon_o W m _ hya hyb]
    obtain ⟨i, hi⟩ := mem_vars.mp y.2
    obtain ⟨c, f, -, -, ha⟩ := sat_get hSF hw i
    obtain ⟨h1, h2, h3⟩ := (argS_o W hya hyb _ _ _ _).mp (ha y hi)
    refine Prod.ext h1 ?_
    rw [fin2_eta (w y).2, isMin_eq hm h2, isMin_eq hm h3]
    rfl

theorem args_ok {m : V} (hm : IsMin m) {u : V} {p : V × V} {i : q.1.Atom} {c : Bool}
    {f : Fin 2 → V} (hfa : HA W i → f (rl c) = u) (hfb : HB W i → f 0 = p.1 ∧ f 1 = p.2) :
    ∀ y : Var q, y.1 ∈ q.1.atomVars i →
      Arg (A := (interp W).Map V) y (Tg.fct i c, f) (canon W m (u, p) y) := by
  intro y hy
  refine (arg_iff W y _ f (canon W m (u, p) y).1 (canon W m (u, p) y).2).mpr ⟨i, c, rfl, ?_⟩
  by_cases hya : y = W.a
  · subst hya
    rw [canon_a, argS_a]
    have := hfa hy
    simp [vE, this]
  by_cases hyb : y = W.b
  · subst hyb
    rw [canon_b, argS_b]
    have := hfb hy
    simp [eE, this]
  rw [canon_o W m _ hya hyb, argS_o W hya hyb]
  simp [cE, hm]

theorem sat_of [Fintype V] (hDS : ∀ x, InD (q := q) x → x ∈ S)
    (hSF : ∀ x ∈ S, IsFct (q := q) x) {m : V} (hm : IsMin m)
    {x : V × (V × V)} (hx : x ∈ NSet (U1 W S) (U2 W S)) : Satisfies q S (canon W m x) := by
  obtain ⟨u, p⟩ := x
  simp only [NSet, U1, U2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    true_and] at hx
  obtain ⟨⟨hu, hp⟩, hup⟩ := hx
  have harc : Arc ![p.1, p.2] := by
    obtain ⟨i, c, he, hd⟩ := (isFct_iff W _ _).mp (hSF _ hp)
    cases he
    exact ((dom_t W _ _).mp hd).2
  have hmem : ∀ {i : q.1.Atom} {c : Bool} {f : Fin 2 → V}, Dom W i c f → i ≠ W.r → i ≠ W.t →
      ((Tg.fct i c, f) : (interp W).Map V) ∈ S := by
    intro i c f hd hr ht
    exact hDS _ ((inD_iff W _ _).mpr ⟨i, c, rfl, by simp [IsRep, hr, ht], hd⟩)
  intro i
  by_cases hA : HA W i <;> by_cases hB : HB W i
  · have hr : i ≠ W.r := fun h => W.hbr (h ▸ hB)
    have ht : i ≠ W.t := fun h => W.hat (h ▸ hA)
    refine ⟨(Tg.fct i (decide (u ≠ p.1)), ![p.1, p.2]), hmem (by simp [Dom, hA, hB, harc]) hr ht,
      (lab_iff W i _ _).mpr ⟨_, rfl⟩, args_ok hm (fun _ => ?_) (fun _ => by simp)⟩
    by_cases h : u = p.1
    · simp [h, rl]
    · have : u = p.2 := hup.resolve_left h
      simp only [rl, ne_eq, h, not_false_eq_true, decide_true, ite_true]
      exact this.symm
  · have ht : i ≠ W.t := fun h => W.hat (h ▸ hA)
    refine ⟨(Tg.fct i false, ![u, u]), ?_, (lab_iff W i _ _).mpr ⟨_, rfl⟩,
      args_ok hm (fun _ => by simp [rl]) (fun h => absurd h hB)⟩
    by_cases hr : i = W.r
    · subst hr
      exact hu
    · exact hmem (by simp [Dom, hA, hB]) hr ht
  · have hr : i ≠ W.r := fun h => W.hbr (h ▸ hB)
    refine ⟨(Tg.fct i false, ![p.1, p.2]), ?_, (lab_iff W i _ _).mpr ⟨_, rfl⟩,
      args_ok hm (fun h => absurd h hA) (fun _ => by simp)⟩
    by_cases ht : i = W.t
    · subst ht
      exact hp
    · exact hmem (by simp [Dom, hA, hB, harc]) hr ht
  · have hr : i ≠ W.r := fun h => hA (h ▸ W.har)
    have ht : i ≠ W.t := fun h => hB (h ▸ W.hbt)
    refine ⟨(Tg.fct i false, ![m, m]), hmem (by simp [Dom, hA, hB, hm]) hr ht,
      (lab_iff W i _ _).mpr ⟨_, rfl⟩,
      args_ok hm (fun h => absurd h hA) (fun h => absurd h hB)⟩

theorem card_eq_of_range {α β : Type} (P : β → Prop) (Φ : α → β)
    (hinj : Function.Injective Φ) (hr : ∀ y, P y ↔ ∃ x, Φ x = y) :
    Nat.card {y // P y} = Nat.card α := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (q := (· ∈ Set.range Φ))
    (fun y => (hr y).trans Set.mem_range.symm))]
  exact (Nat.card_congr (Equiv.ofInjective Φ hinj)).symm

variable (W) in
theorem rF_injective : Function.Injective (rF W (V := V)) := by
  intro u u' h
  have := congrFun (Prod.mk.inj h).2 0
  simpa using this

variable (W) in
theorem tF_injective : Function.Injective (tF W (V := V)) := by
  intro p p' h
  have h0 := congrFun (Prod.mk.inj h).2 0
  have h1 := congrFun (Prod.mk.inj h).2 1
  simp at h0 h1
  exact Prod.ext h0 h1

variable (W) in
theorem rF_ne_tF (u : V) (p : V × V) : rF W u ≠ tF W p := by
  intro h
  have := (Prod.mk.inj h).1
  simp only [Tg.fct.injEq, and_true] at this
  exact Wit.r_ne_t W this

variable (W) in
theorem not_inD_rF (u : V) : ¬InD (q := q) (rF W u) := by
  intro h
  obtain ⟨i, c, he, hr, -⟩ := (inD_iff W _ _).mp h
  simp only [Tg.fct.injEq] at he
  exact hr (Or.inl he.1.symm)

variable (W) in
theorem not_inD_tF (p : V × V) : ¬InD (q := q) (tF W p) := by
  intro h
  obtain ⟨i, c, he, hr, -⟩ := (inD_iff W _ _).mp h
  simp only [Tg.fct.injEq] at he
  exact hr (Or.inr he.1.symm)

theorem sat_card [Fintype V] (hDS : ∀ x, InD (q := q) x → x ∈ S)
    (hSF : ∀ x ∈ S, IsFct (q := q) x) {m : V} (hm : IsMin m) :
    Nat.card {w : Var q → (interp W).Map V // Satisfies q S w} =
      (NSet (U1 W S) (U2 W S)).card := by
  rw [card_eq_of_range _ (fun x : ↥(NSet (U1 W S) (U2 W S)) => canon W m x.1)
    (fun x x' h => Subtype.ext (canon_injective W m h))]
  · simp
  · intro w
    constructor
    · intro hw
      obtain ⟨x, hx, rfl⟩ := sat_imp hSF hm hw
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact sat_of hDS hSF hm hx

theorem cost_card [Fintype V] (hSF : ∀ x ∈ S, IsFct (q := q) x) :
    Nat.card ↥(S \ {x | InD (q := q) x}) = (U1 W S).card + (U2 W S).card := by
  have := card_eq_of_range (fun y => y ∈ S \ {x | InD (q := q) x})
    (fun z : ↥(U1 W S) ⊕ ↥(U2 W S) => Sum.elim (fun u => rF W u.1) (fun p => tF W p.1) z)
    ?_ ?_
  · rw [show Nat.card ↥(S \ {x | InD (q := q) x}) =
      Nat.card {y // y ∈ S \ {x | InD (q := q) x}} from rfl, this]
    simp
  · rintro (u | p) (u' | p') h
    · exact congrArg Sum.inl (Subtype.ext (rF_injective W h))
    · exact absurd h (rF_ne_tF W _ _)
    · exact absurd h.symm (rF_ne_tF W _ _)
    · exact congrArg Sum.inr (Subtype.ext (tF_injective W h))
  · intro y
    rw [Set.mem_sdiff]
    constructor
    · rintro ⟨hS, hD⟩
      obtain ⟨i, c, hy, hd⟩ := (isFct_iff W y.1 y.2).mp (hSF y hS)
      have hrep : IsRep W i := by
        by_contra h
        exact hD ((inD_iff W y.1 y.2).mpr ⟨i, c, hy, h, hd⟩)
      rcases hrep with rfl | rfl
      · obtain ⟨rfl, he⟩ := (dom_r W _ _).mp hd
        have hf : y = rF W (y.2 0) := by
          refine Prod.ext hy ?_
          simp only [rF]
          rw [fin2_eta y.2, ← he]
          rfl
        refine ⟨Sum.inl ⟨y.2 0, ?_⟩, hf.symm⟩
        simp only [U1, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hf]
        exact hS
      · obtain ⟨rfl, -⟩ := (dom_t W _ _).mp hd
        have hf : y = tF W (y.2 0, y.2 1) := by
          refine Prod.ext hy ?_
          simp only [tF]
          rw [← fin2_eta y.2]
        refine ⟨Sum.inr ⟨(y.2 0, y.2 1), ?_⟩, hf.symm⟩
        simp only [U2, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hf]
        exact hS
    · rintro ⟨u | p, he⟩
      · simp only [Sum.elim_inl] at he
        rw [← he]
        exact ⟨(Finset.mem_filter.mp u.2).2, not_inD_rF W _⟩
      · simp only [Sum.elim_inr] at he
        rw [← he]
        exact ⟨(Finset.mem_filter.mp p.2).2, not_inD_tF W _⟩

/-- The marked vertices. -/
def Kf (V : Type) [Language.markedGraph.Structure V] [Fintype V] : Finset V :=
  Finset.univ.filter fun v => MGMarked v

variable (W) in
theorem budget_card [Fintype V] :
    Nat.card {x : (interp W).Map V // Budget (q := q) x} = (Kf V).card * (Kf V).card := by
  refine (card_eq_of_range (β := (interp W).Map V) (fun x => Budget (q := q) x)
    (fun p : ↥(Kf V ×ˢ Kf V) => (Tg.bud, ![p.1.1, p.1.2])) ?_ ?_).trans ?_
  rotate_left 2
  · rw [Nat.card_eq_finsetCard, Finset.card_product]
  · rintro ⟨p, hp⟩ ⟨p', hp'⟩ h
    have h0 := congrFun (Prod.mk.inj h).2 0
    have h1 := congrFun (Prod.mk.inj h).2 1
    simp at h0 h1
    exact Subtype.ext (Prod.ext h0 h1)
  · intro y
    refine (budget_iff W y.1 y.2).trans ?_
    constructor
    · rintro ⟨hy, h0, h1⟩
      refine ⟨⟨(y.2 0, y.2 1), by simp [Kf, h0, h1]⟩, ?_⟩
      refine Prod.ext hy.symm ?_
      exact (fin2_eta y.2).symm
    · rintro ⟨⟨p, hp⟩, rfl⟩
      simp only [Kf, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simpa using hp

variable (W) in
theorem target_card [Fintype V] :
    Nat.card {x : (interp W).Map V // Target (q := q) x} =
      2 * ((Kf V).card * (Kf V).card - (Kf V).card) := by
  refine (card_eq_of_range (β := (interp W).Map V) (fun x => Target (q := q) x)
    (fun p : Bool × ↥(Kf V).offDiag => (Tg.tgt p.1, ![p.2.1.1, p.2.1.2])) ?_ ?_).trans ?_
  rotate_left 2
  · rw [Nat.card_prod, Nat.card_eq_finsetCard, Finset.offDiag_card]
    simp
  · rintro ⟨c, p, hp⟩ ⟨c', p', hp'⟩ h
    have ht := (Prod.mk.inj h).1
    have h0 := congrFun (Prod.mk.inj h).2 0
    have h1 := congrFun (Prod.mk.inj h).2 1
    simp at h0 h1 ht
    subst ht
    have : p = p' := Prod.ext h0 h1
    subst this
    rfl
  · intro y
    refine (target_iff W y.1 y.2).trans ?_
    constructor
    · rintro ⟨c, hy, h0, h1, hne⟩
      refine ⟨⟨c, ⟨(y.2 0, y.2 1), by simp [Kf, h0, h1, hne]⟩⟩, ?_⟩
      refine Prod.ext hy.symm ?_
      exact (fin2_eta y.2).symm
    · rintro ⟨⟨c, p, hp⟩, rfl⟩
      simp only [Kf, Finset.mem_offDiag, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨c, rfl, by simpa using hp⟩

theorem arc_iff (p : V × V) : Arc ![p.1, p.2] ↔ MGAdj p.1 p.2 ∧ p.1 ≠ p.2 := by
  simp [Arc]

variable (W) in
theorem holds_iff_bip [Fintype V] {m : V} (hm : IsMin m) :
    Holds q ((interp W).Map V) ↔ BipProb (fun x y : V => MGAdj x y) (Kf V).card := by
  constructor
  · rintro ⟨S, hDS, hSF, hcost, hval⟩
    refine ⟨U1 W S, U2 W S, fun p hp => ?_, ?_, ?_⟩
    · have hp' : tF W p ∈ S := (Finset.mem_filter.mp hp).2
      obtain ⟨i, c, he, hd⟩ := (isFct_iff W _ _).mp (hSF _ hp')
      cases he
      exact (arc_iff p).mp ((dom_t W _ _).mp hd).2
    · rw [cost_card hSF, budget_card] at hcost
      exact hcost
    · rw [target_card, sat_card hDS hSF hm] at hval
      exact hval
  · rintro ⟨V1, V2, harc, hc, hv⟩
    let S : Set ((interp W).Map V) :=
      {x | InD (q := q) x ∨ (∃ u ∈ V1, rF W u = x) ∨ (∃ p ∈ V2, tF W p = x)}
    have hU1 : U1 W S = V1 := by
      ext u
      simp only [U1, Finset.mem_filter, Finset.mem_univ, true_and, S, Set.mem_ofPred_eq]
      constructor
      · rintro (h | ⟨u', hu', he⟩ | ⟨p, -, he⟩)
        · exact absurd h (not_inD_rF W u)
        · rwa [← rF_injective W he]
        · exact absurd he.symm (rF_ne_tF W _ _)
      · intro hu
        exact Or.inr (Or.inl ⟨u, hu, rfl⟩)
    have hU2 : U2 W S = V2 := by
      ext p
      simp only [U2, Finset.mem_filter, Finset.mem_univ, true_and, S, Set.mem_ofPred_eq]
      constructor
      · rintro (h | ⟨u, -, he⟩ | ⟨p', hp', he⟩)
        · exact absurd h (not_inD_tF W p)
        · exact absurd he (rF_ne_tF W _ _)
        · rwa [← tF_injective W he]
      · intro hp
        exact Or.inr (Or.inr ⟨p, hp, rfl⟩)
    have hDS : ∀ x, InD (q := q) x → x ∈ S := fun x hx => Or.inl hx
    have hSF : ∀ x ∈ S, IsFct (q := q) x := by
      rintro x (h | ⟨u, -, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ((inDr_iff W _ _).mpr ⟨W.r, false, rfl, Or.inl rfl,
          (dom_r W _ _).mpr ⟨rfl, rfl⟩⟩)
      · exact Or.inr ((inDr_iff W _ _).mpr ⟨W.t, false, rfl, Or.inr rfl,
          (dom_t W _ _).mpr ⟨rfl, (arc_iff p).mpr (harc p hp)⟩⟩)
    refine ⟨S, hDS, hSF, ?_, ?_⟩
    · rw [cost_card hSF, budget_card, hU1, hU2]
      exact hc
    · rw [target_card, sat_card hDS hSF hm, hU1, hU2]
      exact hv

theorem clique_iff_bip [Fintype V] :
    DescriptiveComplexity.HasLargeClique V ↔ BipProb (fun x y : V => MGAdj x y) (Kf V).card := by
  rw [bipProb_iff _ _ (Finset.card_le_univ _)]
  have hK : {x : V | MGMarked x} = ↑(Kf V) := by
    ext x
    simp [Kf]
  unfold DescriptiveComplexity.HasLargeClique DescriptiveComplexity.CliqueOn
  rw [hK, Set.ncard_coe_finset]
  constructor
  · rintro ⟨-, S, hS, hcard⟩
    refine ⟨Finset.univ.filter S, fun x hx y hy hxy => hS x y (by simpa using hx)
      (by simpa using hy) hxy, ?_⟩
    have : {x | S x} = ↑(Finset.univ.filter S) := by
      ext x
      simp
    rw [this, Set.ncard_coe_finset] at hcard
    exact hcard
  · rintro ⟨C, hC, hk⟩
    refine ⟨inferInstance, fun x => x ∈ C, fun x y hx hy hxy => hC x hx y hy hxy, ?_⟩
    have : {x | x ∈ C} = (↑C : Set V) := rfl
    rw [this, Set.ncard_coe_finset]
    exact hk

variable (W) in
/-- The value of the variable `y` in the fact of role `c` and tuple `f`. -/
def argVal (m : V) (y : Var q) (c : Bool) (f : Fin 2 → V) : (interp W).Map V :=
  if y = W.a then (Tg.vtx, ![f (rl c), f (rl c)])
  else if y = W.b then (Tg.edg, f) else (Tg.cst, ![m, m])

theorem argVal_a (m : V) (c : Bool) (f : Fin 2 → V) :
    argVal W m W.a c f = (Tg.vtx, ![f (rl c), f (rl c)]) := by
  simp only [argVal]
  rfl

theorem argVal_b (m : V) (c : Bool) (f : Fin 2 → V) :
    argVal W m W.b c f = (Tg.edg, f) := by
  simp only [argVal, (Wit.a_ne_b W).symm]
  rfl

variable (W) in
theorem argS_argVal {m : V} (hm : IsMin m) (y : Var q) (c : Bool) (f : Fin 2 → V) :
    ArgS W y c f (argVal W m y c f).1 (argVal W m y c f).2 := by
  by_cases hya : y = W.a
  · subst hya
    rw [argS_a]
    simp [argVal]
  by_cases hyb : y = W.b
  · subst hyb
    rw [argS_b]
    simp [argVal, (Wit.a_ne_b W).symm]
  rw [argS_o W hya hyb]
  simp [argVal, hya, hyb, hm]

theorem argS_unique {y : Var q} {c : Bool} {f : Fin 2 → V} {t₁ t₂ : Tg q} {f₁ f₂ : Fin 2 → V}
    (h₁ : ArgS W y c f t₁ f₁) (h₂ : ArgS W y c f t₂ f₂) : t₁ = t₂ ∧ f₁ = f₂ := by
  by_cases hya : y = W.a
  · subst hya
    rw [argS_a] at h₁ h₂
    refine ⟨h₁.1.trans h₂.1.symm, ?_⟩
    rw [fin2_eta f₁, fin2_eta f₂, h₁.2.1, h₁.2.2, h₂.2.1, h₂.2.2]
  by_cases hyb : y = W.b
  · subst hyb
    rw [argS_b] at h₁ h₂
    refine ⟨h₁.1.trans h₂.1.symm, ?_⟩
    rw [fin2_eta f₁, fin2_eta f₂, h₁.2.1, h₁.2.2, h₂.2.1, h₂.2.2]
  rw [argS_o W hya hyb] at h₁ h₂
  refine ⟨h₁.1.trans h₂.1.symm, ?_⟩
  rw [fin2_eta f₁, fin2_eta f₂, isMin_eq h₁.2.1 h₂.2.1, isMin_eq h₁.2.2 h₂.2.2,
    isMin_eq h₁.2.1 h₁.2.2]

variable (W) in
/-- The image of the reduction is well-formed. -/
theorem wf_image [Finite V] [Nonempty V] : WF q ((interp W).Map V) := by
  obtain ⟨m, hm⟩ : ∃ m : V, ∀ a, m ≤ a := Finite.exists_min id
  have hm' : IsMin m := hm
  refine ⟨fun x hx => ?_, fun x _ i j ⟨h1, h2⟩ => ?_, fun x hx i hi y => ?_,
    fun x v v' hx i hi y ⟨h1, h2⟩ => ?_, fun x x' ⟨hx, hx'⟩ i ⟨hi, hi'⟩ hargs => ?_⟩
  · obtain ⟨i, c, hy, -⟩ := (isFct_iff W x.1 x.2).mp hx
    exact ⟨i, (lab_iff W i x.1 x.2).mpr ⟨c, hy⟩⟩
  · obtain ⟨c, hc⟩ := (lab_iff W i x.1 x.2).mp h1
    obtain ⟨c', hc'⟩ := (lab_iff W j.1 x.1 x.2).mp h2
    rw [hc] at hc'
    simp only [Tg.fct.injEq] at hc'
    exact j.2 hc'.1.symm
  · obtain ⟨c, hc⟩ := (lab_iff W i x.1 x.2).mp hi
    exact ⟨argVal W m y.1 c x.2, (arg_iff W y.1 x.1 x.2 _ _).mpr
      ⟨i, c, hc, argS_argVal W hm' y.1 c x.2⟩⟩
  · obtain ⟨i₁, c₁, he₁, ha₁⟩ := (arg_iff W y.1 x.1 x.2 v.1 v.2).mp h1
    obtain ⟨i₂, c₂, he₂, ha₂⟩ := (arg_iff W y.1 x.1 x.2 v'.1 v'.2).mp h2
    rw [he₁] at he₂
    simp only [Tg.fct.injEq] at he₂
    obtain ⟨-, rfl⟩ := he₂
    obtain ⟨h1, h2⟩ := argS_unique ha₁ ha₂
    exact Prod.ext h1 h2
  · obtain ⟨t, f⟩ := x
    obtain ⟨t', f'⟩ := x'
    obtain ⟨c, hc⟩ := (lab_iff W i t f).mp hi
    obtain ⟨c', hc'⟩ := (lab_iff W i t' f').mp hi'
    subst hc
    subst hc'
    obtain ⟨i₁, c₁, he₁, hd⟩ := (isFct_iff W _ f).mp hx
    obtain ⟨i₂, c₂, he₂, hd'⟩ := (isFct_iff W _ f').mp hx'
    simp only [Tg.fct.injEq] at he₁ he₂
    obtain ⟨h1, h2⟩ := he₁
    subst h1
    subst h2
    obtain ⟨h1, h2⟩ := he₂
    subst h1
    subst h2
    have key : ∀ y : Var q, y.1 ∈ q.1.atomVars i →
        ArgS W y c' f' (argVal W m y c f).1 (argVal W m y c f).2 := by
      intro y hy
      have h := hargs ⟨y, hy⟩ (argVal W m y c f) ((arg_iff W y _ f _ _).mpr
        ⟨i, c, rfl, argS_argVal W hm' y c f⟩)
      obtain ⟨i₃, c₃, he₃, ha₃⟩ := (arg_iff W y _ f' _ _).mp h
      simp only [Tg.fct.injEq] at he₃
      obtain ⟨-, rfl⟩ := he₃
      exact ha₃
    have hkb : W.b.1 ∈ q.1.atomVars i → f = f' := by
      intro hb
      have h0 := key W.b hb
      rw [argVal_b] at h0
      have h := (argS_b W _ _ _ _).mp h0
      rw [fin2_eta f, fin2_eta f', ← h.2.1, ← h.2.2]
    have hka : W.a.1 ∈ q.1.atomVars i → f (rl c) = f' (rl c') := by
      intro ha
      have h0 := key W.a ha
      rw [argVal_a] at h0
      have h := (argS_a W _ _ _ _).mp h0
      simpa using h.2.1
    have hcc : c = c' ∧ f = f' := by
      by_cases hA : HA W i <;> by_cases hB : HB W i
      · have hf := hkb hB
        unfold Dom at hd hd'
        simp only [hA, hB, and_self, ite_true] at hd hd'
        have h := hka hA
        rw [← hf] at h
        refine ⟨?_, hf⟩
        cases c <;> cases c'
        · rfl
        · exact absurd h hd.2
        · exact absurd h.symm hd.2
        · rfl
      · unfold Dom at hd hd'
        simp only [hA, hB, and_false, ite_false, ite_true] at hd hd'
        cases c <;> cases c' <;> simp at hd hd'
        have h := hka hA
        simp only [rl, Bool.false_eq_true, ite_false] at h
        refine ⟨rfl, ?_⟩
        rw [fin2_eta f, fin2_eta f', ← hd, ← hd', h]
      · unfold Dom at hd hd'
        simp only [hA, hB, ite_false, ite_true] at hd hd'
        cases c <;> cases c' <;> simp at hd hd'
        exact ⟨rfl, hkb hB⟩
      · unfold Dom at hd hd'
        simp only [hA, hB, ite_false] at hd hd'
        cases c <;> cases c' <;> simp at hd hd'
        refine ⟨rfl, ?_⟩
        rw [fin2_eta f, fin2_eta f', isMin_eq hm' hd.1, isMin_eq hm' hd.2,
          isMin_eq hm' hd'.1, isMin_eq hm' hd'.2]
    obtain ⟨rfl, rfl⟩ := hcc
    rfl

end ProofHard

end
