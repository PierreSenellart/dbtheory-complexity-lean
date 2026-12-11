import Proof.Basic

/-!
# The hardness gadget, semantically

For a graph `(V, adj)` and an injective naming `xn` of its vertices by even numbers `≥ 4`, the
query

  `q() :- P(x) ∧ Body(x, y) ∧ ¬P(y)`

where `Body(u, w)` consists of `A(u, x_v)`, `D(x_v, w)` for every vertex `v`, `E(x_u, x_v)` for
every edge, and `A(u, cᵢ)`, `D(cᵢ, w)`, `E(cᵢ, cⱼ)` (`i ≠ j`) for three constants, has a single
positive atom unifiable with its negated atom, and is in `CQ¹¬_HT` iff the graph is
3-colorable: the only unfolding forces each `x_v` onto a constant `cᵢ`, the edges onto
`E(cᵢ, cⱼ)` with `i ≠ j`. (This instantiates the paper's NP-hardness argument for `k = 1`:
one-boundedness of a linear tgd.)
-/

namespace Problem

namespace Hard

/-- The kinds of body atoms. -/
inductive BA (V : Type) where
  | A (v : V)
  | D (v : V)
  | E (u v : V)
  | Ac (i : Fin 3)
  | Dc (i : Fin 3)
  | Ec (i j : Fin 3)
  deriving DecidableEq

variable {V : Type}

/-- The constant `cᵢ`. -/
def cT (i : Fin 3) : Term := .const i

/-- The ground constant `cᵢ`. -/
def cG (i : Fin 3) : GroundTerm := .const i

/-- A body atom, for the distinguished terms `ux`, `uy` and the vertex terms `xf`. -/
def inst (ux uy : Term) (xf : V → Term) : BA V → Atom
  | .A v => ⟨1, [ux, xf v]⟩
  | .D v => ⟨2, [xf v, uy]⟩
  | .E u v => ⟨3, [xf u, xf v]⟩
  | .Ac i => ⟨1, [ux, cT i]⟩
  | .Dc i => ⟨2, [cT i, uy]⟩
  | .Ec i j => ⟨3, [cT i, cT j]⟩

/-- A ground body atom. -/
def ginst (ux uy : GroundTerm) (xf : V → GroundTerm) : BA V → GroundAtom
  | .A v => ⟨1, [ux, xf v]⟩
  | .D v => ⟨2, [xf v, uy]⟩
  | .E u v => ⟨3, [xf u, xf v]⟩
  | .Ac i => ⟨1, [ux, cG i]⟩
  | .Dc i => ⟨2, [cG i, uy]⟩
  | .Ec i j => ⟨3, [cG i, cG j]⟩

theorem inst_ground (ux uy : Term) (xf : V → Term) (σ : ℕ → GroundTerm) (b : BA V) :
    (inst ux uy xf b).ground σ = ginst (ux.ground σ) (uy.ground σ) (fun v => (xf v).ground σ) b := by
  cases b <;> rfl

theorem inst_pred_ne_zero (ux uy : Term) (xf : V → Term) (b : BA V) : (inst ux uy xf b).pred ≠ 0 := by
  cases b <;> simp [inst]

variable (adj : V → V → Prop)

/-- The body atoms present: edges of the graph, distinct pairs of constants. -/
def ok : BA V → Prop
  | .E u v => adj u v
  | .Ec i j => i ≠ j
  | _ => True

variable [Fintype V]

noncomputable instance : Fintype (BA V) := by
  classical
  exact Fintype.ofSurjective
    (fun x : (V ⊕ V ⊕ (V × V)) ⊕ (Fin 3 ⊕ Fin 3 ⊕ (Fin 3 × Fin 3)) => match x with
      | .inl (.inl v) => BA.A v
      | .inl (.inr (.inl v)) => BA.D v
      | .inl (.inr (.inr (u, v))) => BA.E u v
      | .inr (.inl i) => BA.Ac i
      | .inr (.inr (.inl i)) => BA.Dc i
      | .inr (.inr (.inr (i, j))) => BA.Ec i j)
    (by
      intro b
      cases b with
      | A v => exact ⟨.inl (.inl v), rfl⟩
      | D v => exact ⟨.inl (.inr (.inl v)), rfl⟩
      | E u v => exact ⟨.inl (.inr (.inr (u, v))), rfl⟩
      | Ac i => exact ⟨.inr (.inl i), rfl⟩
      | Dc i => exact ⟨.inr (.inr (.inl i)), rfl⟩
      | Ec i j => exact ⟨.inr (.inr (.inr (i, j))), rfl⟩)

/-- The body. -/
noncomputable def body (ux uy : Term) (xf : V → Term) : Finset Atom := by
  classical
  exact (Finset.univ.filter (ok adj)).image (inst ux uy xf)

theorem mem_body {ux uy : Term} {xf : V → Term} {a : Atom} :
    a ∈ body adj ux uy xf ↔ ∃ b, ok adj b ∧ inst ux uy xf b = a := by
  classical
  simp [body]

/-- The atom `P(t)`. -/
def P1 (t : Term) : Atom := ⟨0, [t]⟩

variable (xn : V → ℕ)

/-- The vertex variables. -/
def xv (v : V) : Term := .var (xn v)

/-- The query of the gadget. -/
noncomputable def query : Query :=
  ⟨insert (P1 (.var 0)) (body adj (.var 0) (.var 1) (xv xn)), {P1 (.var 1)}⟩

/-- The vertex variables of the copy. -/
def xv' (v : V) : Term := .var (xn v + 1)

/-- The unfolding of the gadget, with its head negated. -/
noncomputable def unfolded : Query :=
  ⟨insert (P1 (.var 3)) (body adj (.var 3) (.var 0) (xv' xn) ∪ body adj (.var 0) (.var 1) (xv xn)),
    {P1 (.var 1)}⟩

variable {adj xn}

theorem dc_mem (ux uy : Term) (xf : V → Term) (i : Fin 3) :
    (⟨2, [cT i, uy]⟩ : Atom) ∈ body adj ux uy xf :=
  (mem_body adj).mpr ⟨.Dc i, trivial, rfl⟩

theorem query_inCQ1 : (query adj xn).InCQ1 := by
  refine ⟨?_, by simp [query]⟩
  intro b hb v hv
  simp only [query, Finset.mem_singleton] at hb
  subst hb
  simp only [P1, List.mem_singleton, Term.var.injEq] at hv
  subst hv
  exact ⟨_, Finset.mem_insert_of_mem (dc_mem _ _ _ 0), by simp⟩

theorem unfolded_inCQ1 : (unfolded adj xn).InCQ1 := by
  refine ⟨?_, by simp [unfolded]⟩
  intro b hb v hv
  simp only [unfolded, Finset.mem_singleton] at hb
  subst hb
  simp only [P1, List.mem_singleton, Term.var.injEq] at hv
  subst hv
  exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_union_right _ (dc_mem _ _ _ 0)), by simp⟩

theorem query_numUnifiable : (query adj xn).numUnifiable ≤ 1 := by
  unfold Query.numUnifiable
  have : {a | a ∈ (query adj xn).pos ∧ ∃ b ∈ (query adj xn).neg, CanUnify a b} ⊆
      {P1 (.var 0)} := by
    rintro a ⟨ha, b, hb, σ, τ, he⟩
    simp only [query, Finset.mem_singleton] at hb
    subst hb
    simp only [query, Finset.mem_insert] at ha
    rcases ha with rfl | ha
    · rfl
    · obtain ⟨b, -, rfl⟩ := (mem_body adj).mp ha
      have := congrArg Atom.pred he
      simp [Atom.subst, P1] at this
      exact absurd this (inst_pred_ne_zero _ _ _ b)
  calc _ ≤ ({P1 (.var 0)} : Set Atom).ncard := Set.ncard_le_ncard this (Set.toFinite _)
    _ = 1 := Set.ncard_singleton _

/-- A 3-coloring makes the gadget closed after one chase step. -/
theorem closed1_of_coloring (hxn : Function.Injective xn) (h4 : ∀ v, 4 ≤ xn v)
    {col : V → Fin 3} (hcol : ∀ u v, adj u v → col u ≠ col v) :
    Closed1 (query adj xn) (P1 (.var 1)) := by
  classical
  intro F τ hτ
  have hbodyF : ∀ b, ok adj b → (inst (.var 0) (.var 1) (xv xn) b).ground τ ∈ F := by
    intro b hb
    rcases hτ _ (Finset.mem_insert_of_mem ((mem_body adj).mpr ⟨b, hb, rfl⟩)) with h | ⟨σ, -, he⟩
    · exact h
    · have := congrArg GroundAtom.pred he
      simp [P1, Atom.ground] at this
      exact absurd this.symm (inst_pred_ne_zero _ _ _ b)
  rcases hτ _ (Finset.mem_insert_self _ _) with hP | ⟨σ, hσ, he⟩
  · right
    refine ⟨τ, fun a ha => ?_, rfl⟩
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hP
    · obtain ⟨b, hb, rfl⟩ := (mem_body adj).mp ha
      exact hbodyF b hb
  · right
    have hσb : ∀ b, ok adj b → (inst (.var 0) (.var 1) (xv xn) b).ground σ ∈ F :=
      fun b hb => hσ _ (Finset.mem_insert_of_mem ((mem_body adj).mpr ⟨b, hb, rfl⟩))
    let ρ : ℕ → GroundTerm := fun v =>
      if v = 0 then σ 0 else if v = 1 then τ 1 else
        if h : ∃ w, xn w = v then .const (col (Classical.choose h)) else .const 0
    have hρx : ∀ w, ρ (xn w) = cG (col w) := by
      intro w
      have h0 : xn w ≠ 0 := by have := h4 w; omega
      have h1 : xn w ≠ 1 := by have := h4 w; omega
      have h : ∃ w', xn w' = xn w := ⟨w, rfl⟩
      simp only [ρ, h0, h1, if_false, dif_pos h]
      rw [hxn (Classical.choose_spec h)]
      rfl
    refine ⟨ρ, fun a ha => ?_, ?_⟩
    · rcases Finset.mem_insert.mp ha with rfl | ha
      · have := hσ _ (Finset.mem_insert_self _ _)
        simpa [P1, Atom.ground, Term.ground, ρ] using this
      · obtain ⟨b, hb, rfl⟩ := (mem_body adj).mp ha
        rw [inst_ground]
        cases b with
        | A v =>
          have := hσb (.Ac (col v)) trivial
          rw [inst_ground] at this
          simpa [ginst, xv, Term.ground, hρx, ρ, cT, cG] using this
        | D v =>
          have := hbodyF (.Dc (col v)) trivial
          rw [inst_ground] at this
          simpa [ginst, xv, Term.ground, hρx, ρ, cT, cG] using this
        | E u v =>
          have := hbodyF (.Ec (col u) (col v)) (hcol u v hb)
          rw [inst_ground] at this
          simpa [ginst, xv, Term.ground, hρx, ρ, cT, cG] using this
        | Ac i =>
          have := hσb (.Ac i) trivial
          rw [inst_ground] at this
          simpa [ginst, xv, Term.ground, hρx, ρ, cT, cG] using this
        | Dc i =>
          have := hbodyF (.Dc i) trivial
          rw [inst_ground] at this
          simpa [ginst, xv, Term.ground, hρx, ρ, cT, cG] using this
        | Ec i j =>
          have := hbodyF (.Ec i j) hb
          rw [inst_ground] at this
          simpa [ginst, xv, Term.ground, hρx, ρ, cT, cG] using this
    · simp [P1, Atom.ground, Term.ground, ρ]

/-- Membership of a body atom of the unfolding, read off its arguments. -/
theorem mem_unfolded_pos {a : Atom} :
    a ∈ (unfolded adj xn).pos ↔ a = P1 (.var 3) ∨
      (∃ b, ok adj b ∧ inst (.var 3) (.var 0) (xv' xn) b = a) ∨
      (∃ b, ok adj b ∧ inst (.var 0) (.var 1) (xv xn) b = a) := by
  simp only [unfolded, Finset.mem_insert, Finset.mem_union, mem_body]

theorem coloring_of_HT (hxn : Function.Injective xn) (h4 : ∀ v, 4 ≤ xn v)
    (hev : ∀ v, xn v % 2 = 0) (h : (query adj xn).InCQ1HT) :
    ∃ col : V → Fin 3, ∀ u v, adj u v → col u ≠ col v := by
  classical
  rw [inCQ1HT_iff] at h
  have hcont : Contained (unfolded adj xn) (query adj xn) := by
    rintro D ⟨σ₁, hp, hn⟩
    by_contra hnot
    have hclosed : ∀ σ : ℕ → GroundTerm, (∀ a ∈ (query adj xn).pos, a.ground σ ∈ D) →
        (P1 (.var 1)).ground σ ∈ D := by
      intro σ hσ
      by_contra hc
      exact hnot ⟨σ, hσ, by simpa [query] using hc⟩
    have hb1 : ∀ b, ok adj b → (inst (.var 3) (.var 0) (xv' xn) b).ground σ₁ ∈ D :=
      fun b hb => hp _ ((mem_unfolded_pos).mpr (Or.inr (Or.inl ⟨b, hb, rfl⟩)))
    have hb2 : ∀ b, ok adj b → (inst (.var 0) (.var 1) (xv xn) b).ground σ₁ ∈ D :=
      fun b hb => hp _ ((mem_unfolded_pos).mpr (Or.inr (Or.inr ⟨b, hb, rfl⟩)))
    let τ1 : ℕ → GroundTerm := fun v =>
      if v = 0 then σ₁ 3 else if v = 1 then σ₁ 0 else
        if h : ∃ w, xn w = v then σ₁ (xn (Classical.choose h) + 1) else σ₁ 0
    have hτx : ∀ w, τ1 (xn w) = σ₁ (xn w + 1) := by
      intro w
      have h0 : xn w ≠ 0 := by have := h4 w; omega
      have h1 : xn w ≠ 1 := by have := h4 w; omega
      have h : ∃ w', xn w' = xn w := ⟨w, rfl⟩
      simp only [τ1, h0, h1, if_false, dif_pos h]
      rw [hxn (Classical.choose_spec h)]
    have step1 := hclosed τ1 fun a ha => by
      rcases Finset.mem_insert.mp ha with rfl | ha
      · have := hp _ ((mem_unfolded_pos).mpr (Or.inl rfl))
        simpa [P1, Atom.ground, Term.ground, τ1] using this
      · obtain ⟨b, hb, rfl⟩ := (mem_body adj).mp ha
        have := hb1 b hb
        rw [inst_ground] at this ⊢
        have e1 : (Term.var 0).ground τ1 = (Term.var 3).ground σ₁ := by simp [Term.ground, τ1]
        have e2 : (Term.var 1).ground τ1 = (Term.var 0).ground σ₁ := by simp [Term.ground, τ1]
        have e3 : (fun v => (xv xn v).ground τ1) = (fun v => (xv' xn v).ground σ₁) := by
          funext v; simp [xv, xv', Term.ground, hτx]
        rw [e1, e2, e3]; exact this
    have step2 := hclosed σ₁ fun a ha => by
      rcases Finset.mem_insert.mp ha with rfl | ha
      · simpa [P1, Atom.ground, Term.ground, τ1] using step1
      · obtain ⟨b, hb, rfl⟩ := (mem_body adj).mp ha
        exact hb2 b hb
    exact hn _ (by simp [unfolded]) step2
  rcases h.2 _ unfolded_inCQ1 hcont with hc | ⟨σ, hσp, hσn⟩
  · exfalso
    obtain ⟨a, ha, han⟩ := hc
    simp only [unfolded, Finset.mem_singleton] at han
    subst han
    rcases (mem_unfolded_pos).mp ha with h | ⟨b, -, hb⟩ | ⟨b, -, hb⟩
    · simp [P1] at h
    · have := congrArg Atom.pred hb; exact inst_pred_ne_zero _ _ _ b (by simpa [P1] using this)
    · have := congrArg Atom.pred hb; exact inst_pred_ne_zero _ _ _ b (by simpa [P1] using this)
  · -- read the coloring off the homomorphism
    have hσ0 : σ 0 = .var 3 := by
      rcases (mem_unfolded_pos).mp (hσp _ (Finset.mem_insert_self _ _)) with h | ⟨b, -, hb⟩ |
        ⟨b, -, hb⟩
      · simpa [P1, Atom.subst, Term.subst] using h
      · have := congrArg Atom.pred hb
        exact absurd (by simpa [P1, Atom.subst] using this) (inst_pred_ne_zero _ _ _ b)
      · have := congrArg Atom.pred hb
        exact absurd (by simpa [P1, Atom.subst] using this) (inst_pred_ne_zero _ _ _ b)
    have hσ1 : σ 1 = .var 1 := by
      have := hσn _ (Finset.mem_singleton_self _)
      simpa [unfolded, P1, Atom.subst, Term.subst] using this
    have hbody : ∀ b, ok adj b →
        (inst (.var 0) (.var 1) (xv xn) b).subst σ ∈ (unfolded adj xn).pos :=
      fun b hb => hσp _ (Finset.mem_insert_of_mem ((mem_body adj).mpr ⟨b, hb, rfl⟩))
    have hcolex : ∀ v, ∃ i : Fin 3, σ (xn v) = cT i := by
      intro v
      have hA := (mem_unfolded_pos).mp (hbody (.A v) trivial)
      have hD := (mem_unfolded_pos).mp (hbody (.D v) trivial)
      simp only [inst, Atom.subst, xv, Term.subst, hσ0, hσ1, List.map_cons, List.map_nil,
        P1] at hA hD
      rcases hD with h | ⟨b, -, hb⟩ | ⟨b, -, hb⟩
      · simp at h
      · cases b <;> simp [inst, xv', cT] at hb
      · cases b with
        | D w =>
          simp only [inst, xv, Atom.mk.injEq, List.cons.injEq, and_true, true_and] at hb
          rcases hA with h | ⟨b', -, hb'⟩ | ⟨b', -, hb'⟩
          · simp at h
          · cases b' with
            | A w' =>
              simp only [inst, xv', Atom.mk.injEq, List.cons.injEq, and_true, true_and] at hb'
              rw [← hb] at hb'
              simp only [Term.var.injEq] at hb'
              have h1 := hev w; have h2 := hev w'; omega
            | Ac i => exact ⟨i, by simpa [inst] using hb'.symm⟩
            | _ => simp [inst] at hb'
          · cases b' <;> simp [inst, xv, cT] at hb'
        | Dc i => exact ⟨i, by simpa [inst] using hb.symm⟩
        | _ => simp [inst] at hb
    choose col hcol using hcolex
    refine ⟨col, fun u v huv => ?_⟩
    have hE := (mem_unfolded_pos).mp (hbody (.E u v) huv)
    simp only [inst, Atom.subst, xv, Term.subst, hcol, List.map_cons, List.map_nil, P1] at hE
    rcases hE with h | ⟨b, hb, he⟩ | ⟨b, hb, he⟩
    · simp at h
    · cases b with
      | Ec i j =>
        simp only [inst, cT, Atom.mk.injEq, List.cons.injEq, Term.const.injEq, and_true,
          true_and] at he
        intro hc; apply hb; apply Fin.ext; rw [he.1, he.2, hc]
      | _ => simp [inst, xv', cT] at he
    · cases b with
      | Ec i j =>
        simp only [inst, cT, Atom.mk.injEq, List.cons.injEq, Term.const.injEq, and_true,
          true_and] at he
        intro hc; apply hb; apply Fin.ext; rw [he.1, he.2, hc]
      | _ => simp [inst, xv, cT] at he

/-- **The gadget is correct**: it is a yes-instance for `k = 1` iff the graph is
3-colorable. -/
theorem isYes_iff (hxn : Function.Injective xn) (h4 : ∀ v, 4 ≤ xn v)
    (hev : ∀ v, xn v % 2 = 0) :
    IsYes 1 (query adj xn) ↔ ∃ col : V → Fin 3, ∀ u v, adj u v → col u ≠ col v := by
  constructor
  · rintro ⟨-, -, h⟩
    exact coloring_of_HT hxn h4 hev h
  · rintro ⟨col, hcol⟩
    refine ⟨query_inCQ1, query_numUnifiable, inCQ1HT_of_closed1 query_inCQ1 rfl
      (closed1_of_coloring hxn h4 hcol)⟩

end Hard

end Problem
