import Problem

/-!
# Semantics of linear datalog^○◇: entailment as reachability

For a fixed linear program `π` and a temporal database `D`, we define a graph on
pairs (state, timestamp) whose accepting paths are exactly the entailment
sequences of the paper (Theorem 4, proof sketch, sequence (12)), with all
temporal shifts split into unit steps (the paper's normalisation of IDB atoms to
`○^k C` with `|k| ≤ 1`, done here with auxiliary "pending" states).
-/

namespace Proof

open Problem

set_option autoImplicit false

/-! ## Normal form of operator sequences -/

/-- The four shapes of the set of timestamps an operator sequence reaches. -/
inductive Kd where
  | pt
  | aft
  | bef
  | all
  deriving DecidableEq, Repr

/-- `Kd` as `Fin 4`. -/
def Kd.toFin : Kd → Fin 4
  | .pt => 0
  | .aft => 1
  | .bef => 2
  | .all => 3

/-- `Fin 4` as `Kd`. -/
def Kd.ofFin : Fin 4 → Kd
  | 0 => .pt
  | 1 => .aft
  | 2 => .bef
  | 3 => .all

instance : Fintype Kd :=
  Fintype.ofEquiv (Fin 4) ⟨Kd.ofFin, Kd.toFin, by decide, by intro k; cases k <;> rfl⟩

/-- The normal form of a sequence of temporal operators: `(pt, n)` reaches
`{ℓ + n}`, `(aft, n)` reaches `{x > ℓ + n}`, `(bef, n)` reaches `{x < ℓ + n}`,
and `(all, _)` reaches every timestamp. -/
def nf : List TOp → Kd × ℤ
  | [] => (.pt, 0)
  | .next :: os => ((nf os).1, (nf os).2 + 1)
  | .prev :: os => ((nf os).1, (nf os).2 - 1)
  | .future :: os =>
    match nf os with
    | (.pt, n) => (.aft, n)
    | (.aft, n) => (.aft, n + 1)
    | (.bef, _) => (.all, 0)
    | (.all, _) => (.all, 0)
  | .past :: os =>
    match nf os with
    | (.pt, n) => (.bef, n)
    | (.bef, n) => (.bef, n - 1)
    | (.aft, _) => (.all, 0)
    | (.all, _) => (.all, 0)

/-- The timestamps reached from `ℓ` by a normal form (strict version). -/
def InS : Kd × ℤ → ℤ → ℤ → Prop
  | (.pt, n), ℓ, x => x = ℓ + n
  | (.aft, n), ℓ, x => ℓ + n < x
  | (.bef, n), ℓ, x => x < ℓ + n
  | (.all, _), _, _ => True

theorem inS_shift (p : Kd × ℤ) (c ℓ x : ℤ) : InS (p.1, p.2 + c) ℓ x ↔ InS p (c + ℓ) x := by
  rcases p with ⟨k, n⟩
  cases k <;> simp only [InS] <;> omega

theorem inS_shift' (p : Kd × ℤ) (c ℓ x : ℤ) : InS (p.1, p.2 - c) ℓ x ↔ InS p (ℓ - c) x := by
  rcases p with ⟨k, n⟩
  cases k <;> simp only [InS] <;> omega

theorem evalOps_iff (E : Interp) (os : List TOp) (ℓ : ℤ) (a : GroundAtom) :
    evalOps E os ℓ a ↔ ∃ x, InS (nf os) ℓ x ∧ E x a := by
  induction os generalizing ℓ with
  | nil => simp [evalOps, nf, InS]
  | cons o os ih =>
    cases o with
    | next =>
      simp only [evalOps, nf, ih, inS_shift]
      exact exists_congr fun x => by rw [add_comm (1 : ℤ) ℓ]
    | prev =>
      simp only [evalOps, nf, ih, inS_shift']
    | future =>
      simp only [evalOps, nf, ih]
      rcases h : nf os with ⟨k, n⟩
      cases k
      · simp only [InS]
        constructor
        · rintro ⟨ℓ', h1, x, rfl, h2⟩; exact ⟨_, by omega, h2⟩
        · rintro ⟨x, h1, h2⟩; exact ⟨x - n, by omega, x, by omega, h2⟩
      · simp only [InS]
        constructor
        · rintro ⟨ℓ', h1, x, h3, h2⟩; exact ⟨x, by omega, h2⟩
        · rintro ⟨x, h1, h2⟩; exact ⟨ℓ + 1, by omega, x, by omega, h2⟩
      · simp only [InS, true_and]
        constructor
        · rintro ⟨ℓ', h1, x, h3, h2⟩; exact ⟨x, h2⟩
        · rintro ⟨x, h2⟩; exact ⟨max (ℓ + 1) (x - n + 1), by omega, x, by omega, h2⟩
      · simp only [InS, true_and]
        constructor
        · rintro ⟨ℓ', h1, x, h2⟩; exact ⟨x, h2⟩
        · rintro ⟨x, h2⟩; exact ⟨ℓ + 1, by omega, x, h2⟩
    | past =>
      simp only [evalOps, nf, ih]
      rcases h : nf os with ⟨k, n⟩
      cases k
      · simp only [InS]
        constructor
        · rintro ⟨ℓ', h1, x, rfl, h2⟩; exact ⟨_, by omega, h2⟩
        · rintro ⟨x, h1, h2⟩; exact ⟨x - n, by omega, x, by omega, h2⟩
      · simp only [InS, true_and]
        constructor
        · rintro ⟨ℓ', h1, x, h3, h2⟩; exact ⟨x, h2⟩
        · rintro ⟨x, h2⟩; exact ⟨min (ℓ - 1) (x - n - 1), by omega, x, by omega, h2⟩
      · simp only [InS]
        constructor
        · rintro ⟨ℓ', h1, x, h3, h2⟩; exact ⟨x, by omega, h2⟩
        · rintro ⟨x, h1, h2⟩; exact ⟨ℓ - 1, by omega, x, by omega, h2⟩
      · simp only [InS, true_and]
        constructor
        · rintro ⟨ℓ', h1, x, h2⟩; exact ⟨x, h2⟩
        · rintro ⟨x, h2⟩; exact ⟨ℓ - 1, by omega, x, h2⟩

theorem nf_bound (os : List TOp) : |(nf os).2| ≤ os.length := by
  induction os with
  | nil => simp [nf]
  | cons o os ih =>
    rw [abs_le] at ih ⊢
    cases o <;> simp only [nf, List.length_cons, Nat.cast_add, Nat.cast_one]
    · constructor <;> omega
    · constructor <;> omega
    · rcases h : nf os with ⟨k, n⟩
      rw [h] at ih
      cases k <;> simp only <;> constructor <;> omega
    · rcases h : nf os with ⟨k, n⟩
      rw [h] at ih
      cases k <;> simp only <;> constructor <;> omega

/-- Congruence: `evalOps` only reads the interpretation at the atom itself. -/
theorem evalOps_congr {E E' : Interp} (os : List TOp) (ℓ : ℤ) (a : GroundAtom)
    (h : ∀ x, E x a ↔ E' x a) : evalOps E os ℓ a ↔ evalOps E' os ℓ a := by
  rw [evalOps_iff, evalOps_iff]
  exact exists_congr fun x => and_congr_right' (h x)

/-! ## Pending requirements (non-strict version) -/

/-- `InP k n ℓ x`: the timestamp `x` is admissible for a pending requirement of kind `k`
and offset `n` at `ℓ`. -/
def InP : Kd → ℤ → ℤ → ℤ → Prop
  | .pt, n, ℓ, x => x = ℓ + n
  | .aft, n, ℓ, x => ℓ + n ≤ x
  | .bef, n, ℓ, x => x ≤ ℓ + n
  | .all, _, _, _ => True

/-- From the strict normal form to the non-strict one. -/
def conv : Kd × ℤ → Kd × ℤ
  | (.pt, n) => (.pt, n)
  | (.aft, n) => (.aft, n + 1)
  | (.bef, n) => (.bef, n - 1)
  | (.all, _) => (.all, 0)

theorem inS_iff_inP (p : Kd × ℤ) (ℓ x : ℤ) : InS p ℓ x ↔ InP (conv p).1 (conv p).2 ℓ x := by
  rcases p with ⟨k, n⟩
  cases k <;> simp [InS, InP, conv] <;> omega

theorem conv_bound (p : Kd × ℤ) : |(conv p).2| ≤ |p.2| + 1 := by
  rcases p with ⟨k, n⟩
  rw [abs_le]
  have h1 := abs_nonneg n
  have h2 := le_abs_self n
  have h3 := neg_abs_le n
  cases k <;> simp only [conv] <;> constructor <;> omega

/-! ## The graph -/

/-- A state: a goal atom to derive at the current timestamp, or a pending requirement
(derive `g` at some timestamp admissible for `(k, n)`). -/
inductive St where
  | goal (g : GroundAtom)
  | pend (k : Kd) (n : ℤ) (g : GroundAtom)
  deriving DecidableEq

/-- A node: a state and a timestamp. -/
abbrev Nd := St × ℤ

section Graph

variable (π : Program) (D : TemporalDB)

/-- The extensional part of a rule body holds at `ℓ` under `ν`, and `ν` maps every
variable of the rule into `Δ_D`. -/
def Fires (r : Rule) (ν : ℕ → ℕ) (ℓ : ℤ) : Prop :=
  (∀ x ∈ r.head.args, D.InDomain (ν x)) ∧ (∀ b ∈ r.body, ∀ x ∈ b.atom.args, D.InDomain (ν x)) ∧
  ∀ b ∈ r.body, ¬ IsIDB π b.atom.rel → evalOps D.Holds b.ops ℓ (b.atom.ground ν)

/-- One step of the derivation graph. -/
inductive Step : Nd → Nd → Prop
  | fire {r : Rule} {ν : ℕ → ℕ} {ℓ : ℤ} {b : TAtom} :
      r ∈ π → b ∈ r.body → IsIDB π b.atom.rel → Fires π D r ν ℓ →
      Step (.goal (r.head.ground ν), ℓ)
        (.pend (conv (nf b.ops)).1 (conv (nf b.ops)).2 (b.atom.ground ν), ℓ)
  | land {k : Kd} {g : GroundAtom} {ℓ : ℤ} : Step (.pend k 0 g, ℓ) (.goal g, ℓ)
  | up {k : Kd} {n : ℤ} {g : GroundAtom} {ℓ : ℤ} : 0 < n →
      Step (.pend k n g, ℓ) (.pend k (n - 1) g, ℓ + 1)
  | down {k : Kd} {n : ℤ} {g : GroundAtom} {ℓ : ℤ} : n < 0 →
      Step (.pend k n g, ℓ) (.pend k (n + 1) g, ℓ - 1)
  | fwd {k : Kd} {g : GroundAtom} {ℓ : ℤ} : (k = .aft ∨ k = .all) →
      Step (.pend k 0 g, ℓ) (.pend k 0 g, ℓ + 1)
  | bwd {k : Kd} {g : GroundAtom} {ℓ : ℤ} : (k = .bef ∨ k = .all) →
      Step (.pend k 0 g, ℓ) (.pend k 0 g, ℓ - 1)

/-- Accepting nodes: a goal atom derived by an initialisation rule. -/
def Acc (nd : Nd) : Prop :=
  ∃ r ∈ π, ∃ ν : ℕ → ℕ, (∀ b ∈ r.body, ¬ IsIDB π b.atom.rel) ∧ Fires π D r ν nd.2 ∧
    nd.1 = .goal (r.head.ground ν)

/-- Some accepting node is reachable. -/
def Derivable (nd : Nd) : Prop :=
  ∃ v, Relation.ReflTransGen (Step π D) nd v ∧ Acc π D v

end Graph

section Correctness

variable {π : Program} {D : TemporalDB}

open Relation

theorem reach_move (k : Kd) (g : GroundAtom) (n : ℤ) (ℓ : ℤ) :
    ReflTransGen (Step π D) (.pend k n g, ℓ) (.pend k 0 g, ℓ + n) := by
  induction h : n.natAbs generalizing n ℓ with
  | zero =>
    have : n = 0 := by omega
    subst this; simp only [add_zero]; exact ReflTransGen.refl
  | succ m ih =>
    rcases lt_or_gt_of_ne (show n ≠ 0 by omega) with hn | hn
    · have := ih (n + 1) (ℓ - 1) (by omega)
      rw [show ℓ - 1 + (n + 1) = ℓ + n by ring] at this
      exact ReflTransGen.head (Step.down hn) this
    · have := ih (n - 1) (ℓ + 1) (by omega)
      rw [show ℓ + 1 + (n - 1) = ℓ + n by ring] at this
      exact ReflTransGen.head (Step.up hn) this

theorem reach_fwd (k : Kd) (hk : k = .aft ∨ k = .all) (g : GroundAtom) (j : ℕ) (ℓ : ℤ) :
    ReflTransGen (Step π D) (.pend k 0 g, ℓ) (.pend k 0 g, ℓ + j) := by
  induction j generalizing ℓ with
  | zero => simp only [Nat.cast_zero, add_zero]; exact ReflTransGen.refl
  | succ j ih =>
    have := ih (ℓ + 1)
    rw [show ℓ + 1 + (j : ℤ) = ℓ + ((j + 1 : ℕ) : ℤ) by push_cast; ring] at this
    exact ReflTransGen.head (Step.fwd hk) this

theorem reach_bwd (k : Kd) (hk : k = .bef ∨ k = .all) (g : GroundAtom) (j : ℕ) (ℓ : ℤ) :
    ReflTransGen (Step π D) (.pend k 0 g, ℓ) (.pend k 0 g, ℓ - j) := by
  induction j generalizing ℓ with
  | zero => simp only [Nat.cast_zero, sub_zero]; exact ReflTransGen.refl
  | succ j ih =>
    have := ih (ℓ - 1)
    rw [show ℓ - 1 - (j : ℤ) = ℓ - ((j + 1 : ℕ) : ℤ) by push_cast; ring] at this
    exact ReflTransGen.head (Step.bwd hk) this

/-- A pending requirement reaches the goal at every admissible timestamp. -/
theorem reach_pend (k : Kd) (n : ℤ) (g : GroundAtom) (ℓ x : ℤ) (h : InP k n ℓ x) :
    ReflTransGen (Step π D) (.pend k n g, ℓ) (.goal g, x) := by
  have hm := reach_move (π := π) (D := D) k g n ℓ
  have hland : ReflTransGen (Step π D) (.pend k 0 g, x) (.goal g, x) :=
    ReflTransGen.single Step.land
  cases k with
  | pt =>
    simp only [InP] at h; subst h
    exact hm.trans hland
  | aft =>
    simp only [InP] at h
    have := reach_fwd (π := π) (D := D) .aft (Or.inl rfl) g (x - (ℓ + n)).toNat (ℓ + n)
    rw [show ℓ + n + ((x - (ℓ + n)).toNat : ℤ) = x by omega] at this
    exact hm.trans (this.trans hland)
  | bef =>
    simp only [InP] at h
    have := reach_bwd (π := π) (D := D) .bef (Or.inl rfl) g (ℓ + n - x).toNat (ℓ + n)
    rw [show ℓ + n - ((ℓ + n - x).toNat : ℤ) = x by omega] at this
    exact hm.trans (this.trans hland)
  | all =>
    rcases le_total (ℓ + n) x with hx | hx
    · have := reach_fwd (π := π) (D := D) .all (Or.inr rfl) g (x - (ℓ + n)).toNat (ℓ + n)
      rw [show ℓ + n + ((x - (ℓ + n)).toNat : ℤ) = x by omega] at this
      exact hm.trans (this.trans hland)
    · have := reach_bwd (π := π) (D := D) .all (Or.inr rfl) g (ℓ + n - x).toNat (ℓ + n)
      rw [show ℓ + n - ((ℓ + n - x).toNat : ℤ) = x by omega] at this
      exact hm.trans (this.trans hland)

/-- A derivable goal is an instance of a rule head, with arguments in `Δ_D`. -/
theorem derivable_goal_head {g : GroundAtom} {ℓ : ℤ} (h : Derivable π D (.goal g, ℓ)) :
    ∃ r ∈ π, ∃ ν : ℕ → ℕ, g = r.head.ground ν ∧ ∀ x ∈ r.head.args, D.InDomain (ν x) := by
  obtain ⟨v, hr, hacc⟩ := h
  cases hr using ReflTransGen.head_induction_on with
  | refl =>
    obtain ⟨r, hr, ν, -, hf, he⟩ := hacc
    exact ⟨r, hr, ν, St.goal.inj he, hf.1⟩
  | head hs _ =>
    cases hs with
    | fire hr _ _ hf => exact ⟨_, hr, _, rfl, hf.1⟩

/-- The canonical model: the extensional atoms of `D` and the derivable intensional atoms. -/
def canon (π : Program) (D : TemporalDB) : Interp := fun ℓ a =>
  (IsEDB π a.rel ∧ D.Holds ℓ a) ∨ (IsIDB π a.rel ∧ Derivable π D (.goal a, ℓ))

theorem isEDB_not_isIDB {R : RelSym} (h : IsEDB π R) : ¬ IsIDB π R := h.2

theorem holds_mem {ℓ : ℤ} {a : GroundAtom} (h : D.Holds ℓ a) : ∃ S ∈ D.slices, a ∈ S := by
  obtain ⟨i, S, hS, -, ha⟩ := h
  exact ⟨S, List.mem_of_getElem? hS, ha⟩

theorem canon_edb {ℓ : ℤ} {a : GroundAtom} (h : IsEDB π a.rel) : canon π D ℓ a ↔ D.Holds ℓ a := by
  simp only [canon, h, true_and]
  constructor
  · rintro (h' | ⟨h', -⟩)
    · exact h'
    · exact absurd h' (isEDB_not_isIDB h)
  · exact Or.inl

/-- Body atoms are intensional or extensional. -/
theorem edb_of_body {r : Rule} (hr : r ∈ π) {b : TAtom} (hb : b ∈ r.body)
    (h : ¬ IsIDB π b.atom.rel) : IsEDB π b.atom.rel :=
  ⟨⟨r, hr, b, hb, rfl⟩, h⟩

theorem linear_unique {r : Rule} (hlin : r.IsLinear π) {b b' : TAtom} (hb : b ∈ r.body)
    (hb' : b' ∈ r.body) (h : IsIDB π b.atom.rel) (h' : IsIDB π b'.atom.rel) : b = b' := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hb
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hb'
  rw [hlin i j h h']

variable (hwf : ∀ r ∈ π, r.head.args.length = r.head.rel.arity)
  (hlin : ∀ r ∈ π, r.IsLinear π)
  (hD : ∀ S ∈ D.slices, ∀ a ∈ S, IsEDB π a.rel ∧ a.args.length = a.rel.arity)

include hwf hD in
theorem canon_enrichment : IsEnrichment π D (canon π D) := by
  refine ⟨?_, ?_, fun ℓ a h => canon_edb h⟩
  · rintro ℓ a (⟨he, hh⟩ | ⟨hi, hd⟩)
    · obtain ⟨S, hS, ha⟩ := holds_mem hh
      exact ⟨Or.inl he, (hD S hS a ha).2⟩
    · obtain ⟨r, hr, ν, rfl, -⟩ := derivable_goal_head hd
      refine ⟨Or.inr hi, ?_⟩
      simp [Atom.ground, hwf r hr]
  · rintro ℓ a (⟨-, hh⟩ | ⟨-, hd⟩) d hd'
    · obtain ⟨S, hS, ha⟩ := holds_mem hh
      exact ⟨S, hS, a, ha, hd'⟩
    · obtain ⟨r, hr, ν, rfl, hdom⟩ := derivable_goal_head hd
      simp only [Atom.ground, List.mem_map] at hd'
      obtain ⟨x, hx, rfl⟩ := hd'
      exact hdom x hx

theorem fires_of {r : Rule} (hr : r ∈ π) {E : Interp} (hE : ∀ ℓ a, IsEDB π a.rel → (E ℓ a ↔ D.Holds ℓ a))
    {ν : ℕ → ℕ} {ℓ : ℤ} (hh : ∀ x ∈ r.head.args, D.InDomain (ν x))
    (hb : ∀ b ∈ r.body, ∀ x ∈ b.atom.args, D.InDomain (ν x))
    (hbody : ∀ b ∈ r.body, evalOps E b.ops ℓ (b.atom.ground ν)) : Fires π D r ν ℓ := by
  refine ⟨hh, hb, fun b hbm hni => ?_⟩
  have := hbody b hbm
  rwa [evalOps_congr b.ops ℓ _ (fun x => hE x _ (edb_of_body hr hbm hni))] at this

include hwf hD in
theorem canon_model : IsModel π D (canon π D) := by
  refine ⟨canon_enrichment hwf hD, fun r hr ℓ ν hh hb hbody => ?_⟩
  have hE : ∀ ℓ a, IsEDB π a.rel → (canon π D ℓ a ↔ D.Holds ℓ a) := fun ℓ a h => canon_edb h
  have hf := fires_of hr hE hh hb hbody
  refine Or.inr ⟨⟨r, hr, rfl⟩, ?_⟩
  by_cases hex : ∃ b ∈ r.body, IsIDB π b.atom.rel
  · obtain ⟨b, hbm, hbi⟩ := hex
    have := hbody b hbm
    rw [evalOps_iff] at this
    obtain ⟨x, hx, hcx⟩ := this
    rcases hcx with ⟨he, -⟩ | ⟨-, v, hv, hacc⟩
    · exact absurd hbi (isEDB_not_isIDB he)
    refine ⟨v, ReflTransGen.head (Step.fire hr hbm hbi hf) ?_, hacc⟩
    rw [inS_iff_inP] at hx
    exact (reach_pend _ _ _ ℓ x hx).trans hv
  · push Not at hex
    exact ⟨_, ReflTransGen.refl, r, hr, ν, fun b hb => hex b hb, hf, rfl⟩

/-- What a node asserts about a model. -/
def Inv (E : Interp) : Nd → Prop
  | (.goal g, ℓ) => E ℓ g
  | (.pend k n g, ℓ) => ∃ x, InP k n ℓ x ∧ E x g

include hlin in
theorem inv_of_derivable {E : Interp} (hE : IsModel π D E) {u : Nd} (h : Derivable π D u) :
    Inv E u := by
  obtain ⟨v, hr, hacc⟩ := h
  have hEDB : ∀ ℓ a, IsEDB π a.rel → (E ℓ a ↔ D.Holds ℓ a) := hE.1.2.2
  induction hr using ReflTransGen.head_induction_on with
  | refl =>
    obtain ⟨r, hr, ν, hnoidb, hf, he⟩ := hacc
    rcases v with ⟨s, ℓ⟩
    simp only at he hf
    subst he
    refine hE.2 r hr ℓ ν hf.1 hf.2.1 fun b hb => ?_
    rw [evalOps_congr b.ops ℓ _ (fun x => hEDB x _ (edb_of_body hr hb (hnoidb b hb)))]
    exact hf.2.2 b hb (hnoidb b hb)
  | head hs _ ih =>
    cases hs with
    | @fire r ν ℓ b hr hbm hbi hf =>
      simp only [Inv] at ih ⊢
      obtain ⟨x, hx, hEx⟩ := ih
      refine hE.2 r hr ℓ ν hf.1 hf.2.1 fun b' hb' => ?_
      by_cases hi : IsIDB π b'.atom.rel
      · obtain rfl := linear_unique (hlin r hr) hbm hb' hbi hi
        rw [evalOps_iff]
        exact ⟨x, (inS_iff_inP _ _ _).mpr hx, hEx⟩
      · rw [evalOps_congr b'.ops ℓ _ (fun x => hEDB x _ (edb_of_body hr hb' hi))]
        exact hf.2.2 b' hb' hi
    | @land k g ℓ =>
      simp only [Inv] at ih ⊢
      refine ⟨ℓ, ?_, ih⟩
      cases k <;> simp [InP]
    | @up k n g ℓ _ =>
      simp only [Inv] at ih ⊢
      obtain ⟨x, hx, hEx⟩ := ih
      refine ⟨x, ?_, hEx⟩
      cases k <;> simp only [InP] at hx ⊢ <;> omega
    | @down k n g ℓ _ =>
      simp only [Inv] at ih ⊢
      obtain ⟨x, hx, hEx⟩ := ih
      refine ⟨x, ?_, hEx⟩
      cases k <;> simp only [InP] at hx ⊢ <;> omega
    | @fwd k g ℓ hk =>
      simp only [Inv] at ih ⊢
      obtain ⟨x, hx, hEx⟩ := ih
      refine ⟨x, ?_, hEx⟩
      rcases hk with rfl | rfl <;> simp only [InP] at hx ⊢ <;> omega
    | @bwd k g ℓ hk =>
      simp only [Inv] at ih ⊢
      obtain ⟨x, hx, hEx⟩ := ih
      refine ⟨x, ?_, hEx⟩
      rcases hk with rfl | rfl <;> simp only [InP] at hx ⊢ <;> omega

include hwf hlin hD in
/-- **Entailment is reachability** in the derivation graph. -/
theorem entails_iff_derivable {g : GroundAtom} (hg : IsIDB π g.rel) (ℓ : ℤ) :
    Entails π D ℓ g ↔ Derivable π D (.goal g, ℓ) := by
  constructor
  · intro h
    rcases h _ (canon_model hwf hD) with ⟨he, -⟩ | ⟨-, hd⟩
    · exact absurd hg (isEDB_not_isIDB he)
    · exact hd
  · intro h E hE
    exact inv_of_derivable hlin hE h

end Correctness

end Proof
