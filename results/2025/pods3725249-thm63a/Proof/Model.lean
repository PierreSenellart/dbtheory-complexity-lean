import Spec
import Proof.Tree

/-!
# The instance built from a digraph

Following the reduction of Theorem 6.3 (Theorem 30 of the full version) from perfect
matchings, read here as cycle covers of a digraph on `V` (a perfect matching of the bipartite
graph `V₁ = {aᵢ}`, `V₂ = {bⱼ}` with an edge `aᵢ – bⱼ` per arc `i → j`).

Schema: one binary relation `Rₖ` per `k ∈ V` (positions `p0 k`, `p1 k`).

Query (constant-free, acyclic):
* `Rᵢ(xᵢ, yᵢ)` for every `i` (the branch of `xᵢ`, atom `br i`);
* `Rₖ(yᵢ, yᵢ)` for every `k ≠ i` (the loops `R_{I∖{i}}(yᵢ, yᵢ)`, atom `lp i k`).

Database:
* `Rᵢ(aᵢ, bⱼ)` for every arc `i → j` (fact `ed i j`);
* `Rₖ(bⱼ, bⱼ)` for every `k, j` (the loops `R_I(bⱼ, bⱼ)`, fact `lf k j`).

The minimal supports are the `n` sets `R_I(bⱼ, bⱼ)` and one set per cycle cover, so that
`#ms = n + #CC`.
-/

set_option linter.unusedSimpArgs false

namespace Proof

open FirstOrder Language Structure Spec

section Model

variable {V : Type} (arc : V → V → Prop)

/-- The elements of the instance built from the digraph `arc` on `V`. -/
inductive E : Type
  | rel (k : V)
  | p0 (k : V)
  | p1 (k : V)
  | vx (i : V)
  | vy (i : V)
  | ca (i : V) (h : ∃ j, arc i j)
  | cb (j : V)
  | br (i : V)
  | lp (i k : V) (h : i ≠ k)
  | ed (i j : V) (h : arc i j)
  | lf (k j : V)

variable {arc}

/-- Relation names. -/
def isRelE : E arc → Prop
  | .rel _ => True
  | _ => False

/-- Positions. -/
def isPosE : E arc → Prop
  | .p0 _ => True
  | .p1 _ => True
  | _ => False

/-- Variables. -/
def isVarE : E arc → Prop
  | .vx _ => True
  | .vy _ => True
  | _ => False

/-- Constants. -/
def isCstE : E arc → Prop
  | .ca _ _ => True
  | .cb _ => True
  | _ => False

/-- Atoms. -/
def isAtomE : E arc → Prop
  | .br _ => True
  | .lp _ _ _ => True
  | _ => False

/-- Facts. -/
def isFactE : E arc → Prop
  | .ed _ _ _ => True
  | .lf _ _ => True
  | _ => False

/-- Positions of the relation names. -/
def hasPosE : E arc → E arc → Prop
  | .rel k, .p0 k' => k' = k
  | .rel k, .p1 k' => k' = k
  | _, _ => False

/-- The relation name and the two terms of an atom or a fact. -/
def sig : E arc → Option (V × E arc × E arc)
  | .br i => some (i, .vx i, .vy i)
  | .lp i k _ => some (k, .vy i, .vy i)
  | .ed i j h => some (i, .ca i ⟨j, h⟩, .cb j)
  | .lf k j => some (k, .cb j, .cb j)
  | _ => none

/-- Relation name of the atoms and facts. -/
def relOfE (e r : E arc) : Prop :=
  ∃ k t0 t1, sig e = some (k, t0, t1) ∧ r = .rel k

/-- Terms of the atoms and facts. -/
def argE (e p t : E arc) : Prop :=
  ∃ k t0 t1, sig e = some (k, t0, t1) ∧ ((p = .p0 k ∧ t = t0) ∨ (p = .p1 k ∧ t = t1))

/-- The structure. -/
instance instStr : L.Structure (E arc) where
  funMap f := isEmptyElim f
  RelMap {n} R xs :=
    match n, R with
    | _, .rel => isRelE (xs 0)
    | _, .pos => isPosE (xs 0)
    | _, .var => isVarE (xs 0)
    | _, .cst => isCstE (xs 0)
    | _, .atom => isAtomE (xs 0)
    | _, .fact => isFactE (xs 0)
    | _, .hasPos => hasPosE (xs 0) (xs 1)
    | _, .relOf => relOfE (xs 0) (xs 1)
    | _, .arg => argE (xs 0) (xs 1) (xs 2)

theorem isRel_iff (x : E arc) : IsRel x ↔ isRelE x := Iff.rfl
theorem isPos_iff (x : E arc) : IsPos x ↔ isPosE x := Iff.rfl
theorem isVar_iff (x : E arc) : IsVar x ↔ isVarE x := Iff.rfl
theorem isCst_iff (x : E arc) : IsCst x ↔ isCstE x := Iff.rfl
theorem isAtom_iff (x : E arc) : IsAtom x ↔ isAtomE x := Iff.rfl
theorem isFact_iff (x : E arc) : IsFact x ↔ isFactE x := Iff.rfl
theorem hasPos_iff (x y : E arc) : HasPos x y ↔ hasPosE x y := Iff.rfl
theorem relOf_iff (x y : E arc) : RelOf x y ↔ relOfE x y := Iff.rfl
theorem arg_iff (x y z : E arc) : Arg x y z ↔ argE x y z := Iff.rfl

theorem sig_isSome {e : E arc} : (sig e).isSome ↔ (isAtomE e ∨ isFactE e) := by
  cases e <;> simp [sig, isAtomE, isFactE]

theorem sig_atom_or_fact {e : E arc} {s} (h : sig e = some s) : isAtomE e ∨ isFactE e := by
  cases e <;> simp_all [sig, isAtomE, isFactE]

theorem exists_sig {e : E arc} (h : isAtomE e ∨ isFactE e) : ∃ k t0 t1, sig e = some (k, t0, t1) := by
  cases e <;> simp_all [sig, isAtomE, isFactE]

theorem sig_inj {e e' : E arc} {s} (h : sig e = some s) (h' : sig e' = some s) : e = e' := by
  cases e <;> cases e' <;> simp_all [sig] <;> grind

theorem sig_types {e : E arc} {k t0 t1} (h : sig e = some (k, t0, t1)) :
    (isAtomE e ∧ isVarE t0 ∧ isVarE t1) ∨ (isFactE e ∧ isCstE t0 ∧ isCstE t1) := by
  cases e <;> simp [sig] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;>
    simp [isAtomE, isFactE, isVarE, isCstE]

theorem wf : WF (E arc) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_,
    fun r p h => ?_, fun e r h => ?_, fun e p t h => ?_, fun r h => ?_, fun e h => ?_,
    fun e r r' h h' => ?_, fun e r p h h' => ?_, fun e p t h => ?_, fun e p t t' h h' => ?_,
    fun e e' r hk h h' hall => ?_, fun x h => ?_, fun x h => ?_⟩
  all_goals simp only [isRel_iff, isPos_iff, isVar_iff, isCst_iff, isAtom_iff, isFact_iff,
    hasPos_iff, relOf_iff, arg_iff] at *
  · cases x <;> simp [isRelE, isPosE, isVarE, isCstE, isAtomE, isFactE]
  · cases x <;> simp [isRelE, isPosE, isVarE, isCstE, isAtomE, isFactE]
  · cases x <;> simp [isRelE, isPosE, isVarE, isCstE, isAtomE, isFactE]
  · cases x <;> simp [isRelE, isPosE, isVarE, isCstE, isAtomE, isFactE]
  · cases x <;> simp [isRelE, isPosE, isVarE, isCstE, isAtomE, isFactE]
  · cases x <;> simp [isRelE, isPosE, isVarE, isCstE, isAtomE, isFactE]
  · cases r <;> cases p <;> simp_all [hasPosE, isRelE, isPosE]
  · obtain ⟨k, t0, t1, hs, rfl⟩ := h
    exact ⟨sig_atom_or_fact hs, trivial⟩
  · obtain ⟨k, t0, t1, hs, hp⟩ := h
    refine ⟨by rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> trivial, ?_⟩
    rcases sig_types hs with ⟨ha, h0, h1⟩ | ⟨ha, h0, h1⟩ <;>
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
  · cases r <;> simp_all [isRelE]
    exact ⟨.p0 _, rfl⟩
  · obtain ⟨k, t0, t1, hs⟩ := exists_sig h
    exact ⟨_, k, t0, t1, hs, rfl⟩
  · obtain ⟨k, t0, t1, hs, rfl⟩ := h
    obtain ⟨k', t0', t1', hs', rfl⟩ := h'
    simp_all
  · obtain ⟨k, t0, t1, hs, rfl⟩ := h
    cases p <;> simp [hasPosE] at h' <;> subst h'
    · exact ⟨t0, _, _, _, hs, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨t1, _, _, _, hs, Or.inr ⟨rfl, rfl⟩⟩
  · obtain ⟨k, t0, t1, hs, hp⟩ := h
    refine ⟨.rel k, ⟨k, t0, t1, hs, rfl⟩, ?_⟩
    rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [hasPosE]
  · obtain ⟨k, t0, t1, hs, hp⟩ := h
    obtain ⟨k', t0', t1', hs', hp'⟩ := h'
    rw [hs] at hs'
    simp only [Option.some.injEq, Prod.mk.injEq] at hs'
    obtain ⟨rfl, rfl, rfl⟩ := hs'
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hp' with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
      simp_all
  · obtain ⟨k, t0, t1, hs, rfl⟩ := h
    obtain ⟨k', t0', t1', hs', hr⟩ := h'
    simp only [E.rel.injEq] at hr
    subst hr
    obtain ⟨k2, s0, s1, hs2, hp2⟩ := hall (.p0 k) t0 ⟨k, t0, t1, hs, Or.inl ⟨rfl, rfl⟩⟩
    obtain ⟨k3, s0', s1', hs3, hp3⟩ := hall (.p1 k) t1 ⟨k, t0, t1, hs, Or.inr ⟨rfl, rfl⟩⟩
    rw [hs'] at hs2 hs3
    simp only [Option.some.injEq, Prod.mk.injEq] at hs2 hs3
    obtain ⟨rfl, rfl, rfl⟩ := hs2
    obtain ⟨rfl, rfl, rfl⟩ := hs3
    have e0 : t0' = t0 := by
      rcases hp2 with ⟨-, h⟩ | ⟨h, -⟩
      · exact h.symm
      · simp at h
    have e1 : t1' = t1 := by
      rcases hp3 with ⟨h, -⟩ | ⟨-, h⟩
      · simp at h
      · exact h.symm
    subst e0 e1
    exact sig_inj hs hs'
  · cases x <;> simp [isVarE] at h
    · exact ⟨.br _, .p0 _, _, _, _, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨.br _, .p1 _, _, _, _, rfl, Or.inr ⟨rfl, rfl⟩⟩
  · cases x <;> simp [isCstE] at h
    · rename_i i hi
      obtain ⟨j, hj⟩ := hi
      exact ⟨.ed i j hj, .p0 i, _, _, _, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · rename_i j
      exact ⟨.lf j j, .p0 j, _, _, _, rfl, Or.inl ⟨rfl, rfl⟩⟩

/-! ### Homomorphisms and supports -/

theorem maps_of_sig {h : E arc → E arc} {a f : E arc} {k t0 t1 s0 s1}
    (ha : sig a = some (k, t0, t1)) (hf : sig f = some (k, s0, s1))
    (h0 : h t0 = s0) (h1 : h t1 = s1) : Maps h a f := by
  refine ⟨fun r => ?_, fun p x hx => ?_⟩
  · simp only [relOf_iff, relOfE, ha, hf, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨_, _, _, ⟨rfl, rfl, rfl⟩, rfl⟩; exact ⟨_, _, _, ⟨rfl, rfl, rfl⟩, rfl⟩
    · rintro ⟨_, _, _, ⟨rfl, rfl, rfl⟩, rfl⟩; exact ⟨_, _, _, ⟨rfl, rfl, rfl⟩, rfl⟩
  · obtain ⟨k', t0', t1', hs, hp⟩ := (arg_iff _ _ _).mp hx
    change sig a = _ at hs
    rw [ha] at hs
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl, rfl⟩ := hs
    refine (arg_iff _ _ _).mpr ⟨k, s0, s1, hf, ?_⟩
    change (p = _ ∧ x = _) ∨ (p = _ ∧ x = _) at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, h0⟩
    · exact Or.inr ⟨rfl, h1⟩

theorem sig_of_maps {h : E arc → E arc} {a f : E arc} {k t0 t1}
    (ha : sig a = some (k, t0, t1)) (hm : Maps h a f) : sig f = some (k, h t0, h t1) := by
  obtain ⟨hr, hp⟩ := hm
  obtain ⟨k', s0, s1, hs, hk⟩ := (relOf_iff _ _).mp
    ((hr (.rel k)).mp ((relOf_iff _ _).mpr ⟨k, t0, t1, ha, rfl⟩))
  simp only [E.rel.injEq] at hk
  subst hk
  obtain ⟨k2, u0, u1, hs2, hp2⟩ := (arg_iff _ _ _).mp
    (hp (.p0 k) t0 ((arg_iff _ _ _).mpr ⟨k, t0, t1, ha, Or.inl ⟨rfl, rfl⟩⟩))
  obtain ⟨k3, v0, v1, hs3, hp3⟩ := (arg_iff _ _ _).mp
    (hp (.p1 k) t1 ((arg_iff _ _ _).mpr ⟨k, t0, t1, ha, Or.inr ⟨rfl, rfl⟩⟩))
  rw [hs] at hs2 hs3
  simp only [Option.some.injEq, Prod.mk.injEq] at hs2 hs3
  obtain ⟨rfl, rfl, rfl⟩ := hs2
  obtain ⟨rfl, rfl, rfl⟩ := hs3
  have e0 : h t0 = s0 := by
    rcases hp2 with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · simp at h
  have e1 : h t1 = s1 := by
    rcases hp3 with ⟨h, -⟩ | ⟨-, h⟩
    · simp at h
    · exact h
  rw [hs, e0, e1]

theorem maps_br {h : E arc → E arc} {i : V} {f : E arc} (hf : isFactE f)
    (hm : Maps h (.br i) f) :
    ∃ j, h (.vy i) = .cb j ∧ ((∃ hh, f = .ed i j hh) ∨ f = .lf i j) := by
  have hs := sig_of_maps (f := f) (show sig (E.br i : E arc) = some (i, .vx i, .vy i) from rfl) hm
  cases f <;> simp [isFactE] at hf <;> simp only [sig, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hs
  · obtain ⟨e, h1, h2⟩ := hs
    subst e
    exact ⟨_, h2.symm, Or.inl ⟨_, rfl⟩⟩
  · obtain ⟨e, h1, h2⟩ := hs
    subst e
    exact ⟨_, h2.symm, Or.inr rfl⟩

theorem maps_lp {h : E arc → E arc} {i k : V} {hik : i ≠ k} {f : E arc} (hf : isFactE f)
    (hm : Maps h (.lp i k hik) f) : ∃ j, h (.vy i) = .cb j ∧ f = .lf k j := by
  have hs := sig_of_maps (f := f)
    (show sig (E.lp i k hik : E arc) = some (k, .vy i, .vy i) from rfl) hm
  cases f <;> simp [isFactE] at hf <;> simp only [sig, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hs
  · obtain ⟨e, h1, h2⟩ := hs
    rw [← h1] at h2; simp at h2
  · obtain ⟨e, h1, h2⟩ := hs
    subst e
    exact ⟨_, h2.symm, rfl⟩

/-- Component `i` of the query can be sent into `T`, with `yᵢ` sent to `bⱼ`. -/
def Good (T : Set (E arc)) (i j : V) : Prop :=
  ((∃ hh, (E.ed i j hh : E arc) ∈ T) ∨ (E.lf i j : E arc) ∈ T) ∧
    ∀ k, k ≠ i → (E.lf k j : E arc) ∈ T

theorem supports_iff {T : Set (E arc)} (hT : T ⊆ {f | IsFact f}) :
    Supports T ↔ ∀ i, ∃ j, Good T i j := by
  constructor
  · rintro ⟨h, hh⟩ i
    obtain ⟨f, hfT, hm⟩ := hh (.br i) trivial
    obtain ⟨j, hj, hf⟩ := maps_br (hT hfT) hm
    refine ⟨j, ?_, fun k hk => ?_⟩
    · rcases hf with ⟨hh', rfl⟩ | rfl
      · exact Or.inl ⟨hh', hfT⟩
      · exact Or.inr hfT
    · obtain ⟨f', hfT', hm'⟩ := hh (.lp i k hk.symm) trivial
      obtain ⟨j', hj', rfl⟩ := maps_lp (hT hfT') hm'
      rw [hj] at hj'
      simp only [E.cb.injEq] at hj'
      subst hj'
      exact hfT'
  · intro hg
    classical
    choose j hj using hg
    let h : E arc → E arc := fun x =>
      match x with
      | .vx i => if hh : ∃ hh', (E.ed i (j i) hh' : E arc) ∈ T then .ca i ⟨j i, hh.choose⟩
          else .cb (j i)
      | .vy i => .cb (j i)
      | x => x
    refine ⟨h, fun a ha => ?_⟩
    cases a <;> simp [isAtom_iff, isAtomE] at ha
    · rename_i i
      by_cases hh : ∃ hh', (E.ed i (j i) hh' : E arc) ∈ T
      · obtain ⟨hh', hT'⟩ := hh
        refine ⟨_, hT', maps_of_sig rfl rfl ?_ rfl⟩
        simp [h, show ∃ hh', (E.ed i (j i) hh' : E arc) ∈ T from ⟨hh', hT'⟩]
      · have hl := (hj i).1.resolve_left hh
        refine ⟨_, hl, maps_of_sig rfl rfl ?_ rfl⟩
        simp [h, hh]
    · rename_i i k hik
      exact ⟨_, (hj i).2 k (Ne.symm hik), maps_of_sig rfl rfl rfl rfl⟩
/-! ### The minimal supports -/

/-- The loops `R_I(bⱼ, bⱼ)`. -/
def SL (j : V) : Set (E arc) := {f | ∃ k, f = .lf k j}

/-- The image of the query under the cycle cover `σ`. -/
def SC (σ : V → V) (hσ : ∀ i, arc i (σ i)) : Set (E arc) :=
  {f | ∃ i, f = .ed i (σ i) (hσ i) ∨ ∃ k, k ≠ i ∧ f = .lf k (σ i)}

theorem SL_sub (j : V) : SL (arc := arc) j ⊆ {f | IsFact f} := by
  rintro _ ⟨k, rfl⟩; trivial

theorem SC_sub (σ : V → V) (hσ : ∀ i, arc i (σ i)) : SC σ hσ ⊆ {f | IsFact f} := by
  rintro _ ⟨i, rfl | ⟨k, -, rfl⟩⟩ <;> trivial

theorem supports_SL (j : V) : Supports (SL (arc := arc) j) :=
  (supports_iff (SL_sub j)).mpr fun i => ⟨j, Or.inr ⟨i, rfl⟩, fun k _ => ⟨k, rfl⟩⟩

theorem supports_SC (σ : V → V) (hσ : ∀ i, arc i (σ i)) : Supports (SC σ hσ) :=
  (supports_iff (SC_sub σ hσ)).mpr fun i =>
    ⟨σ i, Or.inl ⟨hσ i, i, Or.inl rfl⟩, fun k hk => ⟨i, Or.inr ⟨k, hk, rfl⟩⟩⟩

theorem eq_of_min {T S : Set (E arc)} (hT : ∀ T' ⊂ T, ¬Supports T') (hS : Supports S)
    (hST : S ⊆ T) : S = T := by
  by_contra hne
  exact hT S (lt_of_le_of_ne hST hne) hS

theorem isMinSupport_SL [Nonempty V] (j : V) : IsMinSupport (SL (arc := arc) j) := by
  refine ⟨supports_SL j, fun T' hT' hs => ?_⟩
  obtain i0 : V := Classical.arbitrary V
  have hsub : T' ⊆ {f | IsFact f} := hT'.subset.trans (SL_sub j)
  obtain ⟨j', h1, h2⟩ := (supports_iff hsub).mp hs i0
  have hl : (E.lf i0 j' : E arc) ∈ T' := by
    rcases h1 with ⟨hh, he⟩ | hl
    · obtain ⟨k, hk⟩ := hT'.subset he; cases hk
    · exact hl
  obtain ⟨k, hk⟩ := hT'.subset hl
  simp only [E.lf.injEq] at hk
  obtain ⟨-, rfl⟩ := hk
  apply hT'.not_subset
  rintro _ ⟨k, rfl⟩
  by_cases hki : k = i0
  · subst hki; exact hl
  · exact h2 k hki

theorem isMinSupport_SC (σ : V → V) (hσ : ∀ i, arc i (σ i)) (hinj : Function.Injective σ) :
    IsMinSupport (SC σ hσ) := by
  refine ⟨supports_SC σ hσ, fun T' hT' hs => ?_⟩
  have hsub : T' ⊆ {f | IsFact f} := hT'.subset.trans (SC_sub σ hσ)
  have key : ∀ i, (E.ed i (σ i) (hσ i) : E arc) ∈ T' ∧
      ∀ k, k ≠ i → (E.lf k (σ i) : E arc) ∈ T' := by
    intro i
    obtain ⟨j, h1, h2⟩ := (supports_iff hsub).mp hs i
    rcases h1 with ⟨hh, he⟩ | hl
    · obtain ⟨i', hi'⟩ := hT'.subset he
      rcases hi' with hi' | ⟨k, -, hk⟩
      · simp only [E.ed.injEq] at hi'
        obtain ⟨rfl, rfl⟩ := hi'
        exact ⟨he, h2⟩
      · cases hk
    · exfalso
      obtain ⟨i', hi'⟩ := hT'.subset hl
      rcases hi' with hi' | ⟨k, hk, hk'⟩
      · cases hi'
      · simp only [E.lf.injEq] at hk'
        obtain ⟨rfl, rfl⟩ := hk'
        obtain ⟨i2, hi2⟩ := hT'.subset (h2 i' (Ne.symm hk))
        rcases hi2 with hi2 | ⟨k2, hk2, hk3⟩
        · cases hi2
        · simp only [E.lf.injEq] at hk3
          obtain ⟨rfl, he⟩ := hk3
          exact hk2 (hinj he)
  apply hT'.not_subset
  rintro _ ⟨i, rfl | ⟨k, hk, rfl⟩⟩
  · exact (key i).1
  · exact (key i).2 k hk

theorem isMinSupport_cases {T : Set (E arc)} (hT : T ⊆ {f | IsFact f})
    (hm : IsMinSupport T) :
    (∃ j, T = SL j) ∨ ∃ σ hσ, Function.Injective σ ∧ T = SC σ hσ := by
  classical
  have hg := (supports_iff hT).mp hm.1
  choose j hj using hg
  by_cases hc : ∃ i, (E.lf i (j i) : E arc) ∈ T
  · obtain ⟨i, hi⟩ := hc
    refine Or.inl ⟨j i, (eq_of_min hm.2 (supports_SL _) ?_).symm⟩
    rintro _ ⟨k, rfl⟩
    by_cases hki : k = i
    · subst hki; exact hi
    · exact (hj i).2 k hki
  · push Not at hc
    have hed : ∀ i, ∃ hh, (E.ed i (j i) hh : E arc) ∈ T := fun i =>
      (hj i).1.resolve_right (hc i)
    choose hσ hσT using hed
    have hinj : Function.Injective j := by
      intro i i' hii'
      by_contra hne
      have hsub : SL (j i) ⊆ T := by
        rintro _ ⟨k, rfl⟩
        by_cases hki : k = i
        · subst hki
          rw [hii']
          exact (hj i').2 k hne
        · exact (hj i).2 k hki
      have heq := eq_of_min hm.2 (supports_SL _) hsub
      have := hσT i
      rw [← heq] at this
      obtain ⟨k, hk⟩ := this
      cases hk
    refine Or.inr ⟨j, hσ, hinj, (eq_of_min hm.2 (supports_SC j hσ) ?_).symm⟩
    rintro _ ⟨i, rfl | ⟨k, hk, rfl⟩⟩
    · exact hσT i
    · exact (hj i).2 k hk

variable (arc) in
/-- The cycle covers, as injective maps along the arcs. -/
abbrev Covers : Type := {σ : V → V // Function.Injective σ ∧ ∀ i, arc i (σ i)}

variable (arc) in
/-- The minimal supports. -/
abbrev MinSup : Type :=
  {T : Set (E arc) // T ⊆ {f | IsFact f} ∧ IsMinSupport T}

theorem card_minSup [Finite V] [Nonempty V] :
    Nat.card (MinSup arc) = Nat.card V + Nat.card (Covers arc) := by
  let g : V ⊕ Covers arc → MinSup arc := fun x =>
    match x with
    | .inl j => ⟨SL j, SL_sub j, isMinSupport_SL j⟩
    | .inr σ => ⟨SC σ.1 σ.2.2, SC_sub _ _, isMinSupport_SC _ _ σ.2.1⟩
  have hg : Function.Bijective g := by
    obtain i0 : V := Classical.arbitrary V
    constructor
    · rintro (j | ⟨σ, hσ⟩) (j' | ⟨σ', hσ'⟩) h <;> simp only [g, Subtype.mk.injEq] at h
      · have : (E.lf j j : E arc) ∈ SL j' := h ▸ ⟨j, rfl⟩
        obtain ⟨k, hk⟩ := this
        simp only [E.lf.injEq] at hk
        rw [hk.2]
      · have : (E.ed i0 (σ' i0) (hσ'.2 i0) : E arc) ∈ SL j := h ▸ ⟨i0, Or.inl rfl⟩
        obtain ⟨k, hk⟩ := this; cases hk
      · have : (E.ed i0 (σ i0) (hσ.2 i0) : E arc) ∈ SL j' := h.symm ▸ ⟨i0, Or.inl rfl⟩
        obtain ⟨k, hk⟩ := this; cases hk
      · congr 1
        apply Subtype.ext
        funext i
        have : (E.ed i (σ i) (hσ.2 i) : E arc) ∈ SC σ' hσ'.2 := h ▸ ⟨i, Or.inl rfl⟩
        obtain ⟨i', hi' | ⟨k, -, hk⟩⟩ := this
        · simp only [E.ed.injEq] at hi'
          obtain ⟨rfl, h2⟩ := hi'
          exact h2
        · cases hk
    · rintro ⟨T, hT, hm⟩
      rcases isMinSupport_cases hT hm with ⟨j, rfl⟩ | ⟨σ, hσ, hinj, rfl⟩
      · exact ⟨.inl j, rfl⟩
      · exact ⟨.inr ⟨σ, hinj, hσ⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_sum]
/-! ### Acyclicity: a join tree -/

theorem mem_atomVarsS {a x : E arc} :
    x ∈ atomVarsS a ↔ ∃ k t0 t1, sig a = some (k, t0, t1) ∧ (x = t0 ∨ x = t1) := by
  simp only [atomVarsS, Set.mem_ofPred_eq, arg_iff, argE]
  constructor
  · rintro ⟨p, k, t0, t1, hs, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · exact ⟨k, _, _, hs, Or.inl rfl⟩
    · exact ⟨k, _, _, hs, Or.inr rfl⟩
  · rintro ⟨k, t0, t1, hs, rfl | rfl⟩
    · exact ⟨.p0 k, k, _, _, hs, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨.p1 k, k, _, _, hs, Or.inr ⟨rfl, rfl⟩⟩

variable (arc) in
/-- The atoms. -/
abbrev W : Type := {a : E arc // IsAtom a}

/-- The component of an atom (junk value `i0` off the atoms). -/
def comp (i0 : V) : E arc → V
  | .br i => i
  | .lp i _ _ => i
  | _ => i0

/-- The branch atom of a component. -/
def hub (i : V) : W arc := ⟨.br i, trivial⟩

/-- The parent of an atom in the join tree: the branch atom of its component for a loop,
the branch atom of `i0` for a branch atom. -/
def par (i0 : V) : W arc → W arc
  | ⟨.br _, _⟩ => hub i0
  | ⟨.lp i _ _, _⟩ => hub i
  | x => x

open Classical in
/-- The rank in the join tree. -/
noncomputable def rank (i0 : V) : W arc → ℕ
  | ⟨.br i, _⟩ => if i = i0 then 0 else 1
  | ⟨.lp _ _ _, _⟩ => 2
  | _ => 0

theorem atomVars_sub (i0 : V) (α : W arc) {x : E arc} (hx : x ∈ atomVarsS α.1) :
    x = .vx (comp i0 α.1) ∨ x = .vy (comp i0 α.1) := by
  obtain ⟨a, ha⟩ := α
  rw [mem_atomVarsS] at hx
  obtain ⟨k, t0, t1, hs, hx⟩ := hx
  cases a <;> simp [isAtom_iff, isAtomE] at ha <;> simp [sig] at hs <;>
    obtain ⟨rfl, rfl, rfl⟩ := hs <;> simp [comp] <;> tauto

theorem vy_mem (i0 : V) (α : W arc) : (E.vy (comp i0 α.1) : E arc) ∈ atomVarsS α.1 := by
  obtain ⟨a, ha⟩ := α
  rw [mem_atomVarsS]
  cases a <;> simp [isAtom_iff, isAtomE] at ha <;> simp [sig, comp]

theorem hub_vars (i : V) {x : E arc} (hx : x = .vx i ∨ x = .vy i) :
    x ∈ atomVarsS (hub (arc := arc) i).1 := by
  rw [mem_atomVarsS]
  exact ⟨i, _, _, rfl, hx⟩

theorem walk_to_hub (i0 : V) (α : W arc) (i : V) (hi : comp i0 α.1 = i) :
    ∃ w : (parentGraph (par i0)).Walk α (hub i), ∀ v ∈ w.support, v = α ∨ v = hub i := by
  obtain ⟨a, ha⟩ := α
  rcases a with k | k | k | i' | i' | ⟨i', h⟩ | j | i' | ⟨i', k, hik⟩ | ⟨i', j, h⟩ | ⟨k, j⟩ <;>
    simp [isAtom_iff, isAtomE] at ha <;> simp only [comp] at hi <;> subst hi
  · refine ⟨.nil, fun v hv => Or.inl ?_⟩
    exact List.mem_singleton.mp hv
  · have hadj : (parentGraph (par i0)).Adj (⟨E.lp i' k hik, trivial⟩ : W arc) (hub i') := by
      rw [parentGraph_adj]
      refine ⟨fun h => ?_, Or.inl rfl⟩
      have := congrArg Subtype.val h
      simp [hub] at this
    refine ⟨.cons hadj .nil, fun v hv => ?_⟩
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem acyclic [Finite V] [Nonempty V] : Acyclic (E arc) := by
  classical
  obtain i0 : V := Classical.arbitrary V
  have hfin : Finite (W arc) := by
    -- the atoms are in bijection with `V ⊕ V × V` (up to a subset)
    let f : W arc → V ⊕ (V × V) := fun α =>
      match α with
      | ⟨.br i, _⟩ => .inl i
      | ⟨.lp i k _, _⟩ => .inr (i, k)
      | _ => .inl i0
    refine Finite.of_injective f ?_
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    cases a <;> simp [isAtom_iff, isAtomE] at ha <;> cases b <;> simp [isAtom_iff, isAtomE] at hb <;>
      simp_all [f]
  have hrank : ∀ v : W arc, v ≠ hub i0 → rank i0 (par i0 v) < rank i0 v := by
    rintro ⟨a, ha⟩ hne
    rcases a with k | k | k | i | i | ⟨i, h⟩ | j | i | ⟨i, k, hik⟩ | ⟨i, j, h⟩ | ⟨k, j⟩ <;>
      simp [isAtom_iff, isAtomE] at ha
    · have : i ≠ i0 := fun h => hne (by subst h; rfl)
      simp [par, rank, hub, this]
    · simp [par, rank, hub]; split_ifs <;> omega
  refine ⟨parentGraph (par i0), parentGraph_isTree (par i0) (rank i0) (hub i0) rfl ?_, ?_⟩
  · exact hrank
  · intro α α' β p hp hβ x hx
    have hT := parentGraph_isTree (par i0) (rank i0) (hub i0) rfl hrank
    have h1 := atomVars_sub i0 α hx.1
    have h2 := atomVars_sub i0 α' hx.2
    have hc : comp i0 α.1 = comp i0 α'.1 := by
      rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> simp at h2 <;> exact h2
    obtain ⟨w1, hw1⟩ := walk_to_hub i0 α _ rfl
    obtain ⟨w2, hw2⟩ := walk_to_hub i0 α' _ hc.symm
    have hsub := IsAcyclic.support_subset hT.isAcyclic p hp (w1.append w2.reverse) hβ
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
      List.mem_reverse] at hsub
    rcases hsub with hb | hb
    · rcases hw1 β hb with rfl | rfl
      · exact hx.1
      · exact hub_vars _ h1
    · rcases hw2 β hb with rfl | rfl
      · exact hx.2
      · exact hub_vars _ h1

variable (arc) in
theorem msCount_E [Finite V] [Nonempty V] :
    msCount (E arc) = Nat.card V + Nat.card (Covers arc) := by
  rw [msCount, ite_eq_left acyclic, ← card_minSup]

end Model

end Proof
