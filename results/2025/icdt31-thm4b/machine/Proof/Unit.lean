import Proof.Semantics
import Proof.Window

/-!
# The unit-step derivation graph

The vertices are derivation nodes `C(c̄)` and transit vertices, which walk through the
operator sequence of the IDB atom of a rule one unit of time at a time.
-/

namespace Proof

open Problem

/-! ### Closed form of `Rel` -/

/-- Net shift of the `○`/`○⁻` operators. -/
def nshift : List TOp → ℤ
  | [] => 0
  | TOp.next :: os => nshift os + 1
  | TOp.prev :: os => nshift os - 1
  | _ :: os => nshift os

/-- Number of `◇`. -/
def nfut : List TOp → ℕ
  | [] => 0
  | TOp.future :: os => nfut os + 1
  | _ :: os => nfut os

/-- Number of `◇⁻`. -/
def npast : List TOp → ℕ
  | [] => 0
  | TOp.past :: os => npast os + 1
  | _ :: os => npast os

/-- The closed form of `Rel os t t'` in terms of `δ = t' - t`. -/
def RelC (os : List TOp) (δ : ℤ) : Prop :=
  (nfut os = 0 → npast os = 0 → δ = nshift os) ∧
  (0 < nfut os → npast os = 0 → nshift os + nfut os ≤ δ) ∧
  (nfut os = 0 → 0 < npast os → δ ≤ nshift os - npast os)

theorem rel_iff (os : List TOp) (t t' : ℤ) : Rel os t t' ↔ RelC os (t' - t) := by
  induction os generalizing t with
  | nil => simp [Rel, RelC, nshift, nfut, npast]; omega
  | cons o os ih =>
    cases o with
    | next =>
      simp only [Rel, ih, RelC, nshift, nfut, npast]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> intros <;>
        first | (have := h1 ‹_› ‹_›; omega) | (have := h2 ‹_› ‹_›; omega) |
          (have := h3 ‹_› ‹_›; omega)
    | prev =>
      simp only [Rel, ih, RelC, nshift, nfut, npast]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> intros <;>
        first | (have := h1 ‹_› ‹_›; omega) | (have := h2 ‹_› ‹_›; omega) |
          (have := h3 ‹_› ‹_›; omega)
    | future =>
      simp only [Rel, ih, RelC, nshift, nfut, npast]
      constructor
      · rintro ⟨s, hs, h1, h2, h3⟩
        refine ⟨fun h => absurd h (by omega), fun _ hp => ?_, fun h => absurd h (by omega)⟩
        rcases Nat.eq_zero_or_pos (nfut os) with hf | hf
        · have := h1 hf hp; omega
        · have := h2 hf hp; omega
      · rintro ⟨-, h2, -⟩
        by_cases hp : npast os = 0
        · have h2 := h2 (by omega) hp
          rcases Nat.eq_zero_or_pos (nfut os) with hf | hf
          · refine ⟨t' - nshift os, by omega, fun _ _ => by omega, fun h => absurd hf (by omega),
              fun _ h => absurd hp (by omega)⟩
          · refine ⟨t + 1, by omega, fun h => absurd hf (by omega), fun _ _ => by omega,
              fun h => absurd hf (by omega)⟩
        · refine ⟨max (t + 1) (t' - nshift os + npast os), by omega, fun _ h => absurd h hp,
            fun _ h => absurd h hp, fun _ _ => by omega⟩
    | past =>
      simp only [Rel, ih, RelC, nshift, nfut, npast]
      constructor
      · rintro ⟨s, hs, h1, h2, h3⟩
        refine ⟨fun _ h => absurd h (by omega), fun _ h => absurd h (by omega), fun hf _ => ?_⟩
        rcases Nat.eq_zero_or_pos (npast os) with hp | hp
        · have := h1 hf hp; omega
        · have := h3 hf hp; omega
      · rintro ⟨-, -, h3⟩
        by_cases hf : nfut os = 0
        · have h3 := h3 hf (by omega)
          rcases Nat.eq_zero_or_pos (npast os) with hp | hp
          · refine ⟨t' - nshift os, by omega, fun _ _ => by omega, fun h => absurd hf (by omega),
              fun _ h => absurd hp (by omega)⟩
          · refine ⟨t - 1, by omega, fun _ h => absurd hp (by omega), fun h => absurd hf (by omega),
              fun _ _ => by omega⟩
        · refine ⟨min (t - 1) (t' - nshift os - nfut os), by omega, fun h => absurd h hf,
            fun _ _ => by omega, fun h => absurd h hf⟩

/-! ### The unit-step graph -/

/-- Vertices: derivation nodes, and transit vertices `(k, j, i, d̄, loop)` at the operator `i`
of the body atom `j` of the rule `k`, whose IDB atom will be `R(d̄)`. -/
inductive Vx
  | node (C : RelSym) (c : List ℕ)
  | tr (k j i : ℕ) (d : List ℕ) (loop : Bool)
  deriving DecidableEq

variable (π : Program) (D : TemporalDB)

/-- The operator `i` of the body atom `j` of the rule `k`. -/
def opAt (k j i : ℕ) : Option TOp := do
  let r ← π[k]?
  let b ← r.body[j]?
  b.ops[i]?

/-- The transit moves inside an operator sequence, with time difference `δ`. -/
def TrStep : Option TOp → Bool → ℕ → Bool → ℕ → ℤ → Prop
  | some TOp.next, false, i, m', i', δ => i' = i + 1 ∧ m' = false ∧ δ = 1
  | some TOp.prev, false, i, m', i', δ => i' = i + 1 ∧ m' = false ∧ δ = -1
  | some TOp.future, false, i, m', i', δ => i' = i ∧ m' = true ∧ δ = 1
  | some TOp.past, false, i, m', i', δ => i' = i ∧ m' = true ∧ δ = -1
  | some TOp.future, true, i, m', i', δ =>
      (i' = i ∧ m' = true ∧ δ = 1) ∨ (i' = i + 1 ∧ m' = false ∧ δ = 0)
  | some TOp.past, true, i, m', i', δ =>
      (i' = i ∧ m' = true ∧ δ = -1) ∨ (i' = i + 1 ∧ m' = false ∧ δ = 0)
  | _, _, _, _, _, _ => False

/-- Entering the operator sequence of the IDB atom `j` of the rule `k` from `C(c̄)` at `τ`. -/
def EnterOK (C : RelSym) (c : List ℕ) (k j : ℕ) (d : List ℕ) (τ : ℤ) : Prop :=
  ∃ r b, π[k]? = some r ∧ r.body[j]? = some b ∧ IsIDB π b.atom.rel ∧ r.head.rel = C ∧
    ∃ ν, r.head.args.map ν = c ∧ DomOK D r ν ∧ EdbOK π D r ν τ ∧ b.atom.args.map ν = d

/-- Leaving the operator sequence (of length `i`) to the IDB atom `C(…)`. -/
def LeaveOK (k j i : ℕ) (C : RelSym) : Prop :=
  ∃ r b, π[k]? = some r ∧ r.body[j]? = some b ∧ IsIDB π b.atom.rel ∧ b.ops.length = i ∧
    b.atom.rel = C

/-- The unit-step graph. -/
def U : Vx × ℤ → Vx × ℤ → Prop
  | (.node C c, τ), (.tr k j i d m, τ') =>
      i = 0 ∧ m = false ∧ τ' = τ ∧ EnterOK π D C c k j d τ
  | (.tr k j i d m, τ), (.tr k' j' i' d' m', τ') =>
      k' = k ∧ j' = j ∧ d' = d ∧ TrStep (opAt π k j i) m i m' i' (τ' - τ)
  | (.tr k j i d m, τ), (.node C c, τ') =>
      m = false ∧ τ' = τ ∧ c = d ∧ LeaveOK π k j i C
  | (.node _ _, _), (.node _ _, _) => False

/-- The targets: initialization nodes. -/
def Base : Vx × ℤ → Prop
  | (.node C c, τ) => Init π D (C, c, τ)
  | _ => False

variable {π D}

/-! ### Soundness: paths to targets give derivations -/

/-- The meaning of a vertex: what it guarantees about derivability. -/
def Good (π : Program) (D : TemporalDB) : Vx × ℤ → Prop
  | (.node C c, τ) => Der π D τ ⟨C, c⟩
  | (.tr k j i d m, τ) => ∃ r b, π[k]? = some r ∧ r.body[j]? = some b ∧
      ∃ τ', Der π D τ' ⟨b.atom.rel, d⟩ ∧
        (m = false → Rel (b.ops.drop i) τ τ') ∧
        (m = true → ∃ σ, ((b.ops[i]? = some TOp.future ∧ τ ≤ σ) ∨
          (b.ops[i]? = some TOp.past ∧ σ ≤ τ)) ∧ Rel (b.ops.drop (i + 1)) σ τ')

theorem opAt_eq {k j i : ℕ} {r : Rule} {b : TAtom} (hr : π[k]? = some r)
    (hb : r.body[j]? = some b) : opAt π k j i = b.ops[i]? := by
  simp [opAt, hr, hb]

theorem drop_eq_cons {os : List TOp} {i : ℕ} {o : TOp} (h : os[i]? = some o) :
    os.drop i = o :: os.drop (i + 1) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.drop_eq_getElem_cons hi

theorem good_base {x : Vx × ℤ} (h : Base π D x) : Good π D x := by
  obtain ⟨v, τ⟩ := x
  cases v with
  | tr => exact absurd h id
  | node C c =>
    obtain ⟨r, hr, ν, h1, h2, ⟨hh, hb⟩, hedb, hno⟩ := h
    have := Der.mk (π := π) (D := D) r hr τ ν hh hb (fun _ => 0)
      (fun b hbm hI => absurd hI (hno b hbm)) (fun b hbm hI => absurd hI (hno b hbm)) hedb
    simpa [Good, Atom.ground, h1, h2] using this

theorem good_back (hlin : ∀ r ∈ π, r.IsLinear π) {x y : Vx × ℤ} (hxy : U π D x y)
    (hy : Good π D y) : Good π D x := by
  obtain ⟨v, τ⟩ := x
  obtain ⟨w, τ'⟩ := y
  cases v with
  | node C c =>
    cases w with
    | node => exact absurd hxy id
    | tr k j i d m =>
      obtain ⟨rfl, rfl, hτ, r, b, hr, hb, hI, hC, ν, hc, ⟨hh, hbd⟩, hedb, hd⟩ := hxy
      subst τ'
      obtain ⟨r', b', hr', hb', τ'', hder, hrel, -⟩ := hy
      rw [hr] at hr'; cases hr'
      rw [hb] at hb'; cases hb'
      have hbm : b ∈ r.body := List.mem_of_getElem? hb
      have hrm : r ∈ π := List.mem_of_getElem? hr
      have := Der.mk (π := π) (D := D) r hrm τ ν hh hbd (fun _ => τ'')
        (fun b' hbm' hI' => by
          rw [idb_unique (hlin r hrm) hbm' hbm hI' hI]; simpa using hrel rfl)
        (fun b' hbm' hI' => by
          rw [idb_unique (hlin r hrm) hbm' hbm hI' hI]
          simpa [Atom.ground, hd] using hder) hedb
      simpa [Good, Atom.ground, hC, hc] using this
  | tr k j i d m =>
    cases w with
    | node C c =>
      obtain ⟨rfl, hτ, rfl, r, b, hr, hb, hI, hlen, hC⟩ := hxy
      subst τ'
      refine ⟨r, b, hr, hb, τ, by simpa [Good, hC] using hy, fun _ => ?_, fun h => absurd h (by simp)⟩
      rw [← hlen, List.drop_length]; rfl
    | tr k' j' i' d' m' =>
      obtain ⟨rfl, rfl, rfl, hst⟩ := hxy
      obtain ⟨r, b, hr, hb, τ'', hder, hrel, hloop⟩ := hy
      refine ⟨r, b, hr, hb, τ'', hder, ?_⟩
      rw [opAt_eq hr hb] at hst
      rcases ho : b.ops[i]? with _ | o
      · rw [ho] at hst; simp [TrStep] at hst
      rw [ho] at hst
      cases m <;> cases o <;> simp only [TrStep] at hst
      · obtain ⟨rfl, rfl, hδ⟩ := hst
        refine ⟨fun _ => ?_, fun h => absurd h (by simp)⟩
        rw [drop_eq_cons ho]; simp only [Rel]
        convert hrel rfl using 2; omega
      · obtain ⟨rfl, rfl, hδ⟩ := hst
        refine ⟨fun _ => ?_, fun h => absurd h (by simp)⟩
        rw [drop_eq_cons ho]; simp only [Rel]
        convert hrel rfl using 2; omega
      · obtain ⟨rfl, rfl, hδ⟩ := hst
        refine ⟨fun _ => ?_, fun h => absurd h (by simp)⟩
        obtain ⟨σ, hσ, hrel'⟩ := hloop rfl
        rw [drop_eq_cons ho]
        rcases hσ with ⟨_, hσ⟩ | ⟨h, _⟩
        · exact ⟨σ, by omega, hrel'⟩
        · rw [ho] at h; cases h
      · obtain ⟨rfl, rfl, hδ⟩ := hst
        refine ⟨fun _ => ?_, fun h => absurd h (by simp)⟩
        obtain ⟨σ, hσ, hrel'⟩ := hloop rfl
        rw [drop_eq_cons ho]
        rcases hσ with ⟨h, _⟩ | ⟨_, hσ⟩
        · rw [ho] at h; cases h
        · exact ⟨σ, by omega, hrel'⟩
      · refine ⟨fun h => absurd h (by simp), fun _ => ?_⟩
        rcases hst with ⟨rfl, rfl, hδ⟩ | ⟨rfl, rfl, hδ⟩
        · obtain ⟨σ, hσ, hrel'⟩ := hloop rfl
          refine ⟨σ, ?_, hrel'⟩
          rcases hσ with ⟨_, hσ⟩ | ⟨h, _⟩
          · exact .inl ⟨rfl, by omega⟩
          · rw [ho] at h; cases h
        · exact ⟨τ, .inl ⟨rfl, le_rfl⟩, by convert hrel rfl using 2; omega⟩
      · refine ⟨fun h => absurd h (by simp), fun _ => ?_⟩
        rcases hst with ⟨rfl, rfl, hδ⟩ | ⟨rfl, rfl, hδ⟩
        · obtain ⟨σ, hσ, hrel'⟩ := hloop rfl
          refine ⟨σ, ?_, hrel'⟩
          rcases hσ with ⟨h, _⟩ | ⟨_, hσ⟩
          · rw [ho] at h; cases h
          · exact .inr ⟨rfl, by omega⟩
        · exact ⟨τ, .inr ⟨rfl, le_rfl⟩, by convert hrel rfl using 2; omega⟩

theorem good_of_path (hlin : ∀ r ∈ π, r.IsLinear π) {x y : Vx × ℤ}
    (h : Relation.ReflTransGen (U π D) x y) (hy : Base π D y) : Good π D x := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact good_base hy
  | head hxy _ ih => exact good_back hlin hxy ih

/-! ### Completeness: derivations give paths -/

theorem loop_path {k j i : ℕ} {d : List ℕ} {r : Rule} {b : TAtom} (hr : π[k]? = some r)
    (hb : r.body[j]? = some b) (o : TOp) (ho : b.ops[i]? = some o) (n : ℕ) (τ : ℤ) :
    (o = TOp.future → Relation.ReflTransGen (U π D) (.tr k j i d true, τ)
      (.tr k j i d true, τ + n)) ∧
    (o = TOp.past → Relation.ReflTransGen (U π D) (.tr k j i d true, τ)
      (.tr k j i d true, τ - n)) := by
  induction n with
  | zero => exact ⟨fun _ => by simpa using .refl, fun _ => by simpa using .refl⟩
  | succ n ih =>
    refine ⟨fun hf => (ih.1 hf).tail ?_, fun hp => (ih.2 hp).tail ?_⟩
    · subst hf
      refine ⟨rfl, rfl, rfl, ?_⟩
      rw [opAt_eq hr hb, ho]; left; refine ⟨rfl, rfl, ?_⟩; push_cast; ring
    · subst hp
      refine ⟨rfl, rfl, rfl, ?_⟩
      rw [opAt_eq hr hb, ho]; left; refine ⟨rfl, rfl, ?_⟩; push_cast; ring

theorem walk_path {k j : ℕ} {d : List ℕ} {r : Rule} {b : TAtom} (hr : π[k]? = some r)
    (hb : r.body[j]? = some b) : ∀ n i, i + n = b.ops.length → ∀ τ τ',
      Rel (b.ops.drop i) τ τ' →
      Relation.ReflTransGen (U π D) (.tr k j i d false, τ) (.tr k j b.ops.length d false, τ') := by
  intro n
  induction n with
  | zero =>
    intro i hi τ τ' hrel
    rw [show i = b.ops.length by omega, List.drop_length] at *
    simp only [Rel] at hrel
    subst hrel; exact .refl
  | succ n ih =>
    intro i hi τ τ' hrel
    obtain ⟨o, ho⟩ : ∃ o, b.ops[i]? = some o := ⟨b.ops[i], List.getElem?_eq_getElem (by omega)⟩
    rw [drop_eq_cons ho] at hrel
    have hU : ∀ m' i' δ, TrStep (some o) false i m' i' δ → ∀ τ₁, τ₁ - τ = δ →
        U π D (.tr k j i d false, τ) (.tr k j i' d m', τ₁) := by
      intro m' i' δ hst τ₁ hδ
      refine ⟨rfl, rfl, rfl, ?_⟩
      rw [opAt_eq hr hb, ho, hδ]; exact hst
    have hU' : ∀ i' δ τ₀, TrStep (some o) true i false i' δ → ∀ τ₁, τ₁ - τ₀ = δ →
        U π D (.tr k j i d true, τ₀) (.tr k j i' d false, τ₁) := by
      intro i' δ τ₀ hst τ₁ hδ
      refine ⟨rfl, rfl, rfl, ?_⟩
      rw [opAt_eq hr hb, ho, hδ]; exact hst
    cases o with
    | next =>
      exact Relation.ReflTransGen.head (hU false (i + 1) 1 ⟨rfl, rfl, rfl⟩ (τ + 1) (by ring))
        (ih (i + 1) (by omega) _ _ hrel)
    | prev =>
      exact Relation.ReflTransGen.head (hU false (i + 1) (-1) ⟨rfl, rfl, rfl⟩ (τ - 1) (by ring))
        (ih (i + 1) (by omega) _ _ hrel)
    | future =>
      obtain ⟨σ, hσ, hrel'⟩ := hrel
      have h1 := hU true i 1 ⟨rfl, rfl, rfl⟩ (τ + 1) (by ring)
      have h2 := (loop_path (D := D) (d := d) hr hb TOp.future ho (σ - (τ + 1)).toNat (τ + 1)).1 rfl
      rw [show τ + 1 + ((σ - (τ + 1)).toNat : ℤ) = σ by omega] at h2
      have h3 := hU' (i + 1) 0 σ (.inr ⟨rfl, rfl, rfl⟩) σ (by ring)
      exact Relation.ReflTransGen.head h1 (h2.trans (Relation.ReflTransGen.head h3
        (ih (i + 1) (by omega) _ _ hrel')))
    | past =>
      obtain ⟨σ, hσ, hrel'⟩ := hrel
      have h1 := hU true i (-1) ⟨rfl, rfl, rfl⟩ (τ - 1) (by ring)
      have h2 := (loop_path (D := D) (d := d) hr hb TOp.past ho ((τ - 1) - σ).toNat (τ - 1)).2 rfl
      rw [show τ - 1 - (((τ - 1) - σ).toNat : ℤ) = σ by omega] at h2
      have h3 := hU' (i + 1) 0 σ (.inr ⟨rfl, rfl, rfl⟩) σ (by ring)
      exact Relation.ReflTransGen.head h1 (h2.trans (Relation.ReflTransGen.head h3
        (ih (i + 1) (by omega) _ _ hrel')))

theorem upath_of_step {u u' : Node} (h : Step π D u u') :
    Relation.ReflTransGen (U π D) (.node u.1 u.2.1, u.2.2) (.node u'.1 u'.2.1, u'.2.2) := by
  obtain ⟨r, hr, ν, h1, h2, hdom, hedb, b, hbm, hI, h3, h4, h5⟩ := h
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hr
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hbm
  have e1 : U π D (.node u.1 u.2.1, u.2.2) (.tr k j 0 u'.2.1 false, u.2.2) :=
    ⟨rfl, rfl, rfl, r, b, hk, hj, hI, h1, ν, h2, hdom, hedb, h4⟩
  have e2 := walk_path (D := D) (d := u'.2.1) hk hj b.ops.length 0 (by omega) u.2.2 u'.2.2
    (by simpa using h5)
  have e3 : U π D (.tr k j b.ops.length u'.2.1 false, u'.2.2) (.node u'.1 u'.2.1, u'.2.2) :=
    ⟨rfl, rfl, rfl, r, b, hk, hj, hI, rfl, h3⟩
  exact Relation.ReflTransGen.head e1 (e2.tail e3)

theorem upath_of_der {ℓ : ℤ} {a : GroundAtom} (h : Der π D ℓ a) :
    ∃ y, Relation.ReflTransGen (U π D) (.node a.rel a.args, ℓ) y ∧ Base π D y := by
  obtain ⟨u, hu, hinit⟩ := path_of_der h
  refine ⟨(.node u.1 u.2.1, u.2.2), ?_, hinit⟩
  clear hinit
  induction hu with
  | refl => exact .refl
  | tail _ hst ih => exact ih.trans (upath_of_step hst)

theorem der_iff_upath (hlin : ∀ r ∈ π, r.IsLinear π) (ℓ : ℤ) (C : RelSym) (c : List ℕ) :
    Der π D ℓ ⟨C, c⟩ ↔
      ∃ y, Relation.ReflTransGen (U π D) (.node C c, ℓ) y ∧ Base π D y :=
  ⟨upath_of_der, fun ⟨_, hy, hb⟩ => good_of_path hlin hy hb⟩

/-! ### Shift invariance far from the data -/

theorem nshift_bounds (os : List TOp) :
    nshift os + nfut os + npast os ≤ os.length ∧ -nshift os + nfut os + npast os ≤ os.length := by
  induction os with
  | nil => simp [nshift, nfut, npast]
  | cons o os ih => cases o <;> simp [nshift, nfut, npast] <;> omega

theorem relC_neg (os : List TOp) {δ : ℤ} (hδ : δ < -(os.length : ℤ)) :
    RelC os δ ↔ 0 < npast os := by
  have := nshift_bounds os
  simp only [RelC]
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_contra hp
    rcases Nat.eq_zero_or_pos (nfut os) with hf | hf
    · have := h1 hf (by omega); omega
    · have := h2 hf (by omega); omega
  · intro hp
    refine ⟨fun _ h => absurd h (by omega), fun _ h => absurd h (by omega), fun _ _ => by omega⟩

theorem relC_pos (os : List TOp) {δ : ℤ} (hδ : (os.length : ℤ) < δ) :
    RelC os δ ↔ 0 < nfut os := by
  have := nshift_bounds os
  simp only [RelC]
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_contra hf
    rcases Nat.eq_zero_or_pos (npast os) with hp | hp
    · have := h1 (by omega) hp; omega
    · have := h3 (by omega) hp; omega
  · intro hf
    refine ⟨fun h => absurd h (by omega), fun _ _ => by omega, fun h => absurd h (by omega)⟩

/-- The last timestamp of the data. -/
def _root_.Problem.TemporalDB.last (D : TemporalDB) : ℤ := D.start + D.slices.length - 1

theorem holds_range {D : TemporalDB} {t : ℤ} {a : GroundAtom} (h : D.Holds t a) :
    D.start ≤ t ∧ t ≤ D.last := by
  obtain ⟨i, S, hS, rfl, -⟩ := h
  have := (List.getElem?_eq_some_iff.1 hS).1
  simp only [Problem.TemporalDB.last]; omega

theorem evalOps_shift_right {D : TemporalDB} (os : List TOp) (a : GroundAtom) {t : ℤ}
    (ht : D.last + os.length < t) :
    evalOps (dbI D) os t a ↔ evalOps (dbI D) os (t + 1) a := by
  simp only [evalOps_iff, rel_iff]
  constructor <;> rintro ⟨t', h1, h2⟩ <;> have := holds_range h2 <;> refine ⟨t', ?_, h2⟩
  · exact (relC_neg os (by omega)).2 ((relC_neg os (by omega)).1 h1)
  · exact (relC_neg os (by omega)).2 ((relC_neg os (by omega)).1 h1)

theorem evalOps_shift_left {D : TemporalDB} (os : List TOp) (a : GroundAtom) {t : ℤ}
    (ht : t < D.start - os.length) :
    evalOps (dbI D) os t a ↔ evalOps (dbI D) os (t - 1) a := by
  simp only [evalOps_iff, rel_iff]
  constructor <;> rintro ⟨t', h1, h2⟩ <;> have := holds_range h2 <;> refine ⟨t', ?_, h2⟩
  · exact (relC_pos os (by omega)).2 ((relC_pos os (by omega)).1 h1)
  · exact (relC_pos os (by omega)).2 ((relC_pos os (by omega)).1 h1)

/-- A bound on the lengths of all operator sequences of `π`. -/
def opsBound (π : Program) : ℕ := (π.flatMap fun r => r.body.map fun b => b.ops.length).sum

theorem ops_le_bound {r : Rule} (hr : r ∈ π) {b : TAtom} (hb : b ∈ r.body) :
    b.ops.length ≤ opsBound π :=
  List.le_sum_of_mem (List.mem_flatMap.2 ⟨r, hr, List.mem_map.2 ⟨b, hb, rfl⟩⟩)

theorem edbOK_shift_right {r : Rule} (hr : r ∈ π) (ν : ℕ → ℕ) {t : ℤ}
    (ht : D.last + opsBound π < t) : EdbOK π D r ν t ↔ EdbOK π D r ν (t + 1) := by
  simp only [EdbOK]
  refine forall₂_congr fun b hb => imp_congr_right fun _ => ?_
  have := ops_le_bound hr hb
  exact evalOps_shift_right _ _ (by omega)

theorem edbOK_shift_left {r : Rule} (hr : r ∈ π) (ν : ℕ → ℕ) {t : ℤ}
    (ht : t < D.start - opsBound π) : EdbOK π D r ν t ↔ EdbOK π D r ν (t - 1) := by
  simp only [EdbOK]
  refine forall₂_congr fun b hb => imp_congr_right fun _ => ?_
  have := ops_le_bound hr hb
  exact evalOps_shift_left _ _ (by omega)

theorem enterOK_shift_right {C : RelSym} {c : List ℕ} {k j : ℕ} {d : List ℕ} {t : ℤ}
    (ht : D.last + opsBound π < t) :
    EnterOK π D C c k j d t ↔ EnterOK π D C c k j d (t + 1) := by
  simp only [EnterOK]
  constructor <;> rintro ⟨r, b, hr, hb, hI, hC, ν, h1, h2, h3, h4⟩ <;>
    refine ⟨r, b, hr, hb, hI, hC, ν, h1, h2, ?_, h4⟩
  · exact (edbOK_shift_right (List.mem_of_getElem? hr) ν ht).1 h3
  · exact (edbOK_shift_right (List.mem_of_getElem? hr) ν ht).2 h3

theorem enterOK_shift_left {C : RelSym} {c : List ℕ} {k j : ℕ} {d : List ℕ} {t : ℤ}
    (ht : t < D.start - opsBound π) :
    EnterOK π D C c k j d t ↔ EnterOK π D C c k j d (t - 1) := by
  simp only [EnterOK]
  constructor <;> rintro ⟨r, b, hr, hb, hI, hC, ν, h1, h2, h3, h4⟩ <;>
    refine ⟨r, b, hr, hb, hI, hC, ν, h1, h2, ?_, h4⟩
  · exact (edbOK_shift_left (List.mem_of_getElem? hr) ν ht).1 h3
  · exact (edbOK_shift_left (List.mem_of_getElem? hr) ν ht).2 h3

theorem init_shift_right {C : RelSym} {c : List ℕ} {t : ℤ} (ht : D.last + opsBound π < t) :
    Init π D (C, c, t) ↔ Init π D (C, c, t + 1) := by
  simp only [Init]
  constructor <;> rintro ⟨r, hr, ν, h1, h2, h3, h4, h5⟩ <;>
    refine ⟨r, hr, ν, h1, h2, h3, ?_, h5⟩
  · exact (edbOK_shift_right hr ν ht).1 h4
  · exact (edbOK_shift_right hr ν ht).2 h4

theorem init_shift_left {C : RelSym} {c : List ℕ} {t : ℤ} (ht : t < D.start - opsBound π) :
    Init π D (C, c, t) ↔ Init π D (C, c, t - 1) := by
  simp only [Init]
  constructor <;> rintro ⟨r, hr, ν, h1, h2, h3, h4, h5⟩ <;>
    refine ⟨r, hr, ν, h1, h2, h3, ?_, h5⟩
  · exact (edbOK_shift_left hr ν ht).1 h4
  · exact (edbOK_shift_left hr ν ht).2 h4

theorem U_shift_right {v w : Vx} {t t' : ℤ} (ht : D.last + opsBound π < t)
    (ht' : D.last + opsBound π < t') :
    U π D (v, t) (w, t') ↔ U π D (v, t + 1) (w, t' + 1) := by
  cases v <;> cases w <;> simp only [U]
  · constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨h1, h2, by omega, ?_⟩
    · exact (enterOK_shift_right ht).1 h4
    · exact (enterOK_shift_right ht).2 h4
  · constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h1, by omega, h3, h4⟩
  · rw [show t' + 1 - (t + 1) = t' - t by ring]

theorem U_shift_left {v w : Vx} {t t' : ℤ} (ht : t < D.start - opsBound π)
    (ht' : t' < D.start - opsBound π) :
    U π D (v, t) (w, t') ↔ U π D (v, t - 1) (w, t' - 1) := by
  cases v <;> cases w <;> simp only [U]
  · constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨h1, h2, by omega, ?_⟩
    · exact (enterOK_shift_left ht).1 h4
    · exact (enterOK_shift_left ht).2 h4
  · constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h1, by omega, h3, h4⟩
  · rw [show t' - 1 - (t - 1) = t' - t by ring]

theorem U_unit {x y : Vx × ℤ} (h : U π D x y) : y.2 ≤ x.2 + 1 ∧ x.2 ≤ y.2 + 1 := by
  obtain ⟨v, t⟩ := x
  obtain ⟨w, t'⟩ := y
  cases v <;> cases w <;> simp only [U] at h
  · obtain ⟨-, -, h, -⟩ := h; simp only; omega
  · obtain ⟨-, h, -⟩ := h; simp only; omega
  · obtain ⟨-, -, -, h⟩ := h
    rename_i k j i d m k' j' i' d' m'
    simp only
    generalize opAt π k j i = o at h
    rcases o with _ | o
    · simp [TrStep] at h
    · cases o <;> cases m <;> simp only [TrStep] at h <;>
        first
        | (rcases h with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> omega)
        | (obtain ⟨-, -, h⟩ := h; omega)

/-! ### A finite set of vertices -/

/-- All lists of length `n` over `xs`. -/
def tuples (xs : List ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => xs.flatMap fun x => (tuples xs n).map (x :: ·)

theorem mem_tuples {xs : List ℕ} {n : ℕ} {l : List ℕ} :
    l ∈ tuples xs n ↔ l.length = n ∧ ∀ x ∈ l, x ∈ xs := by
  induction n generalizing l with
  | zero => simp only [tuples, List.mem_singleton, List.length_eq_zero_iff]; aesop
  | succ n ih =>
    simp only [tuples, List.mem_flatMap, List.mem_map, ih]
    constructor
    · rintro ⟨x, hx, l', ⟨h1, h2⟩, rfl⟩
      exact ⟨by simp [h1], by simp only [List.mem_cons]; rintro y (rfl | hy); exacts [hx, h2 y hy]⟩
    · rintro ⟨h1, h2⟩
      cases l with
      | nil => simp at h1
      | cons x l' =>
        exact ⟨x, h2 x (by simp), l', ⟨by simpa using h1, fun y hy => h2 y (by simp [hy])⟩, rfl⟩

theorem length_tuples (xs : List ℕ) (n : ℕ) : (tuples xs n).length = xs.length ^ n := by
  induction n with
  | zero => simp [tuples]
  | succ n ih =>
    simp only [tuples, List.length_flatMap, List.length_map, ih, List.map_const',
      List.sum_replicate, smul_eq_mul, pow_succ]
    ring

/-- The objects of the database. -/
noncomputable def domList (D : TemporalDB) : List ℕ :=
  (D.slices.flatMap fun S => S.toList.flatMap GroundAtom.args).dedup

theorem mem_domList {D : TemporalDB} {x : ℕ} : x ∈ domList D ↔ D.InDomain x := by
  simp [domList, TemporalDB.InDomain]

/-- A bound on all arities in `π`. -/
def arBound (π : Program) : ℕ :=
  (π.flatMap fun r => r.head.rel.arity :: r.body.map fun b => b.atom.args.length).sum

/-- The number of transit labels of `π`. -/
def trCount (π : Program) : ℕ :=
  (π.flatMap fun r => r.body.map fun b => 2 * (b.ops.length + 1)).sum

/-- The vertices with objects of the database. -/
noncomputable def vlist (π : Program) (D : TemporalDB) : List Vx :=
  (π.flatMap fun r => (tuples (domList D) r.head.rel.arity).map (Vx.node r.head.rel)) ++
  ((List.range π.length).flatMap fun k => (π[k]?).toList.flatMap fun r =>
    (List.range r.body.length).flatMap fun j => (r.body[j]?).toList.flatMap fun b =>
      (List.range (b.ops.length + 1)).flatMap fun i => [false, true].flatMap fun m =>
        (tuples (domList D) b.atom.args.length).map fun d => Vx.tr k j i d m)

noncomputable def vset (π : Program) (D : TemporalDB) : Finset Vx := (vlist π D).toFinset

theorem node_mem_vset {r : Rule} (hr : r ∈ π) {c : List ℕ} (hc : c.length = r.head.rel.arity)
    (hcd : ∀ x ∈ c, D.InDomain x) : Vx.node r.head.rel c ∈ vset π D := by
  simp only [vset, vlist, List.mem_toFinset, List.mem_append, List.mem_flatMap, List.mem_map]
  exact .inl ⟨r, hr, c, mem_tuples.2 ⟨hc, fun x hx => mem_domList.2 (hcd x hx)⟩, rfl⟩

theorem tr_mem_vset {k j i : ℕ} {r : Rule} {b : TAtom} (hr : π[k]? = some r)
    (hb : r.body[j]? = some b) (hi : i ≤ b.ops.length) {d : List ℕ}
    (hd : d.length = b.atom.args.length) (hdd : ∀ x ∈ d, D.InDomain x) (m : Bool) :
    Vx.tr k j i d m ∈ vset π D := by
  simp only [vset, vlist, List.mem_toFinset, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_range, Option.mem_toList]
  refine .inr ⟨k, (List.getElem?_eq_some_iff.1 hr).1, r, hr, j,
    (List.getElem?_eq_some_iff.1 hb).1, b, hb, i, by omega, m, by cases m <;> simp, d,
    mem_tuples.2 ⟨hd, fun x hx => mem_domList.2 (hdd x hx)⟩, rfl⟩

theorem U_closed (hwf : ∀ r ∈ π, r.head.args.length = r.head.rel.arity ∧
      ∀ b ∈ r.body, b.atom.args.length = b.atom.rel.arity)
    {x y : Vx × ℤ} (h : U π D x y) (hx : x.1 ∈ vset π D) : y.1 ∈ vset π D := by
  obtain ⟨v, t⟩ := x
  obtain ⟨w, t'⟩ := y
  cases v with
  | node C c =>
    cases w with
    | node => exact absurd h id
    | tr k j i d m =>
      obtain ⟨rfl, rfl, -, r, b, hr, hb, -, -, ν, -, ⟨-, hdom⟩, -, rfl⟩ := h
      exact tr_mem_vset hr hb (Nat.zero_le _) (by simp)
        (fun x hx => by
          simp only [List.mem_map] at hx
          obtain ⟨y, hy, rfl⟩ := hx
          exact hdom b (List.mem_of_getElem? hb) y hy) false
  | tr k j i d m =>
    -- membership of the source gives the shape of `d`
    have hsrc : ∃ r b, π[k]? = some r ∧ r.body[j]? = some b ∧ i ≤ b.ops.length ∧
        d.length = b.atom.args.length ∧ ∀ x ∈ d, D.InDomain x := by
      simp only [vset, vlist, List.mem_toFinset, List.mem_append, List.mem_flatMap,
        List.mem_map, List.mem_range, Option.mem_toList] at hx
      rcases hx with ⟨_, _, _, _, h⟩ | ⟨k', -, r, hr, j', -, b, hb, i', hi', m', -, d', hd', h⟩
      · cases h
      · cases h
        obtain ⟨h1, h2⟩ := mem_tuples.1 hd'
        exact ⟨r, b, hr, hb, by omega, h1, fun x hx => mem_domList.1 (h2 x hx)⟩
    obtain ⟨r, b, hr, hb, hi, hd, hdd⟩ := hsrc
    cases w with
    | node C c =>
      obtain ⟨rfl, -, rfl, r', b', hr', hb', hI, -, rfl⟩ := h
      rw [hr] at hr'; cases hr'
      rw [hb] at hb'; cases hb'
      obtain ⟨r₀, hr₀, hC⟩ := hI
      rw [← hC]
      refine node_mem_vset hr₀ ?_ hdd
      rw [hC, hd]
      exact ((hwf r (List.mem_of_getElem? hr)).2 b (List.mem_of_getElem? hb))
    | tr k' j' i' d' m' =>
      obtain ⟨rfl, rfl, rfl, hst⟩ := h
      rw [opAt_eq hr hb] at hst
      rcases ho : b.ops[i]? with _ | o
      · rw [ho] at hst; simp [TrStep] at hst
      rw [ho] at hst
      have hlt : i < b.ops.length := (List.getElem?_eq_some_iff.1 ho).1
      have hi' : i' ≤ b.ops.length := by
        cases o <;> cases m <;> simp only [TrStep] at hst <;>
          first
          | (rcases hst with ⟨h, -, -⟩ | ⟨h, -, -⟩ <;> omega)
          | (obtain ⟨h, -, -⟩ := hst; omega)
      exact tr_mem_vset hr hb hi' hd hdd m'

theorem length_range_getElem {α β : Type} (l : List α) (F : ℕ → α → List β) (G : α → ℕ)
    (hF : ∀ k a, a ∈ l → (F k a).length ≤ G a) :
    ((List.range l.length).flatMap fun k => (l[k]?).toList.flatMap (F k)).length ≤
      (l.map G).sum := by
  induction l generalizing F with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [List.getElem?_cons_zero, Option.toList_some, List.flatMap_singleton,
      List.getElem?_cons_succ, List.length_append, List.map_cons, List.sum_cons,
      Nat.succ_eq_add_one]
    have h1 := hF 0 a (by simp)
    have h2 := ih (fun k => F (k + 1)) (fun k b hb => hF (k + 1) b (by simp [hb]))
    omega

theorem length_flatMap_le {α β : Type} (l : List α) (F : α → List β) (G : α → ℕ)
    (hF : ∀ a ∈ l, (F a).length ≤ G a) : (l.flatMap F).length ≤ (l.map G).sum := by
  rw [List.length_flatMap]
  exact List.sum_le_sum fun a ha => hF a ha

theorem pow_le_bound {n : ℕ} (hn : n ≤ arBound π) :
    (domList D).length ^ n ≤ ((domList D).length + 1) ^ arBound π :=
  (Nat.pow_le_pow_left (Nat.le_succ _) n).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hn)

theorem trCount_mul (l : List Rule) (X : ℕ) :
    (l.map fun r => (r.body.map fun b => 2 * (b.ops.length + 1) * X).sum).sum = trCount l * X := by
  induction l with
  | nil => simp [trCount]
  | cons r l ih =>
    simp only [trCount] at ih ⊢
    rw [List.map_cons, List.sum_cons, ih, List.flatMap_cons, List.sum_append, add_mul,
      List.sum_map_mul_right]

theorem length_vlist_le : (vlist π D).length ≤
    (π.length + trCount π) * ((domList D).length + 1) ^ arBound π := by
  set X := ((domList D).length + 1) ^ arBound π with hX
  rw [vlist, List.length_append, Nat.add_mul]
  refine Nat.add_le_add ?_ ?_
  · refine (length_flatMap_le _ _ (fun _ => X) fun r hr => ?_).trans (by simp)
    rw [List.length_map, length_tuples]
    exact pow_le_bound (List.le_sum_of_mem (List.mem_flatMap.2 ⟨r, hr, by simp⟩))
  · refine (length_range_getElem π _
      (fun r => (r.body.map fun b => 2 * (b.ops.length + 1) * X).sum) fun k r hr => ?_).trans
      (le_of_eq ?_)
    · refine length_range_getElem r.body _ _ fun j b hb => ?_
      rw [List.length_flatMap]
      simp only [List.length_flatMap, List.length_map, length_tuples, List.map_const',
        List.sum_replicate, List.length_range, List.length_cons, List.length_nil, smul_eq_mul,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
      have h : (domList D).length ^ b.atom.args.length ≤ X := pow_le_bound (D := D)
        (List.le_sum_of_mem (List.mem_flatMap.2 ⟨r, hr, List.mem_cons_of_mem _
          (List.mem_map.2 ⟨b, hb, rfl⟩)⟩) : b.atom.args.length ≤ arBound π)
      calc (b.ops.length + 1) * ((domList D).length ^ b.atom.args.length +
            (domList D).length ^ b.atom.args.length)
          ≤ (b.ops.length + 1) * (X + X) := Nat.mul_le_mul_left _ (Nat.add_le_add h h)
        _ = 2 * (b.ops.length + 1) * X := by ring
    · exact trCount_mul π X

theorem base_shift_right {v : Vx} {t : ℤ} (ht : D.last + opsBound π < t) :
    Base π D (v, t) ↔ Base π D (v, t + 1) := by
  cases v with
  | node C c => exact init_shift_right ht
  | tr => exact Iff.rfl

theorem base_shift_left {v : Vx} {t : ℤ} (ht : t < D.start - opsBound π) :
    Base π D (v, t) ↔ Base π D (v, t - 1) := by
  cases v with
  | node C c => exact init_shift_left ht
  | tr => exact Iff.rfl

/-- The window `[start - W₁, last + W₂]`. -/
def InWin (D : TemporalDB) (W₁ W₂ : ℤ) (x : Vx × ℤ) : Prop :=
  D.start - W₁ ≤ x.2 ∧ x.2 ≤ D.last + W₂

/-- **Derivability in a bounded window.** -/
theorem der_iff_window (hlin : ∀ r ∈ π, r.IsLinear π)
    (hwf : ∀ r ∈ π, r.head.args.length = r.head.rel.arity ∧
      ∀ b ∈ r.body, b.atom.args.length = b.atom.rel.arity)
    {C : RelSym} {c : List ℕ} {ℓ : ℤ} (hC : Vx.node C c ∈ vset π D) (hℓ1 : D.start ≤ ℓ)
    (hℓ2 : ℓ ≤ D.last) (W₁ W₂ : ℤ)
    (hW₁ : (opsBound π : ℤ) + 1 + (vset π D).card * ((vset π D).card + 1) ≤ W₁)
    (hW₂ : (opsBound π : ℤ) + 1 + (vset π D).card * ((vset π D).card + 1) ≤ W₂) :
    Der π D ℓ ⟨C, c⟩ ↔ ∃ y, Relation.ReflTransGen
      (fun x z => U π D x z ∧ InWin D W₁ W₂ x ∧ InWin D W₁ W₂ z) (.node C c, ℓ) y ∧
        Base π D y := by
  constructor
  · intro h
    obtain ⟨y, hy, hb⟩ := upath_of_der h
    obtain ⟨y', hy', hb'⟩ := Window.window (vset π D) (D.start - opsBound π - 1)
      (D.last + opsBound π + 1) (fun x z h => U_unit h)
      (fun v t w t' ht ht' => U_shift_right (by omega) (by omega))
      (fun v t ht => base_shift_right (by omega))
      (fun v t w t' ht ht' => U_shift_left (by omega) (by omega))
      (fun v t ht => base_shift_left (by omega))
      (fun x z h hx => U_closed hwf h hx) hC (by simp; omega) (by simp; omega) hy hb
    refine ⟨y', Relation.ReflTransGen.mono (fun x z ⟨h1, h2, h3⟩ => ⟨h1, ?_, ?_⟩) _ _ hy', hb'⟩
    · simp only [InWin]; omega
    · simp only [InWin]; omega
  · rintro ⟨y, hy, hb⟩
    exact good_of_path hlin (Relation.ReflTransGen.mono (fun _ _ h => h.1) _ _ hy) hb

end Proof
