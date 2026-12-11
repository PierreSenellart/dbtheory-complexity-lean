import Proof.Sem
import Proof.Pump
import Spec

/-!
# Derivations stay in a polynomial window

The derivation graph of `Proof.Sem` is invariant under shifts of the timestamp far
from `tem(D)` (property (48) of the full version), its reachable states form a set
of polynomial size, and so by the pumping lemma (`Proof.pump_upper`) an accepting
path, if any, can be found within a window of polynomial size around `tem(D)`
(Lemma 22 of the full version).
-/

namespace Proof

open Problem Relation

set_option autoImplicit false

/-! ## Paths as functions -/

section Paths

variable {α : Type*} {R : α → α → Prop}

theorem rtg_of_path {L : ℕ} {f : ℕ → α} (h : IsPath R L f) : ReflTransGen R (f 0) (f L) := by
  induction L with
  | zero => exact ReflTransGen.refl
  | succ L ih => exact (ih fun i hi => h i (by omega)).tail (h L (by omega))

theorem path_of_rtg {a b : α} (h : ReflTransGen R a b) :
    ∃ L f, f 0 = a ∧ f L = b ∧ IsPath R L f := by
  induction h with
  | refl => exact ⟨0, fun _ => a, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | @tail c d _ hcd ih =>
    obtain ⟨L, f, h0, hL, hp⟩ := ih
    refine ⟨L + 1, fun i => if i ≤ L then f i else d, by simp [h0], by simp, fun i hi => ?_⟩
    by_cases h : i + 1 ≤ L
    · simp only [h, if_true, show i ≤ L by omega]; exact hp i (by omega)
    · have : i = L := by omega
      subst this
      simp only [le_refl, if_true, show ¬ i + 1 ≤ i by omega, if_false, hL]
      exact hcd

end Paths

section Window

variable (π : Program) (D : TemporalDB)

/-- An upper bound on the number of operators in front of a body atom. -/
def opsBound : ℕ := (π.map fun r => (r.body.map fun b => b.ops.length).sum).sum

theorem ops_le {r : Rule} (hr : r ∈ π) {b : TAtom} (hb : b ∈ r.body) :
    b.ops.length ≤ opsBound π := by
  have h1 : b.ops.length ≤ (r.body.map fun b => b.ops.length).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨b, hb, rfl⟩)
  have h2 : (r.body.map fun b => b.ops.length).sum ≤ opsBound π :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨r, hr, rfl⟩)
  omega

/-- The first and last timestamps of `D`. -/
abbrev lo : ℤ := D.start
abbrev hi : ℤ := D.start + D.slices.length - 1

variable {π D}

theorem holds_time {x : ℤ} {a : GroundAtom} (h : D.Holds x a) : lo D ≤ x ∧ x ≤ hi D := by
  obtain ⟨i, S, hS, rfl, -⟩ := h
  have := (List.getElem?_eq_some_iff.mp hS).1
  simp only [lo, hi]
  constructor <;> omega

theorem evalOps_right {K : ℕ} (os : List TOp) (hK : os.length ≤ K) {x x' : ℤ}
    (hx : hi D + K < x) (hx' : hi D + K < x') (a : GroundAtom) :
    evalOps D.Holds os x a ↔ evalOps D.Holds os x' a := by
  rw [evalOps_iff, evalOps_iff]
  have hb := nf_bound os
  rw [abs_le] at hb
  rcases h : nf os with ⟨k, n⟩
  rw [h] at hb
  simp only at hb
  cases k <;> simp only [InS]
  · constructor <;> rintro ⟨y, rfl, hy⟩ <;> have := (holds_time hy).2 <;> omega
  · constructor <;> rintro ⟨y, h1, hy⟩ <;> have := (holds_time hy).2 <;> omega
  · constructor <;> rintro ⟨y, -, hy⟩ <;> exact ⟨y, by have := (holds_time hy).2; omega, hy⟩

theorem evalOps_left {K : ℕ} (os : List TOp) (hK : os.length ≤ K) {x x' : ℤ}
    (hx : x < lo D - K) (hx' : x' < lo D - K) (a : GroundAtom) :
    evalOps D.Holds os x a ↔ evalOps D.Holds os x' a := by
  rw [evalOps_iff, evalOps_iff]
  have hb := nf_bound os
  rw [abs_le] at hb
  rcases h : nf os with ⟨k, n⟩
  rw [h] at hb
  simp only at hb
  cases k <;> simp only [InS]
  · constructor <;> rintro ⟨y, rfl, hy⟩ <;> have := (holds_time hy).1 <;> omega
  · constructor <;> rintro ⟨y, -, hy⟩ <;> exact ⟨y, by have := (holds_time hy).1; omega, hy⟩
  · constructor <;> rintro ⟨y, h1, hy⟩ <;> have := (holds_time hy).1 <;> omega

/-- Far from `tem(D)`, whether a rule fires does not depend on the timestamp. -/
theorem fires_far {r : Rule} (hr : r ∈ π) {ν : ℕ → ℕ} {x x' : ℤ}
    (h : (hi D + opsBound π < x ∧ hi D + opsBound π < x') ∨
      (x < lo D - opsBound π ∧ x' < lo D - opsBound π)) :
    Fires π D r ν x ↔ Fires π D r ν x' := by
  unfold Fires
  refine and_congr_right' (and_congr_right' (forall₂_congr fun b hb => imp_congr_right fun _ => ?_))
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact evalOps_right b.ops (ops_le π hr hb) h1 h2 _
  · exact evalOps_left b.ops (ops_le π hr hb) h1 h2 _

/-! ## Steps, unfolded -/

variable (π D) in
/-- The steps of the derivation graph, as a proposition on the two nodes. -/
def StepP (u v : Nd) : Prop :=
  match u.1, v.1 with
  | .goal g, .pend k n g' => v.2 = u.2 ∧ ∃ r ∈ π, ∃ (ν : ℕ → ℕ) (b : TAtom), b ∈ r.body ∧
      IsIDB π b.atom.rel ∧ Fires π D r ν u.2 ∧ g = r.head.ground ν ∧
      k = (conv (nf b.ops)).1 ∧ n = (conv (nf b.ops)).2 ∧ g' = b.atom.ground ν
  | .pend _ n g, .goal g' => n = 0 ∧ g' = g ∧ v.2 = u.2
  | .pend k n g, .pend k' n' g' => k' = k ∧ g' = g ∧
      ((0 < n ∧ n' = n - 1 ∧ v.2 = u.2 + 1) ∨ (n < 0 ∧ n' = n + 1 ∧ v.2 = u.2 - 1) ∨
        (n = 0 ∧ n' = 0 ∧ (k = .aft ∨ k = .all) ∧ v.2 = u.2 + 1) ∨
        (n = 0 ∧ n' = 0 ∧ (k = .bef ∨ k = .all) ∧ v.2 = u.2 - 1))
  | .goal _, .goal _ => False

theorem step_iff (u v : Nd) : Step π D u v ↔ StepP π D u v := by
  constructor
  · intro h
    cases h with
    | fire hr hb hi hf => exact ⟨rfl, _, hr, _, _, hb, hi, hf, rfl, rfl, rfl, rfl⟩
    | land => exact ⟨rfl, rfl, rfl⟩
    | up hn => exact ⟨rfl, rfl, Or.inl ⟨hn, rfl, rfl⟩⟩
    | down hn => exact ⟨rfl, rfl, Or.inr (Or.inl ⟨hn, rfl, rfl⟩)⟩
    | fwd hk => exact ⟨rfl, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hk, rfl⟩))⟩
    | bwd hk => exact ⟨rfl, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hk, rfl⟩))⟩
  · obtain ⟨s, x⟩ := u
    obtain ⟨s', x'⟩ := v
    cases s <;> cases s' <;> simp only [StepP]
    · exact False.elim
    · rintro ⟨rfl, r, hr, ν, b, hb, hi, hf, rfl, rfl, rfl, rfl⟩
      exact Step.fire hr hb hi hf
    · rintro ⟨rfl, rfl, rfl⟩
      exact Step.land
    · rintro ⟨rfl, rfl, h | h | h | h⟩
      · obtain ⟨hn, rfl, rfl⟩ := h; exact Step.up hn
      · obtain ⟨hn, rfl, rfl⟩ := h; exact Step.down hn
      · obtain ⟨rfl, rfl, hk, rfl⟩ := h; exact Step.fwd hk
      · obtain ⟨rfl, rfl, hk, rfl⟩ := h; exact Step.bwd hk

theorem step_unit {u v : Nd} (h : Step π D u v) : v.2 ≤ u.2 + 1 ∧ u.2 ≤ v.2 + 1 := by
  cases h <;> constructor <;> omega

theorem step_far {p p' : St} {x x' d : ℤ}
    (h : (hi D + opsBound π < x ∧ hi D + opsBound π < x') ∨
      (x < lo D - opsBound π ∧ x' < lo D - opsBound π)) :
    Step π D (p, x) (p', x + d) ↔ Step π D (p, x') (p', x' + d) := by
  rw [step_iff, step_iff]
  cases p <;> cases p' <;> simp only [StepP]
  · constructor
    · rintro ⟨h1, r, hr, ν, b, hb, hi, hf, rest⟩
      exact ⟨by omega, r, hr, ν, b, hb, hi, (fires_far hr h).mp hf, rest⟩
    · rintro ⟨h1, r, hr, ν, b, hb, hi, hf, rest⟩
      exact ⟨by omega, r, hr, ν, b, hb, hi, (fires_far hr h).mpr hf, rest⟩
  · constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2, by omega⟩
  · constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, h2, ?_⟩ <;>
      rcases h3 with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
      first
        | exact Or.inl ⟨a1, a2, by omega⟩
        | exact Or.inr (Or.inl ⟨a1, a2, by omega⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨a1, a2, a3, by omega⟩))
        | exact Or.inr (Or.inr (Or.inr ⟨a1, a2, a3, by omega⟩))

theorem acc_far {p : St} {x x' : ℤ}
    (h : (hi D + opsBound π < x ∧ hi D + opsBound π < x') ∨
      (x < lo D - opsBound π ∧ x' < lo D - opsBound π)) :
    Acc π D (p, x) ↔ Acc π D (p, x') := by
  simp only [Acc]
  constructor <;> rintro ⟨r, hr, ν, h1, h2, h3⟩
  · exact ⟨r, hr, ν, h1, (fires_far hr h).mp h2, h3⟩
  · exact ⟨r, hr, ν, h1, (fires_far hr h).mpr h2, h3⟩

/-! ## The finite set of states -/

/-- The well-formed intensional ground atoms. -/
def GoodG (g : GroundAtom) : Prop :=
  IsIDB π g.rel ∧ (∀ d ∈ g.args, D.InDomain d) ∧ g.args.length = g.rel.arity

variable (π D) in
/-- The well-formed states. -/
def GoodS : St → Prop
  | .goal g => GoodG (π := π) (D := D) g
  | .pend _ n g => GoodG (π := π) (D := D) g ∧ |n| ≤ opsBound π + 1

theorem goodS_step (hwfb : ∀ r ∈ π, ∀ b ∈ r.body, b.atom.args.length = b.atom.rel.arity)
    {u v : Nd} (h : Step π D u v) (hu : GoodS π D u.1) : GoodS π D v.1 := by
  cases h with
  | @fire r ν ℓ b hr hb hi hf =>
    refine ⟨⟨hi, ?_, ?_⟩, ?_⟩
    · intro d hd
      simp only [Atom.ground, List.mem_map] at hd
      obtain ⟨x, hx, rfl⟩ := hd
      exact hf.2.1 b hb x hx
    · simp [Atom.ground, hwfb r hr b hb]
    · have h1 := conv_bound (nf b.ops)
      have h2 := nf_bound b.ops
      have h3 := ops_le π hr hb
      have : ((b.ops.length : ℕ) : ℤ) ≤ (opsBound π : ℤ) := by exact_mod_cast h3
      omega
  | land => exact hu.1
  | up hn =>
    refine ⟨hu.1, ?_⟩
    have := hu.2
    rw [abs_le] at this ⊢
    constructor <;> omega
  | down hn =>
    refine ⟨hu.1, ?_⟩
    have := hu.2
    rw [abs_le] at this ⊢
    constructor <;> omega
  | fwd => exact hu
  | bwd => exact hu

/-- Lists of a given length over a finite set. -/
def lists (S : Finset ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => (S ×ˢ lists S n).image fun p => p.1 :: p.2

theorem mem_lists (S : Finset ℕ) (n : ℕ) (l : List ℕ) :
    l ∈ lists S n ↔ l.length = n ∧ ∀ d ∈ l, d ∈ S := by
  induction n generalizing l with
  | zero =>
    simp only [lists, Finset.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, -⟩; exact List.eq_nil_of_length_eq_zero h
  | succ n ih =>
    simp only [lists, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨⟨d, l'⟩, ⟨hd, hl'⟩, rfl⟩
      rw [ih] at hl'
      refine ⟨by simp [hl'.1], ?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hd
      · exact hl'.2 e he
    · rintro ⟨hl, hS⟩
      cases l with
      | nil => simp at hl
      | cons d l' =>
        refine ⟨⟨d, l'⟩, ⟨hS d (by simp), (ih l').mpr ⟨by simpa using hl, fun e he => hS e
          (by simp [he])⟩⟩, rfl⟩

theorem card_lists (S : Finset ℕ) (n : ℕ) : (lists S n).card ≤ S.card ^ n := by
  induction n with
  | zero => simp [lists]
  | succ n ih =>
    simp only [lists]
    calc ((S ×ˢ lists S n).image fun p => p.1 :: p.2).card ≤ (S ×ˢ lists S n).card :=
          Finset.card_image_le
      _ = S.card * (lists S n).card := Finset.card_product _ _
      _ ≤ S.card * S.card ^ n := Nat.mul_le_mul_left _ ih
      _ = S.card ^ (n + 1) := by ring

variable (π D) in
/-- The intensional relation symbols. -/
def idbF : Finset RelSym := (π.map fun r => r.head.rel).toFinset

theorem mem_idbF {R : RelSym} : R ∈ idbF π ↔ IsIDB π R := by
  simp [idbF, IsIDB]

variable (π) in
/-- An upper bound on the arities of the intensional symbols. -/
def arBound : ℕ := (π.map fun r => r.head.rel.arity).sum

theorem arity_le {R : RelSym} (h : IsIDB π R) : R.arity ≤ arBound π := by
  obtain ⟨r, hr, rfl⟩ := h
  exact List.le_sum_of_mem (List.mem_map.mpr ⟨r, hr, rfl⟩)

variable (π D) in
/-- The active domain, as a finite set. -/
def domF : Finset ℕ := Spec.objsOf D.slices

theorem mem_domF {d : ℕ} : d ∈ domF D ↔ D.InDomain d := Spec.mem_objsOf

variable (π D) in
/-- The well-formed intensional ground atoms, as a finite set. -/
def atomsF : Finset GroundAtom :=
  (idbF π).biUnion fun R => (lists (domF D) R.arity).image fun l => ⟨R, l⟩

theorem mem_atomsF {g : GroundAtom} (h : GoodG (π := π) (D := D) g) : g ∈ atomsF π D := by
  obtain ⟨hi, hd, hl⟩ := h
  simp only [atomsF, Finset.mem_biUnion, Finset.mem_image]
  exact ⟨g.rel, mem_idbF.mpr hi, g.args, (mem_lists _ _ _).mpr ⟨hl, fun d h => mem_domF.mpr
    (hd d h)⟩, rfl⟩

theorem card_atomsF : (atomsF π D).card ≤ (idbF π).card * ((domF D).card + 1) ^ arBound π := by
  unfold atomsF
  refine (Finset.card_biUnion_le).trans ?_
  rw [← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun R hR => ?_
  refine Finset.card_image_le.trans ((card_lists _ _).trans ?_)
  calc (domF D).card ^ R.arity ≤ ((domF D).card + 1) ^ R.arity :=
        Nat.pow_le_pow_left (Nat.le_succ _) _
    _ ≤ ((domF D).card + 1) ^ arBound π :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (arity_le (mem_idbF.mp hR))

/-- The four kinds. -/
def kinds : Finset Kd := {.pt, .aft, .bef, .all}

theorem mem_kinds (k : Kd) : k ∈ kinds := by cases k <;> simp [kinds]

variable (π D) in
/-- The well-formed states, as a finite set. -/
def statesF : Finset St :=
  (atomsF π D).image St.goal ∪
    ((kinds ×ˢ Finset.Icc (-((opsBound π : ℤ) + 1)) ((opsBound π : ℤ) + 1)) ×ˢ atomsF π D).image
      fun p => St.pend p.1.1 p.1.2 p.2

theorem mem_statesF {s : St} (h : GoodS π D s) : s ∈ statesF π D := by
  simp only [statesF, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
  cases s with
  | goal g => exact Or.inl ⟨g, mem_atomsF h, rfl⟩
  | pend k n g =>
    refine Or.inr ⟨((k, n), g), ⟨⟨mem_kinds k, ?_⟩, mem_atomsF h.1⟩, rfl⟩
    have := h.2
    rw [abs_le] at this
    exact this

variable (π) in
/-- The constant in the bound on the number of states. -/
def stConst : ℕ := (1 + 4 * (2 * opsBound π + 3)) * (idbF π).card

theorem card_statesF :
    (statesF π D).card ≤ stConst π * ((domF D).card + 1) ^ arBound π := by
  unfold statesF stConst
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := (Finset.card_image_le (s := atomsF π D) (f := St.goal))
  have h2 := Finset.card_image_le (s := (kinds ×ˢ Finset.Icc (-((opsBound π : ℤ) + 1))
    ((opsBound π : ℤ) + 1)) ×ˢ atomsF π D) (f := fun p => St.pend p.1.1 p.1.2 p.2)
  rw [Finset.card_product, Finset.card_product, Int.card_Icc] at h2
  have hk : kinds.card ≤ 4 := Finset.card_le_four
  have hI : (((opsBound π : ℤ) + 1 + 1 - -((opsBound π : ℤ) + 1))).toNat = 2 * opsBound π + 3 := by
    omega
  rw [hI] at h2
  have ha := card_atomsF (π := π) (D := D)
  calc _ ≤ (atomsF π D).card + kinds.card * (2 * opsBound π + 3) * (atomsF π D).card := by omega
    _ ≤ (atomsF π D).card + 4 * (2 * opsBound π + 3) * (atomsF π D).card := by gcongr
    _ = (1 + 4 * (2 * opsBound π + 3)) * (atomsF π D).card := by ring
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ ha

/-! ## The window -/

variable (π D) in
/-- The bound of the pumping lemma for `D`. -/
def winB : ℕ := (statesF π D).card ^ 2 + (statesF π D).card

variable (π D) in
/-- Steps between well-formed nodes within the window of half-width `W` around `tem(D)`. -/
def StepW (W : ℕ) (u v : Nd) : Prop :=
  Step π D u v ∧ GoodS π D u.1 ∧ GoodS π D v.1 ∧
    lo D - W ≤ u.2 ∧ u.2 ≤ hi D + W ∧ lo D - W ≤ v.2 ∧ v.2 ≤ hi D + W

variable (hwfb : ∀ r ∈ π, ∀ b ∈ r.body, b.atom.args.length = b.atom.rel.arity)

include hwfb in
theorem good_path {L : ℕ} {f : ℕ → Nd} (hp : IsPath (Step π D) L f) (h0 : GoodS π D (f 0).1) :
    ∀ i ≤ L, GoodS π D (f i).1 := by
  intro i hi
  induction i with
  | zero => exact h0
  | succ i ih => exact goodS_step hwfb (hp i (by omega)) (ih (by omega))

include hwfb in
/-- **The window lemma** (Lemma 22 of the full version): an accepting path from a node of
`tem(D)` can be found within the window of half-width `opsBound π + winB π D`. -/
theorem derivable_window {u₀ : Nd} (hu₀ : GoodS π D u₀.1) (hlo : lo D ≤ u₀.2)
    (hhi : u₀.2 ≤ hi D) (h : Derivable π D u₀) :
    ∃ v, ReflTransGen (StepW π D (opsBound π + winB π D)) u₀ v ∧ Acc π D v := by
  classical
  obtain ⟨v, hr, hacc⟩ := h
  have hex : ∃ L, ∃ f : ℕ → Nd, f 0 = u₀ ∧ IsPath (Step π D) L f ∧ Acc π D (f L) := by
    obtain ⟨L, f, h0, hL, hp⟩ := path_of_rtg hr
    exact ⟨L, f, h0, hp, hL ▸ hacc⟩
  set L := Nat.find hex
  obtain ⟨f, hf0, hfp, hfA⟩ := Nat.find_spec hex
  have hminL : ∀ L' < L, ∀ g : ℕ → Nd, g 0 = f 0 → IsPath (Step π D) L' g →
      Acc π D (g L') → False := by
    intro L' hL' g hg0 hgp hgA
    exact Nat.find_min hex hL' ⟨g, hg0.trans hf0, hgp, hgA⟩
  have hgood := good_path hwfb hfp (hf0 ▸ hu₀)
  have hQ : ∀ i ≤ L, (f i).1 ∈ statesF π D := fun i hi => mem_statesF (hgood i hi)
  set K := opsBound π
  -- upper bound
  have hup := pump_upper (Step π D) (Acc π D) (statesF π D) (hi D + K)
    (fun a b h => (step_unit h).1) (fun a b h => (step_unit h).2)
    (fun p p' x x' d h1 h2 => step_far (Or.inl ⟨h1, h2⟩))
    (fun p x x' h1 h2 => acc_far (Or.inl ⟨h1, h2⟩))
    L f hfp hfA (by rw [hf0]; omega) hQ hminL
  -- lower bound, by reflection
  let rf : Nd → Nd := fun u => (u.1, -u.2)
  have hdown := pump_upper (fun u v => Step π D (rf u) (rf v)) (fun u => Acc π D (rf u))
    (statesF π D) (-(lo D - K))
    (fun a b h => by have := (step_unit h).2; simp only [rf] at this; omega)
    (fun a b h => by have := (step_unit h).1; simp only [rf] at this; omega)
    (fun p p' x x' d h1 h2 => by
      simp only [rf, neg_add]
      exact step_far (Or.inr ⟨by omega, by omega⟩))
    (fun p x x' h1 h2 => acc_far (Or.inr ⟨by simp only; omega, by simp only; omega⟩))
    L (fun i => rf (f i)) (fun i hi => by
      simp only [rf, neg_neg]; exact hfp i hi) (by simp only [rf, neg_neg]; exact hfA)
    (by simp only [rf]; rw [hf0]; omega) hQ
    (fun L' hL' g hg0 hgp hgA => hminL L' hL' (fun i => rf (g i))
      (by simp only [rf, hg0, neg_neg]) (fun i hi => hgp i hi) hgA)
  refine ⟨f L, ?_, hfA⟩
  rw [← hf0]
  apply rtg_of_path
  intro i hi
  have e1 := hup i (by omega)
  have e2 := hup (i + 1) (by omega)
  have e3 := hdown i (by omega)
  have e4 := hdown (i + 1) (by omega)
  simp only [rf] at e3 e4
  unfold winB
  refine ⟨hfp i hi, hgood i (by omega), hgood (i + 1) hi, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> omega

end Window

end Proof
