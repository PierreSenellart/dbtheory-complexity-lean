import Proof.Grid
import Proof.Bad

/-!
# Bad paths on the grid

A bad path exists iff one exists whose valuations take values in
`(1 / (G * D)) ℕ` (bounded by `(M + 1) / D`), whose delays are such multiples,
and whose successive valuations are region-equivalent (`RegEq`) to the reset of
the delayed previous one.
-/

namespace Proof

open Problem

set_option linter.deprecated false

/-- Guards of a timed CEA are integral at scale `D` below `M`. -/
def GuardsInt (T : Instance) (D M : ℚ) : Prop := ∀ τ ∈ T.trans, GInt D M τ.guard

/-- A bad path on the grid. -/
def GridPath (T : Instance) (D : ℚ) (G M : ℕ) : Prop :=
  ∃ (m : ℕ) (p p' : ℕ → ℕ) (ν : ℕ → Valuation) (τ τ' : ℕ → Transition) (e : ℕ → Event)
    (j : ℕ → ℕ),
    p 0 = T.init ∧ p' 0 = T.init ∧ ν 0 = Valuation.empty ∧
    (∀ k z v, ν k z = some v → ∃ n : ℕ, n ≤ (M + 1) * G ∧ v = n / (G * D)) ∧
    (∀ k ≤ m, τ k ∈ T.trans ∧ τ' k ∈ T.trans ∧ (τ k).src = p k ∧ (τ' k).src = p' k ∧
      (τ k).labels = (τ' k).labels ∧ (e k).Valid ∧ Pred.Sat (e k) (τ k).pred ∧
      Pred.Sat (e k) (τ' k).pred ∧ 0 < j k ∧ j k ≤ (M + 1) * G ∧
      ClockCond.Sat ((ν k).add (j k / (G * D))) (τ k).guard ∧
      ClockCond.Sat ((ν k).add (j k / (G * D))) (τ' k).guard) ∧
    (∀ k < m, (τ k).resets = (τ' k).resets ∧ (τ k).dst = p (k + 1) ∧
      (τ' k).dst = p' (k + 1) ∧
      RegEq D M (Valuation.reset (τ k).resets ((ν k).add (j k / (G * D)))) (ν (k + 1))) ∧
    (τ m).resets ≠ (τ' m).resets

/-- A bad path whose successive valuations are only required to be
region-equivalent to the reset of the delayed previous one. -/
def GridPath0 (T : Instance) (D M : ℚ) : Prop :=
  ∃ (m : ℕ) (p p' : ℕ → ℕ) (ν : ℕ → Valuation) (τ τ' : ℕ → Transition) (e : ℕ → Event)
    (d : ℕ → ℚ),
    p 0 = T.init ∧ p' 0 = T.init ∧ ν 0 = Valuation.empty ∧
    (∀ k ≤ m, τ k ∈ T.trans ∧ τ' k ∈ T.trans ∧ (τ k).src = p k ∧ (τ' k).src = p' k ∧
      (τ k).labels = (τ' k).labels ∧ (e k).Valid ∧ Pred.Sat (e k) (τ k).pred ∧
      Pred.Sat (e k) (τ' k).pred ∧ 0 < d k ∧
      ClockCond.Sat ((ν k).add (d k)) (τ k).guard ∧
      ClockCond.Sat ((ν k).add (d k)) (τ' k).guard) ∧
    (∀ k < m, (τ k).resets = (τ' k).resets ∧ (τ k).dst = p (k + 1) ∧
      (τ' k).dst = p' (k + 1) ∧
      RegEq D M (Valuation.reset (τ k).resets ((ν k).add (d k))) (ν (k + 1))) ∧
    (τ m).resets ≠ (τ' m).resets

theorem gridPath0_of {T : Instance} {D : ℚ} {G M : ℕ} (hG : 0 < G) (hD : 0 < D)
    (h : GridPath T D G M) : GridPath0 T D M := by
  obtain ⟨m, p, p', ν, τ, τ', e, j, hp0, hp'0, hν0, -, hall, hlt, hm⟩ := h
  refine ⟨m, p, p', ν, τ, τ', e, fun k => (j k : ℚ) / (G * D), hp0, hp'0, hν0,
    fun k hk => ?_, hlt, hm⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, -, a11, a12⟩ := hall k hk
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8,
    div_pos (by exact_mod_cast a9) (mul_pos (by exact_mod_cast hG) hD), a11, a12⟩

theorem RegEq.symm {D M : ℚ} {ν μ : Valuation} (h : RegEq D M ν μ) : RegEq D M μ ν := by
  obtain ⟨hd, h1, h2⟩ := h
  refine ⟨fun z => (hd z).symm, fun z w v hw hv => ?_, fun z z' w w' v v' hw hw' hv hv' hs hs' => ?_⟩
  · obtain ⟨a, b⟩ := h1 z v w hv hw
    refine ⟨a.symm, fun hs => ?_⟩
    have hs' : D * v ≤ M := not_lt.mp fun hh => (not_lt.mpr hs) (a.mp hh)
    obtain ⟨c, e⟩ := b hs'
    exact ⟨c.symm, e.symm⟩
  · have a := (h1 z v w hv hw).1
    have a' := (h1 z' v' w' hv' hw').1
    have hs1 : D * v ≤ M := not_lt.mp fun hh => (not_lt.mpr hs) (a.mp hh)
    have hs2 : D * v' ≤ M := not_lt.mp fun hh => (not_lt.mpr hs') (a'.mp hh)
    exact (h2 z z' v v' w w' hv hv' hw hw' hs1 hs2).symm

theorem sameDom_add (ν : Valuation) (d : ℚ) : SameDom ν (ν.add d) := by
  intro z; simp [Valuation.add]

theorem dom_reset {Z : Finset ℕ} {ν : Valuation} (hν : ∀ z, (ν z).isSome → z ∈ Z)
    {R : Finset ℕ} (hR : R ⊆ Z) (d : ℚ) :
    ∀ z, (Valuation.reset R (ν.add d) z).isSome → z ∈ Z := by
  intro z hz
  simp only [Valuation.reset, Valuation.add] at hz
  split_ifs at hz with h
  · exact hR h
  · exact hν z (by simpa using hz)

section Sound

variable {T : Instance} {D : ℚ} {G M : ℕ} (hD : 0 < D) (hG : 0 < G)
  (Z : Finset ℕ) (hZ : ∀ τ ∈ T.trans, τ.resets ⊆ Z) (hint : GuardsInt T D M)

include hD hZ hint in
theorem bad_of_grid0 (hg : GridPath0 T D M) : BadPath T := by
  obtain ⟨m, p, p', ν, τ, τ', e, d, hp0, hp'0, hν0, hall, hlt, hm⟩ := hg
  have hdpos : ∀ k ≤ m, 0 < d k := fun k hk => (hall k hk).2.2.2.2.2.2.2.2.1
  -- the domain of every grid valuation is in `Z`
  have hdom : ∀ k ≤ m, ∀ z, (ν k z).isSome → z ∈ Z := by
    intro k
    induction k with
    | zero => intro _ z hz; simp [hν0, Valuation.empty] at hz
    | succ k ih =>
      intro hk z hz
      have hr := (hlt k (by omega)).2.2.2
      have := dom_reset (ih (by omega)) (hZ _ (hall k (by omega)).1) (d k) z
      exact this (by rw [hr.1 z]; exact hz)
  -- build the concrete valuations
  have key : ∀ k ≤ m, ∃ (μ : ℕ → Valuation) (δ : ℕ → ℚ), μ 0 = Valuation.empty ∧
      (∀ i < k, 0 < δ i ∧ REq D M ((ν i).add (d i)) ((μ i).add (δ i)) ∧
        μ (i + 1) = Valuation.reset (τ i).resets ((μ i).add (δ i))) ∧
      REq D M (ν k) (μ k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => Valuation.empty, fun _ => 1, rfl, fun i hi => absurd hi (by omega), ?_⟩
      rw [hν0]
      exact ⟨fun x => x, IsPhi.id, fun z => rfl, fun z v w hv _ => by
          simp [Valuation.empty] at hv⟩
    | succ k ih =>
      intro hk
      obtain ⟨μ, δ, h0, hs, hk'⟩ := ih (by omega)
      obtain ⟨φ, hφ, hr⟩ := hk'
      obtain ⟨hδ, hr'⟩ := REq.add hD hφ hr (hdpos k (by omega))
      set δk := -φ (-(D * d k)) / D
      have hreq : REq D M ((ν k).add (d k)) ((μ k).add δk) := ⟨_, hφ.conj _, hr'⟩
      refine ⟨fun i => if i ≤ k then μ i else Valuation.reset (τ k).resets ((μ k).add δk),
        fun i => if i < k then δ i else δk, by simp [h0], fun i hi => ?_, ?_⟩
      · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hi' | rfl
        · obtain ⟨a, b, c⟩ := hs i hi'
          simp only [hi', if_true, show i ≤ k by omega, show i + 1 ≤ k by omega]
          exact ⟨a, b, c⟩
        · simp only [lt_irrefl, if_false, le_refl, if_true, show ¬ (i + 1 ≤ i) by omega]
          exact ⟨hδ, hreq, by first | rfl | trivial⟩
      · simp only [show ¬ (k + 1 ≤ k) by omega, if_false]
        have h1 := (hlt k (by omega)).2.2.2
        have h2 : REq D M (ν (k + 1)) (Valuation.reset (τ k).resets ((ν k).add (d k))) :=
          REq_of_regEq Z (hdom (k + 1) hk) h1.symm
        exact h2.trans (hreq.reset _)
  obtain ⟨μ, δ, h0, hs, hmμ⟩ := key m le_rfl
  obtain ⟨φ, hφ, hr⟩ := hmμ
  obtain ⟨hδ, hr'⟩ := REq.add hD hφ hr (hdpos m le_rfl)
  let δ' : ℕ → ℚ := fun i => if i < m then δ i else -φ (-(D * d m)) / D
  have hstep : ∀ i ≤ m, 0 < δ' i ∧ REq D M ((ν i).add (d i)) ((μ i).add (δ' i)) := by
    intro i hi
    rcases lt_or_eq_of_le hi with hi' | rfl
    · simp only [δ', hi', if_true]; exact ⟨(hs i hi').1, (hs i hi').2.1⟩
    · simp only [δ', lt_irrefl, if_false]; exact ⟨hδ, _, hφ.conj _, hr'⟩
  refine ⟨m, p, p', μ, τ, τ', e, δ', hp0, hp'0, h0, fun k hk => ?_, fun k hk => ?_, hm⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, -, a11, a12⟩ := hall k hk
    obtain ⟨b1, b2⟩ := hstep k hk
    have hgk : GInt D M (τ k).guard := hint _ a1
    have hgk' : GInt D M (τ' k).guard := hint _ a2
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, b1, (sat_iff hD b2 _ hgk).mp a11,
      (sat_iff hD b2 _ hgk').mp a12⟩
  · obtain ⟨a1, a2, a3, -⟩ := hlt k hk
    refine ⟨a1, a2, a3, ?_⟩
    have := (hs k hk).2.2
    simp only [δ', hk, if_true]
    exact this

end Sound

section Complete

variable {T : Instance} {D : ℚ} {G M : ℕ} (hD : 0 < D) (hGe : Even G)
  (Z : Finset ℕ) (hG : 2 * (Z.card + 1) ≤ G) (hZ : ∀ τ ∈ T.trans, τ.resets ⊆ Z)
  (hint : GuardsInt T D M)

/-- A grid valuation: even multiples of `1 / (G * D)`, at most `(M + 1) / D`. -/
def GridV (D : ℚ) (G M : ℕ) (ν : Valuation) : Prop :=
  ∀ z v, ν z = some v → ∃ n : ℕ, Even n ∧ n ≤ (M + 1) * G ∧ v = n / (G * D)

include hD hGe hG hZ hint in
theorem grid_of_bad (hb : BadPath T) : GridPath T D G M := by
  obtain ⟨m, p, p', μ, τ, τ', e, δ, hp0, hp'0, hμ0, hall, hlt, hm⟩ := hb
  have hG2 : 2 ≤ G := by omega
  have hG0 : (0 : ℚ) < G := by exact_mod_cast (show 0 < G by omega)
  have hdomμ : ∀ k ≤ m, ∀ z, (μ k z).isSome → z ∈ Z := by
    intro k
    induction k with
    | zero => intro _ z hz; simp [hμ0, Valuation.empty] at hz
    | succ k ih =>
      intro hk z hz
      rw [(hlt k (by omega)).2.2.2] at hz
      exact dom_reset (ih (by omega)) (hZ _ (hall k (by omega)).1) _ z hz
  -- build the grid valuations and delays
  have key : ∀ k ≤ m, ∃ (ν : ℕ → Valuation) (j : ℕ → ℕ), ν 0 = Valuation.empty ∧
      (∀ i ≤ k, GridV D G M (ν i) ∧ (∀ z, (ν i z).isSome → z ∈ Z)) ∧
      (∀ i < k, 0 < j i ∧ j i ≤ (M + 1) * G ∧
        REq D M ((μ i).add (δ i)) ((ν i).add (j i / (G * D))) ∧
        RegEq D M (Valuation.reset (τ i).resets ((ν i).add (j i / (G * D)))) (ν (i + 1))) ∧
      REq D M (μ k) (ν k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => Valuation.empty, fun _ => 1, rfl, fun i _ => ⟨fun z v hv => by
        simp [Valuation.empty] at hv, fun z hz => by simp [Valuation.empty] at hz⟩,
        fun i hi => absurd hi (by omega), ?_⟩
      rw [hμ0]
      exact ⟨fun x => x, IsPhi.id, fun z => rfl, fun z v w hv _ => by
        simp [Valuation.empty] at hv⟩
    | succ k ih =>
      intro hk
      obtain ⟨ν, j, h0, hgr, hs, hk'⟩ := ih (by omega)
      obtain ⟨φ, hφ, hr⟩ := hk'
      have hδ := (hall k (by omega)).2.2.2.2.2.2.2.2.1
      obtain ⟨-, hr'⟩ := REq.add hD hφ hr hδ
      set dk := -φ (-(D * δ k)) / D
      have hdk : 0 < dk := (REq.add hD hφ hr hδ).1
      obtain ⟨hgv, hgd⟩ := hgr k le_rfl
      obtain ⟨jk, hj0, hjM, hjr⟩ := grid_delay (M := M) hD G hG2 hGe Z (ν k) hgd
        (fun z v hv => by obtain ⟨n, hn, -, e⟩ := hgv z v hv; exact ⟨n, hn, e⟩) dk hdk
      have hreq : REq D M ((μ k).add (δ k)) ((ν k).add (jk / (G * D))) :=
        REq.trans ⟨_, hφ.conj _, hr'⟩
          (REq_of_regEq Z (fun z hz => hgd z (by simpa [Valuation.add] using hz)) hjr)
      -- normalize the reset valuation
      have hdom' := dom_reset hgd (hZ _ (hall k (by omega)).1) (jk / (G * D))
      have hnn : ∀ z v, Valuation.reset (τ k).resets ((ν k).add (jk / (G * D))) z = some v →
          0 ≤ v := by
        intro z v hv
        simp only [Valuation.reset, Valuation.add] at hv
        split_ifs at hv
        · cases hv; exact le_rfl
        · obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hv
          obtain ⟨n, -, -, rfl⟩ := hgv z w hw
          positivity
      obtain ⟨mz, hmz, hreg⟩ := normalize (M := M) hD G Z.card hG hGe Z le_rfl _ hdom' hnn
      set νn : Valuation := fun z => (Valuation.reset (τ k).resets ((ν k).add (jk / (G * D))) z).map
        fun _ => (mz z : ℚ) / (G * D)
      refine ⟨fun i => if i ≤ k then ν i else νn, fun i => if i < k then j i else jk,
        by simp [h0], fun i hi => ?_, fun i hi => ?_, ?_⟩
      · rcases lt_or_eq_of_le hi with hi' | rfl
        · simp only [show i ≤ k by omega, if_true]; exact hgr i (by omega)
        · simp only [show ¬ (k + 1 ≤ k) by omega, if_false]
          refine ⟨fun z v hv => ?_, fun z hz => hdom' z (by simpa [νn] using hz)⟩
          simp only [νn, Option.map_eq_some_iff] at hv
          obtain ⟨-, -, rfl⟩ := hv
          exact ⟨mz z, (hmz z).1, (hmz z).2, rfl⟩
      · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hi' | rfl
        · simp only [hi', if_true, show i ≤ k by omega, show i + 1 ≤ k by omega]
          exact hs i hi'
        · simp only [lt_irrefl, if_false, le_refl, if_true, show ¬ (i + 1 ≤ i) by omega]
          exact ⟨hj0, hjM, hreq, hreg⟩
      · simp only [show ¬ (k + 1 ≤ k) by omega, if_false]
        rw [(hlt k (by omega)).2.2.2]
        exact (hreq.reset _).trans (REq_of_regEq Z hdom' hreg)
  obtain ⟨ν, j, h0, hgr, hs, hmν⟩ := key m le_rfl
  -- the last delay
  obtain ⟨φ, hφ, hr⟩ := hmν
  have hδ := (hall m le_rfl).2.2.2.2.2.2.2.2.1
  obtain ⟨hdk, hr'⟩ := REq.add hD hφ hr hδ
  obtain ⟨hgv, hgd⟩ := hgr m le_rfl
  obtain ⟨jm, hj0, hjM, hjr⟩ := grid_delay (M := M) hD G hG2 hGe Z (ν m) hgd
    (fun z v hv => by obtain ⟨n, hn, -, e⟩ := hgv z v hv; exact ⟨n, hn, e⟩) _ hdk
  have hreqm : REq D M ((μ m).add (δ m)) ((ν m).add (jm / (G * D))) :=
    REq.trans ⟨_, hφ.conj _, hr'⟩
      (REq_of_regEq Z (fun z hz => hgd z (by simpa [Valuation.add] using hz)) hjr)
  let j' : ℕ → ℕ := fun i => if i < m then j i else jm
  let ν' : ℕ → Valuation := fun i => if i ≤ m then ν i else Valuation.empty
  have hstep : ∀ i ≤ m, 0 < j' i ∧ j' i ≤ (M + 1) * G ∧
      REq D M ((μ i).add (δ i)) ((ν' i).add (j' i / (G * D))) := by
    intro i hi
    rcases lt_or_eq_of_le hi with hi' | rfl
    · simp only [j', ν', hi', hi, if_true]; exact ⟨(hs i hi').1, (hs i hi').2.1, (hs i hi').2.2.1⟩
    · simp only [j', ν', lt_irrefl, if_false, le_refl, if_true]; exact ⟨hj0, hjM, hreqm⟩
  refine ⟨m, p, p', ν', τ, τ', e, j', hp0, hp'0, by simp [ν', h0], fun k z v hv => ?_,
    fun k hk => ?_, fun k hk => ?_, hm⟩
  · simp only [ν'] at hv
    split_ifs at hv with hk
    · obtain ⟨n, -, hn, e⟩ := (hgr k hk).1 z v hv
      exact ⟨n, hn, e⟩
    · simp [Valuation.empty] at hv
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, -, a11, a12⟩ := hall k hk
    obtain ⟨b1, b2, b3⟩ := hstep k hk
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, b1, b2, (sat_iff hD b3 _ (hint _ a1)).mp a11,
      (sat_iff hD b3 _ (hint _ a2)).mp a12⟩
  · obtain ⟨a1, a2, a3, -⟩ := hlt k hk
    refine ⟨a1, a2, a3, ?_⟩
    have := (hs k hk).2.2.2
    simp only [ν', j', hk, if_true, show k ≤ m by omega, show k + 1 ≤ m by omega]
    exact this

end Complete

end Proof
