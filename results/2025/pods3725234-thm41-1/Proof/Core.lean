import Spec

/-!
# The geometric core of the reduction

The construction of Theorem 4.1 (1) (Barceló et al., PODS 2025), read on real vectors indexed
by an arbitrary finite type `ι` of dimensions, for a symmetric irreflexive edge relation `E` on
`ι` and `H = (k + 1) / 2` perturbation levels `ε_h = 1 / (h + 3)`:

* `negVec h u v`: the negative example of the edge `{u, v}` at level `h` (value `1 + ε_h` on
  `u` and `v`, `0` elsewhere);
* `posVec h u v`: the positive "guard" (value `ε_h` on `u`, `1 + ε_h` on `v`, `0` elsewhere).

The main result `gSuff_zero_iff` says that a set of dimensions is a sufficient reason for the
zero vector iff it is a vertex cover of `E`.
-/

open Set

namespace Proof

/-! ### Abstract facts on the optimistic `k`-NN vote -/

section KNN

variable {V : Type}

/-- There are `k` nearest examples, as soon as there are at least `k` examples. -/
theorem exists_nearest (d : V → ℝ) (S : Set V) (hS : S.Finite) :
    ∀ k : ℕ, k ≤ S.ncard → ∃ T ⊆ S, T.ncard = k ∧ ∀ a ∈ T, ∀ c ∈ S \ T, d a ≤ d c := by
  intro k
  induction k with
  | zero => intro _; exact ⟨∅, empty_subset _, ncard_empty _, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨T, hTS, hTk, hT⟩ := ih (by omega)
    have hTf : T.Finite := hS.subset hTS
    have hne : (S \ T).Nonempty := by
      obtain ⟨e, he, he'⟩ := exists_mem_notMem_of_ncard_lt_ncard (s := T) (t := S)
        (by omega) hTf
      exact ⟨e, he, he'⟩
    obtain ⟨c, hc, hcmin⟩ := exists_min_image (S \ T) d (hS.subset sdiff_subset) hne
    refine ⟨insert c T, insert_subset hc.1 hTS, ?_, ?_⟩
    · rw [ncard_insert_of_notMem hc.2 hTf, hTk]
    · intro a ha c' hc'
      have hc'T : c' ∈ S \ T := ⟨hc'.1, fun h => hc'.2 (mem_insert_of_mem _ h)⟩
      rcases ha with rfl | ha
      · exact hcmin c' hc'T
      · exact hT a ha c' hc'T

/-- **Positive vote.** If every negative example has a strictly closer positive "guard", the
guards of distinct negative examples being distinct, the vote is positive. -/
theorem kNN_of_guards (k : ℕ) (hk : Odd k) (d : V → ℝ) (Sp Sn : Set V)
    (hdisj : ∀ y ∈ Sn, y ∉ Sp) (hfin : (Sp ∪ Sn).Finite) (hcard : k ≤ (Sp ∪ Sn).ncard)
    (R : V → V → Prop) (hR : ∀ y ∈ Sn, ∃ w ∈ Sp, d w < d y ∧ R y w)
    (hRinj : ∀ y₁ ∈ Sn, ∀ y₂ ∈ Sn, ∀ w, R y₁ w → R y₂ w → y₁ = y₂) :
    Spec.kNN k d Sp Sn := by
  classical
  obtain ⟨T, hTS, hTk, hT⟩ := exists_nearest d _ hfin k hcard
  refine ⟨T, hTS, hTk, ?_, hT⟩
  have hTf : T.Finite := hfin.subset hTS
  let g : V → V := fun y => if hy : y ∈ Sn then Classical.choose (hR y hy) else y
  have hg : ∀ y (hy : y ∈ Sn), g y ∈ Sp ∧ d (g y) < d y ∧ R y (g y) := by
    intro y hy
    have := Classical.choose_spec (hR y hy)
    simp only [g, hy, ↓reduceDIte]
    exact ⟨this.1, this.2.1, this.2.2⟩
  have hsub : g '' (T ∩ Sn) ⊆ T ∩ Sp := by
    rintro _ ⟨y, ⟨hyT, hyN⟩, rfl⟩
    obtain ⟨h1, h2, -⟩ := hg y hyN
    refine ⟨?_, h1⟩
    by_contra hgT
    have := hT y hyT (g y) ⟨Or.inl h1, hgT⟩
    linarith
  have hinj : InjOn g (T ∩ Sn) := by
    intro y₁ h₁ y₂ h₂ he
    exact hRinj y₁ h₁.2 y₂ h₂.2 (g y₁) (hg y₁ h₁.2).2.2 (he ▸ (hg y₂ h₂.2).2.2)
  have hle : (T ∩ Sn).ncard ≤ (T ∩ Sp).ncard := by
    rw [← hinj.ncard_image]
    exact ncard_le_ncard hsub (hTf.subset inter_subset_left)
  have hsplit : T = (T ∩ Sp) ∪ (T ∩ Sn) := by
    ext y
    constructor
    · intro hy
      rcases hTS hy with h | h
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, h⟩
    · rintro (h | h) <;> exact h.1
  have hdis : Disjoint (T ∩ Sp) (T ∩ Sn) := by
    rw [Set.disjoint_left]
    rintro y ⟨-, hp⟩ ⟨-, hn⟩
    exact hdisj y hn hp
  have hsum : T.ncard = (T ∩ Sp).ncard + (T ∩ Sn).ncard := by
    conv_lhs => rw [hsplit]
    exact ncard_union_eq hdis (hTf.subset inter_subset_left) (hTf.subset inter_subset_left)
  obtain ⟨j, hj⟩ := hk
  omega

/-- **Negative vote.** If more than `k / 2` negative examples are strictly closer than every
positive example, the vote is negative. -/
theorem not_kNN_of_close (k : ℕ) (hk : Odd k) (d : V → ℝ) (Sp Sn N : Set V)
    (hNsub : N ⊆ Sn) (hNdisj : ∀ y ∈ N, y ∉ Sp) (hNf : N.Finite) (hNk : k < 2 * N.ncard)
    (hclose : ∀ y ∈ N, ∀ a ∈ Sp, d y < d a) :
    ¬ Spec.kNN k d Sp Sn := by
  rintro ⟨T, -, hTk, hmaj, hT⟩
  have hk0 : k ≠ 0 := by obtain ⟨j, hj⟩ := hk; omega
  have hTf : T.Finite := finite_of_ncard_ne_zero (hTk ▸ hk0)
  obtain ⟨a, haT, haP⟩ : (T ∩ Sp).Nonempty := by
    rw [← ncard_pos (hTf.subset inter_subset_left)]
    omega
  have hNT : N ⊆ T := by
    intro y hy
    by_contra hyT
    have h1 := hT a haT y ⟨Or.inr (hNsub hy), hyT⟩
    have := hclose y hy a haP
    linarith
  have hdis : Disjoint (T ∩ Sp) N := by
    rw [Set.disjoint_left]
    rintro y ⟨-, hp⟩ hn
    exact hNdisj y hn hp
  have hle : ((T ∩ Sp) ∪ N).ncard ≤ T.ncard :=
    ncard_le_ncard (union_subset inter_subset_left hNT) hTf
  rw [ncard_union_eq hdis (hTf.subset inter_subset_left) hNf] at hle
  omega

end KNN

/-! ### The vectors of the construction -/

section Vectors

variable {ι : Type} [DecidableEq ι]

/-- The perturbation `ε_h = 1 / (h + 3)` (so `1/2 > ε_0 > ε_1 > ⋯ > 0`). -/
noncomputable def eps (h : ℕ) : ℝ := 1 / ((h : ℝ) + 3)

theorem eps_pos (h : ℕ) : 0 < eps h := by unfold eps; positivity

theorem eps_le (h : ℕ) : eps h ≤ 1 / 3 := by
  unfold eps
  have : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  apply one_div_le_one_div_of_le (by norm_num)
  linarith

theorem eps_inj {h h' : ℕ} (e : eps h = eps h') : h = h' := by
  unfold eps at e
  have h1 : (0 : ℝ) < (h : ℝ) + 3 := by positivity
  have h2 : (0 : ℝ) < (h' : ℝ) + 3 := by positivity
  rw [div_eq_div_iff h1.ne' h2.ne'] at e
  have : (h : ℝ) = h' := by linarith
  exact_mod_cast this

/-- The negative example of the edge `{u, v}` at level `h`. -/
noncomputable def negVec (h : ℕ) (u v : ι) : ι → ℝ :=
  fun i => if i = u ∨ i = v then 1 + eps h else 0

/-- The positive guard of the edge `{u, v}` at level `h`, lowered on `u`. -/
noncomputable def posVec (h : ℕ) (u v : ι) : ι → ℝ :=
  fun i => if i = u then eps h else if i = v then 1 + eps h else 0

theorem negVec_symm (h : ℕ) (u v : ι) : negVec h u v = negVec h v u := by
  funext i; simp only [negVec, or_comm]

theorem posVec_inj {h h' : ℕ} {u v u' v' : ι} (huv : u ≠ v) (_huv' : u' ≠ v')
    (e : posVec h u v = posVec h' u' v') : h = h' ∧ u = u' ∧ v = v' := by
  have eu := congrFun e u
  have ev := congrFun e v
  have p1 := eps_pos h; have p2 := eps_pos h'; have q1 := eps_le h; have q2 := eps_le h'
  simp only [posVec, ite_true, huv.symm, ite_false] at eu ev
  split_ifs at eu ev
  all_goals first
    | (exfalso; linarith)
    | (exact ⟨eps_inj eu, by assumption, by assumption⟩)

theorem posVec_ne_negVec (h h' : ℕ) (u v u' v' : ι) : posVec h u v ≠ negVec h' u' v' := by
  intro e
  have eu := congrFun e u
  have p1 := eps_pos h; have p2 := eps_pos h'; have q1 := eps_le h
  simp only [posVec, negVec, ite_true] at eu
  split_ifs at eu <;> linarith

theorem negVec_inj_level {h h' : ℕ} (u v : ι) (e : negVec h u v = negVec h' u v) : h = h' := by
  have eu := congrFun e u
  simp only [negVec, true_or, ite_true] at eu
  exact eps_inj (by linarith)

/-- The negative examples. -/
def Sn (H : ℕ) (E : ι → ι → Prop) : Set (ι → ℝ) :=
  {w | ∃ h < H, ∃ u v, E u v ∧ w = negVec h u v}

/-- The positive examples. -/
def Sp (H : ℕ) (E : ι → ι → Prop) : Set (ι → ℝ) :=
  {w | ∃ h < H, ∃ u v, E u v ∧ w = posVec h u v}

theorem Sn_disj (H : ℕ) (E : ι → ι → Prop) : ∀ y ∈ Sn H E, y ∉ Sp H E := by
  rintro _ ⟨h, -, u, v, -, rfl⟩ ⟨h', -, u', v', -, e⟩
  exact posVec_ne_negVec h' h u' v' u v e.symm

variable [Fintype ι]

theorem Sp_Sn_finite (H : ℕ) (E : ι → ι → Prop) : (Sp H E ∪ Sn H E).Finite := by
  apply Set.Finite.union
  · apply (Set.finite_range fun x : Fin H × ι × ι => posVec x.1 x.2.1 x.2.2).subset
    rintro _ ⟨h, hh, u, v, -, rfl⟩
    exact ⟨(⟨h, hh⟩, u, v), rfl⟩
  · apply (Set.finite_range fun x : Fin H × ι × ι => negVec x.1 x.2.1 x.2.2).subset
    rintro _ ⟨h, hh, u, v, -, rfl⟩
    exact ⟨(⟨h, hh⟩, u, v), rfl⟩

theorem card_le (k H : ℕ) (hkH : k + 1 = 2 * H) (E : ι → ι → Prop)
    (hirr : ∀ u v, E u v → u ≠ v) (hsymm : ∀ u v, E u v → E v u) (u₀ v₀ : ι) (he : E u₀ v₀) :
    k ≤ (Sp H E ∪ Sn H E).ncard := by
  let f : Fin H × Bool → (ι → ℝ) := fun x =>
    if x.2 then posVec x.1 u₀ v₀ else posVec x.1 v₀ u₀
  have huv := hirr u₀ v₀ he
  have hf : Function.Injective f := by
    rintro ⟨h, b⟩ ⟨h', b'⟩ e
    cases b <;> cases b' <;> simp only [f, Bool.false_eq_true, ite_false, ite_true] at e
    · obtain ⟨h1, -, -⟩ := posVec_inj huv.symm huv.symm e
      exact Prod.ext (Fin.ext h1) rfl
    · exact absurd (posVec_inj huv.symm huv e).2.1 huv.symm
    · exact absurd (posVec_inj huv huv.symm e).2.1 huv
    · obtain ⟨h1, -, -⟩ := posVec_inj huv huv e
      exact Prod.ext (Fin.ext h1) rfl
  have hsub : range f ⊆ Sp H E ∪ Sn H E := by
    rintro _ ⟨⟨h, b⟩, rfl⟩
    left
    cases b
    · exact ⟨h, h.2, v₀, u₀, hsymm _ _ he, rfl⟩
    · exact ⟨h, h.2, u₀, v₀, he, rfl⟩
  have := ncard_le_ncard hsub (Sp_Sn_finite H E)
  rw [ncard_range_of_injective hf, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool] at this
  omega

/-- The sum of `p`-th powers of the coordinate differences. -/
noncomputable def Ds (p : ℕ) (y z : ι → ℝ) : ℝ := ∑ i, |y i - z i| ^ p

omit [DecidableEq ι] in
theorem Ds_nonneg (p : ℕ) (y z : ι → ℝ) : 0 ≤ Ds p y z :=
  Finset.sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _

omit [DecidableEq ι] in
theorem gDist_lt {p : ℕ} (hp : 0 < p) {z a b : ι → ℝ} (h : Ds p z a < Ds p z b) :
    Spec.gDist p z a < Spec.gDist p z b := by
  unfold Spec.gDist
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  have : (0 : ℝ) < 1 / (p : ℝ) := by positivity
  exact (Real.rpow_lt_rpow_iff (Ds_nonneg p z a) (Ds_nonneg p z b) this).mpr h

theorem eps_zero : eps 0 = 1 / 3 := by unfold eps; norm_num

theorem Ds_posVec_lt {p : ℕ} (hp : 0 < p) (h : ℕ) {u v : ι} (huv : u ≠ v) (z : ι → ℝ)
    (hz : z u = 0) : Ds p z (posVec h u v) < Ds p z (negVec h u v) := by
  have key : |z u - posVec h u v u| ^ p < |z u - negVec h u v u| ^ p := by
    simp only [posVec, negVec, ite_true, true_or, hz, zero_sub, abs_neg]
    rw [abs_of_pos (eps_pos h), abs_of_pos (by linarith [eps_pos h] : (0 : ℝ) < 1 + eps h)]
    exact pow_lt_pow_left₀ (by linarith) (eps_pos h).le hp.ne'
  unfold Ds
  apply Finset.sum_lt_sum
  · intro i _
    by_cases hi : i = u
    · subst hi; exact key.le
    · have : posVec h u v i = negVec h u v i := by
        simp only [posVec, negVec, hi, false_or, ite_false]
      rw [this]
  · exact ⟨u, Finset.mem_univ _, key⟩

omit [DecidableEq ι] in
theorem one_le_Ds (p : ℕ) (z a : ι → ℝ) (i : ι) (hi : 1 ≤ |z i - a i|) : 1 ≤ Ds p z a := by
  unfold Ds
  calc (1 : ℝ) ≤ |z i - a i| ^ p := one_le_pow₀ hi
    _ ≤ _ := Finset.single_le_sum (f := fun j => |z j - a j| ^ p)
        (fun j _ => pow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)

theorem Ds_negVec_le {p : ℕ} (hp : 0 < p) (h : ℕ) {u v : ι} (huv : u ≠ v) :
    Ds p (negVec 0 u v) (negVec h u v) ≤ 2 / 3 := by
  unfold Ds
  rw [← Finset.sum_subset (Finset.subset_univ {u, v}), Finset.sum_pair huv]
  · have hb : ∀ i, i = u ∨ i = v → |negVec 0 u v i - negVec h u v i| ^ p ≤ 1 / 3 := by
      intro i hi
      simp only [negVec, hi, ite_true]
      have e0 := eps_zero; have p1 := eps_pos h; have q1 := eps_le h
      have hab : |1 + eps 0 - (1 + eps h)| ≤ 1 / 3 := abs_le.mpr ⟨by linarith, by linarith⟩
      calc |1 + eps 0 - (1 + eps h)| ^ p ≤ |1 + eps 0 - (1 + eps h)| :=
            pow_le_of_le_one (abs_nonneg _) (by linarith) hp.ne'
        _ ≤ 1 / 3 := hab
    have := hb u (Or.inl rfl); have := hb v (Or.inr rfl)
    linarith
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [negVec, hi, ite_false, sub_zero, abs_zero]
    exact zero_pow hp.ne'

variable (k p H : ℕ) (E : ι → ι → Prop)

/-- If every edge has an endpoint where `z` vanishes, `z` is classified positively. -/
theorem gPos_of_cover (hk : Odd k) (hkH : k + 1 = 2 * H) (hp : 0 < p)
    (hirr : ∀ u v, E u v → u ≠ v) (hsymm : ∀ u v, E u v → E v u) (u₀ v₀ : ι) (he : E u₀ v₀)
    (z : ι → ℝ) (hz : ∀ u v, E u v → z u = 0 ∨ z v = 0) :
    Spec.gPos k p (Sp H E) (Sn H E) z := by
  unfold Spec.gPos
  apply kNN_of_guards k hk _ _ _ (Sn_disj H E) (Sp_Sn_finite H E)
    (card_le k H hkH E hirr hsymm u₀ v₀ he)
    (fun y w => ∃ h u v, u ≠ v ∧ y = negVec h u v ∧ w = posVec h u v)
  · rintro _ ⟨h, hh, u, v, huv, rfl⟩
    rcases hz u v huv with h0 | h0
    · exact ⟨posVec h u v, ⟨h, hh, u, v, huv, rfl⟩,
        gDist_lt hp (Ds_posVec_lt hp h (hirr u v huv) z h0), h, u, v, hirr u v huv, rfl, rfl⟩
    · refine ⟨posVec h v u, ⟨h, hh, v, u, hsymm u v huv, rfl⟩, ?_, h, v, u,
        (hirr u v huv).symm, negVec_symm h u v, rfl⟩
      rw [negVec_symm h u v]
      exact gDist_lt hp (Ds_posVec_lt hp h (hirr u v huv).symm z h0)
  · rintro y₁ - y₂ - w ⟨h, u, v, huv, rfl, rfl⟩ ⟨h', u', v', huv', rfl, e⟩
    obtain ⟨rfl, rfl, rfl⟩ := posVec_inj huv huv' e
    rfl

/-- A negative example of an edge is classified negatively. -/
theorem not_gPos_edge (hk : Odd k) (hkH : k + 1 = 2 * H) (hp : 0 < p) (u v : ι) (huv : u ≠ v)
    (he : E u v) : ¬ Spec.gPos k p (Sp H E) (Sn H E) (negVec 0 u v) := by
  unfold Spec.gPos
  apply not_kNN_of_close k hk _ _ _ (range fun h : Fin H => negVec h u v)
  · rintro _ ⟨h, rfl⟩; exact ⟨h, h.2, u, v, he, rfl⟩
  · rintro _ ⟨h, rfl⟩; exact Sn_disj H E _ ⟨h, h.2, u, v, he, rfl⟩
  · exact Set.finite_range _
  · rw [ncard_range_of_injective (fun a b e => Fin.ext (negVec_inj_level u v e)),
      Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  · rintro _ ⟨h, rfl⟩ _ ⟨h', -, u', v', -, rfl⟩
    apply gDist_lt hp
    have h1 := Ds_negVec_le hp (h : ℕ) huv
    have e0 := eps_zero; have p1 := eps_pos h'; have q1 := eps_le h'
    have h2 : 1 ≤ Ds p (negVec 0 u v) (posVec h' u' v') := by
      have key : ∀ i, (i = u ∨ i = v) → i ≠ v' →
          1 ≤ |negVec 0 u v i - posVec h' u' v' i| := by
        intro i hi hiv
        simp only [negVec, hi, ite_true, posVec, hiv, ite_false]
        split_ifs
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      by_cases hu : u = v'
      · exact one_le_Ds p _ _ v (key v (Or.inr rfl) (fun h => huv (hu.trans h.symm)))
      · exact one_le_Ds p _ _ u (key u (Or.inl rfl) hu)
    linarith

/-- **The reduction on real vectors.** A set of dimensions is a sufficient reason for the zero
vector iff it is a vertex cover of `E`. -/
theorem gSuff_zero_iff (hk : Odd k) (hkH : k + 1 = 2 * H) (hp : 0 < p)
    (hirr : ∀ u v, E u v → u ≠ v) (hsymm : ∀ u v, E u v → E v u) (u₀ v₀ : ι) (he₀ : E u₀ v₀)
    (X : Set ι) :
    Spec.gSuff k p (Sp H E) (Sn H E) 0 X ↔ ∀ u v, E u v → u ∈ X ∨ v ∈ X := by
  have h0 := gPos_of_cover k p H E hk hkH hp hirr hsymm u₀ v₀ he₀ 0 (fun _ _ _ => Or.inl rfl)
  constructor
  · intro hs u v he
    by_contra hc
    push Not at hc
    have hz := hs (negVec 0 u v) (fun i hi => by
      have hiu : i ≠ u := fun e => hc.1 (e ▸ hi)
      have hiv : i ≠ v := fun e => hc.2 (e ▸ hi)
      simp [negVec, hiu, hiv])
    exact not_gPos_edge k p H E hk hkH hp u v (hirr u v he) he (hz.mpr h0)
  · intro hc y hy
    refine iff_of_true (gPos_of_cover k p H E hk hkH hp hirr hsymm u₀ v₀ he₀ y ?_) h0
    intro u v he
    rcases hc u v he with h | h
    · exact Or.inl (hy u h)
    · exact Or.inr (hy v h)

theorem gYes_zero_iff (hk : Odd k) (hkH : k + 1 = 2 * H) (hp : 0 < p)
    (hirr : ∀ u v, E u v → u ≠ v) (hsymm : ∀ u v, E u v → E v u) (u₀ v₀ : ι) (he₀ : E u₀ v₀)
    (ell : ℕ) :
    Spec.gYes k p (Sp H E) (Sn H E) 0 ell ↔
      0 < ell ∧ ∃ X : Set ι, X.ncard ≤ ell ∧ ∀ u v, E u v → u ∈ X ∨ v ∈ X := by
  unfold Spec.gYes
  simp only [gSuff_zero_iff k p H E hk hkH hp hirr hsymm u₀ v₀ he₀]
  exact ⟨fun h => h.2.2, fun h => ⟨⟨u₀⟩, card_le k H hkH E hirr hsymm u₀ v₀ he₀, h⟩⟩

end Vectors

end Proof
