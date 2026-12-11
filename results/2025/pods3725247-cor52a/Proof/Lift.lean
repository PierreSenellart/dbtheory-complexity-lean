import Proof.Attack

/-!
# Lifting the gadget of `R(x; y) ∧ S(y; x)` to a query with two atoms attacking each other

For two atoms `F`, `G` of `q` attacking each other, and an edge `e = (a, b)` of the gadget,
the valuation `mu e` maps a variable `z` to a constant `c0` if `z ∈ F⁺ ∩ G⁺`, to `a` if
`z ∈ F⁺ \ G⁺`, to `b` if `z ∈ G⁺ \ F⁺`, and to the pair `(a, b)` otherwise. The database has
the facts `mu e (H)` for every atom `H ≠ G` and every `R`-edge `e`, and for every atom `H ≠ F`
and every `S`-edge `e`.
-/

namespace Problem

namespace Query

variable {q : Query}

theorem atom_mem' (j : Fin q.length) : q.atom j ∈ q := List.get_mem _ _

theorem exists_atom_of_mem' {a : Atom} (ha : a ∈ q) : ∃ j, q.atom j = a := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  exact ⟨⟨i, hi⟩, rfl⟩

theorem rel_inj' (hsjf : q.SelfJoinFree) {j j' : Fin q.length}
    (h : (q.atom j).rel = (q.atom j').rel) : j = j' := by
  unfold Query.SelfJoinFree at hsjf
  have : (q.map Atom.rel)[j.val]'(by simp) = (q.map Atom.rel)[j'.val]'(by simp) := by
    simpa [Query.atom] using h
  exact Fin.ext ((hsjf.getElem_inj_iff).mp this)

end Query

/-- Some valuation of `q` maps every atom into the support of `D`. -/
def Sat (q : Query) (D : NDatabase) : Prop :=
  ∃ β : ℕ → ℕ, ∀ j : Fin q.length, D (q.atom j).rel ((q.atom j).vars.map β) ≠ 0

/-! ### Repairs -/

section Repairs

variable {q : Query}

/-- A fact of `𝔇` that conflicts with no fact of a repair belongs to the repair. -/
theorem repair_mem {𝔇 D' : NDatabase} (hr : 𝔇.IsRepair q D') {r : ℕ} {t0 : List ℕ}
    (h0 : 𝔇 r t0 ≠ 0)
    (hk : ∀ a ∈ q, a.rel = r → ∀ t, D' r t ≠ 0 →
      t.take a.key.length = t0.take a.key.length → t = t0) :
    D' r t0 ≠ 0 := by
  classical
  intro hD
  obtain ⟨hsat, hsub, hmax⟩ := hr
  apply hmax
  refine ⟨fun r' t => if r' = r ∧ t = t0 then 𝔇 r t0 else D' r' t, ?_, ?_, ?_, ?_⟩
  · intro r' t ht
    show (if r' = r ∧ t = t0 then 𝔇 r t0 else D' r' t) = D' r' t
    by_cases h : r' = r ∧ t = t0
    · obtain ⟨rfl, rfl⟩ := h; exact absurd hD ht
    · rw [if_neg h]
  · intro heq
    have := congrFun (congrFun heq r) t0
    simp only [and_self, if_true] at this
    rw [hD] at this
    exact h0 this.symm
  · intro r' t ht
    show 𝔇 r' t = if r' = r ∧ t = t0 then 𝔇 r t0 else D' r' t
    by_cases h : r' = r ∧ t = t0
    · obtain ⟨rfl, rfl⟩ := h; rw [if_pos ⟨rfl, rfl⟩]
    · rw [if_neg h]
      have ht' : D' r' t ≠ 0 := by
        have : (if r' = r ∧ t = t0 then 𝔇 r t0 else D' r' t) = D' r' t := if_neg h
        rw [← this]; exact ht
      exact hsub r' t ht'
  · intro a ha t t' ht ht' htk
    simp only at ht ht'
    by_cases h1 : a.rel = r ∧ t = t0 <;> by_cases h2 : a.rel = r ∧ t' = t0
    · rw [h1.2, h2.2]
    · rw [if_neg h2] at ht'
      obtain ⟨hr, rfl⟩ := h1
      exact (hk a ha hr t' (hr ▸ ht') htk.symm).symm
    · rw [if_neg h1] at ht
      obtain ⟨hr, rfl⟩ := h2
      exact hk a ha hr t (hr ▸ ht) htk
    · rw [if_neg h1] at ht
      rw [if_neg h2] at ht'
      exact hsat a ha t t' ht ht' htk

/-- The restriction of `𝔇` to the facts satisfying `keep` is a repair, when it satisfies the
key constraints and every other fact of `𝔇` conflicts with a kept fact. -/
theorem repair_of_keep {𝔇 : NDatabase} (keep : ℕ → List ℕ → Prop) [∀ r t, Decidable (keep r t)]
    (hsat : ∀ a ∈ q, ∀ t t', keep a.rel t → keep a.rel t' → 𝔇 a.rel t ≠ 0 →
      𝔇 a.rel t' ≠ 0 → t.take a.key.length = t'.take a.key.length → t = t')
    (hmax : ∀ r t, 𝔇 r t ≠ 0 → ¬ keep r t → ∃ a ∈ q, a.rel = r ∧ ∃ t', keep r t' ∧
      𝔇 r t' ≠ 0 ∧ t'.take a.key.length = t.take a.key.length ∧ t' ≠ t) :
    𝔇.IsRepair q (fun r t => if keep r t then 𝔇 r t else 0) := by
  have hsupp : ∀ r t, (if keep r t then 𝔇 r t else 0) ≠ 0 → keep r t ∧ 𝔇 r t ≠ 0 := by
    intro r t h
    by_cases hk : keep r t
    · rw [if_pos hk] at h; exact ⟨hk, h⟩
    · rw [if_neg hk] at h; exact absurd rfl h
  refine ⟨?_, ?_, ?_⟩
  · intro a ha t t' ht ht' htk
    obtain ⟨hk, h0⟩ := hsupp _ _ ht
    obtain ⟨hk', h0'⟩ := hsupp _ _ ht'
    exact hsat a ha t t' hk hk' h0 h0' htk
  · intro r t ht
    obtain ⟨hk, _⟩ := hsupp _ _ ht
    show 𝔇 r t = if keep r t then 𝔇 r t else 0
    rw [if_pos hk]
  · rintro ⟨D'', hsub1, hne, hsub2, hsat2⟩
    apply hne
    funext r t
    by_contra hrt
    by_cases hD : (if keep r t then 𝔇 r t else 0) ≠ 0
    · exact hrt (hsub1 r t hD).symm
    · push Not at hD
      have hD'' : D'' r t ≠ 0 := by
        intro h; exact hrt (hD.trans h.symm)
      have h𝔇 : 𝔇 r t ≠ 0 := by rw [hsub2 r t hD'']; exact hD''
      have hnk : ¬ keep r t := by
        intro hk; rw [if_pos hk] at hD; exact h𝔇 hD
      obtain ⟨a, ha, hrel, t', hk', h0', htk, hne'⟩ := hmax r t h𝔇 hnk
      have h1 : (if keep r t' then 𝔇 r t' else 0) ≠ 0 := by rw [if_pos hk']; exact h0'
      have h2 : D'' r t' ≠ 0 := by rw [hsub1 r t' h1]; exact h1
      subst hrel
      exact hne' (hsat2 a ha t' t h2 hD'' htk)

end Repairs

/-- Two atoms of `q` that attack each other. -/
structure TwoCycle (q : Query) where
  F : Fin q.length
  G : Fin q.length
  hFG : q.AttackEdge F G
  hGF : q.AttackEdge G F

/-- The values given to the constants of the gadget: one for `F⁺ ∩ G⁺`, an injective coding
of single constants, and an injective coding of pairs. -/
structure Vals (C : Type) where
  c0 : ℕ
  vN : C → ℕ
  vP : C → C → ℕ
  vN_inj : Function.Injective vN
  vP_inj : ∀ a b a' b', vP a b = vP a' b' → a = a' ∧ b = b'

namespace TwoCycle

open Query

variable {q : Query} (tc : TwoCycle q)

/-- `F⁺`. -/
def Fp (z : ℕ) : Prop := q.InKeyClosure tc.F z
/-- `G⁺`. -/
def Gp (z : ℕ) : Prop := q.InKeyClosure tc.G z

theorem F_ne_G : tc.F ≠ tc.G := tc.hFG.1

theorem exists_keyF_not_Gp : ∃ z ∈ (q.atom tc.F).key, ¬ tc.Gp z := by
  obtain ⟨_, z, hz, hatt⟩ := tc.hGF
  obtain ⟨_, _, w⟩ := (attacks_iff _ _).mp hatt
  exact ⟨z, hz, w.last⟩

theorem exists_keyG_not_Fp : ∃ z ∈ (q.atom tc.G).key, ¬ tc.Fp z := by
  obtain ⟨_, z, hz, hatt⟩ := tc.hFG
  obtain ⟨_, _, w⟩ := (attacks_iff _ _).mp hatt
  exact ⟨z, hz, w.last⟩

theorem exists_varF_not_Fp : ∃ z ∈ (q.atom tc.F).vars, ¬ tc.Fp z := by
  obtain ⟨_, _, _, hatt⟩ := tc.hFG
  obtain ⟨x₁, hx₁, w⟩ := (attacks_iff _ _).mp hatt
  exact ⟨x₁, mem_vars_of_nonkey hx₁, w.first⟩

theorem exists_varG_not_Gp : ∃ z ∈ (q.atom tc.G).vars, ¬ tc.Gp z := by
  obtain ⟨_, _, _, hatt⟩ := tc.hGF
  obtain ⟨x₁, hx₁, w⟩ := (attacks_iff _ _).mp hatt
  exact ⟨x₁, mem_vars_of_nonkey hx₁, w.first⟩

theorem walkFG : ∃ x ∈ (q.atom tc.F).vars, ∃ y ∈ (q.atom tc.G).vars,
    q.Walk (fun v => ¬ tc.Fp v) x y := by
  obtain ⟨_, z, hz, hatt⟩ := tc.hFG
  obtain ⟨x₁, hx₁, w⟩ := (attacks_iff _ _).mp hatt
  exact ⟨x₁, mem_vars_of_nonkey hx₁, z, mem_vars_of_key hz, w⟩

theorem walkGF : ∃ x ∈ (q.atom tc.G).vars, ∃ y ∈ (q.atom tc.F).vars,
    q.Walk (fun v => ¬ tc.Gp v) x y := by
  obtain ⟨_, z, hz, hatt⟩ := tc.hGF
  obtain ⟨x₁, hx₁, w⟩ := (attacks_iff _ _).mp hatt
  exact ⟨x₁, mem_vars_of_nonkey hx₁, z, mem_vars_of_key hz, w⟩

variable {C : Type} (V : Vals C)

open Classical in
/-- The valuation of the edge `e = (a, b)`. -/
noncomputable def mu (e : C × C) (z : ℕ) : ℕ :=
  if tc.Fp z then (if tc.Gp z then V.c0 else V.vN e.1)
  else (if tc.Gp z then V.vN e.2 else V.vP e.1 e.2)

/-- The tuple of the atom `j` under the valuation of the edge `e`. -/
noncomputable def tup (j : Fin q.length) (e : C × C) : List ℕ :=
  (q.atom j).vars.map (tc.mu V e)

variable {tc V}

theorem mu_fst {z : ℕ} (hz : ¬ tc.Gp z) {e e' : C × C} (h : tc.mu V e z = tc.mu V e' z) :
    e.1 = e'.1 := by
  unfold mu at h
  by_cases hF : tc.Fp z
  · simp only [hF, hz, ↓reduceIte] at h; exact V.vN_inj h
  · simp only [hF, hz, ↓reduceIte] at h; exact (V.vP_inj _ _ _ _ h).1

theorem mu_snd {z : ℕ} (hz : ¬ tc.Fp z) {e e' : C × C} (h : tc.mu V e z = tc.mu V e' z) :
    e.2 = e'.2 := by
  unfold mu at h
  by_cases hG : tc.Gp z
  · simp only [hz, hG, ↓reduceIte] at h; exact V.vN_inj h
  · simp only [hz, hG, ↓reduceIte] at h; exact (V.vP_inj _ _ _ _ h).2

theorem mu_congr {z : ℕ} {e e' : C × C} (h1 : tc.Gp z ∨ e.1 = e'.1) (h2 : tc.Fp z ∨ e.2 = e'.2) :
    tc.mu V e z = tc.mu V e' z := by
  unfold mu
  by_cases hF : tc.Fp z <;> by_cases hG : tc.Gp z
  · simp only [hF, hG, ↓reduceIte]
  · simp only [hF, hG, ↓reduceIte]
    rcases h1 with h | h
    · exact absurd h hG
    · rw [h]
  · simp only [hF, hG, ↓reduceIte]
    rcases h2 with h | h
    · exact absurd h hF
    · rw [h]
  · simp only [hF, hG, ↓reduceIte]
    rcases h1 with h | h
    · exact absurd h hG
    rcases h2 with h' | h'
    · exact absurd h' hF
    rw [h, h']

theorem take_tup (j : Fin q.length) (e : C × C) :
    (tc.tup V j e).take (q.atom j).key.length = (q.atom j).key.map (tc.mu V e) := by
  unfold tup Atom.vars
  rw [List.map_append]
  exact List.take_left' (by simp)

theorem tup_eq_of_key {j : Fin q.length} (hjF : j ≠ tc.F) (hjG : j ≠ tc.G) {e e' : C × C}
    (h : (q.atom j).key.map (tc.mu V e) = (q.atom j).key.map (tc.mu V e')) :
    tc.tup V j e = tc.tup V j e' := by
  have hk : ∀ y ∈ (q.atom j).key, tc.mu V e y = tc.mu V e' y := List.map_inj_left.mp h
  have h1 : (∀ y ∈ (q.atom j).key, tc.Gp y) ∨ e.1 = e'.1 := by
    by_cases hall : ∀ y ∈ (q.atom j).key, tc.Gp y
    · exact .inl hall
    · push Not at hall
      obtain ⟨y, hy, hny⟩ := hall
      exact .inr (mu_fst hny (hk y hy))
  have h2 : (∀ y ∈ (q.atom j).key, tc.Fp y) ∨ e.2 = e'.2 := by
    by_cases hall : ∀ y ∈ (q.atom j).key, tc.Fp y
    · exact .inl hall
    · push Not at hall
      obtain ⟨y, hy, hny⟩ := hall
      exact .inr (mu_snd hny (hk y hy))
  unfold tup
  apply List.map_inj_left.mpr
  intro z hz
  apply mu_congr
  · rcases h1 with h | h
    · exact .inl (InKeyClosure.step hjG h hz)
    · exact .inr h
  · rcases h2 with h | h
    · exact .inl (InKeyClosure.step hjF h hz)
    · exact .inr h

theorem keyF_iff {e e' : C × C} :
    (q.atom tc.F).key.map (tc.mu V e) = (q.atom tc.F).key.map (tc.mu V e') ↔ e.1 = e'.1 := by
  constructor
  · intro h
    obtain ⟨z, hz, hnz⟩ := tc.exists_keyF_not_Gp
    exact mu_fst hnz (List.map_inj_left.mp h z hz)
  · intro h
    exact List.map_inj_left.mpr fun z hz => mu_congr (.inr h) (.inl (InKeyClosure.base hz))

theorem keyG_iff {e e' : C × C} :
    (q.atom tc.G).key.map (tc.mu V e) = (q.atom tc.G).key.map (tc.mu V e') ↔ e.2 = e'.2 := by
  constructor
  · intro h
    obtain ⟨z, hz, hnz⟩ := tc.exists_keyG_not_Fp
    exact mu_snd hnz (List.map_inj_left.mp h z hz)
  · intro h
    exact List.map_inj_left.mpr fun z hz => mu_congr (.inl (InKeyClosure.base hz)) (.inr h)

theorem tupF_inj {e e' : C × C} (h : tc.tup V tc.F e = tc.tup V tc.F e') : e = e' := by
  have hall := List.map_inj_left.mp h
  obtain ⟨z, hz, hnz⟩ := tc.exists_keyF_not_Gp
  obtain ⟨z', hz', hnz'⟩ := tc.exists_varF_not_Fp
  exact Prod.ext (mu_fst hnz (hall z (mem_vars_of_key hz))) (mu_snd hnz' (hall z' hz'))

theorem tupG_inj {e e' : C × C} (h : tc.tup V tc.G e = tc.tup V tc.G e') : e = e' := by
  have hall := List.map_inj_left.mp h
  obtain ⟨z, hz, hnz⟩ := tc.exists_keyG_not_Fp
  obtain ⟨z', hz', hnz'⟩ := tc.exists_varG_not_Gp
  exact Prod.ext (mu_fst hnz' (hall z' hz')) (mu_snd hnz (hall z (mem_vars_of_key hz)))

/-- Along a walk outside `F⁺`, the atoms agree on the second constant of their edges. -/
theorem walk_snd (es : Fin q.length → C × C) (β : ℕ → ℕ)
    (hβ : ∀ j, ∀ z ∈ (q.atom j).vars, β z = tc.mu V (es j) z) {a c : ℕ}
    (w : q.Walk (fun v => ¬ tc.Fp v) a c) :
    ∀ j k, a ∈ (q.atom j).vars → c ∈ (q.atom k).vars → (es j).2 = (es k).2 := by
  induction w with
  | single h => intro j k hj hk; exact mu_snd h ((hβ j _ hj).symm.trans (hβ k _ hk))
  | cons h hco _ ih =>
    intro j k hj hk
    obtain ⟨m, ha, hb⟩ := hco
    exact (mu_snd h ((hβ j _ hj).symm.trans (hβ m _ ha))).trans (ih m k hb hk)

theorem walk_fst (es : Fin q.length → C × C) (β : ℕ → ℕ)
    (hβ : ∀ j, ∀ z ∈ (q.atom j).vars, β z = tc.mu V (es j) z) {a c : ℕ}
    (w : q.Walk (fun v => ¬ tc.Gp v) a c) :
    ∀ j k, a ∈ (q.atom j).vars → c ∈ (q.atom k).vars → (es j).1 = (es k).1 := by
  induction w with
  | single h => intro j k hj hk; exact mu_fst h ((hβ j _ hj).symm.trans (hβ k _ hk))
  | cons h hco _ ih =>
    intro j k hj hk
    obtain ⟨m, ha, hb⟩ := hco
    exact (mu_fst h ((hβ j _ hj).symm.trans (hβ m _ ha))).trans (ih m k hb hk)

/-- **The two attack walks**: a valuation of `q` built from edges uses the same edge for `F`
and for `G`. -/
theorem es_F_eq_G (es : Fin q.length → C × C) (β : ℕ → ℕ)
    (hβ : ∀ j, ∀ z ∈ (q.atom j).vars, β z = tc.mu V (es j) z) : es tc.F = es tc.G := by
  obtain ⟨x, hx, y, hy, w⟩ := tc.walkFG
  obtain ⟨x', hx', y', hy', w'⟩ := tc.walkGF
  exact Prod.ext (walk_fst es β hβ w' _ _ hx' hy').symm (walk_snd es β hβ w _ _ hx hy)

variable (tc) in
/-- The atoms whose image under the valuation of `e` is a fact of the database. -/
def Allowed (R0 S0 : C → C → Prop) (j : Fin q.length) (e : C × C) : Prop :=
  (j = tc.F → R0 e.1 e.2) ∧ (j = tc.G → S0 e.1 e.2)

variable (hsjf : q.SelfJoinFree) {R0 S0 : C → C → Prop} {𝔇 : NDatabase}
  (h𝔇 : ∀ r t, 𝔇 r t ≠ 0 ↔ ∃ j e, tc.Allowed R0 S0 j e ∧ (q.atom j).rel = r ∧ tc.tup V j e = t)

include hsjf h𝔇 in
/-- **A choice with no mutual pair gives a repair that falsifies `q`.** -/
theorem lift_choice (chA chB : C → C) (hchA : ∀ a b, R0 a b → R0 a (chA a))
    (hchB : ∀ a b, S0 a b → S0 (chB b) b)
    (hno : ∀ a b, (∃ b', R0 a b') → (∃ a', S0 a' b) → chA a = b → chB b = a → False) :
    ∃ D', 𝔇.IsRepair q D' ∧ ¬ Sat q D' := by
  classical
  let keep : ℕ → List ℕ → Prop := fun r t => ∃ j, (q.atom j).rel = r ∧
    ((j ≠ tc.F ∧ j ≠ tc.G ∧ ∃ e, tc.Allowed R0 S0 j e ∧ t = tc.tup V j e) ∨
     (j = tc.F ∧ ∃ a, (∃ b, R0 a b) ∧ t = tc.tup V tc.F (a, chA a)) ∨
     (j = tc.G ∧ ∃ b, (∃ a, S0 a b) ∧ t = tc.tup V tc.G (chB b, b)))
  have hkeep : ∀ k t, keep (q.atom k).rel t →
      ((k ≠ tc.F ∧ k ≠ tc.G ∧ ∃ e, tc.Allowed R0 S0 k e ∧ t = tc.tup V k e) ∨
       (k = tc.F ∧ ∃ a, (∃ b, R0 a b) ∧ t = tc.tup V tc.F (a, chA a)) ∨
       (k = tc.G ∧ ∃ b, (∃ a, S0 a b) ∧ t = tc.tup V tc.G (chB b, b))) := by
    rintro k t ⟨j, hj, h⟩
    rw [rel_inj' hsjf hj] at h
    exact h
  refine ⟨fun r t => if keep r t then 𝔇 r t else 0, repair_of_keep keep ?_ ?_, ?_⟩
  · intro a ha t t' hk hk' _ _ htk
    obtain ⟨k, rfl⟩ := exists_atom_of_mem' ha
    have hFG := tc.F_ne_G
    rcases hkeep k t hk with ⟨hkF, hkG, e, _, rfl⟩ | ⟨rfl, a, _, rfl⟩ | ⟨rfl, b, _, rfl⟩ <;>
      rcases hkeep _ t' hk' with ⟨hkF', hkG', e', _, rfl⟩ | ⟨h1, a', _, rfl⟩ | ⟨h1, b', _, rfl⟩
    · rw [take_tup, take_tup] at htk
      exact tup_eq_of_key hkF hkG htk
    · exact absurd h1 hkF
    · exact absurd h1 hkG
    · exact absurd rfl hkF'
    · rw [take_tup, take_tup, keyF_iff] at htk
      simp only at htk
      rw [htk]
    · exact absurd h1 hFG
    · exact absurd rfl hkG'
    · exact absurd h1.symm hFG
    · rw [take_tup, take_tup, keyG_iff] at htk
      simp only at htk
      rw [htk]
  · intro r t h0 hnk
    obtain ⟨j, e, hal, hj, rfl⟩ := (h𝔇 r t).mp h0
    subst hj
    by_cases hjF : j = tc.F
    · subst hjF
      have hR : R0 e.1 e.2 := hal.1 rfl
      refine ⟨q.atom tc.F, atom_mem' _, rfl, tc.tup V tc.F (e.1, chA e.1), ?_, ?_, ?_, ?_⟩
      · exact ⟨tc.F, rfl, .inr (.inl ⟨rfl, e.1, ⟨e.2, hR⟩, rfl⟩)⟩
      · exact (h𝔇 _ _).mpr ⟨tc.F, _, ⟨fun _ => hchA _ _ hR, fun h => absurd h tc.F_ne_G⟩,
          rfl, rfl⟩
      · rw [take_tup, take_tup, keyF_iff]
      · intro heq
        exact hnk ⟨tc.F, rfl, .inr (.inl ⟨rfl, e.1, ⟨e.2, hR⟩, heq.symm⟩)⟩
    by_cases hjG : j = tc.G
    · subst hjG
      have hS : S0 e.1 e.2 := hal.2 rfl
      refine ⟨q.atom tc.G, atom_mem' _, rfl, tc.tup V tc.G (chB e.2, e.2), ?_, ?_, ?_, ?_⟩
      · exact ⟨tc.G, rfl, .inr (.inr ⟨rfl, e.2, ⟨e.1, hS⟩, rfl⟩)⟩
      · exact (h𝔇 _ _).mpr ⟨tc.G, _, ⟨fun h => absurd h.symm tc.F_ne_G, fun _ => hchB _ _ hS⟩,
          rfl, rfl⟩
      · rw [take_tup, take_tup, keyG_iff]
      · intro heq
        exact hnk ⟨tc.G, rfl, .inr (.inr ⟨rfl, e.2, ⟨e.1, hS⟩, heq.symm⟩)⟩
    · exact absurd ⟨j, rfl, .inl ⟨hjF, hjG, e, hal, rfl⟩⟩ hnk
  · rintro ⟨β, hβ⟩
    have hk : ∀ j, keep (q.atom j).rel ((q.atom j).vars.map β) := by
      intro j
      have := hβ j
      by_contra hn
      exact this (if_neg hn)
    have hex : ∀ j, ∃ e, (q.atom j).vars.map β = tc.tup V j e := by
      intro j
      rcases hkeep j _ (hk j) with ⟨_, _, e, _, h⟩ | ⟨rfl, a, _, h⟩ | ⟨rfl, b, _, h⟩
      · exact ⟨e, h⟩
      · exact ⟨_, h⟩
      · exact ⟨_, h⟩
    choose es hes using hex
    have hβ' : ∀ j, ∀ z ∈ (q.atom j).vars, β z = tc.mu V (es j) z :=
      fun j z hz => List.map_inj_left.mp (hes j) z hz
    have heq := es_F_eq_G es β hβ'
    obtain ⟨a, ha, hFa⟩ : ∃ a, (∃ b, R0 a b) ∧ (q.atom tc.F).vars.map β = tc.tup V tc.F (a, chA a) := by
      rcases hkeep tc.F _ (hk tc.F) with ⟨h, _⟩ | ⟨_, a, ha, h⟩ | ⟨h, _⟩
      · exact absurd rfl h
      · exact ⟨a, ha, h⟩
      · exact absurd h tc.F_ne_G
    obtain ⟨b, hb, hGb⟩ : ∃ b, (∃ a, S0 a b) ∧ (q.atom tc.G).vars.map β = tc.tup V tc.G (chB b, b) := by
      rcases hkeep tc.G _ (hk tc.G) with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨_, b, hb, h⟩
      · exact absurd rfl h
      · exact absurd h.symm tc.F_ne_G
      · exact ⟨b, hb, h⟩
    have h1 : es tc.F = (a, chA a) := tupF_inj ((hes tc.F).symm.trans hFa)
    have h2 : es tc.G = (chB b, b) := tupG_inj ((hes tc.G).symm.trans hGb)
    rw [h1, h2] at heq
    simp only [Prod.mk.injEq] at heq
    exact hno a b ha hb heq.2 heq.1.symm

include hsjf h𝔇 in
/-- **If every choice has a mutual pair, every repair satisfies `q`.** -/
theorem lift_mutual
    (hmut : ∀ pickA pickB : C → C → Prop, (∀ a b, pickA a b → R0 a b) →
      (∀ b a, pickB b a → S0 a b) → (∀ a b, R0 a b → ∃ b', pickA a b') →
      (∀ a b, S0 a b → ∃ a', pickB b a') → ∃ a b, pickA a b ∧ pickB b a)
    (D' : NDatabase) (hr : 𝔇.IsRepair q D') : Sat q D' := by
  have hsub := hr.2.1
  have hin : ∀ r t, D' r t ≠ 0 → 𝔇 r t ≠ 0 := by
    intro r t h; rw [hsub r t h]; exact h
  have hatom : ∀ a ∈ q, ∀ j, a.rel = (q.atom j).rel → a = q.atom j := by
    intro a ha j h
    obtain ⟨k, rfl⟩ := exists_atom_of_mem' ha
    rw [rel_inj' hsjf h]
  -- the facts of the atoms other than `F` and `G` are in every repair
  have hother : ∀ j, j ≠ tc.F → j ≠ tc.G → ∀ e, tc.Allowed R0 S0 j e →
      D' (q.atom j).rel (tc.tup V j e) ≠ 0 := by
    intro j hjF hjG e hal
    refine repair_mem hr ((h𝔇 _ _).mpr ⟨j, e, hal, rfl, rfl⟩) ?_
    intro a ha har t ht htk
    rw [hatom a ha j har] at htk
    obtain ⟨j', e', _, hj', rfl⟩ := (h𝔇 _ _).mp (hin _ _ ht)
    rw [rel_inj' hsjf hj'] at htk ⊢
    rw [take_tup, take_tup] at htk
    exact tup_eq_of_key hjF hjG htk
  let pickA : C → C → Prop := fun a b => R0 a b ∧ D' (q.atom tc.F).rel (tc.tup V tc.F (a, b)) ≠ 0
  let pickB : C → C → Prop := fun b a => S0 a b ∧ D' (q.atom tc.G).rel (tc.tup V tc.G (a, b)) ≠ 0
  have hA' : ∀ a b, R0 a b → ∃ b', pickA a b' := by
    intro a b hab
    by_contra hno
    refine hno ⟨b, hab, repair_mem hr ((h𝔇 _ _).mpr ⟨tc.F, (a, b),
      ⟨fun _ => hab, fun h => absurd h tc.F_ne_G⟩, rfl, rfl⟩) ?_⟩
    intro a' ha' har t ht htk
    rw [hatom a' ha' tc.F har] at htk
    obtain ⟨j', e', hal', hj', rfl⟩ := (h𝔇 _ _).mp (hin _ _ ht)
    have := rel_inj' hsjf hj'
    subst this
    rw [take_tup, take_tup, keyF_iff] at htk
    have hR : R0 e'.1 e'.2 := hal'.1 rfl
    have he : e' = (a, e'.2) := Prod.ext htk rfl
    rw [he] at hR ht
    exact (hno ⟨e'.2, hR, ht⟩).elim
  have hB' : ∀ a b, S0 a b → ∃ a', pickB b a' := by
    intro a b hab
    by_contra hno
    refine hno ⟨a, hab, repair_mem hr ((h𝔇 _ _).mpr ⟨tc.G, (a, b),
      ⟨fun h => absurd h.symm tc.F_ne_G, fun _ => hab⟩, rfl, rfl⟩) ?_⟩
    intro a' ha' har t ht htk
    rw [hatom a' ha' tc.G har] at htk
    obtain ⟨j', e', hal', hj', rfl⟩ := (h𝔇 _ _).mp (hin _ _ ht)
    have := rel_inj' hsjf hj'
    subst this
    rw [take_tup, take_tup, keyG_iff] at htk
    have hS : S0 e'.1 e'.2 := hal'.2 rfl
    have he : e' = (e'.1, b) := Prod.ext rfl htk
    rw [he] at hS ht
    exact (hno ⟨e'.1, hS, ht⟩).elim
  obtain ⟨a, b, ⟨hR, hFa⟩, ⟨_, hGb⟩⟩ :=
    hmut pickA pickB (fun _ _ h => h.1) (fun _ _ h => h.1) hA' hB'
  refine ⟨tc.mu V (a, b), fun j => ?_⟩
  by_cases hjF : j = tc.F
  · subst hjF; exact hFa
  by_cases hjG : j = tc.G
  · subst hjG; exact hGb
  exact hother j hjF hjG (a, b) ⟨fun h => absurd h hjF, fun h => absurd h hjG⟩

end TwoCycle

end Problem
