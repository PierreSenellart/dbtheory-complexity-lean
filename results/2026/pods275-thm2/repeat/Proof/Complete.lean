import Proof.Sound

/-!
# Completeness: a finite model of the encoded sentence gives a structure `D'` where all the
constraints are tight
-/

namespace Proof

open Problem DescriptiveComplexity FinSat

section Complete

variable {A : Type} [FirstOrder.Language.finsat.Structure A] [Fintype A] (a0 : A)
  (els : List A) (rn : Sym A → ℕ)

open Classical

variable {M : Type} (I : A → (A → M) → Prop)

/-- A clause of the truth definition of `g` justified at `v` (the last component is the witness
of an existential clause). -/
def ClauseOK (g : A) (v : A → M) : Kind × A × A × M → Prop
  | (.and, a, b, _) => clex .and g a b ∧ ∀ c, ChildG g c → Gval I v c
  | (.or, a, b, _) => clex .or g a b ∧ Gval I v a
  | (.all, a, b, _) => clex .all g a b ∧
      ∀ x, BindG g x → ∀ d : M, ∀ c, ChildG g c → Gval I (upd v x d) c
  | (.ex, a, b, d) => clex .ex g a b ∧ Gval I (upd v a d) b
  | (.eq, a, b, _) => clex .eq g a b ∧ v a = v b
  | (.neq, a, b, _) => clex .neq g a b ∧ v a ≠ v b
  | (.pos, a, b, _) => clex .pos g a b ∧ ∃ w : A → M, (∀ p x, ArgG g p x → w p = v x) ∧ I a w
  | (.neg, a, b, _) => clex .neg g a b ∧ ∃ w : A → M, (∀ p x, ArgG g p x → w p = v x) ∧ ¬ I a w

theorem ClauseOK.clex {g : A} {v : A → M} {q : Kind × A × A × M} (h : ClauseOK I g v q) :
    Proof.clex q.1 g q.2.1 q.2.2.1 := by
  obtain ⟨k, a, b, d⟩ := q
  cases k <;> exact h.1

theorem exists_clause (m0 : M) {g : A} {v : A → M} (h : Gval I v g) :
    ∃ q, ClauseOK I g v q := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero => exact hk.elim
  | succ k =>
    rw [gval_succ] at hk
    have hk' := gstep_mono_child I v g (rec' := Gval I) (fun v' c _ h => ⟨k, h⟩) hk
    rcases hk' with ⟨hand, hall⟩ | ⟨hor, c, hc, hv⟩ | ⟨hal, hall⟩ | ⟨hex, x, hx, d, c, hc, hv⟩ |
      ⟨x, y, hl, hxy⟩ | ⟨x, y, hl, hxy⟩ | ⟨s, hl, w, hw, hI⟩ | ⟨s, hl, w, hw, hI⟩
    · exact ⟨(.and, g, g, m0), ⟨hand, rfl, rfl⟩, hall⟩
    · exact ⟨(.or, c, g, m0), ⟨hor, hc, rfl⟩, hv⟩
    · exact ⟨(.all, g, g, m0), ⟨hal, rfl, rfl⟩, hall⟩
    · exact ⟨(.ex, x, c, d), ⟨hex, hx, hc⟩, hv⟩
    · exact ⟨(.eq, x, y, m0), hl, hxy⟩
    · exact ⟨(.neq, x, y, m0), hl, hxy⟩
    · exact ⟨(.pos, s, g, m0), ⟨hl, rfl⟩, w, hw, hI⟩
    · exact ⟨(.neg, s, g, m0), ⟨hl, rfl⟩, w, hw, hI⟩

/-- The clause chosen to justify `g` at `v`. -/
noncomputable def chosen (m0 : M) (g : A) (v : A → M) : Option (Kind × A × A × M) :=
  if h : Gval I v g then some (Classical.choose (exists_clause I m0 h)) else none

theorem chosen_spec (m0 : M) {g : A} {v : A → M} {q : Kind × A × A × M}
    (h : chosen I m0 g v = some q) : ClauseOK I g v q := by
  unfold chosen at h
  split_ifs at h with hg
  · cases h; exact Classical.choose_spec (exists_clause I m0 hg)

theorem chosen_some (m0 : M) {g : A} {v : A → M} (h : Gval I v g) :
    ∃ q, chosen I m0 g v = some q := by
  unfold chosen; rw [dif_pos h]; exact ⟨_, rfl⟩

/-- The relations of `D'`, by symbol. -/
def RS (m0 : M) : Sym A → List M → Prop
  | .U, l => ∃ d, l = els.map fun _ => d
  | .T g, l => ∃ v, l = els.map v ∧ Gval I v g
  | .Sel k g a b, l => ∃ v d, l = els.map v ++ [d] ∧ chosen I m0 g v = some (k, a, b, d)
  | .R s, l => ∃ w, l = els.map w ∧ I s w

/-- The structure `D'` attached to a finite model. -/
noncomputable abbrev modelStr [Finite M] (m0 : M) : Str where
  Dom := M
  cnst := fun _ => m0
  mars := m0
  venus := m0
  rel := fun r l => ∃ s, rn s = r ∧ RS els I m0 s l

section Read

variable [Finite M] (m0 : M) (hrn : Function.Injective rn) (hels : ∀ a, a ∈ els)
include hrn

theorem rel_rn (s : Sym A) (l : List M) :
    (modelStr els rn I m0).rel (rn s) l ↔ RS els I m0 s l :=
  ⟨fun ⟨_, h, hs⟩ => hrn h ▸ hs, fun h => ⟨s, rfl, h⟩⟩

include hels

theorem map_inj {v w : A → M} (h : els.map v = els.map w) : v = w :=
  funext fun a => List.map_inj_left.mp h a (hels a)

theorem uD_model (d : M) : uD els rn (modelStr els rn I m0) d := by
  unfold uD; rw [rel_rn els rn I m0 hrn]; exact ⟨d, rfl⟩

theorem tD_model (g : A) (v : A → M) : tD els rn (modelStr els rn I m0) g v ↔ Gval I v g := by
  unfold tD; rw [rel_rn els rn I m0 hrn]
  exact ⟨fun ⟨v', h, hg⟩ => map_inj els rn hrn hels h ▸ hg, fun h => ⟨v, rfl, h⟩⟩

theorem sD_model (k : Kind) (g a b : A) (v : A → M) (d : M) :
    sD els rn (modelStr els rn I m0) k g a b v d ↔ chosen I m0 g v = some (k, a, b, d) := by
  unfold sD; rw [rel_rn els rn I m0 hrn]
  constructor
  · rintro ⟨v', d', h, hc⟩
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    rw [map_inj els rn hrn hels h1]
    simp only [List.cons.injEq, and_true] at h2
    rw [h2]; exact hc
  · intro h; exact ⟨v, d, rfl, h⟩

theorem rD_model (s : A) (w : A → M) : rD els rn (modelStr els rn I m0) s w ↔ I s w := by
  unfold rD; rw [rel_rn els rn I m0 hrn]
  exact ⟨fun ⟨w', h, hw⟩ => map_inj els rn hrn hels h ▸ hw, fun h => ⟨w, rfl, h⟩⟩

end Read

theorem complete (hrn : Function.Injective rn) (hels : ∀ a, a ∈ els) (hfs : FinSatOn A) :
    ∃ D : Str, 1 ≤ NU els rn D ∧ IsWF A ∧ Tight a0 els rn D := by
  obtain ⟨hwf, M, hfin, ⟨m0⟩, I, hloc, hroot⟩ := hfs
  let D := modelStr els rn I m0
  have hU : 1 ≤ NU els rn D := by
    unfold NU
    have : Nonempty {d : D.Dom // uD els rn D d} := ⟨⟨m0, uD_model els rn I m0 hrn hels m0⟩⟩
    have := Nat.card_pos (α := {d : D.Dom // uD els rn D d})
    omega
  have hupd : ∀ (v : A → M) (x : A) (z : M), (fun p => if p = x then z else v p) = upd v x z := by
    intro v x z; funext p; simp only [upd]
  have tD' := tD_model els rn I m0 hrn hels
  have sD' := sD_model els rn I m0 hrn hels
  have rD' := rD_model els rn I m0 hrn hels
  refine ⟨D, hU, hwf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ii hm v _
    exact (tD' _ v).mpr (hroot v _ hm.2.1)
  · intro ii hm v d _ _ hs
    exact (tD' _ v).mpr ((chosen_spec I m0 ((sD' _ _ _ _ v d).mp hs)).2 _ hm.2.2.1)
  · intro ii hm v d _ _ hs
    exact (tD' _ v).mpr (chosen_spec I m0 ((sD' _ _ _ _ v d).mp hs)).2
  · intro ii hm v d z _ _ _ hs
    rw [tD', hupd]
    exact (chosen_spec I m0 ((sD' _ _ _ _ v d).mp hs)).2 _ hm.2.2.1 z _ hm.2.2.2.1
  · intro ii hm v d _ _ hs
    rw [tD', hupd]
    exact (chosen_spec I m0 ((sD' _ _ _ _ v d).mp hs)).2
  · intro ii hm v d _ _ hs
    exact (chosen_spec I m0 ((sD' _ _ _ _ v d).mp hs)).2
  · intro ii hm v d _ _ hs
    exact (chosen_spec I m0 ((sD' _ _ _ _ v d).mp hs)).2
  · intro ii hm v d _ _ hs
    obtain ⟨hcl, w, hw, hI⟩ := chosen_spec I m0 ((sD' _ _ _ _ v d).mp hs)
    rw [rD']
    refine (hloc _ w _ fun p hp => ?_).mp hI
    obtain ⟨x, hx⟩ := hwf.arg_tot _ _ _ (Or.inl hcl.1) hp
    rw [argSel_spec hwf hx, hw p x hx]
  · intro ii hm v d w' _ _ _ hs hr
    obtain ⟨hcl, w, hw, hI⟩ := chosen_spec I m0 ((sD' _ _ _ _ v d).mp hs)
    rw [rD'] at hr
    refine hI ((hloc _ _ w fun p hp => ?_).mp hr)
    obtain ⟨x, hx⟩ := hwf.arg_tot _ _ _ (Or.inr hcl.1) hp
    rw [if_pos ⟨x, hx⟩, argSel_spec hwf hx, hw p x hx]
  · intro g v _ hT
    obtain ⟨q, hq⟩ := chosen_some I m0 ((tD' g v).mp hT.2)
    have hqc := (chosen_spec I m0 hq).clex
    have hsc : ∀ k a b, sc els rn D k g a b v =
        if k = q.1 ∧ a = q.2.1 ∧ b = q.2.2.1 then 1 else 0 := by
      intro k a b
      unfold sc
      have : ∀ d, (uD els rn D d ∧ sD els rn D k g a b v d) ↔ (k, a, b, d) = q := by
        intro d
        rw [sD', hq]
        exact ⟨fun h => (Option.some_injective _ h.2).symm,
          fun h => ⟨uD_model els rn I m0 hrn hels d, by rw [h]⟩⟩
      rw [Nat.card_congr (Equiv.subtypeEquivRight this)]
      split_ifs with h
      · obtain ⟨rfl, rfl, rfl⟩ := h
        rw [Nat.card_eq_one_iff_unique]
        refine ⟨⟨fun x y => Subtype.ext ?_⟩, ⟨⟨q.2.2.2, rfl⟩⟩⟩
        have hx := x.2; have hy := y.2
        exact (congrArg (fun t : Kind × A × A × M => t.2.2.2) hx).trans
          (congrArg (fun t : Kind × A × A × M => t.2.2.2) hy).symm
      · rw [Nat.card_eq_zero]
        left
        refine ⟨fun x => h ?_⟩
        have hx := x.2
        rw [← hx]; exact ⟨rfl, rfl, rfl⟩
    unfold Kc
    simp only [hsc]
    have : ∀ k a b, (if clex k g a b then (if k = q.1 ∧ a = q.2.1 ∧ b = q.2.2.1 then 1 else 0)
        else 0) = if k = q.1 ∧ a = q.2.1 ∧ b = q.2.2.1 then 1 else 0 := by
      intro k a b
      by_cases h1 : clex k g a b
      · rw [if_pos h1]
      · rw [if_neg h1, if_neg]
        rintro ⟨rfl, rfl, rfl⟩
        exact h1 hqc
    simp only [this]
    simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]

end Complete

end Proof
