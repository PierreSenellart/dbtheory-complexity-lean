import Proof.Defs

/-!
# Correctness of the instance
-/

set_option linter.unusedSectionVars false

namespace Red

open FirstOrder Language Structure DescriptiveComplexity Spec

/-! ## Names and facts -/

theorem nm_inj {s s' : Bool} {i i' : Fin 5} : nm s i = nm s' i' ↔ s = s' ∧ i = i' := by
  constructor
  · intro h
    simp only [nm] at h
    have hi := i.2; have hi' := i'.2
    cases s <;> cases s' <;> simp at h <;> first | omega | exact ⟨rfl, Fin.ext (by omega)⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem stepIdx_inj {p n p' n' : Bool} : stepIdx p n = stepIdx p' n' ↔ p = p' ∧ n = n' := by
  cases p <;> cases n <;> cases p' <;> cases n' <;> decide

theorem stepIdx_ne (p n : Bool) : stepIdx p n ≠ 4 := by
  cases p <;> cases n <;> decide

theorem mem_Bfacts {s : Bool} {a : Problem.Atom} :
    a ∈ Bfacts s ↔ a = ⟨nm s 4, [0, 1]⟩ ∨ ∃ p n b v : Bool,
      a = ⟨nm s (stepIdx p n), [b.toNat, v.toNat, (b || lit p n v).toNat]⟩ := by
  simp only [Bfacts, allB4, List.mem_cons, List.mem_map, List.mem_flatMap]
  constructor
  · rintro (h | ⟨q, hq, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q.1, q.2.1, q.2.2.1, q.2.2.2, rfl⟩
  · rintro (h | ⟨p, n, b, v, rfl⟩)
    · exact Or.inl h
    · refine Or.inr ⟨(p, n, b, v), ?_, rfl⟩
      cases p <;> cases n <;> cases b <;> cases v <;> simp

theorem mem_Zfacts {s : Bool} {a : Problem.Atom} :
    a ∈ Zfacts s ↔ a = ⟨nm s 4, [0, 0]⟩ ∨ ∃ p n : Bool, a = ⟨nm s (stepIdx p n), [0, 0, 0]⟩ := by
  simp only [Zfacts, allB2, List.mem_cons, List.mem_map, List.mem_flatMap]
  constructor
  · rintro (h | ⟨q, hq, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q.1, q.2, rfl⟩
  · rintro (h | ⟨p, n, rfl⟩)
    · exact Or.inl h
    · refine Or.inr ⟨(p, n), ?_, rfl⟩
      cases p <;> cases n <;> simp

/-- Membership of a fact of side `s'` in the example `exE s`. -/
theorem mem_exE {s s' : Bool} {i : Fin 5} {l : List ℕ} :
    (⟨nm s' i, l⟩ : Problem.Atom) ∈ (exE s).facts ↔
      (s' = s ∧ ⟨nm s' i, l⟩ ∈ Bfacts s) ∨ (s' = !s ∧ ⟨nm s' i, l⟩ ∈ Zfacts (!s)) := by
  simp only [exE, List.mem_append]
  constructor
  · rintro (h | h)
    · refine Or.inl ⟨?_, h⟩
      rcases mem_Bfacts.mp h with h | ⟨p, n, b, v, h⟩ <;>
        simp only [Problem.Atom.mk.injEq, nm_inj] at h <;> exact h.1.1
    · refine Or.inr ⟨?_, h⟩
      rcases mem_Zfacts.mp h with h | ⟨p, n, h⟩ <;>
        simp only [Problem.Atom.mk.injEq, nm_inj] at h <;> exact h.1.1
  · rintro (h | h)
    · exact Or.inl h.2
    · exact Or.inr h.2

/-! ## Groups -/

theorem side_sortIdx (s : Bool) (k : Fin 3) : side (sortIdx s k) = s := by
  cases s <;> fin_cases k <;> rfl

theorem akind_sortIdx (s : Bool) (k : Fin 3) : akind (sortIdx s k) = k := by
  cases s <;> fin_cases k <;> rfl

theorem sortIdx_inj {s s' : Bool} {k k' : Fin 3} : sortIdx s k = sortIdx s' k' ↔ s = s' ∧ k = k' := by
  cases s <;> cases s' <;> fin_cases k <;> fin_cases k' <;> decide

theorem eq_sortIdx (g : Fin 6) : g = sortIdx (side g) (akind g) := by
  fin_cases g <;> rfl


/-! ## The atoms of the query -/

section Atoms

variable {A : Type} [Language.satPair.Structure A] [LinearOrder A] [Fintype A]

/-- The number of the variable `v_x` of side `s`. -/
noncomputable abbrev vN (s : Bool) (x : A) : ℕ := varNum (mkV (sortIdx s 0) x x)
/-- The number of the variable `z_c` of side `s`. -/
noncomputable abbrev zN (s : Bool) (c : A) : ℕ := varNum (mkV (sortIdx s 1) c c)
/-- The number of the variable `s_{c,x}` of side `s`. -/
noncomputable abbrev sN (s : Bool) (c x : A) : ℕ := varNum (mkV (sortIdx s 2) c x)

open Classical in
theorem atomOf_first (s : Bool) (w : Fin 3 → A) :
    atomOf (sortIdx s 0) w = ⟨nm s (stepIdx (decide (PosR s (w 0) (w 1)))
      (decide (NegR s (w 0) (w 1)))), [zN s (w 0), vN s (w 1), sN s (w 0) (w 1)]⟩ := by
  simp only [atomOf, atomName, argIdx, target, side_sortIdx, akind_sortIdx, arity]
  simp [tspec, litc, List.finRange, List.ofFn]
  rfl

open Classical in
theorem atomOf_step (s : Bool) (w : Fin 3 → A) :
    atomOf (sortIdx s 1) w = ⟨nm s (stepIdx (decide (PosR s (w 0) (w 2)))
      (decide (NegR s (w 0) (w 2)))), [sN s (w 0) (w 1), vN s (w 2), sN s (w 0) (w 2)]⟩ := by
  simp only [atomOf, atomName, argIdx, target, side_sortIdx, akind_sortIdx, arity]
  simp [tspec, litc, List.finRange, List.ofFn]
  rfl

theorem atomOf_ends (s : Bool) (w : Fin 3 → A) :
    atomOf (sortIdx s 2) w = ⟨nm s 4, [zN s (w 0), sN s (w 0) (w 1)]⟩ := by
  simp only [atomOf, atomName, argIdx, target, side_sortIdx, akind_sortIdx, arity]
  simp [tspec, List.finRange, List.ofFn]
  rfl

open Classical in
theorem atomOf_first' (s : Bool) (c x y : A) :
    atomOf (sortIdx s 0) ![c, x, y] = ⟨nm s (stepIdx (decide (PosR s c x))
      (decide (NegR s c x))), [zN s c, vN s x, sN s c x]⟩ := atomOf_first s _

open Classical in
theorem atomOf_step' (s : Bool) (c x y : A) :
    atomOf (sortIdx s 1) ![c, x, y] = ⟨nm s (stepIdx (decide (PosR s c y))
      (decide (NegR s c y))), [sN s c x, vN s y, sN s c y]⟩ := atomOf_step s _

theorem atomOf_ends' (s : Bool) (c x y : A) :
    atomOf (sortIdx s 2) ![c, x, y] = ⟨nm s 4, [zN s c, sN s c x]⟩ := atomOf_ends s _

theorem aW_mkA (g : Fin 6) (w : Fin 3 → A) : aW (mkA g (w 0) (w 1) (w 2)) = w := by
  funext i; fin_cases i <;> rfl

theorem mem_aList (a : AIdx A) : a ∈ aList (A := A) := by
  simp [aList]

theorem mem_vList (a : V A) : a ∈ vList (A := A) := by
  simp [vList]

theorem mem_body {α : Problem.Atom} :
    α ∈ body A ↔ ∃ (g : Fin 6) (w : Fin 3 → A), Valid g w ∧ α = atomOf g w := by
  simp only [body, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ⟨_, hv⟩, rfl⟩
    exact ⟨_, _, hv, rfl⟩
  · rintro ⟨g, w, hv, rfl⟩
    refine ⟨mkA g (w 0) (w 1) (w 2), ⟨mem_aList _, ?_⟩, ?_⟩
    · rw [aW_mkA]; exact hv
    · rw [aW_mkA]; rfl

theorem varNum_inj {w w' : V A} : varNum w = varNum w' ↔ w = w' := by
  constructor
  · intro h
    have := Nat.pow_right_injective (le_refl 2) h
    exact (List.idxOf_inj (mem_vList w)).mp this
  · rintro rfl; rfl

end Atoms

/-! ## Order facts -/

section OrderFacts

variable {A : Type} [LinearOrder A] [Fintype A]

theorem exists_max [Nonempty A] : ∃ x : A, IsMaxP x :=
  ⟨Finset.univ.max' Finset.univ_nonempty, fun z => Finset.le_max' _ _ (Finset.mem_univ z)⟩

theorem exists_min [Nonempty A] : ∃ x : A, IsMinP x :=
  ⟨Finset.univ.min' Finset.univ_nonempty, fun z => Finset.min'_le _ _ (Finset.mem_univ z)⟩

theorem exists_pred {x : A} (hx : ¬IsMinP x) : ∃ x', SuccP x' x := by
  classical
  simp only [IsMinP, not_forall, not_le] at hx
  obtain ⟨z, hz⟩ := hx
  have hne : (Finset.univ.filter (· < x)).Nonempty := ⟨z, by simp [hz]⟩
  refine ⟨(Finset.univ.filter (· < x)).max' hne, ?_, ?_⟩
  · have := Finset.max'_mem _ hne
    simp only [Finset.mem_filter] at this
    exact this.2
  · rintro y ⟨h1, h2⟩
    have := Finset.le_max' (Finset.univ.filter (· < x)) y (by simp [h2])
    exact absurd h1 (not_lt.mpr this)

end OrderFacts

/-! ## Evaluation of the query on the examples -/

section Holds

variable {A : Type} [Language.satPair.Structure A] [LinearOrder A] [Fintype A]

theorem lit_decide {P N : Prop} [Decidable P] [Decidable N] {v : Bool} :
    lit (decide P) (decide N) v = true ↔ (P ∧ v = true) ∨ (N ∧ v = false) := by
  cases v <;> by_cases hP : P <;> by_cases hN : N <;> simp [lit, hP, hN]

theorem step_fact {s : Bool} {p n : Bool} {a b c : ℕ}
    (h : (⟨nm s (stepIdx p n), [a, b, c]⟩ : Problem.Atom) ∈ (exE s).facts) :
    ∃ bb v : Bool, a = bb.toNat ∧ b = v.toNat ∧ c = (bb || lit p n v).toNat := by
  rcases mem_exE.mp h with ⟨_, h⟩ | ⟨h', _⟩
  · rcases mem_Bfacts.mp h with h | ⟨p', n', bb, v, h⟩
    · simp only [Problem.Atom.mk.injEq, nm_inj] at h
      exact absurd h.1.2 (stepIdx_ne _ _)
    · simp only [Problem.Atom.mk.injEq, nm_inj, stepIdx_inj, List.cons.injEq, and_true] at h
      obtain ⟨⟨_, rfl, rfl⟩, rfl, rfl, rfl⟩ := h
      exact ⟨bb, v, rfl, rfl, rfl⟩
  · cases s <;> simp at h'

theorem ends_fact {s : Bool} {a b : ℕ}
    (h : (⟨nm s 4, [a, b]⟩ : Problem.Atom) ∈ (exE s).facts) : a = 0 ∧ b = 1 := by
  rcases mem_exE.mp h with ⟨_, h⟩ | ⟨h', _⟩
  · rcases mem_Bfacts.mp h with h | ⟨p', n', bb, v, h⟩
    · simp only [Problem.Atom.mk.injEq, List.cons.injEq, and_true] at h
      exact h.2
    · simp only [Problem.Atom.mk.injEq, nm_inj] at h
      exact absurd h.1.2.symm (stepIdx_ne _ _)
  · cases s <;> simp at h'

theorem toNat_eq_one {b : Bool} : b.toNat = 1 ↔ b = true := by cases b <;> simp

theorem toNat_eq_zero {b : Bool} : b.toNat = 0 ↔ b = false := by cases b <;> simp

/-- A homomorphism from the query to `exE s` gives a satisfying assignment of side `s`. -/
theorem sat_of_holds [Nonempty A] (s : Bool) (h : ℕ → ℕ)
    (hh : ∀ α ∈ body A, (⟨α.rel, α.args.map h⟩ : Problem.Atom) ∈ (exE s).facts) :
    ∃ ν : A → Prop, ∀ c, IsCl s c → ∃ x, (PosR s c x ∧ ν x) ∨ (NegR s c x ∧ ¬ν x) := by
  classical
  refine ⟨fun x => h (vN s x) = 1, fun c hc => ?_⟩
  have hat : ∀ g (w : Fin 3 → A), Valid g w →
      (⟨(atomOf g w).rel, (atomOf g w).args.map h⟩ : Problem.Atom) ∈ (exE s).facts :=
    fun g w hv => hh _ (mem_body.mpr ⟨g, w, hv, rfl⟩)
  obtain ⟨xm, hxm⟩ := exists_max (A := A)
  have hend := hat (sortIdx s 2) ![c, xm, xm]
    ⟨by rw [side_sortIdx]; exact hc, by simp [akind_sortIdx], by simp [akind_sortIdx],
      fun _ => ⟨hxm, rfl⟩⟩
  rw [atomOf_ends'] at hend
  obtain ⟨hz, hs⟩ := ends_fact hend
  -- the chain
  have key : ∀ x, h (sN s c x) = 1 → ∃ y, (PosR s c y ∧ h (vN s y) = 1) ∨
      (NegR s c y ∧ ¬h (vN s y) = 1) := by
    intro x
    induction x using WellFoundedLT.induction with
    | _ x ih =>
      intro hx
      by_cases hmin : IsMinP x
      · have hf := hat (sortIdx s 0) ![c, x, x]
          ⟨by rw [side_sortIdx]; exact hc, fun _ => ⟨hmin, rfl⟩, by simp [akind_sortIdx],
            by simp [akind_sortIdx]⟩
        rw [atomOf_first'] at hf
        obtain ⟨bb, v, h1, h2, h3⟩ := step_fact hf
        rw [hz] at h1
        have hbb : bb = false := (toNat_eq_zero.mp h1.symm)
        subst hbb
        rw [hx] at h3
        have hl := toNat_eq_one.mp h3.symm
        simp only [Bool.false_or] at hl
        refine ⟨x, ?_⟩
        rcases lit_decide.mp hl with ⟨hp, hv⟩ | ⟨hn, hv⟩
        · exact Or.inl ⟨hp, by rw [h2, hv]; rfl⟩
        · exact Or.inr ⟨hn, by rw [h2, hv]; simp⟩
      · obtain ⟨x', hx'⟩ := exists_pred hmin
        have hf := hat (sortIdx s 1) ![c, x', x]
          ⟨by rw [side_sortIdx]; exact hc, by simp [akind_sortIdx], fun _ => hx',
            by simp [akind_sortIdx]⟩
        rw [atomOf_step'] at hf
        obtain ⟨bb, v, h1, h2, h3⟩ := step_fact hf
        rw [hx] at h3
        have hl := toNat_eq_one.mp h3.symm
        cases bb
        · simp only [Bool.false_or] at hl
          refine ⟨x, ?_⟩
          rcases lit_decide.mp hl with ⟨hp, hv⟩ | ⟨hn, hv⟩
          · exact Or.inl ⟨hp, by rw [h2, hv]; rfl⟩
          · exact Or.inr ⟨hn, by rw [h2, hv]; simp⟩
        · exact ih x' hx'.1 h1
  exact key xm hs

theorem decide_toNat_eq {P : Prop} [Decidable P] {b : Bool} (h : P ↔ b = true) :
    (decide P).toNat = b.toNat := by
  cases b <;> by_cases hP : P <;> simp_all

/-- A satisfying assignment of side `s` gives a homomorphism from the query to `exE s`. -/
theorem holds_of_sat (s : Bool) (ν : A → Prop)
    (hν : ∀ c, IsCl s c → ∃ x, (PosR s c x ∧ ν x) ∨ (NegR s c x ∧ ¬ν x)) :
    (query A).Holds (exE s) := by
  classical
  let Lt : A → A → Prop := fun c y => (PosR s c y ∧ ν y) ∨ (NegR s c y ∧ ¬ν y)
  let H : V A → ℕ := fun w =>
    if (ofLex w).1 = sortIdx s 0 then (decide (ν (ofLex (ofLex w).2).1)).toNat
    else if (ofLex w).1 = sortIdx s 2 then
      (decide (∃ y ≤ (ofLex (ofLex w).2).2, Lt (ofLex (ofLex w).2).1 y)).toNat
    else 0
  have hH : ∀ σ a b, H (mkV σ a b) = if σ = sortIdx s 0 then (decide (ν a)).toNat
      else if σ = sortIdx s 2 then (decide (∃ y ≤ b, Lt a y)).toNat else 0 :=
    fun _ _ _ => rfl
  let h : ℕ → ℕ := fun n => if hn : ∃ w, varNum w = n then H hn.choose else 0
  have hv : ∀ w, h (varNum w) = H w := by
    intro w
    have hn : ∃ w', varNum w' = varNum w := ⟨w, rfl⟩
    simp only [h, dite_cond_eq_true (eq_true hn)]
    rw [varNum_inj.mp hn.choose_spec]
  have h0 : ∀ kd (a b : A), sortIdx (!s) kd ≠ sortIdx s 0 ∧ sortIdx (!s) kd ≠ sortIdx s 2 := by
    intro kd a b
    constructor <;> intro e <;> have := (sortIdx_inj.mp e).1 <;> cases s <;> simp at this
  have hother : ∀ kd (a b : A), h (varNum (mkV (sortIdx (!s) kd) a b)) = 0 := by
    intro kd a b
    rw [hv, hH, if_neg (h0 kd a b).1, if_neg (h0 kd a b).2]
  have hvv : ∀ x : A, h (vN s x) = (decide (ν x)).toNat := by
    intro x; rw [hv, hH, if_pos rfl]
  have hzz : ∀ c : A, h (zN s c) = 0 := by
    intro c; rw [hv, hH, if_neg (fun e => by simp [sortIdx_inj] at e),
      if_neg (fun e => by simp [sortIdx_inj] at e)]
  have hss : ∀ c x : A, h (sN s c x) = (decide (∃ y ≤ x, Lt c y)).toNat := by
    intro c x; rw [hv, hH, if_neg (fun e => by simp [sortIdx_inj] at e), if_pos rfl]
  refine ⟨h, fun α hα => ?_, rfl⟩
  obtain ⟨g, w, hw, rfl⟩ := mem_body.mp hα
  obtain ⟨s', k, rfl⟩ : ∃ s' k, g = sortIdx s' k := ⟨_, _, eq_sortIdx g⟩
  have hw3 : w = ![w 0, w 1, w 2] := by funext i; fin_cases i <;> rfl
  obtain ⟨hcl, h0', h1', h2'⟩ := hw
  rw [side_sortIdx] at hcl
  rw [akind_sortIdx] at h0' h1' h2'
  rw [hw3]
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases Bool.eq_or_eq_not s' s with rfl | rfl
  · rcases hk with rfl | rfl | rfl
    · obtain ⟨hmin, -⟩ := h0' rfl
      rw [atomOf_first']
      simp only [List.map_cons, List.map_nil, hvv, hzz, hss]
      refine mem_exE.mpr (Or.inl ⟨rfl, mem_Bfacts.mpr (Or.inr ⟨decide (PosR s' (w 0) (w 1)),
        decide (NegR s' (w 0) (w 1)), false, decide (ν (w 1)),
        ?_⟩)⟩)
      simp only [Problem.Atom.mk.injEq, true_and, List.cons.injEq, and_true, Bool.false_or]
      refine ⟨rfl, decide_toNat_eq ?_⟩
      rw [lit_decide]
      constructor
      · rintro ⟨y, hy, hl⟩
        have : y = w 1 := le_antisymm hy (hmin y)
        subst this
        rcases hl with ⟨hp, hn⟩ | ⟨hp, hn⟩
        · exact Or.inl ⟨hp, by simpa using hn⟩
        · exact Or.inr ⟨hp, by simpa using hn⟩
      · rintro (⟨hp, hn⟩ | ⟨hp, hn⟩)
        · exact ⟨w 1, le_refl _, Or.inl ⟨hp, by simpa using hn⟩⟩
        · exact ⟨w 1, le_refl _, Or.inr ⟨hp, by simpa using hn⟩⟩
    · have hsucc := h1' rfl
      rw [atomOf_step']
      simp only [List.map_cons, List.map_nil, hvv, hss]
      refine mem_exE.mpr (Or.inl ⟨rfl, mem_Bfacts.mpr (Or.inr ⟨decide (PosR s' (w 0) (w 2)),
        decide (NegR s' (w 0) (w 2)), decide (∃ y ≤ w 1, Lt (w 0) y), decide (ν (w 2)), ?_⟩)⟩)
      simp only [Problem.Atom.mk.injEq, true_and, List.cons.injEq, and_true]
      refine decide_toNat_eq ?_
      rw [Bool.or_eq_true, lit_decide, decide_eq_true_iff]
      constructor
      · rintro ⟨y, hy, hl⟩
        rcases lt_or_eq_of_le hy with hy | rfl
        · have : y ≤ w 1 := by
            by_contra hc
            exact hsucc.2 y ⟨lt_of_not_ge hc, hy⟩
          exact Or.inl ⟨y, this, hl⟩
        · right
          rcases hl with ⟨hp, hn⟩ | ⟨hp, hn⟩
          · exact Or.inl ⟨hp, by simpa using hn⟩
          · exact Or.inr ⟨hp, by simpa using hn⟩
      · rintro (⟨y, hy, hl⟩ | (⟨hp, hn⟩ | ⟨hp, hn⟩))
        · exact ⟨y, hy.trans hsucc.1.le, hl⟩
        · exact ⟨w 2, le_refl _, Or.inl ⟨hp, by simpa using hn⟩⟩
        · exact ⟨w 2, le_refl _, Or.inr ⟨hp, by simpa using hn⟩⟩
    · obtain ⟨hmax, -⟩ := h2' rfl
      rw [atomOf_ends']
      simp only [List.map_cons, List.map_nil, hzz, hss]
      refine mem_exE.mpr (Or.inl ⟨rfl, mem_Bfacts.mpr (Or.inl ?_)⟩)
      obtain ⟨y, hy⟩ := hν _ hcl
      have : (∃ y ≤ w 1, Lt (w 0) y) := ⟨y, hmax y, hy⟩
      simp [this]
  · rcases hk with rfl | rfl | rfl
    · rw [atomOf_first']
      simp only [List.map_cons, List.map_nil, hother]
      exact mem_exE.mpr (Or.inr ⟨rfl, mem_Zfacts.mpr (Or.inr ⟨_, _, rfl⟩)⟩)
    · rw [atomOf_step']
      simp only [List.map_cons, List.map_nil, hother]
      exact mem_exE.mpr (Or.inr ⟨rfl, mem_Zfacts.mpr (Or.inr ⟨_, _, rfl⟩)⟩)
    · rw [atomOf_ends']
      simp only [List.map_cons, List.map_nil, hother]
      exact mem_exE.mpr (Or.inr ⟨rfl, mem_Zfacts.mpr (Or.inl rfl)⟩)

theorem holds_iff [Nonempty A] (s : Bool) :
    (query A).Holds (exE s) ↔ SatWith A (clSym s) (posSym s) (negSym s) := by
  rw [satWith_side]
  constructor
  · rintro ⟨h, hh, -⟩
    exact sat_of_holds s h hh
  · rintro ⟨ν, hν⟩
    exact holds_of_sat s ν hν

end Holds

/-! ## The instance is a yes-instance iff the pair is in SAT-UNSAT -/

section Yes

variable {A : Type} [Language.satPair.Structure A] [LinearOrder A] [Fintype A]

/-- The arity of a relation name. -/
def arOf (n : ℕ) : ℕ := if n = nm false 4 ∨ n = nm true 4 then 2 else 3

theorem arOf_step (s p n : Bool) : arOf (nm s (stepIdx p n)) = 3 := by
  simp only [arOf, nm_inj]
  rw [if_neg]
  rintro (h | h) <;> exact stepIdx_ne _ _ h.2

theorem arOf_ends (s : Bool) : arOf (nm s 4) = 2 := by
  cases s <;> simp [arOf]

theorem symbol_body {α : Problem.Atom} (h : α ∈ body A) : α.args.length = arOf α.rel := by
  obtain ⟨g, w, -, rfl⟩ := mem_body.mp h
  obtain ⟨s', k, rfl⟩ : ∃ s' k, g = sortIdx s' k := ⟨_, _, eq_sortIdx g⟩
  have hw3 : w = ![w 0, w 1, w 2] := by funext i; fin_cases i <;> rfl
  rw [hw3]
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl
  · rw [atomOf_first']; simp [arOf_step]
  · rw [atomOf_step']; simp [arOf_step]
  · rw [atomOf_ends']; simp [arOf_ends]

theorem symbol_facts {s : Bool} {α : Problem.Atom} (h : α ∈ (exE s).facts) :
    α.args.length = arOf α.rel := by
  simp only [exE, List.mem_append] at h
  rcases h with h | h
  · rcases mem_Bfacts.mp h with rfl | ⟨p, n, b, v, rfl⟩
    · simp [arOf_ends]
    · simp [arOf_step]
  · rcases mem_Zfacts.mp h with rfl | ⟨p, n, rfl⟩
    · simp [arOf_ends]
    · simp [arOf_step]

theorem schema_ar {σ : ℕ × ℕ} (h : σ ∈ (inst A).schema) : σ.2 = arOf σ.1 := by
  rcases h with ⟨α, hα, rfl⟩ | ⟨e, he, f, hf, rfl⟩
  · exact symbol_body hα
  · simp only [inst, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at he
    rcases he with rfl | rfl <;> exact symbol_facts hf

/-- A query is a ⪯^cod-specialization for itself exactly when it is in the language and fits. -/
theorem isCodSpecialization_self (S : Problem.Schema) (k : ℕ) (q : Problem.CQ)
    (pos neg : List Problem.DataExample) :
    Problem.IsCodSpecialization S k q pos neg q ↔ q.InL S k ∧ Problem.Fits pos neg q := by
  constructor
  · rintro ⟨⟨h1, h2, -⟩, -⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, h2, fun _ _ _ h => h⟩, ?_⟩
    rintro ⟨q'', -, -, hlt⟩
    exact hlt (fun e _ _ hx => absurd hx (by simp))

/-- The bound on the number of examples. -/
def N2 : Problem.Param := (2 : ℕ)

theorem isYes_iff [Nonempty A] : Problem.IsYes N2 (inst A) ↔ SATUNSAT A := by
  rw [satUnsat_iff, ← holds_iff, ← holds_iff]
  have hwf : (inst A).WellFormed := by
    refine ⟨fun σ hσ τ hτ he => ?_, ?_, ?_, rfl, ?_⟩
    · rw [schema_ar hσ, schema_ar hτ, he]
    · intro x hx; simp [inst, query] at hx
    · intro x hx; simp [inst, query] at hx
    · intro e he
      simp only [inst, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at he
      rcases he with rfl | rfl <;> rfl
  have hL : (query A).InL (inst A).schema (inst A).query.answer.length := by
    refine ⟨fun x hx => by simp [query] at hx, rfl, fun α hα => ?_⟩
    exact Or.inl ⟨α, hα, rfl⟩
  constructor
  · rintro ⟨-, -, h⟩
    obtain ⟨-, hp, hn⟩ := (isCodSpecialization_self _ _ _ _ _).mp h
    exact ⟨hp _ (by simp [inst]), hn _ (by simp [inst])⟩
  · rintro ⟨hp, hn⟩
    refine ⟨hwf, by simp [inst, N2], (isCodSpecialization_self _ _ _ _ _).mpr ⟨hL, ?_, ?_⟩⟩
    · intro e he; simp only [inst, List.mem_cons, List.not_mem_nil, or_false] at he
      subst he; exact hp
    · intro e he; simp only [inst, List.mem_cons, List.not_mem_nil, or_false] at he
      subst he; exact hn

end Yes

end Red
