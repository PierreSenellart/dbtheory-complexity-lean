import Proof.Interp

/-!
# The shape of the interpreted query

The interpreted structure has exactly four variables, its atoms are the `K`-atom,
the two `Σ*`-atoms and the `Lⱼ`-atoms, and their languages are those of the automata
of `Proof.Auto`. So its satisfaction is `Proof.DeltaSat`.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

open Gd

/-- The least element of `A`. -/
noncomputable def amin0 (A : Type) [LinearOrder A] [Finite A] [Nonempty A] : A :=
  (Finite.exists_min (id : A → A)).choose

theorem amin0_le (z : A) : amin0 A ≤ z := (Finite.exists_min (id : A → A)).choose_spec z

/-- Not a variable tag. -/
def NotVar : Tag → Prop
  | .var _ => False
  | _ => True

/-- An element of the interpreted structure with a non-variable tag. -/
def mk (q : Tag) (v : Fin 2 → A) (h : NotVar q) : B A :=
  ⟨(q, v), (dom_iff _ _).mpr (by cases q <;> simp_all [NotVar, domG, sem])⟩

/-- The variable elements. -/
noncomputable def varE (i : Fin 4) : B A :=
  ⟨(.var i, fun _ => amin0 A), (dom_iff _ _).mpr (by simp [domG, sem, amin0_le])⟩

theorem eq_varE {x : B A} {i : Fin 4} (h : x.1.1 = .var i) : x = varE i := by
  obtain ⟨⟨t, v⟩, hd⟩ := x
  simp only at h
  subst h
  have := (dom_iff _ _).mp hd
  simp only [domG, sem] at this
  apply Subtype.ext
  simp only [varE, Prod.mk.injEq, true_and]
  funext j
  fin_cases j
  · exact le_antisymm (this.1 _) (amin0_le _)
  · exact le_antisymm (this.2 _) (amin0_le _)

/-- A fixed tuple. -/
noncomputable def v0 : Fin 2 → A := fun _ => amin0 A

/-- The `K`-atom. -/
noncomputable def atK : B A := mk .aK v0 trivial

/-- The `Σ*`-atoms. -/
noncomputable def atS (b : Bool) : B A := mk (.aS b) v0 trivial

theorem src_tag {x v : B A} (h : Spec.Src 10 x v) :
    (x.1.1 = .aK ∧ v.1.1 = .var 0) ∨ (x.1.1 = .aS false ∧ v.1.1 = .var 0) ∨
      (x.1.1 = .aS true ∧ v.1.1 = .var 2) ∨ (∃ k, x.1.1 = .aL k ∧ v.1.1 = .var 1) := by
  rw [src_iff] at h
  obtain ⟨⟨tx, vx⟩, _⟩ := x
  obtain ⟨⟨tv, vv⟩, _⟩ := v
  simp only at h ⊢
  rcases tx with _ | _ | (_ | _) | k | _ | _ | _ | _ <;>
    rcases tv with i | _ | _ | _ | _ | _ | _ | _ <;> simp [srcG, sem] at h ⊢
  all_goals first
    | (fin_cases i <;> simp_all [srcG, sem])
    | skip

theorem tgt_tag {x v : B A} (h : Spec.Tgt 10 x v) :
    (x.1.1 = .aK ∧ v.1.1 = .var 3) ∨ (x.1.1 = .aS false ∧ v.1.1 = .var 1) ∨
      (x.1.1 = .aS true ∧ v.1.1 = .var 3) ∨ (∃ k, x.1.1 = .aL k ∧ v.1.1 = .var 2) := by
  rw [tgt_iff] at h
  obtain ⟨⟨tx, vx⟩, _⟩ := x
  obtain ⟨⟨tv, vv⟩, _⟩ := v
  simp only at h ⊢
  rcases tx with _ | _ | (_ | _) | k | _ | _ | _ | _ <;>
    rcases tv with i | _ | _ | _ | _ | _ | _ | _ <;> simp [tgtG, sem] at h ⊢
  all_goals first
    | (fin_cases i <;> simp_all [tgtG, sem])
    | skip

theorem src_atK : Spec.Src 10 (atK (A := A)) (varE 0) := by
  rw [src_iff]; simp [atK, mk, varE, srcG, sem]

theorem tgt_atK : Spec.Tgt 10 (atK (A := A)) (varE 3) := by
  rw [tgt_iff]; simp [atK, mk, varE, tgtG, sem]

theorem src_atS0 : Spec.Src 10 (atS (A := A) false) (varE 0) := by
  rw [src_iff]; simp [atS, mk, varE, srcG, sem]

theorem tgt_atS0 : Spec.Tgt 10 (atS (A := A) false) (varE 1) := by
  rw [tgt_iff]; simp [atS, mk, varE, tgtG, sem]

theorem src_atS1 : Spec.Src 10 (atS (A := A) true) (varE 2) := by
  rw [src_iff]; simp [atS, mk, varE, srcG, sem]

theorem tgt_atS1 : Spec.Tgt 10 (atS (A := A) true) (varE 3) := by
  rw [tgt_iff]; simp [atS, mk, varE, tgtG, sem]

theorem tgt_aL {x : B A} {k : LK} (hx : x.1.1 = .aL k) : Spec.Tgt 10 x (varE 2) := by
  rw [tgt_iff, hx]; simp [varE, tgtG, sem]

theorem isVar_iff (y : B A) : Spec.IsVar 10 y ↔ ∃ i, y = varE i := by
  constructor
  · rintro (⟨x, w, h1, -⟩ | ⟨x, u, -, h2⟩)
    · rcases src_tag h1 with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, -, h⟩ <;> exact ⟨_, eq_varE h⟩
    · rcases tgt_tag h2 with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, -, h⟩ <;> exact ⟨_, eq_varE h⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl ⟨atK, varE 3, src_atK, tgt_atK⟩
    · exact Or.inr ⟨atS false, varE 0, src_atS0, tgt_atS0⟩
    · exact Or.inl ⟨atS true, varE 3, src_atS1, tgt_atS1⟩
    · exact Or.inr ⟨atK, varE 0, src_atK, tgt_atK⟩

theorem card_vars : Nat.card {y : B A // Spec.IsVar 10 y} ≤ 4 := by
  have hinj : Function.Injective fun y : {y : B A // Spec.IsVar 10 y} =>
      ((isVar_iff y.1).mp y.2).choose := by
    intro y y' h
    apply Subtype.ext
    rw [((isVar_iff y.1).mp y.2).choose_spec, ((isVar_iff y'.1).mp y'.2).choose_spec]
    exact congrArg varE h
  simpa using Nat.card_le_card_of_injective _ hinj

theorem overAlph : Spec.OverAlph 10 (B A) := by
  intro x v w _ _ s t h
  rw [trans_iff] at h
  simp [transG, sem] at h

/-! ### Languages of the atoms -/

theorem accepts_of_sim {σ : Type} (M : NFA (Fin 10) σ) (g : σ → B A) (x : B A)
    (hg : ∀ s c t, Spec.Trans 10 c.castSucc x (g s) t ↔ ∃ s', s' ∈ M.step s c ∧ g s' = t)
    (hstart : ∀ t, Spec.Init 10 x t ↔ ∃ s ∈ M.start, g s = t)
    (hacc : ∀ s, Spec.Final 10 x (g s) ↔ s ∈ M.accept) :
    (Spec.nfaOf 10 x).accepts = M.accepts := by
  refine (Spec.accepts_eq_of_sim M (Spec.nfaOf 10 x) g (fun s c => ?_) ?_ hacc).symm
  · ext t
    simp only [Spec.nfaOf, Set.mem_setOf_eq, Set.mem_image]
    exact hg s c t
  · ext t
    simp only [Spec.nfaOf, Set.mem_setOf_eq, Set.mem_image]
    exact hstart t

theorem castSucc_lt (c : Fin 10) : (Fin.castSucc c : Fin 11).val < 10 := c.isLt

theorem transG_castSucc (c : Fin 10) (ta ts tt : Tag) :
    transG c.castSucc ta ts tt = transL (Lt.ofFin c) ta ts tt := by
  simp [transG]

/-- The `K`-atom state map. -/
def gK (s : St A (Fin 3)) : B A := mk (.kq s.1) s.2 trivial

theorem lang_K {x : B A} (hx : x.1.1 = .aK) :
    (Spec.nfaOf 10 x).accepts = (comap (KNFA A)).accepts := by
  refine accepts_of_sim _ gK x (fun s c t => ?_) (fun t => ?_) (fun s => ?_)
  · rw [trans_iff, transG_castSucc, hx]
    obtain ⟨⟨tt, vt⟩, ht⟩ := t
    simp only [gK, mk]
    constructor
    · intro h
      rcases tt <;> simp [transL, sem] at h
      exact ⟨(_, vt), h, rfl⟩
    · rintro ⟨⟨j, v'⟩, h, he⟩
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simpa [transL, sem, comap, KNFA] using h
  · rw [init_iff, hx]
    obtain ⟨⟨tt, vt⟩, ht⟩ := t
    simp only [gK, mk]
    constructor
    · intro h
      rcases tt <;> simp [initB] at h
      rename_i i
      fin_cases i <;> simp at h
      exact ⟨(0, vt), rfl, rfl⟩
    · rintro ⟨⟨j, v'⟩, h, he⟩
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp only [comap, KNFA, Set.mem_setOf_eq] at h
      subst h; rfl
  · rw [final_iff, hx]
    simp only [gK, mk, comap, KNFA, Set.mem_setOf_eq]
    obtain ⟨i, v⟩ := s
    fin_cases i <;> simp [finalB]

/-- The `Σ*`-atom state map. -/
def gS (s : St A Unit) : B A := mk .sq s.2 trivial

theorem lang_S {x : B A} {b : Bool} (hx : x.1.1 = .aS b) :
    (Spec.nfaOf 10 x).accepts = (comap (SNFA A)).accepts := by
  refine accepts_of_sim _ gS x (fun s c t => ?_) (fun t => ?_) (fun s => ?_)
  · rw [trans_iff, transG_castSucc, hx]
    obtain ⟨⟨tt, vt⟩, ht⟩ := t
    simp only [gS, mk]
    constructor
    · intro h
      rcases tt <;> simp [transL, sem] at h
      exact ⟨((), vt), trivial, rfl⟩
    · rintro ⟨⟨j, v'⟩, -, he⟩
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp [transL, sem]
  · rw [init_iff, hx]
    obtain ⟨⟨tt, vt⟩, ht⟩ := t
    simp only [gS, mk]
    constructor
    · intro h
      rcases tt <;> simp [initB] at h
      exact ⟨((), vt), trivial, rfl⟩
    · rintro ⟨⟨j, v'⟩, -, he⟩
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rfl
  · rw [final_iff, hx]
    simp [gS, mk, comap, SNFA, finalB]

theorem mem_SNFA (w : List (Fin 10)) : w ∈ (comap (SNFA A)).accepts := by
  rw [mem_accepts_iff]
  refine ⟨((), (v0 : Fin 2 → A)), trivial, ((), (v0 : Fin 2 → A)), trivial, ?_⟩
  induction w with
  | nil => simp
  | cons a w ih => exact reach_step (Set.mem_univ _) ih

/-- The `Lⱼ`-atom state map. -/
def gL (s : St A EQ ⊕ St A GQ) : B A :=
  match s with
  | Sum.inl s => mk (.e s.1) s.2 trivial
  | Sum.inr s => mk (.g s.1) s.2 trivial

/-- The automaton of an `Lⱼ`-atom of kind `k` with tuple `va`. -/
def LNFA (k : LK) (va : Fin 2 → A) : NFA Lt (St A EQ ⊕ St A GQ) :=
  NFA.sum' (ENFA va) (GNFA k va)

theorem lang_L {x : B A} {k : LK} (hx : x.1.1 = .aL k) :
    (Spec.nfaOf 10 x).accepts = (comap (LNFA k x.1.2)).accepts := by
  refine accepts_of_sim _ gL x (fun s c t => ?_) (fun t => ?_) (fun s => ?_)
  · rw [trans_iff, transG_castSucc, hx]
    obtain ⟨⟨tt, vt⟩, ht⟩ := t
    rcases s with ⟨q, vs⟩ | ⟨q, vs⟩
    · simp only [gL, mk]
      constructor
      · intro h
        rcases tt <;> simp [transL, sem] at h
        exact ⟨Sum.inl (_, vt), ⟨(_, vt), h, rfl⟩, rfl⟩
      · rintro ⟨s', ⟨⟨q', v'⟩, h, rfl⟩, he⟩
        simp only [gL, mk, Subtype.mk.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        simpa [transL, ENFA] using h
    · simp only [gL, mk]
      constructor
      · intro h
        rcases tt <;> simp [transL, sem] at h
        exact ⟨Sum.inr (_, vt), ⟨(_, vt), h, rfl⟩, rfl⟩
      · rintro ⟨s', ⟨⟨q', v'⟩, h, rfl⟩, he⟩
        simp only [gL, mk, Subtype.mk.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        simpa [transL, GNFA] using h
  · rw [init_iff, hx]
    obtain ⟨⟨tt, vt⟩, ht⟩ := t
    constructor
    · intro h
      rcases tt with _ | _ | _ | _ | _ | _ | q | q <;> simp [initB] at h
      · rcases q <;> simp at h
        exact ⟨Sum.inl (.a0, vt), Or.inl ⟨(.a0, vt), rfl, rfl⟩, rfl⟩
      · rcases q <;> simp at h
        exact ⟨Sum.inr (.g0, vt), Or.inr ⟨(.g0, vt), rfl, rfl⟩, rfl⟩
    · rintro ⟨s, hs, he⟩
      rcases hs with ⟨⟨q, v⟩, hq, rfl⟩ | ⟨⟨q, v⟩, hq, rfl⟩
      · simp only [ENFA, Set.mem_setOf_eq] at hq
        subst hq
        simp only [gL, mk, Subtype.mk.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        rfl
      · simp only [GNFA, Set.mem_setOf_eq] at hq
        subst hq
        simp only [gL, mk, Subtype.mk.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        rfl
  · rw [final_iff, hx]
    rcases s with ⟨q, v⟩ | ⟨q, v⟩
    · simp only [gL, mk, finalB, comap, LNFA, NFA.sum', Set.mem_union, Set.mem_image]
      constructor
      · intro h; exact Or.inl ⟨(q, v), h, rfl⟩
      · rintro (⟨⟨q', v'⟩, h, he⟩ | ⟨_, _, he⟩)
        · cases he; exact h
        · cases he
    · simp only [gL, mk, finalB, comap, LNFA, NFA.sum', Set.mem_union, Set.mem_image]
      constructor
      · intro h; exact Or.inr ⟨(q, v), h, rfl⟩
      · rintro (⟨_, _, he⟩ | ⟨⟨q', v'⟩, h, he⟩)
        · cases he
        · cases he; exact h

/-! ### Satisfaction -/

variable (A) in
/-- The `Lⱼ`-atoms: elements tagged `aL k` with their source variable. -/
def JL := {x : B A // ∃ k, x.1.1 = .aL k ∧ Spec.Src 10 x (varE 1)}

variable (A) in
/-- Their languages. -/
noncomputable def LsL (j : JL A) : _root_.Language (Fin 10) := (Spec.nfaOf 10 j.1).accepts

variable (A) in
/-- The language of the `K`-atom. -/
def KL : _root_.Language (Fin 10) := (comap (KNFA A)).accepts

theorem sat_iff (G : Problem.GraphDB 10) : Spec.SatIn 10 (B A) G ↔ DeltaSat (KL A) (JL A) (LsL A) G := by
  unfold Spec.SatIn Spec.AbsSat DeltaSat
  have hv : ∀ i, Spec.IsVar 10 (varE (A := A) i) := fun i => (isVar_iff _).mpr ⟨i, rfl⟩
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f ⟨_, hv 0⟩, f ⟨_, hv 1⟩, f ⟨_, hv 2⟩, f ⟨_, hv 3⟩, ?_, ?_, fun j => ?_, ?_⟩
    · obtain ⟨w, hw, hp⟩ := hf ⟨(atK, varE 0, varE 3), src_atK, tgt_atK⟩
      refine ⟨w, ?_, hp⟩
      have hw' : w ∈ (Spec.nfaOf 10 (atK (A := A))).accepts := hw
      rw [lang_K (x := atK) rfl] at hw'
      exact hw'
    · obtain ⟨w, -, hp⟩ := hf ⟨(atS false, varE 0, varE 1), src_atS0, tgt_atS0⟩
      exact ⟨w, hp⟩
    · obtain ⟨k, hk, hs⟩ := j.2
      obtain ⟨w, hw, hp⟩ := hf ⟨(j.1, varE 1, varE 2), hs, tgt_aL hk⟩
      exact ⟨w, hw, hp⟩
    · obtain ⟨w, -, hp⟩ := hf ⟨(atS true, varE 2, varE 3), src_atS1, tgt_atS1⟩
      exact ⟨w, hp⟩
  · rintro ⟨a, b, c, d, ⟨u, hu, hpu⟩, ⟨w1, hp1⟩, hL, ⟨w2, hp2⟩⟩
    let f : {v : B A // Spec.IsVar 10 v} → Fin G.n := fun v =>
      match v.1.1.1 with
      | .var 0 => a
      | .var 1 => b
      | .var 2 => c
      | _ => d
    refine ⟨f, fun o => ?_⟩
    obtain ⟨⟨x, s, t⟩, hs, ht⟩ := o
    have hs' := src_tag hs
    have ht' := tgt_tag ht
    rcases hs' with ⟨hx, hsv⟩ | ⟨hx, hsv⟩ | ⟨hx, hsv⟩ | ⟨k, hx, hsv⟩ <;>
      rcases ht' with ⟨hx', htv⟩ | ⟨hx', htv⟩ | ⟨hx', htv⟩ | ⟨k', hx', htv⟩ <;>
      rw [hx] at hx' <;> simp at hx'
    · refine ⟨u, ?_, ?_⟩
      · show u ∈ (Spec.nfaOf 10 x).accepts
        rw [lang_K hx]; exact hu
      · show G.PathLabel (f ⟨s, _⟩) u (f ⟨t, _⟩)
        simp only [f]; rw [hsv, htv]; exact hpu
    · refine ⟨w1, ?_, ?_⟩
      · show w1 ∈ (Spec.nfaOf 10 x).accepts
        rw [lang_S hx]; exact mem_SNFA w1
      · show G.PathLabel (f ⟨s, _⟩) w1 (f ⟨t, _⟩)
        simp only [f]; rw [hsv, htv]; exact hp1
    · refine ⟨w2, ?_, ?_⟩
      · show w2 ∈ (Spec.nfaOf 10 x).accepts
        rw [lang_S hx]; exact mem_SNFA w2
      · show G.PathLabel (f ⟨s, _⟩) w2 (f ⟨t, _⟩)
        simp only [f]; rw [hsv, htv]; exact hp2
    · have hj : ∃ k, x.1.1 = .aL k ∧ Spec.Src 10 x (varE 1) :=
        ⟨k, hx, (eq_varE hsv) ▸ hs⟩
      obtain ⟨w, hw, hp⟩ := hL ⟨x, hj⟩
      refine ⟨w, hw, ?_⟩
      show G.PathLabel (f ⟨s, _⟩) w (f ⟨t, _⟩)
      simp only [f]; rw [hsv, htv]; exact hp

end Proof
