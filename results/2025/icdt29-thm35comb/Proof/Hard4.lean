import Proof.Hard3

/-!
# Hardness, part 4: a derivation gives a reachable target state
-/

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

attribute [local instance low] Classical.propDecidable

variable {A : Type} [Language.transSys.Structure A] [LinearOrder A] [Fintype A]

theorem clAtom_mem {P : A → Prop} {c : A} (hc : P c) :
    Atom.rel (cR c) ((els A).map vV) ∈ clAtoms A P :=
  rel_clAtoms.mpr ⟨c, hc, rfl, rfl⟩

theorem readAtom_mem {x : A} (hx : StateP x) : Atom.eq (vV x) [.var (sV x)] ∈ readAtoms A :=
  List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨mem_els x, by simpa using hx⟩, rfl⟩

theorem writeAtom_mem {x y : A} (hx : StateP x) (hxy : NextP x y) :
    Atom.eq (vV y) [.var (tV x)] ∈ writeAtoms A :=
  List.mem_flatMap.mpr ⟨x, mem_els x, List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨mem_els y,
    by simpa using And.intro hx hxy⟩, rfl⟩⟩

theorem selfAtom_mem {f : A → ℕ} (e : A) : Atom.eq (f e) [.var (f e)] ∈ selfAtoms A f :=
  List.mem_map.mpr ⟨e, mem_els e, rfl⟩

theorem applySubst_var1 (θ : ℕ → List ℕ) (x : ℕ) : applySubst θ [.var x] = θ x := by
  simp [applySubst]

/-- Clause atoms of a rule body give the clauses. -/
theorem clauses_of {θ : ℕ → List ℕ} {P : A → Prop}
    (ih : ∀ c, P c → ∃ ν, (els A).map (θ ∘ vV) = tup ν ∧ ClauseOK c ν) :
    ∀ c, P c → ClauseOK c (fun e => θ (vV e) = [0]) := by
  intro c hc
  obtain ⟨ν, hν, hok⟩ := ih c hc
  obtain ⟨x, hx⟩ := hok
  refine ⟨x, ?_⟩
  have := tup_eq hν x
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, by show θ (vV x) = [0]; rw [this]; exact bw_eq_one.mpr h2⟩
  · exact Or.inr ⟨h1, by show ¬ θ (vV x) = [0]; rw [this, bw_eq_nil.mpr h2]; simp⟩

theorem clausesHold_of {grp : Language.transSys.Relations 1} {ν : A → Prop}
    (h : ∀ c, RelMap grp ![c] → ClauseOK c ν) : ClausesHold A ν grp := h

/-- **Derivations of the program read the transition system.** -/
theorem sound_prog : ∀ R t, Derives (prog A) [0] R t →
    (∀ c : A, R = cR c → ∃ ν : A → Prop, t = tup ν ∧ ClauseOK c ν) ∧
    (R = 1 → ∃ S : A → Prop, t = tup S ∧ Reachable S) ∧
    (R = 0 → SuccinctReachable A) := by
  intro R t h
  induction h with
  | rule ρ θ hρ hu hb he hrf hrel ih =>
    -- the clause atoms of the body
    have hcl : ∀ P : A → Prop, (∀ c, P c → Atom.rel (cR c) ((els A).map vV) ∈ ρ.body) →
        ∀ c, P c → ClauseOK c (fun e => θ (vV e) = [0]) := by
      intro P hP
      apply clauses_of
      intro c hc
      have := (ih _ _ (hP c hc)).1 c rfl
      simpa [List.map_map] using this
    have hreach : Atom.rel 1 ((els A).map sV) ∈ ρ.body →
        ∃ S : A → Prop, Reachable S ∧ ∀ e, θ (sV e) = bw S e := by
      intro hm
      obtain ⟨S, hS, hR⟩ := (ih _ _ hm).2.1 rfl
      exact ⟨S, hR, tup_eq (by simpa [List.map_map] using hS)⟩
    have heq : ∀ {x y : ℕ}, Atom.eq x [.var y] ∈ ρ.body → θ x = θ y := fun hm => by
      have := (he _ _ hm).1; rwa [applySubst_var1] at this
    rcases mem_rules.mp hρ with rfl | rfl | rfl | h | h
    · -- rule 1
      refine ⟨fun c hc => absurd hc (one_ne_cR c), fun _ => ?_, fun h => absurd h (by simp [rule1])⟩
      have hfac : ∀ e : A, θ (sV e) <:+: [0] := fun e => hb _ (bodyVar_of (φ := .eq (sV e) [.var (sV e)])
        (by simp [rule1, selfAtom_mem]) (by simp [Atom.vars]))
      refine ⟨fun e => θ (sV e) = [0], ?_, fun e => θ (sV e) = [0],
        ⟨fun e => θ (vV e) = [0], ?_, fun x hx => ?_⟩, Relation.ReflTransGen.refl⟩
      · simpa [rule1] using tup_of_factors hfac
      · exact hcl SrcP (fun c hc => by simp [rule1, clAtom_mem hc])
      · have := heq (x := vV x) (y := sV x) (by simp [rule1, readAtom_mem hx])
        show θ (vV x) = [0] ↔ θ (sV x) = [0]
        rw [this]
    · -- rule 2
      refine ⟨fun c hc => absurd hc (one_ne_cR c), fun _ => ?_, fun h => absurd h (by simp [rule2])⟩
      obtain ⟨S, ⟨S0, hS0, hr⟩, hSθ⟩ := hreach (by simp [rule2])
      have hfac : ∀ e : A, θ (tV e) <:+: [0] := fun e => hb _ (bodyVar_of (φ := .eq (tV e) [.var (tV e)])
        (by simp [rule2, selfAtom_mem]) (by simp [Atom.vars]))
      refine ⟨fun e => θ (tV e) = [0], by simpa [rule2] using tup_of_factors hfac, S0, hS0,
        hr.tail ⟨fun e => θ (vV e) = [0], hcl StepP (fun c hc => by simp [rule2, clAtom_mem hc]),
          fun x hx => ?_, fun x y hx hxy => ?_⟩⟩
      · have := heq (x := vV x) (y := sV x) (by simp [rule2, readAtom_mem hx])
        show θ (vV x) = [0] ↔ S x
        rw [this, hSθ x]; exact bw_eq_one
      · have := heq (x := vV y) (y := tV x) (by simp [rule2, writeAtom_mem hx hxy])
        show θ (vV y) = [0] ↔ θ (tV x) = [0]
        rw [this]
    · -- rule 3
      refine ⟨fun c hc => absurd hc (zero_ne_cR c), fun h => absurd h (by simp [rule3]), fun _ => ?_⟩
      obtain ⟨S, ⟨S0, hS0, hr⟩, hSθ⟩ := hreach (by simp [rule3])
      refine ⟨S0, S, hS0, ⟨fun e => θ (vV e) = [0], hcl TgtP (fun c hc => by
        simp [rule3, clAtom_mem hc]), fun x hx => ?_⟩, hr⟩
      have := heq (x := vV x) (y := sV x) (by simp [rule3, readAtom_mem hx])
      show θ (vV x) = [0] ↔ S x
      rw [this, hSθ x]; exact bw_eq_one
    all_goals
      obtain ⟨c, x, hcx, rfl⟩ := mem_litRules.mp h
      have hfac : ∀ e : A, θ (vV e) <:+: [0] := fun e => hb _ (bodyVar_of (φ := .eq (vV e) [.var (vV e)])
        (by simp [selfAtom_mem]) (by simp [Atom.vars]))
      refine ⟨fun c' hc' => ?_, fun h => absurd h (one_ne_cR c).symm,
        fun h => absurd h (zero_ne_cR c).symm⟩
      have hc := cR_inj hc'
      subst hc
      refine ⟨fun e => θ (vV e) = [0], by simpa using tup_of_factors hfac, x, ?_⟩
      have hx := (he _ _ (List.mem_append_left _ (List.mem_singleton_self _))).1
    · left; refine ⟨hcx, ?_⟩; simpa [applySubst] using hx
    · right; refine ⟨hcx, ?_⟩; simp [applySubst] at hx; simp [hx]

end FCD
