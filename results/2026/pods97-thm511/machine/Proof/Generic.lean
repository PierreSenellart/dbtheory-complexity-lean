import Problem

/-! # Generic lemmas about unification and the rounds of Algorithm 1 -/

namespace Problem

/-! ## Unification against constants -/

/-- Every variable is mapped to itself or to a constant. -/
def SubstInv (σ : ℕ → Term) : Prop := ∀ v : ℕ, σ v = Term.var v ∨ ∃ c, σ v = Term.const c

def ConstRight (ps : List (Term × Term)) : Prop := ∀ p ∈ ps, ∃ c, p.2 = .const c

theorem substInv_var : SubstInv Term.var := fun _ => Or.inl rfl

theorem bindVar_const_inv {σ : ℕ → Term} (h : SubstInv σ) (x c : ℕ) :
    SubstInv (bindVar σ x (.const c)) := by
  intro v
  unfold bindVar
  rcases h v with h' | ⟨c', h'⟩ <;> rw [h']
  · by_cases hv : v = x
    · subst hv; simp
    · simp [hv]
  · simp

theorem bindVar_ext {σ : ℕ → Term} (x : ℕ) (t : Term) {v c : ℕ} (h : σ v = .const c) :
    bindVar σ x t v = .const c := by
  unfold bindVar; rw [h]

theorem unify_sound : ∀ (ps : List (Term × Term)) (σ₀ σ : ℕ → Term), SubstInv σ₀ →
    ConstRight ps → unify ps σ₀ = some σ →
    SubstInv σ ∧ (∀ v c, σ₀ v = .const c → σ v = .const c) ∧ ∀ p ∈ ps, p.1.subst σ = p.2
  | [], σ₀, σ, h0, _, h => by
    simp only [unify, Option.some.injEq] at h
    subst h
    exact ⟨h0, fun _ _ h => h, by simp⟩
  | (a, b) :: rest, σ₀, σ, h0, hc, h => by
    obtain ⟨c, hb⟩ := hc _ (List.mem_cons_self ..)
    simp only at hb
    subst hb
    have hrest : ConstRight rest := fun p hp => hc p (List.mem_cons_of_mem _ hp)
    simp only [unify] at h
    have hbc : (Term.const c).subst σ₀ = .const c := rfl
    rw [hbc] at h
    split_ifs at h with hab
    · obtain ⟨i1, i2, i3⟩ := unify_sound rest σ₀ σ h0 hrest h
      refine ⟨i1, i2, ?_⟩
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · simp only
        cases a with
        | const c' => exact hab
        | var w => exact i2 _ _ hab
      · exact i3 p hp
    · cases ha : a.subst σ₀ with
      | var x =>
        rw [ha] at h
        simp only at h
        have hinv := bindVar_const_inv h0 x c
        obtain ⟨i1, i2, i3⟩ := unify_sound rest _ σ hinv hrest h
        refine ⟨i1, fun v c' hv => i2 _ _ (bindVar_ext _ _ hv), ?_⟩
        intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · simp only
          cases a with
          | const c' => simp [Term.subst] at ha
          | var w =>
            simp only [Term.subst] at ha ⊢
            have hw : w = x := by
              rcases h0 w with h' | ⟨c', h'⟩ <;> rw [h'] at ha <;> simp_all
            subst hw
            apply i2
            simp [bindVar, ha]
        · exact i3 p hp
      | const c' =>
        rw [ha] at h
        simp at h

theorem unify_complete : ∀ (ps : List (Term × Term)) (σ₀ : ℕ → Term), SubstInv σ₀ →
    ConstRight ps → ∀ τ : ℕ → ℕ, (∀ v c, σ₀ v = .const c → τ v = c) →
    (∀ p ∈ ps, p.1.subst (fun v => .const (τ v)) = p.2) → ∃ σ, unify ps σ₀ = some σ
  | [], σ₀, _, _, _, _, _ => ⟨σ₀, rfl⟩
  | (a, b) :: rest, σ₀, h0, hc, τ, hτ, hps => by
    obtain ⟨c, hb⟩ := hc _ (List.mem_cons_self ..)
    simp only at hb
    subst hb
    have hrest : ConstRight rest := fun p hp => hc p (List.mem_cons_of_mem _ hp)
    have hrest' := fun p hp => hps p (List.mem_cons_of_mem _ hp)
    have hhead := hps _ (List.mem_cons_self ..)
    simp only at hhead
    simp only [unify]
    have hbc : (Term.const c).subst σ₀ = .const c := rfl
    rw [hbc]
    split_ifs with hab
    · exact unify_complete rest σ₀ h0 hrest τ hτ hrest'
    · cases ha : a.subst σ₀ with
      | var x =>
        simp only
        refine unify_complete rest _ (bindVar_const_inv h0 x c) hrest τ ?_ hrest'
        intro v c' hv
        unfold bindVar at hv
        rcases h0 v with h' | ⟨c'', h'⟩ <;> rw [h'] at hv
        · simp only at hv
          split_ifs at hv with hvx
          · subst hvx
            cases a with
            | const c'' => simp [Term.subst] at ha
            | var w =>
              simp only [Term.subst] at ha hhead
              have hw : w = v := by
                rcases h0 w with h'' | ⟨c''', h''⟩ <;> rw [h''] at ha <;> simp_all
              subst hw
              simp only [Term.const.injEq] at hv hhead
              omega
        · simp only [Term.const.injEq] at hv
          subst hv
          exact hτ v _ h'
      | const c' =>
        exfalso
        rw [ha] at hab
        cases a with
        | const c'' =>
          simp only [Term.subst, Term.const.injEq] at ha hhead
          subst ha; subst hhead; exact hab rfl
        | var w =>
          simp only [Term.subst, Term.const.injEq] at ha hhead
          have := hτ w _ ha
          subst hhead
          rw [this] at hab
          exact hab rfl


/-! ## Rounds -/

theorem mem_foldr_union {α β : Type} [DecidableEq β] (F : α → Finset β) (S : Finset β) (x : β) :
    ∀ L : List α, x ∈ (L.map F).foldr (· ∪ ·) S ↔ x ∈ S ∨ ∃ R ∈ L, x ∈ F R
  | [] => by simp
  | R :: L => by
    simp only [List.map_cons, List.foldr_cons, Finset.mem_union, mem_foldr_union F S x L,
      List.mem_cons, exists_eq_or_imp]
    tauto

theorem mem_choices (S : Finset Adornment) : ∀ (as : List Atom) (ρs : List Adornment),
    ρs ∈ choices S as ↔ List.Forall₂ (fun a ρ => ρ ∈ S ∧ ρ.pred = a.pred) as ρs
  | [], ρs => by cases ρs <;> simp [choices]
  | a :: as, ρs => by
    cases ρs with
    | nil => simp [choices]
    | cons ρ ρs =>
      simp only [choices, Finset.mem_image, Finset.mem_product, Finset.mem_filter,
        List.forall₂_cons, ← mem_choices S as ρs]
      constructor
      · rintro ⟨⟨x, y⟩, ⟨⟨h1, h2⟩, h3⟩, h4⟩
        simp only [List.cons.injEq] at h4
        obtain ⟨rfl, rfl⟩ := h4
        exact ⟨⟨h1, h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨(ρ, ρs), ⟨⟨h1, h2⟩, h3⟩, rfl⟩

def idbAtoms (P : Program) (R : Rule) : List Atom := R.body.filter (fun a => isIDB P a.pred)

theorem mem_round {P : Program} {S : Finset Adornment} {x : Adornment} :
    x ∈ round P S ↔ x ∈ S ∨ ∃ R ∈ P, ∃ ρs, List.Forall₂ (fun a ρ => ρ ∈ S ∧ ρ.pred = a.pred)
      (idbAtoms P R) ρs ∧ propagate P R ρs = some x := by
  unfold round
  rw [mem_foldr_union]
  refine or_congr Iff.rfl (exists_congr fun R => and_congr Iff.rfl ?_)
  simp only [Finset.mem_biUnion, mem_choices, idbAtoms]
  refine exists_congr fun ρs => and_congr Iff.rfl ?_
  cases propagate P R ρs <;> simp [eq_comm]

theorem subset_round (P : Program) (S : Finset Adornment) : S ⊆ round P S :=
  fun _ h => mem_round.2 (Or.inl h)

theorem round_mono {P : Program} {S S' : Finset Adornment} (h : S ⊆ S') :
    round P S ⊆ round P S' := by
  intro x hx
  rcases mem_round.1 hx with hx | ⟨R, hR, ρs, h1, h2⟩
  · exact mem_round.2 (Or.inl (h hx))
  · exact mem_round.2 (Or.inr ⟨R, hR, ρs, h1.imp fun _ _ h' => ⟨h h'.1, h'.2⟩, h2⟩)

theorem iterate_eq (P : Program) (T : Finset Adornment) (hT : round P T = T) :
    ∀ (k : ℕ) (S : Finset Adornment) (n : ℕ), (round P)^[k] S = T → k ≤ n → iterate P n S = T
  | 0, S, n, h, _ => by
    simp only [Function.iterate_zero, id_eq] at h
    subst h
    cases n with
    | zero => rfl
    | succ n => simp [iterate, hT]
  | k + 1, S, n, h, hk => by
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [iterate]
    rw [Function.iterate_succ_apply] at h
    split_ifs with hS
    · rw [hS, Function.iterate_fixed hS] at h
      exact h
    · exact iterate_eq P T hT k _ n h (by omega)

/-! ## Constant adornments -/

/-- An adornment whose head consists of constants and whose body is empty. -/
def Flat (ρ : Adornment) : Prop := ρ.body = ∅ ∧ ∀ t ∈ ρ.head, ∃ c, t = .const c

theorem rename_flat {ρ : Adornment} (h : Flat ρ) (f : ℕ → ℕ) : ρ.rename f = ρ := by
  obtain ⟨p, H, B⟩ := ρ
  obtain ⟨hB, hH⟩ := h
  simp only at hB hH
  subst hB
  simp only [Adornment.rename, Finset.image_empty, Adornment.mk.injEq, true_and, and_true]
  conv_rhs => rw [← List.map_id H]
  refine List.map_congr_left fun t ht => ?_
  obtain ⟨c, rfl⟩ := hH t ht
  rfl

theorem canon_flat {ρ : Adornment} (h : Flat ρ) : ρ.canon = ρ := rename_flat h _


theorem mapIdx_flat {ρs : List Adornment} (h : ∀ ρ ∈ ρs, Flat ρ) (f : ℕ → ℕ → ℕ) :
    ρs.mapIdx (fun i ρ => ρ.rename (f i)) = ρs := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_mapIdx]
  exact rename_flat (h _ (List.getElem_mem _)) _

theorem foldr_bodies_flat {ρs : List Adornment} (h : ∀ ρ ∈ ρs, Flat ρ) (g : AdAtom → AdAtom) :
    (ρs.map (fun ρ => ρ.body.image g)).foldr (· ∪ ·) ∅ = ∅ := by
  induction ρs with
  | nil => rfl
  | cons ρ ρs ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ih fun ρ' h' => h ρ' (List.mem_cons_of_mem _ h'), (h ρ (List.mem_cons_self ..)).1]
    simp

theorem gout_nil_args (H : List Term) (B : Finset AdAtom) (h : ∀ a ∈ B, a.2 = []) :
    gout H B = ∅ := by
  unfold gout
  simp only [Finset.filter_eq_empty_iff, Finset.mem_image]
  rintro x ⟨a, ha, rfl⟩
  simp [h a ha]

def pairsOf (P : Program) (R : Rule) (ρs : List Adornment) : List (Term × Term) :=
  ((idbAtoms P R).zip ρs).flatMap (fun p => p.1.args.zip p.2.head)

theorem constRight_pairsOf {P : Program} {R : Rule} {ρs : List Adornment}
    (h : ∀ ρ ∈ ρs, Flat ρ) : ConstRight (pairsOf P R ρs) := by
  intro p hp
  simp only [pairsOf, List.mem_flatMap] at hp
  obtain ⟨q, hq, hp⟩ := hp
  exact (h q.2 (List.of_mem_zip hq).2).2 _ (List.of_mem_zip hp).2

theorem propagate_flat {P : Program} {R : Rule} {ρs : List Adornment} {x : Adornment}
    (hρs : ∀ ρ ∈ ρs, Flat ρ) (hedb : ∀ a ∈ R.body, isIDB P a.pred = false → a.args = []) :
    propagate P R ρs = some x ↔
      List.Forall₂ (fun a ρ => a.pred = ρ.pred ∧ a.args.length = ρ.head.length)
        (idbAtoms P R) ρs ∧
      ∃ σ, unify (pairsOf P R ρs) Term.var = some σ ∧
        x = Adornment.canon ⟨R.head.pred, R.head.args.map (Term.subst σ), ∅⟩ := by
  unfold propagate
  simp only [mapIdx_flat hρs, foldr_bodies_flat hρs, Finset.union_empty]
  have hcond : (List.length (idbAtoms P R) = ρs.length ∧ ((idbAtoms P R).zip ρs).all
      (fun p => p.1.pred == p.2.pred && p.1.args.length == p.2.head.length) = true) ↔
      List.Forall₂ (fun a ρ => a.pred = ρ.pred ∧ a.args.length = ρ.head.length)
        (idbAtoms P R) ρs := by
    rw [List.forall₂_iff_zip, List.all_eq_true]
    simp
  simp only [idbAtoms] at hcond
  split_ifs with hc
  · have hc' := hcond.1 hc
    simp only [idbAtoms] at hc' ⊢
    simp only [hc', true_and]
    change (match unify (pairsOf P R ρs) Term.var with
      | none => none
      | some σ => _) = some x ↔ _
    cases unify (pairsOf P R ρs) Term.var with
    | none => simp
    | some σ =>
      simp only [Option.some.injEq, exists_eq_left']
      rw [gout_nil_args]
      · exact eq_comm
      intro a ha
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at ha
      obtain ⟨b, ⟨hb1, hb2⟩, rfl⟩ := ha
      simp [hedb b hb1 (by simpa using hb2)]
  · simp only [false_iff, not_and]
    intro h
    exact absurd (hcond.2 h) hc

end Problem
