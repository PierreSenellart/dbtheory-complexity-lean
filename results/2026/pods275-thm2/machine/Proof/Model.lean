import Proof.Decode

/-!
# From a finite model to a counterexample structure (marsification)
-/

open Problem Cslib.Logic.FO

namespace Red

open Classical

/-! ### Generic: no violations -/

section Generic

variable {D : Str} {U : D.Dom → Prop} (z : {a // U a})

/-- Extend a finite assignment to a total one. -/
noncomputable def tot {K : ℕ} (g : Fin K → {a // U a}) : ℕ → {a // U a} :=
  fun k => if h : k < K then g ⟨k, h⟩ else z

theorem holds_tot {K : ℕ} (g : Fin K → {a // U a}) {a : Atom}
    (ha : ∀ t ∈ a.args, ∃ i < K, t = Term.var i) :
    a.Holds D (ext fun i => (g i).1) ↔ a.Holds D (fun x => (tot z g x).1) :=
  holds_ext_iff ha fun i h => by simp [tot, h]

theorem viol_p0 (z : {a // U a}) {P : CQ} {K : ℕ} (hs : Scoped P K)
    (H : ∀ σ : ℕ → {a // U a}, ¬ ∀ a ∈ P, a.Holds D (fun x => (σ x).1)) :
    viol D U (.p0 P K) = 0 := by
  simp only [viol]
  rw [Nat.card_eq_zero]
  left
  refine ⟨fun g => H (tot z g.1) fun a ha => (holds_tot z g.1 (hs a ha)).1 (g.2 a ha)⟩

theorem viol_p1 (z : {a // U a}) {P : CQ} {X : Atom} {K : ℕ} (hs : Scoped (P ++ [X]) K)
    (H : ∀ σ : ℕ → {a // U a}, (∀ a ∈ P, a.Holds D (fun x => (σ x).1)) →
      X.Holds D (fun x => (σ x).1)) :
    viol D U (.p1 P X K) = 0 := by
  simp only [viol]
  rw [Nat.card_eq_zero]
  left
  refine ⟨fun g => g.2.2 ((holds_tot z g.1 (hs X (by simp))).2 (H (tot z g.1) fun a ha =>
    (holds_tot z g.1 (hs a (List.mem_append.2 (Or.inl ha)))).1 (g.2.1 a ha)))⟩

theorem viol_p2 (z : {a // U a}) {P : CQ} {X Y : Atom} {K : ℕ} (hs : Scoped (P ++ [X, Y]) K)
    (H : ∀ σ : ℕ → {a // U a}, (∀ a ∈ P, a.Holds D (fun x => (σ x).1)) →
      X.Holds D (fun x => (σ x).1) ∨ Y.Holds D (fun x => (σ x).1)) :
    viol D U (.p2 P X Y K) = 0 := by
  simp only [viol]
  rw [Nat.card_eq_zero]
  left
  refine ⟨fun g => ?_⟩
  rcases H (tot z g.1) (fun a ha =>
    (holds_tot z g.1 (hs a (List.mem_append.2 (Or.inl ha)))).1 (g.2.1 a ha)) with h | h
  · exact g.2.2.1 ((holds_tot z g.1 (hs X (by simp))).2 h)
  · exact g.2.2.2 ((holds_tot z g.1 (hs Y (by simp))).2 h)

theorem viol_deg {s n : ℕ}
    (H : ∀ h : Fin n → {a // U a}, ∃ u : {a // U a},
      D.rel s (List.ofFn (fun i => (h i).1) ++ [u.1]) ∧
      ∀ u' : {a // U a}, D.rel s (List.ofFn (fun i => (h i).1) ++ [u'.1]) → u' = u) :
    viol D U (.deg s n) = 0 := by
  simp only [viol]
  refine Finset.sum_eq_zero fun h _ => ?_
  have : degCount D U s n h = 1 := by
    obtain ⟨u, hu, hu'⟩ := H h
    unfold degCount
    rw [Nat.card_eq_one_iff_exists]
    exact ⟨⟨u, hu⟩, fun w => Subtype.ext (hu' w.1 w.2)⟩
  rw [this]; rfl

end Generic

/-! ### The marsification of a finite model -/

section Mars

variable {M : Type} [Finite M] [Nonempty M] (I : ℕ → List M → Prop)

set_option linter.unusedSectionVars false

noncomputable def dflt : M := Classical.arbitrary M

noncomputable def valOf (l : List M) : ℕ → M := fun k => l.getD k (dflt (M := M))

/-- Skolem witnesses. -/
noncomputable def sk (c : ℕ) (l : List M) : M :=
  match RawFormula.ofNat c with
  | .all i φ =>
    if h : ∃ m, ¬ φ.Realize I (Function.update (valOf l) i m) then Classical.choose h
    else dflt
  | _ => dflt

/-- The interpretation of the relations of `Σ`. -/
def J (n : ℕ) (l : List M) : Prop :=
  if n = nE then ∃ z a, l = [z, a, a]
  else if n % 4 = 3 then ∃ z l', l = z :: l' ∧ I (Nat.unpair (n / 4)).1 l'
  else if n % 4 = 0 then
    ∃ z l', l = z :: l' ∧ (RawFormula.ofNat (n / 4 - 1)).Realize I (valOf l')
  else if n % 4 = 1 then ∃ z l' b, l = z :: (l' ++ [b]) ∧ b = sk I ((n - 5) / 4) l'
  else False

theorem J_E (l : List M) : J I nE l ↔ ∃ z a, l = [z, a, a] := by simp [J]

theorem J_P (r k : ℕ) (l : List M) : J I (nP r k) l ↔ ∃ z l', l = z :: l' ∧ I r l' := by
  have h1 : nP r k ≠ nE := by unfold nP nE; omega
  have h2 : nP r k % 4 = 3 := by unfold nP; omega
  have h3 : nP r k / 4 = Nat.pair r k := by unfold nP; omega
  simp [J, h1, h2, h3]

theorem J_T (c : ℕ) (l : List M) :
    J I (nT c) l ↔ ∃ z l', l = z :: l' ∧ (RawFormula.ofNat c).Realize I (valOf l') := by
  have h1 : nT c ≠ nE := by unfold nT nE; omega
  have h2 : nT c % 4 = 0 := by unfold nT; omega
  have h3 : nT c / 4 - 1 = c := by unfold nT; omega
  simp [J, h1, h2, h3]

theorem J_S (c : ℕ) (l : List M) :
    J I (nS c) l ↔ ∃ z l' b, l = z :: (l' ++ [b]) ∧ b = sk I c l' := by
  have h1 : nS c ≠ nE := by unfold nS nE; omega
  have h2 : nS c % 4 = 1 := by unfold nS; omega
  have h3 : (nS c - 5) / 4 = c := by unfold nS; omega
  simp [J, h1, h2, h3]

/-- The marsification. -/
noncomputable abbrev mr : Str where
  Dom := Option (Option M)
  finite := inferInstance
  cnst := fun _ => none
  mars := some none
  venus := none
  rel n l :=
    if n = nR then (l = [none, none] ∨ l = [none, some none] ∨ l = [some none, none])
    else if n = nV then (l = [none, none] ∨ ∃ m, l = [some none, some (some m)])
    else (∀ x ∈ l, x = none) ∨ ∃ l' : List M, l = l'.map (fun m => some (some m)) ∧ J I n l'

theorem mr_rel_R (l : List (Option (Option M))) :
    (mr I).rel nR l ↔ (l = [none, none] ∨ l = [none, some none] ∨ l = [some none, none]) := by
  simp [mr]

theorem mr_rel_V (l : List (Option (Option M))) :
    (mr I).rel nV l ↔ (l = [none, none] ∨ ∃ m, l = [some none, some (some m)]) := by
  simp [mr, nR, nV]

theorem mr_rel_sigma {n : ℕ} (hR : n ≠ nR) (hV : n ≠ nV) (l : List M) (hl : l ≠ []) :
    (mr I).rel n (l.map fun m => some (some m)) ↔ J I n l := by
  simp only [mr, hR, hV, if_false]
  constructor
  · rintro (h | ⟨l', hl', hJ⟩)
    · obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hl
      simp at h
    · have : l = l' := List.map_injective_iff.2 (fun a b h => by simpa using h) hl'
      rwa [this]
  · intro h; exact Or.inr ⟨l, rfl, h⟩

theorem mr_ground_sigma {n : ℕ} (hR : n ≠ nR) (hV : n ≠ nV) (k : ℕ) :
    (mr I).rel n (List.replicate k none) := by
  simp only [mr, hR, hV, if_false]
  left
  intro x hx
  exact (List.eq_of_mem_replicate hx)

theorem mr_nontrivial : (mr I).NonTrivial := by
  simp [Str.NonTrivial, mr]

theorem um_mr (x : (mr I).Dom) : Um (mr I) x ↔ ∃ m, x = some (some m) := by
  unfold Um
  rw [mr_rel_V]
  simp [mr]

noncomputable def toM (x : {a // Um (mr I) a}) : M :=
  match x.1 with
  | some (some m) => m
  | _ => dflt

theorem val_toM (x : {a // Um (mr I) a}) : x.1 = some (some (toM I x)) := by
  obtain ⟨m, hm⟩ := (um_mr I x.1).1 x.2
  unfold toM
  rw [hm]

noncomputable def ofM (m : M) : {a // Um (mr I) a} := ⟨some (some m), (um_mr I _).2 ⟨m, rfl⟩⟩

theorem toM_ofM (m : M) : toM I (ofM I m) = m := rfl

theorem ofM_toM (x : {a // Um (mr I) a}) : ofM I (toM I x) = x :=
  Subtype.ext (val_toM I x).symm

/-- The values of a total `U`-assignment, as a list of elements of `M`. -/
theorem map_val_eq {α : Type*} (σ : α → {a // Um (mr I) a}) (l : List α) :
    l.map (fun x => (σ x).1) = (l.map fun x => toM I (σ x)).map fun m => some (some m) := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro x _
  exact val_toM I (σ x)

theorem nT_ne (c : ℕ) : nT c ≠ nR ∧ nT c ≠ nV := by unfold nT nR nV; omega
theorem nS_ne (c : ℕ) : nS c ≠ nR ∧ nS c ≠ nV := by unfold nS nR nV; omega
theorem nP_ne (r k : ℕ) : nP r k ≠ nR ∧ nP r k ≠ nV := by unfold nP nR nV; omega
theorem nE_ne : nE ≠ nR ∧ nE ≠ nV := by unfold nE nR nV; omega

theorem range_succ_map {α : Type*} (μ : ℕ → α) (N : ℕ) :
    (List.range (N + 1)).map μ = μ 0 :: (List.range N).map fun k => μ (k + 1) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

theorem valOf_range (μ : ℕ → M) (N k : ℕ) (hk : k < N) :
    valOf ((List.range N).map μ) k = μ k := by
  simp [valOf, hk]

variable {I}

/-- Evaluation of a Tseitin atom in the marsification. -/
theorem mr_atT (σ : ℕ → {a // Um (mr I) a}) (N c : ℕ)
    (hc : (RawFormula.ofNat c).varBound ≤ N) :
    (atT N c).Holds (mr I) (fun x => (σ x).1) ↔
      (RawFormula.ofNat c).Realize I (fun k => toM I (σ (k + 1))) := by
  rw [holds_atT, map_val_eq, mr_rel_sigma I (nT_ne c).1 (nT_ne c).2 _ (by simp), J_T,
    range_succ_map]
  constructor
  · rintro ⟨z, l', he, h⟩
    simp only [List.cons.injEq] at he
    rw [← he.2] at h
    refine (RawFormula.realize_congr_var _ fun k hk => ?_).1 h
    exact valOf_range _ N k (by omega)
  · intro h
    refine ⟨_, _, rfl, (RawFormula.realize_congr_var _ fun k hk => ?_).2 h⟩
    exact valOf_range _ N k (by omega)

theorem mr_atS (σ : ℕ → {a // Um (mr I) a}) (N c : ℕ) :
    (atS N c).Holds (mr I) (fun x => (σ x).1) ↔
      toM I (σ (N + 1)) = sk I c ((List.range N).map fun k => toM I (σ (k + 1))) := by
  rw [holds_atS]
  have : (List.range (N + 1)).map (fun x => (σ x).1) ++ [(σ (N + 1)).1] =
      ((List.range (N + 1)).map (fun x => toM I (σ x)) ++ [toM I (σ (N + 1))]).map
        fun m => some (some m) := by
    rw [List.map_append, ← map_val_eq]
    simp [val_toM I (σ (N + 1))]
  rw [this, mr_rel_sigma I (nS_ne c).1 (nS_ne c).2 _ (by simp), J_S, range_succ_map]
  constructor
  · rintro ⟨z, l', b, he, rfl⟩
    simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨-, he⟩ := he
    obtain ⟨h1, h2⟩ := List.append_inj' he rfl
    simp only [List.cons.injEq, and_true] at h2
    rw [h2, h1]
  · intro h
    exact ⟨_, _, _, rfl, h⟩

theorem mr_atE (σ : ℕ → {a // Um (mr I) a}) (i j : ℕ) :
    (atE i j).Holds (mr I) (fun x => (σ x).1) ↔ σ (i + 1) = σ (j + 1) := by
  rw [holds_atE]
  have : [(σ 0).1, (σ (i + 1)).1, (σ (j + 1)).1] =
      [toM I (σ 0), toM I (σ (i + 1)), toM I (σ (j + 1))].map fun m => some (some m) := by
    simp [val_toM]
  rw [this, mr_rel_sigma I nE_ne.1 nE_ne.2 _ (by simp), J_E]
  constructor
  · rintro ⟨z, a, h⟩
    simp only [List.cons.injEq, and_true] at h
    rw [← ofM_toM I (σ (i + 1)), ← ofM_toM I (σ (j + 1)), h.2.1, h.2.2]
  · intro h
    exact ⟨_, _, by rw [h]⟩

theorem mr_atErefl (σ : ℕ → {a // Um (mr I) a}) :
    atErefl.Holds (mr I) (fun x => (σ x).1) := by
  rw [holds_atErefl]
  have : [(σ 0).1, (σ 1).1, (σ 1).1] =
      [toM I (σ 0), toM I (σ 1), toM I (σ 1)].map fun m => some (some m) := by
    simp [val_toM]
  rw [this, mr_rel_sigma I nE_ne.1 nE_ne.2 _ (by simp), J_E]
  exact ⟨_, _, rfl⟩

theorem mr_atP (σ : ℕ → {a // Um (mr I) a}) (r : ℕ) (args : List ℕ) :
    (atP r args).Holds (mr I) (fun x => (σ x).1) ↔
      I r (args.map fun a => toM I (σ (a + 1))) := by
  rw [holds_atP]
  have : (σ 0).1 :: args.map (fun a => (σ (a + 1)).1) =
      (toM I (σ 0) :: args.map fun a => toM I (σ (a + 1))).map fun m => some (some m) := by
    simp only [List.map_cons, List.map_map]
    rw [val_toM I (σ 0)]
    congr 1
    apply List.map_congr_left
    intro a _
    exact val_toM I _
  rw [this, mr_rel_sigma I (nP_ne _ _).1 (nP_ne _ _).2 _ (by simp), J_P]
  constructor
  · rintro ⟨z, l', h, hI⟩
    simp only [List.cons.injEq] at h
    rw [h.2]; exact hI
  · intro h; exact ⟨_, _, rfl, h⟩

theorem toM_update (σ : ℕ → {a // Um (mr I) a}) (k : ℕ) (m : {a // Um (mr I) a}) :
    (fun x => toM I (Function.update σ k m x)) = Function.update (fun x => toM I (σ x)) k
      (toM I m) := by
  funext x
  by_cases h : x = k
  · subst h; simp
  · simp [Function.update_of_ne h]

/-- The own pieces of a subformula have no violations in the marsification. -/
theorem viol_own_zero (N : ℕ) (θ : RawFormula) (hθ : θ.varBound ≤ N) :
    ∀ p ∈ own N θ, viol (mr I) (Um (mr I)) p = 0 := by
  have z : {a // Um (mr I) a} := ofM I dflt
  have hs := own_scoped θ hθ
  cases θ with
  | falsum =>
    simp only [own, List.mem_singleton, forall_eq]
    simp only [own, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, PScoped] at hs
    refine viol_p0 z hs fun σ h => ?_
    have := (mr_atT σ N 0 (by simp [RawFormula.ofNat_zero, RawFormula.varBound])).1
      (h _ (by simp))
    simpa [RawFormula.ofNat_zero] using this
  | equal i j =>
    simp only [RawFormula.varBound] at hθ
    have hT := fun σ => mr_atT (I := I) σ N (RawFormula.equal i j).toNat
      (by rw [RawFormula.ofNat_toNat]; simp [RawFormula.varBound]; omega)
    simp only [RawFormula.ofNat_toNat, RawFormula.realize_equal] at hT
    simp only [own, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp only [own, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, PScoped] at hs
    refine ⟨viol_p1 z hs.1 fun σ h => ?_, viol_p1 z hs.2 fun σ h => ?_⟩
    · have := (hT σ).1 (h _ (by simp))
      rw [mr_atE]
      rw [← ofM_toM I (σ (i + 1)), ← ofM_toM I (σ (j + 1)), this]
    · have := (mr_atE σ i j).1 (h _ (by simp))
      exact (hT σ).2 (by rw [this])
  | rel r args =>
    simp only [RawFormula.varBound] at hθ
    have hT := fun σ => mr_atT (I := I) σ N (RawFormula.rel r args).toNat
      (by rw [RawFormula.ofNat_toNat]; simpa [RawFormula.varBound] using hθ)
    simp only [RawFormula.ofNat_toNat, RawFormula.realize_rel] at hT
    simp only [own, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp only [own, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, PScoped] at hs
    refine ⟨viol_p1 z hs.1 fun σ h => ?_, viol_p1 z hs.2 fun σ h => ?_⟩
    · have := (hT σ).1 (h _ (by simp))
      rw [mr_atP]
      simpa [List.map_map, Function.comp_def] using this
    · have := (mr_atP σ r args).1 (h _ (by simp))
      exact (hT σ).2 (by simpa [List.map_map, Function.comp_def] using this)
  | imp φ χ =>
    simp only [RawFormula.varBound] at hθ
    have hT := fun σ => mr_atT (I := I) σ N (RawFormula.imp φ χ).toNat
      (by rw [RawFormula.ofNat_toNat]; simp [RawFormula.varBound]; omega)
    have hT1 := fun σ => mr_atT (I := I) σ N φ.toNat
      (by rw [RawFormula.ofNat_toNat]; omega)
    have hT2 := fun σ => mr_atT (I := I) σ N χ.toNat
      (by rw [RawFormula.ofNat_toNat]; omega)
    simp only [RawFormula.ofNat_toNat, RawFormula.realize_imp] at hT hT1 hT2
    simp only [own, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp only [own, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, PScoped] at hs
    refine ⟨viol_p1 z hs.1 fun σ h => ?_, viol_p1 z hs.2.1 fun σ h => ?_,
      viol_p2 z hs.2.2 fun σ h => ?_⟩
    · exact (hT2 σ).2 ((hT σ).1 (h _ (by simp)) ((hT1 σ).1 (h _ (by simp))))
    · exact (hT σ).2 fun _ => (hT2 σ).1 (h _ (by simp))
    · by_cases h1 : φ.Realize I (fun k => toM I (σ (k + 1)))
      · exact Or.inr ((hT1 σ).2 h1)
      · exact Or.inl ((hT σ).2 fun h' => absurd h' h1)
  | all i φ =>
    simp only [RawFormula.varBound] at hθ
    set c := (RawFormula.all i φ).toNat with hc
    have hT := fun σ => mr_atT (I := I) σ N c
      (by rw [hc, RawFormula.ofNat_toNat]; simp [RawFormula.varBound]; omega)
    have hT1 := fun σ => mr_atT (I := I) σ N φ.toNat
      (by rw [RawFormula.ofNat_toNat]; omega)
    simp only [hc, RawFormula.ofNat_toNat, RawFormula.realize_all] at hT hT1
    have hsub : ∀ σ : ℕ → {a // Um (mr I) a},
        (atTSub N φ.toNat i).Holds (mr I) (fun x => (σ x).1) ↔
          φ.Realize I (Function.update (fun k => toM I (σ (k + 1))) i (toM I (σ (N + 1)))) := by
      intro σ
      rw [holds_atTSub, ← holds_atT, ← update_val, hT1]
      refine RawFormula.realize_congr_var _ fun k hk => ?_
      by_cases e : k = i
      · subst e; simp
      · rw [Function.update_of_ne (by omega), Function.update_of_ne e]
    simp only [own, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp only [own, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, PScoped] at hs
    refine ⟨viol_p1 z hs.1 fun σ h => ?_, viol_p1 z hs.2.1 fun σ h => ?_,
      viol_deg fun h => ?_⟩
    · rw [hsub]
      exact (hT σ).1 (h _ (by simp [hc])) _
    · have hS := (mr_atS σ N c).1 (h _ (by simp [hc]))
      have hsb := (hsub σ).1 (h _ (by simp [hc]))
      refine (hT σ).2 ?_
      by_contra hn
      set l' := (List.range N).map fun k => toM I (σ (k + 1))
      have hagree : ∀ k < N, valOf l' k = toM I (σ (k + 1)) := fun k hk =>
        valOf_range _ N k hk
      have hn' : ∃ m, ¬ φ.Realize I (Function.update (valOf l') i m) := by
        push Not at hn
        obtain ⟨m, hm⟩ := hn
        refine ⟨m, fun h' => hm ((RawFormula.realize_congr_var _ fun k hk => ?_).1 h')⟩
        by_cases e : k = i
        · subst e; simp
        · rw [Function.update_of_ne e, Function.update_of_ne e]; exact hagree k (by omega)
      have hsk : sk I c l' = Classical.choose hn' := by
        unfold sk
        rw [hc, RawFormula.ofNat_toNat]
        simp only [dif_pos hn']
      have := Classical.choose_spec hn'
      rw [← hsk, ← hS] at this
      apply this
      refine (RawFormula.realize_congr_var _ fun k hk => ?_).2 hsb
      by_cases e : k = i
      · subst e; simp
      · rw [Function.update_of_ne e, Function.update_of_ne e]; exact hagree k (by omega)
    · let σh : ℕ → {a // Um (mr I) a} := fun k => if hk : k < N + 1 then h ⟨k, hk⟩ else z
      have hS : ∀ u : {a // Um (mr I) a},
          (mr I).rel (nS c) (List.ofFn (fun i => (h i).1) ++ [u.1]) ↔
            toM I u = sk I c ((List.range N).map fun k => toM I (σh (k + 1))) := by
        intro u
        have := mr_atS (I := I) (fun k => if hk : k < N + 1 then h ⟨k, hk⟩ else u) N c
        rw [holds_atS] at this
        have e1 : (List.range (N + 1)).map (fun x =>
            ((fun k => if hk : k < N + 1 then h ⟨k, hk⟩ else u) x).1) =
            List.ofFn (fun i => (h i).1) := by
          rw [map_range_eq_ofFn]; congr 1; funext i; simp [i.2]
        rw [e1] at this
        beta_reduce at this
        rw [dif_neg (lt_irrefl (N + 1))] at this
        rw [this]
        have e2 : (List.range N).map (fun k => toM I
            ((fun k => if hk : k < N + 1 then h ⟨k, hk⟩ else u) (k + 1))) =
            (List.range N).map fun k => toM I (σh (k + 1)) := by
          apply List.map_congr_left
          intro k hk
          have := List.mem_range.1 hk
          simp [σh, show k + 1 < N + 1 by omega, this]
        rw [e2]
      refine ⟨ofM I (sk I c ((List.range N).map fun k => toM I (σh (k + 1)))),
        (hS _).2 (toM_ofM _ _), fun u' hu' => ?_⟩
      rw [← (hS u').1 hu', ofM_toM]

theorem viol_pieces_zero (N : ℕ) (θ : RawFormula) (hθ : θ.varBound ≤ N) :
    ∀ p ∈ pieces N θ, viol (mr I) (Um (mr I)) p = 0 := by
  induction θ with
  | falsum => exact viol_own_zero N _ hθ
  | equal i j => exact viol_own_zero N _ hθ
  | rel r args => exact viol_own_zero N _ hθ
  | imp φ χ ih1 ih2 =>
    intro p hp
    have hθ' := hθ
    simp only [RawFormula.varBound] at hθ'
    simp only [pieces, List.mem_append] at hp
    rcases hp with hp | hp | hp
    · exact viol_own_zero N _ hθ p hp
    · exact ih1 (by omega) p hp
    · exact ih2 (by omega) p hp
  | all i φ ih =>
    intro p hp
    have hθ' := hθ
    simp only [RawFormula.varBound] at hθ'
    simp only [pieces, List.mem_append] at hp
    rcases hp with hp | hp
    · exact viol_own_zero N _ hθ p hp
    · exact ih (by omega) p hp

theorem viol_all_zero (ψ : RawFormula) (v : ℕ → M) (hψ : ψ.Realize I v) :
    ∀ p ∈ allPieces ψ, viol (mr I) (Um (mr I)) p = 0 := by
  have z : {a // Um (mr I) a} := ofM I dflt
  intro p hp
  simp only [allPieces, List.mem_cons] at hp
  rcases hp with rfl | rfl | rfl | hp
  · refine viol_p1 z (scoped_append.2 ⟨scoped_nil _,
      scoped_cons.2 ⟨atT_scoped le_rfl, scoped_nil _⟩⟩) fun σ _ => ?_
    rw [mr_atT σ _ _ (by rw [RawFormula.ofNat_toNat]; rfl), RawFormula.ofNat_toNat,
      realize_clo]
    exact ⟨v, hψ⟩
  · refine viol_p1 z (allPieces_scoped ψ (.p1 [] atErefl 2) (by simp [allPieces]))
      fun σ _ => mr_atErefl σ
  · refine viol_deg fun h => ⟨h 1, ?_, fun u' hu' => ?_⟩
    · have := mr_atErefl (I := I) (fun k => if hk : k < 2 then h ⟨k, hk⟩ else h 1)
      rw [holds_atErefl] at this
      simpa [degAt, List.ofFn_succ] using this
    · have := (mr_atE (I := I) (fun k => if hk : k < 3 then
          (![h 0, h 1, u'] : Fin 3 → _) ⟨k, hk⟩ else u') 0 1).1 (by
        rw [holds_atE]
        simpa [List.ofFn_succ] using hu')
      simpa using this.symm
  · exact viol_pieces_zero (NN ψ) _ le_rfl p hp

end Mars

end Red
