import Problem

/-!
# Generic facts on homomorphism counts
-/

open Problem

namespace Red

instance strFinite (D : Str) : Finite D.Dom := D.finite

theorem holds_congr {D : Str} {g g' : ℕ → D.Dom} {a : Atom}
    (h : ∀ x, Term.var x ∈ a.args → g x = g' x) : a.Holds D g ↔ a.Holds D g' := by
  unfold Atom.Holds
  rw [List.map_congr_left (g := Term.eval D g') fun t ht => ?_]
  cases t with
  | var x => exact h x ht
  | _ => rfl

theorem vars_finite (q : CQ) : q.vars.Finite := by
  have : q.vars ⊆ {x | Term.var x ∈ q.flatMap Atom.args} := by
    rintro x ⟨a, ha, hx⟩
    exact List.mem_flatMap.2 ⟨a, ha, hx⟩
  refine Set.Finite.subset ?_ this
  exact Set.Finite.preimage (Set.injOn_of_injective (fun _ _ h => by cases h; rfl))
    (List.finite_toSet _)

instance varsFinite (q : CQ) : Finite q.vars := (vars_finite q).to_subtype

theorem eval_le_of_inj {D : Str} {q : CQ} {β : Type*} [Finite β]
    (Φ : (g : ℕ → D.Dom) → (∀ a ∈ q, a.Holds D g) → β)
    (hΦ : ∀ g g' hg hg', Φ g hg = Φ g' hg' → ∀ x ∈ q.vars, g x = g' x) :
    CQ.eval D q ≤ Nat.card β := by
  unfold CQ.eval
  let F : {h : q.vars → D.Dom // q.IsHom D h} → β := fun h =>
    Φ (Classical.choose h.2) (Classical.choose_spec h.2).2
  refine Nat.card_le_card_of_injective F fun h h' e => ?_
  have := hΦ _ _ _ _ e
  apply Subtype.ext
  funext x
  have h1 := (Classical.choose_spec h.2).1 x
  have h2 := (Classical.choose_spec h'.2).1 x
  rw [← h1, ← h2]
  exact this x x.2

theorem le_eval_of_inj {D : Str} {q : CQ} {α : Type*} (F : α → ℕ → D.Dom)
    (hF : ∀ a, ∀ at' ∈ q, at'.Holds D (F a))
    (hinj : ∀ a b, (∀ x ∈ q.vars, F a x = F b x) → a = b) :
    Nat.card α ≤ CQ.eval D q := by
  unfold CQ.eval
  let G : α → {h : q.vars → D.Dom // q.IsHom D h} := fun a =>
    ⟨fun x => F a x, F a, fun _ => rfl, hF a⟩
  refine Nat.card_le_card_of_injective G fun a b e => hinj a b fun x hx => ?_
  have := congrArg (fun h => h.1 ⟨x, hx⟩) e
  exact this

theorem eval_eq_zero {D : Str} {q : CQ} (h : ∀ g : ℕ → D.Dom, ¬ ∀ a ∈ q, a.Holds D g) :
    CQ.eval D q = 0 := by
  have := eval_le_of_inj (D := D) (q := q) (β := Empty) (fun g hg => absurd hg (h g))
    (fun g _ hg _ _ => absurd hg (h g))
  simpa using this

/-! ### Counts of assignments -/

/-- Extension of a finite assignment. -/
noncomputable def ext {D : Str} {K : ℕ} (g : Fin K → D.Dom) : ℕ → D.Dom :=
  fun x => if h : x < K then g ⟨x, h⟩ else D.venus

theorem ext_lt {D : Str} {K : ℕ} (g : Fin K → D.Dom) {x : ℕ} (h : x < K) :
    ext g x = g ⟨x, h⟩ := by simp [ext, h]

/-- `U`-assignments of `K` variables satisfying all atoms of `q`. -/
def Asg (D : Str) (U : D.Dom → Prop) (q : CQ) (K : ℕ) : Type :=
  {g : Fin K → {a // U a} // ∀ a ∈ q, a.Holds D (ext fun i => (g i).1)}

noncomputable def cnt (D : Str) (U : D.Dom → Prop) (q : CQ) (K : ℕ) : ℕ :=
  Nat.card (Asg D U q K)

instance (D : Str) (U : D.Dom → Prop) (q : CQ) (K : ℕ) : Finite (Asg D U q K) := by
  unfold Asg; infer_instance

noncomputable def cntL (D : Str) (U : D.Dom → Prop) (L : List (CQ × ℕ)) : ℕ :=
  (L.map fun p => cnt D U p.1 p.2).sum

theorem cntL_append (D : Str) (U : D.Dom → Prop) (L L' : List (CQ × ℕ)) :
    cntL D U (L ++ L') = cntL D U L + cntL D U L' := by
  simp [cntL]

theorem cntL_flatMap {ι : Type*} (D : Str) (U : D.Dom → Prop) (L : List ι)
    (f : ι → List (CQ × ℕ)) : cntL D U (L.flatMap f) = (L.map fun i => cntL D U (f i)).sum := by
  induction L with
  | nil => simp [cntL]
  | cons a L ih => simp [List.flatMap_cons, cntL_append, ih]

/-- Atom variables are below `K`. -/
def Scoped (q : CQ) (K : ℕ) : Prop := ∀ a ∈ q, ∀ t ∈ a.args, ∃ i < K, t = Term.var i

theorem Scoped.append {q q' : CQ} {K : ℕ} (h : Scoped q K) (h' : Scoped q' K) :
    Scoped (q ++ q') K := by
  intro a ha
  rcases List.mem_append.1 ha with ha | ha
  · exact h a ha
  · exact h' a ha

theorem Scoped.mono {q : CQ} {K K' : ℕ} (h : Scoped q K) (hK : K ≤ K') : Scoped q K' := by
  intro a ha t ht
  obtain ⟨i, hi, rfl⟩ := h a ha t ht
  exact ⟨i, by omega, rfl⟩

/-- On scoped atoms, holding under `ext g` is holding under any total assignment agreeing with
`g`. -/
theorem holds_ext_iff {D : Str} {K : ℕ} {g : Fin K → D.Dom} {σ : ℕ → D.Dom} {a : Atom}
    (ha : ∀ t ∈ a.args, ∃ i < K, t = Term.var i) (hσ : ∀ i (h : i < K), σ i = g ⟨i, h⟩) :
    a.Holds D (ext g) ↔ a.Holds D σ := by
  apply holds_congr
  intro x hx
  obtain ⟨i, hi, he⟩ := ha _ hx
  cases he
  rw [ext_lt g hi, hσ _ hi]

end Red
