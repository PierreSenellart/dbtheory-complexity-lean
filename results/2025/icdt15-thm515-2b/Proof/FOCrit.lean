import Proof.FOWF

/-!
# Formulas for the criterion
-/

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

section Comb

variable {b : ℕ} {α : Type}

/-- One existential variable. -/
noncomputable abbrev ex1 (φ : (KL b).Formula (α ⊕ Fin 1)) : (KL b).Formula α :=
  Formula.iExs (Fin 1) φ

/-- One universal variable. -/
noncomputable abbrev all1 (φ : (KL b).Formula (α ⊕ Fin 1)) : (KL b).Formula α :=
  Formula.iAlls (Fin 1) φ

/-- A universal family of variables. -/
noncomputable abbrev allF (k : ℕ) (φ : (KL b).Formula (α ⊕ Fin k)) : (KL b).Formula α :=
  Formula.iAlls (Fin k) φ

/-- An existential family of variables. -/
noncomputable abbrev exF (k : ℕ) (φ : (KL b).Formula (α ⊕ Fin k)) : (KL b).Formula α :=
  Formula.iExs (Fin k) φ

/-- The new variable. -/
abbrev nv : α ⊕ Fin 1 := Sum.inr 0

variable {w : List Sym} {ρ : (blk b).Assignment (Fin (wordPres w).card)} {v : α → WS b w ρ}

@[simp] theorem realize_ex1 (φ : (KL b).Formula (α ⊕ Fin 1)) :
    (ex1 φ).Realize v ↔ ∃ a : WS b w ρ, φ.Realize (Sum.elim v fun _ => a) := by
  rw [ex1, Formula.realize_iExs, exists_fin1]

@[simp] theorem realize_all1 (φ : (KL b).Formula (α ⊕ Fin 1)) :
    (all1 φ).Realize v ↔ ∀ a : WS b w ρ, φ.Realize (Sum.elim v fun _ => a) := by
  rw [all1, Formula.realize_iAlls, forall_fin1]

@[simp] theorem realize_allF (k : ℕ) (φ : (KL b).Formula (α ⊕ Fin k)) :
    (allF k φ).Realize v ↔ ∀ f : Fin k → WS b w ρ, φ.Realize (Sum.elim v f) := by
  rw [allF, Formula.realize_iAlls]

@[simp] theorem realize_exF (k : ℕ) (φ : (KL b).Formula (α ⊕ Fin k)) :
    (exF k φ).Realize v ↔ ∃ f : Fin k → WS b w ρ, φ.Realize (Sum.elim v f) := by
  rw [exF, Formula.realize_iExs]

end Comb

section Formulas

variable {b : ℕ} {α : Type} {m : ℕ}

/-- The relation tokens `rs` match `r0` in the examples `ps`. -/
noncomputable def pf'A (ps : Fin m → α) (r0 : α) (rs : Fin m → α) : (KL b).Formula α :=
  Formula.iInf fun i => relInA (ps i) (rs i) ⊓ vEqA (rs i) r0

/-- A column. -/
noncomputable def col'A (rs : Fin m → α) (u0 : α) (us : Fin m → α) : (KL b).Formula α :=
  Formula.iInf fun i => numAfterA (rs i) (us i) ⊓ iA (us i) u0

/-- The entries of the examples `ps` at the index of `h` have the values at `us`. -/
noncomputable def entA (ps : Fin m → α) (h : α) (us : Fin m → α) : (KL b).Formula α :=
  Formula.iInf fun i => ex1 (numAfterA (Sum.inl (ps i)) nv ⊓ iA nv (Sum.inl h) ⊓
    vEqA nv (Sum.inl (us i)))

/-- `ValidL`. -/
noncomputable def validLA (ps : Fin m → α) (n : α) (us : Fin m → α) (l : α) :
    (KL b).Formula α :=
  Term.equal (Term.var l) (Term.var n) ⊔ (headTokA l ⊓ entA ps l us)

/-- `UnsafePos`, innermost part. -/
noncomputable def uL4 {β : Type} (ps : Fin m → β) (h : β) (rs : Fin m → β) (u0 : β) :
    (KL b).Formula β :=
  allF m ((col'A (fun i => Sum.inl (rs i)) (Sum.inl u0) Sum.inr).imp
    (∼(entA (fun i => Sum.inl (ps i)) (Sum.inl h) Sum.inr)))

/-- `UnsafePos`, after the relation tokens. -/
noncomputable def uL3 {β : Type} (ps : Fin m → β) (h r0 : β) (rs : Fin m → β) :
    (KL b).Formula β :=
  all1 ((numAfterA (Sum.inl r0) nv).imp
    (uL4 (fun i => Sum.inl (ps i)) (Sum.inl h) (fun i => Sum.inl (rs i)) nv))

/-- `UnsafePos`, after `r0`. -/
noncomputable def uL2 {β : Type} (ps : Fin m → β) (h r0 : β) : (KL b).Formula β :=
  (relevantA r0).imp (allF m ((pf'A (fun i => Sum.inl (ps i)) (Sum.inl r0) Sum.inr).imp
    (uL3 (fun i => Sum.inl (ps i)) (Sum.inl h) (Sum.inl r0) Sum.inr)))

/-- `UnsafePos`. -/
noncomputable def unsafeA (ps : Fin m → α) : (KL b).Formula α :=
  ex1 (headTokA nv ⊓ all1 (uL2 (fun i => Sum.inl (Sum.inl (ps i))) (Sum.inl nv) nv))

section Hom

/-- Lifting a variable. -/
abbrev up {β : Type} {k : ℕ} (x : β) : β ⊕ Fin k := Sum.inl x

variable (mm : Fin (b + 1))

/-- Body of `C0`. -/
noncomputable def c0Body {β : Type} (us : Fin mm → β) (l y : β) (us' : Fin mm → β) :
    (KL b).Formula β :=
  (hA mm us l y).imp ((Formula.iInf fun i => vEqA (us i) (us' i)).imp (hA mm us' l y))

/-- Clause `C0`. -/
noncomputable def c0A : (KL b).Formula α :=
  allF mm (all1 (all1 (allF mm (c0Body mm (fun i => up (up (up (Sum.inr i)))) (up (up nv))
    (up nv) Sum.inr))))

/-- Body of `C1`. -/
noncomputable def c1Body {β : Type} (us : Fin mm → β) (l y : β) (us' : Fin mm → β) (y' : β) :
    (KL b).Formula β :=
  (hA mm us l y).imp ((hA mm us' l y').imp
    ((Formula.iInf fun i => vEqA (us i) (us' i)).imp (vEqA y y')))

/-- Clause `C1`. -/
noncomputable def c1A : (KL b).Formula α :=
  allF mm (all1 (all1 (allF mm (all1 (c1Body mm (fun i => up (up (up (up (Sum.inr i)))))
    (up (up (up nv))) (up (up nv)) (fun i => up (Sum.inr i)) nv)))))

/-- `C4`, after the answer variable. -/
noncomputable def c4L3 {β : Type} (h n : β) (es : Fin mm → β) (c : β) : (KL b).Formula β :=
  (numAfterA n c).imp ((iA c h).imp (hA mm es h c))

/-- `C4`, after the entries. -/
noncomputable def c4L2 {β : Type} (ps : Fin mm → β) (h n : β) (es : Fin mm → β) :
    (KL b).Formula β :=
  (Formula.iInf fun i => numAfterA (ps i) (es i) ⊓ iA (es i) h).imp
    (all1 (c4L3 mm (up h) (up n) (fun i => up (es i)) nv))

/-- Clause `C4`. -/
noncomputable def c4A (ps : Fin mm → α) (n : α) : (KL b).Formula α :=
  all1 ((headTokA nv).imp (allF mm (c4L2 mm (fun i => up (up (ps i))) (up nv) (up (up n))
    Sum.inr)))

/-- `C3a`, after `z`. -/
noncomputable def c3aZ {β : Type} (rs : Fin mm → β) (r0 n z : β) : (KL b).Formula β :=
  all1 ((numAfterA (up r0) nv).imp (allF mm ((col'A (fun i => up (up (rs i))) (up nv)
    Sum.inr).imp ((iA (up nv) (up (up z))).imp (ex1 (hA mm (fun i => up (Sum.inr i))
      (up (up (up n))) nv ⊓ vEqA nv (up (up (up z)))))))))

/-- `C3a`, after `G`. -/
noncomputable def c3aG {β : Type} (rs : Fin mm → β) (r0 n G : β) : (KL b).Formula β :=
  relInA n G ⊓ vEqA G r0 ⊓
    all1 ((numAfterA (up G) nv).imp (c3aZ mm (fun i => up (rs i)) (up r0) (up n) nv))

/-- Clause `C3a`. -/
noncomputable def c3aA (ps : Fin mm → α) (n : α) : (KL b).Formula α :=
  all1 ((relevantA nv).imp (allF mm ((pf'A (fun i => up (up (ps i))) (up nv) Sum.inr).imp
    (ex1 (c3aG mm (fun i => up (Sum.inr i)) (up (up nv)) (up (up (up n))) nv)))))

/-- The hypothesis of `C3b`, after `l` and `y`. -/
noncomputable def hypLY {β : Type} (ps : Fin mm → β) (n : β) (us : Fin mm → β) (z l y : β) :
    (KL b).Formula β :=
  validLA ps n us l ⊓ hA mm us l y ⊓ vEqA y z

/-- The hypothesis of `C3b`, after `u0`. -/
noncomputable def hypU {β : Type} (ps : Fin mm → β) (n : β) (rs : Fin mm → β) (u0 z : β) :
    (KL b).Formula β :=
  allF mm ((col'A (fun i => up (rs i)) (up u0) Sum.inr).imp ((iA (up u0) (up z)).imp
    (ex1 (ex1 (hypLY mm (fun i => up (up (up (ps i)))) (up (up (up n)))
      (fun i => up (up (Sum.inr i))) (up (up (up z))) (up nv) nv)))))

/-- The hypothesis of `C3b`. -/
noncomputable def hypA {β : Type} (ps : Fin mm → β) (n : β) (rs : Fin mm → β) (r0 G : β) :
    (KL b).Formula β :=
  all1 ((numAfterA (up G) nv).imp (all1 ((numAfterA (up (up r0)) nv).imp
    (hypU mm (fun i => up (up (ps i))) (up (up n)) (fun i => up (up (rs i))) nv (up nv)))))

/-- The conclusion of `C3b`. -/
noncomputable def concA {β : Type} (n G z0 y r0 : β) : (KL b).Formula β :=
  ex1 (relInA (up n) nv ⊓ vEqA nv (up r0) ⊓ all1 ((numAfterA (up nv) nv).imp
    (((iA nv (up (up z0))).imp (vEqA nv (up (up y)))) ⊓
      ((∼(iA nv (up (up z0)))).imp
        (ex1 (numAfterA (up (up (up G))) nv ⊓ iA nv (up nv) ⊓ vEqA nv (up nv)))))))

/-- `C3b`, after `l` and `y`. -/
noncomputable def c3bLY {β : Type} (ps : Fin mm → β) (n : β) (us : Fin mm → β)
    (G z0 r0 l y : β) : (KL b).Formula β :=
  (validLA ps n us l).imp ((hA mm us l y).imp (concA n G z0 y r0))

/-- `C3b`, after `z0`. -/
noncomputable def c3bZ0 {β : Type} (ps : Fin mm → β) (rs : Fin mm → β) (r0 n G z0 : β) :
    (KL b).Formula β :=
  all1 ((numAfterA (up r0) nv).imp (allF mm ((col'A (fun i => up (up (rs i))) (up nv)
    Sum.inr).imp ((iA (up nv) (up (up z0))).imp (all1 (all1 (c3bLY mm
      (fun i => up (up (up (up (ps i))))) (up (up (up (up n))))
      (fun i => up (up (Sum.inr i))) (up (up (up (up G)))) (up (up (up (up z0))))
      (up (up (up (up r0)))) (up nv) nv)))))))

/-- `C3b`, after `G`. -/
noncomputable def c3bG {β : Type} (ps : Fin mm → β) (rs : Fin mm → β) (r0 n G : β) :
    (KL b).Formula β :=
  (relInA n G).imp ((vEqA G r0).imp ((hypA mm ps n rs r0 G).imp
    (all1 ((numAfterA (up G) nv).imp
      (c3bZ0 mm (fun i => up (ps i)) (fun i => up (rs i)) (up r0) (up n) (up G) nv)))))

/-- Clause `C3b`. -/
noncomputable def c3bA (ps : Fin mm → α) (n : α) : (KL b).Formula α :=
  all1 ((relevantA nv).imp (allF mm ((pf'A (fun i => up (up (ps i))) (up nv) Sum.inr).imp
    (all1 (c3bG mm (fun i => up (up (up (ps i)))) (fun i => up (Sum.inr i)) (up (up nv))
      (up (up (up n))) nv)))))

/-- `HomPos`, for the guessed relation `H mm`. -/
noncomputable def homA (ps : Fin mm → α) (n : α) : (KL b).Formula α :=
  c0A mm ⊓ c1A mm ⊓ c4A mm ps n ⊓ c3aA mm ps n ⊓ c3bA mm ps n

end Hom

end Formulas

section RealizeC

variable {b : ℕ} {w : List Sym} {ρ : (blk b).Assignment (Fin (wordPres w).card)} {α : Type}
  {v : α → WS b w ρ} (hg : Good ρ) {m : ℕ}
include hg

theorem realize_pf'A (ps : Fin m → α) (r0 : α) (rs : Fin m → α) :
    (pf'A (b := b) ps r0 rs).Realize v ↔
      ∀ i, RelIn w (v (ps i)).pos (v (rs i)).pos ∧ VEq w (v (rs i)).pos (v r0).pos := by
  simp only [pf'A, Formula.realize_iInf, Formula.realize_inf, realize_relInA, realize_vEqA hg]

theorem realize_col'A (rs : Fin m → α) (u0 : α) (us : Fin m → α) :
    (col'A (b := b) rs u0 us).Realize v ↔
      ∀ i, NumAfter w (v (rs i)).pos (v (us i)).pos ∧ IEq w (v (us i)).pos (v u0).pos := by
  simp only [col'A, Formula.realize_iInf, Formula.realize_inf, realize_numAfterA,
    realize_iA_good hg]

theorem realize_entA (ps : Fin m → α) (h : α) (us : Fin m → α) :
    (entA (b := b) ps h us).Realize v ↔ ∀ i, ∃ e, NumAfter w (v (ps i)).pos e ∧
      IEq w e (v h).pos ∧ VEq w e (v (us i)).pos := by
  simp only [entA, Formula.realize_iInf, realize_ex1, Formula.realize_inf, realize_numAfterA,
    realize_iA_good hg, realize_vEqA hg, Sum.elim_inl, Sum.elim_inr, ws_exists_iff, WS.pos_mk,
    exists_prop, and_assoc, exists_numAfter]

theorem realize_validLA (ps : Fin m → α) (n : α) (us : Fin m → α) (l : α) :
    (validLA (b := b) ps n us l).Realize v ↔ ValidL w (fun i => (v (ps i)).pos) (v n).pos
      (fun i => (v (us i)).pos) (v l).pos := by
  simp only [validLA, Formula.realize_sup, Formula.realize_inf, Formula.realize_equal,
    Term.realize_var, realize_headTokA, realize_entA hg, ws_eq_iff]
  rfl

theorem realize_uL4 {β : Type} {v : β → WS b w ρ} (ps : Fin m → β) (h : β) (rs : Fin m → β)
    (u0 : β) : (uL4 (b := b) ps h rs u0).Realize v ↔
      ∀ us : Fin m → WS b w ρ,
        (∀ i, NumAfter w (v (rs i)).pos (us i).pos ∧ IEq w (us i).pos (v u0).pos) →
        ¬ ∀ i, ∃ e, NumAfter w (v (ps i)).pos e ∧ IEq w e (v h).pos ∧ VEq w e (us i).pos := by
  simp only [uL4, realize_allF, Formula.realize_imp, Formula.realize_not, realize_col'A hg,
    realize_entA hg, Sum.elim_inl, Sum.elim_inr]

theorem realize_uL3 {β : Type} {v : β → WS b w ρ} (ps : Fin m → β) (h r0 : β) (rs : Fin m → β) :
    (uL3 (b := b) ps h r0 rs).Realize v ↔
      ∀ u0 : WS b w ρ, NumAfter w (v r0).pos u0.pos → ∀ us : Fin m → WS b w ρ,
        (∀ i, NumAfter w (v (rs i)).pos (us i).pos ∧ IEq w (us i).pos u0.pos) →
        ¬ ∀ i, ∃ e, NumAfter w (v (ps i)).pos e ∧ IEq w e (v h).pos ∧ VEq w e (us i).pos := by
  simp only [uL3, realize_all1, Formula.realize_imp, realize_numAfterA, realize_uL4 hg,
    Sum.elim_inl, Sum.elim_inr]

theorem realize_uL2 {β : Type} {v : β → WS b w ρ} (ps : Fin m → β) (h r0 : β) :
    (uL2 (b := b) ps h r0).Realize v ↔
      (Relevant w (v r0).pos → ∀ rs : Fin m → WS b w ρ,
        (∀ i, RelIn w (v (ps i)).pos (rs i).pos ∧ VEq w (rs i).pos (v r0).pos) →
      ∀ u0 : WS b w ρ, NumAfter w (v r0).pos u0.pos → ∀ us : Fin m → WS b w ρ,
        (∀ i, NumAfter w (rs i).pos (us i).pos ∧ IEq w (us i).pos u0.pos) →
        ¬ ∀ i, ∃ e, NumAfter w (v (ps i)).pos e ∧ IEq w e (v h).pos ∧ VEq w e (us i).pos) := by
  simp only [uL2, realize_allF, Formula.realize_imp, realize_relevantA, realize_pf'A hg,
    realize_uL3 hg, Sum.elim_inl, Sum.elim_inr]

theorem realize_unsafeA (ps : Fin m → α) :
    (unsafeA (b := b) ps).Realize v ↔ UnsafePos w fun i => (v (ps i)).pos := by
  simp only [unsafeA, realize_ex1, Formula.realize_inf, realize_all1, realize_headTokA,
    realize_uL2 hg, Sum.elim_inl, Sum.elim_inr]
  unfold UnsafePos PF Col
  constructor
  · rintro ⟨h, hh, H⟩
    refine ⟨h.pos, hh, fun r0 rs ⟨hr0, hrs⟩ u0 us ⟨hu0, hus⟩ => ?_⟩
    have hr0lt := relevant_lt w hr0
    have hrslt : ∀ i, rs i < w.length := fun i => relIn_lt (hrs i).1
    have hu0lt := numAfter_lt hu0
    have huslt : ∀ i, us i < w.length := fun i => numAfter_lt (hus i).1
    exact H (WS.mk r0 hr0lt) hr0 (fun i => WS.mk (rs i) (hrslt i)) hrs (WS.mk u0 hu0lt) hu0
      (fun i => WS.mk (us i) (huslt i)) hus
  · rintro ⟨h, hh, H⟩
    refine ⟨WS.mk h (headTok_lt hh), hh, fun r0 hr0 rs hrs u0 hu0 us hus => ?_⟩
    exact H r0.pos (fun i => (rs i).pos) ⟨hr0, hrs⟩ u0.pos (fun i => (us i).pos) ⟨hu0, hus⟩

section HomR

variable (mm : Fin (b + 1)) {β : Type} {u : β → WS b w ρ}

theorem realize_c0Body (us : Fin mm → β) (l y : β) (us' : Fin mm → β) :
    (c0Body (b := b) mm us l y us').Realize u ↔
      (Hn ρ mm (fun i => (u (us i)).pos) (u l).pos (u y).pos →
        (∀ i, VEq w (u (us i)).pos (u (us' i)).pos) →
        Hn ρ mm (fun i => (u (us' i)).pos) (u l).pos (u y).pos) := by
  simp only [c0Body, Formula.realize_imp, realize_hA', Formula.realize_iInf, realize_vEqA hg]

theorem realize_c1Body (us : Fin mm → β) (l y : β) (us' : Fin mm → β) (y' : β) :
    (c1Body (b := b) mm us l y us' y').Realize u ↔
      (Hn ρ mm (fun i => (u (us i)).pos) (u l).pos (u y).pos →
        Hn ρ mm (fun i => (u (us' i)).pos) (u l).pos (u y').pos →
        (∀ i, VEq w (u (us i)).pos (u (us' i)).pos) → VEq w (u y).pos (u y').pos) := by
  simp only [c1Body, Formula.realize_imp, realize_hA', Formula.realize_iInf, realize_vEqA hg]

omit hg in
theorem hn_bounds {mm : Fin (b + 1)} {us : Fin mm → ℕ} {l y : ℕ} (h : Hn ρ mm us l y) :
    (∀ i, us i < w.length) ∧ l < w.length ∧ y < w.length := by
  obtain ⟨hb, _⟩ := h
  refine ⟨fun i => ?_, ?_, ?_⟩
  · simpa using hb (Fin.castAdd 2 i)
  · simpa using hb (Fin.natAdd mm 0)
  · simpa using hb (Fin.natAdd mm 1)

theorem realize_c0A : (c0A (b := b) (α := α) mm).Realize v ↔
    ∀ us l y us', Hn ρ mm us l y → (∀ i, us' i < w.length) → (∀ i, VEq w (us i) (us' i)) →
      Hn ρ mm us' l y := by
  simp only [c0A, realize_allF, realize_all1, realize_c0Body hg, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro H us l y us' h1 h2 h3
    obtain ⟨hus, hl, hy⟩ := hn_bounds h1
    exact H (fun i => WS.mk (us i) (hus i)) (fun _ => WS.mk l hl) (fun _ => WS.mk y hy)
      (fun i => WS.mk (us' i) (h2 i)) h1 h3
  · intro H us l y us' h1 h3
    exact H _ _ _ _ h1 (fun i => (us' i).pos_lt) h3

theorem realize_c1A : (c1A (b := b) (α := α) mm).Realize v ↔
    ∀ us l y us' y', Hn ρ mm us l y → Hn ρ mm us' l y' → (∀ i, VEq w (us i) (us' i)) →
      VEq w y y' := by
  simp only [c1A, realize_allF, realize_all1, realize_c1Body hg, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro H us l y us' y' h1 h2 h3
    obtain ⟨hus, hl, hy⟩ := hn_bounds h1
    obtain ⟨hus', _, hy'⟩ := hn_bounds h2
    exact H (fun i => WS.mk (us i) (hus i)) (fun _ => WS.mk l hl) (fun _ => WS.mk y hy)
      (fun i => WS.mk (us' i) (hus' i)) (fun _ => WS.mk y' hy') h1 h2 h3
  · intro H us l y us' y' h1 h2 h3
    exact H _ _ _ _ _ h1 h2 h3

theorem realize_c4A (ps : Fin mm → α) (n : α) : (c4A (b := b) mm ps n).Realize v ↔
    ∀ h, HeadTok w h → ∀ es : Fin mm → ℕ,
      (∀ i, NumAfter w (v (ps i)).pos (es i) ∧ IEq w (es i) h) →
      ∀ c, NumAfter w (v n).pos c → IEq w c h → Hn ρ mm es h c := by
  simp only [c4A, c4L2, c4L3, realize_allF, realize_all1, forall_fin1, Formula.realize_imp,
    realize_headTokA,
    Formula.realize_iInf, Formula.realize_inf, realize_numAfterA, realize_iA_good hg,
    realize_hA', Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro H h hh es hes c hc hch
    exact H (WS.mk h (headTok_lt hh)) hh (fun i => WS.mk (es i) (numAfter_lt (hes i).1)) hes
      (WS.mk c (numAfter_lt hc)) hc hch
  · intro H h hh es hes c hc hch
    exact H _ hh _ hes _ hc hch

theorem realize_c3aA (ps : Fin mm → α) (n : α) : (c3aA (b := b) mm ps n).Realize v ↔
    ∀ r0 rs, PF w (fun i => (v (ps i)).pos) r0 rs → ∃ G, RelIn w (v n).pos G ∧ VEq w G r0 ∧
      ∀ z, NumAfter w G z → ∀ u0 us, Col w r0 rs u0 us → IEq w u0 z →
        ∃ y, Hn ρ mm us (v n).pos y ∧ VEq w y z := by
  simp only [c3aA, c3aG, c3aZ, realize_allF, realize_all1, forall_fin1, realize_ex1,
    Formula.realize_imp, Formula.realize_inf, realize_relevantA, realize_pf'A hg,
    realize_relInA, realize_vEqA hg, realize_numAfterA, realize_col'A hg, realize_iA_good hg,
    realize_hA', Sum.elim_inl, Sum.elim_inr]
  unfold PF Col
  constructor
  · rintro H r0 rs ⟨hr0, hrs⟩
    obtain ⟨G, ⟨h1, h2⟩, hz⟩ := H (WS.mk r0 (relevant_lt w hr0)) hr0
      (fun i => WS.mk (rs i) (relIn_lt (hrs i).1)) hrs
    refine ⟨G.pos, h1, h2, fun z hz' u0 us ⟨hu0, hus⟩ hzz => ?_⟩
    obtain ⟨y, hy1, hy2⟩ := hz (WS.mk z (numAfter_lt hz')) hz' (WS.mk u0 (numAfter_lt hu0)) hu0
      (fun i => WS.mk (us i) (numAfter_lt (hus i).1)) hus hzz
    exact ⟨y.pos, hy1, hy2⟩
  · intro H r0 hr0 rs hrs
    obtain ⟨G, h1, h2, hz⟩ := H r0.pos (fun i => (rs i).pos) ⟨hr0, hrs⟩
    refine ⟨WS.mk G (relIn_lt h1), ⟨h1, h2⟩, fun z hz' u0 hu0 us hus hzz => ?_⟩
    obtain ⟨y, hy1, hy2⟩ := hz z.pos hz' u0.pos (fun i => (us i).pos) ⟨hu0, hus⟩ hzz
    exact ⟨WS.mk y (hn_bounds hy1).2.2, hy1, hy2⟩

theorem realize_c3bA (ps : Fin mm → α) (n : α) : (c3bA (b := b) mm ps n).Realize v ↔
    ∀ r0 rs, PF w (fun i => (v (ps i)).pos) r0 rs → ∀ G, RelIn w (v n).pos G → VEq w G r0 →
      (∀ z, NumAfter w G z → ∀ u0 us, Col w r0 rs u0 us → IEq w u0 z →
        ∃ l y, ValidL w (fun i => (v (ps i)).pos) (v n).pos us l ∧ Hn ρ mm us l y ∧ VEq w y z) →
      ∀ z0, NumAfter w G z0 → ∀ u0 us, Col w r0 rs u0 us → IEq w u0 z0 →
      ∀ l y, ValidL w (fun i => (v (ps i)).pos) (v n).pos us l → Hn ρ mm us l y →
        ∃ G', RelIn w (v n).pos G' ∧ VEq w G' r0 ∧ ∀ z', NumAfter w G' z' →
          (IEq w z' z0 → VEq w z' y) ∧
          (¬ IEq w z' z0 → ∃ z, NumAfter w G z ∧ IEq w z z' ∧ VEq w z z') := by
  simp only [c3bA, c3bG, c3bZ0, c3bLY, concA, hypA, hypU, hypLY, realize_allF, realize_all1,
    forall_fin1, realize_ex1, Formula.realize_imp, Formula.realize_inf, Formula.realize_not,
    realize_relevantA, realize_pf'A hg, realize_relInA, realize_vEqA hg, realize_numAfterA,
    realize_col'A hg, realize_iA_good hg, realize_hA', realize_validLA hg, Sum.elim_inl,
    Sum.elim_inr]
  unfold PF Col
  constructor
  · rintro H r0 rs ⟨hr0, hrs⟩ G hG hGv hyp z0 hz0 u0 us ⟨hu0, hus⟩ hzz l y hl hy
    obtain ⟨G', ⟨h1, h2⟩, hz'⟩ := H (WS.mk r0 (relevant_lt w hr0)) hr0
      (fun i => WS.mk (rs i) (relIn_lt (hrs i).1)) hrs (WS.mk G (relIn_lt hG)) hG hGv
      (fun z hz u0' hu0' us' hus' hzz' => by
        obtain ⟨l', y', h1', h2', h3'⟩ := hyp z.pos hz u0'.pos (fun i => (us' i).pos)
          ⟨hu0', hus'⟩ hzz'
        exact ⟨WS.mk l' (hn_bounds h2').2.1, WS.mk y' (hn_bounds h2').2.2, ⟨h1', h2'⟩, h3'⟩)
      (WS.mk z0 (numAfter_lt hz0)) hz0 (WS.mk u0 (numAfter_lt hu0)) hu0
      (fun i => WS.mk (us i) (numAfter_lt (hus i).1)) hus hzz
      (WS.mk l (hn_bounds hy).2.1) (WS.mk y (hn_bounds hy).2.2) hl hy
    refine ⟨G'.pos, h1, h2, fun z' hz'' => ?_⟩
    obtain ⟨k1, k2⟩ := hz' (WS.mk z' (numAfter_lt hz'')) hz''
    refine ⟨k1, fun hne => ?_⟩
    obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := k2 hne
    exact ⟨z.pos, hz1, hz2, hz3⟩
  · intro H r0 hr0 rs hrs G hG hGv hyp z0 hz0 u0 hu0 us hus hzz l y hl hy
    obtain ⟨G', h1, h2, hz'⟩ := H r0.pos (fun i => (rs i).pos) ⟨hr0, hrs⟩ G.pos hG hGv
      (fun z hz u0' us' ⟨hu0', hus'⟩ hzz' => by
        obtain ⟨l', y', ⟨h1', h2'⟩, h3'⟩ := hyp (WS.mk z (numAfter_lt hz)) hz
          (WS.mk u0' (numAfter_lt hu0')) hu0' (fun i => WS.mk (us' i) (numAfter_lt (hus' i).1))
          hus' hzz'
        exact ⟨l'.pos, y'.pos, h1', h2', h3'⟩)
      z0.pos hz0 u0.pos (fun i => (us i).pos) ⟨hu0, hus⟩ hzz l.pos y.pos hl hy
    refine ⟨WS.mk G' (relIn_lt h1), ⟨h1, h2⟩, fun z' hz'' => ?_⟩
    obtain ⟨k1, k2⟩ := hz' z'.pos hz''
    refine ⟨k1, fun hne => ?_⟩
    obtain ⟨z, hz1, hz2, hz3⟩ := k2 hne
    exact ⟨WS.mk z (numAfter_lt hz1), ⟨hz1, hz2⟩, hz3⟩

theorem realize_homA (ps : Fin mm → α) (n : α) : (homA (b := b) mm ps n).Realize v ↔
    HomPos w (fun i => (v (ps i)).pos) (v n).pos (Hn ρ mm) := by
  rw [homA, Formula.realize_inf, Formula.realize_inf, Formula.realize_inf, Formula.realize_inf,
    realize_c0A hg, realize_c1A hg, realize_c4A hg, realize_c3aA hg, realize_c3bA hg]
  unfold HomPos
  constructor
  · rintro ⟨⟨⟨⟨h0, h1⟩, h4⟩, h3a⟩, h3b⟩
    exact ⟨fun us l y h => hn_bounds h, h0, h1, h4, h3a, h3b⟩
  · rintro ⟨_, h0, h1, h4, h3a, h3b⟩
    exact ⟨⟨⟨⟨h0, h1⟩, h4⟩, h3a⟩, h3b⟩

end HomR

end RealizeC

end Spec