import Spec

/-!
# The canonical-database characterization of satisfiability

For a well-formed ccq= `q` and any equivalence `E` on terms that contains the
equalities of `Φ₁` and is *sound* (every assignment satisfying the equalities
identifies `E`-related terms), `q` is satisfiable iff the canonical assignment `h₀`
(which collapses each `E`-class to its constant, or to a fresh value) works over the
canonical database `h₀(rel(Φ₁))`. This is the coNP algorithm behind Lemma 9: the only
non-polynomial part is the absence of a homomorphism from each `Φ₃ⁱ`.
-/

namespace CcqProof

open Problem Spec

/-- A term is small if it is a variable or a constant below `N`. -/
def Small (N : ℕ) : Problem.Term → Prop
  | .const c => c < N
  | .var _ => True

/-- The `i`-th argument of an atom (with a junk default). -/
def argAt (a : Problem.Atom) (i : ℕ) : Problem.Term := a.args.getD i (.const 0)

theorem argAt_eq (a : Problem.Atom) {i : ℕ} (hi : i < a.args.length) :
    argAt a i = a.args[i] := by
  simp [argAt, hi]

theorem argAt_mem (a : Problem.Atom) {i : ℕ} (hi : i < a.args.length) :
    argAt a i ∈ a.args := by
  rw [argAt_eq a hi]
  exact List.getElem_mem hi

/-- Two evaluated atoms agree iff the predicates and all evaluated arguments agree. -/
theorem eval_eq_iff (a b : Problem.Atom) (h g : ℕ → ℕ) :
    a.eval h = b.eval g ↔ a.pred = b.pred ∧ a.args.length = b.args.length ∧
      ∀ i, i < a.args.length → (argAt a i).eval h = (argAt b i).eval g := by
  simp only [Problem.Atom.eval, Problem.Fact.mk.injEq]
  constructor
  · rintro ⟨hp, hl⟩
    have hlen : a.args.length = b.args.length := by
      simpa using congrArg List.length hl
    refine ⟨hp, hlen, fun i hi => ?_⟩
    have := congrArg (fun l => l[i]?) hl
    simp only [List.getElem?_map] at this
    rw [argAt_eq a hi, argAt_eq b (hlen ▸ hi)]
    simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hlen ▸ hi)] using this
  · rintro ⟨hp, hlen, hi⟩
    refine ⟨hp, List.ext_getElem (by simpa using hlen) fun i h1 h2 => ?_⟩
    simp only [List.getElem_map]
    have hi' : i < a.args.length := by simpa using h1
    have := hi i hi'
    rwa [argAt_eq a hi', argAt_eq b (hlen ▸ hi')] at this

/-- A homomorphism from the atoms `B` into the canonical database, described through
`E`: a choice `σ` of an atom of `rel(Φ₁)` for each atom of `B`, such that repeated
bound variables go to `E`-equivalent terms and constants and variables of `x̄` go to
`E`-equivalent terms. -/
def HomE (q : AbsInstance) (E : Problem.Term → Problem.Term → Prop)
    (B : Set Problem.Atom) : Prop :=
  ∃ σ : Problem.Atom → Problem.Atom,
    (∀ b ∈ B, σ b ∈ q.posAtoms ∧ (σ b).pred = b.pred ∧
      (σ b).args.length = b.args.length) ∧
    (∀ b ∈ B, ∀ b' ∈ B, ∀ i j z, i < b.args.length → j < b'.args.length →
        argAt b i = .var z → argAt b' j = .var z → ¬ q.PosVar z →
        E (argAt (σ b) i) (argAt (σ b') j)) ∧
    (∀ b ∈ B, ∀ i, i < b.args.length → (∀ z, argAt b i = .var z → q.PosVar z) →
        E (argAt b i) (argAt (σ b) i))

/-- The canonical conditions. -/
def Canon (q : AbsInstance) (E : Problem.Term → Problem.Term → Prop) : Prop :=
  (∀ c c', E (.const c) (.const c') → c = c') ∧
  (∀ e ∈ q.neqs, ¬ E e.1 e.2) ∧
  (∀ B ∈ q.negConj, ¬ HomE q E B)

/-- The hypotheses on the equivalence `E` and the bound `N`. -/
structure CanonHyp (q : AbsInstance) (E : Problem.Term → Problem.Term → Prop) (N : ℕ) :
    Prop where
  refl : ∀ t, E t t
  symm : ∀ t t', E t t' → E t' t
  trans : ∀ t t' t'', E t t' → E t' t'' → E t t''
  eqs : ∀ e ∈ q.eqs, E e.1 e.2
  sound : ∀ h : ℕ → ℕ, (∀ e ∈ q.eqs, e.1.eval h = e.2.eval h) →
    ∀ t t', E t t' → t.eval h = t'.eval h
  small : ∀ t t', E t t' → t ≠ t' → Small N t
  posSmall : ∀ a ∈ q.posAtoms, ∀ t ∈ a.args, Small N t
  negSmall : ∀ B ∈ q.negConj, ∀ a ∈ B, ∀ t ∈ a.args, Small N t
  neqSmall : ∀ e ∈ q.neqs, Small N e.1 ∧ Small N e.2
  finite : q.posAtoms.Finite

theorem dif_T {α : Sort*} {c : Prop} [Decidable c] (h : c) {t : c → α} {e : ¬c → α} :
    dite c t e = t h := by simp [h]

theorem dif_F {α : Sort*} {c : Prop} [Decidable c] (h : ¬c) {t : c → α} {e : ¬c → α} :
    dite c t e = e h := by simp [h]

section

open Classical

variable {q : AbsInstance} {E : Problem.Term → Problem.Term → Prop} {N : ℕ}

/-- Satisfiable queries satisfy the canonical conditions. -/
theorem canon_of_isYes (hE : CanonHyp q E N) (hy : q.IsYes) : Canon q E := by
  classical
  obtain ⟨-, D, -, h, h1, h2, h3, h4⟩ := hy
  refine ⟨fun c c' hcc => ?_, fun e he hee => h3 e he (hE.sound h h2 _ _ hee),
    fun B hB hhom => ?_⟩
  · simpa [Problem.Term.eval] using hE.sound h h2 _ _ hcc
  obtain ⟨σ, hσ1, hσ2, hσ3⟩ := hhom
  let occ : ℕ → Prop := fun z => ∃ b ∈ B, ∃ i, i < b.args.length ∧ argAt b i = .var z
  let g : ℕ → ℕ := fun z =>
    if q.PosVar z then h z else
      if ho : occ z then (argAt (σ ho.choose) ho.choose_spec.2.choose).eval h else h z
  apply h4 B hB
  refine ⟨g, fun v hv => by simp [g, hv], fun b hb => ?_⟩
  have key : ∀ i, i < b.args.length → (argAt b i).eval g = (argAt (σ b) i).eval h := by
    intro i hi
    cases hbi : argAt b i with
    | const c =>
      have := hE.sound h h2 _ _ (hσ3 b hb i hi (fun z hz => by rw [hbi] at hz; cases hz))
      rw [hbi] at this
      simpa [Problem.Term.eval] using this
    | var z =>
      by_cases hz : q.PosVar z
      · have := hE.sound h h2 _ _ (hσ3 b hb i hi (fun z' hz' => by
          rw [hbi] at hz'; cases hz'; exact hz))
        rw [hbi] at this
        simpa [Problem.Term.eval, g, hz] using this
      · have ho : occ z := ⟨b, hb, i, hi, hbi⟩
        have hspec := ho.choose_spec
        have hspec2 := hspec.2.choose_spec
        have := hE.sound h h2 _ _ (hσ2 _ hspec.1 b hb _ i z hspec2.1 hi hspec2.2 hbi hz)
        simp only [Problem.Term.eval, g, hz, ite_false, dif_T ho]
        exact this
  have hmem := h1 (σ b) (hσ1 b hb).1
  have heq : b.eval g = (σ b).eval h := by
    rw [eval_eq_iff]
    exact ⟨(hσ1 b hb).2.1.symm, (hσ1 b hb).2.2.symm, key⟩
  rw [heq]
  exact hmem

/-- The canonical assignment: a variable `E`-equivalent to a constant goes to that
constant; otherwise to `N` plus the least variable of its class. -/
noncomputable def h0 (E : Problem.Term → Problem.Term → Prop) (N : ℕ) (hrefl : ∀ t, E t t)
    (v : ℕ) : ℕ :=
  if hc : ∃ c, E (.var v) (.const c) then hc.choose
  else N + Nat.find (⟨v, hrefl _⟩ : ∃ w, E (.var v) (.var w))

theorem h0_const (hE : CanonHyp q E N) (hC : ∀ c c', E (.const c) (.const c') → c = c')
    {v c : ℕ} (hvc : E (.var v) (.const c)) : h0 E N hE.refl v = c := by
  have hc : ∃ c, E (.var v) (.const c) := ⟨c, hvc⟩
  rw [h0, dif_T hc]
  exact (hC _ _ (hE.trans _ _ _ (hE.symm _ _ hvc) hc.choose_spec)).symm

theorem h0_noconst (hE : CanonHyp q E N) {v : ℕ} (hc : ¬ ∃ c, E (.var v) (.const c)) :
    ∃ w, h0 E N hE.refl v = N + w ∧ E (.var v) (.var w) ∧
      ∀ w', E (.var v) (.var w') → w ≤ w' := by
  rw [h0, dif_F hc]
  have hex : ∃ w, E (.var v) (.var w) := ⟨v, hE.refl _⟩
  exact ⟨Nat.find hex, rfl, Nat.find_spec hex, fun w' hw' => Nat.find_min' hex hw'⟩

theorem h0_resp (hE : CanonHyp q E N) (hC : ∀ c c', E (.const c) (.const c') → c = c')
    {t t' : Problem.Term} (htt : E t t') :
    t.eval (h0 E N hE.refl) = t'.eval (h0 E N hE.refl) := by
  cases t with
  | const c =>
    cases t' with
    | const c' => exact hC _ _ htt
    | var v' => exact (h0_const hE hC (hE.symm _ _ htt)).symm
  | var v =>
    cases t' with
    | const c' => exact h0_const hE hC htt
    | var v' =>
      simp only [Problem.Term.eval]
      by_cases hc : ∃ c, E (.var v) (.const c)
      · obtain ⟨c, hvc⟩ := hc
        rw [h0_const hE hC hvc,
          h0_const hE hC (hE.trans _ _ _ (hE.symm _ _ htt) hvc)]
      · have hc' : ¬ ∃ c, E (.var v') (.const c) := fun ⟨c, hvc⟩ =>
          hc ⟨c, hE.trans _ _ _ htt hvc⟩
        obtain ⟨w, hw, hvw, hmin⟩ := h0_noconst hE hc
        obtain ⟨w', hw', hvw', hmin'⟩ := h0_noconst hE hc'
        rw [hw, hw']
        have h1 := hmin w' (hE.trans _ _ _ htt hvw')
        have h2 := hmin' w (hE.trans _ _ _ (hE.symm _ _ htt) hvw)
        omega

theorem h0_refl (hE : CanonHyp q E N) {t t' : Problem.Term} (hs : Small N t)
    (hs' : Small N t') (heq : t.eval (h0 E N hE.refl) = t'.eval (h0 E N hE.refl)) :
    E t t' := by
  -- the value of a variable under `h0`
  have hvar : ∀ v, (∃ c, E (.var v) (.const c) ∧ h0 E N hE.refl v = c ∧ c < N) ∨
      (∃ w, h0 E N hE.refl v = N + w ∧ E (.var v) (.var w)) := by
    intro v
    by_cases hc : ∃ c, E (.var v) (.const c)
    · left
      refine ⟨hc.choose, hc.choose_spec, by rw [h0, dif_T hc], ?_⟩
      have := hE.small _ _ (hE.symm _ _ hc.choose_spec) (by simp)
      simpa [Small] using this
    · right
      obtain ⟨w, hw, hvw, -⟩ := h0_noconst hE hc
      exact ⟨w, hw, hvw⟩
  cases t with
  | const c =>
    cases t' with
    | const c' =>
      simp only [Problem.Term.eval] at heq
      subst heq
      exact hE.refl _
    | var v' =>
      simp only [Problem.Term.eval] at heq
      simp only [Small] at hs
      rcases hvar v' with ⟨c', hvc, hval, -⟩ | ⟨w, hval, -⟩
      · rw [hval] at heq
        subst heq
        exact hE.symm _ _ hvc
      · omega
  | var v =>
    cases t' with
    | const c' =>
      simp only [Problem.Term.eval] at heq
      simp only [Small] at hs'
      rcases hvar v with ⟨c, hvc, hval, -⟩ | ⟨w, hval, -⟩
      · rw [hval] at heq
        subst heq
        exact hvc
      · omega
    | var v' =>
      simp only [Problem.Term.eval] at heq
      rcases hvar v with ⟨c, hvc, hval, hcN⟩ | ⟨w, hval, hvw⟩ <;>
        rcases hvar v' with ⟨c', hvc', hval', hcN'⟩ | ⟨w', hval', hvw'⟩
      · rw [hval, hval'] at heq
        subst heq
        exact hE.trans _ _ _ hvc (hE.symm _ _ hvc')
      · omega
      · omega
      · rw [hval, hval'] at heq
        have : w = w' := by omega
        subst this
        exact hE.trans _ _ _ hvw (hE.symm _ _ hvw')

/-- The canonical conditions make a well-formed query satisfiable. -/
theorem isYes_of_canon (hE : CanonHyp q E N) (hwf : q.WellFormed) (hc : Canon q E) :
    q.IsYes := by
  classical
  obtain ⟨hC1, hC2, hC3⟩ := hc
  set h := h0 E N hE.refl with hh
  let D : Finset Problem.Fact := hE.finite.toFinset.image (Problem.Atom.eval h)
  have hD : ∀ f, f ∈ D ↔ ∃ a ∈ q.posAtoms, a.eval h = f := by
    intro f
    simp [D]
  refine ⟨hwf, D, ⟨?_, ?_⟩, h, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hwf.2.2.2.2.1
    exact ⟨a.eval h, (hD _).mpr ⟨a, ha, rfl⟩⟩
  · intro f hf
    obtain ⟨a, ha, rfl⟩ := (hD f).mp hf
    simpa [Problem.Atom.eval] using hwf.2.2.1 a ha
  · intro a ha
    exact (hD _).mpr ⟨a, ha, rfl⟩
  · intro e he
    exact h0_resp hE hC1 (hE.eqs e he)
  · intro e he heq
    exact hC2 e he (h0_refl hE (hE.neqSmall e he).1 (hE.neqSmall e he).2 heq)
  · rintro B hB ⟨g, hg, hgB⟩
    apply hC3 B hB
    have hex : ∀ b ∈ B, ∃ a ∈ q.posAtoms, a.eval h = b.eval g := fun b hb =>
      (hD _).mp (hgB b hb)
    let σ : Problem.Atom → Problem.Atom := fun b =>
      if hb : b ∈ B then (hex b hb).choose else b
    have hσ : ∀ b ∈ B, σ b ∈ q.posAtoms ∧ (σ b).eval h = b.eval g := by
      intro b hb
      simp only [σ, dif_T hb]
      exact (hex b hb).choose_spec
    have hσe : ∀ b ∈ B, (σ b).pred = b.pred ∧ (σ b).args.length = b.args.length ∧
        ∀ i, i < (σ b).args.length → (argAt (σ b) i).eval h = (argAt b i).eval g :=
      fun b hb => (eval_eq_iff _ _ _ _).mp (hσ b hb).2
    have hpos : ∀ b ∈ B, ∀ i, i < b.args.length → Small N (argAt (σ b) i) := by
      intro b hb i hi
      exact hE.posSmall _ (hσ b hb).1 _ (argAt_mem _ (by rw [(hσe b hb).2.1]; exact hi))
    have hval : ∀ b ∈ B, ∀ i, i < b.args.length →
        (argAt (σ b) i).eval h = (argAt b i).eval g := by
      intro b hb i hi
      exact (hσe b hb).2.2 i (by rw [(hσe b hb).2.1]; exact hi)
    refine ⟨σ, fun b hb => ⟨(hσ b hb).1, (hσe b hb).1, (hσe b hb).2.1⟩, ?_, ?_⟩
    · intro b hb b' hb' i j z hi hj hbi hbj _
      refine h0_refl hE (hpos b hb i hi) (hpos b' hb' j hj) ?_
      rw [hval b hb i hi, hval b' hb' j hj, hbi, hbj]
    · intro b hb i hi hvar
      refine h0_refl hE (hE.negSmall B hB b hb _ (argAt_mem _ hi)) (hpos b hb i hi) ?_
      rw [hval b hb i hi]
      cases hbi : argAt b i with
      | const c => rfl
      | var z =>
        simp only [Problem.Term.eval]
        exact (hg z (hvar z hbi)).symm

/-- **The canonical characterization of satisfiability.** -/
theorem isYes_iff_canon (hE : CanonHyp q E N) :
    q.IsYes ↔ q.WellFormed ∧ Canon q E :=
  ⟨fun hy => ⟨hy.1, canon_of_isYes hE hy⟩, fun ⟨hwf, hc⟩ => isYes_of_canon hE hwf hc⟩

end

end CcqProof
