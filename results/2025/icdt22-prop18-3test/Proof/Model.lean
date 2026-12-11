import Proof.Testable
import Proof.Trans
import DescriptiveComplexity.RecursivelyEnumerable

/-!
# Satisfiability of the RA expression of an `∃SO[new]` kernel

For an `∃SO[new]` kernel `φ` and an instance `A`, the RA expression
`F_A = T(φ) − π_∅(C_old − R₀)` (where `T` is the translation of `Proof.Trans`, the atoms of
the vocabulary of `A` and `old` being the constant relations `C_R` of the tuples of `A`)
is nonempty on some database iff `φ` has a model over some extension `A ⊕ Fin m`.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Proof

open Problem FirstOrder Language Structure DescriptiveComplexity

/-! ## Expressions without external predicates -/

/-- The expression mentions no external predicate. -/
def NoExt : Expr → Prop
  | .db _ => True
  | .ext _ => False
  | .const _ => True
  | .union e₁ e₂ => NoExt e₁ ∧ NoExt e₂
  | .diff e₁ e₂ => NoExt e₁ ∧ NoExt e₂
  | .prod e₁ e₂ => NoExt e₁ ∧ NoExt e₂
  | .select _ _ e => NoExt e
  | .proj _ e => NoExt e

theorem sem_noExt (lam lam' : ℕ → Set (List ℕ)) (D : List (List (List ℕ))) :
    ∀ E : Expr, NoExt E → E.sem lam D = E.sem lam' D
  | .db _, _ => rfl
  | .ext _, h => h.elim
  | .const _, _ => rfl
  | .union e₁ e₂, h => by
    simp only [Expr.sem, sem_noExt lam lam' D e₁ h.1, sem_noExt lam lam' D e₂ h.2]
  | .diff e₁ e₂, h => by
    simp only [Expr.sem, sem_noExt lam lam' D e₁ h.1, sem_noExt lam lam' D e₂ h.2]
  | .prod e₁ e₂, h => by
    simp only [Expr.sem, sem_noExt lam lam' D e₁ h.1, sem_noExt lam lam' D e₂ h.2]
  | .select _ _ e, h => by simp only [Expr.sem, sem_noExt lam lam' D e h]
  | .proj _ e, h => by simp only [Expr.sem, sem_noExt lam lam' D e h]

/-- An expression with holes mentions no external predicate. -/
def HNoExt {H : Type} : HExpr H → Prop
  | .db _ => True
  | .ext _ => False
  | .const _ => True
  | .union e₁ e₂ => HNoExt e₁ ∧ HNoExt e₂
  | .diff e₁ e₂ => HNoExt e₁ ∧ HNoExt e₂
  | .prod e₁ e₂ => HNoExt e₁ ∧ HNoExt e₂
  | .select _ _ e => HNoExt e
  | .proj _ e => HNoExt e
  | .hole _ => True

theorem noExt_fill {H : Type} (f : H → Expr) (hf : ∀ h, NoExt (f h)) :
    ∀ E : HExpr H, HNoExt E → NoExt (E.fill f)
  | .db _, _ => trivial
  | .ext _, h => h.elim
  | .const _, _ => trivial
  | .union e₁ e₂, h => ⟨noExt_fill f hf e₁ h.1, noExt_fill f hf e₂ h.2⟩
  | .diff e₁ e₂, h => ⟨noExt_fill f hf e₁ h.1, noExt_fill f hf e₂ h.2⟩
  | .prod e₁ e₂, h => ⟨noExt_fill f hf e₁ h.1, noExt_fill f hf e₂ h.2⟩
  | .select _ _ e, h => noExt_fill f hf e h
  | .proj _ e, h => noExt_fill f hf e h
  | .hole h, _ => hf h

theorem hNoExt_Un {H : Type} : ∀ n, HNoExt (Un n : HExpr H)
  | 0 => trivial
  | n + 1 => by simp only [Un, HNoExt]; exact ⟨hNoExt_Un n, trivial⟩

theorem hNoExt_sels {H : Type} (E : HExpr H) (hE : HNoExt E) :
    ∀ ps, HNoExt (sels E ps)
  | [] => hE
  | _ :: ps => hNoExt_sels E hE ps

theorem hNoExt_trans {L' : FirstOrder.Language.{0, 0}} {H : Type}
    (kind : ∀ {k : ℕ}, L'.Relations k → H ⊕ ℕ) :
    ∀ {n : ℕ} (ψ : L'.BoundedFormula Empty n), HNoExt (trans kind ψ)
  | _, .falsum => by simp only [trans, HNoExt]; exact ⟨hNoExt_Un _, hNoExt_Un _⟩
  | _, .equal _ _ => by simp only [trans, HNoExt]; exact hNoExt_Un _
  | _, .rel R _ => by
    simp only [trans, HNoExt]
    exact hNoExt_sels _ (by simp only [HNoExt]; exact ⟨by unfold atomH; split <;> trivial,
      hNoExt_Un _⟩) _
  | _, .imp f₁ f₂ => by
    simp only [trans, HNoExt]; exact ⟨hNoExt_Un _, hNoExt_trans kind f₁, hNoExt_trans kind f₂⟩
  | _, .all f => by
    simp only [trans, HNoExt]; exact ⟨hNoExt_Un _, hNoExt_Un _, hNoExt_trans kind f⟩

/-! ## The kernel -/

section Kernel

variable {L : FirstOrder.Language.{0, 0}} [L.IsRelational] (B : SOBlock)

/-- The language of the kernel. -/
abbrev KL (L : FirstOrder.Language.{0, 0}) (B : SOBlock) : FirstOrder.Language.{0, 0} :=
  (newLang L).sum B.lang

/-- The holes: the atoms of the extended vocabulary. -/
abbrev Hole (L : FirstOrder.Language.{0, 0}) : Type := Σ k, (newLang L).Relations k

/-- Atoms of the extended vocabulary are holes; relation variables of the block are database
predicates `R_{1 + eB i}`. -/
def kindOf {nB : ℕ} (eB : B.ι ≃ Fin nB) : ∀ {k : ℕ}, (KL L B).Relations k → Hole L ⊕ ℕ
  | k, .inl R => .inl ⟨k, R⟩
  | _, .inr R => .inr (1 + (eB R.1).1)

/-- The tuples of `A` in a hole. -/
def holeP {A : Type} [L.Structure A] : ∀ {k : ℕ}, (newLang L).Relations k → (Fin k → A) → Prop
  | _, .inl r, a => RelMap r a
  | _, .inr _, _ => True

/-- The database schema: `R₀` unary, then the relation variables of the block. -/
def schemaOf {nB : ℕ} (eB : B.ι ≃ Fin nB) : List ℕ :=
  1 :: List.ofFn fun j : Fin nB => B.arity (eB.symm j)

/-- The hole of `old`. -/
def oldHole : Hole L := ⟨1, .inr Language.oldSym⟩

/-- The expression `T(φ) − π_∅(C_old − R₀)`, with holes. -/
def kernelH {nB : ℕ} (eB : B.ι ≃ Fin nB) (φ : (KL L B).Sentence) : HExpr (Hole L) :=
  .diff (trans (kindOf B eB) φ) (.proj [] (.diff (.hole oldHole) (.db 0)))

variable {nB : ℕ} (eB : B.ι ≃ Fin nB) (φ : (KL L B).Sentence)
  {A : Type} [L.Structure A] (val : A → ℕ) (fill : Hole L → Expr)

/-- The hypotheses on the filling of the holes. -/
structure FillOK : Prop where
  sem : ∀ (k : ℕ) (R : (newLang L).Relations k) lam D c,
    c ∈ (fill ⟨k, R⟩).sem lam D ↔ ∃ a : Fin k → A, c = List.ofFn (val ∘ a) ∧ holeP R a
  arity : ∀ (k : ℕ) (R : (newLang L).Relations k) x, (fill ⟨k, R⟩).arity x = some k
  noExt : ∀ h, NoExt (fill h)

theorem kl_funEmpty : ∀ k, IsEmpty ((KL L B).Functions k) :=
  fun k => (inferInstance : (KL L B).IsRelational) k

theorem schemaOf_get_zero : (schemaOf B eB)[0]? = some 1 := rfl

theorem schemaOf_get (i : B.ι) : (schemaOf B eB)[1 + (eB i).1]? = some (B.arity i) := by
  rw [schemaOf, Nat.add_comm, List.getElem?_cons_succ, List.getElem?_ofFn]
  simp

theorem kernel_noExt (hf : FillOK val fill) : NoExt ((kernelH B eB φ).fill fill) :=
  noExt_fill fill hf.noExt _ (by simp only [kernelH, HNoExt]; exact ⟨hNoExt_trans _ φ, trivial, trivial⟩)

theorem kernel_arity (hf : FillOK val fill) :
    ((kernelH B eB φ).fill fill).arity (mkInst (schemaOf B eB) ((kernelH B eB φ).fill fill)) =
      some 0 := by
  have hat : ∀ (k : ℕ) (R : (KL L B).Relations k),
      ((atomH (kindOf B eB) R).fill fill).arity
        (mkInst (schemaOf B eB) ((kernelH B eB φ).fill fill)) = some k := by
    intro k R
    cases R with
    | inl R => exact hf.arity k R _
    | inr R =>
      obtain ⟨i, rfl⟩ := R
      exact schemaOf_get B eB i
  have ht := arity_trans fill (mkInst (schemaOf B eB) ((kernelH B eB φ).fill fill))
    (kindOf B eB) (kl_funEmpty B) (schemaOf_get_zero B eB) hat φ
  have ho := hf.arity 1 (.inr Language.oldSym)
    (mkInst (schemaOf B eB) ((kernelH B eB φ).fill fill))
  simp only [kernelH, HExpr.fill, Expr.arity, oldHole] at ht ho ⊢
  rw [ht, ho]
  simp [mkInst, schemaOf]

/-- The core: a model over `A ⊕ Fin m` with relations `ρ` corresponds to a database `D` whose
domain is the image of an injection `e` extending `val`. -/
theorem sat_core (hf : FillOK val fill) {m : ℕ} (ρ : B.Assignment (A ⊕ Fin m))
    (e : A ⊕ Fin m → ℕ) (he : Function.Injective e) (heA : ∀ a, e (Sum.inl a) = val a)
    (D : List (List (List ℕ)))
    (hrange : ∀ v, [v] ∈ D.getD 0 [] ↔ v ∈ Set.range e)
    (hD0 : ∀ t ∈ D.getD 0 [], t.length = 1)
    (hDB : ∀ i, ∀ t ∈ D.getD (1 + (eB i).1) [], t.length = B.arity i)
    (hρ : ∀ i (xs : Fin (B.arity i) → A ⊕ Fin m),
      ρ i xs ↔ List.ofFn (e ∘ xs) ∈ D.getD (1 + (eB i).1) []) (lam : ℕ → Set (List ℕ)) :
    [] ∈ ((trans (kindOf B eB) φ).fill fill).sem lam D ↔
      @Sentence.Realize (KL L B) (A ⊕ Fin m)
        (@sumStructure (newLang L) B.lang (A ⊕ Fin m) (extStructure L A m) (B.structure ρ)) φ := by
  letI : (KL L B).Structure (A ⊕ Fin m) :=
    @sumStructure (newLang L) B.lang (A ⊕ Fin m) (extStructure L A m) (B.structure ρ)
  have key := sem_trans fill lam D e (kindOf B eB) (kl_funEmpty B) he hrange hD0 ?_ ?_ default φ []
  · rw [key]
    constructor
    · rintro ⟨xs, -, h⟩
      have : xs = default := Subsingleton.elim _ _
      subst this
      exact h
    · intro h
      exact ⟨default, by simp, h⟩
  · intro k R c hc
    cases R with
    | inl R =>
      obtain ⟨a, rfl, -⟩ := (hf.sem k R lam D c).mp hc
      simp
    | inr R =>
      obtain ⟨i, rfl⟩ := R
      exact hDB i c hc
  · intro k R xs
    cases R with
    | inl R =>
      change List.ofFn (e ∘ xs) ∈ (fill ⟨k, R⟩).sem lam D ↔ RelMap (L := newLang L) R xs
      rw [hf.sem]
      have hx : (∃ a : Fin k → A, List.ofFn (e ∘ xs) = List.ofFn (val ∘ a) ∧ holeP R a) ↔
          ∃ a : Fin k → A, xs = (fun j => Sum.inl (a j)) ∧ holeP R a := by
        constructor
        · rintro ⟨a, ha, hP⟩
          refine ⟨a, ?_, hP⟩
          have : val ∘ a = e ∘ (fun j => Sum.inl (a j)) := by
            funext j; simp [heA]
          rw [this, ofFn_comp_inj e he] at ha
          exact ha
        · rintro ⟨a, rfl, hP⟩
          refine ⟨a, ?_, hP⟩
          congr 1; funext j; simp [heA]
      rw [hx]
      cases R with
      | inl r =>
        rw [relMap_ext_iff]
        constructor
        · rintro ⟨a, rfl, hP⟩; exact ⟨a, fun _ => rfl, hP⟩
        · rintro ⟨a, ha, hP⟩; exact ⟨a, funext ha, hP⟩
      | inr o =>
        cases o
        rw [relMap_ext_old, isOld_iff]
        constructor
        · rintro ⟨a, rfl, -⟩; exact ⟨a 0, rfl⟩
        · rintro ⟨a, ha⟩
          refine ⟨fun _ => a, ?_, trivial⟩
          funext j
          rw [Subsingleton.elim j 0, ha]
    | inr R =>
      obtain ⟨i, rfl⟩ := R
      change List.ofFn (e ∘ xs) ∈ D.getD (1 + (eB i).1) [] ↔
        ρ i (fun j => xs (Fin.cast rfl j))
      rw [hρ]
      rfl

theorem mem_kernel_iff (hf : FillOK val fill) (lam : ℕ → Set (List ℕ))
    (D : List (List (List ℕ))) :
    [] ∈ ((kernelH B eB φ).fill fill).sem lam D ↔
      [] ∈ ((trans (kindOf B eB) φ).fill fill).sem lam D ∧ ∀ a, [val a] ∈ D.getD 0 [] := by
  simp only [kernelH, HExpr.fill, Expr.sem, Set.mem_diff, Set.mem_setOf_eq, List.map_nil]
  apply and_congr Iff.rfl
  constructor
  · intro h a
    by_contra ha
    exact h ⟨[val a], ⟨(hf.sem 1 _ lam D _).mpr ⟨fun _ => a, by simp, trivial⟩, ha⟩, trivial⟩
  · rintro h ⟨u, ⟨hu, hu'⟩, -⟩
    obtain ⟨a, rfl, -⟩ := (hf.sem 1 _ lam D u).mp hu
    apply hu'
    have := h (a 0)
    simpa [List.ofFn_succ] using this

open Classical in
/-- **Satisfiability of the kernel expression.** -/
theorem kernel_sat_iff [Fintype A] (hval : Function.Injective val) (hf : FillOK val fill) :
    (∃ D, IsDatabase (mkInst (schemaOf B eB) ((kernelH B eB φ).fill fill)) D ∧
      [] ∈ ((kernelH B eB φ).fill fill).sem (fun _ => ∅) D) ↔
      ∃ m, SORealize (newLang L) (A ⊕ Fin m) [B] φ true := by
  constructor
  · rintro ⟨D, ⟨hDl, hDa⟩, hmem⟩
    rw [mem_kernel_iff B eB φ val fill hf] at hmem
    obtain ⟨hmem, hold⟩ := hmem
    have hD0 : ∀ t ∈ D.getD 0 [], t.length = 1 := hDa 0 1 rfl
    have hDB : ∀ i, ∀ t ∈ D.getD (1 + (eB i).1) [], t.length = B.arity i :=
      fun i => hDa _ _ (schemaOf_get B eB i)
    have hsing : ∀ t ∈ D.getD 0 [], t = [t.headD 0] := by
      intro t ht
      match t, hD0 t ht with
      | [v], _ => rfl
    let U : Finset ℕ := ((D.getD 0 []).map (fun t => t.headD 0)).toFinset
    have hU : ∀ v, [v] ∈ D.getD 0 [] ↔ v ∈ U := by
      intro v
      simp only [U, List.mem_toFinset, List.mem_map]
      constructor
      · intro h; exact ⟨[v], h, rfl⟩
      · rintro ⟨t, ht, rfl⟩; rw [← hsing t ht]; exact ht
    let W : Finset ℕ := U \ Finset.univ.image val
    let w : List ℕ := W.sort (· ≤ ·)
    have hwl : w.length = W.card := by simp [w]
    have hwn : w.Nodup := Finset.sort_nodup _ _
    let e : A ⊕ Fin W.card → ℕ := Sum.elim val (fun j => w[j.1]'(by rw [hwl]; exact j.2))
    have hwW : ∀ j : Fin W.card, w[j.1]'(by rw [hwl]; exact j.2) ∈ W := by
      intro j
      have := List.getElem_mem (show j.1 < w.length by rw [hwl]; exact j.2)
      exact (Finset.mem_sort (· ≤ ·)).mp this
    have he : Function.Injective e := by
      rintro (a | j) (b | k) h
      · exact congrArg _ (hval h)
      · exfalso; have := hwW k; simp only [e, Sum.elim_inl, Sum.elim_inr] at h
        rw [← h] at this; simp [W] at this
      · exfalso; have := hwW j; simp only [e, Sum.elim_inl, Sum.elim_inr] at h
        rw [h] at this; simp [W] at this
      · simp only [e, Sum.elim_inr] at h
        exact congrArg _ (Fin.ext ((List.Nodup.getElem_inj_iff hwn).mp h))
    have hrange : ∀ v, [v] ∈ D.getD 0 [] ↔ v ∈ Set.range e := by
      intro v
      rw [hU]
      constructor
      · intro hv
        by_cases hA : v ∈ Finset.univ.image val
        · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hA
          exact ⟨Sum.inl a, rfl⟩
        · have : v ∈ w := by simp [w, W, hv, hA]
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp this
          exact ⟨Sum.inr ⟨j, by rw [← hwl]; exact hj⟩, rfl⟩
      · rintro ⟨a | j, rfl⟩
        · exact (hU _).mp (hold a)
        · exact (Finset.mem_sdiff.mp (hwW j)).1
    refine ⟨W.card, fun i xs => List.ofFn (e ∘ xs) ∈ D.getD (1 + (eB i).1) [], ?_⟩
    exact (sat_core B eB φ val fill hf _ e he (fun _ => rfl) D hrange hD0 hDB
      (fun _ _ => Iff.rfl) _).mp hmem
  · rintro ⟨m, ρ, hφ⟩
    let N : ℕ := Finset.univ.sup val + 1
    have hN : ∀ a, val a < N := fun a =>
      Nat.lt_succ_of_le (Finset.le_sup (f := val) (Finset.mem_univ a))
    let e : A ⊕ Fin m → ℕ := Sum.elim val (fun j => N + j.1)
    have he : Function.Injective e := by
      rintro (a | j) (b | k) h
      · exact congrArg _ (hval h)
      · exfalso; simp only [e, Sum.elim_inl, Sum.elim_inr] at h; have := hN a; omega
      · exfalso; simp only [e, Sum.elim_inl, Sum.elim_inr] at h; have := hN b; omega
      · simp only [e, Sum.elim_inr] at h; exact congrArg _ (Fin.ext (by omega))
    let rel : B.ι → List (List ℕ) := fun i =>
      (Finset.univ.filter (fun xs => ρ i xs)).toList.map fun xs => List.ofFn (e ∘ xs)
    let D : List (List (List ℕ)) :=
      (Finset.univ.toList.map fun x => [e x]) :: List.ofFn (fun j => rel (eB.symm j))
    have hD0 : D.getD 0 [] = Finset.univ.toList.map fun x => [e x] := rfl
    have hDi : ∀ i, D.getD (1 + (eB i).1) [] = rel i := by
      intro i
      simp only [D, Nat.add_comm 1, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
        List.getElem?_ofFn]
      simp
    refine ⟨D, ⟨by simp [D, mkInst, schemaOf], ?_⟩, ?_⟩
    · intro r k hk t ht
      rcases r with _ | j
      · simp [mkInst, schemaOf] at hk; subst hk
        rw [hD0] at ht
        simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at ht
        obtain ⟨x, rfl⟩ := ht; rfl
      · simp only [mkInst, schemaOf, List.getElem?_cons_succ, List.getElem?_ofFn,
          Option.mem_def] at hk
        by_cases hj : j < nB
        · simp only [hj, dite_true, Option.some.injEq] at hk
          subst hk
          have := hDi (eB.symm ⟨j, hj⟩)
          simp only [Equiv.apply_symm_apply, Nat.add_comm 1] at this
          change t ∈ D.getD (j + 1) [] at ht
          rw [this] at ht
          simp only [rel, List.mem_map, Finset.mem_toList] at ht
          obtain ⟨xs, -, rfl⟩ := ht
          simp
        · simp [hj] at hk
    · rw [mem_kernel_iff B eB φ val fill hf]
      refine ⟨(sat_core B eB φ val fill hf ρ e he (fun _ => rfl) D ?_ ?_ ?_ ?_ _).mpr hφ, ?_⟩
      · intro v; rw [hD0]; simp [eq_comm]
      · intro t ht; rw [hD0] at ht
        simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at ht
        obtain ⟨x, rfl⟩ := ht; rfl
      · intro i t ht
        rw [hDi] at ht
        simp only [rel, List.mem_map, Finset.mem_toList] at ht
        obtain ⟨xs, -, rfl⟩ := ht
        simp
      · intro i xs
        rw [hDi]
        simp only [rel, List.mem_map, Finset.mem_toList,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h; exact ⟨xs, h, rfl⟩
        · rintro ⟨ys, hys, h⟩
          rw [ofFn_comp_inj e he] at h
          exact h ▸ hys
      · intro a; rw [hD0]; simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
        exact ⟨Sum.inl a, rfl⟩

end Kernel

end Proof
