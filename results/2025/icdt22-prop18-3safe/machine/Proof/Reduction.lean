import Proof.Trans

/-!
# The reduction from finite satisfiability to non-safety

Following the proof of Proposition 18, item 3: for an RA expression `F` without external
predicates, `E0 × F` (with `E0 = L` an external predicate without non-trivial access patterns)
is safe iff `F` is empty on every database. Here `F` is the RA translation of a first-order
sentence `φ` (times the domain relation, to force a nonempty domain), so `F` is empty on every
database iff `φ` is not finitely satisfiable (Trakhtenbrot's theorem gives undecidability).
-/

namespace Proof

open Problem Cslib.Logic.FO RawFormula

/-- The expression `F`: the translation of `φ`, restricted to `Dom^V`, times `Dom`. -/
def formExpr (φ : RawFormula) : Expr :=
  .prod (inter φ.varBound (trans φ.atoms φ.varBound φ)) (.db 0)

/-- The expression `E0 × F`, where `E0` is the unary external predicate `0`. -/
def safetyExpr (φ : RawFormula) : Expr := .prod (.ext 0) (formExpr φ)

/-- The database schema: the unary domain predicate `0`, and predicate `j + 1` of arity `k`
for the `j`-th atom `(r, k)` of `φ`. -/
def schema (φ : RawFormula) : List ℕ := 1 :: φ.atoms.map Prod.snd

/-- The access schema: a single unary external predicate with no access pattern besides the
trivial one. -/
def accSchema : List (ℕ × Finset AccessPattern) := [(1, ∅)]

/-- The instance associated with a formula. -/
def inst (φ : RawFormula) : Instance := ⟨schema φ, accSchema, safetyExpr φ⟩

/-! ## A nonempty output gives a finite model -/

theorem finSat_of_mem (φ : RawFormula) (lam D : ℕ → Set Tuple) (hD : IsDatabase (schema φ) D)
    (t : Tuple) (ht : t ∈ eval lam D (formExpr φ)) : FinSat φ := by
  let S : Set ℕ := {n | [n] ∈ D 0}
  have hD0' := hD 0 (by simp [schema])
  have hSfin : S.Finite := hD0'.1.preimage (fun _ _ _ _ h => by simpa using h)
  have hD0 : ∀ t, t ∈ D 0 ↔ ∃ m : S, t = [m.val] := by
    intro t
    constructor
    · intro h
      have hl : t.length = 1 := by simpa [schema] using hD0'.2 t h
      match t, hl with
      | [n], _ => exact ⟨⟨n, h⟩, rfl⟩
    · rintro ⟨m, rfl⟩
      exact m.2
  have hDA : ∀ j (h : j < φ.atoms.length), ∀ t ∈ D (j + 1), t.length = φ.atoms[j].2 := by
    intro j hj t ht
    have := (hD (j + 1) (by simp [schema, hj])).2 t ht
    simpa [schema] using this
  simp only [formExpr, inter, eval, Set.mem_ofPred_eq, Set.mem_sdiff,
    mem_domPow Subtype.val lam D hD0, hD0] at ht
  obtain ⟨_, ⟨⟨a, ha, rfl⟩, h2⟩, _, ⟨m, rfl⟩, rfl⟩ := ht
  have hmem : a.map Subtype.val ∈ eval lam D (trans φ.atoms φ.varBound φ) := by
    by_contra hc
    exact h2 ⟨⟨a, ha, rfl⟩, hc⟩
  rw [mem_trans Subtype.val lam D φ.atoms hD0 Subtype.val_injective hDA φ.varBound φ le_rfl
    (fun _ h => h) a ha m] at hmem
  have : Finite S := hSfin.to_subtype
  exact ⟨S, inferInstance, ⟨m⟩, _, _, hmem⟩

/-! ## A finite model gives an infinite output -/

/-- The database built from a finite structure. -/
def modelDb {M : Type} (ι : M → ℕ) (A : List (ℕ × ℕ)) (I : ℕ → List M → Prop) :
    ℕ → Set Tuple
  | 0 => {t | ∃ m, t = [ι m]}
  | j + 1 => {t | ∃ l : List M, l.length = (A.getD j (0, 0)).2 ∧ I (A.getD j (0, 0)).1 l ∧
      t = l.map ι}

/-- The interpretation of the external predicate: all unary tuples. -/
def allUnary : ℕ → Set Tuple := fun _ => {t | t.length = 1}

theorem isInterpretation_allUnary : IsInterpretation accSchema allUnary := by
  intro L hL
  simp only [accSchema, List.length_cons, List.length_nil, zero_add, Nat.lt_one_iff] at hL
  subst hL
  refine ⟨fun t ht => ht, by simp [accSchema], ?_⟩
  refine ⟨fun α _ => ?_, fun _ => [[]], Computable.const _, fun α hα => ?_⟩
  · apply (Set.finite_singleton ([] : Tuple)).subset
    rintro β ⟨γ, _, _, rfl⟩
    simp [restrict, accSchema, trivialPattern]
  · simp only [accSchema, trivialPattern, List.getElem_cons_zero] at hα ⊢
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hα
    ext β
    simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq, access]
    constructor
    · rintro rfl
      refine ⟨α, hα, ?_, by simp [restrict]⟩
      match α, hα with
      | [n], _ => simp [restrict]
    · rintro ⟨γ, _, _, rfl⟩
      simp [restrict]

theorem not_finite_of_finSat (φ : RawFormula) (h : FinSat φ) :
    ∃ lam D, IsInterpretation accSchema lam ∧ IsDatabase (schema φ) D ∧
      ¬ (eval lam D (safetyExpr φ)).Finite := by
  obtain ⟨M, hfin, ⟨d⟩, I, v, hv⟩ := h
  let e := Finite.equivFin M
  let ι : M → ℕ := fun m => (e m : ℕ)
  have hι : Function.Injective ι := fun a b hab => e.injective (Fin.ext hab)
  let A := φ.atoms
  let D := modelDb ι A I
  have hD0 : ∀ t, t ∈ D 0 ↔ ∃ m, t = [ι m] := fun t => Iff.rfl
  have hDA : ∀ j (h : j < A.length), ∀ t ∈ D (j + 1), t.length = A[j].2 := by
    rintro j hj _ ⟨l, hl, _, rfl⟩
    simp [hl, List.getD_eq_getElem?_getD, hj]
  have hDb : IsDatabase (schema φ) D := by
    intro R hR
    cases R with
    | zero =>
      refine ⟨(Set.finite_range fun m => [ι m]).subset ?_, ?_⟩
      · rintro _ ⟨m, rfl⟩; exact ⟨m, rfl⟩
      · rintro _ ⟨m, rfl⟩; simp [schema]
    | succ j =>
      have hj : j < A.length := by simpa [schema, A] using hR
      refine ⟨((List.finite_length_eq M (A.getD j (0, 0)).2).image (List.map ι)).subset ?_, ?_⟩
      · rintro _ ⟨l, hl, _, rfl⟩; exact ⟨l, hl, rfl⟩
      · intro t ht
        rw [hDA j hj t ht]
        simp [schema, A]
  have hI : ∀ r (l : List M), (r, l.length) ∈ φ.atoms → (interp ι D A r l ↔ I r l) := by
    intro r l hrl
    have hj := List.idxOf_lt_length_iff.2 hrl
    have hA : A.getD (A.idxOf (r, l.length)) (0, 0) = (r, l.length) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
        List.getElem_idxOf hj]
    simp only [interp, relIdx, D, modelDb, Set.mem_ofPred_eq, hA]
    constructor
    · rintro ⟨l', _, hI', he⟩
      rwa [(List.map_inj_right hι).1 he]
    · intro hI'
      exact ⟨l, rfl, hI', rfl⟩
  let V := φ.varBound
  let a : List M := (List.range V).map v
  have ha : a.length = V := by simp [a]
  have hreal : φ.Realize (interp ι D A) (fun i => a.getD i d) := by
    rw [realize_congr_rel φ _ (fun r l h => hI r l h)]
    rw [realize_congr_var φ (w := v) (fun i hi => by
      simp [a, V, List.getD_eq_getElem?_getD, hi])]
    exact hv
  have hmem := (mem_trans ι allUnary D A hD0 hι hDA V φ le_rfl (fun _ h => h) a ha d).2 hreal
  have hF : a.map ι ++ [ι d] ∈ eval allUnary D (formExpr φ) := by
    simp only [formExpr, inter, eval, Set.mem_ofPred_eq, Set.mem_sdiff,
      mem_domPow ι allUnary D hD0]
    exact ⟨_, ⟨⟨a, ha, rfl⟩, fun h => h.2 hmem⟩, _, ⟨d, rfl⟩, rfl⟩
  refine ⟨allUnary, D, isInterpretation_allUnary, hDb, ?_⟩
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => [n] ++ (a.map ι ++ [ι d]))
    (fun x y hxy => by simpa using hxy) (fun n => ?_)
  exact ⟨[n], rfl, _, hF, rfl⟩

/-! ## Safety of the instance -/

theorem isSafe_inst_iff (φ : RawFormula) : IsSafe (inst φ) ↔ ¬ FinSat φ := by
  constructor
  · intro hs hf
    obtain ⟨lam, D, hl, hD, hinf⟩ := not_finite_of_finSat φ hf
    exact hinf (hs lam D hl hD)
  · intro hf lam D _ hD
    apply Set.finite_empty.subset
    rintro _ ⟨_, _, t, ht, rfl⟩
    exact hf (finSat_of_mem φ lam D hD t ht)

end Proof
