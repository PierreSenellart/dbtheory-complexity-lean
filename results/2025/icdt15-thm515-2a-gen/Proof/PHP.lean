import DescriptiveComplexity.Interpretation
import DescriptiveComplexity.Vocabulary

/-!
# An intermediate problem: homomorphisms from a product of two-element structures

An instance has coordinates, unary and binary relation symbols, and for each
symbol and coordinate a relation on `{0, 1}` (a factor); it also has a target
structure `B`, given by its values and its facts. The question is whether the
direct product of the factors maps homomorphically to `B`.

A cell of the product is a map from the coordinates to `Bool`; we take maps on
the whole universe and only read them on the coordinates.
-/

namespace FirstOrder.Language

/-- The vocabulary of product-homomorphism instances. -/
fo_language php with pb where
  /-- `crd c`: `c` is a coordinate. -/
  crd : 1
  /-- `s1 r`: `r` is a unary symbol. -/
  s1 : 1
  /-- `s2 r`: `r` is a binary symbol. -/
  s2 : 1
  /-- `bv v`: `v` is a value of the target. -/
  bv : 1
  /-- `u0 r c`: in the factor `c`, `r(0)` holds. -/
  u0 : 2
  /-- `u1 r c`: in the factor `c`, `r(1)` holds. -/
  u1 : 2
  /-- `b00 r c`: in the factor `c`, `r(0, 0)` holds. -/
  b00 : 2
  /-- `b01 r c`: in the factor `c`, `r(0, 1)` holds. -/
  b01 : 2
  /-- `b10 r c`: in the factor `c`, `r(1, 0)` holds. -/
  b10 : 2
  /-- `b11 r c`: in the factor `c`, `r(1, 1)` holds. -/
  b11 : 2
  /-- `f1 r v`: the target has the fact `r(v)`. -/
  f1 : 2
  /-- `f2 r v w`: the target has the fact `r(v, w)`. -/
  f2 : 3

end FirstOrder.Language

namespace Gen

open FirstOrder Language Structure DescriptiveComplexity

section Sem

variable {A : Type} [Language.php.Structure A]

def PCrd (c : A) : Prop := RelMap pbCrd ![c]
/-- A unary symbol (and not a binary one). -/
def PSym1 (r : A) : Prop := RelMap pbS1 ![r] ∧ ¬ RelMap pbS2 ![r]
def PSym2 (r : A) : Prop := RelMap pbS2 ![r]
def PBV (v : A) : Prop := RelMap pbBv ![v]
/-- The unary factor relation. -/
def PU (r c : A) (b : Bool) : Prop :=
  match b with
  | false => RelMap pbU0 ![r, c]
  | true => RelMap pbU1 ![r, c]
/-- The binary factor relation. -/
def PB2 (r c : A) (b b' : Bool) : Prop :=
  match b, b' with
  | false, false => RelMap pbB00 ![r, c]
  | false, true => RelMap pbB01 ![r, c]
  | true, false => RelMap pbB10 ![r, c]
  | true, true => RelMap pbB11 ![r, c]
/-- A unary fact of the target. -/
def PF1 (r v : A) : Prop := PSym1 r ∧ PBV v ∧ RelMap pbF1 ![r, v]
/-- A binary fact of the target. -/
def PF2 (r v w : A) : Prop := PSym2 r ∧ PBV v ∧ PBV w ∧ RelMap pbF2 ![r, v, w]

/-- `h` is a homomorphism from the product of the factors to the target. -/
def PHom (h : (A → Bool) → A) : Prop :=
  (∀ r, PSym1 r → ∀ s : A → Bool, (∀ c, PCrd c → PU r c (s c)) → PF1 r (h s)) ∧
    (∀ r, PSym2 r → ∀ s s' : A → Bool, (∀ c, PCrd c → PB2 r c (s c) (s' c)) →
      PF2 r (h s) (h s'))

end Sem

section Transport

variable {A B : Type} [Language.php.Structure A] [Language.php.Structure B] (e : A ≃[Language.php] B)

theorem relMap_equiv₃' {L : Language} {A B : Type} [L.Structure A] [L.Structure B]
    (e : A ≃[L] B) (r : L.Relations 3) (a b c : A) :
    RelMap r ![a, b, c] ↔ RelMap r ![e a, e b, e c] := by
  have h := StrongHomClass.map_rel e r ![a, b, c]
  have hv : e ∘ ![a, b, c] = ![e a, e b, e c] := by
    funext j
    fin_cases j <;> simp
  rw [hv] at h
  exact h.symm

include e

theorem pCrd_map (c : A) : PCrd c ↔ PCrd (e c) := relMap_equiv₁ e _ c
theorem pSym1_map (r : A) : PSym1 r ↔ PSym1 (e r) :=
  and_congr (relMap_equiv₁ e _ r) (not_congr (relMap_equiv₁ e _ r))
theorem pSym2_map (r : A) : PSym2 r ↔ PSym2 (e r) := relMap_equiv₁ e _ r
theorem pBV_map (v : A) : PBV v ↔ PBV (e v) := relMap_equiv₁ e _ v
theorem pU_map (r c : A) (b : Bool) : PU r c b ↔ PU (e r) (e c) b := by
  cases b <;> exact relMap_equiv₂ e _ r c
theorem pB2_map (r c : A) (b b' : Bool) : PB2 r c b b' ↔ PB2 (e r) (e c) b b' := by
  cases b <;> cases b' <;> exact relMap_equiv₂ e _ r c
theorem pF1_map (r v : A) : PF1 r v ↔ PF1 (e r) (e v) :=
  and_congr (pSym1_map e r) (and_congr (pBV_map e v) (relMap_equiv₂ e _ r v))
theorem pF2_map (r v w : A) : PF2 r v w ↔ PF2 (e r) (e v) (e w) :=
  and_congr (pSym2_map e r) (and_congr (pBV_map e v) (and_congr (pBV_map e w)
    (relMap_equiv₃' e _ r v w)))

theorem pHom_map {h : (A → Bool) → A} (hh : PHom h) :
    PHom (fun s : B → Bool => e (h (s ∘ e))) := by
  obtain ⟨h1, h2⟩ := hh
  refine ⟨fun r hr s hs => ?_, fun r hr s s' hs => ?_⟩
  · obtain ⟨r, rfl⟩ := e.surjective r
    rw [← pF1_map]
    refine h1 r ((pSym1_map e r).mpr hr) _ fun c hc => ?_
    rw [pU_map e]
    exact hs (e c) ((pCrd_map e c).mp hc)
  · obtain ⟨r, rfl⟩ := e.surjective r
    rw [← pF2_map]
    refine h2 r ((pSym2_map e r).mpr hr) _ _ fun c hc => ?_
    rw [pB2_map e]
    exact hs (e c) ((pCrd_map e c).mp hc)

end Transport

/-- **The product-homomorphism problem.** -/
def PHP : DecisionProblem Language.php where
  Holds := fun A _ => ∃ h : (A → Bool) → A, PHom h
  iso_invariant := fun e => ⟨fun ⟨h, hh⟩ => ⟨_, pHom_map e hh⟩,
    fun ⟨h, hh⟩ => ⟨_, pHom_map e.symm hh⟩⟩

end Gen
