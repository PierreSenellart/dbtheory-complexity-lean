import Proof.Read

/-!
# The yes-instances, read on the structure

`SY.SYes A` restates `Core.isYes_iff` with the elements of a well-formed structure in
place of the numbers of an instance: well-formedness of the input (`SWF`), membership of
the candidate in the language (`SLang`), fitting (`SFits`), `q ⊆ q'` (`SCont`), and a
homomorphism from the product `e_q × Π E⁺` into the candidate (`SProd`).

Product elements and product facts are relations on the structure: a product element is
`R` with `R e n` for each example `e` (its component there) and `R n n` for its component
`n` in `e_q`; a product fact is `F` with `F e f` for a fact `f` of each example `e` and
`F a a` for an atom `a` of `q`.
-/

namespace SY

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

variable {A : Type} [L.Structure A]

/-- `a` has an argument at position `i`. -/
def HasArg (a i : A) : Prop := ∃ n, Arg a i n

/-- Same relation symbol. -/
def SameRel (a b : A) : Prop := ∀ n, Rel a n ↔ Rel b n

/-- Same arity. -/
def SameAr (a b : A) : Prop := ∀ i, HasArg a i ↔ HasArg b i

/-- `g` maps the atom `c` onto the atom `f`. -/
def MapsTo (g : A → A) (c f : A) : Prop :=
  SameRel c f ∧ SameAr c f ∧ ∀ i n, Arg c i n → Arg f i (g n)

/-- The input conditions of `Problem.WellFormed`. -/
def SWF : Prop :=
  (∀ i n : A, QHead i n → ∃ a j, QAtom a ∧ Arg a j n) ∧
  (∀ i n : A, CHead i n → ∃ a j, CAtom a ∧ Arg a j n) ∧
  (∀ i : A, (∃ n, CHead i n) ↔ (∃ n, QHead i n)) ∧
  (∀ e : A, Ex e → ∀ i, (∃ n, Tup e i n) ↔ (∃ n, QHead i n)) ∧
  (∀ a b : A, Read.Atm a → Read.Atm b → SameRel a b → SameAr a b)

/-- Every atom of the candidate uses a relation symbol of `(q, E)`, with its arity. -/
def SLang : Prop :=
  ∀ c : A, CAtom c → ∃ b, (QAtom b ∨ Fct b) ∧ SameRel b c ∧ SameAr b c

/-- The candidate fits every example. -/
def SFits : Prop :=
  ∀ e : A, Ex e → ∃ g : A → A,
    (∀ c, CAtom c → ∃ f, FactOf f e ∧ MapsTo g c f) ∧ ∀ i n, CHead i n → Tup e i (g n)

/-- The candidate fits `e_q`, i.e., `q ⊆ q'`. -/
def SCont : Prop :=
  ∃ g : A → A,
    (∀ c : A, CAtom c → ∃ a, QAtom a ∧ MapsTo g c a) ∧ ∀ i n : A, CHead i n → QHead i (g n)

/-- `F` is a product fact. -/
def IsPF (F : A → A → Prop) : Prop :=
  (∀ k f, F k f → (Ex k ∧ FactOf f k) ∨ (QAtom k ∧ k = f)) ∧
  (∀ e, Ex e → ∃ f, F e f) ∧ (∀ k f f', F k f → F k f' → f = f') ∧
  (∃ a, QAtom a ∧ F a a) ∧ (∀ a a', QAtom a → QAtom a' → F a a → F a' a' → a = a') ∧
  (∀ k f k' f', F k f → F k' f' → SameRel f f')

/-- The product element at position `i` of the product fact `F`. -/
def argvec (F : A → A → Prop) (i : A) : A → A → Prop := fun k n =>
  (Ex k ∧ ∃ f, F k f ∧ Arg f i n) ∨ (Num k ∧ k = n ∧ ∃ a, QAtom a ∧ F a a ∧ Arg a i n)

/-- The product element at position `i` of the product tuple. -/
def headvec (i : A) : A → A → Prop := fun k n =>
  (Ex k ∧ Tup k i n) ∨ (Num k ∧ k = n ∧ QHead i n)

/-- A homomorphism from the product into the candidate. -/
def SProd : Prop :=
  ∃ h : (A → A → Prop) → A,
    (∀ F, IsPF F → ∃ c, CAtom c ∧ (∀ a, QAtom a → F a a → SameRel a c ∧ SameAr a c) ∧
      ∀ i, (∃ a n, QAtom a ∧ F a a ∧ Arg a i n) → Arg c i (h (argvec F i))) ∧
    ∀ i, (∃ n, QHead i n) → CHead i (h (headvec i))

/-- The yes-instances, read on the structure. -/
def SYes : Prop :=
  SWF (A := A) ∧ SLang (A := A) ∧ SFits (A := A) ∧ SCont (A := A) ∧ SProd (A := A)

end SY
