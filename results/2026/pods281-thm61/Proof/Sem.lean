import Proof.Interp

/-!
# The interpreted structure: its relations, read semantically

For a fixed part `q` (with `Spec.L q = Spec.lang (|head| + 1) w`), the interpretation
`interpQ q prov` and the characterization of each relation of its output in terms of tags and
coordinates.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

/-- The interpretation, typed for the vocabulary of `q`. -/
noncomputable def interpQ (q : Problem.Param) (prov : Bool) :
    RelFOInterpretation Lin (Spec.L q) Tg 3 :=
  interp q.query.head.length (Spec.IsWeighted q) prov

section Dom

variable {A : Type} [Language.tripleSys.Structure A] [LinearOrder A]

/-- All coordinates are minima. -/
def AllBot (v : Fin 3 → A) : Prop := ∀ j, IsBot (v j)

/-- The diagonal tuple of an element satisfying `P`. -/
def Diag (P : A → Prop) (v : Fin 3 → A) : Prop := P (v 0) ∧ v 1 = v 0 ∧ v 2 = v 0

def FP : FC → A → Prop
  | .x1 => TSXEl
  | .x2 => TSXEl
  | .x3 => TSXEl
  | .y => TSYEl
  | .z => TSZEl

def VP : VC → A → Prop
  | .x => TSXEl
  | .y1 => TSYEl
  | .y2 => TSYEl
  | .z1 => TSZEl
  | .z2 => TSZEl

/-- The domain of each tag, semantically. -/
def Dom : Tg → (Fin 3 → A) → Prop
  | .fill f d => fun v => if d then AllBot v else Diag (FP f) v
  | .mark => AllBot
  | .idp c d => fun v => if d then AllBot v else Diag (VP c) v
  | .tupT d => fun v => if d then AllBot v else GoodTrip (v 0, v 1, v 2)
  | .entT _ d => fun v => if d then AllBot v else GoodTrip (v 0, v 1, v 2)
  | .tupU c d => fun v => if d then AllBot v else Diag (VP c) v
  | .entU c d => fun v => if d then AllBot v else Diag (VP c) v

theorem realize_allMinF {v : Fin 3 → A} : allMinF.Realize v ↔ AllBot v := by
  simp only [allMinF, Formula.realize_inf, realize_minF, AllBot]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩ j
    fin_cases j <;> assumption
  · intro h
    exact ⟨⟨h 0, h 1⟩, h 2⟩

theorem realize_fclsF {f : FC} {v : Fin 3 → A} : (fclsF f).Realize v ↔ FP f (v 0) := by
  cases f <;> simp [fclsF, FP]

theorem realize_vclsF {c : VC} {v : Fin 3 → A} : (vclsF c).Realize v ↔ VP c (v 0) := by
  cases c <;> simp [vclsF, VP]

theorem realize_tripDomF {v : Fin 3 → A} : tripDomF.Realize v ↔ GoodTrip (v 0, v 1, v 2) := by
  simp only [tripDomF, Formula.realize_inf, realize_tripF, realize_xF, realize_yF, realize_zF,
    GoodTrip, and_assoc]

theorem realize_domF {t : Tg} {v : Fin 3 → A} : (domF t).Realize v ↔ Dom t v := by
  cases t with
  | fill f d =>
    cases d <;> simp [domF, Dom, realize_allMinF, diagF, realize_fclsF, Diag, and_assoc]
  | mark => simp [domF, Dom, realize_allMinF]
  | idp c d =>
    cases d <;> simp [domF, Dom, realize_allMinF, diagF, realize_vclsF, Diag, and_assoc]
  | tupT d => cases d <;> simp [domF, Dom, realize_allMinF, realize_tripDomF]
  | entT c d => cases d <;> simp [domF, Dom, realize_allMinF, realize_tripDomF]
  | tupU c d =>
    cases d <;> simp [domF, Dom, realize_allMinF, diagF, realize_vclsF, Diag, and_assoc]
  | entU c d =>
    cases d <;> simp [domF, Dom, realize_allMinF, diagF, realize_vclsF, Diag, and_assoc]

end Dom

section Rel

variable {A : Type} [Language.tripleSys.Structure A] [LinearOrder A]
variable (q : Problem.Param) (prov : Bool)

/-- The output universe. -/
abbrev BB (A : Type) [Language.tripleSys.Structure A] [LinearOrder A] : Type :=
  (interpQ q prov).MapRel A

variable {q prov}

/-- The tag of an element. -/
abbrev tg (x : BB q prov A) : Tg := x.1.1

/-- The coordinates of an element. -/
abbrev co (x : BB q prov A) : Fin 3 → A := x.1.2

theorem dom (x : BB q prov A) : Dom (tg x) (co x) := realize_domF.mp x.2

theorem BB.ext {x y : BB q prov A} (h1 : tg x = tg y) (h2 : co x = co y) : x = y :=
  Subtype.ext (Prod.ext h1 h2)

theorem le_iff' (x y : BB q prov A) : Spec.Le q x y ↔ tagTupleLe x.1 y.1 :=
  realize_lexLeF (L := Language.tripleSys)

theorem le_iff (x y : BB q prov A) :
    Spec.Le q x y ↔ lexEmbed x.1 ≤ lexEmbed y.1 :=
  (le_iff' x y).trans (tagTupleLe_iff_le _ _)

theorem pos_iff (x : BB q prov A) : Spec.Pos q x ↔ (tg x).isPos = true := by
  change (if (tg x).isPos then ⊤ else ⊥ : Lin.Formula _).Realize _ ↔ _
  split <;> simp_all

theorem tup_iff (x : BB q prov A) : Spec.Tup q x ↔ (tg x).isTup = true := by
  change (if (tg x).isTup then ⊤ else ⊥ : Lin.Formula _).Realize _ ↔ _
  split <;> simp_all

theorem ent_iff (x : BB q prov A) : Spec.Ent q x ↔ (tg x).isEnt = true := by
  change (if (tg x).isEnt then ⊤ else ⊥ : Lin.Formula _).Realize _ ↔ _
  split <;> simp_all

theorem ofRel_iff (e t : BB q prov A) :
    Spec.OfRel q (BB q prov A) e t ↔ (tg e).isEnt = true ∧ tg t = (tg e).tupOf ∧ co e = co t := by
  change (if (tg e).isEnt ∧ tg t = (tg e).tupOf then eqAllF else ⊥ : Lin.Formula _).Realize
    (fun p => (![e, t] p.1).1.2 p.2) ↔ _
  have hco : co e = co t ↔ co e 0 = co t 0 ∧ co e 1 = co t 1 ∧ co e 2 = co t 2 := by
    constructor
    · rintro h; simp [h]
    · rintro ⟨h0, h1, h2⟩; funext j; fin_cases j <;> assumption
  split
  · next h =>
    simp only [eqAllF, Formula.realize_inf, realize_eqF, h, true_and, hco]
    simp [and_assoc]
  · next h =>
    simp only [Formula.realize_bot, false_iff]
    rintro ⟨h1, h2, -⟩
    exact h ⟨h1, h2⟩

theorem entryOf_iff (t e : BB q prov A) :
    Spec.EntryOf q t e ↔ (tg e).isEnt = true ∧ tg t = (tg e).tupOf ∧ co e = co t := by
  unfold Spec.EntryOf
  rw [ent_iff]
  change _ ∧ Spec.OfRel q (BB q prov A) e t ↔ _
  rw [ofRel_iff]
  constructor
  · rintro ⟨-, h⟩; exact h
  · intro h; exact ⟨h.1, h⟩

theorem bit_iff (x p : BB q prov A) :
    Spec.Bit q x p ↔ ((tg x).isEnt = true ∧ tg p = .mark) ∨
      ((tg x).isEnt = true ∧ tg p = (tg x).idpOf ∧ co x (tg x).eci = co p 0) ∨
      ((tg x).isTupU = true ∧ tg p = .fill .x1 true) := by
  change (bitF (tg x) (tg p)).Realize (fun r => (![x, p] r.1).1.2 r.2) ↔ _
  simp only [bitF, Formula.realize_sup, or_assoc]
  refine or_congr ?_ (or_congr ?_ ?_)
  · split <;> simp_all
  · split
    · next h => simp [h]
    · next h =>
      simp only [Formula.realize_bot, false_iff]
      rintro ⟨h1, h2, -⟩
      exact h ⟨h1, h2⟩
  · split <;> simp_all

/-- The marked tuples of arity `r`: the first is a position satisfying `P`, the others are
the marker. -/
theorem marked_iff {r : ℕ} (P : Tg → Prop) [DecidablePred P] (R : (Spec.L q).Relations (r + 1))
    (hR : ∀ xs : Fin (r + 1) → BB q prov A, RelMap R xs ↔
      (if P (tg (xs 0)) ∧ ∀ i, i ≠ 0 → tg (xs i) = .mark then (⊤ : Lin.Formula (Fin (r + 1) × Fin 3))
        else ⊥).Realize fun p => (xs p.1).1.2 p.2)
    (xs : Fin (r + 1) → BB q prov A) :
    RelMap R xs ↔ P (tg (xs 0)) ∧ ∀ i, i ≠ 0 → tg (xs i) = .mark := by
  rw [hR]
  split <;> simp_all

end Rel

end Proof
