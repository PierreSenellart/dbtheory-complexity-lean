import Proof.Kinds
import Proof.FinLemmas
import DescriptiveComplexity.Problems.Sat.Hardness
import DescriptiveComplexity.OccurrenceFormulas
import DescriptiveComplexity.Padding
import DescriptiveComplexity.Relativized

/-!
# The first-order interpretation

From a CNF formula (a `Language.sat`-structure with a linear order), we define the
encoding, in the vocabulary of `Spec`, of the database of `Proof.Gadget`:

* tags `cnt i` (one element each, a counter: the `i`-th element of the order, used for
  relation symbols and tuple positions, and as a dummy fact with annotation `0`);
* tags `fct h k`: the facts of the `h`-th atom, one element for each projection, on the
  components the atom uses, of an embedding triple;
* tags `val k`: one element for each partial triple, whose position in the order is
  the bit encoding the value.
-/

namespace Proof

open Problem Classical FirstOrder Language Structure DescriptiveComplexity.SatOcc

/-! ### The fixed part -/

section Fixed

variable (P : Param)

theorem exists_cyc : ∃ F G : Fin P.q.length, Cyc P.keys P.q F G := by
  obtain ⟨F, G, h1, h2, h3⟩ := exists_strong_two_cycle P.strongCycle
  exact ⟨F, G, ⟨P.selfJoinFree, h1, h2, h3⟩⟩

/-- The atom `F` of the strong cycle. -/
noncomputable def cF : Fin P.q.length := (exists_cyc P).choose

/-- The atom `G` of the strong cycle. -/
noncomputable def cG : Fin P.q.length := (exists_cyc P).choose_spec.choose

theorem cyc : Cyc P.keys P.q (cF P) (cG P) := (exists_cyc P).choose_spec.choose_spec

/-- The pattern of a variable. -/
noncomputable def pat (u : ℕ) : Pat :=
  (decide (¬ Plus P.keys P.q (cG P) u), decide (¬ Plus P.keys P.q (cF P) u),
    decide (¬ Star P.keys P.q (cF P) u))

/-- The pattern of an atom. -/
noncomputable def shp (h : Fin P.q.length) : Pat :=
  (decide (∃ u ∈ P.q[h].args, (pat P u).1), decide (∃ u ∈ P.q[h].args, (pat P u).2.1),
    decide (∃ u ∈ P.q[h].args, (pat P u).2.2))

theorem pat_le_shp {h : Fin P.q.length} {u : ℕ} (hu : u ∈ P.q[h].args) :
    PatLe (pat P u) (shp P h) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro hp <;> simp only [shp, decide_eq_true_eq] <;> exact ⟨u, hu, hp⟩

theorem theta_eq {A : Type} (τ : Trip A) (u : ℕ) :
    theta P.keys P.q (cF P) (cG P) τ u = projV (pat P u) (full τ) := by
  simp [theta, projV, pat, full]

/-- The number of counters. -/
noncomputable def NC : ℕ :=
  Spec.bound P + (P.q.map fun a => a.args.length).sum + ⌈P.ε⌉₊ + 1

/-- The tags. -/
abbrev TagP := Tag (NC P) P.q.length

theorem rel_lt_NC (h : Fin P.q.length) : P.q[h].rel < NC P := by
  have := Spec.rel_le_maxRel (List.getElem_mem (l := P.q) h.isLt)
  simp only [Fin.getElem_fin]
  unfold NC Spec.bound
  omega

theorem rel_lt_bound (h : Fin P.q.length) : P.q[h].rel < Spec.bound P := by
  have := Spec.rel_le_maxRel (List.getElem_mem (l := P.q) h.isLt)
  simp only [Fin.getElem_fin]
  unfold Spec.bound
  omega

theorem ar_le_NC (h : Fin P.q.length) : P.q[h].args.length < NC P := by
  have : P.q[h].args.length ≤ (P.q.map fun a => a.args.length).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem _))
  unfold NC
  omega

theorem eps_lt_NC : P.ε < NC P := by
  have h1 := Nat.le_ceil P.ε
  have : ((⌈P.ε⌉₊ : ℕ) : ℝ) + 1 ≤ NC P := by
    unfold NC
    exact_mod_cast (by omega)
  linarith

/-- The relation symbol of the fact of a tag. -/
noncomputable def relOf : TagP P → ℕ
  | .cnt _ => P.q[cF P].rel
  | .fct h _ => P.q[h].rel
  | .val _ => 0

/-- The arity of the fact of a tag. -/
noncomputable def arOf : TagP P → ℕ
  | .cnt _ => P.q[cF P].args.length
  | .fct h _ => P.q[h].args.length
  | .val _ => 0

/-- Fact tags. -/
def IsFactTag : TagP P → Prop
  | .val _ => False
  | _ => True

/-- Tags of real facts. -/
def IsFctTag : TagP P → Prop
  | .fct _ _ => True
  | _ => False

end Fixed

/-! ### Formula builders -/

section Builders

variable {β : Type}

/-- Lexicographic comparison of three coordinates. -/
def lex3F (x y : Fin 3 → β) : satOrd.Formula β :=
  ltF (x 0) (y 0) ⊔ (eqF (x 0) (y 0) ⊓ (ltF (x 1) (y 1) ⊔ (eqF (x 1) (y 1) ⊓ leF (x 2) (y 2))))

/-- Absent components are at the bottom. -/
noncomputable def canonKF (k : Kind) (x : Fin 3 → β) : satOrd.Formula β :=
  (if k.1 = .none then DescriptiveComplexity.botF (x 0) else ⊤) ⊓
  ((if k.2.1 = .none then DescriptiveComplexity.botF (x 1) else ⊤) ⊓
  (if k.2.2 = .none then DescriptiveComplexity.botF (x 2) else ⊤))

/-- The literal `(b, sL)` occurs in the clause node `(c, kZ)`. -/
def occKF (sL : LK) (kZ : NK) (b c : β) : satOrd.Formula β :=
  match kZ, sL with
  | .cl, .pos => clF c ⊓ posF c b
  | .cl, .neg => clF c ⊓ negF c b
  | .taut, .pos => eqF c b
  | .taut, .neg => eqF c b
  | _, _ => ⊥

/-- The node `(a, kX)` is the clause node `(c, kZ)` or the variable `b`. -/
def xcondKF (kX kZ : NK) (a b c : β) : satOrd.Formula β :=
  (if kX = kZ ∧ kX ≠ .none then eqF a c else ⊥) ⊔ (if kX = .var then eqF a b else ⊥)

/-- The triple of kind `K` and coordinates `y` is an embedding. -/
def embKF (K : Kind) (y : Fin 3 → β) : satOrd.Formula β :=
  occKF K.2.1 K.2.2 (y 1) (y 2) ⊓ xcondKF K.1 K.2.2 (y 0) (y 1) (y 2)

/-- On the components of `S`, the kinds `k` and `K` agree, and the coordinates. -/
def agreeKF (S : Pat) (k K : Kind) (x y : Fin 3 → β) : satOrd.Formula β :=
  (if S.1 then (if k.1 = K.1 then eqF (x 0) (y 0) else ⊥) else ⊤) ⊓
  ((if S.2.1 then (if k.2.1 = K.2.1 then eqF (x 1) (y 1) else ⊥) else ⊤) ⊓
  (if S.2.2 then (if k.2.2 = K.2.2 then eqF (x 2) (y 2) else ⊥) else ⊤))

/-- Some embedding projects, on `S`, to the partial triple of kind `k` at `x`. -/
noncomputable def projExF (S : Pat) (k : Kind) (x : Fin 3 → β) : satOrd.Formula β :=
  Formula.iSup fun K : Kind =>
    Formula.iExs (Fin 3) (embKF K (fun c => Sum.inr c) ⊓
      agreeKF S k K (fun c => Sum.inl (x c)) (fun c => Sum.inr c))

/-- No clause is empty. -/
noncomputable def noEmptyF : satOrd.Formula β :=
  Formula.iAlls (Fin 1) ((clF (Sum.inr 0)).imp
    (Formula.iExs (Fin 1) (posF (Sum.inl (Sum.inr 0)) (Sum.inr 0) ⊔
      negF (Sum.inl (Sum.inr 0)) (Sum.inr 0))))

/-- The coordinates of the value element `2` agree with those of the fact `0` on `S`. -/
def agreeCF (S : Pat) : satOrd.Formula (Fin 3 × Fin 3) :=
  (if S.1 then eqF (2, 0) (0, 0) else ⊤) ⊓
  ((if S.2.1 then eqF (2, 1) (0, 1) else ⊤) ⊓ (if S.2.2 then eqF (2, 2) (0, 2) else ⊤))

end Builders

/-! ### The interpretation -/

section Interp

variable (P : Param)

/-- The order. -/
noncomputable def leTF (t t' : TagP P) : satOrd.Formula (Fin 2 × Fin 3) :=
  if tagRank t < tagRank t' then ⊤
  else if tagRank t' < tagRank t then ⊥
  else lex3F (fun c => (0, c)) (fun c => (1, c))

/-- The bits of tuple entries. -/
noncomputable def argBitF : TagP P → TagP P → TagP P → satOrd.Formula (Fin 3 × Fin 3)
  | .cnt j, .cnt n, .cnt j' => if (n : ℕ) < P.q[cF P].args.length ∧ j = j' then ⊤ else ⊥
  | .fct h k, .cnt n, .val k'' =>
    if hn : (n : ℕ) < P.q[h].args.length then
      if k'' = projK (pat P (P.q[h].args[(n : ℕ)])) k then
        agreeCF (pat P (P.q[h].args[(n : ℕ)])) else ⊥
    else ⊥
  | _, _, _ => ⊥

/-- The defining formulas of the relations. -/
noncomputable def relF : ∀ {n : ℕ}, (Spec.L P).Relations n → (Fin n → TagP P) →
    satOrd.Formula (Fin n × Fin 3)
  | _, .le, t => leTF P (t 0) (t 1)
  | _, .fact, t => if IsFactTag P (t 0) then ⊤ else ⊥
  | _, .rel, t => if ∃ i, t 1 = .cnt i ∧ (i : ℕ) < relOf P (t 0) then ⊤ else ⊥
  | _, .arg, t => if ∃ i, t 1 = .cnt i ∧ (i : ℕ) < arOf P (t 0) then ⊤ else ⊥
  | _, .argBit, t => argBitF P (t 0) (t 1) (t 2)
  | _, .annBit, t => if IsFctTag P (t 0) then ⊤ else ⊥

/-- The domain formulas. -/
noncomputable def domF : TagP P → satOrd.Formula (Fin 3)
  | .cnt _ => DescriptiveComplexity.botF 0 ⊓
      (DescriptiveComplexity.botF 1 ⊓ DescriptiveComplexity.botF 2)
  | .fct h k => if patK k = shp P h then
      canonKF k id ⊓ (projExF (shp P h) k id ⊓ noEmptyF) else ⊥
  | .val k => canonKF k id

/-- The interpretation. -/
noncomputable def interp : DescriptiveComplexity.RelFOInterpretation satOrd (Spec.L P) (TagP P) 3 :=
  { relFormula := fun R t => relF P R t
    domFormula := domF P }

end Interp

end Proof
