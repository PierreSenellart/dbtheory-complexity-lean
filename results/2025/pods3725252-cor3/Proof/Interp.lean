import Proof.Keys
import DescriptiveComplexity.OccurrenceFormulas

/-!
# The first-order interpretation of the reduction

The interpretation maps an ordered CNF structure `A` to a structure of `Spec.L` with universe
`Tg × (Fin 3 → A)`. The variables of the output instance are the three copies `Fin 3 × A`;
copy `0` holds the variables of the CNF, copies `1` and `2` are fresh. The clauses are the
clauses of `A` (on copy `0`) and, for every `x : A`, the dummy unit clauses `(1, x)` and `(2, x)`.

Elements (tags, with the meaning of the three coordinates `w`):

* `str0`: the string `S₀` (every tuple, copies of the same string);
* `strC k`: the string of a clause: for `k = 0` the clause `w 0` of `A`, for `k ≠ 0` the dummy
  clause `(k, w 0)`;
* `lit k p`: the literal letter `((k, w 1), p)` of the clause string `(k, w 0)`;
* `rpos k cu ck p`: the letter `((ck, w 2), p)` of the copy of `R` in the block of the variable
  `(cu, w 1)` of the clause string `(k, w 0)`;
* `sym c p`: the symbol `((c, w 0), p)` (with `w 1 = w 2 = w 0`); symbols are also the positions
  of `S₀` and the bit positions;
* `thrX`: with `sym c true`, the threshold set; only the tuple of minima counts.
-/

namespace MCSProof

open FirstOrder Language Structure DescriptiveComplexity SatOcc Spec

/-- The tags of the interpretation. -/
inductive Tg
  | str0
  | strC (k : Fin 3)
  | lit (k : Fin 3) (p : Bool)
  | rpos (k cu ck : Fin 3) (p : Bool)
  | sym (c : Fin 3) (p : Bool)
  | thrX
  deriving DecidableEq, Fintype

instance : Nonempty Tg := ⟨Tg.str0⟩

/-! ### Formula builders -/

section Builders

variable {α : Type}

/-- `(c, x) < (c', y)` for the order of variables. -/
def vltF (c c' : Fin 3) (x y : α) : satOrd.Formula α :=
  if c < c' then ⊤ else if c = c' then ltF x y else ⊥

/-- `(c, x) = (c', y)`. -/
def veqF (c c' : Fin 3) (x y : α) : satOrd.Formula α :=
  if c = c' then eqF x y else ⊥

/-- A Lean proposition, as a formula. -/
def propF (P : Prop) [Decidable P] : satOrd.Formula α := if P then ⊤ else ⊥

/-- `x` is the minimum. -/
noncomputable def minF (x : α) : satOrd.Formula α :=
  (leF (Sum.inl x) (Sum.inr ())).iAlls Unit

variable {A : Type} [Language.sat.Structure A] [LinearOrder A] {v : α → A}

@[simp] theorem realize_vltF {c c' : Fin 3} {x y : α} :
    (vltF c c' x y).Realize v ↔ vlt (c, v x) (c', v y) := by
  unfold vltF vlt
  split_ifs with h1 h2 <;> simp_all

@[simp] theorem realize_veqF {c c' : Fin 3} {x y : α} :
    (veqF c c' x y).Realize v ↔ (c, v x) = (c', v y) := by
  unfold veqF
  split_ifs with h <;> simp [h]

@[simp] theorem realize_propF {P : Prop} [Decidable P] :
    (propF P : satOrd.Formula α).Realize v ↔ P := by
  unfold propF
  split_ifs with h <;> simp [h]

@[simp] theorem realize_minF {x : α} : (minF x).Realize v ↔ ∀ b, v x ≤ b := by
  simp only [minF, Formula.realize_iAlls, realize_leF, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h b => h fun _ => b, fun h i => h _⟩

end Builders

/-! ### Keys and letters of the tags -/

/-- A symbolic key: the components of the key of a tag, variables given by a copy and a
coordinate. -/
structure SKey where
  b : Fin 3 × Fin 3
  l : Bool
  i : Fin 3 × Fin 3
  p : Bool

/-- The symbolic key of a tag. -/
def skey : Tg → SKey
  | .sym c p => ⟨(c, 0), false, (0, 0), p⟩
  | .lit k p => ⟨(k, 1), true, (0, 1), p⟩
  | .rpos _ cu ck p => ⟨(cu, 1), false, (ck, 2), p⟩
  | _ => ⟨(0, 0), false, (0, 0), false⟩

/-- The key of a symbolic key, at a tuple. -/
def evalKey {A : Type} (w : Fin 3 → A) (s : SKey) : Key A :=
  ⟨(s.b.1, w s.b.2), s.l, (s.i.1, w s.i.2), s.p⟩

/-- The comparison of two symbolic keys, the first one read on argument `0`, the second on
argument `1`. -/
def kltF (s s' : SKey) : satOrd.Formula (Fin 2 × Fin 3) :=
  vltF s.b.1 s'.b.1 (0, s.b.2) (1, s'.b.2) ⊔
    (veqF s.b.1 s'.b.1 (0, s.b.2) (1, s'.b.2) ⊓
      (propF (s.l = false ∧ s'.l = true) ⊔
        (propF (s.l = s'.l) ⊓
          (vltF s'.i.1 s.i.1 (1, s'.i.2) (0, s.i.2) ⊔
            (veqF s.i.1 s'.i.1 (0, s.i.2) (1, s'.i.2) ⊓ propF (s.p = true ∧ s'.p = false))))))

/-- The string groups: `some none` for `S₀`, `some (some (k, c))` for the clause `(k, c)`. -/
def grp {A : Type} : Tg × (Fin 3 → A) → Option (Option (Fin 3 × A))
  | (.sym _ _, _) => some none
  | (.lit k _, w) => some (some (k, w 0))
  | (.rpos k _ _ _, w) => some (some (k, w 0))
  | _ => none

/-- Same string group, as a formula. -/
def grpF : Tg → Tg → satOrd.Formula (Fin 2 × Fin 3)
  | .sym _ _, .sym _ _ => ⊤
  | .lit k _, .lit k' _ => if k = k' then eqF (0, 0) (1, 0) else ⊥
  | .lit k _, .rpos k' _ _ _ => if k = k' then eqF (0, 0) (1, 0) else ⊥
  | .rpos k _ _ _, .lit k' _ => if k = k' then eqF (0, 0) (1, 0) else ⊥
  | .rpos k _ _ _, .rpos k' _ _ _ => if k = k' then eqF (0, 0) (1, 0) else ⊥
  | _, _ => ⊥

/-- The letter of a tag: copy, coordinate and polarity. -/
def symLetter : Tg → Option (Fin 3 × Fin 3 × Bool)
  | .sym c p => some (c, 0, p)
  | .lit k p => some (k, 1, p)
  | .rpos _ _ ck p => some (ck, 2, p)
  | _ => none

/-- The letter of an element. -/
def letter {A : Type} (x : Tg × (Fin 3 → A)) : Option ((Fin 3 × A) × Bool) :=
  (symLetter x.1).map fun q => ((q.1, x.2 q.2.1), q.2.2)

/-- The symbol element of a letter. -/
def symE {A : Type} (l : (Fin 3 × A) × Bool) : Tg × (Fin 3 → A) := (.sym l.1.1 l.2, fun _ => l.1.2)

/-- The label of a position, as a formula. -/
def labF (t t' : Tg) : satOrd.Formula (Fin 2 × Fin 3) :=
  match t' with
  | .sym c' p' =>
    match symLetter t with
    | some (c, j, p) =>
      if c = c' ∧ p = p' then eqF (1, 0) (0, j) ⊓ eqF (1, 1) (0, j) ⊓ eqF (1, 2) (0, j) else ⊥
    | none => ⊥
  | _ => ⊥

/-- Canonical tuples (all coordinates equal), as a formula. -/
def canonF {n : ℕ} (i : Fin n) : satOrd.Formula (Fin n × Fin 3) :=
  eqF (i, 1) (i, 0) ⊓ eqF (i, 2) (i, 0)

/-- The strings. -/
def strF : Tg → satOrd.Formula (Fin 1 × Fin 3)
  | .str0 => ⊤
  | .strC k => if k = 0 then clF (0, 0) else ⊤
  | _ => ⊥

/-- The symbols (also the bit positions). -/
def symF : Tg → satOrd.Formula (Fin 1 × Fin 3)
  | .sym _ _ => canonF 0
  | _ => ⊥

/-- The positions of the strings. -/
noncomputable def posF : Tg → Tg → satOrd.Formula (Fin 2 × Fin 3)
  | .str0, .sym _ _ => canonF 1
  | .strC k, .lit k' p =>
    if k' = k then
      eqF (1, 0) (0, 0) ⊓
        (if k = 0 then occF p (1, 0) (1, 1) ⊓ eqF (1, 2) (1, 1)
        else propF (p = true) ⊓ eqF (1, 1) (1, 0) ⊓ eqF (1, 2) (1, 0))
    else ⊥
  | .strC k, .rpos k' cu _ _ =>
    if k' = k then eqF (1, 0) (0, 0) ⊓ (if cu = 0 then ∼(minF (1, 1)) else ⊤) else ⊥
  | _, _ => ⊥

/-- The order of positions (also the order of bit positions). -/
def ltOF (t t' : Tg) : satOrd.Formula (Fin 2 × Fin 3) := grpF t t' ⊓ kltF (skey t) (skey t')

/-- The binary names: symbol `s` has digit `1` at bit position `j` iff `s = j`. -/
def bitF (t t' : Tg) : satOrd.Formula (Fin 2 × Fin 3) :=
  if t = t' then eqF (0, 0) (1, 0) ⊓ eqF (0, 1) (1, 1) ⊓ eqF (0, 2) (1, 2) else ⊥

/-- The threshold set. -/
noncomputable def thrF : Tg → satOrd.Formula (Fin 1 × Fin 3)
  | .sym _ true => canonF 0
  | .thrX => minF (0, 0) ⊓ minF (0, 1) ⊓ minF (0, 2)
  | _ => ⊥

/-- The interpretation. -/
noncomputable def interp : FOInterpretation satOrd Spec.L Tg 3 where
  relFormula {n} R :=
    match n, R with
    | _, Rel.str => fun t => strF (t 0)
    | _, Rel.pos => fun t => posF (t 0) (t 1)
    | _, Rel.lt => fun t => ltOF (t 0) (t 1)
    | _, Rel.lab => fun t => labF (t 0) (t 1)
    | _, Rel.sym => fun t => symF (t 0)
    | _, Rel.bpos => fun t => symF (t 0)
    | _, Rel.bit => fun t => bitF (t 0) (t 1)
    | _, Rel.bitLt => fun t => ltOF (t 0) (t 1)
    | _, Rel.thr => fun t => thrF (t 0)


/-! ### Semantics of the interpretation -/

section Sem

variable {A : Type} [Language.sat.Structure A] [LinearOrder A]

theorem realize_kltF (s s' : SKey) (v : Fin 2 × Fin 3 → A) :
    (kltF s s').Realize v ↔
      klt (evalKey (fun j => v (0, j)) s) (evalKey (fun j => v (1, j)) s') := by
  simp only [kltF, Formula.realize_sup, Formula.realize_inf, realize_vltF, realize_veqF,
    realize_propF, klt, evalKey]

theorem realize_grpF (t t' : Tg) (v : Fin 2 × Fin 3 → A) :
    (grpF t t').Realize v ↔ grp (t, fun j => v (0, j)) ≠ none ∧
      grp (t, fun j => v (0, j)) = grp (t', fun j => v (1, j)) := by
  cases t <;> cases t' <;> simp [grpF, grp] <;> split_ifs <;> simp_all

/-- The strings, semantically. -/
def strSem : Tg × (Fin 3 → A) → Prop
  | (.str0, _) => True
  | (.strC k, w) => k = 0 → IsCl (w 0)
  | _ => False

/-- Canonical tuples. -/
def Canon (w : Fin 3 → A) : Prop := w 1 = w 0 ∧ w 2 = w 0

/-- The symbols, semantically. -/
def symSem : Tg × (Fin 3 → A) → Prop
  | (.sym _ _, w) => Canon w
  | _ => False

/-- The positions, semantically. -/
def posSem : Tg × (Fin 3 → A) → Tg × (Fin 3 → A) → Prop
  | (.str0, _), (.sym _ _, u) => Canon u
  | (.strC k, w), (.lit k' p, u) => k' = k ∧ u 0 = w 0 ∧
      (if k = 0 then OccIn (u 0) (u 1) p ∧ u 2 = u 1 else p = true ∧ u 1 = u 0 ∧ u 2 = u 0)
  | (.strC k, w), (.rpos k' cu _ _, u) => k' = k ∧ u 0 = w 0 ∧ ¬(cu = 0 ∧ ∀ b, u 1 ≤ b)
  | _, _ => False

/-- The key of an element. -/
def key (x : Tg × (Fin 3 → A)) : Key A := evalKey x.2 (skey x.1)

/-- The order of positions, semantically. -/
def ltSem (x y : Tg × (Fin 3 → A)) : Prop := grp x ≠ none ∧ grp x = grp y ∧ klt (key x) (key y)

/-- The threshold set, semantically. -/
def thrSem : Tg × (Fin 3 → A) → Prop
  | (.sym _ true, w) => Canon w
  | (.thrX, w) => (∀ b, w 0 ≤ b) ∧ (∀ b, w 1 ≤ b) ∧ (∀ b, w 2 ≤ b)
  | _ => False

omit [Language.sat.Structure A] [LinearOrder A] in
theorem fun3_eq (w u : Fin 3 → A) : w = u ↔ w 0 = u 0 ∧ w 1 = u 1 ∧ w 2 = u 2 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    funext i
    fin_cases i <;> assumption

omit [Language.sat.Structure A] [LinearOrder A] in
theorem fun3_eq_const (u : Fin 3 → A) (a : A) :
    (u = fun _ => a) ↔ u 0 = a ∧ u 1 = a ∧ u 2 = a := fun3_eq u _

/-- The universe of the interpreted structure, as a plain product. -/
abbrev MA (A : Type) := Tg × (Fin 3 → A)

/-- The interpreted structure, on the plain product. -/
noncomputable instance instMA : Spec.L.Structure (MA A) := interp.mapStructure A

theorem relMap_MA {n : ℕ} (R : Spec.L.Relations n) (xs : Fin n → MA A) :
    RelMap R xs ↔ (interp.relFormula R fun i => (xs i).1).Realize fun p => (xs p.1).2 p.2 :=
  Iff.rfl

variable (x y : MA A)

theorem isStr_iff : IsStr x ↔ strSem x := by
  obtain ⟨t, w⟩ := x
  unfold IsStr
  rw [relMap_MA]
  cases t <;> simp [interp, rStr, strF, strSem]
  split_ifs <;> simp_all

theorem isSym_iff : IsSym x ↔ symSem x := by
  obtain ⟨t, w⟩ := x
  unfold IsSym
  rw [relMap_MA]
  cases t <;> simp [interp, rSym, symF, symSem, canonF, Canon]

theorem isBpos_iff : IsBpos x ↔ symSem x := by
  obtain ⟨t, w⟩ := x
  unfold IsBpos
  rw [relMap_MA]
  cases t <;> simp [interp, rBpos, symF, symSem, canonF, Canon]

theorem isPos_iff : IsPos x y ↔ posSem x y := by
  obtain ⟨t, w⟩ := x
  obtain ⟨t', u⟩ := y
  unfold IsPos
  rw [relMap_MA]
  cases t <;> cases t' <;> simp [interp, rPos, posF, posSem, canonF, Canon] <;>
    split_ifs <;> simp_all [eq_comm, and_assoc]

theorem lt_iff : Spec.Lt x y ↔ ltSem x y := by
  obtain ⟨t, w⟩ := x
  obtain ⟨t', u⟩ := y
  unfold Spec.Lt
  rw [relMap_MA]
  simp only [interp, rLt, ltOF, Formula.realize_inf, realize_grpF, realize_kltF, ltSem, key]
  exact and_assoc

theorem bitLt_iff : BitLt x y ↔ ltSem x y := by
  obtain ⟨t, w⟩ := x
  obtain ⟨t', u⟩ := y
  unfold BitLt
  rw [relMap_MA]
  simp only [interp, rBitLt, ltOF, Formula.realize_inf, realize_grpF, realize_kltF, ltSem, key]
  exact and_assoc

theorem lab_iff : Lab x y ↔ ∃ l, letter x = some l ∧ y = symE l := by
  obtain ⟨t, w⟩ := x
  obtain ⟨t', u⟩ := y
  unfold Lab
  rw [relMap_MA]
  cases t' <;> cases t <;> simp [interp, rLab, labF, symLetter, letter, symE, fun3_eq_const] <;>
    split_ifs <;> simp_all [eq_comm, and_assoc]

theorem bit_iff : Bit x y ↔ x = y := by
  obtain ⟨t, w⟩ := x
  obtain ⟨t', u⟩ := y
  unfold Bit
  rw [relMap_MA]
  by_cases h : t = t'
  · subst h
    simp [interp, rBit, bitF, fun3_eq, and_assoc]
  · simp [interp, rBit, bitF, h]

theorem isThr_iff : IsThr x ↔ thrSem x := by
  obtain ⟨t, w⟩ := x
  unfold IsThr
  rw [relMap_MA]
  cases t
  case sym c p => cases p <;> simp [interp, rThr, thrF, thrSem, canonF, Canon]
  all_goals simp [interp, rThr, thrF, thrSem, and_assoc]

end Sem

end MCSProof
