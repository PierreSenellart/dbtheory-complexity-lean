import Proof.Interp

/-!
# The relations of the interpreted structure
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Rd

open DescriptiveComplexity FirstOrder Language Structure Enc Fm Spec

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A]

/-! ### Small formulas, as predicates -/

/-- `stOfF` as a predicate. -/
def StOf : ST → AT → A → A → Prop
  | .u, .U1, _, _ => True
  | .u, .U2, _, _ => True
  | .k _, .K, _, _ => True
  | .dd _, .K, _, _ => True
  | .dd _, .L0 _, _, _ => True
  | .dd _, .LD, _, _ => True
  | .f _, .L0 _, _, _ => True
  | .f _, .LD, _, _ => True
  | .g b _, .L0 b', _, _ => b = b'
  | .dg _, .LD, s, a => s = a
  | .c0 b _, .L0 b', _, _ => b = b'
  | .cD _, .LD, s, a => s = a
  | _, _, _, _ => False

/-- `initS` as a predicate. -/
def InitP : ST → Prop
  | .u => True
  | .k .k0 => IsLinOrd (WTLe (A := A))
  | .dd false => True
  | .f .init => True
  | .g _ .q0 => True
  | .dg .q0 => True
  | .c0 _ false => True
  | .cD false => True
  | _ => False

/-- `finalS` as a predicate. -/
def FinalP : ST → Prop
  | .u => True
  | .k .kf => True
  | .dd true => True
  | .f .final => True
  | .g _ .f => True
  | .dg .q5 => True
  | .c0 _ true => True
  | .cD true => True
  | _ => False

/-- `validL` as a predicate. -/
def ValidLP : LT → A → Prop
  | .core (.tile r), x => WTTile x ∧ (r = true → WTEdgeL x)
  | .core (.bit _ _), x => WTDig x
  | .cmD, x => WTDig x
  | _, _ => True

/-- `validS` as a predicate. -/
def ValidSP : ST → A → Prop
  | .dg _, x => WTDig x
  | .cD _, x => WTDig x
  | _, _ => True

/-- `domL` as a predicate. -/
def DomL (l : LT) (x : A) : Prop := if usesL l then ValidLP l x else ∀ z, x ≤ z

/-- `domS` as a predicate. -/
def DomS (s : ST) (x : A) : Prop := if usesS s then ValidSP s x else ∀ z, x ≤ z

/-- `dom` as a predicate. -/
def DomP : Tag → A → A → Prop
  | .ltr l, x, y => DomL l x ∧ ∀ z, y ≤ z
  | .var _, x, y => (∀ z, x ≤ z) ∧ ∀ z, y ≤ z
  | .atom .LD, x, y => WTDig x ∧ ∀ z, y ≤ z
  | .atom _, x, y => (∀ z, x ≤ z) ∧ ∀ z, y ≤ z
  | .st s, x, y => DomS s x ∧ ∀ z, y ≤ z
  | .ent s l, x, y => DomS s x ∧ DomL l y
  | .bound, x, y => (∀ z, x ≤ z) ∧ ∀ z, y ≤ z

variable {α : Type} {v : α → A}

@[simp] theorem realize_stOfF (s : ST) (a : AT) (x y : α) :
    (stOfF s a x y).Realize v ↔ StOf s a (v x) (v y) := by
  cases s <;> cases a <;> simp [stOfF, StOf, Bool.beq_eq_decide_eq] <;> tauto

@[simp] theorem realize_initS (s : ST) : (initS s : LS.Formula α).Realize v ↔ InitP (A := A) s := by
  rcases s with _ | q | i | q | ⟨b, q⟩ | q | ⟨b, i⟩ | i <;> (try cases q) <;> (try cases i) <;>
    simp [initS, InitP]

@[simp] theorem realize_finalS (s : ST) : (finalS s : LS.Formula α).Realize v ↔ FinalP s := by
  rcases s with _ | q | i | q | ⟨b, q⟩ | q | ⟨b, i⟩ | i <;> (try cases q) <;> (try cases i) <;>
    simp [finalS, FinalP]

@[simp] theorem realize_validL (l : LT) (x : α) : (validL l x).Realize v ↔ ValidLP l (v x) := by
  rcases l with c | b | _ | _
  · rcases c with _ | _ | r | ⟨b, c⟩
    · simp [validL, ValidLP]
    · simp [validL, ValidLP]
    · cases r <;> simp [validL, ValidLP]
    · simp [validL, ValidLP]
  all_goals simp [validL, ValidLP]

@[simp] theorem realize_validS (s : ST) (x : α) : (validS s x).Realize v ↔ ValidSP s (v x) := by
  cases s <;> simp [validS, ValidSP]

@[simp] theorem realize_domL (l : LT) (x : α) : (domL l x).Realize v ↔ DomL l (v x) := by
  unfold domL DomL
  split_ifs <;> simp

@[simp] theorem realize_domS (s : ST) (x : α) : (domS s x).Realize v ↔ DomS s (v x) := by
  unfold domS DomS
  split_ifs <;> simp

theorem realize_dom (T : Tag) (w : Fin 2 → A) : (dom T).Realize w ↔ DomP T (w 0) (w 1) := by
  rcases T with l | _ | a | s | ⟨s, l⟩ | _
  · simp [dom, DomP]
  · simp [dom, DomP]
  · cases a <;> simp [dom, DomP]
  · simp [dom, DomP]
  · simp [dom, DomP]
  · simp [dom, DomP]

/-! ### The interpreted structure -/

/-- The interpreted structure. -/
abbrev B (A : Type) [Language.wtile.Structure A] [LinearOrder A] : Type := interp.MapRel A

noncomputable instance : Language.crpqMin.Structure (B A) :=
  RelFOInterpretation.mapRelStructure interp A

/-- The tag of an element. -/
abbrev tg (x : B A) : Tag := x.1.1

/-- The first coordinate of an element. -/
abbrev c0 (x : B A) : A := x.1.2 0

/-- The second coordinate of an element. -/
abbrev c1 (x : B A) : A := x.1.2 1

theorem dom_of (x : B A) : DomP (tg x) (c0 x) (c1 x) := (realize_dom _ _).mp x.2

theorem relMap1 (R : Language.crpqMin.Relations 1) (x : B A) :
    RelMap R ![x] ↔ (relF R fun _ => tg x).Realize fun p => x.1.2 p.2 := by
  rw [RelFOInterpretation.relMap_mapRel]
  have h1 : (fun i : Fin 1 => (![x] i).1.1) = fun _ => tg x := by
    funext i; fin_cases i; rfl
  have h2 : (fun p : Fin 1 × Fin 2 => (![x] p.1).1.2 p.2) = fun p => x.1.2 p.2 := by
    funext p; rcases p with ⟨i, j⟩; fin_cases i; rfl
  change (relF R fun i => (![x] i).1.1).Realize (fun p => (![x] p.1).1.2 p.2) ↔ _
  rw [h1, h2]

theorem relMap2 (R : Language.crpqMin.Relations 2) (x y : B A) :
    RelMap R ![x, y] ↔ (relF R ![tg x, tg y]).Realize
      fun p => (if p.1 = 0 then x.1.2 p.2 else y.1.2 p.2) := by
  rw [RelFOInterpretation.relMap_mapRel]
  have h1 : (fun i : Fin 2 => (![x, y] i).1.1) = ![tg x, tg y] := by
    funext i; fin_cases i <;> rfl
  have h2 : (fun p : Fin 2 × Fin 2 => (![x, y] p.1).1.2 p.2) =
      fun p => (if p.1 = 0 then x.1.2 p.2 else y.1.2 p.2) := by
    funext p; rcases p with ⟨i, j⟩; fin_cases i <;> rfl
  change (relF R fun i => (![x, y] i).1.1).Realize (fun p => (![x, y] p.1).1.2 p.2) ↔ _
  rw [h1, h2]

theorem letter_iff (x : B A) : CMLetter x ↔ ∃ l, tg x = .ltr l := by
  unfold CMLetter
  rw [relMap1]
  rcases x with ⟨⟨T, w⟩, h⟩
  cases T <;> simp [relF, tg]

theorem pos_iff (x : B A) : ¬CMPos x := by
  unfold CMPos
  rw [relMap1]
  simp [relF]

theorem atom_iff (x : B A) : CMAtom x ↔ ∃ a, tg x = .atom a := by
  unfold CMAtom
  rw [relMap1]
  rcases x with ⟨⟨T, w⟩, h⟩
  cases T <;> simp [relF, tg]

theorem bound_iff (x : B A) : CMBound x ↔ tg x = .bound := by
  unfold CMBound
  rw [relMap1]
  rcases x with ⟨⟨T, w⟩, h⟩
  cases T <;> simp [relF, tg]

theorem src_iff (e x : B A) : CMSrc e x ↔ ∃ a, tg e = .atom a ∧ tg x = .var (srcV a) := by
  unfold CMSrc
  rw [relMap2]
  rcases e with ⟨⟨T, w⟩, h⟩
  rcases x with ⟨⟨T', w'⟩, h'⟩
  cases T <;> cases T' <;> simp [relF, tg] <;> exact eq_comm

theorem tgt_iff (e x : B A) : CMTgt e x ↔ ∃ a, tg e = .atom a ∧ tg x = .var (tgtV a) := by
  unfold CMTgt
  rw [relMap2]
  rcases e with ⟨⟨T, w⟩, h⟩
  rcases x with ⟨⟨T', w'⟩, h'⟩
  cases T <;> cases T' <;> simp [relF, tg] <;> exact eq_comm

theorem stateOf_iff (s e : B A) : CMStateOf s e ↔
    ∃ st a, tg s = .st st ∧ tg e = .atom a ∧ StOf st a (c0 s) (c0 e) := by
  unfold CMStateOf
  rw [relMap2]
  rcases s with ⟨⟨T, w⟩, h⟩
  rcases e with ⟨⟨T', w'⟩, h'⟩
  cases T <;> cases T' <;> simp [relF, tg, c0, c1] <;> (try exact fun _ => eq_comm) <;> (try tauto)

theorem initOf_iff (x e : B A) : CMInitOf x e ↔
    ∃ st a, tg x = .st st ∧ tg e = .atom a ∧ StOf st a (c0 x) (c0 e) ∧ InitP (A := A) st := by
  unfold CMInitOf
  rw [relMap2]
  rcases x with ⟨⟨T, w⟩, h⟩
  rcases e with ⟨⟨T', w'⟩, h'⟩
  cases T <;> cases T' <;> simp [relF, tg, c0, c1] <;> (try exact fun _ => eq_comm) <;> (try tauto)

theorem finalOf_iff (x e : B A) : CMFinalOf x e ↔
    ∃ st a, tg x = .st st ∧ tg e = .atom a ∧ StOf st a (c0 x) (c0 e) ∧ FinalP st := by
  unfold CMFinalOf
  rw [relMap2]
  rcases x with ⟨⟨T, w⟩, h⟩
  rcases e with ⟨⟨T', w'⟩, h'⟩
  cases T <;> cases T' <;> simp [relF, tg, c0, c1] <;> (try exact fun _ => eq_comm) <;> (try tauto)

theorem initState_iff (x s : B A) : CMInitState x s ↔
    ∃ st, tg x = .st st ∧ tg s = .st st ∧ c0 x = c0 s := by
  unfold CMInitState
  rw [relMap2]
  rcases x with ⟨⟨T, w⟩, h⟩
  rcases s with ⟨⟨T', w'⟩, h'⟩
  cases T <;> cases T' <;> simp [relF, tg, c0, c1] <;> (try exact fun _ => eq_comm) <;> (try tauto)

theorem finalState_iff (x s : B A) : CMFinalState x s ↔
    ∃ st, tg x = .st st ∧ tg s = .st st ∧ c0 x = c0 s := by
  unfold CMFinalState
  rw [relMap2]
  rcases x with ⟨⟨T, w⟩, h⟩
  rcases s with ⟨⟨T', w'⟩, h'⟩
  cases T <;> cases T' <;> simp [relF, tg, c0, c1] <;> (try exact fun _ => eq_comm) <;> (try tauto)

theorem transSrc_iff (t s : B A) : CMTransSrc t s ↔
    ∃ st l, tg t = .ent st l ∧ tg s = .st st ∧ c0 t = c0 s := by
  unfold CMTransSrc
  rw [relMap2]
  rcases t with ⟨⟨T, w⟩, h⟩
  rcases s with ⟨⟨T', w'⟩, h'⟩
  cases T <;> cases T' <;> simp [relF, tg, c0, c1] <;> (try exact fun _ => eq_comm) <;> (try tauto)

theorem transLetter_iff (t x : B A) : CMTransLetter t x ↔
    ∃ st l, tg t = .ent st l ∧ tg x = .ltr l ∧ c1 t = c0 x := by
  unfold CMTransLetter
  rw [relMap2]
  rcases t with ⟨⟨T, w⟩, h⟩
  rcases x with ⟨⟨T', w'⟩, h'⟩
  cases T <;> cases T' <;> simp [relF, tg, c0, c1] <;> (try exact fun _ => eq_comm) <;> (try tauto)

/-- The step formula of an entry and a target state. -/
def TStep (t r : B A) : Prop :=
  ∃ st l rs, tg t = .ent st l ∧ tg r = .st rs ∧ (stepF3 st l rs).Realize ![c0 t, c1 t, c0 r]

theorem transTgt_iff (t r : B A) : CMTransTgt t r ↔ TStep t r := by
  unfold CMTransTgt TStep
  rw [relMap2]
  rcases t with ⟨⟨T, w⟩, h⟩
  rcases r with ⟨⟨T', w'⟩, h'⟩
  cases T <;> cases T' <;> simp [relF, tg, c0, c1, Formula.realize_relabel]
  all_goals
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    fin_cases i <;> rfl

/-- The step formula of a source state, a letter and a target state. -/
def SStep (s l r : B A) : Prop :=
  ∃ st lt rs, tg s = .st st ∧ tg l = .ltr lt ∧ tg r = .st rs ∧
    (stepF3 st lt rs).Realize ![c0 s, c0 l, c0 r]

theorem transOf_iff (t e : B A) : CMTransOf t e ↔
    ∃ st l a, tg t = .ent st l ∧ tg e = .atom a ∧ StOf st a (c0 t) (c0 e) ∧
      ∃ (rs : ST) (x y : A), DomS rs x ∧ (∀ z, y ≤ z) ∧ (stepF3 st l rs).Realize ![c0 t, c1 t, x] ∧
        StOf rs a x (c0 e) := by
  unfold CMTransOf
  rw [relMap2]
  rcases t with ⟨⟨T, w⟩, h⟩
  rcases e with ⟨⟨T', w'⟩, h'⟩
  cases T <;> cases T' <;> simp [relF, transOfF, tg, c0, c1, Formula.realize_relabel]
  rename_i st l a
  intro _
  have hv : ∀ (x y : A), ((fun o : TV => o.elim x fun o => o.elim y fun p =>
      if p.1 = 0 then w p.2 else w' p.2) ∘ ![up (0, 0), up (0, 1), none]) = ![w 0, w 1, x] := by
    intro x y
    funext i
    fin_cases i <;> rfl
  constructor
  · rintro ⟨y, x, rs, ⟨⟨hd, hy⟩, hstep⟩, hof⟩
    rw [hv] at hstep
    exact ⟨rs, x, hd, ⟨y, hy⟩, hstep, hof⟩
  · rintro ⟨rs, x, hd, ⟨y, hy⟩, hstep, hof⟩
    refine ⟨y, x, rs, ⟨⟨hd, hy⟩, ?_⟩, hof⟩
    rw [hv]
    exact hstep

end Rd
