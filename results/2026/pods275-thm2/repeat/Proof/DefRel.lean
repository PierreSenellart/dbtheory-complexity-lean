import Proof.DefDom

/-!
# Definability of the relations of the output
-/

namespace Proof

open Problem DescriptiveComplexity FinSat FirstOrder Language

section Sem

variable {A : Type} (a0 : A)

theorem argOf_eq (t0 t1 : OT) (w0 w1 : Tup A) :
    argOf a0 (t0, w0) (t1, w1) =
      if t1 = .slot then some (some (w1 0)) else
      if t1 = .extra ∧ hasExtra a0 t0 = true then some none else none := by
  cases t1 <;> simp [argOf]

theorem exists_argOf (t0 t1 : OT) (w0 w1 : Tup A) (P : Option A → Prop) :
    (∃ o, argOf a0 (t0, w0) (t1, w1) = some o ∧ P o) ↔
      (t1 = .slot ∧ P (some (w1 0))) ∨ (t1 = .extra ∧ hasExtra a0 t0 = true ∧ P none) := by
  rw [argOf_eq]
  by_cases h1 : t1 = .slot
  · subst h1; simp
  · by_cases h2 : t1 = .extra ∧ hasExtra a0 t0 = true
    · rw [if_neg h1, if_pos h2]; simp [h1, h2.1, h2.2]
    · rw [if_neg h1, if_neg h2]
      constructor
      · rintro ⟨o, ho, -⟩; cases ho
      · rintro (⟨h, -⟩ | ⟨h, h', -⟩)
        · exact absurd h h1
        · exact absurd ⟨h, h'⟩ h2

theorem tupI_eq_coord (w : Tup A) (ix0 : Fin 5 → A) (x : A) :
    w = tupI ix0 x a0 ↔ ∀ j : Fin 10, w j = if h : j.1 < 5 then ix0 ⟨j.1, h⟩ else
      if j.1 = 5 then x else a0 := by
  rw [funext_iff]; rfl

/-- The kind of the symbol of a monomial atom. -/
def asymKey (t : MT) : AK → SK
  | .gX | .gW | .gY | .gY2 | .gZ | .gZ0 => .U
  | .mT | .mTc => .T
  | .mSel => match t with
    | .sNode k _ | .bNode2 k _ => .Sel k
    | _ => .Sel (selKind t)
  | .mSel2 => match t with
    | .bNode2 _ k' => .Sel k'
    | _ => .U
  | .mR => .R

/-- Where the indices of the symbol of a monomial atom come from. -/
def asymSrc (t : MT) : AK → Fin 3 → Option (Fin 5)
  | .gX | .gW | .gY | .gY2 | .gZ | .gZ0 => fun _ => none
  | .mT => ![some 0, none, none]
  | .mTc => if t = .sAll ∨ t = .sEx then ![some 2, none, none] else ![some 1, none, none]
  | .mSel => match t with
    | .sNode _ _ | .bNode2 _ _ => ![some 0, some 1, some 2]
    | .sAnd | .bAnd | .sAll | .bAll => ![some 0, some 0, some 0]
    | .sOr | .bOr | .sPos | .bPos | .bNeg => ![some 0, some 1, some 0]
    | _ => ![some 0, some 1, some 2]
  | .mSel2 => match t with
    | .bNode2 _ _ => ![some 0, some 3, some 4]
    | _ => fun _ => none
  | .mR => ![some 1, none, none]

theorem asym_key (t : MT) (ak : AK) (ii : Fin 5 → A) : (asym t ak ii).key = asymKey t ak := by
  cases ak <;> cases t <;> simp [asym, asymKey, Sym.key] <;> split_ifs <;> rfl

theorem asym_idx3 (t : MT) (ak : AK) (ii : Fin 5 → A) (j : Fin 3) :
    (asym t ak ii).idx3 a0 j = (asymSrc t ak j).elim a0 ii := by
  cases ak <;> cases t <;> fin_cases j <;> simp [asym, asymSrc, Sym.idx3] <;> split_ifs <;> rfl

/-- The kind of a term specification: variable `0`, `♂` `1`, `♀` `2`. -/
def TSpec.kind : TSpec A → Fin 3
  | .var _ => 0
  | .mars => 1
  | .venus => 2

/-- Whether an atom element has the extra argument (independent of `a0`). -/
def hasExtraB : OT → Bool
  | .am _ ak => ak == .mSel || ak == .mSel2
  | .gd _ sk => match sk with | .Sel _ => true | _ => false
  | _ => true

theorem hasExtra_eq (t0 : OT) : hasExtra a0 t0 = hasExtraB t0 := by
  cases t0 with
  | am _ ak => cases ak <;> rfl
  | gd _ sk => cases sk <;> rfl
  | _ => rfl

/-- The kind of the argument of an atom element at the first slot (`isFirst`), at another slot,
or at the extra position (`isNone`). -/
def kindF : OT → Bool → Bool → Fin 3
  | .am _ ak, _, isNone => if isNone then (if ak == .mSel || ak == .mSel2 then 0 else 2) else 0
  | .pS1 _, isFirst, _ => if isFirst then 2 else 1
  | .pS2 _, isFirst, _ => if isFirst then 1 else 2
  | .vS _ _, isFirst, _ => if isFirst then 1 else 0
  | .cl _ _, _, _ => 0
  | .pB1 _, isFirst, _ => if isFirst then 2 else 0
  | .pB2 _, isFirst, _ => if isFirst then 0 else 2
  | .vB _ _, _, _ => 0
  | _, _, _ => 2

open Classical in
theorem argT_kind [Language.finsat.Structure A] (t0 : OT) (w : Tup A) (o : Option A) :
    (argT a0 (t0, w) o).kind = kindF t0 (decide (o = some a0)) (decide (o = none)) := by
  cases t0 with
  | am t ak => cases o <;> cases ak <;> simp [argT, kindF, TSpec.kind, aext]
  | _ => cases o <;> simp [argT, kindF, TSpec.kind] <;> (try split_ifs) <;>
    (try simp_all [TSpec.kind])


theorem TSpec.kind_zero (s : TSpec A) : s.kind = 0 ↔ ∃ b, s = .var b := by
  cases s <;> simp [TSpec.kind]
theorem TSpec.kind_one (s : TSpec A) : s.kind = 1 ↔ s = .mars := by
  cases s <;> simp [TSpec.kind]
theorem TSpec.kind_two (s : TSpec A) : s.kind = 2 ↔ s = .venus := by
  cases s <;> simp [TSpec.kind]

section FOArg

variable [Language.finsat.Structure A]

/-- The variable at an argument of an atom element, without the choice function. -/
def VarAtF (t0 : OT) (w0 : Tup A) (o : Option A) (t2 : OT) (w2 : Tup A) : Prop :=
  match t0, o with
  | .am t ak, some q => ∃ r, t2 = .nVar t r ∧ aargR a0 t ak (ix w0) (w0 5) q r (w2 5) ∧
      w2 = tupI (ix w0) (w2 5) a0
  | t0, o => argT a0 (t0, w0) o = .var (t2, w2)

theorem varAtF_iff (t0 : OT) (w0 : Tup A) (hd : OutDom a0 (t0, w0)) (o : Option A) (t2 : OT)
    (w2 : Tup A) : VarAtF a0 t0 w0 o t2 w2 ↔ argT a0 (t0, w0) o = .var (t2, w2) := by
  cases t0 <;> cases o <;> try exact Iff.rfl
  rename_i t ak q
  obtain ⟨hm, hb, -⟩ := hd
  have ht : t ≠ .one := by rintro rfl; simp [aex, kinds] at hb
  have hwf := wf_of_mex a0 hm ht
  simp only [VarAtF, argT, TSpec.var.injEq, varPos, Prod.mk.injEq]
  constructor
  · rintro ⟨r, rfl, h1, h2⟩
    rw [(aargR_iff a0 hwf _ _ _ _ _ _ _).mp h1]
    exact ⟨rfl, h2.symm⟩
  · rintro ⟨h1, h2⟩
    have h5 : w2 5 = (aarg a0 t ak (ix w0) (w0 5) q).2 := by rw [← h2]; simp
    refine ⟨_, h1.symm, (aargR_iff a0 hwf _ _ _ _ _ _ _).mpr ?_, by rw [h5]; exact h2.symm⟩
    rw [h5]

/-- The `argBit` relation, without the choice function. -/
def ArgBitF (t0 t1 t2 : OT) (w0 w1 w2 : Tup A) : Prop :=
  t0.isAtom ∧ ((t1 = .slot ∧ VarAtF a0 t0 w0 (some (w1 0)) t2 w2) ∨
    (t1 = .extra ∧ hasExtraB t0 = true ∧ VarAtF a0 t0 w0 none t2 w2))

theorem argBitF_iff (t0 t1 t2 : OT) (w0 w1 w2 : Tup A) (hd : OutDom a0 (t0, w0)) :
    ArgBitF a0 t0 t1 t2 w0 w1 w2 ↔ t0.isAtom ∧ ∃ o, argOf a0 (t0, w0) (t1, w1) = some o ∧
      argT a0 (t0, w0) o = .var (t2, w2) := by
  unfold ArgBitF
  rw [exists_argOf, hasExtra_eq, varAtF_iff a0 t0 w0 hd, varAtF_iff a0 t0 w0 hd]

end FOArg

end Sem

namespace Defin

variable {α : Type}

theorem tupEqI (w : Fin 10 → α) (ii : Fin 5 → α) (x : α) :
    Defin fun A _ _ _ _ v =>
      (fun j => v (w j)) = tupI (fun j => v (ii j)) (v x) (amin A) := by
  have : Defin fun A _ _ _ _ v => ∀ j : Fin 10, v (w j) =
      if h : j.1 < 5 then v (ii ⟨j.1, h⟩) else if j.1 = 5 then v x else amin A := by
    refine Defin.iInf fun j => ?_
    by_cases h : j.1 < 5
    · simp only [dif_pos h]; exact Defin.eq _ _
    · simp only [dif_neg h]
      by_cases h5 : j.1 = 5
      · simp only [if_pos h5]; exact Defin.eq _ _
      · simp only [if_neg h5]; exact Defin.isMin _
  refine this.congr fun A _ _ _ _ v => ?_
  rw [funext_iff]; rfl

theorem tupEqIa0 (w : Fin 10 → α) (ii : Fin 5 → α) :
    Defin fun A _ _ _ _ v =>
      (fun j => v (w j)) = tupI (fun j => v (ii j)) (amin A) (amin A) := by
  have : Defin fun A _ _ _ _ v => ∀ j : Fin 10, v (w j) =
      if h : j.1 < 5 then v (ii ⟨j.1, h⟩) else amin A := by
    refine Defin.iInf fun j => ?_
    by_cases h : j.1 < 5
    · simp only [dif_pos h]; exact Defin.eq _ _
    · simp only [dif_neg h]; exact Defin.isMin _
  refine this.congr fun A _ _ _ _ v => ?_
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  simp only [tupI]
  split_ifs <;> rfl

theorem tupEqC (w : Fin 10 → α) :
    Defin fun A _ _ _ _ v => (fun j => v (w j)) = cTup (amin A) := by
  refine (Defin.iInf fun j => Defin.isMin (w j)).congr fun A _ _ _ _ v => ?_
  rw [funext_iff]; rfl

theorem lexLt (w w' : Fin 10 → α) :
    Defin fun A _ _ _ _ v => toLex (fun j => v (w j)) < toLex (fun j => v (w' j)) := by
  refine (Defin.iSup fun i : Fin 10 => Defin.and (Defin.iInf fun j : Fin 10 =>
    Defin.imp (Defin.const (j < i)) (Defin.eq (w j) (w' j))) (Defin.lt (w i) (w' i))).congr
    fun A _ _ _ _ v => Iff.rfl

theorem tupEqSrc (w : Fin 10 → α) (src : Fin 10 → Option α) :
    Defin fun A _ _ _ _ v => (fun j => v (w j)) = fun j => (src j).elim (amin A) v := by
  refine (Defin.iInf fun j => ?_).congr fun A _ _ _ _ v => funext_iff.symm
  cases src j with
  | none => exact Defin.isMin _
  | some x => exact Defin.eq _ _

theorem atomD (t0 t1 : OT) (w0 w1 : Fin 10 → α) :
    Defin fun A _ _ _ _ v => t0.isAtom ∧
      (t1, fun j => v (w1 j)) = owner (amin A) (t0, fun j => v (w0 j)) := by
  cases t0 <;> simp only [owner, OT.isAtom, Prod.mk.injEq, false_and, true_and]
  case am t ak =>
    by_cases hb : t.isBig = true
    · simp only [hb, if_true, Prod.mk.injEq]
      exact Defin.and (Defin.const _) (Defin.tupEqC _)
    · simp only [hb, if_false, Bool.false_eq_true, Prod.mk.injEq]
      exact Defin.and (Defin.const _) (Defin.tupEqIa0 w1 (fun j => w0 ⟨j.1, by omega⟩))
  all_goals first
    | exact Defin.const _
    | exact Defin.and (Defin.const _) (Defin.tupEqIa0 w1 (fun j => w0 ⟨j.1, by omega⟩))
    | exact Defin.and (Defin.const _) (Defin.tupEqC _)

theorem relBitD (t0 t1 : OT) (w0 w1 : Fin 10 → α) :
    Defin fun A _ _ _ _ v => t0.isAtom ∧
      (t1, fun j => v (w1 j)) = relPos (amin A) (t0, fun j => v (w0 j)) := by
  cases t0 <;> simp only [relPos, OT.isAtom, Prod.mk.injEq, false_and, true_and]
  case am t ak =>
    simp only [symPos, Prod.mk.injEq, asym_key]
    refine Defin.and (Defin.const _) ((Defin.tupEqSrc w1 fun j =>
      if h : j.1 < 3 then (asymSrc t ak ⟨j.1, h⟩).map (fun c => w0 ⟨c.1, by omega⟩) else none).congr
      fun A _ _ _ _ v => ?_)
    rw [funext_iff, funext_iff]
    refine forall_congr' fun j => ?_
    simp only [symTup]
    split_ifs with h
    · rw [asym_idx3]
      cases asymSrc t ak ⟨j.1, h⟩ <;> rfl
    · rfl
  case gd t sk =>
    refine Defin.and (Defin.const _) ((Defin.tupEqSrc w1 fun j =>
      if h : j.1 < 3 then some (w0 ⟨j.1 + 5, by omega⟩) else none).congr fun A _ _ _ _ v => ?_)
    rw [funext_iff, funext_iff]
    refine forall_congr' fun j => ?_
    split_ifs <;> rfl
  all_goals first
    | exact Defin.const _
    | exact Defin.and (Defin.const _) (Defin.tupEqC _)

theorem ltD (t0 t1 : OT) (w0 w1 : Fin 10 → α) :
    Defin fun A _ _ _ _ v => PosLt (t0, fun j => v (w0 j)) (t1, fun j => v (w1 j)) := by
  simp only [PosLt]
  exact Defin.and (Defin.const _) (Defin.and (Defin.const _) (Defin.or (Defin.const _)
    (Defin.and (Defin.const _) (Defin.lexLt _ _))))

open Classical in
theorem kindD (t0 t1 : OT) (w0 w1 : Fin 10 → α) (k : Fin 3) :
    Defin fun A _ _ _ _ v => t0.isAtom ∧ ∃ o, argOf (amin A) (t0, fun j => v (w0 j))
      (t1, fun j => v (w1 j)) = some o ∧ (argT (amin A) (t0, fun j => v (w0 j)) o).kind = k := by
  have h : Defin fun A _ _ _ _ v => t0.isAtom ∧
      ((t1 = .slot ∧ ((v (w1 0) = amin A ∧ kindF t0 true false = k) ∨
        (¬ v (w1 0) = amin A ∧ kindF t0 false false = k))) ∨
      (t1 = .extra ∧ hasExtraB t0 = true ∧ kindF t0 false true = k)) :=
    Defin.and (Defin.const _) (Defin.or (Defin.and (Defin.const _) (Defin.or
      (Defin.and (Defin.isMin _) (Defin.const _))
      (Defin.and (Defin.not (Defin.isMin _)) (Defin.const _))))
      (Defin.and (Defin.const _) (Defin.and (Defin.const _) (Defin.const _))))
  refine h.congr fun A _ _ _ _ v => and_congr Iff.rfl ?_
  rw [exists_argOf, argT_kind, argT_kind, hasExtra_eq]
  simp only [Option.some.injEq, reduceCtorEq, decide_false, decide_true]
  refine or_congr (and_congr Iff.rfl ?_) Iff.rfl
  by_cases hm : v (w1 0) = amin A <;> simp [hm]

theorem iteP {c P Q : UPred α} [inst : ∀ A [Language.finsat.Structure A] [LinearOrder A]
    [Finite A] [Nonempty A] (v : α → A), Decidable (c A v)] (hc : Defin c) (hP : Defin P)
    (hQ : Defin Q) : Defin fun A _ _ _ _ v => if c A v then P A v else Q A v :=
  ((hc.and hP).or (hc.not.and hQ)).congr fun A _ _ _ _ v => by
    by_cases h : c A v <;> simp [h]

theorem tupEqIa0' (w : Fin 10 → α) (ii : Fin 5 → α) :
    Defin fun A _ _ _ _ v =>
      tupI (fun j => v (ii j)) (amin A) (amin A) = (fun j => v (w j)) :=
  (tupEqIa0 w ii).congr fun _ _ _ _ _ _ => eq_comm

theorem tupEqI' (w : Fin 10 → α) (ii : Fin 5 → α) (x : α) :
    Defin fun A _ _ _ _ v => tupI (fun j => v (ii j)) (v x) (amin A) = (fun j => v (w j)) :=
  (tupEqI w ii x).congr fun _ _ _ _ _ _ => eq_comm

theorem tupEqIx (w0 w2 : Fin 10 → α) :
    Defin fun A _ _ _ _ v => tupI (ix fun j => v (w0 j)) (amin A) (amin A) = fun j => v (w2 j) :=
  tupEqIa0' w2 (fun j : Fin 5 => w0 (⟨j.1, by omega⟩ : Fin 10))

theorem tupEqIx2 (w0 w2 : Fin 10 → α) :
    Defin fun A _ _ _ _ v => tupI (ix2 fun j => v (w0 j)) (amin A) (amin A) = fun j => v (w2 j) :=
  tupEqIa0' w2 (fun j : Fin 5 => w0 (⟨j.1 + 5, by omega⟩ : Fin 10))

theorem tupEqIxX (w0 w2 : Fin 10 → α) (x : α) :
    Defin fun A _ _ _ _ v => tupI (ix fun j => v (w0 j)) (v x) (amin A) = fun j => v (w2 j) :=
  tupEqI' w2 (fun j : Fin 5 => w0 (⟨j.1, by omega⟩ : Fin 10)) x

macro "varat_tac" : tactic => `(tactic| (
  repeat (first
    | exact Defin.const _
    | exact Defin.isMin _
    | exact Defin.tupEqIx _ _
    | exact Defin.tupEqIx2 _ _
    | exact Defin.tupEqIxX _ _ _
    | apply Defin.and
    | apply Defin.or
    | apply Defin.not)))

theorem varAtSomeD (t0 t2 : OT) (w0 w2 : Fin 10 → α) (x : α) :
    Defin fun A _ _ _ _ v => VarAtF (amin A) t0 (fun j => v (w0 j)) (some (v x)) t2
      (fun j => v (w2 j)) := by
  cases t0
  case am t ak =>
    exact (Defin.iSup fun r => Defin.and (Defin.const (t2 = .nVar t r)) (Defin.and
      (Defin.aargR t ak (fun j => w0 ⟨j.1, by omega⟩) (w0 5) x r (w2 5))
      (Defin.tupEqI w2 (fun j => w0 ⟨j.1, by omega⟩) (w2 5)))).congr fun _ _ _ _ _ _ => Iff.rfl
  all_goals simp only [VarAtF, argT, ite_eq_iff, TSpec.var.injEq, reduceCtorEq, and_false,
    false_and, or_false, false_or, Option.some.injEq, varPos, alPos, Prod.mk.injEq]
  all_goals varat_tac

theorem varAtNoneD (t0 t2 : OT) (w0 w2 : Fin 10 → α) :
    Defin fun A _ _ _ _ v => VarAtF (amin A) t0 (fun j => v (w0 j)) none t2
      (fun j => v (w2 j)) := by
  cases t0
  case am t ak =>
    cases ak <;> simp only [VarAtF, argT, aext, TSpec.var.injEq, reduceCtorEq, varPos,
      Prod.mk.injEq] <;> varat_tac
  all_goals simp only [VarAtF, argT, ite_eq_iff, TSpec.var.injEq, reduceCtorEq, and_false,
    false_and, or_false, false_or, reduceCtorEq, varPos, alPos, Prod.mk.injEq, not_false_eq_true,
    true_and]
  all_goals varat_tac

theorem argBitD (t0 t1 t2 : OT) (w0 w1 w2 : Fin 10 → α) :
    Defin fun A _ _ _ _ v => ArgBitF (amin A) t0 t1 t2 (fun j => v (w0 j)) (fun j => v (w1 j))
      (fun j => v (w2 j)) :=
  Defin.and (Defin.const _) (Defin.or (Defin.and (Defin.const _)
    (varAtSomeD t0 t2 w0 w2 (w1 0))) (Defin.and (Defin.const _) (Defin.and (Defin.const _)
    (varAtNoneD t0 t2 w0 w2))))

end Defin

end Proof
