import Proof.Glue
import Spec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Tactic.PolyTime

/-!
# The reduction is computable in polynomial time
-/

set_option linter.unusedSectionVars false

namespace ProofPolyTime

open Turing Turing.MultiTapeTM ProofRegex ProofLang ProofTiling ProofMachine ProofCRPQ ProofGlue

/-! ### Codes of the combinators

All literal words are hidden behind irreducible constants, which keeps `fun_prop` from
unfolding them. -/

/-- Tag of `+`. -/
@[irreducible] def tP : List Bool := [false, true, true]
/-- Tag of concatenation. -/
@[irreducible] def tC : List Bool := [true, false, false]
/-- Tag of `ε`. -/
@[irreducible] def tE : List Bool := [false, false, true]
/-- Tag of `0`. -/
@[irreducible] def tZ : List Bool := [false, false, false]
/-- Tag of `*`. -/
@[irreducible] def tS : List Bool := [true, false, true]
/-- Tag of a letter. -/
@[irreducible] def tCh : List Bool := [false, true, false]
/-- The bit `true`. -/
@[irreducible] def tT : List Bool := [true]
/-- The bit `false`. -/
@[irreducible] def tF : List Bool := [false]
/-- Code of a letter. -/
@[irreducible] noncomputable def nC (a : ℕ) : List Bool := Spec.encNat a

theorem encList_eq {α : Type*} (f : α → List Bool) (l : List α) :
    Spec.encList f l = l.flatMap (fun a => tT ++ f a) ++ tF := by
  induction l with
  | nil => simp [Spec.encList, tF]
  | cons a l ih => simp [Spec.encList, ih, tT]

theorem enc_plus (r s : RE) :
    Spec.encRegex (RegularExpression.plus r s) = tP ++ (Spec.encRegex r ++ Spec.encRegex s) := by
  simp [Spec.encRegex, tP]

theorem enc_comp (r s : RE) :
    Spec.encRegex (RegularExpression.comp r s) = tC ++ (Spec.encRegex r ++ Spec.encRegex s) := by
  simp [Spec.encRegex, tC]

theorem enc_star (r : RE) : Spec.encRegex (RegularExpression.star r) = tS ++ Spec.encRegex r := by
  simp [Spec.encRegex, tS]

theorem enc_char (a : ℕ) : Spec.encRegex (RegularExpression.char a) = tCh ++ nC a := by
  simp [Spec.encRegex, tCh, nC]

theorem enc_alt (rs : List RE) :
    Spec.encRegex (alt rs) = rs.flatMap (fun r => tP ++ Spec.encRegex r) ++ tZ := by
  induction rs with
  | nil => simp [alt, Spec.encRegex, tZ]
  | cons r rs ih =>
    rw [show alt (r :: rs) = RegularExpression.plus r (alt rs) from rfl, enc_plus, ih]; simp

theorem enc_cat (rs : List RE) :
    Spec.encRegex (cat rs) = rs.flatMap (fun r => tC ++ Spec.encRegex r) ++ tE := by
  induction rs with
  | nil => simp [cat, Spec.encRegex, tE]
  | cons r rs ih =>
    rw [show cat (r :: rs) = RegularExpression.comp r (cat rs) from rfl, enc_comp, ih]; simp

/-- Code of a bit constraint. -/
@[irreducible] noncomputable def clsC (o : Option Bool) : List Bool := Spec.encRegex (cls (allowed o))

theorem enc_bitsPat (p : ℕ → Option Bool) (m : ℕ) :
    Spec.encRegex (bitsPat p m) = (List.range m).flatMap (fun i => tC ++ clsC (p i)) ++ tE := by
  rw [bitsPat, enc_cat, List.flatMap_map]
  simp [clsC]

/-- Code of the constraint `true`. -/
@[irreducible] noncomputable def clsT : List Bool := clsC (some true)
/-- Code of the constraint `false`. -/
@[irreducible] noncomputable def clsF : List Bool := clsC (some false)

theorem clsC_some (v : Bool) : clsC (some v) = if v then clsT else clsF := by
  cases v <;> simp [clsT, clsF]

/-! ### The tiles of the initial row as finite case distinctions -/

section Letters

variable {k : ℕ} {State : Type}

/-- A tile of the initial row, from the symbol read, the input-track symbol and the relative
position. -/
def mkI (q₀ : State) (h : Option Bool) (s : ISym) (z : ℤ) : Letter k State where
  st := some q₀
  inR := h
  rd := fun _ => none
  ov := .empty
  isym := s
  ifl := decide (z = 1)
  iflL := decide (z = 2)
  iflR := decide (z = 0)
  cnt := fun _ => none
  fl := fun _ => decide (z = 0)
  flL := fun _ => decide (z = 1)
  flR := fun _ => decide (z = -1)

theorem initLetter_eq_mkI (q₀ : State) (x : List Bool) (z : ℤ) :
    (initLetter q₀ x z : Letter k State) = mkI q₀ x.head? (isymAt x z) z := rfl

theorem mkI_far (q₀ : State) (h : Option Bool) (s : ISym) (z : ℤ) (hz : 3 ≤ z) :
    (mkI q₀ h s z : Letter k State) = mkI q₀ h s 3 := by
  simp only [mkI]
  congr 1 <;> (try funext) <;> (apply dec_eq; omega)

theorem head?_eq_ite (x : List Bool) :
    x.head? = if x.length = 0 then none else if x.headD false then some true else some false := by
  rcases x with _ | ⟨b, x⟩
  · rfl
  · cases b <;> rfl

theorem blank_eq (q₀ : State) (x : List Bool) :
    (blank q₀ x : Letter k State) = mkI q₀ x.head? .out 3 := by
  rw [blank, initLetter_eq_mkI, mkI_far q₀ _ _ _ (by omega)]
  congr 1
  simp only [isymAt]
  split_ifs <;> first | rfl | omega

theorem preL_headD (q₀ : State) (x : List Bool) :
    (preL q₀ x : List (Letter k State)).headD (blank q₀ x) = mkI q₀ x.head? .out (-1) := by
  simp only [preL]
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.headD_cons, initLetter, mkI, isymAt]
  split_ifs <;> first | rfl | (exfalso; omega) | simp_all

theorem preL_tail (q₀ : State) (x : List Bool) :
    (preL q₀ x : List (Letter k State)).tail =
      (List.range (x.length + 3)).map (fun j : ℕ => initLetter q₀ x (j : ℤ)) := by
  apply List.ext_getElem (by simp [preL])
  intro j h1 h2
  simp only [preL, List.getElem_tail, List.getElem_map, List.getElem_range]
  congr 1
  push_cast; ring

/-- The tile at relative position `j ≥ 0` of the initial row, as a case distinction. -/
def initCases (q₀ : State) (x : List Bool) (j : ℕ) (h : Option Bool) : Letter k State :=
  if j = 0 then mkI q₀ h .lend 0
  else if j = x.length + 1 then
    (if j = 1 then mkI q₀ h .rend 1 else if j = 2 then mkI q₀ h .rend 2 else mkI q₀ h .rend 3)
  else if j ≤ x.length then
    (if x.getD (j - 1) false then
      (if j = 1 then mkI q₀ h (.inner true) 1 else if j = 2 then mkI q₀ h (.inner true) 2
        else mkI q₀ h (.inner true) 3)
     else
      (if j = 1 then mkI q₀ h (.inner false) 1 else if j = 2 then mkI q₀ h (.inner false) 2
        else mkI q₀ h (.inner false) 3))
  else
    (if j = 1 then mkI q₀ h .out 1 else if j = 2 then mkI q₀ h .out 2 else mkI q₀ h .out 3)

theorem initLetter_eq_cases (q₀ : State) (x : List Bool) (j : ℕ) :
    (initLetter q₀ x (j : ℤ) : Letter k State) = initCases q₀ x j x.head? := by
  rw [initLetter_eq_mkI]
  unfold initCases
  have hfar : ∀ s, j ≠ 1 → j ≠ 2 → j ≠ 0 → (mkI q₀ x.head? s (j : ℤ) : Letter k State) =
      mkI q₀ x.head? s 3 := fun s h1 h2 h0 => mkI_far q₀ _ _ _ (by omega)
  simp only [isymAt]
  split_ifs <;> subst_vars <;> simp_all <;> (exfalso; omega)

/-- `initCases` with the letter codes at the leaves. -/
noncomputable def initCasesC [Fintype State] [DecidableEq State] (q₀ : State) (x : List Bool)
    (j : ℕ) (h : Option Bool) : List Bool :=
  if j = 0 then nC (code (mkI q₀ h .lend 0 : Letter k State))
  else if j = x.length + 1 then
    (if j = 1 then nC (code (mkI q₀ h .rend 1 : Letter k State))
      else if j = 2 then nC (code (mkI q₀ h .rend 2 : Letter k State))
      else nC (code (mkI q₀ h .rend 3 : Letter k State)))
  else if j ≤ x.length then
    (if x.getD (j - 1) false then
      (if j = 1 then nC (code (mkI q₀ h (.inner true) 1 : Letter k State))
        else if j = 2 then nC (code (mkI q₀ h (.inner true) 2 : Letter k State))
        else nC (code (mkI q₀ h (.inner true) 3 : Letter k State)))
     else
      (if j = 1 then nC (code (mkI q₀ h (.inner false) 1 : Letter k State))
        else if j = 2 then nC (code (mkI q₀ h (.inner false) 2 : Letter k State))
        else nC (code (mkI q₀ h (.inner false) 3 : Letter k State))))
  else
    (if j = 1 then nC (code (mkI q₀ h .out 1 : Letter k State))
      else if j = 2 then nC (code (mkI q₀ h .out 2 : Letter k State))
      else nC (code (mkI q₀ h .out 3 : Letter k State)))

variable [Fintype State] [DecidableEq State]

theorem nc_initCases (q₀ : State) (x : List Bool) (j : ℕ) (h : Option Bool) :
    nC (code (initCases q₀ x j h : Letter k State)) = initCasesC (k := k) q₀ x j h := by
  unfold initCases initCasesC
  split_ifs <;> rfl

theorem nc_init (q₀ : State) (x : List Bool) (j : ℕ) :
    nC (code (initLetter q₀ x (j : ℤ) : Letter k State)) =
      if x.length = 0 then initCasesC (k := k) q₀ x j none
      else if x.headD false then initCasesC (k := k) q₀ x j (some true)
      else initCasesC (k := k) q₀ x j (some false) := by
  rw [initLetter_eq_cases, head?_eq_ite]
  split_ifs <;> rw [nc_initCases]

theorem nc_blank (q₀ : State) (x : List Bool) :
    nC (code (blank q₀ x : Letter k State)) =
      if x.length = 0 then nC (code (mkI q₀ none .out 3 : Letter k State))
      else if x.headD false then nC (code (mkI q₀ (some true) .out 3 : Letter k State))
      else nC (code (mkI q₀ (some false) .out 3 : Letter k State)) := by
  rw [blank_eq, head?_eq_ite]
  split_ifs <;> rfl

theorem nc_pre0 (q₀ : State) (x : List Bool) :
    nC (code ((preL q₀ x : List (Letter k State)).headD (blank q₀ x))) =
      if x.length = 0 then nC (code (mkI q₀ none .out (-1) : Letter k State))
      else if x.headD false then nC (code (mkI q₀ (some true) .out (-1) : Letter k State))
      else nC (code (mkI q₀ (some false) .out (-1) : Letter k State)) := by
  rw [preL_headD, head?_eq_ite]
  split_ifs <;> rfl

end Letters

/-! ### The certificate -/

/-- Walk through appends, constants, case distinctions and `flatMap`s. -/
macro "pt" : tactic => `(tactic| repeat' (first
   | apply ComputableInPolyTime.listAppend'
   | (apply ComputableInPolyTime.flatMapConst; intro _ _)
   | apply ComputableInPolyTime.flatMapWithInput
   | apply ComputableInPolyTime.ite_decide
   | apply ComputableInPolyTime.ite
   | exact ComputableInPolyTime.const _
   | fun_prop))

section Main

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State] (tm : MultiTapeTM k Bool State)

set_option maxHeartbeats 10000000 in
theorem code_polytime (d C : ℕ) :
    ComputableInPolyTime (fun x : List Bool => Spec.encode (red tm d C x)) encBits
      (encList encBool) := by
  simp only [red, theInstance, theQuery, mOf, Spec.encode, Spec.sortedAlphabet, Spec.encCRPQ, Spec.encAtom, encList_eq,
    List.flatMap_cons, List.flatMap_nil, List.flatMap_map, List.flatMap_append, List.map_cons,
    List.map_nil, Kre, initRE, rowRE, anyCell, blankCell, Lres, errF, errH, errEL, errER, errC1,
    errC2, errC3, errG0, errG, enc_alt, enc_cat, enc_bitsPat, enc_plus, enc_comp, enc_star,
    enc_char, List.flatMap_assoc, singleP, p1, p2, zerosP, onesP, anyP, c0P, apply_ite clsC,
    clsC_some, nc_blank, nc_pre0, preL_tail, nc_init, initCasesC, List.append_assoc,
    List.append_nil, List.nil_append, List.cons_append, List.singleton_append, ↓reduceIte,
    Bool.false_eq_true, ite_true, ite_false, List.append_assoc]
  pt

/-- **The reduction is computable in polynomial time.** -/
theorem red_polytime (d C : ℕ) {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun a => red tm d C (enc a)) enc Spec.enc := by
  have hG := code_polytime tm d C
  have henc : ComputableInPolyTime (fun a => enc a) enc encBits := .of_eq fun _ => rfl
  have hconv := (bits_encList_polyTime encBool).2
  exact (hconv.comp (hG.comp henc)).of_enc_eq (fun _ => rfl)

end Main

end ProofPolyTime
