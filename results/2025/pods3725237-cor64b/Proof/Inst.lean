import Proof.TmplIso
import Proof.Sem2
import Proof.Gadget

/-!
# The concrete template of the reduction

From a SUCCINCT-REACH instance on an ordered universe, the template produces the word of the
instance `Gadget.inst (Sem.regF els) (Sem.regR els)`.
-/

set_option linter.unusedSectionVars false

namespace Inst

open FirstOrder Language Structure Spec DescriptiveComplexity Tmpl Reg Classical

abbrev TL := Language.transSys
abbrev T (d : ℕ) := TT TL 3 d

/-! ## Formulas -/

def rel1 {k : ℕ} (R : TL.Relations 1) (i : Fin k) : (LO TL).Formula (Fin k) :=
  Relations.formula₁ (show (LO TL).Relations 1 from Sum.inl R) (Term.var i)
def rel2 {k : ℕ} (R : TL.Relations 2) (i j : Fin k) : (LO TL).Formula (Fin k) :=
  Relations.formula₂ (show (LO TL).Relations 2 from Sum.inl R) (Term.var i) (Term.var j)
def eqF {k : ℕ} (i j : Fin k) : (LO TL).Formula (Fin k) := Term.equal (Term.var i) (Term.var j)
def posR : (LO TL).Relations 2 := Sum.inl tsPosIn
def negR : (LO TL).Relations 2 := Sum.inl tsNegIn

def nopnF {k : ℕ} (c : Fin k) : (LO TL).Formula (Fin k) :=
  ∼(BoundedFormula.ex (Relations.boundedFormula₂ posR
      (Term.var (Sum.inl c)) (Term.var (Sum.inr 0)) ⊓
    Relations.boundedFormula₂ negR
      (Term.var (Sum.inl c)) (Term.var (Sum.inr 0))))

variable {A : Type} [TL.Structure A] [LinearOrder A]

theorem realize_rel1 {k : ℕ} (R : TL.Relations 1) (i : Fin k) (v : Fin k → A) :
    (rel1 R i).Realize v ↔ RelMap R ![v i] := by
  rw [rel1, Formula.realize_rel₁]; rfl

theorem realize_rel2 {k : ℕ} (R : TL.Relations 2) (i j : Fin k) (v : Fin k → A) :
    (rel2 R i j).Realize v ↔ RelMap R ![v i, v j] := by
  rw [rel2, Formula.realize_rel₂]; rfl

theorem realize_eqF {k : ℕ} (i j : Fin k) (v : Fin k → A) : (eqF i j).Realize v ↔ v i = v j := by
  simp [eqF]

theorem realize_nopnF {k : ℕ} (c : Fin k) (v : Fin k → A) :
    (nopnF c).Realize v ↔ Sem.nopn (v c) := by
  simp only [nopnF, Formula.Realize, BoundedFormula.realize_not, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_rel₂, Sem.nopn, Sem.posI, Sem.negI]
  apply not_congr; apply exists_congr; intro a
  apply and_congr
  · simp; rfl
  · simp; rfl

/-! ## The templates -/

def cit {d : ℕ} (hd : d ≤ 3) (a b : ℕ) : T d := .plus (.char hd a a ⊤) (.char hd b b ⊤)

def chr (a : ℕ) {d : ℕ} (hd : d ≤ 3) : T d := .char hd a a ⊤

def sigT {d : ℕ} (hd : d ≤ 3) : T d :=
  .star (.plus (.char hd 8 8 ⊤) (.plus (.char hd 9 9 ⊤) (.plus (.char hd 10 10 ⊤)
    (.plus (.char hd 11 11 ⊤) (.char hd 12 12 ⊤)))))

def FT : T 0 :=
  .comp (cit (by omega) 10 10) (.fold false (by omega) ⊤ (cit (by omega) 8 9)
    (.comp (.star (.comp (cit (by omega) 11 11) (.fold false (by omega) ⊤ (cit (by omega) 8 9) .eps)))
      (.comp (cit (by omega) 12 12) (.fold false (by omega) ⊤ (cit (by omega) 8 9) .eps))))

def clT : T 2 :=
  .plus (.char (by omega) 9 8 (rel2 tsNegIn 0 1)) (.char (by omega) 8 9 (rel2 tsPosIn 0 1))

def term1T (s : ℕ) : T 1 :=
  .comp (sigT (by omega)) (.comp (cit (by omega) s s) (.fold false (by omega) ⊤ clT (sigT (by omega))))

def cond1F (s : ℕ) : (LO TL).Formula (Fin 1) := rel1 (Sem.grpOf s) 0 ⊓ nopnF 0

def K1T (s : ℕ) : T 0 := .fold true (by omega) (cond1F s) (term1T s) .zero

def qaF (b : Bool) (z : Fin 3) : (LO TL).Formula (Fin 3) := if b then eqF 2 z else ⊥
def qbF (b : Bool) (z : Fin 3) : (LO TL).Formula (Fin 3) := if b then ⊥ else eqF 2 z

def qT (b : Bool) (z : Fin 3) : T 3 :=
  .plus (.char (le_refl 3) 9 8 (qaF b z)) (.char (le_refl 3) 8 9 (qbF b z))

def term2T (s : ℕ) (b : Bool) : T 2 :=
  .comp (sigT (by omega)) (.comp (cit (by omega) s s) (.fold false (by omega) ⊤ (qT b 1)
    (.comp (cit (by omega) 11 12) (.fold false (by omega) ⊤ (qT (!b) 0) (sigT (by omega))))))

def cond2F (s : ℕ) : (LO TL).Formula (Fin 2) := if s = 10 then eqF 1 0 else rel2 tsNext 0 1

def K2T (s : ℕ) (b : Bool) : T 0 :=
  .fold true (by omega) (rel1 tsStateVar 0) (.fold true (by omega) (cond2F s) (term2T s b) .zero) .zero

def RT : T 0 :=
  .plus (K1T 10) (.plus (K1T 11) (.plus (K1T 12) (.plus (K2T 10 false) (.plus (K2T 10 true)
    (.plus (K2T 11 false) (K2T 11 true))))))

def r1T : T 0 := .comp (chr 13 (by omega)) (.comp FT (chr 13 (by omega)))
def r2T : T 0 := .comp (chr 13 (by omega)) (.comp (.plus RT (chr 14 (by omega))) (chr 13 (by omega)))

def rawsT : List Tok → T 0
  | [] => .raw .boundMark
  | [t] => .raw t
  | t :: l => .seq (.raw t) (rawsT l)

def letToks : List Tok :=
  [8, 9, 10, 11, 12, 13, 14].flatMap fun n => .letMark :: numToks .letter n

def Pt : List Tok := letToks ++ [.cqMark, .atomMark]
def Mt : List Tok := [.srcMark, .digit .srcVar false, .tgtMark, .digit .tgtVar true, .atomMark]
def St : List Tok := [.srcMark, .digit .srcVar true, .digit .srcVar false, .tgtMark,
  .digit .tgtVar true, .digit .tgtVar true, .boundMark, .digit .bound true]

def T0 : T 0 := .seq (rawsT Pt) (.seq r1T (.seq (rawsT Mt) (.seq r2T (rawsT St))))

/-! ## Regular expressions of the templates -/

variable (els : List A)

theorem reg_cit {d : ℕ} (hd : d ≤ 3) (a b : ℕ) (w : Fin 3 → A) :
    reg els (cit hd a b) w = item a b := by
  simp [cit, reg, letter, item]

theorem reg_chr (a : ℕ) {d : ℕ} (hd : d ≤ 3) (w : Fin 3 → A) :
    reg els (chr a hd) w = .char a := by
  simp [chr, reg, letter]

theorem reg_sigT {d : ℕ} (hd : d ≤ 3) (w : Fin 3 → A) : reg els (sigT hd) w = sigStar := by
  simp [sigT, reg, letter, sigStar, sigma]

theorem range_top {d : ℕ} (hd : d < 3) (w : Fin 3 → A) :
    range els hd (⊤ : (LO TL).Formula (Fin (d + 1))) w = els := by
  simp [range]

theorem opRE_false : opRE false = RegularExpression.comp := rfl
theorem opRE_true : opRE true = RegularExpression.plus := rfl

theorem reg_FT (w : Fin 3 → A) : reg els FT w = Sem.regF els := by
  simp [FT, reg, reg_cit, range_top, opRE_false, Sem.regF]

theorem castW_apply {d : ℕ} (h : d ≤ 3) (w : Fin 3 → A) (i : Fin d) :
    castW h w i = w (Fin.castLE h i) := rfl

theorem upd_ne {d : ℕ} (hd : d < 3) (w : Fin 3 → A) (p : A) (j : Fin 3) (hj : j.val ≠ d) :
    upd hd w p j = w j := by
  simp only [upd]
  rw [Function.update_of_ne]
  intro h; rw [h] at hj; simp at hj

theorem upd_eq {d : ℕ} (hd : d < 3) (w : Fin 3 → A) (p : A) (j : Fin 3) (hj : j.val = d) :
    upd hd w p j = p := by
  have : j = ⟨d, hd⟩ := Fin.ext hj
  subst this; exact upd_apply_self hd w p

theorem ite_iff {α : Type} {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) (a b : α) :
    (if P then a else b) = (if Q then a else b) := by
  by_cases hq : Q
  · rw [if_pos (h.mpr hq), if_pos hq]
  · rw [if_neg (fun hp => hq (h.mp hp)), if_neg hq]

theorem reg_clT (w : Fin 3 → A) :
    reg els clT w = item (Sem.clA (w 0) (w 1)) (Sem.clB (w 0) (w 1)) := by
  simp only [clT, reg, item, Sem.clA, Sem.clB, letter]
  have h1 : (rel2 tsNegIn 0 1).Realize (castW (by omega : 2 ≤ 3) w) ↔ Sem.negI (w 0) (w 1) := by
    rw [realize_rel2]; rfl
  have h2 : (rel2 tsPosIn 0 1).Realize (castW (by omega : 2 ≤ 3) w) ↔ Sem.posI (w 0) (w 1) := by
    rw [realize_rel2]; rfl
  rw [ite_iff h1, ite_iff h2]

theorem reg_term1 (s : ℕ) (w : Fin 3 → A) : reg els (term1T s) w = Sem.term1 els s (w 0) := by
  simp only [term1T, reg, reg_sigT, reg_cit, range_top, opRE_false, reg_clT, Sem.term1]
  congr 3
  all_goals (funext p; rw [upd_ne _ w p 0 (by simp), upd_eq _ w p 1 (by simp)])

theorem reg_K1 (s : ℕ) (w : Fin 3 → A) : reg els (K1T s) w = Sem.K1 els s := by
  simp only [K1T, reg, opRE_true, reg_term1, Sem.K1]
  congr 1
  · simp only [range]
    apply List.filter_congr
    intro c _
    rw [decide_eq_decide, cond1F, Formula.realize_inf, realize_rel1, realize_nopnF]
    simp only [castW_apply]
    rw [upd_eq _ w c _ (by simp)]
  all_goals (funext c; rw [upd_eq _ w c 0 (by simp)])

theorem reg_qT (b : Bool) (z : Fin 3) (w : Fin 3 → A) :
    reg els (qT b z) w = item (Sem.qA b (w z) (w 2)) (Sem.qB b (w z) (w 2)) := by
  simp only [qT, reg, item, Sem.qA, Sem.qB, letter]
  have he : (eqF (2 : Fin 3) z).Realize (castW (le_refl 3) w) ↔ w 2 = w z := by
    rw [realize_eqF]; rfl
  cases b
  · have h1 : (qaF false z).Realize (castW (le_refl 3) w) ↔ False := by simp [qaF]
    have h2 : (qbF false z).Realize (castW (le_refl 3) w) ↔ w 2 = w z := by simp only [qbF]; exact he
    rw [ite_iff h1, ite_iff h2]
    simp
  · have h1 : (qaF true z).Realize (castW (le_refl 3) w) ↔ w 2 = w z := by simp only [qaF]; exact he
    have h2 : (qbF true z).Realize (castW (le_refl 3) w) ↔ False := by simp [qbF]
    rw [ite_iff h1, ite_iff h2]
    simp

theorem reg_term2 (s : ℕ) (b : Bool) (w : Fin 3 → A) :
    reg els (term2T s b) w = Sem.term2 els s b (w 0) (w 1) := by
  simp only [term2T, reg, reg_sigT, reg_cit, range_top, opRE_false, reg_qT, Sem.term2]
  congr
  all_goals (funext p; first
    | rw [upd_ne _ w p 1 (by simp), upd_eq _ w p 2 (by simp)]
    | rw [upd_ne _ w p 0 (by simp), upd_eq _ w p 2 (by simp)])

theorem reg_K2 (s : ℕ) (hs : s = 10 ∨ s = 11) (b : Bool) (w : Fin 3 → A) :
    reg els (K2T s b) w = Sem.K2 els s b := by
  simp only [K2T, reg, opRE_true, reg_term2, Sem.K2]
  congr 1
  · simp only [range]
    apply List.filter_congr
    intro x _
    rw [decide_eq_decide, realize_rel1]
    simp only [castW_apply]
    rw [upd_eq _ w x _ (by simp)]
  · funext x
    congr 1
    · simp only [range]
      apply List.filter_congr
      intro z _
      rw [decide_eq_decide, Sem.cond2]
      rcases hs with rfl | rfl
      · rw [cond2F, if_pos rfl, realize_eqF]
        simp [castW, upd, Function.update_apply, Fin.ext_iff]
      · rw [cond2F, if_neg (by decide), realize_rel2]
        simp [castW, upd, Function.update_apply, Fin.ext_iff]
    all_goals (funext z; rw [upd_eq _ _ z 1 (by simp), upd_ne _ _ z 0 (by simp),
      upd_eq _ w x 0 (by simp)])

theorem reg_RT (w : Fin 3 → A) : reg els RT w = Sem.regR els := by
  simp only [RT, reg, reg_K1, reg_K2 els 10 (Or.inl rfl), reg_K2 els 11 (Or.inr rfl), Sem.regR]

theorem reg_r1T (w : Fin 3 → A) : reg els r1T w = Gadget.r1 (Sem.regF els) := by
  simp only [r1T, reg, reg_chr, reg_FT, Gadget.r1]

theorem reg_r2T (w : Fin 3 → A) : reg els r2T w = Gadget.r2 (Sem.regR els) := by
  simp only [r2T, reg, reg_chr, reg_RT, Gadget.r2]

end Inst
