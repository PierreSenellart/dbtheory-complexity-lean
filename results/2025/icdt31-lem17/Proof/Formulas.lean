import Proof.Letter
import DescriptiveComplexity.Problems.Machine.SpaceHard
import DescriptiveComplexity.Relativized

/-! # First-order formulas over ordered machine instances -/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

/-- The input vocabulary: machine instances with a linear order. -/
abbrev Lin : Language := Language.turing.sum Language.order

namespace Fo

abbrev oLe : Lin.Relations 2 := Sum.inr leSymb
abbrev sPosn : Lin.Relations 1 := Sum.inl tmPosn
abbrev sTr : Lin.Relations 1 := Sum.inl tmTr
abbrev sStart : Lin.Relations 1 := Sum.inl tmStart
abbrev sAcc : Lin.Relations 1 := Sum.inl tmAcc
abbrev sBlank : Lin.Relations 1 := Sum.inl tmBlank
abbrev sRight : Lin.Relations 1 := Sum.inl tmRight
abbrev sLe : Lin.Relations 2 := Sum.inl tmLe
abbrev sSrc : Lin.Relations 2 := Sum.inl tmSrc
abbrev sRead : Lin.Relations 2 := Sum.inl tmRead
abbrev sDst : Lin.Relations 2 := Sum.inl tmDst
abbrev sWrite : Lin.Relations 2 := Sum.inl tmWrite
abbrev sInp : Lin.Relations 2 := Sum.inl tmInp

section Builders

variable {α : Type}

def ordF (x y : α) : Lin.Formula α := fo%[x, y] oLe(x, y)
def eqF (x y : α) : Lin.Formula α := fo%[x, y] x ≐ y
def cF (p : Prop) [Decidable p] : Lin.Formula α := if p then ⊤ else ⊥
noncomputable def isMinF (x : α) : Lin.Formula α := fo%[x] ∀ y, ordF⟨x, y⟩

def posnF (x : α) : Lin.Formula α := fo%[x] sPosn(x)
def trF (x : α) : Lin.Formula α := fo%[x] sTr(x)
def startF (x : α) : Lin.Formula α := fo%[x] sStart(x)
def accF (x : α) : Lin.Formula α := fo%[x] sAcc(x)
def blankF (x : α) : Lin.Formula α := fo%[x] sBlank(x)
def rightF (x : α) : Lin.Formula α := fo%[x] sRight(x)
def tleF (x y : α) : Lin.Formula α := fo%[x, y] sLe(x, y)
def srcF (x y : α) : Lin.Formula α := fo%[x, y] sSrc(x, y)
def readF (x y : α) : Lin.Formula α := fo%[x, y] sRead(x, y)
def dstF (x y : α) : Lin.Formula α := fo%[x, y] sDst(x, y)
def writeF (x y : α) : Lin.Formula α := fo%[x, y] sWrite(x, y)
def inpF (x y : α) : Lin.Formula α := fo%[x, y] sInp(x, y)

noncomputable def minPosF (x : α) : Lin.Formula α :=
  fo%[x] posnF⟨x⟩ ∧ ∀ q, posnF⟨q⟩ → tleF⟨x, q⟩

noncomputable def succPosF (p q : α) : Lin.Formula α :=
  fo%[p, q] posnF⟨p⟩ ∧ posnF⟨q⟩ ∧ tleF⟨p, q⟩ ∧ ¬ p ≐ q ∧
    ∀ r, posnF⟨r⟩ → tleF⟨p, r⟩ → tleF⟨r, q⟩ → r ≐ p ∨ r ≐ q

noncomputable def exMinPosF : Lin.Formula α := fo% ∃ p, minPosF⟨p⟩
noncomputable def exSuccF (p : α) : Lin.Formula α := fo%[p] ∃ q, succPosF⟨p, q⟩

noncomputable def mvRF (q s q' w : α) : Lin.Formula α :=
  fo%[q, s, q', w] ∃ τ, trF⟨τ⟩ ∧ srcF⟨τ, q⟩ ∧ readF⟨τ, s⟩ ∧ dstF⟨τ, q'⟩ ∧ writeF⟨τ, w⟩ ∧ rightF⟨τ⟩

noncomputable def mvLF (q s q' w : α) : Lin.Formula α :=
  fo%[q, s, q', w] ∃ τ, trF⟨τ⟩ ∧ srcF⟨τ, q⟩ ∧ readF⟨τ, s⟩ ∧ dstF⟨τ, q'⟩ ∧ writeF⟨τ, w⟩ ∧
    ¬ rightF⟨τ⟩

noncomputable def initTapeF (p a : α) : Lin.Formula α :=
  fo%[p, a] inpF⟨p, a⟩ ∨ ((∀ b, ¬ inpF⟨p, b⟩) ∧ blankF⟨a⟩)

/-- The machine is well formed and deterministic, and has a start state. -/
noncomputable def guardF : Lin.Formula α :=
  fo% ((∀ a, tleF⟨a, a⟩) ∧ (∀ a b c, tleF⟨a, b⟩ → tleF⟨b, c⟩ → tleF⟨a, c⟩) ∧
      (∀ a b, tleF⟨a, b⟩ → tleF⟨b, a⟩ → a ≐ b) ∧ (∀ a b, tleF⟨a, b⟩ ∨ tleF⟨b, a⟩)) ∧
    (∃ p, posnF⟨p⟩) ∧ (∀ p a b, inpF⟨p, a⟩ → inpF⟨p, b⟩ → a ≐ b) ∧ (∃ b, blankF⟨b⟩) ∧
    (∀ a b, blankF⟨a⟩ → blankF⟨b⟩ → a ≐ b) ∧
    (∀ q q', startF⟨q⟩ → startF⟨q'⟩ → q ≐ q') ∧
    (∀ τ τ' q a, trF⟨τ⟩ → trF⟨τ'⟩ → srcF⟨τ, q⟩ → srcF⟨τ', q⟩ → readF⟨τ, a⟩ → readF⟨τ', a⟩ →
      τ ≐ τ') ∧
    (∀ τ q q', dstF⟨τ, q⟩ → dstF⟨τ, q'⟩ → q ≐ q') ∧
    (∀ τ a a', writeF⟨τ, a⟩ → writeF⟨τ, a'⟩ → a ≐ a') ∧ (∃ q, startF⟨q⟩)

end Builders

section Realize

variable {α A : Type} [Language.turing.Structure A] [LinearOrder A] {v : α → A}


@[simp] theorem realize_ordF {x y : α} : (ordF x y).Realize v ↔ v x ≤ v y := by
  simp [ordF, Formula.realize_rel₂]; rfl
@[simp] theorem realize_eqF {x y : α} : (eqF x y).Realize v ↔ v x = v y := by simp [eqF]
@[simp] theorem realize_cF {p : Prop} [Decidable p] : (cF (α := α) p).Realize v ↔ p := by
  unfold cF; split_ifs with h <;> simp [h]
@[simp] theorem realize_isMinF {x : α} : (isMinF x).Realize v ↔ ∀ a : A, v x ≤ a := by
  rw [isMinF]
  simp only [Formula.realize_iAlls, realize_ordF, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h a => h ![a], fun h i => h (i 0)⟩
@[simp] theorem realize_posnF {x : α} : (posnF x).Realize v ↔ (tmData A).Posn (v x) := by
  simp [posnF, Formula.realize_rel₁]; rfl
@[simp] theorem realize_trF {x : α} : (trF x).Realize v ↔ (tmData A).Tr (v x) := by
  simp [trF, Formula.realize_rel₁]; rfl
@[simp] theorem realize_startF {x : α} : (startF x).Realize v ↔ (tmData A).Start (v x) := by
  simp [startF, Formula.realize_rel₁]; rfl
@[simp] theorem realize_accF {x : α} : (accF x).Realize v ↔ (tmData A).Acc (v x) := by
  simp [accF, Formula.realize_rel₁]; rfl
@[simp] theorem realize_blankF {x : α} : (blankF x).Realize v ↔ (tmData A).Blank (v x) := by
  simp [blankF, Formula.realize_rel₁]; rfl
@[simp] theorem realize_rightF {x : α} : (rightF x).Realize v ↔ (tmData A).Right (v x) := by
  simp [rightF, Formula.realize_rel₁]; rfl
@[simp] theorem realize_tleF {x y : α} : (tleF x y).Realize v ↔ (tmData A).Le (v x) (v y) := by
  simp [tleF, Formula.realize_rel₂]; rfl
@[simp] theorem realize_srcF {x y : α} : (srcF x y).Realize v ↔ (tmData A).Src (v x) (v y) := by
  simp [srcF, Formula.realize_rel₂]; rfl
@[simp] theorem realize_readF {x y : α} : (readF x y).Realize v ↔ (tmData A).Read (v x) (v y) := by
  simp [readF, Formula.realize_rel₂]; rfl
@[simp] theorem realize_dstF {x y : α} : (dstF x y).Realize v ↔ (tmData A).Dst (v x) (v y) := by
  simp [dstF, Formula.realize_rel₂]; rfl
@[simp] theorem realize_writeF {x y : α} : (writeF x y).Realize v ↔ (tmData A).Write (v x) (v y) := by
  simp [writeF, Formula.realize_rel₂]; rfl
@[simp] theorem realize_inpF {x y : α} : (inpF x y).Realize v ↔ (tmData A).Inp (v x) (v y) := by
  simp [inpF, Formula.realize_rel₂]; rfl

@[simp] theorem realize_minPosF {x : α} :
    (minPosF x).Realize v ↔ MinPos (tmData A).Le (tmData A).Posn (v x) := by
  rw [minPosF, MinPos]
  simp only [Formula.realize_inf, realize_posnF, Formula.realize_iAlls, Formula.realize_imp,
    realize_tleF, Sum.elim_inl, Sum.elim_inr]
  exact and_congr_right fun _ => ⟨fun h a ha => h ![a] ha, fun h i hi => h (i 0) hi⟩

@[simp] theorem realize_succPosF {p q : α} :
    (succPosF p q).Realize v ↔ SuccPos (tmData A).Le (tmData A).Posn (v p) (v q) := by
  rw [succPosF, SuccPos]
  simp only [Formula.realize_inf, realize_posnF, realize_tleF, Formula.realize_not,
    Formula.realize_equal, Term.realize_var, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_sup, Sum.elim_inl, Sum.elim_inr]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => ⟨fun h r h1 h2 h3 => h ![r] h1 h2 h3, fun h i => h (i 0)⟩

@[simp] theorem realize_exMinPosF :
    (exMinPosF (α := α)).Realize v ↔ ∃ p, MinPos (tmData A).Le (tmData A).Posn p := by
  rw [exMinPosF]
  simp only [Formula.realize_iExs, realize_minPosF, Sum.elim_inr]
  exact ⟨fun ⟨i, h⟩ => ⟨i 0, h⟩, fun ⟨p, h⟩ => ⟨![p], h⟩⟩

@[simp] theorem realize_exSuccF {p : α} :
    (exSuccF p).Realize v ↔ ∃ q, SuccPos (tmData A).Le (tmData A).Posn (v p) q := by
  rw [exSuccF]
  simp only [Formula.realize_iExs, realize_succPosF, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun ⟨i, h⟩ => ⟨i 0, h⟩, fun ⟨q, h⟩ => ⟨![q], h⟩⟩

@[simp] theorem realize_mvRF {q s q' w : α} :
    (mvRF q s q' w).Realize v ↔ TMP.MvR (tmData A) (v q) (v s) (v q') (v w) := by
  rw [mvRF, TMP.MvR]
  simp only [Formula.realize_iExs, Formula.realize_inf, realize_trF, realize_srcF, realize_readF,
    realize_dstF, realize_writeF, realize_rightF, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun ⟨i, h⟩ => ⟨i 0, h⟩, fun ⟨τ, h⟩ => ⟨![τ], h⟩⟩

@[simp] theorem realize_mvLF {q s q' w : α} :
    (mvLF q s q' w).Realize v ↔ TMP.MvL (tmData A) (v q) (v s) (v q') (v w) := by
  rw [mvLF, TMP.MvL]
  simp only [Formula.realize_iExs, Formula.realize_inf, realize_trF, realize_srcF, realize_readF,
    realize_dstF, realize_writeF, realize_rightF, Formula.realize_not, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun ⟨i, h⟩ => ⟨i 0, h⟩, fun ⟨τ, h⟩ => ⟨![τ], h⟩⟩

@[simp] theorem realize_initTapeF {p a : α} :
    (initTapeF p a).Realize v ↔ (tmData A).InitTape (v p) (v a) := by
  rw [initTapeF, TMData.InitTape]
  simp only [Formula.realize_sup, Formula.realize_inf, realize_inpF, Formula.realize_iAlls,
    Formula.realize_not, realize_blankF, Sum.elim_inl, Sum.elim_inr]
  exact or_congr_right (and_congr_left fun _ => ⟨fun h b => h ![b], fun h i => h (i 0)⟩)

theorem realize_guardF :
    (guardF (α := α)).Realize v ↔ (tmData A).WellFormed ∧ (tmData A).Deterministic ∧ ∃ q, (tmData A).Start q := by
  rw [guardF, TMData.WellFormed, TMData.Deterministic, IsLinOrd]
  simp only [Formula.realize_inf, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_sup, Formula.realize_equal, Term.realize_var,
    realize_tleF, realize_posnF, realize_inpF, realize_blankF, realize_startF, realize_trF,
    realize_srcF, realize_readF, realize_dstF, realize_writeF, Sum.elim_inr,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one, Spec.cons3_two]
  have h2 : ∀ (a b c d : A), (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d finZeroElim))) :
      Fin 4 → A) 2 = c := fun _ _ _ _ => rfl
  have h3 : ∀ (a b c d : A), (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d finZeroElim))) :
      Fin 4 → A) 3 = d := fun _ _ _ _ => rfl
  simp only [h2, h3, and_assoc]

end Realize

end Fo

end Proof
