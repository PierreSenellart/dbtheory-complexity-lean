import Proof.Atoms

/-!
# The languages of the atoms
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Rd

open DescriptiveComplexity FirstOrder Language Structure Enc Fm Spec

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

/-- **The language of an atom**, through an encoding of the states of an automaton. -/
theorem accA_pkg {Q : Type} (N : Aut Q (FL A)) (e : B A) (τ : Q → ST) (co : Q → Option A)
    (hd : ∀ q, DomS (τ q) (cv (co q))) (dec : ST → A → Q)
    (hdec : ∀ s a, (∃ ea, tg e = .atom ea ∧ StOf s ea a (c0 e)) → DomS s a →
      τ (dec s a) = s ∧ cv (co (dec s a)) = a)
    (hof : ∀ q, ∃ ea, tg e = .atom ea ∧ StOf (τ q) ea (cv (co q)) (c0 e))
    (hstepF : ∀ p q (ℓ : FL A), ℓ.Valid →
      ((stepF (τ p) (tagL ℓ) (τ q) (0 : Fin 3) 1 2).Realize ![cv (co p), cv (coL ℓ), cv (co q)] ↔
        N.step p ℓ q))
    (hinit : ∀ q, InitP (A := A) (τ q) ↔ N.init q) (hfin : ∀ q, FinalP (τ q) ↔ N.final q)
    (w : List (B A)) :
    AccA e w ↔ (∀ x ∈ w, CMLetter x) ∧ N.Acc (w.map decLtr) := by
  have hst := hst_of e τ co hd dec hdec hof
  refine accA_sim N e (fun q => stE (τ q) (co q) (hd q)) hst ?_ ?_ ?_ w
  · intro p q x hx
    obtain ⟨h, hxe⟩ := ltrE_decLtr x hx
    rw [← hxe, sstep_stE, decLtr_ltrE]
    exact hstepF p q _ h
  · intro q
    rw [init_iff']
    constructor
    · rintro ⟨-, st, hst', hi⟩
      change Tag.st _ = Tag.st st at hst'
      cases hst'
      exact (hinit q).mp hi
    · intro hi
      exact ⟨(hst _).mpr ⟨q, rfl⟩, τ q, rfl, (hinit q).mpr hi⟩
  · intro q
    rw [final_iff']
    constructor
    · rintro ⟨-, st, hst', hi⟩
      change Tag.st _ = Tag.st st at hst'
      cases hst'
      exact (hfin q).mp hi
    · intro hi
      exact ⟨(hst _).mpr ⟨q, rfl⟩, τ q, rfl, (hfin q).mpr hi⟩

theorem cv_none_of_min {a : A} (h : ∀ z, a ≤ z) : cv none = a := (eq_m0 h).symm

/-! ### The atom `x —K→ y` -/

def kTau : KSt A ⊕ Bool → ST
  | .inl q => .k (tagK q)
  | .inr i => .dd i

def kCo : KSt A ⊕ Bool → Option A
  | .inl q => coK q
  | .inr _ => none

noncomputable def kDec : ST → A → KSt A ⊕ Bool
  | .k q, a => .inl (decK q a)
  | .dd i, _ => .inr i
  | _, _ => .inr false

theorem kTau_dom (q : KSt A ⊕ Bool) : DomS (kTau q) (cv (kCo q)) := by
  rcases q with (_ | _ | _ | m | _ | _ | _ | ⟨y, f1, f2⟩ | _ | _) | i <;>
    simp [kTau, kCo, DomS, usesS, tagK, coK, ValidSP, cv, m0_le]

/-- The element of the atom `x —K→ y`. -/
noncomputable def eK : B A := atE .K (by decide)

theorem accA_K (w : List (B A)) :
    AccA eK w ↔ (∀ x ∈ w, CMLetter x) ∧ (KFull (IsLinOrd (WTLe (A := A)))).Acc (w.map decLtr) := by
  refine accA_pkg _ _ kTau kCo kTau_dom kDec ?_ ?_ ?_ ?_ ?_ w
  · rintro s a ⟨ea, he, hst⟩ hd
    change Tag.atom .K = Tag.atom ea at he
    cases he
    rcases s with _ | q | i | _ | _ | _ | _ | _ <;> simp only [StOf] at hst
    · rcases q with _ | _ | _ | _ | _ | _ | _ | ⟨f1, f2⟩ | _ | _ <;>
        simp_all [kDec, kTau, kCo, decK, tagK, coK, DomS, usesS, cv_none_of_min, cv] <;>
        exact (eq_m0 hd).symm
    · exact ⟨rfl, cv_none_of_min (by simpa [DomS, usesS] using hd)⟩
  · intro q
    exact ⟨.K, rfl, by rcases q with q | i <;> simp [kTau, StOf]⟩
  · intro p q ℓ _
    rcases p with p | i <;> rcases q with q | j <;> rcases ℓ with c | b | d | _ <;>
      simp only [kTau, kCo, tagL, coL, stepF, KFull, Aut.union, Aut.lift, Aut.single, KAut',
        Formula.realize_bot, Formula.realize_top]
    · exact realize_stepK _ 0 1 2 (m0 A) p c q rfl rfl rfl
    all_goals (try cases i) <;> (try cases j) <;> simp [stepF]
  · rintro (q | i)
    · rcases q <;> simp [kTau, InitP, tagK, KFull, Aut.union, Aut.lift, KAut', KAut]
    · cases i <;> simp [kTau, InitP, KFull, Aut.union, Aut.single]
  · rintro (q | i)
    · rcases q <;> simp [kTau, FinalP, tagK, KFull, Aut.union, Aut.lift, KAut', KAut]
    · cases i <;> simp [kTau, FinalP, KFull, Aut.union, Aut.single]

/-! ### The atoms `x —A*→ x'` and `y' —A*→ y` -/

/-- The automaton of all words. -/
def UFull : Aut Unit (FL A) := Aut.univ fun _ => True

theorem accA_U (a : AT) (ha : a = .U1 ∨ a = .U2) (w : List (B A)) :
    AccA (atE a (by rcases ha with rfl | rfl <;> decide)) w ↔ ∀ x ∈ w, CMLetter x := by
  rw [accA_pkg (UFull (A := A)) _ (fun _ => .u) (fun _ => none) (fun _ => by simp [DomS, usesS, cv, m0_le])
    (fun _ _ => ()) ?_ ?_ ?_ ?_ ?_ w]
  · simp [UFull, Aut.acc_univ]
  · rintro s b ⟨ea, he, hst⟩ hd
    change Tag.atom a = Tag.atom ea at he
    cases he
    rcases ha with rfl | rfl <;> rcases s <;> simp only [StOf] at hst <;>
      exact ⟨rfl, cv_none_of_min (by simpa [DomS, usesS] using hd)⟩
  · intro _
    exact ⟨a, rfl, by rcases ha with rfl | rfl <;> simp [StOf]⟩
  · intro p q ℓ _
    simp [stepF, UFull, Aut.univ]
  · intro _; simp [InitP, UFull, Aut.univ]
  · intro _; simp [FinalP, UFull, Aut.univ]

/-! ### The atoms comparing tiles -/

noncomputable def decF : FT → A → FSt A
  | .init, _ => .init
  | .mid m c, a => .mid m (decC c a)
  | .final, _ => .final

def l0Tau (b : Bool) : (GSt A ⊕ FSt A) ⊕ (Bool ⊕ Bool) → ST
  | .inl (.inl g) => .g b (tagG g)
  | .inl (.inr f) => .f (tagF f)
  | .inr (.inl i) => .c0 b i
  | .inr (.inr i) => .dd i

def l0Co : (GSt A ⊕ FSt A) ⊕ (Bool ⊕ Bool) → Option A
  | .inl (.inl g) => coG g
  | .inl (.inr f) => coF f
  | .inr _ => none

noncomputable def l0Dec : ST → A → (GSt A ⊕ FSt A) ⊕ (Bool ⊕ Bool)
  | .g _ q, a => .inl (.inl (decG q a))
  | .f q, a => .inl (.inr (decF q a))
  | .c0 _ i, _ => .inr (.inl i)
  | .dd i, _ => .inr (.inr i)
  | _, _ => .inr (.inr false)

theorem l0Tau_dom (b : Bool) (q : (GSt A ⊕ FSt A) ⊕ (Bool ⊕ Bool)) :
    DomS (l0Tau b q) (cv (l0Co q)) := by
  rcases q with ((_ | t | t | _) | (_ | ⟨md, c⟩ | _)) | (i | i)
  all_goals try simp [l0Tau, l0Co, DomS, usesS, tagG, coG, tagF, coF, ValidSP, cv, m0_le]
  rcases c <;> simp [tagC, coC, usesC, m0_le]

/-- The element of the atom comparing tiles. -/
noncomputable def eL0 (b : Bool) : B A := atE (.L0 b) (by simp)

theorem accA_L0 (b : Bool) (w : List (B A)) :
    AccA (eL0 b) w ↔ (∀ x ∈ w, CMLetter x) ∧ (LFull0 b).Acc (w.map decLtr) := by
  refine accA_pkg _ _ (l0Tau b) l0Co (l0Tau_dom b) l0Dec ?_ ?_ ?_ ?_ ?_ w
  · rintro s a ⟨ea, he, hst⟩ hd
    change Tag.atom (.L0 b) = Tag.atom ea at he
    cases he
    rcases s with _ | _ | i | q | ⟨b', q⟩ | _ | ⟨b', i⟩ | _ <;> simp only [StOf] at hst
    · exact ⟨rfl, cv_none_of_min (by simpa [DomS, usesS] using hd)⟩
    · rcases q with _ | ⟨md, c⟩ | _
      · exact ⟨rfl, cv_none_of_min (by simpa [DomS, usesS] using hd)⟩
      · rcases c with _ | _ | r | ⟨b'', c'⟩ <;>
          simp_all [l0Dec, l0Tau, l0Co, decF, tagF, coF, decC, tagC, coC, DomS, usesS, usesC, cv] <;>
          exact (eq_m0 hd).symm
      · exact ⟨rfl, cv_none_of_min (by simpa [DomS, usesS] using hd)⟩
    · subst hst
      rcases q <;> simp_all [l0Dec, l0Tau, l0Co, decG, tagG, coG, DomS, usesS, cv] <;>
        exact (eq_m0 hd).symm
    · subst hst
      exact ⟨rfl, cv_none_of_min (by simpa [DomS, usesS] using hd)⟩
  · intro q
    exact ⟨.L0 b, rfl, by rcases q with ((_ | _) | (_ | _)) <;> simp [l0Tau, StOf]⟩
  · intro p q ℓ _
    rcases p with ((p | p) | (i | i)) <;> rcases q with ((q | q) | (j | j)) <;>
      rcases ℓ with c | b' | d | _ <;>
      simp only [l0Tau, l0Co, tagL, coL, stepF, LFull0, Aut.union, Aut.lift, Aut.single,
        Formula.realize_bot, Formula.realize_top, Formula.realize_inf, realize_bc, beq_self_eq_true,
        true_and]
    · exact realize_stepG _ 0 1 2 (m0 A) p c q rfl rfl rfl
    · exact realize_stepFF _ 0 1 2 (m0 A) p c q rfl rfl rfl
    all_goals (try cases i) <;> (try cases j) <;> (try cases b) <;> (try cases b') <;>
      simp [stepF, GAut, FAut]
  · rintro ((q | q) | (i | i))
    · rcases q <;> simp [l0Tau, InitP, tagG, LFull0, Aut.union, Aut.lift, GAut]
    · rcases q <;> simp [l0Tau, InitP, tagF, LFull0, Aut.union, Aut.lift, FAut]
    · cases i <;> simp [l0Tau, InitP, LFull0, Aut.union, Aut.single]
    · cases i <;> simp [l0Tau, InitP, LFull0, Aut.union, Aut.single]
  · rintro ((q | q) | (i | i))
    · rcases q <;> simp [l0Tau, FinalP, tagG, LFull0, Aut.union, Aut.lift, GAut]
    · rcases q <;> simp [l0Tau, FinalP, tagF, LFull0, Aut.union, Aut.lift, FAut]
    · cases i <;> simp [l0Tau, FinalP, LFull0, Aut.union, Aut.single]
    · cases i <;> simp [l0Tau, FinalP, LFull0, Aut.union, Aut.single]

/-! ### The atoms comparing bits -/

def decD : DT → DSt
  | .q0 => .q0 | .q1 => .q1 | .q2 b => .q2 b | .q3 b => .q3 b | .q4 b => .q4 b | .q5 => .q5

def ldTau : (DSt ⊕ FSt A) ⊕ (Bool ⊕ Bool) → ST
  | .inl (.inl q) => .dg (tagD q)
  | .inl (.inr f) => .f (tagF f)
  | .inr (.inl i) => .cD i
  | .inr (.inr i) => .dd i

def ldCo (d : A) : (DSt ⊕ FSt A) ⊕ (Bool ⊕ Bool) → Option A
  | .inl (.inl _) => some d
  | .inl (.inr f) => coF f
  | .inr (.inl _) => some d
  | .inr (.inr _) => none

noncomputable def ldDec : ST → A → (DSt ⊕ FSt A) ⊕ (Bool ⊕ Bool)
  | .dg q, _ => .inl (.inl (decD q))
  | .f q, a => .inl (.inr (decF q a))
  | .cD i, _ => .inr (.inl i)
  | .dd i, _ => .inr (.inr i)
  | _, _ => .inr (.inr false)

theorem ldTau_dom (d : A) (hd : WTDig d) (q : (DSt ⊕ FSt A) ⊕ (Bool ⊕ Bool)) :
    DomS (ldTau q) (cv (ldCo d q)) := by
  rcases q with ((q | (_ | ⟨md, c⟩ | _)) | (i | i))
  all_goals try simp [ldTau, ldCo, DomS, usesS, tagF, coF, ValidSP, cv, m0_le, hd]
  rcases c <;> simp [tagC, coC, usesC, m0_le]

/-- The element of the atom comparing the bits of the digit `d`. -/
noncomputable def eLD (d : A) (hd : WTDig d) : B A := atD d hd

theorem accA_LD (d : A) (hd : WTDig d) (w : List (B A)) :
    AccA (eLD d hd) w ↔ (∀ x ∈ w, CMLetter x) ∧ (LFullD d).Acc (w.map decLtr) := by
  refine accA_pkg _ _ ldTau (ldCo d) (ldTau_dom d hd) ldDec ?_ ?_ ?_ ?_ ?_ w
  · rintro s a ⟨ea, he, hst⟩ hsd
    change Tag.atom .LD = Tag.atom ea at he
    cases he
    rcases s with _ | _ | i | q | _ | q | _ | i <;> simp only [StOf] at hst
    · exact ⟨rfl, cv_none_of_min (by simpa [DomS, usesS] using hsd)⟩
    · rcases q with _ | ⟨md, c⟩ | _
      · exact ⟨rfl, cv_none_of_min (by simpa [DomS, usesS] using hsd)⟩
      · rcases c with _ | _ | r | ⟨b'', c'⟩ <;>
          simp_all [ldDec, ldTau, ldCo, decF, tagF, coF, decC, tagC, coC, DomS, usesS, usesC, cv] <;>
          exact (eq_m0 hsd).symm
      · exact ⟨rfl, cv_none_of_min (by simpa [DomS, usesS] using hsd)⟩
    · refine ⟨by rcases q <;> rfl, ?_⟩
      simp only [ldDec, ldCo, cv, Option.getD_some]
      exact hst.symm
    · exact ⟨rfl, by simp only [ldDec, ldCo, cv, Option.getD_some]; exact hst.symm⟩
  · intro q
    refine ⟨.LD, rfl, ?_⟩
    rcases q with ((_ | _) | (_ | _)) <;> simp [ldTau, ldCo, StOf, cv, eLD, atD] <;> rfl
  · intro p q ℓ _
    rcases p with ((p | p) | (i | i)) <;> rcases q with ((q | q) | (j | j)) <;>
      rcases ℓ with c | b' | e | _ <;>
      simp only [ldTau, ldCo, tagL, coL, stepF, LFullD, Aut.union, Aut.lift, Aut.single,
        Formula.realize_bot, Formula.realize_top, Formula.realize_inf, realize_eq]
    · rw [realize_stepD _ 0 1 (m0 A) d p c q rfl rfl]
      simp only [cv, Option.getD_some, Matrix.cons_val_two, Matrix.cons_val_zero,
        Matrix.tail_cons]
      exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
    · exact realize_stepFF _ 0 1 2 (m0 A) p c q rfl rfl rfl
    all_goals (try cases i) <;> (try cases j) <;>
      simp [stepF, DAut, FAut, cv, eq_comm]
  · rintro ((q | q) | (i | i))
    · rcases q <;> simp [ldTau, InitP, tagD, LFullD, Aut.union, Aut.lift, DAut]
    · rcases q <;> simp [ldTau, InitP, tagF, LFullD, Aut.union, Aut.lift, FAut]
    · cases i <;> simp [ldTau, InitP, LFullD, Aut.union, Aut.single]
    · cases i <;> simp [ldTau, InitP, LFullD, Aut.union, Aut.single]
  · rintro ((q | q) | (i | i))
    · rcases q <;> simp [ldTau, FinalP, tagD, LFullD, Aut.union, Aut.lift, DAut]
    · rcases q <;> simp [ldTau, FinalP, tagF, LFullD, Aut.union, Aut.lift, FAut]
    · cases i <;> simp [ldTau, FinalP, LFullD, Aut.union, Aut.single]
    · cases i <;> simp [ldTau, FinalP, LFullD, Aut.union, Aut.single]

end Rd
