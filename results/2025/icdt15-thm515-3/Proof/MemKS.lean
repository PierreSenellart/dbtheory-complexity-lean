import Proof.MemFOS

/-!
# The kernel of the `Σ₃` definition, semantically

`KS w r₁ r₂ r₃`: the first-order kernel, as a predicate over the positions of the
word `w` and the relations guessed in the three rounds.
-/

open Problem

namespace PF

namespace MK

open WPos MP MS MF

variable {w : List Spec.Tok}

/-! ### The objects read from the word -/

/-- The answer positions of `q`. -/
def HeadQ (p : Pos w) : Prop := ∃ e, FirstItemOf 0 e ∧ HeadOf p e
/-- The answer positions of `q'`. -/
def HeadC (p : Pos w) : Prop := ∃ e, FirstItemOf 1 e ∧ HeadOf p e
/-- The atoms of `q`. -/
def QAtom (d : Pos w) : Prop := ∃ e, FirstItemOf 0 e ∧ AtomList d e
/-- The atoms of `q'`. -/
def CAtom (d : Pos w) : Prop := ∃ e, FirstItemOf 1 e ∧ AtomList d e
/-- Positive and negative examples. -/
def PItem (e : Pos w) : Prop := ItemOf 2 e
def NItem (e : Pos w) : Prop := ItemOf 3 e
/-- Atoms whose relation symbol occurs in `(q, E)`. -/
def SymOcc (a : Pos w) : Prop := QAtom a ∨ ∃ e, (PItem e ∨ NItem e) ∧ AtomList a e

/-- The family of the atoms given by the lists `A`. -/
def diagFam (A : Pos w → Prop) : Fam w := ⟨A, fun s a => a = s, fun _ j t => t = (j, j)⟩

/-- The families of a CQ given by its kept atoms of `C` and slots. -/
def qFams (rc del sl : Pos w → Prop) (src : Pos w → Pos w → Prop) (arg : Pos w → Pos w → Tm w → Prop) :
    List (Fam w) :=
  [diagFam fun d => rc d ∧ ¬ del d, ⟨sl, src, arg⟩]

section Kernel

variable (off ix : Pos w → Pos w → Prop)

/-- Every term of an atom of `Fs` is the image of a term of an atom of `Fs`. -/
def Surj (Fs : List (Fam w)) (M : Tm w → Tm w → Prop) : Prop :=
  ∀ F ∈ Fs, ∀ s a j t, F.mem s → F.src s a → ArgOf j a → F.trm s j t →
    ∃ F' ∈ Fs, ∃ s' a' j' t' u, F'.mem s' ∧ F'.src s' a' ∧ ArgOf j' a' ∧ F'.trm s' j' t' ∧
      M t' u ∧ TEq off u t

/-- A representation of a CQ relative to `C`. -/
def RepOK (rc del sl : Pos w → Prop) (src : Pos w → Pos w → Prop)
    (arg : Pos w → Pos w → Tm w → Prop) : Prop :=
  (∀ d, del d → rc d) ∧ (∀ s, sl s → ∃ a, src s a) ∧ (∀ s a a', src s a → src s a' → a = a') ∧
  (∀ s a, src s a → sl s ∧ SymOcc a) ∧ (∀ s a j, sl s → src s a → ArgOf j a → ∃ t, arg s j t) ∧
  (∀ s j t t', arg s j t → arg s j t' → t = t')

/-- The answer variables of `q` occur in the represented CQ. -/
def Safe (rc del sl : Pos w → Prop) (src : Pos w → Pos w → Prop)
    (arg : Pos w → Pos w → Tm w → Prop) : Prop :=
  ∀ p, HeadQ p → (∃ d j, (rc d ∧ ¬ del d) ∧ ArgOf j d ∧ NumEqS off j p) ∨
    ∃ s a j t, sl s ∧ src s a ∧ ArgOf j a ∧ arg s j t ∧ TEq off t (p, p)

/-- An injection from `del ⊎ sl` to `del' ⊎ sl'` which is not onto. -/
def InjOK (dom cod : Bool × Pos w → Prop) (I : Bool × Pos w → Bool × Pos w → Prop) : Prop :=
  (∀ x, dom x → ∃ y, cod y ∧ I x y) ∧
  (∀ x y y', dom x → cod y → cod y' → I x y → I x y' → y = y') ∧
  (∀ x x' y, dom x → dom x' → cod y → I x y → I x' y → x = x') ∧
  ∃ y, cod y ∧ ∀ x, dom x → ¬ I x y

/-- A subset of positions, tagged. -/
def tagged (a b : Pos w → Prop) : Bool × Pos w → Prop := fun x => if x.1 then b x.2 else a x.2

end Kernel

/-- The relations guessed in the first round. -/
structure R₁ (w : List Spec.Tok) where
  off : Pos w → Pos w → Prop
  ix : Pos w → Pos w → Prop
  rc : Pos w → Prop
  hc : Tm w → Tm w → Prop
  del : Pos w → Prop
  sl : Pos w → Prop
  src : Pos w → Pos w → Prop
  arg : Pos w → Pos w → Tm w → Prop
  mqc : Tm w → Tm w → Prop
  mcq : Tm w → Tm w → Prop
  fp : Pos w → Tm w → Tm w → Prop

/-- The relations of the second round. -/
structure R₂ (w : List Spec.Tok) where
  ec : Tm w → Tm w → Prop
  eq' : Tm w → Tm w → Prop
  fn : Pos w → Tm w → Tm w → Prop
  del : Pos w → Prop
  sl : Pos w → Prop
  src : Pos w → Pos w → Prop
  arg : Pos w → Pos w → Tm w → Prop
  inj : Bool × Pos w → Bool × Pos w → Prop
  hp : Pos w → Tm w → Tm w → Prop

/-- The relations of the third round. -/
structure R₃ (w : List Spec.Tok) where
  hn : Pos w → Tm w → Tm w → Prop
  em : Tm w → Tm w → Prop

/-- The families of `q'`, of an example, of `C`. -/
def cFams : List (Fam w) := [diagFam CAtom]
def eFams (e : Pos w) : List (Fam w) := [diagFam fun d => AtomList d e]
def qAtFams : List (Fam w) := [diagFam QAtom]
def CFams (rc : Pos w → Prop) : List (Fam w) := [diagFam rc]

/-- **The kernel.** -/
def KS (r₁ : R₁ w) (r₂ : R₂ w) (r₃ : R₃ w) : Prop :=
  let off := r₁.off
  let ix := r₁.ix
  let Q' := qFams r₁.rc r₁.del r₁.sl r₁.src r₁.arg
  let Q := qFams r₁.rc r₂.del r₂.sl r₂.src r₂.arg
  -- the index relations
  (∀ i k, off i k ↔ IdxStep (fun i => lv w i = 0) (fun i => lv w i ≠ 0) off i k) ∧
  (∀ p k, ix p k ↔ IdxStep (fun p => IsD w 1 p) (fun j => 2 ≤ lv w j) ix p k) ∧
  -- `q` is a CQ, the examples have its arity
  (∀ p p', HeadQ p → HeadQ p' → NumEqS off p p' → p = p') ∧
  (∀ p, HeadQ p → ∃ d j, QAtom d ∧ ArgOf j d ∧ NumEqS off j p) ∧
  (∀ e, PItem e ∨ NItem e → ∀ k, (∃ p, HeadOf p e ∧ ix p k) ↔ (∃ p, HeadQ p ∧ ix p k)) ∧
  -- `q'` is in the language
  (∀ k, (∃ p, HeadC p ∧ ix p k) ↔ (∃ p, HeadQ p ∧ ix p k)) ∧
  (∀ p p', HeadC p → HeadC p' → NumEqS off p p' → p = p') ∧
  (∀ p, HeadC p → ∃ d j, CAtom d ∧ ArgOf j d ∧ NumEqS off j p) ∧
  (∀ d, CAtom d → ∃ a, SymOcc a ∧ SymEqS off ix d a) ∧
  -- `q'` fits
  (∀ e, PItem e → HomS off ix cFams (eFams e) HeadC (fun p => HeadOf p e) (r₁.fp e)) ∧
  (∀ e, NItem e → ¬ HomS off ix cFams (eFams e) HeadC (fun p => HeadOf p e) (r₂.fn e)) ∧
  -- `C` is a core of `q`
  (∀ d, r₁.rc d → QAtom d) ∧
  (∀ d d', r₁.rc d → r₁.rc d' → SymEqS off ix d d' →
    (∀ j j', ArgPairS ix d j d' j' → NumEqS off j j') → d = d') ∧
  HomS off ix qAtFams (CFams r₁.rc) HeadQ HeadQ r₁.hc ∧
  (HomS off ix (CFams r₁.rc) (CFams r₁.rc) HeadQ HeadQ r₂.ec → Surj off (CFams r₁.rc) r₂.ec) ∧
  -- `Q'` is a core equivalent to `q'`
  RepOK r₁.rc r₁.del r₁.sl r₁.src r₁.arg ∧
  HomS off ix Q' cFams HeadQ HeadC r₁.mqc ∧ HomS off ix cFams Q' HeadC HeadQ r₁.mcq ∧
  (HomS off ix Q' Q' HeadQ HeadQ r₂.eq' → Surj off Q' r₂.eq') ∧
  -- no competitor
  (RepOK r₁.rc r₂.del r₂.sl r₂.src r₂.arg →
    InjOK (tagged r₂.del r₂.sl) (tagged r₁.del r₁.sl) r₂.inj →
    ¬ Safe off r₁.rc r₂.del r₂.sl r₂.src r₂.arg ∨
    (∃ e, PItem e ∧ ¬ HomS off ix Q (eFams e) HeadQ (fun p => HeadOf p e) (r₂.hp e)) ∨
    (∃ e, NItem e ∧ HomS off ix Q (eFams e) HeadQ (fun p => HeadOf p e) (r₃.hn e)) ∨
    (HomS off ix Q Q HeadQ HeadQ r₃.em ∧ ¬ Surj off Q r₃.em))

end MK

end PF
