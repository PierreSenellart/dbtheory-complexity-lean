import Proof.Mem.Intf

/-!
# The kernel, first-order shaped

The conditions of `PD.Psi`, written with quantifiers over positions and the predicates of an
interface only.
-/

set_option linter.unusedSectionVars false

namespace Mem

open Problem

variable {W : Type}

namespace Intf

variable (I : Intf W)

/-! ### Positional sides -/

def SlotP (h : W) (F : W → Prop) (p : W) : Prop := ∃ s, I.ial h s ∧ F s ∧ I.iarg s p

def RelP (h : W) (F : W → Prop) (p : W) : Prop := I.SlotP h F p ∨ I.itl h p

/-- Homomorphisms between block sides. -/
def HomP (h1 : W) (F1 : W → Prop) (h2 : W) (F2 : W → Prop) (H : W → W → Prop) : Prop :=
  (∀ p p' w w', I.RelP h1 F1 p → I.RelP h1 F1 p' → I.same p p' → H p w → H p' w' → I.same w w') ∧
  (∀ p, I.SlotP h1 F1 p → ∃ w, H p w) ∧
  (∀ p, I.itl h1 p → ∃ w, H p w) ∧
  (∀ s, I.ial h1 s → F1 s → ∃ t, I.ial h2 t ∧ F2 t ∧ I.same s t ∧ I.AritEq s t ∧
    ∀ b b', I.iarg s b → I.iarg t b' → I.aeq b b' → ∀ w, H b w → I.same w b') ∧
  I.TupEq h1 h2 ∧
  (∀ t t', I.itl h1 t → I.itl h2 t' → I.teq t t' → ∀ w, H t w → I.same w t')

/-- Surjectivity of an endomorphism of a block side. -/
def SurjP (h : W) (F : W → Prop) (H : W → W → Prop) : Prop :=
  ∀ w, I.SlotP h F w → ∃ s, I.SlotP h F s ∧ ∃ w', H s w' ∧ I.same w' w

/-- No two atom positions of `F` carry the same atom. -/
def NoDupP (h : W) (F : W → Prop) : Prop :=
  ∀ s s', I.ial h s → F s → I.ial h s' → F s' → I.same s s' → I.AritEq s s' →
    (∀ b b', I.iarg s b → I.iarg s' b' → I.aeq b b' → I.same b b') → s = s'

/-- Renamings of positions of the candidate. -/
def RenP (hq : W) (rs : W → W → Prop) : Prop :=
  (∀ s w, rs s w → I.QArg hq w) ∧
  (∀ s s' w w', rs s w → rs s' w' → I.same s s' → I.same w w') ∧
  (∀ s s' w w', rs s w → rs s' w' → I.same w w' → I.same s s') ∧
  (∀ s s' w, rs s w → I.same s s' → rs s' w) ∧
  (∀ s w w', rs s w → I.QArg hq w' → I.same w w' → rs s w')

def RsAnsP (hq hc : W) (rs : W → W → Prop) : Prop :=
  I.TupEq hc hq ∧ ∀ t t', I.itl hc t → I.itl hq t' → I.teq t t' → ∃ w, rs t w ∧ I.same w t'

/-- Hits of the renamed candidate. -/
def HitP (rs : W → W → Prop) (a t : W) : Prop :=
  I.same a t ∧ I.AritEq a t ∧
    ∀ b b', I.iarg a b → I.iarg t b' → I.aeq b b' → ∃ w, rs b w ∧ I.same w b'

/-! ### Represented queries -/

def OccR (r : Rep W) (o : Occ W) : Prop := r.At o.1 o.2.1 ∧ ∃ t, r.Tm o.1 o.2.1 t ∧ I.iarg t o.2.2

/-- Well-formedness of a representation. -/
def RepOK (hq : W) (r : Rep W) : Prop :=
  (∀ a1 a2, r.At a1 a2 → ∃ t, r.Tm a1 a2 t ∧ I.Annot hq t) ∧
  (∀ a1 a2 t t', r.At a1 a2 → r.Tm a1 a2 t → r.Tm a1 a2 t' → t = t') ∧
  (∀ o, I.OccR r o → r.VE o o) ∧
  (∀ o o', I.OccR r o → I.OccR r o' → r.VE o o' → r.VE o' o) ∧
  (∀ o o' o'', I.OccR r o → I.OccR r o' → I.OccR r o'' → r.VE o o' → r.VE o' o'' → r.VE o o'') ∧
  (∀ t, I.itl hq t → ∃ o, I.OccR r o ∧ r.Ans t o) ∧
  (∀ t, I.itl hq t → ∀ o, r.Ans t o → I.OccR r o) ∧
  (∀ t, I.itl hq t → ∀ o o', r.Ans t o → r.Ans t o' → r.VE o o') ∧
  (∀ t t', I.itl hq t → I.itl hq t' → t ≠ t' → ∀ o o', r.Ans t o → r.Ans t' o' → ¬ r.VE o o') ∧
  (∀ a1 a2 a1' a2', r.At a1 a2 → r.At a1' a2' → (a1, a2) ≠ (a1', a2') →
    ¬ ∃ t t', r.Tm a1 a2 t ∧ r.Tm a1' a2' t' ∧ I.same t t' ∧ I.AritEq t t' ∧
      ∀ b b', I.iarg t b → I.iarg t' b' → I.aeq b b' → r.VE (a1, a2, b) (a1', a2', b'))

/-- Homomorphisms from a representation to a block. -/
def HomR (hq : W) (r : Rep W) (h2 : W) (H : Occ W → W → Prop) : Prop :=
  (∀ o o' w w', I.OccR r o → I.OccR r o' → r.VE o o' → H o w → H o' w' → I.same w w') ∧
  (∀ o, I.OccR r o → ∃ w, H o w) ∧
  (∀ a1 a2, r.At a1 a2 → ∃ tm, r.Tm a1 a2 tm ∧ ∃ t, I.ial h2 t ∧ I.same tm t ∧ I.AritEq tm t ∧
    ∀ b b', I.iarg tm b → I.iarg t b' → I.aeq b b' → ∀ w, H (a1, a2, b) w → I.same w b') ∧
  I.TupEq hq h2 ∧
  (∀ t t', I.itl hq t → I.itl h2 t' → I.teq t t' → ∀ o, r.Ans t o → ∀ w, H o w → I.same w t')

/-- Endomorphisms of a representation, with valid targets. -/
def HomRR (hq : W) (r : Rep W) (N : Occ W → Occ W → Prop) : Prop :=
  (∀ o w, N o w → I.OccR r w) ∧
  (∀ o o' w w', I.OccR r o → I.OccR r o' → r.VE o o' → N o w → N o' w' → r.VE w w') ∧
  (∀ o, I.OccR r o → ∃ w, N o w) ∧
  (∀ a1 a2, r.At a1 a2 → ∃ tm, r.Tm a1 a2 tm ∧ ∃ a1' a2' tm', r.At a1' a2' ∧ r.Tm a1' a2' tm' ∧
    I.same tm tm' ∧ I.AritEq tm tm' ∧
    ∀ b b', I.iarg tm b → I.iarg tm' b' → I.aeq b b' → ∀ w, N (a1, a2, b) w →
      r.VE w (a1', a2', b')) ∧
  (∀ t, I.itl hq t → ∀ o o', r.Ans t o → r.Ans t o' → ∀ w, N o w → r.VE w o')

def SurjR (r : Rep W) (N : Occ W → Occ W → Prop) : Prop :=
  ∀ w, I.OccR r w → ∃ s, I.OccR r s ∧ ∃ w', N s w' ∧ r.VE w' w

/-- Renamings of a representation. -/
def RenR (hq : W) (r : Rep W) (Rho : Occ W → W → Prop) : Prop :=
  (∀ o w, Rho o w → I.OccR r o ∧ I.QArg hq w) ∧
  (∀ o o' w w', Rho o w → Rho o' w' → r.VE o o' → I.same w w') ∧
  (∀ o o' w w', Rho o w → Rho o' w' → I.same w w' → r.VE o o') ∧
  (∀ o o' w, Rho o w → I.OccR r o' → r.VE o o' → Rho o' w) ∧
  (∀ o w w', Rho o w → I.QArg hq w' → I.same w w' → Rho o w')

def RhoAnsR (hq : W) (r : Rep W) (Rho : Occ W → W → Prop) : Prop :=
  ∀ t, I.itl hq t → ∀ o, r.Ans t o → ∃ w, Rho o w ∧ I.same w t

def HitR (r : Rep W) (Rho : Occ W → W → Prop) (a1 a2 t : W) : Prop :=
  ∃ tm, r.Tm a1 a2 tm ∧ I.same tm t ∧ I.AritEq tm t ∧
    ∀ b b', I.iarg tm b → I.iarg t b' → I.aeq b b' → ∃ w, Rho (a1, a2, b) w ∧ I.same w b'

/-! ### Cardinalities -/

/-- The four relations of an injection between tagged sets. -/
structure Inj4 (W : Type) where
  f00 : W → W → Prop
  f01 : W → W → W → Prop
  f10 : W → W → Prop
  f11 : W → W → W → Prop

def InS0 (hq hc : W) (c1 c2 : W → Prop) (rs : W → W → Prop) (t : W) : Prop :=
  I.ial hq t ∧ c1 t ∧ ¬ ∃ a, I.ial hc a ∧ c2 a ∧ I.HitP rs a t
def InS1 (hq hc : W) (c1 c2 : W → Prop) (rs : W → W → Prop) (a : W) : Prop :=
  I.ial hc a ∧ c2 a ∧ ¬ ∃ t, I.ial hq t ∧ c1 t ∧ I.HitP rs a t
def InT0 (hq : W) (c1 : W → Prop) (r : Rep W) (Rho : Occ W → W → Prop) (t : W) : Prop :=
  I.ial hq t ∧ c1 t ∧ ¬ ∃ a1 a2, r.At a1 a2 ∧ I.HitR r Rho a1 a2 t
def InT1 (hq : W) (c1 : W → Prop) (r : Rep W) (Rho : Occ W → W → Prop) (a1 a2 : W) : Prop :=
  r.At a1 a2 ∧ ¬ ∃ t, I.ial hq t ∧ c1 t ∧ I.HitR r Rho a1 a2 t

/-- An injection from the first symmetric difference into the second. -/
def InjP (hq hc : W) (c1 c2 : W → Prop) (rs : W → W → Prop) (r : Rep W)
    (Rho : Occ W → W → Prop) (F : Inj4 W) : Prop :=
  -- totality
  (∀ t, I.InS0 hq hc c1 c2 rs t →
    (∃ t', I.InT0 hq c1 r Rho t' ∧ F.f00 t t') ∨ (∃ a1 a2, I.InT1 hq c1 r Rho a1 a2 ∧ F.f01 t a1 a2)) ∧
  (∀ t, I.InS1 hq hc c1 c2 rs t →
    (∃ t', I.InT0 hq c1 r Rho t' ∧ F.f10 t t') ∨ (∃ a1 a2, I.InT1 hq c1 r Rho a1 a2 ∧ F.f11 t a1 a2)) ∧
  -- functionality
  (∀ t, I.InS0 hq hc c1 c2 rs t → (∀ y y', F.f00 t y → F.f00 t y' → y = y') ∧
    (∀ y a1 a2, F.f00 t y → ¬ F.f01 t a1 a2) ∧
    (∀ a1 a2 a1' a2', F.f01 t a1 a2 → F.f01 t a1' a2' → a1 = a1' ∧ a2 = a2')) ∧
  (∀ t, I.InS1 hq hc c1 c2 rs t → (∀ y y', F.f10 t y → F.f10 t y' → y = y') ∧
    (∀ y a1 a2, F.f10 t y → ¬ F.f11 t a1 a2) ∧
    (∀ a1 a2 a1' a2', F.f11 t a1 a2 → F.f11 t a1' a2' → a1 = a1' ∧ a2 = a2')) ∧
  -- injectivity
  (∀ t t' y, I.InS0 hq hc c1 c2 rs t → I.InS0 hq hc c1 c2 rs t' → F.f00 t y → F.f00 t' y → t = t') ∧
  (∀ t t' y, I.InS1 hq hc c1 c2 rs t → I.InS1 hq hc c1 c2 rs t' → F.f10 t y → F.f10 t' y → t = t') ∧
  (∀ t t' y, I.InS0 hq hc c1 c2 rs t → I.InS1 hq hc c1 c2 rs t' → F.f00 t y → ¬ F.f10 t' y) ∧
  (∀ t t' a1 a2, I.InS0 hq hc c1 c2 rs t → I.InS0 hq hc c1 c2 rs t' → F.f01 t a1 a2 →
    F.f01 t' a1 a2 → t = t') ∧
  (∀ t t' a1 a2, I.InS1 hq hc c1 c2 rs t → I.InS1 hq hc c1 c2 rs t' → F.f11 t a1 a2 →
    F.f11 t' a1 a2 → t = t') ∧
  (∀ t t' a1 a2, I.InS0 hq hc c1 c2 rs t → I.InS1 hq hc c1 c2 rs t' → F.f01 t a1 a2 →
    ¬ F.f11 t' a1 a2)

/-! ### The instance and the candidate -/

def InLP (hq h : W) : Prop :=
  I.TupEq h hq ∧
  (∀ t t', I.itl h t → I.itl h t' → I.same t t' → I.teq t t') ∧
  (∀ t, I.itl h t → ∃ s b, I.ial h s ∧ I.iarg s b ∧ I.same b t) ∧
  (∀ s, I.ial h s → ∃ t, I.Annot hq t ∧ I.same s t ∧ I.AritEq s t)

def BaseP (hq hc : W) : Prop :=
  I.InLP hq hq ∧
  (∀ s s', I.Annot hq s → I.Annot hq s' → I.same s s' → I.AritEq s s') ∧
  (∀ e, I.ip e ∨ I.inn e → I.TupEq e hq) ∧
  I.InLP hq hc

/-! ### The kernel -/

/-- The third block, with the four relations of the injection. -/
structure R3' (W : Type) where
  Hn : W → Occ W → W → Prop
  N : Occ W → Occ W → Prop
  F : Inj4 W

def PsiFO (hq hc : W) (r1 : R1 W) (r2 : R2 W) (r3 : R3' W) : Prop :=
  I.BaseP hq hc ∧
  (I.NoDupP hq r1.c1 ∧ I.NoDupP hc r1.c2 ∧
    I.HomP hq (fun _ => True) hq r1.c1 r1.h1 ∧ I.HomP hc (fun _ => True) hc r1.c2 r1.h2 ∧
    (∀ e, I.ip e → I.HomP hc (fun _ => True) e (fun _ => True) (r1.hp e)) ∧
    I.HomP hc (fun _ => True) hq (fun _ => True) r1.hcq ∧
    I.RenP hq r1.rs ∧ I.RsAnsP hq hc r1.rs) ∧
  ((I.HomP hq r1.c1 hq r1.c1 r2.e1 → I.SurjP hq r1.c1 r2.e1) ∧
    (I.HomP hc r1.c2 hc r1.c2 r2.e2 → I.SurjP hc r1.c2 r2.e2) ∧
    (∀ e, I.inn e → ¬ I.HomP hc (fun _ => True) e (fun _ => True) (r2.hn e))) ∧
  ((¬ I.RepOK hq r2.rep ∨ (∃ e, I.ip e ∧ ¬ I.HomR hq r2.rep e (r2.Hp e)) ∨
      ¬ I.HomR hq r2.rep hq r2.Hc ∨ ¬ I.RenR hq r2.rep r2.Rho ∨ ¬ I.RhoAnsR hq r2.rep r2.Rho) ∨
    ((∃ e, I.inn e ∧ I.HomR hq r2.rep e (r3.Hn e)) ∨
      (I.HomRR hq r2.rep r3.N ∧ ¬ I.SurjR r2.rep r3.N) ∨
      I.InjP hq hc r1.c1 r1.c2 r1.rs r2.rep r2.Rho r3.F))

end Intf

end Mem
