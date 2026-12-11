import Spec
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.PH
import CslibFrontier.Computability.Complexity.Classes.PH.Closure
import CslibFrontier.Computability.Complexity.Classes.PH.Reduction

open Turing.MultiTapeTM Cslib.Complexity Problem

namespace Up

attribute [fun_prop] Spec.enc_q1_polyTime Spec.enc_q2_polyTime Spec.enc_bound_polyTime
  Spec.encCQ_answerVars_polyTime Spec.encCQ_body_polyTime

abbrev encF : Fact ↪ List Bool := encPair encNat (encList encNat)
abbrev encLN : List ℕ ↪ List Bool := encList encNat

def app (V gl : List ℕ) (x : ℕ) : ℕ := if decide (x ∈ V) = true then gl.getD (V.idxOf x) 0 else x

theorem app_pt : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => app p.1.1 p.1.2 p.2)
    (encPair (encPair encLN encLN) encNat) encNat := by
  unfold app
  apply ComputableInPolyTime.ite
  · fun_prop
  · fun_prop
  · fun_prop

def decodeL (n : ℕ) (T : List ℕ) (w : List Bool) : List ℕ :=
  (List.range n).map fun a =>
    T.getD ((List.range T.length).countP fun c => w.getD (T.length * a + c) false) 0

theorem decodeL_pt : ComputableInPolyTime (fun p : ℕ × List ℕ × List Bool => decodeL p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair encLN encBits)) encLN := by
  unfold decodeL; fun_prop

section comp
variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop] theorem app_pt' {V gl : γ → List ℕ} {x : γ → ℕ}
    (hV : ComputableInPolyTime V enc encLN) (hgl : ComputableInPolyTime gl enc encLN)
    (hx : ComputableInPolyTime x enc encNat) :
    ComputableInPolyTime (fun y => app (V y) (gl y) (x y)) enc encNat :=
  app_pt.comp ((hV.prod hgl).prod hx)

@[fun_prop] theorem decodeL_pt' {n : γ → ℕ} {T : γ → List ℕ} {w : γ → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hT : ComputableInPolyTime T enc encLN)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun y => decodeL (n y) (T y) (w y)) enc encLN :=
  decodeL_pt.comp (hn.prod (hT.prod hw))

end comp

def mapF (V gl : List ℕ) (f : Fact) : Fact := (f.1, f.2.map (app V gl))

theorem mapF_inner : ComputableInPolyTime (fun p : ((List ℕ × List ℕ) × Fact) × ℕ => app p.1.1.1 p.1.1.2 p.2)
    (encPair (encPair (encPair encLN encLN) encF) encNat) encNat := by
  fun_prop

theorem mapF_pt : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × Fact => mapF p.1.1 p.1.2 p.2)
    (encPair (encPair encLN encLN) encF) encF := by
  unfold mapF
  have h : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × Fact => p.2.2.map (app p.1.1 p.1.2))
      (encPair (encPair encLN encLN) encF) encLN :=
    ComputableInPolyTime.mapWithInput (by fun_prop) mapF_inner
  exact (ComputableInPolyTime.fst _ _ |>.comp (ComputableInPolyTime.snd _ _)).prod h

section comp
variable {γ : Type} {enc : γ ↪ List Bool}
@[fun_prop] theorem mapF_pt' {V gl : γ → List ℕ} {f : γ → Fact}
    (hV : ComputableInPolyTime V enc encLN) (hgl : ComputableInPolyTime gl enc encLN)
    (hf : ComputableInPolyTime f enc encF) :
    ComputableInPolyTime (fun y => mapF (V y) (gl y) (f y)) enc encF :=
  mapF_pt.comp ((hV.prod hgl).prod hf)
end comp

def homB (V gl : List ℕ) (src dst : List Fact) (ans : List ℕ) : Bool :=
  src.all (fun f => decide (mapF V gl f ∈ dst)) && decide (ans.map (app V gl) = ans)

theorem homB_pt : ComputableInPolyTime
    (fun p : (List ℕ × List ℕ) × (List Fact × List Fact) × List ℕ => homB p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2)
    (encPair (encPair encLN encLN) (encPair (encPair (encList encF) (encList encF)) encLN)) encBool := by
  unfold homB
  fun_prop

def adomL (C : List Fact) : List ℕ := C.flatMap (·.2)

def surjB (V gl : List ℕ) (C : List Fact) : Bool :=
  (adomL C).all (fun v => (adomL C).any (fun u => decide (app V gl u = v)))

theorem surjB_pt : ComputableInPolyTime
    (fun p : (List ℕ × List ℕ) × List Fact => surjB p.1.1 p.1.2 p.2)
    (encPair (encPair encLN encLN) (encList encF)) encBool := by
  unfold surjB adomL
  fun_prop

def vs (q : CQ) : List ℕ := q.answerVars ++ q.body.flatMap (·.2)

theorem vs_pt : ComputableInPolyTime vs Spec.encCQ encLN := by
  unfold vs; fun_prop

def sel (q : CQ) (m : List Bool) : List Fact := selectDistinct q.body m

theorem sel_pt : ComputableInPolyTime (fun p : CQ × List Bool => sel p.1 p.2)
    (encPair Spec.encCQ encBits) (encList encF) := by
  unfold sel
  exact (computableInPolyTime_selectDistinct encF).comp
    (((Spec.encCQ_body_polyTime (ComputableInPolyTime.fst _ _))).prod (ComputableInPolyTime.snd _ _))

section comp
variable {γ : Type} {enc : γ ↪ List Bool}
@[fun_prop] theorem homB_pt' {V gl : γ → List ℕ} {src dst : γ → List Fact} {ans : γ → List ℕ}
    (hV : ComputableInPolyTime V enc encLN) (hgl : ComputableInPolyTime gl enc encLN)
    (hs : ComputableInPolyTime src enc (encList encF)) (hd : ComputableInPolyTime dst enc (encList encF))
    (ha : ComputableInPolyTime ans enc encLN) :
    ComputableInPolyTime (fun y => homB (V y) (gl y) (src y) (dst y) (ans y)) enc encBool :=
  homB_pt.comp ((hV.prod hgl).prod ((hs.prod hd).prod ha))
@[fun_prop] theorem surjB_pt' {V gl : γ → List ℕ} {C : γ → List Fact}
    (hV : ComputableInPolyTime V enc encLN) (hgl : ComputableInPolyTime gl enc encLN)
    (hC : ComputableInPolyTime C enc (encList encF)) :
    ComputableInPolyTime (fun y => surjB (V y) (gl y) (C y)) enc encBool :=
  surjB_pt.comp ((hV.prod hgl).prod hC)
@[fun_prop] theorem vs_pt' {q : γ → CQ} (hq : ComputableInPolyTime q enc Spec.encCQ) :
    ComputableInPolyTime (fun y => vs (q y)) enc encLN := vs_pt.comp hq
@[fun_prop] theorem sel_pt' {q : γ → CQ} {m : γ → List Bool}
    (hq : ComputableInPolyTime q enc Spec.encCQ) (hm : ComputableInPolyTime m enc encBits) :
    ComputableInPolyTime (fun y => sel (q y) (m y)) enc (encList encF) := sel_pt.comp (hq.prod hm)
end comp

/-- The core check: if the decoded map is an endomorphism of the selected facts, it is onto. -/
def coreB (q : CQ) (m u : List Bool) : Bool :=
  !(homB (vs q) (decodeL (vs q).length (vs q) u) (sel q m) (sel q m) q.answerVars) ||
    surjB (vs q) (decodeL (vs q).length (vs q) u) (sel q m)

theorem coreB_pt : ComputableInPolyTime (fun p : (CQ × List Bool) × List Bool => coreB p.1.1 p.1.2 p.2)
    (encPair (encPair Spec.encCQ encBits) encBits) encBool := by
  unfold coreB
  fun_prop

def injB (V gl : List ℕ) : Bool :=
  V.all (fun x => V.all (fun y => decide (x = y) || decide (app V gl x ≠ app V gl y)))

theorem injB_pt : ComputableInPolyTime (fun p : List ℕ × List ℕ => injB p.1 p.2)
    (encPair encLN encLN) encBool := by
  unfold injB; fun_prop

def dd (M : List Fact) : List Fact := selectDistinct M (List.replicate M.length true)

def sdCount (L M : List Fact) : ℕ :=
  (L.filter (fun f => decide (f ∉ M))).length + ((dd M).filter (fun f => decide (f ∉ L))).length

theorem sdCount_pt : ComputableInPolyTime (fun p : List Fact × List Fact => sdCount p.1 p.2)
    (encPair (encList encF) (encList encF)) encUnary := by
  have hdd : ComputableInPolyTime (fun p : List Fact × List Fact => dd p.2)
      (encPair (encList encF) (encList encF)) (encList encF) := by
    unfold dd
    exact (computableInPolyTime_selectDistinct encF).comp
      ((ComputableInPolyTime.snd _ _).prod (by fun_prop))
  unfold sdCount
  fun_prop

def fresh (V : List ℕ) (n : ℕ) : List ℕ := (List.range n).map (fun j => V.sum + 1 + j)

theorem fresh_pt : ComputableInPolyTime (fun p : List ℕ × ℕ => fresh p.1 p.2)
    (encPair encLN encUnary) encLN := by
  unfold fresh; fun_prop

def safeB (q : CQ) : Bool := q.answerVars.all fun x => q.body.any fun f => decide (x ∈ f.2)

def nodupB (l : List ℕ) : Bool :=
  decide ((selectDistinct l (List.replicate l.length true)).length = l.length)

def schemaB (q₁ q₂ : CQ) : Bool :=
  (q₁.body ++ q₂.body).all fun f => (q₁.body ++ q₂.body).all fun g =>
    !(decide (f.1 = g.1)) || decide (f.2.length = g.2.length)

def wfB (x : Instance) : Bool :=
  safeB x.q1 && nodupB x.q1.answerVars && safeB x.q2 && nodupB x.q2.answerVars &&
    schemaB x.q1 x.q2 && decide (x.q1.answerVars.length = x.q2.answerVars.length)

theorem wfB_pt : ComputableInPolyTime wfB Spec.enc encBool := by
  have hn : ComputableInPolyTime nodupB encLN encBool := by
    unfold nodupB
    have := (computableInPolyTime_selectDistinct encNat).comp
      ((ComputableInPolyTime.id' (encIn := encLN)).prod
        (show ComputableInPolyTime (fun l : List ℕ => List.replicate l.length true) encLN encBits
          by fun_prop))
    fun_prop
  have hs : ComputableInPolyTime safeB Spec.encCQ encBool := by unfold safeB; fun_prop
  have hsc : ComputableInPolyTime (fun p : CQ × CQ => schemaB p.1 p.2)
      (encPair Spec.encCQ Spec.encCQ) encBool := by unfold schemaB; fun_prop
  unfold wfB
  fun_prop

def tgt (q₁ q₂ : CQ) : List ℕ := vs q₁ ++ fresh (vs q₁) (vs q₂).length

def o2 (x : Instance) : ℕ := x.q1.body.length + x.q2.body.length
def o3 (x : Instance) : ℕ := o2 x + (vs x.q1).length * (vs x.q1).length
def o4 (x : Instance) : ℕ := o3 x + (vs x.q2).length * (vs x.q2).length
def NN (x : Instance) : ℕ := o4 x + (vs x.q2).length * (tgt x.q1 x.q2).length

def g1l (x : Instance) (w : List Bool) : List ℕ := decodeL (vs x.q1).length (vs x.q1) (w.drop (o2 x))
def g2l (x : Instance) (w : List Bool) : List ℕ := decodeL (vs x.q2).length (vs x.q2) (w.drop (o3 x))
def rl (x : Instance) (w : List Bool) : List ℕ :=
  decodeL (vs x.q2).length (tgt x.q1 x.q2) (w.drop (o4 x))
def m2 (x : Instance) (w : List Bool) : List Bool := w.drop x.q1.body.length

/-- The deterministic part of the verifier. -/
def V0 (p : Instance × List Bool) : Bool :=
  wfB p.1 && homB (vs p.1.q1) (g1l p.1 p.2) p.1.q1.body (sel p.1.q1 p.2) p.1.q1.answerVars &&
  homB (vs p.1.q2) (g2l p.1 p.2) p.1.q2.body (sel p.1.q2 (m2 p.1 p.2)) p.1.q2.answerVars &&
  injB (vs p.1.q2) (rl p.1 p.2) &&
  decide (p.1.q2.answerVars.map (app (vs p.1.q2) (rl p.1 p.2)) = p.1.q1.answerVars) &&
  decide (sdCount (sel p.1.q1 p.2) ((sel p.1.q2 (m2 p.1 p.2)).map (mapF (vs p.1.q2) (rl p.1 p.2)))
    ≤ p.1.bound)

def K1 (p : (Instance × List Bool) × List Bool) : Bool := coreB p.1.1.q1 p.1.2 p.2
def K2 (p : (Instance × List Bool) × List Bool) : Bool := coreB p.1.1.q2 (m2 p.1.1 p.1.2) p.2

section comp
variable {γ : Type} {enc : γ ↪ List Bool}
@[fun_prop] theorem injB_pt' {V gl : γ → List ℕ}
    (hV : ComputableInPolyTime V enc encLN) (hgl : ComputableInPolyTime gl enc encLN) :
    ComputableInPolyTime (fun y => injB (V y) (gl y)) enc encBool := injB_pt.comp (hV.prod hgl)
@[fun_prop] theorem sdCount_pt' {L M : γ → List Fact}
    (hL : ComputableInPolyTime L enc (encList encF)) (hM : ComputableInPolyTime M enc (encList encF)) :
    ComputableInPolyTime (fun y => sdCount (L y) (M y)) enc encUnary := sdCount_pt.comp (hL.prod hM)
@[fun_prop] theorem fresh_pt' {V : γ → List ℕ} {n : γ → ℕ}
    (hV : ComputableInPolyTime V enc encLN) (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun y => fresh (V y) (n y)) enc encLN := fresh_pt.comp (hV.prod hn)
@[fun_prop] theorem coreB_pt' {q : γ → CQ} {m u : γ → List Bool}
    (hq : ComputableInPolyTime q enc Spec.encCQ) (hm : ComputableInPolyTime m enc encBits)
    (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun y => coreB (q y) (m y) (u y)) enc encBool :=
  coreB_pt.comp ((hq.prod hm).prod hu)
@[fun_prop] theorem wfB_pt' {x : γ → Instance} (hx : ComputableInPolyTime x enc Spec.enc) :
    ComputableInPolyTime (fun y => wfB (x y)) enc encBool := wfB_pt.comp hx
end comp

theorem tgt_pt : ComputableInPolyTime (fun p : CQ × CQ => tgt p.1 p.2)
    (encPair Spec.encCQ Spec.encCQ) encLN := by
  unfold tgt; fun_prop

theorem NN_pt : ComputableInPolyTime NN Spec.enc encUnary := by
  have := tgt_pt
  unfold NN o4 o3 o2; fun_prop

theorem o2_pt : ComputableInPolyTime o2 Spec.enc encUnary := by unfold o2; fun_prop
theorem o3_pt : ComputableInPolyTime o3 Spec.enc encUnary := by unfold o3 o2; fun_prop
theorem o4_pt : ComputableInPolyTime o4 Spec.enc encUnary := by unfold o4 o3 o2; fun_prop

section comp
variable {γ : Type} {enc : γ ↪ List Bool}
@[fun_prop] theorem tgt_pt' {q₁ q₂ : γ → CQ}
    (h₁ : ComputableInPolyTime q₁ enc Spec.encCQ) (h₂ : ComputableInPolyTime q₂ enc Spec.encCQ) :
    ComputableInPolyTime (fun y => tgt (q₁ y) (q₂ y)) enc encLN := tgt_pt.comp (h₁.prod h₂)
@[fun_prop] theorem o2_pt' {x : γ → Instance} (hx : ComputableInPolyTime x enc Spec.enc) :
    ComputableInPolyTime (fun y => o2 (x y)) enc encUnary := o2_pt.comp hx
@[fun_prop] theorem o3_pt' {x : γ → Instance} (hx : ComputableInPolyTime x enc Spec.enc) :
    ComputableInPolyTime (fun y => o3 (x y)) enc encUnary := o3_pt.comp hx
@[fun_prop] theorem o4_pt' {x : γ → Instance} (hx : ComputableInPolyTime x enc Spec.enc) :
    ComputableInPolyTime (fun y => o4 (x y)) enc encUnary := o4_pt.comp hx
end comp

theorem g1l_pt : ComputableInPolyTime (fun p : Instance × List Bool => g1l p.1 p.2)
    (encPair Spec.enc encBits) encLN := by unfold g1l; fun_prop
theorem g2l_pt : ComputableInPolyTime (fun p : Instance × List Bool => g2l p.1 p.2)
    (encPair Spec.enc encBits) encLN := by unfold g2l; fun_prop
theorem rl_pt : ComputableInPolyTime (fun p : Instance × List Bool => rl p.1 p.2)
    (encPair Spec.enc encBits) encLN := by unfold rl; fun_prop
theorem m2_pt : ComputableInPolyTime (fun p : Instance × List Bool => m2 p.1 p.2)
    (encPair Spec.enc encBits) encBits := by unfold m2; fun_prop

section comp
variable {γ : Type} {enc : γ ↪ List Bool}
@[fun_prop] theorem g1l_pt' {x : γ → Instance} {w : γ → List Bool}
    (hx : ComputableInPolyTime x enc Spec.enc) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun y => g1l (x y) (w y)) enc encLN := g1l_pt.comp (hx.prod hw)
@[fun_prop] theorem g2l_pt' {x : γ → Instance} {w : γ → List Bool}
    (hx : ComputableInPolyTime x enc Spec.enc) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun y => g2l (x y) (w y)) enc encLN := g2l_pt.comp (hx.prod hw)
@[fun_prop] theorem rl_pt' {x : γ → Instance} {w : γ → List Bool}
    (hx : ComputableInPolyTime x enc Spec.enc) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun y => rl (x y) (w y)) enc encLN := rl_pt.comp (hx.prod hw)
@[fun_prop] theorem m2_pt' {x : γ → Instance} {w : γ → List Bool}
    (hx : ComputableInPolyTime x enc Spec.enc) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun y => m2 (x y) (w y)) enc encBits := m2_pt.comp (hx.prod hw)
end comp

theorem V0_h1 : ComputableInPolyTime (fun p : Instance × List Bool => wfB p.1)
    (encPair Spec.enc encBits) encBool := by fun_prop
theorem V0_h2 : ComputableInPolyTime (fun p : Instance × List Bool =>
    homB (vs p.1.q1) (g1l p.1 p.2) p.1.q1.body (sel p.1.q1 p.2) p.1.q1.answerVars)
    (encPair Spec.enc encBits) encBool := by fun_prop
theorem V0_h3 : ComputableInPolyTime (fun p : Instance × List Bool =>
    homB (vs p.1.q2) (g2l p.1 p.2) p.1.q2.body (sel p.1.q2 (m2 p.1 p.2)) p.1.q2.answerVars)
    (encPair Spec.enc encBits) encBool := by fun_prop
theorem V0_h4 : ComputableInPolyTime (fun p : Instance × List Bool => injB (vs p.1.q2) (rl p.1 p.2))
    (encPair Spec.enc encBits) encBool := by fun_prop
theorem V0_h5a : ComputableInPolyTime (fun p : Instance × List Bool =>
    p.1.q2.answerVars.map (app (vs p.1.q2) (rl p.1 p.2)))
    (encPair Spec.enc encBits) encLN := by fun_prop
theorem V0_h5 : ComputableInPolyTime (fun p : Instance × List Bool =>
    decide (p.1.q2.answerVars.map (app (vs p.1.q2) (rl p.1 p.2)) = p.1.q1.answerVars))
    (encPair Spec.enc encBits) encBool := by
  have := V0_h5a
  fun_prop
theorem V0_h6a : ComputableInPolyTime (fun p : Instance × List Bool =>
    (sel p.1.q2 (m2 p.1 p.2)).map (mapF (vs p.1.q2) (rl p.1 p.2)))
    (encPair Spec.enc encBits) (encList encF) := by fun_prop
theorem V0_h6b : ComputableInPolyTime (fun p : Instance × List Bool =>
    sdCount (sel p.1.q1 p.2) ((sel p.1.q2 (m2 p.1 p.2)).map (mapF (vs p.1.q2) (rl p.1 p.2))))
    (encPair Spec.enc encBits) encUnary := sdCount_pt' (by fun_prop) V0_h6a
theorem V0_h6 : ComputableInPolyTime (fun p : Instance × List Bool =>
    decide (sdCount (sel p.1.q1 p.2) ((sel p.1.q2 (m2 p.1 p.2)).map (mapF (vs p.1.q2) (rl p.1 p.2)))
    ≤ p.1.bound)) (encPair Spec.enc encBits) encBool := by
  have h : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) (encPair encUnary encNat)
      encBool := by fun_prop
  exact h.comp (V0_h6b.prod (by fun_prop))

theorem V0_pt : ComputableInPolyTime V0 (encPair Spec.enc encBits) encBool := by
  unfold V0
  exact (((((V0_h1.bool_and' V0_h2).bool_and' V0_h3).bool_and' V0_h4).bool_and' V0_h5).bool_and' V0_h6)

theorem K1_pt : ComputableInPolyTime K1 (encPair (encPair Spec.enc encBits) encBits) encBool := by
  unfold K1; fun_prop

theorem K2_pt : ComputableInPolyTime K2 (encPair (encPair Spec.enc encBits) encBits) encBool := by
  unfold K2; fun_prop

end Up
