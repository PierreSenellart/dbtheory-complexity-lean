import Proof.GameReach

/-!
# Polynomial-time certificates for the game
-/

namespace ProofDL

open Problem Turing.MultiTapeTM Spec

variable {γ : Type} {eg : γ ↪ List Bool}

theorem cert_encRestBits {r : γ → Rest} (hr : ComputableInPolyTime r eg encRest) :
    ComputableInPolyTime (fun a => encRest (r a)) eg encBits :=
  ComputableInPolyTime.of_enc_eq hr fun _ => rfl

theorem posWord_inl' (x : Problem.Instance) (c : ℕ) (g : Goal) (buf : List Bool) :
    posWord false (x, c, .inl (g, buf)) = false :: false :: encRest (x, c, .inl (g, buf)) := rfl

theorem posWord_inr' (x : Problem.Instance) (c : ℕ) (ps : List Goal) (buf : List Bool) :
    posWord false (x, c, .inr (ps, buf)) = true :: false :: encRest (x, c, .inr (ps, buf)) := rfl

@[fun_prop]
theorem cert_wordE {x : γ → Problem.Instance} {c : γ → ℕ} {g : γ → Goal} {buf : γ → List Bool}
    (hx : ComputableInPolyTime x eg Spec.enc) (hc : ComputableInPolyTime c eg encNat)
    (hg : ComputableInPolyTime g eg encGoal) (hb : ComputableInPolyTime buf eg (encList encBool)) :
    ComputableInPolyTime (fun a => posWord false (x a, c a, .inl (g a, buf a))) eg encBits := by
  simp only [posWord_inl']
  have : ComputableInPolyTime (fun a => encRest (x a, c a, .inl (g a, buf a))) eg encBits := by
    apply cert_encRestBits
    unfold encRest encPhase
    fun_prop
  polytime

@[fun_prop]
theorem cert_wordU {x : γ → Problem.Instance} {c : γ → ℕ} {ps : γ → List Goal}
    {buf : γ → List Bool}
    (hx : ComputableInPolyTime x eg Spec.enc) (hc : ComputableInPolyTime c eg encNat)
    (hg : ComputableInPolyTime ps eg (encList encGoal))
    (hb : ComputableInPolyTime buf eg (encList encBool)) :
    ComputableInPolyTime (fun a => posWord false (x a, c a, .inr (ps a, buf a))) eg encBits := by
  simp only [posWord_inr']
  have : ComputableInPolyTime (fun a => encRest (x a, c a, .inr (ps a, buf a))) eg encBits := by
    apply cert_encRestBits
    unfold encRest encPhase
    fun_prop
  polytime


@[fun_prop]
theorem cert_validB (sch : Schema) {x : γ → Problem.Instance} {g : γ → Goal} {r : γ → Rule}
    {al : γ → List (ℕ × ℕ)} {P : γ → List Fact}
    (hx : ComputableInPolyTime x eg Spec.enc) (hg : ComputableInPolyTime g eg encGoal)
    (hr : ComputableInPolyTime r eg encRule)
    (hal : ComputableInPolyTime al eg (encList (encPair encNat encNat)))
    (hP : ComputableInPolyTime P eg (encList encFact)) :
    ComputableInPolyTime (fun a => validB sch (x a) (g a) (r a) (al a) (P a)) eg encBool :=
  (cert_validB0 sch).comp (g := fun a => (((x a, g a), r a), (al a, P a))) (by fun_prop)

theorem cert_stepE0 (sch : Schema) : ComputableInPolyTime
    (fun p : ((Problem.Instance × ℕ) × Goal) × List Bool => stepE sch p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair (encPair (encPair Spec.enc encNat) encGoal) (encList encBool)) encBits := by
  unfold stepE
  refine ComputableInPolyTime.optionElimWithInput (encB := encRule) (by fun_prop)
    (ComputableInPolyTime.const _) ?_
  refine ComputableInPolyTime.ite_decide ?_ ?_ (ComputableInPolyTime.const _)
  · polytime
  refine ComputableInPolyTime.ite_decide ?_ (ComputableInPolyTime.const _) ?_
  · simp only [List.isEmpty_iff_length_eq_zero]
    have h0 : ComputableInPolyTime (fun n : ℕ => decide (n = 0)) encUnary encBool := by polytime
    have hl : ComputableInPolyTime (fun a : (((Problem.Instance × ℕ) × Goal) × List Bool) × Rule =>
        (premsOf a.2 (decNu a.1.1.1.1 a.1.2) (decP sch a.1.1.1.1 a.1.2)).length)
        (encPair (encPair (encPair (encPair enc encNat) encGoal) (encList encBool)) encRule)
        encUnary := by polytime
    exact h0.comp hl
  simp only [← Nat.lt_one_iff]
  refine ComputableInPolyTime.ite_decide ?_ (ComputableInPolyTime.const _) ?_
  · polytime
  polytime

theorem cert_stepU0 : ComputableInPolyTime
    (fun p : ((Problem.Instance × ℕ) × List Goal) × List Bool => stepU p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair (encPair (encPair Spec.enc encNat) (encList encGoal)) (encList encBool)) encBits := by
  unfold stepU
  refine ComputableInPolyTime.optionElimWithInput (encB := encGoal) (by polytime)
    (ComputableInPolyTime.const _) ?_
  polytime


@[fun_prop]
theorem cert_stepE (sch : Schema) {x : γ → Problem.Instance} {c : γ → ℕ} {g : γ → Goal}
    {buf : γ → List Bool}
    (hx : ComputableInPolyTime x eg Spec.enc) (hc : ComputableInPolyTime c eg encNat)
    (hg : ComputableInPolyTime g eg encGoal) (hb : ComputableInPolyTime buf eg (encList encBool)) :
    ComputableInPolyTime (fun a => stepE sch (x a) (c a) (g a) (buf a)) eg encBits :=
  (cert_stepE0 sch).comp (g := fun a => (((x a, c a), g a), buf a)) (by fun_prop)

@[fun_prop]
theorem cert_stepU {x : γ → Problem.Instance} {c : γ → ℕ} {ps : γ → List Goal}
    {buf : γ → List Bool}
    (hx : ComputableInPolyTime x eg Spec.enc) (hc : ComputableInPolyTime c eg encNat)
    (hg : ComputableInPolyTime ps eg (encList encGoal))
    (hb : ComputableInPolyTime buf eg (encList encBool)) :
    ComputableInPolyTime (fun a => stepU (x a) (c a) (ps a) (buf a)) eg encBits :=
  cert_stepU0.comp (g := fun a => (((x a, c a), ps a), buf a)) (by fun_prop)

theorem cert_Fpos1 (sch : Schema) :
    ComputableInPolyTime (fun p : Bool × Rest => Fpos sch p) (encPair encBool encRest) encBits := by
  unfold Fpos
  open Cslib.Complexity.CSP.EdgeSolver.NativeCases in
  refine sumElimWithInput [] (value := fun p : Bool × Rest => p.2.2.2)
    (left := fun p q => if (q.2 ++ [p.1]).length < Bsz sch p.2.1 then
        posWord false (p.2.1, p.2.2.1, Sum.inl (q.1, q.2 ++ [p.1]))
      else stepE sch p.2.1 p.2.2.1 q.1 (q.2 ++ [p.1]))
    (right := fun p q => if (q.2 ++ [p.1]).length < q.1.length then
        posWord false (p.2.1, p.2.2.1, Sum.inr (q.1, q.2 ++ [p.1]))
      else stepU p.2.1 p.2.2.1 q.1 (q.2 ++ [p.1]))
    (by unfold encRest encPhase; fun_prop) ?_ ?_
  · unfold encRest
    polytime
  · unfold encRest
    polytime

theorem cert_posToPair : ComputableInPolyTime (fun p : Pos => p) encPos (encPair encBool encRest) := by
  have h : ComputableInPolyTime (fun w : List Bool => true :: w.getD 1 false :: false :: w.drop 2)
      encBits encBits := by polytime
  have h2 := h.comp (g := fun p : Pos => encPos p) (ComputableInPolyTime.of_eq (encIn := encPos) (encOut := encBits) fun _ => rfl)
  refine ComputableInPolyTime.of_enc_eq h2 fun p => ?_
  obtain ⟨b, r⟩ := p
  simp [encPos_apply, posWord, frame]

theorem cert_Fpos (sch : Schema) : ComputableInPolyTime (Fpos sch) encPos encBits :=
  (cert_Fpos1 sch).comp cert_posToPair

def eLen (x : Problem.Instance) : ℕ := (enc x).length
def dLen (x : Problem.Instance) : ℕ := (encList encNat (dom x)).length
def aLen (sch : Schema) (x : Problem.Instance) : ℕ := (encList encFact (atomsX sch x)).length

@[fun_prop]
theorem cert_eLen {f : γ → Problem.Instance} (hf : ComputableInPolyTime f eg Spec.enc) :
    ComputableInPolyTime (fun a => eLen (f a)) eg encUnary :=
  (ComputableInPolyTime.encoding_length Spec.enc).comp hf

@[fun_prop]
theorem cert_dLen {f : γ → Problem.Instance} (hf : ComputableInPolyTime f eg Spec.enc) :
    ComputableInPolyTime (fun a => dLen (f a)) eg encUnary :=
  ((ComputableInPolyTime.encoding_length (encList encNat)).comp cert_dom0).comp hf

@[fun_prop]
theorem cert_aLen (sch : Schema) {f : γ → Problem.Instance}
    (hf : ComputableInPolyTime f eg Spec.enc) :
    ComputableInPolyTime (fun a => aLen sch (f a)) eg encUnary :=
  ((ComputableInPolyTime.encoding_length (encList encFact)).comp (cert_atomsX0 sch)).comp hf

theorem cert_ellG (sch : Schema) : ComputableInPolyTime (ellG sch) Spec.enc encUnary := by
  open ComputableInPolyTime in
  have hE : ComputableInPolyTime eLen Spec.enc encUnary := cert_eLen (f := id) id'
  have hD : ComputableInPolyTime dLen Spec.enc encUnary := cert_dLen (f := id) id'
  have hA : ComputableInPolyTime (aLen sch) Spec.enc encUnary := cert_aLen sch (f := id) id'
  have c : ∀ n : ℕ, ComputableInPolyTime (fun _ : Problem.Instance => n) Spec.enc encUnary :=
    fun n => const n
  exact unary_add' (unary_add' (unary_add' (unary_mul' (c 2) hE) (c 1))
    (unary_add' (unary_mul' (c 2) (unary_mul' hE (unary_add' (unary_mul' (c 2) hD) (c 1))))
      (c 1))) (unary_add' (c 1) hA)

theorem cert_c0 (sch : Schema) : ComputableInPolyTime (c0 sch) Spec.enc encNat := by
  have := cert_ellG sch
  unfold c0
  polytime

theorem cert_initPos (q : Param) : ComputableInPolyTime (initPos q) Spec.enc encBits := by
  have := cert_c0 q.schema
  have := cert_wfB q
  unfold initPos
  polytime

theorem cert_ellPos (sch : Schema) : ComputableInPolyTime (ellPos sch) Spec.enc encUnary := by
  open ComputableInPolyTime in
  have hE : ComputableInPolyTime eLen Spec.enc encUnary := cert_eLen (f := id) id'
  have hG := cert_ellG sch
  have hB : ComputableInPolyTime (fun x => max (Bsz sch x) 1) Spec.enc encUnary :=
    unary_max.comp ((cert_Bsz0 sch).prod (const 1))
  have c : ∀ n : ℕ, ComputableInPolyTime (fun _ : Problem.Instance => n) Spec.enc encUnary :=
    fun n => const n
  exact unary_add' (unary_add' (unary_add' (unary_add' (unary_add' (c 6) (unary_mul' (c 2) hE))
    (unary_mul' (c 2) (unary_add' hG (c 2)))) (unary_mul' (c 2) hG))
    (unary_mul' (c 2) (unary_mul' hE (unary_add' (unary_mul' (c 2) hG) (c 1)))))
    (unary_mul' (c 3) (unary_add' hB hE))

end ProofDL
