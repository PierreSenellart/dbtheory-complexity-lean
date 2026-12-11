import Proof.GameDefs

/-!
# Polynomial-time certificates for the ingredients of the game
-/

namespace ProofDL

open Turing.MultiTapeTM Problem Spec

variable {γ : Type} {eg : γ ↪ List Bool}

theorem cert_termConsts0 : ComputableInPolyTime termConsts encTerm (encList encNat) := by
  unfold termConsts
  exact cert_termElim [] (t := fun t => t) (fv := fun _ _ => []) (fc := fun _ c => [c])
    (by fun_prop) (by polytime) (by polytime)

@[fun_prop]
theorem cert_termConsts {f : γ → Term} (hf : ComputableInPolyTime f eg encTerm) :
    ComputableInPolyTime (fun a => termConsts (f a)) eg (encList encNat) :=
  cert_termConsts0.comp hf

theorem cert_termVarsL0 : ComputableInPolyTime termVarsL encTerm (encList encNat) := by
  unfold termVarsL
  exact cert_termElim [] (t := fun t => t) (fv := fun _ v => [v]) (fc := fun _ _ => [])
    (by fun_prop) (by polytime) (by polytime)

@[fun_prop]
theorem cert_termVarsL {f : γ → Term} (hf : ComputableInPolyTime f eg encTerm) :
    ComputableInPolyTime (fun a => termVarsL (f a)) eg (encList encNat) :=
  cert_termVarsL0.comp hf

theorem cert_litTerms0 : ComputableInPolyTime litTerms encLiteral (encList encTerm) := by
  unfold litTerms
  exact cert_litElim [] (l := fun l => l) (by fun_prop) (by polytime) (by polytime)
    (by polytime) (by polytime) (by polytime)

@[fun_prop]
theorem cert_litTerms {f : γ → Literal} (hf : ComputableInPolyTime f eg encLiteral) :
    ComputableInPolyTime (fun a => litTerms (f a)) eg (encList encTerm) :=
  cert_litTerms0.comp hf

theorem cert_evalT0 : ComputableInPolyTime (fun p : List (ℕ × ℕ) × Term => evalT p.1 p.2)
    (encPair (encList (encPair encNat encNat)) encTerm) encNat := by
  unfold evalT lookupD
  apply cert_termElim 0 (by fun_prop)
  · polytime
  · polytime

@[fun_prop]
theorem cert_evalT {al : γ → List (ℕ × ℕ)} {t : γ → Term}
    (hal : ComputableInPolyTime al eg (encList (encPair encNat encNat)))
    (ht : ComputableInPolyTime t eg encTerm) :
    ComputableInPolyTime (fun a => evalT (al a) (t a)) eg encNat :=
  cert_evalT0.comp (g := fun a => (al a, t a)) (by fun_prop)

theorem cert_lookupD0 : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => lookupD p.1 p.2)
    (encPair (encList (encPair encNat encNat)) encNat) encNat := by
  unfold lookupD
  polytime

@[fun_prop]
theorem cert_lookupD {al : γ → List (ℕ × ℕ)} {v : γ → ℕ}
    (hal : ComputableInPolyTime al eg (encList (encPair encNat encNat)))
    (hv : ComputableInPolyTime v eg encNat) :
    ComputableInPolyTime (fun a => lookupD (al a) (v a)) eg encNat :=
  cert_lookupD0.comp (g := fun a => (al a, v a)) (by fun_prop)

theorem cert_litOK0 : ComputableInPolyTime
    (fun p : (List (ℕ × ℕ) × List Fact) × Literal => litOK p.1.1 p.1.2 p.2)
    (encPair (encPair (encList (encPair encNat encNat)) (encList encFact)) encLiteral)
    encBool := by
  unfold litOK
  apply cert_litElim false (by fun_prop) <;> polytime

@[fun_prop]
theorem cert_litOK {al : γ → List (ℕ × ℕ)} {P : γ → List Fact} {l : γ → Literal}
    (hal : ComputableInPolyTime al eg (encList (encPair encNat encNat)))
    (hP : ComputableInPolyTime P eg (encList encFact))
    (hl : ComputableInPolyTime l eg encLiteral) :
    ComputableInPolyTime (fun a => litOK (al a) (P a) (l a)) eg encBool :=
  cert_litOK0.comp (g := fun a => ((al a, P a), l a)) (by fun_prop)


theorem cert_premsOf0 : ComputableInPolyTime
    (fun p : (List (ℕ × ℕ) × List Fact) × Rule => premsOf p.2 p.1.1 p.1.2)
    (encPair (encPair (encList (encPair encNat encNat)) (encList encFact)) encRule)
    (encList encGoal) := by
  unfold premsOf encGoal
  have : ComputableInPolyTime
      (fun p : ((List (ℕ × ℕ) × List Fact) × Rule) × Literal =>
        Literal.elim p.2 (fun _ _ => ([] : List Goal))
          (fun S ts => [(S, ts.map (evalT p.1.1.1), some p.1.1.2)])
          (fun _ _ => []) (fun _ _ => []) (fun _ _ => []))
      (encPair (encPair (encPair (encList (encPair encNat encNat)) (encList encFact)) encRule)
        encLiteral)
      (encList (encPair encIdb (encPair (encList encNat) (encOption (encList encFact))))) := by
    apply cert_litElim [] (by fun_prop) <;> polytime
  polytime

@[fun_prop]
theorem cert_premsOf {r : γ → Rule} {al : γ → List (ℕ × ℕ)} {P : γ → List Fact}
    (hr : ComputableInPolyTime r eg encRule)
    (hal : ComputableInPolyTime al eg (encList (encPair encNat encNat)))
    (hP : ComputableInPolyTime P eg (encList encFact)) :
    ComputableInPolyTime (fun a => premsOf (r a) (al a) (P a)) eg (encList encGoal) :=
  cert_premsOf0.comp (g := fun a => ((al a, P a), r a)) (by fun_prop)

theorem cert_tuples0 (k : ℕ) :
    ComputableInPolyTime (fun D => tuples D k) (encList encNat) (encList (encList encNat)) := by
  induction k with
  | zero => unfold tuples; polytime
  | succ k ih =>
    have : ComputableInPolyTime (fun D => tuples D (k + 1)) (encList encNat)
        (encList (encList encNat)) := by
      show ComputableInPolyTime
        (fun D : List ℕ => D.flatMap (fun d => (tuples D k).map (fun t => d :: t))) _ _
      polytime
    exact this

@[fun_prop]
theorem cert_tuples (k : ℕ) {D : γ → List ℕ} (hD : ComputableInPolyTime D eg (encList encNat)) :
    ComputableInPolyTime (fun a => tuples (D a) k) eg (encList (encList encNat)) :=
  (cert_tuples0 k).comp hD

theorem cert_atoms0 (sch : Schema) :
    ComputableInPolyTime (fun D => atoms sch D) (encList encNat) (encList encFact) := by
  unfold atoms encFact
  exact ComputableInPolyTime.flatMapConst (List.range sch.length) (fun R => by polytime)


@[fun_prop]
theorem cert_atoms (sch : Schema) {D : γ → List ℕ}
    (hD : ComputableInPolyTime D eg (encList encNat)) :
    ComputableInPolyTime (fun a => atoms sch (D a)) eg (encList encFact) :=
  (cert_atoms0 sch).comp hD

theorem cert_cstList0 : ComputableInPolyTime cstList Spec.enc (encList encNat) := by
  unfold cstList progConsts
  polytime

@[fun_prop]
theorem cert_cstList {f : γ → Problem.Instance} (hf : ComputableInPolyTime f eg Spec.enc) :
    ComputableInPolyTime (fun a => cstList (f a)) eg (encList encNat) :=
  cert_cstList0.comp hf

theorem cert_varList0 : ComputableInPolyTime varList Spec.enc (encList encNat) := by
  unfold varList ruleVarsL
  polytime

@[fun_prop]
theorem cert_varList {f : γ → Problem.Instance} (hf : ComputableInPolyTime f eg Spec.enc) :
    ComputableInPolyTime (fun a => varList (f a)) eg (encList encNat) :=
  cert_varList0.comp hf

theorem cert_dom0 : ComputableInPolyTime dom Spec.enc (encList encNat) := by
  unfold dom freshList nK
  polytime

@[fun_prop]
theorem cert_dom {f : γ → Problem.Instance} (hf : ComputableInPolyTime f eg Spec.enc) :
    ComputableInPolyTime (fun a => dom (f a)) eg (encList encNat) :=
  cert_dom0.comp hf

theorem cert_atomsX0 (sch : Schema) :
    ComputableInPolyTime (atomsX sch) Spec.enc (encList encFact) := by
  unfold atomsX
  polytime

@[fun_prop]
theorem cert_atomsX (sch : Schema) {f : γ → Problem.Instance}
    (hf : ComputableInPolyTime f eg Spec.enc) :
    ComputableInPolyTime (fun a => atomsX sch (f a)) eg (encList encFact) :=
  (cert_atomsX0 sch).comp hf

theorem cert_Bsz0 (sch : Schema) : ComputableInPolyTime (Bsz sch) Spec.enc encUnary := by
  unfold Bsz nR nK nD
  polytime

@[fun_prop]
theorem cert_Bsz (sch : Schema) {f : γ → Problem.Instance}
    (hf : ComputableInPolyTime f eg Spec.enc) :
    ComputableInPolyTime (fun a => Bsz sch (f a)) eg encUnary :=
  (cert_Bsz0 sch).comp hf

theorem cert_firstTrue0 : ComputableInPolyTime firstTrue (encList encBool) encUnary := by
  unfold firstTrue
  polytime

@[fun_prop]
theorem cert_firstTrue {f : γ → List Bool} (hf : ComputableInPolyTime f eg (encList encBool)) :
    ComputableInPolyTime (fun a => firstTrue (f a)) eg encUnary :=
  cert_firstTrue0.comp hf

theorem cert_decRule0 : ComputableInPolyTime (fun p : Problem.Instance × List Bool =>
    decRule p.1 p.2) (encPair Spec.enc (encList encBool)) (encOption encRule) := by
  unfold decRule nR
  polytime

@[fun_prop]
theorem cert_decRule {x : γ → Problem.Instance} {b : γ → List Bool}
    (hx : ComputableInPolyTime x eg Spec.enc) (hb : ComputableInPolyTime b eg (encList encBool)) :
    ComputableInPolyTime (fun a => decRule (x a) (b a)) eg (encOption encRule) :=
  cert_decRule0.comp (g := fun a => (x a, b a)) (by fun_prop)

theorem cert_blockVals0 : ComputableInPolyTime
    (fun p : ((List ℕ × ℕ) × ℕ) × List Bool => blockVals p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair (encPair (encPair (encList encNat) encUnary) encUnary) (encList encBool))
    (encList encNat) := by
  unfold blockVals
  polytime

theorem cert_decNu0 : ComputableInPolyTime (fun p : Problem.Instance × List Bool =>
    decNu p.1 p.2) (encPair Spec.enc (encList encBool)) (encList (encPair encNat encNat)) := by
  have := cert_blockVals0
  unfold decNu decVals nR nK
  have h : ComputableInPolyTime (fun p : Problem.Instance × List Bool =>
      blockVals (dom p.1) p.1.query.rules.length (varList p.1).length p.2)
      (encPair Spec.enc (encList encBool)) (encList encNat) :=
    cert_blockVals0.comp (g := fun p : Problem.Instance × List Bool =>
      (((dom p.1, p.1.query.rules.length), (varList p.1).length), p.2)) (by polytime)
  polytime

@[fun_prop]
theorem cert_decNu {x : γ → Problem.Instance} {b : γ → List Bool}
    (hx : ComputableInPolyTime x eg Spec.enc) (hb : ComputableInPolyTime b eg (encList encBool)) :
    ComputableInPolyTime (fun a => decNu (x a) (b a)) eg (encList (encPair encNat encNat)) :=
  cert_decNu0.comp (g := fun a => (x a, b a)) (by fun_prop)

theorem cert_selectBits0 : ComputableInPolyTime (fun p : List Fact × List Bool =>
    selectBits p.1 p.2) (encPair (encList encFact) (encList encBool)) (encList encFact) := by
  unfold selectBits
  polytime

theorem cert_decP0 (sch : Schema) : ComputableInPolyTime (fun p : Problem.Instance × List Bool =>
    decP sch p.1 p.2) (encPair Spec.enc (encList encBool)) (encList encFact) := by
  unfold decP nR nK nD
  exact cert_selectBits0.comp (g := fun p : Problem.Instance × List Bool =>
    (atomsX sch p.1, p.2.drop (p.1.query.rules.length + (varList p.1).length * (dom p.1).length)))
    (by polytime)

@[fun_prop]
theorem cert_decP (sch : Schema) {x : γ → Problem.Instance} {b : γ → List Bool}
    (hx : ComputableInPolyTime x eg Spec.enc) (hb : ComputableInPolyTime b eg (encList encBool)) :
    ComputableInPolyTime (fun a => decP sch (x a) (b a)) eg (encList encFact) :=
  (cert_decP0 sch).comp (g := fun a => (x a, b a)) (by fun_prop)

theorem cert_agreeB0 : ComputableInPolyTime
    (fun p : ((List Fact × List ℕ) × Option (List Fact)) × List Fact =>
      agreeB p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair (encPair (encPair (encList encFact) (encList encNat)) (encOption (encList encFact)))
      (encList encFact)) encBool := by
  unfold agreeB
  polytime

@[fun_prop]
theorem cert_agreeB {A : γ → List Fact} {H : γ → List ℕ} {Pg : γ → Option (List Fact)}
    {P : γ → List Fact} (hA : ComputableInPolyTime A eg (encList encFact))
    (hH : ComputableInPolyTime H eg (encList encNat))
    (hPg : ComputableInPolyTime Pg eg (encOption (encList encFact)))
    (hP : ComputableInPolyTime P eg (encList encFact)) :
    ComputableInPolyTime (fun a => agreeB (A a) (H a) (Pg a) (P a)) eg encBool :=
  cert_agreeB0.comp (g := fun a => (((A a, H a), Pg a), P a)) (by fun_prop)

theorem cert_validB0 (sch : Schema) : ComputableInPolyTime
    (fun p : ((Problem.Instance × Goal) × Rule) × (List (ℕ × ℕ) × List Fact) =>
      validB sch p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
    (encPair (encPair (encPair Spec.enc encGoal) encRule)
      (encPair (encList (encPair encNat encNat)) (encList encFact))) encBool := by
  unfold validB encGoal
  polytime

end ProofDL
