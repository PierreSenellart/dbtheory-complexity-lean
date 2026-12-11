import Proof.GamePoly
import Proof.GameSem

/-!
# Checking the input restrictions of `IsYes`
-/

namespace ProofDL

open Problem Turing.MultiTapeTM Spec

def isPosB (l : Literal) : Bool :=
  Literal.elim l (fun _ _ => true) (fun _ _ => true) (fun _ _ => true) (fun _ _ => false)
    (fun _ _ => false)

def allowedB : QueryLang → Literal → Bool
  | .datalog, l => isPosB l
  | .spDatalog, _ => true

/-- `sch[R]? = some n`, decided through the indexed schema. -/
def schArB (sch : Schema) (R n : ℕ) : Bool :=
  sch.zipIdx.any (fun p => decide (R = p.2) && decide (n = p.1))

def arityOkB (sch : Schema) (l : Literal) : Bool :=
  Literal.elim l (fun R ts => schArB sch R ts.length) (fun S ts => decide (ts.length = S.arity))
    (fun _ _ => true) (fun R ts => schArB sch R ts.length) (fun _ _ => true)

def litVarsB (l : Literal) : List ℕ := (litTerms l).flatMap termVarsL

def litIdbB (l : Literal) : List IdbSym :=
  Literal.elim l (fun _ _ => []) (fun S _ => [S]) (fun _ _ => []) (fun _ _ => []) (fun _ _ => [])

def ruleWFB (L : QueryLang) (sch : Schema) (P : Program) (r : Rule) : Bool :=
  decide (r.headVars.length = r.headSym.arity) &&
  r.body.all (fun l => allowedB L l && arityOkB sch l) &&
  r.headVars.all (fun v => r.body.any (fun l => decide (v ∈ litVarsB l))) &&
  (ruleVarsL r).all (fun v => r.body.any (fun l => isPosB l && decide (v ∈ litVarsB l))) &&
  r.body.all (fun l => (litIdbB l).all (fun S => P.rules.any (fun r' => decide (r'.headSym = S))))

def factWFB (sch : Schema) (f : Fact) : Bool := schArB sch f.1 f.2.length

def wfB (q : Param) (x : Problem.Instance) : Bool :=
  x.query.rules.all (ruleWFB q.lang q.schema x.query) && x.inst.all (factWFB q.schema) &&
    decide (x.tuple.length = x.query.ans.arity)

/-! ### Correctness -/

theorem schArB_iff (sch : Schema) (R n : ℕ) : schArB sch R n = true ↔ sch[R]? = some n := by
  simp only [schArB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, i⟩, hm, rfl, rfl⟩
    exact List.mem_zipIdx_iff_getElem?.mp hm
  · intro h
    exact ⟨(n, R), List.mem_zipIdx_iff_getElem?.mpr h, rfl, rfl⟩

theorem isPosB_iff (l : Literal) : isPosB l = true ↔ l.IsPositive := by
  cases l <;> simp [isPosB, Literal.elim, Problem.Literal.IsPositive]

theorem allowedB_iff (L : QueryLang) (l : Literal) : allowedB L l = true ↔ l.AllowedIn L := by
  cases L
  · simp [allowedB, isPosB_iff, Problem.Literal.AllowedIn]
  · simp [allowedB, Problem.Literal.AllowedIn]

theorem arityOkB_iff (sch : Schema) (l : Literal) : arityOkB sch l = true ↔ l.ArityOk sch := by
  cases l <;> simp [arityOkB, Literal.elim, Problem.Literal.ArityOk, schArB_iff]

theorem litVarsB_eq (l : Literal) : litVarsB l = l.vars := (litVars_eq l).symm

theorem litIdbB_eq (l : Literal) : litIdbB l = l.idbSyms := by
  cases l <;> rfl

theorem factWFB_iff (sch : Schema) (f : Fact) : factWFB sch f = true ↔ FactWellFormed sch f := by
  simp [factWFB, schArB_iff, FactWellFormed]

theorem ruleWFB_iff (L : QueryLang) (sch : Schema) (P : Program) (r : Rule) :
    ruleWFB L sch P r = true ↔ r.WellFormed L sch P := by
  simp only [ruleWFB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    allowedB_iff, arityOkB_iff, litVarsB_eq, isPosB_iff, ruleVarsL_eq, litIdbB_eq,
    Rule.WellFormed, and_assoc]

theorem wfB_iff (q : Param) (x : Problem.Instance) :
    wfB q x = true ↔ x.query.WellFormed q.lang q.schema ∧
      (∀ f ∈ x.inst, FactWellFormed q.schema f) ∧ x.tuple.length = x.query.ans.arity := by
  simp only [wfB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, ruleWFB_iff,
    factWFB_iff, Program.WellFormed, and_assoc]

/-! ### Certificates -/

variable {γ : Type} {eg : γ ↪ List Bool}

theorem cert_isPosB0 : ComputableInPolyTime isPosB encLiteral encBool := by
  unfold isPosB
  apply cert_litElim false (l := fun l => l) (by fun_prop) <;> polytime

@[fun_prop]
theorem cert_isPosB {f : γ → Literal} (hf : ComputableInPolyTime f eg encLiteral) :
    ComputableInPolyTime (fun a => isPosB (f a)) eg encBool := cert_isPosB0.comp hf

theorem cert_schArB0 (sch : Schema) :
    ComputableInPolyTime (fun p : ℕ × ℕ => schArB sch p.1 p.2) (encPair encNat encUnary) encBool := by
  unfold schArB
  exact ComputableInPolyTime.anyConst _ (fun p => by polytime)

@[fun_prop]
theorem cert_schArB (sch : Schema) {R n : γ → ℕ} (hR : ComputableInPolyTime R eg encNat)
    (hn : ComputableInPolyTime n eg encUnary) :
    ComputableInPolyTime (fun a => schArB sch (R a) (n a)) eg encBool :=
  (cert_schArB0 sch).comp (g := fun a => (R a, n a)) (by polytime)

theorem cert_arityOkB0 (sch : Schema) : ComputableInPolyTime (arityOkB sch) encLiteral encBool := by
  unfold arityOkB
  apply cert_litElim false (l := fun l => l) (by fun_prop) <;> polytime

theorem cert_litIdbB0 : ComputableInPolyTime litIdbB encLiteral (encList encIdb) := by
  unfold litIdbB
  apply cert_litElim [] (l := fun l => l) (by fun_prop) <;> polytime

@[fun_prop]
theorem cert_arityOkB (sch : Schema) {f : γ → Literal} (hf : ComputableInPolyTime f eg encLiteral) :
    ComputableInPolyTime (fun a => arityOkB sch (f a)) eg encBool := (cert_arityOkB0 sch).comp hf

@[fun_prop]
theorem cert_litIdbB {f : γ → Literal} (hf : ComputableInPolyTime f eg encLiteral) :
    ComputableInPolyTime (fun a => litIdbB (f a)) eg (encList encIdb) := cert_litIdbB0.comp hf

theorem cert_litVarsB0 : ComputableInPolyTime litVarsB encLiteral (encList encNat) := by
  unfold litVarsB
  polytime

@[fun_prop]
theorem cert_litVarsB {f : γ → Literal} (hf : ComputableInPolyTime f eg encLiteral) :
    ComputableInPolyTime (fun a => litVarsB (f a)) eg (encList encNat) := cert_litVarsB0.comp hf

theorem cert_ruleVarsL0 : ComputableInPolyTime ruleVarsL encRule (encList encNat) := by
  unfold ruleVarsL
  polytime

@[fun_prop]
theorem cert_ruleVarsL {f : γ → Rule} (hf : ComputableInPolyTime f eg encRule) :
    ComputableInPolyTime (fun a => ruleVarsL (f a)) eg (encList encNat) := cert_ruleVarsL0.comp hf

theorem cert_allowedB0 (L : QueryLang) : ComputableInPolyTime (allowedB L) encLiteral encBool := by
  cases L
  · exact cert_isPosB0
  · exact ComputableInPolyTime.const true

@[fun_prop]
theorem cert_allowedB (L : QueryLang) {f : γ → Literal} (hf : ComputableInPolyTime f eg encLiteral) :
    ComputableInPolyTime (fun a => allowedB L (f a)) eg encBool := (cert_allowedB0 L).comp hf

theorem cert_ruleWFB0 (L : QueryLang) (sch : Schema) :
    ComputableInPolyTime (fun p : Program × Rule => ruleWFB L sch p.1 p.2)
      (encPair encProgram encRule) encBool := by
  unfold ruleWFB
  polytime

@[fun_prop]
theorem cert_ruleWFB (L : QueryLang) (sch : Schema) {P : γ → Program} {r : γ → Rule}
    (hP : ComputableInPolyTime P eg encProgram) (hr : ComputableInPolyTime r eg encRule) :
    ComputableInPolyTime (fun a => ruleWFB L sch (P a) (r a)) eg encBool :=
  (cert_ruleWFB0 L sch).comp (g := fun a => (P a, r a)) (by fun_prop)

theorem cert_wfB (q : Param) : ComputableInPolyTime (wfB q) Spec.enc encBool := by
  unfold wfB factWFB
  polytime

end ProofDL
