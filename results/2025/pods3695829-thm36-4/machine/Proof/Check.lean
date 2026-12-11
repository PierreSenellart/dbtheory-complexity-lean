import Proof.Enc

/-! # The verifier's check for `WhyMultiplicity_UN[Q]` -/

namespace Proof
open Problem Turing.MultiTapeTM ComputableInPolyTime

/-- A certificate entry: a fact, a rule code (`0` for a leaf, `k + 1` for rule `k`), the
values `hs` of the assignment on the variables, and the leaf counts of the bag facts. -/
abbrev Entry := RFact × ℕ × List ℕ × List ℕ

abbrev encEntry : Entry ↪ List Bool :=
  encPair encRF (encPair encNat (encPair (encList encNat) (encList encNat)))

/-- `R(h(x̄))` with `h x = hs.getD x 0`. -/
def rground (hs : List ℕ) (a : Atom) : RFact := (a.pred, a.args.map fun x => hs.getD x 0)

def inDom (db : List RFact) (c : ℕ) : Bool := db.any fun g => decide (c ∈ g.2)

def zipAdd (v w : List ℕ) : List ℕ := (v.zip w).map fun p => p.1 + p.2

def sumBody (m : ℕ) (g : Atom → List ℕ) : List Atom → List ℕ
  | [] => List.replicate m 0
  | a :: as => zipAdd (g a) (sumBody m g as)

def vOf (ents : List Entry) (c : RFact) : List ℕ :=
  ((ents.filter fun e => decide (e.1 = c)).map fun e => e.2.2.2).headD []

section PolyTime
variable {γ : Type} {encIn : γ ↪ List Bool}

@[fun_prop]
theorem rground_polyTime (a : Atom) {hs : γ → List ℕ}
    (h : ComputableInPolyTime hs encIn (encList encNat)) :
    ComputableInPolyTime (fun y => rground (hs y) a) encIn encRF := by
  unfold rground; fun_prop

@[fun_prop]
theorem inDom_polyTime {db : γ → List RFact} {c : γ → ℕ}
    (h1 : ComputableInPolyTime db encIn (encList encRF))
    (h2 : ComputableInPolyTime c encIn encNat) :
    ComputableInPolyTime (fun y => inDom (db y) (c y)) encIn encBool := by
  unfold inDom; fun_prop

@[fun_prop]
theorem zipAdd_polyTime {v w : γ → List ℕ}
    (h1 : ComputableInPolyTime v encIn (encList encNat))
    (h2 : ComputableInPolyTime w encIn (encList encNat)) :
    ComputableInPolyTime (fun y => zipAdd (v y) (w y)) encIn (encList encNat) := by
  unfold zipAdd; fun_prop

@[fun_prop]
theorem vOf_polyTime {ents : γ → List Entry} {c : γ → RFact}
    (h1 : ComputableInPolyTime ents encIn (encList encEntry))
    (h2 : ComputableInPolyTime c encIn encRF) :
    ComputableInPolyTime (fun y => vOf (ents y) (c y)) encIn (encList encNat) := by
  unfold vOf; fun_prop

theorem sumBody_polyTime {m : γ → ℕ} {g : γ → Atom → List ℕ} (body : List Atom)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hg : ∀ a ∈ body, ComputableInPolyTime (fun y => g y a) encIn (encList encNat)) :
    ComputableInPolyTime (fun y => sumBody (m y) (g y) body) encIn (encList encNat) := by
  induction body with
  | nil => simp only [sumBody]; fun_prop
  | cons a as ih =>
    simp only [sumBody]
    exact zipAdd_polyTime (hg a (by simp)) (ih fun b hb => hg b (by simp [hb]))

end PolyTime

/-! ### The check -/

section Check
variable (prog : Program) (R : ℕ)

/-- Predicates of `sch(Σ)` with their arities. -/
def schAr : List (ℕ × ℕ) := prog.atoms.map fun a => (a.pred, prog.arity a.pred)

def idbB (P : ℕ) : Bool := prog.rules.any fun r => decide (r.head.pred = P)

/-- Predicates of `edb(Σ)` with their arities. -/
def edbAr : List (ℕ × ℕ) := (schAr prog).filter fun p => !idbB prog p.1

def ruleOK (x : View) (ents : List Entry) (j : ℕ) (e : Entry) (r : Rule) : Bool :=
  decide (rground e.2.2.1 r.head = e.1) &&
  r.body.all (fun a => (ents.take j).any fun e' => decide (e'.1 = rground e.2.2.1 a)) &&
  decide (e.2.2.2 = sumBody x.2.2.length (fun a => vOf ents (rground e.2.2.1 a)) r.body)

def leafOK (x : View) (e : Entry) : Bool :=
  decide (e.1 ∈ x.1) && x.2.2.any (fun q => decide (q.1 = e.1)) &&
    decide (e.2.2.2 = x.2.2.map fun q => if q.1 = e.1 then 1 else 0)

def entOK (x : View) (ents : List Entry) (p : Entry × ℕ) : Bool :=
  decide ((p.1.1.1, p.1.1.2.length) ∈ schAr prog) && p.1.1.2.all (inDom x.1) &&
  decide (p.1.2.2.2.length = x.2.2.length) &&
  ((decide (p.1.2.1 = 0) && leafOK x p.1) ||
    (prog.rules.zipIdx.any fun ri =>
      decide (p.1.2.1 = ri.2 + 1) && ruleOK x ents p.2 p.1 ri.1))

def validB (x : View) : Bool :=
  x.1.all (fun f => decide ((f.1, f.2.length) ∈ edbAr prog)) &&
  decide (x.2.1.length = prog.arity R) &&
  x.2.1.all (inDom x.1) &&
  x.2.2.all (fun q => decide (q.1 ∈ x.1) && !decide (q.2 = 0)) &&
  x.2.2.all (fun q => x.2.2.all fun q' => !decide (q.1 = q'.1) || decide (q.2 = q'.2))

def nodupB (ents : List Entry) : Bool :=
  ents.zipIdx.all fun p => !((ents.take p.2).any fun e' => decide (e'.1 = p.1.1))

def rootB (x : View) (ents : List Entry) : Bool :=
  ents.any fun e => decide (e.1 = (R, x.2.1)) && decide (e.2.2.2 = x.2.2.map Prod.snd)

def check (y : View × List Entry) : Bool :=
  validB prog R y.1 && nodupB y.2 && y.2.zipIdx.all (entOK prog y.1 y.2) && rootB R y.1 y.2

end Check

section CheckPolyTime
variable (prog : Program) (R : ℕ)

theorem ruleOK_polyTime (r : Rule) :
    ComputableInPolyTime (fun y : (View × List Entry) × (Entry × ℕ) =>
      ruleOK y.1.1 y.1.2 y.2.2 y.2.1 r)
      (encPair (encPair encView (encList encEntry)) (encPair encEntry encUnary)) encBool := by
  unfold ruleOK
  have h1 : ComputableInPolyTime (fun y : (View × List Entry) × (Entry × ℕ) => y.2.1.2.2.1)
    (encPair (encPair encView (encList encEntry)) (encPair encEntry encUnary)) (encList encNat) := by
    fun_prop
  have hsum : ComputableInPolyTime (fun y : (View × List Entry) × (Entry × ℕ) =>
      sumBody y.1.1.2.2.length (fun a => vOf y.1.2 (rground y.2.1.2.2.1 a)) r.body)
      (encPair (encPair encView (encList encEntry)) (encPair encEntry encUnary)) (encList encNat) :=
    sumBody_polyTime r.body (by fun_prop) fun a _ =>
      vOf_polyTime (by fun_prop) (rground_polyTime a h1)
  have hh := rground_polyTime r.head h1
  have hb : ComputableInPolyTime (fun y : (View × List Entry) × (Entry × ℕ) =>
      r.body.all (fun a => (y.1.2.take y.2.2).any fun e' => decide (e'.1 = rground y.2.1.2.2.1 a)))
      (encPair (encPair encView (encList encEntry)) (encPair encEntry encUnary)) encBool := by
    apply allConst
    intro a _
    have := rground_polyTime a h1
    fun_prop
  fun_prop

theorem entOK_polyTime :
    ComputableInPolyTime (fun y : (View × List Entry) × (Entry × ℕ) => entOK prog y.1.1 y.1.2 y.2)
      (encPair (encPair encView (encList encEntry)) (encPair encEntry encUnary)) encBool := by
  unfold entOK leafOK
  have hr : ComputableInPolyTime (fun y : (View × List Entry) × (Entry × ℕ) =>
      prog.rules.zipIdx.any fun ri => decide (y.2.1.2.1 = ri.2 + 1) && ruleOK y.1.1 y.1.2 y.2.2 y.2.1 ri.1)
      (encPair (encPair encView (encList encEntry)) (encPair encEntry encUnary)) encBool := by
    apply anyConst
    intro ri _
    have := ruleOK_polyTime ri.1
    fun_prop
  fun_prop

theorem validB_polyTime :
    ComputableInPolyTime (validB prog R) encView encBool := by
  unfold validB
  have h1 : ComputableInPolyTime (fun x : View => x.1.all (fun f => decide ((f.1, f.2.length) ∈ edbAr prog)))
      encView encBool := by fun_prop
  have h2 : ComputableInPolyTime (fun x : View => decide (x.2.1.length = prog.arity R))
      encView encBool := by fun_prop
  have h3 : ComputableInPolyTime (fun x : View => x.2.1.all (inDom x.1)) encView encBool := by
    fun_prop
  have h4 : ComputableInPolyTime (fun x : View => x.2.2.all (fun q => decide (q.1 ∈ x.1) && !decide (q.2 = 0)))
      encView encBool := by fun_prop
  have h5 : ComputableInPolyTime (fun x : View =>
      x.2.2.all (fun q => x.2.2.all fun q' => !decide (q.1 = q'.1) || decide (q.2 = q'.2)))
      encView encBool := by fun_prop
  fun_prop

theorem nodupB_polyTime :
    ComputableInPolyTime nodupB (encList encEntry) encBool := by
  unfold nodupB
  fun_prop

theorem rootB_polyTime :
    ComputableInPolyTime (fun y : View × List Entry => rootB R y.1 y.2)
      (encPair encView (encList encEntry)) encBool := by
  unfold rootB
  fun_prop

theorem check_polyTime :
    ComputableInPolyTime (check prog R) (encPair encView (encList encEntry)) encBool := by
  unfold check
  have h1 := (validB_polyTime prog R).comp (fst encView (encList encEntry))
  have h2 := nodupB_polyTime.comp (snd encView (encList encEntry))
  have h3 := rootB_polyTime R
  have he : ComputableInPolyTime (fun y : View × List Entry => y.2.zipIdx.all (entOK prog y.1 y.2))
      (encPair encView (encList encEntry)) encBool :=
    allWith (entOK_polyTime prog) id' (by fun_prop)
  fun_prop

end CheckPolyTime

/-- The check on instances and certificates. -/
def checkI (q : Param) (y : Instance × List Entry) : Bool :=
  check q.query.program q.query.answerPred (view y.1, y.2)

theorem checkI_polyTime (q : Param) :
    ComputableInPolyTime (checkI q) (encPair Spec.enc (encList encEntry)) encBool := by
  unfold checkI
  exact (check_polyTime _ _).comp ((view_polyTime.comp (fst _ _)).prod (snd _ _))

end Proof
