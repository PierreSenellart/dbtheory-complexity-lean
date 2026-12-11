import Proof.Basic
import Spec
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-!
# Polynomial-time checks used by the `Σ₂` verifier
-/

namespace Memb

open Turing.MultiTapeTM ComputableInPolyTime Problem

abbrev encMap : List (ℕ × ℕ) ↪ List Bool := encList (encPair encNat encNat)

/-- Read a finite map given as an association list; unlisted values are fixed. -/
def look (m : List (ℕ × ℕ)) (u : ℕ) : ℕ := ((m.find? fun p => p.1 == u).map Prod.snd).getD u

def isHomB (I : List Atom) (a : List ℕ) (J : List Atom) (b : List ℕ) (m : List (ℕ × ℕ)) : Bool :=
  I.all (fun f => J.contains (f.1, f.2.map (look m))) && a.map (look m) == b

def adomL (I : List Atom) : List ℕ := I.flatMap (·.2)

def notSurjB (I : List Atom) (m : List (ℕ × ℕ)) : Bool :=
  (adomL I).any fun v => !(adomL I).any fun u => look m u == v

theorem look_pt : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => look p.1 p.2)
    (encPair encMap encNat) encNat := by
  unfold look
  polytime

theorem look_pt' {γ : Type} {enc : γ ↪ List Bool} {m : γ → List (ℕ × ℕ)} {u : γ → ℕ}
    (hm : ComputableInPolyTime m enc encMap) (hu : ComputableInPolyTime u enc encNat) :
    ComputableInPolyTime (fun x => look (m x) (u x)) enc encNat :=
  look_pt.comp (hm.prod hu)

abbrev HomIn := (List Atom × List ℕ) × ((List Atom × List ℕ) × List (ℕ × ℕ))
abbrev encHomIn : HomIn ↪ List Bool :=
  encPair (encPair (encList Spec.encAtom) (encList encNat))
    (encPair (encPair (encList Spec.encAtom) (encList encNat)) encMap)

theorem isHomB_pt : ComputableInPolyTime
    (fun p : HomIn => isHomB p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2) encHomIn encBool := by
  have hl : ComputableInPolyTime (fun p : (HomIn × Atom) × ℕ => look p.1.1.2.2 p.2)
      (encPair (encPair encHomIn Spec.encAtom) encNat) encNat :=
    look_pt' (by polytime) (by polytime)
  have hl2 : ComputableInPolyTime (fun p : HomIn × ℕ => look p.1.2.2 p.2)
      (encPair encHomIn encNat) encNat :=
    look_pt' (by polytime) (by polytime)
  have hmap : ComputableInPolyTime (fun p : HomIn × Atom => p.2.2.map (look p.1.2.2))
      (encPair encHomIn Spec.encAtom) (encList encNat) := by
    polytime
  have hmap2 : ComputableInPolyTime (fun p : HomIn => p.1.2.map (look p.2.2))
      encHomIn (encList encNat) := by
    polytime
  unfold isHomB
  polytime

theorem isHomB_pt' {γ : Type} {enc : γ ↪ List Bool} {I J : γ → List Atom} {a b : γ → List ℕ}
    {m : γ → List (ℕ × ℕ)}
    (hI : ComputableInPolyTime I enc (encList Spec.encAtom))
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hJ : ComputableInPolyTime J enc (encList Spec.encAtom))
    (hb : ComputableInPolyTime b enc (encList encNat))
    (hm : ComputableInPolyTime m enc encMap) :
    ComputableInPolyTime (fun x => isHomB (I x) (a x) (J x) (b x) (m x)) enc encBool :=
  isHomB_pt.comp ((hI.prod ha).prod ((hJ.prod hb).prod hm))

theorem notSurjB_pt : ComputableInPolyTime (fun p : List Atom × List (ℕ × ℕ) => notSurjB p.1 p.2)
    (encPair (encList Spec.encAtom) encMap) encBool := by
  have hl : ComputableInPolyTime (fun p : ((List Atom × List (ℕ × ℕ)) × ℕ) × ℕ => look p.1.1.2 p.2)
      (encPair (encPair (encPair (encList Spec.encAtom) encMap) encNat) encNat) encNat :=
    look_pt' (by polytime) (by polytime)
  have had : ComputableInPolyTime (fun p : List Atom × List (ℕ × ℕ) => adomL p.1)
      (encPair (encList Spec.encAtom) encMap) (encList encNat) := by
    unfold adomL; polytime
  have had2 : ComputableInPolyTime (fun p : (List Atom × List (ℕ × ℕ)) × ℕ => adomL p.1.1)
      (encPair (encPair (encList Spec.encAtom) encMap) encNat) (encList encNat) :=
    had.comp (fst _ _)
  have hin : ComputableInPolyTime (fun p : (List Atom × List (ℕ × ℕ)) × ℕ =>
      (adomL p.1.1).any fun u => look p.1.2 u == p.2)
      (encPair (encPair (encList Spec.encAtom) encMap) encNat) encBool :=
    anyWithInput had2 (by polytime)
  unfold notSurjB
  exact anyWithInput had (bool_not.comp hin)

def atomOverB (S : List ℕ) (f : Atom) : Bool :=
  S.zipIdx.any fun p => decide (p.2 = f.1) && decide (p.1 = f.2.length)

def wfCQB (S : List ℕ) (a : List ℕ) (body : List Atom) : Bool :=
  body.all (atomOverB S) && a.all (fun v => body.any fun f => f.2.contains v) && decide a.Nodup

def wfB (x : Instance) : Bool :=
  wfCQB x.schema x.query.answer x.query.body &&
    (x.pos ++ x.neg).all fun e => e.facts.all (atomOverB x.schema) &&
      e.tuple.length == x.query.answer.length

def symsL (x : Instance) : List ℕ :=
  x.query.body.map Prod.fst ++ (x.pos ++ x.neg).flatMap fun e => e.facts.map Prod.fst

def dd (A : List Atom) : List Atom := A.eraseDupsBy fun f g => decide (f = g)

def sdCard (A B : List Atom) : ℕ :=
  ((dd A).filter fun f => !B.contains f).length + ((dd B).filter fun f => !A.contains f).length

/-- Witnesses: a core `C₁` of the query, the repaired query body `J`, a homomorphism from the
query to `C₁`, and homomorphisms from `J` to the positive examples. -/
abbrev Wit := List Atom × List Atom × List (ℕ × ℕ) × List (List (ℕ × ℕ))

abbrev encWit : Wit ↪ List Bool :=
  encPair (encList Spec.encAtom) (encPair (encList Spec.encAtom) (encPair encMap (encList encMap)))

def pcheck (x : Instance) (W : Wit) : Bool :=
  wfB x && W.1.all (fun f => x.query.body.contains f) &&
    isHomB x.query.body x.query.answer W.1 x.query.answer W.2.2.1 &&
    wfCQB x.schema x.query.answer W.2.1 && W.2.1.all (fun f => (symsL x).contains f.1) &&
    W.2.2.2.length == x.pos.length &&
    (x.pos.zip W.2.2.2).all (fun p => isHomB W.2.1 x.query.answer p.1.facts p.1.tuple p.2) &&
    decide (sdCard W.1 W.2.1 ≤ x.bound)

theorem atomOverB_pt : ComputableInPolyTime (fun p : List ℕ × Atom => atomOverB p.1 p.2)
    (encPair (encList encNat) Spec.encAtom) encBool := by
  have hz : ComputableInPolyTime (fun p : List ℕ × Atom => p.1.zipIdx)
      (encPair (encList encNat) Spec.encAtom) (encList (encPair encNat encUnary)) :=
    (zipIdx encNat).comp (fst _ _)
  have h1 : ComputableInPolyTime (fun p : (List ℕ × Atom) × (ℕ × ℕ) => p.2.2)
      (encPair (encPair (encList encNat) Spec.encAtom) (encPair encNat encUnary)) encNat :=
    unary_to_binary.comp (by polytime)
  have h2 : ComputableInPolyTime (fun p : (List ℕ × Atom) × (ℕ × ℕ) => p.1.2.2.length)
      (encPair (encPair (encList encNat) Spec.encAtom) (encPair encNat encUnary)) encNat :=
    unary_to_binary.comp (by polytime)
  have h3 : ComputableInPolyTime (fun p : (List ℕ × Atom) × (ℕ × ℕ) => p.1.2.1)
      (encPair (encPair (encList encNat) Spec.encAtom) (encPair encNat encUnary)) encNat := by
    polytime
  have h4 : ComputableInPolyTime (fun p : (List ℕ × Atom) × (ℕ × ℕ) => p.2.1)
      (encPair (encPair (encList encNat) Spec.encAtom) (encPair encNat encUnary)) encNat := by
    polytime
  unfold atomOverB
  exact anyWithInput hz (bool_and' (decide_eq' h1 h3) (decide_eq' h4 h2))

theorem atomOverB_pt' {γ : Type} {enc : γ ↪ List Bool} {S : γ → List ℕ} {f : γ → Atom}
    (hS : ComputableInPolyTime S enc (encList encNat))
    (hf : ComputableInPolyTime f enc Spec.encAtom) :
    ComputableInPolyTime (fun x => atomOverB (S x) (f x)) enc encBool :=
  atomOverB_pt.comp (hS.prod hf)

theorem wfCQB_pt {γ : Type} {enc : γ ↪ List Bool} {S : γ → List ℕ} {a : γ → List ℕ}
    {B : γ → List Atom}
    (hS : ComputableInPolyTime S enc (encList encNat))
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hB : ComputableInPolyTime B enc (encList Spec.encAtom)) :
    ComputableInPolyTime (fun x => wfCQB (S x) (a x) (B x)) enc encBool := by
  have h1 : ComputableInPolyTime (fun x => (B x).all (atomOverB (S x))) enc encBool :=
    allWithInput hB (atomOverB_pt' (hS.comp (fst _ _)) (snd _ _))
  have h2 : ComputableInPolyTime (fun x => (a x).all fun v => (B x).any fun f => f.2.contains v)
      enc encBool := by
    have hBv : ComputableInPolyTime (fun p : γ × ℕ => B p.1) (encPair enc encNat)
        (encList Spec.encAtom) := hB.comp (fst _ _)
    exact allWithInput ha (anyWithInput hBv (by polytime))
  have h3 : ComputableInPolyTime (fun x => decide (a x).Nodup) enc encBool := decide_nodup ha
  unfold wfCQB
  exact bool_and' (bool_and' h1 h2) h3

abbrev encI := Spec.enc

theorem schema_pt : ComputableInPolyTime (fun x : Instance => x.schema) encI (encList encNat) :=
  Spec.encInstance_schema_polyTime .id'
theorem query_pt : ComputableInPolyTime (fun x : Instance => x.query) encI Spec.encCQ :=
  Spec.encInstance_query_polyTime .id'
theorem pos_pt : ComputableInPolyTime (fun x : Instance => x.pos) encI (encList Spec.encDataExample) :=
  Spec.encInstance_pos_polyTime .id'
theorem neg_pt : ComputableInPolyTime (fun x : Instance => x.neg) encI (encList Spec.encDataExample) :=
  Spec.encInstance_neg_polyTime .id'
theorem bound_pt : ComputableInPolyTime (fun x : Instance => x.bound) encI encUnary :=
  Spec.encInstance_bound_polyTime .id'
theorem answer_pt : ComputableInPolyTime (fun x : Instance => x.query.answer) encI (encList encNat) :=
  Spec.encCQ_answer_polyTime query_pt
theorem body_pt : ComputableInPolyTime (fun x : Instance => x.query.body) encI
    (encList Spec.encAtom) :=
  Spec.encCQ_body_polyTime query_pt

theorem wfB_pt : ComputableInPolyTime wfB encI encBool := by
  have h1 := wfCQB_pt schema_pt answer_pt body_pt
  have hex : ComputableInPolyTime (fun x : Instance => x.pos ++ x.neg) encI
      (encList Spec.encDataExample) := listAppend' pos_pt neg_pt
  have hf : ComputableInPolyTime (fun p : Instance × DataExample => p.2.facts)
      (encPair encI Spec.encDataExample) (encList Spec.encAtom) :=
    Spec.encDataExample_facts_polyTime (snd _ _)
  have ht : ComputableInPolyTime (fun p : Instance × DataExample => p.2.tuple)
      (encPair encI Spec.encDataExample) (encList encNat) :=
    Spec.encDataExample_tuple_polyTime (snd _ _)
  have h2 : ComputableInPolyTime (fun p : Instance × DataExample =>
      p.2.facts.all (atomOverB p.1.schema)) (encPair encI Spec.encDataExample) encBool :=
    allWithInput hf (atomOverB_pt' (schema_pt.comp ((fst _ _).comp (fst _ _))) (snd _ _))
  have h3 : ComputableInPolyTime (fun p : Instance × DataExample =>
      p.2.tuple.length == p.1.query.answer.length) (encPair encI Spec.encDataExample) encBool := by
    have := answer_pt.comp (fst encI Spec.encDataExample)
    polytime
  unfold wfB
  exact bool_and' h1 (allWithInput hex (bool_and' h2 h3))

theorem symsL_pt : ComputableInPolyTime symsL encI (encList encNat) := by
  have hex : ComputableInPolyTime (fun x : Instance => x.pos ++ x.neg) encI
      (encList Spec.encDataExample) := listAppend' pos_pt neg_pt
  have hf : ComputableInPolyTime (fun p : Instance × DataExample => p.2.facts.map Prod.fst)
      (encPair encI Spec.encDataExample) (encList encNat) := by
    have := Spec.encDataExample_facts_polyTime (snd encI Spec.encDataExample)
    polytime
  have := body_pt
  unfold symsL
  exact listAppend' (by polytime) (flatMapWithInput hex hf)

theorem dd_pt {γ : Type} {enc : γ ↪ List Bool} {A : γ → List Atom}
    (hA : ComputableInPolyTime A enc (encList Spec.encAtom)) :
    ComputableInPolyTime (fun x => dd (A x)) enc (encList Spec.encAtom) :=
  eraseDupsByWithInput hA (decide_eq' (fst _ _).snd' (snd _ _))

theorem sdCard_pt {γ : Type} {enc : γ ↪ List Bool} {A B : γ → List Atom}
    (hA : ComputableInPolyTime A enc (encList Spec.encAtom))
    (hB : ComputableInPolyTime B enc (encList Spec.encAtom)) :
    ComputableInPolyTime (fun x => sdCard (A x) (B x)) enc encUnary := by
  have h1 := dd_pt hA
  have h2 := dd_pt hB
  unfold sdCard
  polytime

theorem pcheck_pt : ComputableInPolyTime (fun p : Instance × Wit => pcheck p.1 p.2)
    (encPair encI encWit) encBool := by
  have hx : ComputableInPolyTime (fun p : Instance × Wit => p.1) (encPair encI encWit) encI :=
    fst _ _
  have hC : ComputableInPolyTime (fun p : Instance × Wit => p.2.1) (encPair encI encWit)
      (encList Spec.encAtom) := by polytime
  have hJ : ComputableInPolyTime (fun p : Instance × Wit => p.2.2.1) (encPair encI encWit)
      (encList Spec.encAtom) := by polytime
  have hm : ComputableInPolyTime (fun p : Instance × Wit => p.2.2.2.1) (encPair encI encWit)
      encMap := by polytime
  have hms : ComputableInPolyTime (fun p : Instance × Wit => p.2.2.2.2) (encPair encI encWit)
      (encList encMap) := by polytime
  have hb := body_pt.comp hx
  have ha := answer_pt.comp hx
  have hs := schema_pt.comp hx
  have hp := pos_pt.comp hx
  have hbd := bound_pt.comp hx
  have c1 := wfB_pt.comp hx
  have c2 : ComputableInPolyTime (fun p : Instance × Wit => p.2.1.all
      (fun f => p.1.query.body.contains f)) (encPair encI encWit) encBool :=
    allWithInput hC (contains (hb.comp (fst _ _)) (snd _ _))
  have c3 := isHomB_pt' hb ha hC ha hm
  have c4 := wfCQB_pt hs ha hJ
  have c5 : ComputableInPolyTime (fun p : Instance × Wit => p.2.2.1.all
      (fun f => (symsL p.1).contains f.1)) (encPair encI encWit) encBool :=
    allWithInput hJ (contains ((symsL_pt.comp hx).comp (fst _ _)) (by polytime))
  have c6 : ComputableInPolyTime (fun p : Instance × Wit => p.2.2.2.2.length == p.1.pos.length)
      (encPair encI encWit) encBool := by polytime
  have hz : ComputableInPolyTime (fun p : Instance × Wit => p.1.pos.zip p.2.2.2.2)
      (encPair encI encWit) (encList (encPair Spec.encDataExample encMap)) :=
    (zip _ _).comp (hp.prod hms)
  have c7 : ComputableInPolyTime (fun p : Instance × Wit => (p.1.pos.zip p.2.2.2.2).all
      (fun q => isHomB p.2.2.1 p.1.query.answer q.1.facts q.1.tuple q.2))
      (encPair encI encWit) encBool := by
    refine allWithInput hz (isHomB_pt' (hJ.comp (fst _ _)) (ha.comp (fst _ _))
      (Spec.encDataExample_facts_polyTime (snd _ _).fst')
      (Spec.encDataExample_tuple_polyTime (snd _ _).fst') (snd _ _).snd')
  have c8 : ComputableInPolyTime (fun p : Instance × Wit => decide (sdCard p.2.1 p.2.2.1 ≤ p.1.bound))
      (encPair encI encWit) encBool :=
    unary_le.comp ((sdCard_pt hC hJ).prod hbd)
  unfold pcheck
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and' c1 c2) c3)
    c4) c5) c6) c7) c8

end Memb
