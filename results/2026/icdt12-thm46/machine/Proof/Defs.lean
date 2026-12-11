import Spec
import CslibFrontier.Computability.Complexity.Problems.Coloring
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Tactic.PolyTime
/-!
# Auxiliary definitions for the proof of Theorem 4.6 (1): the NP verifier and its cost

The verifier guesses an assignment of the query variables (an association list `w`, read by
`gOf`), and checks: well-formedness of the input (`wfB`), that the assignment sends the head to
the requested tuple, and that the number of distinct body images missing from the database (the
size of the minimal insertion-only repair witnessed by the assignment) is at most the bound.
-/

open Turing.MultiTapeTM Cslib.Complexity

namespace MAProof

attribute [fun_prop] Spec.encInstance_mk_polyTime Spec.encQuery_mk_polyTime
  Spec.encInstance_query_polyTime Spec.encInstance_db_polyTime Spec.encInstance_tuple_polyTime
  Spec.encInstance_bound_polyTime Spec.encQuery_head_polyTime Spec.encQuery_body_polyTime

def gOf (w : List (ℕ × ℕ)) (v : ℕ) : ℕ := ((w.filter fun p => decide (p.1 = v)).map Prod.snd).headD 0

theorem gOf_poly : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => gOf p.1 p.2)
    (encPair (encList (encPair encNat encNat)) encNat) encNat := by
  unfold gOf
  fun_prop

def wtB (Sig : List ℕ) (f : ℕ × List ℕ) : Bool :=
  decide (f.1 < Sig.length) && decide (f.2.length = Sig.getD f.1 0)

theorem wtB_poly (Sig : List ℕ) : ComputableInPolyTime (wtB Sig) Spec.encFact encBool := by
  unfold wtB Spec.encFact
  have hS : ComputableInPolyTime (fun _ : ℕ × List ℕ => Sig) (encPair encNat (encList encNat))
    (encList encNat) := ComputableInPolyTime.const _
  have hL : ComputableInPolyTime (fun _ : ℕ × List ℕ => Sig.length) (encPair encNat (encList encNat))
    encNat := ComputableInPolyTime.const _
  open ComputableInPolyTime in
  exact bool_and' (binary_lt' (fst _ _) hL)
    (decide_eq' (length_list_binary' (snd _ _)) (listGetD_binary (encA := encNat) 0 hS (fst _ _)))

def nodupB (l : List ℕ) : Bool := l.zipIdx.all fun e => decide (l.idxOf e.1 = e.2)

theorem nodupB_poly : ComputableInPolyTime nodupB (encList encNat) encBool := by
  unfold nodupB
  fun_prop

@[fun_prop] theorem gOf_comp {γ : Type} {enc : γ ↪ List Bool} {w : γ → List (ℕ × ℕ)} {v : γ → ℕ}
    (hw : ComputableInPolyTime w enc (encList (encPair encNat encNat)))
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun c => gOf (w c) (v c)) enc encNat :=
  gOf_poly.comp (hw.prod hv)

@[fun_prop] theorem wtB_comp (Sig : List ℕ) {γ : Type} {enc : γ ↪ List Bool} {f : γ → ℕ × List ℕ}
    (hf : ComputableInPolyTime f enc Spec.encFact) :
    ComputableInPolyTime (fun c => wtB Sig (f c)) enc encBool :=
  (wtB_poly Sig).comp hf

@[fun_prop] theorem nodupB_comp {γ : Type} {enc : γ ↪ List Bool} {f : γ → List ℕ}
    (hf : ComputableInPolyTime f enc (encList encNat)) :
    ComputableInPolyTime (fun c => nodupB (f c)) enc encBool :=
  nodupB_poly.comp hf

def wfB (Sig : List ℕ) (x : Problem.Instance) : Bool :=
  x.query.body.all (fun α => wtB Sig α && nodupB α.2) && nodupB x.query.head &&
  x.query.head.all (fun v => x.query.body.any fun α => α.2.contains v) &&
  x.db.all (wtB Sig) && decide (x.tuple.length = x.query.head.length)

theorem wfB_poly (Sig : List ℕ) : ComputableInPolyTime (wfB Sig) Spec.enc encBool := by
  unfold wfB Spec.enc
  fun_prop

def newFacts (x : Problem.Instance) (g : ℕ → ℕ) : List (ℕ × List ℕ) :=
  (x.query.body.map fun α => (α.1, α.2.map g)).filter fun f => !(x.db.contains f)

def distinctCount (l : List (ℕ × List ℕ)) : ℕ :=
  (selectDistinct l (List.replicate l.length true)).length

theorem distinctCount_poly : ComputableInPolyTime distinctCount (encList Spec.encFact) encNat := by
  unfold distinctCount
  have h := computableInPolyTime_selectDistinct Spec.encFact
  have hr : ComputableInPolyTime (fun l : List (ℕ × List ℕ) => (l, List.replicate l.length true))
      (encList Spec.encFact) (encPair (encList Spec.encFact) encBits) := by fun_prop
  exact ComputableInPolyTime.length_list_binary' (h.comp hr)

@[fun_prop] theorem distinctCount_comp {γ : Type} {enc : γ ↪ List Bool} {f : γ → List (ℕ × List ℕ)}
    (hf : ComputableInPolyTime f enc (encList Spec.encFact)) :
    ComputableInPolyTime (fun c => distinctCount (f c)) enc encNat :=
  distinctCount_poly.comp hf

def check (Sig : List ℕ) (p : Problem.Instance × List (ℕ × ℕ)) : Bool :=
  wfB Sig p.1 && decide (p.1.query.head.map (gOf p.2) = p.1.tuple) &&
    decide (distinctCount (newFacts p.1 (gOf p.2)) ≤ p.1.bound)

theorem newFacts_poly : ComputableInPolyTime (fun p : Problem.Instance × List (ℕ × ℕ) => newFacts p.1 (gOf p.2))
    (encPair Spec.enc (encList (encPair encNat encNat))) (encList Spec.encFact) := by
  unfold newFacts Spec.enc Spec.encFact
  fun_prop

@[fun_prop] theorem wfB_comp (Sig : List ℕ) {γ : Type} {enc : γ ↪ List Bool} {f : γ → Problem.Instance}
    (hf : ComputableInPolyTime f enc Spec.enc) :
    ComputableInPolyTime (fun c => wfB Sig (f c)) enc encBool :=
  (wfB_poly Sig).comp hf

theorem check_poly (Sig : List ℕ) : ComputableInPolyTime (check Sig)
    (encPair Spec.enc (encList (encPair encNat encNat))) encBool := by
  unfold check
  have := newFacts_poly
  fun_prop

end MAProof
