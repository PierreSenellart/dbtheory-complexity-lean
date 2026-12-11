import Proof.Check
open Turing.MultiTapeTM
namespace Proof
open Problem Spec

@[fun_prop] theorem posTerms_poly : ComputableInPolyTime posTerms enc (encList encTerm) := by
  unfold posTerms; fun_prop

theorem okT_poly0 : ComputableInPolyTime (fun p : Instance × Term => okT p.1 p.2)
    (encPair enc encTerm) encBool := by
  unfold okT; fun_prop

@[fun_prop] theorem okT_poly {γ : Type} {encIn : γ ↪ List Bool} {f : γ → Instance} {g : γ → Term}
    (hf : ComputableInPolyTime f encIn enc) (hg : ComputableInPolyTime g encIn encTerm) :
    ComputableInPolyTime (fun x => okT (f x) (g x)) encIn encBool :=
  okT_poly0.comp (hf.prod hg)

theorem wfB_poly : ComputableInPolyTime wfB enc encBool := by
  unfold wfB; fun_prop

theorem conn_poly0 : ComputableInPolyTime (fun p : List (List Term) × Term × Term => conn p.1 p.2.1 p.2.2)
    (encPair (encList (encList encTerm)) (encPair encTerm encTerm)) encBool := by
  unfold conn; fun_prop

@[fun_prop] theorem conn_poly {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List (List Term)}
    {g h : γ → Term}
    (hf : ComputableInPolyTime f encIn (encList (encList encTerm)))
    (hg : ComputableInPolyTime g encIn encTerm) (hh : ComputableInPolyTime h encIn encTerm) :
    ComputableInPolyTime (fun x => conn (f x) (g x) (h x)) encIn encBool :=
  conn_poly0.comp (hf.prod (hg.prod hh))

theorem validPath_poly0 : ComputableInPolyTime (fun p : Instance × List Term => validPath p.1 p.2)
    (encPair enc (encList encTerm)) encBool := by
  unfold validPath; fun_prop

@[fun_prop] theorem validPath_poly {γ : Type} {encIn : γ ↪ List Bool} {f : γ → Instance}
    {g : γ → List Term}
    (hf : ComputableInPolyTime f encIn enc) (hg : ComputableInPolyTime g encIn (encList encTerm)) :
    ComputableInPolyTime (fun x => validPath (f x) (g x)) encIn encBool :=
  validPath_poly0.comp (hf.prod hg)

theorem lookupG_poly0 : ComputableInPolyTime (fun p : List (Term × Term) × Term => lookupG p.1 p.2)
    (encPair (encList (encPair encTerm encTerm)) encTerm) encTerm := by
  unfold lookupG; fun_prop

@[fun_prop] theorem lookupG_poly {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List (Term × Term)}
    {g : γ → Term}
    (hf : ComputableInPolyTime f encIn (encList (encPair encTerm encTerm)))
    (hg : ComputableInPolyTime g encIn encTerm) :
    ComputableInPolyTime (fun x => lookupG (f x) (g x)) encIn encTerm :=
  lookupG_poly0.comp (hf.prod hg)

theorem mapT_poly0 : ComputableInPolyTime
    (fun p : (Instance × List (Term × Term)) × Term => mapT p.1.1 p.1.2 p.2)
    (encPair (encPair enc (encList (encPair encTerm encTerm))) encTerm) encTerm := by
  unfold mapT; fun_prop

@[fun_prop] theorem mapT_poly {γ : Type} {encIn : γ ↪ List Bool} {f : γ → Instance}
    {G : γ → List (Term × Term)} {g : γ → Term}
    (hf : ComputableInPolyTime f encIn enc)
    (hG : ComputableInPolyTime G encIn (encList (encPair encTerm encTerm)))
    (hg : ComputableInPolyTime g encIn encTerm) :
    ComputableInPolyTime (fun x => mapT (f x) (G x) (g x)) encIn encTerm :=
  mapT_poly0.comp ((hf.prod hG).prod hg)

abbrev encW : W ↪ List Bool :=
  encPair (encPair encTerm encTerm) (encPair (encList encAtom)
    (encPair (encList (encPair encTerm encTerm)) (encPair (encList encAtom)
      (encList (encList encTerm)))))

theorem checkAB_poly : ComputableInPolyTime (fun x : Instance × W => checkAB x.1 x.2)
    (encPair enc encW) encBool := by
  unfold checkAB; fun_prop

theorem checkC_poly : ComputableInPolyTime (fun x : Instance × W => checkC x.1 x.2)
    (encPair enc encW) encBool := by
  unfold checkC; fun_prop


@[fun_prop] theorem wfB_poly' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → Instance}
    (hf : ComputableInPolyTime f encIn enc) :
    ComputableInPolyTime (fun x => wfB (f x)) encIn encBool := wfB_poly.comp hf

@[fun_prop] theorem checkAB_poly' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → Instance}
    {g : γ → W} (hf : ComputableInPolyTime f encIn enc) (hg : ComputableInPolyTime g encIn encW) :
    ComputableInPolyTime (fun x => checkAB (f x) (g x)) encIn encBool :=
  checkAB_poly.comp (hf.prod hg)

@[fun_prop] theorem checkC_poly' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → Instance}
    {g : γ → W} (hf : ComputableInPolyTime f encIn enc) (hg : ComputableInPolyTime g encIn encW) :
    ComputableInPolyTime (fun x => checkC (f x) (g x)) encIn encBool :=
  checkC_poly.comp (hf.prod hg)

theorem check_poly : ComputableInPolyTime check (encPair enc encW) encBool := by
  unfold check; fun_prop

/-- Decoder for terms. -/
def decTerm : Decoder encTerm :=
  Decoder.map (Decoder.sum Decoder.nat Decoder.nat) ofSum termToSum termToSum_ofSum'
    (fun s => by rw [encTerm_apply, termToSum_ofSum])
where termToSum_ofSum' (t : Term) : ofSum (termToSum t) = t := ofSum_termToSum t

def decAtom : Decoder encAtom :=
  Decoder.map (Decoder.pair Decoder.nat (Decoder.list decTerm)) ofPair atomToPair
    (fun _ => rfl) (fun _ => rfl)

def decW : Decoder encW :=
  Decoder.pair (Decoder.pair decTerm decTerm) (Decoder.pair (Decoder.list decAtom)
    (Decoder.pair (Decoder.list (Decoder.pair decTerm decTerm)) (Decoder.pair (Decoder.list decAtom)
      (Decoder.list (Decoder.list decTerm)))))

end Proof
