import Proof.Raw

/-!
# The coNP verifier

For a raw instance `r` and the bound `n` on the number of examples:

* `prodFacts n r` are the facts of the direct product of (the first `n`) positive examples; an
  element of the product is the list of its components. With no positive example, the product is
  the one-element instance with all facts over the relation symbols occurring in `r` (`units`).
* `piT n r` is the distinguished tuple of the product.
* `safeB n r`: every element of the distinguished tuple occurs in a fact of the product.
* `factOK h pi e f`: for the product fact `f = R(c₁, …, cₘ)`, every atom `R(w₁, …, wₘ)` with each
  `wⱼ` either `h cⱼ` or the `i`-th value of the tuple of `e` where `πᵢ = cⱼ` is a fact of `e`.
  This is the homomorphism condition for the expansion of the product in which each answer variable
  gets a fresh copy (`Proof.Key`). It is decided through a closure test, in polynomial time.
-/

open Turing.MultiTapeTM Problem

namespace Proof

abbrev PF := ℕ × List (List ℕ)
abbrev encPF : PF ↪ List Bool := encPair encNat (encList (encList encNat))
/-- Witnesses: the index of a negative example and an association list for a homomorphism. -/
abbrev W := ℕ × List (List ℕ × ℕ)
abbrev encW : W ↪ List Bool := encPair encUnary (encList (encPair (encList encNat) encNat))

def allAtoms (r : RInst) : List Atom := r.1.body ++ r.2.1.flatMap (·.1) ++ r.2.2.flatMap (·.1)

def units (r : RInst) : List PF :=
  (allAtoms r).map (fun a => (a.rel, a.args.map (fun _ => ([] : List ℕ))))

def step (acc : List PF) (e : REx) : List PF :=
  acc.flatMap (fun f => (e.1.filter (fun a => a.rel = f.1 ∧ a.args.length = f.2.length)).map
    (fun a => (f.1, (f.2.zip a.args).map (fun p => p.1 ++ [p.2]))))

def prodFacts (n : ℕ) (r : RInst) : List PF := (r.2.1.take n).foldl step (units r)

def piT (n : ℕ) (r : RInst) : List (List ℕ) :=
  r.1.head.zipIdx.map (fun p => (r.2.1.take n).map (fun e => e.2.getD p.2 0))

def safeB (n : ℕ) (r : RInst) : Bool :=
  (piT n r).all (fun c => (prodFacts n r).any (fun f => decide (c ∈ f.2)))

def lookup (hl : List (List ℕ × ℕ)) (c : List ℕ) : ℕ :=
  ((hl.find? (fun p => p.1 = c)).map (·.2)).getD 0

def Sset (h : List ℕ → ℕ) (pi : List (List ℕ)) (t : List ℕ) (c : List ℕ) : List ℕ :=
  h c :: ((pi.zip t).filter (fun p => p.1 = c)).map (·.2)

/-- The atoms of `e` passing the test of a product fact `f`, with sets of allowed values `Ss`. -/
def tset (Ss : List (List ℕ)) (e : REx) (f : PF) : List Atom :=
  e.1.filter (fun a => a.rel = f.1 ∧ a.args.length = f.2.length ∧
    (a.args.zip Ss).all (fun p => decide (p.1 ∈ p.2)))

def closureOK (Ss : List (List ℕ)) (T : List Atom) : Bool :=
  !T.isEmpty && T.all (fun a => Ss.zipIdx.all (fun Sj => Sj.1.all (fun s =>
    T.any (fun b => b.args.zipIdx.all (fun vi =>
      if vi.2 = Sj.2 then vi.1 = s else vi.1 = a.args.getD vi.2 0)))))

def factOK (h : List ℕ → ℕ) (pi : List (List ℕ)) (e : REx) (f : PF) : Bool :=
  closureOK (f.2.map (Sset h pi e.2)) (tset (f.2.map (Sset h pi e.2)) e f)

def wfB (r : RInst) : Bool :=
  r.1.head.all (fun x => r.1.body.any (fun a => decide (x ∈ a.args))) &&
  r.1.head.all (fun a => r.1.head.count a == 1) &&
  r.2.1.all (fun e => e.2.length == r.1.head.length) &&
  r.2.2.all (fun e => e.2.length == r.1.head.length) &&
  (allAtoms r).all (fun a => (allAtoms r).all (fun c =>
    !(a.rel == c.rel) || a.args.length == c.args.length))

/-- The verifier for the complement of the problem with bound `b`. -/
def check (b : ℕ) (p : RInst × W) : Bool :=
  !(wfB p.1 && decide (p.1.2.1.length + p.1.2.2.length ≤ b)) || !(safeB b p.1) ||
    (decide (p.2.1 < p.1.2.2.length) &&
      (prodFacts b p.1).all (factOK (lookup p.2.2) (piT b p.1) (p.1.2.2.getD p.2.1 default)))

/-! ### Polynomial-time certificates -/

theorem units_pt : ComputableInPolyTime units encRInst (encList encPF) := by
  unfold units allAtoms; polytime

theorem step_pt : ComputableInPolyTime (fun p : List PF × REx => step p.1 p.2)
    (encPair (encList encPF) encREx) (encList encPF) := by
  unfold step; polytime

theorem prodFacts_succ (n : ℕ) (r : RInst) : prodFacts (n+1) r =
    if n < r.2.1.length then step (prodFacts n r) (r.2.1.getD n default) else prodFacts n r := by
  unfold prodFacts
  split_ifs with h
  · rw [List.take_succ_eq_append_getElem h, List.foldl_append]
    simp [List.getD_eq_getElem?_getD, h]
  · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

theorem prodFacts_pt (n : ℕ) : ComputableInPolyTime (prodFacts n) encRInst (encList encPF) := by
  induction n with
  | zero =>
    have : prodFacts 0 = units := by funext r; simp [prodFacts]
    rw [this]; exact units_pt
  | succ n ih =>
    have h := funext (prodFacts_succ n)
    rw [h]
    have hs := step_pt
    polytime

theorem piT_pt (n : ℕ) : ComputableInPolyTime (piT n) encRInst (encList (encList encNat)) := by
  unfold piT; polytime

theorem safeB_pt (n : ℕ) : ComputableInPolyTime (safeB n) encRInst encBool := by
  have h1 := prodFacts_pt n
  have h2 := piT_pt n
  unfold safeB; polytime

theorem factOK_pt : ComputableInPolyTime
    (fun p : ((List (List ℕ × ℕ) × List (List ℕ)) × REx) × PF =>
      factOK (lookup p.1.1.1) p.1.1.2 p.1.2 p.2)
    (encPair (encPair (encPair (encList (encPair (encList encNat) encNat))
      (encList (encList encNat))) encREx) encPF) encBool := by
  unfold factOK closureOK tset Sset lookup; polytime

theorem wfB_pt : ComputableInPolyTime wfB encRInst encBool := by
  unfold wfB allAtoms; polytime

def homPar (b : ℕ) (p : RInst × W) : (List (List ℕ × ℕ) × List (List ℕ)) × REx :=
  ((p.2.2, piT b p.1), p.1.2.2.getD p.2.1 default)

theorem homPar_pt (b : ℕ) : ComputableInPolyTime (homPar b) (encPair encRInst encW)
    (encPair (encPair (encList (encPair (encList encNat) encNat)) (encList (encList encNat))) encREx) := by
  have h2 : ComputableInPolyTime (fun p : RInst × W => piT b p.1) (encPair encRInst encW)
      (encList (encList encNat)) := (piT_pt b).comp (ComputableInPolyTime.fst _ _)
  unfold homPar; polytime

theorem homOK_pt (b : ℕ) : ComputableInPolyTime
    (fun p : RInst × W => (prodFacts b p.1).all fun f =>
      (fun q : ((List (List ℕ × ℕ) × List (List ℕ)) × REx) × PF =>
        factOK (lookup q.1.1.1) q.1.1.2 q.1.2 q.2) (homPar b p, f))
    (encPair encRInst encW) encBool := by
  have h1 : ComputableInPolyTime (fun p : RInst × W => prodFacts b p.1) (encPair encRInst encW)
      (encList encPF) := (prodFacts_pt b).comp (ComputableInPolyTime.fst _ _)
  exact ComputableInPolyTime.allWith factOK_pt (homPar_pt b) h1

theorem check_eq (b : ℕ) (p : RInst × W) : check b p =
    (!(wfB p.1 && decide (p.1.2.1.length + p.1.2.2.length ≤ b)) || !(safeB b p.1) ||
    (decide (p.2.1 < p.1.2.2.length) &&
      (prodFacts b p.1).all fun f =>
      (fun q : ((List (List ℕ × ℕ) × List (List ℕ)) × REx) × PF =>
        factOK (lookup q.1.1.1) q.1.1.2 q.1.2 q.2) (homPar b p, f))) := rfl

theorem check_pt (b : ℕ) : ComputableInPolyTime (check b) (encPair encRInst encW) encBool := by
  have h3 := safeB_pt b
  have h4 := homOK_pt b
  have h5 := wfB_pt
  rw [funext (check_eq b)]
  polytime

end Proof
