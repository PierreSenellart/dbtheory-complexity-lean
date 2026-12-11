import Proof.Construction
import Proof.PolyUnion

/-!
# Computed versions of the automata

The automata of `Proof.Construction` are defined through classes of letters given by predicates.
Here the same chains are written with explicit lists of codes, built from operations that the
polynomial-time calculus certifies. The two versions have the same classes as sets
(`Proof.CompEquiv`), hence the same languages.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PartB

open Turing Chains Ltr

variable {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

section Comp

variable (k Q)

/-- The code of the header with input position `ip` and core index `hc`. -/
noncomputable def hcode (ip hc : ℕ) : ℕ := 3 + CC k + ip * HC k Q + hc

open Classical in
/-- Codes of the contents satisfying `P` (a constant list). -/
noncomputable def contsC (P : Content k → Prop) : List ℕ :=
  ((allContents k).filter (fun c => decide (P c))).map (fun c => 3 + cIdx c)

open Classical in
/-- Indices of the header cores satisfying `P` (a constant list). -/
noncomputable def coresC (P : HdrCore k Q → Prop) : List ℕ :=
  ((allCores k Q).filter (fun c => decide (P c))).map hcIdx

/-- Codes of the valid headers whose core index is in `cores`. -/
noncomputable def hdrsC (n : ℕ) (cores : List ℕ) : List ℕ :=
  (List.range (n + 2)).flatMap (fun ip => cores.map (hcode k Q ip))

/-- Index of the pair (state, output view) of a core. -/
noncomputable def soIdx (p : Option Q × OutView) : ℕ := Fintype.equivFin (Option Q × OutView) p

/-- Headers whose position is not `ip₁` or whose (state, output view) index is not `so₁`. -/
noncomputable def badHdrC (n ip₁ so₁ : ℕ) : List ℕ :=
  (List.range (n + 2)).flatMap (fun ip' =>
    ((allCores k Q).filter (fun c => !(decide (ip' = ip₁) && decide (so₁ = soIdx Q (c.1, c.2.1))))).map
      (fun c => hcode k Q ip' (hcIdx c)))

end Comp

/-! ## Letter classes -/

def cBits : List ℕ := [0, 1]
def cBit (b : Bool) : List ℕ := [if b then 1 else 0]
def cStart : List ℕ := [2]
noncomputable def cCont (k : ℕ) : List ℕ := contsC k (fun _ => True)
noncomputable def cHdr (k : ℕ) (Q : Type) [Fintype Q] (n : ℕ) : List ℕ :=
  hdrsC k Q n (coresC k Q (fun _ => True))
noncomputable def cInner (k : ℕ) : List ℕ := cBits ++ cCont k
noncomputable def cDelim (k : ℕ) (Q : Type) [Fintype Q] (n : ℕ) : List ℕ := cStart ++ cHdr k Q n

/-! ## The input symbol, by index -/

/-- Index of the input symbol at position `ip`: `0` blank, `1` false, `2` true. -/
def inIdx (x : List Bool) (ip : ℕ) : ℕ :=
  if ip = 0 then 0 else if x.length < ip then 0 else if x.getD (ip - 1) false then 2 else 1

/-- The input symbol of an index. -/
def inOf (i : ℕ) : Option Bool := if i = 0 then none else if i = 1 then some false else some true

theorem inOf_inIdx (x : List Bool) (ip : ℕ) : inOf (inIdx x ip) = inputAt x ip := by
  unfold inIdx inOf inputAt
  by_cases h0 : ip = 0
  · simp [h0]
  · simp only [h0, if_false]
    by_cases h1 : x.length < ip
    · simp [h1, List.getElem?_eq_none (show x.length ≤ ip - 1 by omega)]
    · simp only [h1, if_false]
      rw [List.getElem?_eq_getElem (by omega), List.getD_eq_getElem _ _ (by omega)]
      cases x[ip - 1] <;> simp

/-- Selection among three values by an index. -/
def sel3 {α : Type*} (i : ℕ) (a b c : α) : α := if i = 0 then a else if i = 1 then b else c

theorem sel3_of (f : ℕ → α) {i : ℕ} (hi : i ≤ 2) : sel3 i (f 0) (f 1) (f 2) = f i := by
  unfold sel3
  rcases i with _ | _ | _ | i <;> simp_all

theorem inIdx_le (x : List Bool) (ip : ℕ) : inIdx x ip ≤ 2 := by
  unfold inIdx; split_ifs <;> omega

/-! ## Header steps and cell updates from cores -/

section Core

variable (M : MultiTapeTM k Bool Q)

/-- The successor (state, output view) and input move of a header core with an input symbol. -/
noncomputable def hstepCore (core : HdrCore k Q) (inS : Option Bool) :
    (Option Q × OutView) × SignType :=
  match core.1 with
  | none => ((none, core.2.1), 0)
  | some q =>
    let a := M.tr q inS core.2.2
    ((a.state, core.2.1.push a.output), a.inputTape)

/-- The cell update from a header core and an input symbol. -/
noncomputable def updS (core : HdrCore k Q) (inS : Option Bool) (L : Option (Content k))
    (c : Content k) (R : Option (Content k)) : Content k :=
  match core.1 with
  | none => c
  | some q =>
    let a := M.tr q inS core.2.2
    fun i =>
      (if (c i).2 then ((a.workTapes i).1).getD (c i).1 else (c i).1,
       decide (((a.workTapes i).2 = 0 ∧ (c i).2 = true) ∨
         ((a.workTapes i).2 = 1 ∧ ∃ l, L = some l ∧ (l i).2 = true) ∨
         ((a.workTapes i).2 = -1 ∧ ∃ r, R = some r ∧ (r i).2 = true)))

theorem upd_ofCore (x : List Bool) (core : HdrCore k Q) (ip : ℕ) (L : Option (Content k))
    (c : Content k) (R : Option (Content k)) :
    upd M x (Hdr.ofCore core ip) L c R = updS M core (inputAt x ip) L c R := rfl

/-- The move of the input head as a function on natural numbers, for a fixed move. -/
def mvNat (n ip : ℕ) (d : SignType) : ℕ :=
  if d = SignType.neg then ip - 1 else if d = SignType.pos then min (n + 1) (ip + 1) else ip

theorem mvNat_eq {n ip : ℕ} (hip : ip < n + 2) (d : SignType) :
    mvNat n ip d = moveInputPosNat n ip d := by
  unfold mvNat moveInputPosNat
  rcases d with _ | _ | _ <;> simp <;> omega

/-- The first header class of the header-transition error chain from a core. -/
noncomputable def so1 (core : HdrCore k Q) (i : ℕ) : ℕ := soIdx Q (hstepCore M core (inOf i)).1

/-- The input move of a core. -/
noncomputable def mv1 (core : HdrCore k Q) (i : ℕ) : SignType := (hstepCore M core (inOf i)).2

/-- Contents that are not the update (a constant list for each index of input symbol). -/
noncomputable def badUpd (core : HdrCore k Q) (L : Option (Content k)) (cv : Content k)
    (R : Option (Content k)) (i : ℕ) : List ℕ :=
  contsC k (fun c' => c' ≠ updS M core (inOf i) L cv R)

end Core

/-! ## The computed chains -/

/-- Steps without loops. -/
def fixedC (cs : List (List ℕ)) : List (List ℕ × List ℕ) := cs.map fun c => (c, [])

section Chains

variable (M : MultiTapeTM k Bool Q) (x : List Bool) (N : ℕ)

local notation "n" => x.length

noncomputable def kChainC : Chain :=
  ⟨[], [(cStart, cBits ++ [3 + cIdx (blank0 : Content k)]),
    ([3 + cIdx (blank1 : Content k)], [])] ++
    fixedC (List.replicate (N - 1) (cBit false)) ++
    [(cBit true, cBits ++ [3 + cIdx (blank0 : Content k)]),
     ([hcode k Q 1 (hcIdx (h0 M).core)], cBits ++ cCont k ++ cHdr k Q n),
     (hdrsC k Q n (coresC k Q (fun c => c.1 = none ∧ c.2.1 = .one true)), [])]⟩

noncomputable def fS1C : Chain :=
  ⟨[], fixedC [cDelim k Q n, cBits ++ cStart ++ cHdr k Q n]⟩

noncomputable def fS2C (i : ℕ) : Chain :=
  ⟨[], fixedC ([cCont k] ++ List.replicate i cBits ++ [cStart ++ cCont k ++ cHdr k Q n])⟩

noncomputable def fS3C : Chain :=
  ⟨[], fixedC ([cCont k] ++ List.replicate N cBits ++ [cBits ++ cStart])⟩

noncomputable def fC1C (i : ℕ) : Chain :=
  ⟨[], fixedC ([cDelim k Q n, cCont k] ++ List.replicate i cBits ++ [cBit true])⟩

noncomputable def fC2C (i : ℕ) : Chain :=
  ⟨[], fixedC ([cCont k] ++ List.replicate i cBits ++ [cBit false] ++
    List.replicate (N - 1 - i) cBits ++ [cHdr k Q n])⟩

noncomputable def fOvC : Chain :=
  ⟨[], fixedC ([cCont k] ++ List.replicate N (cBit true) ++ [cCont k])⟩

noncomputable def fIncAC (i j : ℕ) : Chain :=
  ⟨[], fixedC ([cCont k] ++ List.replicate i (cBit true) ++ [cBit false] ++
    List.replicate (N - 1 - i) cBits ++ [cCont k] ++ List.replicate j cBits ++ [cBit true])⟩

noncomputable def fIncBC (i : ℕ) : Chain :=
  ⟨[], fixedC ([cCont k] ++ List.replicate i (cBit true) ++ [cBit false] ++
    List.replicate (N - 1 - i) cBits ++ [cCont k] ++ List.replicate i cBits ++ [cBit false])⟩

noncomputable def fIncCC (i j : ℕ) (β : Bool) : Chain :=
  ⟨[], fixedC ([cCont k] ++ List.replicate i (cBit true) ++ [cBit false] ++
    List.replicate (j - i - 1) cBits ++ [cBit β] ++ List.replicate (N - 1 - j) cBits ++
    [cCont k] ++ List.replicate j cBits ++ [cBit (!β)])⟩

noncomputable def fReadC (i : Fin k) (σ : Option Bool) : Chain :=
  ⟨[], [(contsC k (fun c => (c i).2 = true ∧ (c i).1 = σ), cInner k),
    (hdrsC k Q n (coresC k Q (fun c => c.2.2 i ≠ σ)), [])]⟩

noncomputable def fHdrC (core : HdrCore k Q) (ip : ℕ) : Chain :=
  ⟨[], [([hcode k Q ip (hcIdx core)], cInner k),
    (badHdrC k Q n
      (sel3 (inIdx x ip) (mvNat n ip (mv1 M core 0)) (mvNat n ip (mv1 M core 1))
        (mvNat n ip (mv1 M core 2)))
      (sel3 (inIdx x ip) (so1 M core 0) (so1 M core 1) (so1 M core 2)), [])]⟩

noncomputable def fChainsC : List Chain :=
  [fS1C (k := k) (Q := Q) x, fS3C (k := k) N, fOvC (k := k) N] ++
  (List.range N).map (fS2C (k := k) (Q := Q) x) ++
  (List.range N).map (fC1C (k := k) (Q := Q) x) ++
  (List.range N).map (fC2C (k := k) (Q := Q) x N) ++
  (List.range N).map (fIncBC (k := k) N) ++
  (List.range N).flatMap (fun i => (List.range i).map (fIncAC (k := k) N i)) ++
  (List.range N).flatMap (fun i => (List.range N).flatMap fun j =>
    if i < j then [fIncCC (k := k) N i j false, fIncCC (k := k) N i j true] else []) ++
  (Finset.univ : Finset (Fin k)).toList.flatMap (fun i => [fReadC (k := k) (Q := Q) x i none,
    fReadC (k := k) (Q := Q) x i (some false), fReadC (k := k) (Q := Q) x i (some true)]) ++
  (List.range (n + 2)).flatMap (fun ip => (allCores k Q).map fun core => fHdrC M x core ip)

noncomputable def leftC (L : Option (Content k)) : List (List ℕ × List ℕ) :=
  match L with
  | some cl => fixedC ([[3 + cIdx cl]] ++ List.replicate N cBits)
  | none => fixedC [cDelim k Q n]

def bitsC (j : ℕ) (β : Bool) : List (List ℕ × List ℕ) :=
  fixedC (List.replicate j cBits ++ [cBit β] ++ List.replicate (N - 1 - j) cBits)

noncomputable def rightC (core : HdrCore k Q) (ip : ℕ) (R : Option (Content k)) :
    List (List ℕ × List ℕ) :=
  match R with
  | some cr => [([3 + cIdx cr], cInner k), ([hcode k Q ip (hcIdx core)], cInner k)]
  | none => [([hcode k Q ip (hcIdx core)], cInner k)]

noncomputable def gStepsC (j : ℕ) (β : Bool) (L : Option (Content k)) (cv : Content k)
    (R : Option (Content k)) (core : HdrCore k Q) (ip : ℕ) : Chain :=
  ⟨[], leftC (Q := Q) x N L ++ [([3 + cIdx cv], [])] ++ bitsC N j β ++ rightC core ip R ++
    [(sel3 (inIdx x ip) (badUpd M core L cv R 0) (badUpd M core L cv R 1)
      (badUpd M core L cv R 2), [])] ++ bitsC N j β⟩

noncomputable def gChainsC (j : ℕ) : List Chain :=
  [false, true].flatMap fun β => (optContents k).flatMap fun L => (allContents k).flatMap fun cv =>
    (optContents k).flatMap fun R => (List.range (n + 2)).flatMap fun ip =>
      (allCores k Q).map fun core => gStepsC M x N j β L cv R core ip

/-- **The computed reduction.** -/
noncomputable def reduceC : Problem.Instance :=
  PartA.inst (alpha k Q x) (PolyC.unionC (stride N) [kChainC M x N])
    ((List.range N).map fun j => PolyC.unionC (stride N) (gChainsC M x N j ++ fChainsC M x N))

end Chains

end PartB
