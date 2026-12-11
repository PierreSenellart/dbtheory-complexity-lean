import Proof.Gadget

/-!
# Symbolic gadgets and their Boolean checks

A symbolic gadget is a finite "macro-graph" whose edges are labeled by lists of symbols;
each symbol stands for a word (a letter symbol stands for a single letter). The checks below
are computable on the symbolic data; `Proof.Realize` shows that, under an interpretation of
the symbols satisfying the stated hypotheses, a checked symbolic gadget realizes a `Gadget`.
-/

namespace Res

/-! ### Boolean list utilities -/

def isPrefixB : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: u, b :: v => a == b && isPrefixB u v

theorem isPrefixB_sound : ∀ {u v : List ℕ}, isPrefixB u v = true → u <+: v
  | [], v, _ => List.nil_prefix
  | _ :: _, [], h => by simp [isPrefixB] at h
  | a :: u, b :: v, h => by
    simp only [isPrefixB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact List.cons_prefix_cons.mpr ⟨rfl, isPrefixB_sound h⟩

def isInfixB (u : List ℕ) : List ℕ → Bool
  | [] => u.isEmpty
  | b :: v => isPrefixB u (b :: v) || isInfixB u v

theorem isInfixB_sound {u : List ℕ} : ∀ {v : List ℕ}, isInfixB u v = true → u <:+: v
  | [], h => by
    simp only [isInfixB, List.isEmpty_iff] at h
    subst h
    exact List.nil_infix
  | b :: v, h => by
    simp only [isInfixB, Bool.or_eq_true] at h
    rcases h with h | h
    · exact (isPrefixB_sound h).isInfix
    · exact (isInfixB_sound h).trans (List.suffix_cons b v).isInfix

def nodupB : List ℕ → Bool
  | [] => true
  | a :: l => !(l.contains a) && nodupB l

theorem nodupB_sound : ∀ {l : List ℕ}, nodupB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := h
    exact List.nodup_cons.mpr ⟨by simpa using h1, nodupB_sound h2⟩

def memB (x : List ℕ) (l : List (List ℕ)) : Bool := l.any (· == x)

theorem memB_sound {x : List ℕ} {l : List (List ℕ)} (h : memB x l = true) : x ∈ l := by
  simp only [memB, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨y, hy, rfl⟩ := h
  exact hy

/-- The removal recorded for an edge index, if any. -/
def remAt : List (ℕ × ℕ) → ℕ → Option ℕ
  | [], _ => none
  | (j, k) :: r, i => if j = i then some k else remAt r i

theorem remAt_some : ∀ {rem : List (ℕ × ℕ)} {i k : ℕ}, remAt rem i = some k → (i, k) ∈ rem
  | [], _, _, h => by simp [remAt] at h
  | (j, k') :: r, i, k, h => by
    simp only [remAt] at h
    split_ifs at h with hj
    · cases h
      subst hj
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (remAt_some h)

theorem remAt_none : ∀ {rem : List (ℕ × ℕ)} {i k : ℕ}, remAt rem i = none → (i, k) ∉ rem
  | [], _, _, _ => by simp
  | (j, k') :: r, i, k, h => by
    simp only [remAt] at h
    split_ifs at h with hj
    intro hm
    rcases List.mem_cons.mp hm with hm | hm
    · cases hm
      exact hj rfl
    · exact remAt_none h hm

theorem remAt_of_mem : ∀ {rem : List (ℕ × ℕ)} {i k : ℕ}, (rem.map Prod.fst).Nodup →
    (i, k) ∈ rem → remAt rem i = some k
  | [], _, _, _, h => by simp at h
  | (j, k') :: r, i, k, hnd, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [remAt]
    rcases List.mem_cons.mp h with h | h
    · cases h
      simp
    · have hji : j ≠ i := by
        rintro rfl
        exact hnd.1 ⟨(j, k), h, rfl⟩
      rw [ite_eq_right_iff.mpr (fun h => absurd h hji)]
      exact remAt_of_mem hnd.2 h

/-! ### Symbolic gadgets -/

/-- A symbolic gadget. Edges are `(src, symbols, dst)`; positions are `(edge, symbol index)`.
`remIn`/`remOut` are the removal positions of the two residuals, besides the endpoint facts.
Packings are lists of consecutive positions. -/
structure SG where
  E : List (ℕ × List ℕ × ℕ)
  sIn : ℕ
  tIn : ℕ
  sOut : ℕ
  tOut : ℕ
  fin : ℕ
  fout : ℕ
  remIn : List (ℕ × ℕ)
  remOut : List (ℕ × ℕ)
  packA : List (List (ℕ × ℕ))
  packB : List (List (ℕ × ℕ))
  letters : List ℕ
  ne : List ℕ
  lws : List (List ℕ)
  certs : List (List ℕ)
  mws : List (List ℕ)
  fuel : ℕ

namespace SG

variable (g : SG)

def n : ℕ := g.E.length
def src (i : ℕ) : ℕ := (g.E.getD i (0, [], 0)).1
def syms (i : ℕ) : List ℕ := (g.E.getD i (0, [], 0)).2.1
def dst (i : ℕ) : ℕ := (g.E.getD i (0, [], 0)).2.2

def outs (m : ℕ) : List ℕ := (List.range g.n).filter (fun i => g.src i == m)

def futAux (rem : List (ℕ × ℕ)) : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k + 1, m =>
    match g.outs m with
    | [] => [[]]
    | os => os.flatMap fun i =>
        match remAt rem i with
        | some j => [(g.syms i).take j]
        | none => (futAux rem k (g.dst i)).map (g.syms i ++ ·)

/-- The symbolic future words of a macro-node in a residual. -/
def fut (rem : List (ℕ × ℕ)) (m : ℕ) : List (List ℕ) := g.futAux rem g.fuel m

def futOK (rem : List (ℕ × ℕ)) : Bool :=
  (List.range g.n).all fun i =>
    !(g.fut rem (g.dst i)).isEmpty &&
    (match remAt rem i with
     | some k => memB ((g.syms i).take k) (g.fut rem (g.src i))
     | none => (g.fut rem (g.dst i)).all fun f => memB (g.syms i ++ f) (g.fut rem (g.src i)))

def words (rem : List (ℕ × ℕ)) : List (List ℕ) :=
  (List.range g.n).flatMap (fun i => g.fut rem (g.src i)) ++
    rem.flatMap (fun p => (g.fut rem (g.dst p.1)).map fun f => (g.syms p.1).drop (p.2 + 1) ++ f)

def isNE (s : ℕ) : Bool := g.letters.contains s || g.ne.contains s

def strictCover (l w : List ℕ) : Bool :=
  (List.range (l.length + 1)).any fun i =>
    isPrefixB w (l.drop i) && (l.take i ++ l.drop (i + w.length)).any g.isNE

def covered (w : List ℕ) : Bool :=
  g.certs.any (fun c => isInfixB w c) || g.lws.any (fun l => g.strictCover l w)

def coverOK (rem : List (ℕ × ℕ)) : Bool := (g.words rem).all g.covered

def remValid (rem : List (ℕ × ℕ)) : Bool :=
  rem.all (fun p => decide (p.1 < g.n) && decide (p.2 < (g.syms p.1).length) &&
    g.letters.contains ((g.syms p.1).getD p.2 0)) &&
  nodupB (rem.map Prod.fst)

def neOK : Bool := (List.range g.n).all fun i => (g.syms i).any g.isNE

def parOK : Bool := nodupB ((List.range g.n).map fun i => Nat.pair (g.src i) (g.dst i))

def preOK : Bool :=
  decide (g.fin < g.n) && decide (g.fout < g.n) && g.fin != g.fout &&
  g.src g.fin == g.sIn && g.dst g.fin == g.tIn &&
  g.src g.fout == g.sOut && g.dst g.fout == g.tOut &&
  (match g.syms g.fin, g.syms g.fout with
   | [x], [y] => x == y && g.letters.contains x
   | _, _ => false) &&
  g.sIn != g.tIn && g.sIn != g.sOut && g.sIn != g.tOut &&
  g.tIn != g.sOut && g.tIn != g.tOut && g.sOut != g.tOut &&
  (List.range g.n).all fun i =>
    (g.src i != g.sIn || i == g.fin) && (g.src i != g.sOut || i == g.fout) &&
    g.dst i != g.sIn && g.dst i != g.sOut &&
    (g.dst i != g.tIn || i == g.fin) && (g.dst i != g.tOut || i == g.fout)

def posOK (p : ℕ × ℕ) : Bool := decide (p.1 < g.n) && decide (p.2 < (g.syms p.1).length)

def nextOK (p q : ℕ × ℕ) : Bool :=
  if p.2 + 1 < (g.syms p.1).length then q == (p.1, p.2 + 1)
  else q.2 == 0 && g.src q.1 == g.dst p.1

def chainOK : List (ℕ × ℕ) → Bool
  | [] => false
  | [p] => g.posOK p
  | p :: q :: r => g.posOK p && g.nextOK p q && chainOK (q :: r)

def label (P : List (ℕ × ℕ)) : List ℕ := P.map fun p => (g.syms p.1).getD p.2 0

def disjB (P Q : List (ℕ × ℕ)) : Bool := P.all fun p => !(Q.contains p)

def pairDisjB : List (List (ℕ × ℕ)) → Bool
  | [] => true
  | P :: Ps => Ps.all (disjB P) && pairDisjB Ps

def packOK : Bool :=
  g.packA.length == g.remIn.length + 1 && g.packB.length == g.remIn.length &&
  g.remOut.length == g.remIn.length &&
  (g.packA ++ g.packB).all (fun P => g.chainOK P && memB (g.label P) g.mws) &&
  pairDisjB g.packA && pairDisjB g.packB &&
  g.packB.all (fun P => !(P.contains (g.fin, 0)) && !(P.contains (g.fout, 0)))

def rIn : List (ℕ × ℕ) := (g.fin, 0) :: g.remIn
def rOut : List (ℕ × ℕ) := (g.fout, 0) :: g.remOut

def check : Bool :=
  g.preOK && g.neOK && g.parOK && g.remValid g.rIn && g.remValid g.rOut &&
  g.remIn.all (fun p => p.1 != g.fin && p.1 != g.fout) &&
  g.remOut.all (fun p => p.1 != g.fin && p.1 != g.fout) &&
  g.futOK g.rIn && g.futOK g.rOut && g.coverOK g.rIn && g.coverOK g.rOut && g.packOK

end SG

end Res
