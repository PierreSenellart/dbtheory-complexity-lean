import Spec
import Proof.Tree
import Proof.PolyFinset
import CslibFrontier.Computability.Complexity.Classes.Space.GeneralizedGeography.Membership

/-!
# Membership in PSPACE: the game

For a fixed query `Q`, the existential player builds a non-recursive proof tree top-down: at a
node, it picks a rule and a substitution into the active domain, and when several facts remain to
be proved, it splits the remaining multiplicities between the first fact and the others; the
universal player then picks which part to continue with. The game is a fold over rounds of
`4 W` single-bit moves, the existential player's bits of the first `2 W` moves forming its move
and the universal player's bits of the last `2 W` moves forming its move.
-/

namespace Mem

open Problem Turing Turing.MultiTapeTM Cslib.Complexity

/-! ### Elements of a finite set in the order of their codes -/

noncomputable def elems {α : Type} [Nonempty α] (e : α ↪ List Bool) (s : Finset α) : List α :=
  ((s.map e).sort (· ≤ ·)).map (Function.invFun e)

theorem map_elems {α : Type} [Nonempty α] (e : α ↪ List Bool) (s : Finset α) :
    (elems e s).map e = (s.map e).sort (· ≤ ·) := by
  rw [elems, List.map_map]
  conv_rhs => rw [← List.map_id ((s.map e).sort (· ≤ ·))]
  refine List.map_congr_left fun w hw => ?_
  rw [Finset.mem_sort, Finset.mem_map] at hw
  obtain ⟨a, -, rfl⟩ := hw
  simp [Function.leftInverse_invFun e.injective a]

theorem encList_elems {α : Type} [Nonempty α] (e : α ↪ List Bool) (s : Finset α) :
    encList e (elems e s) = Spec.encFinset e s := by
  change _ = encList encBits ((s.map e).sort (· ≤ ·))
  rw [← map_elems, PF.encList_map_encBits]

theorem mem_elems {α : Type} [Nonempty α] (e : α ↪ List Bool) (s : Finset α) (a : α) :
    a ∈ elems e s ↔ a ∈ s := by
  rw [← List.mem_map_of_injective e.injective, map_elems, Finset.mem_sort, Finset.mem_map' e]

theorem nodup_elems {α : Type} [Nonempty α] (e : α ↪ List Bool) (s : Finset α) :
    (elems e s).Nodup := by
  have h : ((elems e s).map e).Nodup := by rw [map_elems]; exact Finset.sort_nodup _ _
  exact h.of_map _

/-! ### Data of the query -/

variable (Q : Param)

/-- The rules of `Q`, in some fixed order. -/
noncomputable def rl : List Rule := Q.program.toList

theorem mem_rl {σ : Rule} : σ ∈ rl Q ↔ σ ∈ Q.program := Finset.mem_toList

/-- The variables of a rule. -/
def rv (σ : Rule) : List ℕ := (σ.atoms.flatMap RAtom.vars).dedup

abbrev RawAtom := ℕ × List ℕ
abbrev RawRule := RawAtom × List RawAtom × List ℕ

def rawA (a : RAtom) : RawAtom := (a.pred, a.vars)

/-- A rule as raw data: its head, its body and its variables. -/
def rawR (σ : Rule) : RawRule := (rawA σ.head, σ.body.map rawA, rv σ)

noncomputable def rawRules : List RawRule := (rl Q).map rawR

noncomputable def Rn : ℕ := (rl Q).length
noncomputable def Vm : ℕ := ((rl Q).map fun σ => (rv σ).length).sum
noncomputable def bm : ℕ := ((rl Q).map fun σ => σ.body.length).sum
noncomputable def preds : List ℕ := ((rl Q).flatMap fun σ => σ.atoms.map RAtom.pred).dedup
noncomputable def heads : List ℕ := (rl Q).map fun σ => σ.head.pred
noncomputable def edbL : List ℕ := (preds Q).filter fun p => p ∉ heads Q
noncomputable def Am : ℕ := ((rl Q).flatMap fun σ => σ.atoms.map fun a => a.vars.length).sum

/-- Instantiating a raw atom whose variables `vs` take the values `vals`. -/
def instR (vs vals : List ℕ) (a : RawAtom) : Fact := ⟨a.1, a.2.map fun v => vals.getD (vs.idxOf v) 0⟩

/-! ### Data of the instance -/

instance : Inhabited Fact := ⟨⟨0, []⟩⟩

noncomputable def dbL (a : Instance) : List Fact := elems Spec.encFact a.db
noncomputable def bagL (a : Instance) : List (Fact × ℕ) := elems Spec.encBagPair a.bag
noncomputable def bf (a : Instance) : List Fact := (bagL a).map Prod.fst
noncomputable def B0 (a : Instance) : List ℕ := (bagL a).map Prod.snd
noncomputable def domL (a : Instance) : List ℕ := (dbL a).flatMap Fact.args
def Len (a : Instance) : ℕ := (Spec.enc a).length

/-- The number of moves of each player in a round. -/
noncomputable def W (a : Instance) : ℕ := Rn Q + Vm Q * Len a + Len a * Len a + 1

/-- The number of rounds. -/
noncomputable def Rnd (a : Instance) : ℕ :=
  ((preds Q).length * (Len a + 1) ^ Am Q + 1) * (bm Q + 1) + 2

/-! ### Decoding moves -/

def slot (x : List Bool) (off len : ℕ) : List Bool := (x.drop off).take len

noncomputable def rIdx (x : List Bool) : ℕ := GeneralizedGeography.choice (x.take (Rn Q))

noncomputable def hIdx (x : List Bool) (L : ℕ) : List ℕ :=
  (List.range (Vm Q)).map fun j => GeneralizedGeography.choice (slot x (Rn Q + j * L) L)

def bDec (x : List Bool) (L k : ℕ) : List ℕ :=
  (List.range k).map fun j => Cslib.BitString.binaryValue (slot x (j * L) L)

def ind (bfl : List Fact) (β : Fact) : List ℕ := bfl.map fun f => if f = β then 1 else 0

/-! ### The game -/

/-- A state: the outcome once decided, the facts still to be proved (each by its own tree), the
remaining multiplicities and the path from the root. -/
abbrev St : Type := Option Bool × List Fact × List ℕ × List Fact

noncomputable def expand (a : Instance) (x : List Bool) (β : Fact) (B : List ℕ)
    (P : List Fact) : St :=
  let i := rIdx Q x
  let r := (rawRules Q).getD i ((0, []), [], [])
  let hs := hIdx Q x (Len a)
  let vals := hs.map fun c => (domL a).getD c 0
  let body := r.2.1.map (instR r.2.2 vals)
  if decide (i < Rn Q) && (hs.take r.2.2.length).all (fun c => decide (c < (domL a).length)) &&
      decide (instR r.2.2 vals r.1 = β) && body.all (fun f => !decide (f ∈ β :: P))
  then (none, body, B, β :: P) else (some false, [], B, P)

noncomputable def split (a : Instance) (x y : List Bool) (L : List Fact) (B : List ℕ)
    (P : List Fact) : St :=
  let B1 := bDec x (Len a) (bagL a).length
  if (B1.zip B).all (fun u => decide (u.1 ≤ u.2)) then
    (if y.headD false then (none, [L.headD default], B1, P)
      else (none, L.tail, List.zipWith (· - ·) B B1, P))
  else (some false, L, B, P)

/-- One round, given the move `x` of the existential player and `y` of the universal player. -/
noncomputable def step2 (a : Instance) (st : St) (x y : List Bool) : St :=
  if st.1.isSome then st
  else if st.2.1.isEmpty then (some (st.2.2.1.all (· == 0)), st.2)
  else if st.2.1.tail.isEmpty then
    if decide ((st.2.1.headD default).pred ∈ edbL Q) then
      (some (decide (st.2.1.headD default ∈ bf a) &&
        decide (st.2.2.1 = ind (bf a) (st.2.1.headD default))), st.2)
    else expand Q a x (st.2.1.headD default) st.2.2.1 st.2.2.2
  else split a x y st.2.1 st.2.2.1 st.2.2.2

/-- One round, on a block of `4 W` single-bit moves. -/
noncomputable def step (a : Instance) (st : St) (blk : List Bool) : St :=
  step2 Q a st (GeneralizedGeography.moverBits (W Q a) true blk)
    (GeneralizedGeography.moverBits (W Q a) false (blk.drop (2 * W Q a)))

def blocks4 (w R : ℕ) (z : List Bool) : List (List Bool) :=
  (List.range R).map fun r => (z.drop (4 * w * r)).take (4 * w)

noncomputable def init (a : Instance) : St := (none, [⟨Q.answer, a.tuple⟩], B0 a, [])

/-- **The verifier**: replay the rounds and read the outcome. -/
noncomputable def V (p : Instance × List Bool) : Bool :=
  ((blocks4 (W Q p.1) (Rnd Q p.1) p.2).foldl (step Q p.1) (init Q p.1)).1.getD false

end Mem
