import Proof.Layered

/-!
# The gadget database encoding a graph

For a graph with vertex list `V` and edge list `E` (endpoints distinct and in `V`), the database
has, for every vertex `a`, an `α`-leg ending at a tail `T_a`, and for every edge `j = (u, v)` a
gadget made of two tails `p, p₂` (each with an `α`-leg and a `γ`-leg), four heads `q, r, q₂, s`
(with out-legs `β, δ` at `q`, `δ` at `r`, `β, δ` at `q₂`, `β` at `s`) and seven x-edges

`Y₁ : T_u → q`, `X₁ : p → q`, `Z : p → r`, `Z' : p₂ → r`, `X₂ : p₂ → q₂`, `W : p₂ → s`,
`Y₂ : T_v → s`.

Indices: in-legs of a gadget `0 = αP, 1 = γP, 2 = αP₂, 3 = γP₂`; tails `0 = p, 1 = p₂`; heads
`0 = q, 1 = r, 2 = q₂, 3 = s`; out-legs `0 = βq, 1 = δq, 2 = δr, 3 = βq₂, 4 = δq₂, 5 = βs`;
x-edges `0 = Y₁, 1 = X₁, 2 = Z, 3 = Z', 4 = X₂, 5 = W, 6 = Y₂`.

The resilience of the database is `VC + 4 |E|`. This replaces the two gadgets of the paper's
proof (full version, proof of Theorem 5.3, Figures 5 and 6, one gadget per case according to
whether some infix of `γxβ` is in `L`) by a single gadget that works in both cases: every
potential match on a `γ`-leg, x-edge, `β`-leg route contains the last `γ`-fact, the x-edge and the
first `β`-fact, and the contingency sets built from vertex covers hit these facts. The counting
follows Proposition 4.11 (gadgets imply hardness): within each gadget the matches behave as an
odd path from the endpoint legs, as in Proposition 4.2 (vertex cover of odd subdivisions).
-/

namespace Proof

set_option linter.unusedSectionVars false

open Problem

abbrev GI := ℕ ⊕ (ℕ × Fin 4)
abbrev GT := ℕ ⊕ (ℕ × Fin 2)
abbrev GH := ℕ × Fin 4
abbrev GO := ℕ × Fin 6
abbrev GX := ℕ × Fin 7
abbrev GNode := Node GI GT GH GO

instance : DecidableEq GNode := instDecidableEqNode

def outH : Fin 6 → Fin 4
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 3

def xH : Fin 7 → Fin 4
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 3 | 6 => 3

def xT (u v j : ℕ) : Fin 7 → GT
  | 0 => .inl u | 1 => .inr (j, 0) | 2 => .inr (j, 0) | 3 => .inr (j, 1) | 4 => .inr (j, 1)
  | 5 => .inr (j, 1) | 6 => .inl v

def inT : GI → GT
  | .inl a => .inl a
  | .inr (j, ℓ) => .inr (j, if ℓ.val < 2 then 0 else 1)

def endp (E : List (ℕ × ℕ)) (j : ℕ) : ℕ × ℕ := E.getD j (0, 0)

/-- The owner of a node: a vertex (`inl`) or a gadget (`inr`). -/
def nodeOwner : GNode → ℕ ⊕ ℕ
  | .inN (.inl a) _ => .inl a
  | .inN (.inr (j, _)) _ => .inr j
  | .tail (.inl a) => .inl a
  | .tail (.inr (j, _)) => .inr j
  | .head (j, _) => .inr j
  | .outN (j, _) _ => .inr j

section Defs

variable {σ : Type}

def outW (β δ : List σ) : Fin 6 → List σ
  | 0 => β | 1 => δ | 2 => δ | 3 => β | 4 => δ | 5 => β

def inW (α γ : List σ) : GI → List σ
  | .inl _ => α
  | .inr (_, ℓ) => if ℓ.val % 2 = 0 then α else γ

/-- The layered database encoding the graph `(V, E)`. -/
def gad (x : σ) (α β γ δ : List σ) (V : List ℕ) (E : List (ℕ × ℕ)) :
    Layered σ GI GT GH GO GX where
  inWord := inW α γ
  inTail := inT
  outWord o := outW β δ o.2
  outHead o := (o.1, outH o.2)
  xTail X := xT (endp E X.1).1 (endp E X.1).2 X.1 X.2
  xHead X := (X.1, xH X.2)
  xl := x
  Ins := {i | match i with | .inl a => a ∈ V | .inr (j, _) => j < E.length}
  Outs := {o | o.1 < E.length}
  Xs := {X | X.1 < E.length}

/-- The owner of a fact is the owner of its head node. -/
def owner (f : GNode × σ × GNode) : ℕ ⊕ ℕ := nodeOwner f.2.2

end Defs

/-- The contingency set built from a vertex cover `C`. -/
def ubSet {σ : Type} [DecidableEq σ] (x : σ) (α β γ δ : List σ) (V : List ℕ)
    (E : List (ℕ × ℕ)) (C : Finset ℕ) : Finset (GNode × σ × GNode) :=
  C.image (fun a => (gad x α β γ δ V E).inFact (.inl a) (α.length - 1)) ∪
  (Finset.range E.length).biUnion (fun j =>
    if (endp E j).1 ∈ C then
      [(gad x α β γ δ V E).xFact (j, 1), (gad x α β γ δ V E).outFact (j, 2) 0, (gad x α β γ δ V E).xFact (j, 4), (gad x α β γ δ V E).outFact (j, 5) 0].toFinset
    else
      [(gad x α β γ δ V E).outFact (j, 0) 0, (gad x α β γ δ V E).inFact (.inr (j, 1)) (γ.length - 1),
        (gad x α β γ δ V E).inFact (.inr (j, 3)) (γ.length - 1),
        (gad x α β γ δ V E).inFact (.inr (j, 2)) (α.length - 1)].toFinset)

section Main

variable {σ : Type} [DecidableEq σ] {L : Set (List σ)} {x : σ} {α β γ δ : List σ}
  {V : List ℕ} {E : List (ℕ × ℕ)}

local notation "𝒮" => gad x α β γ δ V E

theorem gad_hIn : ∀ i ∈ (𝒮).Ins, (𝒮).inWord i = α ∨ (𝒮).inWord i = γ := by
  rintro (a | ⟨j, ℓ⟩) _
  · simp [gad, inW]
  · simp only [gad, inW]; split <;> simp

theorem gad_hOut : ∀ o ∈ (𝒮).Outs, (𝒮).outWord o = β ∨ (𝒮).outWord o = δ := by
  rintro ⟨j, o⟩ _
  fin_cases o <;> simp [gad, outW]

theorem owner_inFact_inl (a k : ℕ) : owner ((𝒮).inFact (.inl a) k) = .inl a := by
  simp only [owner, Layered.inFact, Layered.inNext]; split <;> rfl

theorem owner_inFact_inr (j : ℕ) (ℓ : Fin 4) (k : ℕ) :
    owner ((𝒮).inFact (.inr (j, ℓ)) k) = .inr j := by
  simp only [owner, Layered.inFact, Layered.inNext]; split <;> rfl

theorem owner_xFact (X : GX) : owner ((𝒮).xFact X) = .inr X.1 := rfl

theorem owner_outFact (o : GO) (k : ℕ) : owner ((𝒮).outFact o k) = .inr o.1 := rfl

/-! ### Upper bound: a vertex cover gives a contingency set -/

theorem card_ubSet_le (C : Finset ℕ) :
    (ubSet x α β γ δ V E C).card ≤ C.card + 4 * E.length := by
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le ?_)
  refine (Finset.card_biUnion_le).trans ?_
  calc ∑ j ∈ Finset.range E.length, _ ≤ ∑ _j ∈ Finset.range E.length, 4 := by
        refine Finset.sum_le_sum fun j _ => ?_
        split
        · exact (List.toFinset_card_le _).trans (by simp)
        · exact (List.toFinset_card_le _).trans (by simp)
    _ = 4 * E.length := by simp [mul_comm]

theorem mem_ubSet_vertex {C : Finset ℕ} {a : ℕ} (ha : a ∈ C) :
    (𝒮).inFact (.inl a) (((𝒮).inWord (.inl a)).length - 1) ∈ ubSet x α β γ δ V E C :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)

theorem mem_ubSet_u {C : Finset ℕ} {j : ℕ} (hj : j < E.length) (hu : (endp E j).1 ∈ C) :
    (𝒮).xFact (j, 1) ∈ ubSet x α β γ δ V E C ∧ (𝒮).outFact (j, 2) 0 ∈ ubSet x α β γ δ V E C ∧
    (𝒮).xFact (j, 4) ∈ ubSet x α β γ δ V E C ∧ (𝒮).outFact (j, 5) 0 ∈ ubSet x α β γ δ V E C := by
  have : ∀ f ∈ [(𝒮).xFact (j, 1), (𝒮).outFact (j, 2) 0, (𝒮).xFact (j, 4),
      (𝒮).outFact (j, 5) 0], f ∈ ubSet x α β γ δ V E C := by
    intro f hf
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, ?_⟩)
    rw [if_pos hu]
    exact List.mem_toFinset.mpr hf
  exact ⟨this _ (by simp), this _ (by simp), this _ (by simp), this _ (by simp)⟩

theorem mem_ubSet_v {C : Finset ℕ} {j : ℕ} (hj : j < E.length) (hu : (endp E j).1 ∉ C) :
    (𝒮).outFact (j, 0) 0 ∈ ubSet x α β γ δ V E C ∧
    (𝒮).inFact (.inr (j, 1)) (((𝒮).inWord (.inr (j, 1))).length - 1) ∈ ubSet x α β γ δ V E C ∧
    (𝒮).inFact (.inr (j, 3)) (((𝒮).inWord (.inr (j, 3))).length - 1) ∈ ubSet x α β γ δ V E C ∧
    (𝒮).inFact (.inr (j, 2)) (((𝒮).inWord (.inr (j, 2))).length - 1) ∈ ubSet x α β γ δ V E C := by
  have : ∀ f ∈ [(𝒮).outFact (j, 0) 0, (𝒮).inFact (.inr (j, 1)) (γ.length - 1),
        (𝒮).inFact (.inr (j, 3)) (γ.length - 1),
        (𝒮).inFact (.inr (j, 2)) (α.length - 1)], f ∈ ubSet x α β γ δ V E C := by
    intro f hf
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, ?_⟩)
    rw [if_neg hu]
    exact List.mem_toFinset.mpr hf
  refine ⟨this _ (by simp), this _ ?_, this _ ?_, this _ ?_⟩ <;>
    simp [gad, inW]

theorem ubSet_subset_facts (hS : StableLegs L x α β γ δ) {C : Finset ℕ}
    (hCV : ∀ a ∈ C, a ∈ V) : ↑(ubSet x α β γ δ V E C) ⊆ (𝒮).Facts := by
  have hαl : 0 < α.length := List.length_pos_iff.mpr hS.hα
  have hβl : 0 < β.length := List.length_pos_iff.mpr hS.hβ
  have hγl : 0 < γ.length := List.length_pos_iff.mpr hS.hγ
  have hδl : 0 < δ.length := List.length_pos_iff.mpr hS.hδ
  intro f hf
  simp only [ubSet, Finset.coe_union, Finset.coe_image, Finset.coe_biUnion, Finset.coe_range,
    Set.mem_union, Set.mem_image, Set.mem_iUnion, Set.mem_Iio, Finset.mem_coe] at hf
  rcases hf with ⟨a, ha, rfl⟩ | ⟨j, hj, hf⟩
  · exact Or.inl ⟨.inl a, hCV a ha, α.length - 1, by simp [gad, inW]; omega, rfl⟩
  split at hf <;> simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hf
  · rcases hf with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨_, hj, rfl⟩)
    · exact Or.inr (Or.inr ⟨(j, 2), hj, 0, by simp [gad, outW, hδl], rfl⟩)
    · exact Or.inr (Or.inl ⟨_, hj, rfl⟩)
    · exact Or.inr (Or.inr ⟨(j, 5), hj, 0, by simp [gad, outW, hβl], rfl⟩)
  · rcases hf with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr ⟨(j, 0), hj, 0, by simp [gad, outW, hβl], rfl⟩)
    · exact Or.inl ⟨.inr (j, 1), hj, γ.length - 1, by simp [gad, inW]; omega, rfl⟩
    · exact Or.inl ⟨.inr (j, 3), hj, γ.length - 1, by simp [gad, inW]; omega, rfl⟩
    · exact Or.inl ⟨.inr (j, 2), hj, α.length - 1, by simp [gad, inW]; omega, rfl⟩

/-- **Upper bound.** No `L`-walk survives the removal of the contingency set built from a vertex
cover. -/
theorem ub_noWalk (hL : Reduced L) (hS : StableLegs L x α β γ δ) {C : Finset ℕ}
    (hcov : ∀ j < E.length, (endp E j).1 ∈ C ∨ (endp E j).2 ∈ C) (n : GNode) (w : List σ)
    (hw : w ∈ L) : ¬ WalkA ((𝒮).Facts \ ↑(ubSet x α β γ δ V E C)) n w := by
  intro hwalk
  obtain ⟨i, hi, ⟨j, e⟩, hX, ⟨j', o'⟩, ho, ht, hh, h1, h2, h3, hnad⟩ :=
    (𝒮).classify hL hS rfl gad_hIn gad_hOut Set.diff_subset hwalk hw
  replace h1 := h1.2
  replace h2 := h2.2
  replace h3 := h3.2
  have hj : j < E.length := hX
  simp only [gad, Prod.mk.injEq] at hh
  obtain ⟨rfl, hho⟩ := hh
  simp only [gad] at ht
  by_cases hu : (endp E j).1 ∈ C
  · obtain ⟨m1, m2, m3, m4⟩ := mem_ubSet_u (x := x) (α := α) (β := β) (γ := γ) (δ := δ)
      (V := V) hj hu
    fin_cases e
    · rcases i with a | ⟨j'', ℓ⟩ <;> simp [inT, xT] at ht
      subst ht
      exact h1 (mem_ubSet_vertex hu)
    · exact h2 m1
    · fin_cases o' <;> simp [xH, outH] at hho
      exact h3 m2
    · fin_cases o' <;> simp [xH, outH] at hho
      exact h3 m2
    · exact h2 m3
    · fin_cases o' <;> simp [xH, outH] at hho
      exact h3 m4
    · fin_cases o' <;> simp [xH, outH] at hho
      exact h3 m4
  · have hv : (endp E j).2 ∈ C := (hcov j hj).resolve_left hu
    obtain ⟨m1, m2, m3, m4⟩ := mem_ubSet_v (x := x) (α := α) (β := β) (γ := γ) (δ := δ)
      (V := V) hj hu
    fin_cases e
    · fin_cases o' <;> simp [xH, outH] at hho
      · exact h3 m1
      · rcases i with a | ⟨j'', ℓ⟩ <;> simp [inT, xT] at ht
        exact hnad (by simp [gad, inW, outW])
    · rcases i with a | ⟨j'', ℓ⟩ <;> simp [inT, xT] at ht
      obtain ⟨rfl, hℓ⟩ := ht
      fin_cases o' <;> simp [xH, outH] at hho
      · exact h3 m1
      · fin_cases ℓ <;> simp at hℓ
        · exact hnad (by simp [gad, inW, outW])
        · exact h1 m2
    · rcases i with a | ⟨j'', ℓ⟩ <;> simp [inT, xT] at ht
      obtain ⟨rfl, hℓ⟩ := ht
      fin_cases o' <;> simp [xH, outH] at hho
      fin_cases ℓ <;> simp at hℓ
      · exact hnad (by simp [gad, inW, outW])
      · exact h1 m2
    · rcases i with a | ⟨j'', ℓ⟩ <;> simp [inT, xT] at ht
      obtain ⟨rfl, hℓ⟩ := ht
      fin_cases o' <;> simp [xH, outH] at hho
      fin_cases ℓ <;> simp at hℓ
      · exact hnad (by simp [gad, inW, outW])
      · exact h1 m3
    · rcases i with a | ⟨j'', ℓ⟩ <;> simp [inT, xT] at ht
      obtain ⟨rfl, hℓ⟩ := ht
      fin_cases ℓ <;> simp at hℓ
      · exact h1 m4
      · exact h1 m3
    · rcases i with a | ⟨j'', ℓ⟩ <;> simp [inT, xT] at ht
      obtain ⟨rfl, hℓ⟩ := ht
      fin_cases ℓ <;> simp at hℓ
      · exact h1 m4
      · exact h1 m3
    · rcases i with a | ⟨j'', ℓ⟩ <;> simp [inT, xT] at ht
      subst ht
      exact h1 (mem_ubSet_vertex hv)

/-! ### Lower bound: a contingency set gives a vertex cover -/

theorem endp_mem {j : ℕ} (hj : j < E.length) : endp E j ∈ E := by
  simp only [endp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact List.getElem_mem hj

theorem owner_route_inr {j j' j'' : ℕ} {ℓ : Fin 4} {e : Fin 7} {o : Fin 6}
    {f : GNode × σ × GNode} (hf : f ∈ (𝒮).routeSet (.inr (j', ℓ)) (j, e) (j'', o))
    (h1 : j' = j) (h2 : j'' = j) : owner f = .inr j := by
  subst h1 h2
  rcases hf with ⟨k, _, rfl⟩ | rfl | ⟨k, _, rfl⟩
  · exact owner_inFact_inr _ _ _
  · rfl
  · rfl

theorem owner_route_inl {a j : ℕ} {e : Fin 7} {o : Fin 6}
    {f : GNode × σ × GNode} (hf : f ∈ (𝒮).routeSet (.inl a) (j, e) (j, o)) :
    owner f = .inl a ∨ owner f = .inr j := by
  rcases hf with ⟨k, _, rfl⟩ | rfl | ⟨k, _, rfl⟩
  · exact Or.inl (owner_inFact_inl _ _)
  · exact Or.inr rfl
  · exact Or.inr rfl

theorem mem_V_of_owner {f : GNode × σ × GNode} (hf : f ∈ (𝒮).Facts) {a : ℕ}
    (h : owner f = .inl a) : a ∈ V := by
  rcases hf with ⟨i, hi, k, _, rfl⟩ | ⟨X, _, rfl⟩ | ⟨o, _, k, _, rfl⟩
  · rcases i with a' | ⟨j, ℓ⟩
    · rw [owner_inFact_inl] at h
      cases h
      exact hi
    · rw [owner_inFact_inr] at h
      cases h
  · cases h
  · cases h

theorem four_le_card {α : Type} [DecidableEq α] {s : Finset α} {a b c d : α} (ha : a ∈ s)
    (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : 4 ≤ s.card := by
  have hsub : ({a, b, c, d} : Finset α) ⊆ s := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> assumption
  refine le_trans ?_ (Finset.card_le_card hsub)
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]

theorem five_le_card {α : Type} [DecidableEq α] {s : Finset α} {a b c d e : α} (ha : a ∈ s)
    (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s) (he : e ∈ s) (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d)
    (hce : c ≠ e) (hde : d ≠ e) : 5 ≤ s.card := by
  have hsub : ({a, b, c, d, e} : Finset α) ⊆ s := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> assumption
  refine le_trans ?_ (Finset.card_le_card hsub)
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hae]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd, hbe]),
    Finset.card_insert_of_notMem (by simp [hcd, hce]), Finset.card_pair hde]

section LB

theorem ne_of_routes {i i' : GI} {X X' : GX} {o o' : GO} {f g : GNode × σ × GNode}
    (hf : f ∈ (𝒮).routeSet i X o) (hg : g ∈ (𝒮).routeSet i' X' o') (hi : i ≠ i')
    (hX : (𝒮).xFact X ≠ (𝒮).xFact X') (ho : o ≠ o') : f ≠ g := by
  rintro rfl
  exact (𝒮).route_disjoint hi hX ho hf hg

/-- Distinctness of the facts of two routes, by simplification. -/
macro "route_ne" hf:term:max hg:term:max : tactic =>
  `(tactic| exact ne_of_routes $hf $hg (by simp <;> assumption) (by simp [Layered.xFact, gad, xT, xH, *])
    (by simp))

/-- Each gadget contains at least four facts of a contingency set. -/
theorem four_le_gadget (hS : StableLegs L x α β γ δ) {D : Finset (GNode × σ × GNode)}
    (hno : ∀ n w, w ∈ L → ¬ WalkA ((𝒮).Facts \ ↑D) n w) {j : ℕ} (hj : j < E.length) :
    4 ≤ (D.filter (fun f => owner f = .inr j)).card := by
  have hA : α ++ x :: β ∈ L := hS.hA
  have hB : γ ++ x :: δ ∈ L := hS.hB
  obtain ⟨f1, hf1D, hf1R⟩ := (𝒮).hit_route hno (i := .inr (j, 0)) (X := (j, 1)) (o := (j, 0))
    hj hj hj rfl rfl (by simpa [gad, inW] using hS.hα) (by simpa [gad, inW, outW] using hA)
  obtain ⟨f2, hf2D, hf2R⟩ := (𝒮).hit_route hno (i := .inr (j, 1)) (X := (j, 2)) (o := (j, 2))
    hj hj hj rfl rfl (by simpa [gad, inW] using hS.hγ) (by simpa [gad, inW, outW] using hB)
  obtain ⟨f3, hf3D, hf3R⟩ := (𝒮).hit_route hno (i := .inr (j, 3)) (X := (j, 4)) (o := (j, 4))
    hj hj hj rfl rfl (by simpa [gad, inW] using hS.hγ) (by simpa [gad, inW, outW] using hB)
  obtain ⟨f4, hf4D, hf4R⟩ := (𝒮).hit_route hno (i := .inr (j, 2)) (X := (j, 5)) (o := (j, 5))
    hj hj hj rfl rfl (by simpa [gad, inW] using hS.hα) (by simpa [gad, inW, outW] using hA)
  have hm : ∀ f ∈ D, owner f = .inr j → f ∈ D.filter (fun f => owner f = .inr j) :=
    fun f hf ho => Finset.mem_filter.mpr ⟨hf, ho⟩
  refine four_le_card (hm _ hf1D (owner_route_inr hf1R rfl rfl))
    (hm _ hf2D (owner_route_inr hf2R rfl rfl)) (hm _ hf3D (owner_route_inr hf3R rfl rfl))
    (hm _ hf4D (owner_route_inr hf4R rfl rfl)) ?_ ?_ ?_ ?_ ?_ ?_
  · route_ne hf1R hf2R
  · route_ne hf1R hf3R
  · route_ne hf1R hf4R
  · route_ne hf2R hf3R
  · route_ne hf2R hf4R
  · route_ne hf3R hf4R

/-- A gadget whose two endpoint legs contain no fact of a contingency set contains at least five
facts of it. -/
theorem five_le_gadget (hS : StableLegs L x α β γ δ) {D : Finset (GNode × σ × GNode)}
    (hno : ∀ n w, w ∈ L → ¬ WalkA ((𝒮).Facts \ ↑D) n w)
    (hE : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 ≠ e.2) {j : ℕ} (hj : j < E.length)
    (hu : ∀ f ∈ D, owner f ≠ .inl (endp E j).1) (hv : ∀ f ∈ D, owner f ≠ .inl (endp E j).2) :
    5 ≤ (D.filter (fun f => owner f = .inr j)).card := by
  have hA : α ++ x :: β ∈ L := hS.hA
  have hB : γ ++ x :: δ ∈ L := hS.hB
  obtain ⟨huV, hvV, huv⟩ := hE _ (endp_mem hj)
  obtain ⟨f1, hf1D, hf1R⟩ := (𝒮).hit_route hno (i := .inl (endp E j).1) (X := (j, 0))
    (o := (j, 0)) huV hj hj rfl rfl (by simpa [gad, inW] using hS.hα)
    (by simpa [gad, inW, outW] using hA)
  obtain ⟨f2, hf2D, hf2R⟩ := (𝒮).hit_route hno (i := .inr (j, 1)) (X := (j, 1)) (o := (j, 1))
    hj hj hj rfl rfl (by simpa [gad, inW] using hS.hγ) (by simpa [gad, inW, outW] using hB)
  obtain ⟨f3, hf3D, hf3R⟩ := (𝒮).hit_route hno (i := .inr (j, 3)) (X := (j, 3)) (o := (j, 2))
    hj hj hj rfl rfl (by simpa [gad, inW] using hS.hγ) (by simpa [gad, inW, outW] using hB)
  obtain ⟨f4, hf4D, hf4R⟩ := (𝒮).hit_route hno (i := .inr (j, 2)) (X := (j, 4)) (o := (j, 3))
    hj hj hj rfl rfl (by simpa [gad, inW] using hS.hα) (by simpa [gad, inW, outW] using hA)
  obtain ⟨f5, hf5D, hf5R⟩ := (𝒮).hit_route hno (i := .inl (endp E j).2) (X := (j, 6))
    (o := (j, 5)) hvV hj hj rfl rfl (by simpa [gad, inW] using hS.hα)
    (by simpa [gad, inW, outW] using hA)
  have hm : ∀ f ∈ D, owner f = .inr j → f ∈ D.filter (fun f => owner f = .inr j) :=
    fun f hf ho => Finset.mem_filter.mpr ⟨hf, ho⟩
  have ho1 : owner f1 = .inr j := (owner_route_inl hf1R).resolve_left (hu f1 hf1D)
  have ho5 : owner f5 = .inr j := (owner_route_inl hf5R).resolve_left (hv f5 hf5D)
  refine five_le_card (hm _ hf1D ho1)
    (hm _ hf2D (owner_route_inr hf2R rfl rfl)) (hm _ hf3D (owner_route_inr hf3R rfl rfl))
    (hm _ hf4D (owner_route_inr hf4R rfl rfl)) (hm _ hf5D ho5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · route_ne hf1R hf2R
  · route_ne hf1R hf3R
  · route_ne hf1R hf4R
  · route_ne hf1R hf5R
  · route_ne hf2R hf3R
  · route_ne hf2R hf4R
  · route_ne hf2R hf5R
  · route_ne hf3R hf4R
  · route_ne hf3R hf5R
  · route_ne hf4R hf5R

end LB

open Classical in
/-- **Lower bound.** A contingency set gives a vertex cover with at most `4 |E|` fewer
elements. -/
theorem lb (hS : StableLegs L x α β γ δ) (hE : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 ≠ e.2)
    {D : Finset (GNode × σ × GNode)} (hDF : ↑D ⊆ (𝒮).Facts)
    (hno : ∀ n w, w ∈ L → ¬ WalkA ((𝒮).Facts \ ↑D) n w) :
    ∃ C : Finset ℕ, (∀ a ∈ C, a ∈ V) ∧ (∀ j < E.length, (endp E j).1 ∈ C ∨ (endp E j).2 ∈ C) ∧
      C.card + 4 * E.length ≤ D.card := by
  let D1 := D.filter (fun f => (owner f).isLeft)
  let D2 := D.filter (fun f => ¬ (owner f).isLeft)
  let C0 := D1.image (fun f => (owner f).elim id (fun _ => 0))
  let bad : ℕ → Prop := fun j =>
    (∀ f ∈ D, owner f ≠ .inl (endp E j).1) ∧ (∀ f ∈ D, owner f ≠ .inl (endp E j).2)
  let Bad := (Finset.range E.length).filter bad
  refine ⟨C0 ∪ Bad.image (fun j => (endp E j).1), ?_, ?_, ?_⟩
  · intro a ha
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range, C0, D1,
      Bad] at ha
    rcases ha with ⟨f, ⟨hfD, hleft⟩, rfl⟩ | ⟨j, ⟨hj, _⟩, rfl⟩
    · rcases h : owner f with a | b
      · simp only [Sum.elim_inl, id_eq]
        exact mem_V_of_owner (hDF hfD) h
      · rw [h] at hleft; cases hleft
    · exact (hE _ (endp_mem hj)).1
  · intro j hj
    by_cases h1 : ∃ f ∈ D, owner f = .inl (endp E j).1
    · obtain ⟨f, hfD, hf⟩ := h1
      refine Or.inl (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨f, ?_, by rw [hf]; rfl⟩))
      exact Finset.mem_filter.mpr ⟨hfD, by rw [hf]; rfl⟩
    by_cases h2 : ∃ f ∈ D, owner f = .inl (endp E j).2
    · obtain ⟨f, hfD, hf⟩ := h2
      refine Or.inr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨f, ?_, by rw [hf]; rfl⟩))
      exact Finset.mem_filter.mpr ⟨hfD, by rw [hf]; rfl⟩
    push Not at h1 h2
    refine Or.inl (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, ?_, rfl⟩))
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, h1, h2⟩
  · have hsplit : D1.card + D2.card = D.card := Finset.card_filter_add_card_filter_not _
    have hC0 : C0.card ≤ D1.card := Finset.card_image_le
    have hgad : ∑ j ∈ Finset.range E.length, (4 + if bad j then 1 else 0) ≤ D2.card := by
      calc ∑ j ∈ Finset.range E.length, (4 + if bad j then 1 else 0)
          ≤ ∑ j ∈ Finset.range E.length, (D.filter (fun f => owner f = .inr j)).card := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj := Finset.mem_range.mp hj
            split
            · rename_i h; exact five_le_gadget hS hno hE hj h.1 h.2
            · exact four_le_gadget hS hno hj
        _ = ((Finset.range E.length).biUnion
              (fun j => D.filter (fun f => owner f = .inr j))).card := by
            rw [Finset.card_biUnion]
            intro j _ j' _ hjj'
            refine Finset.disjoint_filter.mpr fun f _ h1 h2 => hjj' ?_
            rw [h1] at h2
            exact Sum.inr_injective h2
        _ ≤ D2.card := by
            refine Finset.card_le_card fun f hf => ?_
            simp only [Finset.mem_biUnion, Finset.mem_filter] at hf
            obtain ⟨j, _, hfD, hf⟩ := hf
            exact Finset.mem_filter.mpr ⟨hfD, by rw [hf]; simp⟩
    have hsum : ∑ j ∈ Finset.range E.length, (4 + if bad j then 1 else 0) =
        4 * E.length + Bad.card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        Finset.sum_boole, mul_comm]
      rfl
    have hC : (C0 ∪ Bad.image (fun j => (endp E j).1)).card ≤ C0.card + Bad.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    omega

/-- **Resilience of the gadget database.** It is at most `k + 4 |E|` exactly when the graph has
a vertex cover with at most `k` vertices. -/
theorem gad_resilience_iff (hL : Reduced L) (hS : StableLegs L x α β γ δ)
    (hE : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 ≠ e.2) (k : ℕ) :
    (∃ D : Finset (GNode × σ × GNode), ↑D ⊆ (𝒮).Facts ∧ D.card ≤ k + 4 * E.length ∧
        ∀ n w, w ∈ L → ¬ WalkA ((𝒮).Facts \ ↑D) n w) ↔
      ∃ C : Finset ℕ, (∀ a ∈ C, a ∈ V) ∧
        (∀ j < E.length, (endp E j).1 ∈ C ∨ (endp E j).2 ∈ C) ∧ C.card ≤ k := by
  constructor
  · rintro ⟨D, hDF, hcard, hno⟩
    obtain ⟨C, hCV, hcov, hC⟩ := lb hS hE hDF hno
    exact ⟨C, hCV, hcov, by omega⟩
  · rintro ⟨C, hCV, hcov, hC⟩
    exact ⟨ubSet x α β γ δ V E C, ubSet_subset_facts hS hCV,
      (card_ubSet_le C).trans (by omega), ub_noWalk hL hS hcov⟩

end Main

end Proof
