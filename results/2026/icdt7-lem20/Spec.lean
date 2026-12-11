import Problem
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Numbers.BinRel
import DescriptiveComplexity.Numbers.BinEnum
import DescriptiveComplexity.Numbers.Unary
import DescriptiveComplexity.Counting.Encoding
import DescriptiveComplexity.Counting.Restrict
import DescriptiveComplexity.Counting.Class

/-!
# Shapley values in the knapsack game, on finite structures

Lemma 20 of Standke, Tziavelis, Gatterbauer, Kimelfeld (full version): Shapley value
computation for the players of the knapsack game is `FP^#P`-hard. The concrete problem is
`Problem.count` (see `Problem.lean`); this file states the result on finite structures.

## The vocabulary

`FirstOrder.Language.knapsackGame` (prefix `kg`):

* `player x`: `x` is a player of the game;
* `posn q`: `q` is a bit position;
* `bit x q`: the number `b_x` of the player `x` has bit `1` at position `q`;
* `le x y`: a linear order of the universe; on the players it gives their numbers
  `1, …, ℓ+1`, on the positions their place values;
* `chosen x`: a marked set, whose size is the number of the requested player.

Every player `x` carries a number `b_x`, written in binary on the positions; the last
player in the order is the capacity player `ℓ+1`, and its number is the capacity `d`.

## The problem

`Spec.problem` returns, on a structure, `|n! · Shapley(p, ν_knap)|`, where `n` is the
number of players and `p` the player whose number is the size of the marked set, and `0`
when no player has that number. The game is `ν_knap(C) = 1` if the capacity player is in
`C` and the numbers of the other players of `C` sum to at most the capacity, `0` otherwise.

## The encoding

`Spec.encoding` writes an instance `(b₁, …, b_ℓ; d; p)` on the universe
`Fin (ℓ + 1 + size)`: the elements `0, …, ℓ` are the players `1, …, ℓ+1` in this order, the
elements `ℓ + 1 + q` (for `q < size`) are the bit positions `q`, the order is the order of
`Fin`, and the marked set is the set of the first `min p (ℓ+2)` elements.
-/

namespace FirstOrder

namespace Language

/-- The relational language of knapsack games with a requested player. -/
fo_language knapsackGame with kg where
  /-- `player x`: `x` is a player. -/
  player : 1
  /-- `posn q`: `q` is a bit position. -/
  posn : 1
  /-- `bit x q`: the number of the player `x` has bit `1` at position `q`. -/
  bit : 2
  /-- `le x y`: the linear order, numbering the players and giving place values to the
  positions. -/
  le : 2
  /-- `chosen x`: `x` is in the marked set, whose size is the number of the requested
  player. -/
  chosen : 1

end Language

end FirstOrder

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

/-- The vocabulary: players, bit positions, the bits of the players' numbers, a linear
order, and a marked set. -/
abbrev L : FirstOrder.Language.{0, 0} := FirstOrder.Language.knapsackGame

fo_predicates Language.knapsackGame kg

section Defs

variable {A : Type} [L.Structure A]

/-- The number of players. -/
noncomputable def numPlayers (A : Type) [L.Structure A] : ℕ :=
  {x : A | KGPlayer x}.ncard

/-- The number of a player: one plus the number of players strictly below it in the order.
On a well-formed structure the players are numbered `1, …, n` in increasing order. -/
noncomputable def playerIndex (x : A) : ℕ :=
  bitRank KGLe KGPlayer x + 1

/-- The number `b_x` carried by an element, read in binary: the sum of `2 ^ rank q` over
the positions `q` at which `x` has bit `1`, the rank of a position being the number of
positions strictly below it. -/
noncomputable def num (x : A) : ℕ :=
  binNum KGLe KGPosn (KGBit x)

/-- The number of the requested player: the size of the marked set. -/
noncomputable def requested (A : Type) [L.Structure A] : ℕ :=
  {x : A | KGChosen x}.ncard

/-- The capacity player: the player whose number is the number of players, i.e., the last
one. Its number `b_x` is the capacity `d`. -/
def IsCapacity (x : A) : Prop :=
  KGPlayer x ∧ playerIndex x = numPlayers A

open Classical in
/-- The valuation function of the knapsack game, on a set `C` of elements:
`1` if `C` contains a capacity player `c` and the numbers of the other elements of `C` sum
to at most the number of `c`, and `0` otherwise. -/
noncomputable def nuKnap (C : Set A) : ℤ :=
  if ∃ c ∈ C, IsCapacity c ∧ (∑ᶠ x ∈ C \ {c}, num x) ≤ num c then 1 else 0

/-- `n! · Shapley(p, ν_knap)` for the player `p`, `n` being the number of players:
`∑_{C ⊆ P ∖ {p}} |C|! (n - |C| - 1)! · (ν(C ∪ {p}) - ν(C))`, the sum ranging over the sets of
players not containing `p`. -/
noncomputable def scaledShapley (p : A) : ℤ :=
  ∑ᶠ C ∈ {C : Set A | C ⊆ {x | KGPlayer x} \ {p}},
    ((C.ncard.factorial * (numPlayers A - C.ncard - 1).factorial : ℕ) : ℤ)
      * (nuKnap (insert p C) - nuKnap C)

/-- The count: `|n! · Shapley(p, ν_knap)|` summed over the players `p` whose number is the
size of the marked set. On a well-formed structure there is at most one such player, and
the count is `0` when there is none. -/
noncomputable def count (A : Type) [L.Structure A] : ℕ :=
  ∑ᶠ p ∈ {p : A | KGPlayer p ∧ playerIndex p = requested A}, (scaledShapley p).natAbs

end Defs

/-! ### Invariance under isomorphism -/

section Iso

variable {A B : Type} [L.Structure A] [L.Structure B] (e : A ≃[L] B)

include e

private theorem player_iff (x : A) : KGPlayer x ↔ KGPlayer (e x) :=
  relMap_equiv₁ e kgPlayer x

private theorem posn_iff (x : A) : KGPosn x ↔ KGPosn (e x) :=
  relMap_equiv₁ e kgPosn x

private theorem chosen_iff (x : A) : KGChosen x ↔ KGChosen (e x) :=
  relMap_equiv₁ e kgChosen x

private theorem le_iff (x y : A) : KGLe x y ↔ KGLe (e x) (e y) :=
  relMap_equiv₂ e kgLe x y

private theorem bit_iff (x y : A) : KGBit x y ↔ KGBit (e x) (e y) :=
  relMap_equiv₂ e kgBit x y

private theorem numPlayers_eq : numPlayers A = numPlayers B :=
  ncard_setOf_equiv e.toEquiv fun x => player_iff e x

private theorem requested_eq : requested A = requested B :=
  ncard_setOf_equiv e.toEquiv fun x => chosen_iff e x

private theorem playerIndex_eq (x : A) : playerIndex x = playerIndex (e x) := by
  unfold playerIndex bitRank
  congr 1
  refine ncard_setOf_equiv e.toEquiv fun y => ?_
  change _ ↔ KGPlayer (e y) ∧ KGLe (e y) (e x) ∧ e y ≠ e x
  rw [player_iff e, le_iff e]
  exact and_congr_right fun _ => and_congr_right fun _ => e.injective.ne_iff.symm

private theorem num_eq (x : A) : num x = num (e x) :=
  binNum_equiv e.toEquiv (le_iff e) (posn_iff e) (bit_iff e x)

private theorem isCapacity_iff (x : A) : IsCapacity x ↔ IsCapacity (e x) := by
  unfold IsCapacity
  rw [player_iff e, playerIndex_eq e, numPlayers_eq e]

private theorem image_diff_singleton (C : Set A) (c : A) : e '' (C \ {c}) = e '' C \ {e c} := by
  rw [Set.image_sdiff e.injective, Set.image_singleton]

private theorem nuKnap_eq (C : Set A) : nuKnap C = nuKnap (e '' C) := by
  unfold nuKnap
  congr 1
  apply propext
  constructor
  · rintro ⟨c, hc, hcap, hsum⟩
    refine ⟨e c, Set.mem_image_of_mem _ hc, (isCapacity_iff e c).mp hcap, ?_⟩
    rw [← image_diff_singleton, finsum_mem_image e.injective.injOn, ← num_eq e]
    simpa only [← num_eq e] using hsum
  · rintro ⟨c', ⟨c, hc, rfl⟩, hcap, hsum⟩
    refine ⟨c, hc, (isCapacity_iff e c).mpr hcap, ?_⟩
    rw [← image_diff_singleton, finsum_mem_image e.injective.injOn, ← num_eq e] at hsum
    simpa only [← num_eq e] using hsum

private theorem scaledShapley_eq (p : A) : scaledShapley p = scaledShapley (e p) := by
  unfold scaledShapley
  refine finsum_mem_eq_of_bijOn (fun C => e '' C) ⟨?_, ?_, ?_⟩ fun C _ => ?_
  · intro C hC x hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨hy1, hy2⟩ := hC hy
    exact ⟨(player_iff e y).mp hy1, fun h => hy2 (e.injective h)⟩
  · intro C _ D _ h
    exact Set.image_injective.mpr e.injective h
  · intro D hD
    refine ⟨e.symm '' D, fun x hx => ?_, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨hy1, hy2⟩ := hD hy
      refine ⟨(player_iff e _).mpr (by simpa using hy1), fun h => hy2 ?_⟩
      have := congrArg e h
      simpa using this
    · simp [Set.image_image]
  · rw [Set.ncard_image_of_injective _ e.injective, numPlayers_eq e, nuKnap_eq e C,
      nuKnap_eq e (insert p C), Set.image_insert_eq]

/-- The count is invariant under isomorphism. -/
theorem count_eq : count A = count B := by
  unfold count
  refine finsum_mem_eq_of_bijOn e ⟨?_, e.injective.injOn, ?_⟩ fun p _ => ?_
  · rintro p ⟨hp, hi⟩
    exact ⟨(player_iff e p).mp hp, by rw [← playerIndex_eq e, hi, requested_eq e]⟩
  · rintro q ⟨hq, hi⟩
    refine ⟨e.symm q, ⟨(player_iff e _).mpr (by simpa using hq), ?_⟩, by simp⟩
    rw [playerIndex_eq e, requested_eq e]
    simpa using hi
  · rw [scaledShapley_eq e]

end Iso

/-- **The problem on finite structures**: `|n! · Shapley(p, ν_knap)|` for the player `p`
whose number is the size of the marked set, in the knapsack game whose players are the
`player` elements, numbered along the order, with their numbers written in binary, the last
player being the capacity player (see `Spec.count`). -/
noncomputable def problem : CountingProblem L where
  Count := fun A _ => count A
  iso_invariant := fun e => count_eq e

/-! ### Structures matching a concrete instance -/

section Match

/-- The number `b_i` of the player `i ∈ {1, …, ℓ+1}` of an instance: the weight `b_i` for
`i ≤ ℓ`, and the capacity `d = b_{ℓ+1}` otherwise. -/
def bnum (I : Problem.Instance) (i : ℕ) : ℕ :=
  if i ≤ Problem.numItems I then Problem.weight I i else I.capacity

variable {A : Type} [L.Structure A]

/-- A finite structure matches an instance when its order is linear, it has `ℓ + 1`
players, the player numbered `i` carries the number `b_i`, and the size of its marked set
agrees with the requested player once both are capped at `ℓ + 2`. -/
structure Matches (A : Type) [L.Structure A] (I : Problem.Instance) : Prop where
  finite : Finite A
  lin : IsLinOrd (KGLe (A := A))
  numPlayers_eq : numPlayers A = Problem.numItems I + 1
  num_eq : ∀ x : A, KGPlayer x → num x = bnum I (playerIndex x)
  requested_eq : min (requested A) (Problem.numItems I + 2) = min I.player (Problem.numItems I + 2)

section Order

variable [Finite A] (hlin : IsLinOrd (KGLe (A := A)))

include hlin

private theorem playerIndex_lt {x y : A} (hx : KGPlayer x) (hxy : KGLe x y) (hne : x ≠ y) :
    playerIndex x < playerIndex y := by
  unfold playerIndex bitRank
  have hsub : {z : A | KGPlayer z ∧ KGLe z x ∧ z ≠ x} ⊆ {z | KGPlayer z ∧ KGLe z y ∧ z ≠ y} :=
    fun z ⟨hz, hzx, _⟩ => ⟨hz, hlin.2.1 _ _ _ hzx hxy, by
      rintro rfl
      exact hne (hlin.2.2.1 _ _ hxy hzx)⟩
  have : {z : A | KGPlayer z ∧ KGLe z x ∧ z ≠ x} ⊂ {z | KGPlayer z ∧ KGLe z y ∧ z ≠ y} :=
    (Set.ssubset_iff_of_subset hsub).mpr ⟨x, ⟨hx, hxy, hne⟩, fun h => h.2.2 rfl⟩
  have := Set.ncard_lt_ncard this
  omega

private theorem playerIndex_injOn : Set.InjOn playerIndex {x : A | KGPlayer x} := by
  intro x hx y hy h
  by_contra hne
  rcases hlin.2.2.2 x y with hxy | hyx
  · exact absurd h (playerIndex_lt hlin hx hxy hne).ne
  · exact absurd h (playerIndex_lt hlin hy hyx (Ne.symm hne)).ne'

omit hlin in
private theorem playerIndex_le {x : A} (hx : KGPlayer x) : playerIndex x ≤ numPlayers A := by
  unfold playerIndex bitRank numPlayers
  have hsub : {z : A | KGPlayer z ∧ KGLe z x ∧ z ≠ x} ⊆ {z | KGPlayer z} := fun z hz => hz.1
  have : {z : A | KGPlayer z ∧ KGLe z x ∧ z ≠ x} ⊂ {z | KGPlayer z} :=
    (Set.ssubset_iff_of_subset hsub).mpr ⟨x, hx, fun h => h.2.2 rfl⟩
  have := Set.ncard_lt_ncard this
  omega

/-- On a finite structure with a linear order, the numbering of the players is a bijection
onto `{1, …, n}`. -/
private theorem bijOn_playerIndex :
    Set.BijOn playerIndex {x : A | KGPlayer x} ↑(Finset.Icc 1 (numPlayers A)) := by
  have hmaps : Set.MapsTo playerIndex {x : A | KGPlayer x} ↑(Finset.Icc 1 (numPlayers A)) :=
    fun x hx => by
      simp only [Finset.coe_Icc, Set.mem_Icc]
      exact ⟨Nat.succ_pos _, playerIndex_le hx⟩
  refine ⟨hmaps, playerIndex_injOn hlin, ?_⟩
  have himg : playerIndex '' {x : A | KGPlayer x} = ↑(Finset.Icc 1 (numPlayers A)) := by
    refine Set.eq_of_subset_of_ncard_le hmaps.image_subset ?_ (Finset.finite_toSet _)
    rw [(playerIndex_injOn hlin).ncard_image, Set.ncard_coe_finset, Nat.card_Icc]
    unfold numPlayers
    omega
  exact himg.symm.subset

/-- The players whose numbers lie in a set of numbers. -/
private def idxSet (D : Finset ℕ) : Set A := {x | KGPlayer x ∧ playerIndex x ∈ D}

private theorem bijOn_idxSet {D : Finset ℕ} (hD : D ⊆ Finset.Icc 1 (numPlayers A)) :
    Set.BijOn playerIndex (idxSet D : Set A) ↑D := by
  refine ⟨fun x hx => hx.2, (playerIndex_injOn hlin).mono fun x hx => hx.1, fun i hi => ?_⟩
  obtain ⟨x, hx, rfl⟩ := (bijOn_playerIndex hlin).surjOn (Finset.mem_coe.mpr (hD hi))
  exact ⟨x, ⟨hx, hi⟩, rfl⟩

private theorem ncard_idxSet {D : Finset ℕ} (hD : D ⊆ Finset.Icc 1 (numPlayers A)) :
    (idxSet D : Set A).ncard = D.card := by
  rw [← (bijOn_idxSet hlin hD).injOn.ncard_image, (bijOn_idxSet hlin hD).image_eq,
    Set.ncard_coe_finset]

private theorem sum_idxSet (f : ℕ → ℕ) {D : Finset ℕ} (hD : D ⊆ Finset.Icc 1 (numPlayers A))
    (hf : ∀ x : A, KGPlayer x → num x = f (playerIndex x)) :
    ∑ᶠ x ∈ (idxSet D : Set A), num x = ∑ i ∈ D, f i := by
  rw [← finsum_mem_coe_finset]
  exact finsum_mem_eq_of_bijOn playerIndex (bijOn_idxSet hlin hD) fun x hx => hf x hx.1

end Order

private theorem bnum_of_le {I : Problem.Instance} {i : ℕ} (h : i ≤ Problem.numItems I) :
    bnum I i = Problem.weight I i := ite_eq_left h

private theorem bnum_last (I : Problem.Instance) :
    bnum I (Problem.numItems I + 1) = I.capacity := ite_eq_right (by omega)

variable {I : Problem.Instance}

private theorem nuKnap_idxSet (h : Matches A I) {D : Finset ℕ}
    (hD : D ⊆ Finset.Icc 1 (Problem.numItems I + 1)) :
    nuKnap (idxSet D : Set A) = Problem.nuKnap I D := by
  have := h.finite
  have hlin := h.lin
  have hn := h.numPlayers_eq
  have hD' : D ⊆ Finset.Icc 1 (numPlayers A) := hn ▸ hD
  have hsub : D.erase (Problem.numItems I + 1) ⊆ Finset.Icc 1 (numPlayers A) :=
    (Finset.erase_subset _ _).trans hD'
  have hsum : ∑ᶠ x ∈ (idxSet (D.erase (Problem.numItems I + 1)) : Set A), num x
      = ∑ i ∈ D.erase (Problem.numItems I + 1), Problem.weight I i := by
    rw [sum_idxSet hlin (bnum I) hsub fun x hx => h.num_eq x hx]
    refine Finset.sum_congr rfl fun i hi => bnum_of_le ?_
    have h1 := Finset.ne_of_mem_erase hi
    have h2 := Finset.mem_Icc.mp (hD (Finset.mem_of_mem_erase hi))
    omega
  unfold nuKnap Problem.nuKnap
  congr 1
  apply propext
  constructor
  · rintro ⟨c, hc, ⟨hcp, hci⟩, hle⟩
    have hci' : playerIndex c = Problem.numItems I + 1 := by omega
    have hdiff : (idxSet D : Set A) \ {c} = idxSet (D.erase (Problem.numItems I + 1)) := by
      ext x
      simp only [idxSet, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hx, hxD⟩, hxc⟩
        exact ⟨hx, fun hxi => hxc ((playerIndex_injOn hlin) hx hcp (hxi.trans hci'.symm)), hxD⟩
      · rintro ⟨hx, hxi, hxD⟩
        exact ⟨⟨hx, hxD⟩, by rintro rfl; exact hxi hci'⟩
    refine ⟨hci' ▸ hc.2, ?_⟩
    rw [hdiff, hsum, h.num_eq c hcp, hci', bnum_last] at hle
    exact hle
  · rintro ⟨hmem, hle⟩
    obtain ⟨c, hcp, hci⟩ := (bijOn_playerIndex hlin).surjOn
      (Finset.mem_coe.mpr (hD' hmem))
    have hci' : playerIndex c = Problem.numItems I + 1 := by omega
    have hdiff : (idxSet D : Set A) \ {c} = idxSet (D.erase (Problem.numItems I + 1)) := by
      ext x
      simp only [idxSet, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hx, hxD⟩, hxc⟩
        exact ⟨hx, fun hxi => hxc ((playerIndex_injOn hlin) hx hcp (hxi.trans hci'.symm)), hxD⟩
      · rintro ⟨hx, hxi, hxD⟩
        exact ⟨⟨hx, hxD⟩, by rintro rfl; exact hxi hci'⟩
    refine ⟨c, ⟨hcp, hci' ▸ hmem⟩, ⟨hcp, by omega⟩, ?_⟩
    rw [hdiff, hsum, h.num_eq c hcp, hci', bnum_last]
    exact hle

private theorem scaledShapley_eq_of_matches (h : Matches A I) {p : A} (hp : KGPlayer p)
    (hpi : playerIndex p = I.player) : scaledShapley p = Problem.scaledShapley I := by
  have := h.finite
  have hlin := h.lin
  have hn := h.numPlayers_eq
  have hPl : Problem.players I = Finset.Icc 1 (numPlayers A) := by
    rw [hn]; rfl
  have hj : I.player ∈ Problem.players I := by
    rw [hPl, ← hpi]
    exact (bijOn_playerIndex hlin).mapsTo hp
  unfold scaledShapley Problem.scaledShapley
  rw [← finsum_mem_coe_finset]
  symm
  refine finsum_mem_eq_of_bijOn idxSet ⟨?_, ?_, ?_⟩ fun D hD => ?_
  · intro D hD x hx
    have hD' := Finset.mem_powerset.mp (Finset.mem_coe.mp hD)
    refine ⟨hx.1, fun hxp => ?_⟩
    rw [Set.mem_singleton_iff] at hxp
    subst hxp
    exact Finset.notMem_erase _ _ (hD' (hpi ▸ hx.2))
  · intro D hD D' hD' hDD
    have h1 := (Finset.mem_powerset.mp (Finset.mem_coe.mp hD)).trans (Finset.erase_subset _ _)
    have h2 := (Finset.mem_powerset.mp (Finset.mem_coe.mp hD')).trans (Finset.erase_subset _ _)
    rw [hPl] at h1 h2
    have e1 := (bijOn_idxSet hlin h1).image_eq
    have e2 := (bijOn_idxSet hlin h2).image_eq
    rw [hDD] at e1
    exact Finset.coe_injective (e1.symm.trans e2)
  · intro C hC
    have hCfin : C.Finite := Set.toFinite C
    refine ⟨(hCfin.image playerIndex).toFinset, ?_, ?_⟩
    · refine Finset.mem_coe.mpr (Finset.mem_powerset.mpr fun i hi => ?_)
      rw [Set.Finite.mem_toFinset] at hi
      obtain ⟨x, hx, rfl⟩ := hi
      obtain ⟨hxp, hxne⟩ := hC hx
      refine Finset.mem_erase.mpr ⟨fun hxi => hxne ?_, ?_⟩
      · exact (playerIndex_injOn hlin) hxp hp (hxi.trans hpi.symm)
      · rw [hPl]
        exact (bijOn_playerIndex hlin).mapsTo hxp
    · ext x
      simp only [idxSet, Set.mem_ofPred_eq, Set.Finite.mem_toFinset, Set.mem_image]
      constructor
      · rintro ⟨hx, y, hy, hyx⟩
        rwa [(playerIndex_injOn hlin) hx (hC hy).1 hyx.symm]
      · intro hx
        exact ⟨(hC hx).1, x, hx, rfl⟩
  · have hD' : D ⊆ Finset.Icc 1 (numPlayers A) := by
      rw [← hPl]
      exact (Finset.mem_powerset.mp (Finset.mem_coe.mp hD)).trans (Finset.erase_subset _ _)
    have hins : insert p (idxSet D : Set A) = idxSet (insert I.player D) := by
      ext x
      simp only [idxSet, Set.mem_insert_iff, Set.mem_ofPred_eq, Finset.mem_insert]
      constructor
      · rintro (rfl | ⟨hx, hxD⟩)
        · exact ⟨hp, Or.inl hpi⟩
        · exact ⟨hx, Or.inr hxD⟩
      · rintro ⟨hx, hxj | hxD⟩
        · exact Or.inl ((playerIndex_injOn hlin) hx hp (hxj.trans hpi.symm))
        · exact Or.inr ⟨hx, hxD⟩
    have hD'' : insert I.player D ⊆ Finset.Icc 1 (Problem.numItems I + 1) :=
      Finset.insert_subset hj (by rw [← hn]; exact hD')
    rw [ncard_idxSet hlin hD', hins, nuKnap_idxSet h hD'', nuKnap_idxSet h (hn ▸ hD'), hPl,
      Nat.card_Icc, Nat.add_sub_cancel]

/-- **A structure matching an instance has its count.** -/
theorem count_eq_of_matches (h : Matches A I) : count A = Problem.count I := by
  have := h.finite
  have hlin := h.lin
  have hn := h.numPlayers_eq
  have hreq := h.requested_eq
  have hPl : Problem.players I = Finset.Icc 1 (numPlayers A) := by
    rw [hn]; rfl
  unfold count Problem.count
  by_cases hj : I.player ∈ Problem.players I
  · rw [ite_eq_left hj]
    have hj' := Finset.mem_Icc.mp (hPl ▸ hj)
    have hk : requested A = I.player := by
      rw [hn] at hj'
      have : min I.player (Problem.numItems I + 2) = I.player := min_eq_left (by omega)
      rw [this] at hreq
      omega
    obtain ⟨p, hp, hpi⟩ := (bijOn_playerIndex hlin).surjOn (Finset.mem_coe.mpr (hPl ▸ hj))
    have hset : {q : A | KGPlayer q ∧ playerIndex q = requested A} = {p} := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hq, hqi⟩
        exact (playerIndex_injOn hlin) hq hp (hqi.trans (hk.trans hpi.symm))
      · rintro rfl
        exact ⟨hp, hpi.trans hk.symm⟩
    rw [hset, finsum_mem_singleton, scaledShapley_eq_of_matches h hp (hpi.trans hk.symm ▸ hk ▸ rfl)]
  · rw [ite_eq_right hj]
    have hset : {q : A | KGPlayer q ∧ playerIndex q = requested A} = ∅ := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hq hqi
      have hq' := Finset.mem_Icc.mp ((bijOn_playerIndex hlin).mapsTo hq)
      rw [hqi, hn] at hq'
      have : min (requested A) (Problem.numItems I + 2) = requested A := min_eq_left (by omega)
      rw [this] at hreq
      apply hj
      rw [hPl, Finset.mem_Icc, hn]
      omega
    rw [hset, finsum_mem_empty]

end Match

/-! ### Well-formedness -/

/-- The well-formedness condition: `le` is a linear order, there is a player, every element
is either a player or a bit position but not both, and bits relate players to positions. -/
noncomputable def wfSentence : L.Sentence :=
  fo% ((∀ x, kgLe(x, x)) ∧
      (∀ x y z, kgLe(x, y) ∧ kgLe(y, z) → kgLe(x, z)) ∧
      (∀ x y, kgLe(x, y) ∧ kgLe(y, x) → x ≐ y) ∧
      (∀ x y, kgLe(x, y) ∨ kgLe(y, x))) ∧
    (∃ x, kgPlayer(x)) ∧
    (∀ x, kgPlayer(x) ↔ ¬ kgPosn(x)) ∧
    (∀ x y, kgBit(x, y) → kgPlayer(x) ∧ kgPosn(y))

/-- The well-formed structures, as a decision problem. -/
noncomputable def wellFormed : DecisionProblem L :=
  DecisionProblem.ofSentence wfSentence

/-- What the well-formedness sentence says. -/
theorem realize_wfSentence (A : Type) [L.Structure A] :
    A ⊨ wfSentence ↔ IsLinOrd (KGLe (A := A)) ∧ (∃ x : A, KGPlayer x) ∧
      (∀ x : A, KGPlayer x ↔ ¬ KGPosn x) ∧ ∀ x y : A, KGBit x y → KGPlayer x ∧ KGPosn y := by
  simp only [wfSentence, Sentence.Realize, IsLinOrd, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_sup, Formula.realize_iff,
    Formula.realize_not, Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr]
  refine and_congr (and_congr ⟨fun h a => h fun _ => a, fun h w => h (w 0)⟩
      (and_congr ⟨fun h a b c h1 h2 => h ![a, b, c] ⟨h1, h2⟩,
          fun h w hw => h (w 0) (w 1) (w 2) hw.1 hw.2⟩
        (and_congr ⟨fun h a b h1 h2 => h ![a, b] ⟨h1, h2⟩,
            fun h w hw => h (w 0) (w 1) hw.1 hw.2⟩
          ⟨fun h a b => h ![a, b], fun h w => h (w 0) (w 1)⟩)))
    (and_congr ⟨fun ⟨w, hw⟩ => ⟨w 0, hw⟩, fun ⟨p, hp⟩ => ⟨fun _ => p, hp⟩⟩
      (and_congr ⟨fun h a => h fun _ => a, fun h w => h (w 0)⟩
        ⟨fun h a b => h ![a, b], fun h w => h (w 0) (w 1)⟩))

/-! ### The encoding -/

/-- The requested player, capped: `min p (ℓ + 2)`. Every `p ∉ {1, …, ℓ+1}` is replaced by
a number that is still not a player, so the answer is unchanged. -/
def cappedPlayer (I : Problem.Instance) : ℕ :=
  min I.player (Problem.numItems I + 2)

/-- The encoding of an instance `(b₁, …, b_ℓ; d; p)` on `Fin (ℓ + 1 + size)`, ordered as
`Fin`: the elements `j ≤ ℓ` are the players, the element `j` being the player `j + 1` with
the number `b_{j+1}` (so the element `ℓ` is the capacity player, with the number `d`); the
elements `ℓ + 1 + q` are the bit positions `q < size`; `bit j (ℓ + 1 + q)` holds when bit
`q` of `b_{j+1}` is `1`; the marked set is the set of the first `min p (ℓ + 2)` elements. -/
def encoding : Encoding L Problem.Instance where
  size := Problem.size
  Univ := fun I => Fin (Problem.numItems I + 1 + Problem.size I)
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {n} R =>
    match n, R with
    | _, .player => fun x => decide ((x 0 : ℕ) < Problem.numItems I + 1)
    | _, .posn => fun x => decide (Problem.numItems I + 1 ≤ (x 0 : ℕ))
    | _, .bit => fun x =>
      decide ((x 0 : ℕ) < Problem.numItems I + 1 ∧ Problem.numItems I + 1 ≤ (x 1 : ℕ)) &&
        (bnum I ((x 0 : ℕ) + 1)).testBit ((x 1 : ℕ) - (Problem.numItems I + 1))
    | _, .le => fun x => decide ((x 0 : ℕ) ≤ (x 1 : ℕ))
    | _, .chosen => fun x => decide ((x 0 : ℕ) < cappedPlayer I)
  card_le := Encoding.linear_bound (c := 2) fun I => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    unfold Problem.size Problem.numItems
    omega
  le_card := Encoding.linear_bound (c := 1) fun I => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega

theorem encoding_size : encoding.size = Problem.size := rfl

namespace Enc

variable {I : Problem.Instance}

/-- The index of an element of the encoded universe `Fin (ℓ + 1 + size)`. -/
private def idx (x : encoding.Univ I) : ℕ :=
  (x : Fin (Problem.numItems I + 1 + Problem.size I)).val

private theorem idx_lt (x : encoding.Univ I) : idx x < Problem.numItems I + 1 + Problem.size I :=
  (x : Fin (Problem.numItems I + 1 + Problem.size I)).isLt

private theorem idx_injective : Function.Injective (idx (I := I)) :=
  fun _ _ h => Fin.ext h

/-- The element of index `n`. -/
private def pt (n : ℕ) (h : n < Problem.numItems I + 1 + Problem.size I) : encoding.Univ I :=
  (⟨n, h⟩ : Fin (Problem.numItems I + 1 + Problem.size I))

@[simp] private theorem idx_pt (n : ℕ) (h : n < Problem.numItems I + 1 + Problem.size I) :
    idx (pt n h) = n := rfl

private theorem player_iff (x : encoding.Univ I) :
    KGPlayer x ↔ idx x < Problem.numItems I + 1 := decide_eq_true_iff

private theorem posn_iff (x : encoding.Univ I) :
    KGPosn x ↔ Problem.numItems I + 1 ≤ idx x := decide_eq_true_iff

private theorem le_iff (x y : encoding.Univ I) : KGLe x y ↔ idx x ≤ idx y := decide_eq_true_iff

private theorem chosen_iff (x : encoding.Univ I) : KGChosen x ↔ idx x < cappedPlayer I :=
  decide_eq_true_iff

private theorem bit_iff (x y : encoding.Univ I) :
    KGBit x y ↔ (idx x < Problem.numItems I + 1 ∧ Problem.numItems I + 1 ≤ idx y) ∧
      (bnum I (idx x + 1)).testBit (idx y - (Problem.numItems I + 1)) = true := by
  change (decide _ && _) = true ↔ _
  rw [Bool.and_eq_true, decide_eq_true_iff]
  rfl

private theorem isLinOrd : IsLinOrd (KGLe (A := encoding.Univ I)) := by
  simp only [IsLinOrd, le_iff]
  exact ⟨fun _ => le_rfl, fun _ _ _ => le_trans,
    fun _ _ h1 h2 => idx_injective (le_antisymm h1 h2), fun _ _ => le_total _ _⟩

private theorem ncard_fin_lt {N c : ℕ} (h : c ≤ N) : {x : Fin N | (x : ℕ) < c}.ncard = c := by
  have : {x : Fin N | (x : ℕ) < c} = Set.range (Fin.castLE h) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact y.2
  rw [this, ← Set.image_univ, (Fin.castLE_injective h).injOn.ncard_image, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem ncard_lt {c : ℕ} (h : c ≤ Problem.numItems I + 1 + Problem.size I) :
    {x : encoding.Univ I | idx x < c}.ncard = c :=
  ncard_fin_lt h

private theorem size_pos (I : Problem.Instance) : 1 ≤ Problem.size I := by
  unfold Problem.size
  omega

private theorem numItems_le (I : Problem.Instance) : Problem.numItems I + 1 ≤ Problem.size I := by
  unfold Problem.size Problem.numItems
  have : 1 ≤ Problem.bitLength I.capacity := le_max_left _ _
  omega

/-- The player of number `j + 1`. -/
private def playerPt (I : Problem.Instance) (j : Fin (Problem.numItems I + 1)) :
    encoding.Univ I :=
  pt j (by have := size_pos I; omega)

/-- The bit position `q`. -/
private def posnPt (I : Problem.Instance) (q : Fin (Problem.size I)) : encoding.Univ I :=
  pt (Problem.numItems I + 1 + q) (by have := q.2; omega)

private theorem players_enum :
    BinEnum (KGLe (A := encoding.Univ I)) KGPlayer (playerPt I) where
  injective j j' h := Fin.ext (congrArg idx h)
  posn_iff q := by
    rw [player_iff]
    constructor
    · intro h
      exact ⟨⟨idx q, h⟩, idx_injective rfl⟩
    · rintro ⟨p, rfl⟩
      exact p.2
  le_iff p p' := by
    rw [le_iff]
    exact Iff.rfl

private theorem posns_enum :
    BinEnum (KGLe (A := encoding.Univ I)) KGPosn (posnPt I) where
  injective q q' h := by
    have := congrArg idx h
    simp only [posnPt, idx_pt] at this
    exact Fin.ext (by omega)
  posn_iff q := by
    rw [posn_iff]
    constructor
    · intro h
      refine ⟨⟨idx q - (Problem.numItems I + 1), by have := idx_lt q; omega⟩, idx_injective ?_⟩
      simp only [posnPt, idx_pt]
      omega
    · rintro ⟨p, rfl⟩
      simp only [posnPt, idx_pt]
      omega
  le_iff p p' := by
    rw [le_iff, Fin.le_def]
    simp only [posnPt, idx_pt]
    omega

private theorem lt_two_pow_of_mem {I : Problem.Instance} {w : ℕ} (hw : w ∈ I.weights) :
    w < 2 ^ Problem.size I := by
  refine lt_of_lt_of_le (Nat.lt_size_self w) (Nat.pow_le_pow_right (by norm_num) ?_)
  have h1 : Nat.size w ≤ Problem.bitLength w := le_max_right _ _
  have h2 := List.single_le_sum (l := I.weights.map Problem.bitLength) (fun x _ => Nat.zero_le x)
    _ (List.mem_map_of_mem hw)
  unfold Problem.size
  omega

private theorem bnum_lt (I : Problem.Instance) (i : ℕ) : bnum I i < 2 ^ Problem.size I := by
  unfold bnum
  split
  · unfold Problem.weight
    rw [List.getD_eq_getElem?_getD]
    rcases h : I.weights[i - 1]? with _ | w
    · simp only [Option.getD_none]
      exact Nat.two_pow_pos _
    · exact lt_two_pow_of_mem (List.mem_of_getElem? h)
  · refine lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) ?_)
    have h1 : Nat.size I.capacity ≤ Problem.bitLength I.capacity := le_max_right _ _
    unfold Problem.size
    omega

private theorem playerIndex_eq (x : encoding.Univ I) (hx : KGPlayer x) :
    playerIndex x = idx x + 1 := by
  have hx' := (player_iff x).mp hx
  have := players_enum.bitRank_eq ⟨idx x, hx'⟩
  unfold playerIndex
  rw [show x = playerPt I ⟨idx x, hx'⟩ from idx_injective rfl, this]
  rfl

private theorem num_eq (x : encoding.Univ I) (hx : KGPlayer x) :
    num x = bnum I (idx x + 1) := by
  have hx' := (player_iff x).mp hx
  refine posns_enum.binNum_eq_of_testBit _ (bnum_lt I _) _ fun q => ?_
  rw [bit_iff]
  simp only [posnPt, idx_pt]
  rw [Nat.add_sub_cancel_left]
  exact ⟨fun h => h.2, fun h => ⟨⟨hx', by omega⟩, h⟩⟩

/-- An encoded instance matches the instance. -/
theorem matches_encoding (I : Problem.Instance) : Matches (encoding.Univ I) I where
  finite := inferInstance
  lin := isLinOrd
  numPlayers_eq := by
    unfold numPlayers
    simp only [player_iff]
    exact ncard_lt (by omega)
  num_eq x hx := by rw [num_eq x hx, playerIndex_eq x hx]
  requested_eq := by
    unfold requested
    simp only [chosen_iff]
    rw [ncard_lt (by have := numItems_le I; unfold cappedPlayer; omega)]
    unfold cappedPlayer
    omega

/-- Encoded instances are well-formed. -/
theorem realize_wf (I : Problem.Instance) : encoding.Univ I ⊨ wfSentence := by
  rw [realize_wfSentence]
  refine ⟨isLinOrd, ⟨pt 0 (by omega), (player_iff _).mpr (by simp)⟩, fun x => ?_,
    fun x y h => ?_⟩
  · rw [player_iff, posn_iff]
    omega
  · rw [bit_iff] at h
    exact ⟨(player_iff x).mpr h.1.1, (posn_iff y).mpr h.1.2⟩

end Enc

/-- **The encoding is faithful**: on every encoded instance, the restricted problem returns
`Problem.count`. -/
theorem faithful : encoding.CountFaithful Problem.count (problem.restrict wfSentence) :=
  fun I => by
    rw [CountingProblem.restrict_of_realize _ _ _ (Enc.realize_wf I)]
    exact (count_eq_of_matches (Enc.matches_encoding I)).symm

/-! ### The decoding -/

namespace Dec

variable (S : FinPresentation L)

/-! The relations of a presentation are tables of `Bool`s, hence decidable. -/

instance : DecidablePred (KGPlayer (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool kgPlayer ![a] = true))

instance : DecidablePred (KGPosn (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool kgPosn ![a] = true))

instance : DecidablePred (KGChosen (A := Fin S.card)) :=
  fun a => inferInstanceAs (Decidable (S.relBool kgChosen ![a] = true))

instance : DecidableRel (KGBit (A := Fin S.card)) :=
  fun a b => inferInstanceAs (Decidable (S.relBool kgBit ![a, b] = true))

instance : DecidableRel (KGLe (A := Fin S.card)) :=
  fun a b => inferInstanceAs (Decidable (S.relBool kgLe ![a, b] = true))

/-- Is the presented order linear? -/
def isLinOrdB : Bool :=
  decide (∀ a b c : Fin S.card, KGLe a a ∧ (KGLe a b → KGLe b c → KGLe a c) ∧
    (KGLe a b → KGLe b a → a = b) ∧ (KGLe a b ∨ KGLe b a))

/-- The number of players. -/
def numPlayersB : ℕ := (Finset.univ.filter fun x : Fin S.card => KGPlayer x).card

/-- The number of a player: one plus the number of players strictly below it. -/
def playerIndexB (x : Fin S.card) : ℕ :=
  (Finset.univ.filter fun y => KGPlayer y ∧ KGLe y x ∧ y ≠ x).card + 1

/-- The rank of a bit position: the number of positions strictly below it. -/
def posnRankB (q : Fin S.card) : ℕ :=
  (Finset.univ.filter fun r => KGPosn r ∧ KGLe r q ∧ r ≠ q).card

/-- The number carried by an element, read in binary. -/
def numB (x : Fin S.card) : ℕ :=
  ∑ q ∈ Finset.univ.filter (fun q => KGPosn q ∧ KGBit x q), 2 ^ posnRankB S q

/-- The number carried by the player of number `i` (the sum over the players of number
`i`, of which there is one when the order is linear and `1 ≤ i ≤ n`). -/
def numAtB (i : ℕ) : ℕ :=
  ∑ x ∈ Finset.univ.filter (fun x => KGPlayer x ∧ playerIndexB S x = i), numB S x

/-- The size of the marked set. -/
def requestedB : ℕ := (Finset.univ.filter fun x : Fin S.card => KGChosen x).card

end Dec

/-- The decoder: when the presented order is linear and there are `n ≥ 1` players, the
instance whose weights are the numbers of the players `1, …, n - 1`, whose capacity is the
number of the player `n`, and whose requested player is the size of the marked set;
`none` otherwise. -/
def decode (S : FinPresentation L) : Option Problem.Instance :=
  if Dec.isLinOrdB S && decide (0 < Dec.numPlayersB S) then
    some { weights := (List.range (Dec.numPlayersB S - 1)).map fun j => Dec.numAtB S (j + 1)
           capacity := Dec.numAtB S (Dec.numPlayersB S)
           player := Dec.requestedB S }
  else none

namespace Dec

variable {S : FinPresentation L}

theorem isLinOrdB_iff : isLinOrdB S = true ↔ IsLinOrd (KGLe (A := Fin S.card)) := by
  rw [isLinOrdB, decide_eq_true_iff]
  constructor
  · intro h
    exact ⟨fun a => (h a a a).1, fun a b c => (h a b c).2.1, fun a b => (h a b b).2.2.1,
      fun a b => (h a b b).2.2.2⟩
  · rintro ⟨hr, ht, ha, hto⟩ a b c
    exact ⟨hr a, ht a b c, ha a b, hto a b⟩

private theorem numPlayersB_eq : numPlayersB S = numPlayers (Fin S.card) := by
  rw [numPlayersB, numPlayers, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

private theorem requestedB_eq : requestedB S = requested (Fin S.card) := by
  rw [requestedB, requested, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

private theorem playerIndexB_eq (x : Fin S.card) : playerIndexB S x = playerIndex x := by
  rw [playerIndexB, playerIndex, bitRank, ← Set.ncard_coe_finset]
  congr 2
  ext y
  simp

private theorem numB_eq (x : Fin S.card) : numB S x = num x := by
  rw [numB, num, binNum, ← finsum_mem_coe_finset]
  have hset : (↑(Finset.univ.filter fun q => KGPosn q ∧ KGBit x q) : Set (Fin S.card))
      = {q | KGPosn q ∧ KGBit x q} := by
    ext q
    simp
  rw [hset]
  refine finsum_mem_congr rfl fun q _ => ?_
  rw [posnRankB, bitRank, ← Set.ncard_coe_finset]
  congr 2
  ext r
  simp

private theorem numAtB_eq (hlin : IsLinOrd (KGLe (A := Fin S.card))) {x : Fin S.card}
    (hx : KGPlayer x) : numAtB S (playerIndex x) = num x := by
  rw [numAtB]
  have hset : (Finset.univ.filter fun y => KGPlayer y ∧ playerIndexB S y = playerIndex x)
      = {x} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      playerIndexB_eq]
    constructor
    · rintro ⟨hy, hyx⟩
      exact playerIndex_injOn hlin hy hx hyx
    · rintro rfl
      exact ⟨hx, rfl⟩
  rw [hset, Finset.sum_singleton, numB_eq]

theorem decode_sound (S : FinPresentation L) (I : Problem.Instance) (hI : I ∈ decode S) :
    Problem.count I = problem (Fin S.card) := by
  unfold decode at hI
  split at hI
  · next hcond =>
    rw [Bool.and_eq_true, decide_eq_true_iff] at hcond
    obtain ⟨hlinB, hpos⟩ := hcond
    have hlin := isLinOrdB_iff.mp hlinB
    rw [Option.mem_def, Option.some.injEq] at hI
    subst hI
    symm
    refine count_eq_of_matches ⟨inferInstance, hlin, ?_, fun x hx => ?_, ?_⟩
    · simp only [Problem.numItems, List.length_map, List.length_range]
      rw [← numPlayersB_eq]
      omega
    · have hxi := Finset.mem_Icc.mp ((bijOn_playerIndex hlin).mapsTo hx)
      rw [← numPlayersB_eq] at hxi
      rw [← numAtB_eq hlin hx]
      unfold bnum
      simp only [Problem.numItems, List.length_map, List.length_range]
      split
      · next hle =>
        simp only [Problem.weight, List.getD_eq_getElem?_getD]
        rw [List.getElem?_map, List.getElem?_range (by omega)]
        simp only [Option.map_some, Option.getD_some]
        congr 1
      · next hle =>
        congr 1
        omega
    · simp only [Problem.numItems, List.length_map, List.length_range]
      rw [requestedB_eq]
  · exact absurd hI (by simp)

theorem decode_total (S : FinPresentation L) (_hpos : 0 < S.card)
    (hW : wellFormed (Fin S.card)) : (decode S).isSome := by
  have hW' : Fin S.card ⊨ wfSentence := hW
  obtain ⟨hlin, ⟨x, hx⟩, -, -⟩ := (realize_wfSentence _).mp hW'
  have hcond : (isLinOrdB S && decide (0 < numPlayersB S)) = true := by
    rw [Bool.and_eq_true, decide_eq_true_iff, isLinOrdB_iff]
    refine ⟨hlin, Finset.card_pos.mpr ⟨x, ?_⟩⟩
    simpa using hx
  unfold decode
  rw [ite_eq_left hcond]
  rfl

end Dec

/-- **The decoding**: every well-formed presented structure decodes to an instance with
the same count. -/
def decoding : CountDecoding L wellFormed Problem.count problem where
  dec := decode
  sound := Dec.decode_sound
  total := Dec.decode_total

end Spec

/-- **Lemma 20**: Shapley value computation for the players of the knapsack game, on
well-formed structures, is `#P`-hard under one-call reductions. -/
def MainStatement : Prop :=
  DescriptiveComplexity.SharpP.OneCallHard (Spec.problem.restrict Spec.wfSentence)
