import Proof.DB
import CslibFrontier.Computability.Complexity.Problems.STCON

/-!
# Directed reachability as bipartite perfect matching

For an instance `I` of directed `s`–`t` connectivity on `n` vertices, the bipartite graph
`Ev I` has the left vertices `V ∖ {t}`, the right vertices `V ∖ {s}`, and an edge `(u, v)` when
`u = v` or `u → v` is an arc. Its matchings have at most `n - 1` edges, and one has exactly
`n - 1` edges exactly when `t` is reachable from `s`. This is the classical reduction from
reachability to bipartite perfect matching (the problem 2DM of the paper).
-/

namespace Lem72

open Cslib.Complexity

variable (I : STCONInstance)

/-- The adjacency relation on natural numbers. -/
def adjN (u v : ℕ) : Bool :=
  if h : u < I.n ∧ v < I.n then I.adj ⟨u, h.1⟩ ⟨v, h.2⟩ else false

/-- The edges of the bipartite graph. -/
def edge (u v : ℕ) : Bool :=
  !decide (u = I.t) && !decide (v = I.s) && (decide (u = v) || adjN I u v)

/-- The bipartite graph. -/
def Ev : Finset (ℕ × ℕ) :=
  (Finset.range I.n ×ˢ Finset.range I.n).filter fun p => edge I p.1 p.2

variable {I}

theorem adjN_lt {u v : ℕ} (h : adjN I u v = true) : u < I.n ∧ v < I.n := by
  unfold adjN at h
  split_ifs at h with h'
  exact h'

theorem mem_Ev {u v : ℕ} : (u, v) ∈ Ev I ↔ u < I.n ∧ v < I.n ∧ u ≠ I.t ∧ v ≠ I.s ∧
    (u = v ∨ adjN I u v = true) := by
  simp [Ev, edge, and_assoc]

/-- Reachability on natural numbers. -/
def RN (I : STCONInstance) : ℕ → ℕ → Prop := Relation.ReflTransGen fun a b => adjN I a b = true

theorem mem_STCON_iff : I ∈ STCON ↔ RN I I.s I.t := by
  rw [mem_STCON]
  constructor
  · intro h
    exact Relation.ReflTransGen.lift Fin.val (fun a b (hab : I.adj a b = true) => by
      show adjN I a b = true
      simp [adjN, hab]) _ _ h
  · intro h
    have key : ∀ x, RN I I.s x → ∃ hx : x < I.n, Relation.ReflTransGen I.Adj I.s ⟨x, hx⟩ := by
      intro x hx
      induction hx with
      | refl => exact ⟨I.s.isLt, by simpa using Relation.ReflTransGen.refl⟩
      | tail _ hyz ih =>
        obtain ⟨hy, ih⟩ := ih
        have hlt := adjN_lt hyz
        refine ⟨hlt.2, ih.tail ?_⟩
        simp only [adjN, hlt, and_self, ↓reduceDIte] at hyz
        exact hyz
    obtain ⟨_, h⟩ := key _ h
    simpa using h

theorem card_le_of_isMatching {M : Finset (ℕ × ℕ)} (hM : M ⊆ Ev I) (hmat : IsMatching M) :
    M.card ≤ I.n - 1 := by
  rw [← Finset.card_image_of_injOn hmat.1]
  have hsub : M.image Prod.fst ⊆ (Finset.range I.n).erase I.t := by
    intro x hx
    obtain ⟨⟨u, v⟩, hp, rfl⟩ := Finset.mem_image.mp hx
    have := mem_Ev.mp (hM hp)
    simp [this.1, this.2.2.1]
  have := Finset.card_le_card hsub
  rwa [Finset.card_erase_of_mem (Finset.mem_range.mpr I.t.isLt), Finset.card_range] at this

/-- A matching with `n - 1` edges gives a path from `s` to `t`. -/
theorem reach_of_matching {M : Finset (ℕ × ℕ)} (hM : M ⊆ Ev I) (hmat : IsMatching M)
    (hcard : M.card = I.n - 1) : RN I I.s I.t := by
  classical
  by_contra hst
  let Rs := (Finset.range I.n).filter fun x => RN I I.s x
  have himg : M.image Prod.fst = (Finset.range I.n).erase I.t := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨⟨u, v⟩, hp, rfl⟩ := Finset.mem_image.mp hx
      have := mem_Ev.mp (hM hp)
      simp [this.1, this.2.2.1]
    · rw [Finset.card_image_of_injOn hmat.1, hcard,
        Finset.card_erase_of_mem (Finset.mem_range.mpr I.t.isLt), Finset.card_range]
  let Q := M.filter fun p => p.1 ∈ Rs
  have hQ1 : Q.image Prod.fst = Rs := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Q]
    constructor
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩; exact hp
    · intro hx
      have hx' : x ∈ (Finset.range I.n).erase I.t := by
        simp only [Rs, Finset.mem_filter, Finset.mem_range] at hx
        simp only [Finset.mem_erase, Finset.mem_range]
        refine ⟨fun h => hst (h ▸ hx.2), hx.1⟩
      rw [← himg] at hx'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx'
      exact ⟨p, ⟨hp, hx⟩, rfl⟩
  have hQ2 : Q.image Prod.snd ⊆ Rs := by
    intro y hy
    obtain ⟨⟨u, v⟩, hp, rfl⟩ := Finset.mem_image.mp hy
    simp only [Finset.mem_filter, Q, Rs, Finset.mem_range] at hp
    have he := mem_Ev.mp (hM hp.1)
    simp only [Rs, Finset.mem_filter, Finset.mem_range]
    refine ⟨he.2.1, ?_⟩
    rcases he.2.2.2.2 with rfl | ha
    · exact hp.2.2
    · exact hp.2.2.tail ha
  have hQsub : (Q : Set (ℕ × ℕ)) ⊆ M := by
    intro p hp; exact (Finset.mem_filter.mp hp).1
  have hcardQ : Rs.card ≤ (Q.image Prod.snd).card := by
    rw [Finset.card_image_of_injOn (hmat.2.mono hQsub), ← hQ1,
      Finset.card_image_of_injOn (hmat.1.mono hQsub)]
  have heq := Finset.eq_of_subset_of_card_le hQ2 hcardQ
  have hs : I.s.val ∈ Rs := by
    simp only [Rs, Finset.mem_filter, Finset.mem_range]
    exact ⟨I.s.isLt, Relation.ReflTransGen.refl⟩
  rw [← heq] at hs
  obtain ⟨⟨u, v⟩, hp, hv⟩ := Finset.mem_image.mp hs
  have he := mem_Ev.mp (hM (Finset.mem_filter.mp hp).1)
  exact he.2.2.2.1 hv

/-! ### From a path to a perfect matching -/

/-- The vertex before `x` in the list `q`, or `x` itself if `x` is not in the tail of `q`. -/
def succOf : List ℕ → ℕ → ℕ
  | w :: u :: rest, x => if x = u then w else succOf (u :: rest) x
  | _, x => x

theorem succOf_of_not_mem : ∀ (q : List ℕ) (x : ℕ), x ∉ q.tail → succOf q x = x
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | w :: u :: rest, x, h => by
    simp only [List.tail_cons, List.mem_cons, not_or] at h
    simp only [succOf, h.1, ↓reduceIte]
    exact succOf_of_not_mem (u :: rest) x (by simpa using h.2)

theorem succOf_mem : ∀ (q : List ℕ) (x : ℕ), x ∈ q.tail → succOf q x ∈ q
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | w :: u :: rest, x, h => by
    simp only [succOf]
    split_ifs with hx
    · simp
    · simp only [List.tail_cons, List.mem_cons] at h
      rcases h with h | h
      · exact absurd h hx
      · exact List.mem_cons_of_mem _ (succOf_mem (u :: rest) x (by simpa using h))

theorem succOf_rel {R : ℕ → ℕ → Prop} :
    ∀ (q : List ℕ) (x : ℕ), q.IsChain R → x ∈ q.tail → R (succOf q x) x
  | [], _, _, h => by simp at h
  | [_], _, _, h => by simp at h
  | w :: u :: rest, x, hc, h => by
    rw [List.isChain_cons_cons] at hc
    simp only [succOf]
    split_ifs with hx
    · subst hx; exact hc.1
    · simp only [List.tail_cons, List.mem_cons] at h
      rcases h with h | h
      · exact absurd h hx
      · exact succOf_rel (u :: rest) x hc.2 (by simpa using h)

theorem succOf_ne_last : ∀ (q : List ℕ) (x y : ℕ), q.Nodup → x ∈ q.tail → q.getLast? = some y →
    succOf q x ≠ y
  | [], _, _, _, h, _ => by simp at h
  | [_], _, _, _, h, _ => by simp at h
  | w :: u :: rest, x, y, hnd, h, hl => by
    simp only [succOf]
    rw [List.getLast?_cons_cons] at hl
    split_ifs with hx
    · rintro rfl
      have hmem : w ∈ u :: rest := List.mem_of_getLast? hl
      exact (List.nodup_cons.mp hnd).1 hmem
    · simp only [List.tail_cons, List.mem_cons] at h
      rcases h with h | h
      · exact absurd h hx
      · exact succOf_ne_last (u :: rest) x y hnd.of_cons (by simpa using h) hl

theorem succOf_inj : ∀ (q : List ℕ) (x y : ℕ), q.Nodup → x ∈ q.tail → y ∈ q.tail →
    succOf q x = succOf q y → x = y
  | [], _, _, _, h, _, _ => by simp at h
  | [_], _, _, _, h, _, _ => by simp at h
  | w :: u :: rest, x, y, hnd, hx, hy, he => by
    simp only [succOf] at he
    have hw : w ∉ u :: rest := (List.nodup_cons.mp hnd).1
    simp only [List.tail_cons, List.mem_cons] at hx hy
    split_ifs at he with h1 h2 h2
    · rw [h1, h2]
    · rcases hy with hy | hy
      · exact absurd hy h2
      · exact absurd (he ▸ succOf_mem (u :: rest) y (by simpa using hy)) hw
    · rcases hx with hx | hx
      · exact absurd hx h1
      · exact absurd (he.symm ▸ succOf_mem (u :: rest) x (by simpa using hx)) hw
    · rcases hx with hx | hx
      · exact absurd hx h1
      rcases hy with hy | hy
      · exact absurd hy h2
      exact succOf_inj (u :: rest) x y hnd.of_cons (by simpa using hx) (by simpa using hy) he

/-- A simple path, listed from its end back to its start. -/
theorem exists_path {x : ℕ} (h : RN I I.s x) :
    ∃ q : List ℕ, q.head? = some x ∧ q.getLast? = some I.s.val ∧ q.Nodup ∧
      q.IsChain (fun a b => adjN I b a = true) := by
  induction h with
  | refl => exact ⟨[I.s.val], rfl, rfl, List.nodup_singleton _, List.isChain_singleton _⟩
  | @tail y z _ hyz ih =>
    obtain ⟨q, hh, hl, hnd, hc⟩ := ih
    by_cases hz : z ∈ q
    · obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hz
      refine ⟨z :: l2, rfl, ?_, hnd.sublist (List.sublist_append_right _ _),
        hc.right_of_append⟩
      rw [← hl, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    · rcases q with _ | ⟨y', q'⟩
      · simp at hh
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      refine ⟨z :: y' :: q', rfl, ?_, List.nodup_cons.mpr ⟨hz, hnd⟩, ?_⟩
      · rw [List.getLast?_cons_cons]; exact hl
      · rw [List.isChain_cons_cons]; exact ⟨hyz, hc⟩

theorem matching_of_reach (h : RN I I.s I.t) :
    ∃ M ⊆ Ev I, IsMatching M ∧ M.card = I.n - 1 := by
  classical
  obtain ⟨q, hh, hl, hnd, hc⟩ := exists_path h
  rcases q with _ | ⟨t', tl⟩
  · simp at hh
  simp only [List.head?_cons, Option.some.injEq] at hh
  subst hh
  let σ := succOf (I.t.val :: tl)
  have hσ1 : ∀ u, u ∉ tl → σ u = u := fun u hu => succOf_of_not_mem _ u (by simpa using hu)
  have hσ2 : ∀ u, u ∈ tl → adjN I u (σ u) = true := fun u hu =>
    succOf_rel (R := fun a b => adjN I b a = true) _ u hc (by simpa using hu)
  have hσ3 : ∀ u, u ∈ tl → σ u ∈ I.t.val :: tl := fun u hu => succOf_mem _ u (by simpa using hu)
  have hs : I.s.val = I.t.val ∨ I.s.val ∈ tl := by
    have := List.mem_of_getLast? hl
    simpa using this
  have hedge : ∀ u, u < I.n → u ≠ I.t.val → (u, σ u) ∈ Ev I := by
    intro u hu hut
    rw [mem_Ev]
    by_cases hmem : u ∈ tl
    · have ha := hσ2 u hmem
      refine ⟨hu, (adjN_lt ha).2, hut, succOf_ne_last _ u _ hnd (by simpa using hmem) hl,
        Or.inr ha⟩
    · rw [hσ1 u hmem]
      refine ⟨hu, hu, hut, ?_, Or.inl rfl⟩
      rintro rfl
      rcases hs with hs | hs
      · exact hut hs
      · exact hmem hs
  have hinj : Set.InjOn σ ((Finset.range I.n).erase I.t.val : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.coe_erase, Finset.coe_range, Set.mem_sdiff, Set.mem_Iio,
      Set.mem_singleton_iff] at hx hy
    by_cases hxm : x ∈ tl <;> by_cases hym : y ∈ tl
    · exact succOf_inj _ x y hnd (by simpa using hxm) (by simpa using hym) hxy
    · rw [hσ1 y hym] at hxy
      have := hσ3 x hxm
      rw [hxy, List.mem_cons] at this
      rcases this with h | h
      · exact absurd h hy.2
      · exact absurd h hym
    · rw [hσ1 x hxm] at hxy
      have := hσ3 y hym
      rw [← hxy, List.mem_cons] at this
      rcases this with h | h
      · exact absurd h hx.2
      · exact absurd h hxm
    · rwa [hσ1 x hxm, hσ1 y hym] at hxy
  refine ⟨((Finset.range I.n).erase I.t.val).image fun u => (u, σ u), ?_, ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
    simp only [Finset.mem_erase, Finset.mem_range] at hu
    exact hedge u hu.2 hu.1
  · intro p hp p' hp' he
    simp only [Finset.coe_image, Set.mem_image] at hp hp'
    obtain ⟨u, -, rfl⟩ := hp
    obtain ⟨u', -, rfl⟩ := hp'
    simp only at he
    rw [he]
  · intro p hp p' hp' he
    simp only [Finset.coe_image, Set.mem_image] at hp hp'
    obtain ⟨u, hu, rfl⟩ := hp
    obtain ⟨u', hu', rfl⟩ := hp'
    simp only at he
    rw [hinj hu hu' he]
  · rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
      Finset.card_erase_of_mem (Finset.mem_range.mpr I.t.isLt), Finset.card_range]

theorem matching_iff :
    (∃ M ⊆ Ev I, IsMatching M ∧ M.card = I.n - 1) ↔ I ∈ STCON := by
  rw [mem_STCON_iff]
  exact ⟨fun ⟨_, hM, hmat, hcard⟩ => reach_of_matching hM hmat hcard, matching_of_reach⟩

end Lem72
