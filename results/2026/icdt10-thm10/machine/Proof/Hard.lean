import Proof.Basic
import Proof.Raw
import CslibFrontier.Computability.Complexity.Problems.Coloring
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# NP-hardness of Schedulability (Proposition 12 of the paper)

The paper reduces 2-Orientability, which by the Gallai–Roy–Vitaver theorem is 3-colorability,
to Schedulability. We reduce `ThreeColoring` directly, with the paper's construction: for a graph
with (proper) edges `e₀, …, e_{m-1}`, every vertex `v` gets a transaction of `3m` writes

  `W[χ₀] ⋯ W[χ_{m-1}] W[γ₀] ⋯ W[γ_{m-1}] W[ζ₀] ⋯ W[ζ_{m-1}]`

where `χᵢ, γᵢ, ζᵢ` are the objects `xᵢ, yᵢ, zᵢ` of edge `eᵢ` if `v ∈ eᵢ`, and fresh objects
otherwise. Here the object at position `p` is `p` itself when it is shared, and
`3m + t·3m + p` (with `t` the index of the transaction) when it is fresh.

**Bound.** The paper uses the bound `3m + 3` (Lemma 13). This bound is off by one: a path with
three edges `u₀ → u₁ → u₂ → u₃` in the orientation gives a path in the precedence graph with
exactly `3m + 3` nodes, so e.g. `K₄` (not 3-colorable) would be mapped to a yes-instance. The
right bound is `3m + 2`, which we use:

* a 3-coloring `c` gives the schedule `s(T_v[p]) = p + c(v)` of span at most `3m + 2`, conflict
  serializable along the order of the colors;
* conversely, from a schedule `s` of span at most `3m + 2`, with `f(v, p) = s(T_v[p]) - p`
  (nondecreasing in `p`), the color of `v` is `2` if `f(v, 2m-1) ≥ 2`, else `1` if
  `f(v, m-1) ≥ 1`, else `0`. Two adjacent vertices with edge `eᵢ` conflict at positions `i`,
  `m+i` and `2m+i`, so their values of `f` differ there, which separates their colors (the
  color `2` on both sides would force `f = 3` at the end of a transaction, i.e. span `3m + 3`).
  This argument is the content of Lemma 13 combined with the Gallai–Roy–Vitaver direction
  "orientation with paths of at most two edges ⇒ 3-coloring" (color by the longest path
  ending in the vertex), and does not need Proposition 8.
-/

namespace Proof

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity Problem

/-! ### The construction -/

/-- The proper edges of the graph: no loops, both ends declared. -/
def properEdges (G : Graph) : List (ℕ × ℕ) :=
  G.edges.filter fun e =>
    !(decide (e.1 = e.2)) && decide (e.1 ∈ G.vertices) && decide (e.2 ∈ G.vertices)

/-- `w` is an end of the edge `e`. -/
def inE (e : ℕ × ℕ) (w : ℕ) : Bool := decide (e.1 = w) || decide (e.2 = w)

/-- The object at position `p` of the transaction of vertex `w`, of index `t`. -/
def objOf (E : List (ℕ × ℕ)) (w t p : ℕ) : ℕ :=
  if inE (E.getD (p % E.length) (0, 0)) w then p else 3 * E.length + t * (3 * E.length) + p

/-- The (raw) transaction of the vertex `wt.1` of index `wt.2`. -/
def rawTxn (E : List (ℕ × ℕ)) (wt : ℕ × ℕ) : List RawOp :=
  (List.range (3 * E.length)).map fun p => (true, objOf E wt.1 wt.2 p)

/-- The reduction, on raw instances. -/
def rawRed (G : Graph) : RawInst :=
  (G.distinctVertices.zipIdx.map (rawTxn (properEdges G)), 3 * (properEdges G).length + 2)

/-- The reduction. -/
def red (G : Graph) : Instance := fromRaw (rawRed G)

/-! ### Polynomial time -/

theorem properEdges_polyTime :
    ComputableInPolyTime properEdges encGraph (encList (encPair encNat encNat)) := by
  unfold properEdges
  fun_prop

theorem objOf_polyTime : ComputableInPolyTime
    (fun x : (List (ℕ × ℕ) × ℕ × ℕ) × ℕ => objOf x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair (encPair (encList (encPair encNat encNat)) (encPair encNat encUnary)) encUnary)
    encNat := by
  unfold objOf inE
  fun_prop

attribute [local fun_prop] objOf_polyTime properEdges_polyTime

theorem rawTxn_polyTime : ComputableInPolyTime (fun x : List (ℕ × ℕ) × ℕ × ℕ => rawTxn x.1 x.2)
    (encPair (encList (encPair encNat encNat)) (encPair encNat encUnary)) (encList encRawOp) := by
  unfold rawTxn
  have : ComputableInPolyTime
      (fun x : (List (ℕ × ℕ) × ℕ × ℕ) × ℕ => (true, objOf x.1.1 x.1.2.1 x.1.2.2 x.2))
      (encPair (encPair (encList (encPair encNat encNat)) (encPair encNat encUnary)) encUnary)
      encRawOp := by
    fun_prop
  exact mapWithInput (by fun_prop) this

attribute [local fun_prop] rawTxn_polyTime

theorem rawRed_polyTime : ComputableInPolyTime rawRed encGraph encRaw := by
  unfold rawRed
  have h1 : ComputableInPolyTime
      (fun G : Graph => G.distinctVertices.zipIdx.map (rawTxn (properEdges G)))
      encGraph (encList (encList encRawOp)) :=
    mapWithInput (by fun_prop)
      (rawTxn_polyTime.comp (g := fun x : Graph × (ℕ × ℕ) => (properEdges x.1, x.2))
        (by fun_prop))
  fun_prop

theorem red_polyTime : ComputableInPolyTime red encGraph Spec.enc :=
  fromRaw_polyTime.comp rawRed_polyTime

/-! ### Shape of the constructed instance -/

section Shape

variable (G : Graph)

local notation "E" => properEdges G
local notation "V" => G.distinctVertices

theorem red_k : (red G).k = 3 * (properEdges G).length + 2 := rfl

theorem red_length : (red G).txns.length = G.distinctVertices.length := by
  simp [red, fromRaw, rawRed]

theorem red_getElem (t : ℕ) (ht : t < (red G).txns.length) :
    (red G).txns[t] = (List.range (3 * (properEdges G).length)).map
      (fun p => (⟨OpType.W, objOf (properEdges G) (G.distinctVertices.getD t 0) t p⟩ :
        Operation)) := by
  have ht' : t < G.distinctVertices.length := by rwa [red_length] at ht
  simp only [red, fromRaw, rawRed, List.getElem_map, List.getElem_zipIdx, Function.comp_apply,
    zero_add, rawTxn, List.map_map]
  apply List.map_congr_left
  intro p _
  simp [ofRawOp, Spec.bitType, List.getElem?_eq_getElem ht']

theorem isOp_red {t p : ℕ} :
    IsOp (red G).txns (t, p) ↔ t < G.distinctVertices.length ∧
      p < 3 * (properEdges G).length := by
  rw [isOp_iff]
  constructor
  · rintro ⟨ht, hp⟩
    rw [red_getElem G t ht] at hp
    rw [red_length] at ht
    simpa [ht] using hp
  · rintro ⟨ht, hp⟩
    have ht' : t < (red G).txns.length := by rwa [red_length]
    refine ⟨ht', ?_⟩
    rw [red_getElem G t ht']
    simpa using hp

theorem opAt_red {t p : ℕ} (h : IsOp (red G).txns (t, p)) :
    opAt (red G).txns (t, p) =
      some ⟨OpType.W, objOf (properEdges G) (G.distinctVertices.getD t 0) t p⟩ := by
  obtain ⟨ht, hp⟩ := isOp_iff.1 h
  rw [opAt_eq_some]
  refine ⟨ht, hp, ?_⟩
  simp only [red_getElem G t ht, List.getElem_map, List.getElem_range]

theorem mem_properEdges {e : ℕ × ℕ} :
    e ∈ properEdges G ↔ e ∈ G.edges ∧ e.1 ≠ e.2 ∧ e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices := by
  simp [properEdges, and_assoc]

theorem objOf_inj_pos {w t p p' : ℕ} (hp : p < 3 * (properEdges G).length)
    (hp' : p' < 3 * (properEdges G).length)
    (h : objOf (properEdges G) w t p = objOf (properEdges G) w t p') : p = p' := by
  unfold objOf at h
  split_ifs at h <;> omega

theorem red_wellFormed : WellFormed (red G).txns := by
  intro txn htxn
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem htxn
  rw [red_getElem G t ht]
  refine List.Nodup.map_on ?_ List.nodup_range
  intro p hp p' hp' h
  simp only [List.mem_range] at hp hp'
  simp only [Operation.mk.injEq, true_and] at h
  exact objOf_inj_pos G hp hp' h

/-- Two conflicting operations of the constructed instance are at the same position of the
transactions of two adjacent vertices. -/
theorem conflicting_red {t p t' p' : ℕ} (h : Conflicting (red G).txns (t, p) (t', p')) :
    p = p' ∧ t ≠ t' ∧ G.distinctVertices.getD t 0 ∈ G.vertices ∧
      G.distinctVertices.getD t' 0 ∈ G.vertices ∧
      G.toSimpleGraph.Adj (G.distinctVertices.getD t 0) (G.distinctVertices.getD t' 0) := by
  have hop := h.isOp_left
  have hop' := h.isOp_right
  obtain ⟨htt, o, o', ho, ho', hobj, -⟩ := h
  simp only at htt
  rw [opAt_red G hop] at ho
  rw [opAt_red G hop'] at ho'
  cases ho; cases ho'
  simp only at hobj
  obtain ⟨ht, hp⟩ := (isOp_red G).1 hop
  obtain ⟨ht', hp'⟩ := (isOp_red G).1 hop'
  have hV := G.nodup_distinctVertices
  have hmemt : G.distinctVertices.getD t 0 ∈ G.vertices := by
    rw [List.getD_eq_getElem _ _ ht, ← Graph.mem_distinctVertices]; exact List.getElem_mem ht
  have hmemt' : G.distinctVertices.getD t' 0 ∈ G.vertices := by
    rw [List.getD_eq_getElem _ _ ht', ← Graph.mem_distinctVertices]; exact List.getElem_mem ht'
  have hne : G.distinctVertices.getD t 0 ≠ G.distinctVertices.getD t' 0 := by
    rw [List.getD_eq_getElem _ _ ht, List.getD_eq_getElem _ _ ht']
    intro heq
    exact htt ((List.Nodup.getElem_inj_iff hV).1 heq)
  unfold objOf at hobj
  set m := (properEdges G).length
  split_ifs at hobj with h1 h2 h2
  · subst hobj
    refine ⟨rfl, htt, hmemt, hmemt', ?_⟩
    have hm : 0 < m := by omega
    have hidx : p % m < m := Nat.mod_lt _ hm
    set e := (properEdges G).getD (p % m) (0, 0)
    have he : e ∈ properEdges G := by
      simp only [e, List.getD_eq_getElem _ _ hidx]; exact List.getElem_mem hidx
    obtain ⟨heE, hne', -, -⟩ := (mem_properEdges G).1 he
    rw [Cslib.Complexity.Graph.toSimpleGraph_adj]
    refine ⟨hne, ?_⟩
    simp only [inE, Bool.or_eq_true, decide_eq_true_eq] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.symm.trans h2) hne
    · left; rw [← h1, ← h2]; exact heE
    · right; rw [← h1, ← h2]; exact heE
    · exact absurd (h1.symm.trans h2) hne
  · omega
  · omega
  · exfalso
    have := lex_eq (N := 3 * m) (x := t) (y := t') hp hp' (by omega)
    exact htt this.1

/-- Adjacent declared vertices give conflicting operations at positions `i`, `m + i` and
`2m + i`, for the index `i` of an edge joining them. -/
theorem conflicting_of_adj {u v : ℕ} (hu : u ∈ G.vertices) (hv : v ∈ G.vertices)
    (huv : G.toSimpleGraph.Adj u v) :
    ∃ i < (properEdges G).length, G.distinctVertices.idxOf u < G.distinctVertices.length ∧
      G.distinctVertices.idxOf v < G.distinctVertices.length ∧
      ∀ b < 3, Conflicting (red G).txns (G.distinctVertices.idxOf u, b * (properEdges G).length + i)
        (G.distinctVertices.idxOf v, b * (properEdges G).length + i) := by
  rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at huv
  obtain ⟨hne, hedge⟩ := huv
  -- the edge joining them
  obtain ⟨e, he, hue, hve⟩ : ∃ e ∈ properEdges G, inE e u = true ∧ inE e v = true := by
    rcases hedge with h | h
    · exact ⟨(u, v), (mem_properEdges G).2 ⟨h, hne, hu, hv⟩, by simp [inE], by simp [inE]⟩
    · exact ⟨(v, u), (mem_properEdges G).2 ⟨h, Ne.symm hne, hv, hu⟩, by simp [inE],
        by simp [inE]⟩
  set m := (properEdges G).length
  set i := (properEdges G).idxOf e
  have hi : i < m := List.idxOf_lt_length_of_mem he
  have hei : (properEdges G).getD i (0, 0) = e := by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_idxOf hi
  have hu' : u ∈ G.distinctVertices := Graph.mem_distinctVertices.2 hu
  have hv' : v ∈ G.distinctVertices := Graph.mem_distinctVertices.2 hv
  have htu : G.distinctVertices.idxOf u < G.distinctVertices.length :=
    List.idxOf_lt_length_of_mem hu'
  have htv : G.distinctVertices.idxOf v < G.distinctVertices.length :=
    List.idxOf_lt_length_of_mem hv'
  have hgu : G.distinctVertices.getD (G.distinctVertices.idxOf u) 0 = u := by
    rw [List.getD_eq_getElem _ _ htu]; exact List.getElem_idxOf htu
  have hgv : G.distinctVertices.getD (G.distinctVertices.idxOf v) 0 = v := by
    rw [List.getD_eq_getElem _ _ htv]; exact List.getElem_idxOf htv
  refine ⟨i, hi, htu, htv, fun b hb => ?_⟩
  have hP : b * m + i < 3 * m := by
    have : b * m + m ≤ 3 * m := by
      have := Nat.mul_le_mul_right m (show b + 1 ≤ 3 by omega)
      rw [Nat.add_mul, one_mul] at this; exact this
    omega
  have hmod : (b * m + i) % m = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  have hobj : ∀ w, inE e w = true → ∀ t, objOf (properEdges G) w t (b * m + i) = b * m + i := by
    intro w hw t
    unfold objOf
    rw [hmod, hei]; simp [hw]
  have hopu : IsOp (red G).txns (G.distinctVertices.idxOf u, b * m + i) :=
    (isOp_red G).2 ⟨htu, hP⟩
  have hopv : IsOp (red G).txns (G.distinctVertices.idxOf v, b * m + i) :=
    (isOp_red G).2 ⟨htv, hP⟩
  refine ⟨?_, _, _, opAt_red G hopu, opAt_red G hopv, ?_, Or.inl rfl⟩
  · intro h
    simp only at h
    exact hne (by rw [← hgu, ← hgv, h])
  · simp only
    rw [hgu, hgv, hobj u hue, hobj v hve]

end Shape

/-! ### Correctness -/

/-- A 3-coloring gives a schedule of span `3m + 2`. -/
theorem isYes_red_of_coloring (G : Graph) (c : ℕ → ℕ) (hc : ∀ v ∈ G.vertices, c v < 3)
    (hadj : ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → c u ≠ c v) :
    IsYes (red G) := by
  let col : ℕ → ℕ := fun t => c (G.distinctVertices.getD t 0)
  let s : Schedule := fun q => q.2 + col q.1
  have h2 : ∀ p q, Conflicting (red G).txns p q → s p ≠ s q := by
    rintro ⟨t, p⟩ ⟨t', p'⟩ h
    obtain ⟨rfl, -, hm, hm', hadj'⟩ := conflicting_red G h
    have := hadj _ hm _ hm' hadj'
    simp only [s, col]
    omega
  refine ⟨red_wellFormed G, s, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨t, p⟩ ⟨t', p'⟩ - - h1 h2
    simp only at h1 h2
    subst h1
    simp only [s]
    omega
  · intro p q h
    have := h2 p q h
    omega
  · refine serializable_of_rank col h2 ?_
    rintro ⟨t, p⟩ ⟨t', p'⟩ h
    obtain ⟨rfl, -⟩ := conflicting_red G h
    simp only [s]
    omega
  · rw [span_le_iff, red_k]
    rintro ⟨t, p⟩ hop
    obtain ⟨ht, hp⟩ := (isOp_red G).1 hop
    have hmem : G.distinctVertices.getD t 0 ∈ G.vertices := by
      rw [List.getD_eq_getElem _ _ ht, ← Graph.mem_distinctVertices]; exact List.getElem_mem ht
    have := hc _ hmem
    simp only [s, col]
    omega

/-- The color of a transaction, read from a schedule: `2` if `s(T_t[2m-1]) - (2m-1) ≥ 2`, else
`1` if `s(T_t[m-1]) - (m-1) ≥ 1`, else `0`. -/
def colorOfSchedule (m : ℕ) (s : Schedule) (t : ℕ) : ℕ :=
  if 2 ≤ s (t, 2 * m - 1) - (2 * m - 1) then 2 else if 1 ≤ s (t, m - 1) - (m - 1) then 1 else 0

/-- A schedule of span at most `3m + 2` gives a 3-coloring. -/
theorem coloring_of_isYes_red (G : Graph) (h : IsYes (red G)) :
    ∃ c : ℕ → ℕ, (∀ v ∈ G.vertices, c v < 3) ∧
      ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → c u ≠ c v := by
  obtain ⟨-, s, hs, -, hspan⟩ := h
  rw [span_le_iff, red_k] at hspan
  refine ⟨fun v => colorOfSchedule (properEdges G).length s (G.distinctVertices.idxOf v),
    fun v _ => ?_, fun u hu v hv huv => ?_⟩
  · show colorOfSchedule _ _ _ < 3
    unfold colorOfSchedule; split_ifs <;> omega
  obtain ⟨i, hi, htu, htv, hconf⟩ := conflicting_of_adj G hu hv huv
  show colorOfSchedule _ s _ ≠ colorOfSchedule _ s _
  set m := (properEdges G).length
  set tu := G.distinctVertices.idxOf u
  set tv := G.distinctVertices.idxOf v
  have hop : ∀ t < G.distinctVertices.length, ∀ p < 3 * m, IsOp (red G).txns (t, p) :=
    fun t ht p hp => (isOp_red G).2 ⟨ht, hp⟩
  have hmono : ∀ t < G.distinctVertices.length, ∀ p p', p ≤ p' → p' < 3 * m →
      s (t, p) + (p' - p) ≤ s (t, p') :=
    fun t ht p p' hpp hp' => hs.le_of_le (hop t ht p' hp') hpp
  have hne : ∀ b < 3, s (tu, b * m + i) ≠ s (tv, b * m + i) := by
    intro b hb heq
    rcases hs.2 _ _ (hconf b hb) with h | h <;> omega
  have hne0 := hne 0 (by omega)
  have hne1 := hne 1 (by omega)
  have hne2 := hne 2 (by omega)
  simp only [zero_mul, zero_add, one_mul] at hne0 hne1 hne2
  have key : ∀ t < G.distinctVertices.length,
      i ≤ s (t, i) ∧ s (t, i) + (m - 1 - i) ≤ s (t, m - 1) ∧
      s (t, m - 1) + (i + 1) ≤ s (t, m + i) ∧ s (t, m + i) + (m - 1 - i) ≤ s (t, 2 * m - 1) ∧
      s (t, 2 * m - 1) + (i + 1) ≤ s (t, 2 * m + i) ∧
      s (t, 2 * m + i) + (m - 1 - i) ≤ s (t, 3 * m - 1) ∧ s (t, 3 * m - 1) + 1 ≤ 3 * m + 2 := by
    intro t ht
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := hmono t ht 0 i (by omega) (by omega); omega
    · have := hmono t ht i (m - 1) (by omega) (by omega); omega
    · have := hmono t ht (m - 1) (m + i) (by omega) (by omega); omega
    · have := hmono t ht (m + i) (2 * m - 1) (by omega) (by omega); omega
    · have := hmono t ht (2 * m - 1) (2 * m + i) (by omega) (by omega); omega
    · have := hmono t ht (2 * m + i) (3 * m - 1) (by omega) (by omega); omega
    · exact hspan _ (hop t ht _ (by omega))
  have ku := key tu htu
  have kv := key tv htv
  unfold colorOfSchedule
  split_ifs <;> omega

theorem red_correct (G : Graph) : G ∈ ThreeColoring ↔ IsYes (red G) := by
  rw [mem_KColoring_iff]
  constructor
  · rintro ⟨c, hc, hadj⟩
    exact isYes_red_of_coloring G c hc hadj
  · exact coloring_of_isYes_red G

theorem polyTimeReducible_ThreeColoring_Schedulability :
    PolyTimeReducible encGraph Spec.enc ThreeColoring {I | IsYes I} :=
  ⟨red, red_polyTime, red_correct⟩

theorem schedulability_npHard : NPHard Spec.enc {I | IsYes I} :=
  ThreeColoring_npHard.trans polyTimeReducible_ThreeColoring_Schedulability

end Proof
