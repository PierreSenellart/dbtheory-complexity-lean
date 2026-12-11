import Proof.Arith
import Proof.Match
import Proof.HardCost

/-!
# Preorder serialisations of trees

* `ser_eq_subtrees`: the tokens of a tree are the (label, arity) pairs of its subtrees;
* `validA_iff`: the arity check accepts exactly the serialisations of trees;
* `decompose`: a serialisation of a tree inside the serialisation of a tree is the serialisation of
  the subtree at some node, and replacing it amounts to replacing that subtree;
* `subtree_split`: conversely, the subtree at a node is a contiguous segment.
-/

namespace Proof

open Problem Spec

variable {α : Type}

/-! ## Tokens and subtrees -/

mutual
theorem ser_eq_subtrees : ∀ t : OTree α,
    ser t = t.subtrees.map fun s => (s.label, s.children.length)
  | .node a cs => by
    rw [ser_node, OTreeLemmas.subtrees_node, List.map_cons, serF_eq_flatMap_subtrees cs]
    rfl

theorem serF_eq_flatMap_subtrees : ∀ cs : List (OTree α),
    cs.flatMap ser = (cs.flatMap OTree.subtrees).map fun s => (s.label, s.children.length)
  | [] => rfl
  | c :: cs => by
    rw [List.flatMap_cons, List.flatMap_cons, List.map_append, ser_eq_subtrees c,
      serF_eq_flatMap_subtrees cs]
end

mutual
theorem labels_eq_subtrees : ∀ t : OTree α, t.labels = t.subtrees.map OTree.label
  | .node a cs => by
    rw [OTreeLemmas.labels_node, OTreeLemmas.subtrees_node, List.map_cons,
      labelsF_eq_subtrees cs]
    rfl

theorem labelsF_eq_subtrees : ∀ cs : List (OTree α),
    cs.flatMap OTree.labels = (cs.flatMap OTree.subtrees).map OTree.label
  | [] => rfl
  | c :: cs => by
    rw [List.flatMap_cons, List.flatMap_cons, List.map_append, labels_eq_subtrees c,
      labelsF_eq_subtrees cs]
end

theorem labels_eq_ser (t : OTree α) : t.labels = (ser t).map Prod.fst := by
  rw [labels_eq_subtrees, ser_eq_subtrees, List.map_map]
  rfl

theorem ser_ne_nil (t : OTree α) : ser t ≠ [] := by
  cases t with
  | node a cs => simp [ser]

theorem serF_eq_nil_iff (ts : List (OTree α)) : serF ts = [] ↔ ts = [] := by
  cases ts with
  | nil => simp [serF]
  | cons t ts => simp [serF, ser_ne_nil]

/-! ## Validity -/

theorem foldl_vstep_false (ks : List ℕ) (m : ℕ) : (ks.foldl vstep (m, false)).2 = false := by
  induction ks generalizing m with
  | nil => rfl
  | cons k ks ih => exact ih _

theorem foldl_vstep_iff : ∀ (L : List (α × ℕ)) (n : ℕ),
    ((L.map Prod.snd).foldl vstep (n, true)).2 = true ∧
      ((L.map Prod.snd).foldl vstep (n, true)).1 = 0 ↔
    ∃ ts : List (OTree α), ts.length = n ∧ serF ts = L
  | [], n => by
    simp only [List.map_nil, List.foldl_nil, true_and]
    constructor
    · rintro rfl; exact ⟨[], rfl, rfl⟩
    · rintro ⟨ts, rfl, h⟩
      rw [serF_eq_nil_iff] at h
      simp [h]
  | (a, k) :: L, n => by
    simp only [List.map_cons, List.foldl_cons, vstep]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [lt_self_iff_false, decide_false, Bool.and_false, foldl_vstep_false,
        Bool.false_eq_true, false_and, false_iff, not_exists, not_and]
      intro ts hts
      rw [List.length_eq_zero_iff] at hts
      subst hts
      simp [serF]
    · simp only [hn, decide_true, Bool.and_true]
      rw [foldl_vstep_iff L (n - 1 + k)]
      constructor
      · rintro ⟨ts', hlen, hser⟩
        refine ⟨.node a (ts'.take k) :: ts'.drop k, by simp; omega, ?_⟩
        rw [serF_cons_node, List.length_take, min_eq_left (by omega), List.take_append_drop, hser]
      · rintro ⟨ts, hlen, hser⟩
        cases ts with
        | nil => simp at hlen; omega
        | cons t rest =>
          cases t with
          | node b cs =>
            rw [serF_cons_node, List.cons.injEq, Prod.mk.injEq] at hser
            obtain ⟨⟨rfl, rfl⟩, hser⟩ := hser
            exact ⟨cs ++ rest, by simp at hlen ⊢; omega, hser⟩

theorem validA_iff (L : List (α × ℕ)) : validA (L.map Prod.snd) = true ↔ ∃ t : OTree α, ser t = L := by
  unfold validA
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [foldl_vstep_iff L 1]
  constructor
  · rintro ⟨ts, hlen, hser⟩
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.1 hlen
    exact ⟨t, by rwa [serF_singleton] at hser⟩
  · rintro ⟨t, rfl⟩
    exact ⟨[t], rfl, serF_singleton t⟩

/-! ## Proper prefixes -/

/-- Sum of `arity - 1` over a token list. -/
def delta (L : List (α × ℕ)) : ℤ := (L.map fun p => (p.2 : ℤ) - 1).sum

theorem delta_append (L M : List (α × ℕ)) : delta (L ++ M) = delta L + delta M := by
  simp [delta]

theorem delta_cons (x : α × ℕ) (L : List (α × ℕ)) : delta (x :: L) = (x.2 : ℤ) - 1 + delta L := by
  simp [delta]

mutual
theorem delta_ser : ∀ t : OTree α, delta (ser t) = -1
  | .node a cs => by
    rw [ser, delta_cons, delta_serF cs]
    ring

theorem delta_serF : ∀ cs : List (OTree α), delta (serF cs) = -(cs.length : ℤ)
  | [] => rfl
  | c :: cs => by
    rw [serF, delta_append, delta_ser c, delta_serF cs]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    ring
end

mutual
theorem prefix_tree : ∀ (t : OTree α) (P R : List (α × ℕ)), P ++ R = ser t → R ≠ [] →
    0 ≤ delta P
  | .node a cs, P, R, h, hR => by
    cases P with
    | nil => simp [delta]
    | cons x P' =>
      rw [ser, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have := prefix_forest cs P' R h hR
      rw [delta_cons]
      simp only
      omega

theorem prefix_forest : ∀ (cs : List (OTree α)) (P R : List (α × ℕ)), P ++ R = serF cs →
    R ≠ [] → -(cs.length : ℤ) < delta P
  | [], P, R, h, hR => by
    simp only [serF, List.append_eq_nil_iff] at h
    exact absurd h.2 hR
  | c :: cs, P, R, h, hR => by
    rw [serF, List.append_eq_append_iff] at h
    rcases h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
    · by_cases ha : a' = []
      · subst ha
        rw [List.append_nil] at h1
        rw [List.nil_append] at h2
        subst h1
        rw [delta_ser]
        have : cs ≠ [] := by
          rintro rfl
          exact hR (by simpa [serF] using h2.symm)
        have := List.length_pos_of_ne_nil this
        simp only [List.length_cons]
        omega
      · have := prefix_tree c P a' h1.symm ha
        simp only [List.length_cons]
        omega
    · subst h1
      have := prefix_forest cs c' R h2.symm hR
      rw [delta_append, delta_ser]
      simp only [List.length_cons]
      omega
end

/-- A serialised tree starting inside the serialisation of a tree ends inside it. -/
theorem segment_within (c s : OTree α) (P Q R₀ : List (α × ℕ))
    (h : ser c ++ R₀ = P ++ ser s ++ Q) (hP : P.length < (ser c).length) :
    ∃ Q₁, ser c = P ++ ser s ++ Q₁ ∧ Q = Q₁ ++ R₀ := by
  rw [List.append_assoc, List.append_eq_append_iff] at h
  rcases h with ⟨a', h1, -⟩ | ⟨c', h1, h2⟩
  · rw [h1, List.length_append] at hP; omega
  · rw [List.append_eq_append_iff] at h2
    rcases h2 with ⟨a'', h3, h4⟩ | ⟨c'', h3, h4⟩
    · exact ⟨a'', by rw [h1, h3, List.append_assoc], h4⟩
    · by_cases hc : c'' = []
      · subst hc
        rw [List.append_nil] at h3
        rw [List.nil_append] at h4
        exact ⟨[], by rw [h1, h3, List.append_nil], h4.symm⟩
      · exfalso
        have hc' : c' ≠ [] := by
          rintro rfl
          rw [List.append_nil] at h1
          rw [h1] at hP; omega
        have d1 := prefix_tree s c' c'' h3.symm hc
        have d2 := prefix_tree c P c' h1.symm hc'
        have d3 := delta_ser c
        rw [h1, delta_append] at d3
        omega

/-! ## Subtrees and replacement -/

theorem mapIdx_id {β : Type} : ∀ cs : List β, cs.mapIdx (fun _ d => d) = cs
  | [] => rfl
  | c :: cs => by rw [List.mapIdx_cons, mapIdx_id cs]

theorem mapIdx_cons_zero {β : Type} (g : β → β) (c : β) (cs : List β) :
    (c :: cs).mapIdx (fun j d => if j = 0 then g d else d) = g c :: cs := by
  rw [List.mapIdx_cons]
  simp only [Nat.add_one_ne_zero, ite_false, ite_true]
  rw [mapIdx_id]

theorem mapIdx_cons_succ {β : Type} (g : β → β) (c : β) (cs : List β) (i : ℕ) :
    (c :: cs).mapIdx (fun j d => if j = i + 1 then g d else d) =
      c :: cs.mapIdx (fun j d => if j = i then g d else d) := by
  rw [List.mapIdx_cons]
  simp

theorem subtreeAt_replaceAt (s' : OTree α) : ∀ (v : List ℕ) (t s : OTree α),
    t.subtreeAt v = some s → (t.replaceAt v s').subtreeAt v = some s'
  | [], t, s, _ => by cases t <;> rfl
  | i :: p, .node a cs, s, h => by
    simp only [OTree.subtreeAt] at h
    split at h
    · rename_i c hc
      simp only [OTree.replaceAt, OTree.subtreeAt, List.getElem?_mapIdx, hc, Option.map_some]
      exact subtreeAt_replaceAt s' p c s h
    · exact absurd h (by simp)

theorem split_at {β : Type} : ∀ (cs : List β) (i : ℕ) (c : β), cs[i]? = some c →
    ∃ A B, cs = A ++ c :: B ∧ A.length = i ∧
      ∀ g : β → β, cs.mapIdx (fun j d => if j = i then g d else d) = A ++ g c :: B
  | [], _, _, h => by simp at h
  | d :: cs, 0, c, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨[], cs, rfl, rfl, fun g => mapIdx_cons_zero g d cs⟩
  | d :: cs, i + 1, c, h => by
    simp only [List.getElem?_cons_succ] at h
    obtain ⟨A, B, h1, h2, h3⟩ := split_at cs i c h
    exact ⟨d :: A, B, by rw [h1]; rfl, by simp [h2], fun g => by
      rw [mapIdx_cons_succ, h3]; rfl⟩

theorem serF_append_cons (A B : List (OTree α)) (c : OTree α) :
    serF (A ++ c :: B) = serF A ++ ser c ++ serF B := by
  rw [serF_append, serF, List.append_assoc]

theorem subtree_split : ∀ (v : List ℕ) (t s : OTree α), t.subtreeAt v = some s →
    ∃ P Q, ser t = P ++ ser s ++ Q ∧ (P = [] ↔ v = []) ∧
      ∀ s', ser (t.replaceAt v s') = P ++ ser s' ++ Q
  | [], t, s, h => by
    simp only [OTree.subtreeAt, Option.some.injEq] at h
    subst h
    exact ⟨[], [], by simp, by simp, fun s' => by cases t <;> simp [OTree.replaceAt]⟩
  | i :: p, .node a cs, s, h => by
    simp only [OTree.subtreeAt] at h
    split at h
    · rename_i c hc
      obtain ⟨P₀, Q₀, h1, -, h3⟩ := subtree_split p c s h
      obtain ⟨A, B, hAB, -, hg⟩ := split_at cs i c hc
      refine ⟨(a, cs.length) :: serF A ++ P₀, Q₀ ++ serF B, ?_, by simp, fun s' => ?_⟩
      · rw [ser, hAB, serF_append_cons, h1]
        simp [List.length_append]
      · simp only [OTree.replaceAt]
        rw [hg, ser, serF_append_cons, h3, hAB]
        simp
    · exact absurd h (by simp)

mutual
theorem decompose {β : Type} : ∀ (t : OTree β) (P Q : List (β × ℕ)) (s : OTree β),
    ser t = P ++ ser s ++ Q →
    ∃ v, t.subtreeAt v = some s ∧ (v = [] ↔ P = []) ∧
      ∀ s', ser (t.replaceAt v s') = P ++ ser s' ++ Q
  | .node a cs, [], Q, s, h => by
    have := ser_append_inj (.node a cs) s [] Q (by simpa using h)
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨[], rfl, by simp, fun s' => by simp [OTree.replaceAt]⟩
  | .node a cs, x :: P', Q, s, h => by
    rw [ser, List.cons_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨i, c, v', hc, hsub, hrep⟩ := decomposeF cs P' Q s (by rw [h, List.append_assoc])
    refine ⟨i :: v', by simp [OTree.subtreeAt, hc, hsub], by simp, fun s' => ?_⟩
    simp only [OTree.replaceAt]
    rw [ser, List.length_mapIdx, hrep s']
    simp

theorem decomposeF {β : Type} : ∀ (cs : List (OTree β)) (P Q : List (β × ℕ)) (s : OTree β),
    serF cs = P ++ ser s ++ Q →
    ∃ i c v, cs[i]? = some c ∧ c.subtreeAt v = some s ∧
      ∀ s', serF (cs.mapIdx (fun j d => if j = i then d.replaceAt v s' else d)) =
        P ++ ser s' ++ Q
  | [], P, Q, s, h => by
    simp only [serF] at h
    have := congrArg List.length h
    simp only [List.length_nil, List.length_append] at this
    have := List.length_pos_of_ne_nil (ser_ne_nil s)
    omega
  | c :: cs, P, Q, s, h => by
    rw [serF] at h
    by_cases hP : P.length < (ser c).length
    · obtain ⟨Q₁, h1, h2⟩ := segment_within c s P Q (serF cs) h hP
      obtain ⟨v, hv, -, hrep⟩ := decompose c P Q₁ s h1
      refine ⟨0, c, v, rfl, hv, fun s' => ?_⟩
      rw [mapIdx_cons_zero, serF, hrep s', h2]
      simp
    · have key : ∃ a', P = ser c ++ a' ∧ serF cs = a' ++ ser s ++ Q := by
        rw [List.append_assoc, List.append_eq_append_iff] at h
        rcases h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
        · exact ⟨a', h1, by rw [h2, List.append_assoc]⟩
        · have : c' = [] := by
            rw [h1, List.length_append] at hP
            exact List.eq_nil_of_length_eq_zero (by omega)
          subst this
          exact ⟨[], by simpa using h1.symm, by simpa using h2.symm⟩
      obtain ⟨a', rfl, h2⟩ := key
      obtain ⟨i, c', v, hc, hv, hrep⟩ := decomposeF cs a' Q s h2
      refine ⟨i + 1, c', v, by simpa using hc, hv, fun s' => ?_⟩
      rw [mapIdx_cons_succ, serF, hrep s']
      simp
end

end Proof
