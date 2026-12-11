import Mathlib

/-!
# Trees from balanced edge multisets

A combinatorial characterization of the edge multisets of finite derivation trees (the analogue of
the Euler-path characterization used in Lemma 5.1 of the paper): a multiset `M` of edges (each
edge has a head node and a list of child nodes) is the edge multiset of a forest whose roots form
the multiset `ρ` iff `M` is balanced (`M.map head = ρ + M.bind kids`) and every head of an edge of
`M` is reachable from `ρ`.
-/

namespace Proof.Forest

variable {α ε : Type}

/-- Finite trees whose nodes are labeled by edges. -/
inductive GTree (ε : Type)
  | node : ε → List (GTree ε) → GTree ε

namespace GTree

def edge : GTree ε → ε
  | .node e _ => e

mutual
def edges : GTree ε → Multiset ε
  | .node e cs => e ::ₘ edgesList cs
def edgesList : List (GTree ε) → Multiset ε
  | [] => 0
  | c :: cs => edges c + edgesList cs
end

@[simp] theorem edge_node (e : ε) (cs : List (GTree ε)) : (GTree.node e cs).edge = e := rfl

@[simp] theorem edges_node (e : ε) (cs : List (GTree ε)) :
    (GTree.node e cs).edges = e ::ₘ edgesList cs := by
  simp [edges]

@[simp] theorem edgesList_nil : edgesList ([] : List (GTree ε)) = 0 := by
  simp [edgesList]

@[simp] theorem edgesList_cons (c : GTree ε) (cs : List (GTree ε)) :
    edgesList (c :: cs) = c.edges + edgesList cs := by
  simp [edgesList]

theorem edgesList_eq_sum (F : List (GTree ε)) : edgesList F = (F.map edges).sum := by
  induction F with
  | nil => simp
  | cons c cs ih => simp [ih]

theorem edgesList_append (F G : List (GTree ε)) : edgesList (F ++ G) = edgesList F + edgesList G := by
  simp [edgesList_eq_sum]

theorem edgesList_perm {F G : List (GTree ε)} (h : F.Perm G) : edgesList F = edgesList G := by
  rw [edgesList_eq_sum, edgesList_eq_sum]
  exact (h.map _).sum_eq

/-- Well-formed trees: the children of a node labeled `e` have heads `kids e`, in order. -/
inductive WF (head : ε → α) (kids : ε → List α) : GTree ε → Prop
  | node (e : ε) (cs : List (GTree ε)) :
      cs.map (fun c => head c.edge) = kids e → (∀ c ∈ cs, WF head kids c) → WF head kids (.node e cs)

end GTree

open GTree

variable (head : ε → α) (kids : ε → List α)

/-- Reachability of a node from the roots `ρ` along the edges of `M`. -/
inductive Reach (M : Multiset ε) (ρ : Multiset α) : α → Prop
  | base {a : α} : a ∈ ρ → Reach M ρ a
  | step {e : ε} {a : α} : e ∈ M → Reach M ρ (head e) → a ∈ kids e → Reach M ρ a

/-- Splitting a forest according to a splitting of its roots. -/
theorem split_forest (F : List (GTree ε)) (A B : Multiset α)
    (h : ((F.map fun c => head c.edge : List α) : Multiset α) = A + B) :
    ∃ F1 F2 : List (GTree ε), F.Perm (F1 ++ F2) ∧
      ((F1.map fun c => head c.edge : List α) : Multiset α) = A ∧
      ((F2.map fun c => head c.edge : List α) : Multiset α) = B := by
  classical
  induction F generalizing A B with
  | nil =>
    simp only [List.map_nil, Multiset.coe_nil] at h
    obtain ⟨rfl, rfl⟩ := (add_eq_zero.1 h.symm)
    exact ⟨[], [], by simp, by simp, by simp⟩
  | cons T F ih =>
    simp only [List.map_cons, ← Multiset.cons_coe] at h
    have hmem : head T.edge ∈ A + B := by rw [← h]; exact Multiset.mem_cons_self _ _
    rcases Multiset.mem_add.1 hmem with hA | hB
    · have h' : ((F.map fun c => head c.edge : List α) : Multiset α) =
          A.erase (head T.edge) + B := by
        rw [← Multiset.cons_erase hA, Multiset.cons_add] at h
        exact Multiset.cons_inj_right _ |>.1 h
      obtain ⟨F1, F2, hp, h1, h2⟩ := ih _ _ h'
      refine ⟨T :: F1, F2, hp.cons T, ?_, h2⟩
      simp only [List.map_cons, ← Multiset.cons_coe, h1]
      exact Multiset.cons_erase hA
    · have h' : ((F.map fun c => head c.edge : List α) : Multiset α) =
          A + B.erase (head T.edge) := by
        rw [← Multiset.cons_erase hB, Multiset.add_cons] at h
        exact Multiset.cons_inj_right _ |>.1 h
      obtain ⟨F1, F2, hp, h1, h2⟩ := ih _ _ h'
      refine ⟨F1, T :: F2, (hp.cons T).trans List.perm_middle.symm, h1, ?_⟩
      simp only [List.map_cons, ← Multiset.cons_coe, h2]
      exact Multiset.cons_erase hB

/-- Reordering a forest so that its roots follow a given list. -/
theorem arrange_forest (l : List α) (F : List (GTree ε))
    (h : ((F.map fun c => head c.edge : List α) : Multiset α) = l) :
    ∃ F' : List (GTree ε), F'.Perm F ∧ F'.map (fun c => head c.edge) = l := by
  classical
  induction l generalizing F with
  | nil =>
    simp only [Multiset.coe_nil, Multiset.coe_eq_zero, List.map_eq_nil_iff] at h
    exact ⟨[], by simp [h], rfl⟩
  | cons a l ih =>
    have ha : a ∈ F.map fun c => head c.edge := by
      rw [← Multiset.mem_coe, h]; simp
    obtain ⟨T, hT, rfl⟩ := List.mem_map.1 ha
    have hp := List.perm_cons_erase hT
    have h' : (((F.erase T).map fun c => head c.edge : List α) : Multiset α) = l := by
      have h2 := Multiset.coe_eq_coe.2 (hp.map fun c => head c.edge)
      rw [h] at h2
      simp only [List.map_cons, ← Multiset.cons_coe] at h2
      exact ((Multiset.cons_inj_right _).1 h2).symm
    obtain ⟨F', hF', hl⟩ := ih _ h'
    exact ⟨T :: F', ((hF'.cons T).trans hp.symm), by simp [hl]⟩

theorem count_le_count_map' {α β : Type} [DecidableEq α] [DecidableEq β] (M : Multiset α)
    (f : α → β) (a : α) : M.count a ≤ (M.map f).count (f a) := by
  rw [Multiset.count_map, Multiset.count_eq_card_filter_eq]
  exact Multiset.card_le_card (Multiset.monotone_filter_right _ (fun x h => by rw [h]))

section Choice

set_option linter.unusedSectionVars false
variable {head kids}
variable [DecidableEq ε] [DecidableEq α]

theorem reach_mono_of_reach_v {M : Multiset ε} {ρ : Multiset α} {e : ε} {v : α}
    (hv : v ∈ ρ) (hev : head e = v)
    (hR : Reach head kids (M.erase e) (ρ.erase v + ↑(kids e)) v) :
    ∀ a, Reach head kids M ρ a → Reach head kids (M.erase e) (ρ.erase v + ↑(kids e)) a := by
  intro a ha
  induction ha with
  | @base a h =>
    by_cases hav : a = v
    · subst hav; exact hR
    · exact .base (Multiset.mem_add.2 (Or.inl ((Multiset.mem_erase_of_ne hav).2 h)))
  | @step g a hg _ ha ih =>
    by_cases hge : g ∈ M.erase e
    · exact .step hge ih ha
    · have : g = e := by
        by_contra hne; exact hge ((Multiset.mem_erase_of_ne hne).2 hg)
      subst this
      exact .base (Multiset.mem_add.2 (Or.inr (Multiset.mem_coe.2 ha)))

theorem reach_of_unique {M : Multiset ε} {ρ : Multiset α} {e : ε} {v : α}
    (hev : head e = v) (huniq : ∀ g ∈ M, head g = v → g = e) :
    ∀ a, Reach head kids M ρ a → a = v ∨ Reach head kids (M.erase e) (ρ.erase v + ↑(kids e)) a := by
  intro a ha
  induction ha with
  | @base a h =>
    by_cases hav : a = v
    · exact Or.inl hav
    · exact Or.inr (.base (Multiset.mem_add.2 (Or.inl ((Multiset.mem_erase_of_ne hav).2 h))))
  | @step g a hg _ ha ih =>
    by_cases hgv : head g = v
    · have := huniq g hg hgv
      subst this
      exact Or.inr (.base (Multiset.mem_add.2 (Or.inr (Multiset.mem_coe.2 ha))))
    · rcases ih with h | h
      · exact absurd h hgv
      · have hne : g ≠ e := by rintro rfl; exact hgv hev
        exact Or.inr (.step ((Multiset.mem_erase_of_ne hne).2 hg) h ha)

/-- Reachability from a single node along edges whose head is not `v`. -/
inductive ReachAv (M : Multiset ε) (v : α) (s : α) : α → Prop
  | base : ReachAv M v s s
  | step {g : ε} {a : α} : g ∈ M → head g ≠ v → ReachAv M v s (head g) → a ∈ kids g →
      ReachAv M v s a

theorem reachAv_reach {M : Multiset ε} {ρ' : Multiset α} {e : ε} {v s : α} (hev : head e = v)
    (hs : s ∈ ρ') : ∀ a, ReachAv (head := head) (kids := kids) M v s a →
      Reach head kids (M.erase e) ρ' a := by
  intro a ha
  induction ha with
  | base => exact .base hs
  | @step g a hg hgv _ ha ih =>
    have hne : g ≠ e := by rintro rfl; exact hgv hev
    exact .step ((Multiset.mem_erase_of_ne hne).2 hg) ih ha

theorem reach_cases {M : Multiset ε} {ρ : Multiset α} {v : α} :
    ∀ a, Reach head kids M ρ a → a = v ∨
      (∃ s ∈ ρ.erase v, ReachAv (head := head) (kids := kids) M v s a) ∨
      (∃ e ∈ M, head e = v ∧ ∃ s ∈ kids e, ReachAv (head := head) (kids := kids) M v s a) := by
  intro a ha
  induction ha with
  | @base a h =>
    by_cases hav : a = v
    · exact Or.inl hav
    · exact Or.inr (Or.inl ⟨a, (Multiset.mem_erase_of_ne hav).2 h, .base⟩)
  | @step g a hg _ ha ih =>
    by_cases hgv : head g = v
    · exact Or.inr (Or.inr ⟨g, hg, hgv, a, ha, .base⟩)
    · rcases ih with h | ⟨s, hs, h⟩ | ⟨e, he, hev, s, hs, h⟩
      · exact absurd h hgv
      · exact Or.inr (Or.inl ⟨s, hs, .step hg hgv h ha⟩)
      · exact Or.inr (Or.inr ⟨e, he, hev, s, hs, .step hg hgv h ha⟩)

/-- The choice of the next edge to fire, keeping reachability. -/
theorem exists_good_edge {M : Multiset ε} {ρ : Multiset α}
    (hbal : M.map head = ρ + M.bind fun e => ↑(kids e))
    (hreach : ∀ e ∈ M, Reach head kids M ρ (head e)) {v : α} (hv : v ∈ ρ) {e₀ : ε}
    (he₀ : e₀ ∈ M) (he₀v : head e₀ = v) :
    ∃ e ∈ M, head e = v ∧ ∀ e' ∈ M.erase e,
      Reach head kids (M.erase e) (ρ.erase v + ↑(kids e)) (head e') := by
  -- the case where `v` stays reachable
  have hgood : ∀ e ∈ M, head e = v →
      Reach head kids (M.erase e) (ρ.erase v + ↑(kids e)) v →
      ∃ e ∈ M, head e = v ∧ ∀ e' ∈ M.erase e,
        Reach head kids (M.erase e) (ρ.erase v + ↑(kids e)) (head e') :=
    fun e he hev hR => ⟨e, he, hev, fun e' he' =>
      reach_mono_of_reach_v hv hev hR _ (hreach e' (Multiset.mem_of_mem_erase he'))⟩
  have hcount := congrArg (Multiset.count v) hbal
  rw [Multiset.count_add] at hcount
  by_cases h2 : 2 ≤ ρ.count v
  · refine hgood e₀ he₀ he₀v (.base (Multiset.mem_add.2 (Or.inl ?_)))
    rw [← Multiset.count_pos, Multiset.count_erase_self]
    omega
  have h1 : ρ.count v = 1 := by
    have := Multiset.count_pos.2 hv; omega
  by_cases hin : (M.bind fun e => ↑(kids e)).count v = 0
  · -- `v` has a single outgoing edge
    refine ⟨e₀, he₀, he₀v, fun e' he' => ?_⟩
    have hout : (M.map head).count v = 1 := by omega
    have huniq : ∀ g ∈ M, head g = v → g = e₀ := by
      intro g hg hgv
      by_contra hne
      have : 2 ≤ (M.map head).count v := by
        rw [← Multiset.cons_erase he₀, Multiset.map_cons, Multiset.count_cons]
        have : g ∈ M.erase e₀ := (Multiset.mem_erase_of_ne hne).2 hg
        have : v ∈ (M.erase e₀).map head := Multiset.mem_map.2 ⟨g, this, hgv⟩
        have := Multiset.count_pos.2 this
        simp [he₀v]; omega
      omega
    have hc : M.count e₀ = 1 := by
      have : M.count e₀ ≤ (M.map head).count v := by
        rw [← he₀v]; exact count_le_count_map' M head e₀
      have := Multiset.count_pos.2 he₀; omega
    rcases reach_of_unique he₀v huniq _ (hreach e' (Multiset.mem_of_mem_erase he')) with h | h
    · exfalso
      have := huniq e' (Multiset.mem_of_mem_erase he') h
      subst this
      rw [← Multiset.count_pos, Multiset.count_erase_self] at he'
      omega
    · exact h
  · -- `v` is a child of some edge
    obtain ⟨g, hg, hvg⟩ : ∃ g ∈ M, v ∈ kids g := by
      have := Multiset.count_pos.1 (Nat.pos_of_ne_zero hin)
      simpa using this
    by_cases hgv : head g = v
    · exact hgood g hg hgv (.base (Multiset.mem_add.2 (Or.inr (Multiset.mem_coe.2 hvg))))
    rcases reach_cases _ (hreach g hg) with h | ⟨s, hs, h⟩ | ⟨e, he, hev, s, hs, h⟩
    · exact absurd h hgv
    · exact hgood e₀ he₀ he₀v (reachAv_reach he₀v (Multiset.mem_add.2 (Or.inl hs)) _
        (.step hg hgv h hvg))
    · exact hgood e he hev (reachAv_reach hev (Multiset.mem_add.2 (Or.inr (Multiset.mem_coe.2 hs)))
        _ (.step hg hgv h hvg))

theorem exists_root_head {M : Multiset ε} {ρ : Multiset α}
    (hreach : ∀ e ∈ M, Reach head kids M ρ (head e)) {e : ε} (he : e ∈ M) :
    ∃ v ∈ ρ, ∃ e₀ ∈ M, head e₀ = v := by
  have key : ∀ a, Reach head kids M ρ a → (∃ g ∈ M, head g = a) →
      ∃ v ∈ ρ, ∃ e₀ ∈ M, head e₀ = v := by
    intro a ha
    induction ha with
    | base h => exact fun hg => ⟨_, h, hg⟩
    | @step g _ hg _ _ ih =>
      exact fun _ => ih ⟨g, hg, rfl⟩
  exact key _ (hreach e he) ⟨e, he, rfl⟩

/-- **Balanced, reachable edge multisets are the edge multisets of forests.** -/
theorem exists_forest : ∀ (n : ℕ) (M : Multiset ε) (ρ : Multiset α), M.card = n →
    M.map head = ρ + M.bind (fun e => ↑(kids e)) →
    (∀ e ∈ M, Reach head kids M ρ (head e)) →
    ∃ F : List (GTree ε), ((F.map fun c => head c.edge : List α) : Multiset α) = ρ ∧
      (∀ T ∈ F, WF head kids T) ∧ edgesList F = M := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M ρ hn hbal hreach
  rcases Multiset.empty_or_exists_mem M with rfl | ⟨e, he⟩
  · rw [Multiset.map_zero, Multiset.zero_bind, add_zero] at hbal
    subst hbal
    exact ⟨[], by simp, by simp, by simp⟩
  obtain ⟨v, hv, e₀, he₀, he₀v⟩ := exists_root_head hreach he
  obtain ⟨e, he, hev, hreach'⟩ := exists_good_edge hbal hreach hv he₀ he₀v
  set M' := M.erase e
  set ρ' := ρ.erase v + ↑(kids e)
  have hM : M = e ::ₘ M' := (Multiset.cons_erase he).symm
  have hρ : ρ = v ::ₘ ρ.erase v := (Multiset.cons_erase hv).symm
  have hbal' : M'.map head = ρ' + M'.bind (fun e => ↑(kids e)) := by
    rw [hM, Multiset.map_cons, Multiset.cons_bind, hρ, hev] at hbal
    rw [Multiset.cons_add] at hbal
    have := (Multiset.cons_inj_right v).1 hbal
    rw [this]
    simp only [ρ']
    abel
  have hcard : M'.card < n := by
    rw [← hn, hM, Multiset.card_cons]; omega
  obtain ⟨F', hroots, hwf, hedges⟩ := ih _ hcard M' ρ' rfl hbal' hreach'
  obtain ⟨F1, F2, hp, h1, h2⟩ := split_forest head F' _ _ hroots
  obtain ⟨F2', hp2, hl2⟩ := arrange_forest head (kids e) F2 h2
  refine ⟨GTree.node e F2' :: F1, ?_, ?_, ?_⟩
  · simp only [List.map_cons, edge_node, ← Multiset.cons_coe, h1, hev]
    exact hρ.symm
  · intro T hT
    rcases List.mem_cons.1 hT with rfl | hT
    · exact .node e F2' hl2 fun c hc =>
        hwf c (hp.symm.subset (List.mem_append_right _ (hp2.subset hc)))
    · exact hwf T (hp.symm.subset (List.mem_append_left _ hT))
  · rw [edgesList_cons, edges_node, edgesList_perm hp2, Multiset.cons_add, add_comm,
      ← edgesList_append, ← edgesList_perm hp, hedges]
    exact hM.symm

end Choice

section Order

variable {head kids}

/-- An ordering of edges in which each edge is attached to the root `r` or to an earlier edge. -/
def Ordered (r : α) (O : List ε) : Prop :=
  ∀ i (hi : i < O.length), head O[i] = r ∨ ∃ g ∈ O.take i, head O[i] ∈ kids g

theorem order_witness {L : List ε} {r : α} (O : List ε) :
    ∀ a, Reach head kids (L : Multiset ε) {r} a →
      (a = r ∨ ∃ g ∈ O, a ∈ kids g) ∨ ∃ e ∈ L, e ∉ O ∧ (head e = r ∨ ∃ g ∈ O, head e ∈ kids g) := by
  intro a ha
  induction ha with
  | @base a h => exact Or.inl (Or.inl (Multiset.mem_singleton.1 h))
  | @step g a hg _ ha ih =>
    rcases ih with h | h
    · by_cases hgO : g ∈ O
      · exact Or.inl (Or.inr ⟨g, hgO, ha⟩)
      · exact Or.inr ⟨g, Multiset.mem_coe.1 hg, hgO, h⟩
    · exact Or.inr h

theorem exists_ordered_aux {L : List ε} (hL : L.Nodup) {r : α}
    (hreach : ∀ e ∈ L, Reach head kids (L : Multiset ε) {r} (head e)) :
    ∀ n (O : List ε), L.length - O.length = n → O.Nodup → (∀ x ∈ O, x ∈ L) →
      Ordered (head := head) (kids := kids) r O →
      ∃ O' : List ε, O'.Perm L ∧ Ordered (head := head) (kids := kids) r O' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro O hn hO hOL hord
  by_cases hall : ∀ x ∈ L, x ∈ O
  · exact ⟨O, (List.perm_ext_iff_of_nodup hO hL).2 fun x => ⟨hOL x, hall x⟩, hord⟩
  push Not at hall
  obtain ⟨e, heL, heO⟩ := hall
  have hw : ∃ e ∈ L, e ∉ O ∧ (head e = r ∨ ∃ g ∈ O, head e ∈ kids g) := by
    rcases order_witness O _ (hreach e heL) with h | h
    · exact ⟨e, heL, heO, h⟩
    · exact h
  obtain ⟨e', he'L, he'O, he'⟩ := hw
  have hlen : O.length < L.length := by
    have : (e' :: O).length ≤ L.length :=
      (List.nodup_cons.2 ⟨he'O, hO⟩).length_le_of_subset fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact he'L
        · exact hOL x hx
    simp at this; omega
  refine ih (L.length - (O ++ [e']).length) (by simp; omega) (O ++ [e']) rfl ?_ ?_ ?_
  · refine List.nodup_append.2 ⟨hO, List.nodup_singleton _, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton.1 hy]
    rintro rfl
    exact he'O hx
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hOL x hx
    · rw [List.mem_singleton.1 hx]; exact he'L
  · intro i hi
    rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [List.getElem_append_left hi, List.take_append_of_le_length hi.le]
      exact hord i hi
    · rw [List.getElem_append_right le_rfl, List.take_left]
      simpa using he'

/-- **Ordering the edges.** If every edge of a duplicate-free list has its head reachable from
`r`, the edges can be listed so that each one is attached to `r` or to an earlier one. -/
theorem exists_ordered {L : List ε} (hL : L.Nodup) {r : α}
    (hreach : ∀ e ∈ L, Reach head kids (L : Multiset ε) {r} (head e)) :
    ∃ O : List ε, O.Perm L ∧ Ordered (head := head) (kids := kids) r O :=
  exists_ordered_aux hL hreach _ [] rfl List.nodup_nil (by simp) (by simp [Ordered])

end Order

section Necessity

variable {head kids}

theorem edgesList_bind (cs : List (GTree ε)) (f : ε → Multiset α) :
    (edgesList cs).bind f = (cs.map fun c => c.edges.bind f).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [ih, Multiset.add_bind]

theorem edgesList_map (cs : List (GTree ε)) (f : ε → α) :
    (edgesList cs).map f = (cs.map fun c => c.edges.map f).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [ih]

/-- The edges of a well-formed tree are balanced. -/
theorem wf_balance : ∀ T : GTree ε, WF head kids T →
    T.edges.map head = {head T.edge} + T.edges.bind (fun e => ↑(kids e)) := by
  intro T hT
  induction hT with
  | node x cs hcs hwfc ih =>
    rw [edges_node, Multiset.map_cons, Multiset.cons_bind, edgesList_map, edgesList_bind,
      edge_node]
    have : (cs.map fun c => c.edges.map head).sum =
        (cs.map fun c => ({head c.edge} + c.edges.bind (fun e => ↑(kids e)))).sum := by
      congr 1
      exact List.map_congr_left fun c hc => ih c hc
    rw [this]
    have h2 : (cs.map fun c => ({head c.edge} + c.edges.bind (fun e => ↑(kids e)))).sum =
        ((cs.map fun c => head c.edge : List α) : Multiset α) +
          (cs.map fun c => c.edges.bind (fun e => ↑(kids e))).sum := by
      clear this ih hcs hwfc
      induction cs with
      | nil => simp
      | cons c cs ih =>
        simp only [List.map_cons, List.sum_cons, ih, ← Multiset.cons_coe,
          ← Multiset.singleton_add]
        abel
    rw [h2, hcs, ← Multiset.singleton_add]

theorem reach_mono {M M' : Multiset ε} {ρ ρ' : Multiset α} (hM : ∀ e ∈ M, e ∈ M')
    (hρ : ∀ r ∈ ρ, Reach head kids M' ρ' r) :
    ∀ a, Reach head kids M ρ a → Reach head kids M' ρ' a := by
  intro a ha
  induction ha with
  | base h => exact hρ _ h
  | step he _ ha ih => exact .step (hM _ he) ih ha

theorem mem_edgesList' {l : List (GTree ε)} {c : GTree ε} (hc : c ∈ l) {x : ε}
    (hx : x ∈ c.edges) : x ∈ edgesList l := by
  induction l with
  | nil => simp at hc
  | cons d l ih =>
    rw [edgesList_cons, Multiset.mem_add]
    rcases List.mem_cons.1 hc with rfl | hc
    · exact Or.inl hx
    · exact Or.inr (ih hc)

theorem mem_edgesList_iff {l : List (GTree ε)} {x : ε} :
    x ∈ edgesList l ↔ ∃ c ∈ l, x ∈ c.edges := by
  induction l with
  | nil => simp
  | cons d l ih =>
    rw [edgesList_cons, Multiset.mem_add, ih]
    simp

/-- Every edge of a well-formed tree hangs from the root. -/
theorem wf_reach : ∀ T : GTree ε, WF head kids T →
    ∀ y ∈ T.edges, Reach head kids T.edges {head T.edge} (head y) := by
  intro T hT
  induction hT with
  | node x cs hcs _ ih =>
    intro y hy
    rw [edges_node, Multiset.mem_cons] at hy
    rcases hy with rfl | hy
    · exact .base (by simp)
    · obtain ⟨c, hc, hyc⟩ := mem_edgesList_iff.1 hy
      refine reach_mono (fun e he => ?_) (fun r hr => ?_) _ (ih c hc y hyc)
      · rw [edges_node]; exact Multiset.mem_cons_of_mem (mem_edgesList' hc he)
      · rw [Multiset.mem_singleton] at hr
        subst hr
        refine .step (e := x) (by simp) (.base (by simp)) ?_
        rw [← hcs]
        exact List.mem_map.2 ⟨c, hc, rfl⟩

end Necessity

end Proof.Forest
