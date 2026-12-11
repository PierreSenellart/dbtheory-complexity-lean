import Spec

/-!
# The CRPQ half of the proof: Claims E.1 and E.2

For a Boolean CRPQ of the shape
`x₀ —K→ y₀ ∧ x₀ —Σ*→ x ∧ ⋀ⱼ x —Lⱼ→ y ∧ y —Σ*→ y₀`
(Figueira, Morvan, Romero, proof of Theorem 6.2), being equivalent to a query
with at most one atom is exactly the containment `K ⊆ Σ* (⋂ⱼ Lⱼ) Σ*`, under the
side conditions of Proposition 6.1. Here the query is given abstractly: a
structure `B` of `Spec.L p` whose satisfaction is described by the hypothesis
`hsat`.
-/

open FirstOrder Language Structure

namespace Proof

variable {p : ℕ}

/-! ### Paths -/

section Paths

variable (G : Problem.GraphDB p)

@[simp] theorem pathLabel_nil (a b : Fin G.n) : G.PathLabel a [] b ↔ a = b := Iff.rfl

@[simp] theorem pathLabel_cons (a b : Fin G.n) (x : Fin p) (w : List (Fin p)) :
    G.PathLabel a (x :: w) b ↔ ∃ a', (a, x, a') ∈ G.edges ∧ G.PathLabel a' w b := Iff.rfl

theorem pathLabel_append (a b : Fin G.n) (w1 w2 : List (Fin p)) :
    G.PathLabel a (w1 ++ w2) b ↔ ∃ m, G.PathLabel a w1 m ∧ G.PathLabel m w2 b := by
  induction w1 generalizing a with
  | nil => simp
  | cons x w1 ih =>
    simp only [List.cons_append, pathLabel_cons, ih]
    constructor
    · rintro ⟨u', he, m, h1, h2⟩; exact ⟨m, ⟨u', he, h1⟩, h2⟩
    · rintro ⟨m, ⟨u', he, h1⟩, h2⟩; exact ⟨u', he, m, h1, h2⟩

end Paths

theorem eq_take_drop {α : Type} (l : List α) (i k : ℕ) :
    l = l.take i ++ (l.drop i).take k ++ l.drop (i + k) := by
  rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

/-- `u` has a factor in `S`. -/
def HasFactorIn {α : Type} (u : List α) (S : Set (List α)) : Prop :=
  ∃ a f b, u = a ++ f ++ b ∧ f ∈ S

theorem HasFactorIn.of_factor {α : Type} {u w : List α} {S : Set (List α)}
    (h : HasFactorIn w S) (hw : ∃ a b, u = a ++ w ++ b) : HasFactorIn u S := by
  obtain ⟨a, f, b, rfl, hf⟩ := h
  obtain ⟨a', b', rfl⟩ := hw
  exact ⟨a' ++ a, f, b ++ b', by simp, hf⟩

/-! ### Some graph databases -/

/-- The empty database. -/
abbrev emptyDB : Problem.GraphDB p := ⟨0, ∅⟩

/-- The database with one node and no edge. -/
abbrev oneDB : Problem.GraphDB p := ⟨1, ∅⟩

theorem oneDB_path (a b : Fin (oneDB (p := p)).n) (w : List (Fin p)) :
    (oneDB (p := p)).PathLabel a w b → w = [] := by
  cases w with
  | nil => intro; rfl
  | cons x w =>
    rintro ⟨_, he, _⟩
    exact absurd he (Finset.notMem_empty _)

open Classical in
/-- The simple path labelled by `w`. -/
noncomputable abbrev pathDB (w : List (Fin p)) : Problem.GraphDB p :=
  ⟨w.length + 1, Finset.univ.filter fun e : Fin (w.length + 1) × Fin p × Fin (w.length + 1) =>
    e.2.2.val = e.1.val + 1 ∧ ∃ h : e.1.val < w.length, w[e.1.val] = e.2.1⟩

theorem mem_pathDB_edges (w : List (Fin p)) (a : Fin (pathDB w).n) (x : Fin p)
    (b : Fin (pathDB w).n) :
    (a, x, b) ∈ (pathDB w).edges ↔ b.val = a.val + 1 ∧ ∃ h : a.val < w.length, w[a.val] = x :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

theorem pathDB_path (w : List (Fin p)) (w' : List (Fin p)) (i k : Fin (pathDB w).n) :
    (pathDB w).PathLabel i w' k ↔
      i.val + w'.length = k.val ∧ w' = (w.drop i.val).take w'.length := by
  induction w' generalizing i with
  | nil => simp [Fin.ext_iff]
  | cons x w' ih =>
    simp only [pathLabel_cons, ih, List.length_cons]
    have hk := k.isLt
    have hn : (pathDB w).n = w.length + 1 := rfl
    constructor
    · rintro ⟨i', he, h1, h2⟩
      rw [mem_pathDB_edges] at he
      obtain ⟨hi', hlt, hx⟩ := he
      refine ⟨by omega, ?_⟩
      rw [List.drop_eq_getElem_cons hlt, List.take_succ_cons, hx, ← hi']
      exact congrArg _ h2
    · rintro ⟨h1, h2⟩
      have hlt : i.val < w.length := by omega
      rw [List.drop_eq_getElem_cons hlt, List.take_succ_cons] at h2
      obtain ⟨hx, hw⟩ := List.cons.inj h2
      refine ⟨⟨i.val + 1, by omega⟩, ?_, by simp only; omega, hw⟩
      rw [mem_pathDB_edges]
      exact ⟨rfl, hlt, hx.symm⟩

open Classical in
/-- A database on an arbitrary finite type of nodes. -/
noncomputable abbrev mkDB {V : Type} [Fintype V] (E : V → Fin p → V → Prop) :
    Problem.GraphDB p :=
  ⟨Fintype.card V, Finset.univ.filter fun e : Fin (Fintype.card V) × Fin p × Fin (Fintype.card V) =>
    E ((Fintype.equivFin V).symm e.1) e.2.1 ((Fintype.equivFin V).symm e.2.2)⟩

open Classical in
theorem mem_mkDB_edges {V : Type} [Fintype V] (E : V → Fin p → V → Prop)
    (a b : V) (x : Fin p) :
    (Fintype.equivFin V a, x, Fintype.equivFin V b) ∈ (mkDB E).edges ↔ E a x b :=
  Finset.mem_filter.trans (by simp)

/-- Paths in a graph on an arbitrary type. -/
def VPath {V : Type} (E : V → Fin p → V → Prop) : V → List (Fin p) → V → Prop
  | u, [], v => u = v
  | u, a :: w, v => ∃ u', E u a u' ∧ VPath E u' w v

theorem mkDB_path {V : Type} [Fintype V] (E : V → Fin p → V → Prop) (u v : V)
    (w : List (Fin p)) :
    (mkDB E).PathLabel (Fintype.equivFin V u) w (Fintype.equivFin V v) ↔ VPath E u w v := by
  induction w generalizing u with
  | nil =>
    simp only [pathLabel_nil, VPath]
    exact (Fintype.equivFin V).injective.eq_iff
  | cons x w ih =>
    simp only [pathLabel_cons, VPath]
    constructor
    · rintro ⟨a', he, hp⟩
      refine ⟨(Fintype.equivFin V).symm a', ?_, ?_⟩
      · have he' : (Fintype.equivFin V u, x,
            Fintype.equivFin V ((Fintype.equivFin V).symm a')) ∈ (mkDB E).edges := by
          rw [Equiv.apply_symm_apply]; exact he
        exact (mem_mkDB_edges E _ _ _).mp he'
      · rw [← ih]
        have : Fintype.equivFin V ((Fintype.equivFin V).symm a') = a' :=
          (Fintype.equivFin V).apply_symm_apply a'
        rw [this]; exact hp
    · rintro ⟨u', he, hp⟩
      refine ⟨Fintype.equivFin V u', ?_, (ih u').mpr hp⟩
      exact (mem_mkDB_edges E _ _ _).mpr he

/-! ### The theta graph -/

section Theta

variable {J : Type} [Fintype J] (br : Option J → List (Fin p))

/-- A bound on the lengths of the branches. -/
noncomputable def thetaBound : ℕ := (Finset.univ.sup fun b => (br b).length) + 1

theorem len_lt_bound (b : Option J) : (br b).length < thetaBound br := by
  have : (br b).length ≤ Finset.univ.sup fun b => (br b).length :=
    Finset.le_sup (f := fun b => (br b).length) (Finset.mem_univ b)
  unfold thetaBound; omega

/-- Nodes of the theta graph: the source and target (`Sum.inl false/true`), and inner
nodes. -/
abbrev ThetaV := Bool ⊕ (Option J × Fin (thetaBound br))

/-- The node at position `i` of branch `b`. -/
noncomputable def tnode (b : Option J) (i : ℕ) : ThetaV br :=
  if i = 0 then Sum.inl false
  else if i = (br b).length then Sum.inl true
  else if h : i < thetaBound br then Sum.inr (b, ⟨i, h⟩) else Sum.inl false

/-- Edges of the theta graph. -/
def tedge (x : ThetaV br) (a : Fin p) (y : ThetaV br) : Prop :=
  ∃ b i, ∃ hi : i < (br b).length, x = tnode br b i ∧ a = (br b)[i] ∧ y = tnode br b (i + 1)

variable {br}

theorem tnode_zero (b : Option J) : tnode br b 0 = Sum.inl false := by simp [tnode]

theorem tnode_len (hb : br b ≠ []) : tnode br b (br b).length = Sum.inl true := by
  have : (br b).length ≠ 0 := by simpa using hb
  simp [tnode, this]

theorem tnode_inner {b : Option J} {i : ℕ} (h0 : i ≠ 0) (hl : i < (br b).length) :
    tnode br b i = Sum.inr (b, ⟨i, (hl.trans (len_lt_bound br b))⟩) := by
  have h1 : i ≠ (br b).length := by omega
  have h2 : i < thetaBound br := hl.trans (len_lt_bound br b)
  simp [tnode, h0, h1, h2]

theorem tnode_ne_true {b : Option J} {i : ℕ} (hl : i < (br b).length) :
    tnode br b i ≠ Sum.inl true := by
  by_cases h0 : i = 0
  · subst h0; rw [tnode_zero]; simp
  · rw [tnode_inner h0 hl]; simp

/-- Out of the target there is no edge. -/
theorem tedge_not_true {a : Fin p} {y : ThetaV br} : ¬tedge br (Sum.inl true) a y := by
  rintro ⟨b, i, hi, hx, -, -⟩
  exact tnode_ne_true hi hx.symm

theorem theta_full (hb : ∀ b, br b ≠ []) (b : Option J) :
    VPath (tedge br) (Sum.inl false) (br b) (Sum.inl true) := by
  have key : ∀ k i, i + k = (br b).length →
      VPath (tedge br) (tnode br b i) ((br b).drop i) (Sum.inl true) := by
    intro k
    induction k with
    | zero =>
      intro i hi
      simp only [add_zero] at hi
      subst hi
      rw [List.drop_length, tnode_len (hb b)]
      rfl
    | succ k ih =>
      intro i hi
      have hlt : i < (br b).length := by omega
      rw [List.drop_eq_getElem_cons hlt]
      exact ⟨tnode br b (i + 1), ⟨b, i, hlt, rfl, rfl, rfl⟩, ih (i + 1) (by omega)⟩
  have := key (br b).length 0 (by simp)
  simpa [tnode_zero] using this

/-- **Paths in the theta graph** are factors of the branches, and a nonempty one
joins two distinct nodes. -/
theorem theta_path (hb : ∀ b, br b ≠ []) :
    ∀ (w : List (Fin p)) (x y : ThetaV br), w ≠ [] → VPath (tedge br) x w y →
      ∃ b i, i + w.length ≤ (br b).length ∧ x = tnode br b i ∧ y = tnode br b (i + w.length) ∧
        w = ((br b).drop i).take w.length := by
  intro w
  induction w with
  | nil => intro _ _ h; exact absurd rfl h
  | cons a w ih =>
    intro x y _ hp
    obtain ⟨x', ⟨b, i, hi, rfl, rfl, rfl⟩, hp'⟩ := hp
    rcases w with _ | ⟨a', w'⟩
    · refine ⟨b, i, by simp only [List.length_cons, List.length_nil]; omega, rfl, ?_, ?_⟩
      · simpa using hp'.symm
      · rw [List.drop_eq_getElem_cons hi]; rfl
    · obtain ⟨b', i', hle, hx', hy, hw⟩ := ih _ _ (List.cons_ne_nil _ _) hp'
      -- the inner node is shared only within a branch
      have hi' : i' < (br b').length := by simp only [List.length_cons] at hle; omega
      have key : b' = b ∧ i' = i + 1 := by
        by_cases hend : i + 1 = (br b).length
        · rw [hend, tnode_len (hb b)] at hx'
          exact absurd hx'.symm (tnode_ne_true hi')
        · have hl : i + 1 < (br b).length := by omega
          rw [tnode_inner (by omega) hl] at hx'
          by_cases hz : i' = 0
          · subst hz; rw [tnode_zero] at hx'; simp at hx'
          · rw [tnode_inner hz hi'] at hx'
            simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at hx'
            exact ⟨hx'.1.symm, hx'.2.symm⟩
      obtain ⟨rfl, rfl⟩ := key
      refine ⟨b', i, by simp only [List.length_cons] at hle ⊢; omega, rfl, ?_, ?_⟩
      · rw [hy]; congr 1; simp only [List.length_cons]; omega
      · rw [List.drop_eq_getElem_cons hi, List.length_cons, List.take_succ_cons]
        exact congrArg _ hw

theorem tnode_ne {b : Option J} {i k : ℕ} (hb : br b ≠ []) (hk : 0 < k)
    (hle : i + k ≤ (br b).length) : tnode br b i ≠ tnode br b (i + k) := by
  by_cases hend : i + k = (br b).length
  · rw [hend, tnode_len hb]
    exact tnode_ne_true (by omega)
  · have hl : i + k < (br b).length := by omega
    rw [tnode_inner (by omega) hl]
    by_cases hz : i = 0
    · subst hz; rw [tnode_zero]; simp
    · rw [tnode_inner hz (by omega)]; simp; omega

end Theta

/-! ### Satisfaction of queries with at most one atom -/

theorem satisfies_nil (G : Problem.GraphDB p) : Problem.Satisfies G ⟨[]⟩ := by
  refine ⟨fun v => absurd v.2 (by simp [Problem.BoolCRPQ.vars]), ?_⟩
  intro a ha
  simp at ha

theorem satisfies_single (G : Problem.GraphDB p) (at₀ : Problem.Atom) :
    Problem.Satisfies G ⟨[at₀]⟩ ↔ ∃ α β : Fin G.n, (at₀.src = at₀.tgt → α = β) ∧
      ∃ w ∈ at₀.lang.lang p, G.PathLabel α w β := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨w, hw, hp⟩ := hf at₀ (List.mem_singleton_self _)
    refine ⟨_, _, fun h => ?_, w, hw, hp⟩
    congr 1
    exact Subtype.ext h
  · rintro ⟨α, β, hαβ, w, hw, hp⟩
    classical
    refine ⟨fun v => if v.1 = at₀.src then α else β, ?_⟩
    intro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    refine ⟨w, hw, ?_⟩
    have e2 : (if a.tgt = a.src then α else β) = β := by
      by_cases h : a.tgt = a.src
      · rw [if_pos h]; exact hαβ h.symm
      · rw [if_neg h]
    show G.PathLabel (if a.src = a.src then α else β) w (if a.tgt = a.src then α else β)
    rw [if_pos rfl, e2]; exact hp

/-! ### Claims E.1 and E.2 -/

section Claims

variable {B : Type} [(Spec.L p).Structure B]
variable (K : Language (Fin p)) (J : Type) (Ls : J → Language (Fin p))

/-- The satisfaction pattern of the paper's query `δ`. -/
def DeltaSat (G : Problem.GraphDB p) : Prop :=
  ∃ a b c d : Fin G.n, (∃ u ∈ K, G.PathLabel a u d) ∧ (∃ w, G.PathLabel a w b) ∧
    (∀ j, ∃ w ∈ Ls j, G.PathLabel b w c) ∧ (∃ w, G.PathLabel c w d)

/-- The intersection of the languages `Lⱼ`. -/
def Inter : Set (List (Fin p)) := {f | ∀ j, f ∈ Ls j}

variable {K J Ls}

/-- **Claim E.1**: under the containment, the query is equivalent to its single
`K`-atom. -/
theorem yes_of_contain (Kd : Problem.NFAData) (hKd : Kd.lang p = K)
    (hsat : ∀ G, Spec.SatIn p B G ↔ DeltaSat K J Ls G)
    (hover : Spec.OverAlph p B) (hcard : Nat.card {v : B // Spec.IsVar p v} ≤ 4)
    (hcont : ∀ u ∈ K, HasFactorIn u (Inter J Ls)) : Spec.Yes p B := by
  refine ⟨hover, hcard, ⟨[⟨0, Kd, 1⟩]⟩, by simp, fun G => ?_⟩
  rw [hsat, satisfies_single]
  simp only [hKd, zero_ne_one, false_imp_iff, true_and]
  constructor
  · rintro ⟨a, b, c, d, ⟨u, hu, hp⟩, -, -, -⟩
    exact ⟨a, d, u, hu, hp⟩
  · rintro ⟨a, d, u, hu, hp⟩
    obtain ⟨u1, f, u2, rfl, hf⟩ := hcont u hu
    simp only [pathLabel_append] at hp
    obtain ⟨c, ⟨b, h1, h2⟩, h3⟩ := hp
    refine ⟨a, b, c, d, ⟨_, hu, ?_⟩, ⟨u1, h1⟩, fun j => ⟨f, hf j, h2⟩, ⟨u2, h3⟩⟩
    simp only [pathLabel_append]
    exact ⟨c, ⟨b, h1, h2⟩, h3⟩

/-- **Claim E.2**, contrapositive: a word of `K` with no factor in `⋂ Lⱼ`, together
with, for every `j`, a nonempty word of `Lⱼ` with no factor in `⋂ Lⱼ`, rules out
every equivalent query with at most one atom. -/
theorem not_yes [Fintype J] (hKnil : [] ∉ K)
    (hsat : ∀ G, Spec.SatIn p B G ↔ DeltaSat K J Ls G)
    (u : List (Fin p)) (hu : u ∈ K) (hu' : ¬HasFactorIn u (Inter J Ls))
    (v : J → List (Fin p)) (hv : ∀ j, v j ∈ Ls j) (hvne : ∀ j, v j ≠ [])
    (hv' : ∀ j, ¬HasFactorIn (v j) (Inter J Ls)) : ¬Spec.Yes p B := by
  rintro ⟨-, -, δ, hlen, heq⟩
  have hune : u ≠ [] := fun h => hKnil (h ▸ hu)
  -- the one-node database does not satisfy the query
  have hone : ¬Spec.SatIn p B (oneDB (p := p)) := by
    rw [hsat]
    rintro ⟨a, -, -, d, ⟨u', hu', hp⟩, -⟩
    exact hKnil (oneDB_path a d u' hp ▸ hu')
  match δ, hlen with
  | ⟨[]⟩, _ =>
    have h := (heq emptyDB).mpr (satisfies_nil _)
    rw [hsat] at h
    obtain ⟨a, -⟩ := h
    exact a.elim0
  | ⟨[at₀]⟩, _ =>
    have hM : ∀ G, Spec.SatIn p B G ↔ ∃ α β : Fin G.n, (at₀.src = at₀.tgt → α = β) ∧
        ∃ w ∈ at₀.lang.lang p, G.PathLabel α w β := fun G => (heq G).trans (satisfies_single G _)
    -- the empty word is not in `M`
    have hMnil : [] ∉ at₀.lang.lang p := by
      intro h
      exact hone ((hM _).mpr ⟨0, 0, fun _ => rfl, [], h, rfl⟩)
    -- every word of `M` has a factor in the intersection (equation (3))
    have h3 : ∀ w ∈ at₀.lang.lang p, at₀.src ≠ at₀.tgt → HasFactorIn w (Inter J Ls) := by
      intro w hw hne
      have hsatP := (hM (pathDB w)).mpr
        ⟨⟨0, by simp [pathDB]⟩, ⟨w.length, by simp [pathDB]⟩, fun h => absurd h hne, w, hw,
          (pathDB_path w w _ _).mpr ⟨by simp, by simp⟩⟩
      rw [hsat] at hsatP
      obtain ⟨a, b, c, d, -, -, hL, -⟩ := hsatP
      by_cases hJ : Nonempty J
      · obtain ⟨j₀⟩ := hJ
        obtain ⟨f, -, hf⟩ := hL j₀
        rw [pathDB_path] at hf
        refine ⟨w.take b.val, f, w.drop (b.val + f.length), ?_, fun j => ?_⟩
        · have := eq_take_drop w b.val f.length
          rw [← hf.2] at this
          exact this
        · obtain ⟨g, hg, hgp⟩ := hL j
          rw [pathDB_path] at hgp
          have hlen : g.length = f.length := by omega
          rw [hf.2, ← hlen, ← hgp.2]
          exact hg
      · refine ⟨[], [], w, by simp, fun j => absurd ⟨j⟩ hJ⟩
    -- the theta graph of `u` and the `v j`
    let br : Option J → List (Fin p) := fun b => b.elim u v
    have hbr : ∀ b, br b ≠ [] := by
      rintro (_ | j)
      · exact hune
      · exact hvne j
    let E := tedge br
    have hT : Spec.SatIn p B (mkDB E) := by
      rw [hsat]
      let e := Fintype.equivFin (ThetaV br)
      refine ⟨e (Sum.inl false), e (Sum.inl false), e (Sum.inl true), e (Sum.inl true),
        ⟨u, hu, (mkDB_path E _ _ _).mpr (theta_full hbr none)⟩, ⟨[], rfl⟩,
        fun j => ⟨v j, hv j, (mkDB_path E _ _ _).mpr (theta_full hbr (some j))⟩, ⟨[], rfl⟩⟩
    obtain ⟨α, β, hαβ, w, hw, hp⟩ := (hM _).mp hT
    have hp' : VPath E ((Fintype.equivFin _).symm α) w ((Fintype.equivFin _).symm β) := by
      rw [← mkDB_path]; simpa using hp
    have hwne : w ≠ [] := fun h => hMnil (h ▸ hw)
    obtain ⟨b, i, hle, hx, hy, hwf⟩ := theta_path hbr w _ _ hwne hp'
    have hne : at₀.src ≠ at₀.tgt := by
      intro h
      have := hαβ h
      subst this
      exact tnode_ne (hbr b) (List.length_pos_of_ne_nil hwne) hle (hx.symm.trans hy)
    have hfac := h3 w hw hne
    have hwfac : ∃ a c, br b = a ++ w ++ c := by
      refine ⟨(br b).take i, (br b).drop (i + w.length), ?_⟩
      have := eq_take_drop (br b) i w.length
      rw [← hwf] at this
      exact this
    rcases b with _ | j
    · exact hu' (hfac.of_factor hwfac)
    · exact hv' j (hfac.of_factor hwfac)
  | ⟨_ :: _ :: _⟩, h => simp at h

end Claims

end Proof
