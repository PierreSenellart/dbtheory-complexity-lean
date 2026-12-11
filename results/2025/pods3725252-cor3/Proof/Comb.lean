import Spec

/-!
# The combinatorial core of the reduction (Section 3 of the paper)

Variables are elements of a type `V`, listed without repetition in a list `vs`, strictly
increasing for a relation `r`. A letter is a pair `(x, s)`: `(x, true)` is the symbol `xⱼ` and
`(x, false)` the symbol `x̄ⱼ` of the paper. A clause is a Boolean predicate on letters.

* `S0 vs = x₁ x̄₁ … x_v x̄_v` is the string `S₀` of the paper;
* `RR vs = x_v x̄_v … x₁ x̄₁` is the string `R`;
* `SC vs C` is the string of the clause `C`: for `vs = j₁ … j_v`, the literal letters of `C` on
  `j₁`, then for every later variable `jₜ` a copy of `R` followed by the literal letters of `C`
  on `jₜ`. For a 3-clause with variables `α < β < γ` this is the paper's
  `R^{α-1} ℓ₁ R^{β-α} ℓ₂ R^{γ-β} ℓ₃ R^{v-γ}`; the definition here accepts clauses of any width.
* `Z vs i` is the string `Zᵢ`, `S₀` without the letters of the variable `i`.

The main result `countGe_iff_sat` is Lemmas 1–3 of the paper: under the hypothesis that every
variable is avoided by some non-tautological clause (the paper's WLOG assumptions), the set
`{S₀} ∪ {S_C}` has at least `v + 1` maximal common subsequences iff the clauses are
satisfiable.
-/

namespace MCSProof

open Spec

variable {V : Type} [DecidableEq V]

set_option linter.unusedSectionVars false

/-- The two letters `xⱼ x̄ⱼ` of a variable. -/
def pair (j : V) : List (V × Bool) := [(j, true), (j, false)]

/-- The string `S₀ = x₁ x̄₁ … x_v x̄_v`. -/
def S0 (vs : List V) : List (V × Bool) := vs.flatMap pair

/-- The string `R = x_v x̄_v … x₁ x̄₁`. -/
def RR (vs : List V) : List (V × Bool) := vs.reverse.flatMap pair

/-- The literal units of a clause on a variable: its letters on that variable, each as a
one-letter unit. -/
def litU (C : V × Bool → Bool) (u : V) : List (List (V × Bool)) :=
  ((pair u).filter C).map fun a => [a]

/-- The units of the clause string: literal units, and copies of `R`. -/
def units (vs : List V) (C : V × Bool → Bool) : List (List (V × Bool)) :=
  match vs with
  | [] => []
  | j :: rest => litU C j ++ rest.flatMap fun u => RR (j :: rest) :: litU C u

/-- The string of a clause. -/
def SC (vs : List V) (C : V × Bool → Bool) : List (V × Bool) := (units vs C).flatten

/-- The string `Zᵢ`: `S₀` without the letters of `i`. -/
def Z (vs : List V) (i : V) : List (V × Bool) := (S0 vs).filter fun a => a.1 ≠ i

/-- The string of an assignment: one letter per variable. -/
def Sf (vs : List V) (f : V → Bool) : List (V × Bool) := vs.map fun j => (j, f j)

/-- The number of variables having a letter outside `C` in `X`. -/
def mu (C : V × Bool → Bool) (X : List (V × Bool)) : ℕ :=
  ((X.filter fun a => !C a).map Prod.fst).toFinset.card

section Mu

variable (C : V × Bool → Bool)

theorem mu_append (X Y : List (V × Bool)) : mu C (X ++ Y) ≤ mu C X + mu C Y := by
  unfold mu
  rw [List.filter_append, List.map_append, List.toFinset_append]
  exact Finset.card_union_le _ _

theorem mu_le_one (X : List (V × Bool)) (h : ∀ a ∈ X, ∀ b ∈ X, a.1 = b.1) : mu C X ≤ 1 := by
  unfold mu
  rw [Finset.card_le_one]
  intro x hx y hy
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hx hy
  obtain ⟨a, ⟨ha, -⟩, rfl⟩ := hx
  obtain ⟨b, ⟨hb, -⟩, rfl⟩ := hy
  exact h a ha b hb

theorem mu_eq_zero (X : List (V × Bool)) (h : ∀ a ∈ X, C a = true) : mu C X = 0 := by
  unfold mu
  rw [Finset.card_eq_zero, List.toFinset_eq_empty_iff, List.map_eq_nil_iff,
    List.filter_eq_nil_iff]
  intro a ha
  simp [h a ha]

theorem le_mu (vs : List V) (hvs : vs.Nodup) (X : List (V × Bool))
    (h : ∀ u ∈ vs, ∃ a ∈ X, a.1 = u ∧ C a = false) : vs.length ≤ mu C X := by
  unfold mu
  rw [← List.toFinset_card_of_nodup hvs]
  refine Finset.card_le_card fun u hu => ?_
  obtain ⟨a, ha, rfl, hC⟩ := h u (List.mem_toFinset.mp hu)
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
  exact ⟨a, ⟨ha, by simp [hC]⟩, rfl⟩

end Mu

section Order

variable (r : V → V → Prop)

/-- The order of letters along `S₀`. -/
def inc (a b : V × Bool) : Prop := r a.1 b.1 ∨ (a.1 = b.1 ∧ a.2 = true ∧ b.2 = false)

/-- The order of letters along `R`. -/
def dec (a b : V × Bool) : Prop := r b.1 a.1 ∨ (a.1 = b.1 ∧ a.2 = true ∧ b.2 = false)

variable {r}

theorem pairwise_S0 {vs : List V} (hvs : vs.Pairwise r) : (S0 vs).Pairwise (inc r) := by
  unfold S0
  rw [List.pairwise_flatMap]
  refine ⟨fun a _ => by simp [pair, inc], hvs.imp fun h x hx y hy => ?_⟩
  simp only [pair, List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> exact Or.inl h

theorem pairwise_RR {vs : List V} (hvs : vs.Pairwise r) : (RR vs).Pairwise (dec r) := by
  unfold RR
  rw [List.pairwise_flatMap]
  refine ⟨fun a _ => by simp [pair, dec], ?_⟩
  rw [List.pairwise_reverse]
  refine hvs.imp fun h x hx y hy => ?_
  simp only [pair, List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> exact Or.inl h

theorem pairwise_Sf {vs : List V} (hvs : vs.Pairwise r) (f : V → Bool) :
    (Sf vs f).Pairwise (inc r) := by
  unfold Sf
  rw [List.pairwise_map]
  exact hvs.imp fun h => Or.inl h

variable (hirr : ∀ a, ¬r a a) (hasym : ∀ a b, r a b → ¬r b a)
include hirr hasym

theorem same_of_inc_dec {X : List (V × Bool)} (h1 : X.Pairwise (inc r))
    (h2 : X.Pairwise (dec r)) : ∀ a ∈ X, ∀ b ∈ X, a.1 = b.1 := by
  have key : ∀ a b, inc r a b → dec r a b → a.1 = b.1 := by
    rintro a b (h | h) (h' | h')
    · exact absurd h' (hasym _ _ h)
    · exact h'.1
    · exact h.1
    · exact h.1
  have hS : X.Pairwise fun a b : V × Bool => a.1 = b.1 :=
    (List.pairwise_and_iff.mpr ⟨h1, h2⟩).imp fun h => key _ _ h.1 h.2
  intro a ha b hb
  rcases eq_or_ne a b with rfl | hne
  · rfl
  · have : Std.Symm (fun a b : V × Bool => a.1 = b.1) := ⟨fun _ _ h => h.symm⟩
    exact hS.forall ha hb hne

/-- The counting lemma: a list sorted along `S₀`, embedded in a concatenation of units sorted
along `R`, has at most as many variables with a letter outside `C` as there are units not
entirely made of letters of `C`. -/
theorem mu_le_of_sublist (C : V × Bool → Bool) :
    ∀ (us : List (List (V × Bool))) (X : List (V × Bool)), X.Pairwise (inc r) →
      (∀ u ∈ us, u.Pairwise (dec r)) → X.Sublist us.flatten →
      mu C X ≤ (us.map fun u => if ∀ a ∈ u, C a = true then 0 else 1).sum
  | [], X, _, _, hX => by
    rw [List.flatten_nil, List.sublist_nil] at hX
    subst hX
    simp [mu]
  | u :: us, X, hinc, hdec, hX => by
    rw [List.flatten_cons, List.sublist_append_iff] at hX
    obtain ⟨X1, X2, rfl, h1, h2⟩ := hX
    rw [List.pairwise_append] at hinc
    have ih := mu_le_of_sublist C us X2 hinc.2.1 (fun u hu => hdec u (by simp [hu])) h2
    have hu : mu C X1 ≤ if ∀ a ∈ u, C a = true then 0 else 1 := by
      split_ifs with hC
      · exact (mu_eq_zero C X1 fun a ha => hC a (h1.subset ha)).le
      · exact mu_le_one C X1 (same_of_inc_dec hirr hasym hinc.1
          ((hdec u (by simp)).sublist h1))
    calc mu C (X1 ++ X2) ≤ mu C X1 + mu C X2 := mu_append C X1 X2
      _ ≤ _ := by simp only [List.map_cons, List.sum_cons]; omega

end Order

/-! ### Membership and sublist helpers -/

section Helpers

theorem mem_pair {j : V} {a : V × Bool} : a ∈ pair j ↔ a.1 = j := by
  obtain ⟨x, s⟩ := a
  cases s <;> simp [pair, eq_comm]

theorem mem_S0 {vs : List V} {a : V × Bool} : a ∈ S0 vs ↔ a.1 ∈ vs := by
  simp [S0, mem_pair]

theorem mem_RR {vs : List V} {a : V × Bool} : a ∈ RR vs ↔ a.1 ∈ vs := by
  simp [RR, mem_pair]

theorem mem_Z {vs : List V} {i : V} {a : V × Bool} : a ∈ Z vs i ↔ a.1 ∈ vs ∧ a.1 ≠ i := by
  simp [Z, mem_S0]

theorem pair_sublist_RR {vs : List V} {u : V} (hu : u ∈ vs) : (pair u).Sublist (RR vs) := by
  unfold RR
  rw [List.flatMap_def]
  exact List.sublist_flatten_of_mem (List.mem_map.mpr ⟨u, List.mem_reverse.mpr hu, rfl⟩)

theorem flatMap_sublist_flatMap {α β : Type} {f g : α → List β} :
    ∀ {l : List α}, (∀ a ∈ l, (f a).Sublist (g a)) → (l.flatMap f).Sublist (l.flatMap g)
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (h a (by simp)).append (flatMap_sublist_flatMap fun b hb => h b (by simp [hb]))

theorem map_sublist_replicate {α β : Type} (g : α → β) (R : List β) :
    ∀ (xs : List α), (∀ u ∈ xs, g u ∈ R) → (xs.map g).Sublist (List.replicate xs.length R).flatten
  | [], _ => by simp
  | u :: xs, h => by
    rw [List.map_cons, List.length_cons, List.replicate_succ, List.flatten_cons]
    exact (List.singleton_sublist.mpr (h u (by simp))).append
      (map_sublist_replicate g R xs fun v hv => h v (by simp [hv]))

theorem flatMap_pair_sublist_replicate (R : List (V × Bool)) :
    ∀ (xs : List V) (m : ℕ), xs.length ≤ m → (∀ u ∈ xs, (pair u).Sublist R) →
      (xs.flatMap pair).Sublist (List.replicate m R).flatten
  | [], _, _, _ => by simp
  | u :: xs, 0, h, _ => by simp at h
  | u :: xs, m + 1, h, hR => by
    rw [List.flatMap_cons, List.replicate_succ, List.flatten_cons]
    exact (hR u (by simp)).append (flatMap_pair_sublist_replicate R xs m (by simpa using h)
      fun v hv => hR v (by simp [hv]))

theorem replicate_sublist_flatMap (R : List (V × Bool)) (g : V → List (List (V × Bool))) :
    ∀ (l : List V), (List.replicate l.length R).Sublist (l.flatMap fun u => R :: g u)
  | [] => by simp
  | u :: l => by
    rw [List.length_cons, List.replicate_succ, List.flatMap_cons, List.cons_append]
    exact (replicate_sublist_flatMap R g l).trans (List.sublist_append_right _ _) |>.cons_cons R

theorem Z_eq (vs : List V) (i : V) : Z vs i = (vs.filter fun u => u ≠ i).flatMap pair := by
  unfold Z S0
  induction vs with
  | nil => rfl
  | cons j vs ih =>
    rw [List.flatMap_cons, List.filter_append, ih, List.filter_cons]
    by_cases h : j = i
    · subst h
      simp [pair]
    · simp [pair, h]

end Helpers

/-! ### Properties of the clause strings -/

section Clause

variable {r : V → V → Prop} (C : V × Bool → Bool)

theorem units_dec {vs : List V} (hvs : vs.Pairwise r) :
    ∀ u ∈ units vs C, u.Pairwise (dec r) := by
  match vs, hvs with
  | [], _ => simp [units]
  | j :: rest, hvs =>
    intro u hu
    simp only [units, List.mem_append, List.mem_flatMap, List.mem_cons] at hu
    have hlit : ∀ w, u ∈ litU C w → u.Pairwise (dec r) := by
      intro w hw
      simp only [litU, List.mem_map] at hw
      obtain ⟨a, -, rfl⟩ := hw
      exact List.pairwise_singleton _ _
    rcases hu with hu | ⟨w, -, rfl | hu⟩
    · exact hlit j hu
    · exact pairwise_RR hvs
    · exact hlit w hu

/-- The weight of a unit: `0` if all its letters are in `C`, `1` otherwise. -/
def weight (u : List (V × Bool)) : ℕ := if ∀ a ∈ u, C a = true then 0 else 1

theorem sum_weight_litU (w : V) : ((litU C w).map (weight C)).sum = 0 := by
  rw [List.sum_eq_zero]
  intro n hn
  simp only [litU, List.map_map, List.mem_map, List.mem_filter, Function.comp] at hn
  obtain ⟨a, ⟨-, ha⟩, rfl⟩ := hn
  simp [weight, ha]

theorem sum_weight_units (vs : List V) :
    ((units vs C).map (weight C)).sum ≤ vs.length - 1 := by
  match vs with
  | [] => simp [units]
  | j :: rest =>
    simp only [units, List.map_append, List.sum_append, sum_weight_litU, zero_add,
      List.length_cons, Nat.add_sub_cancel]
    have : ∀ (l : List V), ((l.flatMap fun u => RR (j :: rest) :: litU C u).map
        (weight C)).sum ≤ l.length := by
      intro l
      induction l with
      | nil => simp
      | cons u l ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons, sum_weight_litU, add_zero, List.length_cons]
        have : weight C (RR (j :: rest)) ≤ 1 := by unfold weight; split_ifs <;> omega
        omega
    exact this rest

variable (hirr : ∀ a, ¬r a a) (hasym : ∀ a b, r a b → ¬r b a)
include hirr hasym

/-- Lemma 2 of the paper, in counting form: a list sorted along `S₀` that is a subsequence
of the string of `C` has at most `v - 1` variables with a letter outside `C`. -/
theorem mu_le_of_sublist_SC {vs : List V} (hvs : vs.Pairwise r) {X : List (V × Bool)}
    (hX : X.Pairwise (inc r)) (hsub : X.Sublist (SC vs C)) : mu C X ≤ vs.length - 1 :=
  (mu_le_of_sublist hirr hasym C (units vs C) X hX (units_dec C hvs) hsub).trans
    (sum_weight_units C vs)

/-- Lemma 2, hard direction: if the string of an assignment embeds in the string of `C`, the
assignment satisfies `C`. -/
theorem sat_of_Sf_sublist {vs : List V} (hvs : vs.Pairwise r) (hne : vs ≠ []) (f : V → Bool)
    (h : (Sf vs f).Sublist (SC vs C)) : ∃ j ∈ vs, C (j, f j) = true := by
  by_contra hcon
  push Not at hcon
  have h1 := mu_le_of_sublist_SC C hirr hasym hvs (pairwise_Sf hvs f) h
  have h2 := le_mu C vs (hvs.imp fun h e => hirr _ (e ▸ h) |>.elim) (Sf vs f) fun u hu =>
    ⟨(u, f u), List.mem_map.mpr ⟨u, hu, rfl⟩, rfl, by simpa using hcon u hu⟩
  have : 0 < vs.length := List.length_pos_iff.mpr hne
  omega

end Clause

section Embed

variable (C : V × Bool → Bool)

/-- Lemma 2, easy direction: the string of an assignment satisfying `C` embeds in the string
of `C`. -/
theorem Sf_sublist_SC (vs : List V) (f : V → Bool) (h : ∃ j ∈ vs, C (j, f j) = true) :
    (Sf vs f).Sublist (SC vs C) := by
  match vs, h with
  | [], h => simp at h
  | j :: rest, ⟨j0, hj0, hC⟩ =>
    have hR : ∀ u ∈ j :: rest, (u, f u) ∈ RR (j :: rest) := fun u hu => mem_RR.mpr hu
    have hlit : ∀ w, C (w, f w) = true → [(w, f w)] ∈ litU C w := by
      intro w hw
      simp only [litU, List.mem_map, List.mem_filter, List.cons.injEq, and_true]
      exact ⟨(w, f w), ⟨mem_pair.mpr rfl, hw⟩, rfl⟩
    unfold SC Sf units
    rw [List.mem_cons] at hj0
    by_cases hj : C (j, f j) = true
    · -- the letter of `j` goes to its literal unit, the others to copies of `R`
      have hsub : ([(j, f j)] :: List.replicate rest.length (RR (j :: rest))).Sublist
          (litU C j ++ rest.flatMap fun u => RR (j :: rest) :: litU C u) := by
        rw [← List.singleton_append]
        exact (List.singleton_sublist.mpr (hlit j hj)).append
          (replicate_sublist_flatMap _ _ rest)
      refine List.Sublist.trans ?_ hsub.flatten
      rw [List.map_cons, List.flatten_cons]
      exact List.Sublist.cons_cons _ (map_sublist_replicate _ _ rest fun u hu => hR u (by simp [hu]))
    · have hj0' : j0 ∈ rest := by
        rcases hj0 with rfl | h
        · exact absurd hC hj
        · exact h
      obtain ⟨pre, post, rfl⟩ := List.append_of_mem hj0'
      set R := RR (j :: (pre ++ j0 :: post))
      have hsub : (List.replicate (pre.length + 1) R ++ [[(j0, f j0)]] ++
          List.replicate post.length R).Sublist
          (litU C j ++ (pre ++ j0 :: post).flatMap fun u => R :: litU C u) := by
        rw [List.flatMap_append, List.flatMap_cons, List.replicate_succ', List.append_assoc,
          List.append_assoc]
        refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
        refine (replicate_sublist_flatMap _ _ pre).append ?_
        rw [List.singleton_append, List.cons_append, List.cons_append]
        refine List.Sublist.cons_cons _ ?_
        rw [List.nil_append, ← List.singleton_append]
        exact (List.singleton_sublist.mpr (hlit j0 hC)).append (replicate_sublist_flatMap _ _ post)
      refine List.Sublist.trans ?_ hsub.flatten
      have hS : ((j :: (pre ++ j0 :: post)).map fun u => (u, f u)) =
          ((j :: pre).map fun u => (u, f u)) ++ [(j0, f j0)] ++
            (post.map fun u => (u, f u)) := by simp
      rw [hS, List.flatten_append, List.flatten_append]
      have hlen : (j :: pre).length = pre.length + 1 := rfl
      refine List.Sublist.append (List.Sublist.append ?_ (by simp)) ?_
      · rw [← hlen]
        exact map_sublist_replicate _ _ _ fun u hu => hR u (by
          simp only [List.mem_cons, List.mem_append] at hu ⊢; tauto)
      · exact map_sublist_replicate _ _ _ fun u hu => hR u (by simp [hu])

/-- Each `Zᵢ` is a subsequence of every clause string (it embeds in `R^{v-1}`). -/
theorem Z_sublist_SC {vs : List V} {i : V} (hi : i ∈ vs) : (Z vs i).Sublist (SC vs C) := by
  match vs, hi with
  | j :: rest, hi =>
    rw [Z_eq]
    have hlen : ((j :: rest).filter fun u => u ≠ i).length ≤ rest.length := by
      have := (List.length_filter_lt_length_iff_exists (p := fun u => decide (u ≠ i))).mpr
        ⟨i, hi, by simp⟩
      simp only [List.length_cons] at this
      omega
    refine (flatMap_pair_sublist_replicate (RR (j :: rest)) _ rest.length hlen
      fun u hu => pair_sublist_RR (List.mem_of_mem_filter hu)).trans ?_
    unfold SC units
    exact ((replicate_sublist_flatMap _ _ rest).trans (List.sublist_append_right _ _)).flatten

end Embed

section Sublists

theorem Sf_sublist_of {r : V → V → Prop} (hirr : ∀ a, ¬r a a) (f : V → Bool) :
    ∀ {vs : List V}, vs.Pairwise r → ∀ {X : List (V × Bool)}, X.Sublist (S0 vs) →
      (∀ u ∈ vs, (u, f u) ∈ X) → (Sf vs f).Sublist X
  | [], _, X, _, _ => by simp [Sf]
  | j :: rest, hvs, X, hX, hmem => by
    rw [List.pairwise_cons] at hvs
    have hj : j ∉ rest := fun h => hirr j (hvs.1 j h)
    unfold S0 at hX
    rw [List.flatMap_cons, List.sublist_append_iff] at hX
    obtain ⟨X1, X2, rfl, h1, h2⟩ := hX
    have hm1 : (j, f j) ∈ X1 := by
      rcases List.mem_append.mp (hmem j (by simp)) with h | h
      · exact h
      · exact absurd (mem_S0.mp (h2.subset h)) hj
    have hm2 : ∀ u ∈ rest, (u, f u) ∈ X2 := by
      intro u hu
      rcases List.mem_append.mp (hmem u (by simp [hu])) with h | h
      · have := mem_pair.mp (h1.subset h)
        simp only at this
        exact absurd (this ▸ hu) hj
      · exact h
    unfold Sf
    rw [List.map_cons, ← List.singleton_append]
    exact (List.singleton_sublist.mpr hm1).append (Sf_sublist_of hirr f hvs.2 h2 hm2)

theorem sublist_Z {vs : List V} {i : V} {X : List (V × Bool)} (hX : X.Sublist (S0 vs))
    (h : ∀ a ∈ X, a.1 ≠ i) : X.Sublist (Z vs i) := by
  have := hX.filter fun a => decide (a.1 ≠ i)
  rwa [List.filter_eq_self.mpr (by simpa using h)] at this

end Sublists

section Main

variable {σ : Type}

theorem exists_mcs_above {Ws : Set (List σ)} {w₀ : List σ} (hw₀ : w₀ ∈ Ws) :
    ∀ (n : ℕ) (Y : List σ), w₀.length - Y.length = n → CommonOf Ws Y →
      ∃ M, MCSOf Ws M ∧ Y.Sublist M := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Y hn hY
    by_cases hm : MCSOf Ws Y
    · exact ⟨Y, hm, List.Sublist.refl _⟩
    · have : ∃ Y', CommonOf Ws Y' ∧ Y.Sublist Y' ∧ Y' ≠ Y := by
        unfold MCSOf at hm
        push Not at hm
        exact hm hY
      obtain ⟨Y', hY', hsub, hne⟩ := this
      have hlt : Y.length < Y'.length :=
        lt_of_le_of_ne hsub.length_le fun e => hne (hsub.eq_of_length_le e.ge).symm
      have hle : Y'.length ≤ w₀.length := (hY' w₀ hw₀).length_le
      obtain ⟨M, hM, hsub'⟩ := ih (w₀.length - Y'.length) (by omega) Y' rfl hY'
      exact ⟨M, hM, hsub.trans hsub'⟩

variable {r : V → V → Prop} (hirr : ∀ a, ¬r a a) (hasym : ∀ a b, r a b → ¬r b a)
include hirr hasym

/-- **Lemmas 1–3 of the paper.** If every variable is avoided by some non-tautological clause,
then `{S₀} ∪ {S_C : C ∈ cls}` has at least `v + 1` maximal common subsequences iff the clauses
are satisfiable (by an assignment of the variables of `vs`). -/
theorem countGe_iff_sat {vs : List V} (hvs : vs.Pairwise r) (hne : vs ≠ [])
    (cls : Set (V × Bool → Bool))
    (hgood : ∀ i ∈ vs, ∃ C ∈ cls, (∀ p, C (i, p) = false) ∧
      ∀ j, C (j, true) = false ∨ C (j, false) = false) :
    CountGe (insert (S0 vs) (SC vs '' cls)) (vs.length + 1) ↔
      ∃ f : V → Bool, ∀ C ∈ cls, ∃ j ∈ vs, C (j, f j) = true := by
  set Ws := insert (S0 vs) (SC vs '' cls)
  have hnodup : vs.Nodup := hvs.imp fun {a b} h e => by subst e; exact hirr a h
  have hcomm : ∀ X, CommonOf Ws X ↔ X.Sublist (S0 vs) ∧ ∀ C ∈ cls, X.Sublist (SC vs C) := by
    intro X
    simp only [CommonOf, Ws, Set.mem_insert_iff, Set.mem_image, forall_eq_or_imp]
    constructor
    · rintro ⟨h0, h⟩
      exact ⟨h0, fun C hC => h _ ⟨C, hC, rfl⟩⟩
    · rintro ⟨h0, h⟩
      exact ⟨h0, fun w ⟨C, hC, hw⟩ => hw ▸ h C hC⟩
  have hZc : ∀ i ∈ vs, CommonOf Ws (Z vs i) := fun i hi =>
    (hcomm _).mpr ⟨List.filter_sublist, fun C _ => Z_sublist_SC C hi⟩
  have hlen : 0 < vs.length := List.length_pos_iff.mpr hne
  constructor
  · rintro ⟨F, hk, hF⟩
    by_contra hsat
    push Not at hsat
    have hclaim : ∀ X ∈ F, X ∈ (vs.map (Z vs)).toFinset := by
      intro X hX
      have hXc := (hcomm X).mp (hF X hX).1
      rw [List.mem_toFinset, List.mem_map]
      by_cases h : ∃ i ∈ vs, ∀ a ∈ X, a.1 ≠ i
      · obtain ⟨i, hi, hXi⟩ := h
        exact ⟨i, hi, (hF X hX).2 _ (hZc i hi) (sublist_Z hXc.1 hXi)⟩
      · push Not at h
        exfalso
        let f : V → Bool := fun u => decide ((u, true) ∈ X)
        have hf : ∀ u ∈ vs, (u, f u) ∈ X := by
          intro u hu
          obtain ⟨⟨x, b⟩, ha, rfl⟩ := h u hu
          by_cases ht : (x, true) ∈ X
          · simp [f, ht]
          · have hb : b = false := by
              cases b
              · rfl
              · exact absurd ha ht
            subst hb
            simpa [f, ht] using ha
        have hsub := Sf_sublist_of hirr f hvs hXc.1 hf
        obtain ⟨C, hC, hCf⟩ := hsat f
        obtain ⟨j, hj, hj'⟩ :=
          sat_of_Sf_sublist C hirr hasym hvs hne f (hsub.trans (hXc.2 C hC))
        exact hCf j hj hj'
    have hcard := Finset.card_le_card (s := F) (fun X hX => hclaim X hX)
    have := (List.toFinset_card_le (vs.map (Z vs))).trans (le_of_eq (List.length_map _))
    omega
  · rintro ⟨f, hf⟩
    have hSf : CommonOf Ws (Sf vs f) := (hcomm _).mpr
      ⟨Sf_sublist_of hirr f hvs (List.Sublist.refl _) fun u hu => mem_S0.mpr hu,
        fun C hC => Sf_sublist_SC C vs f (hf C hC)⟩
    obtain ⟨M, hM, hSfM⟩ := exists_mcs_above (Set.mem_insert _ _) _ _ rfl hSf
    have hZm : ∀ i ∈ vs, MCSOf Ws (Z vs i) := by
      intro i hi
      refine ⟨hZc i hi, fun Y hY hsub => ?_⟩
      have hYc := (hcomm Y).mp hY
      by_cases hYi : ∃ a ∈ Y, a.1 = i
      · exfalso
        obtain ⟨a, ha, hai⟩ := hYi
        obtain ⟨C, hC, hCi, hCt⟩ := hgood i hi
        have h1 := mu_le_of_sublist_SC C hirr hasym hvs ((pairwise_S0 hvs).sublist hYc.1)
          (hYc.2 C hC)
        have h2 := le_mu C vs hnodup Y fun u hu => by
          by_cases hui : u = i
          · subst hui
            exact ⟨a, ha, hai, by rw [← hCi a.2, ← hai]⟩
          · rcases hCt u with h | h
            · exact ⟨(u, true), hsub.subset (mem_Z.mpr ⟨hu, hui⟩), rfl, h⟩
            · exact ⟨(u, false), hsub.subset (mem_Z.mpr ⟨hu, hui⟩), rfl, h⟩
        omega
      · push Not at hYi
        exact (sublist_Z hYc.1 hYi).antisymm hsub
    have hMZ : M ∉ (vs.map (Z vs)).toFinset := by
      rw [List.mem_toFinset, List.mem_map]
      rintro ⟨i, hi, rfl⟩
      have : (i, f i) ∈ Z vs i := hSfM.subset (List.mem_map.mpr ⟨i, hi, rfl⟩)
      exact (mem_Z.mp this).2 rfl
    refine ⟨insert M (vs.map (Z vs)).toFinset, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hMZ, List.toFinset_card_of_nodup]
      · simp
      · refine hnodup.map_on fun i hi i' hi' h => ?_
        by_contra hne'
        have : (i', true) ∈ Z vs i := mem_Z.mpr ⟨hi', fun e => hne' e.symm⟩
        rw [h] at this
        exact (mem_Z.mp this).2 rfl
    · intro X hX
      rcases Finset.mem_insert.mp hX with rfl | hX
      · exact hM
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hX)
        exact hZm i hi

end Main

end MCSProof
