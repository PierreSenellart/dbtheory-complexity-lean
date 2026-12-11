import Proof.MCS

/-!
# The reduction of Section 3, on concrete strings

The instance `MCS(φ)` of the paper, built from a CNF formula over the variables
`0, …, v - 1`. A literal is a pair `(k, p)` (`p = false` for `x_k`, `p = true`
for `x̄_k`); a clause is a function `ℕ → Option Bool` (the polarity of the
variable `k` in the clause, if it occurs), so that no clause contains both
literals of a variable. Literals are written as symbols through an injective
map `σ`.

* `L0 v = x₀ x̄₀ x₁ x̄₁ … x_{v-1} x̄_{v-1}` is `S₀`;
* `LR v = x_{v-1} x̄_{v-1} … x₀ x̄₀` is `R`;
* `LC v c = ℓ₀ R ℓ₁ R ℓ₂ … R ℓ_{v-1}`, where `ℓ_k` is the literal of the
  variable `k` in `c` (empty if `k` does not occur in `c`), is the string of a
  clause – the string `S_i` of the paper, with the empty literal slots removed:
  it has `v - 1` copies of `R`, and the literal of the variable `k` comes after
  `k` of them;
* `LZ v i` is `S₀` without `x_i x̄_i`.

The main theorem `isYes_inst_iff` is Lemmas 1–3 of the paper: when `v ≥ 1` and
no literal occurs in every clause, the instance is a yes-instance iff the
formula is satisfiable.
-/

namespace Concrete

open Problem List

/-- Literals: a variable and a polarity. -/
abbrev Lit : Type := ℕ × Bool

/-- `x_k x̄_k`. -/
def pairL (k : ℕ) : List Lit := [(k, false), (k, true)]

/-- `S₀ = x₀ x̄₀ … x_{v-1} x̄_{v-1}`. -/
def L0 (v : ℕ) : List Lit := (range v).flatMap pairL

/-- `R = x_{v-1} x̄_{v-1} … x₀ x̄₀`. -/
def LR (v : ℕ) : List Lit := (range v).reverse.flatMap pairL

/-- Clauses: the polarity of each variable in the clause, if it occurs. -/
abbrev Clause : Type := ℕ → Option Bool

/-- The literal of the variable `k` in `c`, as a list of length at most one. -/
def litL (c : Clause) (k : ℕ) : List Lit := (c k).toList.map fun p => (k, p)

/-- The block of the variable `k` in the string of `c`: a copy of `R` (except for
the first variable), followed by the literal of `k` in `c`. -/
def blk (v : ℕ) (c : Clause) (k : ℕ) : List Lit := (if k = 0 then [] else LR v) ++ litL c k

/-- The string of a clause. -/
def LC (v : ℕ) (c : Clause) : List Lit := (range v).flatMap (blk v c)

/-- `Z_i`: `S₀` without the pair of `i`. -/
def LZ (v i : ℕ) : List Lit := (range v).flatMap fun k => if k = i then [] else pairL k

/-- Strings of literals, written with the symbols `σ`. -/
def word (σ : Lit → ℕ) (l : List Lit) : Str := l.map σ

/-- The instance `MCS(φ)`. -/
def inst (v : ℕ) (σ : Lit → ℕ) (Cl : Finset Clause) : Instance :=
  ⟨insert (word σ (L0 v)) (Cl.image fun c => word σ (LC v c)),
    (Finset.range v).image fun i => word σ (LZ v i)⟩

/-! ### Basic facts -/

theorem flatMap_sublist_flatMap {α β : Type*} {f g : α → List β} :
    ∀ {l : List α}, (∀ a ∈ l, f a <+ g a) → l.flatMap f <+ l.flatMap g
  | [], _ => by simp
  | a :: l, h => by
    simp only [flatMap_cons]
    exact (h a (by simp)).append (flatMap_sublist_flatMap fun b hb => h b (by simp [hb]))

theorem mem_L0 {v : ℕ} {x : Lit} : x ∈ L0 v ↔ x.1 < v := by
  obtain ⟨k, p⟩ := x
  simp only [L0, mem_flatMap, mem_range, pairL, mem_cons, Prod.mk.injEq, not_mem_nil, or_false]
  constructor
  · rintro ⟨a, ha, h⟩
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact ha
  · intro h
    exact ⟨k, h, by cases p <;> simp⟩

theorem mem_LR {v : ℕ} {x : Lit} : x ∈ LR v ↔ x.1 < v := by
  obtain ⟨k, p⟩ := x
  simp only [LR, mem_flatMap, mem_reverse, mem_range, pairL, mem_cons, Prod.mk.injEq,
    not_mem_nil, or_false]
  constructor
  · rintro ⟨a, ha, h⟩
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact ha
  · intro h
    exact ⟨k, h, by cases p <;> simp⟩

theorem pairwise_L0 (v : ℕ) : (L0 v).Pairwise fun x y => x.1 ≤ y.1 := by
  rw [L0, pairwise_flatMap]
  refine ⟨fun a _ => by simp [pairL], ?_⟩
  refine (pairwise_lt_range (n := v)).imp ?_
  intro a b hab x hx y hy
  simp only [pairL, mem_cons, not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> exact le_of_lt hab

theorem pairwise_LR (v : ℕ) : (LR v).Pairwise fun x y => y.1 ≤ x.1 := by
  rw [LR, pairwise_flatMap]
  refine ⟨fun a _ => by simp [pairL], ?_⟩
  rw [pairwise_reverse]
  refine (pairwise_lt_range (n := v)).imp ?_
  intro a b hab x hx y hy
  simp only [pairL, mem_cons, not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> exact le_of_lt hab

theorem singleton_sublist_of_mem {α : Type*} {a : α} {l : List α} (h : a ∈ l) : [a] <+ l :=
  singleton_sublist.mpr h

theorem pairL_sublist_LR {v k : ℕ} (hk : k < v) : pairL k <+ LR v := by
  rw [LR]
  rw [flatMap_def]
  exact sublist_flatten_of_mem (L := (range v).reverse.map pairL)
    (mem_map.mpr ⟨k, by simpa using hk, rfl⟩)

theorem flatMap_ite_eq_filter {α β : Type*} [DecidableEq α] (g : α → List β) (i : α) :
    ∀ l : List α, (l.flatMap fun k => if k = i then [] else g k) =
      (l.filter fun k => k ≠ i).flatMap g
  | [] => rfl
  | a :: l => by
    by_cases h : a = i
    · simp [h, flatMap_ite_eq_filter g i l]
    · simp [h, flatMap_ite_eq_filter g i l]

theorem LZ_eq (v i : ℕ) : LZ v i = ((range v).filter fun k => k ≠ i).flatMap pairL :=
  flatMap_ite_eq_filter pairL i _

theorem length_filter_range {v i : ℕ} (hi : i < v) :
    ((range v).filter fun k => k ≠ i).length = v - 1 := by
  have h := (nodup_range (n := v)).erase_eq_filter i
  have h2 : ((range v).filter fun k => k ≠ i) = (range v).filter fun x => x != i :=
    filter_congr fun k _ => by by_cases h : k = i <;> simp [h]
  rw [h2, ← h, length_erase_of_mem (mem_range.mpr hi), length_range]

theorem length_flatMap_pairL (l : List ℕ) : (l.flatMap pairL).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [flatMap_cons, pairL, ih]; omega

theorem length_LZ {v i : ℕ} (hi : i < v) : (LZ v i).length = 2 * (v - 1) := by
  rw [LZ_eq, length_flatMap_pairL, length_filter_range hi]

theorem length_L0 (v : ℕ) : (L0 v).length = 2 * v := by
  rw [L0, length_flatMap_pairL, length_range]

theorem LZ_sublist_L0 (v i : ℕ) : LZ v i <+ L0 v := by
  refine flatMap_sublist_flatMap fun k _ => ?_
  split_ifs
  · exact nil_sublist _
  · exact Sublist.refl _

theorem not_mem_LZ {v i : ℕ} {p : Bool} : (i, p) ∉ LZ v i := by
  simp only [LZ, mem_flatMap, mem_range, not_exists, not_and]
  intro k _ h
  split_ifs at h with hk
  · simp at h
  · simp only [pairL, mem_cons, Prod.mk.injEq, not_mem_nil, or_false] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact hk h.symm

theorem mem_LZ {v i : ℕ} {x : Lit} (hx : x.1 < v) (hxi : x.1 ≠ i) : x ∈ LZ v i := by
  obtain ⟨k, p⟩ := x
  simp only at hx hxi
  simp only [LZ, mem_flatMap, mem_range]
  refine ⟨k, hx, ?_⟩
  rw [if_neg hxi]
  cases p <;> simp [pairL]

/-- A subsequence of `S₀` avoiding the variable `i` is a subsequence of `Z_i`. -/
theorem sublist_LZ_of_avoid {v i : ℕ} {Y : List Lit} (hY : Y <+ L0 v)
    (havoid : ∀ x ∈ Y, x.1 ≠ i) : Y <+ LZ v i := by
  have h1 : Y.filter (fun x => x.1 ≠ i) = Y := filter_eq_self.mpr fun x hx => by
    simpa using havoid x hx
  have h2 : (L0 v).filter (fun x => x.1 ≠ i) = LZ v i := by
    rw [L0, filter_flatMap, LZ]
    refine flatMap_congr fun k _ => ?_
    by_cases hk : k = i
    · subst hk; simp [pairL]
    · rw [if_neg hk]; simp [pairL, hk]
  rw [← h1, ← h2]
  exact hY.filter _

/-! ### Embeddings into the clause strings -/

theorem LC_eq {v : ℕ} (c : Clause) (hv : 1 ≤ v) :
    LC v c = litL c 0 ++ (range' 1 (v - 1)).flatMap fun k => LR v ++ litL c k := by
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  rw [LC, range_eq_range', range'_succ, flatMap_cons]
  simp only [blk, nil_append, Nat.add_sub_cancel, ite_true]
  congr 1
  refine flatMap_congr fun k hk => ?_
  have : k ≠ 0 := by
    have := (mem_range'.mp hk)
    omega
  rw [blk, if_neg this]

/-- Up to `|ks'|` pieces, each a subsequence of `R`, fit in `|ks'|` blocks. -/
theorem flatMap_sublist_blocks {v : ℕ} {g : ℕ → List Lit} {h : ℕ → List Lit} :
    ∀ {ks ks' : List ℕ}, (∀ k ∈ ks, g k <+ LR v) → ks.length ≤ ks'.length →
      ks.flatMap g <+ ks'.flatMap fun k => LR v ++ h k
  | [], _, _, _ => nil_sublist _
  | _ :: _, [], _, hl => by simp at hl
  | k :: ks, k' :: ks', hg, hl => by
    simp only [flatMap_cons]
    refine Sublist.append ?_ (flatMap_sublist_blocks (fun a ha => hg a (by simp [ha]))
      (by simpa using hl))
    exact (hg k (by simp)).trans (sublist_append_left _ _)

theorem LZ_sublist_LC {v i : ℕ} (c : Clause) (hi : i < v) : LZ v i <+ LC v c := by
  have hv : 1 ≤ v := by omega
  rw [LC_eq c hv, LZ_eq]
  refine Sublist.trans ?_ (sublist_append_right _ _)
  refine flatMap_sublist_blocks (fun k hk => pairL_sublist_LR ?_) ?_
  · simp only [mem_filter, mem_range] at hk
    exact hk.1
  · rw [length_filter_range hi, length_range']

/-- Each literal of the assignment in its own copy of `R`. -/
theorem map_sublist_blocks {v : ℕ} (c : Clause) (f : ℕ → Bool) :
    ∀ {ks : List ℕ}, (∀ k ∈ ks, k < v) →
      ks.map (fun k => (k, f k)) <+ ks.flatMap fun k => LR v ++ litL c k := by
  intro ks hks
  rw [map_eq_flatMap]
  refine flatMap_sublist_blocks (fun k hk => singleton_sublist_of_mem (mem_LR.mpr (hks k hk)))
    le_rfl

/-- A pending literal, then the assignment, when some later variable hits the
clause. -/
theorem cons_map_sublist_blocks {v : ℕ} (c : Clause) (f : ℕ → Bool) :
    ∀ {ks : List ℕ} {y : Lit}, (∀ k ∈ ks, k < v) → y.1 < v →
      (∃ k ∈ ks, c k = some (f k)) →
      y :: ks.map (fun k => (k, f k)) <+ ks.flatMap fun k => LR v ++ litL c k
  | [], _, _, _, ⟨k, hk, _⟩ => by simp at hk
  | k :: ks, y, hks, hy, hhit => by
    simp only [map_cons, flatMap_cons]
    by_cases hck : c k = some (f k)
    · have hlit : litL c k = [(k, f k)] := by simp [litL, hck]
      rw [hlit]
      have e : y :: (k, f k) :: map (fun k => (k, f k)) ks =
          ([y] ++ [(k, f k)]) ++ map (fun k => (k, f k)) ks := rfl
      rw [e]
      refine Sublist.append (Sublist.append (singleton_sublist_of_mem (mem_LR.mpr hy))
        (Sublist.refl _)) ?_
      exact map_sublist_blocks c f fun a ha => hks a (by simp [ha])
    · have hhit' : ∃ k' ∈ ks, c k' = some (f k') := by
        obtain ⟨k', hk', hc⟩ := hhit
        rcases mem_cons.mp hk' with rfl | hk'
        · exact absurd hc hck
        · exact ⟨k', hk', hc⟩
      rw [← singleton_append, append_assoc]
      refine Sublist.append (singleton_sublist_of_mem (mem_LR.mpr hy)) ?_
      exact (cons_map_sublist_blocks c f (fun a ha => hks a (by simp [ha]))
        (hks k (by simp)) hhit').trans (sublist_append_right _ _)

/-- An assignment satisfying the clause `c` is a subsequence of its string. -/
theorem assign_sublist_LC {v : ℕ} (c : Clause) (f : ℕ → Bool) (hv : 1 ≤ v)
    (hhit : ∃ k < v, c k = some (f k)) :
    (range v).map (fun k => (k, f k)) <+ LC v c := by
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  rw [LC_eq c hv, range_eq_range', range'_succ, map_cons]
  simp only [Nat.add_sub_cancel]
  have hks : ∀ k ∈ range' (0 + 1) w, k < w + 1 := fun k hk => by
    have := mem_range'.mp hk
    omega
  by_cases h0 : c 0 = some (f 0)
  · have hlit : litL c 0 = [(0, f 0)] := by simp [litL, h0]
    rw [hlit, ← singleton_append]
    exact Sublist.append (Sublist.refl _) (map_sublist_blocks c f hks)
  · refine Sublist.trans ?_ (sublist_append_right _ _)
    refine cons_map_sublist_blocks c f hks (by simp) ?_
    obtain ⟨k, hk, hc⟩ := hhit
    have hk0 : k ≠ 0 := fun h => h0 (h ▸ hc)
    exact ⟨k, mem_range'.mpr ⟨k - 1, by omega, by omega⟩, hc⟩

theorem assign_sublist_L0 {v : ℕ} (f : ℕ → Bool) :
    (range v).map (fun k => (k, f k)) <+ L0 v := by
  rw [map_eq_flatMap, L0]
  refine flatMap_sublist_flatMap fun k _ => singleton_sublist_of_mem ?_
  cases f k <;> simp [pairL]

/-! ### The counting argument -/

/-- The variables that need a copy of `R` of their own in an embedding of `Y` into
the string of `c`: those with both literals in `Y`, or with a literal in `Y` that
is not the literal of `c`. -/
def need (v : ℕ) (c : Clause) (Y : List Lit) : Finset ℕ :=
  (Finset.range v).filter fun k => ((k, false) ∈ Y ∧ (k, true) ∈ Y) ∨ ∃ p, (k, p) ∈ Y ∧ c k ≠ some p

theorem single_var_of_sublist {v : ℕ} {M : List Lit} (h0 : M <+ L0 v) (hR : M <+ LR v)
    {x y : Lit} (hx : x ∈ M) (hy : y ∈ M) : x.1 = y.1 := by
  have p1 := (pairwise_L0 v).sublist h0
  have p2 := (pairwise_LR v).sublist hR
  have p3 : M.Pairwise fun a b => a.1 = b.1 :=
    (p1.and p2).imp fun h => le_antisymm h.1 h.2
  by_cases hxy : x = y
  · rw [hxy]
  · exact p3.forall (R := fun a b : Lit => a.1 = b.1) hx hy hxy

theorem sublist_LR_or_nil {v : ℕ} (i : ℕ) {M : List Lit}
    (h : M <+ if i = 0 then [] else LR v) : M <+ LR v ∧ (M ≠ [] → 1 ≤ i) := by
  split_ifs at h with hi
  · rw [sublist_nil.mp h]
    exact ⟨nil_sublist _, fun h' => absurd rfl h'⟩
  · exact ⟨h, fun _ => by omega⟩

/-- **The counting argument**: at most `v - 1` variables need a copy of `R`. -/
theorem card_need_le {v : ℕ} {c : Clause} {Y : List Lit} (h0 : Y <+ L0 v) (hC : Y <+ LC v c) :
    (need v c Y).card ≤ v - 1 := by
  rcases Nat.eq_zero_or_pos v with hv0 | hvpos
  · subst hv0
    simp [need]
  rw [LC, flatMap_def] at hC
  obtain ⟨Ys, rfl, hYs⟩ := sublist_flatten_iff.mp hC
  -- split every piece into its part in `R` and its part in the literal
  have hsplit : ∀ i (hi : i < Ys.length), ∃ M A : List Lit, Ys[i] = M ++ A ∧
      M <+ LR v ∧ (M ≠ [] → 1 ≤ i ∧ i < v) ∧ ∀ y ∈ A, y.1 = i ∧ c i = some y.2 := by
    intro i hi
    have hp := hYs i hi
    by_cases hiv : i < v
    · have hget : ((range v).map (blk v c))[i]?.getD [] = blk v c i := by
        simp [hiv]
      rw [hget, blk] at hp
      obtain ⟨M, A, he, hM, hA⟩ := sublist_append_iff.mp hp
      obtain ⟨hM1, hM2⟩ := sublist_LR_or_nil i hM
      refine ⟨M, A, he, hM1, fun hne => ⟨hM2 hne, hiv⟩, fun y hy => ?_⟩
      have := hA.subset hy
      simp only [litL, mem_map, Option.mem_toList] at this
      obtain ⟨p, hp, rfl⟩ := this
      exact ⟨rfl, hp⟩
    · have hget : ((range v).map (blk v c))[i]?.getD [] = [] := by
        simp [hiv]
      rw [hget, sublist_nil] at hp
      exact ⟨[], [], by simp [hp], nil_sublist _, fun h => absurd rfl h, fun y hy => by simp at hy⟩
  choose M A hMA hM hMi hA using hsplit
  have hMsub : ∀ i (hi : i < Ys.length), M i hi <+ L0 v := fun i hi =>
    ((sublist_append_left _ _).trans ((hMA i hi) ▸ sublist_flatten_of_mem (getElem_mem hi))).trans h0
  -- every element of `Y` is in some `M`, or is the literal of the clause
  have hmem : ∀ y ∈ Ys.flatten, (∃ i, ∃ hi : i < Ys.length, y ∈ M i hi) ∨ c y.1 = some y.2 := by
    intro y hy
    obtain ⟨l, hl, hyl⟩ := mem_flatten.mp hy
    obtain ⟨i, hi, rfl⟩ := mem_iff_getElem.mp hl
    rw [hMA i hi, mem_append] at hyl
    rcases hyl with hyl | hyl
    · exact Or.inl ⟨i, hi, hyl⟩
    · obtain ⟨h1, h2⟩ := hA i hi y hyl
      exact Or.inr (h1 ▸ h2)
  have hneed : ∀ k ∈ need v c Ys.flatten, ∃ i, ∃ hi : i < Ys.length, ∃ p, (k, p) ∈ M i hi := by
    intro k hk
    simp only [need, Finset.mem_filter] at hk
    rcases hk.2 with ⟨hf, ht⟩ | ⟨p, hp, hcp⟩
    · rcases hmem _ hf with ⟨i, hi, h⟩ | hcf
      · exact ⟨i, hi, false, h⟩
      · rcases hmem _ ht with ⟨i, hi, h⟩ | hct
        · exact ⟨i, hi, true, h⟩
        · simp only at hcf hct
          rw [hcf] at hct
          simp at hct
    · rcases hmem _ hp with ⟨i, hi, h⟩ | hc
      · exact ⟨i, hi, p, h⟩
      · exact absurd hc hcp
  classical
  let j : ℕ → ℕ := fun k =>
    if h : ∃ i, ∃ hi : i < Ys.length, ∃ p, (k, p) ∈ M i hi then Classical.choose h else 0
  have hj : ∀ k ∈ need v c Ys.flatten, ∃ hi : j k < Ys.length, ∃ p, (k, p) ∈ M (j k) hi := by
    intro k hk
    have h := hneed k hk
    simp only [j, dif_pos h]
    exact Classical.choose_spec h
  have hcard : (need v c Ys.flatten).card ≤ ((Finset.range v).erase 0).card := by
    refine Finset.card_le_card_of_injOn j ?_ ?_
    · intro k hk
      obtain ⟨hi, p, hp⟩ := hj k hk
      have := hMi (j k) hi (ne_nil_of_mem hp)
      simp only [Finset.coe_erase, Finset.coe_range, Set.mem_diff, Set.mem_Iio,
        Set.mem_singleton_iff]
      omega
    · intro k hk k' hk' hjk
      obtain ⟨hi, p, hp⟩ := hj k hk
      obtain ⟨hi', p', hp'⟩ := hj k' hk'
      have hp'' : (k', p') ∈ M (j k) hi := by
        have : M (j k') hi' = M (j k) hi := by simp only [hjk]
        rw [← this]; exact hp'
      exact single_var_of_sublist (hMsub _ hi) (hM _ hi) hp hp''
  rw [Finset.card_erase_of_mem (by simp; omega), Finset.card_range] at hcard
  · exact hcard

/-! ### Transport along `σ` -/

section Sigma

variable {σ : Lit → ℕ}

theorem word_sublist_word_iff (hσ : Function.Injective σ) {l l' : List Lit} :
    word σ l <+ word σ l' ↔ l <+ l' := by
  constructor
  · intro h
    obtain ⟨l'', h1, h2⟩ := sublist_map_iff.mp h
    have := map_injective_iff.mpr hσ h2
    rw [this]
    exact h1
  · exact fun h => h.map σ

theorem sublist_word_iff {X : Str} {l : List Lit} :
    X <+ word σ l ↔ ∃ l', l' <+ l ∧ X = word σ l' :=
  sublist_map_iff

end Sigma

/-! ### The main theorem -/

section Main

variable {v : ℕ} {σ : Lit → ℕ} {Cl : Finset Clause}

theorem mem_S_iff {T : Str} :
    T ∈ (inst v σ Cl).S ↔ T = word σ (L0 v) ∨ ∃ c ∈ Cl, T = word σ (LC v c) := by
  simp only [inst, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (h | ⟨c, hc, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨c, hc, rfl⟩
  · rintro (h | ⟨c, hc, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨c, hc, rfl⟩

theorem common_iff (hσ : Function.Injective σ) {l : List Lit} :
    IsCommonSubseq (inst v σ Cl).S (word σ l) ↔ l <+ L0 v ∧ ∀ c ∈ Cl, l <+ LC v c := by
  constructor
  · intro h
    refine ⟨(word_sublist_word_iff hσ).mp (h _ (mem_S_iff.mpr (Or.inl rfl))), fun c hc => ?_⟩
    exact (word_sublist_word_iff hσ).mp (h _ (mem_S_iff.mpr (Or.inr ⟨c, hc, rfl⟩)))
  · rintro ⟨h0, hc⟩ T hT
    rcases mem_S_iff.mp hT with rfl | ⟨c, hcl, rfl⟩
    · exact (word_sublist_word_iff hσ).mpr h0
    · exact (word_sublist_word_iff hσ).mpr (hc c hcl)

theorem common_word_of_common {X : Str} (h : IsCommonSubseq (inst v σ Cl).S X) :
    ∃ l, X = word σ l := by
  obtain ⟨l, -, rfl⟩ := sublist_word_iff.mp (h _ (mem_S_iff.mpr (Or.inl rfl)))
  exact ⟨l, rfl⟩

theorem LZ_common (hσ : Function.Injective σ) {i : ℕ} (hi : i < v) :
    IsCommonSubseq (inst v σ Cl).S (word σ (LZ v i)) :=
  (common_iff hσ).mpr ⟨LZ_sublist_L0 v i, fun c _ => LZ_sublist_LC c hi⟩

/-- **Lemma 1**: every `Z_i` is an MCS. -/
theorem LZ_isMCS (hσ : Function.Injective σ) (hv : 1 ≤ v)
    (havoid : ∀ k < v, ∀ p, ∃ c ∈ Cl, c k ≠ some p) {i : ℕ} (hi : i < v) :
    IsMCS (inst v σ Cl).S (word σ (LZ v i)) := by
  refine (isMCS_iff_insert _ _).mpr ⟨LZ_common hσ hi, fun P Q a hPQ hcom => ?_⟩
  obtain ⟨Yl, hYl⟩ := common_word_of_common hcom
  have hc := (common_iff hσ).mp (hYl ▸ hcom)
  have hZY : LZ v i <+ Yl := by
    rw [← word_sublist_word_iff hσ, ← hYl, hPQ]
    exact Sublist.append_left (sublist_cons_self a Q) P
  have hlen : Yl.length = 2 * (v - 1) + 1 := by
    have h1 := congrArg List.length hYl
    have h2 := congrArg List.length hPQ
    simp only [word, length_map, length_append, length_cons] at h1 h2
    rw [length_LZ hi] at h2
    omega
  -- `Yl` contains a literal of `i`
  obtain ⟨p, hp⟩ : ∃ p, (i, p) ∈ Yl := by
    by_contra hno
    push Not at hno
    have := (sublist_LZ_of_avoid (i := i) hc.1 fun x hx hxi => hno x.2 (by rw [← hxi]; exact hx)).length_le
    rw [length_LZ hi] at this
    omega
  obtain ⟨c, hcl, hcp⟩ := havoid i hi p
  have hcard := card_need_le hc.1 (hc.2 c hcl)
  have hall : need v c Yl = Finset.range v := by
    refine Finset.filter_true_of_mem fun k hk => ?_
    rw [Finset.mem_range] at hk
    by_cases hki : k = i
    · subst hki
      exact Or.inr ⟨p, hp, hcp⟩
    · exact Or.inl ⟨hZY.subset (mem_LZ hk hki), hZY.subset (mem_LZ hk hki)⟩
  rw [hall, Finset.card_range] at hcard
  omega

theorem Z_isMCS (hσ : Function.Injective σ) (hv : 1 ≤ v)
    (havoid : ∀ k < v, ∀ p, ∃ c ∈ Cl, c k ≠ some p) :
    ∀ X ∈ (inst v σ Cl).Z, IsMCS (inst v σ Cl).S X := by
  intro X hX
  simp only [inst, Finset.mem_image, Finset.mem_range] at hX
  obtain ⟨i, hi, rfl⟩ := hX
  exact LZ_isMCS hσ hv havoid hi

theorem Z_card_le (v : ℕ) (σ : Lit → ℕ) (Cl : Finset Clause) :
    (inst v σ Cl).Z.card ≤ zBoundConst * maxLen (inst v σ Cl).S := by
  have h1 : (inst v σ Cl).Z.card ≤ v := by
    simp only [inst]
    exact Finset.card_image_le.trans (by simp)
  have h2 : (word σ (L0 v)).length ≤ maxLen (inst v σ Cl).S :=
    Finset.le_sup (f := List.length) (mem_S_iff.mpr (Or.inl rfl))
  simp only [word, length_map, length_L0] at h2
  simp only [zBoundConst, one_mul]
  omega

/-- **Lemma 3, first half**: a satisfying assignment gives an MCS outside `Z`. -/
theorem exists_mcs_of_sat (hσ : Function.Injective σ) (hv : 1 ≤ v) {f : ℕ → Bool}
    (hf : ∀ c ∈ Cl, ∃ k < v, c k = some (f k)) :
    ∃ X, IsMCS (inst v σ Cl).S X ∧ X ∉ (inst v σ Cl).Z := by
  let Xl := (range v).map fun k => (k, f k)
  have hcom : IsCommonSubseq (inst v σ Cl).S (word σ Xl) :=
    (common_iff hσ).mpr ⟨assign_sublist_L0 f, fun c hc => assign_sublist_LC c f hv (hf c hc)⟩
  obtain ⟨X, hXX, hX⟩ := exists_mcs_of_common ⟨_, mem_S_iff.mpr (Or.inl rfl)⟩ hcom
  refine ⟨X, hX, fun hXZ => ?_⟩
  simp only [inst, Finset.mem_image, Finset.mem_range] at hXZ
  obtain ⟨i, hi, rfl⟩ := hXZ
  have := (word_sublist_word_iff hσ).mp hXX
  have hmem : (i, f i) ∈ Xl := mem_map.mpr ⟨i, mem_range.mpr hi, rfl⟩
  exact not_mem_LZ (this.subset hmem)

/-- **Lemma 3, second half**: an MCS outside `Z` gives a satisfying assignment. -/
theorem sat_of_mcs (hσ : Function.Injective σ) (hv : 1 ≤ v) {X : Str}
    (hX : IsMCS (inst v σ Cl).S X) (hXZ : X ∉ (inst v σ Cl).Z) :
    ∃ f : ℕ → Bool, ∀ c ∈ Cl, ∃ k < v, c k = some (f k) := by
  obtain ⟨Xl, rfl⟩ := common_word_of_common hX.1
  have hc := (common_iff hσ).mp hX.1
  -- every variable has a literal in `X`
  have hall : ∀ k < v, ∃ p, (k, p) ∈ Xl := by
    intro k hk
    by_contra hno
    push Not at hno
    have hsub : Xl <+ LZ v k :=
      sublist_LZ_of_avoid hc.1 fun x hx hxk => hno x.2 (by rw [← hxk]; exact hx)
    have := hX.2 _ ((word_sublist_word_iff hσ).mpr hsub) (LZ_common hσ hk)
    apply hXZ
    rw [← this]
    simp only [inst, Finset.mem_image, Finset.mem_range]
    exact ⟨k, hk, rfl⟩
  classical
  let f : ℕ → Bool := fun k => if h : ∃ p, (k, p) ∈ Xl then Classical.choose h else false
  have hf : ∀ k < v, (k, f k) ∈ Xl := by
    intro k hk
    have h := hall k hk
    simp only [f, dif_pos h]
    exact Classical.choose_spec h
  refine ⟨f, fun c hcl => ?_⟩
  let Yl := Xl.filter fun x => x.2 = f x.1
  have hY0 : Yl <+ L0 v := filter_sublist.trans hc.1
  have hYC : Yl <+ LC v c := filter_sublist.trans (hc.2 c hcl)
  by_contra hno
  push Not at hno
  have hcard := card_need_le hY0 hYC
  have hneed : need v c Yl = Finset.range v := by
    refine Finset.filter_true_of_mem fun k hk => ?_
    rw [Finset.mem_range] at hk
    refine Or.inr ⟨f k, mem_filter.mpr ⟨hf k hk, by simp⟩, hno k hk⟩
  rw [hneed, Finset.card_range] at hcard
  omega

/-- **The reduction is correct** (Lemmas 1–3 of the paper). -/
theorem isYes_inst_iff (hσ : Function.Injective σ) (hv : 1 ≤ v)
    (havoid : ∀ k < v, ∀ p, ∃ c ∈ Cl, c k ≠ some p) :
    IsYes (inst v σ Cl) ↔ ∃ f : ℕ → Bool, ∀ c ∈ Cl, ∃ k < v, c k = some (f k) := by
  constructor
  · rintro ⟨-, -, X, hX, hXZ⟩
    exact sat_of_mcs hσ hv hX hXZ
  · rintro ⟨f, hf⟩
    exact ⟨Z_isMCS hσ hv havoid, Z_card_le v σ Cl, exists_mcs_of_sat hσ hv hf⟩

end Main

end Concrete
