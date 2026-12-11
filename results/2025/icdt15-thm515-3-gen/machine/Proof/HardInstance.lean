import Proof.Gadget
import CslibFrontier.Foundations.Data.List.EraseDupsBy

/-!
# The instance produced by the hardness reduction

From a prenex formula `∃ X ∀ Y M` (blocks `[X, Y]`), we build:

* `qmax`: the Boolean CQ with one variable `0` and one atom `S(0, …, 0)` per symbol of the schema;
* one positive example `P`: the gadget of `M`, the root fact, the two dummy literal facts, and
  both literal facts for each variable of `X` not rebound in `Y`;
* negative examples: `B` (the evaluation structure) and, for each class `K` of symbols, the
  one-element example with all reflexive facts except those with symbol in `K`;
* the candidate `c`: the gadget, the root fact, both dummy literal facts and the positive literal
  of each variable.
-/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedTactic false

namespace Hard

open Problem Cslib.Logic.PL Cslib.Complexity

/-- The tokens of the matrix. -/
def toks (a : PrenexQBF) : List (QBF.Kind × ℕ) := a.matrix.tokens

/-- The first (existential) block. -/
def Xs (a : PrenexQBF) : List ℕ := a.blocks.headD []

/-- The second (universal) block. -/
def Ys (a : PrenexQBF) : List ℕ := a.blocks.tail.headD []

/-- The existential variables not rebound by the universal block, without duplicates. -/
def Xp (a : PrenexQBF) : List ℕ :=
  ((Xs a).filter (fun v => !(Ys a).contains v)).eraseDupsBy (fun x y => decide (x = y))

/-- The positive literal fact of `v`. -/
def litT (v : ℕ) : Atom := (symT v, [ev v, u])
/-- The negative literal fact of `v`. -/
def litF (v : ℕ) : Atom := (symF v, [ev v, u])
/-- The root fact: the formula is false at the root (in `B`). -/
def rootFact : Atom := (0, [nd 0, u])
/-- The positive dummy literal. -/
def dumT : Atom := (1, [dd, u])
/-- The negative dummy literal. -/
def dumF : Atom := (2, [dd, u])

/-- The facts of the positive example. -/
def posFacts (a : PrenexQBF) : List Atom :=
  gadgetOf (toks a) ++ (rootFact :: dumT :: dumF :: (Xp a).flatMap fun v => [litT v, litF v])

/-- The non-node facts of `B`. -/
def bFixed : List Atom := [(0, [0, 0]), (0, [0, 1]), (1, [1, 0]), (1, [1, 1]), (2, [0, 0]), (2, [0, 1])]

/-- The literal facts of `B` for `v`. -/
def bLits (v : ℕ) : List Atom := [(symT v, [1, 0]), (symT v, [1, 1]), (symF v, [0, 0]), (symF v, [0, 1])]

/-- The facts of the negative example `B`. -/
def bFacts (a : PrenexQBF) : List Atom := bNodes (toks a) ++ (bFixed ++ (Xp a).flatMap bLits)

/-- The arity of the symbol of a node. -/
def kindArity (k : QBF.Kind) : ℕ := if k = .and ∨ k = .or then 3 else 2

/-- The schema: every symbol with its arity. -/
def table (a : PrenexQBF) : List (ℕ × ℕ) :=
  (toks a).zipIdx.map (fun t => (symS t.2, kindArity t.1.1)) ++
    ((0, 2) :: (1, 2) :: (2, 2) :: (Xp a).flatMap fun v => [(symT v, 2), (symF v, 2)])

/-- The classes of symbols: one of them must occur in every fitting CQ. -/
def classes (a : PrenexQBF) : List (List ℕ) :=
  [0] :: [1, 2] :: ((List.range (toks a).length).map (fun i => [symS i]) ++
    (Xp a).map fun v => [symT v, symF v])

/-- The atom `S(0, …, 0)`. -/
def zeroAtom (s : ℕ × ℕ) : Atom := (s.1, List.replicate s.2 0)

/-- The one-element negative example of a class. -/
def nFacts (a : PrenexQBF) (K : List ℕ) : List Atom :=
  ((table a).filter fun s => !K.contains s.1).map zeroAtom

/-- The input query. -/
def qmax (a : PrenexQBF) : CQ := ⟨[], (table a).map zeroAtom⟩

/-- The candidate. -/
def cand (a : PrenexQBF) : CQ :=
  ⟨[], gadgetOf (toks a) ++ (rootFact :: dumT :: dumF :: (Xp a).map litT)⟩

/-- The instance produced by the reduction. -/
def red (a : PrenexQBF) : Instance :=
  ⟨qmax a, [⟨posFacts a, []⟩], ⟨bFacts a, []⟩ :: (classes a).map (fun K => ⟨nFacts a K, []⟩),
    cand a⟩

/-! ## Basic facts -/

theorem gadget_eq (a : PrenexQBF) : gadgetOf (toks a) = gad a.matrix 0 :=
  gadgetOf_tokens a.matrix

theorem aligned_root (a : PrenexQBF) : Aligned (toks a) a.matrix 0 :=
  ⟨[], [], by simp [toks], rfl⟩

theorem nodup_Xp (a : PrenexQBF) : (Xp a).Nodup := List.nodup_eraseDupsBy_eq _

theorem mem_Xp {a : PrenexQBF} {v : ℕ} : v ∈ Xp a ↔ v ∈ Xs a ∧ v ∉ Ys a := by
  simp [Xp, List.mem_eraseDupsBy_eq]

theorem length_gad (φ : QBF ℕ) (o : ℕ) : (gad φ o).length = φ.tokens.length := by
  have := congrArg List.length (map_fst_gad φ o)
  simpa using this

theorem fst_mem_gad {φ : QBF ℕ} {o : ℕ} {α : Atom} (h : α ∈ gad φ o) :
    ∃ i, o ≤ i ∧ i < o + φ.tokens.length ∧ α.1 = symS i := by
  have : α.1 ∈ (gad φ o).map Prod.fst := List.mem_map_of_mem h
  rw [map_fst_gad] at this
  obtain ⟨i, hi, he⟩ := List.mem_map.mp this
  rw [List.mem_range'_1] at hi
  exact ⟨i, hi.1, hi.2, he.symm⟩

/-- The arity of a gadget fact is the arity of its node. -/
theorem arity_gad {T : List (QBF.Kind × ℕ)} :
    ∀ (φ : QBF ℕ) (o : ℕ), Aligned T φ o → ∀ α ∈ gad φ o,
      ∃ i t, α.1 = symS i ∧ T[i]? = some t ∧ α.2.length = kindArity t.1 := by
  intro φ
  induction φ with
  | var v =>
    intro o hal α hα
    simp only [gad, List.mem_singleton] at hα; subst hα
    have hh := hal.head; simp only [QBF.tokens, List.head?_cons] at hh
    exact ⟨o, _, rfl, hh, by simp [kindArity]⟩
  | top =>
    intro o hal α hα
    simp only [gad, List.mem_singleton] at hα; subst hα
    have hh := hal.head; simp only [QBF.tokens, List.head?_cons] at hh
    exact ⟨o, _, rfl, hh, by simp [kindArity]⟩
  | bot =>
    intro o hal α hα
    simp only [gad, List.mem_singleton] at hα; subst hα
    have hh := hal.head; simp only [QBF.tokens, List.head?_cons] at hh
    exact ⟨o, _, rfl, hh, by simp [kindArity]⟩
  | not φ ih =>
    intro o hal α hα
    simp only [gad, List.mem_cons] at hα
    rcases hα with rfl | hα
    · have hh := hal.head; simp only [QBF.tokens, List.head?_cons] at hh
      exact ⟨o, _, rfl, hh, by simp [kindArity]⟩
    · exact ih _ hal.not α hα
  | and φ ψ ihφ ihψ =>
    intro o hal α hα
    simp only [gad, List.mem_cons, List.mem_append] at hα
    rcases hα with rfl | hα | hα
    · have hh := hal.head; simp only [QBF.tokens, List.head?_cons] at hh
      exact ⟨o, _, rfl, hh, by simp [kindArity]⟩
    · exact ihφ _ hal.and_left α hα
    · exact ihψ _ hal.and_right α hα
  | or φ ψ ihφ ihψ =>
    intro o hal α hα
    simp only [gad, List.mem_cons, List.mem_append] at hα
    rcases hα with rfl | hα | hα
    · have hh := hal.head; simp only [QBF.tokens, List.head?_cons] at hh
      exact ⟨o, _, rfl, hh, by simp [kindArity]⟩
    · exact ihφ _ hal.or_left α hα
    · exact ihψ _ hal.or_right α hα
  | ex v φ ih =>
    intro o hal α hα
    simp only [gad, List.mem_cons] at hα
    rcases hα with rfl | hα
    · have hh := hal.head
      simp only [QBF.tokens, List.head?_cons] at hh
      exact ⟨o, _, rfl, hh, by simp [kindArity]⟩
    · obtain ⟨pre, post, hT, hl⟩ := hal
      exact ih _ ⟨pre ++ [(.ex, v)], post, by simp [hT, QBF.tokens], by simp [hl]⟩ α hα
  | all v φ ih =>
    intro o hal α hα
    simp only [gad, List.mem_cons] at hα
    rcases hα with rfl | hα
    · have hh := hal.head
      simp only [QBF.tokens, List.head?_cons] at hh
      exact ⟨o, _, rfl, hh, by simp [kindArity]⟩
    · obtain ⟨pre, post, hT, hl⟩ := hal
      exact ih _ ⟨pre ++ [(.all, v)], post, by simp [hT, QBF.tokens], by simp [hl]⟩ α hα

theorem length_of_mem_kindTuples {k : QBF.Kind} {l : List ℕ} (h : l ∈ kindTuples k) :
    l.length = kindArity k := by
  cases k <;> simp [kindTuples, kindArity] at h ⊢ <;> rcases h with rfl | rfl | rfl | rfl <;> rfl

theorem mem_table_symS {a : PrenexQBF} {i : ℕ} {t : QBF.Kind × ℕ} (h : (toks a)[i]? = some t) :
    (symS i, kindArity t.1) ∈ table a := by
  simp only [table, List.mem_append, List.mem_map]
  exact Or.inl ⟨(t, i), List.mem_zipIdx_iff_getElem?.mpr h, rfl⟩

theorem mem_annotated_red {a : PrenexQBF} {α : Atom} :
    α ∈ annotatedAtoms (red a) ↔ α ∈ (qmax a).body ∨ α ∈ posFacts a ∨ α ∈ bFacts a ∨
      ∃ K ∈ classes a, α ∈ nFacts a K := by
  simp [annotatedAtoms, red]

theorem mem_table_T {a : PrenexQBF} {v : ℕ} (hv : v ∈ Xp a) : (symT v, 2) ∈ table a := by
  simp only [table, List.mem_append, List.mem_cons, List.mem_flatMap]
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv, by simp⟩)))

theorem mem_table_F {a : PrenexQBF} {v : ℕ} (hv : v ∈ Xp a) : (symF v, 2) ∈ table a := by
  simp only [table, List.mem_append, List.mem_cons, List.mem_flatMap]
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv, by simp⟩)))

theorem mem_table_fixed {a : PrenexQBF} {s : ℕ} (hs : s = 0 ∨ s = 1 ∨ s = 2) :
    (s, 2) ∈ table a := by
  simp only [table, List.mem_append, List.mem_cons, Prod.mk.injEq, and_true]
  rcases hs with rfl | rfl | rfl <;> simp

/-- Every annotated atom has its symbol and arity in the table. -/
theorem mem_table_of_mem_annotated (a : PrenexQBF) :
    ∀ α ∈ annotatedAtoms (red a), (α.1, α.2.length) ∈ table a := by
  intro α hα
  rcases mem_annotated_red.mp hα with hα | hα | hα | ⟨K, -, hα⟩
  · simp only [qmax, List.mem_map] at hα
    obtain ⟨s, hs, rfl⟩ := hα
    simpa [zeroAtom] using hs
  · simp only [posFacts, gadget_eq, List.mem_append, List.mem_cons, List.mem_flatMap] at hα
    rcases hα with hα | rfl | rfl | rfl | ⟨v, hv, hα⟩
    · obtain ⟨i, t, h1, h2, h3⟩ := arity_gad _ _ (aligned_root a) α hα
      rw [h1, h3]; exact mem_table_symS h2
    · exact mem_table_fixed (by simp [rootFact])
    · exact mem_table_fixed (by simp [dumT])
    · exact mem_table_fixed (by simp [dumF])
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hα
      rcases hα with rfl | rfl
      · exact mem_table_T hv
      · exact mem_table_F hv
  · simp only [bFacts, List.mem_append, List.mem_flatMap] at hα
    rcases hα with hα | hα | ⟨v, hv, hα⟩
    · obtain ⟨i, hi, hs⟩ := fst_mem_bNodes hα
      obtain ⟨α1, α2⟩ := α
      simp only at hs; subst hs
      obtain ⟨t, ht, hl⟩ := mem_bNodes.mp hα
      rw [length_of_mem_kindTuples hl]; exact mem_table_symS ht
    · simp only [bFixed, List.mem_cons, List.not_mem_nil, or_false] at hα
      rcases hα with rfl | rfl | rfl | rfl | rfl | rfl <;> exact mem_table_fixed (by simp)
    · simp only [bLits, List.mem_cons, List.not_mem_nil, or_false] at hα
      rcases hα with rfl | rfl | rfl | rfl
      · exact mem_table_T hv
      · exact mem_table_T hv
      · exact mem_table_F hv
      · exact mem_table_F hv
  · simp only [nFacts, List.mem_map, List.mem_filter] at hα
    obtain ⟨s, ⟨hs, -⟩, rfl⟩ := hα
    simpa [zeroAtom] using hs

theorem schema_subset_table (a : PrenexQBF) : ∀ s ∈ schema (red a), s ∈ table a := by
  intro s hs
  simp only [schema, List.mem_map] at hs
  obtain ⟨α, hα, rfl⟩ := hs
  exact mem_table_of_mem_annotated a α hα

/-- The class of a symbol. -/
def cl (s : ℕ) : List ℕ :=
  if s = 0 then [0] else if s = 1 ∨ s = 2 then [1, 2]
  else if s % 3 = 0 then [s] else if s % 3 = 1 then [s, s + 1] else [s - 1, s]

theorem cl_symS (i : ℕ) : cl (symS i) = [symS i] := by
  unfold cl symS; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem cl_symT (v : ℕ) : cl (symT v) = [symT v, symF v] := by
  unfold cl symT symF
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem cl_symF (v : ℕ) : cl (symF v) = [symT v, symF v] := by
  unfold cl symT symF
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp only [List.cons.injEq, and_true]; omega

theorem cl_eq_of_mem_classes {a : PrenexQBF} {K : List ℕ} (hK : K ∈ classes a) :
    ∀ s ∈ K, cl s = K := by
  simp only [classes, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hK
  rcases hK with rfl | rfl | ⟨i, -, rfl⟩ | ⟨v, -, rfl⟩
  · simp [cl]
  · simp [cl]
  · simp only [List.mem_singleton, forall_eq]; exact cl_symS i
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨cl_symT v, cl_symF v⟩

theorem classes_disjoint {a : PrenexQBF} {K K' : List ℕ} (hK : K ∈ classes a)
    (hK' : K' ∈ classes a) {s : ℕ} (hs : s ∈ K) (hs' : s ∈ K') : K = K' := by
  rw [← cl_eq_of_mem_classes hK s hs, cl_eq_of_mem_classes hK' s hs']

theorem nodup_classes (a : PrenexQBF) : (classes a).Nodup := by
  simp only [classes]
  refine List.Nodup.cons ?_ (List.Nodup.cons ?_ ?_)
  · simp [symS, symT]
  · simp only [List.mem_append, List.mem_map, List.mem_range, not_or, not_exists, not_and]
    refine ⟨fun i _ h => ?_, fun v _ h => ?_⟩
    · simp [symS] at h
    · simp [symT] at h; try omega
  · refine List.Nodup.append ?_ ?_ ?_
    · exact (List.nodup_range).map (fun i j h => by simpa [symS_injective.eq_iff] using h)
    · exact (nodup_Xp a).map (fun i j h => by simp [symT_injective.eq_iff] at h; exact h.1)
    · simp only [List.disjoint_left, List.mem_map, List.mem_range, not_exists, not_and]
      rintro _ ⟨i, -, rfl⟩ v _ h
      simp [symS, symT] at h; try omega

theorem length_classes (a : PrenexQBF) :
    (classes a).length = (toks a).length + (Xp a).length + 2 := by
  simp [classes]; try omega

/-! ## Rigidity -/

/-- A set of facts whose symbols are pairwise distinct is rigid: a homomorphism into a
subset is the identity on facts, so the subset is everything. -/
theorem eq_of_isHom_of_nodup {J C : Finset Atom} {a b : List ℕ} {h : ℕ → ℕ}
    (hsym : ∀ α ∈ J, ∀ β ∈ J, α.1 = β.1 → α = β) (hCJ : C ⊆ J) (hh : IsHom h J a C b) :
    C = J := by
  refine Finset.Subset.antisymm hCJ fun α hα => ?_
  have h1 := hh.1 α hα
  have := hsym _ (hCJ h1) α hα (by simp)
  rwa [this] at h1

theorem sym_unique_of_nodup {l : List Atom} (hl : (l.map Prod.fst).Nodup) :
    ∀ α ∈ l.toFinset, ∀ β ∈ l.toFinset, α.1 = β.1 → α = β := by
  intro α hα β hβ he
  rw [List.mem_toFinset] at hα hβ
  exact List.inj_on_of_nodup_map hl hα hβ he

theorem nodup_map_fst_table (a : PrenexQBF) : ((table a).map Prod.fst).Nodup := by
  simp only [table, List.map_append, List.map_map, List.map_cons, List.map_flatMap]
  have h1 : ((toks a).zipIdx.map (Prod.fst ∘ fun t => (symS t.2, kindArity t.1.1))) =
      (List.range (toks a).length).map symS := by
    rw [show (Prod.fst ∘ fun t : (QBF.Kind × ℕ) × ℕ => (symS t.2, kindArity t.1.1)) =
      symS ∘ Prod.snd from rfl, ← List.map_map, List.zipIdx_map_snd, List.range_eq_range']
  rw [h1]
  refine List.Nodup.append ((List.nodup_range).map symS_injective) ?_ ?_
  · refine List.Nodup.cons ?_ (List.Nodup.cons ?_ (List.Nodup.cons ?_ ?_))
    · simp [symT, symF]
    · simp [symT, symF]
    · simp [symT, symF]; try (intro v _; omega)
    · rw [List.nodup_flatMap]
      refine ⟨fun v _ => by simp [symT, symF], ?_⟩
      refine (nodup_Xp a).pairwise_of_forall_ne fun v _ w _ hvw => ?_
      simp only [Function.onFun, List.map_cons, List.map_nil, List.disjoint_cons_left,
        List.mem_cons, List.not_mem_nil, or_false, List.disjoint_nil_left, and_true, not_or]
      simp only [symT, symF]; omega
  · simp only [List.disjoint_left, List.mem_map, List.mem_range, List.mem_cons,
      List.mem_flatMap, List.map_cons, List.map_nil, List.not_mem_nil, or_false]
    rintro _ ⟨i, -, rfl⟩ h
    simp only [symS, symT, symF] at h
    omega

theorem nodup_map_fst_cand (a : PrenexQBF) : ((cand a).body.map Prod.fst).Nodup := by
  simp only [cand, gadget_eq, List.map_append, map_fst_gad, List.map_cons, List.map_map]
  refine List.Nodup.append ((List.nodup_range').map symS_injective) ?_ ?_
  · refine List.Nodup.cons ?_ (List.Nodup.cons ?_ (List.Nodup.cons ?_ ?_))
    · simp [rootFact, dumT, dumF, litT, symT]
    · simp [dumT, dumF, litT, symT]
    · simp [dumF, litT, symT]; try (intro v _; omega)
    · exact (nodup_Xp a).map (fun v w h => by simpa [litT, symT] using h)
  · simp only [List.disjoint_left, List.mem_map, List.mem_range'_1, List.mem_cons]
    rintro _ ⟨i, -, rfl⟩ h
    simp only [rootFact, dumT, dumF, Function.comp_apply, litT, symS, symT] at h
    rcases h with h | h | h | ⟨v, -, h⟩ <;> omega

end Hard
