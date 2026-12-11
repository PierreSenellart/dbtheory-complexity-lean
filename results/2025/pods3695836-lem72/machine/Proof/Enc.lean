import Proof.Graph
import Spec

/-!
# The instance produced by the reduction, and its code

The vertex `u` of the connectivity instance is named by the constant `vc u = 2 ^ (u + 1) - 1`,
whose binary code is `u + 1` ones, and the fresh constant `⊥` is `0 = 2 ^ 0 - 1`. With these
names, the lexicographic order of the codes of the facts is the order in which a program
enumerates them, so the code of the instance (`Spec.enc`) is an explicit word (`outWord`).
-/

namespace Lem72

open Cslib.Complexity Turing.MultiTapeTM

/-- `2 ^ k - 1`, whose binary code is `k` ones. -/
def cst (k : ℕ) : ℕ := 2 ^ k - 1

theorem bits_cst (k : ℕ) : (cst k).bits = List.replicate k true := by
  induction k with
  | zero => simp [cst]
  | succ k ih =>
    have h : cst (k + 1) = Nat.bit true (cst k) := by
      simp only [cst, Nat.bit_true, pow_succ]
      have := Nat.one_le_two_pow (n := k)
      omega
    rw [h, Nat.bits_append_bit _ _ (fun _ => rfl), ih, List.replicate_succ]

theorem cst_injective : Function.Injective cst := by
  intro a b h
  have := congrArg List.length (congrArg Nat.bits h)
  simpa [bits_cst] using this

/-- The name of the vertex `u`. -/
def vc (u : ℕ) : ℕ := cst (u + 1)

theorem vc_injective : Function.Injective vc := fun a b h => by
  have := cst_injective h; omega

theorem vc_ne_zero (u : ℕ) : vc u ≠ 0 := by
  intro h
  have := congrArg List.length (congrArg Nat.bits h)
  simp [vc, bits_cst] at this

/-! ### Words -/

/-- Doubling: the frame of a word without its final `false`. -/
def D (w : List Bool) : List Bool := w.flatMap fun b => [true, b]

@[simp] theorem D_nil : D [] = [] := rfl
@[simp] theorem D_cons (b : Bool) (w : List Bool) : D (b :: w) = true :: b :: D w := rfl
@[simp] theorem D_append (v w : List Bool) : D (v ++ w) = D v ++ D w := List.flatMap_append

theorem frame_eq (w : List Bool) : frame w = D w ++ [false] := rfl

/-- `m` copies of the word `W`, as emitted by a counting loop. -/
def runs (m : ℕ) (W : List Bool) : List Bool := (List.range m).flatMap fun _ => W

@[simp] theorem runs_zero (W : List Bool) : runs 0 W = [] := rfl

theorem runs_succ (m : ℕ) (W : List Bool) : runs (m + 1) W = runs m W ++ W := by
  simp [runs, List.range_succ, List.flatMap_append]

@[simp] theorem D_runs (m : ℕ) (W : List Bool) : D (runs m W) = runs m (D W) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [runs_succ, runs_succ, D_append, ih]

theorem replicate_eq_runs (m : ℕ) (b : Bool) : List.replicate m b = runs m [b] := by
  induction m with
  | zero => rfl
  | succ m ih => rw [runs_succ, ← ih, List.replicate_succ']

theorem flatMap_replicate_eq_runs {α : Type} (m : ℕ) (a : α) (f : α → List Bool) :
    (List.replicate m a).flatMap f = runs m (f a) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [runs_succ, ← ih, List.replicate_succ', List.flatMap_append]; simp

theorem flatMap_filter_eq {α β : Type} (l : List α) (p : α → Bool) (f : α → List β) :
    (l.filter p).flatMap f = l.flatMap fun x => if p x then f x else [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a
    · simp [h, ih]
    · simp [h, ih]

theorem frame_replicate_true (k : ℕ) :
    frame (List.replicate k true) = List.replicate (2 * k) true ++ [false] := by
  rw [frame_eq]
  congr 1
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, D_cons, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by ring,
      List.replicate_succ, List.replicate_succ]

/-! ### The order of the codes -/

theorem lex_replicate {k k' : ℕ} (h : k < k') (r r' : List Bool) :
    List.Lex (· < ·) (List.replicate k true ++ false :: r) (List.replicate k' true ++ false :: r') := by
  induction k generalizing k' with
  | zero =>
    obtain ⟨k', rfl⟩ : ∃ m, k' = m + 1 := ⟨k' - 1, by omega⟩
    exact List.Lex.rel Bool.false_lt_true
  | succ k ih =>
    obtain ⟨k', rfl⟩ : ∃ m, k' = m + 1 := ⟨k' - 1, by omega⟩
    exact List.Lex.cons (ih (by omega))

theorem lex_replicate' {j j' : ℕ} (h : j < j') :
    List.Lex (· < ·) (List.replicate j true) (List.replicate j' true) := by
  induction j generalizing j' with
  | zero =>
    obtain ⟨j', rfl⟩ : ∃ m, j' = m + 1 := ⟨j' - 1, by omega⟩
    exact List.Lex.nil
  | succ j ih =>
    obtain ⟨j', rfl⟩ : ∃ m, j' = m + 1 := ⟨j' - 1, by omega⟩
    exact List.Lex.cons (ih (by omega))

/-- The lexicographic order on pairs of indices. -/
def LexLt (a b : ℕ × ℕ) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

/-- An `R`-fact given by the indices of its constants. -/
def toQuad (x : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ := (cst x.1, cst x.2.1, x.2.2.1, x.2.2.2)

/-- An `S`-fact given by the indices of its constants. -/
def toPair (x : ℕ × ℕ) : ℕ × ℕ := (cst x.1, cst x.2)

theorem encQuad_toQuad (x : ℕ × ℕ × ℕ × ℕ) :
    Spec.encQuad (toQuad x) = List.replicate (2 * x.1) true ++ false ::
      (List.replicate (2 * x.2.1) true ++ false :: (frame x.2.2.1.bits ++ x.2.2.2.bits)) := by
  simp [Spec.encQuad, toQuad, bits_cst, frame_replicate_true]

theorem encPairNat_toPair (x : ℕ × ℕ) :
    Spec.encPairNat (toPair x) = List.replicate (2 * x.1) true ++ false ::
      List.replicate x.2 true := by
  simp [Spec.encPairNat, toPair, bits_cst, frame_replicate_true]

theorem encQuad_lt {x y : ℕ × ℕ × ℕ × ℕ} (h : LexLt (x.1, x.2.1) (y.1, y.2.1)) :
    Spec.encQuad (toQuad x) < Spec.encQuad (toQuad y) := by
  rw [encQuad_toQuad, encQuad_toQuad]
  rcases h with h | ⟨h1, h2⟩
  · simp only at h
    exact lex_replicate (by omega) _ _
  · simp only at h1 h2
    rw [h1]
    exact List.Lex.append_left _ (List.Lex.cons (lex_replicate (by omega) _ _)) _

theorem encPairNat_lt {x y : ℕ × ℕ} (h : LexLt x y) :
    Spec.encPairNat (toPair x) < Spec.encPairNat (toPair y) := by
  rw [encPairNat_toPair, encPairNat_toPair]
  rcases h with h | ⟨h1, h2⟩
  · exact lex_replicate (by omega) _ _
  · rw [h1]
    exact List.Lex.append_left _ (List.Lex.cons (lex_replicate' h2)) _

theorem encFinset_apply {α : Type} (e : α ↪ List Bool) (s : Finset α) :
    Spec.encFinset e s = encList encBits ((s.map e).sort (· ≤ ·)) := rfl

/-- The code of the set of the elements of a list whose codes increase. -/
theorem encFinset_toFinset {α : Type} [DecidableEq α] (e : α ↪ List Bool) (l : List α)
    (hl : (l.map e).Pairwise (· < ·)) :
    Spec.encFinset e l.toFinset = l.flatMap fun x => frame (e x) := by
  classical
  rw [encFinset_apply]
  have h1 : l.toFinset.map e = (l.map e).toFinset := by
    ext x; simp
  have hnd : (l.map e).Nodup := hl.imp ne_of_lt
  rw [h1, (List.toFinset_sort (· ≤ ·) hnd).mpr (hl.imp le_of_lt)]
  show List.flatMap (frame ∘ ⇑encBits) (List.map e l) = _
  rw [List.flatMap_map]
  rfl

/-! ### The instance -/

variable (sn sd tn td : ℕ) (I : STCONInstance)

/-- The `R`-facts, by the indices of their constants, in increasing order of their codes. -/
def rIdx : List (ℕ × ℕ × ℕ × ℕ) :=
  (0, 0, sn, sd) :: (List.range I.n).flatMap fun u =>
    ((List.range I.n).filter (edge I u)).map fun v => (u + 1, v + 1, tn, td)

/-- The `S`-facts, by the indices of their constants, in increasing order of their codes. -/
def sIdx : List (ℕ × ℕ) :=
  (0, 0) :: (List.range I.n).flatMap fun v =>
    ((List.range I.n).filter fun u => edge I u v).map fun u => (v + 1, u + 1)

/-- **The reduction** from directed connectivity: the database `db_M` of the proof of Lemma 7.2
for the bipartite graph `Ev I`, with the target multiset `{{s, (n - 1)#t}}`. -/
def red : Problem.Instance where
  R := ((rIdx sn sd tn td I).map toQuad).toFinset
  S1 := ((sIdx I).map toPair).toFinset
  S2 := ((sIdx I).map toPair).toFinset
  target := (sn, sd) :: List.replicate (I.n - 1) (tn, td)

theorem pairwise_rIdx : (rIdx sn sd tn td I).Pairwise fun x y => LexLt (x.1, x.2.1) (y.1, y.2.1) := by
  unfold rIdx
  rw [List.pairwise_cons]
  refine ⟨?_, ?_⟩
  · intro y hy
    simp only [List.mem_flatMap, List.mem_map] at hy
    obtain ⟨u, -, v, -, rfl⟩ := hy
    left; simp
  rw [List.pairwise_flatMap]
  refine ⟨fun u _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    refine (List.pairwise_lt_range.filter _).imp ?_
    intro a b h
    right; simp [h]
  · refine List.pairwise_lt_range.imp ?_
    intro a b h x hx y hy
    simp only [List.mem_map] at hx hy
    obtain ⟨_, -, rfl⟩ := hx
    obtain ⟨_, -, rfl⟩ := hy
    left; simp [h]

theorem pairwise_sIdx : (sIdx I).Pairwise LexLt := by
  unfold sIdx
  rw [List.pairwise_cons]
  refine ⟨?_, ?_⟩
  · intro y hy
    simp only [List.mem_flatMap, List.mem_map] at hy
    obtain ⟨u, -, v, -, rfl⟩ := hy
    left; simp
  rw [List.pairwise_flatMap]
  refine ⟨fun u _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    refine (List.pairwise_lt_range.filter _).imp ?_
    intro a b h
    right; simp [h]
  · refine List.pairwise_lt_range.imp ?_
    intro a b h x hx y hy
    simp only [List.mem_map] at hx hy
    obtain ⟨_, -, rfl⟩ := hx
    obtain ⟨_, -, rfl⟩ := hy
    left; simp [h]

/-! ### The word written by the reduction -/

/-- The edges, with the roles of the two loop counters exchanged when `swap` holds. -/
def edgeSw (swap : Bool) (i j : ℕ) : Bool := if swap then edge I j i else edge I i j

/-- The word written by a pair of nested loops over the edges. -/
def loopOut (swap : Bool) (W1 W2 W3 W4 : List Bool) : List Bool :=
  (List.range I.n).flatMap fun i => (List.range I.n).flatMap fun j =>
    if edgeSw I swap i j then runs (i + 1) W1 ++ W2 ++ runs (j + 1) W3 ++ W4 else []

/-- The words of the program. -/
def WR0 : List Bool := D (frame (Spec.encQuad (0, 0, sn, sd)))
def W4R : List Bool := [true, true, true, false] ++ D (D (frame tn.bits ++ td.bits)) ++ [true, false]
def WS0 : List Bool := D (frame (Spec.encPairNat (0, 0)))
def Wp (n d : ℕ) : List Bool := frame (Spec.encPairNat (n, d))

/-- The code of the reduced instance, as the program writes it. -/
def outWord : List Bool :=
  WR0 sn sd ++ (loopOut I false (List.replicate 8 true) [true, true, true, false]
      (List.replicate 8 true) (W4R tn td) ++
    ([false] ++ WS0 ++ (loopOut I true (List.replicate 8 true) [true, true, true, false]
      (List.replicate 4 true) [true, false] ++
    ([false] ++ WS0 ++ (loopOut I true (List.replicate 8 true) [true, true, true, false]
      (List.replicate 4 true) [true, false] ++
    ([false] ++ Wp sn sd ++ runs (I.n - 1) (Wp tn td)))))))

theorem D_frame_encQuad (u v : ℕ) :
    D (frame (Spec.encQuad (toQuad (u + 1, v + 1, tn, td)))) =
      runs (u + 1) (List.replicate 8 true) ++ [true, true, true, false] ++
        runs (v + 1) (List.replicate 8 true) ++ W4R tn td := by
  simp only [Spec.encQuad, toQuad, encPair_apply, encNat_apply, bits_cst, frame_eq, D_append,
    replicate_eq_runs, D_runs, D_cons, D_nil, W4R, List.cons_append, List.nil_append,
    List.append_assoc]
  rfl

theorem D_frame_encPairNat (v u : ℕ) :
    D (frame (Spec.encPairNat (toPair (v + 1, u + 1)))) =
      runs (v + 1) (List.replicate 8 true) ++ [true, true, true, false] ++
        runs (u + 1) (List.replicate 4 true) ++ [true, false] := by
  simp only [Spec.encPairNat, toPair, encPair_apply, encNat_apply, bits_cst, frame_eq, D_append,
    replicate_eq_runs, D_runs, D_cons, D_nil, List.cons_append, List.nil_append,
    List.append_assoc]
  rfl

theorem D_flatMap {α : Type} (l : List α) (f : α → List Bool) :
    D (l.flatMap f) = l.flatMap fun x => D (f x) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem frame_encR :
    frame (Spec.encFinset Spec.encQuad (red sn sd tn td I).R) =
      WR0 sn sd ++ loopOut I false (List.replicate 8 true) [true, true, true, false]
        (List.replicate 8 true) (W4R tn td) ++ [false] := by
  have hpw : (((rIdx sn sd tn td I).map toQuad).map Spec.encQuad).Pairwise (· < ·) := by
    rw [List.map_map, List.pairwise_map]
    exact (pairwise_rIdx sn sd tn td I).imp encQuad_lt
  rw [red, encFinset_toFinset _ _ hpw, frame_eq, D_flatMap]
  congr 1
  simp only [rIdx, List.map_cons, List.flatMap_cons, List.map_flatMap, List.map_map,
    List.flatMap_assoc, List.flatMap_map]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · simp [WR0, toQuad, cst]
  · simp only [loopOut, edgeSw, Bool.false_eq_true, ↓reduceIte, flatMap_filter_eq]
    refine List.flatMap_congr fun u _ => List.flatMap_congr fun v _ => ?_
    split_ifs
    · simp only [Function.comp_apply]
      rw [D_frame_encQuad]
    · rfl

theorem frame_encS :
    frame (Spec.encFinset Spec.encPairNat (red sn sd tn td I).S1) =
      WS0 ++ loopOut I true (List.replicate 8 true) [true, true, true, false]
        (List.replicate 4 true) [true, false] ++ [false] := by
  have hpw : (((sIdx I).map toPair).map Spec.encPairNat).Pairwise (· < ·) := by
    rw [List.map_map, List.pairwise_map]
    exact (pairwise_sIdx I).imp encPairNat_lt
  rw [red, encFinset_toFinset _ _ hpw, frame_eq, D_flatMap]
  congr 1
  simp only [sIdx, List.map_cons, List.flatMap_cons, List.map_flatMap, List.map_map,
    List.flatMap_assoc, List.flatMap_map]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · simp [WS0, toPair, cst]
  · simp only [loopOut, edgeSw, ↓reduceIte, flatMap_filter_eq]
    refine List.flatMap_congr fun u _ => List.flatMap_congr fun v _ => ?_
    split_ifs
    · simp only [Function.comp_apply]
      rw [D_frame_encPairNat]
    · rfl

theorem enc_red : Spec.enc (red sn sd tn td I) = outWord sn sd tn td I := by
  have hS2 : (red sn sd tn td I).S2 = (red sn sd tn td I).S1 := rfl
  have hT : encList Spec.encPairNat (red sn sd tn td I).target =
      Wp sn sd ++ runs (I.n - 1) (Wp tn td) := by
    simp only [red, encList_cons, Wp]
    congr 1
    show List.flatMap (frame ∘ ⇑Spec.encPairNat) (List.replicate _ _) = _
    rw [flatMap_replicate_eq_runs]
    rfl
  show frame (Spec.encFinset Spec.encQuad (red sn sd tn td I).R) ++
    (frame (Spec.encFinset Spec.encPairNat (red sn sd tn td I).S1) ++
    (frame (Spec.encFinset Spec.encPairNat (red sn sd tn td I).S2) ++
      encList Spec.encPairNat (red sn sd tn td I).target)) = _
  rw [hS2, frame_encR, frame_encS, hT, outWord]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

end Lem72

namespace Lem72

open Cslib.Complexity

variable (sn sd tn td : ℕ) (I : STCONInstance)

theorem cst_zero : cst 0 = 0 := rfl

theorem red_db : (red sn sd tn td I).db =
    dbOf vc (Ev I) ((sn : ℚ≥0) / (sd : ℚ≥0)) ((tn : ℚ≥0) / (td : ℚ≥0)) := by
  refine DB.ext' ?_ ?_ ?_
  · ext ⟨a, b, q⟩
    simp only [Problem.Instance.db, red, rIdx, dbOf, Ev, List.map_cons, List.toFinset_cons,
      Finset.image_insert, Finset.mem_insert, Finset.mem_image, List.mem_toFinset,
      List.mem_map, List.mem_flatMap, List.mem_filter, List.mem_range, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range, toQuad, cst_zero, Prod.mk.injEq]
    constructor
    · rintro (h | ⟨x, ⟨y, ⟨u, hu, v, ⟨hv, he⟩, rfl⟩, rfl⟩, h⟩)
      · left; exact h
      · obtain ⟨rfl, rfl, rfl⟩ := h
        right; exact ⟨(u, v), ⟨⟨hu, hv⟩, he⟩, rfl, rfl, rfl⟩
    · rintro (h | ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, he⟩, rfl, rfl, rfl⟩)
      · left; exact h
      · right; exact ⟨_, ⟨_, ⟨u, hu, v, ⟨hv, he⟩, rfl⟩, rfl⟩, rfl, rfl, rfl⟩
  all_goals
    ext ⟨a, b⟩
    simp only [Problem.Instance.db, red, sIdx, dbOf, Ev, List.map_cons, List.toFinset_cons,
      Finset.mem_insert, Finset.mem_image, List.mem_toFinset,
      List.mem_map, List.mem_flatMap, List.mem_filter, List.mem_range, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range, toPair, cst_zero, Prod.mk.injEq]
    constructor
    · rintro (h | ⟨x, ⟨v, hv, u, ⟨hu, he⟩, rfl⟩, h⟩)
      · left; exact h
      · obtain ⟨rfl, rfl⟩ := h
        right; exact ⟨(u, v), ⟨⟨hu, hv⟩, he⟩, rfl, rfl⟩
    · rintro (h | ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, he⟩, rfl, rfl⟩)
      · left; exact h
      · right; exact ⟨_, ⟨v, hv, u, ⟨hu, he⟩, rfl⟩, rfl, rfl⟩

theorem red_targetMultiset : (red sn sd tn td I).targetMultiset =
    ((sn : ℚ≥0) / (sd : ℚ≥0)) ::ₘ Multiset.replicate (I.n - 1) ((tn : ℚ≥0) / (td : ℚ≥0)) := by
  simp only [Problem.Instance.targetMultiset, red, List.map_cons, List.map_replicate]
  rw [← Multiset.cons_coe, Multiset.coe_replicate]

theorem red_wellFormed (hsd : sd ≠ 0) (htd : td ≠ 0) : (red sn sd tn td I).WellFormed := by
  constructor
  · intro f hf
    simp only [red, rIdx, List.map_cons, List.toFinset_cons, Finset.mem_insert,
      List.mem_toFinset, List.mem_map, List.mem_flatMap, toQuad] at hf
    rcases hf with rfl | ⟨x, ⟨u, -, v, -, rfl⟩, rfl⟩
    · exact hsd
    · exact htd
  · intro f hf
    simp only [red, List.mem_cons, List.mem_replicate] at hf
    rcases hf with rfl | ⟨-, rfl⟩
    · exact hsd
    · exact htd

end Lem72
