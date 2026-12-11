import Proof.Interp

/-!
# The interpreted structure is the tree of the instance

Node by node, the children of a node of the interpreted structure are those of the
corresponding node of the tree of the instance `instOf` (filled by combs over padded tuples).
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Proof

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

noncomputable section

open Classical

namespace KSetup

variable {L : FirstOrder.Language.{0, 0}} [L.IsRelational] (S : KSetup L)
variable {A : Type} [L.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-! ## Sorted lists -/

omit [L.IsRelational] in
theorem sort_eq_of {α : Type} [LinearOrder α] (s : Finset α) (l : List α)
    (hl : l.Pairwise (· < ·)) (hmem : ∀ a, a ∈ l ↔ a ∈ s) : s.sort (· ≤ ·) = l := by
  have hnd : l.Nodup := hl.imp ne_of_lt
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ hab hba => le_antisymm hab hba)
    (Finset.pairwise_sort _ _) (hl.imp le_of_lt) ?_
  rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnd]
  intro a
  rw [Finset.mem_sort, hmem]

theorem pairwise_sort_lt {α : Type} [LinearOrder α] (s : Finset α) :
    (s.sort (· ≤ ·)).Pairwise (· < ·) := by
  have h1 := Finset.pairwise_sort s (· ≤ ·)
  have h2 := Finset.sort_nodup s (· ≤ ·)
  rw [List.nodup_iff_pairwise_ne] at h2
  exact (h1.and h2).imp fun h => lt_of_le_of_ne h.1 h.2

/-! ## Least element and padded tuples -/

/-- The least element. -/
def botA : A := Finset.univ.min' Finset.univ_nonempty

theorem botA_le (a : A) : botA ≤ a := Finset.min'_le _ _ (Finset.mem_univ a)

theorem le_all_iff (a : A) : (∀ w, a ≤ w) ↔ a = botA :=
  ⟨fun h => le_antisymm (h _) (botA_le a), fun h w => h ▸ botA_le w⟩

theorem lowB_iff (m : ℕ) (x : Fin S.dim → A) :
    S.lowB m x ↔ ∀ c : Fin S.dim, m ≤ c.1 → x c = botA := by
  simp only [lowB, le_all_iff]

/-- The constant tuple of least elements. -/
def minTup : Fin S.dim → A := fun _ => botA

theorem lowB_minTup (m : ℕ) : S.lowB m (S.minTup (A := A)) := by
  rw [lowB_iff]; intro _ _; rfl

theorem lowB_zero_iff (x : Fin S.dim → A) : S.lowB 0 x ↔ x = S.minTup := by
  rw [lowB_iff]
  exact ⟨fun h => funext fun c => h c (Nat.zero_le _), fun h c _ => by rw [h]; rfl⟩

theorem minTup_le (x : Fin S.dim → A) : toLex (S.minTup (A := A)) ≤ toLex x := by
  rcases eq_or_ne (S.minTup (A := A)) x with h | h
  · rw [h]
  · apply le_of_lt
    obtain ⟨i, hi⟩ : ∃ i, S.minTup i ≠ x i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Pi.lex_lt_of_lt (r := (· < ·)) wellFounded_lt
      (lt_of_le_of_ne (fun j => botA_le (x j)) h)

/-! ## Combs over padded tuples -/

/-- The tuples whose coordinates from `k` on are least. -/
def uSet (k : ℕ) : Finset (Lex (Fin S.dim → A)) :=
  Finset.univ.filter fun z => S.lowB k (ofLex z)

theorem mem_uSet (k : ℕ) (z : Lex (Fin S.dim → A)) : z ∈ S.uSet k ↔ S.lowB k (ofLex z) := by
  simp [uSet]

/-- The value of a padded tuple. -/
def uVal (k : ℕ) (z : Lex (Fin S.dim → A)) : List ℕ := List.ofFn (valOf ∘ S.tup k (ofLex z))

/-- The relation of a hole, on padded tuples. -/
def uP (k : ℕ) (R : (newLang L).Relations k) (z : Lex (Fin S.dim → A)) : Prop :=
  holeP R (S.tup k (ofLex z))

/-- The tuples of `uSet k` from `x` on, in order. -/
def fromU (k : ℕ) (x : Fin S.dim → A) : List (Lex (Fin S.dim → A)) :=
  ((S.uSet k).filter (toLex x ≤ ·)).sort (· ≤ ·)

/-- The comb filling a hole. -/
def fillS : Hole L → Expr
  | ⟨k, R⟩ => if k ≤ S.K then combG k (S.uP k R) (S.uVal k) (S.fromU k (S.minTup (A := A)))
      else combG k (fun a => holeP R a) (fun a => List.ofFn (valOf ∘ a))
        (Finset.univ : Finset (Fin k → A)).toList

/-- A `k`-tuple padded with least elements. -/
def pad (k : ℕ) (a : Fin k → A) : Fin S.dim → A :=
  fun c => if h : c.1 < k then a ⟨c.1, h⟩ else botA

theorem tup_pad (k : ℕ) (hk : k ≤ S.K) (a : Fin k → A) : S.tup k (S.pad k a) = a := by
  funext j
  have hj : j.1 < S.dim := Nat.lt_of_lt_of_le j.2 (Nat.le_succ_of_le hk)
  simp [tup, get, hj, pad]

theorem lowB_pad (k : ℕ) (a : Fin k → A) : S.lowB k (S.pad k a) := by
  rw [lowB_iff]; intro c hc; simp [pad, not_lt.mpr hc]

theorem fromU_minTup (k : ℕ) : S.fromU k (S.minTup (A := A)) = (S.uSet k).sort (· ≤ ·) := by
  simp only [fromU]
  congr 1
  ext z
  simp only [Finset.mem_filter]
  exact ⟨fun h => h.1, fun h => ⟨h, S.minTup_le (ofLex z)⟩⟩

theorem fillOK_fillS : FillOK (valOf (A := A)) (S.fillS (A := A)) where
  sem k R lam D c := by
    simp only [fillS]
    split_ifs with hk
    · rw [mem_sem_combG, fromU_minTup]
      simp only [Finset.mem_sort, mem_uSet, uP, uVal]
      constructor
      · rintro ⟨z, -, hP, rfl⟩; exact ⟨_, rfl, hP⟩
      · rintro ⟨a, rfl, hP⟩
        refine ⟨toLex (S.pad k a), S.lowB_pad k a, ?_, ?_⟩
        · simp only [ofLex_toLex, S.tup_pad k hk]; exact hP
        · simp only [ofLex_toLex, S.tup_pad k hk]
    · rw [mem_sem_combG]
      simp only [Finset.mem_toList, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, hP, rfl⟩; exact ⟨a, rfl, hP⟩
      · rintro ⟨a, rfl, hP⟩; exact ⟨a, hP, rfl⟩
  arity k R x := by
    simp only [fillS]
    split_ifs
    · exact arity_combG _ _ _ (fun _ => by simp [uVal]) x _
    · exact arity_combG _ _ _ (fun _ => by simp) x _
  noExt h := by
    obtain ⟨k, R⟩ := h
    simp only [fillS]; split_ifs <;> exact noExt_combG _ _ _ _

theorem idxLe_fillS (B : ℕ) (h : Hole L) : IdxLe B (S.fillS (A := A) h) := by
  obtain ⟨k, R⟩ := h
  simp only [fillS]; split_ifs <;> exact idxLe_combG _ _ _ _ _

/-! ## The successor in a comb -/

/-- The next tuple of `uSet k` after `x`. -/
def nextU (k : ℕ) (x : Fin S.dim → A) : Option (Fin S.dim → A) :=
  if h : ((S.uSet k).filter (toLex x < ·)).Nonempty then some (ofLex (((S.uSet k).filter
    (toLex x < ·)).min' h)) else none

theorem nextU_some_iff (k : ℕ) (x y : Fin S.dim → A) (hy : S.lowB k y) :
    S.nextU k x = some y ↔
      toLex x < toLex y ∧ ∀ z, S.lowB k z → ¬ (toLex x < toLex z ∧ toLex z < toLex y) := by
  simp only [nextU]
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      have hm := Finset.min'_mem _ h
      simp only [Finset.mem_filter] at hm
      refine ⟨by simpa using hm.2, fun z hz ⟨h1, h2⟩ => ?_⟩
      have := Finset.min'_le _ (toLex z) (Finset.mem_filter.mpr ⟨(S.mem_uSet k _).mpr hz, h1⟩)
      exact lt_irrefl _ (lt_of_lt_of_le h2 this)
    · rintro ⟨h1, h2⟩
      suffices hs : ((S.uSet k).filter (toLex x < ·)).min' h = toLex y by rw [hs]; rfl
      apply le_antisymm
      · exact Finset.min'_le _ (toLex y) (Finset.mem_filter.mpr ⟨(S.mem_uSet k _).mpr hy, h1⟩)
      · by_contra hlt
        have hlt := not_le.mp hlt
        have hm := Finset.min'_mem _ h
        simp only [Finset.mem_filter, mem_uSet] at hm
        exact h2 (ofLex _) hm.1 ⟨hm.2, hlt⟩
  · simp only [reduceCtorEq, false_iff, not_and, not_forall, not_not]
    intro h1
    exact absurd ⟨toLex y, by simp [mem_uSet, hy, h1]⟩ h

theorem nextU_none_iff (k : ℕ) (x : Fin S.dim → A) :
    S.nextU k x = none ↔ ∀ z, S.lowB k z → ¬ toLex x < toLex z := by
  simp only [nextU]
  split_ifs with h
  · simp only [reduceCtorEq, false_iff, not_forall, not_not]
    obtain ⟨z, hz⟩ := h
    simp only [Finset.mem_filter, mem_uSet] at hz
    exact ⟨ofLex z, hz.1, hz.2⟩
  · simp only [true_iff]
    intro z hz hlt
    exact h ⟨toLex z, by simp [mem_uSet, hz, hlt]⟩

theorem lowB_of_nextU (k : ℕ) (x y : Fin S.dim → A) (h : S.nextU k x = some y) :
    S.lowB k y := by
  simp only [nextU] at h
  split_ifs at h with hn
  simp only [Option.some.injEq] at h
  subst h
  have hm := Finset.min'_mem _ hn
  simp only [Finset.mem_filter, mem_uSet] at hm
  exact hm.1

theorem lt_of_nextU (k : ℕ) (x y : Fin S.dim → A) (h : S.nextU k x = some y) :
    toLex x < toLex y :=
  ((S.nextU_some_iff k x y (S.lowB_of_nextU k x y h)).mp h).1

theorem fromU_cons (k : ℕ) (x : Fin S.dim → A) (hx : S.lowB k x) :
    S.fromU k x = toLex x :: (match S.nextU k x with
      | some y => S.fromU k y
      | none => []) := by
  rw [fromU]
  cases hn : S.nextU k x with
  | none =>
    rw [nextU_none_iff] at hn
    apply sort_eq_of
    · simp
    · intro z
      simp only [List.mem_singleton, Finset.mem_filter, mem_uSet]
      constructor
      · rintro rfl; exact ⟨hx, le_rfl⟩
      · rintro ⟨hz, hle⟩
        rcases eq_or_lt_of_le hle with h | h
        · exact h.symm
        · exact absurd h (hn _ hz)
  | some y =>
    have hy := S.lowB_of_nextU k x y hn
    have hxy := (S.nextU_some_iff k x y hy).mp hn
    apply sort_eq_of
    · refine List.Pairwise.cons (fun z hz => ?_) (pairwise_sort_lt _)
      simp only [fromU, Finset.mem_sort, Finset.mem_filter] at hz
      exact lt_of_lt_of_le hxy.1 hz.2
    · intro z
      simp only [List.mem_cons, fromU, Finset.mem_sort, Finset.mem_filter, mem_uSet]
      constructor
      · rintro (rfl | ⟨hz, hle⟩)
        · exact ⟨hx, le_rfl⟩
        · exact ⟨hz, (lt_of_lt_of_le hxy.1 hle).le⟩
      · rintro ⟨hz, hle⟩
        rcases eq_or_lt_of_le hle with h | h
        · left; exact h.symm
        · right
          refine ⟨hz, ?_⟩
          by_contra hc
          exact hxy.2 (ofLex z) hz ⟨h, not_le.mp hc⟩

/-! ## Raw nodes -/

/-- Raw nodes: address, kind, tuple. -/
abbrev Raw (A : Type) : Type := List ℕ × Kind S.K × (Fin S.dim → A)

/-- The kind of the root of a subtree of the template. -/
def kOf : HRT (Hole L) → Kind S.K
  | .node _ _ => .T
  | .hole _ => .U

/-- The indices below `k`. -/
def kList (k : ℕ) : List (Fin S.K) :=
  List.ofFn fun j : Fin (min k S.K) => (⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.min_le_right _ _)⟩ : Fin S.K)

/-- The coordinate of the bits. -/
def coordK (p : List ℕ) : Fin S.dim := ⟨S.arAt p, S.arAt_lt_dim p⟩

/-- The relation of the hole at `p` holds of `x`. -/
def uPAt (p : List ℕ) (x : Fin S.dim → A) : Prop :=
  match S.holeAt p with
  | some h => holeP h.2 (S.tup h.1 x)
  | none => False

/-- **The children** of a raw node. -/
def chR (p : List ℕ) (κ : Kind S.K) (x : Fin S.dim → A) : List (S.Raw A) :=
  match κ with
  | .T => match S.nodeAt p with
    | some (_, cs) => (List.finRange cs.length).map fun i => (p ++ [i.1], S.kOf cs[i], S.minTup)
    | none => []
  | .U => [match S.nextU (S.arAt p) x with
            | some y => (p, .U, y)
            | none => (p, .XD, S.minTup),
           if S.uPAt p x then (p, .C, x) else (p, .ED, x)]
  | .C => (S.kList (S.arAt p)).map fun i => (p, .CN i, x)
  | .CN i => ((Finset.univ.filter (· ≤ S.get x i)).sort (· ≤ ·)).map fun b =>
      (p, .CB i, Function.update x (S.coordK p) b)
  | .CB _ => []
  | .ED => [(p, .EC 0, x), (p, .EC 1, x)]
  | .EC j => (S.kList (S.arAt p)).map fun i => (p, .ECN j i, x)
  | .ECN _ _ => []
  | .XD => [(p, .XC 0, x), (p, .XC 1, x)]
  | .XC j => (S.kList (S.arAt p)).map fun i => (p, .XCN j i, x)
  | .XCN _ _ => []

/-- The tree filling the holes. -/
def gS : Hole L → RT := gOf (nB := S.nB) (S.fillS (A := A))

/-- **The tree** of a raw node. -/
def τR (p : List ℕ) (κ : Kind S.K) (x : Fin S.dim → A) : RT :=
  match κ with
  | .T => match S.T.sub p with
    | some t => t.fill (S.gS (A := A))
    | none => .node .inst []
  | κ => match S.holeAt p with
    | none => .node .inst []
    | some h => match κ with
      | .U => exprRT (capB S.nB) (combG h.1 (S.uP h.1 h.2) (S.uVal h.1) (S.fromU h.1 x))
      | .C => .node .const ((S.uVal h.1 (toLex x)).map numRT)
      | .CN i => numRT (valOf (S.get x i))
      | .CB _ => .node .b1 []
      | .ED => exprRT (capB S.nB) (emptyE h.1)
      | .XD => exprRT (capB S.nB) (emptyE h.1)
      | .EC _ => .node .const (List.replicate h.1 (numRT 0))
      | .XC _ => .node .const (List.replicate h.1 (numRT 0))
      | .ECN _ _ => numRT 0
      | .XCN _ _ => numRT 0
      | .T => .node .inst []

/-- The sort key of a raw node. -/
def rkey (r : S.Raw A) : (List ℕ ×ₗ (ℕ ×ₗ ℕ ×ₗ ℕ)) ×ₗ Lex (Fin S.dim → A) :=
  toLex (toLex (r.1, r.2.1.key), toLex r.2.2)

/-- Validity of a raw node. -/
def ValidR (r : S.Raw A) : Prop := (S.T.sub r.1).isSome ∧ S.domR r.1 r.2.1 r.2.2

/-- The root. -/
def rootR : S.Raw A := ([], .T, S.minTup)

/-! ### Validity -/

theorem nodeAt_eq (p : List ℕ) (t : Tok) (cs : List (HRT (Hole L))) :
    S.nodeAt p = some (t, cs) ↔ S.T.sub p = some (.node t cs) := by
  unfold nodeAt
  split <;> simp_all

theorem holeAt_eq (p : List ℕ) (h : Hole L) :
    S.holeAt p = some h ↔ S.T.sub p = some (.hole h) := by
  unfold holeAt
  split <;> simp_all

theorem arAt_eq (p : List ℕ) (h : Hole L) (hh : S.T.sub p = some (.hole h)) :
    S.arAt p = h.1 := by
  simp [arAt, (S.holeAt_eq p h).mpr hh]

theorem valid_T (p : List ℕ) (x : Fin S.dim → A) :
    S.ValidR (p, .T, x) ↔ (∃ t cs, S.T.sub p = some (.node t cs)) ∧ x = S.minTup := by
  simp only [ValidR, domR, lowB_zero_iff]
  constructor
  · rintro ⟨-, h, rfl⟩
    refine ⟨?_, rfl⟩
    obtain ⟨⟨t, cs⟩, hn⟩ := Option.isSome_iff_exists.mp h
    exact ⟨t, cs, (S.nodeAt_eq p t cs).mp hn⟩
  · rintro ⟨⟨t, cs, hn⟩, rfl⟩
    exact ⟨by rw [hn]; rfl, by rw [(S.nodeAt_eq p t cs).mpr hn]; rfl, rfl⟩

theorem valid_hole (p : List ℕ) (κ : Kind S.K) (hκ : κ ≠ .T) (x : Fin S.dim → A) :
    S.ValidR (p, κ, x) ↔ ∃ h : Hole L, S.T.sub p = some (.hole h) ∧ S.kindOK h.1 h.2 x κ := by
  simp only [ValidR]
  have hd : S.domR p κ x ↔ match S.holeAt p with
      | none => False
      | some ⟨k, R⟩ => S.kindOK k R x κ := by
    cases κ <;> first | exact absurd rfl hκ | rfl
  rw [hd]
  constructor
  · rintro ⟨-, h⟩
    split at h
    · exact h.elim
    · next k R hR => exact ⟨⟨k, R⟩, (S.holeAt_eq p _).mp hR, h⟩
  · rintro ⟨h, hh, hk⟩
    refine ⟨by rw [hh]; rfl, ?_⟩
    rw [(S.holeAt_eq p h).mpr hh]
    exact hk

theorem valid_root : S.ValidR (S.rootR (A := A)) := by
  rw [rootR, valid_T]
  exact ⟨⟨.inst, _, rfl⟩, rfl⟩

/-! ### Lists of indices -/

theorem mem_kList (k : ℕ) (i : Fin S.K) : i ∈ S.kList k ↔ i.1 < k := by
  simp only [kList, List.mem_ofFn]
  constructor
  · rintro ⟨j, rfl⟩; exact Nat.lt_of_lt_of_le j.2 (Nat.min_le_left _ _)
  · intro h; exact ⟨⟨i.1, lt_min h i.2⟩, rfl⟩

theorem kList_map {α : Type} (k : ℕ) (hk : k ≤ S.K) (f : Fin S.K → α) :
    (S.kList k).map f = List.ofFn fun j : Fin k => f ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ := by
  apply List.ext_getElem
  · simp [kList, Nat.min_eq_left hk]
  · intro n h₁ h₂
    simp [kList]

theorem kList_pairwise (k : ℕ) : (S.kList k).Pairwise (· < ·) := by
  simp only [kList, List.pairwise_ofFn]
  intro i j hij
  exact hij

/-! ### The trees of the nodes -/

theorem fill_hole (h : Hole L) (hk : h.1 ≤ S.K) :
    (HRT.hole h).fill (S.gS (A := A)) =
      exprRT (capB S.nB) (combG h.1 (S.uP h.1 h.2) (S.uVal h.1)
        (S.fromU h.1 (S.minTup (A := A)))) := by
  obtain ⟨k, R⟩ := h
  simp only [HRT.fill, gS, gOf, fillS]
  rw [if_pos hk]

theorem τR_hole (p : List ℕ) (h : Hole L) (hh : S.T.sub p = some (.hole h)) (κ : Kind S.K)
    (hκ : κ ≠ .T) (x : Fin S.dim → A) :
    S.τR p κ x = match κ with
      | .U => exprRT (capB S.nB) (combG h.1 (S.uP h.1 h.2) (S.uVal h.1) (S.fromU h.1 x))
      | .C => .node .const ((S.uVal h.1 (toLex x)).map numRT)
      | .CN i => numRT (valOf (S.get x i))
      | .CB _ => .node .b1 []
      | .ED => exprRT (capB S.nB) (emptyE h.1)
      | .XD => exprRT (capB S.nB) (emptyE h.1)
      | .EC _ => .node .const (List.replicate h.1 (numRT 0))
      | .XC _ => .node .const (List.replicate h.1 (numRT 0))
      | .ECN _ _ => numRT 0
      | .XCN _ _ => numRT 0
      | .T => .node .inst [] := by
  have hh' := (S.holeAt_eq p h).mpr hh
  cases κ <;> first | exact absurd rfl hκ | simp [τR, hh']

/-- The tree map commutes with the children. -/
def TauOK (r : S.Raw A) : Prop :=
  S.τR r.1 r.2.1 r.2.2 = .node (S.labOf r.1 r.2.1) ((S.chR r.1 r.2.1 r.2.2).map
    fun r' => S.τR r'.1 r'.2.1 r'.2.2)

theorem τR_kOf (q : List ℕ) (c : HRT (Hole L)) (hsub : S.T.sub q = some c) :
    S.τR q (S.kOf c) (S.minTup (A := A)) = c.fill (S.gS (A := A)) := by
  cases c with
  | node t' cs' =>
    simp only [kOf, τR]
    rw [hsub]
  | hole h =>
    simp only [kOf]
    rw [S.τR_hole _ h hsub .U (by simp)]
    rw [S.fill_hole h (S.holeAt_le _ h.1 h.2 ((S.holeAt_eq _ _).mpr hsub))]

theorem tauOK_T (p : List ℕ) (x : Fin S.dim → A) (hv : S.ValidR (p, .T, x)) :
    S.TauOK (p, .T, x) := by
  obtain ⟨⟨t, cs, hn⟩, rfl⟩ := (S.valid_T p x).mp hv
  have hn' := (S.nodeAt_eq p t cs).mpr hn
  unfold TauOK
  have e1 : S.τR p .T (S.minTup (A := A)) = (HRT.node t cs).fill (S.gS (A := A)) := by
    simp only [τR, hn]
  have e2 : S.labOf p .T = t := by simp [labOf, hn']
  have e3 : S.chR p .T (S.minTup (A := A)) = (List.finRange cs.length).map
      fun i => (p ++ [i.1], S.kOf cs[i], S.minTup) := by
    simp only [chR, hn']
  simp only [e1, e2, e3, HRT.fill_node, List.map_map]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    have hi : i < cs.length := by simpa using h₁
    have hsub : S.T.sub (p ++ [i]) = some cs[i] := by
      rw [HRT.sub_append, hn]; simp [hi]
    simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply, Fin.getElem_fin]
    exact (S.τR_kOf _ _ hsub).symm

theorem numRT_zero : numRT 0 = .node .num [] := by simp [numRT]

theorem exprRT_emptyE (B k : ℕ) :
    exprRT B (emptyE k) = .node .diff [.node .const (List.replicate k (numRT 0)),
      .node .const (List.replicate k (numRT 0))] := by
  simp [emptyE, exprRT, List.map_replicate]

theorem tauOK_hole (p : List ℕ) (κ : Kind S.K) (hκ : κ ≠ .T) (x : Fin S.dim → A)
    (hv : S.ValidR (p, κ, x)) : S.TauOK (p, κ, x) := by
  obtain ⟨h, hh, hk⟩ := (S.valid_hole p κ hκ x).mp hv
  have hK : h.1 ≤ S.K := S.holeAt_le _ h.1 h.2 ((S.holeAt_eq _ _).mpr hh)
  have har : S.arAt p = h.1 := S.arAt_eq p h hh
  unfold TauOK
  cases κ with
  | T => exact absurd rfl hκ
  | U =>
    simp only [kindOK] at hk
    rw [S.τR_hole p h hh .U (by simp) x, S.fromU_cons h.1 x hk]
    simp only [combG, exprRT, labOf, Kind.tok, chR, List.map_cons, List.map_nil, har]
    congr 2
    · cases hn : S.nextU h.1 x with
      | none =>
        simp only
        rw [S.τR_hole p h hh .XD (by simp) _]
        dsimp only
        rw [combG]
      | some y =>
        simp only
        rw [S.τR_hole p h hh .U (by simp) y]
    · have hu : S.uPAt p x ↔ S.uP h.1 h.2 (toLex x) := by
        simp [uPAt, (S.holeAt_eq p h).mpr hh, uP]
      unfold vG
      by_cases hP : S.uP h.1 h.2 (toLex x)
      · rw [if_pos (hu.mpr hP), if_pos hP, S.τR_hole p h hh .C (by simp) x]
        simp [exprRT]
      · rw [if_neg (fun h' => hP (hu.mp h')), if_neg hP, S.τR_hole p h hh .ED (by simp) x]
  | C =>
    rw [S.τR_hole p h hh .C (by simp) x]
    simp only [labOf, Kind.tok, chR, har, List.map_map]
    congr 1
    rw [S.kList_map _ hK]
    simp only [uVal, ofLex_toLex, List.map_ofFn, Function.comp_def]
    congr 1
    funext j
    rw [S.τR_hole p h hh (.CN _) (by simp) x]
    rfl
  | CN i =>
    rw [S.τR_hole p h hh (.CN i) (by simp) x]
    dsimp only
    rw [numRT_valOf]
    simp only [labOf, Kind.tok, chR, List.map_map]
    congr 1
    symm
    rw [List.eq_replicate_iff]
    refine ⟨by simp [rk], fun b hb => ?_⟩
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hb
    simp only [Function.comp_apply]
    rw [S.τR_hole p h hh (.CB i) (by simp) _]
  | CB i =>
    rw [S.τR_hole p h hh (.CB i) (by simp) x]
    simp [labOf, Kind.tok, chR]
  | ED =>
    rw [S.τR_hole p h hh .ED (by simp) x]
    dsimp only
    rw [exprRT_emptyE]
    simp only [labOf, Kind.tok, chR, List.map_cons, List.map_nil]
    rw [S.τR_hole p h hh (.EC 0) (by simp) x, S.τR_hole p h hh (.EC 1) (by simp) x]
  | XD =>
    rw [S.τR_hole p h hh .XD (by simp) x]
    dsimp only
    rw [exprRT_emptyE]
    simp only [labOf, Kind.tok, chR, List.map_cons, List.map_nil]
    rw [S.τR_hole p h hh (.XC 0) (by simp) x, S.τR_hole p h hh (.XC 1) (by simp) x]
  | EC j =>
    rw [S.τR_hole p h hh (.EC j) (by simp) x]
    simp only [labOf, Kind.tok, chR, har, List.map_map]
    congr 1
    rw [S.kList_map _ hK]
    simp only [Function.comp_def]
    rw [← List.ofFn_const]
    congr 1
    funext i
    rw [S.τR_hole p h hh (.ECN _ _) (by simp) x]
  | XC j =>
    rw [S.τR_hole p h hh (.XC j) (by simp) x]
    simp only [labOf, Kind.tok, chR, har, List.map_map]
    congr 1
    rw [S.kList_map _ hK]
    simp only [Function.comp_def]
    rw [← List.ofFn_const]
    congr 1
    funext i
    rw [S.τR_hole p h hh (.XCN _ _) (by simp) x]
  | ECN j i =>
    rw [S.τR_hole p h hh (.ECN j i) (by simp) x]
    dsimp only
    rw [numRT_zero]
    simp [labOf, Kind.tok, chR]
  | XCN j i =>
    rw [S.τR_hole p h hh (.XCN j i) (by simp) x]
    dsimp only
    rw [numRT_zero]
    simp [labOf, Kind.tok, chR]

/-! ### Validity of the children -/

theorem tup_update (k : ℕ) (x : Fin S.dim → A) (c : Fin S.dim) (hc : k ≤ c.1) (b : A) :
    S.tup k (Function.update x c b) = S.tup k x := by
  funext j
  simp only [tup, get]
  split_ifs with h
  · rw [Function.update_of_ne]
    intro e
    have := congrArg Fin.val e
    simp only at this
    omega
  · exact absurd (lt_of_lt_of_le j.2 (hc.trans c.2.le)) h

theorem get_update_self (x : Fin S.dim → A) (c : Fin S.dim) (b : A) :
    S.get (Function.update x c b) c.1 = b := by
  simp [get, c.2]

theorem get_update_ne (x : Fin S.dim → A) (c : Fin S.dim) (b : A) (i : ℕ) (hi : i ≠ c.1)
    (hid : i < S.dim) : S.get (Function.update x c b) i = S.get x i := by
  simp only [get, hid, dite_true]
  rw [Function.update_of_ne]; intro e; rw [← e] at hi; exact hi rfl

theorem sub_parent (p : List ℕ) (i : ℕ) (hs : (S.T.sub (p ++ [i])).isSome) :
    ∃ t cs, S.T.sub p = some (.node t cs) ∧ i < cs.length := by
  rw [HRT.sub_append] at hs
  cases hp : S.T.sub p with
  | none => rw [hp] at hs; simp at hs
  | some c =>
    rw [hp] at hs
    cases c with
    | hole h => simp at hs
    | node t cs =>
      simp only [Option.bind_some, Option.isSome_iff_exists] at hs
      obtain ⟨c, hc⟩ := hs
      exact ⟨t, cs, rfl, (List.getElem?_eq_some_iff.mp hc).1⟩

theorem chR_valid (r : S.Raw A) (hv : S.ValidR r) : ∀ r' ∈ S.chR r.1 r.2.1 r.2.2, S.ValidR r' := by
  obtain ⟨p, κ, x⟩ := r
  by_cases hκT : κ = .T
  · subst hκT
    obtain ⟨⟨t, cs, hn⟩, rfl⟩ := (S.valid_T p x).mp hv
    intro r' hr'
    simp only [chR, (S.nodeAt_eq p t cs).mpr hn, List.mem_map, List.mem_finRange, true_and] at hr'
    obtain ⟨i, rfl⟩ := hr'
    have hsub : S.T.sub (p ++ [i.1]) = some cs[i] := by
      rw [HRT.sub_append, hn]; simp
    cases hc : cs[i] with
    | node t' cs' =>
      rw [hc] at hsub
      simp only [kOf]
      exact (S.valid_T _ _).mpr ⟨⟨t', cs', hsub⟩, rfl⟩
    | hole h =>
      rw [hc] at hsub
      simp only [kOf]
      exact (S.valid_hole _ _ (by simp) _).mpr ⟨h, hsub, S.lowB_minTup _⟩
  · obtain ⟨h, hh, hk⟩ := (S.valid_hole p κ hκT x).mp hv
    have har : S.arAt p = h.1 := S.arAt_eq p h hh
    have vh : ∀ κ' (hκ' : κ' ≠ .T) (y : Fin S.dim → A), S.kindOK h.1 h.2 y κ' →
        S.ValidR (p, κ', y) := fun κ' hκ' y hy => (S.valid_hole p κ' hκ' y).mpr ⟨h, hh, hy⟩
    intro r' hr'
    cases κ with
    | T => exact absurd rfl hκT
    | U =>
      simp only [chR, har, List.mem_cons, List.not_mem_nil, or_false] at hr'
      simp only [kindOK] at hk
      rcases hr' with rfl | rfl
      · cases hn : S.nextU h.1 x with
        | none => exact vh .XD (by simp) _ (S.lowB_minTup 0)
        | some y => exact vh .U (by simp) y (S.lowB_of_nextU h.1 x y hn)
      · have hu : S.uPAt p x ↔ holeP h.2 (S.tup h.1 x) := by
          simp [uPAt, (S.holeAt_eq p h).mpr hh]
        split_ifs with hP
        · exact vh .C (by simp) x ⟨hu.mp hP, hk⟩
        · exact vh .ED (by simp) x ⟨fun h' => hP (hu.mpr h'), hk⟩
    | C =>
      simp only [chR, har, List.mem_map, S.mem_kList] at hr'
      obtain ⟨i, hi, rfl⟩ := hr'
      exact vh (.CN i) (by simp) x ⟨hi, hk⟩
    | CN i =>
      simp only [chR, List.mem_map, Finset.mem_sort, Finset.mem_filter, Finset.mem_univ,
        true_and] at hr'
      obtain ⟨b, hb, rfl⟩ := hr'
      obtain ⟨hi, hP, hlow⟩ := hk
      have hck : (S.coordK p).1 = h.1 := har
      refine vh (.CB i) (by simp) _ ⟨hi, ?_, ?_, ?_⟩
      · rw [S.tup_update _ _ _ (by rw [hck])]; exact hP
      · rw [← hck, S.get_update_self, S.get_update_ne _ _ _ _ (by rw [hck]; omega)
          (by have := S.arAt_lt_dim p; omega)]
        exact hb
      · rw [lowB_iff] at hlow ⊢
        intro c hc
        rw [Function.update_of_ne (fun e => by subst e; rw [hck] at hc; omega)]
        exact hlow c (by omega)
    | CB i => simp [chR] at hr'
    | ED =>
      simp only [chR, List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl <;> exact vh _ (by simp) x hk
    | EC j =>
      simp only [chR, har, List.mem_map, S.mem_kList] at hr'
      obtain ⟨i, hi, rfl⟩ := hr'
      exact vh (.ECN j i) (by simp) x ⟨hi, hk⟩
    | ECN j i => simp [chR] at hr'
    | XD =>
      simp only [chR, List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl <;> exact vh _ (by simp) x hk
    | XC j =>
      simp only [chR, har, List.mem_map, S.mem_kList] at hr'
      obtain ⟨i, hi, rfl⟩ := hr'
      exact vh (.XCN j i) (by simp) x ⟨hi, hk⟩
    | XCN j i => simp [chR] at hr'


/-! ### The child relation -/

theorem childR_of_mem (r : S.Raw A) (hv : S.ValidR r) :
    ∀ r' ∈ S.chR r.1 r.2.1 r.2.2, S.childR r.1 r.2.1 r.2.2 r'.1 r'.2.1 r'.2.2 := by
  obtain ⟨p, κ, x⟩ := r
  by_cases hκT : κ = .T
  · subst hκT
    obtain ⟨⟨t, cs, hn⟩, rfl⟩ := (S.valid_T p x).mp hv
    intro r' hr'
    simp only [chR, (S.nodeAt_eq p t cs).mpr hn, List.mem_map, List.mem_finRange, true_and] at hr'
    obtain ⟨i, rfl⟩ := hr'
    cases cs[i] with
    | node t' cs' => exact ⟨i, rfl⟩
    | hole h => exact ⟨⟨i, rfl⟩, S.lowB_minTup 0⟩
  · obtain ⟨h, hh, hk⟩ := (S.valid_hole p κ hκT x).mp hv
    have har : S.arAt p = h.1 := S.arAt_eq p h hh
    intro r' hr'
    cases κ with
    | T => exact absurd rfl hκT
    | U =>
      simp only [chR, List.mem_cons, List.not_mem_nil, or_false] at hr'
      simp only [kindOK] at hk
      rcases hr' with rfl | rfl
      · cases hn : S.nextU (S.arAt p) x with
        | none => exact ⟨rfl, (S.nextU_none_iff _ x).mp hn⟩
        | some y =>
          exact ⟨rfl, (S.nextU_some_iff _ x y (S.lowB_of_nextU _ x y hn)).mp hn⟩
      · split_ifs <;> exact ⟨rfl, rfl⟩
    | C =>
      simp only [chR, List.mem_map] at hr'
      obtain ⟨i, -, rfl⟩ := hr'
      exact ⟨rfl, rfl⟩
    | CN i =>
      simp only [chR, List.mem_map] at hr'
      obtain ⟨b, -, rfl⟩ := hr'
      refine ⟨rfl, rfl, fun c hc => ?_⟩
      show x c = Function.update x (S.coordK p) b c
      rw [Function.update_of_ne]
      intro e; subst e; simp [coordK] at hc
    | CB i => simp [chR] at hr'
    | ED =>
      simp only [chR, List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl <;> exact ⟨rfl, rfl⟩
    | EC j =>
      simp only [chR, List.mem_map] at hr'
      obtain ⟨i, -, rfl⟩ := hr'
      exact ⟨rfl, rfl, rfl⟩
    | ECN j i => simp [chR] at hr'
    | XD =>
      simp only [chR, List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl <;> exact rfl
    | XC j =>
      simp only [chR, List.mem_map] at hr'
      obtain ⟨i, -, rfl⟩ := hr'
      exact ⟨rfl, rfl⟩
    | XCN j i => simp [chR] at hr'

theorem mem_of_childR (p : List ℕ) (κ : Kind S.K) (x : Fin S.dim → A) (q : List ℕ)
    (κ' : Kind S.K) (y : Fin S.dim → A) (hv : S.ValidR (p, κ, x)) (hv' : S.ValidR (q, κ', y))
    (hc : S.childR p κ x q κ' y) : (q, κ', y) ∈ S.chR p κ x := by
  by_cases hκT : κ = .T
  · subst hκT
    obtain ⟨⟨t, cs, hn⟩, rfl⟩ := (S.valid_T p x).mp hv
    simp only [chR, (S.nodeAt_eq p t cs).mpr hn, List.mem_map, List.mem_finRange, true_and]
    cases κ' <;> simp only [childR] at hc <;> try exact hc.elim
    · obtain ⟨i, rfl⟩ := hc
      obtain ⟨⟨t', cs', hn'⟩, rfl⟩ := (S.valid_T _ y).mp hv'
      rw [HRT.sub_append, hn] at hn'
      simp only [Option.bind_some, List.getElem?_eq_some_iff] at hn'
      obtain ⟨hi, hci⟩ := hn'
      refine ⟨⟨i, hi⟩, ?_⟩
      simp [kOf, hci]
    · obtain ⟨⟨i, rfl⟩, hy⟩ := hc
      rw [lowB_zero_iff] at hy
      subst hy
      obtain ⟨h', hh', -⟩ := (S.valid_hole _ .U (by simp) _).mp hv'
      rw [HRT.sub_append, hn] at hh'
      simp only [Option.bind_some, List.getElem?_eq_some_iff] at hh'
      obtain ⟨hi, hci⟩ := hh'
      refine ⟨⟨i, hi⟩, ?_⟩
      simp [kOf, hci]
  · obtain ⟨h, hh, hk⟩ := (S.valid_hole p κ hκT x).mp hv
    have har : S.arAt p = h.1 := S.arAt_eq p h hh
    have hy : κ' ≠ .T → q = p → S.kindOK h.1 h.2 y κ' := by
      intro hκ' hq
      subst hq
      obtain ⟨h', hh', hk'⟩ := (S.valid_hole q κ' hκ' y).mp hv'
      rw [hh] at hh'
      cases hh'
      exact hk'
    cases κ with
    | T => exact absurd rfl hκT
    | U =>
      simp only [kindOK] at hk
      simp only [chR, List.mem_cons, List.not_mem_nil, or_false]
      cases κ' <;> simp only [childR] at hc <;> try exact hc.elim
      · obtain ⟨rfl, hlt, hmin⟩ := hc
        have hyl : S.lowB h.1 y := hy (by simp) rfl
        rw [har] at hmin ⊢
        left
        rw [(S.nextU_some_iff h.1 x y hyl).mpr ⟨hlt, hmin⟩]
      · obtain ⟨rfl, rfl⟩ := hc
        have hyP := (hy (by simp) rfl).1
        right
        have hu : S.uPAt p x := by simp [uPAt, (S.holeAt_eq p h).mpr hh]; exact hyP
        rw [if_pos hu]
      · obtain ⟨rfl, rfl⟩ := hc
        have hyP := (hy (by simp) rfl).1
        right
        have hu : ¬ S.uPAt p x := by simp [uPAt, (S.holeAt_eq p h).mpr hh]; exact hyP
        rw [if_neg hu]
      · obtain ⟨rfl, hmax⟩ := hc
        have hy0 : S.lowB 0 y := hy (by simp) rfl
        rw [lowB_zero_iff] at hy0
        subst hy0
        left
        rw [(S.nextU_none_iff _ x).mpr hmax]
    | C =>
      simp only [chR, List.mem_map, har, S.mem_kList]
      cases κ' <;> simp only [childR] at hc <;> try exact hc.elim
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨_, (hy (by simp) rfl).1, rfl⟩
    | CN i =>
      simp only [chR, List.mem_map, Finset.mem_sort, Finset.mem_filter, Finset.mem_univ,
        true_and]
      cases κ' <;> simp only [childR] at hc <;> try exact hc.elim
      obtain ⟨rfl, rfl, heq⟩ := hc
      obtain ⟨hi, -, hle, hlow'⟩ := hy (by simp) rfl
      obtain ⟨-, -, hlow⟩ := hk
      have hck : (S.coordK p).1 = h.1 := har
      refine ⟨y (S.coordK p), ?_, ?_⟩
      · have e1 : S.get y h.1 = y (S.coordK p) := by
          rw [← hck]; simp [get, (S.coordK p).2]
        have e2 : S.get y i = S.get x i := by
          have hid : i.1 < S.dim := by have := S.arAt_lt_dim p; omega
          simp only [get, hid, dite_true]
          exact (heq ⟨i, hid⟩ (by simp; omega)).symm
        rw [← e1, ← e2]; exact hle
      · simp only [Prod.mk.injEq, true_and]
        funext c
        by_cases hc : c = S.coordK p
        · subst hc; simp
        · rw [Function.update_of_ne hc]
          rcases lt_or_ge c.1 h.1 with hlt | hge
          · exact heq c (by rw [har]; exact hlt)
          · rw [lowB_iff] at hlow hlow'
            rw [hlow c hge, hlow' c (by
              rcases eq_or_lt_of_le hge with e | e
              · exact absurd (Fin.ext (by rw [hck]; exact e.symm)) hc
              · omega)]
    | CB i =>
      cases κ' <;> simp only [childR] at hc <;> exact hc.elim
    | ED =>
      simp only [chR, List.mem_cons, List.not_mem_nil, or_false]
      cases κ' <;> simp only [childR] at hc <;> try exact hc.elim
      obtain ⟨rfl, rfl⟩ := hc
      rename_i j
      fin_cases j <;> simp
    | EC j =>
      simp only [chR, List.mem_map, har, S.mem_kList]
      cases κ' <;> simp only [childR] at hc <;> try exact hc.elim
      obtain ⟨rfl, rfl, rfl⟩ := hc
      exact ⟨_, (hy (by simp) rfl).1, rfl⟩
    | ECN j i =>
      cases κ' <;> simp only [childR] at hc <;> exact hc.elim
    | XD =>
      simp only [chR, List.mem_cons, List.not_mem_nil, or_false]
      cases κ' <;> simp only [childR] at hc <;> try exact hc.elim
      subst hc
      have hy0 : S.lowB 0 y := hy (by simp) rfl
      have hx0 : S.lowB 0 x := hk
      rw [lowB_zero_iff] at hy0 hx0
      subst hy0 hx0
      rename_i j
      fin_cases j <;> simp
    | XC j =>
      simp only [chR, List.mem_map, har, S.mem_kList]
      cases κ' <;> simp only [childR] at hc <;> try exact hc.elim
      obtain ⟨rfl, rfl⟩ := hc
      have hy' := hy (by simp) rfl
      have hx0 : S.lowB 0 x := hk
      rw [lowB_zero_iff] at hx0
      simp only [kindOK, lowB_zero_iff] at hy'
      rename_i i
      refine ⟨i, hy'.1, ?_⟩
      rw [hx0, hy'.2]
    | XCN j i =>
      cases κ' <;> simp only [childR] at hc <;> exact hc.elim

/-! ### The order -/

theorem rkey_lt_of_addr (p q : List ℕ) (κ κ' : Kind S.K) (x y : Fin S.dim → A) (h : p < q) :
    S.rkey (p, κ, x) < S.rkey (q, κ', y) := by
  simp only [rkey, Prod.Lex.toLex_lt_toLex]
  left; left; exact h

theorem rkey_lt_of_key (p : List ℕ) (κ κ' : Kind S.K) (x y : Fin S.dim → A)
    (h : κ.key < κ'.key) : S.rkey (p, κ, x) < S.rkey (p, κ', y) := by
  simp [rkey, Prod.Lex.toLex_lt_toLex, h]

theorem rkey_lt_of_tup (p : List ℕ) (κ : Kind S.K) (x y : Fin S.dim → A)
    (h : toLex x < toLex y) : S.rkey (p, κ, x) < S.rkey (p, κ, y) := by
  simp [rkey, Prod.Lex.toLex_lt_toLex, h]

theorem chR_sorted (p : List ℕ) (κ : Kind S.K) (x : Fin S.dim → A) :
    (S.chR p κ x).Pairwise (fun a b => S.rkey a < S.rkey b) := by
  have hk : ∀ (f : Fin S.K → Kind S.K) (hf : ∀ i i' : Fin S.K, i < i' → (f i).key < (f i').key)
      (l : List (Fin S.K)) (hl : l.Pairwise (· < ·)),
      (l.map fun i => (p, f i, x)).Pairwise (fun a b => S.rkey a < S.rkey b) := by
    intro f hf l hl
    rw [List.pairwise_map]
    exact hl.imp fun h => S.rkey_lt_of_key _ _ _ _ _ (hf _ _ h)
  cases κ with
  | T =>
    simp only [chR]
    split
    · rw [List.pairwise_map]
      exact (List.pairwise_lt_finRange _).imp fun h => S.rkey_lt_of_addr _ _ _ _ _ _
        (append_single_lt p h)
    · simp
  | U =>
    simp only [chR]
    refine List.Pairwise.cons (fun b hb => ?_) (List.pairwise_singleton _ _)
    simp only [List.mem_singleton] at hb
    subst hb
    cases S.nextU (S.arAt p) x <;> dsimp only <;> split_ifs <;>
      exact S.rkey_lt_of_key _ _ _ _ _ (by simp [Kind.key, Prod.Lex.toLex_lt_toLex])
  | C =>
    exact hk (fun i => .CN i) (fun i i' h => by simp [Kind.key, Prod.Lex.toLex_lt_toLex, h]) _
      (S.kList_pairwise _)
  | CN i =>
    simp only [chR]
    rw [List.pairwise_map]
    refine (pairwise_sort_lt _).imp fun {b b'} h => S.rkey_lt_of_tup _ _ _ _ ?_
    have : Function.update x (S.coordK p) b' =
        Function.update (Function.update x (S.coordK p) b) (S.coordK p) b' := by simp
    rw [this, Pi.lt_toLex_update_self_iff]
    simpa using h
  | CB i => simp [chR]
  | ED =>
    simp only [chR]
    exact List.pairwise_pair.mpr
      (S.rkey_lt_of_key p (.EC 0) (.EC 1) x x (by simp [Kind.key, Prod.Lex.toLex_lt_toLex]))
  | EC j =>
    exact hk (fun i => .ECN j i) (fun i i' h => by simp [Kind.key, Prod.Lex.toLex_lt_toLex, h]) _
      (S.kList_pairwise _)
  | ECN j i => simp [chR]
  | XD =>
    simp only [chR]
    exact List.pairwise_pair.mpr
      (S.rkey_lt_of_key p (.XC 0) (.XC 1) x x (by simp [Kind.key, Prod.Lex.toLex_lt_toLex]))
  | XC j =>
    exact hk (fun i => .XCN j i) (fun i i' h => by simp [Kind.key, Prod.Lex.toLex_lt_toLex, h]) _
      (S.kList_pairwise _)
  | XCN j i => simp [chR]

theorem childR_lt (p : List ℕ) (κ : Kind S.K) (x : Fin S.dim → A) (q : List ℕ)
    (κ' : Kind S.K) (y : Fin S.dim → A) (hc : S.childR p κ x q κ' y) :
    S.rkey (p, κ, x) < S.rkey (q, κ', y) := by
  cases κ <;> cases κ' <;> simp only [childR] at hc <;> try exact hc.elim
  all_goals first
    | (obtain ⟨i, rfl⟩ := hc; exact S.rkey_lt_of_addr _ _ _ _ _ _ (lt_append_single p i))
    | (obtain ⟨⟨i, rfl⟩, -⟩ := hc; exact S.rkey_lt_of_addr _ _ _ _ _ _ (lt_append_single p i))
    | (obtain ⟨rfl, hlt, -⟩ := hc; exact S.rkey_lt_of_tup _ _ _ _ hlt)
    | (obtain ⟨rfl, -⟩ := hc
       exact S.rkey_lt_of_key _ _ _ _ _ (by simp [Kind.key, Prod.Lex.toLex_lt_toLex]))
    | (subst hc
       exact S.rkey_lt_of_key _ _ _ _ _ (by simp [Kind.key, Prod.Lex.toLex_lt_toLex]))

theorem not_childR_root (p : List ℕ) (κ : Kind S.K) (x : Fin S.dim → A) :
    ¬ S.childR p κ x [] .T (S.minTup (A := A)) := by
  cases κ <;> simp [childR]

/-! ### Parents -/

theorem minTup_mem_uSet (k : ℕ) : toLex (S.minTup (A := A)) ∈ S.uSet k :=
  (S.mem_uSet k _).mpr (S.lowB_minTup k)

theorem kindOK_of_valid (p : List ℕ) (κ : Kind S.K) (hκ : κ ≠ .T) (x : Fin S.dim → A)
    (hv : S.ValidR (p, κ, x)) : ∃ h : Hole L, S.T.sub p = some (.hole h) ∧ S.arAt p = h.1 ∧
      S.kindOK h.1 h.2 x κ := by
  obtain ⟨h, hh, hk⟩ := (S.valid_hole p κ hκ x).mp hv
  exact ⟨h, hh, S.arAt_eq p h hh, hk⟩

theorem ne_nil_of_hole (q : List ℕ) (h : Hole L) (hh : S.T.sub q = some (.hole h)) : q ≠ [] := by
  rintro rfl
  simp [HRT.sub, tmpl] at hh

theorem exists_parent (q : List ℕ) (κ : Kind S.K) (y : Fin S.dim → A) (hv : S.ValidR (q, κ, y))
    (hne : (q, κ, y) ≠ S.rootR) : ∃ r : S.Raw A, S.ValidR r ∧ S.childR r.1 r.2.1 r.2.2 q κ y := by
  -- the template parent of a node or hole at a nonempty address
  have tparent : q ≠ [] → ∃ p i, q = p ++ [i] ∧ S.ValidR (p, .T, (S.minTup (A := A))) := by
    intro hq
    refine ⟨q.dropLast, q.getLast hq, (List.dropLast_append_getLast hq).symm, ?_⟩
    have hs : (S.T.sub (q.dropLast ++ [q.getLast hq])).isSome := by
      rw [List.dropLast_append_getLast hq]; exact hv.1
    obtain ⟨t, cs, hn, -⟩ := S.sub_parent _ _ hs
    exact (S.valid_T _ _).mpr ⟨⟨t, cs, hn⟩, rfl⟩
  by_cases hκT : κ = .T
  · subst hκT
    obtain ⟨-, rfl⟩ := (S.valid_T q y).mp hv
    have hq : q ≠ [] := by rintro rfl; exact hne rfl
    obtain ⟨p, i, rfl, hp⟩ := tparent hq
    exact ⟨(p, .T, S.minTup), hp, ⟨i, rfl⟩⟩
  obtain ⟨h, hh, har, hk⟩ := S.kindOK_of_valid q κ hκT y hv
  have vh : ∀ κ' (hκ' : κ' ≠ .T) (x : Fin S.dim → A), S.kindOK h.1 h.2 x κ' →
      S.ValidR (q, κ', x) := fun κ' hκ' x hx => (S.valid_hole q κ' hκ' x).mpr ⟨h, hh, hx⟩
  cases κ with
  | T => exact absurd rfl hκT
  | U =>
    simp only [kindOK] at hk
    by_cases hy : y = S.minTup
    · subst hy
      obtain ⟨p, i, rfl, hp⟩ := tparent (S.ne_nil_of_hole q h hh)
      exact ⟨(p, .T, S.minTup), hp, ⟨i, rfl⟩, S.lowB_minTup 0⟩
    · have hne' : ((S.uSet h.1).filter (· < toLex y)).Nonempty := by
        refine ⟨toLex S.minTup, Finset.mem_filter.mpr ⟨S.minTup_mem_uSet _, ?_⟩⟩
        exact lt_of_le_of_ne (S.minTup_le y) (fun e => hy (toLex.injective e).symm)
      have hm := Finset.max'_mem _ hne'
      simp only [Finset.mem_filter, mem_uSet] at hm
      refine ⟨(q, .U, ofLex (((S.uSet h.1).filter (· < toLex y)).max' hne')),
        vh .U (by simp) _ hm.1, rfl, hm.2, fun z hz ⟨h1, h2⟩ => ?_⟩
      rw [har] at hz
      have := Finset.le_max' ((S.uSet h.1).filter (· < toLex y)) (toLex z)
        (Finset.mem_filter.mpr ⟨(S.mem_uSet _ _).mpr hz, h2⟩)
      exact lt_irrefl _ (lt_of_lt_of_le h1 this)
  | C => exact ⟨(q, .U, y), vh .U (by simp) y hk.2, rfl, rfl⟩
  | CN i => exact ⟨(q, .C, y), vh .C (by simp) y hk.2, rfl, rfl⟩
  | CB i =>
    obtain ⟨hi, hP, -, hlow⟩ := hk
    have hck : (S.coordK q).1 = h.1 := har
    refine ⟨(q, .CN i, Function.update y (S.coordK q) botA), vh (.CN i) (by simp) _
      ⟨hi, ?_, ?_⟩, rfl, rfl, fun c hc => ?_⟩
    · rw [S.tup_update _ _ _ (by rw [hck])]; exact hP
    · rw [lowB_iff] at hlow ⊢
      intro c hc
      by_cases e : c = S.coordK q
      · subst e; simp
      · rw [Function.update_of_ne e]
        exact hlow c (by
          rcases eq_or_lt_of_le hc with e' | e'
          · exact absurd (Fin.ext (by rw [hck]; exact e'.symm)) e
          · omega)
    · show Function.update y (S.coordK q) botA c = y c
      rw [Function.update_of_ne]
      intro e; subst e; simp [coordK] at hc
  | ED => exact ⟨(q, .U, y), vh .U (by simp) y hk.2, rfl, rfl⟩
  | EC j => exact ⟨(q, .ED, y), vh .ED (by simp) y hk, rfl, rfl⟩
  | ECN j i => exact ⟨(q, .EC j, y), vh (.EC j) (by simp) y hk.2, rfl, rfl, rfl⟩
  | XD =>
    have hne' : (S.uSet (A := A) h.1).Nonempty := ⟨_, S.minTup_mem_uSet _⟩
    have hm := Finset.max'_mem _ hne'
    rw [mem_uSet] at hm
    refine ⟨(q, .U, ofLex ((S.uSet h.1).max' hne')), vh .U (by simp) _ hm, rfl,
      fun z hz hlt => ?_⟩
    rw [har] at hz
    have := Finset.le_max' _ (toLex z) ((S.mem_uSet _ _).mpr hz)
    exact lt_irrefl _ (lt_of_lt_of_le hlt this)
  | XC j => exact ⟨(q, .XD, y), vh .XD (by simp) y hk, rfl⟩
  | XCN j i => exact ⟨(q, .XC j, y), vh (.XC j) (by simp) y hk.2, rfl, rfl⟩

theorem append_single_inj {p₁ p₂ : List ℕ} {i₁ i₂ : ℕ} (e : p₁ ++ [i₁] = p₂ ++ [i₂]) :
    p₁ = p₂ := by
  have hl := congrArg List.length e
  simp only [List.length_append, List.length_singleton] at hl
  exact (List.append_inj e (by omega)).1

theorem childR_uniq (p₁ : List ℕ) (κ₁ : Kind S.K) (x₁ : Fin S.dim → A) (p₂ : List ℕ)
    (κ₂ : Kind S.K) (x₂ : Fin S.dim → A) (q : List ℕ) (κ : Kind S.K) (y : Fin S.dim → A)
    (hv₁ : S.ValidR (p₁, κ₁, x₁)) (hv₂ : S.ValidR (p₂, κ₂, x₂)) (hv : S.ValidR (q, κ, y))
    (h₁ : S.childR p₁ κ₁ x₁ q κ y) (h₂ : S.childR p₂ κ₂ x₂ q κ y) :
    (p₁, κ₁, x₁) = (p₂, κ₂, x₂) := by
  -- template parents
  have tT : ∀ i₁ i₂, p₁ ++ [i₁] = p₂ ++ [i₂] → κ₁ = .T → κ₂ = .T →
      (p₁, κ₁, x₁) = (p₂, κ₂, x₂) := by
    intro i₁ i₂ e hk₁ hk₂
    subst hk₁ hk₂
    obtain ⟨-, rfl⟩ := (S.valid_T _ _).mp hv₁
    obtain ⟨-, rfl⟩ := (S.valid_T _ _).mp hv₂
    rw [append_single_inj e]
  -- the tuple of a node of a fixed tuple
  have t0 : ∀ κ' (hκ' : κ' ≠ .T) (p : List ℕ) (x : Fin S.dim → A), S.ValidR (p, κ', x) →
      (∀ h : Hole L, S.kindOK h.1 h.2 x κ' → S.lowB 0 x) → x = S.minTup := by
    intro κ' hκ' p x hv' hl
    obtain ⟨h, -, -, hk⟩ := S.kindOK_of_valid p κ' hκ' x hv'
    exact (S.lowB_zero_iff x).mp (hl h hk)
  cases κ with
  | T =>
    cases κ₁ <;> simp only [childR] at h₁ <;> try exact h₁.elim
    cases κ₂ <;> simp only [childR] at h₂ <;> try exact h₂.elim
    obtain ⟨i₁, rfl⟩ := h₁
    obtain ⟨i₂, e⟩ := h₂
    exact tT i₁ i₂ e rfl rfl
  | U =>
    cases κ₁ <;> simp only [childR] at h₁ <;> try exact h₁.elim
    · cases κ₂ <;> simp only [childR] at h₂ <;> try exact h₂.elim
      · obtain ⟨⟨i₁, rfl⟩, -⟩ := h₁
        obtain ⟨⟨i₂, e⟩, -⟩ := h₂
        exact tT i₁ i₂ e rfl rfl
      · obtain ⟨-, hy⟩ := h₁
        obtain ⟨-, hlt, -⟩ := h₂
        rw [lowB_zero_iff] at hy; subst hy
        exact absurd hlt (not_lt.mpr (S.minTup_le _))
    · cases κ₂ <;> simp only [childR] at h₂ <;> try exact h₂.elim
      · obtain ⟨-, hy⟩ := h₂
        obtain ⟨-, hlt, -⟩ := h₁
        rw [lowB_zero_iff] at hy; subst hy
        exact absurd hlt (not_lt.mpr (S.minTup_le _))
      · obtain ⟨rfl, hlt₁, hm₁⟩ := h₁
        obtain ⟨rfl, hlt₂, hm₂⟩ := h₂
        obtain ⟨h, -, har, hk₁⟩ := S.kindOK_of_valid _ .U (by simp) x₁ hv₁
        obtain ⟨h', hh', har', hk₂⟩ := S.kindOK_of_valid _ .U (by simp) x₂ hv₂
        simp only [kindOK] at hk₁ hk₂
        rw [← har] at hk₁
        rw [← har'] at hk₂
        rcases lt_trichotomy (toLex x₁) (toLex x₂) with hc | hc | hc
        · exact absurd ⟨hc, hlt₂⟩ (hm₁ x₂ hk₂)
        · rw [toLex.injective hc]
        · exact absurd ⟨hc, hlt₁⟩ (hm₂ x₁ hk₁)
  | XD =>
    cases κ₁ <;> simp only [childR] at h₁ <;> try exact h₁.elim
    cases κ₂ <;> simp only [childR] at h₂ <;> try exact h₂.elim
    obtain ⟨rfl, hm₁⟩ := h₁
    obtain ⟨rfl, hm₂⟩ := h₂
    obtain ⟨h, -, har, hk₁⟩ := S.kindOK_of_valid _ .U (by simp) x₁ hv₁
    obtain ⟨h', -, har', hk₂⟩ := S.kindOK_of_valid _ .U (by simp) x₂ hv₂
    simp only [kindOK] at hk₁ hk₂
    rw [← har] at hk₁
    rw [← har'] at hk₂
    rcases lt_trichotomy (toLex x₁) (toLex x₂) with hc | hc | hc
    · exact absurd hc (hm₁ x₂ hk₂)
    · rw [toLex.injective hc]
    · exact absurd hc (hm₂ x₁ hk₁)
  | CB i =>
    cases κ₁ <;> simp only [childR] at h₁ <;> try exact h₁.elim
    cases κ₂ <;> simp only [childR] at h₂ <;> try exact h₂.elim
    obtain ⟨rfl, rfl, he₁⟩ := h₁
    obtain ⟨rfl, rfl, he₂⟩ := h₂
    obtain ⟨h, -, har, -, -, hl₁⟩ := S.kindOK_of_valid _ (.CN _) (by simp) x₁ hv₁
    obtain ⟨h', -, har', -, -, hl₂⟩ := S.kindOK_of_valid _ (.CN _) (by simp) x₂ hv₂
    rw [lowB_iff] at hl₁ hl₂
    congr 2
    funext c
    rcases lt_or_ge c.1 (S.arAt p₂) with hc | hc
    · rw [he₁ c hc, he₂ c hc]
    · rw [hl₁ c (by rw [← har]; exact hc), hl₂ c (by rw [← har']; exact hc)]
  | XC j =>
    cases κ₁ <;> simp only [childR] at h₁ <;> try exact h₁.elim
    cases κ₂ <;> simp only [childR] at h₂ <;> try exact h₂.elim
    subst h₁ h₂
    rw [t0 .XD (by simp) _ x₁ hv₁ (fun _ hk => hk), t0 .XD (by simp) _ x₂ hv₂ (fun _ hk => hk)]
  | XCN j i =>
    cases κ₁ <;> simp only [childR] at h₁ <;> try exact h₁.elim
    cases κ₂ <;> simp only [childR] at h₂ <;> try exact h₂.elim
    obtain ⟨rfl, rfl⟩ := h₁
    obtain ⟨rfl, rfl⟩ := h₂
    rw [t0 (.XC _) (by simp) _ x₁ hv₁ (fun _ hk => hk), t0 (.XC _) (by simp) _ x₂ hv₂
      (fun _ hk => hk)]
  | C | ED | CN _ | EC _ | ECN _ _ =>
    cases κ₁ <;> simp only [childR] at h₁ <;> try exact h₁.elim
    all_goals (cases κ₂ <;> simp only [childR] at h₂ <;> try exact h₂.elim)
    all_goals first
      | (obtain ⟨rfl, rfl⟩ := h₁; obtain ⟨e, rfl⟩ := h₂; rw [e])
      | (obtain ⟨rfl, rfl, rfl⟩ := h₁; obtain ⟨e, rfl, rfl⟩ := h₂; rw [e])

end KSetup

end

end Proof
