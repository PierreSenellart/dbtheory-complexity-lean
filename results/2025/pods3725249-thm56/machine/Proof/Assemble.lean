import Proof.DiamMain
import Proof.Database3
import Proof.Digit
import Proof.RPQ
import CslibFrontier.Computability.Complexity.Problems.Permanent.Basic

/-!
# The reduction from the 0/1 permanent to counting minimal supports

For a 0/1 table `A` with `n` rows, `rowsOf A` lists its `1`-entries, the diamond graph of these
entries is coded into a skeleton, and `dbList A` is the database of that skeleton (`α`-path,
`γ`-path, and a gadget with `m (U + [top r → row r 0])` layers for every arc). Then the permanent
of `A` is the digit of weight `2 ^ (m K)` in base `2 ^ m` of the number of minimal supports of the
query in that database (`perm_eq_digit`).
-/

namespace Proof

open Problem

/-! ### Codes of the nodes -/

/-- The code of a node. -/
def nodeCode : Node → ℕ
  | .top r => Nat.pair 0 r
  | .row r a => Nat.pair 1 (Nat.pair r a)
  | .cu i => Nat.pair 2 i
  | .cv j => Nat.pair 3 j
  | .fin => Nat.pair 4 0

lemma nodeCode_injective : Function.Injective nodeCode := by
  intro x y h
  cases x <;> cases y <;> simp_all [nodeCode, Nat.pair_eq_pair]

/-! ### The entries of a table -/

/-- The `1`-entries of a table, row by row. -/
def rowsOf (A : List (List Bool)) : List (ℕ × ℕ) :=
  (List.range A.length).flatMap fun i =>
    ((List.range A.length).filter fun j => (A.getD i []).getD j false).map fun j => (i, j)

lemma mem_rowsOf {A : List (List Bool)} {i j : ℕ} :
    (i, j) ∈ rowsOf A ↔ i < A.length ∧ j < A.length ∧ (A.getD i []).getD j false = true := by
  simp only [rowsOf, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Prod.mk.injEq]
  constructor
  · rintro ⟨i', hi', j', ⟨hj', hb⟩, rfl, rfl⟩; exact ⟨hi', hj', hb⟩
  · rintro ⟨hi, hj, hb⟩; exact ⟨i, hi, j, ⟨hj, hb⟩, rfl, rfl⟩

lemma nodup_rowsOf (A : List (List Bool)) : (rowsOf A).Nodup := by
  rw [rowsOf, List.nodup_flatMap]
  refine ⟨fun i _ => (List.nodup_range.filter _).map (fun j j' h => by simpa using h), ?_⟩
  refine List.nodup_range.pairwise_of_forall_ne fun i _ i' _ hne => ?_
  intro x hx hx'
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨j', -, h⟩ := List.mem_map.1 hx'
  simp only [Prod.mk.injEq] at h
  exact hne h.1.symm

lemma inRange_rowsOf (A : List (List Bool)) : Diam.InRange (rowsOf A) A.length := by
  intro r hr
  have := Diam.mem_of_idx (R := rowsOf A) hr
  exact ⟨(mem_rowsOf.1 this).1, (mem_rowsOf.1 this).2.1⟩

lemma good_iff (A : List (List Bool)) (σ : Equiv.Perm (Fin A.length)) :
    Diam.Good (rowsOf A) σ ↔ ∀ i : Fin A.length, A[i].getD (σ i) false = true := by
  unfold Diam.Good
  refine forall_congr' fun i => ?_
  rw [mem_rowsOf]
  simp [List.getD_eq_getElem?_getD, i.2, (σ i).2]

lemma perm_eq_card_good (A : List (List Bool)) :
    Cslib.Complexity.ZeroOnePermanent A =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin A.length) => Diam.Good (rowsOf A) σ).card := by
  rw [Cslib.Complexity.zeroOnePermanent_eq_card]
  congr 1
  ext σ
  simp [good_iff]

/-! ### The arcs, with codes -/

/-- `1` on the arcs `top r → row r 0`, `0` on the others. -/
def tsInd : Node × Node → ℕ
  | (.top r, .row r' a) => if r = r' ∧ a = 0 then 1 else 0
  | _ => 0

/-- The coded arcs of row `r`, with their indicator. -/
def natRowEdges (R : List (ℕ × ℕ)) (r : ℕ) : List (ℕ × ℕ × ℕ) :=
  [(Nat.pair 0 r, Nat.pair 1 (Nat.pair r 0), 1), (Nat.pair 0 r, Nat.pair 1 (Nat.pair r 8), 0),
    (Nat.pair 1 (Nat.pair r 0), Nat.pair 0 (r + 1), 0),
    (Nat.pair 1 (Nat.pair r 8), Nat.pair 0 (r + 1), 0),
    (Nat.pair 1 (Nat.pair r 2), Nat.pair 2 (Diam.rU R r), 0),
    (Nat.pair 2 (Diam.rU R r), Nat.pair 1 (Nat.pair r 3), 0),
    (Nat.pair 1 (Nat.pair r 5), Nat.pair 3 (Diam.rV R r), 0),
    (Nat.pair 3 (Diam.rV R r), Nat.pair 1 (Nat.pair r 6), 0)] ++
  (List.range 8).flatMap fun a =>
    [(Nat.pair 1 (Nat.pair r a), Nat.pair 1 (Nat.pair r (a + 1)), 0),
      (Nat.pair 1 (Nat.pair r (a + 1)), Nat.pair 1 (Nat.pair r a), 0)]

/-- The coded arcs of the diamond graph, with their indicator. -/
def natEdges (R : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  (List.range R.length).flatMap (natRowEdges R) ++ [(Nat.pair 0 R.length, Nat.pair 4 0, 0)]

lemma natEdges_eq (R : List (ℕ × ℕ)) :
    natEdges R = (Diam.edgeList R).map fun e => (nodeCode e.1, nodeCode e.2, tsInd e) := by
  rw [natEdges, Diam.edgeList, List.map_append, List.map_flatMap]
  congr 1
  · congr 1
    funext r
    simp [natRowEdges, Diam.rowEdges, nodeCode, tsInd, List.map_flatMap]

/-! ### The database -/

section DBdef

variable (c d : ℕ) (αs βs γs : List ℕ)

/-- The number of rows plus columns plus one: the weight of an arc. -/
def Uof (A : List (List Bool)) : ℕ := (rowsOf A).length + A.length + 1

/-- The target weight. -/
def Kof (A : List (List Bool)) : ℕ :=
  Uof A * (10 * (rowsOf A).length + 2 * A.length + 1) + A.length

/-- The base exponent. -/
def mOf (A : List (List Bool)) : ℕ := (24 * (rowsOf A).length + 2) ^ 2

/-- The facts of the database of a table. -/
def dbList (A : List (List Bool)) : List Fact :=
  DB.aPath c d αs (nodeCode (.top 0)) ++ DB.gPath c d γs (nodeCode .fin) ++
    (natEdges (rowsOf A)).flatMap fun e =>
      DB.gadget (DB.off c d) βs (DB.vH (DB.off c d) e.1) (DB.vH (DB.off c d) e.2.1)
        (mOf A * (Uof A + e.2.2))

/-- The digit read off the number of minimal supports. -/
def digitOf (A : List (List Bool)) (z : ℕ) : ℕ := (z / 2 ^ (mOf A * Kof A)) % 2 ^ mOf A

end DBdef

section Main

variable (P : Param) (α β γ : List (Fin P.k)) (hα : α ≠ []) (hβ : β ≠ []) (hγ : γ ≠ [])
  (hpump : ∀ N, α ++ wpow β N ++ γ ∈ P.L)

/-- The code of nodes as constants. -/
def cdOf (c d : ℕ) (x : Node) : ℕ := DB.vH (DB.off c d) (nodeCode x)

lemma cdOf_injective (c d : ℕ) : Function.Injective (cdOf c d) := fun x y h =>
  nodeCode_injective (DB.vH_inj.1 h)

/-- The layers of an arc. -/
noncomputable def layOf (c d : ℕ) (A : List (List Bool)) (f : Fact) : ℕ :=
  mOf A * Diam.wf (cdOf c d) (Uof A) f

lemma wf_cdE (c d : ℕ) (U : ℕ) (e : Node × Node) :
    Diam.wf (cdOf c d) U (Diam.cdE (cdOf c d) e) = U + tsInd e := by
  classical
  unfold Diam.wf
  congr 1
  obtain ⟨x, y⟩ := e
  have hiff : Diam.IsTS (cdOf c d) (Diam.cdE (cdOf c d) (x, y)) ↔
      ∃ r, x = .top r ∧ y = .row r 0 := by
    unfold Diam.IsTS
    constructor
    · rintro ⟨r, hr⟩
      have := Diam.cdE_injective (cdOf_injective c d) hr
      simp only [Prod.mk.injEq] at this
      exact ⟨r, this⟩
    · rintro ⟨r, rfl, rfl⟩; exact ⟨r, rfl⟩
  by_cases h : ∃ r, x = .top r ∧ y = .row r 0
  · obtain ⟨r, rfl, rfl⟩ := h
    rw [if_pos (hiff.2 ⟨r, rfl, rfl⟩)]; simp [tsInd]
  · rw [if_neg (fun h' => h (hiff.1 h'))]
    cases x <;> cases y <;> simp only [tsInd] <;> try rfl
    rename_i r r' a
    split_ifs with h'
    · obtain ⟨rfl, rfl⟩ := h'; exact absurd ⟨r, rfl, rfl⟩ h
    · rfl

lemma skelOK (c d : ℕ) (A : List (List Bool)) :
    DB.SkelOK (Diam.Hs (rowsOf A) (cdOf c d)) (layOf c d A) c d where
  rel f hf := by obtain ⟨x, y, -, rfl⟩ := Diam.mem_Hs.1 hf; rfl
  src f hf := by obtain ⟨x, y, -, rfl⟩ := Diam.mem_Hs.1 hf; exact ⟨_, rfl⟩
  tgt f hf := by obtain ⟨x, y, -, rfl⟩ := Diam.mem_Hs.1 hf; exact ⟨_, rfl⟩
  loop f hf := by
    obtain ⟨x, y, he, rfl⟩ := Diam.mem_Hs.1 hf
    exact fun h => he.ne (cdOf_injective c d h)
  lay f hf := by
    obtain ⟨x, y, -, rfl⟩ := Diam.mem_Hs.1 hf
    rw [layOf, wf_cdE]
    have : 1 ≤ mOf A := Nat.one_le_pow _ _ (by omega)
    have : 1 ≤ Uof A := by simp [Uof]
    nlinarith

lemma dbList_toFinset (c d : ℕ) (αs βs γs : List ℕ) (A : List (List Bool)) :
    (dbList c d αs βs γs A).toFinset =
      (DB.aPath c d αs (nodeCode (.top 0))).toFinset ∪ (DB.gPath c d γs (nodeCode .fin)).toFinset ∪
        (Diam.Hs (rowsOf A) (cdOf c d)).biUnion fun f =>
          (DB.gadget (DB.off c d) βs f.src f.tgt (layOf c d A f)).toFinset := by
  ext g
  simp only [dbList, List.toFinset_append, Finset.mem_union, List.mem_toFinset,
    Finset.mem_biUnion, List.mem_flatMap, natEdges_eq, List.mem_map]
  have : (∃ e, (∃ a ∈ Diam.edgeList (rowsOf A), (nodeCode a.1, nodeCode a.2, tsInd a) = e) ∧
        g ∈ DB.gadget (DB.off c d) βs (DB.vH (DB.off c d) e.1) (DB.vH (DB.off c d) e.2.1)
          (mOf A * (Uof A + e.2.2))) ↔
      ∃ f ∈ Diam.Hs (rowsOf A) (cdOf c d),
        g ∈ DB.gadget (DB.off c d) βs f.src f.tgt (layOf c d A f) := by
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, hg⟩
      refine ⟨Diam.cdE (cdOf c d) e, List.mem_toFinset.2 (List.mem_map.2 ⟨e, he, rfl⟩), ?_⟩
      rw [layOf, wf_cdE]
      exact hg
    · rintro ⟨f, hf, hg⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hf)
      rw [layOf, wf_cdE] at hg
      exact ⟨_, ⟨e, he, rfl⟩, hg⟩
  rw [this]

include hα hβ hγ hpump in
/-- **The permanent is a digit of the number of minimal supports of the database.** -/
theorem perm_eq_digit (A : List (List Bool)) :
    Cslib.Complexity.ZeroOnePermanent A =
      digitOf A (msCount P (dbList P.c P.d (α.map Fin.val) (β.map Fin.val) (γ.map Fin.val) A).toFinset) := by
  classical
  set c := P.c
  set d := P.d
  set αs := α.map Fin.val
  set βs := β.map Fin.val
  set γs := γ.map Fin.val
  have hαs : αs ≠ [] := by simpa [αs] using hα
  have hβs : βs ≠ [] := by simpa [βs] using hβ
  have hγs : γs ≠ [] := by simpa [γs] using hγ
  set R := rowsOf A
  set n := A.length
  have hS := skelOK c d A
  set G := DB.gTop c d αs βs γs (s0 := nodeCode (.top 0)) (t0 := nodeCode .fin) hαs hβs hγs hS
  have hst : nodeCode (.top 0) ≠ nodeCode .fin := fun h => by
    have := nodeCode_injective h; simp at this
  have hD : (dbList c d αs βs γs A).toFinset = G.D := by
    rw [dbList_toFinset, DB.D_eq]
  -- minimal supports are simple walks
  have hlab : ∀ fs, SWin G.D c d fs → P.LabelIn fs := by
    intro fs hfs
    obtain ⟨N, hN⟩ := DB.lab_db hαs hβs hγs hS hst (mem_swFin.2 hfs)
    refine ⟨α ++ wpow β N ++ γ, ?_, hpump N⟩
    rw [← lab, hN]
    simp [αs, βs, γs, wpow, List.map_flatten, List.map_replicate]
  have hk : ∀ f ∈ G.D, f.rel < P.k := by
    intro f hf
    rcases DB.rel_db hαs hβs hγs hS hf with h | h | h <;>
    · obtain ⟨x, -, hx⟩ := List.mem_map.1 h
      rw [← hx]; exact x.2
  rw [hD, msCount_eq P G.D hk hlab, DB.card_db hαs hβs hγs hS hst]
  -- the products of powers of two
  have hprod : ∀ hs ∈ swFin (Diam.Hs R (cdOf c d)) (DB.vH (DB.off c d) (nodeCode (.top 0)))
      (DB.vH (DB.off c d) (nodeCode .fin)),
      (hs.map fun f => 2 ^ layOf c d A f).prod =
        2 ^ (mOf A * (hs.map (Diam.wf (cdOf c d) (Uof A))).sum) := by
    intro hs _
    clear hlab hk hD
    have key : ∀ hs : List Fact, (hs.map fun f => 2 ^ layOf c d A f).prod =
        2 ^ (mOf A * (hs.map (Diam.wf (cdOf c d) (Uof A))).sum) := by
      intro hs
      induction hs with
      | nil => simp
      | cons f hs ih =>
        rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, mul_add, pow_add,
          layOf]
    exact key hs
  rw [Finset.sum_congr rfl hprod, digitOf]
  rw [digit_sum _ _ _ _ ?_]
  · -- the weighted walks of the diamond graph
    have hcg := Diam.card_good (cdOf_injective c d) (inRange_rowsOf A) (nodup_rowsOf A) (Uof A)
      (by simp [Uof, R, n])
    rw [perm_eq_card_good]
    simp only [Kof]
    exact hcg.symm
  · -- fewer than `2 ^ m` walks
    refine (card_swFin_le _ _ _).trans_lt (pow_lt_two_pow ?_)
    refine (List.toFinset_card_le _).trans ?_
    simp [Diam.edgeList, Diam.rowEdges, List.length_flatMap, R]
    omega

end Main

end Proof
