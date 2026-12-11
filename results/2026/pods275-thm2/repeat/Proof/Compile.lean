import Proof.Node

/-!
# The compilation theorem: a FINSAT instance has a finite model iff the polynomial inequality
`1 + Pb(D') < Ps(D')` has a solution `D'`
-/

namespace Proof

open Problem DescriptiveComplexity FinSat

theorem sum_Kind (F : Kind → ℕ) :
    ∑ k, F k = F .and + F .or + F .all + F .ex + F .eq + F .neq + F .pos + F .neg := by
  rw [show (Finset.univ : Finset Kind) = allKinds.toFinset from rfl,
    List.sum_toFinset _ (by decide)]
  simp [allKinds]
  ring

theorem sum_Kind_list (H : Kind → ℕ) : (allKinds.map H).sum = ∑ k, H k := by
  rw [sum_Kind]; simp [allKinds]; ring

theorem sum_flatMap_kinds (F : MT → ℕ) (G : Kind → List MT) :
    ((allKinds.flatMap G).map F).sum = ∑ k, ((G k).map F).sum := by
  rw [← sum_Kind_list]
  simp only [allKinds, List.flatMap_cons, List.flatMap_nil, List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.append_nil]
  ring

theorem sum_MT (F : MT → ℕ) :
    ∑ t, F t = F .one + F .wfA + F .sRoot + F .sAnd + F .sOr + F .sAll + F .sEx + F .sEq +
      F .sPos + F .bRoot + F .bNode1 + F .bAnd + F .bOr + F .bAll + F .bEx + F .bEq + F .bNeq +
      F .bPos + F .bNeg + ∑ k, ∑ c, F (.sNode k c) + ∑ k, ∑ k', F (.bNode2 k k') := by
  rw [show (Finset.univ : Finset MT) = mtList.toFinset from rfl,
    List.sum_toFinset _ (by decide)]
  unfold mtList
  rw [List.map_append, List.map_append, List.sum_append, List.sum_append, sum_flatMap_kinds,
    sum_flatMap_kinds]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fintype.sum_bool,
    List.map_map, Function.comp_def, sum_Kind_list]
  ring

section Sums

variable {A : Type} [FirstOrder.Language.finsat.Structure A] [Fintype A] (a0 : A)
  (els : List A) (rn : Sym A → ℕ) (D : Str)

open Classical

/-- Indices of the small monomials. -/
abbrev SIdx (a0 : A) : Type := {p : MT × (Fin 5 → A) // p.1.isBig = false ∧ mex a0 p.1 p.2}

/-- Indices of the big monomials. -/
abbrev BIdx (a0 : A) : Type := {p : MT × (Fin 5 → A) // p.1.isBig = true ∧ mex a0 p.1 p.2}


theorem sum_subtype_ite' {X : Type} [Fintype X] (P : X → Prop) [Fintype {x // P x}]
    [DecidablePred P] (F : X → ℕ) :
    ∑ x : {x // P x}, F x.1 = ∑ x, if P x then F x else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter P) (by simp) F).symm

theorem cntO_empty {V : Type} (S : Set (AAtom V)) (hS : S = ∅) : cntO D S = 1 := by
  subst hS
  unfold cntO
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun f g => Subtype.ext (funext fun v => ?_)⟩, ⟨⟨fun _ => D.mars, by simp, fun _ _ => rfl⟩⟩⟩
  rw [f.2.2 v (by simp [Occ]), g.2.2 v (by simp [Occ])]

theorem mono_one (ii : Fin 5 → A) : mono a0 els rn .one ii = ∅ := by
  ext α; simp [mono, aex, kinds]

theorem mono0_wfA (ii : Fin 5 → A) : mono0 a0 els rn .wfA ii = ∅ := by
  ext α; simp only [mono0, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨ak, b, ⟨hk, -⟩, hz, -⟩
  cases ak <;> simp_all [kinds]

theorem kinds_gZ0 (t : MT) (ht : t ≠ .one) : kinds t .gZ0 = true := by
  cases t <;> simp_all [kinds]

theorem tag_sum_one :
    ∑ ii : Fin 5 → A, (if MT.isBig .one = false ∧ mex a0 .one ii then
      cntO D (mono a0 els rn .one ii) else 0) = 1 := by
  have : ∀ ii : Fin 5 → A, (if MT.isBig .one = false ∧ mex a0 .one ii then
      cntO D (mono a0 els rn .one ii) else 0) = if ii = fun _ => a0 then 1 else 0 := by
    intro ii
    have hp : Padded a0 0 ii ↔ ii = fun _ => a0 :=
      ⟨fun h => funext fun j => h j (Nat.zero_le _), fun h j _ => by rw [h]⟩
    simp only [mex, hp, MT.isBig, true_and]
    split_ifs
    · exact cntO_empty D _ (mono_one a0 els rn ii)
    · rfl
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem tag_sum_small (hels : a0 ∈ els) (t : MT) (hk : kinds t .gZ0 = true) :
    ∑ ii : Fin 5 → A, (if t.isBig = false ∧ mex a0 t ii then cntO D (mono a0 els rn t ii) else 0) =
      if t.isBig = false then NU els rn D * St a0 els rn D t else 0 := by
  split_ifs with ht
  · rw [St, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ii _ => ?_
    by_cases hm : mex a0 t ii
    · rw [if_pos ⟨ht, hm⟩, if_pos hm, cntO_mono a0 els rn D hels t ii hm hk, mul_comm]
    · rw [if_neg (fun h => hm h.2), if_neg hm, mul_zero]
  · exact Finset.sum_eq_zero fun ii _ => if_neg fun h => ht h.1

theorem tag_sum_big (hels : a0 ∈ els) (t : MT) (hk : kinds t .gZ0 = true) :
    ∑ ii : Fin 5 → A, (if t.isBig = true ∧ mex a0 t ii then cntO D (mono a0 els rn t ii) else 0) =
      if t.isBig = true then NU els rn D * St a0 els rn D t else 0 := by
  split_ifs with ht
  · rw [St, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ii _ => ?_
    by_cases hm : mex a0 t ii
    · rw [if_pos ⟨ht, hm⟩, if_pos hm, cntO_mono a0 els rn D hels t ii hm hk, mul_comm]
    · rw [if_neg (fun h => hm h.2), if_neg hm, mul_zero]
  · exact Finset.sum_eq_zero fun ii _ => if_neg fun h => ht h.1

theorem tag_sum_small' (hels : a0 ∈ els) (t : MT) (ht : t ≠ .one) :
    ∑ ii : Fin 5 → A, (if t.isBig = false ∧ mex a0 t ii then cntO D (mono a0 els rn t ii) else 0) =
      if t.isBig = false then NU els rn D * St a0 els rn D t else 0 :=
  tag_sum_small a0 els rn D hels t (kinds_gZ0 t ht)

theorem tag_sum_big' (hels : a0 ∈ els) (t : MT) (ht : t ≠ .one) :
    ∑ ii : Fin 5 → A, (if t.isBig = true ∧ mex a0 t ii then cntO D (mono a0 els rn t ii) else 0) =
      if t.isBig = true then NU els rn D * St a0 els rn D t else 0 :=
  tag_sum_big a0 els rn D hels t (kinds_gZ0 t ht)

theorem St_wfA (hels : a0 ∈ els) : St a0 els rn D .wfA = if IsWF A then 1 else 0 := by
  unfold St
  have : ∀ ii : Fin 5 → A, (if mex a0 .wfA ii then c0 a0 els rn D .wfA ii else 0) =
      if IsWF A ∧ ii = fun _ => a0 then 1 else 0 := by
    intro ii
    have hp : Padded a0 0 ii ↔ ii = fun _ => a0 :=
      ⟨fun h => funext fun j => h j (Nat.zero_le _), fun h j _ => by rw [h]⟩
    simp only [mex, hp]
    split_ifs with h
    · exact cntO_empty D _ (mono0_wfA a0 els rn ii)
    · rfl
  simp only [this, ite_and, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs <;> simp

theorem sum_small (hels : a0 ∈ els) :
    ∑ i : SIdx a0, cntO D (mono a0 els rn i.1.1 i.1.2) =
      1 + NU els rn D * (St a0 els rn D .wfA + St a0 els rn D .sRoot + St a0 els rn D .sAnd +
        St a0 els rn D .sOr + St a0 els rn D .sAll + St a0 els rn D .sEx + St a0 els rn D .sEq +
        St a0 els rn D .sPos + ∑ k, ∑ c, St a0 els rn D (.sNode k c)) := by
  rw [sum_subtype_ite' (fun p : MT × (Fin 5 → A) => p.1.isBig = false ∧ mex a0 p.1 p.2)
    (fun p => cntO D (mono a0 els rn p.1 p.2)), Fintype.sum_prod_type, sum_MT]
  simp (disch := simp) only [tag_sum_small' a0 els rn D hels, tag_sum_one]
  simp only [MT.isBig, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false,
    Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
  ring

theorem sum_big (hels : a0 ∈ els) :
    ∑ i : BIdx a0, cntO D (mono a0 els rn i.1.1 i.1.2) =
      NU els rn D * (St a0 els rn D .bRoot + St a0 els rn D .bNode1 + St a0 els rn D .bAnd +
        St a0 els rn D .bOr + St a0 els rn D .bAll + St a0 els rn D .bEx + St a0 els rn D .bEq +
        St a0 els rn D .bNeq + St a0 els rn D .bPos + St a0 els rn D .bNeg +
        ∑ k, ∑ k', St a0 els rn D (.bNode2 k k')) := by
  rw [sum_subtype_ite' (fun p : MT × (Fin 5 → A) => p.1.isBig = true ∧ mex a0 p.1 p.2)
    (fun p => cntO D (mono a0 els rn p.1 p.2)), Fintype.sum_prod_type, sum_MT]
  have hone : ∑ ii : Fin 5 → A, (if MT.isBig .one = true ∧ mex a0 .one ii then
      cntO D (mono a0 els rn .one ii) else 0) = 0 :=
    Finset.sum_eq_zero fun ii _ => if_neg (by simp [MT.isBig])
  simp (disch := simp) only [tag_sum_big' a0 els rn D hels, hone]
  simp only [MT.isBig, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false,
    Finset.sum_const_zero, add_zero, zero_add, ← Finset.mul_sum]
  ring

theorem St_pair {sm bg : MT} (hmex : ∀ ii : Fin 5 → A, mex a0 sm ii ↔ mex a0 bg ii)
    (hle : ∀ ii, mex a0 bg ii → c0 a0 els rn D sm ii ≤ c0 a0 els rn D bg ii) :
    St a0 els rn D sm ≤ St a0 els rn D bg ∧
      (St a0 els rn D sm = St a0 els rn D bg ↔
        ∀ ii, mex a0 bg ii → c0 a0 els rn D sm ii = c0 a0 els rn D bg ii) := by
  have hpt : ∀ ii, (if mex a0 sm ii then c0 a0 els rn D sm ii else 0) ≤
      (if mex a0 bg ii then c0 a0 els rn D bg ii else 0) := by
    intro ii
    by_cases h : mex a0 bg ii
    · rw [if_pos ((hmex ii).mpr h), if_pos h]; exact hle ii h
    · rw [if_neg (fun h' => h ((hmex ii).mp h')), if_neg h]
  refine ⟨Finset.sum_le_sum fun ii _ => hpt ii, ?_⟩
  unfold St
  rw [Finset.sum_eq_sum_iff_of_le fun ii _ => hpt ii]
  refine ⟨fun h ii hm => ?_, fun h ii _ => ?_⟩
  · have := h ii (Finset.mem_univ _)
    rwa [if_pos ((hmex ii).mpr hm), if_pos hm] at this
  · by_cases hm : mex a0 bg ii
    · rw [if_pos ((hmex ii).mpr hm), if_pos hm, h ii hm]
    · rw [if_neg (fun h' => hm ((hmex ii).mp h')), if_neg hm]

theorem St_zero (t : MT) :
    St a0 els rn D t = 0 ↔ ∀ ii, mex a0 t ii → c0 a0 els rn D t ii = 0 := by
  unfold St
  rw [Finset.sum_eq_zero_iff]
  refine ⟨fun h ii hm => ?_, fun h ii _ => ?_⟩
  · have := h ii (Finset.mem_univ _); rwa [if_pos hm] at this
  · split_ifs with hm
    · exact h ii hm
    · rfl

/-- The semantic content of the tightness of all the constraints. -/
def Tight : Prop :=
  (∀ ii, mex a0 .bRoot ii → ∀ v, Uall els rn D v → tD els rn D (ii 0) v) ∧
  (∀ ii, mex a0 .bAnd ii → ∀ (v : A → D.Dom) d, Uall els rn D v → uD els rn D d →
    sD els rn D .and (ii 0) (ii 0) (ii 0) v d → tD els rn D (ii 1) v) ∧
  (∀ ii, mex a0 .bOr ii → ∀ (v : A → D.Dom) d, Uall els rn D v → uD els rn D d →
    sD els rn D .or (ii 0) (ii 1) (ii 0) v d → tD els rn D (ii 1) v) ∧
  (∀ ii, mex a0 .bAll ii → ∀ (v : A → D.Dom) d z, Uall els rn D v → uD els rn D d →
    uD els rn D z → sD els rn D .all (ii 0) (ii 0) (ii 0) v d →
    tD els rn D (ii 2) (fun p => if p = ii 1 then z else v p)) ∧
  (∀ ii, mex a0 .bEx ii → ∀ (v : A → D.Dom) d, Uall els rn D v → uD els rn D d →
    sD els rn D .ex (ii 0) (ii 1) (ii 2) v d →
    tD els rn D (ii 2) (fun p => if p = ii 1 then d else v p)) ∧
  (∀ ii, mex a0 .bEq ii → ∀ (v : A → D.Dom) d, Uall els rn D v → uD els rn D d →
    sD els rn D .eq (ii 0) (ii 1) (ii 2) v d → v (ii 1) = v (ii 2)) ∧
  (∀ ii, mex a0 .bNeq ii → ∀ (v : A → D.Dom) d, Uall els rn D v → uD els rn D d →
    sD els rn D .neq (ii 0) (ii 1) (ii 2) v d → v (ii 1) ≠ v (ii 2)) ∧
  (∀ ii, mex a0 .bPos ii → ∀ (v : A → D.Dom) d, Uall els rn D v → uD els rn D d →
    sD els rn D .pos (ii 0) (ii 1) (ii 0) v d →
    rD els rn D (ii 1) (fun p => v (argSel (ii 0) p))) ∧
  (∀ ii, mex a0 .bNeg ii → ∀ (v : A → D.Dom) d (w : A → D.Dom), Uall els rn D v →
    uD els rn D d → (∀ a, ¬ HasArgAt (ii 0) a → uD els rn D (w a)) →
    sD els rn D .neg (ii 0) (ii 1) (ii 0) v d →
    ¬ rD els rn D (ii 1) (fun p => if HasArgAt (ii 0) p then v (argSel (ii 0) p) else w p)) ∧
  (∀ g v, IsWF A → TS els rn D g v → Kc els rn D g v = 1)

/-- The small side (without `1` and the `A`-term). -/
noncomputable def smallS : ℕ :=
  St a0 els rn D .sRoot + St a0 els rn D .sAnd + St a0 els rn D .sOr + St a0 els rn D .sAll +
    St a0 els rn D .sEx + St a0 els rn D .sEq + St a0 els rn D .sPos +
    ∑ k, ∑ c, St a0 els rn D (.sNode k c)

/-- The big side. -/
noncomputable def bigS : ℕ :=
  St a0 els rn D .bRoot + St a0 els rn D .bNode1 + St a0 els rn D .bAnd + St a0 els rn D .bOr +
    St a0 els rn D .bAll + St a0 els rn D .bEx + St a0 els rn D .bEq + St a0 els rn D .bNeq +
    St a0 els rn D .bPos + St a0 els rn D .bNeg + ∑ k, ∑ k', St a0 els rn D (.bNode2 k k')

theorem small_le_big (hels : a0 ∈ els) :
    smallS a0 els rn D ≤ bigS a0 els rn D ∧ (smallS a0 els rn D = bigS a0 els rn D ↔
      Tight a0 els rn D) := by
  obtain ⟨r1, r2⟩ := St_pair a0 els rn D (sm := .sRoot) (bg := .bRoot) (fun _ => Iff.rfl)
    fun ii hm => (pair_root a0 els rn D ii hels hm).1
  obtain ⟨a1, a2⟩ := St_pair a0 els rn D (sm := .sAnd) (bg := .bAnd) (fun _ => Iff.rfl)
    fun ii hm => (pair_and a0 els rn D ii hels hm).1
  obtain ⟨o1, o2⟩ := St_pair a0 els rn D (sm := .sOr) (bg := .bOr) (fun _ => Iff.rfl)
    fun ii hm => (pair_or a0 els rn D ii hels hm).1
  obtain ⟨l1, l2⟩ := St_pair a0 els rn D (sm := .sAll) (bg := .bAll) (fun _ => Iff.rfl)
    fun ii hm => (pair_all a0 els rn D ii hels hm).1
  obtain ⟨e1, e2⟩ := St_pair a0 els rn D (sm := .sEx) (bg := .bEx) (fun _ => Iff.rfl)
    fun ii hm => (pair_ex a0 els rn D ii hels hm).1
  obtain ⟨q1, q2⟩ := St_pair a0 els rn D (sm := .sEq) (bg := .bEq) (fun _ => Iff.rfl)
    fun ii hm => (pair_eq a0 els rn D ii hels hm).1
  obtain ⟨p1, p2⟩ := St_pair a0 els rn D (sm := .sPos) (bg := .bPos) (fun _ => Iff.rfl)
    fun ii hm => (pair_pos a0 els rn D ii hels hm).1
  obtain ⟨n1, n2⟩ := node_ineq a0 els rn D hels
  have z1 := St_zero a0 els rn D .bNeq
  have z2 := St_zero a0 els rn D .bNeg
  unfold smallS bigS
  refine ⟨by omega, ?_⟩
  have key : (St a0 els rn D .sRoot = St a0 els rn D .bRoot ∧
      St a0 els rn D .sAnd = St a0 els rn D .bAnd ∧ St a0 els rn D .sOr = St a0 els rn D .bOr ∧
      St a0 els rn D .sAll = St a0 els rn D .bAll ∧ St a0 els rn D .sEx = St a0 els rn D .bEx ∧
      St a0 els rn D .sEq = St a0 els rn D .bEq ∧ St a0 els rn D .bNeq = 0 ∧
      St a0 els rn D .sPos = St a0 els rn D .bPos ∧ St a0 els rn D .bNeg = 0 ∧
      ∑ k, ∑ c, St a0 els rn D (.sNode k c) =
        St a0 els rn D .bNode1 + ∑ k, ∑ k', St a0 els rn D (.bNode2 k k')) ↔
      Tight a0 els rn D := by
    rw [r2, a2, o2, l2, e2, q2, z1, p2, z2, n2]
    unfold Tight
    refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_
      (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ Iff.rfl))))))))
    · exact forall_congr' fun ii => ⟨fun h hm => (pair_root a0 els rn D ii hels hm).2.mp (h hm),
        fun h hm => (pair_root a0 els rn D ii hels hm).2.mpr (h hm)⟩
    · exact forall_congr' fun ii => ⟨fun h hm => (pair_and a0 els rn D ii hels hm).2.mp (h hm),
        fun h hm => (pair_and a0 els rn D ii hels hm).2.mpr (h hm)⟩
    · exact forall_congr' fun ii => ⟨fun h hm => (pair_or a0 els rn D ii hels hm).2.mp (h hm),
        fun h hm => (pair_or a0 els rn D ii hels hm).2.mpr (h hm)⟩
    · exact forall_congr' fun ii => ⟨fun h hm => (pair_all a0 els rn D ii hels hm).2.mp (h hm),
        fun h hm => (pair_all a0 els rn D ii hels hm).2.mpr (h hm)⟩
    · exact forall_congr' fun ii => ⟨fun h hm => (pair_ex a0 els rn D ii hels hm).2.mp (h hm),
        fun h hm => (pair_ex a0 els rn D ii hels hm).2.mpr (h hm)⟩
    · exact forall_congr' fun ii => ⟨fun h hm => (pair_eq a0 els rn D ii hels hm).2.mp (h hm),
        fun h hm => (pair_eq a0 els rn D ii hels hm).2.mpr (h hm)⟩
    · exact forall_congr' fun ii => ⟨fun h hm => (pair_neq a0 els rn D ii hels hm).mp (h hm),
        fun h hm => (pair_neq a0 els rn D ii hels hm).mpr (h hm)⟩
    · exact forall_congr' fun ii => ⟨fun h hm => (pair_pos a0 els rn D ii hels hm).2.mp (h hm),
        fun h hm => (pair_pos a0 els rn D ii hels hm).2.mpr (h hm)⟩
    · exact forall_congr' fun ii => ⟨fun h hm => (pair_neg a0 els rn D ii hels hm).mp (h hm),
        fun h hm => (pair_neg a0 els rn D ii hels hm).mpr (h hm)⟩
  rw [← key]
  constructor
  · intro h; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩; omega

end Sums

end Proof
