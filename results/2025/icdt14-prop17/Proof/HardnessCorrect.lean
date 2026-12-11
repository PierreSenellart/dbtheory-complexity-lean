import Proof.Hardness

/-!
# Correctness of the reduction from Exact Cover

The relations of the interpreted structure in closed form (`point_iff'`,
`dist_P`, `ratVal_dist`, …), the metric, the threshold and the inconsistency
of the database (which hold for every input), and the equivalence between
repairs and exact covers (`repair_of_cover`, `cover_of_repair`). The images are
well-formed (`wf_map`), so the reduction lands in `Spec.wellFormed ⊓ Spec.problem`
(`RepairProof.Hard.reduction`), whence NP-hardness (`RepairProof.Hard.hard`).
-/

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure DescriptiveComplexity Spec

set_option autoImplicit false

namespace RepairProof.Hard

variable {A : Type} [Language.setSystem.Structure A] [LinearOrder A]

section Realize
variable {α : Type} {v : α → A}

@[simp] theorem realize_elemF {x : α} : (elemF x).Realize v ↔ SSElem (v x) := by
  rw [elemF, Formula.realize_rel₁]; exact Iff.rfl
@[simp] theorem realize_famF {x : α} : (famF x).Realize v ↔ SSFam (v x) := by
  rw [famF, Formula.realize_rel₁]; exact Iff.rfl
@[simp] theorem realize_memF {x s : α} : (memF x s).Realize v ↔ SSMem (v x) (v s) := by
  rw [memF, Formula.realize_rel₂]; exact Iff.rfl
@[simp] theorem realize_eqF {x y : α} : (eqF x y).Realize v ↔ v x = v y := by
  simp [eqF]
@[simp] theorem realize_mnF {x : α} : (mnF x).Realize v ↔ IsBot (v x) := by
  simp [mnF]

/-- Validity of an index for a kind of points. -/
def OK : PK → A → Prop
  | .el, a => SSElem a
  | .st, a => SSFam a
  | .d0, a => IsBot a
  | .d1, a => IsBot a

/-- Adjacency. -/
def Adj : PK → PK → A → A → Prop
  | .el, .st, a, b => SSMem a b
  | .st, .el, a, b => SSMem b a
  | .d0, .d1, _, _ => True
  | .d1, .d0, _, _ => True
  | _, _, _, _ => False

@[simp] theorem realize_okF {k : PK} {a : α} : (okF k a).Realize v ↔ OK k (v a) := by
  cases k <;> simp [okF, OK]
@[simp] theorem realize_ptF {k : PK} {a b : α} :
    (ptF k a b).Realize v ↔ OK k (v a) ∧ IsBot (v b) := by
  simp [ptF]
@[simp] theorem realize_mmF {a b : α} : (mmF a b).Realize v ↔ IsBot (v a) ∧ IsBot (v b) := by
  simp [mmF]
@[simp] theorem realize_adjF {k k' : PK} {a b : α} :
    (adjF k k' a b).Realize v ↔ Adj k k' (v a) (v b) := by
  cases k <;> cases k' <;> simp [adjF, Adj]
@[simp] theorem realize_sameF {k k' : PK} {a b : α} :
    (sameF k k' a b).Realize v ↔ k = k' ∧ v a = v b := by
  unfold sameF; split_ifs with h <;> simp [h]
@[simp] theorem realize_patF {n : ℕ} {t pat : Fin n → HTag} {φ : SO.Formula α} :
    (patF t pat φ).Realize v ↔ t = pat ∧ φ.Realize v := by
  unfold patF; split_ifs with h <;> simp [h]

end Realize

/-- An element of the interpreted structure. -/
def mk (t : HTag) (a b : A) : interp.Map A := (t, ![a, b])

theorem eta (x : interp.Map A) : x = mk x.1 (x.2 0) (x.2 1) := by
  rcases x with ⟨t, w⟩
  simp only [mk]
  congr 1
  funext j; fin_cases j <;> rfl

theorem mk_inj {t t' : HTag} {a b a' b' : A} : mk t a b = mk t' a' b' ↔ t = t' ∧ a = a' ∧ b = b' := by
  constructor
  · intro h
    have h1 : (mk t a b).1 = (mk t' a' b').1 := by rw [h]
    have h2 : (mk t a b).2 0 = (mk t' a' b').2 0 := by rw [h]
    have h3 : (mk t a b).2 1 = (mk t' a' b').2 1 := by rw [h]
    exact ⟨h1, h2, h3⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

theorem relMap1 (R : Spec.L.Relations 1) (x : interp.Map A) :
    RelMap R ![x] ↔ (interp.relFormula R ![x.1]).Realize (fun p => x.2 p.2) := by
  rw [FOInterpretation.relMap_map]
  have h1 : (fun i => (![x] i).1) = ![x.1] := by funext i; fin_cases i; rfl
  have h2 : (fun p : Fin 1 × Fin 2 => (![x] p.1).2 p.2) = (fun p => x.2 p.2) := by
    funext p; rcases p with ⟨i, j⟩; fin_cases i; rfl
  rw [h1, h2]

theorem point_iff (x : interp.Map A) :
    RPPoint x ↔ ∃ k, x.1 = .pt k ∧ OK k (x.2 0) ∧ IsBot (x.2 1) := by
  show RelMap Spec.rpPoint ![x] ↔ _
  rw [relMap1]
  simp [interp, pointR, funext_iff, Fin.forall_fin_one]

end RepairProof.Hard

namespace RepairProof.Hard
variable {A : Type} [Language.setSystem.Structure A] [LinearOrder A]

theorem relMap2 (R : Spec.L.Relations 2) (x y : interp.Map A) :
    RelMap R ![x, y] ↔ (interp.relFormula R ![x.1, y.1]).Realize
      (fun p => (![x, y] p.1).2 p.2) := by
  rw [FOInterpretation.relMap_map]
  have h1 : (fun i => (![x, y] i).1) = ![x.1, y.1] := by funext i; fin_cases i <;> rfl
  rw [h1]

theorem relMap3 (R : Spec.L.Relations 3) (x y z : interp.Map A) :
    RelMap R ![x, y, z] ↔ (interp.relFormula R ![x.1, y.1, z.1]).Realize
      (fun p => (![x, y, z] p.1).2 p.2) := by
  rw [FOInterpretation.relMap_map]
  have h1 : (fun i => (![x, y, z] i).1) = ![x.1, y.1, z.1] := by funext i; fin_cases i <;> rfl
  rw [h1]

@[simp] theorem mk_fst (t : HTag) (a b : A) : (mk t a b).1 = t := rfl
@[simp] theorem mk_snd0 (t : HTag) (a b : A) : (mk t a b).2 0 = a := rfl
@[simp] theorem mk_snd1 (t : HTag) (a b : A) : (mk t a b).2 1 = b := rfl

theorem mk_surj (x : interp.Map A) : ∃ t a b, x = mk t a b := ⟨_, _, _, eta x⟩

theorem attr_mk (t : HTag) (a b : A) : RPAttr (mk t a b) ↔ t = .attr ∧ IsBot a ∧ IsBot b := by
  show RelMap Spec.rpAttr ![mk t a b] ↔ _
  rw [relMap1]
  simp [interp, attrR, funext_iff, Fin.forall_fin_one]

theorem point_mk (t : HTag) (a b : A) : RPPoint (mk t a b) ↔ ∃ k, t = .pt k ∧ OK k a ∧ IsBot b := by
  show RelMap Spec.rpPoint ![mk t a b] ↔ _
  rw [relMap1]
  simp [interp, pointR, funext_iff, Fin.forall_fin_one]

theorem cell_mk (t : HTag) (a b : A) :
    RPCell (mk t a b) ↔ (t = .cell ∧ SSElem a ∧ IsBot b) ∨ (t = .dcell ∧ IsBot a ∧ IsBot b) := by
  show RelMap Spec.rpCell ![mk t a b] ↔ _
  rw [relMap1]
  simp [interp, cellR, funext_iff, Fin.forall_fin_one, OK]

theorem label_mk (t : HTag) (a b : A) (t' : HTag) (a' b' : A) :
    RPLabel (mk t a b) (mk t' a' b') ↔ RPCell (mk t a b) ∧ RPAttr (mk t' a' b') := by
  rw [cell_mk, attr_mk]
  show RelMap Spec.rpLabel ![mk t a b, mk t' a' b'] ↔ _
  rw [relMap2]
  simp [interp, labelR, funext_iff, Fin.forall_fin_succ, OK]
  tauto

theorem val_mk (t : HTag) (a b : A) (t' : HTag) (a' b' : A) :
    RPVal (mk t a b) (mk t' a' b') ↔
      (t = .cell ∧ t' = .pt .el ∧ SSElem a ∧ IsBot b ∧ a' = a ∧ IsBot b') ∨
      (t = .dcell ∧ t' = .pt .d0 ∧ IsBot a ∧ IsBot b ∧ IsBot a' ∧ IsBot b') := by
  show RelMap Spec.rpVal ![mk t a b, mk t' a' b'] ↔ _
  rw [relMap2]
  simp [interp, valR, funext_iff, Fin.forall_fin_succ, OK]
  tauto

theorem prof_mk (t : HTag) (a b : A) (t' : HTag) (a' b' : A) :
    RPProf (mk t a b) (mk t' a' b') ↔
      (∃ k, t = .pt k ∧ OK k a ∧ IsBot b ∧ t' = .p0 ∧ IsBot a' ∧ IsBot b') ∨
      (t = .pt .st ∧ SSFam a ∧ IsBot b ∧ t' = .pf ∧ a' = a ∧ IsBot b') ∨
      (t = .pt .d1 ∧ IsBot a ∧ IsBot b ∧ t' = .p1 ∧ IsBot a' ∧ IsBot b') := by
  show RelMap Spec.rpProf ![mk t a b, mk t' a' b'] ↔ _
  rw [relMap2]
  simp [interp, profR, funext_iff, Fin.forall_fin_succ, OK]
  aesop

theorem unit_mk (t : HTag) (a b : A) (t' : HTag) (a' b' : A) (t'' : HTag) (a'' b'' : A) :
    RPUnit (mk t a b) (mk t' a' b') (mk t'' a'' b'') ↔
      (t = .pf ∧ SSFam a ∧ IsBot b ∧ t' = .attr ∧ IsBot a' ∧ IsBot b' ∧ t'' = .pt .el ∧
        SSElem a'' ∧ IsBot b'' ∧ SSMem a'' a) ∨
      (t = .p1 ∧ IsBot a ∧ IsBot b ∧ t' = .attr ∧ IsBot a' ∧ IsBot b' ∧ t'' = .pt .d1 ∧
        IsBot a'' ∧ IsBot b'') := by
  show RelMap Spec.rpUnit ![mk t a b, mk t' a' b', mk t'' a'' b''] ↔ _
  rw [relMap3]
  simp [interp, unitR, funext_iff, Fin.forall_fin_succ, OK]
  tauto

theorem dist_mk (t : HTag) (a b : A) (t' : HTag) (a' b' : A) (t'' : HTag) (a'' b'' : A) :
    RPDist (mk t a b) (mk t' a' b') (mk t'' a'' b'') ↔
      ∃ k k', t = .pt k ∧ t' = .pt k' ∧ t'' = .dist k k' ∧ OK k a ∧ IsBot b ∧ OK k' a' ∧
        IsBot b' ∧ a'' = a ∧ b'' = a' := by
  show RelMap Spec.rpDist ![mk t a b, mk t' a' b', mk t'' a'' b''] ↔ _
  rw [relMap3]
  simp [interp, distR, funext_iff, Fin.forall_fin_succ]
  aesop

theorem thr_mk (t : HTag) (a b : A) : RPThr (mk t a b) ↔ t = .thr ∧ IsBot a ∧ IsBot b := by
  show RelMap Spec.rpThr ![mk t a b] ↔ _
  rw [relMap1]
  simp [interp, thrR, funext_iff, Fin.forall_fin_one]

theorem neg_mk (x : interp.Map A) : ¬ RPNeg x := by
  show ¬ RelMap Spec.rpNeg ![x]
  rw [relMap1]
  simp [interp]

theorem num_mk (t : HTag) (a b : A) (t' : HTag) (a' b' : A) :
    RPNum (mk t a b) (mk t' a' b') ↔
      (∃ k k', t = .dist k k' ∧ ((t' = .pos false ∧ Adj k k' a b) ∨
        (t' = .pos true ∧ ¬(k = k' ∧ a = b) ∧ ¬Adj k k' a b))) ∨
      (t = .thr ∧ t' = .pos false) := by
  show RelMap Spec.rpNum ![mk t a b, mk t' a' b'] ↔ _
  rw [relMap2]
  simp [interp, numR, funext_iff, Fin.forall_fin_succ]
  aesop

theorem den_mk (t : HTag) (a b : A) (t' : HTag) (a' b' : A) :
    RPDen (mk t a b) (mk t' a' b') ↔
      (∃ k k', t = .dist k k' ∧ t' = .pos false) ∨ (t = .thr ∧ t' = .pos false) := by
  show RelMap Spec.rpDen ![mk t a b, mk t' a' b'] ↔ _
  rw [relMap2]
  simp [interp, denR, funext_iff, Fin.forall_fin_succ]

theorem posn_mk (t : HTag) (a b : A) :
    RPPosn (mk t a b) ↔ ∃ c, t = .pos c ∧ IsBot a ∧ IsBot b := by
  show RelMap Spec.rpPosn ![mk t a b] ↔ _
  rw [relMap1]
  simp [interp, posnR, funext_iff, Fin.forall_fin_one]

theorem le_mk (t : HTag) (a b : A) (t' : HTag) (a' b' : A) :
    RPLe (mk t a b) (mk t' a' b') ↔ ∃ c c', c ≤ c' ∧ t = .pos c ∧ t' = .pos c' := by
  show RelMap Spec.rpLe ![mk t a b, mk t' a' b'] ↔ _
  rw [relMap2]
  simp [interp, leR, funext_iff, Fin.forall_fin_succ]
  aesop


section Canon

variable (m : A)

/-- The point of kind `k` and index `a`. -/
abbrev P (k : PK) (a : A) : interp.Map A := mk (.pt k) a m
/-- The cell of the ground element `a`. -/
abbrev cellE (a : A) : interp.Map A := mk .cell a m
/-- The dummy cell. -/
abbrev dcell : interp.Map A := mk .dcell m m
/-- The attribute. -/
abbrev α0 : interp.Map A := mk .attr m m
/-- The empty profile. -/
abbrev prof0 : interp.Map A := mk .p0 m m
/-- The full profile of the set `s`. -/
abbrev pfull (s : A) : interp.Map A := mk .pf s m
/-- The profile `(1)` of the dummy point `D1`. -/
abbrev prof1 : interp.Map A := mk .p1 m m
/-- The threshold. -/
abbrev thr0 : interp.Map A := mk .thr m m

variable {m} (hm : ∀ a : A, IsBot a ↔ a = m)
include hm

theorem attr_iff' (x : interp.Map A) : RPAttr x ↔ x = α0 m := by
  obtain ⟨t, a, b, rfl⟩ := mk_surj x
  rw [attr_mk, mk_inj, hm, hm]

theorem point_iff' (x : interp.Map A) : RPPoint x ↔ ∃ k a, OK k a ∧ x = P m k a := by
  obtain ⟨t, a, b, rfl⟩ := mk_surj x
  rw [point_mk]
  simp only [mk_inj, hm]
  aesop

theorem cell_iff' (x : interp.Map A) :
    RPCell x ↔ (∃ a, SSElem a ∧ x = cellE m a) ∨ x = dcell m := by
  obtain ⟨t, a, b, rfl⟩ := mk_surj x
  rw [cell_mk]
  simp only [mk_inj, hm]
  aesop

theorem label_iff' (c a : interp.Map A) : RPLabel c a ↔ RPCell c ∧ a = α0 m := by
  obtain ⟨t, x, y, rfl⟩ := mk_surj c
  obtain ⟨t', x', y', rfl⟩ := mk_surj a
  rw [label_mk, attr_iff' hm]

theorem val_iff' (c v : interp.Map A) :
    RPVal c v ↔ (∃ a, SSElem a ∧ c = cellE m a ∧ v = P m .el a) ∨ (c = dcell m ∧ v = P m .d0 m) := by
  obtain ⟨t, a, b, rfl⟩ := mk_surj c
  obtain ⟨t', a', b', rfl⟩ := mk_surj v
  rw [val_mk]
  simp only [mk_inj, hm]
  aesop

theorem prof_iff' (v Q : interp.Map A) :
    RPProf v Q ↔ (RPPoint v ∧ Q = prof0 m) ∨ (∃ s, SSFam s ∧ v = P m .st s ∧ Q = pfull m s) ∨
      (v = P m .d1 m ∧ Q = prof1 m) := by
  obtain ⟨t, a, b, rfl⟩ := mk_surj v
  obtain ⟨t', a', b', rfl⟩ := mk_surj Q
  rw [prof_mk, point_mk]
  simp only [mk_inj, hm]
  aesop

theorem unit_iff' (Q a u : interp.Map A) :
    RPUnit Q a u ↔ (∃ s x, SSFam s ∧ SSElem x ∧ SSMem x s ∧ Q = pfull m s ∧ a = α0 m ∧ u = P m .el x) ∨
      (Q = prof1 m ∧ a = α0 m ∧ u = P m .d1 m) := by
  obtain ⟨t, x, y, rfl⟩ := mk_surj Q
  obtain ⟨t', x', y', rfl⟩ := mk_surj a
  obtain ⟨t'', x'', y'', rfl⟩ := mk_surj u
  rw [unit_mk]
  simp only [mk_inj, hm]
  aesop

theorem dist_iff' (x y r : interp.Map A) :
    RPDist x y r ↔ ∃ k a k' a', OK k a ∧ OK k' a' ∧ x = P m k a ∧ y = P m k' a' ∧
      r = mk (.dist k k') a a' := by
  obtain ⟨t, a, b, rfl⟩ := mk_surj x
  obtain ⟨t', a', b', rfl⟩ := mk_surj y
  obtain ⟨t'', a'', b'', rfl⟩ := mk_surj r
  rw [dist_mk]
  simp only [mk_inj, hm]
  aesop

theorem thr_iff' (x : interp.Map A) : RPThr x ↔ x = thr0 m := by
  obtain ⟨t, a, b, rfl⟩ := mk_surj x
  rw [thr_mk, mk_inj, hm, hm]

end Canon


section Rat

open Classical

/-- The distance between the points of kinds `k`, `k'` and indices `a`, `b`. -/
noncomputable def δv (k k' : PK) (a b : A) : ℚ :=
  if k = k' ∧ a = b then 0 else if Adj k k' a b then 1 else 2

theorem adj_ne {k k' : PK} {a b : A} (h : Adj k k' a b) : k ≠ k' := by
  cases k <;> cases k' <;> simp_all [Adj]


variable {m : A} (hm : ∀ a : A, IsBot a ↔ a = m)
include hm

/-- The two bit positions, in order. -/
def posE (m : A) : Fin 2 → interp.Map A := ![mk (.pos false) m m, mk (.pos true) m m]

theorem binEnum_pos : BinEnum (RPLe (A := interp.Map A)) RPPosn (posE m) where
  injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [posE, mk_inj]
  posn_iff q := by
    obtain ⟨t, a, b, rfl⟩ := mk_surj q
    rw [posn_mk]
    constructor
    · rintro ⟨c, rfl, ha, hb⟩
      rw [hm] at ha hb
      subst ha hb
      cases c
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨i, hi⟩
      fin_cases i <;> simp_all [posE, mk_inj, hm]
  le_iff i j := by
    fin_cases i <;> fin_cases j <;> simp [posE, le_mk]

theorem binNum_pos (b : interp.Map A → Prop) :
    binNum RPLe RPPosn b =
      (if b (mk (.pos false) m m) then 1 else 0) + (if b (mk (.pos true) m m) then 2 else 0) := by
  classical
  rw [(binEnum_pos hm).binNum_eq_sum, Fin.sum_univ_two]
  simp [posE]

theorem ratVal_dist (k k' : PK) (a b : A) : ratVal (mk (.dist k k') a b) = δv k k' a b := by
  classical
  unfold ratVal δv
  rw [if_neg (neg_mk _), binNum_pos hm, binNum_pos hm]
  simp only [num_mk, den_mk]
  by_cases hs : k = k' ∧ a = b
  · obtain ⟨rfl, rfl⟩ := hs
    have hna : ¬ Adj k k a a := fun h => adj_ne h rfl
    simp [hna]
  · by_cases ha : Adj k k' a b
    · simp [hs, ha]
    · simp [hs, ha]

theorem ratVal_thr : ratVal (thr0 m) = 1 := by
  classical
  unfold ratVal
  rw [if_neg (neg_mk _), binNum_pos hm, binNum_pos hm]
  simp [num_mk, den_mk]

end Rat


section Main

open Classical

theorem adj_symm {k k' : PK} {a b : A} : Adj k k' a b ↔ Adj k' k b a := by
  cases k <;> cases k' <;> simp [Adj]

theorem δv_nonneg (k k' : PK) (a b : A) : 0 ≤ δv k k' a b := by
  unfold δv; split_ifs <;> norm_num

theorem δv_le_two (k k' : PK) (a b : A) : δv k k' a b ≤ 2 := by
  unfold δv; split_ifs <;> norm_num

theorem δv_eq_zero {k k' : PK} {a b : A} : δv k k' a b = 0 ↔ k = k' ∧ a = b := by
  unfold δv; split_ifs with h1 h2 <;> simp_all

theorem one_le_δv {k k' : PK} {a b : A} (h : ¬ (k = k' ∧ a = b)) : 1 ≤ δv k k' a b := by
  unfold δv; split_ifs <;> simp_all

theorem δv_symm (k k' : PK) (a b : A) : δv k k' a b = δv k' k b a := by
  unfold δv
  by_cases h : k = k' ∧ a = b
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · have h' : ¬ (k' = k ∧ b = a) := fun h' => h ⟨h'.1.symm, h'.2.symm⟩
    rw [if_neg h, if_neg h', adj_symm]

theorem δv_le_one {k k' : PK} {a b : A} : δv k k' a b ≤ 1 ↔ (k = k' ∧ a = b) ∨ Adj k k' a b := by
  unfold δv
  split_ifs with h1 h2 <;> simp_all <;> norm_num

theorem adj_el {k : PK} {a b : A} : Adj .el k a b ↔ k = .st ∧ SSMem a b := by
  cases k <;> simp [Adj]

theorem adj_d0 {k : PK} {a b : A} : Adj .d0 k a b ↔ k = .d1 := by
  cases k <;> simp [Adj]

variable {m : A} (hm : ∀ a : A, IsBot a ↔ a = m)
include hm

theorem ok_bot (k : PK) (hk : k = .d0 ∨ k = .d1) : OK k m := by
  rcases hk with rfl | rfl <;> exact (hm m).mpr rfl

theorem P_inj {k k' : PK} {a a' : A} : P m k a = P m k' a' ↔ k = k' ∧ a = a' := by
  rw [mk_inj]; simp

theorem dist_P (k k' : PK) (a a' : A) (r : interp.Map A) :
    RPDist (P m k a) (P m k' a') r ↔ OK k a ∧ OK k' a' ∧ r = mk (.dist k k') a a' := by
  rw [dist_iff' hm]
  constructor
  · rintro ⟨k1, a1, k1', a1', h1, h2, e1, e2, rfl⟩
    rw [P_inj hm] at e1 e2
    obtain ⟨rfl, rfl⟩ := e1
    obtain ⟨rfl, rfl⟩ := e2
    exact ⟨h1, h2, rfl⟩
  · rintro ⟨h1, h2, rfl⟩
    exact ⟨k, a, k', a', h1, h2, rfl, rfl, rfl⟩

theorem metric : IsMetricA (interp.Map A) := by
  intro x y hx hy rxy ryx hxy hyx
  obtain ⟨k, a, hk, rfl⟩ := (point_iff' hm x).mp hx
  obtain ⟨k', a', hk', rfl⟩ := (point_iff' hm y).mp hy
  obtain ⟨-, -, rfl⟩ := (dist_P hm _ _ _ _ _).mp hxy
  obtain ⟨-, -, rfl⟩ := (dist_P hm _ _ _ _ _).mp hyx
  rw [ratVal_dist hm, ratVal_dist hm]
  refine ⟨δv_nonneg _ _ _ _, by rw [δv_eq_zero, P_inj hm], δv_symm _ _ _ _,
    fun z hz rxz ryz hxz hyz => ?_⟩
  obtain ⟨k'', a'', hk'', rfl⟩ := (point_iff' hm z).mp hz
  obtain ⟨-, -, rfl⟩ := (dist_P hm _ _ _ _ _).mp hxz
  obtain ⟨-, -, rfl⟩ := (dist_P hm _ _ _ _ _).mp hyz
  rw [ratVal_dist hm, ratVal_dist hm]
  have n1 := δv_nonneg k k' a a'
  have n2 := δv_nonneg k' k'' a' a''
  by_cases h1 : k = k'' ∧ a = a''
  · rw [δv_eq_zero.mpr h1]; linarith
  by_cases h2 : k = k' ∧ a = a'
  · obtain ⟨rfl, rfl⟩ := h2; rw [δv_eq_zero.mpr ⟨rfl, rfl⟩]; linarith
  by_cases h3 : k' = k'' ∧ a' = a''
  · obtain ⟨rfl, rfl⟩ := h3; rw [δv_eq_zero.mpr ⟨rfl, rfl⟩]; linarith
  have := δv_le_two k k'' a a''
  have := one_le_δv h2
  have := one_le_δv h3
  linarith

theorem thresholdPos : ThresholdPos (interp.Map A) := by
  intro t ht
  rw [(thr_iff' hm t).mp ht, ratVal_thr hm]
  norm_num

theorem within_P (c : interp.Map A) (x0 : interp.Map A) (hval : ∀ x, RPVal c x ↔ x = x0)
    (kx : PK) (ax : A) (hx0 : x0 = P m kx ax) (hkx : OK kx ax) (k : PK) (b : A) (hk : OK k b) :
    WithinThreshold c (P m k b) ↔ δv kx k ax b ≤ 1 := by
  constructor
  · intro h
    have := h x0 (mk (.dist kx k) ax b) (thr0 m) ((hval x0).mpr rfl)
      (by rw [hx0]; exact (dist_P hm _ _ _ _ _).mpr ⟨hkx, hk, rfl⟩) ((thr_iff' hm _).mpr rfl)
    rwa [ratVal_dist hm, ratVal_thr hm] at this
  · intro h x r t hx hr ht
    rw [(hval x).mp hx, hx0] at hr
    obtain ⟨-, -, rfl⟩ := (dist_P hm _ _ _ _ _).mp hr
    rw [(thr_iff' hm t).mp ht, ratVal_dist hm, ratVal_thr hm]
    exact h

theorem val_cellE (a : A) (ha : SSElem a) (x : interp.Map A) : RPVal (cellE m a) x ↔ x = P m .el a := by
  rw [val_iff' hm]
  constructor
  · rintro (⟨a', -, h1, rfl⟩ | ⟨h1, -⟩)
    · rw [mk_inj] at h1; rw [h1.2.1]
    · rw [mk_inj] at h1; simp at h1
  · rintro rfl; exact Or.inl ⟨a, ha, rfl, rfl⟩

theorem val_dcell (x : interp.Map A) : RPVal (dcell m) x ↔ x = P m .d0 m := by
  rw [val_iff' hm]
  constructor
  · rintro (⟨a', -, h1, rfl⟩ | ⟨-, rfl⟩)
    · rw [mk_inj] at h1; simp at h1
    · rfl
  · rintro rfl; exact Or.inr ⟨rfl, rfl⟩

theorem within_cellE (a : A) (ha : SSElem a) (k : PK) (b : A) (hk : OK k b) :
    WithinThreshold (cellE m a) (P m k b) ↔ (k = .el ∧ b = a) ∨ (k = .st ∧ SSMem a b) := by
  rw [within_P hm _ _ (val_cellE hm a ha) .el a rfl ha k b hk, δv_le_one, adj_el]
  constructor
  · rintro (⟨rfl, rfl⟩ | h)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr h
  · rintro (⟨rfl, rfl⟩ | h)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr h

theorem within_dcell (k : PK) (b : A) (hk : OK k b) :
    WithinThreshold (dcell m) (P m k b) ↔ (k = .d0 ∧ b = m) ∨ k = .d1 := by
  rw [within_P hm _ _ (val_dcell hm) .d0 m rfl (ok_bot hm _ (Or.inl rfl)) k b hk, δv_le_one, adj_d0]
  constructor
  · rintro (⟨rfl, rfl⟩ | h)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr h
  · rintro (⟨rfl, rfl⟩ | h)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr h

variable [Finite A]

instance : Finite (interp.Map A) := interp.map_finite A

theorem notSat : ¬ SatisfiesA (interp.Map A) (fun c v => RPVal c v) := by
  intro h
  obtain ⟨Q, hQ, hcnt⟩ := h (P m .d0 m) ((point_iff' hm _).mpr ⟨.d0, m, ok_bot hm _ (Or.inl rfl), rfl⟩)
  have hQ0 : Q = prof0 m := by
    rcases (prof_iff' hm _ _).mp hQ with ⟨-, h⟩ | ⟨s, -, h, -⟩ | ⟨h, -⟩
    · exact h
    · rw [P_inj hm] at h; simp at h
    · rw [P_inj hm] at h; simp at h
  subst hQ0
  have h1 := hcnt (α0 m) ((attr_iff' hm _).mpr rfl)
  have hU : {u | RPUnit (prof0 m) (α0 m) u} = (∅ : Set (interp.Map A)) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hu
    rcases (unit_iff' hm _ _ _).mp hu with ⟨s, x, -, -, -, h, -⟩ | ⟨h, -⟩
    · rw [mk_inj] at h; simp at h
    · rw [mk_inj] at h; simp at h
  rw [hU, Set.ncard_empty] at h1
  beta_reduce at h1
  have hmem : dcell m ∈ {c | RPCell c ∧ RPLabel c (α0 m) ∧ RPVal c (P m .d0 m)} := by
    have hc : RPCell (dcell m) := (cell_iff' hm _).mpr (Or.inr rfl)
    exact ⟨hc, (label_iff' hm _ _).mpr ⟨hc, rfl⟩, (val_dcell hm _).mpr rfl⟩
  have := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, hmem⟩
  omega

theorem cellE_inj : Function.Injective (cellE m) := fun a b h => ((mk_inj).mp h).2.1

theorem Pel_inj : Function.Injective (P m .el) := fun a b h => ((mk_inj).mp h).2.1

theorem repair_of_cover (h : HasExactCover A) : RepairExists (interp.Map A) := by
  obtain ⟨G, hGfam, hcov, hdisj⟩ := h
  let sel : A → A := fun x => if h : ∃ s, G s ∧ SSMem x s then Classical.choose h else x
  have hsel : ∀ x, SSElem x → G (sel x) ∧ SSMem x (sel x) := fun x hx => by
    have h := hcov x hx
    simp only [sel, dif_pos h]
    exact Classical.choose_spec h
  have hsel_eq : ∀ x s, SSElem x → G s → SSMem x s → sel x = s := by
    intro x s hx hs hxs
    by_contra hne
    exact hdisj _ _ (hsel x hx).1 hs hne x hx ⟨(hsel x hx).2, hxs⟩
  let f : interp.Map A → interp.Map A := fun c =>
    if c.1 = .cell then P m .st (sel (c.2 0)) else P m .d1 m
  have hfc : ∀ a, f (cellE m a) = P m .st (sel a) := fun a => by simp [f]
  have hfd : f (dcell m) = P m .d1 m := by simp [f]
  have hbot : OK .d1 m := ok_bot hm _ (Or.inr rfl)
  refine ⟨f, fun c hc => ?_, fun v hv => ?_⟩
  · rcases (cell_iff' hm c).mp hc with ⟨a, ha, rfl⟩ | rfl
    · rw [hfc]
      have hfam : SSFam (sel a) := hGfam _ (hsel a ha).1
      exact ⟨(point_iff' hm _).mpr ⟨.st, _, hfam, rfl⟩,
        (within_cellE hm a ha .st _ hfam).mpr (Or.inr ⟨rfl, (hsel a ha).2⟩)⟩
    · rw [hfd]
      exact ⟨(point_iff' hm _).mpr ⟨.d1, m, hbot, rfl⟩, (within_dcell hm .d1 m hbot).mpr (Or.inr rfl)⟩
  · obtain ⟨k, b, hk, rfl⟩ := (point_iff' hm v).mp hv
    -- the counted cells
    have hS : ∀ X : Set (interp.Map A),
        (∀ c, c ∈ X ↔ (∃ x, SSElem x ∧ c = cellE m x ∧ P m .st (sel x) = P m k b) ∨
          (c = dcell m ∧ P m .d1 m = P m k b)) →
        {c | RPCell c ∧ RPLabel c (α0 m) ∧ f c = P m k b} = X := by
      intro X hX
      ext c
      rw [hX]
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hc, -, hfcv⟩
        rcases (cell_iff' hm c).mp hc with ⟨a, ha, rfl⟩ | rfl
        · exact Or.inl ⟨a, ha, rfl, by rw [← hfc]; exact hfcv⟩
        · exact Or.inr ⟨rfl, by rw [← hfd]; exact hfcv⟩
      · rintro (⟨a, ha, rfl, h⟩ | ⟨rfl, h⟩)
        · have hc : RPCell (cellE m a) := (cell_iff' hm _).mpr (Or.inl ⟨a, ha, rfl⟩)
          exact ⟨hc, (label_iff' hm _ _).mpr ⟨hc, rfl⟩, by rw [hfc]; exact h⟩
        · have hc : RPCell (dcell m) := (cell_iff' hm _).mpr (Or.inr rfl)
          exact ⟨hc, (label_iff' hm _ _).mpr ⟨hc, rfl⟩, by rw [hfd]; exact h⟩
    have hattr : ∀ a, RPAttr a → a = α0 m := fun a ha => (attr_iff' hm a).mp ha
    -- the empty profile counts nothing
    have hU0 : {u | RPUnit (prof0 m) (α0 m) u} = (∅ : Set (interp.Map A)) := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hu
      rcases (unit_iff' hm _ _ _).mp hu with ⟨s, x, -, -, -, h, -⟩ | ⟨h, -⟩
      · rw [mk_inj] at h; simp at h
      · rw [mk_inj] at h; simp at h
    have hprof0 : RPProf (P m k b) (prof0 m) := (prof_iff' hm _ _).mpr (Or.inl ⟨hv, rfl⟩)
    -- the case of a point receiving nothing
    have hnone : (∀ x, SSElem x → P m .st (sel x) ≠ P m k b) → P m .d1 m ≠ P m k b →
        ∃ Q, RPProf (P m k b) Q ∧ ∀ a, RPAttr a →
          {c | RPCell c ∧ RPLabel c a ∧ f c = P m k b}.ncard = {u | RPUnit Q a u}.ncard := by
      intro h1 h2
      refine ⟨prof0 m, hprof0, fun a ha => ?_⟩
      rw [hattr a ha, hU0, hS ∅ (fun c => by
        simp only [Set.mem_empty_iff_false, false_iff, not_or, not_exists, not_and]
        exact ⟨fun x hx _ => h1 x hx, fun _ => h2⟩)]
    cases k with
    | el =>
      exact hnone (fun x _ h => by rw [P_inj hm] at h; simp at h)
        (fun h => by rw [P_inj hm] at h; simp at h)
    | d0 =>
      exact hnone (fun x _ h => by rw [P_inj hm] at h; simp at h)
        (fun h => by rw [P_inj hm] at h; simp at h)
    | d1 =>
      have hb : b = m := (hm b).mp hk
      subst b
      refine ⟨prof1 m, (prof_iff' hm _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)), fun a ha => ?_⟩
      rw [hattr a ha, hS {dcell m} (fun c => by
        simp only [Set.mem_singleton_iff]
        constructor
        · intro h; exact Or.inr ⟨h, trivial⟩
        · rintro (⟨x, -, -, h⟩ | ⟨h, -⟩)
          · rw [P_inj hm] at h; simp at h
          · exact h)]
      have hU1 : {u | RPUnit (prof1 m) (α0 m) u} = {P m .d1 m} := by
        ext u
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        rw [unit_iff' hm]
        constructor
        · rintro (⟨s, x, -, -, -, h, -⟩ | ⟨-, -, h⟩)
          · rw [mk_inj] at h; simp at h
          · exact h
        · intro h; exact Or.inr ⟨rfl, rfl, h⟩
      rw [hU1, Set.ncard_singleton, Set.ncard_singleton]
    | st =>
      by_cases hG : G b
      · refine ⟨pfull m b, (prof_iff' hm _ _).mpr (Or.inr (Or.inl ⟨b, hk, rfl, rfl⟩)),
          fun a ha => ?_⟩
        rw [hattr a ha, hS (cellE m '' {x | SSElem x ∧ SSMem x b}) (fun c => by
          simp only [Set.mem_image, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨x, ⟨hx, hxb⟩, rfl⟩
            exact Or.inl ⟨x, hx, rfl, by rw [hsel_eq x b hx hG hxb]⟩
          · rintro (⟨x, hx, rfl, h⟩ | ⟨-, h⟩)
            · rw [P_inj hm] at h
              exact ⟨x, ⟨hx, h.2 ▸ (hsel x hx).2⟩, rfl⟩
            · rw [P_inj hm] at h; simp at h)]
        have hU : {u | RPUnit (pfull m b) (α0 m) u} = P m .el '' {x | SSElem x ∧ SSMem x b} := by
          ext u
          simp only [Set.mem_ofPred_eq, Set.mem_image]
          rw [unit_iff' hm]
          constructor
          · rintro (⟨s, x, -, hx, hxs, h, -, rfl⟩ | ⟨h, -⟩)
            · rw [mk_inj] at h
              obtain ⟨-, rfl, -⟩ := h
              exact ⟨x, ⟨hx, hxs⟩, rfl⟩
            · rw [mk_inj] at h; simp at h
          · rintro ⟨x, ⟨hx, hxb⟩, rfl⟩
            exact Or.inl ⟨b, x, hk, hx, hxb, rfl, rfl, rfl⟩
        rw [hU, Set.ncard_image_of_injective _ (cellE_inj hm),
          Set.ncard_image_of_injective _ (Pel_inj hm)]
      · exact hnone (fun x hx h => by
            rw [P_inj hm] at h
            exact hG (h.2 ▸ (hsel x hx).1))
          (fun h => by rw [P_inj hm] at h; simp at h)

theorem cover_of_repair (h : RepairExists (interp.Map A)) : HasExactCover A := by
  obtain ⟨f, hf, hsat⟩ := h
  have hattr : RPAttr (α0 m) := (attr_iff' hm _).mpr rfl
  have hcellE : ∀ x, SSElem x → RPCell (cellE m x) := fun x hx =>
    (cell_iff' hm _).mpr (Or.inl ⟨x, hx, rfl⟩)
  have hmemS : ∀ x, SSElem x → cellE m x ∈
      {c | RPCell c ∧ RPLabel c (α0 m) ∧ f c = f (cellE m x)} := fun x hx =>
    ⟨hcellE x hx, (label_iff' hm _ _).mpr ⟨hcellE x hx, rfl⟩, rfl⟩
  have hU0 : {u | RPUnit (prof0 m) (α0 m) u} = (∅ : Set (interp.Map A)) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hu
    rcases (unit_iff' hm _ _ _).mp hu with ⟨s, x, -, -, -, h, -⟩ | ⟨h, -⟩
    · rw [mk_inj] at h; simp at h
    · rw [mk_inj] at h; simp at h
  -- where the cell of a ground element goes
  have hgo : ∀ x, SSElem x → ∃ s, SSFam s ∧ SSMem x s ∧ f (cellE m x) = P m .st s := by
    intro x hx
    obtain ⟨hp, hw⟩ := hf _ (hcellE x hx)
    obtain ⟨k, b, hk, hfx⟩ := (point_iff' hm _).mp hp
    rw [hfx, within_cellE hm x hx k b hk] at hw
    rcases hw with ⟨rfl, hb⟩ | ⟨rfl, hmem⟩
    · subst b
      exfalso
      obtain ⟨Q, hQ, hcnt⟩ := hsat _ hp
      rw [hfx] at hQ
      have hQ0 : Q = prof0 m := by
        rcases (prof_iff' hm _ _).mp hQ with ⟨-, h⟩ | ⟨s, -, h, -⟩ | ⟨h, -⟩
        · exact h
        · rw [P_inj hm] at h; simp at h
        · rw [P_inj hm] at h; simp at h
      subst hQ0
      have h1 := hcnt (α0 m) hattr
      rw [hU0, Set.ncard_empty] at h1
      beta_reduce at h1
      have := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, hmemS x hx⟩
      omega
    · exact ⟨b, hk, hmem, hfx⟩
  -- a set receiving one of its elements receives all of them
  have hall : ∀ s x0, SSFam s → SSElem x0 → f (cellE m x0) = P m .st s →
      ∀ x, SSElem x → SSMem x s → f (cellE m x) = P m .st s := by
    intro s x0 hs hx0 hf0 x hx hxs
    have hp : RPPoint (P m .st s) := (point_iff' hm _).mpr ⟨.st, s, hs, rfl⟩
    obtain ⟨Q, hQ, hcnt⟩ := hsat _ hp
    have h1 := hcnt (α0 m) hattr
    beta_reduce at h1
    set S := {c | RPCell c ∧ RPLabel c (α0 m) ∧ f c = P m .st s} with hSdef
    have hS0 : cellE m x0 ∈ S := by
      have := hmemS x0 hx0; rw [hf0] at this; exact this
    have hSpos : 0 < S.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, hS0⟩
    set T := {y | SSElem y ∧ SSMem y s}
    have hQS : Q = pfull m s := by
      rcases (prof_iff' hm _ _).mp hQ with ⟨-, h⟩ | ⟨s', -, h, rfl⟩ | ⟨h, -⟩
      · subst h; rw [hU0, Set.ncard_empty] at h1; omega
      · rw [P_inj hm] at h; rw [h.2]
      · rw [P_inj hm] at h; simp at h
    subst hQS
    have hU : {u | RPUnit (pfull m s) (α0 m) u} = P m .el '' T := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      rw [unit_iff' hm]
      constructor
      · rintro (⟨s', y, -, hy, hys, h, -, rfl⟩ | ⟨h, -⟩)
        · rw [mk_inj] at h
          obtain ⟨-, rfl, -⟩ := h
          exact ⟨y, ⟨hy, hys⟩, rfl⟩
        · rw [mk_inj] at h; simp at h
      · rintro ⟨y, ⟨hy, hys⟩, rfl⟩
        exact Or.inl ⟨s, y, hs, hy, hys, rfl, rfl, rfl⟩
    rw [hU, Set.ncard_image_of_injective _ (Pel_inj hm)] at h1
    have hsub : S ⊆ cellE m '' T := by
      rintro c ⟨hc, -, hfc⟩
      have hw := (hf c hc).2
      rw [hfc] at hw
      rcases (cell_iff' hm c).mp hc with ⟨y, hy, rfl⟩ | rfl
      · rw [within_cellE hm y hy .st s hs] at hw
        rcases hw with ⟨h, -⟩ | ⟨-, hys⟩
        · simp at h
        · exact ⟨y, ⟨hy, hys⟩, rfl⟩
      · rw [within_dcell hm .st s hs] at hw
        rcases hw with ⟨h, -⟩ | h <;> simp at h
    have heq : S = cellE m '' T := Set.eq_of_subset_of_ncard_le hsub
      (by rw [Set.ncard_image_of_injective _ (cellE_inj hm), h1]) (Set.toFinite _)
    have hx : cellE m x ∈ S := by rw [heq]; exact ⟨x, ⟨hx, hxs⟩, rfl⟩
    exact hx.2.2
  refine ⟨fun s => SSFam s ∧ ∃ x, SSElem x ∧ f (cellE m x) = P m .st s, fun s hs => hs.1,
    fun x hx => ?_, ?_⟩
  · obtain ⟨s, hs, hxs, hfx⟩ := hgo x hx
    exact ⟨s, ⟨hs, x, hx, hfx⟩, hxs⟩
  · rintro s s' ⟨hs, x0, hx0, h0⟩ ⟨hs', x1, hx1, h1⟩ hne x hx ⟨hxs, hxs'⟩
    have e1 := hall s x0 hs hx0 h0 x hx hxs
    have e2 := hall s' x1 hs' hx1 h1 x hx hxs'
    rw [e1, P_inj hm] at e2
    exact hne e2.2

theorem holds_iff : Spec.Holds (interp.Map A) ↔ HasExactCover A :=
  ⟨fun h => cover_of_repair hm h.2.2.2,
    fun h => ⟨metric hm, thresholdPos hm, notSat hm, repair_of_cover hm h⟩⟩

theorem wf_map : WF (interp.Map A) := by
  have hbot : IsBot m := (hm m).mpr rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    exact ⟨α0 m, (attr_iff' hm _).mpr rfl, (label_iff' hm _ _).mpr ⟨hc, rfl⟩,
      fun b hb => ((label_iff' hm _ _).mp hb).2⟩
  · intro c hc
    rcases (cell_iff' hm c).mp hc with ⟨a, ha, rfl⟩ | rfl
    · exact ⟨P m .el a, (point_iff' hm _).mpr ⟨.el, a, ha, rfl⟩, (val_cellE hm a ha _).mpr rfl,
        fun w hw => (val_cellE hm a ha w).mp hw⟩
    · exact ⟨P m .d0 m, (point_iff' hm _).mpr ⟨.d0, m, hbot, rfl⟩, (val_dcell hm _).mpr rfl,
        fun w hw => (val_dcell hm w).mp hw⟩
  · rintro x y ⟨hx, hy⟩
    obtain ⟨k, a, hk, rfl⟩ := (point_iff' hm x).mp hx
    obtain ⟨k', a', hk', rfl⟩ := (point_iff' hm y).mp hy
    exact ⟨mk (.dist k k') a a', (dist_P hm _ _ _ _ _).mpr ⟨hk, hk', rfl⟩,
      fun s hs => ((dist_P hm _ _ _ _ _).mp hs).2.2⟩
  · exact ⟨thr0 m, (thr_iff' hm _).mpr rfl, fun s hs => (thr_iff' hm s).mp hs⟩
  · rintro p q r ⟨hp, hq, hr⟩
    obtain ⟨tp, ap, bp, rfl⟩ := mk_surj p
    obtain ⟨tq, aq, bq, rfl⟩ := mk_surj q
    obtain ⟨tr, ar, br, rfl⟩ := mk_surj r
    rw [posn_mk] at hp hq hr
    obtain ⟨cp, rfl, hap, hbp⟩ := hp
    obtain ⟨cq, rfl, haq, hbq⟩ := hq
    obtain ⟨cr, rfl, har, hbr⟩ := hr
    rw [hm] at hap hbp haq hbq har hbr
    subst ap bp aq bq ar br
    have hle : ∀ c c' : Bool, RPLe (mk (.pos c) m m) (mk (.pos c') m m) ↔ c ≤ c' := by
      intro c c'
      rw [le_mk]
      constructor
      · rintro ⟨d, d', hdd, h1, h2⟩
        cases h1; cases h2; exact hdd
      · intro h; exact ⟨c, c', h, rfl, rfl⟩
    simp only [hle, mk_inj, HTag.pos.injEq, and_true]
    refine ⟨le_refl _, fun h => le_trans h.1 h.2, fun h => le_antisymm h.1 h.2, le_total _ _⟩

end Main

/-! ### The reduction -/

theorem exists_bot (A : Type) [LinearOrder A] [Finite A] [Nonempty A] :
    ∃ m : A, ∀ a : A, IsBot a ↔ a = m := by
  obtain ⟨m, hm⟩ := Finite.exists_min (id : A → A)
  refine ⟨m, fun a => ⟨fun ha => le_antisymm (ha m) (hm a), fun h => h ▸ hm⟩⟩

/-- **Exact Cover reduces to the existence of a bounded repair**, over any
linear order of the input, and the images are well-formed. -/
noncomputable def reduction : ExactCover ≤ᶠᵒ[≤] (Spec.wellFormed ⊓ Spec.problem) :=
  OrderedFOReduction.withInvariant
    { Tag := HTag
      dim := 2
      toInterpretation := interp
      correct := fun A _ _ _ _ => by
        obtain ⟨m, hm⟩ := exists_bot A
        exact (holds_iff hm).symm }
    Spec.wellFormed
    (fun A _ _ _ _ => by
      obtain ⟨m, hm⟩ := exists_bot A
      show (interp.Map A) ⊨ Spec.wfSentence
      rw [Spec.realize_wfSentence]
      exact wf_map hm)

/-- **NP-hardness.** -/
theorem hard : NP.Hard (Spec.wellFormed ⊓ Spec.problem) :=
  NP.hard_of_orderedReduction reduction exactCover_NP_hard


end RepairProof.Hard
