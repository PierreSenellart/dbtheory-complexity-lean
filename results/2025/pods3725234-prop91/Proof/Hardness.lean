import Proof.Interp
import Proof.Membership
import Mathlib.Tactic.FinCases

/-!
# Correctness of the reduction from Vertex Cover to `p`-BMCF

See `Proof.Interp` for the construction.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace BMCFRed

open FirstOrder Language Structure DescriptiveComplexity Spec

section Points

variable {A : Type} [Language.markedGraph.Structure A] [LinearOrder A] {p : ℕ}

/-- The row of the edge `(a, b)`. -/
def ePt (a b : A) : (interp p).Map A := pt .edge ![a, b]

/-- The `i`-th zero row. -/
def zPt (m : A) (i : Fin p) : (interp p).Map A := pt (.zero i) fun _ => m

/-- The column of the vertex `z`. -/
def vPt (z : A) : (interp p).Map A := pt .vcol fun _ => z

/-- The all-ones column. -/
def sPt (m : A) : (interp p).Map A := pt .star fun _ => m

/-- The budget unit of the marked vertex `z`. -/
def bPt (z : A) : (interp p).Map A := pt .bud fun _ => z

/-- The extra budget unit. -/
def bsPt (m : A) : (interp p).Map A := pt .bstar fun _ => m

omit [Language.markedGraph.Structure A] [LinearOrder A] in
theorem pt_eq_pt {t t' : BTag p} {w w' : Fin 2 → A} : pt t w = pt t' w' ↔ t = t' ∧ w = w' :=
  Prod.mk.injEq _ _ _ _ ▸ Iff.rfl

omit [Language.markedGraph.Structure A] [LinearOrder A] in
theorem vPt_inj {z z' : A} : vPt (p := p) z = vPt z' ↔ z = z' := by
  constructor
  · intro h
    have := congrArg (fun x : (interp p).Map A => x.2 0) h
    simpa [vPt, pt] using this
  · rintro rfl; rfl

omit [Language.markedGraph.Structure A] [LinearOrder A] in
theorem bPt_inj {z z' : A} : bPt (p := p) z = bPt z' ↔ z = z' := by
  constructor
  · intro h
    have := congrArg (fun x : (interp p).Map A => x.2 0) h
    simpa [bPt, pt] using this
  · rintro rfl; rfl

omit [Language.markedGraph.Structure A] [LinearOrder A] in
theorem ePt_inj {a b a' b' : A} : ePt (p := p) a b = ePt a' b' ↔ a = a' ∧ b = b' := by
  constructor
  · intro h
    have h0 := congrArg (fun x : (interp p).Map A => x.2 0) h
    have h1 := congrArg (fun x : (interp p).Map A => x.2 1) h
    simp only [ePt, pt] at h0 h1
    exact ⟨by simpa using h0, by simpa using h1⟩
  · rintro ⟨rfl, rfl⟩; rfl

omit [Language.markedGraph.Structure A] [LinearOrder A] in
theorem zPt_inj {m : A} {i j : Fin p} : zPt m i = zPt m j ↔ i = j := by
  constructor
  · intro h
    have := congrArg (fun x : (interp p).Map A => x.1) h
    simpa [zPt, pt] using this
  · rintro rfl; rfl

omit [Language.markedGraph.Structure A] [LinearOrder A] in
@[simp] theorem vPt_ne_sPt {z m : A} : vPt (p := p) z ≠ sPt m := by simp [vPt, sPt, pt_eq_pt]
omit [Language.markedGraph.Structure A] [LinearOrder A] in
@[simp] theorem sPt_ne_vPt {z m : A} : sPt (p := p) m ≠ vPt z := by simp [vPt, sPt, pt_eq_pt]
omit [Language.markedGraph.Structure A] [LinearOrder A] in
@[simp] theorem bPt_ne_bsPt {z m : A} : bPt (p := p) z ≠ bsPt m := by simp [bPt, bsPt, pt_eq_pt]
omit [Language.markedGraph.Structure A] [LinearOrder A] in
@[simp] theorem ePt_ne_zPt {a b m : A} {i : Fin p} : ePt a b ≠ zPt m i := by
  simp [ePt, zPt, pt_eq_pt]

variable (m : A) (hm : ∀ a, m ≤ a)
include hm

omit [Language.markedGraph.Structure A] in
theorem eq_m {w : Fin 2 → A} (h1 : w 0 = w 1) (h2 : ∀ a, w 0 ≤ a) : w = fun _ => m := by
  have h0 : w 0 = m := le_antisymm (h2 m) (hm _)
  funext i
  fin_cases i
  · exact h0
  · simp only [Fin.mk_one]
    rw [← h1, h0]

theorem col_cases (x : (interp p).Map A) : BMCol x ↔ (∃ z, x = vPt z) ∨ x = sPt m := by
  obtain ⟨t, w⟩ := x
  change BMCol (pt t w) ↔ (∃ z, pt t w = vPt z) ∨ pt t w = sPt m
  rw [col_iff]
  cases t with
  | vcol =>
    simp only [ColS, vPt, sPt, pt_eq_pt, reduceCtorEq, false_and, or_false, true_and]
    constructor
    · intro h
      refine ⟨w 0, funext fun i => ?_⟩
      fin_cases i
      · rfl
      · exact h.symm
    · rintro ⟨z, rfl⟩
      rfl
  | star =>
    simp only [ColS, vPt, sPt, pt_eq_pt, reduceCtorEq, false_and, exists_false,
      false_or, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact eq_m m hm h1 h2
    · rintro rfl
      exact ⟨rfl, hm⟩
  | _ => simp [ColS, vPt, sPt, pt_eq_pt]

theorem row_cases (x : (interp p).Map A) :
    BMRow x ↔ (∃ a b, (a ≠ b ∧ MGAdj a b) ∧ x = ePt a b) ∨ ∃ i, x = zPt m i := by
  obtain ⟨t, w⟩ := x
  change BMRow (pt t w) ↔ (∃ a b, (a ≠ b ∧ MGAdj a b) ∧ pt t w = ePt a b) ∨ ∃ i, pt t w = zPt m i
  rw [row_iff]
  cases t with
  | edge =>
    simp only [RowS, ePt, zPt, pt_eq_pt, reduceCtorEq, false_and, exists_false,
      or_false, true_and]
    constructor
    · intro h
      refine ⟨w 0, w 1, h, funext fun i => ?_⟩
      fin_cases i <;> rfl
    · rintro ⟨a, b, h, rfl⟩
      simpa using h
  | zero i =>
    simp only [RowS, ePt, zPt, pt_eq_pt, reduceCtorEq, false_and, and_false, exists_false,
      false_or, BTag.zero.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨i, rfl, eq_m m hm h1 h2⟩
    · rintro ⟨j, rfl, rfl⟩
      exact ⟨rfl, hm⟩
  | _ => simp [RowS, ePt, zPt, pt_eq_pt]

theorem budget_cases (x : (interp p).Map A) :
    BMBudget x ↔ (∃ z, MGMarked z ∧ x = bPt z) ∨ x = bsPt m := by
  obtain ⟨t, w⟩ := x
  change BMBudget (pt t w) ↔ (∃ z, MGMarked z ∧ pt t w = bPt z) ∨ pt t w = bsPt m
  rw [budget_iff]
  cases t with
  | bud =>
    simp only [BudS, bPt, bsPt, pt_eq_pt, reduceCtorEq, false_and, or_false, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨w 0, h2, funext fun i => ?_⟩
      fin_cases i
      · rfl
      · exact h1.symm
    · rintro ⟨z, hz, rfl⟩
      exact ⟨rfl, hz⟩
  | bstar =>
    simp only [BudS, bPt, bsPt, pt_eq_pt, reduceCtorEq, false_and, exists_false,
      false_or, true_and, and_false]
    constructor
    · rintro ⟨h1, h2⟩
      exact eq_m m hm h1 h2
    · rintro rfl
      exact ⟨rfl, hm⟩
  | _ => simp [BudS, bPt, bsPt, pt_eq_pt]

omit hm in
theorem one_e_v (a b z : A) :
    BMOne (ePt (p := p) a b) (vPt z) ↔ (a ≠ b ∧ MGAdj a b) ∧ (z = a ∨ z = b) := by
  rw [ePt, vPt, one_iff]
  simp [OneS, RowS]

theorem one_e_s (a b : A) : BMOne (ePt (p := p) a b) (sPt m) ↔ a ≠ b ∧ MGAdj a b := by
  rw [ePt, sPt, one_iff]
  simp [OneS, RowS, ColS, hm]

omit hm in
theorem not_one_z (i : Fin p) (c : (interp p).Map A) : ¬BMOne (zPt m i) c := by
  obtain ⟨t, w⟩ := c
  change ¬BMOne (zPt m i) (pt t w)
  rw [zPt, one_iff]
  simp [OneS]

variable [Finite A]

instance mapFinite : Finite ((interp p).Map A) := (interp p).map_finite A

open Classical in
theorem colSplit (P : (interp p).Map A → Prop) (hP : ∀ c, P c → BMCol c) :
    {c | P c}.ncard = {z | P (vPt z)}.ncard + if P (sPt m) then 1 else 0 := by
  have hset : {c | P c} = vPt '' {z | P (vPt z)} ∪ {c | c = sPt m ∧ P c} := by
    ext c
    constructor
    · intro hc
      rcases (col_cases m hm c).mp (hP c hc) with ⟨z, rfl⟩ | rfl
      · exact Or.inl ⟨z, hc, rfl⟩
      · exact Or.inr ⟨rfl, hc⟩
    · rintro (⟨z, hz, rfl⟩ | ⟨rfl, hc⟩)
      exacts [hz, hc]
  have hdisj : Disjoint (vPt '' {z | P (vPt z)}) {c | c = sPt m ∧ P c} := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, -, rfl⟩ ⟨h, -⟩
    exact vPt_ne_sPt h
  rw [hset, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ (fun a b h => vPt_inj.mp h)]
  congr 1
  split_ifs with h
  · rw [show {c | c = sPt m ∧ P c} = {sPt m} by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · exact And.left
      · rintro rfl
        exact ⟨rfl, h⟩]
    exact Set.ncard_singleton _
  · rw [show {c | c = sPt m ∧ P c} = ∅ by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro rfl
      exact h]
    exact Set.ncard_empty _

theorem rowSplit (P : (interp p).Map A → Prop) (hP : ∀ r, P r → BMRow r) :
    {r | P r}.ncard =
      {ab : A × A | P (ePt ab.1 ab.2)}.ncard + {i : Fin p | P (zPt m i)}.ncard := by
  have hset : {r | P r} = (fun ab : A × A => ePt ab.1 ab.2) '' {ab : A × A | P (ePt ab.1 ab.2)} ∪
      zPt m '' {i : Fin p | P (zPt m i)} := by
    ext r
    constructor
    · intro hr
      rcases (row_cases m hm r).mp (hP r hr) with ⟨a, b, -, rfl⟩ | ⟨i, rfl⟩
      · exact Or.inl ⟨(a, b), hr, rfl⟩
      · exact Or.inr ⟨i, hr, rfl⟩
    · rintro (⟨ab, hab, rfl⟩ | ⟨i, hi, rfl⟩)
      exacts [hab, hi]
  have hdisj : Disjoint ((fun ab : A × A => ePt (p := p) ab.1 ab.2) '' {ab : A × A | P (ePt ab.1 ab.2)})
      (zPt m '' {i : Fin p | P (zPt m i)}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨ab, -, rfl⟩ ⟨i, -, h⟩
    exact ePt_ne_zPt h.symm
  rw [hset, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ (fun a b h => Prod.ext (ePt_inj.mp h).1 (ePt_inj.mp h).2),
    Set.ncard_image_of_injective _ (fun a b h => zPt_inj.mp h)]

theorem budget_count :
    {x : (interp p).Map A | BMBudget x}.ncard = {z : A | MGMarked z}.ncard + 1 := by
  have hset : {x : (interp p).Map A | BMBudget x} = bPt '' {z : A | MGMarked z} ∪ {bsPt m} := by
    ext x
    rw [Set.mem_ofPred_eq, budget_cases m hm]
    constructor
    · rintro (⟨z, hz, rfl⟩ | rfl)
      · exact Or.inl ⟨z, hz, rfl⟩
      · exact Or.inr rfl
    · rintro (⟨z, hz, rfl⟩ | h)
      · exact Or.inl ⟨z, hz, rfl⟩
      · exact Or.inr h
  have hdisj : Disjoint (bPt (p := p) '' {z : A | MGMarked z}) {bsPt m} := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, -, rfl⟩ h
    exact bPt_ne_bsPt h
  rw [hset, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ (fun a b h => bPt_inj.mp h), Set.ncard_singleton]

end Points

section WFMap

variable {A : Type} [Language.markedGraph.Structure A] [LinearOrder A] {p : ℕ}

theorem wf_map : WF ((interp p).Map A) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, w⟩ ⟨h1, h2⟩
    change BMRow (pt t w) at h1
    change BMCol (pt t w) at h2
    rw [row_iff] at h1
    rw [col_iff] at h2
    cases t <;> simp [RowS, ColS] at h1 h2
  · rintro ⟨t, w⟩ ⟨t', w'⟩ h
    change BMCell (pt t w) (pt t' w') at h
    change BMRow (pt t w) ∧ BMCol (pt t' w')
    rw [cell_iff] at h
    rw [row_iff, col_iff]
    exact h
  · rintro ⟨t, w⟩ ⟨t', w'⟩ h
    change BMOne (pt t w) (pt t' w') at h
    change BMRow (pt t w) ∧ BMCol (pt t' w')
    rw [one_iff] at h
    rw [row_iff, col_iff]
    cases t <;> cases t' <;> simp only [OneS] at h <;> simp only [ColS] <;>
      first | exact False.elim h | exact ⟨h.1.1, h.1.2⟩ | exact h
  · rintro ⟨t, w⟩ h
    change BMInRange (pt t w) at h
    change BMCol (pt t w)
    rw [inRange_iff] at h
    rw [col_iff]
    exact h
  · rintro ⟨t, w⟩ h
    change BMBudget (pt t w) at h
    change ¬BMRow (pt t w) ∧ ¬BMCol (pt t w)
    rw [budget_iff] at h
    rw [row_iff, col_iff]
    cases t <;> simp [BudS, RowS, ColS] at h ⊢
  · rintro ⟨t, w⟩ h
    exact absurd h (neg_iff t w)
  · rintro ⟨t, w⟩ ⟨t', w'⟩ h1 h2
    change BMRow (pt t w) at h1
    change BMCol (pt t' w') at h2
    change BMCell (pt t w) (pt t' w')
    rw [cell_iff]
    rw [row_iff] at h1
    rw [col_iff] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨t, w⟩ h
    change BMCol (pt t w) at h
    change BMInRange (pt t w)
    rw [inRange_iff]
    rw [col_iff] at h
    exact h
  · rintro x ⟨t, w⟩ ⟨-, h⟩
    exact absurd h (neg_iff t w)
  · rintro ⟨t, w⟩ y h
    exact absurd h (neg_iff t w)

end WFMap

section SymmDiff

variable {A : Type} [Finite A]

open Classical in
theorem symm_count {a b : A} (hab : a ≠ b) (C : Set A) :
    {z | Xor (z = a ∨ z = b) (z ∈ C)}.ncard +
      2 * ((if a ∈ C then 1 else 0) + (if b ∈ C then 1 else 0)) = C.ncard + 2 := by
  classical
  by_cases ha : a ∈ C <;> by_cases hb : b ∈ C <;> simp only [ha, hb, ite_true, ite_false]
  · have hset : {z | Xor (z = a ∨ z = b) (z ∈ C)} = C \ {a, b} := by
      ext z
      by_cases hza : z = a <;> by_cases hzb : z = b <;> simp_all [xor_iff_not_iff_bm]
    have hsub : ({a, b} : Set A) ⊆ C := by
      intro z hz
      rcases hz with rfl | rfl
      exacts [ha, hb]
    rw [hset, Set.ncard_sdiff hsub (Set.toFinite _), Set.ncard_pair hab]
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_pair hab] at this
    omega
  · have hset : {z | Xor (z = a ∨ z = b) (z ∈ C)} = insert b (C \ {a}) := by
      ext z
      by_cases hza : z = a <;> by_cases hzb : z = b <;> simp_all [xor_iff_not_iff_bm]
    have hnot : b ∉ C \ {a} := fun h => hb h.1
    rw [hset, Set.ncard_insert_of_notMem hnot (Set.toFinite _),
      Set.ncard_sdiff_singleton_of_mem ha]
    have := (Set.ncard_pos (Set.toFinite C)).mpr ⟨a, ha⟩
    omega
  · have hset : {z | Xor (z = a ∨ z = b) (z ∈ C)} = insert a (C \ {b}) := by
      ext z
      by_cases hza : z = a <;> by_cases hzb : z = b <;> simp_all [xor_iff_not_iff_bm]
    have hnot : a ∉ C \ {b} := fun h => ha h.1
    rw [hset, Set.ncard_insert_of_notMem hnot (Set.toFinite _),
      Set.ncard_sdiff_singleton_of_mem hb]
    have := (Set.ncard_pos (Set.toFinite C)).mpr ⟨b, hb⟩
    omega
  · have hset : {z | Xor (z = a ∨ z = b) (z ∈ C)} = insert a (insert b C) := by
      ext z
      by_cases hza : z = a <;> by_cases hzb : z = b <;> simp_all [xor_iff_not_iff_bm]
    have hnb : b ∉ C := hb
    have hna : a ∉ insert b C := by
      rintro (h | h)
      exacts [hab h, ha h]
    rw [hset, Set.ncard_insert_of_notMem hna (Set.toFinite _),
      Set.ncard_insert_of_notMem hnb (Set.toFinite _)]

end SymmDiff

section Counts

variable {A : Type} [Language.markedGraph.Structure A] [LinearOrder A] [Finite A] {p : ℕ}
variable (m : A) (hm : ∀ a, m ≤ a)
include hm

theorem col_vPt (z : A) : BMCol (vPt (p := p) z) := (col_cases m hm _).mpr (Or.inl ⟨z, rfl⟩)

theorem col_sPt : BMCol (sPt (p := p) m) := (col_cases m hm _).mpr (Or.inr rfl)

theorem cols_count : (Cols ((interp p).Map A)).ncard = Nat.card A + 1 := by
  unfold Cols
  rw [colSplit m hm (fun c => BMCol c) (fun _ h => h)]
  have h1 : {z : A | BMCol (vPt (p := p) z)} = Set.univ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact col_vPt m hm z
  rw [h1, Set.ncard_univ, ite_eq_left (col_sPt m hm)]

theorem ell_eq : ellVal ((interp p).Map A) = ({z : A | MGMarked z}.ncard : ℤ) + 1 := by
  unfold ellVal
  rw [budget_count m hm]
  have : {x : (interp p).Map A | BMNeg x} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact neg_iff x.1 x.2
  rw [this, Set.ncard_empty]
  push_cast
  ring

theorem row_ePt (a b : A) : BMRow (ePt (p := p) a b) ↔ a ≠ b ∧ MGAdj a b := by
  rw [ePt, row_iff]
  simp [RowS]

theorem row_zPt (i : Fin p) : BMRow (zPt m i) := (row_cases m hm _).mpr (Or.inr ⟨i, rfl⟩)

theorem weight_z (T : Set ((interp p).Map A)) (hT : T ⊆ Cols _) (i : Fin p) :
    weight T (zPt m i) = T.ncard := by
  unfold weight
  congr 1
  ext c
  simp only [Set.mem_ofPred_eq, FlippedOne]
  constructor
  · rintro ⟨-, h⟩
    rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h (not_one_z m i c)
    · exact h
  · intro h
    exact ⟨hT h, Or.inr ⟨h, not_one_z m i c⟩⟩

theorem not_light_z (T : Set ((interp p).Map A)) (hT : T ⊆ Cols _) (i : Fin p) :
    zPt m i ∉ lightRows T := by
  rintro ⟨-, h⟩
  rw [weight_z m hm T hT i] at h
  omega

open Classical in
theorem weight_e (T : Set ((interp p).Map A)) (a b : A) (hab : a ≠ b ∧ MGAdj a b) :
    weight T (ePt a b) =
      {z | Xor (z = a ∨ z = b) (z ∈ {z | vPt z ∈ T})}.ncard + if sPt m ∈ T then 0 else 1 := by
  classical
  unfold weight
  rw [colSplit m hm (fun c => BMCol c ∧ FlippedOne T (ePt a b) c) (fun _ h => h.1)]
  have hone : ∀ z, BMOne (ePt (p := p) a b) (vPt z) ↔ (z = a ∨ z = b) := fun z => by
    rw [one_e_v]
    exact ⟨fun h => h.2, fun h => ⟨hab, h⟩⟩
  congr 1
  · congr 1
    ext z
    simp only [Set.mem_ofPred_eq, FlippedOne, hone]
    exact ⟨fun h => h.2, fun h => ⟨col_vPt m hm z, h⟩⟩
  · simp only [FlippedOne, one_e_s m hm]
    by_cases hs : sPt m ∈ T
    · rw [ite_eq_right, ite_eq_left hs]
      rintro ⟨-, h⟩
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · exact h hs
      · exact h ⟨hab.1, hab.2⟩
    · rw [ite_eq_left, ite_eq_right hs]
      exact ⟨col_sPt m hm, Or.inl ⟨⟨hab.1, hab.2⟩, hs⟩⟩

open Classical in
theorem T_count (T : Set ((interp p).Map A)) (hT : T ⊆ Cols _) :
    T.ncard = {z | vPt z ∈ T}.ncard + if sPt m ∈ T then 1 else 0 := by
  classical
  have := colSplit m hm (fun c => c ∈ T) (fun c h => hT h)
  rw [Set.ofPred_mem_eq] at this
  rw [this]

theorem rows_count :
    (Rows ((interp p).Map A)).ncard =
      {ab : A × A | ab.1 ≠ ab.2 ∧ MGAdj ab.1 ab.2}.ncard + p := by
  unfold Rows
  rw [rowSplit m hm (fun r => BMRow r) (fun _ h => h)]
  congr 1
  · congr 1
    ext ab
    exact row_ePt m hm ab.1 ab.2
  · have : {i : Fin p | BMRow (zPt m i)} = Set.univ := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact row_zPt m hm i
    rw [this, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem light_count (T : Set ((interp p).Map A)) (hT : T ⊆ Cols _) :
    (lightRows T).ncard = {ab : A × A | ePt ab.1 ab.2 ∈ lightRows T}.ncard := by
  have h := rowSplit m hm (fun r => r ∈ lightRows T) (fun _ h => h.1)
  rw [Set.ofPred_mem_eq] at h
  rw [h]
  have : {i : Fin p | zPt m i ∈ lightRows T} = ∅ := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact not_light_z m hm T hT i
  rw [this, Set.ncard_empty, Nat.add_zero]

end Counts

section Main

variable {A : Type} [Language.markedGraph.Structure A] [LinearOrder A] [Finite A] {p : ℕ}

theorem exists_min' [Nonempty A] : ∃ m : A, ∀ a, m ≤ a := by
  have := Fintype.ofFinite A
  exact ⟨Finset.univ.min' Finset.univ_nonempty, fun a => Finset.min'_le _ _ (Finset.mem_univ a)⟩

theorem correct_iff [Nonempty A] : HasSmallVertexCover A ↔ Holds p ((interp p).Map A) := by
  classical
  obtain ⟨m, hm⟩ := exists_min' (A := A)
  have hcols := cols_count (p := p) m hm
  have hell := ell_eq (p := p) m hm
  have hrows := rows_count (p := p) m hm
  have hmk : {z : A | MGMarked z}.ncard ≤ Nat.card A := Set.ncard_le_card _
  have hlight : ∀ (T : Set ((interp p).Map A)), T ⊆ Cols _ → ∀ a b : A, a ≠ b → MGAdj a b →
      (ePt a b ∈ lightRows T ↔
        {z | Xor (z = a ∨ z = b) (z ∈ {z | vPt (p := p) z ∈ T})}.ncard +
            (if sPt m ∈ T then 0 else 1) + 1 ≤
          {z | vPt (p := p) z ∈ T}.ncard + (if sPt m ∈ T then 1 else 0)) := by
    intro T hT a b hab hadj
    change BMRow (ePt a b) ∧ weight T (ePt a b) + 1 ≤ T.ncard ↔ _
    rw [row_ePt m hm, weight_e m hm T a b ⟨hab, hadj⟩, T_count m hm T hT]
    exact ⟨fun h => h.2, fun h => ⟨⟨hab, hadj⟩, h⟩⟩
  constructor
  · rintro ⟨-, C, hC, hCk⟩
    let T : Set ((interp p).Map A) := vPt '' {z | C z} ∪ {sPt m}
    have hT : T ⊆ Cols _ := by
      rintro _ (⟨z, -, rfl⟩ | h)
      · exact col_vPt m hm z
      · rw [Set.mem_singleton_iff] at h
        rw [h]
        exact col_sPt m hm
    have hC0 : {z | vPt (p := p) z ∈ T} = {z | C z} := by
      ext z
      simp only [T, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, vPt_inj,
        Set.mem_singleton_iff, vPt_ne_sPt, or_false]
      exact ⟨fun ⟨y, hy, h⟩ => h ▸ hy, fun h => ⟨z, h, rfl⟩⟩
    have hs : sPt m ∈ T := Or.inr rfl
    have hTc := T_count m hm T hT
    rw [hC0, ite_eq_left hs] at hTc
    refine ⟨inferInstance, ?_, T, hT, ?_, ?_⟩
    · rw [hell, hcols]
      push_cast
      omega
    · rw [hell, hTc]
      push_cast
      omega
    · rw [hrows, light_count m hm T hT]
      have hsub : {ab : A × A | ab.1 ≠ ab.2 ∧ MGAdj ab.1 ab.2} ⊆
          {ab : A × A | ePt ab.1 ab.2 ∈ lightRows T} := by
        rintro ⟨a, b⟩ ⟨hab, hadj⟩
        replace hab : a ≠ b := hab
        replace hadj : MGAdj a b := hadj
        change ePt a b ∈ lightRows T
        rw [hlight T hT a b hab hadj, hC0, ite_eq_left hs, ite_eq_left hs]
        have hcnt := symm_count hab {z | C z}
        rcases hC a b hab hadj with h | h
        · have h' : a ∈ {z | C z} := h
          rw [ite_eq_left h'] at hcnt
          split_ifs at hcnt <;> omega
        · have h' : b ∈ {z | C z} := h
          rw [ite_eq_left h'] at hcnt
          split_ifs at hcnt <;> omega
      have := Set.ncard_le_ncard hsub (Set.toFinite _)
      omega
  · rintro ⟨-, -, T, hT, hTl, hcnt⟩
    rw [hrows, light_count m hm T hT] at hcnt
    have hLE : {ab : A × A | ePt ab.1 ab.2 ∈ lightRows T} ⊆
        {ab : A × A | ab.1 ≠ ab.2 ∧ MGAdj ab.1 ab.2} :=
      fun ab h => (row_ePt m hm ab.1 ab.2).mp h.1
    have hEq := Set.eq_of_subset_of_ncard_le hLE (by omega) (Set.toFinite _)
    have hall : ∀ a b : A, a ≠ b → MGAdj a b → ePt a b ∈ lightRows T := fun a b hab hadj => by
      have : (a, b) ∈ {ab : A × A | ePt ab.1 ab.2 ∈ lightRows T} := by
        rw [hEq]
        exact ⟨hab, hadj⟩
      exact this
    have hTc := T_count m hm T hT
    rw [hell] at hTl
    by_cases hs : sPt m ∈ T
    · refine ⟨inferInstance, fun z => z ∈ {z | vPt (p := p) z ∈ T}, ?_, ?_⟩
      · intro a b hab hadj
        have h := (hlight T hT a b hab hadj).mp (hall a b hab hadj)
        rw [ite_eq_left hs, ite_eq_left hs] at h
        have hc := symm_count hab {z | vPt (p := p) z ∈ T}
        by_contra hn
        rw [not_or] at hn
        rw [ite_eq_right hn.1, ite_eq_right hn.2] at hc
        omega
      · rw [ite_eq_left hs] at hTc
        change {z | vPt (p := p) z ∈ T}.ncard ≤ _
        omega
    · have hboth : ∀ a b : A, a ≠ b → MGAdj a b →
          a ∈ {z | vPt (p := p) z ∈ T} ∧ b ∈ {z | vPt (p := p) z ∈ T} := by
        intro a b hab hadj
        have h := (hlight T hT a b hab hadj).mp (hall a b hab hadj)
        rw [ite_eq_right hs, ite_eq_right hs] at h
        have hc := symm_count hab {z | vPt (p := p) z ∈ T}
        split_ifs at hc with h1 h2
        · exact ⟨h1, h2⟩
        all_goals omega
      rw [ite_eq_right hs] at hTc
      rcases Set.eq_empty_or_nonempty {z | vPt (p := p) z ∈ T} with h0 | ⟨v, hv⟩
      · refine ⟨inferInstance, fun _ => False, ?_, ?_⟩
        · intro a b hab hadj
          have := (hboth a b hab hadj).1
          rw [h0] at this
          exact this.elim
        · simp
      · refine ⟨inferInstance, fun z => z ∈ {z | vPt (p := p) z ∈ T} ∧ z ≠ v, ?_, ?_⟩
        · intro a b hab hadj
          obtain ⟨ha, hb⟩ := hboth a b hab hadj
          by_cases hav : a = v
          · exact Or.inr ⟨hb, fun h => hab (hav.trans h.symm)⟩
          · exact Or.inl ⟨ha, hav⟩
        · have : {z | z ∈ {z | vPt (p := p) z ∈ T} ∧ z ≠ v} = {z | vPt (p := p) z ∈ T} \ {v} := by
            ext
            simp
          change {z | z ∈ {z | vPt (p := p) z ∈ T} ∧ z ≠ v}.ncard ≤ _
          rw [this, Set.ncard_sdiff_singleton_of_mem hv]
          omega

end Main

/-- **Vertex Cover reduces to `p`-BMCF on well-formed structures**, by an ordered FO
reduction. -/
noncomputable def reduction (p : ℕ) : VertexCover ≤ᶠᵒ[≤] (wellFormed p ⊓ problem p) where
  Tag := BTag p
  dim := 2
  toInterpretation := interp p
  correct := fun A _ _ _ _ => by
    change HasSmallVertexCover A ↔
      ((interp p).Map A ⊨ wfSentence p) ∧ Holds p ((interp p).Map A)
    rw [realize_wfSentence', correct_iff]
    exact ⟨fun h => ⟨wf_map, h⟩, And.right⟩

end BMCFRed
