import Proof.HardDef

/-!
# Hardness: the interpreted structure is well formed
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace PGQ

open FirstOrder Language Structure DescriptiveComplexity Spec

/-- The well-formedness sentence from its clauses. -/
theorem realize_wf_of {A : Type} [Language.pgqDb.Structure A] (q : Problem.Param)
    (hF : WfFacts A)
    (hdist : ∀ t u : A, IsTup t → IsTup u → (∀ p, InRel t p ↔ InRel u p) →
      (∀ p v, Entry t p v ↔ Entry u p v) → t = u) : A ⊨ wfSentence q := by
  simp only [wfSentence, wfSorts, wfOrder, wfBits, wfRels, wfTuples, wfEntries, wfCand,
    Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_sup, Formula.realize_not, Formula.realize_iff,
    Formula.realize_rel₁, Formula.realize_rel₂, realize_rel₃, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl]
  refine ⟨⟨⟨⟨⟨⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩,
    fun i => ?_, fun i => ?_⟩, fun i => ?_, fun i => ?_⟩, fun i => ?_, fun i => ?_, fun i => ?_,
    fun i => ?_⟩, fun i => ?_, fun i => ?_, fun i => ?_⟩, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · have := hF.sort (i 0); simp only [IsVal, IsPos, IsTup] at this; tauto
  · exact hF.lt_pos _ _
  · exact hF.lt_irrefl _
  · exact fun h => hF.lt_trans _ _ _ h.1 h.2
  · exact fun h => hF.lt_total _ _ h.1 h.2
  · exact hF.bit_sort _ _
  · exact fun h => hF.bit_ext _ _ h.1 h.2.1 fun p => by simpa [Bit] using h.2.2 ![p]
  · exact hF.rel_pos _
  · exact fun h => hF.rel_down _ _ h.1 h.2
  · exact hF.inRel_sort _ _
  · intro h
    obtain ⟨p, hp⟩ := hF.tup_inRel _ h
    exact ⟨![p], by simpa [InRel] using hp⟩
  · exact fun h => hF.inRel_fun _ _ _ h.1 h.2
  · rintro ⟨h1, h2, h3, h4⟩
    exact hdist _ _ h1 h2 (fun p => by simpa [InRel] using h3 ![p]) fun p v => by simpa [Entry] using h4 ![p, v]
  · exact hF.entry_sort _ _ _
  · exact fun h => hF.entry_fun _ _ _ _ h.1 h.2
  · intro h
    obtain ⟨w, hw⟩ := hF.entry_down _ _ _ _ h.1 h.2
    exact ⟨![w], by simpa [Entry] using hw⟩
  · exact hF.cand_sort _ _
  · exact fun h => hF.cand_fun _ _ _ h.1 h.2
  · intro h
    obtain ⟨w, hw⟩ := hF.cand_down _ _ _ h.1 h.2
    exact ⟨![w], by simpa [Cand] using hw⟩

namespace Hard

variable {A : Type} [Language.stGraph.Structure A] [LinearOrder A] {a₀ : A}

theorem dom_atom {x : HB A} {a : HAtom (Fin 2)} (h : a ∈ dom (tg x)) : a.Holds (cd x) :=
  dom_holds x a h

section Bot

variable (h0 : ∀ a : A, a₀ ≤ a)
include h0

theorem eq_bot {x : A} (hx : ∀ a, x ≤ a) : x = a₀ := le_antisymm (hx a₀) (h0 x)

theorem cd_zero (x : HB A) (h : HAtom.min 0 ∈ dom (tg x)) : cd x 0 = a₀ :=
  eq_bot h0 (dom_atom h)

theorem cd_one (x : HB A) (h : HAtom.min 1 ∈ dom (tg x)) : cd x 1 = a₀ :=
  eq_bot h0 (dom_atom h)

omit h0 in
theorem ext2 {x y : HB A} (ht : tg x = tg y) (h0' : cd x 0 = cd y 0) (h1' : cd x 1 = cd y 1) :
    x = y := ext' ht (funext fun i => by fin_cases i <;> assumption)

/-- Elements whose tag determines them. -/
theorem eq_of_const {x y : HB A} (ht : tg x = tg y) (hc : HAtom.min 0 ∈ dom (tg x))
    (hc' : HAtom.min 1 ∈ dom (tg x)) : x = y :=
  ext2 ht ((cd_zero h0 x hc).trans (cd_zero h0 y (ht ▸ hc)).symm)
    ((cd_one h0 x hc').trans (cd_one h0 y (ht ▸ hc')).symm)

end Bot

theorem mem_cols {τ tv : HTag} {oc : Option (Fin 2)} (h : (tv, oc) ∈ cols τ) :
    isTupTag τ = true ∧ ((tv = .vn ∧ ∃ c, oc = some c) ∨ ((tv = .vm ∨ tv = .vl) ∧ oc = none)) := by
  cases τ <;> simp [cols] at h <;> rcases h with h | h | h | h <;> simp_all [isTupTag]

theorem tup_of_relIdx {τ : HTag} {j : Fin 6} (h : relIdx τ = some j) : isTupTag τ = true := by
  cases τ <;> simp_all [relIdx, isTupTag]

/-- An element, from its tag and coordinates. -/
def mkE (t : HTag) (c : Fin 2 → A) (h : ∀ a ∈ dom t, a.Holds c) : HB A :=
  ⟨(t, c), (realize_specF (some (dom t)) c).mpr h⟩

@[simp] theorem tg_mkE (t : HTag) (c : Fin 2 → A) (h) : tg (mkE t c h) = t := rfl
@[simp] theorem cd_mkE (t : HTag) (c : Fin 2 → A) (h) : cd (mkE t c h) = c := rfl

section Elems

variable (h0 : ∀ a : A, a₀ ≤ a)
include h0

/-- The constant positions. -/
def PCe (j : Fin 6) : HB A :=
  mkE (.pc j) (fun _ => a₀) (by simp [dom, HAtom.Holds, h0])

/-- The bit position of a vertex. -/
def PBe (a : A) : HB A :=
  mkE .pb ![a, a₀] (by simp [dom, HAtom.Holds, h0])

/-- The value of a vertex. -/
def VNe (a : A) : HB A :=
  mkE .vn ![a, a₀] (by simp [dom, HAtom.Holds, h0])

/-- The value `0`. -/
def VMe : HB A := mkE .vm (fun _ => a₀) (by simp [dom, HAtom.Holds, h0])

/-- The value `1`. -/
def VLe : HB A := mkE .vl (fun _ => a₀) (by simp [dom, HAtom.Holds, h0])

@[simp] theorem tg_PCe (j : Fin 6) : tg (PCe h0 j) = .pc j := rfl
@[simp] theorem tg_PBe (a : A) : tg (PBe h0 a) = .pb := rfl
@[simp] theorem tg_VNe (a : A) : tg (VNe h0 a) = .vn := rfl
@[simp] theorem tg_VMe : tg (VMe h0) = .vm := rfl
@[simp] theorem tg_VLe : tg (VLe h0) = .vl := rfl
@[simp] theorem cd_PBe (a : A) (i : Fin 2) : cd (PBe h0 a) i = ![a, a₀] i := rfl
@[simp] theorem cd_VNe (a : A) (i : Fin 2) : cd (VNe h0 a) i = ![a, a₀] i := rfl
@[simp] theorem cd_VMe (i : Fin 2) : cd (VMe h0) i = a₀ := rfl
@[simp] theorem cd_VLe (i : Fin 2) : cd (VLe h0) i = a₀ := rfl
@[simp] theorem cd_PCe (j : Fin 6) (i : Fin 2) : cd (PCe h0 j) i = a₀ := rfl

theorem pos_cases (x : HB A) (h : IsPos x) : (∃ j, tg x = .pc j) ∨ tg x = .pb := by
  rw [isPos_iff] at h
  cases hx : tg x <;> simp_all [isPosTag]

theorem val_cases (x : HB A) (h : IsVal x) : tg x = .vn ∨ tg x = .vm ∨ tg x = .vl := by
  rw [isVal_iff] at h
  cases hx : tg x <;> simp_all [isValTag]

/-- The value element of a column of a tuple. -/
def colE (t : HB A) (tv : HTag) (oc : Option (Fin 2)) : HB A :=
  match tv with
  | .vn => VNe h0 (cd t (oc.getD 0))
  | .vl => VLe h0
  | _ => VMe h0

theorem entry_colE (t : HB A) (j : Fin 6) {tv : HTag} {oc : Option (Fin 2)}
    (h : (cols (tg t))[j.1]? = some (tv, oc)) : Entry t (PCe h0 j) (colE h0 t tv oc) := by
  rw [entry_iff]
  obtain ⟨-, hs⟩ := mem_cols (List.mem_of_getElem? h)
  refine ⟨j, rfl, oc, ?_, ?_⟩
  · rcases hs with ⟨rfl, c, rfl⟩ | ⟨rfl | rfl, rfl⟩ <;> simpa [colE] using h
  · rcases hs with ⟨rfl, c, rfl⟩ | ⟨rfl | rfl, rfl⟩
    · intro c' hc'; cases hc'; simp [colE, VNe]
    · simp
    · simp

theorem wfFacts_HB : WfFacts (HB A) := by
  refine ⟨fun a => ?_, fun a b => ?_, fun a => ?_, fun a b c => ?_, fun a b => ?_, fun v p => ?_,
    fun v w => ?_, fun p => ?_, fun p q => ?_, fun t p => ?_, fun t => ?_, fun t p q => ?_,
    fun t p v => ?_, fun t p v w => ?_, fun t p v q => ?_, fun p v => ?_, fun p v w => ?_,
    fun p v q => ?_⟩
  · rw [isVal_iff, isPos_iff, isTup_iff]
    cases tg a <;> simp [isValTag, isPosTag, isTupTag]
  · rw [lt_iff, isPos_iff, isPos_iff]
    rintro (⟨i, j, h1, h2, -⟩ | ⟨i, h1, h2⟩ | ⟨h1, h2, -⟩) <;> simp [h1, h2, isPosTag]
  · rw [lt_iff]
    rintro (⟨i, j, h1, h2, h⟩ | ⟨i, h1, h2⟩ | ⟨-, -, h⟩)
    · rw [h1] at h2; cases h2; exact lt_irrefl _ h
    · rw [h1] at h2; cases h2
    · exact lt_irrefl _ h
  · simp only [lt_iff]
    rintro (⟨i, j, h1, h2, h⟩ | ⟨i, h1, h2⟩ | ⟨h1, h2, h⟩)
      (⟨i', j', h1', h2', h'⟩ | ⟨i', h1', h2'⟩ | ⟨h1', h2', h'⟩)
    · rw [h2] at h1'; cases h1'; exact Or.inl ⟨i, j', h1, h2', h.trans h'⟩
    · exact Or.inr (Or.inl ⟨i, h1, h2'⟩)
    · rw [h2] at h1'; cases h1'
    · rw [h2] at h1'; cases h1'
    · rw [h2] at h1'; cases h1'
    · exact Or.inr (Or.inl ⟨i, h1, h2'⟩)
    · rw [h2] at h1'; cases h1'
    · rw [h2] at h1'; cases h1'
    · exact Or.inr (Or.inr ⟨h1, h2', h.trans h'⟩)
  · intro ha hb
    simp only [lt_iff]
    rcases pos_cases h0 a ha with ⟨i, hta⟩ | hta <;> rcases pos_cases h0 b hb with ⟨j, htb⟩ | htb
    · rcases lt_trichotomy i j with h | rfl | h
      · exact Or.inr (Or.inl (Or.inl ⟨i, j, hta, htb, h⟩))
      · exact Or.inl (eq_of_const h0 (hta.trans htb.symm) (by simp [hta, dom])
          (by simp [hta, dom]))
      · exact Or.inr (Or.inr (Or.inl ⟨j, i, htb, hta, h⟩))
    · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨i, hta, htb⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, htb, hta⟩)))
    · rcases lt_trichotomy (cd a 0) (cd b 0) with h | h | h
      · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨hta, htb, h⟩)))
      · exact Or.inl (ext2 (hta.trans htb.symm) h ((cd_one h0 a (by simp [hta, dom])).trans
          (cd_one h0 b (by simp [htb, dom])).symm))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨htb, hta, h⟩)))
  · rw [bit_iff, isVal_iff, isPos_iff]
    rintro (⟨h1, h2, -⟩ | ⟨h1, h2⟩) <;> simp [h1, h2, isValTag, isPosTag]
  · intro hv hw hb
    have bv : ∀ x : HB A, tg x = .vn → Bit x (PBe h0 (cd x 0)) := fun x hx => by
      rw [bit_iff]; exact Or.inl ⟨hx, rfl, rfl⟩
    have bl : ∀ x : HB A, tg x = .vl → Bit x (PCe h0 0) := fun x hx => by
      rw [bit_iff]; exact Or.inr ⟨hx, rfl⟩
    have nb : ∀ x p : HB A, tg x = .vm → ¬ Bit x p := fun x p hx => by
      rw [bit_iff]; simp [hx]
    have nbn : ∀ x : HB A, tg x = .vn → ¬ Bit x (PCe h0 0) := fun x hx => by
      rw [bit_iff]; simp [hx]
    have nbl : ∀ (x : HB A) a, tg x = .vl → ¬ Bit x (PBe h0 a) := fun x a hx => by
      rw [bit_iff]; simp [hx]
    rcases val_cases h0 v hv with htv | htv | htv <;>
      rcases val_cases h0 w hw with htw | htw | htw
    · have := (hb _).mp (bv v htv)
      rw [bit_iff] at this
      rcases this with ⟨-, -, h⟩ | ⟨h, -⟩
      · exact ext2 (htv.trans htw.symm) h.symm ((cd_one h0 v (by simp [htv, dom])).trans
          (cd_one h0 w (by simp [htw, dom])).symm)
      · rw [htw] at h; cases h
    · exact absurd ((hb _).mp (bv v htv)) (nb w _ htw)
    · exact absurd ((hb _).mp (bv v htv)) (nbl w _ htw)
    · exact absurd ((hb _).mpr (bv w htw)) (nb v _ htv)
    · exact eq_of_const h0 (htv.trans htw.symm) (by simp [htv, dom]) (by simp [htv, dom])
    · exact absurd ((hb _).mpr (bl w htw)) (nb v _ htv)
    · exact absurd ((hb _).mpr (bv w htw)) (nbl v _ htv)
    · exact absurd ((hb _).mp (bl v htv)) (nb w _ htw)
    · exact eq_of_const h0 (htv.trans htw.symm) (by simp [htv, dom]) (by simp [htv, dom])
  · rw [isRel_iff, isPos_iff]
    rintro ⟨j, h⟩; simp [h, isPosTag]
  · rw [isRel_iff, isRel_iff, lt_iff]
    rintro ⟨j, h⟩ (⟨i, j', h1, h2, -⟩ | ⟨i, h1, h2⟩ | ⟨h1, h2, -⟩)
    · exact ⟨i, h1⟩
    · rw [h] at h2; cases h2
    · rw [h] at h2; cases h2
  · rw [inRel_iff, isTup_iff, isRel_iff]
    rintro ⟨j, h1, h2⟩
    exact ⟨tup_of_relIdx h2, j, h1⟩
  · rw [isTup_iff]
    intro h
    obtain ⟨j, hj⟩ : ∃ j, relIdx (tg t) = some j := by
      cases ht : tg t <;> simp_all [isTupTag, relIdx]
    exact ⟨PCe h0 j, (inRel_iff _ _).mpr ⟨j, rfl, hj⟩⟩
  · rw [inRel_iff, inRel_iff]
    rintro ⟨j, h1, h2⟩ ⟨j', h1', h2'⟩
    rw [h2] at h2'; cases h2'
    exact eq_of_const h0 (h1.trans h1'.symm) (by simp [h1, dom]) (by simp [h1, dom])
  · rw [entry_iff, isTup_iff, isPos_iff, isVal_iff]
    rintro ⟨j, hp, oc, h, -⟩
    obtain ⟨h1, h2⟩ := mem_cols (List.mem_of_getElem? h)
    refine ⟨h1, by simp [hp, isPosTag], ?_⟩
    rcases h2 with ⟨h2, -⟩ | ⟨h2 | h2, -⟩ <;> simp [h2, isValTag]
  · rw [entry_iff, entry_iff]
    rintro ⟨j, hp, oc, h, hc⟩ ⟨j', hp', oc', h', hc'⟩
    rw [hp] at hp'; cases hp'
    rw [h] at h'
    simp only [Option.some.injEq, Prod.mk.injEq] at h'
    obtain ⟨htv, rfl⟩ := h'
    obtain ⟨-, hs⟩ := mem_cols (List.mem_of_getElem? h)
    rcases hs with ⟨hvn, c, rfl⟩ | ⟨hvm | hvl, rfl⟩
    · exact ext2 htv ((hc c rfl).symm.trans (hc' c rfl))
        ((cd_one h0 v (by simp [hvn, dom])).trans (cd_one h0 w (by simp [← htv, hvn, dom])).symm)
    · exact eq_of_const h0 htv (by simp [hvm, dom]) (by simp [hvm, dom])
    · exact eq_of_const h0 htv (by simp [hvl, dom]) (by simp [hvl, dom])
  · rw [entry_iff, lt_iff]
    rintro ⟨j, hp, oc, h, -⟩ hq
    rcases hq with ⟨i, j', h1, h2, hij⟩ | ⟨i, h1, h2⟩ | ⟨h1, h2, -⟩
    · rw [hp] at h2; cases h2
      have hlt : i.1 < (cols (tg t)).length := by
        have := (List.getElem?_eq_some_iff.mp h).1; have : i.1 < j.1 := hij; omega
      obtain ⟨tv, oc'⟩ := (cols (tg t))[i.1]
      have hi : (cols (tg t))[i.1]? = some ((cols (tg t))[i.1]'hlt) := List.getElem?_eq_getElem hlt
      refine ⟨colE h0 t ((cols (tg t))[i.1]'hlt).1 ((cols (tg t))[i.1]'hlt).2, ?_⟩
      have e := entry_colE h0 t i hi
      have hq : q = PCe h0 i := eq_of_const h0 (by rw [h1]; rfl) (by simp [h1, dom])
        (by simp [h1, dom])
      rw [hq]
      exact e
    · rw [hp] at h2; cases h2
    · rw [hp] at h2; cases h2
  · exact fun h => absurd h (not_cand _ _)
  · exact fun h => absurd h (not_cand _ _)
  · exact fun h => absurd h (not_cand _ _)

end Elems

end Hard

end PGQ
