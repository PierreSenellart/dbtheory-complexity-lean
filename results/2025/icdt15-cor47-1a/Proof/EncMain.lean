import Proof.EncFacts

/-!
# The hardness interpretation: the blocks are the examples of `Proof.Core`
-/

set_option linter.unusedSectionVars false

namespace Proof

open DescriptiveComplexity FirstOrder Language Structure Spec

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

open Classical

/-! ### Values of atoms and entries -/

theorem valOf_at {a : MM A} {sd F pat} (ha : tg a = .at sd F pat) :
    valOf a = (encE (A := A)).nm (symOf F (co a (i1pos sd)) (co a (i2pos sd))) := by
  show valOf a = bv (nmBits _)
  apply valOf_eq_bv wf
  intro p
  rw [mem_nmBits, bit_at ha, pt_iff, symOf_fam, symOf_i1, symOf_i2]
  constructor
  · rintro (rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨rfl, Or.inl rfl⟩
    · split_ifs at hx with h
      · cases hx; exact ⟨rfl, Or.inr (Or.inl ⟨rfl, h, rfl⟩)⟩
    · split_ifs at hx with h
      · cases hx; exact ⟨rfl, Or.inr (Or.inr ⟨rfl, h, rfl⟩)⟩
  · rintro ⟨-, h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
    · exact Or.inl (eq_pmE h)
    · refine Or.inr (Or.inl ⟨co a (i1pos sd), by simp [h2], ?_⟩)
      rw [eq_pi1E h1, h3]
    · refine Or.inr (Or.inr ⟨co a (i2pos sd), by simp [h2], ?_⟩)
      rw [eq_pi2E h1, h3]

theorem valOf_en_q {o : MM A} {F pat k} (ho : tg o = .en .q F pat k) : valOf o = 0 := by
  rw [valOf_eq_bv (wf (A := A)) o (S := (∅ : Finset (MM A))) (fun p => by simp [bit_en_q ho p])]
  rfl

theorem valOf_en_p {o : MM A} {F pat k} (ho : tg o = .en .p F pat k) :
    valOf o = (encE (A := A)).V (bitsOf pat k) := by
  show valOf o = bv (vBits _)
  apply valOf_eq_bv wf
  intro p
  rw [bit_en_p ho, pt_iff]
  simp only [vBits, Finset.mem_union]
  constructor
  · rintro (h | h) <;> split_ifs at h with h' <;> simp at h <;> subst h <;> simp [h', Tg.isPt]
  · rintro ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · left; rw [eq_p0E h1]; simp [h2]
    · right; rw [eq_p1E h1]; simp [h2]

theorem valOf_en_n {o : MM A} {F pat k} (ho : tg o = .en .n F pat k) :
    valOf o = (encE (A := A)).W (co o (tpos F k), flagOf pat k) := by
  show valOf o = bv (wBits _)
  apply valOf_eq_bv wf
  intro p
  rw [bit_en_n ho, pt_iff]
  simp only [wBits, Finset.mem_union, Finset.mem_singleton]
  constructor
  · rintro (rfl | h)
    · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · split_ifs at h with h'
      · rw [Finset.mem_singleton] at h; subst h; exact ⟨rfl, Or.inr ⟨rfl, h'⟩⟩
      · simp at h
  · rintro ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · left; rw [eq_ptE h1, h2]
    · right; rw [eq_pfE h1]; simp [h2]

/-! ### Argument lists -/

theorem arg_at {a : MM A} {sd F pat} (ha : tg a = .at sd F pat) (o : MM A) :
    RelMap cgArg ![o, a] ↔ ∃ k hk, o = enE a ha k hk := by
  rw [arg_iff]
  constructor
  · rintro ⟨sd', F', pat', k, ho, ha', hc⟩
    rw [ha] at ha'
    cases ha'
    have hk : k = true → F.bin = true := fun hk => by subst hk; exact en_bin ho
    exact ⟨k, hk, mm_ext ho hc⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨sd, F, pat, k, rfl, ha, rfl⟩

theorem atPos_en {o : MM A} {sd F pat k} (ho : tg o = .en sd F pat k) (i : ℕ) :
    AtPos o i ↔ i = if k then 1 else 0 := by
  constructor
  · rintro ⟨p, -, hi, rfl⟩
    rw [idx_iff ho] at hi
    cases k
    · rw [eq_p0E hi, rank_p0E]; rfl
    · rw [eq_p1E hi, rank_p1E]; rfl
  · rintro rfl
    cases k
    · exact ⟨p0E, (pt_iff _).mpr rfl, (idx_iff ho _).mpr rfl, rank_p0E⟩
    · exact ⟨p1E, (pt_iff _).mpr rfl, (idx_iff ho _).mpr rfl, rank_p1E⟩

theorem listOf_at {a : MM A} {sd F pat} (ha : tg a = .at sd F pat) (val : Bool → ℕ)
    (hval : ∀ k hk, valOf (enE a ha k hk) = val k) :
    listOf cgArg a = if F.bin then [val false, val true] else [val false] := by
  symm
  apply (listIs_iff wf wf.2.2.2.2.1).mp
  intro i v
  constructor
  · intro h
    by_cases hb : F.bin = true
    · rw [if_pos hb] at h
      rcases i with _ | _ | i
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        refine ⟨enE a ha false (by simp), (arg_at ha _).mpr ⟨_, _, rfl⟩,
          (atPos_en (tg_enE a ha false _) 0).mpr rfl, hasVal_iff.mpr ?_⟩
        rw [hval, h]
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
        refine ⟨enE a ha true (fun _ => hb), (arg_at ha _).mpr ⟨_, _, rfl⟩,
          (atPos_en (tg_enE a ha true _) 1).mpr rfl, hasVal_iff.mpr ?_⟩
        rw [hval, h]
      · simp at h
    · rw [if_neg hb] at h
      rcases i with _ | i
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        refine ⟨enE a ha false (by simp), (arg_at ha _).mpr ⟨_, _, rfl⟩,
          (atPos_en (tg_enE a ha false _) 0).mpr rfl, hasVal_iff.mpr ?_⟩
        rw [hval, h]
      · simp at h
  · rintro ⟨o, ho, hpos, hv⟩
    obtain ⟨k, hk, rfl⟩ := (arg_at ha o).mp ho
    rw [atPos_en (tg_enE a ha k hk)] at hpos
    rw [hasVal_iff, hval] at hv
    subst hpos hv
    cases k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases F.bin <;> rfl
    · have hb := hk rfl
      simp [hb]

/-! ### The atoms -/

/-- The atom a query-side element carries. -/
theorem atomOf_q {a : MM A} {F pat} (ha : tg a = .at .q F pat) :
    atomOf a = ((encE (A := A)).nm (symOf F (co a 0) (co a 1)),
      List.replicate (symOf F (co a 0) (co a 1)).arity 0) := by
  show (valOf a, listOf cgArg a) = _
  rw [valOf_at ha, listOf_at ha (fun _ => 0) (fun k hk => valOf_en_q (tg_enE a ha k hk)),
    symOf_arity]
  split_ifs <;> rfl

/-- The atom a positive-side element carries. -/
theorem atomOf_p {a : MM A} {F pat} (ha : tg a = .at .p F pat) :
    atomOf a = ((encE (A := A)).nm (symOf F (co a 1) (co a 2)), (patL F pat).map (encE (A := A)).V) := by
  show (valOf a, listOf cgArg a) = _
  rw [valOf_at ha, listOf_at ha (fun k => (encE (A := A)).V (bitsOf pat k))
    (fun k hk => valOf_en_p (tg_enE a ha k hk))]
  cases hb : F.bin <;> simp [patL, bitsOf, hb, i1pos, i2pos]

/-- The atom a negative-side element carries. -/
theorem atomOf_n {a : MM A} {F pat} (ha : tg a = .at .n F pat) :
    atomOf a = ((encE (A := A)).nm (symOf F (co a 0) (co a 1)), (tileL F (co a) pat).map (encE (A := A)).W) := by
  show (valOf a, listOf cgArg a) = _
  rw [valOf_at ha, listOf_at ha (fun k => (encE (A := A)).W (co a (tpos F k), flagOf pat k))
    (fun k hk => valOf_en_n (tg_enE a ha k hk))]
  cases hb : F.bin <;> simp [tileL, hb, i1pos, i2pos]

/-- An atom element. -/
noncomputable def mkAt (sd : Sd) (F : Fm) (pat : Pat) (c : Fin 3 → A) (h : DomAt sd F pat c) :
    MM A :=
  ⟨(.at sd F pat, c), (realize_domAt sd F pat c).mpr h⟩

theorem q_surj (σ : Sym A) : ∃ F x y, symOf F x y = σ := by
  cases σ with
  | cell => exact ⟨.cell, mn, mn, rfl⟩
  | st => exact ⟨.st, mn, mn, rfl⟩
  | tr => exact ⟨.tr, mn, mn, rfl⟩
  | el => exact ⟨.el, mn, mn, rfl⟩
  | er => exact ⟨.er, mn, mn, rfl⟩
  | h i => exact ⟨.h, i, mn, rfl⟩
  | v i => exact ⟨.v, i, mn, rfl⟩
  | w i => exact ⟨.w, i, mn, rfl⟩
  | s d => exact ⟨.s, d, mn, rfl⟩
  | nz z => exact ⟨.nz, z, mn, rfl⟩
  | nyy y y' => exact ⟨.nyy, y, y', rfl⟩

theorem patL_surj (F : Fm) (l : List (Bool × Bool)) (hl : l.length = if F.bin then 2 else 1) :
    ∃ pat, patL F pat = l := by
  by_cases hb : F.bin = true
  · rw [if_pos hb] at hl
    match l, hl with
    | [x, y], _ => exact ⟨(x.1, x.2, y.1, y.2), by simp [patL, hb]⟩
  · rw [if_neg hb] at hl
    match l, hl with
    | [x], _ => exact ⟨(x.1, x.2, false, false), by simp [patL, hb]⟩

theorem n_surj {σ : Sym A} {l : List (A × Bool)} (h : NAllowed σ l) :
    ∃ F pat c, symOf F (c 0) (c 1) = σ ∧ tileL F c pat = l := by
  cases σ with
  | cell => obtain ⟨t, f, rfl, -⟩ := h; exact ⟨.cell, (f, false, false, false), ![t, mn, mn], rfl, rfl⟩
  | st => obtain ⟨t, f, rfl, -⟩ := h; exact ⟨.st, (f, false, false, false), ![t, mn, mn], rfl, rfl⟩
  | tr => obtain ⟨t, rfl, -⟩ := h; exact ⟨.tr, (true, false, false, false), ![t, mn, mn], rfl, rfl⟩
  | el => obtain ⟨t, f, rfl, -⟩ := h; exact ⟨.el, (f, false, false, false), ![t, mn, mn], rfl, rfl⟩
  | er => obtain ⟨t, f, rfl, -⟩ := h; exact ⟨.er, (f, false, false, false), ![t, mn, mn], rfl, rfl⟩
  | h i => obtain ⟨t, f, t', f', rfl, -⟩ := h; exact ⟨.h, (f, false, f', false), ![i, t, t'], rfl, rfl⟩
  | v i => obtain ⟨t, f, t', f', rfl, -⟩ := h; exact ⟨.v, (f, false, f', false), ![i, t, t'], rfl, rfl⟩
  | w i => obtain ⟨t, f, t', f', rfl, -⟩ := h; exact ⟨.w, (f, false, f', false), ![i, t, t'], rfl, rfl⟩
  | s d => obtain ⟨t, f, rfl, -⟩ := h; exact ⟨.s, (f, false, false, false), ![d, t, mn], rfl, rfl⟩
  | nz z => obtain ⟨t, f, rfl, -⟩ := h; exact ⟨.nz, (f, false, false, false), ![z, t, mn], rfl, rfl⟩
  | nyy y y' => obtain ⟨t, f, rfl, -⟩ := h; exact ⟨.nyy, (f, false, false, false), ![y, y', t], rfl, rfl⟩

end Proof
