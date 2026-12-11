import Proof.Formula

/-!
# The kernel sentence

The conjunction of thirteen first-order sentences over the vocabulary expanded by the block,
one for each condition of `Cert`.
-/

namespace WM

open Spec Problem FirstOrder Language Structure DescriptiveComplexity

variable {q : Param} {A : Type} [(L q).Structure A]

section Sentences

variable (q)

/-- Variables of formulas with one, two and three slot tuples. -/
abbrev V1 := Empty ⊕ Fin (NV q)
abbrev V2 := V1 q ⊕ Fin (NV q)
abbrev V3 := V2 q ⊕ Fin (NV q)

/-- Head atom of a rule. -/
abbrev hdA (i : Fin q.program.length) : Atom := (rule q i).head

noncomputable def s1 : (L' q).Sentence :=
  Formula.iInf fun p : Pos q => Formula.iAlls (Fin (NV q))
    (if isIdb q (batom p) then ⊤ else (ndF p.1 (Sum.inr : Fin (NV q) → V1 q)).imp
      (dbF (batom p) Sum.inr))

noncomputable def s2 : (L' q).Sentence :=
  Formula.iInf fun p : Pos q => Formula.iAlls (Fin (NV q))
    (if isIdb q (batom p) then (ndF p.1 (Sum.inr : Fin (NV q) → V1 q)).imp
      (Formula.iSup fun j : Fin q.program.length => Formula.iExs (Fin (NV q))
        (ndF j (Sum.inr : Fin (NV q) → V2 q) ⊓
          eqAA (hdA q j) Sum.inr (batom p) fun k => Sum.inl (Sum.inr k)))
    else ⊤)

noncomputable def s3 : (L' q).Sentence :=
  Formula.iInf fun i : Fin q.program.length => Formula.iInf fun j : Fin q.program.length =>
    Formula.iAlls (Fin (NV q)) <| Formula.iAlls (Fin (NV q)) <|
      (ndF i (fun k => Sum.inl (Sum.inr k) : Fin (NV q) → V2 q)).imp <|
      (ndF j (Sum.inr : Fin (NV q) → V2 q)).imp <|
      (eqAA (hdA q i) (fun k => Sum.inl (Sum.inr k)) (hdA q j) Sum.inr).imp <|
      if i = j then Formula.iInf fun k : Fin (NV q) =>
        (Term.var (Sum.inl (Sum.inr k))).equal (Term.var (Sum.inr k)) else ⊥

noncomputable def s4 : (L' q).Sentence :=
  Formula.iInf fun i : Fin q.program.length => Formula.iAlls (Fin (NV q))
    (ltF i i (Sum.inr : Fin (NV q) → V1 q) Sum.inr).not

noncomputable def s5 : (L' q).Sentence :=
  Formula.iInf fun i : Fin q.program.length => Formula.iInf fun j : Fin q.program.length =>
  Formula.iInf fun l : Fin q.program.length =>
    Formula.iAlls (Fin (NV q)) <| Formula.iAlls (Fin (NV q)) <| Formula.iAlls (Fin (NV q)) <|
      (ltF i j (fun k => Sum.inl (Sum.inl (Sum.inr k)) : Fin (NV q) → V3 q)
        (fun k => Sum.inl (Sum.inr k))).imp <|
      (ltF j l (fun k => Sum.inl (Sum.inr k) : Fin (NV q) → V3 q) Sum.inr).imp <|
      ltF i l (fun k => Sum.inl (Sum.inl (Sum.inr k)) : Fin (NV q) → V3 q) Sum.inr

noncomputable def s6 : (L' q).Sentence :=
  Formula.iInf fun p : Pos q => Formula.iInf fun j : Fin q.program.length =>
    Formula.iAlls (Fin (NV q)) <| Formula.iAlls (Fin (NV q)) <|
      if isIdb q (batom p) then
        (ndF p.1 (fun k => Sum.inl (Sum.inr k) : Fin (NV q) → V2 q)).imp <|
        (ndF j (Sum.inr : Fin (NV q) → V2 q)).imp <|
        (eqAA (hdA q j) Sum.inr (batom p) fun k => Sum.inl (Sum.inr k)).imp <|
        ltF p.1 j (fun k => Sum.inl (Sum.inr k)) Sum.inr
      else ⊤

noncomputable def s7 : (L' q).Sentence :=
  Formula.iSup fun i : Fin q.program.length => Formula.iExs (Fin (NV q)) <|
    ndF i (Sum.inr : Fin (NV q) → V1 q) ⊓ rtF i Sum.inr ⊓ tupF (hdA q i) Sum.inr

noncomputable def s8 : (L' q).Sentence :=
  Formula.iInf fun i : Fin q.program.length => Formula.iInf fun j : Fin q.program.length =>
    Formula.iAlls (Fin (NV q)) <| Formula.iAlls (Fin (NV q)) <|
      (ndF i (fun k => Sum.inl (Sum.inr k) : Fin (NV q) → V2 q)).imp <|
      (rtF i (fun k => Sum.inl (Sum.inr k) : Fin (NV q) → V2 q)).imp <|
      (ndF j (Sum.inr : Fin (NV q) → V2 q)).imp <|
      (rtF j (Sum.inr : Fin (NV q) → V2 q)).imp <|
      if i = j then Formula.iInf fun k : Fin (NV q) =>
        (Term.var (Sum.inl (Sum.inr k))).equal (Term.var (Sum.inr k)) else ⊥

noncomputable def s9 : (L' q).Sentence :=
  Formula.iInf fun j : Fin q.program.length => Formula.iAlls (Fin (NV q)) <|
    (ndF j (Sum.inr : Fin (NV q) → V1 q)).imp <|
      rtF j Sum.inr ⊔ Formula.iSup fun p : Pos q => Formula.iExs (Fin (NV q)) <|
        (if isIdb q (batom p) then ⊤ else ⊥) ⊓ ndF p.1 (Sum.inr : Fin (NV q) → V2 q) ⊓
          eqAA (batom p) Sum.inr (hdA q j) fun k => Sum.inl (Sum.inr k)

noncomputable def s10 : (L' q).Sentence :=
  Formula.iInf fun p : Pos q => Formula.iAlls (Fin (NV q)) <|
    if isIdb q (batom p) then ⊤ else
      (ndF p.1 (Sum.inr : Fin (NV q) → V1 q)).imp <| Formula.iExs Unit <|
        mtF p (fun k => Sum.inl (Sum.inr k) : Fin (NV q) → V1 q ⊕ Unit) (Sum.inr ()) ⊓
          multF (batom p) (fun k => Sum.inl (Sum.inr k)) (Sum.inr ())

noncomputable def s11 : (L' q).Sentence :=
  Formula.iInf fun pp : {x // x ∈ edbF q} => Formula.iAlls (Fin (q.ar pp.1)) <|
    Formula.iAlls Unit <|
      (multRelF pp.1 pp.2 (Sum.inr () : (Empty ⊕ Fin (q.ar pp.1)) ⊕ Unit)
        fun j => Sum.inl (Sum.inr j)).imp <|
      Formula.iSup fun p : Pos q => Formula.iExs (Fin (NV q)) <|
        (if isIdb q (batom p) then ⊥ else ⊤) ⊓
          ndF p.1 (Sum.inr : Fin (NV q) → ((Empty ⊕ Fin (q.ar pp.1)) ⊕ Unit) ⊕ Fin (NV q)) ⊓
          eqAX (batom p) Sum.inr pp.1 (fun j => Sum.inl (Sum.inl (Sum.inr j))) ⊓
          mtF p Sum.inr (Sum.inl (Sum.inr ()))

noncomputable def s12 : (L' q).Sentence :=
  Formula.iInf fun p : Pos q => Formula.iInf fun p' : Pos q =>
    Formula.iAlls (Fin (NV q)) <| Formula.iAlls (Fin (NV q)) <| Formula.iAlls Unit <|
      if isIdb q (batom p) || isIdb q (batom p') then ⊤ else
        (ndF p.1 (fun k => Sum.inl (Sum.inl (Sum.inr k)) : Fin (NV q) → V2 q ⊕ Unit)).imp <|
        (ndF p'.1 (fun k => Sum.inl (Sum.inr k) : Fin (NV q) → V2 q ⊕ Unit)).imp <|
        (eqAA (batom p) (fun k => Sum.inl (Sum.inl (Sum.inr k)))
          (batom p') fun k => Sum.inl (Sum.inr k)).imp <|
        (mtF p (fun k => Sum.inl (Sum.inl (Sum.inr k)) : Fin (NV q) → V2 q ⊕ Unit)
          (Sum.inr ())).imp <|
        (mtF p' (fun k => Sum.inl (Sum.inr k) : Fin (NV q) → V2 q ⊕ Unit) (Sum.inr ())).imp <|
        (multF (batom p) (fun k => Sum.inl (Sum.inl (Sum.inr k)) : Fin (NV q) → V2 q ⊕ Unit)
          (Sum.inr ())).imp <|
        if p = p' then Formula.iInf fun k : Fin (NV q) =>
          (Term.var (Sum.inl (Sum.inl (Sum.inr k)))).equal (Term.var (Sum.inl (Sum.inr k)))
        else ⊥

noncomputable def s13 : (L' q).Sentence :=
  Formula.iInf fun p : Pos q =>
    Formula.iAlls (Fin (NV q)) <| Formula.iAlls Unit <| Formula.iAlls Unit <|
      if isIdb q (batom p) then ⊤ else
        (ndF p.1 (fun k => Sum.inl (Sum.inl (Sum.inr k)) : Fin (NV q) → (V1 q ⊕ Unit) ⊕ Unit)).imp <|
        (mtF p (fun k => Sum.inl (Sum.inl (Sum.inr k)) : Fin (NV q) → (V1 q ⊕ Unit) ⊕ Unit)
          (Sum.inl (Sum.inr ()))).imp <|
        (mtF p (fun k => Sum.inl (Sum.inl (Sum.inr k)) : Fin (NV q) → (V1 q ⊕ Unit) ⊕ Unit)
          (Sum.inr ())).imp <|
        (multF (batom p) (fun k => Sum.inl (Sum.inl (Sum.inr k)) :
          Fin (NV q) → (V1 q ⊕ Unit) ⊕ Unit) (Sum.inl (Sum.inr ()))).imp <|
        (multF (batom p) (fun k => Sum.inl (Sum.inl (Sum.inr k)) :
          Fin (NV q) → (V1 q ⊕ Unit) ⊕ Unit) (Sum.inr ())).imp <|
        (Term.var (Sum.inl (Sum.inr ()))).equal (Term.var (Sum.inr ()))

/-- The kernel. -/
noncomputable def kernel : (L' q).Sentence :=
  s1 q ⊓ (s2 q ⊓ (s3 q ⊓ (s4 q ⊓ (s5 q ⊓ (s6 q ⊓ (s7 q ⊓ (s8 q ⊓ (s9 q ⊓ (s10 q ⊓
    (s11 q ⊓ (s12 q ⊓ s13 q)))))))))))

end Sentences


section Realize

theorem rz_s1 (ρ : (blk q).Assignment A) (v : Empty → A) : RZ ρ (s1 q) v ↔
    ∀ p a, NdOf ρ (p.1, a) → isIdb q (batom p) = false → DBOf q A (inst p a) := by
  simp only [s1, rz_iInf, rz_iAlls, rz_ite, rz_top, rz_imp, rz_ndF, rz_dbF]
  refine forall_congr' fun p => forall_congr' fun a => ?_
  cases h : isIdb q (batom p) <;> simp [inst, Function.comp_def]

theorem rz_s2 (ρ : (blk q).Assignment A) (v : Empty → A) : RZ ρ (s2 q) v ↔
    ∀ p a, NdOf ρ (p.1, a) → isIdb q (batom p) = true → ∃ m, NdOf ρ m ∧ hd q m = inst p a := by
  simp only [s2, rz_iInf, rz_iAlls, rz_ite, rz_top, rz_imp, rz_ndF, rz_iSup, rz_iExs, rz_inf,
    rz_eqAA]
  refine forall_congr' fun p => forall_congr' fun a => ?_
  cases h : isIdb q (batom p) <;> simp [inst, hd, Function.comp_def, Prod.exists]


theorem rz_s3 (ρ : (blk q).Assignment A) (v : Empty → A) :
    RZ ρ (s3 q) v ↔
    ∀ n m, NdOf ρ n → NdOf ρ m → hd q n = hd q m → n = m := by
  simp only [s3, rz_iInf, rz_iAlls, rz_ite, rz_bot, rz_imp, rz_ndF, rz_eqAA, rz_equal]
  simp only [Prod.forall]
  refine forall_congr' fun i => ?_
  rw [forall_comm]
  refine forall_congr' fun a => forall_congr' fun j => forall_congr' fun b => ?_
  by_cases hij : i = j
  · subst hij; simp [hd, Function.comp_def, funext_iff]
  · simp [hd, Function.comp_def, hij]

theorem rz_s4 (ρ : (blk q).Assignment A) (v : Empty → A) :
    RZ ρ (s4 q) v ↔
    ∀ n, ¬ LtOf ρ n n := by
  simp [s4, Prod.forall, Function.comp_def]

theorem rz_s5 (ρ : (blk q).Assignment A) (v : Empty → A) :
    RZ ρ (s5 q) v ↔
    ∀ n m k, LtOf ρ n m → LtOf ρ m k → LtOf ρ n k := by
  simp only [s5, rz_iInf, rz_iAlls, rz_imp, rz_ltF, Prod.forall]
  constructor
  · intro h i a j b l c; exact h i j l a b c
  · intro h i j l a b c; exact h i a j b l c

theorem rz_s6 (ρ : (blk q).Assignment A) (v : Empty → A) :
    RZ ρ (s6 q) v ↔
    ∀ p a m, NdOf ρ (p.1, a) → isIdb q (batom p) = true → NdOf ρ m → hd q m = inst p a →
      LtOf ρ (p.1, a) m := by
  simp only [s6, rz_iInf, rz_iAlls, rz_ite, rz_top, rz_imp, rz_ndF, rz_eqAA, rz_ltF, Prod.forall]
  refine forall_congr' fun p => ?_
  rw [forall_comm]
  refine forall_congr' fun a => forall_congr' fun j => forall_congr' fun b => ?_
  cases h : isIdb q (batom p) <;> simp [inst, hd, Function.comp_def]

theorem rz_s7 (ρ : (blk q).Assignment A) (v : Empty → A) :
    RZ ρ (s7 q) v ↔
    ∃ n, NdOf ρ n ∧ RtOf ρ n ∧ ∃ x : Fin (q.ar q.answer) → A, RelMap (tupleR q) x ∧
      hd q n = ⟨q.answer, List.ofFn x⟩ := by
  simp [s7, Prod.exists, Function.comp_def, hd, and_assoc]

theorem rz_s8 (ρ : (blk q).Assignment A) (v : Empty → A) :
    RZ ρ (s8 q) v ↔
    ∀ n m, NdOf ρ n → RtOf ρ n → NdOf ρ m → RtOf ρ m → n = m := by
  simp only [s8, rz_iInf, rz_iAlls, rz_ite, rz_bot, rz_imp, rz_ndF, rz_rtF, rz_equal]
  simp only [Prod.forall]
  refine forall_congr' fun i => ?_
  rw [forall_comm]
  refine forall_congr' fun a => forall_congr' fun j => forall_congr' fun b => ?_
  by_cases hij : i = j
  · subst hij; simp [Function.comp_def, funext_iff]
  · simp [Function.comp_def, hij]

theorem rz_s9 (ρ : (blk q).Assignment A) (v : Empty → A) :
    RZ ρ (s9 q) v ↔
    ∀ m, NdOf ρ m → RtOf ρ m ∨ ∃ p a, NdOf ρ (p.1, a) ∧ isIdb q (batom p) = true ∧
      inst p a = hd q m := by
  simp only [s9, rz_iInf, rz_iAlls, rz_ite, rz_bot, rz_top, rz_imp, rz_ndF, rz_rtF, rz_sup,
    rz_iSup, rz_iExs, rz_inf, rz_eqAA, Prod.forall]
  refine forall_congr' fun j => forall_congr' fun b => ?_
  simp only [Function.comp_def, Sum.elim_inr, Sum.elim_inl, inst, hd]
  refine imp_congr_right fun _ => or_congr_right ?_
  refine exists_congr fun p => exists_congr fun a => ?_
  cases h : isIdb q (batom p) <;> simp

theorem rz_s10 (ρ : (blk q).Assignment A) (v : Empty → A) :
    RZ ρ (s10 q) v ↔
    ∀ p a, NdOf ρ (p.1, a) → isIdb q (batom p) = false →
      ∃ u, MtOf ρ p a u ∧ MultOf q A (inst p a) u := by
  simp only [s10, rz_iInf, rz_iAlls, rz_ite, rz_top, rz_imp, rz_ndF, rz_iExs, rz_inf, rz_mtF,
    rz_multF]
  refine forall_congr' fun p => forall_congr' fun a => ?_
  cases h : isIdb q (batom p)
  · simp only [Bool.false_eq_true, ↓reduceIte, Function.comp_def, Sum.elim_inr, Sum.elim_inl,
      forall_const, inst]
    refine imp_congr_right fun _ => ⟨fun ⟨w, hw⟩ => ⟨w (), hw⟩, fun ⟨u, hu⟩ => ⟨fun _ => u, hu⟩⟩
  · simp


theorem forall_unit_fun {P : (Unit → A) → Prop} : (∀ w : Unit → A, P w) ↔ ∀ u : A, P fun _ => u :=
  ⟨fun h u => h _, fun h w => by have := h (w ()); exact this⟩

theorem rz_s11 (ρ : (blk q).Assignment A) (v : Empty → A) :
    RZ ρ (s11 q) v ↔
    ∀ α u, MultOf q A α u → ∃ p a, NdOf ρ (p.1, a) ∧ isIdb q (batom p) = false ∧
      inst p a = α ∧ MtOf ρ p a u := by
  simp only [s11, rz_iInf, rz_iAlls, rz_ite, rz_bot, rz_top, rz_imp, rz_ndF, rz_iSup, rz_iExs,
    rz_inf, rz_mtF, rz_multRelF, rz_eqAX]
  simp only [Function.comp_def, Sum.elim_inr, Sum.elim_inl]
  constructor
  · rintro h α u ⟨pp, hp, x, hx, rfl⟩
    obtain ⟨p, a, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := h ⟨pp, hp⟩ x (fun _ => u) hx
    refine ⟨p, a, h2, ?_, h3, h4⟩
    cases hi : isIdb q (batom p)
    · rfl
    · simp [hi] at h1
  · rintro h ⟨pp, hp⟩ x w hx
    obtain ⟨p, a, h1, h2, h3, h4⟩ := h _ (w ()) ⟨pp, hp, x, hx, rfl⟩
    refine ⟨p, a, ⟨⟨by simp [h2], h1⟩, h3⟩, h4⟩

theorem rz_s12 (ρ : (blk q).Assignment A) (v : Empty → A) :
    RZ ρ (s12 q) v ↔
    ∀ p a p' b u, NdOf ρ (p.1, a) → NdOf ρ (p'.1, b) → isIdb q (batom p) = false →
      isIdb q (batom p') = false → inst p a = inst p' b → MtOf ρ p a u → MtOf ρ p' b u →
      MultOf q A (inst p a) u → p = p' ∧ a = b := by
  simp only [s12, rz_iInf, rz_iAlls, rz_ite, rz_bot, rz_top, rz_imp, rz_ndF, rz_eqAA, rz_mtF,
    rz_multF, rz_equal]
  simp only [Function.comp_def, Sum.elim_inr, Sum.elim_inl, forall_unit_fun]
  refine forall_congr' fun p => ?_
  constructor
  · intro h a p' b u h1 h2 h3 h4 h5 h6 h7 h8
    have := h p' a b u
    simp only [h3, h4, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at this
    have := this h1 h2 h5 h6 h7 h8
    split_ifs at this with hpp
    exact ⟨hpp, funext this⟩
  · intro h p' a b u
    cases h3 : isIdb q (batom p) <;> cases h4 : isIdb q (batom p') <;> simp only [Bool.or_false,
      Bool.or_true, Bool.false_eq_true, ↓reduceIte]
    intro h1 h2 h5 h6 h7 h8
    obtain ⟨rfl, rfl⟩ := h a p' b u h1 h2 h3 h4 h5 h6 h7 h8
    simp

theorem rz_s13 (ρ : (blk q).Assignment A) (v : Empty → A) :
    RZ ρ (s13 q) v ↔
    ∀ p a u u', NdOf ρ (p.1, a) → isIdb q (batom p) = false → MtOf ρ p a u → MtOf ρ p a u' →
      MultOf q A (inst p a) u → MultOf q A (inst p a) u' → u = u' := by
  simp only [s13, rz_iInf, rz_iAlls, rz_ite, rz_top, rz_imp, rz_ndF, rz_mtF, rz_multF, rz_equal]
  simp only [Function.comp_def, Sum.elim_inr, Sum.elim_inl, forall_unit_fun]
  refine forall_congr' fun p => forall_congr' fun a => forall_congr' fun u =>
    forall_congr' fun u' => ?_
  cases h : isIdb q (batom p) <;> simp [inst]

theorem rz_kernel (ρ : (blk q).Assignment A) :
    RZ ρ (kernel q) default ↔ Cert (NdOf ρ) (RtOf ρ) (LtOf ρ) (MtOf ρ) := by
  simp only [kernel, rz_inf, rz_s1, rz_s2, rz_s3, rz_s4, rz_s5, rz_s6, rz_s7, rz_s8, rz_s9,
    rz_s10, rz_s11, rz_s12, rz_s13]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

end Realize

end WM
