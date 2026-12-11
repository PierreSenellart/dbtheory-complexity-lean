import Proof.OutAtoms

/-!
# The decoded atom of each kind of atom element of the output
-/

namespace Proof

open Problem DescriptiveComplexity FinSat FirstOrder Language

section AtomOf

variable {A : Type} [Language.finsat.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

open Classical in
theorem atomOf_pat (a : Out A) (ha : a.1.1.isAtom) (U W : TSpec A)
    (h : ∀ o, argT (amin A) a.1 o = if o = some (amin A) then U else W)
    (he : hasExtra (amin A) a.1.1 = true) :
    Spec.atomOf a = ⟨nameOf (relPos (amin A) a.1), tmC U :: List.replicate (els A).length (tmC W)⟩ := by
  rw [atomOf_eq a ha, if_pos he]
  congr 1
  simp only [h, Option.some.injEq, if_neg (Option.some_ne_none _)]
  rw [← els_map_pat (A := A) (tmC U) (tmC W)]
  congr 1
  exact List.map_congr_left fun q _ => by split_ifs <;> rfl

theorem atomOf_am (a : Out A) (t : MT) (ak : AK) (h : a.1.1 = .am t ak) :
    Spec.atomOf a = mAtomC t (ix a.1.2) ak (a.1.2 5) := by
  have ha : a.1.1.isAtom := by rw [h]; trivial
  rw [atomOf_eq a ha]
  obtain ⟨⟨t', w⟩, hd⟩ := a
  simp only at h
  subst h
  simp only [mAtomC, mkAtom, AAtom.conc, relPos, rnO, List.map_append, List.map_map]
  congr 1
  congr 1
  all_goals first
    | rfl
    | (simp only [hasExtra, argT]; cases ak <;> simp [aext, tmC, νvO, ATerm.conc])

theorem gdTup_ix (ii : Fin 5 → A) (a0 : A) (s : Sym A) : ix (gdTup ii a0 s) = ii := by
  funext j; simp [ix, gdTup, j.2]

theorem atomOf_gd (a : Out A) (t : MT) (s : Sym A) (h : a.1.1 = .gd t s.key)
    (hw : a.1.2 = gdTup (ix a.1.2) (amin A) s) :
    Spec.atomOf a = ⟨rnO s, List.replicate (s.arity (els A).length) .venus⟩ := by
  have ha : a.1.1.isAtom := by rw [h]; trivial
  rw [atomOf_eq a ha]
  obtain ⟨⟨t', w⟩, hd⟩ := a
  simp only at h hw
  subst h
  congr 1
  · simp only [relPos, rnO, symPos]
    congr 1
    refine Prod.ext rfl ?_
    funext j
    rw [hw]
    simp only [symTup, gdTup]
    split_ifs with h1 h2 <;> first | rfl | omega | skip
  · simp only [argT, tmC, List.map_const', Sym.arity]
    cases s <;> simp [hasExtra, Sym.key, Sym.extra, List.replicate_add]

theorem atomOf_gR (a : Out A) (t : MT) (h : a.1.1 = .gR t) :
    Spec.atomOf a = ⟨rRO (A := A), .venus :: List.replicate (els A).length .venus⟩ := by
  have ha : a.1.1.isAtom := by rw [h]; trivial
  rw [atomOf_pat a ha TSpec.venus TSpec.venus (fun o => by
    obtain ⟨⟨t', w'⟩, hd⟩ := a; simp only at h; subst h; simp only [argT]; split_ifs <;> rfl)
    (by rw [h]; rfl)]
  obtain ⟨⟨t', w'⟩, hd⟩ := a
  simp only at h
  subst h
  rfl

theorem atomOf_gV (a : Out A) (t : MT) (h : a.1.1 = .gV t) :
    Spec.atomOf a = ⟨rVO (A := A), .venus :: List.replicate (els A).length .venus⟩ := by
  have ha : a.1.1.isAtom := by rw [h]; trivial
  rw [atomOf_pat a ha TSpec.venus TSpec.venus (fun o => by
    obtain ⟨⟨t', w'⟩, hd⟩ := a; simp only at h; subst h; simp only [argT]; split_ifs <;> rfl)
    (by rw [h]; rfl)]
  obtain ⟨⟨t', w'⟩, hd⟩ := a
  simp only at h
  subst h
  rfl

theorem atomOf_pS1 (a : Out A) (t : MT) (h : a.1.1 = .pS1 t) :
    Spec.atomOf a = ⟨rRO (A := A), .venus :: List.replicate (els A).length .mars⟩ := by
  have ha : a.1.1.isAtom := by rw [h]; trivial
  rw [atomOf_pat a ha TSpec.venus TSpec.mars (fun o => by
    obtain ⟨⟨t', w'⟩, hd⟩ := a; simp only at h; subst h; simp only [argT]; split_ifs <;> rfl)
    (by rw [h]; rfl)]
  obtain ⟨⟨t', w'⟩, hd⟩ := a
  simp only at h
  subst h
  rfl

theorem atomOf_pS2 (a : Out A) (t : MT) (h : a.1.1 = .pS2 t) :
    Spec.atomOf a = ⟨rRO (A := A), .mars :: List.replicate (els A).length .venus⟩ := by
  have ha : a.1.1.isAtom := by rw [h]; trivial
  rw [atomOf_pat a ha TSpec.mars TSpec.venus (fun o => by
    obtain ⟨⟨t', w'⟩, hd⟩ := a; simp only at h; subst h; simp only [argT]; split_ifs <;> rfl)
    (by rw [h]; rfl)]
  obtain ⟨⟨t', w'⟩, hd⟩ := a
  simp only at h
  subst h
  rfl

theorem atomOf_vS (a : Out A) (t : MT) (r : RK) (h : a.1.1 = .vS t r) :
    Spec.atomOf a = ⟨rVO (A := A), .mars :: List.replicate (els A).length (.var (νvO (t, ix a.1.2) (r, a.1.2 5)))⟩ := by
  have ha : a.1.1.isAtom := by rw [h]; trivial
  rw [atomOf_pat a ha TSpec.mars (TSpec.var (varPos (amin A) t (ix a.1.2) (r, a.1.2 5))) (fun o => by
    obtain ⟨⟨t', w'⟩, hd⟩ := a; simp only at h; subst h; simp only [argT]; split_ifs <;> rfl)
    (by rw [h]; rfl)]
  obtain ⟨⟨t', w'⟩, hd⟩ := a
  simp only at h
  subst h
  rfl

theorem atomOf_cl (a : Out A) (t t' : MT) (h : a.1.1 = .cl t t') :
    Spec.atomOf a = ⟨rRO (A := A), (.var (νaO (t, ix a.1.2))) :: List.replicate (els A).length (.var (νaO (t', ix2 a.1.2)))⟩ := by
  have ha : a.1.1.isAtom := by rw [h]; trivial
  rw [atomOf_pat a ha (TSpec.var (alPos (amin A) t (ix a.1.2))) (TSpec.var (alPos (amin A) t' (ix2 a.1.2))) (fun o => by
    obtain ⟨⟨t', w'⟩, hd⟩ := a; simp only at h; subst h; simp only [argT]; split_ifs <;> rfl)
    (by rw [h]; rfl)]
  obtain ⟨⟨t', w'⟩, hd⟩ := a
  simp only at h
  subst h
  rfl

theorem atomOf_pB1 (a : Out A) (t : MT) (h : a.1.1 = .pB1 t) :
    Spec.atomOf a = ⟨rRO (A := A), .venus :: List.replicate (els A).length (.var (νaO (t, ix a.1.2)))⟩ := by
  have ha : a.1.1.isAtom := by rw [h]; trivial
  rw [atomOf_pat a ha TSpec.venus (TSpec.var (alPos (amin A) t (ix a.1.2))) (fun o => by
    obtain ⟨⟨t', w'⟩, hd⟩ := a; simp only at h; subst h; simp only [argT]; split_ifs <;> rfl)
    (by rw [h]; rfl)]
  obtain ⟨⟨t', w'⟩, hd⟩ := a
  simp only at h
  subst h
  rfl

theorem atomOf_pB2 (a : Out A) (t : MT) (h : a.1.1 = .pB2 t) :
    Spec.atomOf a = ⟨rRO (A := A), (.var (νaO (t, ix a.1.2))) :: List.replicate (els A).length .venus⟩ := by
  have ha : a.1.1.isAtom := by rw [h]; trivial
  rw [atomOf_pat a ha (TSpec.var (alPos (amin A) t (ix a.1.2))) TSpec.venus (fun o => by
    obtain ⟨⟨t', w'⟩, hd⟩ := a; simp only at h; subst h; simp only [argT]; split_ifs <;> rfl)
    (by rw [h]; rfl)]
  obtain ⟨⟨t', w'⟩, hd⟩ := a
  simp only at h
  subst h
  rfl

theorem atomOf_vB (a : Out A) (t : MT) (r : RK) (h : a.1.1 = .vB t r) :
    Spec.atomOf a = ⟨rVO (A := A), (.var (νaO (t, ix a.1.2))) :: List.replicate (els A).length (.var (νvO (t, ix a.1.2) (r, a.1.2 5)))⟩ := by
  have ha : a.1.1.isAtom := by rw [h]; trivial
  rw [atomOf_pat a ha (TSpec.var (alPos (amin A) t (ix a.1.2))) (TSpec.var (varPos (amin A) t (ix a.1.2) (r, a.1.2 5))) (fun o => by
    obtain ⟨⟨t', w'⟩, hd⟩ := a; simp only at h; subst h; simp only [argT]; split_ifs <;> rfl)
    (by rw [h]; rfl)]
  obtain ⟨⟨t', w'⟩, hd⟩ := a
  simp only at h
  subst h
  rfl

end AtomOf

end Proof
