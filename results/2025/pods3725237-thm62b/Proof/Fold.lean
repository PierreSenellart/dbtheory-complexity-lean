import Proof.EScan

/-!
# What the scanners compute

The flags of each scanner after reading a whole block, as properties of the block.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A]

open Gd Classical

section Generic

variable {U : A → Bool → Bool → Dat → Dat} {i : Fin 4}

theorem fold_or {P : A → Bool → Bool → Prop} {inst : ∀ e b m, Decidable (P e b m)}
    (hU : ∀ e b m d, U e b m d i = (d i || decide (P e b m))) (l : List A)
    (β : A → Bool × Bool) (d : Dat) :
    foldU U l β d i = (d i || decide (∃ a ∈ l, P a (β a).1 (β a).2)) := by
  induction l generalizing d with
  | nil => simp
  | cons e l ih =>
    rw [foldU_cons, ih, hU]
    by_cases h1 : d i = true <;> by_cases h2 : P e (β e).1 (β e).2 <;> simp [h1, h2]

theorem fold_and {P : A → Bool → Bool → Prop} {inst : ∀ e b m, Decidable (P e b m)}
    (hU : ∀ e b m d, U e b m d i = (d i && decide (P e b m))) (l : List A)
    (β : A → Bool × Bool) (d : Dat) :
    foldU U l β d i = (d i && decide (∀ a ∈ l, P a (β a).1 (β a).2)) := by
  induction l generalizing d with
  | nil => simp
  | cons e l ih =>
    rw [foldU_cons, ih, hU]
    by_cases h1 : d i = true <;> by_cases h2 : P e (β e).1 (β e).2 <;> simp [h1, h2]

theorem fold_keep (hU : ∀ e b m d, U e b m d i = d i) (l : List A)
    (β : A → Bool × Bool) (d : Dat) : foldU U l β d i = d i := by
  induction l generalizing d with
  | nil => simp
  | cons e l ih => rw [foldU_cons, ih, hU]

theorem fold_set {x : A} (hU : ∀ e b m d, U e b m d i = if e = x then b else d i) {l : List A}
    (hl : l.Nodup) (β : A → Bool × Bool) (d : Dat) :
    foldU U l β d i = if x ∈ l then (β x).1 else d i := by
  induction l generalizing d with
  | nil => simp
  | cons e l ih =>
    rw [foldU_cons, ih (List.nodup_cons.mp hl).2, hU]
    by_cases hx : x ∈ l
    · have : e ≠ x := fun h => (List.nodup_cons.mp hl).1 (h ▸ hx)
      simp [hx, this]
    · by_cases he : e = x
      · subst he; simp [hx]
      · simp [hx, he, Ne.symm he]

end Generic

/-! ### The error scanners -/

section E

variable (va : Fin 2 → A) (x : A)

theorem eU_rz (e : A) (b m : Bool) (d : Dat) :
    eU .rz va x e b m d 0 = (d 0 || decide (b = true ∧ WTDig e)) := by
  simp [eU, eUpd, sem, WTDig] <;> cases b <;> cases m <;> simp

theorem eU_lr (e : A) (b m : Bool) (d : Dat) :
    eU .lr va x e b m d 0 = (d 0 || decide (m = true ∧ WTAcc e)) := by
  simp [eU, eUpd, sem, WTAcc] <;> cases b <;> cases m <;> simp

theorem eU_sl0 (e : A) (b m : Bool) (d : Dat) :
    eU .sl va x e b m d 0 = (d 0 || decide (m = true)) := by
  simp [eU, eUpd, sem] <;> cases b <;> cases m <;> simp

theorem eU_sl1 (e : A) (b m : Bool) (d : Dat) :
    eU .sl va x e b m d 1 = (d 1 || decide (m = true ∧ ¬WTTile e)) := by
  simp [eU, eUpd, sem, WTTile] <;> cases b <;> cases m <;> simp

theorem eU_re (e : A) (b m : Bool) (d : Dat) :
    eU .re va x e b m d 0 = (d 0 && decide (WTDig e → b = true)) := by
  simp [eU, eUpd, sem, WTDig, imp_iff_not_or] <;> cases b <;> cases m <;> simp

theorem eU_el0 (e : A) (b m : Bool) (d : Dat) :
    eU .el va x e b m d 0 = (d 0 && decide (WTDig e → b = false)) := by
  simp [eU, eUpd, sem, WTDig, imp_iff_not_or] <;> cases b <;> cases m <;> simp

theorem eU_el1 (e : A) (b m : Bool) (d : Dat) :
    eU .el va x e b m d 1 = (d 1 || decide (m = true ∧ ¬WTEdgeL e)) := by
  simp [eU, eUpd, sem, WTEdgeL] <;> cases b <;> cases m <;> simp

theorem eU_er0 (e : A) (b m : Bool) (d : Dat) :
    eU .er va x e b m d 0 = (d 0 && decide (WTDig e → b = true)) := by
  simp [eU, eUpd, sem, WTDig, imp_iff_not_or] <;> cases b <;> cases m <;> simp

theorem eU_er1 (e : A) (b m : Bool) (d : Dat) :
    eU .er va x e b m d 1 = (d 1 || decide (m = true ∧ ¬WTEdgeR e)) := by
  simp [eU, eUpd, sem, WTEdgeR] <;> cases b <;> cases m <;> simp

theorem eU_io (e : A) (b m : Bool) (d : Dat) :
    eU .io va x e b m d 0 = (d 0 && decide (WTDig e → b = true)) := by
  simp [eU, eUpd, sem, WTDig, imp_iff_not_or] <;> cases b <;> cases m <;> simp

theorem eU_hx (e : A) (b m : Bool) (d : Dat) :
    eU .hx va x e b m d 0 = (d 0 || decide (m = true ∧ e = x)) := by
  simp [eU, eUpd, sem] <;> cases b <;> cases m <;> simp

theorem eU_hy (e : A) (b m : Bool) (d : Dat) :
    eU .hy va x e b m d 0 = (d 0 || decide (m = true ∧ ¬WTHoriz x e)) := by
  simp [eU, eUpd, sem, WTHoriz] <;> cases b <;> cases m <;> simp

theorem eU_f00 (e : A) (b m : Bool) (d : Dat) :
    eU .f0 va x e b m d 0 = (d 0 && decide (WTDig e → b = false)) := by
  simp [eU, eUpd, sem, WTDig, imp_iff_not_or] <;> cases b <;> cases m <;> simp

theorem eU_f01 (e : A) (b m : Bool) (d : Dat) :
    eU .f0 va x e b m d 1 = (d 1 || decide (m = true ∧ ¬WTStart e)) := by
  simp [eU, eUpd, sem, WTStart] <;> cases b <;> cases m <;> simp

theorem eU_fa0 (e : A) (b m : Bool) (d : Dat) :
    eU .fa va x e b m d 0 =
      (d 0 && decide ((WTDig e ∧ b = true) ↔ (WTLe e x ∧ ∃ t, WTFirst e t))) := by
  simp only [eU, eUpd, sem, sem_giff, sem_ofBool, asg2_s, Matrix.cons_val_zero,
    Matrix.cons_val_one, WTDig, WTLe, WTFirst]
  by_cases h0 : d 0 = true
  · simp only [h0, Bool.true_and, ofBool, if_true, sem, true_and]
    by_cases h1 : RelMap wtDig ![e] <;> by_cases h2 : RelMap wtLe ![e, x] <;>
      by_cases h3 : ∃ t, RelMap wtFirst ![e, t] <;> cases b <;> simp [h1, h2, h3]
  · simp [h0, ofBool, sem]

theorem eU_fa1 (e : A) (b m : Bool) (d : Dat) :
    eU .fa va x e b m d 1 = (d 1 || decide (m = true ∧ ¬WTFirst x e)) := by
  simp [eU, eUpd, sem, WTFirst] <;> cases b <;> cases m <;> simp

theorem eU_fb2 (e : A) (b m : Bool) (d : Dat) :
    eU .fb va x e b m d 2 = (d 2 || decide (m = true ∧ ¬WTBase e)) := by
  simp [eU, eUpd, sem, WTBase] <;> cases b <;> cases m <;> simp

theorem eU_fb0 (e : A) (b m : Bool) (d : Dat) :
    eU .fb va x e b m d 0 = (d 0 || decide ((∃ t, WTFirst e t) ∧ ¬(WTDig e ∧ b = true))) := by
  simp [eU, eUpd, sem, WTDig, WTFirst] <;> cases b <;> cases m <;> simp

theorem eU_fb1 (e : A) (b m : Bool) (d : Dat) :
    eU .fb va x e b m d 1 =
      (d 1 || decide ((WTDig e ∧ b = true) ∧ (¬(∃ t, WTFirst e t) ∨ d 0 = true))) := by
  simp [eU, eUpd, sem, WTDig, WTFirst] <;> cases b <;> cases m <;> simp

theorem eU_ix0 (e : A) (b m : Bool) (d : Dat) :
    eU .ix va x e b m d 0 = if e = x then b else d 0 := by
  by_cases h : e = x <;> simp [eU, eUpd, sem, h]

theorem eU_ix1 (e : A) (b m : Bool) (d : Dat) :
    eU .ix va x e b m d 1 = (d 1 && decide ((d 2 = true ∧ WTDig e) → b = true)) := by
  simp [eU, eUpd, sem, WTDig, imp_iff_not_or] <;> cases b <;> cases m <;> simp

theorem eU_ix2 (e : A) (b m : Bool) (d : Dat) :
    eU .ix va x e b m d 2 = (d 2 || decide (e = x)) := by
  simp [eU, eUpd, sem] <;> cases b <;> cases m <;> simp

theorem eU_iy3 (e : A) (b m : Bool) (d : Dat) :
    eU .iy va x e b m d 3 = (d 3 || decide (e = x ∧ b ≠ (d 0 ^^ d 1))) := by
  simp [eU, eUpd, sem] <;> cases b <;> cases m <;> simp

theorem eU_keep (s : ESc) (i : Fin 4) (hi : ∀ b m d, eUpd s d b m i = ofBool (d i)) (e : A)
    (b m : Bool) (d : Dat) : eU s va x e b m d i = d i := by
  simp [eU, hi]

end E

/-! ### Order-dependent flags -/

section Sorted

variable (va : Fin 2 → A) (x : A)

theorem fold_ix1 (l : List A) (hl : l.Pairwise WLt) (β : A → Bool × Bool) (d : Dat) :
    foldU (eU .ix va x) l β d 1 = (d 1 && decide (∀ a ∈ l, WTDig a →
      (d 2 = true ∨ (x ∈ l ∧ WLt x a)) → (β a).1 = true)) := by
  induction l generalizing d with
  | nil => simp
  | cons e l ih =>
    rw [foldU_cons, ih (List.pairwise_cons.mp hl).2, eU_ix1, eU_ix2]
    have hsort := (List.pairwise_cons.mp hl).1
    have hne : ¬WLt e e := fun h => h.2 h.1
    by_cases h1 : d 1 = true
    · simp only [h1, Bool.true_and, ← Bool.decide_and, decide_eq_decide, Bool.or_eq_true,
        decide_eq_true_eq]
      constructor
      · rintro ⟨he, hrest⟩ a ha hdig hcond
        rcases List.mem_cons.mp ha with rfl | ha'
        · refine he ⟨?_, hdig⟩
          rcases hcond with h | ⟨hx, hxa⟩
          · exact h
          · rcases List.mem_cons.mp hx with rfl | hx'
            · exact absurd hxa hne
            · exact absurd (hsort x hx').1 hxa.2
        · refine hrest a ha' hdig ?_
          rcases hcond with h | ⟨hx, hxa⟩
          · exact Or.inl (Or.inl h)
          · rcases List.mem_cons.mp hx with rfl | hx'
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr ⟨hx', hxa⟩
      · intro h
        refine ⟨fun ⟨hd2, hdig⟩ => h e (List.mem_cons_self ..) hdig (Or.inl hd2),
          fun a ha hdig hcond => h a (List.mem_cons_of_mem _ ha) hdig ?_⟩
        rcases hcond with (h' | h') | ⟨hx, hxa⟩
        · exact Or.inl h'
        · subst h'
          exact Or.inr ⟨List.mem_cons_self .., hsort a ha⟩
        · exact Or.inr ⟨List.mem_cons_of_mem _ hx, hxa⟩
    · simp [h1]

theorem fold_fb1 (l : List A) (hl : l.Pairwise WLt) (β : A → Bool × Bool) (d : Dat) :
    foldU (eU .fb va x) l β d 1 = (d 1 || decide (∃ a ∈ l, (WTDig a ∧ (β a).1 = true) ∧
      (¬(∃ t, WTFirst a t) ∨ d 0 = true ∨
        ∃ z ∈ l, WLt z a ∧ (∃ t, WTFirst z t) ∧ ¬(WTDig z ∧ (β z).1 = true)))) := by
  induction l generalizing d with
  | nil => simp
  | cons e l ih =>
    rw [foldU_cons, ih (List.pairwise_cons.mp hl).2, eU_fb1, eU_fb0]
    have hsort := (List.pairwise_cons.mp hl).1
    have hne : ¬WLt e e := fun h => h.2 h.1
    by_cases h1 : d 1 = true
    · simp [h1]
    · simp only [h1, Bool.false_or]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨hd, hc⟩ | ⟨a, ha, hd, hc⟩)
        · refine ⟨e, List.mem_cons_self .., hd, ?_⟩
          rcases hc with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · refine ⟨a, List.mem_cons_of_mem _ ha, hd, ?_⟩
          rcases hc with h | h | ⟨z, hz, h⟩
          · exact Or.inl h
          · rcases h with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr ⟨e, List.mem_cons_self .., hsort a ha, h⟩)
          · exact Or.inr (Or.inr ⟨z, List.mem_cons_of_mem _ hz, h⟩)
      · rintro ⟨a, ha, hd, hc⟩
        rcases List.mem_cons.mp ha with rfl | ha'
        · left
          refine ⟨hd, ?_⟩
          rcases hc with h | h | ⟨z, hz, hza, -⟩
          · exact Or.inl h
          · exact Or.inr h
          · rcases List.mem_cons.mp hz with rfl | hz'
            · exact absurd hza hne
            · exact absurd (hsort z hz').1 hza.2
        · right
          refine ⟨a, ha', hd, ?_⟩
          rcases hc with h | h | ⟨z, hz, hza, hz2⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl (Or.inl h))
          · rcases List.mem_cons.mp hz with rfl | hz'
            · exact Or.inr (Or.inl (Or.inr hz2))
            · exact Or.inr (Or.inr ⟨z, hz', hza, hz2⟩)

theorem fold_iy3 (l : List A) (hl : l.Nodup) (β : A → Bool × Bool) (d : Dat) :
    foldU (eU .iy va x) l β d 3 = (d 3 || decide (x ∈ l ∧ (β x).1 ≠ (d 0 ^^ d 1))) := by
  induction l generalizing d with
  | nil => simp
  | cons e l ih =>
    rw [foldU_cons, ih (List.nodup_cons.mp hl).2, eU_iy3,
      eU_keep va x .iy 0 (fun _ _ _ => rfl), eU_keep va x .iy 1 (fun _ _ _ => rfl)]
    by_cases he : e = x
    · subst he
      have hx : e ∉ l := (List.nodup_cons.mp hl).1
      by_cases h : (β e).1 = (d 0 ^^ d 1) <;> simp [h, hx]
    · by_cases h : x ∈ l <;> simp [he, h, Ne.symm he]

end Sorted

/-! ### The vertical checks -/

section G

variable (va : Fin 2 → A) (x : A)

theorem gU_tl0 (e : A) (b m : Bool) (d : Dat) :
    gU .tl false va x e b m d 0 = (d 0 || decide (m = true ∧ e = x)) := by
  simp [gU, gUpd, sem] <;> cases b <;> cases m <;> simp

theorem gU_dg0 (e : A) (b m : Bool) (d : Dat) :
    gU .dg false va x e b m d 0 = if e = va 0 then b else d 0 := by
  by_cases h : e = va 0 <;> simp [gU, gUpd, sem, h]

theorem gU_tl1 (e : A) (b m : Bool) (d : Dat) :
    gU .tl true va x e b m d 1 = (d 1 || decide (m = true ∧ ¬WTVert x e)) := by
  simp [gU, gUpd, sem, WTVert] <;> cases b <;> cases m <;> simp

theorem gU_dg1 (e : A) (b m : Bool) (d : Dat) :
    gU .dg true va x e b m d 1 = (d 1 || decide (e = va 0 ∧ b = d 0)) := by
  simp [gU, gUpd, sem] <;> cases b <;> cases m <;> simp

theorem gU_keep (k : LK) (y : Bool) (i : Fin 4) (hi : ∀ b m d, gUpd k y d b m i = ofBool (d i))
    (e : A) (b m : Bool) (d : Dat) : gU k y va x e b m d i = d i := by
  simp [gU, hi]

theorem fold_dg1 (l : List A) (hl : l.Nodup) (β : A → Bool × Bool) (d : Dat) :
    foldU (gU .dg true va x) l β d 1 = (d 1 || decide (va 0 ∈ l ∧ (β (va 0)).1 = d 0)) := by
  induction l generalizing d with
  | nil => simp
  | cons e l ih =>
    rw [foldU_cons, ih (List.nodup_cons.mp hl).2, gU_dg1, gU_keep va x .dg true 0 (fun _ _ _ => rfl)]
    by_cases he : e = va 0
    · rw [he] at hl ⊢
      have hx : va 0 ∉ l := (List.nodup_cons.mp hl).1
      by_cases h : (β (va 0)).1 = d 0 <;> simp [h, hx]
    · by_cases h : va 0 ∈ l <;> simp [he, h, Ne.symm he]

end G

end Proof
