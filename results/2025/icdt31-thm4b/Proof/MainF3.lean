import Proof.MainF2

/-!
# Formulas of the main phase, part 3: the step and acceptance formulas
-/

namespace Proof

open Spec Problem FirstOrder Language Structure DescriptiveComplexity

set_option autoImplicit false

variable {q : Param}

section Defs

variable {α : Type}

/-- The skeletons of a move of a pending requirement (or of its landing). -/
def MoveOK (μ μ' : MM q) (d : ℤ) : Prop :=
  match μ.sk, μ'.sk with
  | some (_, n), none => μ'.c = μ.c ∧ (n : ℤ) - K1 q = 0 ∧ d = 0
  | some (k, n), some (k', n') => k' = k ∧ μ'.c = μ.c ∧
      ((0 < (n : ℤ) - K1 q ∧ (n' : ℤ) - K1 q = (n : ℤ) - K1 q - 1 ∧ d = 1) ∨
        ((n : ℤ) - K1 q < 0 ∧ (n' : ℤ) - K1 q = (n : ℤ) - K1 q + 1 ∧ d = -1) ∨
        ((n : ℤ) - K1 q = 0 ∧ (n' : ℤ) - K1 q = 0 ∧ (k = .aft ∨ k = .all) ∧ d = 1) ∨
        ((n : ℤ) - K1 q = 0 ∧ (n' : ℤ) - K1 q = 0 ∧ (k = .bef ∨ k = .all) ∧ d = -1))
  | none, _ => False

/-- The skeletons of a rule firing, for the rule `ri` and its body atom `bj`. -/
def RuleOK (μ μ' : MM q) (ri : Fin q.1.prog.length) (bj : Fin (q.1.prog.get ri).body.length) :
    Prop :=
  match μ.sk, μ'.sk with
  | none, some (k, n) =>
    IsIDB q.1.prog ((q.1.prog.get ri).body.get bj).atom.rel ∧
      (q.1.prog.get ri).head.rel = idbR q μ.c ∧
      ((q.1.prog.get ri).body.get bj).atom.rel = idbR q μ'.c ∧
      (conv (nf ((q.1.prog.get ri).body.get bj).ops)).1 = k ∧
      (conv (nf ((q.1.prog.get ri).body.get bj).ops)).2 = (n : ℤ) - K1 q
  | _, _ => False

/-- The skeleton of an initialisation rule firing. -/
def InitOK (μ : MM q) (ri : Fin q.1.prog.length) : Prop :=
  μ.sk = none ∧ (∀ b ∈ (q.1.prog.get ri).body, ¬ IsIDB q.1.prog b.atom.rel) ∧
    (q.1.prog.get ri).head.rel = idbR q μ.c

open Classical in
/-- The step formula of the main phase. -/
noncomputable def stepMF (μ μ' : MM q) (s s' : Slot q → α) : (Lq q).Formula α :=
  validMF μ s ⊓ validMF μ' s' ⊓
    ((Formula.iSup fun d : Fin 3 => ifF (MoveOK μ μ' ((d : ℤ) - 1))
        (timeRelF μ.z μ'.z ((d : ℤ) - 1) s s' ⊓ argsEqF μ.c s s')) ⊔
      Formula.iSup fun ri : Fin q.1.prog.length =>
        Formula.iSup fun bj : Fin (q.1.prog.get ri).body.length =>
          ifF (RuleOK μ μ' ri bj) (timeRelF μ.z μ'.z 0 s s' ⊓
            ruleBodyF (q.1.prog.get ri) (some ((q.1.prog.get ri).body.get bj)) μ.c μ'.c μ.z s s'))

open Classical in
/-- The acceptance formula of the main phase. -/
noncomputable def accMF (μ : MM q) (s : Slot q → α) : (Lq q).Formula α :=
  validMF μ s ⊓ Formula.iSup fun ri : Fin q.1.prog.length =>
    ifF (InitOK μ ri) (ruleBodyF (q.1.prog.get ri) none μ.c μ.c μ.z s s)

end Defs

section Realize

variable {α : Type} {A : Type} [(L q).Structure A] [LinearOrder A] [Finite A] {v : α → A}

theorem exists_fin3 (P : ℤ → Prop) : (∃ d : Fin 3, P ((d : ℤ) - 1)) ↔ P (-1) ∨ P 0 ∨ P 1 := by
  constructor
  · rintro ⟨d, hd⟩
    fin_cases d
    · exact Or.inl (by simpa using hd)
    · exact Or.inr (Or.inl (by simpa using hd))
    · exact Or.inr (Or.inr (by norm_num at hd; exact hd))
  · rintro (h | h | h)
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
    · exact ⟨2, by norm_num; exact h⟩

theorem gAtom_c_eq {c c' : Fin (nI q)} {X Y : Slot q → A} (h : gAtom c X = gAtom c' Y) : c = c' :=
  idbR_inj q (congrArg GroundAtom.rel h)

variable (hW : WF q A) {I : Instance} (hI : Presents q A I)
include hW hI

theorem realize_stepMF (hn : 1 ≤ tmCount q A) (μ μ' : MM q) (s s' : Slot q → α) :
    (stepMF μ μ' s s').Realize v ↔
      ValidM I μ (v ∘ s) ∧ ValidM I μ' (v ∘ s') ∧
        StepP q.1.prog I.db (dec I μ (v ∘ s)) (dec I μ' (v ∘ s')) := by
  classical
  simp only [stepMF, Formula.realize_inf, Formula.realize_sup, Formula.realize_iSup, realize_ifF,
    realize_validMF hW hI]
  rw [and_assoc]
  refine and_congr_right fun hv => and_congr_right fun hv' => ?_
  have htr : ∀ d : ℤ, -1 ≤ d → d ≤ 1 → ((timeRelF μ.z μ'.z d s s').Realize v ↔
      relIdx μ'.z (v ∘ s') = relIdx μ.z (v ∘ s) + d) := fun d h1 h2 =>
    realize_timeRelF hW hn μ.z μ'.z d ⟨h1, h2⟩ s s' hv.2 hv'.2
  have hex3 := exists_fin3 (fun d => MoveOK μ μ' d ∧ (timeRelF μ.z μ'.z d s s' ⊓
    argsEqF μ.c s s').Realize v)
  simp only [Formula.realize_inf] at hex3
  rw [hex3]
  rw [htr (-1) (by omega) (by omega), htr 0 (by omega) (by omega), htr 1 (by omega) (by omega)]
  clear hex3
  obtain ⟨sk, c, z⟩ := μ
  obtain ⟨sk', c', z'⟩ := μ'
  simp only at hv hv' htr ⊢
  set R := relIdx z (v ∘ s)
  set R' := relIdx z' (v ∘ s')
  have ho : ∀ i, Rel1 (q := q) .obj (v (s (oSl c i))) := fun i => (hv.1 i).1
  have ho' : ∀ i, Rel1 (q := q) .obj (v (s' (oSl c' i))) := fun i => (hv'.1 i).1
  cases sk with
  | none =>
    refine (or_iff_right ?_).trans ?_
    · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    cases sk' with
    | none =>
      constructor
      · rintro ⟨ri, bj, h, -⟩; exact h.elim
      · intro h; exact h.elim
    | some p' =>
      obtain ⟨k', n'⟩ := p'
      change _ ↔ (I.db.start + R' = I.db.start + R ∧ ∃ r ∈ q.1.prog, ∃ (ν : ℕ → ℕ) (b : TAtom),
        b ∈ r.body ∧ IsIDB q.1.prog b.atom.rel ∧ Fires q.1.prog I.db r ν (I.db.start + R) ∧
        gAtom c (v ∘ s) = r.head.ground ν ∧ k' = (conv (nf b.ops)).1 ∧
        (n' : ℤ) - K1 q = (conv (nf b.ops)).2 ∧ gAtom c' (v ∘ s') = b.atom.ground ν)
      constructor
      · rintro ⟨ri, bj, ⟨hidb, hh, hb, hk, hnn⟩, htime, hbody⟩
        rw [realize_ruleBodyF hW hI (List.get_mem _ _) _ (fun b h => by cases h; exact List.get_mem _ _)
          c c' hh (fun b h => by cases h; exact hb) z s s' hv.2 ho (fun b h => ho')] at hbody
        obtain ⟨ν, hf, hg, hg'⟩ := hbody
        exact ⟨by omega, _, List.get_mem _ _, ν, _, List.get_mem _ _, hidb, hf, hg, hk.symm,
          hnn.symm, hg' _ rfl⟩
      · rintro ⟨hℓ, r, hr, ν, b, hb, hidb, hf, hg, hk, hnn, hg'⟩
        obtain ⟨ri, rfl⟩ := List.mem_iff_get.mp hr
        obtain ⟨bj, rfl⟩ := List.mem_iff_get.mp hb
        have hh : (q.1.prog.get ri).head.rel = idbR q c := (congrArg GroundAtom.rel hg).symm
        have hbr : ((q.1.prog.get ri).body.get bj).atom.rel = idbR q c' :=
          (congrArg GroundAtom.rel hg').symm
        refine ⟨ri, bj, ⟨hidb, hh, hbr, hk.symm, hnn.symm⟩, ?_, ?_⟩
        · omega
        rw [realize_ruleBodyF hW hI (List.get_mem _ _) _ (fun b h => by cases h; exact List.get_mem _ _)
          c c' hh (fun b h => by cases h; exact hbr) z s s' hv.2 ho (fun b h => ho')]
        exact ⟨ν, hf, hg, fun b h => by cases h; exact hg'⟩
  | some p =>
    obtain ⟨k, n⟩ := p
    refine (or_iff_left ?_).trans ?_
    · rintro ⟨ri, bj, h, -⟩; exact h
    cases sk' with
    | none =>
      change _ ↔ ((n : ℤ) - K1 q = 0 ∧ gAtom c' (v ∘ s') = gAtom c (v ∘ s) ∧
        I.db.start + R' = I.db.start + R)
      constructor
      · rintro (⟨⟨rfl, h1, h2⟩, -, -⟩ | ⟨⟨rfl, h1, -⟩, ht, ha⟩ | ⟨⟨rfl, h1, h2⟩, -, -⟩)
        · omega
        · rw [realize_argsEqF hW hI _ _ _ ho ho'] at ha
          exact ⟨h1, ha.symm, by omega⟩
        · omega
      · rintro ⟨h1, hg, hℓ⟩
        obtain rfl := gAtom_c_eq hg
        rw [realize_argsEqF hW hI _ _ _ ho ho']
        exact Or.inr (Or.inl ⟨⟨rfl, h1, rfl⟩, by omega, hg.symm⟩)
    | some p' =>
      obtain ⟨k', n'⟩ := p'
      change _ ↔ (k' = k ∧ gAtom c' (v ∘ s') = gAtom c (v ∘ s) ∧
        ((0 < (n : ℤ) - K1 q ∧ (n' : ℤ) - K1 q = (n : ℤ) - K1 q - 1 ∧
            I.db.start + R' = I.db.start + R + 1) ∨
          ((n : ℤ) - K1 q < 0 ∧ (n' : ℤ) - K1 q = (n : ℤ) - K1 q + 1 ∧
            I.db.start + R' = I.db.start + R - 1) ∨
          ((n : ℤ) - K1 q = 0 ∧ (n' : ℤ) - K1 q = 0 ∧ (k = .aft ∨ k = .all) ∧
            I.db.start + R' = I.db.start + R + 1) ∨
          ((n : ℤ) - K1 q = 0 ∧ (n' : ℤ) - K1 q = 0 ∧ (k = .bef ∨ k = .all) ∧
            I.db.start + R' = I.db.start + R - 1)))
      constructor
      · rintro (⟨⟨rfl, rfl, h⟩, ht, ha⟩ | ⟨⟨rfl, rfl, h⟩, ht, ha⟩ | ⟨⟨rfl, rfl, h⟩, ht, ha⟩) <;>
          rw [realize_argsEqF hW hI _ _ _ ho ho'] at ha <;>
          refine ⟨rfl, ha.symm, ?_⟩ <;>
          rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
          first
            | omega
            | exact Or.inl ⟨h1, h2, by omega⟩
            | exact Or.inr (Or.inl ⟨h1, h2, by omega⟩)
            | exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, by omega⟩))
            | exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, by omega⟩))
      · rintro ⟨rfl, hg, h⟩
        obtain rfl := gAtom_c_eq hg
        rw [realize_argsEqF hW hI _ _ _ ho ho']
        rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
        · exact Or.inr (Or.inr ⟨⟨rfl, rfl, Or.inl ⟨h1, h2, rfl⟩⟩, by omega, hg.symm⟩)
        · exact Or.inl ⟨⟨rfl, rfl, Or.inr (Or.inl ⟨h1, h2, rfl⟩)⟩, by omega, hg.symm⟩
        · exact Or.inr (Or.inr ⟨⟨rfl, rfl, Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, rfl⟩))⟩, by omega,
            hg.symm⟩)
        · exact Or.inl ⟨⟨rfl, rfl, Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, rfl⟩))⟩, by omega, hg.symm⟩

theorem realize_accMF (μ : MM q) (s : Slot q → α) :
    (accMF μ s).Realize v ↔ ValidM I μ (v ∘ s) ∧ Acc q.1.prog I.db (dec I μ (v ∘ s)) := by
  classical
  simp only [accMF, Formula.realize_inf, Formula.realize_iSup, realize_ifF, realize_validMF hW hI]
  refine and_congr_right fun hv => ?_
  obtain ⟨sk, c, z⟩ := μ
  simp only at hv ⊢
  have ho : ∀ i, Rel1 (q := q) .obj (v (s (oSl c i))) := fun i => (hv.1 i).1
  cases sk with
  | some p =>
    simp [InitOK, Acc, dec, skSt]
  | none =>
    simp only [InitOK, true_and, Acc, dec, skSt, St.goal.injEq]
    constructor
    · rintro ⟨ri, ⟨hnoidb, hh⟩, hbody⟩
      rw [realize_ruleBodyF hW hI (List.get_mem _ _) none (by simp) c c hh (by simp) z s s hv.2 ho
        (by simp)] at hbody
      obtain ⟨ν, hf, hg, -⟩ := hbody
      exact ⟨_, List.get_mem _ _, ν, hnoidb, hf, hg⟩
    · rintro ⟨r, hr, ν, hnoidb, hf, hg⟩
      obtain ⟨ri, rfl⟩ := List.mem_iff_get.mp hr
      have hh : (q.1.prog.get ri).head.rel = idbR q c := (congrArg GroundAtom.rel hg).symm
      refine ⟨ri, ⟨hnoidb, hh⟩, ?_⟩
      rw [realize_ruleBodyF hW hI (List.get_mem _ _) none (by simp) c c hh (by simp) z s s hv.2 ho
        (by simp)]
      exact ⟨ν, hf, hg, by simp⟩

end Realize

end Proof
