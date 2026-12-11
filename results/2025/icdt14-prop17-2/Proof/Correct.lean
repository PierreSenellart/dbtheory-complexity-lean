import Proof.Interp

/-!
# Correctness of the reduction

* the interpreted structure is well formed (`Proof.wf`);
* it is a yes-instance exactly when the CNF formula is satisfiable (`Proof.holds_iff`),
  following the paper's argument: an `A₁`-cell on a clause point can only move to an
  adjacent literal point, which must then receive the `A₂`-cell of its variable, and
  the literal points receiving `A₂`-cells encode a satisfying assignment.
-/

open FirstOrder Language Structure DescriptiveComplexity Spec

namespace Proof

variable {A : Type} [Language.sat.Structure A] [LinearOrder A]

/-! ### Elementary facts -/

omit [Language.sat.Structure A] in
theorem isMin_unique {a b : A} (ha : IsMin a) (hb : IsMin b) : a = b :=
  le_antisymm (ha b) (hb a)

omit [Language.sat.Structure A] in
theorem exists_isMin [Finite A] [Nonempty A] : ∃ m : A, IsMin m :=
  Finite.exists_min id

theorem adjS_comm (t t' : Tg) (a b : A) : AdjS t t' a b ↔ AdjS t' t b a := by
  unfold AdjS
  exact Or.comm

/-! ### Numbers on the two bit positions -/

/-- The two bit positions, in increasing order. -/
def bitE (m : A) : Fin 2 → interp.Map A := ![mk .p0 m, mk .p1 m]

theorem binEnum {m : A} (hm : IsMin m) : BinEnum BRLe BRPos (bitE m) where
  injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [bitE]
  posn_iff q := by
    rw [pos_iff, eta q]
    simp only [mk_fst, mk_snd]
    constructor
    · intro h
      rcases q with ⟨t, w⟩
      cases t <;> simp only [PosS] at h
      · exact ⟨0, by simp [bitE, isMin_unique h hm]⟩
      · exact ⟨1, by simp [bitE, isMin_unique h hm]⟩
    · rintro ⟨p, hp⟩
      fin_cases p <;> simp_all [bitE, PosS]
  le_iff p p' := by
    rw [le_iff]
    fin_cases p <;> fin_cases p' <;> simp [bitE, LeS, PosS, rk, hm]

open Classical in
theorem binNum_two {m : A} (hm : IsMin m) (b : interp.Map A → Prop) :
    binNum BRLe BRPos b = (if b (mk .p0 m) then 1 else 0) + (if b (mk .p1 m) then 2 else 0) := by
  rw [(binEnum hm).binNum_eq_sum, Fin.sum_univ_two]
  simp [bitE]

/-! ### Distances -/

open Classical in
/-- The distance of the instance: `0` on the diagonal, `1` on edges, `2` elsewhere. -/
noncomputable def DN (x y : interp.Map A) : ℕ :=
  if x = y then 0 else if AdjS x.1 y.1 (x.2 0) (y.2 0) then 1 else 2

omit [Language.sat.Structure A] [LinearOrder A] in
theorem eqS_iff (x y : interp.Map A) : EqS x.1 y.1 (x.2 0) (y.2 0) ↔ x = y :=
  (ext_iff' x y).symm

theorem DN_eq_zero (x y : interp.Map A) : DN x y = 0 ↔ x = y := by
  unfold DN
  split_ifs <;> simp_all

theorem DN_le_one (x y : interp.Map A) :
    DN x y ≤ 1 ↔ x = y ∨ AdjS x.1 y.1 (x.2 0) (y.2 0) := by
  unfold DN
  split_ifs <;> simp_all

theorem DN_comm (x y : interp.Map A) : DN x y = DN y x := by
  unfold DN
  have h := adjS_comm x.1 y.1 (x.2 0) (y.2 0)
  by_cases h1 : x = y
  · subst h1
    simp
  · have h1' : ¬ y = x := fun h' => h1 h'.symm
    by_cases h2 : AdjS x.1 y.1 (x.2 0) (y.2 0)
    · simp [h1, h1', h2, h.mp h2]
    · have h3 : ¬ AdjS y.1 x.1 (y.2 0) (x.2 0) := fun h' => h2 (h.mpr h')
      simp [h1, h1', h2, h3]

theorem DN_le_two (x y : interp.Map A) : DN x y ≤ 2 := by
  unfold DN
  split_ifs <;> simp

theorem DN_tri (x y z : interp.Map A) : DN x z ≤ DN x y + DN y z := by
  by_cases hxz : x = z
  · subst hxz
    simp [(DN_eq_zero x x).mpr rfl]
  by_cases hxy : x = y
  · subst hxy
    simp [(DN_eq_zero x x).mpr rfl]
  by_cases hyz : y = z
  · subst hyz
    simp [(DN_eq_zero y y).mpr rfl]
  have h1 : DN x y ≠ 0 := fun h => hxy ((DN_eq_zero _ _).mp h)
  have h2 : DN y z ≠ 0 := fun h => hyz ((DN_eq_zero _ _).mp h)
  have h3 := DN_le_two x z
  omega

theorem ratOf_false (a b : ℕ) : ratOf False a b = (a : ℚ) / b := by
  simp [ratOf]

theorem distOf_eq {m : A} (hm : IsMin m) (x y : interp.Map A) (hx : PtS x.1 (x.2 0))
    (hy : PtS y.1 (y.2 0)) : distOf (interp.Map A) x y = (DN x y : ℚ) := by
  have hneg : BRNeg x y = False := propext (neg_iff x y)
  have hden : binNum BRLe BRPos (BRDen x y) = 1 := by
    rw [binNum_two hm]
    simp [den_iff, DenS, B0S, hx, hy, hm]
  have hnum : binNum BRLe BRPos (BRNum x y) = DN x y := by
    rw [binNum_two hm, num_iff, num_iff]
    unfold DN
    split_ifs <;> simp_all [NumS, B0S, B1S, EqS] <;>
      exact ‹¬x = y› ((ext_iff' x y).mpr ‹_›)
  unfold distOf
  rw [hneg, hden, hnum, ratOf_false]
  simp

theorem tauOf_eq {m : A} (hm : IsMin m) : tauOf (interp.Map A) = 1 := by
  have hneg : BRTauNeg (interp.Map A) = False := propext tauNeg_iff
  have h1 : binNum BRLe BRPos (BRTauNum (A := interp.Map A)) = 1 := by
    rw [binNum_two hm]
    simp [tauNum_iff, B0S, hm]
  have h2 : binNum BRLe BRPos (BRTauDen (A := interp.Map A)) = 1 := by
    rw [binNum_two hm]
    simp [tauDen_iff, B0S, hm]
  unfold tauOf
  rw [hneg, h1, h2, ratOf_false]
  simp

/-! ### Well-formedness -/

omit [Language.sat.Structure A] in
theorem posS_iff (t : Tg) (a : A) : PosS t a ↔ (t = .p0 ∨ t = .p1) ∧ IsMin a := by
  cases t <;> simp [PosS]

theorem wf [Finite A] [Nonempty A] : WF (interp.Map A) := by
  obtain ⟨m, hm⟩ := exists_isMin (A := A)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [idx_iff, pos_iff, cell1_iff, cell2_iff, IdxS]
    tauto
  · intro x
    simp only [idx_iff, pos_iff, cell1_iff, cell2_iff, IdxS]
    rcases x with ⟨t, w⟩
    cases t <;> simp [PosS, Cell1S, Cell2S]
  · intro x y h
    rw [le_iff] at h
    exact ⟨(pos_iff x).mpr h.1, (pos_iff y).mpr h.2.1⟩
  · intro x h
    rw [pos_iff] at h
    rw [le_iff]
    exact ⟨h, h, le_rfl⟩
  · intro x y z h1 h2
    rw [le_iff] at h1 h2 ⊢
    exact ⟨h1.1, h2.2.1, h1.2.2.trans h2.2.2⟩
  · intro x y h1 h2
    rw [le_iff] at h1 h2
    rw [ext_iff']
    obtain ⟨hx, hy, h12⟩ := h1
    have h21 := h2.2.2
    rw [posS_iff] at hx hy
    refine ⟨?_, isMin_unique hx.2 hy.2⟩
    rcases hx.1 with h | h <;> rcases hy.1 with h' | h' <;> simp_all [rk]
  · intro x y hx hy
    rw [pos_iff] at hx hy
    rw [le_iff, le_iff]
    rcases le_total (rk x.1) (rk y.1) with h | h
    · exact Or.inl ⟨hx, hy, h⟩
    · exact Or.inr ⟨hy, hx, h⟩
  · intro x h
    rw [point_iff] at h
    rw [idx_iff]
    rcases x with ⟨t, w⟩
    cases t <;> simp_all [PtS, IdxS, PosS, Cell1S, Cell2S]
  · intro x h
    rw [row_iff] at h
    rw [idx_iff]
    rcases x with ⟨t, w⟩
    cases t <;> simp_all [PtS, IdxS, PosS, Cell1S, Cell2S]
  · intro x y h
    rw [entry_iff] at h
    rw [row_iff, idx_iff]
    refine ⟨h.1, ?_⟩
    have := h.2
    rcases y with ⟨t, w⟩
    cases t <;> simp_all [PtS, IdxS, PosS, Cell1S, Cell2S]
  · intro x y h
    exact absurd h (by rw [neg_iff]; exact id)
  · intro x y p h
    rw [num_iff] at h
    rw [entry_iff, pos_iff]
    refine ⟨⟨h.1, h.2.1⟩, ?_⟩
    rcases h.2.2 with ⟨-, -, hb⟩ | ⟨-, -, hb⟩ <;> rw [posS_iff] <;> simp [B0S, B1S] at hb <;>
      simp [hb]
  · intro x y p h
    rw [den_iff] at h
    rw [entry_iff, pos_iff]
    refine ⟨⟨h.1, h.2.1⟩, ?_⟩
    have hb := h.2.2
    rw [posS_iff]
    simp [B0S] at hb
    simp [hb]
  · intro x y h
    rw [entry_iff] at h
    refine ⟨mk .p0 m, ?_⟩
    rw [den_iff]
    exact ⟨h.1, h.2, rfl, hm⟩
  · intro p h
    rw [tauNum_iff] at h
    rw [pos_iff, posS_iff]
    exact ⟨Or.inl h.1, h.2⟩
  · intro p h
    rw [tauDen_iff] at h
    rw [pos_iff, posS_iff]
    exact ⟨Or.inl h.1, h.2⟩
  · exact ⟨mk .p0 m, (tauDen_iff _).mpr ⟨rfl, hm⟩⟩
  · intro c x h
    rw [val_iff] at h
    rw [cell1_iff, cell2_iff, idx_iff]
    rcases c with ⟨t, w⟩
    rcases x with ⟨t', w'⟩
    cases t <;> cases t' <;> simp_all [ValS, IdxS, PosS, Cell1S, Cell2S]
    exact h.2 ▸ h.1
  · intro c h
    rw [cell1_iff, cell2_iff] at h
    rcases c with ⟨t, w⟩
    cases t <;> simp only [Cell1S, Cell2S, false_or, or_false] at h
    · exact ⟨mk .cl (w 0), (val_iff _ _).mpr (by simp [ValS, h])⟩
    · exact ⟨mk .vr (w 0), (val_iff _ _).mpr (by simp [ValS])⟩
    · exact ⟨mk .dA (w 0), (val_iff _ _).mpr (by simp [ValS, h])⟩
    · exact ⟨mk .dB (w 0), (val_iff _ _).mpr (by simp [ValS, h])⟩
  · intro c x y hx hy
    rw [val_iff] at hx hy
    rw [ext_iff']
    rcases c with ⟨t, w⟩
    rcases x with ⟨t', w'⟩
    rcases y with ⟨t'', w''⟩
    cases t <;> cases t' <;> simp only [ValS] at hx <;> cases t'' <;> simp only [ValS] at hy <;>
      first
      | exact ⟨rfl, isMin_unique hx.2 hy.2⟩
      | exact ⟨rfl, hx.symm.trans hy⟩
      | exact ⟨rfl, hx.2.symm.trans hy.2⟩

/-! ### The semantics -/

open Classical in
/-- The repair built from an assignment `ν`, where `lit c` is a literal of the clause `c`
made true by `ν`: the `A₁`-cell of `c` moves to that literal point, the `A₂`-cell of each
variable to the literal point of its truth value, and the dummy `A₁`-cell onto the dummy
`A₂`-cell. -/
noncomputable def rep (ν : A → Prop) (lit : A → A) : Tg → A → interp.Map A
  | .c1, a => if PIn a (lit a) ∧ ν (lit a) then mk .lt (lit a) else mk .lf (lit a)
  | .c2, a => if ν a then mk .lt a else mk .lf a
  | .e1, a => mk .dB a
  | .e2, a => mk .dB a
  | t, a => mk t a

/-- The tag of the value of a cell of tag `t`. -/
def tgt : Tg → Tg
  | .c1 => .cl
  | .c2 => .vr
  | .e1 => .dA
  | .e2 => .dB
  | t => t

theorem valS_fst (t t' : Tg) (a b : A) (h : ValS t t' a b) : t' = tgt t := by
  cases t <;> cases t' <;> simp only [ValS] at h <;> rfl

theorem valS_pt (t t' : Tg) (a b : A) (h : ValS t t' a b) : PtS t' b := by
  cases t <;> cases t' <;> simp only [ValS] at h <;> simp only [PtS] <;>
    first | exact h.2 | exact h.2 ▸ h.1

theorem holds_iff [Finite A] [Nonempty A] :
    (view (interp.Map A)).Holds ↔ Satisfiable A := by
  obtain ⟨m, hm⟩ := exists_isMin (A := A)
  have hdist : ∀ x y : interp.Map A, PtS x.1 (x.2 0) → PtS y.1 (y.2 0) →
      (view (interp.Map A)).dist x y = (DN x y : ℚ) := fun x y hx hy => distOf_eq hm x y hx hy
  have htau : (view (interp.Map A)).tau = 1 := tauOf_eq hm
  have hnear : ∀ x y : interp.Map A, PtS x.1 (x.2 0) → PtS y.1 (y.2 0) →
      ((view (interp.Map A)).dist x y ≤ (view (interp.Map A)).tau ↔
        x = y ∨ AdjS x.1 y.1 (x.2 0) (y.2 0)) := by
    intro x y hx hy
    rw [hdist x y hx hy, htau, ← DN_le_one]
    exact_mod_cast Iff.rfl
  constructor
  · rintro ⟨-, -, -, -, -, E, hE1, hE2⟩
    refine ⟨fun b => E (mk .c2 b) = mk .lt b, fun c hc => ?_⟩
    have hc' : IsCl c := hc
    obtain ⟨hEpt, hEd⟩ := hE1 (mk .c1 c) (Or.inl ((cell1_iff _).mpr hc'))
    have h1 := (hnear (mk .cl c) (E (mk .c1 c)) (show PtS Tg.cl c from hc')
      ((point_iff _).mp hEpt)).mp
      (hEd _ ((val_iff (mk .c1 c) (mk .cl c)).mpr (show ValS Tg.c1 Tg.cl c c from ⟨hc', rfl⟩)))
    obtain ⟨c'', hc2, hEc⟩ := hE2 _ hEpt ⟨mk .c1 c, (cell1_iff _).mpr hc', rfl⟩
    obtain ⟨t, b, hy⟩ : ∃ t b, E (mk .c1 c) = mk t b := ⟨_, _, eta _⟩
    rw [hy] at h1 hEc
    simp only [mk_fst, mk_snd] at h1
    obtain ⟨t'', a'', rfl⟩ : ∃ t'' a'', c'' = mk t'' a'' := ⟨_, _, eta _⟩
    have hc2' := (cell2_iff _).mp hc2
    simp only [mk_fst, mk_snd] at hc2'
    cases t'' <;> simp only [Cell2S] at hc2'
    · -- an `A₂`-cell of a variable
      obtain ⟨hpt2, hd2⟩ := hE1 (mk .c2 a'') (Or.inr ((cell2_iff _).mpr trivial))
      have h2 := (hnear (mk .vr a'') (E (mk .c2 a'')) (show PtS Tg.vr a'' from trivial)
        ((point_iff _).mp hpt2)).mp
        (hd2 _ ((val_iff (mk .c2 a'') (mk .vr a'')).mpr (show ValS Tg.c2 Tg.vr a'' a'' from rfl)))
      rw [hEc] at h2
      simp only [mk_fst, mk_snd] at h2
      cases t <;> simp [AdjS, Adj1] at h1 h2
      · subst h2
        exact ⟨a'', Or.inl ⟨h1.2, hEc⟩⟩
      · subst h2
        refine ⟨a'', Or.inr ⟨h1.2, fun h => ?_⟩⟩
        have h' : E (mk Tg.c2 a'') = mk Tg.lt a'' := h
        rw [hEc] at h'
        simp at h'
    · -- the dummy `A₂`-cell
      obtain ⟨hpt2, hd2⟩ := hE1 (mk .e2 a'') (Or.inr ((cell2_iff _).mpr hc2'))
      have h2 := (hnear (mk .dB a'') (E (mk .e2 a'')) (show PtS Tg.dB a'' from hc2')
        ((point_iff _).mp hpt2)).mp
        (hd2 _ ((val_iff (mk .e2 a'') (mk .dB a'')).mpr
          (show ValS Tg.e2 Tg.dB a'' a'' from ⟨hc2', hc2'⟩)))
      rw [hEc] at h2
      simp only [mk_fst, mk_snd] at h2
      cases t <;> simp [AdjS, Adj1] at h1 h2
  · rintro ⟨ν, hν⟩
    choose! lit hlit using hν
    have hlit' : ∀ c, IsCl c → (PIn c (lit c) ∧ ν (lit c)) ∨ (NIn c (lit c) ∧ ¬ ν (lit c)) :=
      hlit
    refine ⟨⟨fun x => (row_iff x).trans (point_iff x).symm,
      fun x y => (entry_iff x y).trans (and_congr (point_iff x).symm (point_iff y).symm)⟩,
      ?_, ?_, ?_, ?_, fun x => rep ν lit x.1 (x.2 0), ?_, ?_⟩
    · -- the metric
      intro x hx y hy
      have hx' := (point_iff x).mp hx
      have hy' := (point_iff y).mp hy
      rw [hdist x y hx' hy', hdist y x hy' hx']
      refine ⟨by positivity, by exact_mod_cast DN_eq_zero x y, by rw [DN_comm], fun z hz => ?_⟩
      have hz' := (point_iff z).mp hz
      rw [hdist x z hx' hz', hdist y z hy' hz']
      exact_mod_cast DN_tri x y z
    · rw [htau]
      norm_num
    · -- the database is over the points
      intro c x _ hv
      exact (point_iff x).mpr (valS_pt _ _ _ _ ((val_iff c x).mp hv))
    · -- the database is inconsistent: the dummy `A₁`-cell
      intro h
      obtain ⟨c, hc, hv⟩ := h (mk .dA m) ((point_iff _).mpr hm)
        ⟨mk .e1 m, (cell1_iff _).mpr hm, (val_iff _ _).mpr ⟨hm, hm⟩⟩
      obtain ⟨t, a, rfl⟩ : ∃ t a, c = mk t a := ⟨_, _, eta _⟩
      have hc' := (cell2_iff _).mp hc
      have hv' := (val_iff _ _).mp hv
      simp only [mk_fst, mk_snd] at hc' hv'
      cases t <;> simp [Cell2S, ValS] at hc' hv'
    · -- every cell moves to a point within distance `τ`
      intro c hc
      obtain ⟨t, a, rfl⟩ : ∃ t a, c = mk t a := ⟨_, _, eta _⟩
      have hc' : Cell1S t a ∨ Cell2S t a := by
        rcases hc with h | h
        · exact Or.inl ((cell1_iff _).mp h)
        · exact Or.inr ((cell2_iff _).mp h)
      -- the target point and the source value
      suffices H : PtS (rep ν lit t a).1 ((rep ν lit t a).2 0) ∧
          ∀ x : interp.Map A, ValS t x.1 a (x.2 0) →
            x = rep ν lit t a ∨ AdjS x.1 (rep ν lit t a).1 (x.2 0) ((rep ν lit t a).2 0) by
        refine ⟨(point_iff _).mpr H.1, fun x hv => ?_⟩
        have hv' := (val_iff _ _).mp hv
        exact (hnear _ _ (valS_pt _ _ _ _ hv') H.1).mpr (H.2 x hv')
      have hval : ∀ x : interp.Map A, ValS t x.1 a (x.2 0) → ∀ t' b, t' = tgt t →
          (∀ b', ValS t t' a b' → b' = b) → x = mk t' b := by
        intro x hx t' b ht huniq
        have h1 : x.1 = t' := (valS_fst _ _ _ _ hx).trans ht.symm
        refine (ext_iff' _ _).mpr ⟨h1, huniq _ ?_⟩
        rw [← h1]
        exact hx
      cases t <;> simp only [Cell1S, Cell2S, false_or, or_false] at hc'
      · -- the `A₁`-cell of a clause
        have hv0 : ValS Tg.c1 Tg.cl a a := ⟨hc', rfl⟩
        have hu : ∀ b', ValS Tg.c1 Tg.cl a b' → b' = a := fun b' h => h.2.symm
        rcases hlit' a hc' with hl | hl
        · have hr : rep ν lit Tg.c1 a = mk .lt (lit a) := by simp [rep, hl]
          rw [hr]
          refine ⟨trivial, fun x hx => Or.inr ?_⟩
          rw [hval x hx _ _ rfl hu]
          exact Or.inl ⟨hc', hl.1⟩
        · by_cases hp : PIn a (lit a) ∧ ν (lit a)
          · exact absurd hp.2 hl.2
          · have hr : rep ν lit Tg.c1 a = mk .lf (lit a) := by simp [rep, hp]
            rw [hr]
            refine ⟨trivial, fun x hx => Or.inr ?_⟩
            rw [hval x hx _ _ rfl hu]
            exact Or.inl ⟨hc', hl.1⟩
      · -- the `A₂`-cell of a variable
        have hv0 : ValS Tg.c2 Tg.vr a a := rfl
        have hu : ∀ b', ValS Tg.c2 Tg.vr a b' → b' = a := fun b' h => h.symm
        by_cases hn : ν a
        · have hr : rep ν lit Tg.c2 a = mk .lt a := by simp [rep, hn]
          rw [hr]
          refine ⟨trivial, fun x hx => Or.inr ?_⟩
          rw [hval x hx _ _ rfl hu]
          exact Or.inl rfl
        · have hr : rep ν lit Tg.c2 a = mk .lf a := by simp [rep, hn]
          rw [hr]
          refine ⟨trivial, fun x hx => Or.inr ?_⟩
          rw [hval x hx _ _ rfl hu]
          exact Or.inl rfl
      · -- the dummy `A₁`-cell
        have hv0 : ValS Tg.e1 Tg.dA a a := ⟨hc', hc'⟩
        have hu : ∀ b', ValS Tg.e1 Tg.dA a b' → b' = a := fun b' h => isMin_unique h.2 hc'
        have hr : rep ν lit Tg.e1 a = mk .dB a := rfl
        rw [hr]
        refine ⟨hc', fun x hx => Or.inr ?_⟩
        rw [hval x hx _ _ rfl hu]
        exact Or.inl ⟨hc', hc'⟩
      · -- the dummy `A₂`-cell
        have hv0 : ValS Tg.e2 Tg.dB a a := ⟨hc', hc'⟩
        have hu : ∀ b', ValS Tg.e2 Tg.dB a b' → b' = a := fun b' h => isMin_unique h.2 hc'
        have hr : rep ν lit Tg.e2 a = mk .dB a := rfl
        rw [hr]
        refine ⟨hc', fun x hx => Or.inl ?_⟩
        rw [hval x hx _ _ rfl hu]
        rfl
    · -- the repaired database satisfies the constraint
      rintro v - ⟨c, hc, rfl⟩
      obtain ⟨t, a, rfl⟩ : ∃ t a, c = mk t a := ⟨_, _, eta _⟩
      have hc' := (cell1_iff _).mp hc
      simp only [mk_fst, mk_snd] at hc' ⊢
      cases t <;> simp only [Cell1S] at hc'
      · rcases hlit' a hc' with hl | hl
        · refine ⟨mk .c2 (lit a), (cell2_iff _).mpr trivial, ?_⟩
          simp [rep, hl]
        · have hp : ¬ (PIn a (lit a) ∧ ν (lit a)) := fun hp => hl.2 hp.2
          refine ⟨mk .c2 (lit a), (cell2_iff _).mpr trivial, ?_⟩
          simp [rep, hl]
      · exact ⟨mk .e2 a, (cell2_iff _).mpr hc', rfl⟩

/-! ### The reduction -/

/-- **SAT ordered-FO-reduces to the existence of a `(δ ≤ τ)`-repair** under
`Γ_{A₁ ⊑ A₂}`, on well-formed instances. -/
noncomputable def satReduction : SAT ≤ᶠᵒ[≤] (Spec.wellFormed ⊓ Spec.problem) where
  Tag := Tg
  dim := 1
  toInterpretation := interp
  correct A _ _ _ _ := by
    refine (holds_iff (A := A)).symm.trans ⟨fun h => ⟨(wellFormed_iff _).mpr wf, h⟩, ?_⟩
    exact fun h => h.2

end Proof
