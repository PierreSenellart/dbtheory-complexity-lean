import Proof.KeyB

/-!
# A true `∀∃`-formula gives `δ₁ ⊆ γ₂`
-/

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

namespace PQ

open PF PF.Gadget

variable {A : Type} [(Language.qbf 2).Structure A] [LinearOrder A] [Finite A] [Nonempty A]

theorem V_self (x : G.M A) : V (tag x) (co x 0) (co x 1) (co x 2) := by
  unfold V
  have hc : selW id (tar (tag x)) ![co x 0, co x 1, co x 2] = co x :=
    canon_eq (canon_selW _ _ _) (canon_tar x)
      (fun i hi => by rw [selW_lt i hi]; fin_cases i <;> rfl)
  rw [hc]; exact dom_of x

/-- Validity of concrete elements. -/
macro "simp_V" : tactic =>
  `(tactic| (rw [V_iff]; simp [DomParts, tar, aar, lar, aDom, lDom, G, selW_id_apply, canon_selW,
    and_assoc]))

/-- Validity of concrete elements, in a hypothesis. -/
macro "simp_V_at " h:ident : tactic =>
  `(tactic| (rw [V_iff] at $h:ident; simp [DomParts, tar, aar, lar, aDom, lDom, G, selW_id_apply,
    canon_selW, and_assoc] at $h:ident))

theorem V_Cc {c : A} : V (.var .c : Tag VK AK LK) c c c ↔ QCl c := by simp_V
theorem V_Yy {x : A} : V (.var .y : Tag VK AK LK) x x x := by simp_V
theorem V_N0 : V (.var .n0 : Tag VK AK LK) (m0 A) (m0 A) (m0 A) := by simp_V
theorem V_N1 : V (.var .n1 : Tag VK AK LK) (m0 A) (m0 A) (m0 A) := by simp_V
theorem V_Gg {x : A} : V (.var .g : Tag VK AK LK) x x x ↔ QBlk 0 x := by simp_V
theorem V_Rp {c x : A} : V (.var .rp : Tag VK AK LK) c x x ↔ QCl c ∧ QPos c x ∧ QBlk 0 x := by
  simp_V
theorem V_Rn {c x : A} : V (.var .rn : Tag VK AK LK) c x x ↔ QCl c ∧ QNeg c x ∧ QBlk 0 x := by
  simp_V

theorem N0_ne_N1 : Nn0 A ≠ Nn1 A := by
  intro h
  have := (E_inj V_N0 V_N1 h).1
  simp at this

theorem tag_Cc {c : A} (h : QCl c) : tag (Cc c) = .var .c := tag_E (V_Cc.mpr h)
theorem co_Cc {c : A} (h : QCl c) : co (Cc c) 0 = c := co_E (V_Cc.mpr h) 0 (by simp [tar, G])
theorem tag_Yy {x : A} : tag (Yy x) = .var .y := tag_E V_Yy
theorem co_Yy {x : A} : co (Yy x) 0 = x := co_E V_Yy 0 (by simp [tar, G])
theorem tag_Rp {c x : A} (h : QCl c ∧ QPos c x ∧ QBlk 0 x) : tag (Rp c x) = .var .rp :=
  tag_E (V_Rp.mpr h)
theorem co_Rp {c x : A} (h : QCl c ∧ QPos c x ∧ QBlk 0 x) (i : Fin 3) (hi : i.val < 2) :
    co (Rp c x) i = ![c, x, x] i := co_E (V_Rp.mpr h) i (by simpa [tar, G] using hi)
theorem tag_Rn {c x : A} (h : QCl c ∧ QNeg c x ∧ QBlk 0 x) : tag (Rn c x) = .var .rn :=
  tag_E (V_Rn.mpr h)
theorem co_Rn {c x : A} (h : QCl c ∧ QNeg c x ∧ QBlk 0 x) (i : Fin 3) (hi : i.val < 2) :
    co (Rn c x) i = ![c, x, x] i := co_E (V_Rn.mpr h) i (by simpa [tar, G] using hi)

/-- The atom elements and their validity. -/
theorem at_self {T : G.M A} {k : AK} (h : tag T = .atom (.inl k)) :
    T = At k (co T 0) (co T 1) (co T 2) ∧ V (.atom (.inl k)) (co T 0) (co T 1) (co T 2) := by
  have h1 := eq_E_self T
  have h2 := V_self T
  rw [h] at h1 h2
  exact ⟨h1, h2⟩

theorem isD1A_At {k : AK} {a b d : A} (h : V (.atom (.inl k)) a b d) (hk : G.d1 (G.src k).1 = true) :
    IsD1A (At k a b d) := ⟨.inl k, tag_E h, hk⟩

/-- Closing one case: a `δ₁` atom `T'` matching the `γ₂` atom `T`. -/
theorem close {χ H : G.M A → G.M A} {T T' S U S' U' L : G.M A} {L' : G.M A → Prop}
    (hT : Facts T S U (· = L)) (hT' : Facts T' S' U' L') (hd : IsD1A T') (hc : χ T' = L)
    (hS : S' = H S) (hU : U' = H U) :
    ∃ T', IsD1A T' ∧ srcOf T' = H (srcOf T) ∧ tgtOf T' = H (tgtOf T) ∧ LetE T (χ T') :=
  ⟨T', hd, by rw [hT'.1, hT.1, hS], by rw [hT'.2.1, hT.2.1, hU], (hT.2.2 _).mpr hc⟩

/-- The reason why the selected literal of a clause is true. -/
def Good (ν₀ ν₁ : A → Prop) (c x : A) : Mode → Prop
  | .pu => QPos c x ∧ QBlk 0 x ∧ ν₀ x
  | .pe => QPos c x ∧ QBlk 1 x ∧ ν₁ x
  | .ng => QNeg c x ∧ ¬val ν₀ ν₁ x

theorem good_sdom {ν₀ ν₁ : A → Prop} {c x : A} {m : Mode} (hc : QCl c) (h : Good ν₀ ν₁ c x m) :
    V (.atom (.inl (.sel m)) : Tag VK AK LK) c x x := by
  cases m <;> simp_V <;> simp_all [Good]

theorem toContained (hq : QBFPi 2 A) : ContainedE G A := by
  classical
  rw [qbfPi2_iff] at hq
  intro χ hχ
  let ν₀ : A → Prop := fun x => χ (At .choice x x x) = Lt .t x
  obtain ⟨ν₁, hsat⟩ := hq ν₀
  have hsel : ∀ c, ∃ p : A × Mode, QCl c → Good ν₀ ν₁ c p.1 p.2 := by
    intro c
    by_cases hc : QCl c
    · obtain ⟨x, hx⟩ := hsat c hc
      rcases hx with ⟨hp, hv⟩ | ⟨hn, hv⟩
      · rcases hv with ⟨hb, hν⟩ | ⟨hb, hν⟩
        · exact ⟨(x, .pu), fun _ => ⟨hp, hb, hν⟩⟩
        · exact ⟨(x, .pe), fun _ => ⟨hp, hb, hν⟩⟩
      · exact ⟨(x, .ng), fun _ => ⟨hn, hv⟩⟩
    · exact ⟨(c, .pu), fun h => absurd h hc⟩
  choose p hp using hsel
  let H : G.M A → G.M A := fun y =>
    match tag y with
    | .var .c => Ss (p (co y 0)).2 (co y 0) (p (co y 0)).1
    | .var .y => if ν₁ (co y 0) then Nn1 A else Nn0 A
    | .var .rp => if (p (co y 0)).2 = .pu ∧ (p (co y 0)).1 = co y 1 then Gg (co y 1) else Nn0 A
    | .var .rn => if (p (co y 0)).2 = .ng ∧ (p (co y 0)).1 = co y 1 then Gg (co y 1) else Nn0 A
    | _ => y
  have H_Cc : ∀ c, QCl c → H (Cc c) = Ss (p c).2 c (p c).1 := by
    intro c hc
    simp only [H, tag_Cc hc, co_Cc hc]
  have H_Yy : ∀ x, H (Yy x) = if ν₁ x then Nn1 A else Nn0 A := by
    intro x
    simp only [H, tag_Yy, co_Yy]
  have H_Rp : ∀ c z, QCl c ∧ QPos c z ∧ QBlk 0 z →
      H (Rp c z) = if (p c).2 = .pu ∧ (p c).1 = z then Gg z else Nn0 A := by
    intro c z h
    have h0 := co_Rp h 0 (by decide)
    have h1 := co_Rp h 1 (by decide)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    simp only [H, tag_Rp h, h0, h1]
  have H_Rn : ∀ c z, QCl c ∧ QNeg c z ∧ QBlk 0 z →
      H (Rn c z) = if (p c).2 = .ng ∧ (p c).1 = z then Gg z else Nn0 A := by
    intro c z h
    have h0 := co_Rn h 0 (by decide)
    have h1 := co_Rn h 1 (by decide)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    simp only [H, tag_Rn h, h0, h1]
  -- the choice on single-letter atoms
  have chi1 : ∀ {T' S U L : G.M A}, IsD1A T' → Facts T' S U (· = L) → χ T' = L :=
    fun hd hf => (hf.2.2 _).mp (hχ _ hd)
  -- the choice on choice atoms
  have chiC : ∀ x, QBlk 0 x → (χ (At .choice x x x) = Lt .t x ↔ ν₀ x) ∧
      (¬ν₀ x → χ (At .choice x x x) = Lt .f x) := by
    intro x hx
    have hV : V (.atom (.inl .choice) : Tag VK AK LK) x x x := by simp_V; exact hx
    refine ⟨Iff.rfl, fun hn => ?_⟩
    rcases ((facts_choice hV).2.2 _).mp (hχ _ (isD1A_At hV rfl)) with h | h
    · exact absurd h hn
    · exact h
  refine ⟨H, fun T hT hnd => ?_⟩
  obtain ⟨a, ha⟩ := hT
  rcases a with k | v
  swap
  · exact absurd ⟨_, ha, rfl⟩ hnd
  cases k
  all_goals try (exact absurd ⟨_, ha, rfl⟩ hnd)
  all_goals obtain ⟨hTe, hV⟩ := at_self ha
  all_goals rw [hTe]
  all_goals generalize co T 0 = c at hV ⊢
  all_goals generalize co T 1 = z at hV ⊢
  all_goals generalize co T 2 = d at hV ⊢
  · -- csel
    have hc : QCl c := by simp_V_at hV; exact hV
    have hV' := good_sdom (A := A) hc (hp c hc)
    exact close (facts_csel hV) (facts_sel hV') (isD1A_At hV' rfl) (chi1 (isD1A_At hV' rfl)
      (facts_sel hV')) (H_Cc c hc).symm (H_Cc c hc).symm
  · -- cev
    have hc : QCl c ∧ (QPos c z ∨ QNeg c z) ∧ QBlk 1 z := by simp_V_at hV; exact hV
    have hg := hp c hc.1
    have e1 := H_Cc c hc.1
    have e2 := H_Yy z
    generalize (p c).1 = x at hg e1
    generalize (p c).2 = m at hg e1
    by_cases hz : ν₁ z
    · have hV' : V (.atom (.inl (.ev1 m)) : Tag VK AK LK) c x z := by
        clear * - hc hg hz
        simp_V
        cases m <;> simp only [Good, val] at hg <;> simp_all <;>
          (try (intro hxz; subst hxz)) <;> tauto
      exact close (facts_cev hV) (facts_ev1 hV') (isD1A_At hV' rfl)
        (chi1 (isD1A_At hV' rfl) (facts_ev1 hV')) e1.symm (by rw [e2, if_pos hz])
    · have hV' : V (.atom (.inl (.ev0 m)) : Tag VK AK LK) c x z := by
        clear * - hc hg hz
        simp_V
        cases m <;> simp only [Good, val] at hg <;> simp_all <;>
          (try (intro hxz; subst hxz)) <;> tauto
      exact close (facts_cev hV) (facts_ev0 hV') (isD1A_At hV' rfl)
        (chi1 (isD1A_At hV' rfl) (facts_ev0 hV')) e1.symm (by rw [e2, if_neg hz])
  · -- clp
    have hc : QCl c ∧ QPos c z ∧ QBlk 0 z := by simp_V_at hV; exact hV
    have hg := hp c hc.1
    have e1 := H_Cc c hc.1
    have e2 := H_Rp c z hc
    generalize (p c).1 = x at hg e1 e2
    generalize (p c).2 = m at hg e1 e2
    by_cases hmz : m = .pu ∧ x = z
    · obtain ⟨rfl, rfl⟩ := hmz
      have hV' : V (.atom (.inl .lpg) : Tag VK AK LK) c x x := by
        clear * - hc hg
        simp_V; simp only [Good] at hg; simp_all
      exact close (facts_clp hV) (facts_lpg hV') (isD1A_At hV' rfl)
        (chi1 (isD1A_At hV' rfl) (facts_lpg hV')) e1.symm (by rw [e2, if_pos ⟨rfl, rfl⟩])
    · have hV' : V (.atom (.inl (.lp m)) : Tag VK AK LK) c x z := by
        clear * - hc hg hmz
        simp_V
        cases m <;> simp only [Good, val] at hg <;> simp_all <;>
          (try (intro hxz; subst hxz)) <;> tauto
      exact close (facts_clp hV) (facts_lp hV') (isD1A_At hV' rfl)
        (chi1 (isD1A_At hV' rfl) (facts_lp hV')) e1.symm (by rw [e2, if_neg hmz])
  · -- rpt
    have hc : QCl c ∧ QPos c z ∧ QBlk 0 z := by simp_V_at hV; exact hV
    have hg := hp c hc.1
    have e2 := H_Rp c z hc
    generalize (p c).1 = x at hg e2
    generalize (p c).2 = m at hg e2
    by_cases hmz : m = .pu ∧ x = z
    · obtain ⟨rfl, rfl⟩ := hmz
      have hV' : V (.atom (.inl .choice) : Tag VK AK LK) x x x := by simp_V; exact hc.2.2
      have hχx : χ (At .choice x x x) = Lt .t c := by
        simp only [Good] at hg
        exact hg.2.2.trans (Lt_t x c)
      exact close (facts_rpt hV) (facts_choice hV') (isD1A_At hV' rfl) hχx
        (by rw [e2, if_pos ⟨rfl, rfl⟩]) (by rw [e2, if_pos ⟨rfl, rfl⟩])
    · have hV' : V (.atom (.inl .n0t) : Tag VK AK LK) c c c := by simp_V
      exact close (facts_rpt hV) (facts_n0t hV') (isD1A_At hV' rfl)
        (chi1 (isD1A_At hV' rfl) (facts_n0t hV')) (by rw [e2, if_neg hmz])
        (by rw [e2, if_neg hmz])
  · -- cln
    have hc : QCl c ∧ QNeg c z ∧ QBlk 0 z := by simp_V_at hV; exact hV
    have hg := hp c hc.1
    have e1 := H_Cc c hc.1
    have e2 := H_Rn c z hc
    generalize (p c).1 = x at hg e1 e2
    generalize (p c).2 = m at hg e1 e2
    by_cases hmz : m = .ng ∧ x = z
    · obtain ⟨rfl, rfl⟩ := hmz
      have hV' : V (.atom (.inl .lng) : Tag VK AK LK) c x x := by
        clear * - hc hg
        simp_V; simp only [Good] at hg; simp_all
      exact close (facts_cln hV) (facts_lng hV') (isD1A_At hV' rfl)
        (chi1 (isD1A_At hV' rfl) (facts_lng hV')) e1.symm (by rw [e2, if_pos ⟨rfl, rfl⟩])
    · have hV' : V (.atom (.inl (.ln m)) : Tag VK AK LK) c x z := by
        clear * - hc hg hmz
        simp_V
        cases m <;> simp only [Good, val] at hg <;> simp_all <;>
          (try (intro hxz; subst hxz)) <;> tauto
      exact close (facts_cln hV) (facts_ln hV') (isD1A_At hV' rfl)
        (chi1 (isD1A_At hV' rfl) (facts_ln hV')) e1.symm (by rw [e2, if_neg hmz])
  · -- rnf
    have hc : QCl c ∧ QNeg c z ∧ QBlk 0 z := by simp_V_at hV; exact hV
    have hg := hp c hc.1
    have e2 := H_Rn c z hc
    generalize (p c).1 = x at hg e2
    generalize (p c).2 = m at hg e2
    by_cases hmz : m = .ng ∧ x = z
    · obtain ⟨rfl, rfl⟩ := hmz
      have hV' : V (.atom (.inl .choice) : Tag VK AK LK) x x x := by simp_V; exact hc.2.2
      have hχx : χ (At .choice x x x) = Lt .f c := by
        simp only [Good, val] at hg
        exact ((chiC x hc.2.2).2 (fun h => hg.2 (Or.inl ⟨hc.2.2, h⟩))).trans (Lt_f x c)
      exact close (facts_rnf hV) (facts_choice hV') (isD1A_At hV' rfl) hχx
        (by rw [e2, if_pos ⟨rfl, rfl⟩]) (by rw [e2, if_pos ⟨rfl, rfl⟩])
    · have hV' : V (.atom (.inl .n0f) : Tag VK AK LK) c c c := by simp_V
      exact close (facts_rnf hV) (facts_n0f hV') (isD1A_At hV' rfl)
        (chi1 (isD1A_At hV' rfl) (facts_n0f hV')) (by rw [e2, if_neg hmz])
        (by rw [e2, if_neg hmz])

end PQ
