import Proof.MemSem

/-!
# From a satisfied kernel to a homomorphism of the product
-/

set_option linter.unusedSectionVars false

namespace Gen

open FirstOrder Language Structure DescriptiveComplexity Spec
open Classical

variable {A : Type} [Spec.L.Structure A] [Fintype A] (hw : WF A) {q0 : A} (hq0 : SQry q0)
  {m : ℕ} (ρ : memBlock.Assignment (A ⊕ Fin m))

/-- The product point `n` represents the vector of names `v`. -/
def RepN (n : A ⊕ Fin m) (v : Ix A → ℕ) : Prop :=
  ρ .ne ![n] ∧ ∀ i : Ix A, (∃ y, ρ .val ![n, Sum.inl i.1, y]) ∧
    ∀ y, ρ .val ![n, Sum.inl i.1, y] → ∃ a, y = Sum.inl a ∧ nm a = v i

/-- The choice point `c` represents the choice `F`. -/
def RepM (c : A ⊕ Fin m) (F : Ix A → A) : Prop :=
  ρ .me ![c] ∧ ∀ i : Ix A, ∀ f, ρ .ch ![c, Sum.inl i.1, f] ↔ f = Sum.inl (F i)

include hw

theorem XSN_old {x y : A ⊕ Fin m} (hx : XOld x) (hy : XOld y) (h : XSN x y) :
    ∃ a b, x = Sum.inl a ∧ y = Sum.inl b ∧ nm a = nm b := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a, b, rfl, rfl, (SB_iff hw a b).mp ((XSN_inl a b).mp h)⟩

theorem complete_N (h0 : XK0 ρ) (h1a : XK1a ρ) (h1b : XK1b ρ) (v : Ix A → ℕ)
    (hv : ∀ i, ∃ a : A, nm a = v i) : ∃ n, RepN ρ n v := by
  obtain ⟨n0, hn0, htot0⟩ := h1a
  have key : ∀ S : Finset (Ix A), ∃ n, ρ .ne ![n] ∧
      (∀ i : Ix A, ∃ y, ρ .val ![n, Sum.inl i.1, y]) ∧
      ∀ i ∈ S, ∀ y, ρ .val ![n, Sum.inl i.1, y] → ∃ a, y = Sum.inl a ∧ nm a = v i := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨n0, hn0, fun i => htot0 _ ((XIx_inl i.1).mpr i.2), fun i hi => absurd hi
        (Finset.notMem_empty i)⟩
    | insert i S hiS ih =>
      obtain ⟨n, hn, htot, hS⟩ := ih
      obtain ⟨a, ha⟩ := hv i
      obtain ⟨n', hn', hval, hsame⟩ := h1b n (Sum.inl i.1) (Sum.inl a)
        ⟨hn, (XIx_inl i.1).mpr i.2, XOld_inl a⟩
      have hother : ∀ j : Ix A, j ≠ i → ∀ y,
          (ρ .val ![n', Sum.inl j.1, y] ↔ ρ .val ![n, Sum.inl j.1, y]) := by
        intro j hj y
        refine hsame _ ⟨(XIx_inl j.1).mpr j.2, fun h => hj (Subtype.ext ?_)⟩ y
        exact Sum.inl.inj h
      refine ⟨n', hn', fun j => ?_, fun j hj y hy => ?_⟩
      · by_cases hji : j = i
        · subst hji; exact ⟨_, hval⟩
        · obtain ⟨y, hy⟩ := htot j
          exact ⟨y, (hother j hji y).mpr hy⟩
      · by_cases hji : j = i
        · subst hji
          obtain ⟨hold, hsn⟩ := h0 _ _ _ _ ⟨hy, hval⟩
          obtain ⟨b, a', rfl, he, hnm⟩ := XSN_old hw hold (XOld_inl a) hsn
          cases he
          exact ⟨b, rfl, hnm.trans ha⟩
        · have hjS : j ∈ S := by
            rcases Finset.mem_insert.mp hj with h | h
            · exact absurd h hji
            · exact h
          exact hS j hjS y ((hother j hji y).mp hy)
  obtain ⟨n, hn, htot, hall⟩ := key Finset.univ
  exact ⟨n, hn, fun i => ⟨htot i, hall i (Finset.mem_univ i)⟩⟩

theorem complete_M (h0' : XK0' ρ) (h3a : XK3a ρ) (h3b : XK3b ρ) (F : Ix A → A)
    (hF : ∀ i : Ix A, SFactOf (F i) i.1) : ∃ c, RepM ρ c F := by
  obtain ⟨c0, hc0, htot0⟩ := h3a
  have key : ∀ S : Finset (Ix A), ∃ c, ρ .me ![c] ∧
      (∀ i : Ix A, ∃ f, ρ .ch ![c, Sum.inl i.1, f]) ∧
      ∀ i ∈ S, ∀ f, ρ .ch ![c, Sum.inl i.1, f] ↔ f = Sum.inl (F i) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨c0, hc0, fun i => htot0 _ ((XIx_inl i.1).mpr i.2), fun i hi => absurd hi
        (Finset.notMem_empty i)⟩
    | insert i S hiS ih =>
      obtain ⟨c, hc, htot, hS⟩ := ih
      obtain ⟨c', hc', hch, hsame⟩ := h3b c (Sum.inl i.1) (Sum.inl (F i))
        ⟨hc, (XIx_inl i.1).mpr i.2, (XB2_inl _ _ _).mpr (hF i)⟩
      have hother : ∀ j : Ix A, j ≠ i → ∀ f,
          (ρ .ch ![c', Sum.inl j.1, f] ↔ ρ .ch ![c, Sum.inl j.1, f]) := by
        intro j hj f
        refine hsame _ ⟨(XIx_inl j.1).mpr j.2, fun h => hj (Subtype.ext ?_)⟩ f
        exact Sum.inl.inj h
      refine ⟨c', hc', fun j => ?_, fun j hj f => ?_⟩
      · by_cases hji : j = i
        · subst hji; exact ⟨_, hch⟩
        · obtain ⟨f, hf⟩ := htot j
          exact ⟨f, (hother j hji f).mpr hf⟩
      · by_cases hji : j = i
        · subst hji
          constructor
          · intro hf; exact h0' _ _ _ _ ⟨hf, hch⟩
          · rintro rfl; exact hch
        · have hjS : j ∈ S := by
            rcases Finset.mem_insert.mp hj with h | h
            · exact absurd h hji
            · exact h
          rw [hother j hji f]
          exact hS j hjS f
  obtain ⟨c, hc, -, hall⟩ := key Finset.univ
  exact ⟨c, hc, fun i => hall i (Finset.mem_univ i)⟩

omit hw in
theorem XB2_cases {R : Language.cqGen.Relations 2} {x y : A ⊕ Fin m} (h : XB2 R x y) :
    ∃ a b, x = Sum.inl a ∧ y = Sum.inl b ∧ RelMap R ![a, b] := h

omit hw in
theorem XB3_cases {R : Language.cqGen.Relations 3} {x y z : A ⊕ Fin m} (h : XB3 R x y z) :
    ∃ a b c, x = Sum.inl a ∧ y = Sum.inl b ∧ z = Sum.inl c ∧ RelMap R ![a, b, c] := h

include hq0 in
/-- **Extraction**: a satisfied kernel gives a homomorphism of the product. -/
theorem extract (hWF : WFs q0) {e : A} (hK : XK ρ (Sum.inl q0) (Sum.inl e)) :
    ∃ h, PHs q0 e h := by
  obtain ⟨h0, h0', h1a, h1b, h2, h3a, h3b, h4, h5⟩ := hK
  let HRep : (Ix A → ℕ) → Prop := fun v => ∃ n, ∃ a : A, RepN ρ n v ∧ ρ .hh ![n, Sum.inl a]
  let h : (Ix A → ℕ) → ℕ := fun v => if hv : HRep v then nm hv.choose_spec.choose else 0
  have hspec : ∀ v, HRep v → ∃ n, ∃ a : A, RepN ρ n v ∧ ρ .hh ![n, Sum.inl a] ∧ h v = nm a := by
    intro v hv
    refine ⟨hv.choose, hv.choose_spec.choose, hv.choose_spec.choose_spec.1,
      hv.choose_spec.choose_spec.2, ?_⟩
    simp only [h, dif_pos hv]
  have hrep : ∀ v : Ix A → ℕ, (∀ i, ∃ a : A, nm a = v i) → HRep v := by
    intro v hv
    obtain ⟨n, hn⟩ := complete_N hw ρ h0 h1a h1b v hv
    obtain ⟨y, ⟨a, rfl⟩, hy⟩ := h2 n hn.1
    exact ⟨n, a, hn, hy⟩
  have hix : ∀ (i : A ⊕ Fin m), XIx i → ∃ a, ∃ hi : SQry a ∨ SPosEx a, i = Sum.inl a := by
    intro i hi
    rcases i with a | k
    · exact ⟨a, (XIx_inl a).mp hi, rfl⟩
    · exact absurd hi (XIx_inr k)
  refine ⟨h, ?_, ?_⟩
  · intro F hV i
    obtain ⟨c, hc⟩ := complete_M hw ρ h0' h3a h3b F hV.1
    have hvalid : XValidM ρ c := by
      refine ⟨fun i' hi' => ?_, fun i' j' f f' ⟨hi', hj', hf, hf'⟩ => ?_⟩
      · obtain ⟨a, ha, rfl⟩ := hix i' hi'
        exact ⟨_, (hc.2 ⟨a, ha⟩ _).mpr rfl, (XB2_inl _ _ _).mpr (hV.1 ⟨a, ha⟩)⟩
      · obtain ⟨a, ha, rfl⟩ := hix i' hi'
        obtain ⟨b, hb, rfl⟩ := hix j' hj'
        rw [(hc.2 ⟨a, ha⟩ f).mp hf, (hc.2 ⟨b, hb⟩ f').mp hf', XSS_inl, XSA_inl,
          ASS_iff hw (hV.1 ⟨a, ha⟩) (hV.1 ⟨b, hb⟩), ASA_iff]
        exact hV.2 ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨g, hg, hall⟩ := h4 c ⟨hc.1, hvalid⟩
    obtain ⟨g', e', rfl, he', hg'⟩ := XB2_cases hg
    cases he'
    obtain ⟨hss, hsa, hcol⟩ := hall (Sum.inl i.1) (Sum.inl (F i))
      ⟨(XIx_inl _).mpr i.2, (hc.2 i _).mpr rfl⟩
    rw [XSS_inl, ASS_iff hw hg' (hV.1 i)] at hss
    rw [XSA_inl, ASA_iff] at hsa
    refine ⟨g', hg', hss, hsa, fun p hp => ?_⟩
    obtain ⟨x, hx⟩ := mem_tS.mp hp
    have hpj : ∀ j, p ∈ argSet (F j) := fun j => by rw [(hV.2 j i).2]; exact hp
    obtain ⟨n, a, hn, hH, hha⟩ := hspec (colS F p) (hrep _ fun j => by
      obtain ⟨y, hy⟩ := mem_tS.mp (hpj j)
      exact ⟨y, by simp only [colS, argN]; rw [tN_eq (goodT_arg hw _) hy]⟩)
    have hcolM : XColM ρ n c (Sum.inl p) := by
      intro j f x' y ⟨hj, hch, harg, hval⟩
      obtain ⟨b, hb, rfl⟩ := hix j hj
      rw [(hc.2 ⟨b, hb⟩ f).mp hch] at harg
      obtain ⟨f₁, p₁, x₁, hf₁, hp₁, rfl, hx₁⟩ := XB3_cases harg
      cases hf₁; cases hp₁
      obtain ⟨y₁, rfl, hy₁⟩ := (hn.2 ⟨b, hb⟩).2 y hval
      rw [XSN_inl, SB_iff hw, hy₁]
      simp only [colS, argN]
      exact tN_eq (goodT_arg hw _) hx₁
    obtain ⟨w, hw'⟩ := mem_tS.mp (hsa ▸ hp : p ∈ argSet g')
    have := hcol (Sum.inl p) (Sum.inl x) ((XB3_inl _ _ _ _).mpr hx) n ⟨hn.1, hcolM⟩ (Sum.inl a) hH
      (Sum.inl w) ((XB3_inl _ _ _ _).mpr hw')
    rw [XSN_inl, SB_iff hw] at this
    rw [hha, this]
    simp only [argN]
    exact tN_eq (goodT_arg hw _) hw'
  · obtain ⟨hst, htup⟩ := h5
    rw [XST_inl, AST_iff] at hst
    refine ⟨hst, fun p hp => ?_⟩
    obtain ⟨x, hx⟩ := mem_tS.mp hp
    have hpj : ∀ j : Ix A, p ∈ tupSet j.1 := by
      intro j
      rcases j.2 with hj | hj
      · rw [qry_unique hw hq0 hj]; exact hp
      · rw [hWF.2.2.2 j.1 (Or.inl hj)]; exact hp
    obtain ⟨n, a, hn, hH, hha⟩ := hspec (tcolS p) (hrep _ fun j => by
      obtain ⟨y, hy⟩ := mem_tS.mp (hpj j)
      exact ⟨y, by simp only [tcolS, tupN]; rw [tN_eq (goodT_tup hw _) hy]⟩)
    have hcolT : XColT ρ n (Sum.inl p) := by
      intro j x' y ⟨hj, htp, hval⟩
      obtain ⟨b, hb, rfl⟩ := hix j hj
      obtain ⟨b₁, p₁, x₁, hb₁, hp₁, rfl, hx₁⟩ := XB3_cases htp
      cases hb₁; cases hp₁
      obtain ⟨y₁, rfl, hy₁⟩ := (hn.2 ⟨b, hb⟩).2 y hval
      rw [XSN_inl, SB_iff hw, hy₁]
      simp only [tcolS, tupN]
      exact tN_eq (goodT_tup hw _) hx₁
    obtain ⟨w, hw'⟩ := mem_tS.mp (hst ▸ hp : p ∈ tupSet e)
    have := htup (Sum.inl p) (Sum.inl x) ((XB3_inl _ _ _ _).mpr hx) n ⟨hn.1, hcolT⟩ (Sum.inl a) hH
      (Sum.inl w) ((XB3_inl _ _ _ _).mpr hw')
    rw [XSN_inl, SB_iff hw] at this
    rw [hha, this]
    simp only [tupN]
    exact tN_eq (goodT_tup hw _) hw'

end Gen
