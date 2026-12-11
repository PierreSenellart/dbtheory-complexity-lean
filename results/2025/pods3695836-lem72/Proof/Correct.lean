import Proof.Interp
import Proof.Glb
import Proof.Reach

/-!
# Correctness of the interpretation
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Spec

section Basic

variable {A : Type} [LinearOrder A]

theorem low_unique {w w' : Fin 2 → A} (h : Low w) (h' : Low w') : w = w' := by
  funext j
  fin_cases j
  · exact le_antisymm (h.1 _) (h'.1 _)
  · exact le_antisymm (h.2 _) (h'.2 _)

theorem low_iff {m : A} (hm : ∀ a, m ≤ a) (w : Fin 2 → A) : Low w ↔ w = ![m, m] := by
  constructor
  · intro h
    exact low_unique h ⟨by simpa using hm, by simpa using hm⟩
  · rintro rfl
    exact ⟨by simpa using hm, by simpa using hm⟩

theorem low_mk {m : A} (hm : ∀ a, m ≤ a) : Low ![m, m] := (low_iff hm _).mpr rfl

theorem on_iff (w : Fin 2 → A) (x : A) : On w x ↔ w = ![x, x] := by
  constructor
  · rintro ⟨h0, h1⟩
    funext j
    fin_cases j
    · exact h0
    · exact h1
  · rintro rfl
    exact ⟨rfl, rfl⟩

theorem on_mk (x : A) : On ![x, x] x := ⟨rfl, rfl⟩

end Basic

variable {A : Type} [Language.stGraph.Structure A] [LinearOrder A] {K : ℕ} {s t : ℚ≥0}

/-- The point of tag `g` at `(x, y)`. -/
def pt (K : ℕ) (s t : ℚ≥0) (g : GT K) (x y : A) : MA K s t A := (g, ![x, y])

theorem isConst_of (x : MA K s t A)
    (h : x.1 = .lc ∨ x.1 = .rc ∨ x.1 = .sig ∨ x.1 = .tau ∨ x.1 = .ba ∨ x.1 = .bb) :
    IsConst x := by
  unfold IsConst
  rw [rtup_iff, tgt_iff, posn_iff]
  obtain ⟨g, w⟩ := x
  simp only at h ⊢
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [RtupS, TgtS, PosnS]

/-- The constants an `R`-tuple is linked to. -/
def lft (m : A) : GT K → (Fin 2 → A) → GT K × (Fin 2 → A)
  | .fe, w => (.lc, ![w 0, w 0])
  | .fs, _ => (.sig, ![m, m])
  | .ft, w => (.lc, ![w 0, w 0])
  | _, _ => (.ba, ![m, m])

/-- The constants an `R`-tuple is linked to. -/
def rgt (m : A) : GT K → (Fin 2 → A) → GT K × (Fin 2 → A)
  | .fe, w => (.rc, ![w 1, w 1])
  | .fs, w => (.rc, ![w 0, w 0])
  | .ft, _ => (.tau, ![m, m])
  | _, _ => (.bb, ![m, m])

theorem rfact_det {m : A} (hm : ∀ a, m ≤ a) {e a b : MA K s t A} (h : GQRfact e a b) :
    a = lft m e.1 e.2 ∧ b = rgt m e.1 e.2 := by
  rw [rfact_iff] at h
  obtain ⟨g, w⟩ := e
  obtain ⟨ga, wa⟩ := a
  obtain ⟨gb, wb⟩ := b
  simp only at h
  rcases h with ⟨⟨rfl, rfl, rfl⟩, ⟨-, h1⟩, h2⟩ | ⟨⟨rfl, rfl, rfl⟩, ⟨-, h1⟩, h2⟩ |
    ⟨⟨rfl, rfl, rfl⟩, ⟨-, h1⟩, h2⟩ | ⟨⟨rfl, rfl, rfl⟩, ⟨-, h1⟩, h2⟩
  · rw [on_iff] at h1 h2; subst h1 h2; exact ⟨rfl, rfl⟩
  · rw [low_iff hm] at h1; rw [on_iff] at h2; subst h1 h2; exact ⟨rfl, rfl⟩
  · rw [on_iff] at h1; rw [low_iff hm] at h2; subst h1 h2; exact ⟨rfl, rfl⟩
  · rw [low_iff hm] at h1 h2; subst h1 h2; exact ⟨rfl, rfl⟩

theorem rfact_lft_rgt {m : A} (hm : ∀ a, m ≤ a) {e : MA K s t A} (h : RtupS e.1 e.2) :
    GQRfact e (lft m e.1 e.2) (rgt m e.1 e.2) := by
  refine (rfact_iff _ _ _).mpr ?_
  obtain ⟨g, w⟩ := e
  simp only at h
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact Or.inl ⟨⟨rfl, rfl, rfl⟩, ⟨h, on_mk _⟩, on_mk _⟩
  · exact Or.inr (Or.inl ⟨⟨rfl, rfl, rfl⟩, ⟨h, low_mk hm⟩, by
      simp only [rgt]; exact on_mk _⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨⟨rfl, rfl, rfl⟩, ⟨h, on_mk _⟩, low_mk hm⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨⟨rfl, rfl, rfl⟩, ⟨h, low_mk hm⟩, low_mk hm⟩))

theorem rtup_of_rfact {e a b : MA K s t A} (h : GQRfact e a b) : RtupS e.1 e.2 := by
  rw [rfact_iff] at h
  obtain ⟨g, w⟩ := e
  simp only at h ⊢
  rcases h with ⟨⟨rfl, -, -⟩, ⟨h, -⟩, -⟩ | ⟨⟨rfl, -, -⟩, ⟨h, -⟩, -⟩ |
    ⟨⟨rfl, -, -⟩, ⟨h, -⟩, -⟩ | ⟨⟨rfl, -, -⟩, ⟨h, -⟩, -⟩
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr (Or.inl ⟨rfl, h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))

/-! ## Well-formedness -/

theorem wf_map {m : A} (hm : ∀ a, m ≤ a) : WF (MA K s t A) where
  sorts x := by
    rw [rtup_iff, tgt_iff, posn_iff]
    obtain ⟨g, w⟩ := x
    cases g <;> simp [RtupS, TgtS, PosnS]
  rfact_typed e a b h := by
    obtain ⟨ha, hb⟩ := rfact_det hm h
    refine ⟨(rtup_iff e).mpr (rtup_of_rfact h), ?_, ?_⟩
    · subst ha
      apply isConst_of
      obtain ⟨g, w⟩ := e
      cases g <;> simp [lft]
    · subst hb
      apply isConst_of
      obtain ⟨g, w⟩ := e
      cases g <;> simp [rgt]
  rtup_total e h := ⟨_, _, rfact_lft_rgt hm ((rtup_iff e).mp h)⟩
  rfact_fun e a b a₂ b₂ h := by
    obtain ⟨h1, h2⟩ := rfact_det hm h.1
    obtain ⟨h3, h4⟩ := rfact_det hm h.2
    exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩
  s1_typed b a h := by
    rw [s1_iff] at h
    obtain ⟨gb, wb⟩ := b
    obtain ⟨ga, wa⟩ := a
    simp only [SS] at h
    rcases h with ⟨⟨rfl, rfl⟩, -⟩ | ⟨⟨rfl, rfl⟩, -⟩ | ⟨⟨rfl, rfl⟩, -⟩ | ⟨⟨rfl, rfl⟩, -⟩ <;>
      exact ⟨isConst_of _ (by simp), isConst_of _ (by simp)⟩
  s2_typed b a h := by
    rw [s2_iff] at h
    obtain ⟨gb, wb⟩ := b
    obtain ⟨ga, wa⟩ := a
    simp only [SS] at h
    rcases h with ⟨⟨rfl, rfl⟩, -⟩ | ⟨⟨rfl, rfl⟩, -⟩ | ⟨⟨rfl, rfl⟩, -⟩ | ⟨⟨rfl, rfl⟩, -⟩ <;>
      exact ⟨isConst_of _ (by simp), isConst_of _ (by simp)⟩
  num_typed e p h := by
    rw [num_iff] at h
    obtain ⟨i, hi, -, hlow, hitem⟩ := h
    refine ⟨?_, (posn_iff p).mpr ⟨⟨i, hi⟩, hlow⟩⟩
    rcases hitem with h | h
    · exact Or.inl ((rtup_iff e).mpr h)
    · exact Or.inr ((tgt_iff e).mpr h)
  den_typed e p h := by
    rw [den_iff] at h
    obtain ⟨i, hi, -, hlow, hitem⟩ := h
    refine ⟨?_, (posn_iff p).mpr ⟨⟨i, hi⟩, hlow⟩⟩
    rcases hitem with h | h
    · exact Or.inl ((rtup_iff e).mpr h)
    · exact Or.inr ((tgt_iff e).mpr h)
  le_typed p p₂ h := by
    rw [le_iff] at h
    obtain ⟨⟨i, j, hi, hj, -⟩, h1, h2⟩ := h
    exact ⟨(posn_iff p).mpr ⟨⟨i, hi⟩, h1⟩, (posn_iff p₂).mpr ⟨⟨j, hj⟩, h2⟩⟩
  le_refl p h := by
    rw [posn_iff] at h
    obtain ⟨⟨i, hi⟩, hl⟩ := h
    exact (le_iff p p).mpr ⟨⟨i, i, hi, hi, le_rfl⟩, hl, hl⟩
  le_trans p p₂ p₃ h := by
    rw [le_iff, le_iff] at h
    obtain ⟨⟨⟨i, j, hi, hj, hij⟩, h1, -⟩, ⟨⟨j', k, hj', hk, hjk⟩, -, h3⟩⟩ := h
    rw [hj] at hj'
    cases hj'
    exact (le_iff _ _).mpr ⟨⟨i, k, hi, hk, hij.trans hjk⟩, h1, h3⟩
  le_antisymm p p₂ h := by
    rw [le_iff, le_iff] at h
    obtain ⟨⟨⟨i, j, hi, hj, hij⟩, h1, h2⟩, ⟨⟨j', i', hj', hi', hji⟩, -, -⟩⟩ := h
    rw [hj] at hj'
    rw [hi] at hi'
    cases hj'
    cases hi'
    obtain ⟨g, w⟩ := p
    obtain ⟨g', w'⟩ := p₂
    simp only at hi hj h1 h2
    rw [hi, hj, le_antisymm hij hji, low_unique h1 h2]
  le_total p p₂ h := by
    rw [posn_iff, posn_iff] at h
    obtain ⟨⟨⟨i, hi⟩, h1⟩, ⟨⟨j, hj⟩, h2⟩⟩ := h
    rcases le_total i j with hij | hji
    · exact Or.inl ((le_iff _ _).mpr ⟨⟨i, j, hi, hj, hij⟩, h1, h2⟩)
    · exact Or.inr ((le_iff _ _).mpr ⟨⟨j, i, hj, hi, hji⟩, h2, h1⟩)

/-! ## The numbers -/

theorem binEnum_map {m : A} (hm : ∀ a, m ≤ a) :
    BinEnum (GQLe (A := MA K s t A)) GQPosn (fun i : Fin K => ((GT.pos i, ![m, m]) : MA K s t A))
    where
  injective i j h := by
    have := congrArg Prod.fst h
    simp only [GT.pos.injEq] at this
    exact this
  posn_iff q := by
    constructor
    · intro h
      obtain ⟨⟨j, hj⟩, hl⟩ := (posn_iff q).mp h
      refine ⟨j, Prod.ext hj ((low_iff hm _).mp hl)⟩
    · rintro ⟨j, rfl⟩
      exact (posn_iff _).mpr ⟨⟨j, rfl⟩, low_mk hm⟩
  le_iff p p' := by
    refine (le_iff _ _).trans ?_
    constructor
    · rintro ⟨⟨i, j, hi, hj, h⟩, -⟩
      cases hi
      cases hj
      exact h
    · intro h; exact ⟨⟨p, p', rfl, rfl, h⟩, low_mk hm, low_mk hm⟩

theorem numV_eq {m : A} (hm : ∀ a, m ≤ a) (hK : ∀ g : GT K, (valR s t g).num < 2 ^ K)
    (e : MA K s t A) (he : RtupS e.1 e.2 ∨ TgtS e.1 e.2) : numV e = (valR s t e.1).num := by
  unfold numV
  refine (binEnum_map hm).binNum_eq_of_testBit _ (hK _) _ fun p => ?_
  refine (num_iff _ _).trans ?_
  constructor
  · rintro ⟨i, hi, h, -⟩
    cases hi
    exact h
  · intro h; exact ⟨p, rfl, h, low_mk hm, he⟩

theorem denV_eq {m : A} (hm : ∀ a, m ≤ a) (hK : ∀ g : GT K, (valR s t g).den < 2 ^ K)
    (e : MA K s t A) (he : RtupS e.1 e.2 ∨ TgtS e.1 e.2) : denV e = (valR s t e.1).den := by
  unfold denV
  refine (binEnum_map hm).binNum_eq_of_testBit _ (hK _) _ fun p => ?_
  refine (den_iff _ _).trans ?_
  constructor
  · rintro ⟨i, hi, h, -⟩
    cases hi
    exact h
  · intro h; exact ⟨p, rfl, h, low_mk hm, he⟩

theorem valQ_eq {m : A} (hm : ∀ a, m ≤ a) (hK1 : ∀ g : GT K, (valR s t g).num < 2 ^ K)
    (hK2 : ∀ g : GT K, (valR s t g).den < 2 ^ K)
    (e : MA K s t A) (he : RtupS e.1 e.2 ∨ TgtS e.1 e.2) : valQ e = valR s t e.1 := by
  rw [valQ, numV_eq hm hK1 e he, denV_eq hm hK2 e he, NNRat.num_div_den]

end Proof
