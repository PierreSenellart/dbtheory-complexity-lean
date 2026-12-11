import Proof.FOArith
import CslibFrontier.Logics.FirstOrder.Ordered.TupleSuccessor

/-!
# Timestamps as tuples

A timestamp is a `k`-tuple of elements, read in base `n` (the size of the universe) by
`lexRank`.
-/

namespace Proof

open Problem FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered Proof.FO

namespace FO

variable {α : Type} {k : ℕ}

theorem def_tLt (s t : Fin k → α) :
    Def tokLang α fun M v => lexRank (v ∘ s) < lexRank (v ∘ t) :=
  (Def.fin_or fun i => (Def.lt (s i) (t i)).and
    (Def.fin_and fun j => (Def.ofProp (j < i)).imp (Def.eq (s j) (t j)))).congr fun M v => by
      rw [lexRank_lt_iff]; rfl

theorem def_tLe (s t : Fin k → α) :
    Def tokLang α fun M v => lexRank (v ∘ s) ≤ lexRank (v ∘ t) :=
  (def_tLt t s).not.congr fun M v => not_lt

theorem def_tSucc (s t : Fin k → α) :
    Def tokLang α fun M v => lexRank (v ∘ t) = lexRank (v ∘ s) + 1 :=
  (Def.fin_or fun i => (def_succ (s i) (t i)).and
    ((Def.fin_and fun j => (Def.ofProp (j < i)).imp (Def.eq (s j) (t j))).and
    (Def.fin_and fun j => (Def.ofProp (i < j)).imp ((Def.isMax (s j)).and (Def.isZero (t j))))))
    |>.congr fun M v => by
      rw [← isCarrySuccessor_iff]; rfl

theorem def_tShiftN (s t : Fin k → α) (c : ℕ) :
    Def tokLang α fun M v => lexRank (v ∘ t) = lexRank (v ∘ s) + c := by
  induction c generalizing α with
  | zero =>
    exact (Def.fin_and fun i => Def.eq (s i) (t i)).congr fun M v => by
      constructor
      · intro h; simp only [Nat.add_zero]; congr 1; funext i; exact (h i).symm
      · intro h i; simp only [Nat.add_zero] at h; exact congrFun (lexRank_injective h.symm) i
  | succ c ih =>
    have inner : Def tokLang (α ⊕ Fin k) fun M v =>
        lexRank (v ∘ Sum.inr) = lexRank (v ∘ Sum.inl ∘ s) + c ∧
        lexRank (v ∘ Sum.inl ∘ t) = lexRank (v ∘ Sum.inr) + 1 :=
      (ih (Sum.inl ∘ s) Sum.inr).and (def_tSucc Sum.inr (Sum.inl ∘ t))
    refine inner.exs.congr fun M v => ?_
    have e1 : ∀ z : Fin k → M, (Sum.elim v z ∘ Sum.inr) = z := fun z => rfl
    have e2 : ∀ z : Fin k → M, (Sum.elim v z ∘ Sum.inl ∘ s) = v ∘ s := fun z => rfl
    have e3 : ∀ z : Fin k → M, (Sum.elim v z ∘ Sum.inl ∘ t) = v ∘ t := fun z => rfl
    simp only [e1, e2, e3]
    constructor
    · rintro ⟨z, h1, h2⟩; omega
    · intro h
      have hlt : lexRank (v ∘ s) + c < M.size ^ k := by
        have := lexRank_lt (v ∘ t); omega
      have hz : lexRank (lexEquiv.symm (⟨lexRank (v ∘ s) + c, hlt⟩ : Fin (M.size ^ k))) =
          lexRank (v ∘ s) + c := by simp [lexRank]
      exact ⟨_, hz, by omega⟩

/-- `lexRank (v ∘ t) = lexRank (v ∘ s) + c` for an integer `c`. -/
theorem def_tShift (s t : Fin k → α) (c : ℤ) :
    Def tokLang α fun M v => (lexRank (v ∘ t) : ℤ) = lexRank (v ∘ s) + c := by
  rcases le_or_gt 0 c with h | h
  · exact (def_tShiftN s t c.toNat).congr fun M v => by omega
  · exact (def_tShiftN t s (-c).toNat).congr fun M v => by omega

end FO

/-- The tuple `x` is `(1, 0, …, 0, o)`: the data time of the slice of index `o`. -/
def TData (M : Ordered.Structure tokLang) {k : ℕ} (x : Fin k → M) (o : M) : Prop :=
  ∀ i : Fin k, (i.val = 0 → (x i).val = 1) ∧ (0 < i.val → i.val + 1 < k → (x i).val = 0) ∧
    (0 < i.val → i.val + 1 = k → x i = o)

namespace FO

variable {α : Type} {k : ℕ}

theorem def_tData (s : Fin k → α) (a : α) : Def tokLang α fun M v => TData M (v ∘ s) (v a) :=
  (Def.fin_and fun i => ((Def.ofProp (i.val = 0)).imp (Def.isOne (s i))).and
    (((Def.ofProp (0 < i.val)).imp ((Def.ofProp (i.val + 1 < k)).imp (Def.isZero (s i)))).and
    ((Def.ofProp (0 < i.val)).imp ((Def.ofProp (i.val + 1 = k)).imp (Def.eq (s i) a)))))
    |>.congr fun M v => Iff.rfl

end FO

theorem lexRank_tData {M : Ordered.Structure tokLang} {k : ℕ} (hk : 2 ≤ k) (x : Fin k → M)
    (o : M) : TData M x o ↔ lexRank x = M.size ^ (k - 1) + o.val := by
  -- the explicit tuple
  have hM := M.size_ge_two
  let y : Fin k → M := fun i =>
    if i.val = 0 then ⟨1, by omega⟩ else if i.val + 1 = k then o else ⟨0, by omega⟩
  have hy : TData M y o := fun i => ⟨fun h => by simp [y, h], fun h1 h2 => by
    simp [y, show i.val ≠ 0 by omega, show i.val + 1 ≠ k by omega],
    fun h1 h2 => by simp [y, show i.val ≠ 0 by omega, h2]⟩
  have hry : lexRank y = M.size ^ (k - 1) + o.val := by
    rw [lexRank_apply, Fintype.sum_eq_add (⟨0, by omega⟩ : Fin k) (⟨k - 1, by omega⟩ : Fin k)
      (by intro h; have := congrArg Fin.val h; simp at this; omega)]
    · simp [y, Fin.rev, show k - 1 ≠ 0 by omega, show k - 1 + 1 = k by omega]
    · intro i ⟨hi1, hi2⟩
      have h1 : i.val ≠ 0 := fun h => hi1 (Fin.ext h)
      have h2 : i.val + 1 ≠ k := fun h => hi2 (Fin.ext (by simp; omega))
      simp [y, h1, h2]
  have hunique : ∀ z : Fin k → M, TData M z o → z = y := by
    intro z hz
    funext i
    obtain ⟨h1, h2, h3⟩ := hz i
    by_cases hi0 : i.val = 0
    · exact Fin.ext (by rw [h1 hi0]; simp [y, hi0])
    · by_cases hik : i.val + 1 = k
      · rw [h3 (by omega) hik]; simp [y, hi0, hik]
      · exact Fin.ext (by rw [h2 (by omega) (by omega)]; simp [y, hi0, hik])
  constructor
  · intro h; rw [hunique x h, hry]
  · intro h
    have : x = y := lexRank_injective (h.trans hry.symm)
    rw [this]; exact hy

end Proof
