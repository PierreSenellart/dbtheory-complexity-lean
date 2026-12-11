import Proof.Sem

/-!
# Reading the interpreted structure: elements, order, ranks
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

namespace Tg

/-- The flag marking the elements of the new triple. -/
def dflag : Tg → Bool
  | .fill _ d => d
  | .mark => true
  | .idp _ d => d
  | .tupT d => d
  | .entT _ d => d
  | .tupU _ d => d
  | .entU _ d => d

/-- The filler class of a tag (junk outside fillers). -/
def fc : Tg → FC
  | .fill f _ => f
  | _ => .x1

/-- The value class of a tag (junk outside values). -/
def vc : Tg → VC
  | .idp c _ => c
  | .entT c _ => c
  | .tupU c _ => c
  | .entU c _ => c
  | _ => .x

/-- Tags whose elements are triples. -/
def isThree : Tg → Bool
  | .tupT _ => true
  | .entT _ _ => true
  | _ => false

end Tg

theorem VC.ofIdx_idx (c : VC) : VC.ofIdx c.idx = c := by cases c <;> rfl

theorem VC.idx_ofIdx (j : Fin 5) : (VC.ofIdx j).idx = j := by fin_cases j <;> rfl

theorem VC.idx_lt (c : VC) : c.idx < 5 := by cases c <;> decide

section Elements

variable {A : Type} [Language.tripleSys.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

variable (A) in
/-- The minimum of the input. -/
noncomputable def a0 : A := Finset.univ.min' Finset.univ_nonempty

theorem isBot_a0 : IsBot (a0 A) := fun b => Finset.min'_le _ _ (Finset.mem_univ b)

theorem isBot_iff {b : A} : IsBot b ↔ b = a0 A :=
  ⟨fun h => le_antisymm (h _) (isBot_a0 _), fun h => h ▸ isBot_a0⟩

variable (A) in
/-- The constant tuple of the minimum. -/
noncomputable def c0 : Fin 3 → A := fun _ => a0 A

theorem allBot_iff {v : Fin 3 → A} : AllBot v ↔ v = c0 A := by
  constructor
  · intro h; funext j; exact isBot_iff.mp (h j)
  · rintro rfl j; exact isBot_a0

/-- The coordinates of an element of a class, or of the new element. -/
noncomputable def coordsOf : Option A → Fin 3 → A
  | none => c0 A
  | some a => fun _ => a

/-- The coordinates of a triple. -/
noncomputable def coords3 : Option A × Option A × Option A → Fin 3 → A
  | (some a, some b, some c) => ![a, b, c]
  | _ => c0 A

variable {q : Problem.Param} {prov : Bool}

/-- The index (in `Option A`) of an element with a single index. -/
def ix (x : BB q prov A) : Option A := if (tg x).dflag then none else some (co x 0)

/-- The triple index of an element. -/
def ix3 (x : BB q prov A) : Option A × Option A × Option A :=
  if (tg x).dflag then (none, none, none) else (some (co x 0), some (co x 1), some (co x 2))

variable (q prov) in
open Classical in
/-- The element of tag `t` and coordinates `v`, if they are in the domain (junk otherwise). -/
noncomputable def mkPt (t : Tg) (v : Fin 3 → A) : BB q prov A :=
  if h : Dom t v then ⟨(t, v), realize_domF.mpr h⟩
  else ⟨(.mark, c0 A), realize_domF.mpr (show Dom (A := A) .mark (c0 A) from allBot_iff.mpr rfl)⟩

theorem mkPt_tg {t : Tg} {v : Fin 3 → A} (h : Dom t v) : tg (mkPt q prov t v) = t := by
  simp [mkPt, h]

theorem mkPt_co {t : Tg} {v : Fin 3 → A} (h : Dom t v) : co (mkPt q prov t v) = v := by
  simp [mkPt, h]

theorem eq_mkPt (x : BB q prov A) : x = mkPt q prov (tg x) (co x) := by
  have h := dom x
  exact BB.ext (mkPt_tg h).symm (mkPt_co h).symm

theorem eq_mkPt_iff {x : BB q prov A} {t : Tg} {v : Fin 3 → A} (h : Dom t v) :
    x = mkPt q prov t v ↔ tg x = t ∧ co x = v := by
  constructor
  · rintro rfl; exact ⟨mkPt_tg h, mkPt_co h⟩
  · rintro ⟨h1, h2⟩; exact BB.ext (h1.trans (mkPt_tg h).symm) (h2.trans (mkPt_co h).symm)

theorem dflag_co {x : BB q prov A} (h : (tg x).dflag = true) : co x = c0 A := by
  have hd := dom x
  rcases hx : tg x with f | _ | c | d | c | c | c <;> rw [hx] at hd h <;>
    simp only [Tg.dflag] at h <;> subst_vars <;> simpa [Dom, allBot_iff] using hd

/-- An element with a single index is determined by its tag and index. -/
theorem co_one {x : BB q prov A} (h : (tg x).isThree = false) : co x = coordsOf (ix x) := by
  by_cases hd : (tg x).dflag = true
  · rw [dflag_co hd, ix, if_pos hd]; rfl
  · have hdx := dom x
    rw [ix, if_neg hd]
    have hdiag : ∀ P : A → Prop, Diag P (co x) → co x = fun _ => co x 0 := by
      rintro P ⟨-, h1, h2⟩
      funext j; fin_cases j
      · rfl
      · exact h1
      · exact h2
    obtain ⟨P, hP⟩ : ∃ P : A → Prop, Diag P (co x) := by
      rcases hx : tg x with ⟨f, d⟩ | _ | ⟨c, d⟩ | d | ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩ <;>
        rw [hx] at hdx hd h <;> simp only [Tg.dflag, Tg.isThree] at hd h
      all_goals first
        | exact absurd trivial hd
        | exact Bool.noConfusion h
        | exact ⟨_, by simpa [Dom, hd] using hdx⟩
    exact hdiag P hP

theorem co_three {x : BB q prov A} : (tg x).isThree = true → co x = coords3 (ix3 x) := by
  intro h
  by_cases hd : (tg x).dflag = true
  · rw [dflag_co hd, ix3, if_pos hd]; rfl
  · rw [ix3, if_neg hd, coords3]
    funext j; fin_cases j <;> rfl

theorem ext_one {x y : BB q prov A} (h : (tg x).isThree = false) (ht : tg x = tg y)
    (hi : ix x = ix y) : x = y :=
  BB.ext ht (by rw [co_one h, co_one (ht ▸ h), hi])

theorem ext_three {x y : BB q prov A} (h : (tg x).isThree = true) (ht : tg x = tg y)
    (hi : ix3 x = ix3 y) : x = y :=
  BB.ext ht (by rw [co_three h, co_three (ht ▸ h), hi])

variable (q prov) in
/-- The lowest position, carrying the name of `U`. -/
noncomputable def minEl : BB q prov A := mkPt q prov (.fill .x1 true) (c0 A)

variable (q prov) in
/-- The marker position. -/
noncomputable def markEl : BB q prov A := mkPt q prov .mark (c0 A)

theorem dom_minEl : Dom (A := A) (.fill .x1 true) (c0 A) := allBot_iff.mpr rfl

theorem dom_markEl : Dom (A := A) .mark (c0 A) := allBot_iff.mpr rfl

theorem eq_minEl_iff {x : BB q prov A} : x = minEl q prov ↔ tg x = .fill .x1 true := by
  rw [minEl, eq_mkPt_iff dom_minEl]
  exact ⟨fun h => h.1, fun h => ⟨h, dflag_co (by rw [h]; rfl)⟩⟩

theorem eq_markEl_iff {x : BB q prov A} : x = markEl q prov ↔ tg x = .mark := by
  rw [markEl, eq_mkPt_iff dom_markEl]
  exact ⟨fun h => h.1, fun h => ⟨h, dflag_co (by rw [h]; rfl)⟩⟩

@[simp] theorem tg_minEl : tg (minEl q prov (A := A)) = .fill .x1 true := mkPt_tg dom_minEl

@[simp] theorem tg_markEl : tg (markEl q prov (A := A)) = .mark := mkPt_tg dom_markEl

end Elements

/-! ### The order -/

section Order

variable {A : Type} [Language.tripleSys.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]
variable {q : Problem.Param} {prov : Bool}

instance : Finite (BB q prov A) := Subtype.finite

theorem isLinOrd_le : IsLinOrd (Spec.Le q (A := BB q prov A)) := by
  refine isLinOrd_of_key (K := Tg ×ₗ Lex (Fin 3 → A)) (LeK := (· ≤ ·))
    ⟨fun _ => le_rfl, fun _ _ _ => le_trans, fun _ _ => le_antisymm, le_total⟩
    (fun x => lexEmbed x.1) (fun x y h => Subtype.ext (lexEmbed_injective h)) le_iff

theorem le_of_tg_lt {x y : BB q prov A} (h : tg x < tg y) : Spec.Le q x y :=
  (le_iff' x y).mpr (Or.inl h)

theorem not_le_of_tg_lt {x y : BB q prov A} (h : tg y < tg x) : ¬Spec.Le q x y := by
  rw [le_iff']
  rintro (h' | ⟨he, -⟩)
  · exact lt_asymm h h'
  · exact (ne_of_lt h) he.symm

theorem le_same_co {x y : BB q prov A} (h : co x = co y) : Spec.Le q x y ↔ tg x ≤ tg y := by
  rw [le_iff']
  constructor
  · rintro (h' | ⟨he, -⟩)
    · exact le_of_lt h'
    · exact le_of_eq he
  · intro h'
    rcases lt_or_eq_of_le h' with h'' | h''
    · exact Or.inl h''
    · exact Or.inr ⟨h'', Or.inl h⟩

/-! ### Ranks -/

variable (q prov) in
/-- The rank of a position. -/
noncomputable def rk (x : BB q prov A) : ℕ := bitRank (Spec.Le q) (Spec.Pos q) x

theorem rk_lt {p p' : BB q prov A} (hp : Spec.Pos q p) (hle : Spec.Le q p p') (hne : p ≠ p') :
    rk q prov p < rk q prov p' := by
  have hlin := isLinOrd_le (q := q) (prov := prov) (A := A)
  refine Set.ncard_lt_ncard ⟨fun z ⟨hz, hze, hzne⟩ => ⟨hz, hlin.2.1 _ _ _ hze hle, ?_⟩,
    fun h => ?_⟩ (Set.toFinite _)
  · rintro rfl
    exact hzne (hlin.2.2.1 _ _ hze hle)
  · obtain ⟨-, -, h⟩ := h ⟨hp, hle, hne⟩
    exact h rfl

theorem rk_inj {p p' : BB q prov A} (hp : Spec.Pos q p) (hp' : Spec.Pos q p')
    (h : rk q prov p = rk q prov p') : p = p' := by
  by_contra hne
  rcases isLinOrd_le.2.2.2 p p' with hle | hle
  · exact absurd h (rk_lt hp hle hne).ne
  · exact absurd h (rk_lt hp' hle (Ne.symm hne)).ne'

theorem rk_minEl : rk q prov (minEl q prov (A := A)) = 0 := by
  rw [rk, bitRank, Set.ncard_eq_zero]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hle hne
  rw [le_iff'] at hle
  rcases hle with h | ⟨he, -⟩
  · change tg x < tg (minEl q prov) at h
    rw [tg_minEl] at h
    exact absurd h (by rw [Tg.lt_iff]; simp [Tg.code, bv, FC.idx])
  · change tg x = tg (minEl q prov) at he
    exact hne (eq_minEl_iff.mpr (by rw [tg_minEl] at he; exact he))

theorem rk_markEl : rk q prov (markEl q prov (A := A)) =
    Set.ncard {x : BB q prov A | (tg x).isFill = true} := by
  rw [rk, bitRank]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  rw [pos_iff]
  constructor
  · rintro ⟨hp, hle, hne⟩
    rcases hx : tg x with ⟨f, d⟩ | _ | ⟨c, d⟩ | d | ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩ <;>
      rw [hx] at hp <;> simp only [Tg.isPos, Bool.false_eq_true] at hp
    · rfl
    · exact absurd (eq_markEl_iff.mpr hx) hne
    · exact absurd hle (not_le_of_tg_lt (by rw [hx, tg_markEl, Tg.lt_iff]; simp [Tg.code]; omega))
  · intro hf
    refine ⟨?_, le_of_tg_lt ?_, fun h => ?_⟩
    · rcases hx : tg x <;> rw [hx] at hf <;> simp_all [Tg.isFill, Tg.isPos]
    · rw [tg_markEl, Tg.lt_iff]
      rcases hx : tg x with ⟨f, d⟩ | _ | _ | _ | _ | _ | _ <;> rw [hx] at hf <;>
        simp only [Tg.isFill, Bool.false_eq_true] at hf
      cases f <;> cases d <;> decide
    · rw [eq_markEl_iff] at h
      rw [h] at hf
      exact Bool.noConfusion hf

end Order

end Proof
