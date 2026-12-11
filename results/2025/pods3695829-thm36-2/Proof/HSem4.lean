import Proof.HSem3

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

set_option linter.unusedSectionVars false

namespace Hard

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A]

/-- The set of universal variables below the position of the bit of a fact. -/
def tgtSet (p : ℕ) (w : A) : Set A :=
  if p = 10 ∨ p = 11 then ∅
  else if p = 12 ∨ p = 13 then {u | Univ u ∧ QPrec u w}
  else if p = 14 ∨ p = 15 then {u | Univ u ∧ (QPrec u w ∨ u = w)}
  else {u | Univ u}

def TgtOK (S : Set A) (x : Out A) : Prop :=
  (tg x = .posB ∧ ∀ u, u ∉ S) ∨ (tg x = .posU ∧ co x 0 ∈ S ∧ ∀ u' ∈ S, ¬ QPrec (co x 0) u')

theorem realize_posTargetF (p : ℕ) {β : Type} (tl : HTag) (xv uv : β) (v : β → A)
    (hu : tl = .posU → Univ (v uv)) :
    (posTargetF p tl xv uv).Realize v ↔
      (tl = .posB ∧ ∀ u, u ∉ tgtSet p (v xv)) ∨
      (tl = .posU ∧ v uv ∈ tgtSet p (v xv) ∧ ∀ u' ∈ tgtSet p (v xv), ¬ QPrec (v uv) u') := by
  unfold posTargetF tgtSet
  by_cases h1 : p = 10 ∨ p = 11
  · cases tl <;> simp [h1]
  by_cases h2 : p = 12 ∨ p = 13
  · cases tl <;> simp [h1, h2, and_assoc]
  by_cases h3 : p = 14 ∨ p = 15
  · cases tl <;> simp [h1, h2, h3, and_assoc]
  · cases tl <;> simp [h1, h2, h3]

theorem get_app_cs {α : Type} (l : List α) (x : α) {n : ℕ} (h1 : (l ++ [x]).length = n + 1)
    (h2 : l.length = n) (i : Fin n) :
    (l ++ [x]).get (Fin.cast h1.symm i.castSucc) = l.get (Fin.cast h2.symm i) := by
  simp only [List.get_eq_getElem, Fin.val_cast, Fin.val_castSucc]
  exact List.getElem_append_left _

theorem get_app_last {α : Type} (l : List α) (x : α) {n : ℕ} (h1 : (l ++ [x]).length = n + 1)
    (h2 : l.length = n) : (l ++ [x]).get (Fin.cast h1.symm (Fin.last n)) = x := by
  simp [h2]

theorem get_app_zero {α : Type} (l : List α) (x : α) {n : ℕ} (h1 : (l ++ [x]).length = n + 1)
    (hl : 0 < l.length) (h0 : 0 < n + 1) :
    (l ++ [x]).get (Fin.cast h1.symm ⟨0, h0⟩) = l.get ⟨0, hl⟩ := by
  simp only [List.get_eq_getElem, Fin.val_cast]
  exact List.getElem_append_left _

theorem bit_iff (p : Edb qH) (l : List (Out A)) (x : Out A) (hl : 0 < l.length) :
    RelOn (rBit p) (l ++ [x]) ↔ RelOn (rDb p) l ∧ TgtOK (tgtSet p.1 (co (l.get ⟨0, hl⟩) 0)) x := by
  obtain ⟨p, hp⟩ := p
  rw [relOn_iff, relOn_iff]
  simp only [rBit, rDb, hRel, bitF, Formula.realize_inf, Formula.realize_relabel]
  have hpos_iff : ∀ (hlen : (l ++ [x]).length = arity qH p + 1) (hlen' : l.length = arity qH p),
      (if h : 0 < arity qH p then
        posTargetF p (tg ((l ++ [x]).get (Fin.cast hlen.symm (Fin.last (arity qH p)))))
          ((⟨0, by omega⟩ : Fin (arity qH p + 1)), (0 : Fin 2)) (Fin.last (arity qH p), 0)
      else posTargetF p (tg ((l ++ [x]).get (Fin.cast hlen.symm (Fin.last (arity qH p)))))
          (Fin.last (arity qH p), 0) (Fin.last (arity qH p), 0)).Realize
        (fun ij => co ((l ++ [x]).get (Fin.cast hlen.symm ij.1)) ij.2) ↔
      TgtOK (tgtSet p (co (l.get ⟨0, hl⟩) 0)) x := by
    intro hlen hlen'
    have h0 : 0 < arity qH p := hlen' ▸ hl
    rw [dif_pos h0, realize_posTargetF]
    · simp only [get_app_last l x hlen hlen', get_app_zero l x hlen hl (by omega)]
      rfl
    · intro h
      simp only [get_app_last l x hlen hlen'] at h ⊢
      exact coord_univ x h
  constructor
  · rintro ⟨hlen, hdb, hpos⟩
    have hlen' : l.length = arity qH p := by simpa using hlen
    simp only [Function.comp_def, get_app_cs l x hlen hlen'] at hdb
    exact ⟨⟨hlen', hdb⟩, (hpos_iff hlen hlen').mp hpos⟩
  · rintro ⟨⟨hlen', hdb⟩, htgt⟩
    have hlen : (l ++ [x]).length = arity qH p + 1 := by simp [hlen']
    refine ⟨hlen, ?_, (hpos_iff hlen hlen').mpr htgt⟩
    simp only [Function.comp_def, get_app_cs l x hlen hlen']
    exact hdb

end Hard
