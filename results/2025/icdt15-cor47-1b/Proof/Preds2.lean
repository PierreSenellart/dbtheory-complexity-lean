import Proof.Preds

/-!
# Equality of numbers, tuples, facts and examples, as formulas
-/

set_option linter.style.haveILetI false

noncomputable section

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Spec Classical

variable {b : ℕ}

section Builders

variable {α : Type}

/-- Every `β`-member of the block of `p` has a `β`-member of the block of `p'` aligned
with it. -/
def halfF (D B : Pred1 b) (k : Fin 3) (β : Pred1 b) (p p' : α) : (Lk b).Formula α :=
  allF ((inBlkF D B (Sum.inr ()) (Sum.inl p) ⊓ β (Sum.inr ())).imp
    (exF (inBlkF D B (Sum.inr ()) (Sum.inl (Sum.inl p')) ⊓
      alF k (Sum.inl (Sum.inr ())) (Sum.inr ()) ⊓ β (Sum.inr ()))))

/-- Both halves. -/
def bothF (D B : Pred1 b) (k : Fin 3) (β : Pred1 b) (p p' : α) : (Lk b).Formula α :=
  halfF D B k β p p' ⊓ halfF D B k β p' p

/-- Equal entry values. -/
def eqvF (p p' : α) : (Lk b).Formula α :=
  bothF (fun y => isDF y) (fun y => sepF y) 0 (fun y => letF .d1 y) p p'

/-- Equal symbols. -/
def eqsF (c c' : α) : (Lk b).Formula α :=
  bothF (fun y => isSF y) (fun y => factCloseF y) 1 (fun y => letF .s1 y) c c'

/-- Equal tuple lengths. -/
def sameLenF (c c' : α) : (Lk b).Formula α :=
  bothF (fun y => sepF y) (fun y => closeF y) 2 (fun _ => ⊤) c c'

/-- `p` is an entry of the tuple ended at `c`. -/
def inTupF (p c : α) : (Lk b).Formula α := inBlkF (fun y => sepF y) (fun y => closeF y) p c

/-- Equal tuples. -/
def sameTupF (c c' : α) : (Lk b).Formula α :=
  sameLenF c c' ⊓ allF (allF ((inTupF (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl c)) ⊓
    inTupF (Sum.inr ()) (Sum.inl (Sum.inl c')) ⊓ alF 2 (Sum.inl (Sum.inr ())) (Sum.inr ())).imp
      (eqvF (Sum.inl (Sum.inr ())) (Sum.inr ()))))

/-- Equal facts. -/
def sameFactF (f f' : α) : (Lk b).Formula α := eqsF f f' ⊓ sameTupF f f'

/-- `f` is a fact of the database read before `c`. -/
def inDBF (f c : α) : (Lk b).Formula α :=
  inBlkF (fun y => factCloseF y) (fun y => factsResetF y) f c

/-- Every fact of the database of `c` is a fact of the database of `c'`. -/
def dbHalfF (c c' : α) : (Lk b).Formula α :=
  allF ((inDBF (Sum.inr ()) (Sum.inl c)).imp
    (exF (inDBF (Sum.inr ()) (Sum.inl (Sum.inl c')) ⊓
      sameFactF (Sum.inl (Sum.inr ())) (Sum.inr ()))))

/-- Equal databases. -/
def sameDBF (c c' : α) : (Lk b).Formula α := dbHalfF c c' ⊓ dbHalfF c' c

/-- Equal examples. -/
def sameExF (c c' : α) : (Lk b).Formula α := sameTupF c c' ⊓ sameDBF c c'

/-- `f` is an atom of the body. -/
def inBodyF (f : α) : (Lk b).Formula α :=
  exF (qF (Sum.inr ()) ⊓ ∼(exF (ltF (Sum.inl (Sum.inr ())) (Sum.inr ()) ⊓ qF (Sum.inr ()))) ⊓
    inDBF (Sum.inl f) (Sum.inr ()))

end Builders

section Sat

variable {w : List Letter} {ρ : (blockB b).Assignment (Fin w.length)} {α : Type}

/-- The three alignment relations are correct. -/
def AlCorrect (ρ : (blockB b).Assignment (Fin w.length)) : Prop :=
  AlRight 0 (IsD w) (IsSep w) ρ ∧ AlRight 1 (IsS w) (FactClose w) ρ ∧
    AlRight 2 (IsSep w) (IsClose w) ρ

theorem forall_fin_blk {D B : ℕ → Prop} {p : ℕ} (hp : p ≤ w.length) {Q : ℕ → Prop} :
    (∀ x : Fin w.length, (x : ℕ) ∈ blk D B p → Q x) ↔ ∀ x ∈ blk D B p, Q x :=
  ⟨fun h x hx => h ⟨x, by have := (mem_blk.mp hx).1; omega⟩ hx, fun h x hx => h x hx⟩

theorem exists_fin_blk {D B : ℕ → Prop} {p : ℕ} (hp : p ≤ w.length) {Q : ℕ → Prop} :
    (∃ x : Fin w.length, (x : ℕ) ∈ blk D B p ∧ Q x) ↔ ∃ x ∈ blk D B p, Q x :=
  ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h⟩,
    fun ⟨x, hx, h⟩ => ⟨⟨x, by have := (mem_blk.mp hx).1; omega⟩, hx, h⟩⟩

theorem sat_halfF {D B β : Pred1 b} {Dn Bn βn : ℕ → Prop} {k : Fin 3}
    (hD : ∀ {γ : Type} (v : γ → Fin w.length) (y : γ), Sat b w ρ (D y) v ↔ Dn (v y))
    (hB : ∀ {γ : Type} (v : γ → Fin w.length) (y : γ), Sat b w ρ (B y) v ↔ Bn (v y))
    (hβ : ∀ {γ : Type} (v : γ → Fin w.length) (y : γ), Sat b w ρ (β y) v ↔ βn (v y))
    (hal : AlRight k Dn Bn ρ) (p p' : α) (v : α → Fin w.length) :
    Sat b w ρ (halfF D B k β p p') v ↔
      ∀ x ∈ blk Dn Bn (v p), βn x → ∃ x' ∈ blk Dn Bn (v p'), bidx Dn Bn x = bidx Dn Bn x' ∧ βn x' := by
  simp only [halfF, sat_allF, sat_imp, sat_inf, sat_exF, sat_inBlkF hD hB, sat_alF, hβ,
    Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h x hx hb
    obtain ⟨x', ⟨hx', hr⟩, hb'⟩ :=
      h ⟨x, by have := (mem_blk.mp hx).1; have := (v p).2; omega⟩ ⟨hx, hb⟩
    exact ⟨x', hx', ((hal _ _).mp hr).2.2, hb'⟩
  · rintro h x ⟨hx, hb⟩
    obtain ⟨x', hx', he, hb'⟩ := h x hx hb
    exact ⟨⟨x', by have := (mem_blk.mp hx').1; have := (v p').2; omega⟩,
      ⟨hx', (hal _ _).mpr ⟨(mem_blk.mp hx).2.1, (mem_blk.mp hx').2.1, he⟩⟩, hb'⟩

theorem hD0 {γ : Type} (v : γ → Fin w.length) (y : γ) :
    Sat b w ρ (isDF y) v ↔ IsD w (v y) := sat_isDF y v
theorem hS0 {γ : Type} (v : γ → Fin w.length) (y : γ) :
    Sat b w ρ (isSF y) v ↔ IsS w (v y) := sat_isSF y v
theorem hSep {γ : Type} (v : γ → Fin w.length) (y : γ) :
    Sat b w ρ (sepF y) v ↔ IsSep w (v y) := sat_sepF y v
theorem hCl {γ : Type} (v : γ → Fin w.length) (y : γ) :
    Sat b w ρ (closeF y) v ↔ IsClose w (v y) := sat_closeF y v
theorem hFC {γ : Type} (v : γ → Fin w.length) (y : γ) :
    Sat b w ρ (factCloseF y) v ↔ FactClose w (v y) := sat_factCloseF y v
theorem hFR {γ : Type} (v : γ → Fin w.length) (y : γ) :
    Sat b w ρ (factsResetF y) v ↔ FactsReset w (v y) := sat_factsResetF y v

theorem sat_eqvF (hal : AlCorrect ρ) (p p' : α) (v : α → Fin w.length) :
    Sat b w ρ (eqvF p p') v ↔ val w (v p) = val w (v p') := by
  unfold eqvF bothF
  rw [sat_inf, sat_halfF hD0 hSep (βn := fun x => lt w x = .d1) (fun v y => sat_letF _ y v) hal.1,
    sat_halfF hD0 hSep (βn := fun x => lt w x = .d1) (fun v y => sat_letF _ y v) hal.1,
    val, val, digsCF_eq, digsCF_eq, ofBits_blk_eq_iff (disj_D w) (fun x => lt w x = .d1)]

theorem sat_eqsF (hal : AlCorrect ρ) (c c' : α) (v : α → Fin w.length) :
    Sat b w ρ (eqsF c c') v ↔ ofBits (symCF w (v c)) = ofBits (symCF w (v c')) := by
  unfold eqsF bothF
  rw [sat_inf, sat_halfF hS0 hFC (βn := fun x => lt w x = .s1) (fun v y => sat_letF _ y v) hal.2.1,
    sat_halfF hS0 hFC (βn := fun x => lt w x = .s1) (fun v y => sat_letF _ y v) hal.2.1,
    symCF_eq, symCF_eq, ofBits_blk_eq_iff (disj_S w) (fun x => lt w x = .s1)]

theorem sat_sameLenF (hal : AlCorrect ρ) (c c' : α) (v : α → Fin w.length) :
    Sat b w ρ (sameLenF c c') v ↔ (tupCF w (v c)).length = (tupCF w (v c')).length := by
  unfold sameLenF bothF
  rw [sat_inf, sat_halfF hSep hCl (βn := fun _ => True) (fun v y => sat_top v) hal.2.2,
    sat_halfF hSep hCl (βn := fun _ => True) (fun v y => sat_top v) hal.2.2,
    tupCF_eq, tupCF_eq, List.length_map, List.length_map, length_blk_eq_iff (disj_T w)]
  simp

theorem sat_inTupF (p c : α) (v : α → Fin w.length) :
    Sat b w ρ (inTupF p c) v ↔ (v p : ℕ) ∈ blk (IsSep w) (IsClose w) (v c) :=
  sat_inBlkF hSep hCl p c v

theorem sat_inDBF (f c : α) (v : α → Fin w.length) :
    Sat b w ρ (inDBF f c) v ↔ (v f : ℕ) ∈ blk (FactClose w) (FactsReset w) (v c) :=
  sat_inBlkF hFC hFR f c v

theorem sat_sameTupF (hal : AlCorrect ρ) (c c' : α) (v : α → Fin w.length) :
    Sat b w ρ (sameTupF c c') v ↔ tupCF w (v c) = tupCF w (v c') := by
  unfold sameTupF
  simp only [sat_inf, sat_sameLenF hal, sat_allF, sat_imp, sat_inTupF, sat_alF,
    sat_eqvF hal, Sum.elim_inl, Sum.elim_inr]
  rw [tupCF_eq, tupCF_eq, map_blk_eq_iff (disj_T w)]
  simp only [List.length_map]
  apply and_congr Iff.rfl
  constructor
  · intro h x hx x' hx' he
    exact h ⟨x, by have := (mem_blk.mp hx).1; have := (v c).2; omega⟩
      ⟨x', by have := (mem_blk.mp hx').1; have := (v c').2; omega⟩
      ⟨⟨hx, hx'⟩, (hal.2.2 _ _).mpr ⟨(mem_blk.mp hx).2.1, (mem_blk.mp hx').2.1, he⟩⟩
  · rintro h x x' ⟨⟨hx, hx'⟩, hr⟩
    exact h x hx x' hx' ((hal.2.2 _ _).mp hr).2.2

theorem sat_sameFactF (hal : AlCorrect ρ) (f f' : α) (v : α → Fin w.length) :
    Sat b w ρ (sameFactF f f') v ↔ factAt w (v f) = factAt w (v f') := by
  unfold sameFactF factAt
  rw [sat_inf, sat_eqsF hal, sat_sameTupF hal, Prod.ext_iff]

theorem sat_sameDBF (hal : AlCorrect ρ) (c c' : α) (v : α → Fin w.length) :
    Sat b w ρ (sameDBF c c') v ↔ (factsCF w (v c)).toFinset = (factsCF w (v c')).toFinset := by
  unfold sameDBF dbHalfF
  simp only [sat_inf, sat_allF, sat_imp, sat_exF, sat_inDBF, sat_sameFactF hal, Sum.elim_inl,
    Sum.elim_inr]
  rw [factsCF_eq, factsCF_eq, toFinset_map_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨y, hy, e⟩ := h1 ⟨x, by have := (mem_blk.mp hx).1; have := (v c).2; omega⟩ hx
      exact ⟨y, hy, e⟩
    · obtain ⟨y, hy, e⟩ := h2 ⟨x, by have := (mem_blk.mp hx).1; have := (v c').2; omega⟩ hx
      exact ⟨y, hy, e⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨y, hy, e⟩ := h1 x hx
      exact ⟨⟨y, by have := (mem_blk.mp hy).1; have := (v c').2; omega⟩, hy, e⟩
    · obtain ⟨y, hy, e⟩ := h2 x hx
      exact ⟨⟨y, by have := (mem_blk.mp hy).1; have := (v c).2; omega⟩, hy, e⟩

theorem sat_sameExF (hal : AlCorrect ρ) (c c' : α) (v : α → Fin w.length) :
    Sat b w ρ (sameExF c c') v ↔ exm w (v c) = exm w (v c') := by
  unfold sameExF exm
  rw [sat_inf, sat_sameTupF hal, sat_sameDBF hal, Prod.ext_iff]
  exact and_comm

theorem sat_inBodyF (f : α) (v : α → Fin w.length) :
    Sat b w ρ (inBodyF f) v ↔ InBody w (v f) := by
  simp only [inBodyF, sat_exF, sat_inf, sat_qF, sat_not, sat_ltF, sat_inDBF, Sum.elim_inl,
    Sum.elim_inr, InBody]
  constructor
  · rintro ⟨r, ⟨hq, hn⟩, hf⟩
    exact ⟨r, r.2, hq, fun j h1 h2 hj => hn ⟨⟨j, h2⟩, h1, hj⟩, hf⟩
  · rintro ⟨r, hr, hq, hn, hf⟩
    exact ⟨⟨r, hr⟩, ⟨hq, fun ⟨j, h1, hj⟩ => hn j h1 j.2 hj⟩, hf⟩

end Sat

end Proof

end
