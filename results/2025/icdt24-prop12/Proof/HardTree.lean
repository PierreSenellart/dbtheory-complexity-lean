import Proof.HardWF

/-!
# The reduction from 3-colorability: the instance read off the output
-/

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

namespace PF.Hard

section TagFacts

variable {A : Type}

theorem chP_bR (t : HT) (a b : Fin 2 → A) : ChP .bR t a b ↔ t = .bG := by
  unfold ChP; cases t <;> simp [chK]

theorem chP_bG (t : HT) (a b : Fin 2 → A) :
    ChP .bG t a b ↔ (t = .bZ1 ∨ t = .bX1 ∨ t = .bX2 ∨ t = .bZ2) ∧ a = b := by
  unfold ChP; cases t <;> simp [chK]

theorem chP_sR (t : HT) (a b : Fin 2 → A) : ChP .sR t a b ↔ t = .sE := by
  unfold ChP; cases t <;> simp [chK]

theorem chP_sE (t : HT) (a b : Fin 2 → A) :
    ChP .sE t a b ↔ (∃ k, t = .sL k) ∧ a = b := by
  unfold ChP; cases t <;> simp [chK]

theorem chP_leaf (s t : HT) (hs : ∀ t, chK s t = 0) (a b : Fin 2 → A) : ¬ ChP s t a b := by
  unfold ChP; simp [hs t]

theorem bitP_none (s t : HT) (hs : ∀ t, bitK s t = 0) (a b : Fin 2 → A) : ¬ BitP s t a b := by
  unfold BitP; simp [hs t]

theorem bitP_bX1 (t : HT) (a b : Fin 2 → A) : BitP .bX1 t a b ↔ t = .pV ∧ a 0 = b 0 := by
  unfold BitP; cases t <;> simp [bitK]

theorem bitP_bX2 (t : HT) (a b : Fin 2 → A) : BitP .bX2 t a b ↔ t = .pV ∧ a 1 = b 0 := by
  unfold BitP; cases t <;> simp [bitK]

theorem bitP_bZ1 (t : HT) (a b : Fin 2 → A) : BitP .bZ1 t a b ↔ t = .pZ1 ∧ a = b := by
  unfold BitP; cases t <;> simp [bitK]

theorem bitP_bZ2 (t : HT) (a b : Fin 2 → A) : BitP .bZ2 t a b ↔ t = .pZ2 ∧ a = b := by
  unfold BitP; cases t <;> simp [bitK]

theorem bitP_sL (k : Fin 7) (t : HT) (a b : Fin 2 → A) : BitP (.sL k) t a b ↔ t = .pC (col k) := by
  unfold BitP
  cases t with
  | pC j =>
    simp only [bitK]
    by_cases h : col k = j
    · simp [h]
    · simp [h, Ne.symm h]
  | _ => simp [bitK]

end TagFacts

section Tree

variable {A : Type} [Language.graph.Structure A] [LinearOrder A]
variable (m : A) (hm : ∀ a, m ≤ a)

/-- The pair `(m, m)`. -/
abbrev mm : Fin 2 → A := ![m, m]

/-- The tuple of an edge. -/
abbrev vp (p : A × A) : Fin 2 → A := ![p.1, p.2]

include hm in
theorem dom_mm (t : HT) (h : domT t = 0) : DomP t (mm m) := by
  unfold DomP; simp only [h, if_true]; exact ⟨hm, hm⟩

include hm in
theorem eq_mm (t : HT) (h : domT t = 0) (w : Fin 2 → A) (hw : DomP t w) : w = mm m := by
  unfold DomP at hw; simp only [h, if_true] at hw
  exact fin2_ext.mpr ⟨le_antisymm (hw.1 m) (hm _), le_antisymm (hw.2 m) (hm _)⟩

/-- An element with tag of domain `0`. -/
def eR (t : HT) (h : domT t = 0) : O A := mk t (mm m) (dom_mm m hm t h)

open Classical in
/-- An element with tag of domain `1` at an edge (a junk element off the edges). -/
noncomputable def gE (t : HT) (p : A × A) : O A :=
  if h : domT t = 1 ∧ Adj p.1 p.2 then mk t (vp p) (by unfold DomP; simp [h.1]; exact h.2)
  else eR m hm .bR rfl

theorem gE_val (t : HT) (ht : domT t = 1) (p : A × A) (hp : Adj p.1 p.2) :
    (gE m hm t p).1 = (t, vp p) := by
  unfold gE; rw [dif_pos ⟨ht, hp⟩]; rfl

/-- The position of a vertex. -/
def gV (a : A) : O A := mk .pV ![a, a] (by unfold DomP; simp [domT])

variable {S : FinPresentation L} (hw : WF S) (e : O A ≃[L] Fin S.card)

/-- The number with exactly one bit, at the position `y`. -/
def oh (y : O A) : ℕ := ofBits ((positions S).map fun q => decide (q = e y))

/-- The number without bits. -/
def z₀ (S : FinPresentation L) : ℕ := ofBits ((positions S).map fun _ => false)

theorem pos_e (q : Fin S.card) : R1 S tpPos q = true ↔ srtT (e.symm q).1.1 = .pos := by
  rw [← pos_O, ← rel1 e]; simp

theorem bit_e (x : O A) (q : Fin S.card) :
    R2 S tpBit (e x) q = true ↔ BitP x.1.1 (e.symm q).1.1 x.1.2 (e.symm q).1.2 := by
  rw [← bit_O, ← rel2 e]; simp

theorem num_oh (x y : O A) (h : ∀ p : O A, srtT p.1.1 = .pos →
    (BitP x.1.1 p.1.1 x.1.2 p.1.2 ↔ p = y)) : numOf S (e x) = oh e y := by
  unfold numOf oh
  congr 1
  apply List.map_congr_left
  intro q hq
  have hq' : R1 S tpPos q = true := by simpa [positions] using hq
  rw [pos_e e] at hq'
  apply Bool.eq_iff_iff.mpr
  rw [bit_e, h _ hq', decide_eq_true_iff]
  constructor
  · rintro rfl; simp
  · rintro rfl; simp

theorem num_z (x : O A) (h : ∀ p : O A, ¬ BitP x.1.1 p.1.1 x.1.2 p.1.2) : numOf S (e x) = z₀ S := by
  unfold numOf z₀
  congr 1
  apply List.map_congr_left
  intro q _
  apply Bool.eq_iff_iff.mpr
  rw [bit_e]
  simp only [Bool.false_eq_true, iff_false]
  exact h _

theorem oh_inj (y y' : O A) (hy : srtT y.1.1 = .pos) (h : oh e y = oh e y') : y = y' := by
  have h1 := ofBits_inj _ _ (by simp) h
  have hmem : e y ∈ positions S := by
    simp only [positions, List.mem_filter, List.mem_finRange, true_and]
    rw [pos_e e]; simpa using hy
  have := List.map_inj_left.mp h1 (e y) hmem
  simpa using this

theorem oh_ne_z (y : O A) (hy : srtT y.1.1 = .pos) : oh e y ≠ z₀ S := by
  intro h
  have h1 := ofBits_inj _ _ (by simp) h
  have hmem : e y ∈ positions S := by
    simp only [positions, List.mem_filter, List.mem_finRange, true_and]
    rw [pos_e e]; simpa using hy
  have := List.map_inj_left.mp h1 (e y) hmem
  simp at this

theorem plab_sym (x : O A) (h : kndT x.1.1 = some .sym) :
    plabOf S (e x) = .sym (numOf S (e x)) := by
  unfold plabOf
  have : R1 S tpSym (e x) = true := (rel1 e tpSym x).mpr ((sym_O x).mpr h)
  simp [this]

theorem plab_nvar (x : O A) (h : kndT x.1.1 = some .nvar) :
    plabOf S (e x) = .nodeVar (numOf S (e x)) := by
  unfold plabOf
  have h1 : R1 S tpSym (e x) = false := by
    apply Bool.eq_false_iff.mpr; rw [ne_eq, rel1 e tpSym x, sym_O, h]; simp
  have h2 : R1 S tpNvar (e x) = true := (rel1 e tpNvar x).mpr ((nvar_O x).mpr h)
  simp [h1, h2]

theorem plab_ivar (x : O A) (h : kndT x.1.1 = some .ivar) :
    plabOf S (e x) = .intVar (numOf S (e x)) := by
  unfold plabOf
  have h1 : R1 S tpSym (e x) = false := by
    apply Bool.eq_false_iff.mpr; rw [ne_eq, rel1 e tpSym x, sym_O, h]; simp
  have h2 : R1 S tpNvar (e x) = false := by
    apply Bool.eq_false_iff.mpr; rw [ne_eq, rel1 e tpNvar x, nvar_O, h]; simp
  have h3 : R1 S tpTvar (e x) = false := by
    apply Bool.eq_false_iff.mpr; rw [ne_eq, rel1 e tpTvar x, tvar_O, h]; simp
  have h4 : R1 S tpIvar (e x) = true := (rel1 e tpIvar x).mpr ((ivar_O x).mpr h)
  simp [h1, h2, h3, h4]

include hw in
theorem tau_kids {β : Type} (lab : Fin S.card → β) (x : O A) (l : List (O A))
    (hl : l.Pairwise fun a b => RelMap tpLt ![a, b]) (hmem : ∀ y, y ∈ l ↔ RelMap tpChild ![x, y]) :
    tau S lab (e x) = .node (lab (e x)) (l.map fun y => tau S lab (e y)) := by
  rw [tau_eq hw, ← map_eq_kids e hw x l hl hmem, List.map_map]
  rfl

include hw in
theorem tau_leaf {β : Type} (lab : Fin S.card → β) (x : O A) (hx : ∀ t, chK x.1.1 t = 0) :
    tau S lab (e x) = .node (lab (e x)) [] := by
  rw [tau_kids hw e lab x [] (by simp)]
  · rfl
  · intro y
    simp only [List.not_mem_nil, false_iff, child_O]
    exact chP_leaf _ _ hx _ _

end Tree

end PF.Hard
