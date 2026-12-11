import Proof.Gadget3

/-!
# The database of a skeleton

From a skeleton `Hs'` of arcs between vertices `vH h` (with `L f ≥ 1` layers on the arc `f`), the
database consists of a path labelled `α` from `c` to `vH s0`, a path labelled `γ` from `vH t0` to
`d`, and the gadget of every arc. Its simple walks from `c` to `d` are counted by
`∑ p, ∏_{f ∈ p} 2 ^ L f` over the simple walks `p` of the skeleton from `vH s0` to `vH t0`
(`card_db`), and they are labelled `α β^N γ` (`lab_db`).
-/

namespace Proof

open Problem

namespace DB

variable (c d : ℕ) (αs βs γs : List ℕ)

/-- The offset of the constants. -/
def off : ℕ := c + d + 1

/-- The vertices of the `α`-path. -/
def aV (s0 : ℕ) (i : ℕ) : ℕ :=
  if i = 0 then c else if i = αs.length then vH (off c d) s0 else vA (off c d) i

/-- The vertices of the `γ`-path. -/
def gV (t0 : ℕ) (i : ℕ) : ℕ :=
  if i = 0 then vH (off c d) t0 else if i = γs.length then d else vG (off c d) i

/-- The `α`-path. -/
def aPath (s0 : ℕ) : List Fact := pathFacts αs (aV c d αs s0)

/-- The `γ`-path. -/
def gPath (t0 : ℕ) : List Fact := pathFacts γs (gV c d γs t0)

/-- The skeleton arc of the `α`-path. -/
def aE (s0 : ℕ) : Fact := (0, c, vH (off c d) s0)

/-- The skeleton arc of the `γ`-path. -/
def gE (t0 : ℕ) : Fact := (0, vH (off c d) t0, d)

variable {c d αs βs γs}

lemma c_lt : c < off c d := by simp [off]
lemma d_lt : d < off c d := by simp [off]

lemma c_ne_vH {h : ℕ} : c ≠ vH (off c d) h := fun e => by
  have := le_vH (M0 := off c d) h; have := c_lt (c := c) (d := d); omega
lemma d_ne_vH {h : ℕ} : d ≠ vH (off c d) h := fun e => by
  have := le_vH (M0 := off c d) h; have := d_lt (c := c) (d := d); omega
lemma c_ne_vA {j : ℕ} : c ≠ vA (off c d) j := fun e => by
  have := le_vA (M0 := off c d) j; have := c_lt (c := c) (d := d); omega
lemma d_ne_vA {j : ℕ} : d ≠ vA (off c d) j := fun e => by
  have := le_vA (M0 := off c d) j; have := d_lt (c := c) (d := d); omega
lemma c_ne_vG {j : ℕ} : c ≠ vG (off c d) j := fun e => by
  have := le_vG (M0 := off c d) j; have := c_lt (c := c) (d := d); omega
lemma d_ne_vG {j : ℕ} : d ≠ vG (off c d) j := fun e => by
  have := le_vG (M0 := off c d) j; have := d_lt (c := c) (d := d); omega

lemma sw_aPath (hα : αs ≠ []) (s0 : ℕ) :
    SW c (aPath c d αs s0) (vH (off c d) s0) := by
  have hl : 0 < αs.length := List.length_pos_of_ne_nil hα
  have := sw_pathFacts (ls := αs) (vtx := aV c d αs s0) hα (by
    intro i j hi hj h
    unfold aV at h
    split_ifs at h <;> first | omega | skip
    all_goals first
      | exact absurd h c_ne_vH
      | exact absurd h.symm c_ne_vH
      | exact absurd h c_ne_vA
      | exact absurd h.symm c_ne_vA
      | exact absurd h vH_ne_vA
      | exact absurd h.symm vH_ne_vA
      | (simp only [vA_inj] at h; omega))
  simpa [aPath, aV, show αs.length ≠ 0 by omega] using this

lemma sw_gPath (hγ : γs ≠ []) (t0 : ℕ) :
    SW (vH (off c d) t0) (gPath c d γs t0) d := by
  have hl : 0 < γs.length := List.length_pos_of_ne_nil hγ
  have := sw_pathFacts (ls := γs) (vtx := gV c d γs t0) hγ (by
    intro i j hi hj h
    unfold gV at h
    split_ifs at h <;> first | omega | skip
    all_goals first
      | exact absurd h d_ne_vH
      | exact absurd h.symm d_ne_vH
      | exact absurd h d_ne_vG
      | exact absurd h.symm d_ne_vG
      | exact absurd h vH_ne_vG
      | exact absurd h.symm vH_ne_vG
      | (simp only [vG_inj] at h; omega))
  simpa [gPath, gV, show γs.length ≠ 0 by omega] using this

/-! ### The skeleton and the gadgets -/

variable (c d αs βs γs) in
/-- The skeleton: the arcs of `Hs'` and the arcs of the `α`- and `γ`-paths. -/
def Kskel (Hs' : Finset Fact) (s0 t0 : ℕ) : Finset Fact := insert (aE c d s0) (insert (gE c d t0) Hs')

open Classical in
variable (c d αs βs γs) in
/-- The gadgets. -/
noncomputable def Fg (s0 t0 : ℕ) (Lay : Fact → ℕ) (f : Fact) : Finset Fact :=
  if f = aE c d s0 then (aPath c d αs s0).toFinset
  else if f = gE c d t0 then (gPath c d γs t0).toFinset
  else (gadget (off c d) βs f.src f.tgt (Lay f)).toFinset

open Classical in
variable (c d αs βs γs) in
/-- The inner vertices of the gadgets. -/
noncomputable def Ig (s0 t0 : ℕ) (Lay : Fact → ℕ) (f : Fact) : Set ℕ :=
  if f = aE c d s0 then {z | ∃ j, 0 < j ∧ j < αs.length ∧ z = vA (off c d) j}
  else if f = gE c d t0 then {z | ∃ j, 0 < j ∧ j < γs.length ∧ z = vG (off c d) j}
  else Igad (off c d) βs f.src f.tgt (Lay f)

/-- The arcs of a skeleton. -/
structure SkelOK (Hs' : Finset Fact) (Lay : Fact → ℕ) (c d : ℕ) : Prop where
  rel : ∀ f ∈ Hs', f.rel = 0
  src : ∀ f ∈ Hs', ∃ h, f.src = vH (off c d) h
  tgt : ∀ f ∈ Hs', ∃ h, f.tgt = vH (off c d) h
  loop : ∀ f ∈ Hs', f.src ≠ f.tgt
  lay : ∀ f ∈ Hs', 1 ≤ Lay f

variable {Hs' : Finset Fact} {Lay : Fact → ℕ} {s0 t0 : ℕ}

lemma aE_ne_gE : aE c d s0 ≠ gE c d t0 := by
  intro h; simp only [aE, gE, Prod.mk.injEq] at h; exact c_ne_vH h.2.1

lemma aE_not_mem (hS : SkelOK Hs' Lay c d) : aE c d s0 ∉ Hs' := fun h => by
  obtain ⟨x, hx⟩ := hS.src _ h; exact c_ne_vH hx

lemma gE_not_mem (hS : SkelOK Hs' Lay c d) : gE c d t0 ∉ Hs' := fun h => by
  obtain ⟨x, hx⟩ := hS.tgt _ h; exact d_ne_vH hx

lemma Fg_aE : Fg c d αs βs γs s0 t0 Lay (aE c d s0) = (aPath c d αs s0).toFinset := by
  simp [Fg]

lemma Fg_gE : Fg c d αs βs γs s0 t0 Lay (gE c d t0) = (gPath c d γs t0).toFinset := by
  simp [Fg, (aE_ne_gE (c := c) (d := d) (s0 := s0) (t0 := t0)).symm]

lemma Fg_H (hS : SkelOK Hs' Lay c d) {f : Fact} (hf : f ∈ Hs') :
    Fg c d αs βs γs s0 t0 Lay f = (gadget (off c d) βs f.src f.tgt (Lay f)).toFinset := by
  have h1 : f ≠ aE c d s0 := fun h => aE_not_mem hS (h ▸ hf)
  have h2 : f ≠ gE c d t0 := fun h => gE_not_mem hS (h ▸ hf)
  simp [Fg, h1, h2]

lemma Ig_aE : Ig c d αs βs γs s0 t0 Lay (aE c d s0) =
    {z | ∃ j, 0 < j ∧ j < αs.length ∧ z = vA (off c d) j} := by simp [Ig]

lemma Ig_gE : Ig c d αs βs γs s0 t0 Lay (gE c d t0) =
    {z | ∃ j, 0 < j ∧ j < γs.length ∧ z = vG (off c d) j} := by
  simp [Ig, (aE_ne_gE (c := c) (d := d) (s0 := s0) (t0 := t0)).symm]

lemma Ig_H (hS : SkelOK Hs' Lay c d) {f : Fact} (hf : f ∈ Hs') :
    Ig c d αs βs γs s0 t0 Lay f = Igad (off c d) βs f.src f.tgt (Lay f) := by
  have h1 : f ≠ aE c d s0 := fun h => aE_not_mem hS (h ▸ hf)
  have h2 : f ≠ gE c d t0 := fun h => gE_not_mem hS (h ▸ hf)
  simp [Ig, h1, h2]

lemma mem_aPath {g : Fact} : g ∈ aPath c d αs s0 ↔
    ∃ i < αs.length, g = (αs.getD i 0, aV c d αs s0 i, aV c d αs s0 (i + 1)) := mem_pathFacts

lemma mem_gPath {g : Fact} : g ∈ gPath c d γs t0 ↔
    ∃ i < γs.length, g = (γs.getD i 0, gV c d γs t0 i, gV c d γs t0 (i + 1)) := mem_pathFacts

end DB

end Proof
