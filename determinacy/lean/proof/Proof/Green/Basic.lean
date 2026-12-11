import Proof.Spider.L01

/-!
# Level 2: green graphs and their rewriting rules; precompilation (Section VI of the paper)

A green graph has edges labelled by `Option ℕ`: `none` is the full green spider `✩`, `some l`
the green upper 1-lame spider `✩^l`.  A green graph rule `l1 ⋄ l2 ⇔ l3 ⋄ l4` is an equivalence.
`precompile T` is the list of level-1 rules simulating `T` (Definition 9 of the paper).

The uniform view `ed amp w u` of an edge: `w` is the vertex shared by the two edges of a rule
(antenna for `&`, tail for `/`) and `u` the free one.
-/

set_option linter.unusedSectionVars false

namespace Green

open Spider CQ3

/-- Edge with shared end `w` and free end `u`: `(tail, antenna)`. -/
def ed {W : Type} (amp : Bool) (w u : W) : W × W := if amp then (u, w) else (w, u)

/-- A green graph. -/
abbrev GG (V : Type) := Option ℕ → V → V → Prop

/-- A green graph rule `l1 ⋄ l2 ⇔ l3 ⋄ l4` (`amp`: `⋄ = &`, sharing the antenna). -/
structure GRule where
  amp : Bool
  l1 : Option ℕ
  l2 : Option ℕ
  l3 : Option ℕ
  l4 : Option ℕ
  deriving DecidableEq

/-- `G` satisfies the rule `r`. -/
def GRule.Sat {V : Type} (G : GG V) (r : GRule) : Prop :=
  ∀ u u' : V, (∃ w, G r.l1 (ed r.amp w u).1 (ed r.amp w u).2 ∧
      G r.l2 (ed r.amp w u').1 (ed r.amp w u').2) ↔
    (∃ w, G r.l3 (ed r.amp w u).1 (ed r.amp w u).2 ∧ G r.l4 (ed r.amp w u').1 (ed r.amp w u').2)

/-- A 1-2 pattern. -/
def Pattern12 {V : Type} (G : GG V) : Prop := ∃ x x' y, G (some 1) x y ∧ G (some 2) x' y

/-- `T` finitely leads to the red spider (level 2). -/
def FinLeads2 (T : List GRule) : Prop :=
  ∀ (V : Type) [Finite V] (G : GG V), (∀ r ∈ T, r.Sat G) → (∃ x y, G none x y) → Pattern12 G

/-! ## Uniform view of level-1 rules -/

/-- `Rule.Sat` with the shared vertex made explicit. -/
def SatU {W : Type} (E : Sp → W → W → Prop) (ρ : Rule) : Prop :=
  ∀ S1 S2 u u' w, E S1 (ed ρ.amp w u).1 (ed ρ.amp w u).2 → E S2 (ed ρ.amp w u').1 (ed ρ.amp w u').2 →
    S1.col = S2.col → appl ρ.f1 S1 → appl ρ.f2 S2 →
    ∃ w', E (app ρ.f1 S1) (ed ρ.amp w' u).1 (ed ρ.amp w' u).2 ∧
      E (app ρ.f2 S2) (ed ρ.amp w' u').1 (ed ρ.amp w' u').2

theorem sat_iff_satU {W : Type} (E : Sp → W → W → Prop) (ρ : Rule) : Rule.Sat E ρ ↔ SatU E ρ := by
  obtain ⟨amp, f1, f2⟩ := ρ
  cases amp
  · simp only [Rule.Sat, SatU, ed]
    constructor
    · intro h S1 S2 u u' w h1 h2 hc ha1 ha2
      exact h S1 S2 w u u' h1 h2 hc ha1 ha2
    · intro h S1 S2 x y y' h1 h2 hc ha1 ha2
      exact h S1 S2 y y' x h1 h2 hc ha1 ha2
  · simp only [Rule.Sat, SatU, ed]
    constructor
    · intro h S1 S2 u u' w h1 h2 hc ha1 ha2
      exact h S1 S2 u u' w h1 h2 hc ha1 ha2
    · intro h S1 S2 x x' y h1 h2 hc ha1 ha2
      exact h S1 S2 x x' y h1 h2 hc ha1 ha2

/-! ## Precompilation -/

/-- Offset of the lower indices used by the rules of `T`. -/
def K : ℕ := 4

def r1 : Rule := ⟨true, ⟨some 1, some 1⟩, ⟨some 2, some 2⟩⟩
def r2 : Rule := ⟨true, ⟨some 3, some 1⟩, ⟨some 4, some 2⟩⟩
def r3 : Rule := ⟨true, ⟨some 3, none⟩, ⟨some 4, some 3⟩⟩

/-- The two level-1 rules simulating the `i`-th green graph rule. -/
def pre (i : ℕ) (r : GRule) : List Rule :=
  [⟨r.amp, ⟨r.l1, some (K + 2 * i)⟩, ⟨r.l2, some (K + 2 * i + 1)⟩⟩,
    ⟨r.amp, ⟨r.l3, some (K + 2 * i)⟩, ⟨r.l4, some (K + 2 * i + 1)⟩⟩]

def preList : ℕ → List GRule → List Rule
  | _, [] => []
  | i, r :: T => pre i r ++ preList (i + 1) T

def precompile (T : List GRule) : List Rule := [r1, r2, r3] ++ preList 0 T

theorem mem_preList {i : ℕ} {T : List GRule} {ρ : Rule} :
    ρ ∈ preList i T ↔ ∃ j r, T[j]? = some r ∧ ρ ∈ pre (i + j) r := by
  induction T generalizing i with
  | nil => simp [preList]
  | cons r T ih =>
    simp only [preList, List.mem_append, ih]
    constructor
    · rintro (h | ⟨j, r', hj, h⟩)
      · exact ⟨0, r, rfl, by simpa using h⟩
      · exact ⟨j + 1, r', by simpa using hj, by rw [show i + (j + 1) = i + 1 + j by omega]; exact h⟩
    · rintro ⟨j, r', hj, h⟩
      cases j with
      | zero => simp at hj; subst hj; exact Or.inl (by simpa using h)
      | succ j =>
        exact Or.inr ⟨j, r', by simpa using hj, by rw [show i + 1 + j = i + (j + 1) by omega]; exact h⟩

theorem mem_precompile {T : List GRule} {ρ : Rule} :
    ρ ∈ precompile T ↔ ρ = r1 ∨ ρ = r2 ∨ ρ = r3 ∨ ∃ j r, T[j]? = some r ∧ ρ ∈ pre j r := by
  simp [precompile, mem_preList]

theorem pre_mem {T : List GRule} {j : ℕ} {r : GRule} (h : T[j]? = some r) {ρ : Rule}
    (hρ : ρ ∈ pre j r) : ρ ∈ precompile T :=
  mem_precompile.2 (Or.inr (Or.inr (Or.inr ⟨j, r, h, hρ⟩)))

/-! ## (A1): a level-1 model gives a level-2 model -/

/-- The green graph of a swarm. -/
def greenOf {W : Type} (E : Sp → W → W → Prop) : GG W := fun l x y => E ⟨.green, l, none⟩ x y

theorem app_green_pre (l : Option ℕ) (J : ℕ) :
    app ⟨l, some J⟩ ⟨.green, l, none⟩ = ⟨.red, none, some J⟩ := by
  cases l <;> rfl

theorem app_red_pre (l : Option ℕ) (J : ℕ) :
    app ⟨l, some J⟩ ⟨.red, none, some J⟩ = ⟨.green, l, none⟩ := by
  cases l <;> rfl

theorem appl_green_pre (l : Option ℕ) (J : Option ℕ) : appl ⟨l, J⟩ ⟨.green, l, none⟩ :=
  ⟨Or.inr rfl, Or.inl rfl⟩

theorem appl_red_pre (l : Option ℕ) (J : ℕ) : appl ⟨l, some J⟩ ⟨.red, none, some J⟩ :=
  ⟨Or.inl rfl, Or.inr rfl⟩

theorem greenOf_sat {W : Type} {E : Sp → W → W → Prop} {T : List GRule}
    (hE : ∀ ρ ∈ precompile T, Rule.Sat E ρ) : ∀ r ∈ T, r.Sat (greenOf E) := by
  intro r hr
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
  have hj' : T[j]? = some T[j] := List.getElem?_eq_getElem hj
  set r := T[j]
  have hA := (sat_iff_satU E _).1 (hE _ (pre_mem hj' (ρ := (pre j r)[0]'(by simp [pre])) (by simp [pre])))
  have hB := (sat_iff_satU E _).1 (hE _ (pre_mem hj' (ρ := (pre j r)[1]'(by simp [pre])) (by simp [pre])))
  simp only [pre, List.getElem_cons_zero, List.getElem_cons_succ] at hA hB
  intro u u'
  constructor
  · rintro ⟨w, h1, h2⟩
    obtain ⟨w', g1, g2⟩ := hA _ _ u u' w h1 h2 rfl (appl_green_pre _ _) (appl_green_pre _ _)
    simp only [app_green_pre] at g1 g2
    obtain ⟨w'', k1, k2⟩ := hB _ _ u u' w' g1 g2 rfl (appl_red_pre _ _) (appl_red_pre _ _)
    simp only [app_red_pre] at k1 k2
    exact ⟨w'', k1, k2⟩
  · rintro ⟨w, h1, h2⟩
    obtain ⟨w', g1, g2⟩ := hB _ _ u u' w h1 h2 rfl (appl_green_pre _ _) (appl_green_pre _ _)
    simp only [app_green_pre] at g1 g2
    obtain ⟨w'', k1, k2⟩ := hA _ _ u u' w' g1 g2 rfl (appl_red_pre _ _) (appl_red_pre _ _)
    simp only [app_red_pre] at k1 k2
    exact ⟨w'', k1, k2⟩

/-- **(A1)** -/
theorem finLeads_precompile {T : List GRule} (h : FinLeads2 T) : FinLeads (precompile T) := by
  intro W _ E hE hg
  obtain ⟨x, x', y, h1, h2⟩ := h W (greenOf E) (greenOf_sat hE) hg
  have s1 := hE r1 (by simp [precompile])
  have s2 := hE r2 (by simp [precompile])
  have s3 := hE r3 (by simp [precompile])
  simp only [Rule.Sat, r1, r2, r3] at s1 s2 s3
  obtain ⟨y1, g1, g2⟩ := s1 _ _ x x' y h1 h2 rfl ⟨Or.inr rfl, Or.inl rfl⟩ ⟨Or.inr rfl, Or.inl rfl⟩
  obtain ⟨y2, k1, k2⟩ := s2 _ _ x x' y1 g1 g2 rfl ⟨Or.inl rfl, Or.inr rfl⟩ ⟨Or.inl rfl, Or.inr rfl⟩
  obtain ⟨y3, m1, -⟩ := s3 _ _ x x' y2 k1 k2 rfl ⟨Or.inr rfl, Or.inl rfl⟩ ⟨Or.inr rfl, Or.inl rfl⟩
  exact ⟨x, y3, m1⟩

end Green
