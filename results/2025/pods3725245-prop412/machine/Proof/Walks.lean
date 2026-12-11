import Proof.Defs

/-!
# The `L`-walks of the encoding

Every `L`-walk of the encoding of a graph is one of the nine matches of one gadget copy, and the
matches of a copy form (after condensation) the odd path `P 0, …, P 9` of Figure 4c of the full
version: every match contains two consecutive facts `P i`, `P (i+1)`.
-/

namespace Proof

open Problem Cslib.Complexity

/-- The condensed odd path of a gadget copy (Figure 4c of the full version). -/
def P (u v j : ℕ) : ℕ → Fact
  | 0 => F u
  | 1 => (nd j 1, .b, nd j 2)
  | 2 => (nd j 4, .x, nd j 1)
  | 3 => (nd j 1, .d, nd j 3)
  | 4 => (nd j 8, .c, nd j 7)
  | 5 => (nd j 9, .d, nd j 10)
  | 6 => (nd j 12, .x, nd j 9)
  | 7 => (nd j 13, .a, nd j 12)
  | 8 => (nd j 15, .b, nd j 16)
  | _ => F v

/-- The nine matches of a gadget copy (Figure 4b of the full version); `M u v j i` contains
`P u v j i` and `P u v j (i+1)`. -/
def M (u v j : ℕ) : ℕ → List Fact
  | 0 => [F u, (32 * u + 1, .x, nd j 1), (nd j 1, .b, nd j 2)]
  | 1 => [(nd j 5, .a, nd j 4), (nd j 4, .x, nd j 1), (nd j 1, .b, nd j 2)]
  | 2 => [(nd j 6, .c, nd j 4), (nd j 4, .x, nd j 1), (nd j 1, .d, nd j 3)]
  | 3 => [(nd j 8, .c, nd j 7), (nd j 7, .x, nd j 1), (nd j 1, .d, nd j 3)]
  | 4 => [(nd j 8, .c, nd j 7), (nd j 7, .x, nd j 9), (nd j 9, .d, nd j 10)]
  | 5 => [(nd j 14, .c, nd j 12), (nd j 12, .x, nd j 9), (nd j 9, .d, nd j 10)]
  | 6 => [(nd j 13, .a, nd j 12), (nd j 12, .x, nd j 9), (nd j 9, .b, nd j 11)]
  | 7 => [(nd j 13, .a, nd j 12), (nd j 12, .x, nd j 15), (nd j 15, .b, nd j 16)]
  | _ => [F v, (32 * v + 1, .x, nd j 15), (nd j 15, .b, nd j 16)]

variable {G : Graph}

theorem mem_gadgetFacts {f : Fact} :
    f ∈ gadgetFacts G ↔ ∃ e ∈ (goodEdges G).zipIdx, f ∈ gadget e.1.1 e.1.2 e.2 := by
  simp [gadgetFacts, List.mem_flatMap]

macro "gadget_cases" hf:ident : tactic =>
  `(tactic| (
    simp only [gadget, List.mem_cons, List.mem_nil_iff, or_false] at $hf:ident
    rcases $hf:ident with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh <;> subst hh))

theorem in_t {f : Fact} (hf : f ∈ gadgetFacts G) {w : ℕ} (h : f.head = 32 * w + 1) :
    f = F w := by
  obtain ⟨⟨⟨u, v⟩, j⟩, -, hf⟩ := mem_gadgetFacts.1 hf
  gadget_cases hf <;> simp [Fact.head, nd, F] at h ⊢ <;> omega

theorem in_nd4 {f : Fact} (hf : f ∈ gadgetFacts G) {j : ℕ} (h : f.head = nd j 4) :
    f = (nd j 5, .a, nd j 4) ∨ f = (nd j 6, .c, nd j 4) := by
  obtain ⟨⟨⟨u, v⟩, j'⟩, -, hf⟩ := mem_gadgetFacts.1 hf
  gadget_cases hf <;> simp [Fact.head, nd, F] at h ⊢ <;> omega

theorem in_nd7 {f : Fact} (hf : f ∈ gadgetFacts G) {j : ℕ} (h : f.head = nd j 7) :
    f = (nd j 8, .c, nd j 7) := by
  obtain ⟨⟨⟨u, v⟩, j'⟩, -, hf⟩ := mem_gadgetFacts.1 hf
  gadget_cases hf <;> simp [Fact.head, nd, F] at h ⊢ <;> omega

theorem in_nd12 {f : Fact} (hf : f ∈ gadgetFacts G) {j : ℕ} (h : f.head = nd j 12) :
    f = (nd j 13, .a, nd j 12) ∨ f = (nd j 14, .c, nd j 12) := by
  obtain ⟨⟨⟨u, v⟩, j'⟩, -, hf⟩ := mem_gadgetFacts.1 hf
  gadget_cases hf <;> simp [Fact.head, nd, F] at h ⊢ <;> omega

theorem out_nd1 {f : Fact} (hf : f ∈ gadgetFacts G) {j : ℕ} (h : f.tail = nd j 1) :
    f = (nd j 1, .b, nd j 2) ∨ f = (nd j 1, .d, nd j 3) := by
  obtain ⟨⟨⟨u, v⟩, j'⟩, -, hf⟩ := mem_gadgetFacts.1 hf
  gadget_cases hf <;> simp [Fact.tail, nd, F] at h ⊢ <;> omega

theorem out_nd9 {f : Fact} (hf : f ∈ gadgetFacts G) {j : ℕ} (h : f.tail = nd j 9) :
    f = (nd j 9, .b, nd j 11) ∨ f = (nd j 9, .d, nd j 10) := by
  obtain ⟨⟨⟨u, v⟩, j'⟩, -, hf⟩ := mem_gadgetFacts.1 hf
  gadget_cases hf <;> simp [Fact.tail, nd, F] at h ⊢ <;> omega

theorem out_nd15 {f : Fact} (hf : f ∈ gadgetFacts G) {j : ℕ} (h : f.tail = nd j 15) :
    f = (nd j 15, .b, nd j 16) := by
  obtain ⟨⟨⟨u, v⟩, j'⟩, -, hf⟩ := mem_gadgetFacts.1 hf
  gadget_cases hf <;> simp [Fact.tail, nd, F] at h ⊢ <;> omega

/-- The shape of an `L`-walk: three facts, labeled `axb` or `cxd`, chained. -/
theorem walk_shape {D : Database} {w : List Fact} (hw : IsWalk D w) (hl : walkLabel w ∈ L) :
    ∃ f₁ f₂ f₃, w = [f₁, f₂, f₃] ∧ f₁ ∈ D ∧ f₂ ∈ D ∧ f₃ ∈ D ∧
      f₁.head = f₂.tail ∧ f₂.head = f₃.tail ∧
      ((f₁.label = .a ∧ f₂.label = .x ∧ f₃.label = .b) ∨
        (f₁.label = .c ∧ f₂.label = .x ∧ f₃.label = .d)) := by
  obtain ⟨hmem, hchain⟩ := hw
  rcases w with _ | ⟨f₁, _ | ⟨f₂, _ | ⟨f₃, _ | ⟨f₄, w⟩⟩⟩⟩ <;>
    simp [walkLabel, L] at hl
  refine ⟨f₁, f₂, f₃, rfl, hmem _ (by simp), hmem _ (by simp), hmem _ (by simp), ?_, ?_, hl⟩
  · simp only [List.isChain_cons_cons] at hchain; exact hchain.1
  · simp only [List.isChain_cons_cons] at hchain; exact hchain.2.1

/-- **Every `L`-walk of the encoding contains two consecutive facts of the odd path of some
gadget copy.** -/
theorem walk_hits {w : List Fact} (hw : IsWalk (gadgetFacts G).toFinset w)
    (hl : walkLabel w ∈ L) :
    ∃ e ∈ (goodEdges G).zipIdx, ∃ i < 9,
      P e.1.1 e.1.2 e.2 i ∈ w ∧ P e.1.1 e.1.2 e.2 (i + 1) ∈ w := by
  obtain ⟨f₁, f₂, f₃, rfl, h₁, h₂, h₃, c₁, c₂, hlab⟩ := walk_shape hw hl
  rw [List.mem_toFinset] at h₁ h₂ h₃
  obtain ⟨⟨⟨u, v⟩, j⟩, he, hf₂⟩ := mem_gadgetFacts.1 h₂
  simp only [gadget, List.mem_cons, List.mem_nil_iff, or_false] at hf₂
  rcases hf₂ with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh <;> subst hh <;>
    simp only [Fact.label, reduceCtorEq, false_and, and_false, or_false] at hlab
  · -- `t_u --x--> 1`
    have e₁ := in_t h₁ c₁
    subst e₁
    rcases out_nd1 h₃ c₂.symm with rfl | rfl
    · exact ⟨_, he, 0, by norm_num, by simp [P], by simp [P]⟩
    · simp at hlab
  · -- `4 --x--> 1`
    rcases in_nd4 h₁ c₁ with rfl | rfl <;> rcases out_nd1 h₃ c₂.symm with rfl | rfl <;>
      simp at hlab
    · exact ⟨_, he, 1, by norm_num, by simp [P], by simp [P]⟩
    · exact ⟨_, he, 2, by norm_num, by simp [P], by simp [P]⟩
  · -- `7 --x--> 1`
    have e₁ := in_nd7 h₁ c₁
    subst e₁
    rcases out_nd1 h₃ c₂.symm with rfl | rfl <;> simp at hlab
    exact ⟨_, he, 3, by norm_num, by simp [P], by simp [P]⟩
  · -- `7 --x--> 9`
    have e₁ := in_nd7 h₁ c₁
    subst e₁
    rcases out_nd9 h₃ c₂.symm with rfl | rfl <;> simp at hlab
    exact ⟨_, he, 4, by norm_num, by simp [P], by simp [P]⟩
  · -- `12 --x--> 9`
    rcases in_nd12 h₁ c₁ with rfl | rfl <;> rcases out_nd9 h₃ c₂.symm with rfl | rfl <;>
      simp at hlab
    · exact ⟨_, he, 6, by norm_num, by simp [P], by simp [P]⟩
    · exact ⟨_, he, 5, by norm_num, by simp [P], by simp [P]⟩
  · -- `12 --x--> 15`
    have e₃ := out_nd15 h₃ c₂.symm
    subst e₃
    rcases in_nd12 h₁ c₁ with rfl | rfl <;> simp at hlab
    exact ⟨_, he, 7, by norm_num, by simp [P], by simp [P]⟩
  · -- `t_v --x--> 15`
    have e₁ := in_t h₁ c₁
    subst e₁
    have e₃ := out_nd15 h₃ c₂.symm
    subst e₃
    exact ⟨_, he, 8, by norm_num, by simp [P], by simp [P]⟩

/-- Each of the nine matches of a gadget copy is an `L`-walk of the encoding. -/
theorem M_walk {e : (ℕ × ℕ) × ℕ} (he : e ∈ (goodEdges G).zipIdx) {i : ℕ} (hi : i < 9) :
    IsWalk (gadgetFacts G).toFinset (M e.1.1 e.1.2 e.2 i) ∧
      walkLabel (M e.1.1 e.1.2 e.2 i) ∈ L := by
  have hD : ∀ f ∈ gadget e.1.1 e.1.2 e.2, f ∈ (gadgetFacts G).toFinset :=
    fun f hf => List.mem_toFinset.2 (mem_gadgetFacts.2 ⟨e, he, hf⟩)
  refine ⟨⟨fun f hf => hD f ?_, ?_⟩, ?_⟩
  · interval_cases i <;> simp only [M, List.mem_cons, List.mem_nil_iff, or_false] at hf <;>
      rcases hf with rfl | rfl | rfl <;> simp [gadget]
  · interval_cases i <;> simp [M, Fact.head, Fact.tail]
  · interval_cases i <;> simp [M, walkLabel, L, Fact.label]

end Proof
