import Proof.PcpExpr
import Proof.Lists
import DescriptiveComplexity.Problems.Pcp

/-!
# Words of a Post correspondence system, and its literal relation
-/

open Problem FirstOrder Language DescriptiveComplexity DescriptiveComplexity.Pcp

namespace Proof

section Words

variable {A : Type} [Language.pcp.Structure A]

/-- A word for the letter relation `W` (`UAt` or `VAt`). -/
def IsWord (W : A → A → A → Prop) (d : A) (w : List A) : Prop :=
  ∃ ps : List A, ps.Pairwise OrdLt ∧ (∀ p, p ∈ ps ↔ ∃ c, W d p c) ∧ List.Forall₂ (W d) ps w

theorem isWordU_iff (d : A) (w : List A) : IsWordU d w ↔ IsWord UAt d w := Iff.rfl
theorem isWordV_iff (d : A) (w : List A) : IsWordV d w ↔ IsWord VAt d w := Iff.rfl

variable (W : A → A → A → Prop)

theorem ordLt_irrefl (x : A) : ¬OrdLt x x := fun h => h.2 rfl

theorem ordLt_trans (hwf : IsWF A) {x y z : A} (h1 : OrdLt x y) (h2 : OrdLt y z) : OrdLt x z := by
  refine ⟨hwf.ord_trans _ _ _ h1.1 h2.1, fun e => ?_⟩
  subst e
  exact h1.2 (hwf.ord_antisymm _ _ h1.1 h2.1)

theorem ordLt_asymm (hwf : IsWF A) {x y : A} (h1 : OrdLt x y) (h2 : OrdLt y x) : False :=
  h1.2 (hwf.ord_antisymm _ _ h1.1 h2.1)

theorem exists_pos [Finite A] (hwf : IsWF A) (d : A) :
    ∃ ps : List A, ps.Pairwise OrdLt ∧ ∀ p, p ∈ ps ↔ ∃ c, W d p c := by
  classical
  have := Fintype.ofFinite A
  obtain ⟨l, h1, h2⟩ := exists_sorted (OrdLt (A := A)) _ (Finset.univ.filter (fun p => ∃ c, W d p c))
    rfl (fun x _ => ordLt_irrefl x) (fun x _ y _ z _ => ordLt_trans hwf)
    (fun x _ y _ hxy => by
      rcases hwf.ord_total x y with h | h
      · exact Or.inl ⟨h, hxy⟩
      · exact Or.inr ⟨h, Ne.symm hxy⟩)
  exact ⟨l, h1, fun p => by simpa using h2 p⟩

open Classical in
/-- The positions of the word of `d`, in increasing order. -/
noncomputable def pos (d : A) : List A :=
  if h : ∃ ps : List A, ps.Pairwise OrdLt ∧ ∀ p, p ∈ ps ↔ ∃ c, W d p c then Classical.choose h
  else []

theorem pos_spec [Finite A] (hwf : IsWF A) (d : A) :
    (pos W d).Pairwise OrdLt ∧ ∀ p, p ∈ pos W d ↔ ∃ c, W d p c := by
  have h := exists_pos W hwf d
  simp only [pos, dif_pos h]
  exact Classical.choose_spec h

open Classical in
/-- The letter at a position. -/
noncomputable def lett (d p : A) : A := if h : ∃ c, W d p c then Classical.choose h else d

theorem lett_spec {d p : A} (h : ∃ c, W d p c) : W d p (lett W d p) := by
  simp only [lett, dif_pos h]
  exact Classical.choose_spec h

/-- The word of `d`. -/
noncomputable def word (d : A) : List A := (pos W d).map (lett W d)

theorem isWord_word [Finite A] (hwf : IsWF A) (d : A) : IsWord W d (word W d) := by
  obtain ⟨h1, h2⟩ := pos_spec W hwf d
  refine ⟨pos W d, h1, h2, ?_⟩
  rw [word, List.forall₂_map_right_iff]
  exact List.forall₂_same.mpr fun p hp => lett_spec W ((h2 p).mp hp)

theorem isWord_unique [Finite A] (hwf : IsWF A)
    (hfun : ∀ d p c c', W d p c → W d p c' → c = c') {d : A} {w : List A} (h : IsWord W d w) :
    w = word W d := by
  obtain ⟨ps, h1, h2, h3⟩ := h
  obtain ⟨g1, g2⟩ := pos_spec W hwf d
  have hps : ps = pos W d := pairwise_eq h1 g1 (fun x => (h2 x).trans (g2 x).symm)
    (fun a _ b _ hab hba => ordLt_asymm hwf hab hba)
  rw [word, ← hps]
  clear h1 h2 g1 g2 hps
  induction h3 with
  | nil => rfl
  | @cons p c ps cs hpc _ ih =>
    simp only [List.map_cons, ih, List.cons.injEq, and_true]
    exact hfun d p c _ hpc (lett_spec W ⟨c, hpc⟩)

end Words

/-! ### Lists of positions of a sequence of occurrences -/

section Pos

variable {A : Type} [Language.pcp.Structure A]

/-- The positions `(o, p)` of the occurrences `os` (with dominoes `dm`), in
lexicographic order. -/
def TPof (ps : A → List A) (os : List ℕ) (dm : ℕ → A) : List (ℕ × A) :=
  os.flatMap fun o => (ps (dm o)).map fun p => (o, p)

theorem mem_TPof (ps : A → List A) (os : List ℕ) (dm : ℕ → A) (x : ℕ × A) :
    x ∈ TPof ps os dm ↔ x.1 ∈ os ∧ x.2 ∈ ps (dm x.1) := by
  obtain ⟨o, p⟩ := x
  simp only [TPof, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨o', ho', p', hp', rfl, rfl⟩; exact ⟨ho', hp'⟩
  · rintro ⟨ho, hp⟩; exact ⟨o, ho, p, hp, rfl, rfl⟩

theorem flatten_TPof (ps : A → List A) (os : List ℕ) (dm : ℕ → A) (lt : A → A → A) :
    ((os.map dm).map fun a => (ps a).map (lt a)).flatten =
      (TPof ps os dm).map fun x => lt (dm x.1) x.2 := by
  simp [TPof, List.flatten_eq_flatMap, List.map_flatMap, List.flatMap_map, Function.comp_def]

/-- The lexicographic order. -/
def LexP (R : ℕ → ℕ → Prop) (x y : ℕ × A) : Prop := R x.1 y.1 ∨ (x.1 = y.1 ∧ OrdLt x.2 y.2)

theorem pairwise_TPof (ps : A → List A) (os : List ℕ) (dm : ℕ → A) (R : ℕ → ℕ → Prop)
    (hos : os.Pairwise R) (hps : ∀ a, (ps a).Pairwise OrdLt) :
    (TPof ps os dm).Pairwise (LexP R) := by
  rw [TPof, List.pairwise_flatMap]
  refine ⟨fun o _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact (hps _).imp fun h => Or.inr ⟨rfl, h⟩
  · refine hos.imp fun h => ?_
    intro x hx y hy
    simp only [List.mem_map] at hx hy
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, rfl⟩ := hy
    exact Or.inl h

theorem lexP_asym (hwf : IsWF A) (R : ℕ → ℕ → Prop) (S : Set ℕ)
    (hR : ∀ o ∈ S, ∀ o' ∈ S, R o o' → ¬R o' o) (x y : ℕ × A) (hx : x.1 ∈ S) (hy : y.1 ∈ S)
    (h1 : LexP R x y) (h2 : LexP R y x) : False := by
  rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
  · exact hR _ hx _ hy h1 h2
  · rw [e2] at h1; exact hR _ hx _ hx h1 h1
  · rw [e1] at h2; exact hR _ hy _ hy h2 h2
  · exact ordLt_asymm hwf h1 h2

end Pos

/-! ### The literal relation -/

section Lit

variable {A : Type} [Language.pcp.Structure A] (vl : A → ℕ)

/-- The instance, as a relation of tagged 4-tuples. -/
def LitSet : Set (List ℕ) :=
  {t | (∃ d, DomG d ∧ t = [1, vl d, 0, 0]) ∨
    (∃ d p c, UAt d p c ∧ t = [2, vl d, vl p, vl c]) ∨
    (∃ d p c, VAt d p c ∧ t = [3, vl d, vl p, vl c]) ∨
    (∃ a b, Ord a b ∧ t = [4, vl a, vl b, 0]) ∨
    (∃ a, t = [5, vl a, 0, 0])}

/-- With the base tuple. -/
def LitB : Set (List ℕ) := {t | t ∈ LitSet vl ∨ t = base}

theorem mem_lit1 (x y z : ℕ) : [1, x, y, z] ∈ LitB vl ↔ ∃ d, DomG d ∧ x = vl d ∧ y = 0 ∧ z = 0 := by
  simp [LitB, LitSet, base]

theorem mem_lit2 (x y z : ℕ) : [2, x, y, z] ∈ LitB vl ↔
    ∃ d p c, UAt d p c ∧ x = vl d ∧ y = vl p ∧ z = vl c := by
  simp [LitB, LitSet, base]

theorem mem_lit3 (x y z : ℕ) : [3, x, y, z] ∈ LitB vl ↔
    ∃ d p c, VAt d p c ∧ x = vl d ∧ y = vl p ∧ z = vl c := by
  simp [LitB, LitSet, base]

theorem mem_lit4 (x y z : ℕ) : [4, x, y, z] ∈ LitB vl ↔ ∃ a b, Ord a b ∧ x = vl a ∧ y = vl b ∧ z = 0 := by
  simp [LitB, LitSet, base]

theorem mem_lit5 (x y z : ℕ) : [5, x, y, z] ∈ LitB vl ↔ ∃ a, x = vl a ∧ y = 0 ∧ z = 0 := by
  simp [LitB, LitSet, base]

theorem litB_length : ∀ t ∈ LitB vl, t.length = 4 := by
  intro t ht
  simp only [LitB, LitSet, Set.mem_ofPred_eq] at ht
  rcases ht with (⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩) | rfl
  all_goals rfl

end Lit

end Proof
