import Proof.FOBasic
import Proof.Blocks

/-!
# The layout of the token stream of an instance
-/

namespace Proof

open Problem Turing.MultiTapeTM

/-- The tokens of the fields of an atom. -/
def fieldsOf (g : GroundAtom) : List (List Tok) :=
  (g.rel.name :: g.rel.arity :: g.args).map numToks

theorem atomToks_eq (g : GroundAtom) : atomToks g = sepJoin (fieldsOf g) Tok.eF := by
  simp [atomToks, fieldsOf, sepJoin, List.flatMap_map]

theorem exists_sliceAtoms (S : Finset GroundAtom) :
    ∃ gs : List GroundAtom, Spec.sliceCodes S = gs.map Spec.encAtom ∧ ∀ g, g ∈ gs ↔ g ∈ S := by
  have hmem : ∀ c ∈ Spec.sliceCodes S, ∃ g ∈ S, Spec.encAtom g = c := by
    intro c hc
    simp only [Spec.sliceCodes, Finset.mem_sort, Finset.mem_map] at hc
    exact hc
  have : ∀ l : List (List Bool), (∀ c ∈ l, ∃ g ∈ S, Spec.encAtom g = c) →
      ∃ gs : List GroundAtom, l = gs.map Spec.encAtom ∧ ∀ g ∈ gs, g ∈ S := by
    intro l hl
    induction l with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons c l ih =>
      obtain ⟨g, hg, rfl⟩ := hl c (by simp)
      obtain ⟨gs, h1, h2⟩ := ih fun c hc => hl c (by simp [hc])
      exact ⟨g :: gs, by simp [h1], by simp only [List.mem_cons]; rintro g' (rfl | h); exacts [hg, h2 g' h]⟩
  obtain ⟨gs, h1, h2⟩ := this _ hmem
  refine ⟨gs, h1, fun g => ⟨h2 g, fun hg => ?_⟩⟩
  have : Spec.encAtom g ∈ Spec.sliceCodes S := by
    simp only [Spec.sliceCodes, Finset.mem_sort, Finset.mem_map]; exact ⟨g, hg, rfl⟩
  rw [h1, List.mem_map] at this
  obtain ⟨g', hg', he⟩ := this
  rwa [← Spec.encAtom.injective he]

/-- The atoms of a slice, in the order of the encoding. -/
noncomputable def sliceAtoms (S : Finset GroundAtom) : List GroundAtom :=
  (exists_sliceAtoms S).choose

theorem sliceCodes_eq (S : Finset GroundAtom) :
    Spec.sliceCodes S = (sliceAtoms S).map Spec.encAtom :=
  (exists_sliceAtoms S).choose_spec.1

theorem mem_sliceAtoms {S : Finset GroundAtom} {g : GroundAtom} : g ∈ sliceAtoms S ↔ g ∈ S :=
  (exists_sliceAtoms S).choose_spec.2 g

/-- The tokens of a slice, without its end marker. -/
noncomputable def sliceBody (S : Finset GroundAtom) : List Tok :=
  sepJoin ((sliceAtoms S).map atomToks) Tok.eA

theorem sliceToks_eq (S : Finset GroundAtom) : sliceToks S = sliceBody S ++ [Tok.eSl] := by
  simp [sliceToks, sliceBody, sepJoin, sliceCodes_eq, List.flatMap_map, codeToks_encAtom]

/-- The four parts of the token stream. -/
noncomputable def partA (i : Instance) : List Tok := (encIntBin i.db.start).map Tok.b
noncomputable def partB (i : Instance) : List Tok := sepJoin (i.db.slices.map sliceBody) Tok.eSl
noncomputable def partC (i : Instance) : List Tok := sepJoin (i.tuple.map numToks) Tok.eE
noncomputable def partE (i : Instance) : List Tok := (encIntBin i.time).map Tok.b

theorem toks_eq (i : Instance) :
    toks i = partA i ++ Tok.eL :: (partB i ++ Tok.eS :: (partC i ++ Tok.eT :: partE i)) := by
  simp only [toks, partA, partB, partC, partE, sepJoin, List.flatMap_map]
  rw [List.flatMap_congr fun S _ => sliceToks_eq S]

/-! ### Which tokens occur where -/

theorem mem_numToks {n : ℕ} {t : Tok} (h : t ∈ numToks n) : ∃ x, t = Tok.b x := by
  simp only [numToks, List.mem_map] at h
  obtain ⟨x, -, rfl⟩ := h
  exact ⟨x, rfl⟩

theorem mem_sepJoin {bs : List (List Tok)} {s t : Tok} (h : t ∈ sepJoin bs s) :
    t = s ∨ ∃ b ∈ bs, t ∈ b := by
  simp only [sepJoin, List.mem_flatMap, List.mem_append, List.mem_singleton] at h
  obtain ⟨b, hb, h | h⟩ := h
  · exact .inr ⟨b, hb, h⟩
  · exact .inl h

theorem mem_atomToks {g : GroundAtom} {t : Tok} (h : t ∈ atomToks g) :
    t = Tok.eF ∨ ∃ x, t = Tok.b x := by
  rw [atomToks_eq] at h
  rcases mem_sepJoin h with h | ⟨b, hb, h⟩
  · exact .inl h
  · simp only [fieldsOf, List.mem_map] at hb
    obtain ⟨n, -, rfl⟩ := hb
    exact .inr (mem_numToks h)

theorem mem_sliceBody {S : Finset GroundAtom} {t : Tok} (h : t ∈ sliceBody S) :
    t = Tok.eA ∨ t = Tok.eF ∨ ∃ x, t = Tok.b x := by
  rcases mem_sepJoin h with h | ⟨b, hb, h⟩
  · exact .inl h
  · simp only [List.mem_map] at hb
    obtain ⟨g, -, rfl⟩ := hb
    exact .inr (mem_atomToks h)

theorem mem_partB {i : Instance} {t : Tok} (h : t ∈ partB i) :
    t = Tok.eSl ∨ t = Tok.eA ∨ t = Tok.eF ∨ ∃ x, t = Tok.b x := by
  rcases mem_sepJoin h with h | ⟨b, hb, h⟩
  · exact .inl h
  · simp only [List.mem_map] at hb
    obtain ⟨S, -, rfl⟩ := hb
    exact .inr (mem_sliceBody h)

theorem mem_partC {i : Instance} {t : Tok} (h : t ∈ partC i) : t = Tok.eE ∨ ∃ x, t = Tok.b x := by
  rcases mem_sepJoin h with h | ⟨b, hb, h⟩
  · exact .inl h
  · simp only [List.mem_map] at hb
    obtain ⟨n, -, rfl⟩ := hb
    exact .inr (mem_numToks h)

theorem mem_partA {i : Instance} {t : Tok} (h : t ∈ partA i) : ∃ x, t = Tok.b x := by
  simp only [partA, List.mem_map] at h
  obtain ⟨x, -, rfl⟩ := h; exact ⟨x, rfl⟩

theorem mem_partE {i : Instance} {t : Tok} (h : t ∈ partE i) : ∃ x, t = Tok.b x := by
  simp only [partE, List.mem_map] at h
  obtain ⟨x, -, rfl⟩ := h; exact ⟨x, rfl⟩

/-! ### Positions of the parts -/

/-- The position of `eL`. -/
noncomputable def posL (i : Instance) : ℕ := (partA i).length
/-- The position of `eS`. -/
noncomputable def posS (i : Instance) : ℕ := posL i + 1 + (partB i).length
/-- The position of `eT`. -/
noncomputable def posT (i : Instance) : ℕ := posS i + 1 + (partC i).length

theorem length_toks (i : Instance) : (toks i).length = posT i + 1 + (partE i).length := by
  rw [toks_eq]; simp [posT, posS, posL]; omega

theorem toks_getElem_A (i : Instance) {q : ℕ} (hq : q < posL i) :
    (toks i)[q]? = (partA i)[q]? := by
  rw [toks_eq, List.getElem?_append_left (by simpa [posL] using hq)]

theorem toks_getElem_L (i : Instance) : (toks i)[posL i]? = some Tok.eL := by
  rw [toks_eq, List.getElem?_append_right (by simp [posL])]; simp [posL]

theorem toks_getElem_B (i : Instance) (q : ℕ) :
    (toks i)[posL i + 1 + q]? = if q < (partB i).length then (partB i)[q]? else
      if q = (partB i).length then some Tok.eS else
      (partC i ++ Tok.eT :: partE i)[q - (partB i).length - 1]? := by
  rw [toks_eq, List.getElem?_append_right (by simp [posL]; omega)]
  simp only [posL, show (partA i).length + 1 + q - (partA i).length = q + 1 by omega,
    List.getElem?_cons_succ]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left h1]
  · subst h2; simp
  · rw [List.getElem?_append_right (by omega)]
    rw [show q - (partB i).length = (q - (partB i).length - 1) + 1 by omega]
    rfl

/-- Tokens that occur only in the part `B`. -/
theorem toks_B_only (i : Instance) {x : Tok} (hx : x = Tok.eSl ∨ x = Tok.eA ∨ x = Tok.eF)
    (q : ℕ) : (toks i)[q]? = some x ↔ ∃ q', q = posL i + 1 + q' ∧ (partB i)[q']? = some x := by
  constructor
  · intro h
    by_cases h1 : q < posL i
    · rw [toks_getElem_A i h1] at h
      obtain ⟨y, rfl⟩ := mem_partA (List.mem_of_getElem? h)
      rcases hx with h' | h' | h' <;> cases h'
    by_cases h2 : q = posL i
    · rw [h2, toks_getElem_L] at h; cases h; rcases hx with h' | h' | h' <;> cases h'
    obtain ⟨q', rfl⟩ : ∃ q', q = posL i + 1 + q' := ⟨q - posL i - 1, by omega⟩
    rw [toks_getElem_B] at h
    split_ifs at h with h3 h4
    · exact ⟨q', rfl, h⟩
    · cases h; rcases hx with h' | h' | h' <;> cases h'
    · exfalso
      have hm := List.mem_of_getElem? h
      simp only [List.mem_append, List.mem_cons] at hm
      rcases hm with hm | hm | hm
      · rcases mem_partC hm with h' | ⟨y, h'⟩ <;> rw [h'] at hx <;> rcases hx with h' | h' | h' <;>
          cases h'
      · rw [hm] at hx; rcases hx with h' | h' | h' <;> cases h'
      · obtain ⟨y, h'⟩ := mem_partE hm; rw [h'] at hx; rcases hx with h' | h' | h' <;> cases h'
  · rintro ⟨q', rfl, h⟩
    rw [toks_getElem_B]
    have : q' < (partB i).length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; cases h
    rw [if_pos this]; exact h

theorem toks_eL (i : Instance) (q : ℕ) : (toks i)[q]? = some Tok.eL ↔ q = posL i := by
  constructor
  · intro h
    by_contra hne
    by_cases h1 : q < posL i
    · rw [toks_getElem_A i h1] at h
      obtain ⟨y, h'⟩ := mem_partA (List.mem_of_getElem? h); cases h'
    obtain ⟨q', rfl⟩ : ∃ q', q = posL i + 1 + q' := ⟨q - posL i - 1, by omega⟩
    rw [toks_getElem_B] at h
    split_ifs at h with h3 h4
    · rcases mem_partB (List.mem_of_getElem? h) with h' | h' | h' | ⟨y, h'⟩ <;> cases h'
    · cases h
    · have hm := List.mem_of_getElem? h
      simp only [List.mem_append, List.mem_cons] at hm
      rcases hm with hm | hm | hm
      · rcases mem_partC hm with h' | ⟨y, h'⟩ <;> cases h'
      · cases hm
      · obtain ⟨y, h'⟩ := mem_partE hm; cases h'
  · rintro rfl; exact toks_getElem_L i

theorem toks_eS (i : Instance) (q : ℕ) : (toks i)[q]? = some Tok.eS ↔ q = posS i := by
  constructor
  · intro h
    by_contra hne
    by_cases h1 : q < posL i
    · rw [toks_getElem_A i h1] at h
      obtain ⟨y, h'⟩ := mem_partA (List.mem_of_getElem? h); cases h'
    by_cases h2 : q = posL i
    · rw [h2, toks_getElem_L] at h; cases h
    obtain ⟨q', rfl⟩ : ∃ q', q = posL i + 1 + q' := ⟨q - posL i - 1, by omega⟩
    rw [toks_getElem_B] at h
    split_ifs at h with h3 h4
    · rcases mem_partB (List.mem_of_getElem? h) with h' | h' | h' | ⟨y, h'⟩ <;> cases h'
    · exact hne (by simp [posS, h4])
    · have hm := List.mem_of_getElem? h
      simp only [List.mem_append, List.mem_cons] at hm
      rcases hm with hm | hm | hm
      · rcases mem_partC hm with h' | ⟨y, h'⟩ <;> cases h'
      · cases hm
      · obtain ⟨y, h'⟩ := mem_partE hm; cases h'
  · rintro rfl
    rw [posS, toks_getElem_B]; simp

end Proof
