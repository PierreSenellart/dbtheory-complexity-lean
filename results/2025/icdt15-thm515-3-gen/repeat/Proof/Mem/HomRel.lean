import Proof.Mem.Math

/-!
# Homomorphisms as relations between slots

A *source* is a finite set of atom identifiers, each with a symbol value and a list of
variable slots (of an arbitrary type `σ`, read through `var : σ → ℕ`), together with a list of
answer slots. A *target* is the same kind of data over slots of type `ρ` read through
`tval`. A homomorphism between the canonical examples is the same as a relation from source
slots to target slots satisfying first-order checkable conditions (`HomRel`).
-/

namespace Mem

open Problem

variable {α σ τ ρ : Type}

/-- A source or a target: atom identifiers, symbol values, slots, answer slots. -/
structure Side (α σ : Type) where
  ids : Finset α
  symv : α → ℕ
  slots : α → List σ
  ans : List σ
  var : σ → ℕ

namespace Side

/-- The atom of an identifier. -/
def atom (S : Side α σ) (a : α) : Atom := (S.symv a, (S.slots a).map S.var)

/-- The canonical facts. -/
noncomputable def facts (S : Side α σ) : Finset Atom := by
  classical exact S.ids.image S.atom

/-- The answer tuple. -/
def tuple (S : Side α σ) : List ℕ := S.ans.map S.var

/-- A slot occurring in an atom. -/
def IsSlot (S : Side α σ) (s : σ) : Prop := ∃ a ∈ S.ids, s ∈ S.slots a

/-- A relevant slot: in an atom or in the answer. -/
def Rel (S : Side α σ) (s : σ) : Prop := S.IsSlot s ∨ s ∈ S.ans

theorem mem_facts (S : Side α σ) {β : Atom} : β ∈ S.facts ↔ ∃ a ∈ S.ids, S.atom a = β := by
  classical
  simp [facts]

end Side

/-- `H` is a homomorphism from `S` to `T`, as a relation between slots. -/
structure HomRel (S : Side α σ) (T : Side τ ρ) (H : σ → ρ → Prop) : Prop where
  func : ∀ s s' w w', S.Rel s → S.Rel s' → S.var s = S.var s' → H s w → H s' w' →
    T.var w = T.var w'
  total : ∀ s, S.IsSlot s → ∃ w, H s w
  totalAns : ∀ s ∈ S.ans, ∃ w, H s w
  atoms : ∀ a ∈ S.ids, ∃ t ∈ T.ids, S.symv a = T.symv t ∧
    (S.slots a).length = (T.slots t).length ∧
    ∀ (j : ℕ) (hj : j < (S.slots a).length) (hj' : j < (T.slots t).length) (w : ρ),
      H ((S.slots a)[j]) w → T.var w = T.var ((T.slots t)[j])
  ansLen : S.ans.length = T.ans.length
  ans : ∀ (j : ℕ) (hj : j < S.ans.length) (hj' : j < T.ans.length) (w : ρ),
      H (S.ans[j]) w → T.var w = T.var (T.ans[j])

theorem homRel_of_isHom {S : Side α σ} {T : Side τ ρ} {h : ℕ → ℕ}
    (hh : IsHom h S.facts S.tuple T.facts T.tuple) :
    HomRel S T (fun s w => h (S.var s) = T.var w) := by
  classical
  have hatom : ∀ a ∈ S.ids, ∃ t ∈ T.ids, renameAtom h (S.atom a) = T.atom t := by
    intro a ha
    have := hh.1 (S.atom a) ((S.mem_facts).mpr ⟨a, ha, rfl⟩)
    obtain ⟨t, ht, he⟩ := (T.mem_facts).mp this
    exact ⟨t, ht, he.symm⟩
  have hlen : S.ans.length = T.ans.length := by
    have := congrArg List.length hh.2
    simpa [Side.tuple] using this
  refine ⟨?_, ?_, ?_, ?_, hlen, ?_⟩
  · intro s s' w w' _ _ hs h1 h2
    rw [← h1, ← h2, hs]
  · rintro s ⟨a, ha, hs⟩
    obtain ⟨t, ht, he⟩ := hatom a ha
    simp only [renameAtom, Side.atom, Prod.mk.injEq, List.map_map] at he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    have hl : (S.slots a).length = (T.slots t).length := by
      have := congrArg List.length he.2; simpa using this
    refine ⟨(T.slots t)[i]'(by omega), ?_⟩
    have := congrArg (fun l => l[i]?) he.2
    simp only [List.getElem?_map] at this
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega)] at this
    simpa using this
  · intro s hs
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    refine ⟨T.ans[i]'(by omega), ?_⟩
    have := congrArg (fun l => l[i]?) hh.2
    simp only [Side.tuple, List.getElem?_map, List.map_map] at this
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega)] at this
    simpa using this
  · intro a ha
    obtain ⟨t, ht, he⟩ := hatom a ha
    simp only [renameAtom, Side.atom, Prod.mk.injEq, List.map_map] at he
    have hl : (S.slots a).length = (T.slots t).length := by
      have := congrArg List.length he.2; simpa using this
    refine ⟨t, ht, he.1, hl, ?_⟩
    intro j hj hj' w hw
    rw [← hw]
    have := congrArg (fun l => l[j]?) he.2
    simp only [List.getElem?_map] at this
    rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'] at this
    simpa using this
  · intro j hj hj' w hw
    rw [← hw]
    have := congrArg (fun l => l[j]?) hh.2
    simp only [Side.tuple, List.getElem?_map, List.map_map] at this
    rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'] at this
    simpa using this

open Classical in
/-- The map on values read off a relation. -/
noncomputable def homOf (S : Side α σ) (T : Side τ ρ) (H : σ → ρ → Prop) (n : ℕ) : ℕ :=
  if h : ∃ s w, S.Rel s ∧ S.var s = n ∧ H s w then T.var h.choose_spec.choose else 0

theorem homOf_spec {S : Side α σ} {T : Side τ ρ} {H : σ → ρ → Prop} (hH : HomRel S T H)
    {s : σ} {w : ρ} (hs : S.Rel s) (hsw : H s w) : homOf S T H (S.var s) = T.var w := by
  have hex : ∃ s' w', S.Rel s' ∧ S.var s' = S.var s ∧ H s' w' := ⟨s, w, hs, rfl, hsw⟩
  rw [homOf, dif_pos hex]
  exact hH.func _ _ _ _ hex.choose_spec.choose_spec.1 hs hex.choose_spec.choose_spec.2.1
    hex.choose_spec.choose_spec.2.2 hsw

theorem isHom_of_homRel {S : Side α σ} {T : Side τ ρ} {H : σ → ρ → Prop} (hH : HomRel S T H) :
    IsHom (homOf S T H) S.facts S.tuple T.facts T.tuple := by
  classical
  refine ⟨fun β hβ => ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := (S.mem_facts).mp hβ
    obtain ⟨t, ht, hsym, hl, hargs⟩ := hH.atoms a ha
    refine (T.mem_facts).mpr ⟨t, ht, ?_⟩
    simp only [Side.atom, renameAtom, Prod.mk.injEq, List.map_map]
    refine ⟨hsym.symm, ?_⟩
    apply List.ext_getElem (by simp [hl])
    intro j h1 h2
    simp only [List.getElem_map, Function.comp_apply]
    have hj : j < (S.slots a).length := by simpa [hl] using h2
    obtain ⟨w, hw⟩ := hH.total _ ⟨a, ha, List.getElem_mem hj⟩
    rw [homOf_spec hH (Or.inl ⟨a, ha, List.getElem_mem hj⟩) hw, hargs j hj (by simpa using h1) w hw]
  · simp only [Side.tuple, List.map_map]
    apply List.ext_getElem (by simp [hH.ansLen])
    intro j h1 h2
    simp only [List.getElem_map, Function.comp_apply]
    have hj : j < S.ans.length := by simpa using h1
    obtain ⟨w, hw⟩ := hH.totalAns _ (List.getElem_mem hj)
    rw [homOf_spec hH (Or.inr (List.getElem_mem hj)) hw, hH.ans j hj (by simpa using h2) w hw]

/-- **Homomorphisms are relations.** -/
theorem exists_homRel_iff {S : Side α σ} {T : Side τ ρ} :
    (∃ H, HomRel S T H) ↔ ∃ h, IsHom h S.facts S.tuple T.facts T.tuple :=
  ⟨fun ⟨_, hH⟩ => ⟨_, isHom_of_homRel hH⟩, fun ⟨_, hh⟩ => ⟨_, homRel_of_isHom hh⟩⟩

/-! ### Surjectivity of endomorphisms -/

/-- A relation hits every slot value of the atoms. -/
def Surj (S : Side α σ) (H : σ → σ → Prop) : Prop :=
  ∀ w, S.IsSlot w → ∃ s, S.IsSlot s ∧ ∃ w', H s w' ∧ S.var w' = S.var w

theorem adom_facts (S : Side α σ) (v : ℕ) : v ∈ adom S.facts ↔ ∃ s, S.IsSlot s ∧ S.var s = v := by
  classical
  constructor
  · rintro ⟨β, hβ, hv⟩
    obtain ⟨a, ha, rfl⟩ := (S.mem_facts).mp hβ
    simp only [Side.atom, List.mem_map] at hv
    obtain ⟨s, hs, rfl⟩ := hv
    exact ⟨s, ⟨a, ha, hs⟩, rfl⟩
  · rintro ⟨s, ⟨a, ha, hs⟩, rfl⟩
    exact ⟨S.atom a, (S.mem_facts).mpr ⟨a, ha, rfl⟩, by
      simp only [Side.atom, List.mem_map]; exact ⟨s, hs, rfl⟩⟩

/-- **Cores, with relations.** -/
theorem isCoreExample_iff (S : Side α σ) :
    IsCoreExample S.facts S.tuple ↔ ∀ H, HomRel S S H → Surj S H := by
  constructor
  · intro hc H hH w hw
    have hhom := isHom_of_homRel hH
    obtain ⟨u, hu, hu'⟩ := hc _ hhom (S.var w) ((adom_facts S _).mpr ⟨w, hw, rfl⟩)
    obtain ⟨s, hs, rfl⟩ := (adom_facts S u).mp hu
    obtain ⟨w', hw'⟩ := hH.total s hs
    exact ⟨s, hs, w', hw', by rw [← homOf_spec hH (Or.inl hs) hw', hu']⟩
  · intro hs h hh v hv
    obtain ⟨w, hw, rfl⟩ := (adom_facts S v).mp hv
    obtain ⟨s, hsl, w', hw', he⟩ := hs _ (homRel_of_isHom hh) w hw
    exact ⟨S.var s, (adom_facts S _).mpr ⟨s, hsl, rfl⟩, by rw [hw', he]⟩

end Mem
