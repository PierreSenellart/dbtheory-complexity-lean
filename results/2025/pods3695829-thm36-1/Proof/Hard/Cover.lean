import Proof.Hard.Query

/-!
# Exact covers and multisets of hyperedges

For a database with the facts `In(s)`, `Out(s)` for the sets `s`, `Mem(s, x)` for the elements
`x ∈ s`, `Elem(x)` for the elements, and `End()`, all of multiplicity `1`, a multiset of
hyperedges satisfying conservation and reachability and using each fact once exists exactly
when the set system has an exact cover.
-/

set_option linter.unusedSectionVars false

namespace Proof.Hard

open Problem Multiset

open Classical

variable {A : Type} [Fintype A] (fam elem : A → Prop) (mem : A → A → Prop) (c : A → ℕ)
variable (Dl : List Fact)

/-- The database: its facts. -/
def DSpec : Prop :=
  ∀ f, f ∈ Dl ↔ (∃ s, fam s ∧ f = fIn (c s)) ∨ (∃ s, fam s ∧ f = fOut (c s)) ∨
    (∃ s x, fam s ∧ elem x ∧ mem x s ∧ f = fMem (c s) (c x)) ∨ (∃ x, elem x ∧ f = fElem (c x)) ∨
    f = fEnd

/-- An exact cover. -/
def IsCover (G : A → Prop) : Prop :=
  (∀ s, G s → fam s) ∧ (∀ x, elem x → ∃ s, G s ∧ mem x s) ∧
    ∀ s s', G s → G s' → s ≠ s' → ∀ x, elem x → ¬(mem x s ∧ mem x s')

/-! ### Facts -/

@[simp] theorem fIn_inj {v v' : ℕ} : fIn v = fIn v' ↔ v = v' := by simp [fIn]
@[simp] theorem fOut_inj {v v' : ℕ} : fOut v = fOut v' ↔ v = v' := by simp [fOut]
@[simp] theorem fElem_inj {v v' : ℕ} : fElem v = fElem v' ↔ v = v' := by simp [fElem]
@[simp] theorem fMem_inj {v w v' w' : ℕ} : fMem v w = fMem v' w' ↔ v = v' ∧ w = w' := by
  simp [fMem]
@[simp] theorem fT_inj {v v' : ℕ} : fT v = fT v' ↔ v = v' := by simp [fT]
@[simp] theorem fK_inj {v v' : ℕ} : fK v = fK v' ↔ v = v' := by simp [fK]

@[simp] theorem fIn_ne_fOut {v v' : ℕ} : fIn v ≠ fOut v' := by simp [fIn, fOut, pIn, pOut]
@[simp] theorem fIn_ne_fMem {v v' w : ℕ} : fIn v ≠ fMem v' w := by simp [fIn, fMem, pIn, pMem]
@[simp] theorem fIn_ne_fElem {v v' : ℕ} : fIn v ≠ fElem v' := by simp [fIn, fElem, pIn, pElem]
@[simp] theorem fIn_ne_fEnd {v : ℕ} : fIn v ≠ fEnd := by simp [fIn, fEnd, pIn, pEnd]
@[simp] theorem fOut_ne_fMem {v v' w : ℕ} : fOut v ≠ fMem v' w := by
  simp [fOut, fMem, pOut, pMem]
@[simp] theorem fOut_ne_fElem {v v' : ℕ} : fOut v ≠ fElem v' := by
  simp [fOut, fElem, pOut, pElem]
@[simp] theorem fOut_ne_fEnd {v : ℕ} : fOut v ≠ fEnd := by simp [fOut, fEnd, pOut, pEnd]
@[simp] theorem fMem_ne_fElem {v w v' : ℕ} : fMem v w ≠ fElem v' := by
  simp [fMem, fElem, pMem, pElem]
@[simp] theorem fMem_ne_fEnd {v w : ℕ} : fMem v w ≠ fEnd := by simp [fMem, fEnd, pMem, pEnd]
@[simp] theorem fElem_ne_fEnd {v : ℕ} : fElem v ≠ fEnd := by simp [fElem, fEnd, pElem, pEnd]
@[simp] theorem fT_ne_fK {v v' : ℕ} : fT v ≠ fK v' := by simp [fT, fK, pT, pK]
@[simp] theorem fG_ne_fT {v : ℕ} : fG ≠ fT v := by simp [fG, fT, pG, pT]
@[simp] theorem fG_ne_fK {v : ℕ} : fG ≠ fK v := by simp [fG, fK, pG, pK]

@[simp] theorem e1_ne_e2 {v v' : ℕ} : e1 v ≠ e2 v' := by simp [e1, e2]
@[simp] theorem e3_inj {v w v' w' : ℕ} : e3 v w = e3 v' w' ↔ v = v' ∧ w = w' := by
  simp [e3, and_comm]

/-! ### The hyperedges of the ground hypergraph -/

theorem eok_iff (ε : E0) :
    EOk query0.prog Dl ε ↔ ε.2.length = (varsOf ε.rule).length ∧ (∀ v ∈ ε.2, inDom Dl v) ∧
      ∀ f ∈ elv query0.prog ε, f ∈ Dl := by
  unfold EOk
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  simp only [elv, List.mem_map, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro h f ⟨a, ⟨ha, hn⟩, rfl⟩; exact h a ha hn
  · intro h a ha hn; exact h _ ⟨a, ⟨ha, hn⟩, rfl⟩

/-- Simplification with all facts unfolded. -/
macro "fsimp" " at " h:ident : tactic => `(tactic| (simp [fIn, fOut, fMem, fElem, fEnd, fG, fT, fK,
  pIn, pOut, pMem, pElem, pEnd, pG, pT, pK] at $h:ident))

/-- Distinct facts: unfolding everything. -/
macro "fne" : tactic => `(tactic| (intro h; simp [fIn, fOut, fMem, fElem, fEnd, fG, fT, fK, pIn, pOut,
  pMem, pElem, pEnd, pG, pT, pK] at h))

variable {fam elem mem c Dl}

theorem dom_of (hD : DSpec fam elem mem c Dl) {v : ℕ} (hv : inDom Dl v) : ∃ a, c a = v := by
  obtain ⟨f, hf, hvf⟩ := hv
  rcases (hD f).mp hf with ⟨s, -, rfl⟩ | ⟨s, -, rfl⟩ | ⟨s, x, -, -, -, rfl⟩ | ⟨x, -, rfl⟩ | rfl
  · simp [fIn] at hvf; exact ⟨s, hvf.symm⟩
  · simp [fOut] at hvf; exact ⟨s, hvf.symm⟩
  · simp [fMem] at hvf
    rcases hvf with h | h
    · exact ⟨s, h.symm⟩
    · exact ⟨x, h.symm⟩
  · simp [fElem] at hvf; exact ⟨x, hvf.symm⟩
  · simp [fEnd] at hvf

theorem In_mem (hD : DSpec fam elem mem c Dl) (hc : Function.Injective c) {v : ℕ} :
    fIn v ∈ Dl ↔ ∃ s, fam s ∧ v = c s := by
  rw [hD]
  constructor
  · rintro (⟨s, hs, h⟩ | ⟨s, -, h⟩ | ⟨s, x, -, -, -, h⟩ | ⟨x, -, h⟩ | h)
    · exact ⟨s, hs, fIn_inj.mp h⟩
    all_goals exact absurd h (by fne)
  · rintro ⟨s, hs, rfl⟩; exact Or.inl ⟨s, hs, rfl⟩

theorem Out_mem (hD : DSpec fam elem mem c Dl) (hc : Function.Injective c) {v : ℕ} :
    fOut v ∈ Dl ↔ ∃ s, fam s ∧ v = c s := by
  rw [hD]
  constructor
  · rintro (⟨s, -, h⟩ | ⟨s, hs, h⟩ | ⟨s, x, -, -, -, h⟩ | ⟨x, -, h⟩ | h)
    · exact absurd h (by fne)
    · exact ⟨s, hs, fOut_inj.mp h⟩
    all_goals exact absurd h (by fne)
  · rintro ⟨s, hs, rfl⟩; exact Or.inr (Or.inl ⟨s, hs, rfl⟩)

theorem Mem_mem (hD : DSpec fam elem mem c Dl) (hc : Function.Injective c) {v w : ℕ} :
    fMem v w ∈ Dl ↔ ∃ s x, fam s ∧ elem x ∧ mem x s ∧ v = c s ∧ w = c x := by
  rw [hD]
  constructor
  · rintro (⟨s, -, h⟩ | ⟨s, -, h⟩ | ⟨s, x, hs, hx, hm, h⟩ | ⟨x, -, h⟩ | h)
    · exact absurd h (by fne)
    · exact absurd h (by fne)
    · exact ⟨s, x, hs, hx, hm, fMem_inj.mp h⟩
    all_goals exact absurd h (by fne)
  · rintro ⟨s, x, hs, hx, hm, rfl, rfl⟩; exact Or.inr (Or.inr (Or.inl ⟨s, x, hs, hx, hm, rfl⟩))

theorem Elem_mem (hD : DSpec fam elem mem c Dl) (hc : Function.Injective c) {w : ℕ} :
    fElem w ∈ Dl ↔ ∃ x, elem x ∧ w = c x := by
  rw [hD]
  constructor
  · rintro (⟨s, -, h⟩ | ⟨s, -, h⟩ | ⟨s, x, -, -, -, h⟩ | ⟨x, hx, h⟩ | h)
    · exact absurd h (by fne)
    · exact absurd h (by fne)
    · exact absurd h (by fne)
    · exact ⟨x, hx, fElem_inj.mp h⟩
    · exact absurd h (by fne)
  · rintro ⟨x, hx, rfl⟩; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x, hx, rfl⟩)))

theorem End_mem (hD : DSpec fam elem mem c Dl) : fEnd ∈ Dl := by
  rw [hD]; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem dom_c (hD : DSpec fam elem mem c Dl) {a : A} (h : fam a ∨ elem a) : inDom Dl (c a) := by
  rcases h with h | h
  · exact ⟨fIn (c a), (hD _).mpr (Or.inl ⟨a, h, rfl⟩), by simp [fIn]⟩
  · exact ⟨fElem (c a), (hD _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, h, rfl⟩)))), by
      simp [fElem]⟩

/-! ### The well-formed hyperedges -/

variable (hD : DSpec fam elem mem c Dl) (hc : Function.Injective c)

include hD hc

theorem eok_e0 : EOk query0.prog Dl e0 := by
  rw [eok_iff]
  refine ⟨rfl, by simp [e0], ?_⟩
  rw [lv0]; intro f hf; simp at hf; subst hf; exact End_mem hD

theorem eok_e1 {v : ℕ} : EOk query0.prog Dl (e1 v) ↔ ∃ s, fam s ∧ v = c s := by
  rw [eok_iff, lv1]
  constructor
  · rintro ⟨-, -, h⟩; exact (In_mem hD hc).mp (h _ (by simp))
  · rintro ⟨s, hs, rfl⟩
    refine ⟨by simp [e1, Edge.rule] <;> decide, ?_, ?_⟩
    · intro v hv; simp [e1] at hv; subst hv; exact dom_c hD (Or.inl hs)
    · intro f hf; simp at hf; subst hf; exact (In_mem hD hc).mpr ⟨s, hs, rfl⟩

theorem eok_e2 {v : ℕ} : EOk query0.prog Dl (e2 v) ↔ ∃ s, fam s ∧ v = c s := by
  rw [eok_iff, lv2]
  constructor
  · rintro ⟨-, -, h⟩; exact (In_mem hD hc).mp (h _ (by simp))
  · rintro ⟨s, hs, rfl⟩
    refine ⟨by simp [e2, Edge.rule] <;> decide, ?_, ?_⟩
    · intro v hv; simp [e2] at hv; subst hv; exact dom_c hD (Or.inl hs)
    · intro f hf; simp at hf; subst hf; exact (In_mem hD hc).mpr ⟨s, hs, rfl⟩

theorem eok_e5 {v : ℕ} : EOk query0.prog Dl (e5 v) ↔ ∃ s, fam s ∧ v = c s := by
  rw [eok_iff, lv5]
  constructor
  · rintro ⟨-, -, h⟩; exact (Out_mem hD hc).mp (h _ (by simp))
  · rintro ⟨s, hs, rfl⟩
    refine ⟨by simp [e5, Edge.rule] <;> decide, ?_, ?_⟩
    · intro v hv; simp [e5] at hv; subst hv; exact dom_c hD (Or.inl hs)
    · intro f hf; simp at hf; subst hf; exact (Out_mem hD hc).mpr ⟨s, hs, rfl⟩

theorem eok_e6 {v : ℕ} : EOk query0.prog Dl (e6 v) ↔ ∃ s, fam s ∧ v = c s := by
  rw [eok_iff, lv6]
  constructor
  · rintro ⟨-, -, h⟩; exact (Out_mem hD hc).mp (h _ (by simp))
  · rintro ⟨s, hs, rfl⟩
    refine ⟨by simp [e6, Edge.rule] <;> decide, ?_, ?_⟩
    · intro v hv; simp [e6] at hv; subst hv; exact dom_c hD (Or.inl hs)
    · intro f hf; simp at hf; subst hf; exact (Out_mem hD hc).mpr ⟨s, hs, rfl⟩

theorem eok_e3 {v w : ℕ} : EOk query0.prog Dl (e3 v w) ↔
    ∃ s x, fam s ∧ elem x ∧ mem x s ∧ v = c s ∧ w = c x := by
  rw [eok_iff, lv3]
  constructor
  · rintro ⟨-, -, h⟩; exact (Mem_mem hD hc).mp (h _ (by simp))
  · rintro ⟨s, x, hs, hx, hm, rfl, rfl⟩
    refine ⟨by simp [e3, Edge.rule] <;> decide, ?_, ?_⟩
    · intro v hv; simp [e3] at hv
      rcases hv with rfl | rfl
      · exact dom_c hD (Or.inr hx)
      · exact dom_c hD (Or.inl hs)
    · intro f hf; simp at hf
      rcases hf with rfl | rfl
      · exact (Mem_mem hD hc).mpr ⟨s, x, hs, hx, hm, rfl, rfl⟩
      · exact (Elem_mem hD hc).mpr ⟨x, hx, rfl⟩

theorem eok_e4 {v w : ℕ} : EOk query0.prog Dl (e4 v w) ↔
    ∃ s x, fam s ∧ elem x ∧ mem x s ∧ v = c s ∧ w = c x := by
  rw [eok_iff, lv4]
  constructor
  · rintro ⟨-, -, h⟩; exact (Mem_mem hD hc).mp (h _ (by simp))
  · rintro ⟨s, x, hs, hx, hm, rfl, rfl⟩
    refine ⟨by simp [e4, Edge.rule] <;> decide, ?_, ?_⟩
    · intro v hv; simp [e4] at hv
      rcases hv with rfl | rfl
      · exact dom_c hD (Or.inr hx)
      · exact dom_c hD (Or.inl hs)
    · intro f hf; simp at hf; subst hf
      exact (Mem_mem hD hc).mpr ⟨s, x, hs, hx, hm, rfl, rfl⟩

/-! ### From multisets to exact covers -/

omit hD hc in
theorem reach_TK {M : Multiset E0} (hok : ∀ ε ∈ M, EOk query0.prog Dl ε) {φ : Fact}
    (h : Reach (esrc query0.prog) (etg query0.prog) {fG} M φ) :
    (∀ v, φ = fT v → e1 v ∈ M) ∧ (∀ v, φ = fK v → e2 v ∈ M) := by
  induction h with
  | base hv =>
    rw [Multiset.mem_singleton.mp hv]
    exact ⟨fun v h => absurd h fG_ne_fT, fun v h => absurd h fG_ne_fK⟩
  | @step e φ _ he hφ ih =>
    have hlen := ((eok_iff Dl e).mp (hok e he)).1
    rcases edge_cases e hlen with rfl | ⟨v', rfl⟩ | ⟨v', rfl⟩ | ⟨v', w, rfl⟩ | ⟨v', w, rfl⟩ |
        ⟨v', rfl⟩ | ⟨v', rfl⟩
    · rw [tg0] at hφ; simp at hφ
    · rw [tg1] at hφ; simp at hφ; subst hφ
      exact ⟨fun v h => by rw [fT_inj.mp h] at he; exact he, fun v h => absurd h fT_ne_fK⟩
    · rw [tg2] at hφ; simp at hφ; subst hφ
      exact ⟨fun v h => absurd h.symm fT_ne_fK, fun v h => by rw [fK_inj.mp h] at he; exact he⟩
    · rw [tg3] at hφ; simp at hφ; subst hφ
      rw [src3] at ih
      exact ⟨fun v h => ih.1 v h, fun v h => absurd h fT_ne_fK⟩
    · rw [tg4] at hφ; simp at hφ; subst hφ
      rw [src4] at ih
      exact ⟨fun v h => absurd h.symm fT_ne_fK, fun v h => ih.2 v h⟩
    · rw [tg5] at hφ; simp at hφ; subst hφ
      exact ⟨fun v h => absurd h fG_ne_fT, fun v h => absurd h fG_ne_fK⟩
    · rw [tg6] at hφ; simp at hφ; subst hφ
      exact ⟨fun v h => absurd h fG_ne_fT, fun v h => absurd h fG_ne_fK⟩

omit hD hc in
theorem two_le_count {M : Multiset E0} {ε₁ ε₂ : E0} (h₁ : ε₁ ∈ M) (h₂ : ε₂ ∈ M) (hne : ε₁ ≠ ε₂)
    {α : Fact} (hα₁ : α ∈ elv query0.prog ε₁) (hα₂ : α ∈ elv query0.prog ε₂) :
    2 ≤ count α (M.bind (fun ε => ((elv query0.prog ε : List Fact) : Multiset Fact))) := by
  have hM : M = ε₁ ::ₘ (ε₂ ::ₘ (M.erase ε₁).erase ε₂) := by
    rw [Multiset.cons_erase ((Multiset.mem_erase_of_ne (Ne.symm hne)).mpr h₂),
      Multiset.cons_erase h₁]
  have h1 : 1 ≤ count α ((elv query0.prog ε₁ : List Fact) : Multiset Fact) :=
    Multiset.count_pos.mpr (Multiset.mem_coe.mpr hα₁)
  have h2 : 1 ≤ count α ((elv query0.prog ε₂ : List Fact) : Multiset Fact) :=
    Multiset.count_pos.mpr (Multiset.mem_coe.mpr hα₂)
  have h3 : count α ((M.bind (fun ε => ((elv query0.prog ε : List Fact) : Multiset Fact)))) =
      count α ((elv query0.prog ε₁ : List Fact) : Multiset Fact) +
        (count α ((elv query0.prog ε₂ : List Fact) : Multiset Fact) +
          count α ((((M.erase ε₁).erase ε₂).bind
            (fun ε => ((elv query0.prog ε : List Fact) : Multiset Fact))))) := by
    conv_lhs => rw [hM]
    rw [Multiset.cons_bind, Multiset.cons_bind, Multiset.count_add, Multiset.count_add]
  omega

omit hD hc in
theorem exists_of_count {M : Multiset E0} {α : Fact}
    (h : count α (M.bind (fun ε => ((elv query0.prog ε : List Fact) : Multiset Fact))) = 1) :
    ∃ ε ∈ M, α ∈ elv query0.prog ε := by
  have h0 : 0 < count α (M.bind (fun ε => ((elv query0.prog ε : List Fact) : Multiset Fact))) := by
    rw [h]; exact Nat.one_pos
  have := Multiset.count_pos.mp h0
  obtain ⟨ε, hε, hα⟩ := Multiset.mem_bind.mp this
  exact ⟨ε, hε, Multiset.mem_coe.mp hα⟩

/-- **From multisets of hyperedges to exact covers.** -/
theorem cover_of_M (M : Multiset E0) (hok : ∀ ε ∈ M, EOk query0.prog Dl ε)
    (hreach : ∀ ε ∈ M, Reach (esrc query0.prog) (etg query0.prog) {fG} M (esrc query0.prog ε))
    (hcnt : ∀ α, count α (M.bind (fun ε => ((elv query0.prog ε : List Fact) : Multiset Fact))) =
      if α ∈ Dl then 1 else 0) :
    ∃ G, IsCover fam elem mem G := by
  have hcnt1 : ∀ α ∈ Dl, count α (M.bind (fun ε => ((elv query0.prog ε : List Fact) :
      Multiset Fact))) = 1 := fun α h => by rw [hcnt, if_pos h]
  -- a hyperedge whose leaves contain a fact
  have hshape : ∀ ε ∈ M, (∃ v, ε = e1 v ∨ ε = e2 v ∨ ε = e5 v ∨ ε = e6 v) ∨ ε = e0 ∨
      ∃ v w, ε = e3 v w ∨ ε = e4 v w := by
    intro ε hε
    rcases edge_cases ε ((eok_iff Dl ε).mp (hok ε hε)).1 with rfl | ⟨v, rfl⟩ | ⟨v, rfl⟩ |
      ⟨v, w, rfl⟩ | ⟨v, w, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl ⟨v, Or.inl rfl⟩
    · exact Or.inl ⟨v, Or.inr (Or.inl rfl)⟩
    · exact Or.inr (Or.inr ⟨v, w, Or.inl rfl⟩)
    · exact Or.inr (Or.inr ⟨v, w, Or.inr rfl⟩)
    · exact Or.inl ⟨v, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact Or.inl ⟨v, Or.inr (Or.inr (Or.inr rfl))⟩
  -- the taken sets do not have their skip edge
  have hnot2 : ∀ s, fam s → e1 (c s) ∈ M → e2 (c s) ∉ M := by
    intro s hs h1 h2
    have := two_le_count h1 h2 e1_ne_e2 (α := fIn (c s)) (by rw [lv1]; simp) (by rw [lv2]; simp)
    rw [hcnt1 _ ((In_mem hD hc).mpr ⟨s, hs, rfl⟩)] at this
    omega
  -- in a taken set, each membership fact is used by the edge taking it
  have htake : ∀ s x, fam s → elem x → mem x s → e1 (c s) ∈ M → e3 (c s) (c x) ∈ M := by
    intro s x hs hx hm h1
    obtain ⟨ε, hε, hα⟩ := exists_of_count (hcnt1 _ ((Mem_mem hD hc).mpr ⟨s, x, hs, hx, hm, rfl, rfl⟩))
    rcases hshape ε hε with ⟨v, rfl | rfl | rfl | rfl⟩ | rfl | ⟨v, w, rfl | rfl⟩
    · rw [lv1] at hα; fsimp at hα
    · rw [lv2] at hα; fsimp at hα
    · rw [lv5] at hα; fsimp at hα
    · rw [lv6] at hα; fsimp at hα
    · rw [lv0] at hα; fsimp at hα
    · rw [lv3] at hα
      simp only [List.mem_cons, fMem_inj, List.not_mem_nil, or_false] at hα
      rcases hα with ⟨rfl, rfl⟩ | h
      · exact hε
      · exact absurd h.symm (by fne)
    · rw [lv4] at hα
      simp only [List.mem_cons, fMem_inj, List.not_mem_nil, or_false] at hα
      obtain ⟨rfl, rfl⟩ := hα
      have := (reach_TK hok (hreach _ hε)).2 (c s) (by rw [src4])
      exact absurd this (hnot2 s hs h1)
  refine ⟨fun s => fam s ∧ e1 (c s) ∈ M, fun s h => h.1, ?_, ?_⟩
  · intro x hx
    obtain ⟨ε, hε, hα⟩ := exists_of_count (hcnt1 _ ((Elem_mem hD hc).mpr ⟨x, hx, rfl⟩))
    rcases hshape ε hε with ⟨v, rfl | rfl | rfl | rfl⟩ | rfl | ⟨v, w, rfl | rfl⟩
    · rw [lv1] at hα; fsimp at hα
    · rw [lv2] at hα; fsimp at hα
    · rw [lv5] at hα; fsimp at hα
    · rw [lv6] at hα; fsimp at hα
    · rw [lv0] at hα; fsimp at hα
    · rw [lv3] at hα
      simp only [List.mem_cons, fElem_inj, List.not_mem_nil, or_false] at hα
      rcases hα with h | rfl
      · exact absurd h.symm (by fne)
      · obtain ⟨s, x', hs, -, hm, rfl, hx'⟩ := (eok_e3 hD hc).mp (hok _ hε)
        rw [← hc hx'] at hm
        refine ⟨s, ⟨hs, ?_⟩, hm⟩
        exact (reach_TK hok (hreach _ hε)).1 (c s) (by rw [src3])
    · rw [lv4] at hα; fsimp at hα
  · intro s s' hs hs' hne x hx ⟨hm, hm'⟩
    have h3 := htake s x hs.1 hx hm hs.2
    have h3' := htake s' x hs'.1 hx hm' hs'.2
    have hne' : e3 (c s) (c x) ≠ e3 (c s') (c x) := by
      rw [Ne, e3_inj]; exact fun h => hne (hc h.1)
    have := two_le_count h3 h3' hne' (α := fElem (c x)) (by rw [lv3]; simp) (by rw [lv3]; simp)
    rw [hcnt1 _ ((Elem_mem hD hc).mpr ⟨x, hx, rfl⟩)] at this
    omega

/-! ### From exact covers to multisets -/

omit hD hc in
theorem map_fsum {ι X Y : Type} (T : Finset ι) (f : ι → Multiset X) (g : X → Y) :
    (∑ i ∈ T, f i).map g = ∑ i ∈ T, (f i).map g :=
  map_sum (Multiset.mapAddMonoidHom g) f T

omit hD hc in
theorem bind_fsum {ι X Y : Type} (T : Finset ι) (f : ι → Multiset X) (g : X → Multiset Y) :
    (∑ i ∈ T, f i).bind g = ∑ i ∈ T, (f i).bind g := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.add_bind, ih]

omit hD hc in
theorem count_fsum {ι : Type} (T : Finset ι) (f : ι → Multiset Fact) (α : Fact) :
    count α (∑ i ∈ T, f i) = ∑ i ∈ T, count α (f i) :=
  map_sum (Multiset.countAddMonoidHom α) f T

omit hD hc in
theorem sum_ite_unique {ι : Type} (T : Finset ι) (P : ι → Prop) [DecidablePred P]
    [Decidable (∃ i ∈ T, P i)] (hP : ∀ a ∈ T, ∀ b ∈ T, P a → P b → a = b) :
    (∑ i ∈ T, if P i then 1 else 0) = if ∃ i ∈ T, P i then 1 else 0 := by
  by_cases h : ∃ i ∈ T, P i
  · obtain ⟨i, hi, hPi⟩ := h
    rw [if_pos ⟨i, hi, hPi⟩, Finset.sum_eq_single i]
    · rw [if_pos hPi]
    · intro j hj hji
      rw [if_neg]
      intro hPj
      exact hji (hP j hj i hi hPj hPi)
    · intro hi'; exact absurd hi hi'
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg]
    exact fun hPi => h ⟨i, hi, hPi⟩

/-- **From exact covers to multisets of hyperedges.** -/
theorem M_of_cover (G : A → Prop) (hG : IsCover fam elem mem G) :
    ∃ M : Multiset E0, (∀ ε ∈ M, EOk query0.prog Dl ε) ∧
      M.map (esrc query0.prog) = {fG} +
        M.bind (fun ε => ((etg query0.prog ε : List Fact) : Multiset Fact)) ∧
      (∀ ε ∈ M, Reach (esrc query0.prog) (etg query0.prog) {fG} M (esrc query0.prog ε)) ∧
      ∀ α, count α (M.bind (fun ε => ((elv query0.prog ε : List Fact) : Multiset Fact))) =
        if α ∈ Dl then 1 else 0 := by
  obtain ⟨hGf, hcov, hdisj⟩ := hG
  let S : Finset A := Finset.univ.filter fam
  let X : A → Finset A := fun s => Finset.univ.filter (fun x => elem x ∧ mem x s)
  let Ms : A → Multiset E0 := fun s =>
    if G s then e1 (c s) ::ₘ e5 (c s) ::ₘ ∑ x ∈ X s, {e3 (c s) (c x)}
    else e2 (c s) ::ₘ e6 (c s) ::ₘ ∑ x ∈ X s, {e4 (c s) (c x)}
  let M : Multiset E0 := e0 ::ₘ ∑ s ∈ S, Ms s
  have hmemMs : ∀ s ε, ε ∈ Ms s → (G s ∧ (ε = e1 (c s) ∨ ε = e5 (c s) ∨
      ∃ x ∈ X s, ε = e3 (c s) (c x))) ∨ (¬ G s ∧ (ε = e2 (c s) ∨ ε = e6 (c s) ∨
      ∃ x ∈ X s, ε = e4 (c s) (c x))) := by
    intro s ε hε
    simp only [Ms] at hε
    split_ifs at hε with hGs
    · refine Or.inl ⟨hGs, ?_⟩
      simp only [Multiset.mem_cons, Multiset.mem_sum, Multiset.mem_singleton] at hε
      exact hε
    · refine Or.inr ⟨hGs, ?_⟩
      simp only [Multiset.mem_cons, Multiset.mem_sum, Multiset.mem_singleton] at hε
      exact hε
  have hmemM : ∀ ε ∈ M, ε = e0 ∨ ∃ s ∈ S, ε ∈ Ms s := by
    intro ε hε
    simp only [M, Multiset.mem_cons, Multiset.mem_sum] at hε
    exact hε
  have hfamS : ∀ s ∈ S, fam s := fun s hs => (Finset.mem_filter.mp hs).2
  have hX : ∀ s, ∀ x ∈ X s, elem x ∧ mem x s := fun s x hx => (Finset.mem_filter.mp hx).2
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · -- the hyperedges are hyperedges of the ground hypergraph
    intro ε hε
    rcases hmemM ε hε with rfl | ⟨s, hs, hε'⟩
    · exact eok_e0 hD hc
    rcases hmemMs s ε hε' with ⟨-, rfl | rfl | ⟨x, hx, rfl⟩⟩ | ⟨-, rfl | rfl | ⟨x, hx, rfl⟩⟩
    · exact (eok_e1 hD hc).mpr ⟨s, hfamS s hs, rfl⟩
    · exact (eok_e5 hD hc).mpr ⟨s, hfamS s hs, rfl⟩
    · exact (eok_e3 hD hc).mpr ⟨s, x, hfamS s hs, (hX s x hx).1, (hX s x hx).2, rfl, rfl⟩
    · exact (eok_e2 hD hc).mpr ⟨s, hfamS s hs, rfl⟩
    · exact (eok_e6 hD hc).mpr ⟨s, hfamS s hs, rfl⟩
    · exact (eok_e4 hD hc).mpr ⟨s, x, hfamS s hs, (hX s x hx).1, (hX s x hx).2, rfl, rfl⟩
  · -- conservation
    have hs : ∀ s, (Ms s).map (esrc query0.prog) =
        (Ms s).bind (fun ε => ((etg query0.prog ε : List Fact) : Multiset Fact)) := by
      intro s
      simp only [Ms]
      split_ifs
      · simp only [Multiset.map_cons, Multiset.cons_bind, map_fsum, bind_fsum, Multiset.map_singleton,
          Multiset.singleton_bind, src1, src5, src3, tg1, tg5, tg3]
        simp only [Multiset.coe_singleton, Multiset.singleton_add]
        rw [Multiset.cons_swap]
      · simp only [Multiset.map_cons, Multiset.cons_bind, map_fsum, bind_fsum, Multiset.map_singleton,
          Multiset.singleton_bind, src2, src6, src4, tg2, tg6, tg4]
        simp only [Multiset.coe_singleton, Multiset.singleton_add]
        rw [Multiset.cons_swap]
    simp only [M, Multiset.map_cons, Multiset.cons_bind, map_fsum, bind_fsum, src0, tg0, hs]
    simp
  · -- reachability
    have hroot : Reach (esrc query0.prog) (etg query0.prog) {fG} M fG :=
      .base (Multiset.mem_singleton_self _)
    have hsub : ∀ s ∈ S, ∀ ε ∈ Ms s, ε ∈ M := fun s hs ε hε =>
      Multiset.mem_cons_of_mem (Multiset.mem_sum.mpr ⟨s, hs, hε⟩)
    intro ε hε
    rcases hmemM ε hε with rfl | ⟨s, hs, hε'⟩
    · rw [src0]; exact hroot
    rcases hmemMs s ε hε' with ⟨hGs, rfl | rfl | ⟨x, hx, rfl⟩⟩ | ⟨hGs, rfl | rfl | ⟨x, hx, rfl⟩⟩
    · rw [src1]; exact hroot
    · rw [src5]
      refine .step (e := e1 (c s)) (by rw [src1]; exact hroot) (hsub s hs _ ?_) (by rw [tg1]; simp)
      simp [Ms, hGs]
    · rw [src3]
      refine .step (e := e1 (c s)) (by rw [src1]; exact hroot) (hsub s hs _ ?_) (by rw [tg1]; simp)
      simp [Ms, hGs]
    · rw [src2]; exact hroot
    · rw [src6]
      refine .step (e := e2 (c s)) (by rw [src2]; exact hroot) (hsub s hs _ ?_) (by rw [tg2]; simp)
      simp [Ms, hGs]
    · rw [src4]
      refine .step (e := e2 (c s)) (by rw [src2]; exact hroot) (hsub s hs _ ?_) (by rw [tg2]; simp)
      simp [Ms, hGs]
  · -- the leaves
    intro α
    have hper : ∀ s, count α ((Ms s).bind (fun ε => ((elv query0.prog ε : List Fact) :
        Multiset Fact))) = (if fIn (c s) = α then 1 else 0) + ((if fOut (c s) = α then 1 else 0) +
        ((∑ x ∈ X s, if fMem (c s) (c x) = α then 1 else 0) +
          ∑ x ∈ X s, if G s ∧ fElem (c x) = α then 1 else 0)) := by
      intro s
      by_cases hGs : G s
      · have : Ms s = e1 (c s) ::ₘ e5 (c s) ::ₘ ∑ x ∈ X s, {e3 (c s) (c x)} := by
          simp only [Ms, if_pos hGs]
        rw [this]
        simp only [Multiset.cons_bind, bind_fsum, Multiset.singleton_bind, lv1, lv5, lv3,
          Multiset.count_add, count_fsum]
        simp only [Multiset.coe_count, List.count_cons, List.count_nil, beq_iff_eq, zero_add,
          hGs, true_and, Finset.sum_add_distrib]
        try ring
      · have : Ms s = e2 (c s) ::ₘ e6 (c s) ::ₘ ∑ x ∈ X s, {e4 (c s) (c x)} := by
          simp only [Ms, if_neg hGs]
        rw [this]
        simp only [Multiset.cons_bind, bind_fsum, Multiset.singleton_bind, lv2, lv6, lv4,
          Multiset.count_add, count_fsum]
        simp only [Multiset.coe_count, List.count_cons, List.count_nil, beq_iff_eq, zero_add,
          hGs, false_and, if_false, Finset.sum_const_zero, add_zero]
        try ring
    have hcount : count α (M.bind (fun ε => ((elv query0.prog ε : List Fact) : Multiset Fact))) =
        (if fEnd = α then 1 else 0) + ((∑ s ∈ S, if fIn (c s) = α then 1 else 0) +
        ((∑ s ∈ S, if fOut (c s) = α then 1 else 0) +
        ((∑ s ∈ S, ∑ x ∈ X s, if fMem (c s) (c x) = α then 1 else 0) +
        (∑ s ∈ S, ∑ x ∈ X s, if G s ∧ fElem (c x) = α then 1 else 0)))) := by
      simp only [M, Multiset.cons_bind, bind_fsum, lv0, Multiset.count_add, count_fsum, hper,
        Finset.sum_add_distrib]
      simp only [Multiset.coe_count, List.count_cons, List.count_nil, beq_iff_eq, zero_add]
    -- the five sums
    have hcinj : ∀ a b : A, c a = c b → a = b := fun a b h => hc h
    have h2 : (∑ s ∈ S, if fIn (c s) = α then 1 else 0) =
        if ∃ s ∈ S, fIn (c s) = α then 1 else 0 :=
      sum_ite_unique S (fun s => fIn (c s) = α) fun a _ b _ ha hb => hc (fIn_inj.mp (ha.trans hb.symm))
    have h3 : (∑ s ∈ S, if fOut (c s) = α then 1 else 0) =
        if ∃ s ∈ S, fOut (c s) = α then 1 else 0 :=
      sum_ite_unique S (fun s => fOut (c s) = α) fun a _ b _ ha hb =>
        hc (fOut_inj.mp (ha.trans hb.symm))
    have h4 : (∑ s ∈ S, ∑ x ∈ X s, if fMem (c s) (c x) = α then 1 else 0) =
        if ∃ s ∈ S, ∃ x ∈ X s, fMem (c s) (c x) = α then 1 else 0 := by
      rw [Finset.sum_congr rfl fun s _ => sum_ite_unique (X s) (fun x => fMem (c s) (c x) = α)
        fun a _ b _ ha hb => hc (fMem_inj.mp (ha.trans hb.symm)).2]
      exact sum_ite_unique S (fun s => ∃ x ∈ X s, fMem (c s) (c x) = α)
        fun a _ b _ ⟨x, _, ha⟩ ⟨y, _, hb⟩ => hc (fMem_inj.mp (ha.trans hb.symm)).1
    have h5 : (∑ s ∈ S, ∑ x ∈ X s, if G s ∧ fElem (c x) = α then 1 else 0) =
        if ∃ x, elem x ∧ fElem (c x) = α then 1 else 0 := by
      rw [Finset.sum_congr rfl fun s _ => sum_ite_unique (X s) (fun x => G s ∧ fElem (c x) = α)
        fun a _ b _ ha hb => hc (fElem_inj.mp (ha.2.trans hb.2.symm))]
      rw [sum_ite_unique S _ ?_]
      · congr 1
        apply propext
        constructor
        · rintro ⟨s, -, x, hx, -, h⟩; exact ⟨x, (hX s x hx).1, h⟩
        · rintro ⟨x, hx, rfl⟩
          obtain ⟨s, hGs, hm⟩ := hcov x hx
          exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGf s hGs⟩, x,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hm⟩, hGs, rfl⟩
      · rintro a _ b _ ⟨x, hx, hGa, ha⟩ ⟨y, hy, hGb, hb⟩
        have hxy : x = y := hc (fElem_inj.mp (ha.trans hb.symm))
        subst hxy
        by_contra hab
        exact hdisj a b hGa hGb hab x (hX a x hx).1 ⟨(hX a x hx).2, (hX b x hy).2⟩
    rw [hcount, h2, h3, h4, h5]
    -- membership in the database
    have hmS : ∀ s, s ∈ S ↔ fam s := fun s => by simp [S]
    have hmX : ∀ s x, x ∈ X s ↔ elem x ∧ mem x s := fun s x => by simp [X]
    by_cases hα : α ∈ Dl
    · rw [if_pos hα]
      rcases (hD α).mp hα with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, x, hs, hx, hm, rfl⟩ |
        ⟨x, hx, rfl⟩ | rfl
      · rw [if_neg (by fne), if_pos ⟨s, (hmS s).mpr hs, rfl⟩, if_neg (by rintro ⟨_, _, h⟩; fsimp at h),
          if_neg (by rintro ⟨_, _, _, _, h⟩; fsimp at h), if_neg (by rintro ⟨_, _, h⟩; fsimp at h)]
      · rw [if_neg (by fne), if_neg (by rintro ⟨_, _, h⟩; fsimp at h), if_pos ⟨s, (hmS s).mpr hs, rfl⟩,
          if_neg (by rintro ⟨_, _, _, _, h⟩; fsimp at h), if_neg (by rintro ⟨_, _, h⟩; fsimp at h)]
      · rw [if_neg (by fne), if_neg (by rintro ⟨_, _, h⟩; fsimp at h), if_neg (by rintro ⟨_, _, h⟩; fsimp at h),
          if_pos ⟨s, (hmS s).mpr hs, x, (hmX s x).mpr ⟨hx, hm⟩, rfl⟩,
          if_neg (by rintro ⟨_, _, h⟩; fsimp at h)]
      · rw [if_neg (by fne), if_neg (by rintro ⟨_, _, h⟩; fsimp at h), if_neg (by rintro ⟨_, _, h⟩; fsimp at h),
          if_neg (by rintro ⟨_, _, _, _, h⟩; fsimp at h), if_pos ⟨x, hx, rfl⟩]
      · rw [if_pos rfl, if_neg (by rintro ⟨_, _, h⟩; fsimp at h), if_neg (by rintro ⟨_, _, h⟩; fsimp at h),
          if_neg (by rintro ⟨_, _, _, _, h⟩; fsimp at h), if_neg (by rintro ⟨_, _, h⟩; fsimp at h)]
    · rw [if_neg hα]
      have n1 : ¬ fEnd = α := fun h => hα (h ▸ End_mem hD)
      have n2 : ¬ ∃ s ∈ S, fIn (c s) = α := fun ⟨s, hs, h⟩ =>
        hα (h ▸ (In_mem hD hc).mpr ⟨s, (hmS s).mp hs, rfl⟩)
      have n3 : ¬ ∃ s ∈ S, fOut (c s) = α := fun ⟨s, hs, h⟩ =>
        hα (h ▸ (Out_mem hD hc).mpr ⟨s, (hmS s).mp hs, rfl⟩)
      have n4 : ¬ ∃ s ∈ S, ∃ x ∈ X s, fMem (c s) (c x) = α := fun ⟨s, hs, x, hx, h⟩ =>
        hα (h ▸ (Mem_mem hD hc).mpr ⟨s, x, (hmS s).mp hs, ((hmX s x).mp hx).1,
          ((hmX s x).mp hx).2, rfl, rfl⟩)
      have n5 : ¬ ∃ x, elem x ∧ fElem (c x) = α := fun ⟨x, hx, h⟩ =>
        hα (h ▸ (Elem_mem hD hc).mpr ⟨x, hx, rfl⟩)
      rw [if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_neg n5]

end Proof.Hard
