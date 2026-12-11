import Proof.Block

/-!
# Position-level semantics of the parsed input

The closed forms of `Proof.Parse` written as blocks, the phase predicates written with
markers, and the comparison of blocks (numbers, lengths, lists, sets) through indices.
-/

namespace Proof

open Spec Classical

variable (w : List Letter)

/-! ### The closed forms are blocks -/

theorem digsCF_eq (p : ℕ) :
    digsCF w p = (blk (IsD w) (IsSep w) p).map fun x => decide (lt w x = .d1) := rfl

theorem symCF_eq (c : ℕ) :
    symCF w c = (blk (IsS w) (FactClose w) c).map fun x => decide (lt w x = .s1) := rfl

theorem tupCF_eq (c : ℕ) : tupCF w c = (blk (IsSep w) (IsClose w) c).map (val w) := rfl

theorem factsCF_eq (c : ℕ) : factsCF w c = (blk (FactClose w) (FactsReset w) c).map (factAt w) :=
  rfl

theorem disj_D : ∀ y, IsD w y → ¬ IsSep w y := by
  intro y h h'; unfold IsD at h; unfold IsSep at h'; rcases h with h | h <;> rw [h] at h' <;> cases h'

theorem disj_S : ∀ y, IsS w y → ¬ FactClose w y := by
  intro y h h'; unfold IsS at h; have := h'.1; rcases h with h | h <;> rw [h] at this <;> cases this

theorem disj_T : ∀ y, IsSep w y → ¬ IsClose w y := by
  intro y h h'; unfold IsSep at h; unfold IsClose at h'; rw [h] at h'; cases h'

theorem disj_F : ∀ y, FactClose w y → ¬ FactsReset w y := by
  rintro y ⟨h1, h2⟩ (h | ⟨-, h⟩ | ⟨-, h⟩)
  · rw [h1] at h; cases h
  · rcases h2 with h2 | h2 <;> rw [h2] at h <;> cases h
  · rcases h2 with h2 | h2 <;> rw [h2] at h <;> cases h

/-! ### Phases through markers -/

/-- Marker at a position. -/
def Mk (j : ℕ) : Prop := IsMarkL (lt w j)

/-- The last marker before `x` is the letter `c`. -/
def LastIs (c : Letter) (x : ℕ) : Prop := ∃ y < x, lt w y = c ∧ noIn (Mk w) y x

theorem lastMark_some_iff (i : ℕ) (c : Letter) :
    lastMark w i = some c ↔ IsMarkL c ∧ LastIs w c i := by
  induction i with
  | zero => simp [lastMark, LastIs]
  | succ i ih =>
    rw [lastMark_succ]
    split_ifs with hm
    · simp only [Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨hm, i, by omega, rfl, fun j h1 h2 => by omega⟩
      · rintro ⟨-, y, hy, hyc, hn⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hy | rfl
        · exact absurd hm (hn i hy (by omega))
        · exact hyc
    · rw [ih]
      constructor
      · rintro ⟨hc, y, hy, hyc, hn⟩
        refine ⟨hc, y, by omega, hyc, fun j h1 h2 => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2 | rfl
        · exact hn j h1 h2
        · exact hm
      · rintro ⟨hc, y, hy, hyc, hn⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hy | rfl
        · exact ⟨hc, y, hy, hyc, fun j h1 h2 => hn j h1 (by omega)⟩
        · exact absurd (hyc ▸ hc) hm

theorem lastMark_none_iff (i : ℕ) : lastMark w i = none ↔ ∀ y < i, ¬ Mk w y := by
  induction i with
  | zero => simp [lastMark]
  | succ i ih =>
    rw [lastMark_succ]
    split_ifs with hm
    · simp only [reduceCtorEq, false_iff, not_forall, not_not]
      exact ⟨i, by omega, hm⟩
    · rw [ih]
      constructor
      · intro h y hy
        rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hy | rfl
        · exact h y hy
        · exact hm
      · intro h y hy
        exact h y (by omega)

theorem phase_cases (i : ℕ) :
    ((phaseCF w i = .body ∨ phaseCF w i = .db) ↔
        (lastMark w i = some .close ∨ lastMark w i = some .qend)) ∧
      (phaseCF w i = .tupP ↔ lastMark w i = some .pend) ∧
      (phaseCF w i = .tupN ↔ lastMark w i = some .nend) := by
  unfold phaseCF
  have hinv := (lastMark_inv w i).2.2
  rcases h : lastMark w i with _ | m
  · simp [phaseOf]
  · have hm := hinv m h
    unfold IsMarkL at hm
    rcases hm with rfl | rfl | rfl | rfl <;> simp [phaseOf] <;> split_ifs <;> simp <;> tauto

theorem lastIs_iff (c : Letter) (hc : IsMarkL c) (i : ℕ) :
    LastIs w c i ↔ lastMark w i = some c := by
  rw [lastMark_some_iff]
  exact ⟨fun h => ⟨hc, h⟩, fun h => h.2⟩

theorem factClose_iff (c : ℕ) :
    FactClose w c ↔ lt w c = .close ∧ (LastIs w .close c ∨ LastIs w .qend c) := by
  unfold FactClose
  rw [(phase_cases w c).1, lastIs_iff w _ (by simp [IsMarkL]),
    lastIs_iff w _ (by simp [IsMarkL])]

theorem posClose_iff (c : ℕ) : PosClose w c ↔ lt w c = .close ∧ LastIs w .pend c := by
  unfold PosClose
  rw [(phase_cases w c).2.1, lastIs_iff w _ (by simp [IsMarkL])]

theorem negClose_iff (c : ℕ) : NegClose w c ↔ lt w c = .close ∧ LastIs w .nend c := by
  unfold NegClose
  rw [(phase_cases w c).2.2, lastIs_iff w _ (by simp [IsMarkL])]

theorem headClose_iff (c : ℕ) : HeadClose w c ↔ lt w c = .close ∧ ∀ y < c, ¬ Mk w y := by
  unfold HeadClose
  rw [phaseCF_head_iff, lastMark_none_iff]

/-! ### Comparing blocks -/

section Compare

variable {D B : ℕ → Prop}

theorem getD_map_blk_true (hDB : ∀ y, D y → ¬ B y) (β : ℕ → Prop) [DecidablePred β] (p t : ℕ) :
    ((blk D B p).map fun x => decide (β x)).getD t false = true ↔
      ∃ x ∈ blk D B p, bidx D B x = t ∧ β x := by
  rw [getD_map_blk hDB]
  split_ifs with h
  · simp only [decide_eq_true_eq]
    constructor
    · intro hb
      exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2, hb⟩
    · rintro ⟨x, hx, hxt, hb⟩
      have : h.choose = x := eq_of_bidx_eq hDB h.choose_spec.1 hx (h.choose_spec.2.trans hxt.symm)
      rw [this]; exact hb
  · simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro x hx hxt _
    exact h ⟨x, hx, hxt⟩

theorem ofBits_blk_eq_iff (hDB : ∀ y, D y → ¬ B y) (β : ℕ → Prop) [DecidablePred β] (p p' : ℕ) :
    ofBits ((blk D B p).map fun x => decide (β x)) =
        ofBits ((blk D B p').map fun x => decide (β x)) ↔
      (∀ x ∈ blk D B p, β x → ∃ x' ∈ blk D B p', bidx D B x = bidx D B x' ∧ β x') ∧
        (∀ x' ∈ blk D B p', β x' → ∃ x ∈ blk D B p, bidx D B x' = bidx D B x ∧ β x) := by
  rw [ofBits_eq_iff]
  have key : ∀ t, (((blk D B p).map fun x => decide (β x)).getD t false =
      ((blk D B p').map fun x => decide (β x)).getD t false) ↔
      ((∃ x ∈ blk D B p, bidx D B x = t ∧ β x) ↔ ∃ x ∈ blk D B p', bidx D B x = t ∧ β x) := by
    intro t
    rw [← getD_map_blk_true hDB β p t, ← getD_map_blk_true hDB β p' t]
    cases ((blk D B p).map fun x => decide (β x)).getD t false <;>
      cases ((blk D B p').map fun x => decide (β x)).getD t false <;> simp
  simp only [key]
  constructor
  · intro h
    refine ⟨fun x hx hb => ?_, fun x' hx' hb => ?_⟩
    · obtain ⟨x', hx', e, hb'⟩ := (h (bidx D B x)).mp ⟨x, hx, rfl, hb⟩
      exact ⟨x', hx', e.symm, hb'⟩
    · obtain ⟨x, hx, e, hb'⟩ := (h (bidx D B x')).mpr ⟨x', hx', rfl, hb⟩
      exact ⟨x, hx, e.symm, hb'⟩
  · rintro ⟨h1, h2⟩ t
    constructor
    · rintro ⟨x, hx, rfl, hb⟩
      obtain ⟨x', hx', e, hb'⟩ := h1 x hx hb
      exact ⟨x', hx', e.symm, hb'⟩
    · rintro ⟨x', hx', rfl, hb⟩
      obtain ⟨x, hx, e, hb'⟩ := h2 x' hx' hb
      exact ⟨x, hx, e.symm, hb'⟩

theorem length_blk_eq_iff (hDB : ∀ y, D y → ¬ B y) (p p' : ℕ) :
    (blk D B p).length = (blk D B p').length ↔
      (∀ x ∈ blk D B p, ∃ x' ∈ blk D B p', bidx D B x = bidx D B x') ∧
        (∀ x' ∈ blk D B p', ∃ x ∈ blk D B p, bidx D B x' = bidx D B x) := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun x' hx' => ?_⟩
    · have := (getElem_blk_bidx hDB hx).1
      rw [h] at this
      obtain ⟨x', hx', e⟩ := (exists_mem_blk_bidx hDB).mp this
      exact ⟨x', hx', e.symm⟩
    · have := (getElem_blk_bidx hDB hx').1
      rw [← h] at this
      obtain ⟨x, hx, e⟩ := (exists_mem_blk_bidx hDB).mp this
      exact ⟨x, hx, e.symm⟩
  · rintro ⟨h1, h2⟩
    apply le_antisymm
    · by_contra hlt
      push_neg at hlt
      obtain ⟨x, hx, e⟩ := (exists_mem_blk_bidx hDB (p := p)).mp hlt
      obtain ⟨x', hx', e'⟩ := h1 x hx
      have := (getElem_blk_bidx hDB hx').1
      omega
    · by_contra hlt
      push_neg at hlt
      obtain ⟨x, hx, e⟩ := (exists_mem_blk_bidx hDB (p := p')).mp hlt
      obtain ⟨x', hx', e'⟩ := h2 x hx
      have := (getElem_blk_bidx hDB hx').1
      omega

theorem map_blk_eq_iff (hDB : ∀ y, D y → ¬ B y) {α : Type} (g : ℕ → α) (p p' : ℕ) :
    (blk D B p).map g = (blk D B p').map g ↔
      (blk D B p).length = (blk D B p').length ∧
        ∀ x ∈ blk D B p, ∀ x' ∈ blk D B p', bidx D B x = bidx D B x' → g x = g x' := by
  constructor
  · intro h
    have hl : (blk D B p).length = (blk D B p').length := by
      simpa using congrArg List.length h
    refine ⟨hl, fun x hx x' hx' e => ?_⟩
    obtain ⟨h1, e1⟩ := getElem_blk_bidx hDB hx
    obtain ⟨h2, e2⟩ := getElem_blk_bidx hDB hx'
    have := congrArg (fun l => l[bidx D B x]?) h
    simp only [List.getElem?_map, List.getElem?_eq_getElem h1, e1, Option.map_some] at this
    rw [List.getElem?_eq_getElem (hl ▸ h1)] at this
    simp only [Option.map_some, Option.some.injEq] at this
    rw [this]
    congr 1
    rw [← e2]
    simp only [e]
  · rintro ⟨hl, h⟩
    apply List.ext_getElem
    · simpa using hl
    · intro t h1 h2
      simp only [List.getElem_map]
      simp only [List.length_map] at h1 h2
      apply h _ (List.getElem_mem h1) _ (List.getElem_mem h2)
      rw [bidx_getElem_blk hDB, bidx_getElem_blk hDB]

end Compare

theorem toFinset_map_eq_iff {α β : Type} [DecidableEq β] (g : α → β) (l l' : List α) :
    (l.map g).toFinset = (l'.map g).toFinset ↔
      (∀ x ∈ l, ∃ x' ∈ l', g x = g x') ∧ (∀ x' ∈ l', ∃ x ∈ l, g x' = g x) := by
  rw [Finset.ext_iff]
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun x' hx' => ?_⟩
    · obtain ⟨x', hx', e⟩ := (h (g x)).mp ⟨x, hx, rfl⟩
      exact ⟨x', hx', e.symm⟩
    · obtain ⟨x, hx, e⟩ := (h (g x')).mpr ⟨x', hx', rfl⟩
      exact ⟨x, hx, e.symm⟩
  · rintro ⟨h1, h2⟩ y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨x', hx', e⟩ := h1 x hx
      exact ⟨x', hx', e.symm⟩
    · rintro ⟨x', hx', rfl⟩
      obtain ⟨x, hx, e⟩ := h2 x' hx'
      exact ⟨x, hx, e.symm⟩

/-! ### The parsed input, position by position -/

/-- The fact closes of the body: those of the block of the last `qend`. -/
def InBody (f : ℕ) : Prop :=
  ∃ r < w.length, IsQ w r ∧ (∀ j, r < j → j < w.length → ¬ IsQ w j) ∧
    f ∈ blk (FactClose w) (FactsReset w) r

theorem mem_body_iff (α : Problem.Fact) :
    α ∈ bodyCF w w.length ↔ ∃ f, InBody w f ∧ factAt w f = α := by
  unfold bodyCF
  generalize hl : (List.range w.length).filter (fun c => IsQ w c) = l
  have hmem : ∀ r, r ∈ l ↔ r < w.length ∧ IsQ w r := by
    intro r; rw [← hl]; simp
  have hsorted : l.Pairwise (· < ·) := hl ▸ (List.pairwise_lt_range).filter _
  rcases l.eq_nil_or_concat with h | ⟨L, r, rfl⟩
  · subst h
    simp only [List.map_nil, List.getLastD_nil, List.not_mem_nil, false_iff, not_exists,
      not_and]
    rintro f ⟨r, hr, hq, -⟩
    exact absurd ((hmem r).mpr ⟨hr, hq⟩) (by simp)
  · rw [List.concat_eq_append] at hmem hsorted ⊢
    have hgl : ((L ++ [r]).map (factsCF w)).getLastD [] = factsCF w r := by simp
    rw [hgl]
    have hr := (hmem r).mp (by simp)
    have hlast : ∀ j, r < j → j < w.length → ¬ IsQ w j := by
      intro j h1 h2 hj
      have := (hmem j).mpr ⟨h2, hj⟩
      rw [List.mem_append] at this
      rcases this with h | h
      · have := (List.pairwise_append.mp hsorted).2.2 j h r (by simp)
        omega
      · simp at h; omega
    constructor
    · intro h
      rw [factsCF_eq, List.mem_map] at h
      obtain ⟨f, hf, rfl⟩ := h
      exact ⟨f, ⟨r, hr.1, hr.2, hlast, hf⟩, rfl⟩
    · rintro ⟨f, ⟨r', hr', hq', hl', hf⟩, rfl⟩
      have : r' = r := by
        rcases lt_trichotomy r' r with h | h | h
        · exact absurd hr.2 (hl' r h hr.1)
        · exact h
        · exact absurd hq' (hlast r' h hr')
      subst this
      rw [factsCF_eq]
      exact List.mem_map_of_mem hf

theorem headClose_unique {h h' : ℕ} (hh : HeadClose w h) (hh' : HeadClose w h') : h = h' := by
  rw [headClose_iff] at hh hh'
  rcases lt_trichotomy h h' with H | H | H
  · exact absurd (by unfold Mk IsMarkL; simp [hh.1]) (hh'.2 h H)
  · exact H
  · exact absurd (by unfold Mk IsMarkL; simp [hh'.1]) (hh.2 h' H)

theorem headCF_cases :
    (∃ h < w.length, HeadClose w h ∧ headCF w w.length = tupCF w h) ∨
      ((∀ h < w.length, ¬ HeadClose w h) ∧ headCF w w.length = []) := by
  unfold headCF
  by_cases hex : ∃ h < w.length, HeadClose w h
  · left
    obtain ⟨h, hlt, hh⟩ := hex
    have hall : ∀ x ∈ (List.range w.length).filter (fun c => HeadClose w c), x = h := by
      intro x hx
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hx
      exact headClose_unique w hx.2 hh
    have hne : (List.range w.length).filter (fun c => HeadClose w c) ≠ [] := by
      intro h0
      have : h ∈ (List.range w.length).filter (fun c => HeadClose w c) := by simp [hlt, hh]
      rw [h0] at this; simp at this
    obtain ⟨a, t, hat⟩ := List.exists_cons_of_ne_nil hne
    have ha : a = h := hall a (by rw [hat]; simp)
    exact ⟨h, hlt, hh, by rw [hat, ha]; simp⟩
  · right
    simp only [not_exists, not_and] at hex
    have : (List.range w.length).filter (fun c => HeadClose w c) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      simp only [List.mem_range] at hx
      simpa using hex x hx
    exact ⟨hex, by simp [this]⟩

theorem mem_pos_iff (e : Problem.DataExample) :
    e ∈ (posCF w w.length).toFinset ↔ ∃ c < w.length, PosClose w c ∧ exm w c = e := by
  simp only [posCF, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨c, ⟨h1, h2⟩, h3⟩; exact ⟨c, h1, h2, h3⟩
  · rintro ⟨c, h1, h2, h3⟩; exact ⟨c, ⟨h1, h2⟩, h3⟩

theorem mem_neg_iff (e : Problem.DataExample) :
    e ∈ (negCF w w.length).toFinset ↔ ∃ c < w.length, NegClose w c ∧ exm w c = e := by
  simp only [negCF, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨c, ⟨h1, h2⟩, h3⟩; exact ⟨c, h1, h2, h3⟩
  · rintro ⟨c, h1, h2, h3⟩; exact ⟨c, ⟨h1, h2⟩, h3⟩

theorem mem_db_iff (c : ℕ) (f : Problem.Fact) :
    f ∈ (exm w c).1 ↔ ∃ g ∈ blk (FactClose w) (FactsReset w) c, factAt w g = f := by
  simp [exm, factsCF_eq]

end Proof
