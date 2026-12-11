import Proof.HardDefs

/-!
# The reduction from `∀∃`-QBF and its correctness
-/

namespace Hard

open Problem Cslib.Logic.PL Cslib.Complexity

/-! ### The instance -/

def gates (p : PrenexQBF) : List (QBF.Kind × Atom) := gateList p.matrix 0

def dd (p : PrenexQBF) : ℕ := p.matrix.tokens.length + 1 + (XV p).length

def gadPos (p : PrenexQBF) : List Atom := (List.range (dd p + 1)).map fun j => ⟨relA j, [gad 0]⟩

def gadNeg (p : PrenexQBF) : List Atom :=
  (List.range (dd p + 1)).flatMap fun j =>
    ((List.range (dd p + 1)).filter (fun k => k != j)).map fun k => ⟨relA k, [gad j]⟩

def rootAtom : Atom := ⟨relRoot, [0]⟩

def skel (p : PrenexQBF) : List Atom := (gates p).map Prod.snd ++ [rootAtom]

def struct (p : PrenexQBF) (c : ℕ) : List Atom := (skel p).map (Atom.map (fun t => elem t c))

def forceT (v c : ℕ) : Atom := ⟨relT v, [elem (2 * v + 1) c]⟩
def forceF (v c : ℕ) : Atom := ⟨relF v, [elem (2 * v + 1) c]⟩

def P0 (p : PrenexQBF) : DataExample :=
  ⟨struct p 0 ++ (XV p).flatMap (fun v => [forceT v 0, forceF v 0]) ++ gadPos p, []⟩

def Pv (p : PrenexQBF) (v : ℕ) : DataExample :=
  ⟨struct p 0 ++ struct p 1 ++
    (XV p).flatMap (fun u => if u = v then [forceT u 0, forceF u 1]
      else [forceT u 0, forceF u 0, forceT u 1, forceF u 1]) ++ gadPos p, []⟩

def Nex (p : PrenexQBF) : DataExample :=
  ⟨(gates p).flatMap evalFacts ++ [⟨relRoot, [elem 0 1]⟩] ++
    (XV p).flatMap (fun v => [forceT v 1, forceF v 0]) ++ gadNeg p, []⟩

def candQ (p : PrenexQBF) : CQ := ⟨[], (List.range (dd p + 1)).map fun j => ⟨relA j, [0]⟩⟩

def emptyQ : CQ := ⟨[], []⟩

def red (p : PrenexQBF) : Instance := ⟨emptyQ, P0 p :: (XV p).map (Pv p), [Nex p], candQ p⟩

/-- The competitor built from an assignment of the universal variables. -/
def compQ (p : PrenexQBF) (α : ℕ → Bool) : CQ :=
  ⟨[], skel p ++ (XV p).map (fun v => if α v then ⟨relT v, [2 * v + 1]⟩ else ⟨relF v, [2 * v + 1]⟩)⟩

/-! ### Relation symbols -/

lemma relNode_mod (i : ℕ) : relNode i % 4 = 0 := by unfold relNode; omega
lemma relNode_ne (i : ℕ) : relNode i ≠ 0 := by unfold relNode; omega
lemma relT_mod (v : ℕ) : relT v % 4 = 1 := by unfold relT; omega
lemma relF_mod (v : ℕ) : relF v % 4 = 2 := by unfold relF; omega
lemma relA_mod (j : ℕ) : relA j % 4 = 3 := by unfold relA; omega
lemma relT_inj {u v : ℕ} (h : relT u = relT v) : u = v := by unfold relT at h; omega
lemma relF_inj {u v : ℕ} (h : relF u = relF v) : u = v := by unfold relF at h; omega
lemma relA_inj {u v : ℕ} (h : relA u = relA v) : u = v := by unfold relA at h; omega

lemma gates_rel {p : PrenexQBF} {x : QBF.Kind × Atom} (hx : x ∈ gates p) :
    ∃ i, x.2.rel = relNode i :=
  let ⟨⟨i, _, _, h, _⟩, _⟩ := gateList_range _ _ x hx; ⟨i, h⟩

lemma gates_inj {p : PrenexQBF} {x y : QBF.Kind × Atom} (hx : x ∈ gates p) (hy : y ∈ gates p)
    (h : x.2.rel = y.2.rel) : x = y :=
  gateList_rel_inj _ _ x hx y hy h

lemma evalFacts_shape (x : QBF.Kind × Atom) (hx : ∃ φ off, x ∈ gateList φ off) :
    ∀ f ∈ evalFacts x, f.rel = x.2.rel ∧ f.args.length = x.2.args.length := by
  obtain ⟨φ, off, hx⟩ := hx
  induction φ generalizing off with
  | var v | top | bot =>
    simp only [gateList, List.mem_singleton] at hx; subst hx
    simp [evalFacts]
  | not φ ih =>
    simp only [gateList, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp [evalFacts]
    · exact ih _ hx
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ =>
    simp only [gateList, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · simp only [evalFacts, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil,
        or_false]
      rintro f (rfl | rfl | rfl | rfl) <;> simp
    · exact ihφ _ hx
    · exact ihψ _ hx
  | ex v φ | all v φ => simp [gateList] at hx

lemma evalFacts_rel {p : PrenexQBF} {x : QBF.Kind × Atom} (hx : x ∈ gates p) {f : Atom}
    (hf : f ∈ evalFacts x) : f.rel = x.2.rel :=
  (evalFacts_shape x ⟨_, _, hx⟩ f hf).1

/-! ### Membership in the examples -/

lemma mem_struct {p : PrenexQBF} {c : ℕ} {f : Atom} :
    f ∈ struct p c ↔ (∃ x ∈ gates p, f = x.2.map (fun t => elem t c)) ∨
      f = ⟨relRoot, [elem 0 c]⟩ := by
  simp only [struct, skel, List.map_append, List.map_map, List.mem_append, List.mem_map,
    Function.comp_apply, List.map_cons, List.map_nil, List.mem_singleton]
  constructor
  · rintro (⟨x, hx, rfl⟩ | rfl)
    · exact .inl ⟨x, hx, rfl⟩
    · exact .inr rfl
  · rintro (⟨x, hx, rfl⟩ | rfl)
    · exact .inl ⟨x, hx, rfl⟩
    · exact .inr rfl

lemma mem_gadPos {p : PrenexQBF} {f : Atom} :
    f ∈ gadPos p ↔ ∃ j ≤ dd p, f = ⟨relA j, [gad 0]⟩ := by
  simp only [gadPos, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩

lemma mem_gadNeg {p : PrenexQBF} {f : Atom} :
    f ∈ gadNeg p ↔ ∃ j ≤ dd p, ∃ k ≤ dd p, k ≠ j ∧ f = ⟨relA k, [gad j]⟩ := by
  simp only [gadNeg, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨j, hj, k, ⟨hk, hkj⟩, rfl⟩; exact ⟨j, by omega, k, by omega, hkj, rfl⟩
  · rintro ⟨j, hj, k, hk, hkj, rfl⟩; exact ⟨j, by omega, k, ⟨by omega, hkj⟩, rfl⟩

lemma mem_P0 {p : PrenexQBF} {f : Atom} :
    f ∈ (P0 p).facts ↔ f ∈ struct p 0 ∨ (∃ v ∈ XV p, f = forceT v 0 ∨ f = forceF v 0) ∨
      f ∈ gadPos p := by
  simp only [P0, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
    or_assoc]

lemma mem_Pv {p : PrenexQBF} {v : ℕ} {f : Atom} :
    f ∈ (Pv p v).facts ↔ f ∈ struct p 0 ∨ f ∈ struct p 1 ∨
      (∃ u ∈ XV p, (u = v ∧ (f = forceT u 0 ∨ f = forceF u 1)) ∨
        (u ≠ v ∧ (f = forceT u 0 ∨ f = forceF u 0 ∨ f = forceT u 1 ∨ f = forceF u 1))) ∨
      f ∈ gadPos p := by
  simp only [Pv, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (((h | h) | ⟨u, hu, h⟩) | h)
    · exact .inl h
    · exact .inr (.inl h)
    · refine .inr (.inr (.inl ⟨u, hu, ?_⟩))
      split_ifs at h with huv
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; exact .inl ⟨huv, h⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; exact .inr ⟨huv, h⟩
    · exact .inr (.inr (.inr h))
  · rintro (h | h | ⟨u, hu, h⟩ | h)
    · exact .inl (.inl (.inl h))
    · exact .inl (.inl (.inr h))
    · refine .inl (.inr ⟨u, hu, ?_⟩)
      rcases h with ⟨huv, h⟩ | ⟨huv, h⟩
      · rw [if_pos huv]; simpa using h
      · rw [if_neg huv]; simpa using h
    · exact .inr h

lemma mem_Nex {p : PrenexQBF} {f : Atom} :
    f ∈ (Nex p).facts ↔ (∃ x ∈ gates p, f ∈ evalFacts x) ∨ f = ⟨relRoot, [elem 0 1]⟩ ∨
      (∃ v ∈ XV p, f = forceT v 1 ∨ f = forceF v 0) ∨ f ∈ gadNeg p := by
  simp only [Nex, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
    or_assoc]

/-! ### Edit distance to the empty Boolean query -/

lemma isCoreOf_empty : IsCoreOf ∅ ∅ [] :=
  ⟨le_rfl, fun _ _ v hv => by obtain ⟨f, hf, _⟩ := hv; simp at hf,
    ⟨id, fun f hf => by simp at hf, rfl⟩, ⟨id, fun f hf => by simp at hf, rfl⟩⟩

lemma mem_editDistValues_empty {r : CQ} (hr : r.head = []) {n : ℕ} :
    n ∈ editDistValues emptyQ r ↔ ∃ C, IsCoreOf C r.canonFacts [] ∧ n = C.card := by
  constructor
  · rintro ⟨C₁, C₂, ρ, h₁, h₂, -, rfl⟩
    have : C₁ = ∅ := Finset.subset_empty.1 h₁.1
    subst this
    refine ⟨C₂, hr ▸ h₂, ?_⟩
    simp [symmDiffAtoms, card_image_map_perm]
  · rintro ⟨C, hC, rfl⟩
    refine ⟨∅, C, 1, isCoreOf_empty, hr ▸ hC, by simp [hr, emptyQ], ?_⟩
    simp only [symmDiffAtoms, Finset.empty_sdiff, Finset.sdiff_empty, Finset.empty_union]
    exact (card_image_map_perm 1 C).symm

lemma editDist_empty_le {r : CQ} (hr : r.head = []) : editDist emptyQ r ≤ r.body.length := by
  obtain ⟨C, hC⟩ := exists_isCoreOf r.canonFacts []
  refine (editDist_le ((mem_editDistValues_empty hr).2 ⟨C, hC, rfl⟩)).trans ?_
  exact (Finset.card_le_card hC.1).trans (List.toFinset_card_le _)

lemma exists_core_of_editDist_empty_lt {r : CQ} (hr : r.head = []) {m : ℕ}
    (h : editDist emptyQ r < m) : ∃ C, IsCoreOf C r.canonFacts [] ∧ C.card < m := by
  have hmem := editDist_mem (q₁ := emptyQ) (q₂ := r) (by simp [emptyQ]) (by simp [hr])
    (by simp [hr, emptyQ])
  obtain ⟨C, hC, he⟩ := (mem_editDistValues_empty hr).1 hmem
  exact ⟨C, hC, he ▸ h⟩

lemma candQ_facts_card (p : PrenexQBF) : (candQ p).canonFacts.card = dd p + 1 := by
  simp only [candQ, CQ.canonFacts]
  rw [List.toFinset_card_of_nodup]
  · simp
  · refine List.Nodup.map (fun i j h => ?_) List.nodup_range
    simp only [Atom.mk.injEq, and_true] at h
    exact relA_inj h

lemma editDist_candQ (p : PrenexQBF) : editDist emptyQ (candQ p) = dd p + 1 := by
  have hmem := editDist_mem (q₁ := emptyQ) (q₂ := candQ p) (by simp [emptyQ])
    (by simp [candQ]) (by simp [candQ, emptyQ])
  obtain ⟨C, hC, he⟩ := (mem_editDistValues_empty (r := candQ p) rfl).1 hmem
  rw [he, ← candQ_facts_card p]
  congr 1
  apply le_antisymm hC.1
  obtain ⟨g, hg⟩ := hC.2.2.1
  intro f hf
  have hfg := hg.1 f hf
  have hf' := hf
  simp only [candQ, CQ.canonFacts, List.mem_toFinset, List.mem_map, List.mem_range] at hf'
  obtain ⟨j, hj, rfl⟩ := hf'
  have hm := hC.1 hfg
  simp only [candQ, CQ.canonFacts, List.mem_toFinset, List.mem_map, List.mem_range,
    Atom.map, List.map_cons, List.map_nil, Atom.mk.injEq] at hm
  obtain ⟨k, -, hk, hk'⟩ := hm
  have : g 0 = 0 := by simpa using hk'.symm
  simpa [Atom.map, this] using hfg

end Hard
