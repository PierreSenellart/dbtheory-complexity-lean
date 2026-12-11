import Proof.Defs

/-!
# Invariants of the product construction
-/

open Problem

namespace Proof

theorem mem_step {acc : List PF} {e : REx} {f' : PF} :
    f' ∈ step acc e ↔ ∃ f ∈ acc, ∃ a ∈ e.1, (a.rel = f.1 ∧ a.args.length = f.2.length) ∧
      (f.1, (f.2.zip a.args).map (fun p => p.1 ++ [p.2])) = f' := by
  simp [step, List.mem_flatMap, List.mem_filter, and_assoc]

theorem getD_append_single {L : List REx} {e : REx} {l : ℕ} (hl : l < L.length) :
    (L ++ [e]).getD l ([], []) = L.getD l ([], []) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hl]

theorem getD_append_single_self {L : List REx} {e : REx} :
    (L ++ [e]).getD L.length ([], []) = e := by
  simp [List.getD_eq_getElem?_getD]

section
variable (U : List PF)

/-- (I1) product facts keep the relation symbol and arity of a unit fact. -/
theorem fold_I1 (L : List REx) : ∀ f ∈ L.foldl step U,
    ∃ u ∈ U, u.1 = f.1 ∧ u.2.length = f.2.length := by
  induction L using List.reverseRecOn with
  | nil => intro f hf; exact ⟨f, hf, rfl, rfl⟩
  | append_singleton L e ih =>
    intro f' hf'
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, mem_step] at hf'
    obtain ⟨f, hf, a, -, ⟨-, hlen⟩, rfl⟩ := hf'
    obtain ⟨u, hu, h1, h2⟩ := ih f hf
    refine ⟨u, hu, h1, ?_⟩
    simp [h2, hlen]

/-- (I2) components of product elements have the number of processed examples as length. -/
theorem fold_I2 (hU : ∀ u ∈ U, ∀ c ∈ u.2, c = []) (L : List REx) :
    ∀ f ∈ L.foldl step U, ∀ c ∈ f.2, c.length = L.length := by
  induction L using List.reverseRecOn with
  | nil => intro f hf c hc; simp [hU f hf c hc]
  | append_singleton L e ih =>
    intro f' hf' c' hc'
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, mem_step] at hf'
    obtain ⟨f, hf, a, -, -, rfl⟩ := hf'
    simp only [List.mem_map] at hc'
    obtain ⟨⟨c, v⟩, hp, rfl⟩ := hc'
    have := ih f hf c (List.of_mem_zip hp).1
    simp [this]

/-- (I3) the projections of a product fact are facts of the examples. -/
theorem fold_I3 (hU : ∀ u ∈ U, ∀ c ∈ u.2, c = []) (L : List REx) :
    ∀ f ∈ L.foldl step U, ∀ l < L.length,
      (⟨f.1, f.2.map (fun c => c.getD l 0)⟩ : Atom) ∈ (L.getD l ([], [])).1 := by
  induction L using List.reverseRecOn with
  | nil => intro f _ l hl; simp at hl
  | append_singleton L e ih =>
    intro f' hf' l hl
    have hf'' := hf'
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, mem_step] at hf'
    obtain ⟨f, hf, a, ha, ⟨hrel, hlen⟩, rfl⟩ := hf'
    have hI2 := fold_I2 U hU L f hf
    simp only [List.length_append, List.length_singleton] at hl
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | hl
    · rw [getD_append_single hl]
      have key : ((f.2.zip a.args).map (fun p => p.1 ++ [p.2])).map (fun c => c.getD l 0) =
          f.2.map (fun c => c.getD l 0) := by
        rw [List.map_map]
        have : ∀ p ∈ f.2.zip a.args, ((fun c : List ℕ => c.getD l 0) ∘
            (fun p : List ℕ × ℕ => p.1 ++ [p.2])) p = (fun c : List ℕ => c.getD l 0) p.1 := by
          intro p hp
          have := hI2 p.1 (List.of_mem_zip hp).1
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : l < p.1.length)]
        rw [List.map_congr_left this]
        show List.map ((fun c : List ℕ => c.getD l 0) ∘ Prod.fst) _ = _
        rw [← List.map_map, List.map_fst_zip (by omega)]
      simpa only [key] using ih f hf l hl
    · subst hl
      rw [getD_append_single_self]
      have key : ((f.2.zip a.args).map (fun p => p.1 ++ [p.2])).map (fun c => c.getD L.length 0) =
          a.args := by
        rw [List.map_map]
        have : ∀ p ∈ f.2.zip a.args, ((fun c : List ℕ => c.getD L.length 0) ∘
            (fun p : List ℕ × ℕ => p.1 ++ [p.2])) p = p.2 := by
          intro p hp
          have := hI2 p.1 (List.of_mem_zip hp).1
          simp [List.getD_eq_getElem?_getD, this]
        rw [List.map_congr_left this, List.map_snd_zip (by omega)]
      simp only [key]
      rw [← hrel]
      exact ha

/-- (I4) every family of homomorphic images of an atom yields a product fact. -/
theorem fold_I4 (L : List REx) (α : Atom) (hα : (α.rel, α.args.map (fun _ => ([] : List ℕ))) ∈ U)
    (H : ℕ → ℕ → ℕ) (hH : ∀ l < L.length, α.map (H l) ∈ (L.getD l ([], [])).1) :
    (α.rel, α.args.map (fun v => (List.range L.length).map (fun l => H l v))) ∈ L.foldl step U := by
  induction L using List.reverseRecOn with
  | nil => simpa using hα
  | append_singleton L e ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, mem_step]
    have hprev := ih (fun l hl => by
      have := hH l (by simp; omega)
      rwa [getD_append_single hl] at this)
    refine ⟨_, hprev, α.map (H L.length), ?_, ⟨rfl, by simp [Atom.map]⟩, ?_⟩
    · have := hH L.length (by simp)
      rwa [getD_append_single_self] at this
    · simp only [Atom.map, List.length_append, List.length_singleton, List.range_succ,
        List.map_append, List.map_singleton, Prod.mk.injEq, true_and]
      rw [List.zip_map', List.map_map]
      rfl

end

/-! ### Units -/

theorem units_nil (r : RInst) : ∀ u ∈ units r, ∀ c ∈ u.2, c = [] := by
  intro u hu c hc
  simp only [units, List.mem_map] at hu
  obtain ⟨a, -, rfl⟩ := hu
  simp only [List.mem_map] at hc
  obtain ⟨_, -, rfl⟩ := hc
  rfl

theorem mem_units (r : RInst) {u : PF} : u ∈ units r ↔
    ∃ β ∈ allAtoms r, (β.rel, β.args.map (fun _ => ([] : List ℕ))) = u := by
  simp [units]

theorem prodFacts_eq (n : ℕ) (r : RInst) : prodFacts n r = (r.2.1.take n).foldl step (units r) := rfl

end Proof
