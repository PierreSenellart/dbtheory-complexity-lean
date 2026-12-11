import Proof.Gadget

/-!
# The hardness reduction from `Σ₂SAT` and its correctness

From a prenex formula `∃ X ∀ Y φ` we build the Boolean CQ `q` consisting of
* the gadget of `φ` (`Hard.gad`), together with the root atom `R(root)`;
* both choice atoms `T(x)` and `F(x)` for every effectively existential variable `x`;
* an identity atom `I_u(u)` for every query variable `u` (this makes every subset of `q` rigid);

a positive example `e⁺` (complete gate relations over `{0, 1}`, but `T` only on `1` and `F` only
on `0`), a negative example `e⁻` (the truth tables), and the distance bound `|X|`.
A fitting CQ within distance `|X|` must delete one choice atom per existential variable and
nothing else, so it is a choice of `X`; it avoids `e⁻` exactly when `∀ Y φ` holds for that choice.
-/

namespace Hard

open Cslib.Logic.PL Cslib.Complexity Problem

/-! ### The instance -/

def idFacts (M : ℕ) : List Atom := (List.range M).flatMap fun u => [(8 + u, [0]), (8 + u, [1])]

def gatePos : List Atom :=
  [(0, [1]), (1, [0]), (2, [0]), (2, [1]), (3, [0]), (3, [1]), (4, [0]), (4, [1]),
    (5, [0, 0]), (5, [0, 1]), (5, [1, 0]), (5, [1, 1]),
    (6, [0, 0, 0]), (6, [0, 0, 1]), (6, [0, 1, 0]), (6, [0, 1, 1]),
    (6, [1, 0, 0]), (6, [1, 0, 1]), (6, [1, 1, 0]), (6, [1, 1, 1]),
    (7, [0, 0, 0]), (7, [0, 0, 1]), (7, [0, 1, 0]), (7, [0, 1, 1]),
    (7, [1, 0, 0]), (7, [1, 0, 1]), (7, [1, 1, 0]), (7, [1, 1, 1])]

def blk0 (a : PrenexQBF) : List ℕ := a.blocks.headD []
def blk1 (a : PrenexQBF) : List ℕ := a.blocks.tail.headD []
def vars (a : PrenexQBF) : List ℕ := a.blocks.flatten

/-- The effectively existential variables, without repetitions. -/
def evars (a : PrenexQBF) : List ℕ :=
  ((blk0 a).filter fun v => !((blk1 a).contains v)).eraseDupsBy fun x y => decide (x = y)

def gadRes (a : PrenexQBF) : List ℕ × List Atom :=
  (a.matrix.tokens.reverse.zipIdx 0).foldl (step (vars a)) ([], [])

/-- A bound on all query variables. -/
def bnd (a : PrenexQBF) : ℕ := 2 * ((vars a).length + a.matrix.tokens.length)

def choiceAtoms (a : PrenexQBF) : List Atom :=
  (evars a).flatMap fun v => [(0, [vid (vars a) v]), (1, [vid (vars a) v])]

def idAtoms (M : ℕ) : List Atom := (List.range M).map fun u => (8 + u, [u])

def body (a : PrenexQBF) : List Atom :=
  (gadRes a).2 ++ [(2, [(gadRes a).1.headD 0])] ++ choiceAtoms a ++ idAtoms (bnd a)

def schemaOf (M : ℕ) : List ℕ := [1, 1, 1, 1, 1, 2, 3, 3] ++ List.replicate M 1

def posEx (M : ℕ) : DataExample := ⟨gatePos ++ idFacts M, []⟩
def negEx (M : ℕ) : DataExample := ⟨gateNeg ++ idFacts M, []⟩

/-- The reduction. -/
def red (a : PrenexQBF) : Instance :=
  ⟨schemaOf (bnd a), ⟨[], body a⟩, [posEx (bnd a)], [negEx (bnd a)], (evars a).length⟩

/-- A fixed no-instance (its query is unsafe). -/
def noInst : Instance := ⟨[], ⟨[0], []⟩, [], [], 0⟩

theorem noInst_not : ¬ IsYes noInst := by
  rintro ⟨⟨⟨-, h, -⟩, -⟩, -⟩
  simpa [noInst] using h 0 (by simp [noInst])

/-! ### Semantics of the prefix -/

theorem eval_exs_iff (vs : List ℕ) (φ : QBF ℕ) (σ : ℕ → Bool) :
    (QBF.exs vs φ).eval σ = true ↔ ∃ s : ℕ → Bool, (∀ v, v ∉ vs → s v = σ v) ∧
      φ.eval s = true := by
  induction vs generalizing σ with
  | nil => exact ⟨fun h => ⟨σ, fun _ _ => rfl, h⟩, fun ⟨s, hs, h⟩ => by
      rwa [show s = σ from funext fun v => hs v (by simp)] at h⟩
  | cons v vs ih =>
    change (QBF.ex v (QBF.exs vs φ)).eval σ = true ↔ _
    rw [QBF.eval_ex_eq_true_iff]
    simp only [ih]
    constructor
    · rintro ⟨b, s, hs, h⟩
      refine ⟨s, fun w hw => ?_, h⟩
      simp only [List.mem_cons, not_or] at hw
      rw [hs w hw.2, Function.update_of_ne hw.1]
    · rintro ⟨s, hs, h⟩
      refine ⟨s v, s, fun w hw => ?_, h⟩
      by_cases hwv : w = v
      · subst hwv; simp
      · rw [Function.update_of_ne hwv]
        exact hs w (by simp [hwv, hw])

theorem eval_alls_iff (vs : List ℕ) (φ : QBF ℕ) (σ : ℕ → Bool) :
    (QBF.alls vs φ).eval σ = true ↔ ∀ s : ℕ → Bool, (∀ v, v ∉ vs → s v = σ v) →
      φ.eval s = true := by
  induction vs generalizing σ with
  | nil => exact ⟨fun h s hs => by rwa [show s = σ from funext fun v => hs v (by simp)],
      fun h => h σ fun _ _ => rfl⟩
  | cons v vs ih =>
    change (QBF.all v (QBF.alls vs φ)).eval σ = true ↔ _
    rw [QBF.eval_all_eq_true_iff]
    simp only [ih]
    constructor
    · intro h s hs
      refine h (s v) s fun w hw => ?_
      by_cases hwv : w = v
      · subst hwv; simp
      · rw [Function.update_of_ne hwv]
        exact hs w (by simp [hwv, hw])
    · intro h b s hs
      refine h s fun w hw => ?_
      simp only [List.mem_cons, not_or] at hw
      rw [hs w hw.2, Function.update_of_ne hw.1]

theorem blocks_eq {a : PrenexQBF} (ha : a.WellFormed 2) : a.blocks = [blk0 a, blk1 a] := by
  obtain ⟨hl, -, -⟩ := ha
  match h : a.blocks, hl with
  | [b0, b1], _ => simp [blk0, blk1, h]

theorem sigma_iff {a : PrenexQBF} (ha : a.WellFormed 2) :
    (a.formula true).eval (fun _ => false) = true ↔
      ∃ s : ℕ → Bool, (∀ v, v ∉ blk0 a → s v = false) ∧
        ∀ t : ℕ → Bool, (∀ v, v ∉ blk1 a → t v = s v) → a.matrix.eval t = true := by
  rw [PrenexQBF.formula, blocks_eq ha]
  change (QBF.exs (blk0 a) (QBF.alls (blk1 a) a.matrix)).eval _ = true ↔ _
  rw [eval_exs_iff]
  simp only [eval_alls_iff]

/-! ### Basic facts about the constructed query -/

section Facts

variable {a : PrenexQBF}

theorem vars_eq (ha : a.WellFormed 2) : vars a = blk0 a ++ blk1 a := by
  simp [vars, blocks_eq ha]

theorem freeVars_sub (ha : a.WellFormed 2) : ∀ v ∈ a.matrix.freeVars, v ∈ vars a := by
  intro v hv
  have := ha.2.2 hv
  simpa [vars] using this

theorem mem_evars {v : ℕ} : v ∈ evars a ↔ v ∈ blk0 a ∧ v ∉ blk1 a := by
  simp [evars, List.mem_eraseDupsBy_eq]

theorem evars_nodup : (evars a).Nodup := List.nodup_eraseDupsBy_eq _

theorem evars_sub (ha : a.WellFormed 2) {v : ℕ} (hv : v ∈ evars a) : v ∈ vars a := by
  rw [vars_eq ha]; exact List.mem_append_left _ (mem_evars.1 hv).1

theorem vid_inj {L : List ℕ} {v w : ℕ} (hv : v ∈ L) (h : vid L v = vid L w) : v = w := by
  unfold vid at h
  exact (List.idxOf_inj hv).1 (by omega)

theorem vid_lt {L : List ℕ} {v : ℕ} (hv : v ∈ L) : vid L v < 2 * L.length := by
  unfold vid
  have := List.idxOf_lt_length_iff.2 hv
  omega

theorem gadRes_eq (ha : a.WellFormed 2) :
    gadRes a = ([(gad (vars a) a.matrix 0).2], (gad (vars a) a.matrix 0).1) := by
  unfold gadRes
  rw [foldl_step ha.2.1]
  simp

theorem body_eq (ha : a.WellFormed 2) :
    body a = (gad (vars a) a.matrix 0).1 ++ [(2, [(gad (vars a) a.matrix 0).2])] ++
      choiceAtoms a ++ idAtoms (bnd a) := by
  simp [body, gadRes_eq ha]

theorem supp_lt (ha : a.WellFormed 2) {u : ℕ} (hu : InSupp (vars a) a.matrix 0 u) :
    u < bnd a := by
  rcases hu with ⟨v, hv, rfl⟩ | ⟨k, -, hk, rfl⟩
  · have := vid_lt (freeVars_sub ha v hv)
    unfold bnd; omega
  · unfold bnd node; simp only [sz] at hk; omega

theorem mem_choiceAtoms {f : Atom} : f ∈ choiceAtoms a ↔
    ∃ v ∈ evars a, f = (0, [vid (vars a) v]) ∨ f = (1, [vid (vars a) v]) := by
  simp [choiceAtoms, eq_comm]

theorem mem_idAtoms {M : ℕ} {f : Atom} : f ∈ idAtoms M ↔ ∃ u < M, f = (8 + u, [u]) := by
  simp [idAtoms, eq_comm]

/-- Classification of the atoms of the query. -/
theorem mem_body (ha : a.WellFormed 2) {f : Atom} : f ∈ body a ↔
    f ∈ (gad (vars a) a.matrix 0).1 ∨ f = (2, [(gad (vars a) a.matrix 0).2]) ∨
      f ∈ choiceAtoms a ∨ f ∈ idAtoms (bnd a) := by
  rw [body_eq ha]
  simp only [List.mem_append, List.mem_singleton]
  tauto

theorem body_args_lt (ha : a.WellFormed 2) {f : Atom} (hf : f ∈ body a) :
    ∀ u ∈ f.2, u < bnd a := by
  have hs := gad_supp ha.2.1 (vars a) 0
  rcases (mem_body ha).1 hf with hf | rfl | hf | hf
  · exact fun u hu => supp_lt ha (hs.2 f hf u hu)
  · intro u hu
    simp only [List.mem_singleton] at hu
    exact hu ▸ supp_lt ha hs.1
  · obtain ⟨v, hv, rfl | rfl⟩ := mem_choiceAtoms.1 hf <;>
    · intro u hu
      simp only [List.mem_singleton] at hu
      subst hu
      have := vid_lt (evars_sub ha hv)
      unfold bnd; omega
  · obtain ⟨u, hu, rfl⟩ := mem_idAtoms.1 hf
    simpa using hu

theorem body_sym (ha : a.WellFormed 2) {f : Atom} (hf : f ∈ body a) :
    (f.1 = 0 ∧ ∃ v ∈ evars a, f = (0, [vid (vars a) v])) ∨
    (f.1 = 1 ∧ ∃ v ∈ evars a, f = (1, [vid (vars a) v])) ∨
    (f = (2, [(gad (vars a) a.matrix 0).2])) ∨
    (f ∈ (gad (vars a) a.matrix 0).1 ∧ 3 ≤ f.1 ∧ f.1 ≤ 7) ∨
    (∃ u < bnd a, f = (8 + u, [u])) := by
  rcases (mem_body ha).1 hf with hf | rfl | hf | hf
  · have := gad_atoms (vars a) a.matrix 0 f hf
    right; right; right; left
    refine ⟨hf, ?_⟩
    omega
  · right; right; left; rfl
  · obtain ⟨v, hv, rfl | rfl⟩ := mem_choiceAtoms.1 hf
    · left; exact ⟨rfl, v, hv, rfl⟩
    · right; left; exact ⟨rfl, v, hv, rfl⟩
  · right; right; right; right
    exact mem_idAtoms.1 hf

theorem idAtoms_sub (ha : a.WellFormed 2) : idAtoms (bnd a) ⊆ body a := by
  intro f hf
  rw [mem_body ha]
  tauto

end Facts

/-! ### Rigidity -/

theorem rigid_of {a : PrenexQBF} (ha : a.WellFormed 2) {J : Finset Atom}
    (hJ : J ⊆ (body a).toFinset) (hid : ∀ u < bnd a, (8 + u, [u]) ∈ J) : Rigid J [] := by
  intro h hh u hu
  obtain ⟨f, hf, huf⟩ := mem_adom.1 hu
  have hlt := body_args_lt ha (List.mem_toFinset.1 (hJ hf)) u huf
  have hI := hh.1 _ (hid u hlt)
  simp only [List.map_cons, List.map_nil] at hI
  have hb := List.mem_toFinset.1 (hJ hI)
  rcases body_sym ha hb with ⟨h1, -⟩ | ⟨h1, -⟩ | h2 | ⟨-, -, h3⟩ | ⟨u', -, h4⟩
  · omega
  · omega
  · simp only [Prod.mk.injEq] at h2; omega
  · simp only at h3; omega
  · simp only [Prod.mk.injEq, List.cons.injEq, and_true] at h4
    omega

/-! ### Membership in the examples -/

theorem mem_idFacts {M : ℕ} {f : Atom} : f ∈ idFacts M ↔ ∃ u < M, ∃ b ≤ 1, f = (8 + u, [b]) := by
  simp only [idFacts, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨u, hu, rfl | rfl⟩
    · exact ⟨u, hu, 0, by omega, rfl⟩
    · exact ⟨u, hu, 1, le_rfl, rfl⟩
  · rintro ⟨u, hu, b, hb, rfl⟩
    refine ⟨u, hu, ?_⟩
    interval_cases b <;> simp

theorem sym_ge_of_mem_idFacts {M : ℕ} {f : Atom} (hf : f ∈ idFacts M) : 8 ≤ f.1 := by
  obtain ⟨u, -, b, -, rfl⟩ := mem_idFacts.1 hf
  simp

theorem sym_le_of_mem_gateNeg {f : Atom} (hf : f ∈ gateNeg) : f.1 ≤ 7 := by
  simp only [gateNeg, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;> simp

theorem mem_negFacts_of_le {M : ℕ} {f : Atom} (hf : f ∈ gateNeg ++ idFacts M) (h7 : f.1 ≤ 7) :
    f ∈ gateNeg := by
  rcases List.mem_append.1 hf with hf | hf
  · exact hf
  · have := sym_ge_of_mem_idFacts hf; omega

theorem mem_idFacts_of_ge {M : ℕ} {f : Atom} (hf : f ∈ gateNeg ++ idFacts M) (h8 : 8 ≤ f.1) :
    f ∈ idFacts M := by
  rcases List.mem_append.1 hf with hf | hf
  · have := sym_le_of_mem_gateNeg hf; omega
  · exact hf

theorem t_mem_gateNeg {x : ℕ} : ((0 : ℕ), [x]) ∈ gateNeg ↔ x = 1 := by simp [gateNeg]
theorem f_mem_gateNeg {x : ℕ} : ((1 : ℕ), [x]) ∈ gateNeg ↔ x = 0 := by simp [gateNeg]
theorem r_mem_gateNeg {x : ℕ} : ((2 : ℕ), [x]) ∈ gateNeg ↔ x = 0 := by simp [gateNeg]
theorem t_mem_gatePos {x : ℕ} : ((0 : ℕ), [x]) ∈ gatePos ↔ x = 1 := by simp [gatePos]
theorem f_mem_gatePos {x : ℕ} : ((1 : ℕ), [x]) ∈ gatePos ↔ x = 0 := by simp [gatePos]

theorem t_mem_pos {M x : ℕ} : ((0 : ℕ), [x]) ∈ gatePos ++ idFacts M ↔ x = 1 := by
  rw [List.mem_append, t_mem_gatePos]
  constructor
  · rintro (h | h)
    · exact h
    · have := sym_ge_of_mem_idFacts h; simp at this
  · exact .inl

theorem f_mem_pos {M x : ℕ} : ((1 : ℕ), [x]) ∈ gatePos ++ idFacts M ↔ x = 0 := by
  rw [List.mem_append, f_mem_gatePos]
  constructor
  · rintro (h | h)
    · exact h
    · have := sym_ge_of_mem_idFacts h; simp at this
  · exact .inl

/-- The positive example contains every gate atom over `{0, 1}`. -/
theorem gatePos_complete {f : Atom}
    (hf : (f.1 = 3 ∧ f.2.length = 1) ∨ (f.1 = 4 ∧ f.2.length = 1) ∨
      (f.1 = 5 ∧ f.2.length = 2) ∨ (f.1 = 6 ∧ f.2.length = 3) ∨ (f.1 = 7 ∧ f.2.length = 3) ∨
      (f.1 = 2 ∧ f.2.length = 1))
    (hb : ∀ x ∈ f.2, x ≤ 1) : f ∈ gatePos := by
  obtain ⟨R, args⟩ := f
  simp only at hf hb
  rcases hf with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  all_goals
    first
    | (obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 h
       have := hb x (by simp)
       interval_cases x <;> simp [gatePos])
    | (obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 h
       have := hb x (by simp); have := hb y (by simp)
       interval_cases x <;> interval_cases y <;> simp [gatePos])
    | (obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.1 h
       have := hb x (by simp); have := hb y (by simp); have := hb z (by simp)
       interval_cases x <;> interval_cases y <;> interval_cases z <;> simp [gatePos])

/-! ### Well-formedness -/

theorem atomOver_schemaOf {M : ℕ} {f : Atom}
    (h : (f.1 < 8 ∧ f.2.length = [1, 1, 1, 1, 1, 2, 3, 3].getD f.1 0) ∨
      (∃ u < M, f.1 = 8 + u ∧ f.2.length = 1)) : AtomOver (schemaOf M) f := by
  obtain ⟨R, args⟩ := f
  simp only at h
  rcases h with ⟨hR, hl⟩ | ⟨u, hu, rfl, hl⟩
  · refine ⟨by simp [schemaOf]; omega, ?_⟩
    simp only [schemaOf]
    rw [List.getElem_append_left (by simpa using hR)]
    interval_cases R <;> simpa using hl
  · refine ⟨by simp [schemaOf]; omega, ?_⟩
    simp only [schemaOf]
    rw [List.getElem_append_right (by simp)]
    simpa using hl

theorem atomOver_ex {M : ℕ} {f : Atom} (hf : f ∈ gatePos ++ idFacts M ∨ f ∈ gateNeg ++ idFacts M) :
    AtomOver (schemaOf M) f := by
  apply atomOver_schemaOf
  rcases hf with hf | hf <;> rcases List.mem_append.1 hf with hf | hf
  · left
    simp only [gatePos, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;> simp
  · right
    obtain ⟨u, hu, b, -, rfl⟩ := mem_idFacts.1 hf
    exact ⟨u, hu, rfl, rfl⟩
  · left
    simp only [gateNeg, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;> simp
  · right
    obtain ⟨u, hu, b, -, rfl⟩ := mem_idFacts.1 hf
    exact ⟨u, hu, rfl, rfl⟩

section WF

variable {a : PrenexQBF} (ha : a.WellFormed 2)
include ha

theorem atomOver_body {f : Atom} (hf : f ∈ body a) : AtomOver (schemaOf (bnd a)) f := by
  apply atomOver_schemaOf
  rcases body_sym ha hf with ⟨-, v, -, rfl⟩ | ⟨-, v, -, rfl⟩ | rfl | ⟨hg, -, -⟩ | ⟨u, hu, rfl⟩
  · left; simp
  · left; simp
  · left; simp
  · left
    rcases gad_atoms _ _ _ f hg with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [h1, h2] <;> simp
  · right; exact ⟨u, hu, rfl, rfl⟩

theorem red_wellFormed : (red a).WellFormed := by
  refine ⟨⟨fun f hf => atomOver_body ha hf, by simp [red], List.nodup_nil⟩, ?_⟩
  intro e he
  simp only [red, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at he
  rcases he with rfl | rfl
  · exact ⟨fun f hf => atomOver_ex (.inl hf), rfl⟩
  · exact ⟨fun f hf => atomOver_ex (.inr hf), rfl⟩

theorem cqWF_of_sub {J : List Atom} (hJ : ∀ f ∈ J, f ∈ body a) :
    (CQ.mk [] J).WellFormed (red a).schema :=
  ⟨fun f hf => atomOver_body ha (hJ f hf), by simp, List.nodup_nil⟩

end WF

/-! ### From a winning choice to a repair -/

/-- The choice atoms deleted for the choice `s`. -/
def removed (a : PrenexQBF) (s : ℕ → Bool) : List Atom :=
  (evars a).map fun v => if s v then (1, [vid (vars a) v]) else (0, [vid (vars a) v])

/-- The repaired query for the choice `s`. -/
def repaired (a : PrenexQBF) (s : ℕ → Bool) : List Atom :=
  (body a).filter fun f => decide (f ∉ removed a s)

section Forward

variable {a : PrenexQBF} (ha : a.WellFormed 2) (s : ℕ → Bool)
include ha

omit ha in
theorem mem_removed {f : Atom} : f ∈ removed a s ↔
    ∃ v ∈ evars a, f = if s v then (1, [vid (vars a) v]) else (0, [vid (vars a) v]) := by
  simp only [removed, List.mem_map]
  constructor <;> rintro ⟨v, hv, h⟩ <;> exact ⟨v, hv, h.symm⟩

omit ha in
theorem mem_repaired {f : Atom} : f ∈ repaired a s ↔ f ∈ body a ∧ f ∉ removed a s := by
  simp [repaired]

theorem removed_sub : ∀ f ∈ removed a s, f ∈ body a := by
  intro f hf
  obtain ⟨v, hv, rfl⟩ := (mem_removed s).1 hf
  rw [mem_body ha]
  right; right; left
  rw [mem_choiceAtoms]
  exact ⟨v, hv, by split <;> simp⟩

theorem t_mem_repaired {v : ℕ} (hv : v ∈ evars a) :
    ((0 : ℕ), [vid (vars a) v]) ∈ repaired a s ↔ s v = true := by
  rw [mem_repaired, mem_removed]
  have hb : ((0 : ℕ), [vid (vars a) v]) ∈ body a := by
    rw [mem_body ha]; right; right; left; exact mem_choiceAtoms.2 ⟨v, hv, .inl rfl⟩
  simp only [hb, true_and, not_exists, not_and]
  constructor
  · intro h
    by_contra hs
    exact h v hv (by simp [hs])
  · intro h w hw heq
    split at heq
    · simp at heq
    · simp only [Prod.mk.injEq, List.cons.injEq, and_true, true_and] at heq
      have := vid_inj (evars_sub ha hv) heq
      subst this
      simp_all

theorem f_mem_repaired {v : ℕ} (hv : v ∈ evars a) :
    ((1 : ℕ), [vid (vars a) v]) ∈ repaired a s ↔ s v = false := by
  rw [mem_repaired, mem_removed]
  have hb : ((1 : ℕ), [vid (vars a) v]) ∈ body a := by
    rw [mem_body ha]; right; right; left; exact mem_choiceAtoms.2 ⟨v, hv, .inr rfl⟩
  simp only [hb, true_and, not_exists, not_and]
  constructor
  · intro h
    by_contra hs
    exact h v hv (by simp [Bool.not_eq_false] at hs; simp [hs])
  · intro h w hw heq
    split at heq
    · simp only [Prod.mk.injEq, List.cons.injEq, and_true, true_and] at heq
      have := vid_inj (evars_sub ha hv) heq
      subst this
      simp_all
    · simp at heq

theorem id_mem_repaired {u : ℕ} (hu : u < bnd a) : ((8 + u : ℕ), [u]) ∈ repaired a s := by
  rw [mem_repaired, mem_removed]
  refine ⟨idAtoms_sub ha (mem_idAtoms.2 ⟨u, hu, rfl⟩), ?_⟩
  rintro ⟨v, -, h⟩
  split at h <;> simp at h <;> omega

theorem repaired_rigid : Rigid (repaired a s).toFinset [] :=
  rigid_of ha (fun f hf => List.mem_toFinset.2 ((mem_repaired s).1
    (List.mem_toFinset.1 hf)).1) fun u hu => List.mem_toFinset.2 (id_mem_repaired ha s hu)

theorem body_rigid : Rigid (body a).toFinset [] :=
  rigid_of ha le_rfl fun u hu => List.mem_toFinset.2 (idAtoms_sub ha (mem_idAtoms.2 ⟨u, hu, rfl⟩))

theorem repaired_pos : HomTo (repaired a s).toFinset [] (posEx (bnd a)).facts.toFinset [] := by
  classical
  refine ⟨fun u => if ((0 : ℕ), [u]) ∈ repaired a s then 1 else 0, fun f hf => ?_, rfl⟩
  rw [List.mem_toFinset] at hf ⊢
  have hfb := ((mem_repaired s).1 hf).1
  have hle : ∀ x ∈ f.2.map (fun u => if ((0 : ℕ), [u]) ∈ repaired a s then 1 else 0), x ≤ 1 := by
    intro x hx
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hx
    split <;> omega
  simp only [posEx]
  rcases body_sym ha hfb with ⟨-, v, hv, rfl⟩ | ⟨-, v, hv, rfl⟩ | rfl | ⟨hg, -, -⟩ |
    ⟨u, hu, rfl⟩
  · simp only [List.map_cons, List.map_nil, t_mem_pos]
    rw [if_pos hf]
  · simp only [List.map_cons, List.map_nil, f_mem_pos]
    rw [if_neg]
    rw [t_mem_repaired ha s hv]
    have := (f_mem_repaired ha s hv).1 hf
    simp [this]
  · refine List.mem_append_left _ (gatePos_complete (by simp) hle)
  · refine List.mem_append_left _ (gatePos_complete ?_ hle)
    have := gad_atoms _ _ _ f hg
    simp only [List.length_map]
    tauto
  · refine List.mem_append_right _ (mem_idFacts.2 ⟨u, hu, _, ?_, rfl⟩)
    exact hle _ (by simp)

theorem repaired_neg
    (hs : ∀ t : ℕ → Bool, (∀ v, v ∉ blk1 a → t v = s v) → a.matrix.eval t = true)
    (hs0 : ∀ v, v ∉ blk0 a → s v = false) :
    ¬ HomTo (repaired a s).toFinset [] (negEx (bnd a)).facts.toFinset [] := by
  rintro ⟨h, hh, -⟩
  have hmap : ∀ f ∈ repaired a s, (f.1, f.2.map h) ∈ gateNeg ++ idFacts (bnd a) := fun f hf =>
    List.mem_toFinset.1 (hh f (List.mem_toFinset.2 hf))
  have hgad : ∀ f ∈ (gad (vars a) a.matrix 0).1, f ∈ repaired a s := by
    intro f hf
    rw [mem_repaired s, mem_removed]
    refine ⟨(mem_body ha).2 (.inl hf), ?_⟩
    rintro ⟨v, -, rfl⟩
    have := gad_atoms _ _ _ _ hf
    split at this <;> simp at this
  have hvars : ∀ v ∈ a.matrix.freeVars, h (vid (vars a) v) ≤ 1 := by
    intro v hv
    have hlt := vid_lt (freeVars_sub ha v hv)
    have := mem_idFacts_of_ge (hmap _ (id_mem_repaired ha s (u := vid (vars a) v) (by unfold bnd; omega))) (by simp)
    obtain ⟨u, -, b, hb, he⟩ := mem_idFacts.1 this
    simp only [List.map_cons, List.map_nil, Prod.mk.injEq, List.cons.injEq, and_true] at he
    omega
  have heval := gad_eval_of_hom ha.2.1 (vars a) 0 h
    (fun f hf => mem_negFacts_of_le (hmap f (hgad f hf))
      (by have := gad_atoms _ _ _ f hf; simp only; omega)) hvars
  have hroot : ((2 : ℕ), [(gad (vars a) a.matrix 0).2]) ∈ repaired a s := by
    rw [mem_repaired s, mem_removed]
    refine ⟨(mem_body ha).2 (.inr (.inl rfl)), ?_⟩
    rintro ⟨v, -, h⟩
    split at h <;> simp at h
  have h0 := r_mem_gateNeg.1 (mem_negFacts_of_le (hmap _ hroot) (by simp))
  rw [h0] at heval
  let t : ℕ → Bool := fun v => if v ∈ vars a then decide (h (vid (vars a) v) = 1) else false
  have ht : a.matrix.eval t = a.matrix.eval fun v => decide (h (vid (vars a) v) = 1) :=
    QBF.eval_congr fun v hv => by simp [t, freeVars_sub ha v hv]
  have hagree : ∀ v, v ∉ blk1 a → t v = s v := by
    intro v hv
    by_cases hvv : v ∈ vars a
    · have hv0 : v ∈ blk0 a := by
        rw [vars_eq ha, List.mem_append] at hvv
        tauto
      have hve : v ∈ evars a := mem_evars.2 ⟨hv0, hv⟩
      simp only [t, hvv, if_true]
      cases hsv : s v
      · have := (f_mem_repaired ha s hve).2 hsv
        have := f_mem_gateNeg.1 (mem_negFacts_of_le (hmap _ this) (by simp))
        simp [this]
      · have := (t_mem_repaired ha s hve).2 hsv
        have := t_mem_gateNeg.1 (mem_negFacts_of_le (hmap _ this) (by simp))
        simp [this]
    · have hv0 : v ∉ blk0 a := fun h => hvv (by rw [vars_eq ha]; exact List.mem_append_left _ h)
      simp [t, hvv, hs0 v hv0]
  have := hs t hagree
  rw [ht] at this
  rw [this] at heval
  exact absurd heval (by simp)

theorem removed_nodup : (removed a s).Nodup := by
  refine List.Nodup.map_on ?_ evars_nodup
  intro v hv w hw heq
  have h2 := congrArg (fun f : Atom => f.2) heq
  have h2' : vid (vars a) v = vid (vars a) w := by
    split at h2 <;> split at h2 <;> simpa using h2
  exact vid_inj (evars_sub ha hv) h2'

theorem card_symmDiff_repaired :
    (symmDiff (body a).toFinset (mapFacts (⇑(1 : Equiv.Perm ℕ)) (repaired a s).toFinset)).card =
      (evars a).length := by
  classical
  rw [Equiv.Perm.coe_one, mapFacts_id]
  have : symmDiff (body a).toFinset (repaired a s).toFinset = (removed a s).toFinset := by
    ext f
    simp only [Finset.mem_symmDiff, List.mem_toFinset, mem_repaired s]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, -⟩, h2⟩)
      · by_contra h; exact h2 ⟨h1, h⟩
      · exact absurd h1 h2
    · intro h
      exact .inl ⟨removed_sub ha s f h, fun h' => h'.2 h⟩
  rw [this, List.toFinset_card_of_nodup (removed_nodup ha s)]
  simp [removed]

theorem isYes_of_choice
    (hs : ∀ t : ℕ → Bool, (∀ v, v ∉ blk1 a → t v = s v) → a.matrix.eval t = true)
    (hs0 : ∀ v, v ∉ blk0 a → s v = false) : IsYes (red a) := by
  refine ⟨red_wellFormed ha, ⟨[], repaired a s⟩,
    cqWF_of_sub ha fun f hf => ((mem_repaired s).1 hf).1, rfl, ?_, ?_, ?_⟩
  · intro f hf
    exact .inl ⟨f, ((mem_repaired s).1 hf).1, rfl⟩
  · constructor
    · intro e he
      simp only [red, List.mem_singleton] at he
      subst he
      exact repaired_pos ha s
    · intro e he
      simp only [red, List.mem_singleton] at he
      subst he
      exact repaired_neg ha s hs hs0
  · refine Nat.sInf_le ⟨(body a).toFinset, (repaired a s).toFinset, 1,
      (body_rigid ha).isCoreOf_self, (repaired_rigid ha s).isCoreOf_self, rfl, ?_⟩
    exact card_symmDiff_repaired ha s

end Forward

/-! ### From a repair to a winning choice -/

theorem hval_le_one (base : ℕ → ℕ) (hb : ∀ u, base u ≤ 1) (t : ℕ → Bool) (φ : QBF ℕ) (j u : ℕ) :
    hval base t φ j u ≤ 1 := by
  induction φ generalizing j with
  | var v => exact hb u
  | top | bot => simp only [hval]; split_ifs <;> simp [hb]
  | not φ ih => simp only [hval]; split_ifs <;> simp [ih, Bool.toNat_le]
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ =>
    simp only [hval]; split_ifs <;> simp [ihφ, ihψ, Bool.toNat_le]
  | ex v φ => exact hb u
  | all v φ => exact hb u

/-- The base map reading formula variables from `t`. -/
def baseOf (L : List ℕ) (t : ℕ → Bool) (u : ℕ) : ℕ := (t (L.getD (u / 2) 0)).toNat

theorem baseOf_vid {L : List ℕ} {t : ℕ → Bool} {v : ℕ} (hv : v ∈ L) :
    baseOf L t (vid L v) = (t v).toNat := by
  have hlt := List.idxOf_lt_length_iff.2 hv
  simp only [baseOf, vid]
  rw [show 2 * L.idxOf v / 2 = L.idxOf v by omega, List.getD_eq_getElem _ _ hlt,
    List.getElem_idxOf]

section Backward

variable {a : PrenexQBF} (ha : a.WellFormed 2)
include ha

theorem choice_of_isYes (hy : IsYes (red a)) :
    ∃ s : ℕ → Bool, (∀ v, v ∉ blk0 a → s v = false) ∧
      ∀ t : ℕ → Bool, (∀ v, v ∉ blk1 a → t v = s v) → a.matrix.eval t = true := by
  classical
  obtain ⟨-, q', -, hlen, -, ⟨hpos, hneg⟩, hd⟩ := hy
  have hans : q'.answer = [] := List.length_eq_zero_iff.1 (by simpa [red] using hlen)
  obtain ⟨C2₀, hC2₀⟩ := exists_isCoreOf q'.canon q'.answer
  have hne : {n | ∃ (C₁ C₂ : Finset Atom) (ρ : Equiv.Perm ℕ),
      IsCoreOf C₁ (red a).query.canon (red a).query.answer ∧ IsCoreOf C₂ q'.canon q'.answer ∧
      q'.answer.map ρ = (red a).query.answer ∧
      (symmDiff C₁ (mapFacts ρ C₂)).card = n}.Nonempty :=
    ⟨_, (body a).toFinset, C2₀, 1, (body_rigid ha).isCoreOf_self, hC2₀, by simp [hans, red], rfl⟩
  obtain ⟨C1, C2, ρ, hC1, hC2, -, hcard⟩ := Nat.sInf_mem hne
  have hle : (symmDiff C1 (mapFacts ρ C2)).card ≤ (evars a).length := by
    rw [hcard]; exact hd
  have hC1 : C1 = (body a).toFinset := (body_rigid ha).eq_of_isCoreOf hC1
  subst hC1
  rw [hans] at hC2
  set K := mapFacts ρ C2 with hK
  have hKpos : HomTo K [] (posEx (bnd a)).facts.toFinset [] := by
    have h1 : HomTo q'.canon [] (posEx (bnd a)).facts.toFinset [] := by
      have := hpos (posEx (bnd a)) (by simp [red])
      rwa [hans] at this
    have h2 := h1.mono_left hC2.1
    have := (homTo_mapFacts_left_iff ρ (a := [])).2 h2
    simpa using this
  have hKneg : ¬ HomTo K [] (negEx (bnd a)).facts.toFinset [] := by
    intro h
    have h' : HomTo C2 [] (negEx (bnd a)).facts.toFinset [] :=
      (homTo_mapFacts_left_iff ρ (a := [])).1 (by simpa using h)
    have := hneg (negEx (bnd a)) (by simp [red])
    rw [hans] at this
    exact this (hC2.2.2.1.trans h')
  -- at most one choice atom per existential variable
  have hboth : ∀ v ∈ evars a, ¬ (((0 : ℕ), [vid (vars a) v]) ∈ K ∧
      ((1 : ℕ), [vid (vars a) v]) ∈ K) := by
    rintro v - ⟨h0, h1⟩
    obtain ⟨h, hh, -⟩ := hKpos
    have e0 := t_mem_pos.1 (List.mem_toFinset.1 (hh _ h0))
    have e1 := f_mem_pos.1 (List.mem_toFinset.1 (hh _ h1))
    omega
  -- counting: no atom was added
  have hsub : K ⊆ (body a).toFinset := by
    let pick : ℕ → Atom := fun v =>
      if ((0 : ℕ), [vid (vars a) v]) ∈ K then (1, [vid (vars a) v]) else (0, [vid (vars a) v])
    have himg : (evars a).toFinset.image pick ⊆ (body a).toFinset \ K := by
      intro f hf
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hf
      rw [List.mem_toFinset] at hv
      rw [Finset.mem_sdiff, List.mem_toFinset, mem_body ha]
      simp only [pick]
      split_ifs with h0
      · exact ⟨.inr (.inr (.inl (mem_choiceAtoms.2 ⟨v, hv, .inr rfl⟩))),
          fun h1 => hboth v hv ⟨h0, h1⟩⟩
      · exact ⟨.inr (.inr (.inl (mem_choiceAtoms.2 ⟨v, hv, .inl rfl⟩))), h0⟩
    have hinj : Set.InjOn pick (evars a).toFinset := by
      intro v hv w hw heq
      have h2 := congrArg (fun f : Atom => f.2) heq
      have h2' : vid (vars a) v = vid (vars a) w := by
        simp only [pick] at h2
        split_ifs at h2 <;> simpa using h2
      exact vid_inj (evars_sub ha (List.mem_toFinset.1 hv)) h2'
    have hc1 : (evars a).length ≤ ((body a).toFinset \ K).card := by
      rw [← List.toFinset_card_of_nodup evars_nodup, ← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card himg
    have hsd : (symmDiff (body a).toFinset K).card =
        ((body a).toFinset \ K).card + (K \ (body a).toFinset).card := by
      rw [Finset.symmDiff_def]
      exact Finset.card_union_of_disjoint disjoint_sdiff_sdiff
    have hc2 : (K \ (body a).toFinset).card = 0 := by omega
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hc2
    exact hc2
  -- the choice
  refine ⟨fun v => decide (v ∈ evars a ∧ ((0 : ℕ), [vid (vars a) v]) ∈ K), fun v hv => ?_, ?_⟩
  · simp only [decide_eq_false_iff_not, not_and]
    intro hv'
    exact absurd (mem_evars.1 hv').1 hv
  intro t ht
  by_contra hfalse
  rw [Bool.not_eq_true] at hfalse
  apply hKneg
  let base := baseOf (vars a) t
  have hbase : ∀ v ∈ a.matrix.freeVars, base (vid (vars a) v) = (t v).toNat :=
    fun v hv => baseOf_vid (freeVars_sub ha v hv)
  obtain ⟨hgate, hroot⟩ := gad_hom_of_eval ha.2.1 (vars a) 0 base t hbase
  set H := hval base t a.matrix 0 with hH
  have hHvid : ∀ v ∈ vars a, H (vid (vars a) v) = (t v).toNat := by
    intro v hv
    rw [hH, hval_outside]
    · exact baseOf_vid hv
    · rintro ⟨k, -, -, hk⟩; exact vid_ne_node _ _ _ hk
  refine ⟨H, fun f hf => ?_, rfl⟩
  have hfb := List.mem_toFinset.1 (hsub hf)
  rw [List.mem_toFinset]
  simp only [negEx]
  rcases body_sym ha hfb with ⟨-, v, hv, rfl⟩ | ⟨-, v, hv, rfl⟩ | rfl | ⟨hg, -, -⟩ |
    ⟨u, hu, rfl⟩
  · refine List.mem_append_left _ ?_
    simp only [List.map_cons, List.map_nil, t_mem_gateNeg]
    rw [hHvid v (evars_sub ha hv), ht v (mem_evars.1 hv).2]
    simp [hv, hf]
  · refine List.mem_append_left _ ?_
    simp only [List.map_cons, List.map_nil, f_mem_gateNeg]
    rw [hHvid v (evars_sub ha hv), ht v (mem_evars.1 hv).2]
    have : ((0 : ℕ), [vid (vars a) v]) ∉ K := fun h0 => hboth v hv ⟨h0, hf⟩
    simp [this]
  · refine List.mem_append_left _ ?_
    simp only [List.map_cons, List.map_nil, r_mem_gateNeg]
    rw [hroot, hfalse]
    rfl
  · exact List.mem_append_left _ (hgate f hg)
  · refine List.mem_append_right _ (mem_idFacts.2 ⟨u, hu, H u, ?_, by simp⟩)
    exact hval_le_one base (fun u => Bool.toNat_le _) t _ _ _

end Backward

theorem red_correct {a : PrenexQBF} (ha : a.WellFormed 2) :
    (a.formula true).eval (fun _ => false) = true ↔ IsYes (red a) := by
  rw [sigma_iff ha]
  constructor
  · rintro ⟨s, hs0, hs⟩
    exact isYes_of_choice ha s hs hs0
  · exact choice_of_isYes ha

theorem sigmaSAT_iff (a : PrenexQBF) :
    a ∈ PrenexQBF.SigmaSAT 2 ↔ decide (a.WellFormed 2) = true ∧ IsYes (red a) := by
  simp only [PrenexQBF.SigmaSAT, Set.mem_setOf_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨ha, (red_correct ha).1 h⟩
  · rintro ⟨ha, h⟩
    exact ⟨ha, (red_correct ha).2 h⟩

end Hard
