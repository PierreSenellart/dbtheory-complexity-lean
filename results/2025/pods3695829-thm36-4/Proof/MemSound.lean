import Proof.MemRead
import Proof.HardComb

/-!
# From a certificate to an unambiguous proof tree

The reached facts with their chosen rule instances form an acyclic graph (the guessed strict
order), which unfolds into a proof tree. Two subtrees with the same label are equal, so the
tree is unambiguous, and its leaf counts are the guessed counts.
-/

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

namespace ProofDC.Mem

variable {q : Param} {A : Type} [(L q).Structure A] [Fintype A] [DecidableEq A]
  {ρ : (blk q).Assignment A}

variable (q A) in
/-- An intensional fact, as a predicate and a tuple of elements. -/
abbrev Node := Σ P : II q, (Fin (ar q P.1) → A)

variable (ρ) in
/-- The guessed strict order on intensional facts. -/
def ltN (u v : Node q A) : Prop := GBefore ρ u.1 v.1 u.2 v.2

theorem wf_ltN (hc : Cert ρ) : WellFounded (ltN ρ) := by
  have : IsTrans _ (ltN ρ) := ⟨fun u v w h1 h2 => hc.trans _ _ _ _ _ _ h1 h2⟩
  have : Std.Irrefl (ltN ρ) := ⟨fun u => hc.irrefl _ _⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

/-- The rule instance chosen at a reached fact. -/
theorem pick_spec (hc : Cert ρ) (u : Node q A) (h : GReach ρ u.1 u.2) :
    ∃ r : RI q, (rl q r).head.pred = u.1.1 ∧
      ∃ z, GChoice ρ r z ∧ gr q r z (rl q r).head (ar q u.1.1) = u.2 :=
  hc.reach u.1 u.2 h

/-- The chosen rule. -/
noncomputable def pr (hc : Cert ρ) (u : Node q A) (h : GReach ρ u.1 u.2) : RI q :=
  (pick_spec hc u h).choose

/-- The chosen values of the variables. -/
noncomputable def pz (hc : Cert ρ) (u : Node q A) (h : GReach ρ u.1 u.2) :
    Fin (nv q (pr hc u h)) → A :=
  (pick_spec hc u h).choose_spec.2.choose

theorem pr_head (hc : Cert ρ) (u : Node q A) (h : GReach ρ u.1 u.2) :
    (rl q (pr hc u h)).head.pred = u.1.1 := (pick_spec hc u h).choose_spec.1

theorem pz_choice (hc : Cert ρ) (u : Node q A) (h : GReach ρ u.1 u.2) :
    GChoice ρ (pr hc u h) (pz hc u h) := (pick_spec hc u h).choose_spec.2.choose_spec.1

theorem pz_head (hc : Cert ρ) (u : Node q A) (h : GReach ρ u.1 u.2) :
    gr q (pr hc u h) (pz hc u h) (rl q (pr hc u h)).head (ar q u.1.1) = u.2 :=
  (pick_spec hc u h).choose_spec.2.choose_spec.2

/-- The child fact of a body atom with an intensional predicate. -/
def childN (r : RI q) (z : Fin (nv q r) → A) (j : Fin (bl q r))
    (hj : (atomAt q r j).pred ∈ idbF q.query.program) : Node q A :=
  ⟨⟨_, hj⟩, gr q r z (atomAt q r j) _⟩

theorem lt_child (hc : Cert ρ) (u : Node q A) (h : GReach ρ u.1 u.2) (j : Fin (bl q (pr hc u h)))
    (hj : (atomAt q (pr hc u h) j).pred ∈ idbF q.query.program) :
    ltN ρ (childN (pr hc u h) (pz hc u h) j hj) u := by
  have := hc.chBefore _ _ (pz_choice hc u h) j ⟨_, hj⟩ u.1 rfl (pr_head hc u h).symm
  unfold ltN childN
  rw [pz_head hc u h] at this
  exact this

theorem reach_child (hc : Cert ρ) (u : Node q A) (h : GReach ρ u.1 u.2)
    (j : Fin (bl q (pr hc u h))) (hj : (atomAt q (pr hc u h) j).pred ∈ idbF q.query.program) :
    GReach ρ (childN (pr hc u h) (pz hc u h) j hj).1 (childN (pr hc u h) (pz hc u h) j hj).2 :=
  hc.chReach _ _ (pz_choice hc u h) j ⟨_, hj⟩ rfl

variable (ν : A → ℕ)

/-- The leaf of a body atom with an extensional predicate. -/
def leafN (r : RI q) (z : Fin (nv q r) → A) (j : Fin (bl q r)) : PTree :=
  .node (factR ν (atomAt q r j).pred (gr q r z (atomAt q r j) (ar q (atomAt q r j).pred))) []

open Classical in
/-- One step of the unfolding. -/
noncomputable def unfoldF (hc : Cert ρ) (u : Node q A) (rec : ∀ v, ltN ρ v u → PTree) :
    PTree :=
  if h : GReach ρ u.1 u.2 then
    .node (factR ν u.1.1 u.2) (List.ofFn fun j : Fin (bl q (pr hc u h)) =>
      if hj : (atomAt q (pr hc u h) j).pred ∈ idbF q.query.program then
        rec (childN (pr hc u h) (pz hc u h) j hj) (lt_child hc u h j hj)
      else leafN ν (pr hc u h) (pz hc u h) j)
  else .node (factR ν u.1.1 u.2) []

/-- The unfolding of the certificate into a tree. -/
noncomputable def unfold (hc : Cert ρ) (u : Node q A) : PTree :=
  (wf_ltN hc).fix (unfoldF ν hc) u

theorem unfold_eq (hc : Cert ρ) (u : Node q A) :
    unfold ν hc u = unfoldF ν hc u (fun v _ => unfold ν hc v) :=
  (wf_ltN hc).fix_eq _ u

open Classical in
theorem unfold_reach (hc : Cert ρ) (u : Node q A) (h : GReach ρ u.1 u.2) :
    unfold ν hc u = .node (factR ν u.1.1 u.2) (List.ofFn fun j : Fin (bl q (pr hc u h)) =>
      if hj : (atomAt q (pr hc u h) j).pred ∈ idbF q.query.program then
        unfold ν hc (childN (pr hc u h) (pz hc u h) j hj)
      else leafN ν (pr hc u h) (pz hc u h) j) := by
  rw [unfold_eq, unfoldF, dif_pos h]

theorem label_unfold (hc : Cert ρ) (u : Node q A) :
    (unfold ν hc u).label = factR ν u.1.1 u.2 := by
  rw [unfold_eq, unfoldF]
  split_ifs <;> rfl

variable (q) in
/-- A leaf labelled by a fact of the database. -/
def IsLeafD (S : PTree) : Prop :=
  ∃ (E : EI q) (y : Fin (ar q E.1) → A), (∀ i, ¬ Pos q (y i)) ∧ FactS E y ∧
    S = .node (factR ν E.1 y) []

theorem atom_edb_of_not_idb (r : RI q) (j : Fin (bl q r))
    (hj : (atomAt q r j).pred ∉ idbF q.query.program) :
    (atomAt q r j).pred ∈ edbF q.query.program := by
  simp only [edbF, Finset.mem_sdiff, schF, List.mem_toFinset, List.mem_map]
  exact ⟨⟨_, mem_atoms_body q r j, rfl⟩, hj⟩

theorem leafN_isLeafD (hc : Cert ρ) (r : RI q) (z : Fin (nv q r) → A) (hz : GChoice ρ r z)
    (j : Fin (bl q r)) (hj : (atomAt q r j).pred ∉ idbF q.query.program) :
    IsLeafD q ν (leafN ν r z j) := by
  refine ⟨⟨_, atom_edb_of_not_idb r j hj⟩, gr q r z (atomAt q r j) _, fun i => ?_,
    hc.chFact r z hz j _ rfl, rfl⟩
  exact (hc.chDom r z hz j i).not_pos

theorem subtree_unfold (hc : Cert ρ) : ∀ u : Node q A, GReach ρ u.1 u.2 →
    ∀ S, PTree.IsSubtree (unfold ν hc u) S →
      (∃ v : Node q A, GReach ρ v.1 v.2 ∧ S = unfold ν hc v) ∨ IsLeafD q ν S := by
  intro u
  induction u using (wf_ltN hc).induction with
  | _ u ih =>
  intro hu S hS
  rw [unfold_reach ν hc u hu] at hS
  rcases ProofDC.Hard.isSubtree_node_cases hS with rfl | ⟨c, hcm, hS'⟩
  · exact Or.inl ⟨u, hu, (unfold_reach ν hc u hu).symm⟩
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hcm
    by_cases hj : (atomAt q (pr hc u hu) j).pred ∈ idbF q.query.program
    · rw [dif_pos hj] at hS'
      exact ih _ (lt_child hc u hu j hj) (reach_child hc u hu j hj) S hS'
    · rw [dif_neg hj] at hS'
      have : S = leafN ν (pr hc u hu) (pz hc u hu) j :=
        ProofDC.Hard.isSubtree_leafT (α := _) hS'
      subst this
      exact Or.inr (leafN_isLeafD ν hc _ _ (pz_choice hc u hu) j hj)

/-! ## The local conditions -/

theorem dom_head (hc : Cert ρ) (r : RI q) (z : Fin (nv q r) → A) (hz : GChoice ρ r z)
    (i : Fin (ar q (rl q r).head.pred)) : Dom q (gr q r z (rl q r).head _ i) := by
  have hi : (i : ℕ) < (rl q r).head.args.length := by
    have := ar_head q r
    omega
  have hx : (rl q r).head.args[(i : ℕ)] ∈ (rl q r).head.args := List.getElem_mem hi
  obtain ⟨b, hb, hxb⟩ := (q.wf.1.2 (rl q r) (List.get_mem _ _)).2 _ hx
  obtain ⟨j, rfl⟩ := List.get_of_mem hb
  obtain ⟨i', hi', he⟩ := List.getElem_of_mem hxb
  have hlen := ar_body q r j
  have hd := hc.chDom r z hz j ⟨i', by rw [hlen]; exact hi'⟩
  unfold gr at hd ⊢
  simp only [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hi] at hd ⊢
  convert hd using 3
  show _ = ((rl q r).body.get j).args.getD i' 0
  rw [List.getD_eq_getElem _ _ hi']
  exact he.symm

theorem leafD_ok {S : PTree} (h : IsLeafD q ν S) :
    PTree.LocalOK q.query.program (dbR (rbOf q A) ν) S := by
  obtain ⟨E, y, hy, hf, rfl⟩ := h
  have hmem : factR ν E.1 y ∈ dbR (rbOf q A) ν := (mem_D ν).mpr ⟨E, y, hy, hf, rfl⟩
  refine ⟨⟨⟨?_, by simp [factR, PTree.label]⟩, fun c hc => ⟨_, hmem, hc⟩⟩,
    fun _ => hmem, fun h => absurd rfl h⟩
  have := E.2
  simp only [edbF, Finset.mem_sdiff, schF, List.mem_toFinset, List.mem_map] at this
  obtain ⟨⟨a, ha, he⟩, -⟩ := this
  exact ⟨a, ha, he⟩

theorem label_child (hc : Cert ρ) (u : Node q A) (hu : GReach ρ u.1 u.2)
    (j : Fin (bl q (pr hc u hu))) :
    (if hj : (atomAt q (pr hc u hu) j).pred ∈ idbF q.query.program then
        unfold ν hc (childN (pr hc u hu) (pz hc u hu) j hj)
      else leafN ν (pr hc u hu) (pz hc u hu) j).label =
      (atomAt q (pr hc u hu) j).ground (fun v => ν (pz hc u hu (toV q (pr hc u hu) v))) := by
  rw [← factR_gr q ν _ _ (atomAt_mem q _ j)]
  split_ifs with hj
  · rw [label_unfold]
    rfl
  · rfl

theorem unfold_ok (hc : Cert ρ) (u : Node q A) (hu : GReach ρ u.1 u.2) :
    PTree.LocalOK q.query.program (dbR (rbOf q A) ν) (unfold ν hc u) := by
  have hne : (List.ofFn fun j : Fin (bl q (pr hc u hu)) =>
      if hj : (atomAt q (pr hc u hu) j).pred ∈ idbF q.query.program then
        unfold ν hc (childN (pr hc u hu) (pz hc u hu) j hj)
      else leafN ν (pr hc u hu) (pz hc u hu) j) ≠ [] := by
    rw [Ne, List.ofFn_eq_nil_iff]
    exact (bl_pos q _).ne'
  have hhead : factR ν u.1.1 u.2 = (rl q (pr hc u hu)).head.ground
      (fun v => ν (pz hc u hu (toV q (pr hc u hu) v))) := by
    rw [← factR_gr q ν _ _ (head_mem q _)]
    conv_lhs => rw [← pz_head hc u hu]
    rw [pr_head hc u hu]
  rw [unfold_reach ν hc u hu]
  refine ⟨⟨⟨sch_of_idbF q u.1.2, by simp [factR, PTree.label]⟩, ?_⟩,
    fun h => absurd h hne, fun _ => ?_⟩
  · intro c hcm
    simp only [PTree.label, factR, List.mem_ofFn] at hcm
    obtain ⟨i, rfl⟩ := hcm
    refine (mem_dom ν).mpr ⟨u.2 i, ?_, rfl⟩
    have := dom_head hc _ _ (pz_choice hc u hu) (Fin.cast (by rw [pr_head hc u hu]) i)
    convert this using 1
    rw [← pz_head hc u hu]
    unfold gr
    rfl
  · refine ⟨rl q (pr hc u hu), List.get_mem _ _, fun v => ν (pz hc u hu (toV q (pr hc u hu) v)),
      hhead, List.Perm.of_eq ?_⟩
    change (List.ofFn _).map PTree.label = _
    rw [List.map_ofFn]
    simp only [Function.comp_def, label_child ν hc u hu]
    apply List.ext_getElem
    · simp [bl]
    · intro i h1 h2
      simp [atomAt]
      rfl

theorem allOK_unfold (hc : Cert ρ) (u : Node q A) (hu : GReach ρ u.1 u.2) :
    ∀ S, PTree.IsSubtree (unfold ν hc u) S → PTree.LocalOK q.query.program (dbR (rbOf q A) ν) S := by
  intro S hS
  rcases subtree_unfold ν hc u hu S hS with ⟨v, hv, rfl⟩ | h
  · exact unfold_ok ν hc v hv
  · exact leafD_ok ν h

theorem leafCount_node_cons_ofFn {a : Fact} {n : ℕ} (f : Fin n → PTree) (hn : 0 < n)
    (α : Fact) : (PTree.node a (List.ofFn f)).leafCount α = ∑ j, (f j).leafCount α := by
  rw [ProofDC.Hard.leafCount_node_cons _ _ (by rw [Ne, List.ofFn_eq_nil_iff]; omega),
    List.map_ofFn, List.sum_ofFn]
  rfl

/-! ## Unambiguity -/

theorem node_eq_of_factR {ν : A → ℕ} (hν : Function.Injective ν) {v v' : Node q A}
    (h : factR ν v.1.1 v.2 = factR ν v'.1.1 v'.2) : v = v' := by
  obtain ⟨⟨P, hP⟩, x⟩ := v
  obtain ⟨⟨P', hP'⟩, x'⟩ := v'
  have hpred : P = P' := congrArg Fact.pred h
  subst hpred
  obtain ⟨-, rfl⟩ := factR_inj hν h
  rfl

theorem un_unfold (hν : Function.Injective ν) (hc : Cert ρ) (u : Node q A)
    (hu : GReach ρ u.1 u.2) : ∀ S1 S2, PTree.IsSubtree (unfold ν hc u) S1 →
      PTree.IsSubtree (unfold ν hc u) S2 → S1.label = S2.label → PTree.Iso S1 S2 := by
  intro S1 S2 h1 h2 hl
  suffices S1 = S2 by
    subst this
    exact ProofDC.PTree.iso_refl _
  have hcross : ∀ (v : Node q A) (E : EI q) (y : Fin (ar q E.1) → A),
      factR ν v.1.1 v.2 ≠ factR ν E.1 y := by
    intro v E y h
    have := congrArg Fact.pred h
    simp only [factR] at this
    exact not_edb_of_idb q v.1.2 (this ▸ E.2)
  rcases subtree_unfold ν hc u hu S1 h1 with ⟨v, -, rfl⟩ | ⟨E, y, -, -, rfl⟩ <;>
    rcases subtree_unfold ν hc u hu S2 h2 with ⟨v', -, rfl⟩ | ⟨E', y', -, -, rfl⟩
  · rw [label_unfold, label_unfold] at hl
    rw [node_eq_of_factR hν hl]
  · rw [label_unfold] at hl
    exact absurd hl (hcross _ _ _)
  · rw [label_unfold] at hl
    exact absurd hl.symm (hcross _ _ _)
  · change factR ν E.1 y = factR ν E'.1 y' at hl
    rw [hl]

/-! ## Leaf counts -/

theorem num_chain [Nonempty A] (hc : Cert ρ) (r : RI q) (z : Fin (nv q r) → A)
    (hz : GChoice ρ r z) (E : EI q) (y : Fin (ar q E.1) → A) :
    ∀ k (hk : k < bl q r), num (GOrd ρ) (GPS ρ r ⟨k, hk⟩ E z y) =
      ∑ i ∈ Finset.range (k + 1),
        (if h : i < bl q r then num (GOrd ρ) (TermB ρ r z E y ⟨i, h⟩) else 0)
  | 0, hk => by
    rw [num_congr (hc.psBase r z hz E y ⟨0, hk⟩ rfl), Finset.sum_range_one, dif_pos hk]
  | k + 1, hk => by
    rw [num_ripple hc.lin (hc.psStep r z hz E y ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl),
      num_chain hc r z hz E y k (by omega), Finset.sum_range_succ (n := k + 1), dif_pos hk]

theorem leafCount_unfold [Nonempty A] (hν : Function.Injective ν) (hc : Cert ρ) :
    ∀ u : Node q A, GReach ρ u.1 u.2 → ∀ (E : EI q) (y : Fin (ar q E.1) → A),
      (unfold ν hc u).leafCount (factR ν E.1 y) = num (GOrd ρ) (GCnt ρ u.1 E u.2 y) := by
  classical
  intro u
  induction u using (wf_ltN hc).induction with
  | _ u ih =>
  intro hu E y
  set r := pr hc u hu
  set z := pz hc u hu
  have hz : GChoice ρ r z := pz_choice hc u hu
  have hne : (List.ofFn fun j : Fin (bl q r) =>
      if hj : (atomAt q r j).pred ∈ idbF q.query.program then
        unfold ν hc (childN r z j hj)
      else leafN ν r z j) ≠ [] := by
    rw [Ne, List.ofFn_eq_nil_iff]
    exact (bl_pos q _).ne'
  have hterm : ∀ j : Fin (bl q r),
      (if hj : (atomAt q r j).pred ∈ idbF q.query.program then
        unfold ν hc (childN r z j hj) else leafN ν r z j).leafCount (factR ν E.1 y) =
      num (GOrd ρ) (TermB ρ r z E y j) := by
    intro j
    by_cases hj : (atomAt q r j).pred ∈ idbF q.query.program
    · rw [dif_pos hj, ih _ (lt_child hc u hu j hj) (reach_child hc u hu j hj)]
      refine num_congr fun w => ?_
      unfold TermB
      constructor
      · intro h
        exact Or.inl ⟨⟨_, hj⟩, rfl, h⟩
      · rintro (⟨P, hP, h⟩ | ⟨hE, -, -⟩)
        · obtain rfl : P = ⟨_, hj⟩ := Subtype.ext hP.symm
          exact h
        · exact absurd (hE ▸ E.2) (not_edb_of_idb q hj)
    · rw [dif_neg hj, leafN, ProofDC.Hard.leafCount_leaf]
      rw [num_congr (s' := fun w => ((atomAt q r j).pred = E.1 ∧
          gr q r z (atomAt q r j) (ar q E.1) = y) ∧ minW (GOrd ρ) w) (fun w => by
        unfold TermB
        constructor
        · rintro (⟨P, hP, -⟩ | ⟨h1, h2, h3⟩)
          · exact absurd (hP ▸ P.2) hj
          · exact ⟨⟨h1, h2⟩, h3⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact Or.inr ⟨h1, h2, h3⟩), num_min_single hc.lin]
      obtain ⟨e, he⟩ := E
      have hiff : factR ν (atomAt q r j).pred (gr q r z (atomAt q r j)
          (ar q (atomAt q r j).pred)) = factR ν e y ↔
          ((atomAt q r j).pred = e ∧ gr q r z (atomAt q r j) (ar q e) = y) := by
        constructor
        · intro h
          have hp : (atomAt q r j).pred = e := congrArg Fact.pred h
          subst hp
          exact ⟨rfl, (factR_inj hν h).2⟩
        · rintro ⟨rfl, rfl⟩
          rfl
      by_cases hc' : (atomAt q r j).pred = e ∧ gr q r z (atomAt q r j) (ar q e) = y
      · rw [if_pos (hiff.mpr hc'), if_pos hc']
      · rw [if_neg (fun h => hc' (hiff.mp h)), if_neg hc']
  have hbl := bl_pos q r
  rw [unfold_reach ν hc u hu, leafCount_node_cons_ofFn _ hbl,
    Finset.sum_congr rfl (fun j _ => hterm j)]
  have hsum : ∑ j : Fin (bl q r), num (GOrd ρ) (TermB ρ r z E y j) =
      ∑ i ∈ Finset.range (bl q r - 1 + 1),
        (if h : i < bl q r then num (GOrd ρ) (TermB ρ r z E y ⟨i, h⟩) else 0) := by
    rw [show bl q r - 1 + 1 = bl q r by omega,
      ← Fin.sum_univ_eq_sum_range (fun i => if h : i < bl q r then
        num (GOrd ρ) (TermB ρ r z E y ⟨i, h⟩) else 0)]
    exact Finset.sum_congr rfl fun j _ => by rw [dif_pos j.2]
  rw [hsum, ← num_chain hc r z hz E y (bl q r - 1) (by omega)]
  have hl := hc.psLast r z hz E y ⟨bl q r - 1, by omega⟩ (by simp only; omega) u.1
    (pr_head hc u hu).symm
  rw [pz_head hc u hu] at hl
  exact (num_congr hl).symm

/-! ## Soundness -/

theorem exists_max_of_lin [Nonempty A] {O : A → A → Prop} (h : IsLinOrd O) :
    ∃ p, isMaxO O p := by
  letI := h.toLinearOrder
  exact ⟨Finset.univ.max' Finset.univ_nonempty, fun y => Finset.le_max' _ _ (Finset.mem_univ y)⟩

theorem children_unfold_ne (hc : Cert ρ) (v : Node q A) (hv : GReach ρ v.1 v.2) :
    (unfold ν hc v).children ≠ [] := by
  rw [unfold_reach ν hc v hv]
  change List.ofFn _ ≠ []
  rw [Ne, List.ofFn_eq_nil_iff]
  exact (bl_pos q _).ne'

/-- **A certificate makes the instance read from the structure a yes-instance.** -/
theorem sound [Nonempty A] (hν : Function.Injective ν) (hc : Cert ρ) :
    IsYes q (readG (rbOf q A) ν) := by
  classical
  let t : Fin (ar q q.query.answerPred) → A := fun j => (hc.tupEx j).choose
  have ht : ∀ j, ¬ Pos q (t j) ∧ TupS j (t j) := fun j => (hc.tupEx j).choose_spec
  have huniq : ∀ j y, ¬ Pos q y → TupS j y → y = t j := fun j y h1 h2 =>
    hc.tupUniq j y (t j) h1 h2 (ht j).1 (ht j).2
  have htup := tuple_eq ν t ht huniq
  obtain ⟨hreach, hroot⟩ := hc.root t ht
  obtain ⟨pmax, hpmax⟩ := exists_max_of_lin hc.lin
  let u0 : Node q A := ⟨Rq q, t⟩
  have hu0 : GReach ρ u0.1 u0.2 := hreach
  -- the leaf count of a fact of the database
  have hcount : ∀ (E : EI q) (y : Fin (ar q E.1) → A), (∀ i, ¬ Pos q (y i)) →
      (unfold ν hc u0).leafCount (factR ν E.1 y) = multR (rbOf q A) E.1 E.2 y := by
    intro E y hy
    rw [leafCount_unfold ν hν hc u0 hu0 E y, ← acc_eq_multR hc E y pmax hpmax]
    exact num_congr (hroot E y hy pmax hpmax)
  have hmult_ne : ∀ (E : EI q) (y : Fin (ar q E.1) → A), multR (rbOf q A) E.1 E.2 y ≠ 0 →
      ∃ p, Pos q p ∧ MultS E y p := by
    intro E y hne
    rw [multR_eq'] at hne
    obtain ⟨p, hp, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨p, hp⟩
  refine ⟨?_, unfold ν hc u0, ⟨⟨?_, allOK_unfold ν hc u0 hu0⟩, un_unfold ν hν hc u0 hu0⟩, ?_, ?_⟩
  · rw [validInput_readG_iff _ hν]
    refine ⟨by rw [htup, List.length_ofFn], fun c hcm => ?_, fun p hp => ?_⟩
    · rw [htup, List.mem_ofFn] at hcm
      obtain ⟨j, rfl⟩ := hcm
      exact (mem_dom ν).mpr ⟨t j, hc.tupDom j (t j) (ht j).1 (ht j).2, rfl⟩
    · obtain ⟨α, k⟩ := p
      obtain ⟨P, hP, x, hx, hne, rfl, -⟩ := (mem_bagR _ _).mp hp
      have hx' := (constTuple_iff' x).mp hx
      obtain ⟨p, hpp, hpm⟩ := hmult_ne ⟨P, hP⟩ x hne
      exact (mem_D ν).mpr ⟨⟨P, hP⟩, x, hx', hc.bagFact ⟨P, hP⟩ x hx' p hpp hpm, rfl⟩
  · rw [label_unfold]
    change factR ν q.query.answerPred t = _
    rw [htup]
    rfl
  · rintro ⟨α, k⟩ hp
    obtain ⟨P, hP, x, hx, -, rfl, rfl⟩ := (mem_bagR _ _).mp hp
    exact hcount ⟨P, hP⟩ x ((constTuple_iff' x).mp hx)
  · intro α hα
    obtain ⟨S, hS, hleaf, rfl⟩ := exists_leaf_of_mem_leaves _ α
      (List.count_pos_iff.mp (Nat.pos_of_ne_zero hα))
    rcases subtree_unfold ν hc u0 hu0 S hS with ⟨v, hv, rfl⟩ | ⟨E, y, hy, -, rfl⟩
    · exact absurd hleaf (children_unfold_ne ν hc v hv)
    · change (unfold ν hc u0).leafCount (factR ν E.1 y) ≠ 0 at hα
      rw [hcount E y hy] at hα
      exact ⟨_, (mem_bagR _ _).mpr ⟨E.1, E.2, y, (constTuple_iff' y).mpr hy, hα, rfl, rfl⟩⟩

end ProofDC.Mem
