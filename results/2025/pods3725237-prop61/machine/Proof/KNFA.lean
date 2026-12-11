import Proof.GNFA

/-! # The automaton of candidate histories -/

namespace Proof

open Problem

/-- All address bits `0`. -/
def zerosA (N : ℕ) : List (Option Bool) := pat N fun _ => some false
/-- All address bits `1`. -/
def onesA (N : ℕ) : List (Option Bool) := pat N fun _ => some true

theorem matches_const (a : List Bool) (N : ℕ) (b : Bool) :
    Matches a (pat N fun _ => some b) ↔ a = List.replicate N b := by
  rw [matches_pat]
  constructor
  · rintro ⟨hl, h⟩
    apply List.ext_getElem?; intro i
    by_cases hi : i < N
    · rw [h i hi b rfl]; simp [hi]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  · rintro rfl; refine ⟨by simp, fun i hi b' hb => ?_⟩; cases hb; simp [hi]

/-- The separator. -/
def sepNFA : NFAData := chain [[3]]

theorem mem_sepNFA (x : List (Fin 5)) : x ∈ sepNFA.lang 5 ↔ x = [sep] := by
  rw [sepNFA, mem_chain_lang]
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ : ∃ y, y.val ∈ [3] ∧ x = [y] := by
      cases h with
      | cons h1 h2 => cases h2; exact ⟨_, h1, rfl⟩
    simp only [List.mem_singleton] at hy
    rw [show y = sep from Fin.ext hy]
  · rintro rfl; exact List.Forall₂.cons (by decide) List.Forall₂.nil

theorem exists_list_of_forall {α β : Type*} (Q : α → Prop) (f : α → β) (ws : List β)
    (h : ∀ u ∈ ws, ∃ c, Q c ∧ u = f c) : ∃ cs : List α, (∀ c ∈ cs, Q c) ∧ ws = cs.map f := by
  induction ws with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons u ws ih =>
    obtain ⟨c, hc, rfl⟩ := h u (by simp)
    obtain ⟨cs, hcs, rfl⟩ := ih (fun v hv => h v (by simp [hv]))
    exact ⟨c :: cs, by simp [hc]; exact hcs, rfl⟩

namespace Sys

variable (S : Sys) (N : ℕ)

/-- The word of a list of cells. -/
def cellsW (cells : List (S.T × List Bool)) : List (Fin 5) :=
  cells.flatMap fun p => S.cellW p.1 p.2

/-- One or more cells with tiles in `ts`. -/
noncomputable def cellsNFA (ts : List S.T) : NFAData := plus (cellNFA (S.codes ts) (anyA N))

theorem mem_cellsNFA (ts : List S.T) (x : List (Fin 5)) :
    x ∈ (S.cellsNFA N ts).lang 5 ↔ ∃ cells, cells ≠ [] ∧
      (∀ p ∈ cells, p.1 ∈ ts ∧ p.2.length = N) ∧ x = S.cellsW cells := by
  rw [cellsNFA, mem_plus_lang _ (nil_not_mem_cellNFA _ _)]
  simp only [mem_cellNFA_codes, matches_anyA]
  constructor
  · rintro ⟨ws, hne, hws, rfl⟩
    obtain ⟨cs, hcs, rfl⟩ := exists_list_of_forall (fun p : S.T × List Bool => p.1 ∈ ts ∧
      p.2.length = N) (fun p => S.cellW p.1 p.2) ws (by
        intro u hu
        obtain ⟨t, ht, a, ha, rfl⟩ := hws u hu
        exact ⟨(t, a), ⟨ht, ha⟩, rfl⟩)
    refine ⟨cs, by simpa using hne, hcs, ?_⟩
    simp [cellsW, List.flatMap]
  · rintro ⟨cells, hne, hc, rfl⟩
    refine ⟨cells.map fun p => S.cellW p.1 p.2, by simpa using hne, ?_, by simp [cellsW, List.flatMap]⟩
    intro u hu
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hu
    exact ⟨p.1, (hc p hp).1, p.2, (hc p hp).2, rfl⟩

theorem nil_not_mem_cellsNFA (ts : List S.T) : [] ∉ (S.cellsNFA N ts).lang 5 := by
  rw [mem_cellsNFA]
  rintro ⟨cells, hne, -, h⟩
  obtain ⟨p, cells', rfl⟩ := List.exists_cons_of_ne_nil hne
  simp [cellsW, cellW] at h

/-- The wall of the first column. -/
def wall0NFA : NFAData := cellNFA [S.code S.wall] (zerosA N)
/-- The wall of the last column. -/
def wall1NFA : NFAData := cellNFA [S.code S.wall] (onesA N)

theorem mem_wall0NFA (x : List (Fin 5)) :
    x ∈ (S.wall0NFA N).lang 5 ↔ x = S.cellW S.wall (List.replicate N false) := by
  rw [wall0NFA, mem_cellNFA_single, zerosA]
  simp [matches_const]

theorem mem_wall1NFA (x : List (Fin 5)) :
    x ∈ (S.wall1NFA N).lang 5 ↔ x = S.cellW S.wall (List.replicate N true) := by
  rw [wall1NFA, mem_cellNFA_single, onesA]
  simp [matches_const]

theorem nil_not_mem_wall0NFA : [] ∉ (S.wall0NFA N).lang 5 := nil_not_mem_cellNFA _ _
theorem nil_not_mem_wall1NFA : [] ∉ (S.wall1NFA N).lang 5 := nil_not_mem_cellNFA _ _

/-- The end of a row: the last wall and the separator. -/
def endNFA : NFAData := concat (S.wall1NFA N) sepNFA

theorem mem_endNFA (x : List (Fin 5)) :
    x ∈ (S.endNFA N).lang 5 ↔ x = S.cellW S.wall (List.replicate N true) ++ [sep] := by
  rw [endNFA, mem_concat_lang _ _ (S.nil_not_mem_wall1NFA N)]
  simp [mem_wall1NFA, mem_sepNFA]

/-- A row of the history. -/
noncomputable def rowNFA : NFAData :=
  concat (S.wall0NFA N) (concat (S.cellsNFA N S.nonwallT) (S.endNFA N))

theorem mem_nonwallT (t : S.T) : t ∈ S.nonwallT ↔ t ≠ S.wall := by
  simp [nonwallT, mem_allT]

theorem mem_rowNFA (x : List (Fin 5)) :
    x ∈ (S.rowNFA N).lang 5 ↔ ∃ mid, mid ≠ [] ∧ (∀ p ∈ mid, p.1 ≠ S.wall ∧ p.2.length = N) ∧
      x = S.preRowW ((S.wall, List.replicate N false) :: mid ++ [(S.wall, List.replicate N true)]) := by
  rw [rowNFA, mem_concat_lang _ _ (S.nil_not_mem_wall0NFA N)]
  simp only [mem_concat_lang _ _ (S.nil_not_mem_cellsNFA _ _), mem_wall0NFA, mem_cellsNFA,
    mem_endNFA, mem_nonwallT]
  constructor
  · rintro ⟨_, _, rfl, rfl, _, _, rfl, ⟨mid, hne, hmid, rfl⟩, rfl⟩
    refine ⟨mid, hne, hmid, ?_⟩
    simp [preRowW, cellsW]
  · rintro ⟨mid, hne, hmid, rfl⟩
    refine ⟨_, _, ?_, rfl, _, _, rfl, ⟨mid, hne, hmid, rfl⟩, rfl⟩
    simp [preRowW, cellsW]

theorem nil_not_mem_rowNFA : [] ∉ (S.rowNFA N).lang 5 := by
  rw [mem_rowNFA]; rintro ⟨mid, -, -, h⟩; simp [preRowW] at h

/-- The cells of the first row that describe the input: the first at address `M0`. -/
def preNFA (M0 : ℕ) (pcs : List (List Bool)) : NFAData :=
  chain (cellPat (pcs.headD []) (fixedA N M0) ++ pcs.tail.flatMap fun c => cellPat c (anyA N))

theorem forall₂_flatMap_right {α β γ : Type*} (R : α → β → Prop) (g : γ → List β) (w : List α)
    (ps : List γ) :
    List.Forall₂ R w (ps.flatMap g) ↔
      ∃ ws : List (List α), List.Forall₂ (fun u p => List.Forall₂ R u (g p)) ws ps ∧
        w = ws.flatten := by
  induction ps generalizing w with
  | nil => simp
  | cons p ps ih =>
    rw [List.flatMap_cons, forall₂_append_right_iff']
    constructor
    · rintro ⟨u, v, rfl, hu, hv⟩
      obtain ⟨ws, hws, rfl⟩ := (ih v).1 hv
      exact ⟨u :: ws, List.Forall₂.cons hu hws, rfl⟩
    · rintro ⟨ws, hws, rfl⟩
      cases hws with
      | cons h1 h2 => exact ⟨_, _, rfl, h1, (ih _).2 ⟨_, h2, rfl⟩⟩

theorem mem_preNFA (M0 : ℕ) (p0 : S.T) (ps : List S.T) (x : List (Fin 5)) :
    x ∈ (preNFA N M0 (S.codes (p0 :: ps))).lang 5 ↔
      ∃ cells : List (S.T × List Bool), cells.map Prod.fst = ps ∧
        (∀ p ∈ cells, p.2.length = N) ∧ x = S.cellW p0 (addrBits N M0) ++ S.cellsW cells := by
  rw [preNFA, mem_chain_lang, forall₂_append_right_iff']
  simp only [codes, List.map_cons, List.headD_cons, List.tail_cons, List.flatMap_map]
  have hcell : ∀ (c : List Bool) bc (u : List (Fin 5)),
      List.Forall₂ (fun (a : Fin 5) S => a.val ∈ S) u (cellPat c bc) ↔
        ∃ a, Matches a bc ∧ u = bar :: (c ++ a).map bitL := fun c bc u => by
    rw [← mem_chain_lang]; exact mem_chain_cellPat c bc u
  simp only [hcell, forall₂_flatMap_right, matches_fixedA, matches_anyA]
  constructor
  · rintro ⟨u, v, rfl, ⟨a, rfl, rfl⟩, ws, hws, rfl⟩
    -- turn the related lists into cells
    have : ∀ (ps : List S.T) (ws : List (List (Fin 5))),
        List.Forall₂ (fun u t => ∃ a, a.length = N ∧ u = bar :: (S.code t ++ a).map bitL) ws ps →
        ∃ cells : List (S.T × List Bool), cells.map Prod.fst = ps ∧
          (∀ p ∈ cells, p.2.length = N) ∧ ws.flatten = S.cellsW cells := by
      intro ps ws h
      induction h with
      | nil => exact ⟨[], rfl, by simp, rfl⟩
      | @cons u t ws' ps' h1 _ ih =>
        obtain ⟨a, ha, rfl⟩ := h1
        obtain ⟨cells, h2, h3, h4⟩ := ih
        refine ⟨(t, a) :: cells, by simp [h2], ?_, by simp [h4, cellsW, cellW]⟩
        intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact ha
        · exact h3 p hp
    obtain ⟨cells, h1, h2, h3⟩ := this ps ws hws
    exact ⟨cells, h1, h2, by rw [h3]; rfl⟩
  · rintro ⟨cells, rfl, hcells, rfl⟩
    refine ⟨S.cellW p0 (addrBits N M0), S.cellsW cells, rfl, ⟨_, rfl, rfl⟩,
      cells.map fun p => S.cellW p.1 p.2, ?_, by simp [cellsW, List.flatMap]⟩
    induction cells with
    | nil => exact List.Forall₂.nil
    | cons p cells ih =>
      exact List.Forall₂.cons ⟨p.2, hcells p (by simp), rfl⟩
        (ih (fun q hq => hcells q (by simp [hq])))

/-- The first row. -/
noncomputable def row0NFA (M0 : ℕ) (pcs : List (List Bool)) : NFAData :=
  concat (S.wall0NFA N) (concat (S.cellsNFA N [S.tout]) (concat (preNFA N M0 pcs)
    (concat (S.cellsNFA N [S.tout]) (S.endNFA N))))

theorem nil_not_mem_preNFA (M0 : ℕ) (pcs : List (List Bool)) : [] ∉ (preNFA N M0 pcs).lang 5 := by
  rw [preNFA, mem_chain_lang]
  intro h
  cases h

theorem mem_row0NFA (M0 : ℕ) (p0 : S.T) (ps : List S.T) (x : List (Fin 5)) :
    x ∈ (S.row0NFA N M0 (S.codes (p0 :: ps))).lang 5 ↔
      ∃ c1 c2 cells : List (S.T × List Bool), c1 ≠ [] ∧ c2 ≠ [] ∧
        (∀ p ∈ c1, p.1 = S.tout ∧ p.2.length = N) ∧ (∀ p ∈ c2, p.1 = S.tout ∧ p.2.length = N) ∧
        cells.map Prod.fst = ps ∧ (∀ p ∈ cells, p.2.length = N) ∧
        x = S.preRowW ((S.wall, List.replicate N false) :: c1 ++ (p0, addrBits N M0) :: cells ++
          c2 ++ [(S.wall, List.replicate N true)]) := by
  rw [row0NFA, mem_concat_lang _ _ (S.nil_not_mem_wall0NFA N)]
  simp only [mem_concat_lang _ _ (S.nil_not_mem_cellsNFA _ _),
    mem_concat_lang _ _ (nil_not_mem_preNFA _ _ _), mem_wall0NFA, mem_cellsNFA, mem_endNFA,
    mem_preNFA, List.mem_singleton]
  constructor
  · rintro ⟨_, _, rfl, rfl, _, _, rfl, ⟨c1, h1, hc1, rfl⟩, _, _, rfl, ⟨cells, hc, hcells, rfl⟩,
      _, _, rfl, ⟨c2, h2, hc2, rfl⟩, rfl⟩
    refine ⟨c1, c2, cells, h1, h2, hc1, hc2, hc, hcells, ?_⟩
    simp [preRowW, cellsW]
  · rintro ⟨c1, c2, cells, h1, h2, hc1, hc2, hc, hcells, rfl⟩
    refine ⟨_, _, ?_, rfl, _, _, rfl, ⟨c1, h1, hc1, rfl⟩, _, _, rfl, ⟨cells, hc, hcells, rfl⟩,
      _, _, rfl, ⟨c2, h2, hc2, rfl⟩, rfl⟩
    simp [preRowW, cellsW]

/-- Accepting tiles. -/
noncomputable def accT : List S.T := S.nonwallT.filter fun t => S.acc t

/-- The last row. -/
noncomputable def rowfNFA : NFAData :=
  concat (S.wall0NFA N) (concat (cellNFA (S.codes S.accT) (anyA N))
    (concat (S.cellsNFA N S.nonwallT) (S.endNFA N)))

theorem mem_rowfNFA (x : List (Fin 5)) :
    x ∈ (S.rowfNFA N).lang 5 ↔ ∃ pa mid, S.acc pa.1 = true ∧ pa.1 ≠ S.wall ∧ pa.2.length = N ∧
      mid ≠ [] ∧ (∀ p ∈ mid, p.1 ≠ S.wall ∧ p.2.length = N) ∧
      x = S.preRowW ((S.wall, List.replicate N false) :: pa :: mid ++
        [(S.wall, List.replicate N true)]) := by
  rw [rowfNFA, mem_concat_lang _ _ (S.nil_not_mem_wall0NFA N)]
  simp only [mem_concat_lang _ _ (S.nil_not_mem_cellsNFA _ _),
    mem_concat_lang _ _ (nil_not_mem_cellNFA _ _), mem_wall0NFA, mem_cellsNFA, mem_endNFA,
    mem_cellNFA_codes, matches_anyA, mem_nonwallT, accT, List.mem_filter]
  constructor
  · rintro ⟨_, _, rfl, rfl, _, _, rfl, ⟨t, ⟨ht1, ht2⟩, a, ha, rfl⟩, _, _, rfl,
      ⟨mid, hne, hmid, rfl⟩, rfl⟩
    refine ⟨(t, a), mid, ht2, ht1, ha, hne, hmid, ?_⟩
    simp [preRowW, cellsW]
  · rintro ⟨pa, mid, hacc, hpa, hpa2, hne, hmid, rfl⟩
    refine ⟨_, _, ?_, rfl, _, _, rfl, ⟨pa.1, ⟨hpa, hacc⟩, pa.2, hpa2, rfl⟩,
      _, _, rfl, ⟨mid, hne, hmid, rfl⟩, rfl⟩
    simp [preRowW, cellsW]

/-- The automaton of `K`. -/
noncomputable def KNFA (M0 : ℕ) (pcs : List (List Bool)) : NFAData :=
  union [concat (S.row0NFA N M0 pcs) (S.rowfNFA N),
    concat (S.row0NFA N M0 pcs) (concat (plus (S.rowNFA N)) (S.rowfNFA N))]

theorem nil_not_mem_concat (A B : NFAData) (hA : [] ∉ A.lang 5) : [] ∉ (concat A B).lang 5 := by
  rw [mem_concat_lang _ _ hA]
  rintro ⟨u, v, h, hu, -⟩
  rw [List.nil_eq_append_iff] at h
  exact hA (h.1 ▸ hu)

theorem nil_not_mem_plus (A : NFAData) (hA : [] ∉ A.lang 5) : [] ∉ (plus A).lang 5 := by
  rw [mem_plus_lang _ hA]
  rintro ⟨ws, hne, hws, h⟩
  obtain ⟨u, ws', rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.flatten_cons, List.nil_eq_append_iff] at h
  exact hA (h.1 ▸ hws u (by simp))

theorem preW_append (rs1 rs2 : List (List (S.T × List Bool))) :
    S.preW (rs1 ++ rs2) = S.preW rs1 ++ S.preW rs2 := by simp [preW]

theorem preW_singleton (r : List (S.T × List Bool)) : S.preW [r] = S.preRowW r := by simp [preW]

/-- From a word of `K`, rows of the shape of `K`. -/
theorem kshape_of_mem_KNFA (M0 : ℕ) (p0 : S.T) (ps : List S.T) (hout : S.tout ≠ S.wall)
    (hp0 : p0 ≠ S.wall) (hps : ∀ p ∈ ps, p ≠ S.wall) (x : List (Fin 5))
    (hx : x ∈ (S.KNFA N M0 (S.codes (p0 :: ps))).lang 5) :
    ∃ rs, S.KShape N M0 (p0 :: ps) rs ∧ x = S.preW rs := by
  have h0 : [] ∉ (S.row0NFA N M0 (S.codes (p0 :: ps))).lang 5 :=
    nil_not_mem_concat _ _ (S.nil_not_mem_wall0NFA N)
  have hrow : [] ∉ (S.rowNFA N).lang 5 := S.nil_not_mem_rowNFA N
  rw [KNFA, mem_union_lang] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  -- the first row
  have first : ∀ u, u ∈ (S.row0NFA N M0 (S.codes (p0 :: ps))).lang 5 → ∃ r0,
      u = S.preRowW r0 ∧ (∀ p ∈ r0, p.2.length = N) ∧
      (∃ mid, mid ≠ [] ∧ (∀ p ∈ mid, p.1 ≠ S.wall) ∧
        r0 = (S.wall, List.replicate N false) :: mid ++ [(S.wall, List.replicate N true)]) ∧
      (∃ a b, 1 ≤ a ∧ 1 ≤ b ∧ r0.map Prod.fst = [S.wall] ++ List.replicate a S.tout ++
        (p0 :: ps) ++ List.replicate b S.tout ++ [S.wall] ∧
        (r0[a + 1]?).map Prod.snd = some (addrBits N M0)) := by
    intro u hu
    obtain ⟨c1, c2, cells, h1, h2, hc1, hc2, hc, hcells, rfl⟩ := (S.mem_row0NFA N M0 p0 ps u).1 hu
    have hc1f : c1.map Prod.fst = List.replicate c1.length S.tout := by
      apply List.eq_replicate_iff.2; simp only [List.length_map, true_and]
      intro t ht; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht; exact (hc1 p hp).1
    have hc2f : c2.map Prod.fst = List.replicate c2.length S.tout := by
      apply List.eq_replicate_iff.2; simp only [List.length_map, true_and]
      intro t ht; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht; exact (hc2 p hp).1
    refine ⟨_, rfl, ?_, ⟨c1 ++ (p0, addrBits N M0) :: cells ++ c2, by simp, ?_, by simp⟩,
      c1.length, c2.length, by
        obtain ⟨_, _, rfl⟩ := List.exists_cons_of_ne_nil h1; simp, by
        obtain ⟨_, _, rfl⟩ := List.exists_cons_of_ne_nil h2; simp, ?_, ?_⟩
    · intro p hp
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton,
        List.not_mem_nil, or_false] at hp
      rcases hp with rfl | ((hp | rfl | hp) | hp) | rfl
      · simp
      · exact (hc1 p hp).2
      · simp
      · exact hcells p hp
      · exact (hc2 p hp).2
      · simp
    · intro p hp
      simp only [List.mem_append, List.mem_cons] at hp
      rcases hp with (hp | rfl | hp) | hp
      · rw [(hc1 p hp).1]; exact hout
      · exact hp0
      · exact hps p.1 (hc ▸ List.mem_map_of_mem hp)
      · rw [(hc2 p hp).1]; exact hout
    · simp [hc1f, hc2f, hc]
    · simp [List.getElem?_append_right]
  -- the last row
  have last : ∀ u, u ∈ (S.rowfNFA N).lang 5 → ∃ rf, u = S.preRowW rf ∧
      (∀ p ∈ rf, p.2.length = N) ∧
      (∃ mid, mid ≠ [] ∧ (∀ p ∈ mid, p.1 ≠ S.wall) ∧
        rf = (S.wall, List.replicate N false) :: mid ++ [(S.wall, List.replicate N true)]) ∧
      ∃ p, rf[1]? = some p ∧ S.acc p.1 = true := by
    intro u hu
    obtain ⟨pa, mid, hacc, hpa, hpa2, hne, hmid, rfl⟩ := (S.mem_rowfNFA N u).1 hu
    refine ⟨_, rfl, ?_, ⟨pa :: mid, by simp, ?_, by simp⟩, pa, by simp, hacc⟩
    · intro p hp
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton,
        List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | hp | rfl
      · simp
      · exact hpa2
      · exact (hmid p hp).2
      · simp
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hpa
      · exact (hmid p hp).1
  -- the middle rows
  have middle : ∀ u, u ∈ (S.rowNFA N).lang 5 → ∃ r, u = S.preRowW r ∧
      (∀ p ∈ r, p.2.length = N) ∧
      (∃ mid, mid ≠ [] ∧ (∀ p ∈ mid, p.1 ≠ S.wall) ∧
        r = (S.wall, List.replicate N false) :: mid ++ [(S.wall, List.replicate N true)]) := by
    intro u hu
    obtain ⟨mid, hne, hmid, rfl⟩ := (S.mem_rowNFA N u).1 hu
    refine ⟨_, rfl, ?_, ⟨mid, hne, fun p hp => (hmid p hp).1, rfl⟩⟩
    intro p hp
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton,
        List.not_mem_nil, or_false] at hp
    rcases hp with rfl | hp | rfl
    · simp
    · exact (hmid p hp).2
    · simp
  rcases hx with ⟨A, hA, hxA⟩
  rcases hA with rfl | rfl
  · rw [mem_concat_lang _ _ h0] at hxA
    obtain ⟨u, v, rfl, hu, hv⟩ := hxA
    obtain ⟨r0, rfl, hr0a, hr0s, a, b, ha, hb, hr0f, hr0M⟩ := first u hu
    obtain ⟨rf, rfl, hrfa, hrfs, p, hp, hacc⟩ := last v hv
    refine ⟨[r0, rf], ⟨by simp, ?_, ?_, ⟨r0, a, b, rfl, ha, hb, hr0f, hr0M⟩, ⟨rf, p, rfl, hp, hacc⟩⟩,
      by simp [preW]⟩
    · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hr0a
      · exact hrfa
    · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hr0s
      · exact hrfs
  · rw [mem_concat_lang _ _ h0, ] at hxA
    obtain ⟨u, v, rfl, hu, hv⟩ := hxA
    rw [mem_concat_lang _ _ (nil_not_mem_plus _ hrow)] at hv
    simp only [mem_plus_lang _ hrow] at hv
    obtain ⟨_, v2, rfl, ⟨ws, hne, hws, rfl⟩, hv2⟩ := hv
    obtain ⟨r0, rfl, hr0a, hr0s, a, b, ha, hb, hr0f, hr0M⟩ := first u hu
    obtain ⟨rf, rfl, hrfa, hrfs, p, hp, hacc⟩ := last v2 hv2
    obtain ⟨mids, hmids, rfl⟩ := exists_list_of_forall (fun r : List (S.T × List Bool) =>
      (∀ p ∈ r, p.2.length = N) ∧ (∃ mid, mid ≠ [] ∧ (∀ p ∈ mid, p.1 ≠ S.wall) ∧
        r = (S.wall, List.replicate N false) :: mid ++ [(S.wall, List.replicate N true)]))
      S.preRowW ws (by
        intro w hw
        obtain ⟨r, rfl, h1, h2⟩ := middle w (hws w hw)
        exact ⟨r, ⟨h1, h2⟩, rfl⟩)
    refine ⟨r0 :: mids ++ [rf], ⟨by simp, ?_, ?_, ⟨r0, a, b, rfl, ha, hb, hr0f, hr0M⟩,
      ⟨rf, p, List.getLast?_concat, hp, hacc⟩⟩, ?_⟩
    · intro r hr
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton,
        List.not_mem_nil, or_false] at hr
      rcases hr with rfl | hr | rfl
      · exact hr0a
      · exact (hmids r hr).1
      · exact hrfa
    · intro r hr
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton,
        List.not_mem_nil, or_false] at hr
      rcases hr with rfl | hr | rfl
      · exact hr0s
      · exact (hmids r hr).2
      · exact hrfs
    · simp [preW, List.flatMap]

end Sys

end Proof
