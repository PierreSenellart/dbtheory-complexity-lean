import Proof.NFA

/-!
# The CRPQ part of the proof of Theorem 6.2 (Claims E.1 and E.2)

For NFAs `K` and `L₁, …, Lₘ`, the query `δ` has four variables `0, 1, 2, 3` and atoms
`0 —K→ 3`, `0 —A*→ 1`, `2 —A*→ 3` and `1 —Lᵢ→ 2`. Under the assumptions of Proposition 6.1, `δ`
is equivalent to a query with at most one atom iff every word of `K` has a factor in `⋂ Lᵢ`.
-/

namespace Red

open Problem

variable {p : ℕ}

theorem pathLabel_nil {G : GraphDB p} {u v : Fin G.n} : G.PathLabel u [] v ↔ u = v := Iff.rfl

theorem pathLabel_append {G : GraphDB p} {u v : Fin G.n} {w1 w2 : List (Fin p)} :
    G.PathLabel u (w1 ++ w2) v ↔ ∃ m, G.PathLabel u w1 m ∧ G.PathLabel m w2 v := by
  induction w1 generalizing u with
  | nil => simp [GraphDB.PathLabel]
  | cons a w1 ih =>
    simp only [List.cons_append, GraphDB.PathLabel, ih]
    constructor
    · rintro ⟨u', he, m, h1, h2⟩; exact ⟨m, ⟨u', he, h1⟩, h2⟩
    · rintro ⟨m, ⟨u', he, h1⟩, h2⟩; exact ⟨u', he, m, h1, h2⟩

/-- The NFA of `A*`. -/
def allN (p : ℕ) : NFAData := ⟨(List.range p).map fun a => (0, a, 0), [0], [0]⟩

theorem mem_allN (w : List (Fin p)) : w ∈ (allN p).lang p := by
  rw [mem_lang_iff]
  refine ⟨0, by simp [allN], 0, by simp [allN], ?_⟩
  induction w with
  | nil => exact .nil _
  | cons a w ih => exact .cons (by simp [allN, a.isLt]) ih

theorem lett_allN : Lett p (allN p) := by
  intro t ht
  simp only [allN, List.mem_map, List.mem_range] at ht
  obtain ⟨a, ha, rfl⟩ := ht
  exact ha

/-- The query `δ` of the proof of Theorem 6.2. -/
def delta (p : ℕ) (K : NFAData) (Ls : List NFAData) : BoolCRPQ :=
  ⟨⟨0, K, 3⟩ :: ⟨0, allN p, 1⟩ :: ⟨2, allN p, 3⟩ :: Ls.map fun L => ⟨1, L, 2⟩⟩

theorem vars_delta (K : NFAData) (Ls : List NFAData) :
    (delta p K Ls).vars = {0, 1, 2, 3} := by
  ext v
  simp only [delta, BoolCRPQ.vars, List.map_cons, List.map_map, Finset.mem_union,
    List.mem_toFinset, List.mem_cons, List.mem_map, Function.comp_apply, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ((h | h | h | ⟨_, _, h⟩) | (h | h | h | ⟨_, _, h⟩)) <;> omega
  · rintro (h | h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inl h)

theorem mem_vars_delta {K : NFAData} {Ls : List NFAData} {v : ℕ} (hv : v ≤ 3) :
    v ∈ (delta p K Ls).vars := by
  rw [vars_delta]; simp; omega

theorem satisfies_delta_of {K : NFAData} {Ls : List NFAData} {G : GraphDB p}
    (g : ℕ → Fin G.n)
    (hK : ∃ w ∈ K.lang p, G.PathLabel (g 0) w (g 3))
    (h01 : ∃ w, G.PathLabel (g 0) w (g 1)) (h23 : ∃ w, G.PathLabel (g 2) w (g 3))
    (hL : ∀ L ∈ Ls, ∃ w ∈ L.lang p, G.PathLabel (g 1) w (g 2)) :
    Satisfies G (delta p K Ls) := by
  refine ⟨fun v => g v.1, ?_⟩
  intro a ha
  simp only [delta, List.mem_cons, List.mem_map] at ha
  rcases ha with rfl | rfl | rfl | ⟨L, hL', rfl⟩
  · exact hK
  · obtain ⟨w, hw⟩ := h01; exact ⟨w, mem_allN w, hw⟩
  · obtain ⟨w, hw⟩ := h23; exact ⟨w, mem_allN w, hw⟩
  · exact hL L hL'

theorem of_satisfies_delta {K : NFAData} {Ls : List NFAData} {G : GraphDB p}
    (h : Satisfies G (delta p K Ls)) :
    ∃ g : ℕ → Fin G.n, (∃ w ∈ K.lang p, G.PathLabel (g 0) w (g 3)) ∧
      (∀ L ∈ Ls, ∃ w ∈ L.lang p, G.PathLabel (g 1) w (g 2)) := by
  obtain ⟨f, hf⟩ := h
  classical
  let g : ℕ → Fin G.n := fun v =>
    if hv : v ∈ (delta p K Ls).vars then f ⟨v, hv⟩
    else f (⟨0, mem_vars_delta (by omega)⟩ : (delta p K Ls).vars)
  have hg : ∀ v (hv : v ∈ (delta p K Ls).vars), g v = f ⟨v, hv⟩ := fun v hv => by
    simp [g, hv]
  refine ⟨g, ?_, ?_⟩
  · have := hf ⟨0, K, 3⟩ (by simp [delta])
    rw [hg 0 (mem_vars_delta (by omega)), hg 3 (mem_vars_delta (by omega))]
    exact this
  · intro L hL
    have := hf ⟨1, L, 2⟩ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun L => (⟨1, L, 2⟩ : Atom)) hL))))
    rw [hg 1 (mem_vars_delta (by omega)), hg 2 (mem_vars_delta (by omega))]
    exact this

/-! ### Small databases -/

/-- The database with one node and no edge. -/
def oneNode (p : ℕ) : GraphDB p := ⟨1, ∅⟩

theorem oneNode_path {u v : Fin (oneNode p).n} {w : List (Fin p)}
    (h : (oneNode p).PathLabel u w v) : w = [] := by
  rcases w with _ | ⟨a, w⟩
  · rfl
  · obtain ⟨_, he, _⟩ := h
    exact absurd he (Finset.notMem_empty _)

/-- The empty database. -/
def emptyDB (p : ℕ) : GraphDB p := ⟨0, ∅⟩

theorem not_satisfies_delta_empty {K : NFAData} {Ls : List NFAData} :
    ¬ Satisfies (emptyDB p) (delta p K Ls) := by
  rintro ⟨f, -⟩
  exact (f ⟨0, mem_vars_delta (by omega)⟩).elim0

/-! ### Theta databases: branches glued at their endpoints -/

section Theta

variable (ws : List (List (Fin p)))

/-- Offset of the internal nodes of branch `b`. -/
def off (b : ℕ) : ℕ := ((ws.take b).map List.length).sum

/-- Total length of the branches. -/
def tot : ℕ := (ws.map List.length).sum

/-- The node at offset `o` of branch `b`: `0` is the common source, `1` the common target. -/
def tpos (b o : ℕ) : ℕ :=
  if o = 0 then 0 else if o = (ws.getD b []).length then 1 else 2 + off ws b + o

theorem off_succ {b : ℕ} (hb : b < ws.length) : off ws (b + 1) = off ws b + ws[b].length := by
  unfold off
  rw [List.take_add_one, List.getElem?_eq_getElem hb, List.map_append, List.sum_append]
  simp

theorem off_mono {b b' : ℕ} (h : b ≤ b') : off ws b ≤ off ws b' := by
  unfold off
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add, List.map_append, List.sum_append]
  omega

theorem off_le_tot (b : ℕ) : off ws b ≤ tot ws := by
  unfold off tot
  conv_rhs => rw [← List.take_append_drop b ws]
  rw [List.map_append, List.sum_append]
  omega

theorem tpos_lt {b o : ℕ} (hb : b < ws.length) (ho : o ≤ ws[b].length) :
    tpos ws b o < 2 + tot ws := by
  unfold tpos
  have h1 := off_succ ws hb
  have h2 := off_le_tot ws (b + 1)
  rw [List.getD_eq_getElem _ _ hb]
  split_ifs <;> omega

theorem tpos_zero (b : ℕ) : tpos ws b 0 = 0 := by simp [tpos]

theorem tpos_len {b : ℕ} (hb : b < ws.length) (hne : ws[b] ≠ []) :
    tpos ws b ws[b].length = 1 := by
  unfold tpos
  rw [List.getD_eq_getElem _ _ hb]
  have : ws[b].length ≠ 0 := by simpa using hne
  simp [this]

theorem tpos_internal {b o : ℕ} (hb : b < ws.length) (h0 : 0 < o) (ho : o < ws[b].length) :
    tpos ws b o = 2 + off ws b + o := by
  unfold tpos
  rw [List.getD_eq_getElem _ _ hb]
  rw [if_neg (by omega), if_neg (by omega)]

theorem tpos_inj {b o b' o' : ℕ} (hb : b < ws.length) (h0 : 0 < o) (ho : o < ws[b].length)
    (hb' : b' < ws.length) (h0' : 0 < o') (ho' : o' < ws[b'].length)
    (h : tpos ws b o = tpos ws b' o') : b = b' ∧ o = o' := by
  rw [tpos_internal ws hb h0 ho, tpos_internal ws hb' h0' ho'] at h
  rcases lt_trichotomy b b' with hlt | rfl | hlt
  · have h1 := off_succ ws hb
    have h2 := off_mono ws (show b + 1 ≤ b' by omega)
    omega
  · exact ⟨rfl, by omega⟩
  · have h1 := off_succ ws hb'
    have h2 := off_mono ws (show b' + 1 ≤ b by omega)
    omega

/-- The edge relation of a theta database. -/
def thetaRel (e : Fin (2 + tot ws) × Fin p × Fin (2 + tot ws)) : Prop :=
  ∃ b, ∃ hb : b < ws.length, ∃ o, ∃ ho : o < ws[b].length,
    e.1.val = tpos ws b o ∧ e.2.1 = ws[b][o] ∧ e.2.2.val = tpos ws b (o + 1)

/-- The edges of a theta database. -/
noncomputable def thetaEdges : Finset (Fin (2 + tot ws) × Fin p × Fin (2 + tot ws)) :=
  @Finset.filter _ (thetaRel ws) (Classical.decPred (thetaRel ws)) Finset.univ

/-- The database whose branches are labelled by the words of `ws`. -/
noncomputable def theta : GraphDB p where
  n := 2 + tot ws
  edges := thetaEdges ws

theorem theta_n : (theta ws).n = 2 + tot ws := rfl

theorem mem_theta_edges {e : Fin (theta ws).n × Fin p × Fin (theta ws).n} :
    e ∈ (theta ws).edges ↔ ∃ b, ∃ hb : b < ws.length, ∃ o, ∃ ho : o < ws[b].length,
      e.1.val = tpos ws b o ∧ e.2.1 = ws[b][o] ∧ e.2.2.val = tpos ws b (o + 1) := by
  exact (@Finset.mem_filter _ (thetaRel ws) (Classical.decPred _) _ e).trans
    (and_iff_right (Finset.mem_univ _))

/-- A node of a theta database. -/
def node {b : ℕ} (hb : b < ws.length) {o : ℕ} (ho : o ≤ ws[b].length) : Fin (theta ws).n :=
  ⟨tpos ws b o, tpos_lt ws hb ho⟩

theorem theta_path_of {b : ℕ} (hb : b < ws.length) :
    ∀ (j o : ℕ) (hj : o + j ≤ ws[b].length),
      (theta ws).PathLabel (node ws hb (by omega : o ≤ ws[b].length)) ((ws[b].drop o).take j)
        (node ws hb hj) := by
  intro j
  induction j with
  | zero => intro o hj; simp [GraphDB.PathLabel]
  | succ j ih =>
    intro o hj
    have hlt : o < ws[b].length := by omega
    rw [List.drop_eq_getElem_cons hlt, List.take_succ_cons]
    refine ⟨node ws hb (by omega : o + 1 ≤ ws[b].length), ?_, ?_⟩
    · exact (mem_theta_edges ws).2 ⟨b, hb, o, hlt, rfl, rfl, rfl⟩
    · have := ih (o + 1) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

theorem theta_path_branch {b : ℕ} (hb : b < ws.length) (hne : ws[b] ≠ []) :
    (theta ws).PathLabel ⟨0, by rw [theta_n]; omega⟩ ws[b] ⟨1, by rw [theta_n]; omega⟩ := by
  have := theta_path_of ws hb ws[b].length 0 (by omega)
  simp only [List.drop_zero, List.take_length] at this
  convert this using 1
  · exact Fin.ext (tpos_zero ws b).symm
  · exact Fin.ext (by simp [node, tpos_len ws hb hne])

theorem theta_path_inv (hne : ∀ w ∈ ws, w ≠ []) :
    ∀ (m : List (Fin p)) (a z : Fin (theta ws).n), (theta ws).PathLabel a m z →
      m = [] ∨ ∃ b, ∃ hb : b < ws.length, ∃ o, o + m.length ≤ ws[b].length ∧
        a.val = tpos ws b o ∧ z.val = tpos ws b (o + m.length) ∧
        m = (ws[b].drop o).take m.length := by
  intro m
  induction m with
  | nil => intros; exact Or.inl rfl
  | cons c m ih =>
    intro a z h
    obtain ⟨a', he, hrest⟩ := h
    obtain ⟨b, hb, o, ho, h1, h2, h3⟩ := (mem_theta_edges ws).1 he
    simp only at h1 h2 h3
    right
    by_cases hmne : m = []
    · subst hmne
      rw [pathLabel_nil] at hrest
      subst hrest
      refine ⟨b, hb, o, by simp only [List.length_cons, List.length_nil]; omega, h1, ?_, ?_⟩
      · simpa using h3
      · rw [List.drop_eq_getElem_cons ho, ← h2]
        rfl
    rcases ih a' z hrest with h | ⟨b', hb', o', ho', h1', h2', h3'⟩
    · exact absurd h hmne
    · have hm : 0 < m.length := List.length_pos_of_ne_nil hmne
      have hwb := hne _ (List.getElem_mem hb)
      have hwb' := hne _ (List.getElem_mem hb')
      -- `a'` is internal on branch `b`
      have hob : o + 1 < ws[b].length := by
        by_contra hc
        have : o + 1 = ws[b].length := by omega
        rw [this, tpos_len ws hb hwb] at h3
        rw [h3] at h1'
        unfold tpos at h1'
        rw [List.getD_eq_getElem _ _ hb'] at h1'
        split_ifs at h1' <;> omega
      have ho'0 : 0 < o' := by
        by_contra hc
        have : o' = 0 := by omega
        rw [this, tpos_zero] at h1'
        rw [tpos_internal ws hb (by omega) hob] at h3
        omega
      have hinj := tpos_inj ws hb (by omega) hob hb' ho'0 (by omega) (h3.symm.trans h1')
      obtain ⟨rfl, rfl⟩ := hinj
      refine ⟨b, hb, o, by simp; omega, h1, by simpa [Nat.add_assoc, Nat.add_comm 1] using h2', ?_⟩
      rw [List.length_cons, List.drop_eq_getElem_cons ho, List.take_succ_cons, ← h2]
      congr 1

theorem theta_path_infix (hne : ∀ w ∈ ws, w ≠ []) {m : List (Fin p)} {a z : Fin (theta ws).n}
    (h : (theta ws).PathLabel a m z) (hm : m ≠ []) :
    ∃ b, ∃ hb : b < ws.length, m <:+: ws[b] := by
  rcases theta_path_inv ws hne m a z h with rfl | ⟨b, hb, o, -, -, -, h3⟩
  · exact absurd rfl hm
  · refine ⟨b, hb, ?_⟩
    rw [h3]
    exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

theorem theta_no_cycle (hne : ∀ w ∈ ws, w ≠ []) {m : List (Fin p)} {a : Fin (theta ws).n}
    (h : (theta ws).PathLabel a m a) : m = [] := by
  rcases theta_path_inv ws hne m a a h with h | ⟨b, hb, o, ho, h1, h2, -⟩
  · exact h
  · by_contra hm
    have hm' : 0 < m.length := List.length_pos_of_ne_nil hm
    have hwb := hne _ (List.getElem_mem hb)
    rw [h1] at h2
    unfold tpos at h2
    rw [List.getD_eq_getElem _ _ hb] at h2
    split_ifs at h2 <;> omega

end Theta

/-! ### The equivalence -/

/-- **Claims E.1 and E.2.** -/
theorem isYes_delta_iff (K : NFAData) (Ls : List NFAData)
    (hKe : [] ∉ K.lang p) (hLs : Ls ≠ []) (hLe : ∀ L ∈ Ls, [] ∉ L.lang p)
    (hcond : ∀ L ∈ Ls, ∃ v ∈ L.lang p, ∀ v', v' <:+: v → ¬ ∀ L' ∈ Ls, v' ∈ L'.lang p)
    (hK : Lett p K) (hL : ∀ L ∈ Ls, Lett p L) :
    IsYes p (delta p K Ls) ↔ ∀ u ∈ K.lang p, ∃ v, v <:+: u ∧ ∀ L ∈ Ls, v ∈ L.lang p := by
  constructor
  · rintro ⟨-, -, ζ, hζ, heq⟩ u hu
    have hune : u ≠ [] := fun h => hKe (h ▸ hu)
    -- the theta database of `u` and witnesses `v_L`
    choose! vL hvL hvL' using hcond
    let ws : List (List (Fin p)) := u :: Ls.map vL
    have hws : ∀ w ∈ ws, w ≠ [] := by
      intro w hw
      simp only [ws, List.mem_cons, List.mem_map] at hw
      rcases hw with rfl | ⟨L, hL, rfl⟩
      · exact hune
      · intro h; exact hLe L hL (h ▸ hvL L hL)
    have h0 : 0 < ws.length := by simp [ws]
    have hsatδ : Satisfies (theta ws) (delta p K Ls) := by
      refine satisfies_delta_of
        (fun v => if v ≤ 1 then ⟨0, by rw [theta_n]; omega⟩ else ⟨1, by rw [theta_n]; omega⟩)
        ⟨u, hu, ?_⟩ ⟨[], rfl⟩ ⟨[], rfl⟩ ?_
      · simp only [show (0 : ℕ) ≤ 1 by omega, show ¬ (3 : ℕ) ≤ 1 by omega, if_true, if_false]
        exact theta_path_branch ws h0 hune
      · intro L hL
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hL
        have hb : i + 1 < ws.length := by simp [ws, hi]
        refine ⟨vL Ls[i], hvL _ hL, ?_⟩
        have := theta_path_branch ws hb (hws _ (List.getElem_mem hb))
        simpa [ws] using this
    have hsatζ := (heq (theta ws)).1 hsatδ
    -- one-node database
    have hnil : ∀ a ∈ ζ.atoms, [] ∉ a.lang.lang p := by
      intro a ha hnil
      have : Satisfies (oneNode p) ζ := ⟨fun _ => ⟨0, by simp [oneNode]⟩, fun a' ha' => by
        have : ζ.atoms = [a] := by
          rcases ζ with ⟨_ | ⟨a1, _ | ⟨a2, l⟩⟩⟩
          · simp at ha
          · simp at ha ⊢; first | exact ha | exact ha.symm
          · simp at hζ
        rw [this, List.mem_singleton] at ha'
        subst ha'
        exact ⟨[], hnil, rfl⟩⟩
      obtain ⟨g, ⟨w, hw, hpath⟩, -⟩ := of_satisfies_delta ((heq _).2 this)
      exact hKe (oneNode_path hpath ▸ hw)
    rcases ζ with ⟨_ | ⟨⟨x, Mz, y⟩, _ | ⟨a2, l⟩⟩⟩
    · exact absurd ((heq (emptyDB p)).2 ⟨fun v => absurd v.2 (by simp [BoolCRPQ.vars]),
        fun a ha => by simp at ha⟩) not_satisfies_delta_empty
    · have hnilM : [] ∉ Mz.lang p := hnil ⟨x, Mz, y⟩ (by simp)
      obtain ⟨f, hf⟩ := hsatζ
      obtain ⟨m, hm, hpath⟩ := hf ⟨x, Mz, y⟩ (by simp)
      have hmne : m ≠ [] := fun h => hnilM (h ▸ hm)
      have hxy : x ≠ y := by
        rintro rfl
        exact hmne (theta_no_cycle ws hws hpath)
      -- every word of `Mz` has a factor in `⋂ L`
      have h3 : ∀ m' ∈ Mz.lang p, ∃ v, v <:+: m' ∧ ∀ L ∈ Ls, v ∈ L.lang p := by
        intro m' hm'
        have hm'ne : m' ≠ [] := fun h => hnilM (h ▸ hm')
        let ws' : List (List (Fin p)) := [m']
        have hws' : ∀ w ∈ ws', w ≠ [] := by simp [ws', hm'ne]
        have h0' : 0 < ws'.length := by simp [ws']
        have hsat : Satisfies (theta ws') ⟨[⟨x, Mz, y⟩]⟩ := by
          classical
          refine ⟨fun v => if v.1 = x then ⟨0, by rw [theta_n]; omega⟩
            else ⟨1, by rw [theta_n]; omega⟩,
            ?_⟩
          intro a ha
          simp only [List.mem_singleton] at ha
          subst ha
          refine ⟨m', hm', ?_⟩
          simp only [if_pos rfl, if_neg (Ne.symm hxy)]
          simpa [ws'] using theta_path_branch ws' h0' hm'ne
        obtain ⟨g, -, hgL⟩ := of_satisfies_delta ((heq _).2 hsat)
        obtain ⟨L0, hL0⟩ := List.exists_mem_of_ne_nil Ls hLs
        obtain ⟨v0, hv0, hp0⟩ := hgL L0 hL0
        have hv0ne : v0 ≠ [] := fun h => hLe L0 hL0 (h ▸ hv0)
        rcases theta_path_inv ws' hws' v0 _ _ hp0 with h | ⟨b, hb, o, ho, h1, h2, h3⟩
        · exact absurd h hv0ne
        · have hb0 : b = 0 := by simpa [ws'] using hb
          subst hb0
          refine ⟨v0, ?_, ?_⟩
          · rw [h3]; exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix |>.trans
              (by simp [ws'])
          · intro L hL
            obtain ⟨v1, hv1, hp1⟩ := hgL L hL
            have hv1ne : v1 ≠ [] := fun h => hLe L hL (h ▸ hv1)
            rcases theta_path_inv ws' hws' v1 _ _ hp1 with h | ⟨b', hb', o', ho', h1', h2', h3'⟩
            · exact absurd h hv1ne
            · have hb0 : b' = 0 := by simpa [ws'] using hb'
              subst hb0
              -- the endpoints determine the offsets
              have hpos : ∀ o1 o2, o1 ≤ ws'[0].length → o2 ≤ ws'[0].length →
                  tpos ws' 0 o1 = tpos ws' 0 o2 → o1 = o2 := by
                intro o1 o2 hl1 hl2 he
                have hm0 : 0 < ws'[0].length := by simpa [ws'] using List.length_pos_of_ne_nil hm'ne
                unfold tpos at he
                rw [List.getD_eq_getElem _ _ hb] at he
                simp only [off, List.take_zero, List.map_nil, List.sum_nil] at he
                split_ifs at he <;> omega
              have e1 := hpos o o' (by omega) (by omega) (h1.symm.trans h1')
              have e2 := hpos _ _ (by omega) (by omega) (h2.symm.trans h2')
              subst e1
              have hlen : v0.length = v1.length := by omega
              have hv01 : v0 = v1 := by rw [h3, h3', hlen]
              rw [hv01]; exact hv1
      -- the branch of `m` is the one of `u`
      rcases theta_path_inv ws hws m _ _ hpath with h | ⟨b, hb, o, -, -, -, hmb⟩
      · exact absurd h hmne
      · obtain ⟨v, hvm, hvL⟩ := h3 m hm
        have hminf : m <:+: ws[b] := by
          rw [hmb]; exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
        rcases b with _ | b
        · exact ⟨v, hvm.trans (by simpa [ws] using hminf), hvL⟩
        · exfalso
          have hb' : b < Ls.length := by simpa [ws] using hb
          have hwb : ws[b + 1] = vL Ls[b] := by simp [ws]
          rw [hwb] at hminf
          exact hvL' Ls[b] (List.getElem_mem hb') v (hvm.trans hminf) hvL
    · simp at hζ
  · intro hcont
    refine ⟨?_, ?_, ⟨[⟨0, K, 3⟩]⟩, by simp, ?_⟩
    · intro a ha t ht
      simp only [delta, List.mem_cons, List.mem_map] at ha
      rcases ha with rfl | rfl | rfl | ⟨L, hL', rfl⟩
      · exact hK t ht
      · exact lett_allN t ht
      · exact lett_allN t ht
      · exact hL L hL' t ht
    · rw [vars_delta]; decide
    · intro G
      constructor
      · rintro ⟨f, hf⟩
        refine ⟨fun v => f ⟨v.1, mem_vars_delta ?_⟩, ?_⟩
        · have := v.2
          simp [BoolCRPQ.vars] at this
          omega
        · intro a ha
          simp only [List.mem_singleton] at ha
          subst ha
          exact hf _ (by simp [delta])
      · rintro ⟨f, hf⟩
        obtain ⟨w, hw, hpath⟩ := hf ⟨0, K, 3⟩ (by simp)
        obtain ⟨v, ⟨s, t, rfl⟩, hvL⟩ := hcont w hw
        simp only [pathLabel_append] at hpath
        obtain ⟨m2, ⟨m1, h1, h2⟩, h3⟩ := hpath
        refine satisfies_delta_of (fun i => if i = 0 then f ⟨0, by simp [BoolCRPQ.vars]⟩
          else if i = 1 then m1 else if i = 2 then m2 else f ⟨3, by simp [BoolCRPQ.vars]⟩)
          ⟨s ++ v ++ t, hw, ?_⟩ ⟨s, ?_⟩ ⟨t, ?_⟩ ?_
        · simp only [if_pos rfl, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
            show (3 : ℕ) ≠ 2 by omega, if_false]
          simp only [pathLabel_append]
          exact ⟨m2, ⟨m1, h1, h2⟩, h3⟩
        · simpa using h1
        · simpa using h3
        · intro L hL
          exact ⟨v, hvL L hL, by simpa using h2⟩

end Red
