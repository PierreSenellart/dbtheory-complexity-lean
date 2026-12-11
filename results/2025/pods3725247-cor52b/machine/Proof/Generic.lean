import Proof.Attack

/-!
# Generic facts about repairs and the evaluation of a query
-/

namespace Proof

open Problem

theorem rel_inj {q : Query} (sjf : q.SelfJoinFree) {a b : Atom} (ha : a ∈ q) (hb : b ∈ q)
    (h : a.rel = b.rel) : a = b :=
  List.inj_on_of_nodup_map sjf ha hb h

/-! ## Repairs -/

section Repairs

variable {keys : KeySpec} {q : Query}

theorem repair_sub {D D' : BagDB} (hR : IsRepair keys q D D') {R : ℕ} {t : List ℕ}
    (h : D' R t ≠ 0) : D R t ≠ 0 ∧ D' R t = D R t :=
  hR.2.1 R t h

/-- In a repair, every non-empty block of the database keeps a fact. -/
theorem repair_block (sjf : q.SelfJoinFree) {D D' : BagDB} (hR : IsRepair keys q D D')
    {H : Atom} (hH : H ∈ q) {tup : List ℕ} (hD : D H.rel tup ≠ 0) :
    ∃ tup', D' H.rel tup' ≠ 0 ∧ tup'.take (keys H.rel) = tup.take (keys H.rel) := by
  classical
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hD'0 : D' H.rel tup = 0 := by
    by_contra h
    exact hno tup h rfl
  let D'' : BagDB := fun R t => if R = H.rel ∧ t = tup then D R t else D' R t
  apply hR.2.2
  refine ⟨D'', ?_, ?_, ?_, ?_⟩
  · intro R t h
    have hn : ¬ (R = H.rel ∧ t = tup) := by
      rintro ⟨rfl, rfl⟩
      exact h hD'0
    simp only [D'', if_neg hn]
    exact ⟨h, trivial⟩
  · intro heq
    have := congrFun (congrFun heq H.rel) tup
    simp only [D'', and_self, if_true] at this
    exact hD (this ▸ hD'0)
  · intro R t h
    by_cases hn : R = H.rel ∧ t = tup
    · simp only [D'', if_pos hn] at h ⊢
      exact ⟨h, trivial⟩
    · simp only [D'', if_neg hn] at h ⊢
      exact hR.2.1 R t h
  · intro a ha t1 t2 hl1 hl2 h1 h2 hk
    by_cases n1 : a.rel = H.rel ∧ t1 = tup
    · by_cases n2 : a.rel = H.rel ∧ t2 = tup
      · rw [n1.2, n2.2]
      · simp only [D'', if_neg n2] at h2
        have := rel_inj sjf ha hH n1.1
        subst this
        exact absurd (n1.2 ▸ hk).symm (hno t2 h2)
    · simp only [D'', if_neg n1] at h1
      by_cases n2 : a.rel = H.rel ∧ t2 = tup
      · have := rel_inj sjf ha hH n2.1
        subst this
        exact absurd (n2.2 ▸ hk) (hno t1 h1)
      · simp only [D'', if_neg n2] at h2
        exact hR.1 a ha t1 t2 hl1 hl2 h1 h2 hk

/-- A database whose facts are over the relations of `q`, with their arities. -/
def WellTyped (q : Query) (D : BagDB) : Prop :=
  ∀ R t, D R t ≠ 0 → ∃ a ∈ q, a.rel = R ∧ t.length = a.args.length

theorem repair_key (sjf : q.SelfJoinFree) {D D' : BagDB} (hW : WellTyped q D)
    (hR : IsRepair keys q D D') {a : Atom} (ha : a ∈ q) {t1 t2 : List ℕ}
    (h1 : D' a.rel t1 ≠ 0) (h2 : D' a.rel t2 ≠ 0)
    (hk : t1.take (keys a.rel) = t2.take (keys a.rel)) : t1 = t2 := by
  have hl : ∀ t, D' a.rel t ≠ 0 → t.length = a.args.length := by
    intro t h
    obtain ⟨b, hb, hbr, hbl⟩ := hW _ _ (repair_sub hR h).1
    rw [rel_inj sjf hb ha hbr] at hbl
    exact hbl
  exact hR.1 a ha t1 t2 (hl _ h1) (hl _ h2) h1 h2 hk

/-- Choice of one tuple in a block, preferring tuples satisfying `pref`. -/
noncomputable def chooseBlock (keys : KeySpec) (D : BagDB) (pref : ℕ → List ℕ → Prop)
    (R : ℕ) (κ : List ℕ) : List ℕ := by
  classical
  exact if h : ∃ t, D R t ≠ 0 ∧ t.take (keys R) = κ ∧ pref R t then h.choose
    else if h' : ∃ t, D R t ≠ 0 ∧ t.take (keys R) = κ then h'.choose else []

theorem chooseBlock_spec {D : BagDB} {pref : ℕ → List ℕ → Prop} {R : ℕ} {κ : List ℕ}
    (h : ∃ t, D R t ≠ 0 ∧ t.take (keys R) = κ) :
    D R (chooseBlock keys D pref R κ) ≠ 0 ∧ (chooseBlock keys D pref R κ).take (keys R) = κ := by
  classical
  unfold chooseBlock
  by_cases hp : ∃ t, D R t ≠ 0 ∧ t.take (keys R) = κ ∧ pref R t
  · rw [dif_pos hp]
    exact ⟨hp.choose_spec.1, hp.choose_spec.2.1⟩
  · rw [dif_neg hp, dif_pos h]
    exact h.choose_spec

theorem chooseBlock_pref {D : BagDB} {pref : ℕ → List ℕ → Prop} {R : ℕ} {κ : List ℕ}
    (h : ∃ t, D R t ≠ 0 ∧ t.take (keys R) = κ ∧ pref R t) :
    pref R (chooseBlock keys D pref R κ) := by
  classical
  unfold chooseBlock
  rw [dif_pos h]
  exact h.choose_spec.2.2

/-- The repair that keeps the chosen tuple of every block. -/
noncomputable def selRepair (keys : KeySpec) (D : BagDB) (pref : ℕ → List ℕ → Prop) : BagDB :=
  by
  classical
  exact fun R t => if D R t ≠ 0 ∧ t = chooseBlock keys D pref R (t.take (keys R)) then D R t else 0

theorem selRepair_ne_zero {D : BagDB} {pref : ℕ → List ℕ → Prop} {R : ℕ} {t : List ℕ}
    (h : selRepair keys D pref R t ≠ 0) :
    D R t ≠ 0 ∧ t = chooseBlock keys D pref R (t.take (keys R)) := by
  classical
  unfold selRepair at h
  by_contra hc
  exact h (if_neg hc)

theorem selRepair_isRepair (sjf : q.SelfJoinFree) {D : BagDB} (hW : WellTyped q D)
    (pref : ℕ → List ℕ → Prop) : IsRepair keys q D (selRepair keys D pref) := by
  classical
  have hval : ∀ R t, selRepair keys D pref R t ≠ 0 → selRepair keys D pref R t = D R t := by
    intro R t h
    have := selRepair_ne_zero h
    unfold selRepair
    rw [if_pos this]
  refine ⟨?_, ?_, ?_⟩
  · intro a _ t1 t2 _ _ h1 h2 hk
    rw [(selRepair_ne_zero h1).2, (selRepair_ne_zero h2).2, hk]
  · intro R t h
    exact ⟨(selRepair_ne_zero h).1, hval R t h⟩
  · rintro ⟨D'', h1, hne, h2, h3⟩
    apply hne
    funext R t
    by_cases hz : selRepair keys D pref R t ≠ 0
    · exact (h1 R t hz).2
    · push Not at hz
      rw [hz]
      by_contra hD''
      have hD''0 : D'' R t ≠ 0 := fun h => hD'' h.symm
      have hDt := (h2 R t hD''0).1
      obtain ⟨a, ha, haR, hlen⟩ := hW _ _ hDt
      set c := chooseBlock keys D pref R (t.take (keys R)) with hc
      obtain ⟨hDc, hck⟩ := chooseBlock_spec (pref := pref) (keys := keys) ⟨t, hDt, rfl⟩
      rw [← hc] at hDc hck
      have hsc : selRepair keys D pref R c ≠ 0 := by
        unfold selRepair
        rw [if_pos ⟨hDc, by rw [hck]⟩]
        exact hDc
      have hD''c := (h1 _ _ hsc).1
      obtain ⟨b, hb, hbr, hbl⟩ := hW _ _ hDc
      rw [rel_inj sjf hb ha (hbr.trans haR.symm)] at hbl
      have : t = c := h3 a ha t c hlen hbl (by rw [haR]; exact hD''0) (by rw [haR]; exact hD''c)
        (by rw [haR]; exact hck.symm)
      rw [← this] at hsc
      exact hsc hz

theorem selRepair_pref {D : BagDB} {pref : ℕ → List ℕ → Prop} {R : ℕ} {t : List ℕ}
    (h : selRepair keys D pref R t ≠ 0)
    (hex : ∃ t', D R t' ≠ 0 ∧ t'.take (keys R) = t.take (keys R) ∧ pref R t') : pref R t := by
  rw [(selRepair_ne_zero h).2]
  exact chooseBlock_pref hex

end Repairs

/-! ## Evaluation -/

section Eval

variable {q : Query}

theorem assign_eq {vs : List ℕ} (μ : ℕ → ℕ) {x : ℕ} (hx : x ∈ vs) :
    assign vs (fun k => μ vs[k]) x = μ x := by
  unfold assign
  have h : vs.idxOf x < vs.length := List.idxOf_lt_length_iff.2 hx
  rw [dif_pos h]
  simp

theorem value_ne_zero_of (D : Instance) (D' : BagDB) (μ : ℕ → ℕ)
    (h : ∀ H ∈ q, D' H.rel (H.args.map μ) ≠ 0)
    (hf : ∀ H ∈ q, ∃ n, (H.rel, H.args.map μ, n) ∈ D.facts) : valueOn q D D' ≠ 0 := by
  classical
  unfold valueOn evalQuery
  intro hsum
  rw [Finset.sum_eq_zero_iff] at hsum
  have hmem : (fun k : Fin q.vars.length => μ q.vars[k]) ∈
      Fintype.piFinset (fun _ : Fin q.vars.length => activeDomain D D') := by
    rw [Fintype.mem_piFinset]
    intro k
    have hk : q.vars[k] ∈ q.vars := List.getElem_mem _
    unfold Query.vars at hk
    rw [List.mem_dedup, List.mem_flatMap] at hk
    obtain ⟨H, hH, hx⟩ := hk
    obtain ⟨n, hn⟩ := hf H hH
    unfold activeDomain
    rw [List.mem_toFinset, List.mem_flatMap]
    refine ⟨_, List.mem_filter.2 ⟨hn, by simpa using h H hH⟩, ?_⟩
    exact List.mem_map_of_mem hx
  have := hsum _ hmem
  rw [List.prod_eq_zero_iff, List.mem_map] at this
  obtain ⟨H, hH, h0⟩ := this
  apply h H hH
  rw [← h0]
  congr 1
  apply List.map_congr_left
  intro x hx
  exact (assign_eq μ (mem_vars hH hx)).symm

theorem exists_of_value_ne_zero {D : Instance} {D' : BagDB} (h : valueOn q D D' ≠ 0) :
    ∃ μ : ℕ → ℕ, ∀ H ∈ q, D' H.rel (H.args.map μ) ≠ 0 := by
  classical
  unfold valueOn evalQuery at h
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨assign q.vars a, fun H hH h0 => ha ?_⟩
  rw [List.prod_eq_zero_iff, List.mem_map]
  exact ⟨H, hH, h0⟩

theorem dvd_value {D : Instance} {D' : BagDB} {F : Atom} (hF : F ∈ q) {M : ℕ}
    (hM : ∀ t, M ∣ D' F.rel t) : M ∣ valueOn q D D' := by
  unfold valueOn evalQuery
  apply Finset.dvd_sum
  intro a _
  exact dvd_trans (hM _) (List.dvd_prod (List.mem_map_of_mem (f := fun b =>
    D' b.rel (b.args.map (assign q.vars a))) hF))

end Eval

end Proof
