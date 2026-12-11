import Problem

/-!
# Repairs of uniformly annotated databases

For an N-database in which every fact of a set `FS` of well-typed facts carries the same
annotation `B ≥ 1` (and every other tuple `0`), repairs are the choices of exactly one fact
per block, the value of `q` on a repair is `0` exactly when `q` has no embedding in the
chosen facts, and is at least `B` otherwise. Hence, when `B > ε`, an admissible output of
APPROX(q, Σ, ε) is `0` exactly when some repair falsifies `q` (Proposition 5.1).
-/

namespace Proof

open Problem Classical

/-- Two facts are in the same block. -/
def SameBlock (keys : KeySpec) (f g : ℕ × List ℕ) : Prop :=
  f.1 = g.1 ∧ f.2.take (keys f.1) = g.2.take (keys f.1)

/-- A fact is over a relation of `q`, with the arity of its atom. -/
def Typed (q : Query) (f : ℕ × List ℕ) : Prop :=
  ∃ a ∈ q, a.rel = f.1 ∧ f.2.length = a.args.length

/-- A set repair: exactly one fact of each block. -/
structure SetRepair (keys : KeySpec) (FS r : Set (ℕ × List ℕ)) : Prop where
  sub : r ⊆ FS
  uniq : ∀ f ∈ r, ∀ g ∈ r, SameBlock keys f g → f = g
  cover : ∀ f ∈ FS, ∃ g ∈ r, SameBlock keys f g

/-- `q` has an embedding in the set of facts `r`. -/
def Embeds (q : Query) (r : Set (ℕ × List ℕ)) : Prop :=
  ∃ μ : ℕ → ℕ, ∀ a ∈ q, (a.rel, a.args.map μ) ∈ r

/-- The N-database annotating the facts of `r` with `B`. -/
noncomputable def bagOf (B : ℕ) (r : Set (ℕ × List ℕ)) : BagDB :=
  fun R t => if (R, t) ∈ r then B else 0

section

variable {keys : KeySpec} {q : Query}

theorem sjf_eq (hq : q.SelfJoinFree) {a b : Atom} (ha : a ∈ q) (hb : b ∈ q)
    (h : a.rel = b.rel) : a = b :=
  List.inj_on_of_nodup_map hq ha hb h

theorem sameBlock_refl (f : ℕ × List ℕ) : SameBlock keys f f := ⟨rfl, rfl⟩

theorem bagOf_ne_zero {B : ℕ} (hB : B ≠ 0) {r : Set (ℕ × List ℕ)} {R : ℕ} {t : List ℕ} :
    bagOf B r R t ≠ 0 ↔ (R, t) ∈ r := by
  unfold bagOf
  split_ifs with h <;> simp [h, hB]

variable {B : ℕ} {FS : Set (ℕ × List ℕ)} {D : BagDB}

/-- Set repairs give repairs. -/
theorem isRepair_bagOf (hq : q.SelfJoinFree) (hB : B ≠ 0) (hFS : ∀ f ∈ FS, Typed q f)
    (hD : ∀ R t, D R t = bagOf B FS R t) {r : Set (ℕ × List ℕ)} (hr : SetRepair keys FS r) :
    IsRepair keys q D (bagOf B r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a _ t t' _ _ h1 h2 h3
    have := hr.uniq _ ((bagOf_ne_zero hB).mp h1) _ ((bagOf_ne_zero hB).mp h2) ⟨rfl, h3⟩
    exact (Prod.mk.inj this).2
  · intro R t h
    have hr' := (bagOf_ne_zero hB).mp h
    have hfs := hr.sub hr'
    refine ⟨by rw [hD]; exact (bagOf_ne_zero hB).mpr hfs, ?_⟩
    rw [hD]
    simp [bagOf, hr', hfs]
  · rintro ⟨D'', h1, hne, h2, h3⟩
    apply hne
    funext R t
    by_contra hRt
    have h0 : bagOf B r R t = 0 := by
      by_contra h0
      exact hRt (h1 R t h0).2
    have h'' : D'' R t ≠ 0 := fun h => hRt (h0.trans h.symm)
    have hFS' : (R, t) ∈ FS := by
      have := (h2 R t h'').1
      rw [hD] at this
      exact (bagOf_ne_zero hB).mp this
    obtain ⟨g, hg, hfg⟩ := hr.cover _ hFS'
    obtain ⟨a, ha, hrel, hlen⟩ := hFS _ hFS'
    obtain ⟨a', ha', hrel', hlen'⟩ := hFS _ (hr.sub hg)
    have haa : a = a' := sjf_eq hq ha ha' (hrel.trans (hfg.1.trans hrel'.symm))
    subst haa
    have hg0 : bagOf B r g.1 g.2 ≠ 0 := (bagOf_ne_zero hB).mpr hg
    have hgD : D'' g.1 g.2 ≠ 0 := (h1 _ _ hg0).1
    simp only at hrel hlen hrel' hlen'
    have := h3 a ha t g.2 hlen hlen' (by rw [hrel]; exact h'') (by rw [hrel']; exact hgD)
      (by rw [hrel]; exact hfg.2)
    subst this
    have hg' : (R, g.2) ∈ r := by
      have e : (R, g.2) = g := Prod.ext hfg.1 rfl
      rw [e]; exact hg
    exact (bagOf_ne_zero hB).mpr hg' h0

/-- Repairs are set repairs. -/
theorem setRepair_of_isRepair (hq : q.SelfJoinFree) (hB : B ≠ 0) (hFS : ∀ f ∈ FS, Typed q f)
    (hD : ∀ R t, D R t = bagOf B FS R t) {D' : BagDB} (hrep : IsRepair keys q D D') :
    SetRepair keys FS {f | D' f.1 f.2 ≠ 0} ∧ D' = bagOf B {f | D' f.1 f.2 ≠ 0} := by
  obtain ⟨hkeys, hsub, hmax⟩ := hrep
  have hin : ∀ R t, D' R t ≠ 0 → (R, t) ∈ FS := by
    intro R t h
    have := (hsub R t h).1
    rw [hD] at this
    exact (bagOf_ne_zero hB).mp this
  have hval : ∀ R t, D' R t ≠ 0 → D' R t = B := by
    intro R t h
    rw [(hsub R t h).2, hD]
    simp [bagOf, hin R t h]
  refine ⟨⟨fun f hf => hin f.1 f.2 hf, ?_, ?_⟩, ?_⟩
  · intro f hf g hg hfg
    obtain ⟨a, ha, hrel, hlen⟩ := hFS _ (hin _ _ hf)
    obtain ⟨a', ha', hrel', hlen'⟩ := hFS _ (hin _ _ hg)
    have haa : a = a' := sjf_eq hq ha ha' (hrel.trans (hfg.1.trans hrel'.symm))
    subst haa
    have h1 : D' a.rel f.2 ≠ 0 := by rw [hrel]; exact hf
    have h2 : D' a.rel g.2 ≠ 0 := by rw [hrel']; exact hg
    have := hkeys a ha f.2 g.2 hlen hlen' h1 h2 (by rw [hrel]; exact hfg.2)
    exact Prod.ext hfg.1 this
  · intro f hf
    by_contra hno
    push Not at hno
    let D'' : BagDB := fun R t => if (R, t) = f then B else D' R t
    have hf0 : D' f.1 f.2 = 0 := by
      by_contra h
      exact hno f h (sameBlock_refl f)
    apply hmax
    refine ⟨D'', ?_, ?_, ?_, ?_⟩
    · intro R t h
      refine ⟨?_, ?_⟩
      · simp only [D'']
        split_ifs with he
        · exact hB
        · exact h
      · simp only [D'']
        split_ifs with he
        · subst he; exact absurd hf0 h
        · rfl
    · intro he
      have := congrFun (congrFun he f.1) f.2
      simp only [D'', if_pos rfl] at this
      exact hB (this.symm.trans hf0)
    · intro R t h
      simp only [D''] at h ⊢
      split_ifs with he
      · subst he
        refine ⟨?_, ?_⟩ <;> rw [hD] <;> simp [bagOf, hf, hB]
      · rw [if_neg he] at h
        exact hsub R t h
    · intro a ha t t' hl hl' h1 h2 h3
      simp only [D''] at h1 h2
      split_ifs at h1 h2 with e1 e2 e2
      · exact (Prod.mk.inj (e1.trans e2.symm)).2
      · exfalso
        have hb : SameBlock keys f (a.rel, t') := by
          rw [← e1]; exact ⟨rfl, h3⟩
        exact hno _ h2 hb
      · exfalso
        have hb : SameBlock keys f (a.rel, t) := by
          rw [← e2]; exact ⟨rfl, h3.symm⟩
        exact hno _ h1 hb
      · exact hkeys a ha t t' hl hl' h1 h2 h3
  · funext R t
    by_cases h : D' R t = 0
    · simp [bagOf, h]
    · simp [bagOf, h, hval R t h]

end

/-! ### Values of the query on uniformly annotated databases -/

section Value

variable {q : Query} {B : ℕ} {r : Set (ℕ × List ℕ)}

theorem prod_bagOf_eq (hB : B ≠ 0) (adom : Finset ℕ) (a : Fin q.vars.length → ℕ) :
    (q.map fun b => bagOf B r b.rel (b.args.map (assign q.vars a))).prod ≠ 0 →
      (q.map fun b => bagOf B r b.rel (b.args.map (assign q.vars a))).prod = B ^ q.length ∧
      ∀ b ∈ q, (b.rel, b.args.map (assign q.vars a)) ∈ r := by
  intro h
  have hall : ∀ b ∈ q, (b.rel, b.args.map (assign q.vars a)) ∈ r := by
    intro b hb
    by_contra hn
    apply h
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨b, hb, by simp [bagOf, hn]⟩
  refine ⟨?_, hall⟩
  have : (q.map fun b => bagOf B r b.rel (b.args.map (assign q.vars a))) =
      q.map fun _ => B := List.map_congr_left fun b hb => by simp [bagOf, hall b hb]
  rw [this, List.map_const', List.prod_replicate]

/-- Without an embedding, the value is `0`. -/
theorem evalQuery_eq_zero (hB : B ≠ 0) (adom : Finset ℕ) (hne : ¬ Embeds q r) :
    evalQuery q adom (bagOf B r) = 0 := by
  unfold evalQuery
  apply Finset.sum_eq_zero
  intro a _
  by_contra h
  exact hne ⟨_, (prod_bagOf_eq hB adom a h).2⟩

/-- A nonzero value is at least `B`. -/
theorem le_evalQuery (hB : B ≠ 0) (hq : q ≠ []) (adom : Finset ℕ)
    (h : evalQuery q adom (bagOf B r) ≠ 0) : B ≤ evalQuery q adom (bagOf B r) := by
  unfold evalQuery at h ⊢
  obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hprod := (prod_bagOf_eq hB adom a hne).1
  calc B ≤ B ^ q.length := by
        apply Nat.le_self_pow (by simpa using hq)
    _ = _ := hprod.symm
    _ ≤ _ := Finset.single_le_sum
        (f := fun a => (q.map fun b => bagOf B r b.rel (b.args.map (assign q.vars a))).prod)
        (fun _ _ => Nat.zero_le _) ha

theorem assign_of_mem (μ : ℕ → ℕ) {x : ℕ} (hx : x ∈ q.vars) :
    assign q.vars (fun i => μ (q.vars[i])) x = μ x := by
  unfold assign
  have h : q.vars.idxOf x < q.vars.length := List.idxOf_lt_length_of_mem hx
  rw [dif_pos h]
  simp

theorem mem_vars {a : Atom} (ha : a ∈ q) {x : ℕ} (hx : x ∈ a.args) : x ∈ q.vars := by
  unfold Query.vars
  rw [List.mem_dedup]
  exact List.mem_flatMap.mpr ⟨a, ha, hx⟩

/-- With an embedding whose values are in the active domain, the value is nonzero. -/
theorem evalQuery_ne_zero (hB : B ≠ 0) (adom : Finset ℕ) (μ : ℕ → ℕ)
    (hμ : ∀ a ∈ q, (a.rel, a.args.map μ) ∈ r) (hdom : ∀ x ∈ q.vars, μ x ∈ adom) :
    evalQuery q adom (bagOf B r) ≠ 0 := by
  unfold evalQuery
  intro h
  have hmem : (fun i : Fin q.vars.length => μ (q.vars[i])) ∈
      Fintype.piFinset (fun _ : Fin q.vars.length => adom) := by
    rw [Fintype.mem_piFinset]
    intro i
    exact hdom _ (List.getElem_mem _)
  have := (Finset.sum_eq_zero_iff.mp h) _ hmem
  apply List.prod_ne_zero _ this
  intro h0
  obtain ⟨b, hb, hb0⟩ := List.mem_map.mp h0
  have : b.args.map (assign q.vars fun i => μ q.vars[i]) = b.args.map μ :=
    List.map_congr_left fun x hx => assign_of_mem μ (mem_vars hb hx)
  rw [this] at hb0
  simp [bagOf, hμ b hb, hB] at hb0

end Value

end Proof

namespace Proof

open Problem Classical

section Lookup

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List (α × β)) (k : α) (v : β), l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (k', v') :: l, k, v, h => by
    by_cases hk : k = k'
    · subst hk
      simp [List.lookup] at h
      simp [h]
    · have hb : (k == k') = false := by simpa using hk
      have : l.lookup k = some v := by
        simpa [List.lookup, hb] using h
      exact List.mem_cons_of_mem _ (lookup_mem l k v this)

theorem lookup_of_mem {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List (α × β)), (l.map Prod.fst).Nodup → ∀ (k : α) (v : β), (k, v) ∈ l →
      l.lookup k = some v
  | [], _, _, _, h => by simp at h
  | (k', v') :: l, hnd, k, v, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h with h1 | h1
    · simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      simp [List.lookup]
    · have hk : k ≠ k' := by
        intro e
        exact hnd.1 (List.mem_map.mpr ⟨(k, v), h1, e⟩)
      have hb : (k == k') = false := by simpa using hk
      simpa [List.lookup, hb] using lookup_of_mem l hnd.2 k v h1

theorem lookup_none {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List (α × β)) (k : α), (∀ v, (k, v) ∉ l) → l.lookup k = none
  | [], _, _ => by simp [List.lookup]
  | (k', v') :: l, k, h => by
    have hk : k ≠ k' := by
      rintro rfl
      exact h v' List.mem_cons_self
    have hb : (k == k') = false := by simpa using hk
    have := lookup_none l k (fun v hv => h v (List.mem_cons_of_mem _ hv))
    simp [List.lookup, hb, this]

/-- A nonzero tuple of an instance is listed. -/
theorem exists_fact_of_toDB_ne_zero {D : Instance} {R : ℕ} {t : List ℕ}
    (h : D.toDB R t ≠ 0) : ∃ f ∈ D.facts, f.1 = R ∧ f.2.1 = t ∧ f.2.2 = D.toDB R t := by
  unfold Instance.toDB at h ⊢
  cases hl : (D.facts.map fun f => ((f.1, f.2.1), f.2.2)).lookup (R, t) with
  | none => rw [hl] at h; exact absurd rfl h
  | some v =>
    have := lookup_mem _ _ _ hl
    obtain ⟨f, hf, hfe⟩ := List.mem_map.mp this
    simp only [Prod.mk.injEq] at hfe
    exact ⟨f, hf, hfe.1.1, hfe.1.2, by simp [hfe.2]⟩

end Lookup

/-- **Proposition 5.1, semantic core.** On a valid instance whose facts all carry the
annotation `B > ε`, the solver returns `0` exactly when some repair falsifies `q`. -/
theorem solve_eq_zero_iff (P : Param) (D : Instance) (hV : Valid P.q D) (B : ℕ)
    (hB1 : 1 ≤ B) (hBε : P.ε < B) (FS : Set (ℕ × List ℕ)) (hFS : ∀ f ∈ FS, Typed P.q f)
    (hD : ∀ R t, D.toDB R t = bagOf B FS R t) (hq : P.q ≠ []) :
    P.solve D = 0 ↔ ∃ r, SetRepair P.keys FS r ∧ ¬ Embeds P.q r := by
  have hB : B ≠ 0 := by omega
  obtain ⟨D'', hrep, hv, hle⟩ := P.solve_admissible D hV
  obtain ⟨hsr, hbag⟩ := setRepair_of_isRepair P.selfJoinFree hB hFS hD hrep
  constructor
  · intro h0
    refine ⟨_, hsr, ?_⟩
    rintro ⟨μ, hμ⟩
    have hz : evalQuery P.q (activeDomain D D'') (bagOf B {f | D'' f.1 f.2 ≠ 0}) = 0 := by
      rw [← hbag]
      unfold valueOn at hv
      rw [← hv, h0]
    refine evalQuery_ne_zero hB (activeDomain D D'') μ hμ ?_ hz
    · intro x hx
      unfold Query.vars at hx
      rw [List.mem_dedup] at hx
      obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
      have hin := hμ a ha
      have hFSin := hsr.sub hin
      have hne : D.toDB a.rel (a.args.map μ) ≠ 0 := by
        rw [hD]; exact (bagOf_ne_zero hB).mpr hFSin
      obtain ⟨f, hf, h1, h2, -⟩ := exists_fact_of_toDB_ne_zero hne
      unfold activeDomain
      rw [List.mem_toFinset]
      refine List.mem_flatMap.mpr ⟨f, List.mem_filter.mpr ⟨hf, ?_⟩, ?_⟩
      · simp only [decide_eq_true_eq]
        rw [h1, h2]
        exact hin
      · rw [h2]; exact List.mem_map_of_mem hxa
  · rintro ⟨r, hr, hne⟩
    have hrep' := isRepair_bagOf (keys := P.keys) P.selfJoinFree hB hFS hD hr
    have hval0 : valueOn P.q D (bagOf B r) = 0 := evalQuery_eq_zero hB _ hne
    have hmca : mCA P.keys P.q D = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact Nat.sInf_le ⟨_, hrep', hval0.symm⟩
    rw [hmca] at hle
    by_contra hs
    have hv0 : valueOn P.q D D'' ≠ 0 := hv ▸ hs
    rw [hbag] at hv0
    have := le_evalQuery hB hq _ hv0
    rw [← hbag] at this
    have : (B : ℝ) ≤ P.solve D := by
      rw [hv]; exact_mod_cast this
    simp only [Nat.cast_zero, zero_add, div_one] at hle
    linarith

end Proof
