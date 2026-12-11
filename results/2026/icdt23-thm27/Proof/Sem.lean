import Spec

/-!
# The semantic core of the reduction from 3-colorability

For a directed graph `(V, adj)` and an injective naming `nm` of its vertices by variable
names `≥ 2`, the query `q_G` has the positive atoms (`InS`)

* `R(x)`, `B(x, c_j)`, `A(y, c_j)` (`j < 3`), `E(c_i, c_j)` (`i ≠ j`),
* `B(x, u_v)`, `A(y, u_v)` for every vertex `v`, `E(u_v, u_w)` for every edge `v → w`,

and the single negated atom `R(y)`. Its tgd `body → R(y)` is one-bounded exactly when the
graph is 3-colorable, so `q_G ∈ CQ¹¬_HT` exactly when `G` is 3-colorable.
-/

namespace Thm27

open Problem

/-! ### General facts -/

theorem ground_subst (a : Atom QTerm) (σ : ℕ → QTerm) (τ : ℕ → GTerm) :
    (a.subst σ).ground τ = a.ground (fun k => (σ k).ground τ) := by
  obtain ⟨p, l⟩ := a
  simp only [Atom.subst, Atom.ground, List.map_map, Atom.mk.injEq, true_and]
  apply List.map_congr_left
  intro t _
  cases t <;> rfl

/-- Sound direction of the Homomorphism Theorem, first half. -/
theorem contained_of_hom {q₂ q₁ : Query} (h : Problem.Hom q₂ q₁) : Contained q₁ q₂ := by
  obtain ⟨σ, hp, hn⟩ := h
  rintro D ⟨τ, hτp, hτn⟩
  refine ⟨fun k => (σ k).ground τ, fun p hp' => ?_, fun n hn' => ?_⟩
  · rw [← ground_subst]; exact hτp _ (hp p hp')
  · rw [← ground_subst]; exact hτn _ (hn n hn')

/-- Sound direction of the Homomorphism Theorem, second half. -/
theorem contained_of_contra {q₁ q₂ : Query} (h : ∃ P k, Problem.Hom (contradictionQuery P k) q₁) :
    Contained q₁ q₂ := by
  obtain ⟨P, k, σ, hp, hn⟩ := h
  rintro D ⟨τ, hτp, hτn⟩
  exfalso
  have h1 := hp _ (List.mem_singleton_self _)
  have h2 := hn _ (List.mem_singleton_self _)
  exact hτn _ h2 (hτp _ h1)

/-- Reading a ground term back as a query term (nulls become variables). -/
def gToQ : GTerm → QTerm
  | .cst c => .cst c
  | .null n => .var n

/-- Reading a ground atom back as a query atom. -/
def gmap (a : Atom GTerm) : Atom QTerm := ⟨a.pred, a.args.map gToQ⟩

/-- The freezing substitution. -/
def frz : ℕ → GTerm := GTerm.null

theorem gmap_ground (a : Atom QTerm) (ρ : ℕ → GTerm) :
    gmap (a.ground ρ) = a.subst (fun k => gToQ (ρ k)) := by
  obtain ⟨p, l⟩ := a
  simp only [gmap, Atom.ground, Atom.subst, List.map_map, Atom.mk.injEq, true_and]
  apply List.map_congr_left
  intro t _
  cases t <;> rfl

theorem gmap_ground_frz (a : Atom QTerm) : gmap (a.ground frz) = a := by
  rw [gmap_ground]
  obtain ⟨p, l⟩ := a
  simp only [Atom.subst, Atom.mk.injEq, true_and]
  conv_rhs => rw [← List.map_id l]
  apply List.map_congr_left
  intro t _
  cases t <;> rfl

theorem ground_frz_inj {a b : Atom QTerm} (h : a.ground frz = b.ground frz) : a = b := by
  rw [← gmap_ground_frz a, h, gmap_ground_frz]

theorem subst_contra (n : Atom QTerm) :
    Atom.subst (fun i => n.args.getD i (.var 0))
      ⟨n.pred, (List.range n.args.length).map QTerm.var⟩ = n := by
  obtain ⟨P, l⟩ := n
  simp only [Atom.subst, Atom.mk.injEq, true_and, List.map_map]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [QTerm.subst, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem contra_of_mem {q₁ : Query} {n : Atom QTerm} (h1 : n ∈ q₁.pos) (h2 : n ∈ q₁.neg) :
    ∃ P k, Problem.Hom (contradictionQuery P k) q₁ := by
  refine ⟨n.pred, n.args.length, fun i => n.args.getD i (.var 0), ?_, ?_⟩
  · intro p hp
    simp only [contradictionQuery, List.mem_singleton] at hp
    subst hp
    rw [subst_contra]; exact h1
  · intro p hp
    simp only [contradictionQuery, List.mem_singleton] at hp
    subst hp
    rw [subst_contra]; exact h2

/-- If one round of the tgd of `q` closes every database, `q` satisfies the
Homomorphism Theorem. -/
theorem ht_of_closed (q : Query) (n : Atom QTerm) (hneg : ∀ α, α ∈ q.neg ↔ α = n)
    (T : Database → Database)
    (hT : ∀ F a, a ∈ T F → ∃ ρ, (∀ p ∈ q.pos, p.ground ρ ∈ F) ∧ a = n.ground ρ)
    (hcl : ∀ F, ¬ Satisfies (F ∪ T F) q) : SatisfiesHomTheorem q := by
  classical
  intro q₁ _
  refine ⟨fun hc => ?_, fun h => h.elim contained_of_hom contained_of_contra⟩
  by_contra hno
  rw [not_or] at hno
  let F : Database := (q₁.pos.map (·.ground frz)).toFinset
  apply hcl F
  apply hc
  refine ⟨frz, fun p hp => Finset.mem_union_left _ ?_, fun n₁ hn₁ hmem => ?_⟩
  · simp only [F, List.mem_toFinset, List.mem_map]
    exact ⟨p, hp, rfl⟩
  · rcases Finset.mem_union.mp hmem with hF | hTF
    · simp only [F, List.mem_toFinset, List.mem_map] at hF
      obtain ⟨b, hb, he⟩ := hF
      obtain rfl := ground_frz_inj he
      exact hno.2 (contra_of_mem hb hn₁)
    · obtain ⟨ρ, hρ, he⟩ := hT F _ hTF
      apply hno.1
      refine ⟨fun k => gToQ (ρ k), fun p hp => ?_, fun n' hn' => ?_⟩
      · have := hρ p hp
        simp only [F, List.mem_toFinset, List.mem_map] at this
        obtain ⟨b, hb, he'⟩ := this
        rw [← gmap_ground, ← he', gmap_ground_frz]
        exact hb
      · rw [(hneg n').mp hn', ← gmap_ground, ← he, gmap_ground_frz]
        exact hn₁

/-! ### The query of a graph -/

/-- `R(x)`. -/
def rx : Atom QTerm := ⟨0, [.var 0]⟩
/-- `R(y)`, the negated atom. -/
def ny : Atom QTerm := ⟨0, [.var 1]⟩
/-- `B(x, c_j)`. -/
def bc (j : Fin 3) : Atom QTerm := ⟨2, [.var 0, .cst j.val]⟩
/-- `A(y, c_j)`. -/
def ac (j : Fin 3) : Atom QTerm := ⟨1, [.var 1, .cst j.val]⟩
/-- `E(c_i, c_j)`. -/
def ec (i j : Fin 3) : Atom QTerm := ⟨3, [.cst i.val, .cst j.val]⟩
/-- `B(x, u)`, `u` the variable named `k`. -/
def bu (k : ℕ) : Atom QTerm := ⟨2, [.var 0, .var k]⟩
/-- `A(y, u)`, `u` the variable named `k`. -/
def au (k : ℕ) : Atom QTerm := ⟨1, [.var 1, .var k]⟩
/-- `E(u, u')`. -/
def eu (k l : ℕ) : Atom QTerm := ⟨3, [.var k, .var l]⟩

variable {V : Type} (adj : V → V → Prop) (nm : V → ℕ)

/-- The positive atoms of the query of the graph. -/
def InS (α : Atom QTerm) : Prop :=
  α = rx ∨ (∃ j, α = bc j) ∨ (∃ j, α = ac j) ∨ (∃ i j, i ≠ j ∧ α = ec i j) ∨
    (∃ v, α = bu (nm v)) ∨ (∃ v, α = au (nm v)) ∨ (∃ v w, adj v w ∧ α = eu (nm v) (nm w))

variable {adj nm}

theorem forall_pos {q : Query} (hpos : ∀ α, α ∈ q.pos ↔ InS adj nm α) {P : Atom QTerm → Prop} :
    (∀ p ∈ q.pos, P p) ↔ P rx ∧ (∀ j, P (bc j)) ∧ (∀ j, P (ac j)) ∧
      (∀ i j, i ≠ j → P (ec i j)) ∧ (∀ v, P (bu (nm v))) ∧ (∀ v, P (au (nm v))) ∧
      (∀ v w, adj v w → P (eu (nm v) (nm w))) := by
  simp only [hpos, InS]
  constructor
  · intro h
    exact ⟨h _ (Or.inl rfl), fun j => h _ (Or.inr (Or.inl ⟨j, rfl⟩)),
      fun j => h _ (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩))),
      fun i j hij => h _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl⟩)))),
      fun v => h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, rfl⟩))))),
      fun v => h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, rfl⟩)))))),
      fun v w hvw => h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, w, hvw, rfl⟩))))))⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩ p hp
    rcases hp with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩ |
      ⟨v, w, hvw, rfl⟩
    exacts [h1, h2 j, h3 j, h4 i j hij, h5 v, h6 v, h7 v w hvw]

open Classical in
/-- The atoms produced by one round of the tgd. -/
noncomputable def oneRound (q : Query) (F : Database) : Database :=
  ((F.biUnion (fun a => a.args.toFinset)).image (fun t => (⟨0, [t]⟩ : Atom GTerm))).filter
    (fun a => ∃ ρ, (∀ p ∈ q.pos, p.ground ρ ∈ F) ∧ a = ny.ground ρ)

theorem mem_oneRound {q : Query} {F : Database} {a : Atom GTerm} :
    a ∈ oneRound q F → ∃ ρ, (∀ p ∈ q.pos, p.ground ρ ∈ F) ∧ a = ny.ground ρ := by
  classical
  intro h
  unfold oneRound at h
  exact (Finset.mem_filter.mp h).2

theorem pred_oneRound {q : Query} {F : Database} {a : Atom GTerm} (h : a ∈ oneRound q F) :
    a.pred = 0 := by
  obtain ⟨ρ, -, rfl⟩ := mem_oneRound h
  rfl

theorem oneRound_mem {q : Query} (hac : ac 0 ∈ q.pos) {F : Database} {ρ : ℕ → GTerm}
    (hρ : ∀ p ∈ q.pos, p.ground ρ ∈ F) : ny.ground ρ ∈ oneRound q F := by
  classical
  unfold oneRound
  refine Finset.mem_filter.mpr ⟨?_, ρ, hρ, rfl⟩
  simp only [Finset.mem_image, Finset.mem_biUnion, List.mem_toFinset]
  refine ⟨ρ 1, ⟨_, hρ _ hac, ?_⟩, rfl⟩
  simp [ac, Atom.ground, QTerm.ground]

theorem ground_rx (ρ : ℕ → GTerm) : rx.ground ρ = ⟨0, [ρ 0]⟩ := rfl
theorem ground_ny (ρ : ℕ → GTerm) : ny.ground ρ = ⟨0, [ρ 1]⟩ := rfl

/-- Yes-instances: a 3-coloring makes one round of the tgd closing. -/
theorem closed_of_col (hnm : nm.Injective) (hnm2 : ∀ v, 2 ≤ nm v) {q : Query}
    (hpos : ∀ α, α ∈ q.pos ↔ InS adj nm α) (hneg : ∀ α, α ∈ q.neg ↔ α = ny)
    (χ : V → Fin 3) (hχ : ∀ v w, adj v w → χ v ≠ χ w) (F : Database) :
    ¬ Satisfies (F ∪ oneRound q F) q := by
  classical
  rintro ⟨σ, hσp, hσn⟩
  have hac : ac 0 ∈ q.pos := (hpos _).mpr (Or.inr (Or.inr (Or.inl ⟨0, rfl⟩)))
  have hny := hσn ny ((hneg ny).mpr rfl)
  -- atoms other than `R`-atoms lie in `F`
  have inF : ∀ a : Atom GTerm, a ∈ F ∪ oneRound q F → a.pred ≠ 0 → a ∈ F := by
    intro a ha hp
    rcases Finset.mem_union.mp ha with h | h
    · exact h
    · exact absurd (pred_oneRound h) hp
  rw [forall_pos hpos] at hσp
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hσp
  rcases Finset.mem_union.mp h1 with hR | hR
  · -- `σ` is a trigger on `F`
    apply hny
    apply Finset.mem_union_right
    apply oneRound_mem hac
    rw [forall_pos hpos]
    refine ⟨hR, fun j => inF _ (h2 j) (by simp [bc, Atom.ground]),
      fun j => inF _ (h3 j) (by simp [ac, Atom.ground]),
      fun i j hij => inF _ (h4 i j hij) (by simp [ec, Atom.ground]),
      fun v => inF _ (h5 v) (by simp [bu, Atom.ground]),
      fun v => inF _ (h6 v) (by simp [au, Atom.ground]),
      fun v w hvw => inF _ (h7 v w hvw) (by simp [eu, Atom.ground])⟩
  · obtain ⟨ρ, hρ, he⟩ := mem_oneRound hR
    rw [ground_rx, ground_ny] at he
    simp only [Atom.mk.injEq, List.cons.injEq, and_true, true_and] at he
    rw [forall_pos hpos] at hρ
    obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := hρ
    let τ : ℕ → GTerm := fun k =>
      if k = 0 then ρ 0 else if k = 1 then σ 1 else
        if h : ∃ v, nm v = k then .cst (χ h.choose).val else σ k
    have τ0 : τ 0 = ρ 0 := rfl
    have τ1 : τ 1 = σ 1 := rfl
    have τv : ∀ v, τ (nm v) = .cst (χ v).val := by
      intro v
      have h0 : nm v ≠ 0 := by have := hnm2 v; omega
      have h1 : nm v ≠ 1 := by have := hnm2 v; omega
      have hex : ∃ w, nm w = nm v := ⟨v, rfl⟩
      simp only [τ, h0, h1, ite_false, dif_pos hex]
      rw [hnm hex.choose_spec]
    apply hny
    apply Finset.mem_union_right
    have : ny.ground σ = ny.ground τ := by rw [ground_ny, ground_ny, τ1]
    rw [this]
    apply oneRound_mem hac
    rw [forall_pos hpos]
    refine ⟨?_, fun j => ?_, fun j => ?_, fun i j hij => ?_, fun v => ?_, fun v => ?_,
      fun v w hvw => ?_⟩
    · simpa [rx, Atom.ground, QTerm.ground, τ0] using r1
    · simpa [bc, Atom.ground, QTerm.ground, τ0] using r2 j
    · simpa [ac, Atom.ground, QTerm.ground, τ1] using inF _ (h3 j) (by simp [ac, Atom.ground])
    · simpa [ec, Atom.ground, QTerm.ground] using r4 i j hij
    · simpa [bu, bc, Atom.ground, QTerm.ground, τ0, τv] using r2 (χ v)
    · simpa [au, ac, Atom.ground, QTerm.ground, τ1, τv] using
        inF _ (h3 (χ v)) (by simp [ac, Atom.ground])
    · simpa [eu, ec, Atom.ground, QTerm.ground, τv] using r4 _ _ (hχ v w hvw)

/-- First copy of the body in the counterexample query. -/
def σ₁ : ℕ → QTerm := fun k => .var (2 * k)
/-- Second copy of the body in the counterexample query, glued to the first one at `y`. -/
def σ₂ : ℕ → QTerm := fun k => if k = 0 then .var 2 else .var (2 * k + 1)

/-- The counterexample query: two copies of the body glued along `y = x'`, the second without
its `R`-atom, and the negation of the `R`-atom derived in two rounds. -/
def cex (q : Query) : Query :=
  ⟨q.pos.map (·.subst σ₁) ++ (q.pos.filter (fun p => p.pred ≠ 0)).map (·.subst σ₂),
    [ny.subst σ₂]⟩

theorem mem_cex_pos {q : Query} {α : Atom QTerm} :
    α ∈ (cex q).pos ↔ (∃ p ∈ q.pos, α = p.subst σ₁) ∨
      (∃ p ∈ q.pos, p.pred ≠ 0 ∧ α = p.subst σ₂) := by
  simp only [cex, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨p, ⟨hp, hp0⟩, rfl⟩)
    · exact Or.inl ⟨p, hp, rfl⟩
    · exact Or.inr ⟨p, hp, hp0, rfl⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, hp0, rfl⟩)
    · exact Or.inl ⟨p, hp, rfl⟩
    · exact Or.inr ⟨p, ⟨hp, hp0⟩, rfl⟩

theorem not_ht_of_not_col (hnm2 : ∀ v, 2 ≤ nm v) {q : Query}
    (hpos : ∀ α, α ∈ q.pos ↔ InS adj nm α) (hneg : ∀ α, α ∈ q.neg ↔ α = ny)
    (hcol : ¬ ∃ χ : V → Fin 3, ∀ v w, adj v w → χ v ≠ χ w) : ¬ SatisfiesHomTheorem q := by
  classical
  intro hht
  have hnz : ∀ v, nm v ≠ 0 := fun v => by have := hnm2 v; omega
  have hac : ac 0 ∈ q.pos := (hpos _).mpr (Or.inr (Or.inr (Or.inl ⟨0, rfl⟩)))
  have hrx : rx ∈ q.pos := (hpos _).mpr (Or.inl rfl)
  have hn1 : ny.subst σ₂ = ⟨0, [.var 3]⟩ := rfl
  have hsafe : InCQ1Neg (cex q) := by
    refine ⟨fun n hn v hv => ?_, by simp [cex]⟩
    simp only [cex, List.mem_singleton] at hn
    subst hn
    rw [hn1] at hv
    simp only [List.mem_singleton, QTerm.var.injEq] at hv
    subst hv
    exact ⟨(ac 0).subst σ₂, mem_cex_pos.mpr (Or.inr ⟨_, hac, by simp [ac], rfl⟩),
      by simp [ac, Atom.subst, QTerm.subst, σ₂]⟩
  have hcont : Contained (cex q) q := by
    rintro D ⟨τ, hτp, hτn⟩
    have hτn' : (ny.subst σ₂).ground τ ∉ D := hτn _ (List.mem_singleton_self _)
    by_cases hb : (⟨0, [τ 2]⟩ : Atom GTerm) ∈ D
    · refine ⟨fun k => (σ₂ k).ground τ, fun p hp => ?_, fun n hn => ?_⟩
      · rw [← ground_subst]
        by_cases hp0 : p.pred = 0
        · obtain rfl : p = rx := by
            rcases (hpos p).mp hp with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, -, rfl⟩ | ⟨v, rfl⟩ |
              ⟨v, rfl⟩ | ⟨v, w, -, rfl⟩ <;> simp_all [bc, ac, ec, bu, au, eu]
          exact hb
        · exact hτp _ (mem_cex_pos.mpr (Or.inr ⟨p, hp, hp0, rfl⟩))
      · rw [(hneg n).mp hn, ← ground_subst]
        exact hτn'
    · refine ⟨fun k => (σ₁ k).ground τ, fun p hp => ?_, fun n hn => ?_⟩
      · rw [← ground_subst]
        exact hτp _ (mem_cex_pos.mpr (Or.inl ⟨p, hp, rfl⟩))
      · rw [(hneg n).mp hn, ← ground_subst]
        exact hb
  have hnc : ¬ ∃ P k, Problem.Hom (contradictionQuery P k) (cex q) := by
    rintro ⟨P, k, σ, hp, hn⟩
    have h1 := hp _ (List.mem_singleton_self _)
    have h2 := hn _ (List.mem_singleton_self _)
    simp only [cex, List.mem_singleton] at h2
    rw [h2, hn1] at h1
    rcases mem_cex_pos.mp h1 with ⟨p, hp, he⟩ | ⟨p, hp, hp0, he⟩
    · rcases (hpos p).mp hp with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, -, rfl⟩ | ⟨v, rfl⟩ |
        ⟨v, rfl⟩ | ⟨v, w, -, rfl⟩ <;>
        simp [rx, bc, ac, ec, bu, au, eu, Atom.subst, QTerm.subst, σ₁] at he
    · rcases (hpos p).mp hp with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, -, rfl⟩ | ⟨v, rfl⟩ |
        ⟨v, rfl⟩ | ⟨v, w, -, rfl⟩ <;>
        simp [rx, bc, ac, ec, bu, au, eu, Atom.subst, QTerm.subst, σ₂] at he hp0
  have hnh : ¬ Problem.Hom q (cex q) := by
    rintro ⟨σ, hp, hn⟩
    have e1 := hn ny ((hneg ny).mpr rfl)
    simp only [cex, List.mem_singleton, ny, Atom.subst, List.map, QTerm.subst,
      Atom.mk.injEq, List.cons.injEq, and_true, true_and] at e1
    replace e1 : σ 1 = .var 3 := by rw [e1]; rfl
    rw [forall_pos hpos] at hp
    obtain ⟨p1, -, -, p4, p5, p6, p7⟩ := hp
    -- `σ x = a`
    have e0 : σ 0 = .var 0 := by
      rcases mem_cex_pos.mp p1 with ⟨p, hp, he⟩ | ⟨p, hp, hp0, he⟩
      · rcases (hpos p).mp hp with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, -, rfl⟩ | ⟨v, rfl⟩ |
          ⟨v, rfl⟩ | ⟨v, w, -, rfl⟩ <;>
          simp [rx, bc, ac, ec, bu, au, eu, Atom.subst, QTerm.subst, σ₁] at he ⊢ <;> exact he
      · rcases (hpos p).mp hp with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, -, rfl⟩ | ⟨v, rfl⟩ |
          ⟨v, rfl⟩ | ⟨v, w, -, rfl⟩ <;>
          simp [rx, bc, ac, ec, bu, au, eu, Atom.subst, QTerm.subst, σ₂] at he hp0
    -- every `u_v` goes to a constant
    have hu : ∀ v, ∃ j : Fin 3, σ (nm v) = .cst j.val := by
      intro v
      have hb := p5 v
      have ha := p6 v
      rcases mem_cex_pos.mp ha with ⟨p, hp, he⟩ | ⟨p, hp, hp0, he⟩
      · rcases (hpos p).mp hp with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, -, rfl⟩ | ⟨w, rfl⟩ |
          ⟨w, rfl⟩ | ⟨w, w', -, rfl⟩ <;>
          simp [rx, bc, ac, ec, bu, au, eu, Atom.subst, QTerm.subst, σ₁, e1] at he
      · rcases (hpos p).mp hp with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, -, rfl⟩ | ⟨w, rfl⟩ |
          ⟨w, rfl⟩ | ⟨w, w', -, rfl⟩ <;>
          simp [rx, bc, ac, ec, bu, au, eu, Atom.subst, QTerm.subst, σ₂, e1, hnz] at he hp0
        · exact ⟨j, he⟩
        · -- `σ u_v` is an odd variable; it must also be an even one or a constant
          exfalso
          rcases mem_cex_pos.mp hb with ⟨p, hp, he'⟩ | ⟨p, hp, hp0', he'⟩
          · rcases (hpos p).mp hp with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, -, rfl⟩ | ⟨w'', rfl⟩ |
              ⟨w'', rfl⟩ | ⟨w'', w', -, rfl⟩ <;>
              simp [rx, bc, ac, ec, bu, au, eu, Atom.subst, QTerm.subst, σ₁, e0, he, hnz] at he'
            have := hnm2 w
            omega
          · rcases (hpos p).mp hp with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, -, rfl⟩ | ⟨w'', rfl⟩ |
              ⟨w'', rfl⟩ | ⟨w'', w', -, rfl⟩ <;>
              simp [rx, bc, ac, ec, bu, au, eu, Atom.subst, QTerm.subst, σ₂, e0, he, hnz] at he' hp0'
    choose χ hχ using hu
    apply hcol
    refine ⟨χ, fun v w hvw heq => ?_⟩
    have he := p7 v w hvw
    rcases mem_cex_pos.mp he with ⟨p, hp, he⟩ | ⟨p, hp, hp0, he⟩
    · rcases (hpos p).mp hp with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨w'', rfl⟩ |
        ⟨w'', rfl⟩ | ⟨w'', w', -, rfl⟩ <;>
        simp [rx, bc, ac, ec, bu, au, eu, Atom.subst, QTerm.subst, σ₁, hχ] at he
      apply hij
      apply Fin.ext
      rw [← he.1, ← he.2, heq]
    · rcases (hpos p).mp hp with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨w'', rfl⟩ |
        ⟨w'', rfl⟩ | ⟨w'', w', -, rfl⟩ <;>
        simp [rx, bc, ac, ec, bu, au, eu, Atom.subst, QTerm.subst, σ₂, hχ, hnz] at he hp0
      apply hij
      apply Fin.ext
      rw [← he.1, ← he.2, heq]
  have := (hht (cex q) hsafe).mp hcont
  rcases this with h | h
  · exact hnh h
  · exact hnc h

/-- The query of a graph is in `CQ¹¬_HT` exactly when the graph is 3-colorable. -/
theorem isYes_iff (hnm : nm.Injective) (hnm2 : ∀ v, 2 ≤ nm v) {q : Query}
    (hpos : ∀ α, α ∈ q.pos ↔ InS adj nm α) (hneg : q.neg = [ny]) :
    IsYes q ↔ ∃ χ : V → Fin 3, ∀ v w, adj v w → χ v ≠ χ w := by
  have hneg' : ∀ α, α ∈ q.neg ↔ α = ny := by simp [hneg]
  have hac : ac 0 ∈ q.pos := (hpos _).mpr (Or.inr (Or.inr (Or.inl ⟨0, rfl⟩)))
  constructor
  · rintro ⟨-, h⟩
    by_contra hc
    exact not_ht_of_not_col hnm2 hpos hneg' hc h
  · rintro ⟨χ, hχ⟩
    refine ⟨⟨fun n hn v hv => ?_, by simp [hneg]⟩, ?_⟩
    · rw [(hneg' n).mp hn] at hv
      simp only [ny, List.mem_singleton, QTerm.var.injEq] at hv
      subst hv
      exact ⟨_, hac, by simp [ac]⟩
    · exact ht_of_closed q ny hneg' (oneRound q) (fun F a h => mem_oneRound h)
        (closed_of_col hnm hnm2 hpos hneg' χ hχ)

end Thm27
