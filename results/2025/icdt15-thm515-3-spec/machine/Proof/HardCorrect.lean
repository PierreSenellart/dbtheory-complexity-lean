import Proof.HardRed

/-!
# Correctness of the reduction
-/

namespace Hard

open Problem Cslib.Logic.PL Cslib.Complexity

lemma map_eq_unary {f : Atom} {h : ℕ → ℕ} {r e : ℕ} (H : f.map h = ⟨r, [e]⟩) :
    ∃ u, f = ⟨r, [u]⟩ ∧ h u = e := by
  obtain ⟨fr, fa⟩ := f
  simp only [Atom.map, Atom.mk.injEq] at H
  obtain ⟨rfl, H⟩ := H
  obtain ⟨u, rfl, hu⟩ : ∃ u, fa = [u] ∧ h u = e := by
    match fa, H with
    | [u], H => exact ⟨u, rfl, by simpa using H⟩
  exact ⟨u, rfl, hu⟩

lemma elem_div_two_mod (t c : ℕ) (hc : c ≤ 1) : elem t c / 2 % 2 = c := by
  unfold elem; omega

/-- In `Pv`, an atom whose relation is that of a gate is mapped into one of the two copies. -/
lemma Pv_gate_copy {p : PrenexQBF} {v : ℕ} {f : Atom} {h : ℕ → ℕ} {i : ℕ}
    (hrel : f.rel = relNode i) (hf : f.map h ∈ (Pv p v).facts) :
    ∃ c ≤ 1, ∀ u ∈ f.args, h u / 2 % 2 = c := by
  have hstruct : ∀ c ≤ 1, f.map h ∈ struct p c → ∀ u ∈ f.args, h u / 2 % 2 = c := by
    intro c hc hs u hu
    rcases mem_struct.1 hs with ⟨y, -, hy⟩ | hy
    · have : h u ∈ (y.2.map fun t => elem t c).args := by
        rw [← hy]; exact List.mem_map_of_mem hu
      simp only [Atom.map_args, List.mem_map] at this
      obtain ⟨t, -, ht⟩ := this
      rw [← ht]; exact elem_div_two_mod t c hc
    · have := congrArg Atom.rel hy
      simp only [Atom.map_rel, hrel] at this
      exact absurd this (relNode_ne i)
  rcases mem_Pv.1 hf with hs | hs | ⟨u, -, hu⟩ | hg
  · exact ⟨0, by omega, hstruct 0 (by omega) hs⟩
  · exact ⟨1, le_rfl, hstruct 1 le_rfl hs⟩
  · exfalso
    have hm := relNode_mod i
    rcases hu with ⟨-, e | e⟩ | ⟨-, e | e | e | e⟩ <;>
    · have := congrArg Atom.rel e
      simp only [Atom.map_rel, hrel, forceT, forceF] at this
      rw [this] at hm
      first | (have := relT_mod u; omega) | (have := relF_mod u; omega)
  · exfalso
    obtain ⟨j, -, e⟩ := mem_gadPos.1 hg
    have := congrArg Atom.rel e
    simp only [Atom.map_rel, hrel] at this
    have h1 := relNode_mod i; have h2 := relA_mod j; rw [this] at h1; omega

/-- **Key lemma.** If the formula is true, every small set of atoms that maps into all positive
examples also maps into the negative example. -/
theorem key {p : PrenexQBF} (hqf : p.matrix.QuantifierFree) (hT : Truth p) (C : Finset Atom)
    (hC : C.card ≤ dd p)
    (h0 : ∃ h, ∀ f ∈ C, f.map h ∈ (P0 p).facts)
    (hv : ∀ v ∈ XV p, ∃ h, ∀ f ∈ C, f.map h ∈ (Pv p v).facts) :
    ∃ g, ∀ f ∈ C, f.map g ∈ (Nex p).facts := by
  classical
  obtain ⟨h0, hh0⟩ := h0
  choose hvf hhv using hv
  let β : (ℕ → Bool) → ℕ → Bool := fun α => Classical.choose (hT α)
  let Sg : (ℕ → Bool) → ℕ → Bool := fun α v => if v ∈ XV p then α v else β α v
  have hSg : ∀ α, p.matrix.eval (Sg α) = true := fun α => Classical.choose_spec (hT α)
  let V : (ℕ → Bool) → ℕ → Bool := fun α => Classical.choose (exists_val (Sg α) hqf 0)
  have hV : ∀ α, (∀ v, V α (2 * v + 1) = Sg α v) ∧ V α (2 * 0) = p.matrix.eval (Sg α) ∧
      ∀ x ∈ gateList p.matrix 0, x.2.map (fun t => elem t (bitN (V α t))) ∈ evalFacts x :=
    fun α => Classical.choose_spec (exists_val (Sg α) hqf 0)
  let αu : ℕ → ℕ → Bool := fun u v =>
    if hv : v ∈ XV p then decide (hvf v hv u / 2 % 2 = 0) else false
  have hjsel : ∀ u, ∃ j, j ≤ dd p ∧ (⟨relA j, [u]⟩ : Atom) ∉ C := by
    intro u
    by_contra H
    push Not at H
    have hsub : ((List.range (dd p + 1)).map (fun j => (⟨relA j, [u]⟩ : Atom))).toFinset ⊆ C := by
      intro f hf
      simp only [List.mem_toFinset, List.mem_map, List.mem_range] at hf
      obtain ⟨j, hj, rfl⟩ := hf
      exact H j (by omega)
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup] at hcard
    · simp at hcard; omega
    · refine List.Nodup.map (fun i j h => ?_) List.nodup_range
      simp only [Atom.mk.injEq, and_true] at h
      exact relA_inj h
  let jsel : ℕ → ℕ := fun u => Classical.choose (hjsel u)
  have hjs : ∀ u, jsel u ≤ dd p ∧ (⟨relA (jsel u), [u]⟩ : Atom) ∉ C :=
    fun u => Classical.choose_spec (hjsel u)
  let g : ℕ → ℕ := fun u => if h0 u % 2 = 1 then gad (jsel u) else
    elem (h0 u / 4) (bitN (V (αu u) (h0 u / 4)))
  refine ⟨g, fun f hf => ?_⟩
  have hf0 := hh0 f hf
  rcases mem_P0.1 hf0 with hs | ⟨v, hvX, hTf | hFf⟩ | hgad
  · rcases mem_struct.1 hs with ⟨x, hx, hfx⟩ | hroot
    · -- a gate atom
      obtain ⟨i, hi⟩ := gates_rel hx
      have hrel : f.rel = x.2.rel := by
        have := congrArg Atom.rel hfx; simpa using this
      have hargs : f.args.map h0 = x.2.args.map (fun t => elem t 0) := by
        have := congrArg Atom.args hfx; simpa using this
      -- the copy bits agree on the arguments
      have hcopy : ∀ u ∈ f.args, ∀ u' ∈ f.args, αu u = αu u' := by
        intro u hu u' hu'
        funext w
        simp only [αu]
        split_ifs with hw
        · obtain ⟨c, -, hc⟩ := Pv_gate_copy (hrel.trans hi) (hhv w hw f hf)
          rw [hc u hu, hc u' hu']
        · rfl
      let α := αu (f.args.headD 0)
      have hαu : ∀ u ∈ f.args, αu u = α := by
        intro u hu
        apply hcopy u hu
        cases hfa : f.args with
        | nil => rw [hfa] at hu; simp at hu
        | cons a l => simp
      have heq : f.map g = x.2.map (fun t => elem t (bitN (V α t))) := by
        have hfa : f.args.map g = x.2.args.map (fun t => elem t (bitN (V α t))) := by
          have : x.2.args.map (fun t => elem t (bitN (V α t))) =
              (x.2.args.map (fun t => elem t 0)).map
                (fun e => elem (e / 4) (bitN (V α (e / 4)))) := by
            simp only [List.map_map]
            refine List.map_congr_left fun t _ => ?_
            simp [elem]
          rw [this, ← hargs, List.map_map]
          refine List.map_congr_left fun u hu => ?_
          have hev : h0 u ∈ x.2.args.map (fun t => elem t 0) := by
            rw [← hargs]; exact List.mem_map_of_mem hu
          simp only [List.mem_map] at hev
          obtain ⟨t, -, ht⟩ := hev
          have hpar : ¬ h0 u % 2 = 1 := by rw [← ht]; unfold elem; omega
          simp only [Function.comp_apply, g, hpar, ite_false, hαu u hu]
        show (⟨f.rel, f.args.map g⟩ : Atom) = ⟨x.2.rel, x.2.args.map _⟩
        rw [hrel, hfa]
      rw [mem_Nex]
      refine .inl ⟨x, hx, ?_⟩
      rw [heq]
      exact (hV α).2.2 x hx
    · -- the root atom
      obtain ⟨u, rfl, hu⟩ := map_eq_unary hroot
      have hg : g u = elem 0 1 := by
        simp only [g, hu, elem, Nat.zero_mod, zero_ne_one, ite_false, Nat.zero_div]
        have := (hV (αu u)).2.1
        simp only [Nat.mul_zero] at this
        rw [this, hSg]; rfl
      rw [mem_Nex]
      refine .inr (.inl ?_)
      simp [Atom.map, hg]
  · -- a positive forcing atom
    obtain ⟨u, rfl, hu⟩ := map_eq_unary hTf
    have hPv := hhv v hvX _ hf
    have hcopy : hvf v hvX u = elem (2 * v + 1) 0 := by
      rcases mem_Pv.1 hPv with hs | hs | ⟨w, hw, hcase⟩ | hg
      · exfalso
        rcases mem_struct.1 hs with ⟨y, hy, e⟩ | e
        · obtain ⟨i, hi⟩ := gates_rel hy
          have := congrArg Atom.rel e; simp only [Atom.map_rel, hi] at this
          have h1 := relNode_mod i; have h2 := relT_mod v; rw [← this] at h1; omega
        · have := congrArg Atom.rel e; simp only [Atom.map_rel] at this
          have h2 := relT_mod v; rw [this] at h2; simp [relRoot] at h2
      · exfalso
        rcases mem_struct.1 hs with ⟨y, hy, e⟩ | e
        · obtain ⟨i, hi⟩ := gates_rel hy
          have := congrArg Atom.rel e; simp only [Atom.map_rel, hi] at this
          have h1 := relNode_mod i; have h2 := relT_mod v; rw [← this] at h1; omega
        · have := congrArg Atom.rel e; simp only [Atom.map_rel] at this
          have h2 := relT_mod v; rw [this] at h2; simp [relRoot] at h2
      · rcases hcase with ⟨rfl, e | e⟩ | ⟨hwv, e | e | e | e⟩
        · simpa [Atom.map, forceT] using e
        · exfalso; have := congrArg Atom.rel e; simp only [Atom.map_rel, forceF] at this
          have h1 := relT_mod w; have h2 := relF_mod w; rw [this] at h1; omega
        · exfalso; have := congrArg Atom.rel e; simp only [Atom.map_rel, forceT] at this
          exact hwv (relT_inj this).symm
        · exfalso; have := congrArg Atom.rel e; simp only [Atom.map_rel, forceF] at this
          have h1 := relT_mod v; have h2 := relF_mod w; rw [this] at h1; omega
        · exfalso; have := congrArg Atom.rel e; simp only [Atom.map_rel, forceT] at this
          exact hwv (relT_inj this).symm
        · exfalso; have := congrArg Atom.rel e; simp only [Atom.map_rel, forceF] at this
          have h1 := relT_mod v; have h2 := relF_mod w; rw [this] at h1; omega
      · exfalso
        obtain ⟨j, -, e⟩ := mem_gadPos.1 hg
        have := congrArg Atom.rel e; simp only [Atom.map_rel] at this
        have h1 := relT_mod v; have h2 := relA_mod j; rw [this] at h1; omega
    have hα : αu u v = true := by
      simp only [αu, hvX, dite_true, hcopy, elem_div_two_mod _ 0 (by omega), decide_true]
    have hg : g u = elem (2 * v + 1) 1 := by
      have hpar : ¬ h0 u % 2 = 1 := by rw [hu]; unfold elem; omega
      have hdiv : h0 u / 4 = 2 * v + 1 := by rw [hu]; unfold elem; omega
      simp only [g, hpar, ite_false, hdiv]
      rw [(hV (αu u)).1 v]
      simp [Sg, hvX, hα]
    rw [mem_Nex]
    refine .inr (.inr (.inl ⟨v, hvX, .inl ?_⟩))
    simp [Atom.map, hg, forceT]
  · -- a negative forcing atom
    obtain ⟨u, rfl, hu⟩ := map_eq_unary hFf
    have hPv := hhv v hvX _ hf
    have hcopy : hvf v hvX u = elem (2 * v + 1) 1 := by
      rcases mem_Pv.1 hPv with hs | hs | ⟨w, hw, hcase⟩ | hg
      · exfalso
        rcases mem_struct.1 hs with ⟨y, hy, e⟩ | e
        · obtain ⟨i, hi⟩ := gates_rel hy
          have := congrArg Atom.rel e; simp only [Atom.map_rel, hi] at this
          have h1 := relNode_mod i; have h2 := relF_mod v; rw [← this] at h1; omega
        · have := congrArg Atom.rel e; simp only [Atom.map_rel] at this
          have h2 := relF_mod v; rw [this] at h2; simp [relRoot] at h2
      · exfalso
        rcases mem_struct.1 hs with ⟨y, hy, e⟩ | e
        · obtain ⟨i, hi⟩ := gates_rel hy
          have := congrArg Atom.rel e; simp only [Atom.map_rel, hi] at this
          have h1 := relNode_mod i; have h2 := relF_mod v; rw [← this] at h1; omega
        · have := congrArg Atom.rel e; simp only [Atom.map_rel] at this
          have h2 := relF_mod v; rw [this] at h2; simp [relRoot] at h2
      · rcases hcase with ⟨rfl, e | e⟩ | ⟨hwv, e | e | e | e⟩
        · exfalso; have := congrArg Atom.rel e; simp only [Atom.map_rel, forceT] at this
          have h1 := relF_mod w; have h2 := relT_mod w; rw [this] at h1; omega
        · simpa [Atom.map, forceF] using e
        · exfalso; have := congrArg Atom.rel e; simp only [Atom.map_rel, forceT] at this
          have h1 := relF_mod v; have h2 := relT_mod w; rw [this] at h1; omega
        · exfalso; have := congrArg Atom.rel e; simp only [Atom.map_rel, forceF] at this
          exact hwv (relF_inj this).symm
        · exfalso; have := congrArg Atom.rel e; simp only [Atom.map_rel, forceT] at this
          have h1 := relF_mod v; have h2 := relT_mod w; rw [this] at h1; omega
        · exfalso; have := congrArg Atom.rel e; simp only [Atom.map_rel, forceF] at this
          exact hwv (relF_inj this).symm
      · exfalso
        obtain ⟨j, -, e⟩ := mem_gadPos.1 hg
        have := congrArg Atom.rel e; simp only [Atom.map_rel] at this
        have h1 := relF_mod v; have h2 := relA_mod j; rw [this] at h1; omega
    have hα : αu u v = false := by
      simp only [αu, hvX, dite_true, hcopy, elem_div_two_mod _ 1 (by omega)]
      decide
    have hg : g u = elem (2 * v + 1) 0 := by
      have hpar : ¬ h0 u % 2 = 1 := by rw [hu]; unfold elem; omega
      have hdiv : h0 u / 4 = 2 * v + 1 := by rw [hu]; unfold elem; omega
      simp only [g, hpar, ite_false, hdiv]
      rw [(hV (αu u)).1 v]
      simp [Sg, hvX, hα]
    rw [mem_Nex]
    refine .inr (.inr (.inl ⟨v, hvX, .inr ?_⟩))
    simp [Atom.map, hg, forceF]
  · -- a gadget atom
    obtain ⟨j, hj, e⟩ := mem_gadPos.1 hgad
    obtain ⟨u, rfl, hu⟩ := map_eq_unary e
    have hg : g u = gad (jsel u) := by
      have hpar : h0 u % 2 = 1 := by rw [hu]; simp [gad]
      simp only [g, hpar, ite_true]
    rw [mem_Nex]
    refine .inr (.inr (.inr (mem_gadNeg.2 ⟨jsel u, (hjs u).1, j, hj, ?_, by simp [Atom.map, hg]⟩)))
    rintro rfl
    exact (hjs u).2 hf

/-! ### Well-formedness of the produced instance -/

/-- The arity of a relation symbol in the produced instance. -/
def arOf (p : PrenexQBF) (r : ℕ) : ℕ :=
  if r % 4 = 0 ∧ r ≠ 0 then
    (((gates p).find? (fun x => x.2.rel == r)).map (fun x => x.2.args.length)).getD 1
  else 1

lemma arOf_gate {p : PrenexQBF} {x : QBF.Kind × Atom} (hx : x ∈ gates p) :
    arOf p x.2.rel = x.2.args.length := by
  obtain ⟨i, hi⟩ := gates_rel hx
  have hc : x.2.rel % 4 = 0 ∧ x.2.rel ≠ 0 := by rw [hi]; exact ⟨relNode_mod i, relNode_ne i⟩
  rw [arOf, if_pos hc]
  obtain ⟨y, hy⟩ : ∃ y, (gates p).find? (fun x' => x'.2.rel == x.2.rel) = some y := by
    rw [← Option.isSome_iff_exists, List.find?_isSome]
    exact ⟨x, hx, by simp⟩
  have hym := List.mem_of_find?_eq_some hy
  have hyr := List.find?_some hy
  simp only [beq_iff_eq] at hyr
  rw [hy, gates_inj hym hx hyr]
  rfl

lemma arOf_one {p : PrenexQBF} {r : ℕ} (h : r % 4 ≠ 0 ∨ r = 0) : arOf p r = 1 := by
  rw [arOf, if_neg]; omega

lemma arOf_relT (p : PrenexQBF) (v : ℕ) : arOf p (relT v) = 1 :=
  arOf_one (.inl (by rw [relT_mod]; omega))
lemma arOf_relF (p : PrenexQBF) (v : ℕ) : arOf p (relF v) = 1 :=
  arOf_one (.inl (by rw [relF_mod]; omega))
lemma arOf_relA (p : PrenexQBF) (v : ℕ) : arOf p (relA v) = 1 :=
  arOf_one (.inl (by rw [relA_mod]; omega))
lemma arOf_relRoot (p : PrenexQBF) : arOf p relRoot = 1 := arOf_one (.inr rfl)

lemma allAtoms_arity (p : PrenexQBF) :
    ∀ f ∈ allAtoms (red p), f.args.length = arOf p f.rel := by
  intro f hf
  simp only [allAtoms, red, emptyQ, List.nil_append, List.mem_append, List.mem_flatMap,
    List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hf
  have hstruct : ∀ c, f ∈ struct p c → f.args.length = arOf p f.rel := by
    intro c hs
    rcases mem_struct.1 hs with ⟨x, hx, rfl⟩ | rfl
    · simp [arOf_gate hx]
    · simp [arOf_relRoot]
  have hforce : ∀ v c, (f = forceT v c ∨ f = forceF v c) → f.args.length = arOf p f.rel := by
    rintro v c (rfl | rfl)
    · simp [forceT, arOf_relT]
    · simp [forceF, arOf_relF]
  have hgadp : f ∈ gadPos p → f.args.length = arOf p f.rel := by
    intro hg
    obtain ⟨j, -, rfl⟩ := mem_gadPos.1 hg
    simp [arOf_relA]
  rcases hf with hc | ⟨e, he, hfe⟩
  · simp only [candQ, List.mem_map, List.mem_range] at hc
    obtain ⟨j, -, rfl⟩ := hc
    simp [arOf_relA]
  · rcases he with (rfl | ⟨v, -, rfl⟩) | rfl
    · rcases mem_P0.1 hfe with hs | ⟨v, -, hv⟩ | hg
      · exact hstruct 0 hs
      · exact hforce v 0 hv
      · exact hgadp hg
    · rcases mem_Pv.1 hfe with hs | hs | ⟨u, -, hu⟩ | hg
      · exact hstruct 0 hs
      · exact hstruct 1 hs
      · rcases hu with ⟨-, h | h⟩ | ⟨-, h | h | h | h⟩
        · exact hforce u 0 (.inl h)
        · exact hforce u 1 (.inr h)
        · exact hforce u 0 (.inl h)
        · exact hforce u 0 (.inr h)
        · exact hforce u 1 (.inl h)
        · exact hforce u 1 (.inr h)
      · exact hgadp hg
    · rcases mem_Nex.1 hfe with ⟨x, hx, hfx⟩ | rfl | ⟨v, -, hv⟩ | hg
      · have := evalFacts_shape x ⟨_, _, hx⟩ f hfx
        rw [this.1, this.2, arOf_gate hx]
      · simp [arOf_relRoot]
      · rcases hv with h | h
        · exact hforce v 1 (.inl h)
        · exact hforce v 0 (.inr h)
      · obtain ⟨j, -, k, -, -, rfl⟩ := mem_gadNeg.1 hg
        simp [arOf_relA]

theorem wellFormed_red (p : PrenexQBF) : WellFormed (red p) := by
  refine ⟨fun x hx => by simp [red, emptyQ] at hx, List.nodup_nil, fun x hx => by
    simp [red, candQ] at hx, List.nodup_nil, rfl, ?_, ?_⟩
  · intro e he
    simp only [red, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      List.not_mem_nil, or_false] at he
    rcases he with rfl | ⟨v, -, rfl⟩ | rfl <;> rfl
  · intro f hf g hg e
    rw [allAtoms_arity p f hf, allAtoms_arity p g hg, e]

/-! ### The candidate -/

lemma schema_sig_P0 {p : PrenexQBF} {f : Atom} (hf : f ∈ (P0 p).facts) :
    f.sig ∈ schema (red p).query (red p).pos (red p).neg := by
  simp only [schema, red, List.mem_append, List.mem_flatMap, List.mem_map]
  exact .inr ⟨P0 p, by simp, f, hf, rfl⟩

lemma accepts_of_map {q : CQ} (hq : q.head = []) {e : DataExample} (he : e.tuple = [])
    (h : ℕ → ℕ) (H : ∀ f ∈ q.body, f.map h ∈ e.facts) : q.Accepts e := by
  rw [CQ.accepts_iff]
  refine ⟨h, fun f hf => ?_, by simp [hq, he]⟩
  simp only [CQ.canonFacts, List.mem_toFinset] at hf ⊢
  exact H f hf

lemma containedIn_emptyQ (r : CQ) (hr : r.head = []) : r.ContainedIn emptyQ := by
  rw [CQ.containedIn_iff]
  exact ⟨id, fun f hf => by simp [emptyQ, CQ.canonFacts] at hf, by simp [emptyQ, hr]⟩

lemma candQ_specCandidate (p : PrenexQBF) :
    SpecCandidate (red p).query (red p).pos (red p).neg (red p).candidate := by
  refine ⟨⟨rfl, List.nodup_nil, fun x hx => by simp [red, candQ] at hx, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro f hf
    simp only [red, candQ, List.mem_map, List.mem_range] at hf
    obtain ⟨j, hj, rfl⟩ := hf
    have : (⟨relA j, [gad 0]⟩ : Atom) ∈ (P0 p).facts :=
      mem_P0.2 (.inr (.inr (mem_gadPos.2 ⟨j, by omega, rfl⟩)))
    simpa [Atom.sig] using schema_sig_P0 this
  · intro e he
    have hgad : ∀ f ∈ (candQ p).body, f.map (fun _ => gad 0) ∈ gadPos p := by
      intro f hf
      simp only [candQ, List.mem_map, List.mem_range] at hf
      obtain ⟨j, hj, rfl⟩ := hf
      exact mem_gadPos.2 ⟨j, by omega, by simp [Atom.map]⟩
    simp only [red, List.mem_cons, List.mem_map] at he
    rcases he with rfl | ⟨v, -, rfl⟩
    · exact accepts_of_map rfl rfl _ fun f hf => mem_P0.2 (.inr (.inr (hgad f hf)))
    · exact accepts_of_map rfl rfl _ fun f hf => mem_Pv.2 (.inr (.inr (.inr (hgad f hf))))
  · intro e he hacc
    simp only [red, List.mem_singleton] at he
    subst he
    rw [CQ.accepts_iff] at hacc
    obtain ⟨h, hh, -⟩ := hacc
    -- all the atoms `A_j(0)` would go to one element
    have hall : ∀ j ≤ dd p, (⟨relA j, [h 0]⟩ : Atom) ∈ (Nex p).facts := by
      intro j hj
      have := hh ⟨relA j, [0]⟩ (by
        simp only [red, candQ, CQ.canonFacts, List.mem_toFinset, List.mem_map, List.mem_range]
        exact ⟨j, by omega, rfl⟩)
      simpa [Atom.map] using this
    have hel : ∀ j ≤ dd p, ∃ j' ≤ dd p, j ≠ j' ∧ h 0 = gad j' := by
      intro j hj
      rcases mem_Nex.1 (hall j hj) with ⟨x, hx, hfx⟩ | e | ⟨v, -, e | e⟩ | hg
      · exfalso
        obtain ⟨i, hi⟩ := gates_rel hx
        have := evalFacts_rel hx hfx
        simp only at this; rw [hi] at this
        have h1 := relA_mod j; rw [this] at h1; have := relNode_mod i; omega
      · exfalso; have := congrArg Atom.rel e; simp [relRoot] at this
        have := relA_mod j; omega
      · exfalso; have := congrArg Atom.rel e; simp [forceT] at this
        have h1 := relA_mod j; rw [this] at h1; have := relT_mod v; omega
      · exfalso; have := congrArg Atom.rel e; simp [forceF] at this
        have h1 := relA_mod j; rw [this] at h1; have := relF_mod v; omega
      · obtain ⟨j', hj', k, -, hkj, e⟩ := mem_gadNeg.1 hg
        simp only [Atom.mk.injEq, List.cons.injEq, and_true] at e
        obtain ⟨e1, e2⟩ := e
        have := relA_inj e1; subst this
        exact ⟨j', hj', hkj, e2⟩
    obtain ⟨j', hj', -, hh0⟩ := hel 0 (Nat.zero_le _)
    obtain ⟨j'', -, hne, hh0'⟩ := hel j' hj'
    rw [hh0] at hh0'
    exact hne (by simp [gad] at hh0'; omega)
  · exact containedIn_emptyQ _ rfl

/-! ### The competitor -/

lemma compQ_length {p : PrenexQBF} (hqf : p.matrix.QuantifierFree) (α : ℕ → Bool) :
    (compQ p α).body.length = dd p := by
  simp [compQ, skel, gates, dd, length_gateList hqf]
  omega

lemma compQ_specCandidate {p : PrenexQBF} (hqf : p.matrix.QuantifierFree) (α : ℕ → Bool)
    (hα : ∀ β : ℕ → Bool, p.matrix.eval (fun v => if v ∈ XV p then α v else β v) ≠ true) :
    SpecCandidate (red p).query (red p).pos (red p).neg (compQ p α) := by
  have hskel0 : ∀ c, ∀ f ∈ skel p, f.map (fun t => elem t c) ∈ struct p c :=
    fun c f hf => List.mem_map_of_mem hf
  refine ⟨⟨rfl, List.nodup_nil, fun x hx => by simp [compQ] at hx, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro f hf
    simp only [compQ, List.mem_append, List.mem_map] at hf
    rcases hf with hf | ⟨v, hv, rfl⟩
    · have := schema_sig_P0 (mem_P0.2 (.inl (hskel0 0 f hf)))
      simpa using this
    · split_ifs
      · have := schema_sig_P0 (mem_P0.2 (.inr (.inl ⟨v, hv, .inl rfl⟩)))
        simpa [forceT, Atom.sig] using this
      · have := schema_sig_P0 (mem_P0.2 (.inr (.inl ⟨v, hv, .inr rfl⟩)))
        simpa [forceF, Atom.sig] using this
  · intro e he
    simp only [red, List.mem_cons, List.mem_map] at he
    rcases he with rfl | ⟨v, hv, rfl⟩
    · refine accepts_of_map rfl rfl (fun t => elem t 0) fun f hf => ?_
      simp only [compQ, List.mem_append, List.mem_map] at hf
      rcases hf with hf | ⟨u, hu, rfl⟩
      · exact mem_P0.2 (.inl (hskel0 0 f hf))
      · split_ifs
        · exact mem_P0.2 (.inr (.inl ⟨u, hu, .inl rfl⟩))
        · exact mem_P0.2 (.inr (.inl ⟨u, hu, .inr rfl⟩))
    · let c := if α v then 0 else 1
      refine accepts_of_map rfl rfl (fun t => elem t c) fun f hf => ?_
      simp only [compQ, List.mem_append, List.mem_map] at hf
      rcases hf with hf | ⟨u, hu, rfl⟩
      · by_cases h : α v
        · exact mem_Pv.2 (.inl (by simpa [c, h] using hskel0 0 f hf))
        · exact mem_Pv.2 (.inr (.inl (by simpa [c, h] using hskel0 1 f hf)))
      · apply mem_Pv.2
        refine .inr (.inr (.inl ⟨u, hu, ?_⟩))
        by_cases huv : u = v
        · subst huv
          by_cases h : α u
          · exact .inl ⟨rfl, .inl (by simp [h, c, forceT, Atom.map])⟩
          · exact .inl ⟨rfl, .inr (by simp [h, c, forceF, Atom.map])⟩
        · refine .inr ⟨huv, ?_⟩
          by_cases h : α u <;> by_cases h' : α v <;>
            simp [h, h', c, forceT, forceF, Atom.map]
  · intro e he hacc
    simp only [red, List.mem_singleton] at he
    subst he
    rw [CQ.accepts_iff] at hacc
    obtain ⟨h, hh, -⟩ := hacc
    have hmem : ∀ f ∈ (compQ p α).body, f.map h ∈ (Nex p).facts := by
      intro f hf
      have := hh f (by simpa [CQ.canonFacts] using hf)
      simpa using this
    -- gates go to their own evaluation facts
    have hg : ∀ x ∈ gateList p.matrix 0, x.2.map h ∈ evalFacts x := by
      intro x hx
      have := hmem x.2 (by simp [compQ, skel]; exact .inl ⟨x.1, hx⟩)
      obtain ⟨i, hi⟩ := gates_rel hx
      rcases mem_Nex.1 this with ⟨y, hy, hfy⟩ | e | ⟨v, -, e | e⟩ | hg
      · have := evalFacts_rel hy hfy
        simp only [Atom.map_rel] at this
        obtain rfl := gates_inj hx hy this; exact hfy
      · exfalso; have := congrArg Atom.rel e; simp only [Atom.map_rel, hi] at this
        exact relNode_ne i this
      · exfalso; have := congrArg Atom.rel e; simp only [Atom.map_rel, hi, forceT] at this
        have h1 := relNode_mod i; rw [this] at h1; have := relT_mod v; omega
      · exfalso; have := congrArg Atom.rel e; simp only [Atom.map_rel, hi, forceF] at this
        have h1 := relNode_mod i; rw [this] at h1; have := relF_mod v; omega
      · exfalso; obtain ⟨j, -, k, -, -, e⟩ := mem_gadNeg.1 hg
        have := congrArg Atom.rel e; simp only [Atom.map_rel, hi] at this
        have h1 := relNode_mod i; rw [this] at h1; have := relA_mod k; omega
    have hroot := eval_of_map h hqf 0 hg
    have hr := hmem rootAtom (by simp [compQ, skel])
    have h00 : h 0 = elem 0 1 := by
      rcases mem_Nex.1 hr with ⟨y, hy, hfy⟩ | e | ⟨v, -, e | e⟩ | hg
      · exfalso; have := evalFacts_rel hy hfy
        obtain ⟨i, hi⟩ := gates_rel hy
        simp only [rootAtom, Atom.map_rel, hi] at this
        exact relNode_ne i this.symm
      · simpa [rootAtom, Atom.map] using e
      · exfalso; have := congrArg Atom.rel e; simp [rootAtom, forceT, relRoot, relT] at this
      · exfalso; have := congrArg Atom.rel e; simp [rootAtom, forceF, relRoot, relF] at this
      · exfalso; obtain ⟨j, -, k, -, -, e⟩ := mem_gadNeg.1 hg
        have := congrArg Atom.rel e; simp [rootAtom, relRoot, relA] at this
    simp only [Nat.mul_zero] at hroot
    rw [h00] at hroot
    have heval : p.matrix.eval (readσ h) = true :=
      ((elem_bitN_inj (b := true) (b' := p.matrix.eval (readσ h)) hroot).2).symm
    -- the universal variables are read as `α`
    have hread : ∀ v ∈ XV p, readσ h v = α v := by
      intro v hv
      by_cases hαv : α v
      · have := hmem ⟨relT v, [2 * v + 1]⟩ (by simp [compQ]; exact .inr ⟨v, hv, by simp [hαv]⟩)
        rcases mem_Nex.1 this with ⟨y, hy, hfy⟩ | e | ⟨w, -, e | e⟩ | hg
        · exfalso; have := evalFacts_rel hy hfy
          obtain ⟨i, hi⟩ := gates_rel hy
          simp only [Atom.map_rel, hi] at this
          have h1 := relNode_mod i; rw [← this] at h1; have := relT_mod v; omega
        · exfalso; have := congrArg Atom.rel e; simp [relRoot, relT] at this
        · simp only [forceT, Atom.map, List.map_cons, List.map_nil, Atom.mk.injEq,
            List.cons.injEq, and_true] at e
          rw [hαv, readσ]
          rw [e.2]; unfold elem; simp; omega
        · exfalso; have := congrArg Atom.rel e; simp [forceF] at this
          have h1 := relT_mod v; rw [this] at h1; have := relF_mod w; omega
        · exfalso; obtain ⟨j, -, k, -, -, e⟩ := mem_gadNeg.1 hg
          have := congrArg Atom.rel e; simp only [Atom.map_rel] at this
          have h1 := relT_mod v; rw [this] at h1; have := relA_mod k; omega
      · have := hmem ⟨relF v, [2 * v + 1]⟩ (by simp [compQ]; exact .inr ⟨v, hv, by simp [hαv]⟩)
        rcases mem_Nex.1 this with ⟨y, hy, hfy⟩ | e | ⟨w, -, e | e⟩ | hg
        · exfalso; have := evalFacts_rel hy hfy
          obtain ⟨i, hi⟩ := gates_rel hy
          simp only [Atom.map_rel, hi] at this
          have h1 := relNode_mod i; rw [← this] at h1; have := relF_mod v; omega
        · exfalso; have := congrArg Atom.rel e; simp [relRoot, relF] at this
        · exfalso; have := congrArg Atom.rel e; simp [forceT] at this
          have h1 := relF_mod v; rw [this] at h1; have := relT_mod w; omega
        · simp only [forceF, Atom.map, List.map_cons, List.map_nil, Atom.mk.injEq,
            List.cons.injEq, and_true] at e
          simp only [Bool.not_eq_true] at hαv
          rw [hαv, readσ]
          rw [e.2]; unfold elem; simp; omega
        · exfalso; obtain ⟨j, -, k, -, -, e⟩ := mem_gadNeg.1 hg
          have := congrArg Atom.rel e; simp only [Atom.map_rel] at this
          have h1 := relF_mod v; rw [this] at h1; have := relA_mod k; omega
    apply hα (readσ h)
    rw [← heval]
    congr 1
    funext v
    split_ifs with hv
    · exact (hread v hv).symm
    · rfl
  · exact containedIn_emptyQ _ rfl

/-! ### Correctness -/

theorem red_correct {p : PrenexQBF} (hp : p.WellFormed 2) : IsYes (red p) ↔ Truth p := by
  have hqf := hp.2.1
  constructor
  · intro hY
    by_contra hT
    simp only [Truth, not_forall, not_exists] at hT
    obtain ⟨α, hα⟩ := hT
    apply hY.2.2
    refine ⟨compQ p α, compQ_specCandidate hqf α hα, ?_⟩
    have h1 := editDist_empty_le (r := compQ p α) rfl
    rw [compQ_length hqf] at h1
    have h2 := editDist_candQ p
    simp only [EditPrec, EditPreceq, red]
    omega
  · intro hT
    refine ⟨wellFormed_red p, candQ_specCandidate p, ?_⟩
    rintro ⟨r, ⟨hL, hfit, -⟩, hprec⟩
    have hr : r.head = [] := List.eq_nil_of_length_eq_zero hL.1
    have hlt : editDist emptyQ r < dd p + 1 := by
      have := editDist_candQ p
      simp only [EditPrec, EditPreceq, red] at hprec
      omega
    obtain ⟨C, hC, hcard⟩ := exists_core_of_editDist_empty_lt hr hlt
    have hmap : ∀ e ∈ (red p).pos, ∃ h, ∀ f ∈ C, f.map h ∈ e.facts := by
      intro e he
      obtain ⟨h, hh, -⟩ := (CQ.accepts_iff _ _).1 (hfit.1 e he)
      exact ⟨h, fun f hf => by simpa using hh f (hC.1 hf)⟩
    obtain ⟨g, hg⟩ := key hqf hT C (by omega) (hmap _ (by simp [red]))
      (fun v hv => hmap _ (by simp [red]; exact .inr ⟨v, hv, rfl⟩))
    apply hfit.2 (Nex p) (by simp [red])
    rw [CQ.accepts_iff]
    obtain ⟨k, hk⟩ := hC.2.2.1
    refine ⟨g ∘ k, ?_⟩
    have hg' : IsHom g C [] (Nex p).facts.toFinset (Nex p).tuple :=
      ⟨fun f hf => by simpa using hg f hf, rfl⟩
    rw [hr]
    exact hg'.comp hk

end Hard
