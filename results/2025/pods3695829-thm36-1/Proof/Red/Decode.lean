import Proof.Red.Inst

/-!
# Decoding the points of the interpreted structure

Under an injective naming `ν`, the canonical points of the interpreted structure are in
bijection with the objects of the ground hypergraph of the instance read through `ν`:
hyperedges, ports, nodes (intensional facts) and facts.
-/

set_option linter.unusedSectionVars false

namespace Proof.Red

open FirstOrder Language Structure DescriptiveComplexity Problem

variable {q : Param} {A : Type} [(Spec.L q).Structure A] [LinearOrder A] [Finite A] [Nonempty A]

/-! ### Bounds on the program -/

theorem varsOf_length_le (σ : Rule) :
    (varsOf σ).length ≤ σ.head.args.length + (σ.body.map (·.args.length)).sum := by
  unfold varsOf
  refine (List.dedup_sublist _).length_le.trans ?_
  simp [List.length_flatMap]

theorem rule_size_le {σ : Rule} (hσ : σ ∈ q.query.prog) :
    σ.head.args.length + (σ.body.map (·.args.length)).sum ≤ progSize q := by
  unfold progSize
  exact List.le_sum_of_mem (List.mem_map_of_mem hσ)

theorem nvar_lt (i : Fin q.query.prog.length) : nvar i < dimq q := by
  have h1 := varsOf_length_le (ruleOf i)
  have h2 := rule_size_le (q := q) (List.get_mem _ i)
  unfold nvar dimq ruleOf at *
  omega

theorem atom_args_lt {σ : Rule} (hσ : σ ∈ q.query.prog) {a : RAtom}
    (ha : a = σ.head ∨ a ∈ σ.body) : a.args.length < dimq q := by
  have h2 := rule_size_le hσ
  have : a.args.length ≤ σ.head.args.length + (σ.body.map (·.args.length)).sum := by
    rcases ha with rfl | ha
    · omega
    · have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : RAtom => a.args.length) ha)
      omega
  unfold dimq; omega

theorem body_length_lt (i : Fin q.query.prog.length) : (ruleOf i).body.length < bodyBound q := by
  unfold bodyBound ruleOf
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun σ : Rule => σ.body.length)
    (List.get_mem q.query.prog i))
  omega

theorem idbL_arity_lt (k : Fin (idbL q).length) : ((idbL q).get k).arity < dimq q := by
  have h := List.get_mem (idbL q) k
  simp only [idbL, List.mem_dedup, List.mem_map] at h
  obtain ⟨σ, hσ, he⟩ := h
  have he' : (idbL q).get k = σ.head.pred := he.symm
  rw [he', ← (q.wf.1 σ hσ).2.1]
  exact atom_args_lt hσ (Or.inl rfl)

theorem edb_arity_lt {P : Pred} (h : Spec.IsEdb q P) : P.arity < dimq q := by
  obtain ⟨⟨σ, hσ, hP⟩, hn⟩ := h
  rcases hP with hP | ⟨a, ha, rfl⟩
  · exact absurd ⟨σ, hσ, hP⟩ hn
  · rw [← (q.wf.1 σ hσ).2.2.1 a ha]
    exact atom_args_lt hσ (Or.inr ha)

theorem ans_arity_lt : q.query.ans.arity < dimq q := by
  obtain ⟨σ, hσ, he⟩ := q.wf.2
  rw [← he, ← (q.wf.1 σ hσ).2.1]
  exact atom_args_lt hσ (Or.inl rfl)

/-! ### The least element, and canonical tuples -/

variable (A) in
/-- The least element of the given order. -/
noncomputable def bot : A := (Finite.exists_min (fun a : A => a)).choose

theorem bot_le (y : A) : bot A ≤ y := (Finite.exists_min (fun a : A => a)).choose_spec y

theorem canon_iff {x : Fin (dimq q) → A} {m : ℕ} :
    Canon x m ↔ ∀ c : Fin (dimq q), m ≤ c.val → x c = bot A := by
  constructor
  · intro h c hc
    exact le_antisymm (h c hc _) (bot_le _)
  · intro h c hc y
    rw [h c hc]; exact bot_le y

variable (ν : A → ℕ)

open Classical in
/-- An inverse of the naming. -/
noncomputable def νi (c : ℕ) : A := if h : ∃ a, ν a = c then h.choose else bot A

theorem νi_ν (hν : Function.Injective ν) (a : A) : νi ν (ν a) = a := by
  have h : ∃ b, ν b = ν a := ⟨a, rfl⟩
  simp only [νi, h, dif_pos]
  exact hν h.choose_spec

theorem ν_νi {c : ℕ} (h : ∃ a, ν a = c) : ν (νi ν c) = c := by
  simp only [νi, h, dif_pos]
  exact h.choose_spec

/-- The canonical tuple with given values. -/
noncomputable def tupOf (l : List ℕ) : Fin (dimq q) → A :=
  fun c => if c.val < l.length then νi ν (l.getD c 0) else bot A

theorem tupOf_canon (l : List ℕ) : Canon (tupOf (q := q) ν l) l.length := by
  rw [canon_iff]
  intro c hc
  simp [tupOf, Nat.not_lt.mpr hc]

theorem tupOf_ix {l : List ℕ} {s : ℕ} (hs : s < l.length) (hd : l.length ≤ dimq q) :
    tupOf (q := q) ν l (ix s) = νi ν (l.getD s 0) := by
  have : s < dimq q := by omega
  simp [tupOf, ix_val this, hs]

theorem ofFn_tupOf {l : List ℕ} (hl : ∀ c ∈ l, ∃ a, ν a = c) (hd : l.length ≤ dimq q) :
    List.ofFn (fun s : Fin l.length => ν (tupOf (q := q) ν l (ix s))) = l := by
  apply List.ext_getElem (by simp)
  intro s h1 h2
  simp only [List.getElem_ofFn]
  rw [tupOf_ix ν h2 hd, List.getD_eq_getElem _ _ h2]
  exact ν_νi ν (hl _ (List.getElem_mem h2))

theorem tupOf_ofFn (hν : Function.Injective ν) {m : ℕ} (hm : m ≤ dimq q)
    {y : Fin (dimq q) → A} (hy : Canon y m) :
    tupOf (q := q) ν (List.ofFn (fun s : Fin m => ν (y (ix s)))) = y := by
  funext c
  rw [canon_iff] at hy
  by_cases hc : c.val < m
  · simp only [tupOf, List.length_ofFn, hc, if_true]
    rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_ofFn, νi_ν ν hν]
    congr 1
    exact Fin.ext (ix_val (by omega))
  · simp only [tupOf, List.length_ofFn, hc, if_false]
    exact (hy c (by omega)).symm

/-! ### The active domain -/

theorem inDom_instOf_iff (hν : Function.Injective ν) {c : ℕ} :
    inDom (instOf (q := q) ν).db c ↔ ∃ a, ν a = c ∧ InDomA (q := q) a := by
  constructor
  · rintro ⟨f, hf, hc⟩
    rw [mem_instOf_db] at hf
    obtain ⟨P, h, ys, hdb, rfl⟩ := hf
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp hc
    exact ⟨ys j, hj, P, h, ys, j, hdb, rfl⟩
  · rintro ⟨a, rfl, P, h, ys, j, hdb, hj⟩
    refine ⟨⟨P, List.ofFn (ν ∘ ys)⟩, (mem_instOf_db ν).mpr ⟨P, h, ys, hdb, rfl⟩, ?_⟩
    exact List.mem_ofFn.mpr ⟨j, by simp [hj]⟩

/-! ### Hyperedges -/

/-- The hyperedge of a point of tag `edge i`. -/
def edgeOf (i : Fin q.query.prog.length) (x : Fin (dimq q) → A) : Edge q.query.prog :=
  (i, List.ofFn (fun a : Fin (nvar i) => ν (x (ix a))))

/-- The point of a hyperedge. -/
noncomputable def edgePt (ε : Edge q.query.prog) : Tg q × (Fin (dimq q) → A) := (.edge ε.1, tupOf ν ε.2)

theorem edge_rule (ε : Edge q.query.prog) : ε.rule = ruleOf ε.1 := rfl

theorem edgeOf_h (i : Fin q.query.prog.length) (x : Fin (dimq q) → A) {v : ℕ}
    (hv : v ∈ varsOf (ruleOf i)) :
    (edgeOf ν i x).h v = ν (x (ix (vix (ruleOf i) v))) := by
  have hlt : (varsOf (ruleOf i)).idxOf v < nvar i := List.idxOf_lt_length_of_mem hv
  simp only [Edge.h, edgeOf, hOf, edge_rule]
  rw [List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_ofFn]
  rfl

theorem edgeOf_inst (i : Fin q.query.prog.length) (x : Fin (dimq q) → A) {a : RAtom}
    (ha : a = (ruleOf i).head ∨ a ∈ (ruleOf i).body) :
    a.inst (edgeOf ν i x).h = ⟨a.pred, a.args.map (fun v => ν (x (ix (vix (ruleOf i) v))))⟩ := by
  simp only [RAtom.inst, Fact.mk.injEq, true_and]
  apply List.map_congr_left
  intro v hv
  apply edgeOf_h
  rcases ha with rfl | ha
  · exact mem_varsOf_head hv
  · exact mem_varsOf_body ha hv

theorem atomCoords_ofFn {σ : Rule} {a : RAtom} (x : Fin (dimq q) → A) {n : ℕ}
    (hn : a.args.length = n) :
    List.ofFn (ν ∘ atomCoords σ a x n) = a.args.map (fun v => ν (x (ix (vix σ v)))) := by
  subst hn
  apply List.ext_getElem (by simp)
  intro t h1 h2
  have ht : t < a.args.length := by simpa using h1
  simp [atomCoords, List.getElem?_eq_getElem ht]

theorem edgeOf_ok (hν : Function.Injective ν) {i : Fin q.query.prog.length}
    {x : Fin (dimq q) → A} (hx : ValidA i x) : EOk q.query.prog (instOf (q := q) ν).db (edgeOf ν i x) := by
  obtain ⟨hcan, hdom, hdb⟩ := hx
  refine ⟨by simp [edgeOf, nvar, edge_rule], ?_, ?_⟩
  · intro c hc
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hc
    have hlt : a.val < dimq q := by have := nvar_lt i; omega
    exact (inDom_instOf_iff ν hν).mpr ⟨_, rfl, hdom (ix a) (by rw [ix_val hlt]; exact a.2)⟩
  · intro a ha hna
    change a ∈ (ruleOf i).body at ha
    obtain ⟨j, rfl⟩ := List.get_of_mem ha
    have hσ : ruleOf i ∈ q.query.prog := List.get_mem _ i
    have hE : Spec.IsEdb q ((ruleOf i).body.get j).pred :=
      ⟨⟨ruleOf i, hσ, Or.inr ⟨_, List.get_mem _ j, rfl⟩⟩, hna⟩
    have h1 := hdb j hE
    rw [edgeOf_inst ν i x (Or.inr (List.get_mem _ j)), mem_instOf_db]
    refine ⟨_, hE, _, h1, ?_⟩
    rw [atomCoords_ofFn ν x ((q.wf.1 _ hσ).2.2.1 _ (List.get_mem _ j))]

theorem edgePt_edgeOf (hν : Function.Injective ν) {i : Fin q.query.prog.length}
    {x : Fin (dimq q) → A} (hx : ValidA i x) : edgePt ν (edgeOf ν i x) = (.edge i, x) := by
  exact Prod.ext rfl (tupOf_ofFn ν hν (nvar_lt i).le hx.1)

theorem range_of_ok (hν : Function.Injective ν) {ε : Edge q.query.prog}
    (hε : EOk q.query.prog (instOf (q := q) ν).db ε) : ∀ c ∈ ε.2, ∃ a, ν a = c := by
  intro c hc
  obtain ⟨a, ha, -⟩ := (inDom_instOf_iff ν hν).mp (hε.2.1 c hc)
  exact ⟨a, ha⟩

theorem edgeOf_edgePt (hν : Function.Injective ν) {ε : Edge q.query.prog}
    (hε : EOk q.query.prog (instOf (q := q) ν).db ε) : edgeOf ν ε.1 (tupOf ν ε.2) = ε := by
  have hlen : ε.2.length = nvar ε.1 := hε.1
  have hd : ε.2.length ≤ dimq q := by have := nvar_lt ε.1; omega
  simp only [edgeOf]
  refine Prod.ext rfl ?_
  apply List.ext_getElem (by simp [hlen])
  intro s h1 h2
  simp only [List.getElem_ofFn]
  rw [tupOf_ix ν h2 hd, List.getD_eq_getElem _ _ h2]
  exact ν_νi ν (range_of_ok ν hν hε _ (List.getElem_mem h2))

theorem edgePt_valid (hν : Function.Injective ν) {ε : Edge q.query.prog}
    (hε : EOk q.query.prog (instOf (q := q) ν).db ε) : ValidA ε.1 (tupOf (q := q) ν ε.2) := by
  have hlen : ε.2.length = nvar ε.1 := hε.1
  have hd : ε.2.length ≤ dimq q := by have := nvar_lt ε.1; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [← hlen]; exact tupOf_canon ν ε.2
  · intro c hc
    have hc' : c.val < ε.2.length := by omega
    have hcix : c = ix c.val := Fin.ext (ix_val c.2).symm
    rw [hcix, tupOf_ix ν hc' hd, List.getD_eq_getElem _ _ hc']
    obtain ⟨a, ha, hdom⟩ := (inDom_instOf_iff ν hν).mp (hε.2.1 _ (List.getElem_mem hc'))
    rw [← ha, νi_ν ν hν]
    exact hdom
  · intro j hE
    have hσ : ruleOf ε.1 ∈ q.query.prog := List.get_mem _ ε.1
    have hmem := hε.2.2 _ (List.get_mem _ j) hE.2
    rw [mem_instOf_db] at hmem
    obtain ⟨P, h, ys, hdb, he⟩ := hmem
    have key : ((ruleOf ε.1).body.get j).inst ε.h =
        ((ruleOf ε.1).body.get j).inst (edgeOf ν ε.1 (tupOf ν ε.2)).h := by
      rw [edgeOf_edgePt ν hν hε]
    rw [key, edgeOf_inst ν _ _ (Or.inr (List.get_mem _ j))] at he
    have he' := he
    simp only [Fact.mk.injEq] at he'
    obtain ⟨rfl, hargs⟩ := he'
    have : atomCoords (q := q) (ruleOf ε.1) ((ruleOf ε.1).body.get j) (tupOf (q := q) ν ε.2) _
        = ys := by
      apply ofFn_inj_of_inj ν hν
      rw [atomCoords_ofFn ν _ ((q.wf.1 _ hσ).2.2.1 _ (List.get_mem _ j)), hargs]
    rw [this]
    exact hdb

/-! ### Nodes and facts -/

/-- The point of an intensional fact. -/
noncomputable def nodePt (φ : Fact) : Tg q × (Fin (dimq q) → A) :=
  if h : φ.pred ∈ idbL q then
    (.node ⟨(idbL q).idxOf φ.pred, List.idxOf_lt_length_of_mem h⟩, tupOf ν φ.args)
  else (.root, fun _ => bot A)

/-- The point of an extensional fact. -/
noncomputable def factPt (φ : Fact) : Tg q × (Fin (dimq q) → A) :=
  if h : φ.pred ∈ edbL q then
    (.fact ⟨(edbL q).idxOf φ.pred, List.idxOf_lt_length_of_mem h⟩, tupOf ν φ.args)
  else (.root, fun _ => bot A)

theorem nodePt_of_mem {φ : Fact} (h : φ.pred ∈ idbL q) :
    nodePt (q := q) ν φ =
      (.node ⟨(idbL q).idxOf φ.pred, List.idxOf_lt_length_of_mem h⟩, tupOf ν φ.args) :=
  dif_pos h

theorem factPt_of_mem {φ : Fact} (h : φ.pred ∈ edbL q) :
    factPt (q := q) ν φ =
      (.fact ⟨(edbL q).idxOf φ.pred, List.idxOf_lt_length_of_mem h⟩, tupOf ν φ.args) :=
  dif_pos h

/-- The facts represented by points: right length, values named by `ν`. -/
def Repr (ν : A → ℕ) (φ : Fact) : Prop :=
  φ.args.length = φ.pred.arity ∧ ∀ c ∈ φ.args, ∃ a, ν a = c

theorem idbL_nodup : (idbL q).Nodup := List.nodup_dedup _

theorem edbL_nodup : (edbL q).Nodup := List.nodup_dedup _

theorem idxOf_get {l : List Pred} (hl : l.Nodup) (k : Fin l.length) :
    l.idxOf (l.get k) = k := by
  simp [List.get_eq_getElem, hl.idxOf_getElem]

/-- A canonical point of tag `node k` is the point of its fact. -/
theorem node_eq_nodePt (hν : Function.Injective ν) (k : Fin (idbL q).length)
    {y : Fin (dimq q) → A} (hy : Canon y ((idbL q).get k).arity) :
    ((.node k, y) : Tg q × (Fin (dimq q) → A)) =
      nodePt ν ⟨(idbL q).get k, List.ofFn (fun s : Fin ((idbL q).get k).arity => ν (y (ix s)))⟩ := by
  have hmem : (idbL q).get k ∈ idbL q := List.get_mem _ k
  rw [nodePt_of_mem ν (φ := ⟨(idbL q).get k, _⟩) hmem]
  refine Prod.ext ?_ ?_
  · simp only
    congr 1
    exact Fin.ext (idxOf_get idbL_nodup k).symm
  · exact (tupOf_ofFn ν hν (idbL_arity_lt k).le hy).symm

theorem fact_eq_factPt (hν : Function.Injective ν) (k : Fin (edbL q).length)
    {y : Fin (dimq q) → A} (hy : Canon y ((edbL q).get k).arity) :
    ((.fact k, y) : Tg q × (Fin (dimq q) → A)) =
      factPt ν ⟨(edbL q).get k, List.ofFn (fun s : Fin ((edbL q).get k).arity => ν (y (ix s)))⟩ := by
  have hmem : (edbL q).get k ∈ edbL q := List.get_mem _ k
  rw [factPt_of_mem ν (φ := ⟨(edbL q).get k, _⟩) hmem]
  refine Prod.ext ?_ ?_
  · simp only
    congr 1
    exact Fin.ext (idxOf_get edbL_nodup k).symm
  · exact (tupOf_ofFn ν hν (edb_arity_lt (edbL_get_isEdb k)).le hy).symm

theorem tupOf_inj (hν : Function.Injective ν) {l l' : List ℕ} (hd : l.length ≤ dimq q)
    (hd' : l'.length ≤ dimq q) (hl : ∀ c ∈ l, ∃ a, ν a = c) (hl' : ∀ c ∈ l', ∃ a, ν a = c)
    (hlen : l.length = l'.length) (h : tupOf (q := q) ν l = tupOf (q := q) ν l') : l = l' := by
  have h1 := ofFn_tupOf (q := q) ν hl hd
  have h2 := ofFn_tupOf (q := q) ν hl' hd'
  rw [← h1, ← h2]
  apply List.ext_getElem (by simp [hlen])
  intro s _ _
  simp [h]

theorem nodePt_inj (hν : Function.Injective ν) {φ ψ : Fact} (hφ : Repr ν φ) (hψ : Repr ν ψ)
    (hφi : φ.pred ∈ idbL q) (hψi : ψ.pred ∈ idbL q) (h : nodePt (q := q) ν φ = nodePt ν ψ) :
    φ = ψ := by
  rw [nodePt_of_mem ν hφi, nodePt_of_mem ν hψi] at h
  simp only [Prod.mk.injEq, Tg.node.injEq, Fin.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hp : φ.pred = ψ.pred := by
    have := congrArg (fun k => (idbL q)[k]?) h1
    simp only [List.getElem?_idxOf hφi, List.getElem?_idxOf hψi, Option.some.injEq] at this
    exact this
  obtain ⟨φp, φa⟩ := φ
  obtain ⟨ψp, ψa⟩ := ψ
  simp only at hp h2 ⊢
  subst hp
  have hd : φa.length ≤ dimq q := by
    rw [hφ.1]; obtain ⟨k, hk⟩ := List.get_of_mem hφi; rw [← hk]; exact (idbL_arity_lt k).le
  have hd' : ψa.length ≤ dimq q := by
    rw [hψ.1]; obtain ⟨k, hk⟩ := List.get_of_mem hψi; rw [← hk]; exact (idbL_arity_lt k).le
  rw [tupOf_inj ν hν hd hd' hφ.2 hψ.2 (by rw [hφ.1, hψ.1]) h2]

theorem factPt_inj (hν : Function.Injective ν) {φ ψ : Fact} (hφ : Repr ν φ) (hψ : Repr ν ψ)
    (hφi : φ.pred ∈ edbL q) (hψi : ψ.pred ∈ edbL q) (h : factPt (q := q) ν φ = factPt ν ψ) :
    φ = ψ := by
  rw [factPt_of_mem ν hφi, factPt_of_mem ν hψi] at h
  simp only [Prod.mk.injEq, Tg.fact.injEq, Fin.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hp : φ.pred = ψ.pred := by
    have := congrArg (fun k => (edbL q)[k]?) h1
    simp only [List.getElem?_idxOf hφi, List.getElem?_idxOf hψi, Option.some.injEq] at this
    exact this
  obtain ⟨φp, φa⟩ := φ
  obtain ⟨ψp, ψa⟩ := ψ
  simp only at hp h2 ⊢
  subst hp
  have hd : φa.length ≤ dimq q := by rw [hφ.1]; exact (edb_arity_lt (mem_edbL.mp hφi)).le
  have hd' : ψa.length ≤ dimq q := by rw [hψ.1]; exact (edb_arity_lt (mem_edbL.mp hψi)).le
  rw [tupOf_inj ν hν hd hd' hφ.2 hψ.2 (by rw [hφ.1, hψ.1]) h2]

/-! ### Matching instantiated atoms -/

theorem mem_idbL {R : Pred} : R ∈ idbL q ↔ idb q.query.prog R := by
  simp only [idbL, List.mem_dedup, List.mem_map, idb]

theorem tupOf_map_apply (hν : Function.Injective ν) (l : List ℕ) (f : ℕ → A)
    (hd : l.length ≤ dimq q) (t : Fin (dimq q)) (ht : t.val < l.length) :
    tupOf (q := q) ν (l.map (fun v => ν (f v))) t = f (l[t.val]'ht) := by
  simp [tupOf, ht, List.getD_eq_getElem _ _ (by simpa using ht), νi_ν ν hν]

theorem get_idxOf_idbL {R : Pred} (h : R ∈ idbL q) :
    (idbL q).get ⟨(idbL q).idxOf R, List.idxOf_lt_length_of_mem h⟩ = R :=
  List.idxOf_get _

theorem get_idxOf_edbL {R : Pred} (h : R ∈ edbL q) :
    (edbL q).get ⟨(edbL q).idxOf R, List.idxOf_lt_length_of_mem h⟩ = R :=
  List.idxOf_get _

/-- A point of tag `node k` matches an instantiated atom exactly when it is its point. -/
theorem node_match (hν : Function.Injective ν) {i : Fin q.query.prog.length}
    {x : Fin (dimq q) → A} {a : RAtom} (ha : a = (ruleOf i).head ∨ a ∈ (ruleOf i).body)
    (hai : a.pred ∈ idbL q) (k : Fin (idbL q).length) (y : Fin (dimq q) → A) :
    ((idbL q).get k = a.pred ∧ Canon y ((idbL q).get k).arity ∧ MatchA (ruleOf i) a x y) ↔
      ((.node k, y) : Tg q × (Fin (dimq q) → A)) = nodePt ν (a.inst (edgeOf ν i x).h) := by
  have hσ : ruleOf i ∈ q.query.prog := List.get_mem _ i
  have hwfa : a.args.length = a.pred.arity := by
    rcases ha with rfl | ha
    · exact (q.wf.1 _ hσ).2.1
    · exact (q.wf.1 _ hσ).2.2.1 a ha
  have hd : a.args.length < dimq q := atom_args_lt hσ ha
  rw [edgeOf_inst ν i x ha, nodePt_of_mem ν hai]
  constructor
  · rintro ⟨hk, hy, hm⟩
    refine Prod.ext ?_ ?_
    · simp only
      congr 1
      apply Fin.ext
      simp only [← hk]
      exact (idxOf_get idbL_nodup k).symm
    · simp only
      funext c
      rw [canon_iff] at hy
      by_cases hc : c.val < a.args.length
      · rw [tupOf_map_apply ν hν _ _ (by simpa using hd.le) c (by simpa using hc), hm c hc]
        simp [List.getElem?_eq_getElem hc]
      · rw [hy c (by rw [hk, ← hwfa]; omega)]
        simp [tupOf, hc]
  · intro h
    simp only [Prod.mk.injEq, Tg.node.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hk : (idbL q).get k = a.pred := by rw [h1]; exact get_idxOf_idbL hai
    refine ⟨hk, ?_, ?_⟩
    · rw [h2, hk, ← hwfa]
      simpa using tupOf_canon (q := q) ν (a.args.map (fun v => ν (x (ix (vix (ruleOf i) v)))))
    · intro t ht
      rw [h2, tupOf_map_apply ν hν _ _ (by simpa using hd.le) t (by simpa using ht)]
      simp [List.getElem?_eq_getElem ht]

/-- A point of tag `fact k` matches an instantiated atom exactly when it is its point. -/
theorem fact_match (hν : Function.Injective ν) {i : Fin q.query.prog.length}
    {x : Fin (dimq q) → A} {a : RAtom} (ha : a ∈ (ruleOf i).body)
    (hae : a.pred ∈ edbL q) (k : Fin (edbL q).length) (y : Fin (dimq q) → A) :
    ((edbL q).get k = a.pred ∧ Canon y ((edbL q).get k).arity ∧ MatchA (ruleOf i) a x y) ↔
      ((.fact k, y) : Tg q × (Fin (dimq q) → A)) = factPt ν (a.inst (edgeOf ν i x).h) := by
  have hσ : ruleOf i ∈ q.query.prog := List.get_mem _ i
  have hwfa : a.args.length = a.pred.arity := (q.wf.1 _ hσ).2.2.1 a ha
  have hd : a.args.length < dimq q := atom_args_lt hσ (Or.inr ha)
  rw [edgeOf_inst ν i x (Or.inr ha), factPt_of_mem ν hae]
  constructor
  · rintro ⟨hk, hy, hm⟩
    refine Prod.ext ?_ ?_
    · simp only
      congr 1
      apply Fin.ext
      simp only [← hk]
      exact (idxOf_get edbL_nodup k).symm
    · simp only
      funext c
      rw [canon_iff] at hy
      by_cases hc : c.val < a.args.length
      · rw [tupOf_map_apply ν hν _ _ (by simpa using hd.le) c (by simpa using hc), hm c hc]
        simp [List.getElem?_eq_getElem hc]
      · rw [hy c (by rw [hk, ← hwfa]; omega)]
        simp [tupOf, hc]
  · intro h
    simp only [Prod.mk.injEq, Tg.fact.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hk : (edbL q).get k = a.pred := by rw [h1]; exact get_idxOf_edbL hae
    refine ⟨hk, ?_, ?_⟩
    · rw [h2, hk, ← hwfa]
      simpa using tupOf_canon (q := q) ν (a.args.map (fun v => ν (x (ix (vix (ruleOf i) v)))))
    · intro t ht
      rw [h2, tupOf_map_apply ν hν _ _ (by simpa using hd.le) t (by simpa using ht)]
      simp [List.getElem?_eq_getElem ht]

end Proof.Red
