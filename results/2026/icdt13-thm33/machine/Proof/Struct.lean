import Proof.Occ

/-!
# The structure of the occurrence list of an instance
-/

namespace Proof

open Problem

section Blocks

variable {β γ : Type}

/-- Block starts are recognized by a predicate true exactly at the first element of a block. -/
theorem blocks_start (pre post : List β) (l : List γ) (f : γ → List β) (S : β → Prop)
    (hpre : ∀ y ∈ pre, ¬ S y) (hpost : ∀ y ∈ post, ¬ S y)
    (hf : ∀ x, ∀ r (hr : r < (f x).length), S ((f x)[r]) ↔ r = 0)
    {i : ℕ} {y : β} (hi : (pre ++ l.flatMap f ++ post)[i]? = some y) (hy : S y) :
    ∃ x ∈ l, ∀ r < (f x).length, (pre ++ l.flatMap f ++ post)[i + r]? = (f x)[r]? := by
  have hipre : pre.length ≤ i := by
    by_contra h
    rw [List.append_assoc, List.getElem?_append_left (by omega)] at hi
    exact hpre y (List.mem_of_getElem? hi) hy
  have hipost : i < pre.length + (l.flatMap f).length := by
    by_contra h
    rw [List.getElem?_append_right (by rw [List.length_append]; omega)] at hi
    exact hpost y (List.mem_of_getElem? hi) hy
  obtain ⟨q, hq, r, hr, hj⟩ := flatMap_decomp (f := f) (l := l) (j := i - pre.length) (by omega)
  have key : ∀ r' < (f l[q]).length,
      (pre ++ l.flatMap f ++ post)[pre.length + offB f l q + r']? = (f l[q])[r']? := by
    intro r' hr'
    rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_assoc,
      Nat.add_sub_cancel_left, List.getElem?_append_left (by
        have := offB_mono (f := f) (l := l) (show q + 1 ≤ l.length by omega)
        rw [offB_length, offB_succ hq] at this; omega),
      flatMap_getElem? hq hr']
  have hi' : i = pre.length + offB f l q + r := by omega
  have hy' := key r hr
  rw [← hi', hi, List.getElem?_eq_getElem hr, Option.some_inj] at hy'
  have hr0 : r = 0 := (hf _ r hr).mp (hy' ▸ hy)
  subst hr0
  refine ⟨l[q], List.getElem_mem hq, fun r' hr' => ?_⟩
  rw [hi', Nat.add_zero]
  exact key r' hr'

/-- Every block occurs. -/
theorem blocks_occur (pre post : List β) (l : List γ) (f : γ → List β) {x : γ} (hx : x ∈ l) :
    ∃ i, ∀ r < (f x).length, (pre ++ l.flatMap f ++ post)[i + r]? = (f x)[r]? := by
  obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hx
  refine ⟨pre.length + offB f l q, fun r hr => ?_⟩
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_assoc,
    Nat.add_sub_cancel_left, List.getElem?_append_left (by
      have := offB_mono (f := f) (l := l) (show q + 1 ≤ l.length by omega)
      rw [offB_length, offB_succ hq] at this; omega),
    flatMap_getElem? hq hr]

end Blocks

/-! ### Kinds -/

def Kind.isNodeIdK (k : Kind) : Prop := k = .nodeId
def Kind.isEdgeIdK (k : Kind) : Prop := k = .edgeId
def Kind.isPropObjK (k : Kind) : Prop := k = .propObjN ∨ k = .propObjE
def Kind.isLabObjK (k : Kind) : Prop := k = .labObjN ∨ k = .labObjE
def Kind.isTupK (k : Kind) : Prop := k = .tupN ∨ k = .tupE ∨ k = .tupD

theorem objOcc_fst (kN kE : Kind) (o : Obj) : (objOcc kN kE o).1 = kN ∨ (objOcc kN kE o).1 = kE := by
  cases o <;> simp [objOcc]

theorem valOcc_fst (v : Value) : (valOcc v).1.isTupK := by
  cases v <;> simp [valOcc, Kind.isTupK]

/-- Edge blocks. -/
def edgeBlk (r : ℕ × ℕ × ℕ) : List (Kind × ℕ) :=
  [(.edgeId, r.1), (.edgeSrc, r.2.1), (.edgeTgt, r.2.2)]
/-- Property blocks. -/
def propBlk (r : Obj × Key × PVal) : List (Kind × ℕ) :=
  [objOcc .propObjN .propObjE r.1, (.propKey, r.2.1), (.propVal, r.2.2)]
/-- Label blocks. -/
def labBlk (r : Obj × Label) : List (Kind × ℕ) := [objOcc .labObjN .labObjE r.1, (.labVal, r.2)]
/-- Node blocks. -/
def nodeBlk (n : ℕ) : List (Kind × ℕ) := [(.nodeId, n)]
/-- Tuple blocks. -/
def tupBlk (v : Value) : List (Kind × ℕ) := [valOcc v]

/-- The occurrence list, split into its segments. -/
theorem occ_eq (I : Instance) : occ I =
    I.graph.nodes.flatMap nodeBlk ++ (I.graph.edges.flatMap edgeBlk ++
    (I.graph.props.flatMap propBlk ++ (I.graph.labels.flatMap labBlk ++
    I.tuple.flatMap tupBlk))) := by
  simp only [occ, graphOcc, List.append_assoc]
  congr 1
  · induction I.graph.nodes with
    | nil => rfl
    | cons a l ih => simp [nodeBlk, ih]
  · congr 3
    induction I.tuple with
    | nil => rfl
    | cons a l ih => simp [tupBlk, ih]

theorem kinds_N {G : Graph} {y : Kind × ℕ} (h : y ∈ G.nodes.flatMap nodeBlk) : y.1 = .nodeId := by
  simp only [List.mem_flatMap, nodeBlk, List.mem_singleton] at h; obtain ⟨n, -, rfl⟩ := h; rfl

theorem kinds_E {G : Graph} {y : Kind × ℕ} (h : y ∈ G.edges.flatMap edgeBlk) :
    y.1 = .edgeId ∨ y.1 = .edgeSrc ∨ y.1 = .edgeTgt := by
  simp only [List.mem_flatMap, edgeBlk, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨r, -, rfl | rfl | rfl⟩ := h <;> simp

theorem kinds_P {G : Graph} {y : Kind × ℕ} (h : y ∈ G.props.flatMap propBlk) :
    y.1 = .propObjN ∨ y.1 = .propObjE ∨ y.1 = .propKey ∨ y.1 = .propVal := by
  simp only [List.mem_flatMap, propBlk, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨r, -, rfl | rfl | rfl⟩ := h
  · rcases objOcc_fst Kind.propObjN Kind.propObjE r.1 with h | h <;> simp [h]
  · simp
  · simp

theorem kinds_L {G : Graph} {y : Kind × ℕ} (h : y ∈ G.labels.flatMap labBlk) :
    y.1 = .labObjN ∨ y.1 = .labObjE ∨ y.1 = .labVal := by
  simp only [List.mem_flatMap, labBlk, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨r, -, rfl | rfl⟩ := h
  · rcases objOcc_fst Kind.labObjN Kind.labObjE r.1 with h | h <;> simp [h]
  · simp

theorem kinds_T {I : Instance} {y : Kind × ℕ} (h : y ∈ I.tuple.flatMap tupBlk) : y.1.isTupK := by
  simp only [List.mem_flatMap, tupBlk, List.mem_singleton] at h
  obtain ⟨v, -, rfl⟩ := h; exact valOcc_fst v

section Entries

variable (I : Instance)

theorem occ_eq_N : occ I = [] ++ I.graph.nodes.flatMap nodeBlk ++
    (I.graph.edges.flatMap edgeBlk ++ (I.graph.props.flatMap propBlk ++
    (I.graph.labels.flatMap labBlk ++ I.tuple.flatMap tupBlk))) := by
  rw [occ_eq]; simp

theorem occ_eq_E : occ I = I.graph.nodes.flatMap nodeBlk ++ I.graph.edges.flatMap edgeBlk ++
    (I.graph.props.flatMap propBlk ++ (I.graph.labels.flatMap labBlk ++
      I.tuple.flatMap tupBlk)) := by
  rw [occ_eq]; simp

theorem occ_eq_P : occ I = (I.graph.nodes.flatMap nodeBlk ++ I.graph.edges.flatMap edgeBlk) ++
    I.graph.props.flatMap propBlk ++ (I.graph.labels.flatMap labBlk ++
      I.tuple.flatMap tupBlk) := by
  rw [occ_eq]; simp

theorem occ_eq_L : occ I = (I.graph.nodes.flatMap nodeBlk ++ I.graph.edges.flatMap edgeBlk ++
    I.graph.props.flatMap propBlk) ++ I.graph.labels.flatMap labBlk ++
      I.tuple.flatMap tupBlk := by
  rw [occ_eq]; simp

theorem occ_eq_T : occ I = graphOcc I.graph ++ I.tuple.flatMap tupBlk := by
  simp only [occ]; congr 1
  induction I.tuple with
  | nil => rfl
  | cons a l ih => simp [tupBlk, ih]

variable {I}

theorem occ_nodeId {i n : ℕ} (h : (occ I)[i]? = some (Kind.nodeId, n)) : n ∈ I.graph.nodes := by
  rw [occ_eq_N] at h
  obtain ⟨x, hx, hb⟩ := blocks_start _ _ _ _ (fun y => y.1 = Kind.nodeId) (by simp)
    (fun y hy => by
      simp only [List.mem_append] at hy
      rcases hy with hy | hy | hy | hy
      · rcases kinds_E hy with h | h | h <;> simp [h]
      · rcases kinds_P hy with h | h | h | h <;> simp [h]
      · rcases kinds_L hy with h | h | h <;> simp [h]
      · have := kinds_T hy; simp only [Kind.isTupK] at this
        rcases this with h | h | h <;> simp [h])
    (fun x r hr => by simp [nodeBlk] at hr ⊢; omega) h rfl
  have := hb 0 (by simp [nodeBlk])
  rw [Nat.add_zero, h] at this
  simp [nodeBlk] at this
  rw [this]; exact hx

theorem occ_of_node {n : ℕ} (h : n ∈ I.graph.nodes) : ∃ i : ℕ, (occ I)[i]? = some (Kind.nodeId, n) := by
  obtain ⟨i, hi⟩ := blocks_occur [] (I.graph.edges.flatMap edgeBlk ++
    (I.graph.props.flatMap propBlk ++ (I.graph.labels.flatMap labBlk ++ I.tuple.flatMap tupBlk)))
    I.graph.nodes nodeBlk h
  refine ⟨i, ?_⟩
  rw [occ_eq_N]; simpa [nodeBlk] using hi 0 (by simp [nodeBlk])

theorem occ_edgeId {i e : ℕ} (h : (occ I)[i]? = some (Kind.edgeId, e)) :
    ∃ s t, (e, s, t) ∈ I.graph.edges ∧ (occ I)[i + 1]? = some (Kind.edgeSrc, s) ∧
      (occ I)[i + 2]? = some (Kind.edgeTgt, t) := by
  rw [occ_eq_E] at h ⊢
  obtain ⟨x, hx, hb⟩ := blocks_start _ _ _ _ (fun y => y.1 = Kind.edgeId)
    (fun y hy => by simp [kinds_N hy])
    (fun y hy => by
      simp only [List.mem_append] at hy
      rcases hy with hy | hy | hy
      · rcases kinds_P hy with h | h | h | h <;> simp [h]
      · rcases kinds_L hy with h | h | h <;> simp [h]
      · have := kinds_T hy; simp only [Kind.isTupK] at this
        rcases this with h | h | h <;> simp [h])
    (fun x r hr => by
      simp only [edgeBlk, List.length_cons, List.length_nil] at hr
      rcases r with _ | _ | _ | r <;> simp [edgeBlk] <;> omega) h rfl
  have h0 := hb 0 (by simp [edgeBlk])
  rw [Nat.add_zero, h] at h0
  simp [edgeBlk] at h0
  obtain ⟨e', s, t⟩ := x
  simp only at h0; subst h0
  exact ⟨s, t, hx, by simpa [edgeBlk] using hb 1 (by simp [edgeBlk]),
    by simpa [edgeBlk] using hb 2 (by simp [edgeBlk])⟩

theorem occ_of_edge {e s t : ℕ} (h : (e, s, t) ∈ I.graph.edges) :
    ∃ i : ℕ, (occ I)[i]? = some (Kind.edgeId, e) ∧ (occ I)[i + 1]? = some (Kind.edgeSrc, s) ∧
      (occ I)[i + 2]? = some (Kind.edgeTgt, t) := by
  obtain ⟨i, hi⟩ := blocks_occur (I.graph.nodes.flatMap nodeBlk) (I.graph.props.flatMap propBlk ++
    (I.graph.labels.flatMap labBlk ++ I.tuple.flatMap tupBlk)) _ edgeBlk h
  refine ⟨i, ?_⟩
  rw [occ_eq_E]
  exact ⟨by simpa [edgeBlk] using hi 0 (by simp [edgeBlk]),
    by simpa [edgeBlk] using hi 1 (by simp [edgeBlk]),
    by simpa [edgeBlk] using hi 2 (by simp [edgeBlk])⟩

theorem occ_propObj {i : ℕ} {y : Kind × ℕ} (h : (occ I)[i]? = some y) (hy : y.1.isPropObjK) :
    ∃ o k d, (o, k, d) ∈ I.graph.props ∧ objOcc .propObjN .propObjE o = y ∧
      (occ I)[i + 1]? = some (Kind.propKey, k) ∧ (occ I)[i + 2]? = some (Kind.propVal, d) := by
  rw [occ_eq_P] at h ⊢
  obtain ⟨x, hx, hb⟩ := blocks_start _ _ _ _ (fun y => y.1.isPropObjK)
    (fun y hy => by
      simp only [List.mem_append] at hy
      rcases hy with hy | hy
      · simp [kinds_N hy, Kind.isPropObjK]
      · rcases kinds_E hy with h | h | h <;> simp [h, Kind.isPropObjK])
    (fun y hy => by
      simp only [List.mem_append] at hy
      rcases hy with hy | hy
      · rcases kinds_L hy with h | h | h <;> simp [h, Kind.isPropObjK]
      · have := kinds_T hy; simp only [Kind.isTupK] at this
        rcases this with h | h | h <;> simp [h, Kind.isPropObjK])
    (fun x r hr => by
      simp only [propBlk, List.length_cons, List.length_nil] at hr
      rcases r with _ | _ | _ | r
      · simp only [propBlk, List.getElem_cons_zero, Kind.isPropObjK, iff_true]
        exact objOcc_fst _ _ _
      all_goals simp [propBlk, Kind.isPropObjK] <;> omega) h hy
  have h0 := hb 0 (by simp [propBlk])
  rw [Nat.add_zero, h] at h0
  simp [propBlk] at h0
  obtain ⟨o, k, d⟩ := x
  exact ⟨o, k, d, hx, h0.symm, by simpa [propBlk] using hb 1 (by simp [propBlk]),
    by simpa [propBlk] using hb 2 (by simp [propBlk])⟩

theorem occ_of_prop {o : Obj} {k d : ℕ} (h : (o, k, d) ∈ I.graph.props) :
    ∃ i : ℕ, (occ I)[i]? = some (objOcc .propObjN .propObjE o) ∧
      (occ I)[i + 1]? = some (Kind.propKey, k) ∧ (occ I)[i + 2]? = some (Kind.propVal, d) := by
  obtain ⟨i, hi⟩ := blocks_occur (I.graph.nodes.flatMap nodeBlk ++ I.graph.edges.flatMap edgeBlk)
    (I.graph.labels.flatMap labBlk ++ I.tuple.flatMap tupBlk) _ propBlk h
  refine ⟨i, ?_⟩
  rw [occ_eq_P]
  exact ⟨by simpa [propBlk] using hi 0 (by simp [propBlk]),
    by simpa [propBlk] using hi 1 (by simp [propBlk]),
    by simpa [propBlk] using hi 2 (by simp [propBlk])⟩

theorem occ_labObj {i : ℕ} {y : Kind × ℕ} (h : (occ I)[i]? = some y) (hy : y.1.isLabObjK) :
    ∃ o l, (o, l) ∈ I.graph.labels ∧ objOcc .labObjN .labObjE o = y ∧
      (occ I)[i + 1]? = some (Kind.labVal, l) := by
  rw [occ_eq_L] at h ⊢
  obtain ⟨x, hx, hb⟩ := blocks_start _ _ _ _ (fun y => y.1.isLabObjK)
    (fun y hy => by
      simp only [List.mem_append] at hy
      rcases hy with (hy | hy) | hy
      · simp [kinds_N hy, Kind.isLabObjK]
      · rcases kinds_E hy with h | h | h <;> simp [h, Kind.isLabObjK]
      · rcases kinds_P hy with h | h | h | h <;> simp [h, Kind.isLabObjK])
    (fun y hy => by
      have := kinds_T hy; simp only [Kind.isTupK] at this
      rcases this with h | h | h <;> simp [h, Kind.isLabObjK])
    (fun x r hr => by
      simp only [labBlk, List.length_cons, List.length_nil] at hr
      rcases r with _ | _ | r
      · simp only [labBlk, List.getElem_cons_zero, Kind.isLabObjK, iff_true]
        exact objOcc_fst _ _ _
      all_goals simp [labBlk, Kind.isLabObjK] <;> omega) h hy
  have h0 := hb 0 (by simp [labBlk])
  rw [Nat.add_zero, h] at h0
  simp [labBlk] at h0
  obtain ⟨o, l⟩ := x
  exact ⟨o, l, hx, h0.symm, by simpa [labBlk] using hb 1 (by simp [labBlk])⟩

theorem occ_of_label {o : Obj} {l : ℕ} (h : (o, l) ∈ I.graph.labels) :
    ∃ i : ℕ, (occ I)[i]? = some (objOcc .labObjN .labObjE o) ∧
      (occ I)[i + 1]? = some (Kind.labVal, l) := by
  obtain ⟨i, hi⟩ := blocks_occur (I.graph.nodes.flatMap nodeBlk ++ I.graph.edges.flatMap edgeBlk ++
    I.graph.props.flatMap propBlk) (I.tuple.flatMap tupBlk) _ labBlk h
  refine ⟨i, ?_⟩
  rw [occ_eq_L]
  exact ⟨by simpa [labBlk] using hi 0 (by simp [labBlk]),
    by simpa [labBlk] using hi 1 (by simp [labBlk])⟩

theorem graphOcc_eq (G : Graph) : graphOcc G = G.nodes.flatMap nodeBlk ++
    (G.edges.flatMap edgeBlk ++ (G.props.flatMap propBlk ++ G.labels.flatMap labBlk)) := by
  simp only [graphOcc]
  congr 1
  induction G.nodes with
  | nil => rfl
  | cons a l ih => simp [nodeBlk, ih]

theorem graphOcc_not_tup {y : Kind × ℕ} (h : y ∈ graphOcc I.graph) : ¬ y.1.isTupK := by
  rw [graphOcc_eq] at h
  simp only [List.mem_append] at h
  simp only [Kind.isTupK]
  rcases h with h' | h' | h' | h'
  · simp [kinds_N h']
  · rcases kinds_E h' with h | h | h <;> simp [h]
  · rcases kinds_P h' with h | h | h | h <;> simp [h]
  · rcases kinds_L h' with h | h | h <;> simp [h]

theorem occ_tup_index {i : ℕ} {y : Kind × ℕ} (h : (occ I)[i]? = some y) (hy : y.1.isTupK) :
    (graphOcc I.graph).length ≤ i := by
  by_contra hc
  rw [occ, List.getElem?_append_left (by omega)] at h
  exact graphOcc_not_tup (List.mem_of_getElem? h) hy

theorem occ_tup {j : ℕ} (hj : j < I.tuple.length) :
    (occ I)[(graphOcc I.graph).length + j]? = some (valOcc I.tuple[j]) := by
  rw [occ, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  simp [hj]

theorem length_occ : (occ I).length = (graphOcc I.graph).length + I.tuple.length := by
  simp [occ]

end Entries

end Proof
