import Proof.FOEvents
import Proof.Struct
import Proof.Translate

/-!
# The graph of an encoded instance, represented in its word structure
-/

namespace Proof

open FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Operator Problem

/-- Kinds of node sort. -/
def Kind.isN : Kind → Bool
  | .nodeId | .edgeSrc | .edgeTgt | .propObjN | .labObjN | .tupN => true
  | _ => false

/-- Kinds of edge sort. -/
def Kind.isE : Kind → Bool
  | .edgeId | .propObjE | .labObjE | .tupE => true
  | _ => false

/-- Kinds of data sort. -/
def Kind.isD : Kind → Bool
  | .propVal | .tupD => true
  | _ => false

/-- The value of an occurrence. -/
def valOf (o : Kind × ℕ) : Option Value :=
  if o.1.isN then some (.node o.2) else if o.1.isE then some (.edge o.2)
  else if o.1.isD then some (.data o.2) else none

theorem valOf_objOcc_prop (o : Obj) : valOf (objOcc .propObjN .propObjE o) = some o.toValue := by
  cases o <;> rfl

theorem valOf_objOcc_lab (o : Obj) : valOf (objOcc .labObjN .labObjE o) = some o.toValue := by
  cases o <;> rfl

theorem valOf_valOcc (v : Value) : valOf (valOcc v) = some v := by
  cases v <;> rfl

theorem valOf_some {o : Kind × ℕ} {a : Value} (h : valOf o = some a) :
    (o.1.isN = true ∧ a = .node o.2) ∨ (o.1.isE = true ∧ a = .edge o.2) ∨
      (o.1.isD = true ∧ a = .data o.2) := by
  unfold valOf at h
  split_ifs at h with h1 h2 h3 <;> simp_all

theorem valOf_isN {o : Kind × ℕ} (h : o.1.isN = true) : valOf o = some (.node o.2) := by
  simp [valOf, h]

theorem valOf_isE {o : Kind × ℕ} (h : o.1.isE = true) : valOf o = some (.edge o.2) := by
  obtain ⟨k, n⟩ := o
  cases k <;> simp_all [valOf, Kind.isN, Kind.isE]

theorem valOf_isD {o : Kind × ℕ} (h : o.1.isD = true) : valOf o = some (.data o.2) := by
  obtain ⟨k, n⟩ := o
  cases k <;> simp_all [valOf, Kind.isN, Kind.isE, Kind.isD]

variable {S : Type} [Fintype S] {M : Ordered.Structure wordLang} {w : List Bool} {c : ℕ}
  {m : CM S} {I : Instance}

section Defs

/-- Equal values. -/
noncomputable def fSameV (m : CM S) (c : ℕ) {α : Type} (x y : α) : Fm α :=
  fOr (fAnd (fFirstK m c Kind.isN x) (fAnd (fFirstK m c Kind.isN y) (fNumEq m c x y)))
    (fOr (fAnd (fFirstK m c Kind.isE x) (fAnd (fFirstK m c Kind.isE y) (fNumEq m c x y)))
      (fAnd (fFirstK m c Kind.isD x) (fAnd (fFirstK m c Kind.isD y) (fNumEq m c x y))))

/-- A node of the graph. -/
noncomputable def fIsNodeV (m : CM S) (c : ℕ) {α : Type} (x : α) : Fm α :=
  fEx (fAnd (fFirstK m c (· == .nodeId) none) (fSameV m c none (some x)))

/-- An edge of the graph with its source and target. -/
noncomputable def fEdgeV (m : CM S) (c : ℕ) {α : Type} (x y z : α) : Fm α :=
  fEx (fEx (fEx (fAnd (fFirstK m c (· == .edgeId) (some (some none)))
    (fAnd (fNextFirst m c (some (some none)) (some none)) (fAnd (fNextFirst m c (some none) none)
      (fAnd (fSameV m c (some (some none)) (some (some (some x))))
        (fAnd (fSameV m c (some none) (some (some (some y))))
          (fSameV m c none (some (some (some z)))))))))))

/-- A property `k` of an object. -/
noncomputable def fPropV (m : CM S) (c : ℕ) (k : Key) {α : Type} (x y : α) : Fm α :=
  fEx (fEx (fEx (fAnd (fFirstK m c (fun k => k == .propObjN || k == .propObjE) (some (some none)))
    (fAnd (fNextFirst m c (some (some none)) (some none)) (fAnd (fNextFirst m c (some none) none)
      (fAnd (fSameV m c (some (some none)) (some (some (some x))))
        (fAnd (fNumIs m c k.bits (some none))
          (fSameV m c none (some (some (some y)))))))))))

/-- A label `l` of an object. -/
noncomputable def fLabelV (m : CM S) (c : ℕ) (l : Label) {α : Type} (x : α) : Fm α :=
  fEx (fEx (fAnd (fFirstK m c (fun k => k == .labObjN || k == .labObjE) (some none))
    (fAnd (fNextFirst m c (some none) none)
      (fAnd (fSameV m c (some none) (some (some x))) (fNumIs m c l.bits none)))))

end Defs

open Classical in
/-- The value at a position. -/
noncomputable def valAt (m : CM S) (w : List Bool) (I : Instance) (x : Fin M.size) :
    Option Value :=
  if hx : ∃ i, ∃ hi : i < (occ I).length, OccAt (outsW m w) (occ I) i x.val then
    valOf ((occ I)[hx.choose]'(hx.choose_spec.choose)) else none

theorem occAt_index_unique {i j x : ℕ} (hi : i < (occ I).length) (hj : j < (occ I).length)
    (hi' : OccAt (outsW m w) (occ I) i x) (hj' : OccAt (outsW m w) (occ I) j x) : i = j := by
  have := isEvAt_index_unique hi' hj'
  rcases lt_trichotomy i j with hlt | heq | hgt
  · have := offB_strictMono (occs := occ I) hj hlt; omega
  · exact heq
  · have := offB_strictMono (occs := occ I) hi hgt; omega

theorem valAt_eq {i : ℕ} (hi : i < (occ I).length) {x : Fin M.size}
    (hx : OccAt (outsW m w) (occ I) i x.val) : valAt m w I x = valOf (occ I)[i] := by
  have hex : ∃ i, ∃ hi : i < (occ I).length, OccAt (outsW m w) (occ I) i x.val := ⟨i, hi, hx⟩
  unfold valAt
  rw [dif_pos hex]
  have := occAt_index_unique hex.choose_spec.choose hi hex.choose_spec.choose_spec hx
  simp only [this]

theorem valAt_some {x : Fin M.size} {a : Value} (h : valAt m w I x = some a) :
    ∃ i, ∃ hi : i < (occ I).length, OccAt (outsW m w) (occ I) i x.val ∧ valOf (occ I)[i] = some a := by
  unfold valAt at h
  split at h
  · rename_i hex
    exact ⟨_, hex.choose_spec.choose, hex.choose_spec.choose_spec, h⟩
  · simp at h


/-- The formulas of the representation. -/
noncomputable def gfm (m : CM S) (c : ℕ) : GFm where
  same := fSameV m c
  isNode := fIsNodeV m c
  edge := fEdgeV m c
  prop := fPropV m c
  label := fLabelV m c

section Semantics

variable (h : EvCtx M w c m (occ I))
include h

theorem rl_sortEq (P : Kind → Bool) {α : Type} (v : α → Fin M.size) (x y : α) :
    Rl M (fAnd (fFirstK m c P x) (fAnd (fFirstK m c P y) (fNumEq m c x y))) v ↔
      ∃ i, ∃ hi : i < (occ I).length, ∃ j, ∃ hj : j < (occ I).length,
        OccAt (outsW m w) (occ I) i (v x).val ∧ OccAt (outsW m w) (occ I) j (v y).val ∧
        P (occ I)[i].1 = true ∧ P (occ I)[j].1 = true ∧ (occ I)[i].2 = (occ I)[j].2 := by
  simp only [rl_and, rl_firstK_occ h]
  constructor
  · rintro ⟨⟨i, hi, hx, hPi⟩, ⟨j, hj, hy, hPj⟩, heq⟩
    exact ⟨i, hi, j, hj, hx, hy, hPi, hPj, (rl_numEq_occ h hi hj v x y hx hy).mp heq⟩
  · rintro ⟨i, hi, j, hj, hx, hy, hPi, hPj, heq⟩
    exact ⟨⟨i, hi, hx, hPi⟩, ⟨j, hj, hy, hPj⟩, (rl_numEq_occ h hi hj v x y hx hy).mpr heq⟩

theorem rl_sameV {α : Type} (v : α → Fin M.size) (x y : α) :
    Rl M (fSameV m c x y) v ↔ ∃ a, valAt m w I (v x) = some a ∧ valAt m w I (v y) = some a := by
  simp only [fSameV, rl_or, rl_sortEq h]
  constructor
  · rintro (⟨i, hi, j, hj, hx, hy, hPi, hPj, heq⟩ | ⟨i, hi, j, hj, hx, hy, hPi, hPj, heq⟩ |
      ⟨i, hi, j, hj, hx, hy, hPi, hPj, heq⟩)
    · exact ⟨_, by rw [valAt_eq hi hx, valOf_isN hPi], by rw [valAt_eq hj hy, valOf_isN hPj, heq]⟩
    · exact ⟨_, by rw [valAt_eq hi hx, valOf_isE hPi], by rw [valAt_eq hj hy, valOf_isE hPj, heq]⟩
    · exact ⟨_, by rw [valAt_eq hi hx, valOf_isD hPi], by rw [valAt_eq hj hy, valOf_isD hPj, heq]⟩
  · rintro ⟨a, ha, hb⟩
    obtain ⟨i, hi, hx, hvi⟩ := valAt_some ha
    obtain ⟨j, hj, hy, hvj⟩ := valAt_some hb
    rcases valOf_some hvi with ⟨hPi, rfl⟩ | ⟨hPi, rfl⟩ | ⟨hPi, rfl⟩ <;>
    rcases valOf_some hvj with ⟨hPj, hj'⟩ | ⟨hPj, hj'⟩ | ⟨hPj, hj'⟩ <;>
    simp only [Value.node.injEq, Value.edge.injEq, Value.data.injEq, reduceCtorEq] at hj'
    · exact Or.inl ⟨i, hi, j, hj, hx, hy, hPi, hPj, hj'⟩
    · exact Or.inr (Or.inl ⟨i, hi, j, hj, hx, hy, hPi, hPj, hj'⟩)
    · exact Or.inr (Or.inr ⟨i, hi, j, hj, hx, hy, hPi, hPj, hj'⟩)

theorem occ_pos {i : ℕ} (hi : i < (occ I).length) :
    ∃ p : Fin M.size, OccAt (outsW m w) (occ I) i p.val := by
  obtain ⟨x, hx⟩ := exists_occAt h hi
  have := hx.lt; have := h.word.size_eq
  exact ⟨⟨x, by omega⟩, hx⟩

omit h in
theorem getElem_of_getElem? {i : ℕ} {y : Kind × ℕ} (hy : (occ I)[i]? = some y) :
    ∃ hi : i < (occ I).length, (occ I)[i] = y := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hy
  exact ⟨hi, he⟩

theorem rl_isNodeV {α : Type} (v : α → Fin M.size) (x : α) :
    Rl M (fIsNodeV m c x) v ↔ ∃ n ∈ I.graph.nodes, valAt m w I (v x) = some (.node n) := by
  simp only [fIsNodeV, rl_ex, rl_and, rl_firstK_occ h, rl_sameV h, Option.elim]
  constructor
  · rintro ⟨a, ⟨i, hi, ha, hk⟩, b, hab, hxb⟩
    have hk' : (occ I)[i].1 = .nodeId := by simpa using hk
    have hocc : (occ I)[i]? = some (.nodeId, (occ I)[i].2) := by
      rw [List.getElem?_eq_getElem hi, ← hk']
    refine ⟨_, occ_nodeId hocc, ?_⟩
    rw [hxb, ← hab, valAt_eq hi ha, valOf_isN (by rw [hk']; rfl)]
  · rintro ⟨n, hn, hx⟩
    obtain ⟨i, hocc⟩ := occ_of_node hn
    obtain ⟨hi, he⟩ := getElem_of_getElem? hocc
    obtain ⟨p, hp⟩ := occ_pos h hi
    refine ⟨p, ⟨i, hi, hp, by rw [he]; rfl⟩, _, ?_, hx⟩
    rw [valAt_eq hi hp, he]; rfl

theorem rl_edgeV {α : Type} (v : α → Fin M.size) (x y z : α) :
    Rl M (fEdgeV m c x y z) v ↔ ∃ e s t, (e, s, t) ∈ I.graph.edges ∧
      valAt m w I (v x) = some (.edge e) ∧ valAt m w I (v y) = some (.node s) ∧
      valAt m w I (v z) = some (.node t) := by
  simp only [fEdgeV, rl_ex, rl_and, Option.elim]
  constructor
  · rintro ⟨a, b, d, ha, hab, hbd, hxa, hyb, hzd⟩
    obtain ⟨i, hi, hai, hk⟩ := (rl_firstK_occ h _ _ (some (some none))).mp ha
    obtain ⟨hi1, hbi⟩ := (rl_nextFirst_occ h hi _ (some (some none)) (some none) hai).mp hab
    obtain ⟨hi2, hdi⟩ := (rl_nextFirst_occ h hi1 _ (some none) none hbi).mp hbd
    have hk' : (occ I)[i].1 = .edgeId := by simpa using hk
    have hocc : (occ I)[i]? = some (.edgeId, (occ I)[i].2) := by
      rw [List.getElem?_eq_getElem hi, ← hk']
    obtain ⟨s, t, hst, h1, h2⟩ := occ_edgeId hocc
    obtain ⟨hi1', he1⟩ := getElem_of_getElem? h1
    obtain ⟨hi2', he2⟩ := getElem_of_getElem? h2
    rw [rl_sameV h] at hxa hyb hzd
    obtain ⟨c1, hc1, hc1'⟩ := hxa
    obtain ⟨c2, hc2, hc2'⟩ := hyb
    obtain ⟨c3, hc3, hc3'⟩ := hzd
    simp only [Option.elim] at hc1 hc1' hc2 hc2' hc3 hc3'
    rw [valAt_eq hi hai, valOf_isE (by rw [hk']; rfl)] at hc1
    rw [valAt_eq hi1 hbi, he1] at hc2
    rw [valAt_eq hi2 hdi, he2] at hc3
    cases hc1; cases hc2; cases hc3
    exact ⟨_, s, t, hst, hc1', hc2', hc3'⟩
  · rintro ⟨e, s, t, hst, hx, hy, hz⟩
    obtain ⟨i, h0, h1, h2⟩ := occ_of_edge hst
    obtain ⟨hi, he0⟩ := getElem_of_getElem? h0
    obtain ⟨hi1, he1⟩ := getElem_of_getElem? h1
    obtain ⟨hi2, he2⟩ := getElem_of_getElem? h2
    obtain ⟨pa, ha⟩ := occ_pos h hi
    obtain ⟨pb, hb⟩ := occ_pos h hi1
    obtain ⟨pd, hd⟩ := occ_pos h hi2
    refine ⟨pa, pb, pd, (rl_firstK_occ h _ _ _).mpr ⟨i, hi, ha, by rw [he0]; rfl⟩,
      (rl_nextFirst_occ h hi _ _ _ ha).mpr ⟨hi1, hb⟩,
      (rl_nextFirst_occ h hi1 _ _ _ hb).mpr ⟨hi2, hd⟩, ?_, ?_, ?_⟩
    · rw [rl_sameV h]; exact ⟨_, by simp only [Option.elim]; rw [valAt_eq hi ha, he0]; rfl, hx⟩
    · rw [rl_sameV h]; exact ⟨_, by simp only [Option.elim]; rw [valAt_eq hi1 hb, he1]; rfl, hy⟩
    · rw [rl_sameV h]; exact ⟨_, by simp only [Option.elim]; rw [valAt_eq hi2 hd, he2]; rfl, hz⟩

theorem rl_propV (k : Key) {α : Type} (v : α → Fin M.size) (x y : α) :
    Rl M (fPropV m c k x y) v ↔ ∃ o d, (o, k, d) ∈ I.graph.props ∧
      valAt m w I (v x) = some o.toValue ∧ valAt m w I (v y) = some (.data d) := by
  simp only [fPropV, rl_ex, rl_and, Option.elim]
  constructor
  · rintro ⟨a, b, d, ha, hab, hbd, hxa, hkb, hyd⟩
    obtain ⟨i, hi, hai, hk⟩ := (rl_firstK_occ h _ _ (some (some none))).mp ha
    obtain ⟨hi1, hbi⟩ := (rl_nextFirst_occ h hi _ (some (some none)) (some none) hai).mp hab
    obtain ⟨hi2, hdi⟩ := (rl_nextFirst_occ h hi1 _ (some none) none hbi).mp hbd
    have hk' : (occ I)[i].1.isPropObjK := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hk; exact hk
    obtain ⟨o, k', d', hmem, hoc, h1, h2⟩ := occ_propObj (List.getElem?_eq_getElem hi) hk'
    obtain ⟨hi1', he1⟩ := getElem_of_getElem? h1
    obtain ⟨hi2', he2⟩ := getElem_of_getElem? h2
    have hkk := (rl_numIs_occ h hi1 k.bits _ (some none) hbi).mp hkb
    rw [he1] at hkk
    have : k' = k := bits_inj hkk
    subst this
    rw [rl_sameV h] at hxa hyd
    obtain ⟨c1, hc1, hc1'⟩ := hxa
    obtain ⟨c3, hc3, hc3'⟩ := hyd
    simp only at hc1 hc1' hc3 hc3'
    rw [valAt_eq hi hai, ← hoc, valOf_objOcc_prop] at hc1
    rw [valAt_eq hi2 hdi, he2] at hc3
    cases hc1; cases hc3
    exact ⟨o, d', hmem, hc1', hc3'⟩
  · rintro ⟨o, d, hmem, hx, hy⟩
    obtain ⟨i, h0, h1, h2⟩ := occ_of_prop hmem
    obtain ⟨hi, he0⟩ := getElem_of_getElem? h0
    obtain ⟨hi1, he1⟩ := getElem_of_getElem? h1
    obtain ⟨hi2, he2⟩ := getElem_of_getElem? h2
    obtain ⟨pa, ha⟩ := occ_pos h hi
    obtain ⟨pb, hb⟩ := occ_pos h hi1
    obtain ⟨pd, hd⟩ := occ_pos h hi2
    refine ⟨pa, pb, pd, (rl_firstK_occ h _ _ _).mpr ⟨i, hi, ha, ?_⟩,
      (rl_nextFirst_occ h hi _ _ _ ha).mpr ⟨hi1, hb⟩,
      (rl_nextFirst_occ h hi1 _ _ _ hb).mpr ⟨hi2, hd⟩, ?_, ?_, ?_⟩
    · rw [he0]; rcases objOcc_fst Kind.propObjN Kind.propObjE o with e | e <;> simp [e]
    · rw [rl_sameV h]
      exact ⟨_, by simp only; rw [valAt_eq hi ha, he0, valOf_objOcc_prop], hx⟩
    · exact (rl_numIs_occ h hi1 k.bits _ _ hb).mpr (by rw [he1])
    · rw [rl_sameV h]; exact ⟨_, by simp only; rw [valAt_eq hi2 hd, he2]; rfl, hy⟩

theorem rl_labelV (l : Label) {α : Type} (v : α → Fin M.size) (x : α) :
    Rl M (fLabelV m c l x) v ↔ ∃ o, (o, l) ∈ I.graph.labels ∧
      valAt m w I (v x) = some o.toValue := by
  simp only [fLabelV, rl_ex, rl_and, Option.elim]
  constructor
  · rintro ⟨a, b, ha, hab, hxa, hlb⟩
    obtain ⟨i, hi, hai, hk⟩ := (rl_firstK_occ h _ _ (some none)).mp ha
    obtain ⟨hi1, hbi⟩ := (rl_nextFirst_occ h hi _ (some none) none hai).mp hab
    have hk' : (occ I)[i].1.isLabObjK := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hk; exact hk
    obtain ⟨o, l', hmem, hoc, h1⟩ := occ_labObj (List.getElem?_eq_getElem hi) hk'
    obtain ⟨hi1', he1⟩ := getElem_of_getElem? h1
    have hll := (rl_numIs_occ h hi1 l.bits _ none hbi).mp hlb
    rw [he1] at hll
    have : l' = l := bits_inj hll
    subst this
    rw [rl_sameV h] at hxa
    obtain ⟨c1, hc1, hc1'⟩ := hxa
    simp only at hc1 hc1'
    rw [valAt_eq hi hai, ← hoc, valOf_objOcc_lab] at hc1
    cases hc1
    exact ⟨o, hmem, hc1'⟩
  · rintro ⟨o, hmem, hx⟩
    obtain ⟨i, h0, h1⟩ := occ_of_label hmem
    obtain ⟨hi, he0⟩ := getElem_of_getElem? h0
    obtain ⟨hi1, he1⟩ := getElem_of_getElem? h1
    obtain ⟨pa, ha⟩ := occ_pos h hi
    obtain ⟨pb, hb⟩ := occ_pos h hi1
    refine ⟨pa, pb, (rl_firstK_occ h _ _ _).mpr ⟨i, hi, ha, ?_⟩,
      (rl_nextFirst_occ h hi _ _ _ ha).mpr ⟨hi1, hb⟩, ?_, ?_⟩
    · rw [he0]; rcases objOcc_fst Kind.labObjN Kind.labObjE o with e | e <;> simp [e]
    · rw [rl_sameV h]
      exact ⟨_, by simp only; rw [valAt_eq hi ha, he0, valOf_objOcc_lab], hx⟩
    · exact (rl_numIs_occ h hi1 l.bits _ _ hb).mpr (by rw [he1])

theorem valAt_surj (a : Value) (ha : ValIn I.graph a) : ∃ x : Fin M.size, valAt m w I x = some a := by
  cases a with
  | node n =>
    obtain ⟨i, hocc⟩ := occ_of_node (I := I) ha
    obtain ⟨hi, he⟩ := getElem_of_getElem? hocc
    obtain ⟨p, hp⟩ := occ_pos h hi
    exact ⟨p, by rw [valAt_eq hi hp, he]; rfl⟩
  | edge e =>
    obtain ⟨s, t, hst⟩ := ha
    obtain ⟨i, hocc, -, -⟩ := occ_of_edge hst
    obtain ⟨hi, he⟩ := getElem_of_getElem? hocc
    obtain ⟨p, hp⟩ := occ_pos h hi
    exact ⟨p, by rw [valAt_eq hi hp, he]; rfl⟩
  | data d =>
    obtain ⟨o, k, hmem⟩ := ha
    obtain ⟨i, -, -, hocc⟩ := occ_of_prop hmem
    obtain ⟨hi, he⟩ := getElem_of_getElem? hocc
    obtain ⟨p, hp⟩ := occ_pos h hi
    exact ⟨p, by rw [valAt_eq hi hp, he]; rfl⟩

/-- **The representation of the graph of an encoded instance in its word structure.** -/
noncomputable def theRep : GRep M I.graph where
  toGFm := gfm m c
  val := valAt m w I
  same_spec := rl_sameV h
  isNode_spec := rl_isNodeV h
  edge_spec := rl_edgeV h
  prop_spec := fun k => rl_propV h k
  label_spec := fun l => rl_labelV h l
  surj := valAt_surj h

end Semantics

end Proof
