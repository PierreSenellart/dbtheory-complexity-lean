import Proof.Cert

/-!
# Completeness of the certificate: a yes-instance has a certificate
-/

open FirstOrder Language Structure Spec Problem

open Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace LTT

variable {A : Type} [L.Structure A] [Fintype A]

/-- A trivially valid transformation. -/
def trivialρ : Transformation := wholeTransformation (.node 0 []) (.node 0 [])

/-- Yes-instances, with one transformation per mark. -/
theorem holds_marks (hW : WF A) (h : Holds A) :
    ∃ f : A → Transformation, (∀ m, (f m).IsValid) ∧
      ∀ p u w : A, Fst p u → Snd p w → T u = T w ∨
        ∃ m, IsMark m ∧ Transforms (f m) (T u) (T w) := by
  obtain ⟨Γ, hlen, hval, hex⟩ := h
  rw [Nat.card_eq_fintype_card] at hlen
  let e := Fintype.equivFin {x : A // IsMark x}
  let ι : Fin Γ.length → {x : A // IsMark x} := fun j => e.symm (Fin.castLE hlen j)
  have hι : Function.Injective ι := by
    intro a b hab
    have := e.symm.injective hab
    exact Fin.castLE_injective hlen this
  let f : A → Transformation := fun m =>
    if hm : ∃ j, (ι j).1 = m then Γ[Classical.choose hm] else trivialρ
  refine ⟨f, fun m => ?_, fun p u w hu hw => ?_⟩
  · simp only [f]
    split
    · exact hval _ (List.getElem_mem _)
    · exact wholeTransformation_valid _ _
  · obtain ⟨t, t', ht, ht', k, hk, hs⟩ := hex p u w hu hw
    rw [← T_eq_of_repr hW ht, ← T_eq_of_repr hW ht'] at hs
    have hk' : k ≤ 1 := hk
    interval_cases k
    · exact Or.inl hs
    · obtain ⟨t'', ⟨ρ, hρ, htr⟩, rfl⟩ := hs
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hρ
      refine Or.inr ⟨(ι ⟨j, hj⟩).1, (ι ⟨j, hj⟩).2, ?_⟩
      have hm : ∃ j', (ι j').1 = (ι ⟨j, hj⟩).1 := ⟨_, rfl⟩
      have hc : Classical.choose hm = ⟨j, hj⟩ := hι (Subtype.ext (Classical.choose_spec hm))
      simp only [f, dif_pos hm]
      have : Γ[Classical.choose hm] = Γ[j] := by simp only [hc, Fin.getElem_fin]
      rw [this]
      exact htr

section Data

variable (f : A → Transformation)

/-- The explanation data of a source root `u`. -/
structure Wit (u : A) where
  p : A
  w : A
  m : A
  v : List ℕ
  β : Valuation
  hp : Fst p u
  hw : Snd p w
  hm : IsMark m
  hsub : (T u).subtree? v = some ((f m).body.inst β)
  hrep : T w = (T u).replaceAt v ((f m).head.inst β)

/-- The explained source roots. -/
abbrev S := {u : A // Nonempty (Wit f u)}

/-- The chosen explanation data. -/
def wit (s : S f) : Wit f s.1 := Classical.choice s.2

variable {f}

theorem hole_ex (hW : WF A) (s : S f) :
    ∃ y, nodeOf s.1 (wit f s).v = some y ∧ T y = (f (wit f s).m).body.inst (wit f s).β := by
  have h := (wit f s).hsub
  rw [subtree_T hW] at h
  cases hn : nodeOf s.1 (wit f s).v with
  | none => rw [hn] at h; simp at h
  | some y =>
    rw [hn, Option.map_some, Option.some.injEq] at h
    exact ⟨y, rfl, h⟩

theorem thole_ex (hW : WF A) (s : S f) :
    ∃ y, nodeOf (wit f s).w (wit f s).v = some y ∧
      T y = (f (wit f s).m).head.inst (wit f s).β := by
  have h0 := (wit f s).hsub
  have h := subtree?_replaceAt (T s.1) (wit f s).v ((f (wit f s).m).head.inst (wit f s).β)
    (by rw [h0]; rfl)
  rw [← (wit f s).hrep, subtree_T hW] at h
  cases hn : nodeOf (wit f s).w (wit f s).v with
  | none => rw [hn] at h; simp at h
  | some y =>
    rw [hn, Option.map_some, Option.some.injEq] at h
    exact ⟨y, rfl, h⟩

variable (f)

/-- The root of the rewritten subtree in the source tree. -/
def hole (s : S f) : A :=
  if h : ∃ y, nodeOf s.1 (wit f s).v = some y ∧ T y = (f (wit f s).m).body.inst (wit f s).β
  then Classical.choose h else s.1

/-- The root of the rewritten subtree in the target tree. -/
def thole (s : S f) : A :=
  if h : ∃ y, nodeOf (wit f s).w (wit f s).v = some y ∧
      T y = (f (wit f s).m).head.inst (wit f s).β
  then Classical.choose h else s.1

variable {f}

theorem hole_spec (hW : WF A) (s : S f) :
    nodeOf s.1 (wit f s).v = some (hole f s) ∧
      T (hole f s) = (f (wit f s).m).body.inst (wit f s).β := by
  rw [hole, dif_pos (hole_ex hW s)]
  exact Classical.choose_spec (hole_ex hW s)

theorem thole_spec (hW : WF A) (s : S f) :
    nodeOf (wit f s).w (wit f s).v = some (thole f s) ∧
      T (thole f s) = (f (wit f s).m).head.inst (wit f s).β := by
  rw [thole, dif_pos (thole_ex hW s)]
  exact Classical.choose_spec (thole_ex hW s)

theorem src_root (hW : WF A) (s : S f) : IsRoot s.1 := fst_root hW (wit f s).hp
theorem tgt_root (hW : WF A) (s : S f) : IsRoot (wit f s).w := snd_root hW (wit f s).hw

theorem hole_inT (hW : WF A) (s : S f) : InT s.1 (hole f s) :=
  nodeOf_inT hW _ _ _ (hole_spec hW s).1

theorem thole_inT (hW : WF A) (s : S f) : InT (wit f s).w (thole f s) :=
  nodeOf_inT hW _ _ _ (thole_spec hW s).1

/-- Two explained roots whose trees meet are equal. -/
theorem S_eq_of_src (hW : WF A) {s s' : S f} {y : A} (h : InT s.1 y) (h' : InT s'.1 y) :
    s = s' :=
  Subtype.ext (root_unique hW (src_root hW s) (src_root hW s') h h')

theorem S_eq_of_tgt (hW : WF A) {s s' : S f} {y : A} (h : InT (wit f s).w y)
    (h' : InT (wit f s').w y) : s = s' := by
  have e1 := root_unique hW (tgt_root hW s) (tgt_root hW s') h h'
  have e2 := snd_pair_unique hW (wit f s).hw (e1 ▸ (wit f s').hw)
  exact Subtype.ext (fst_unique hW (wit f s').hp (e2 ▸ (wit f s).hp))

theorem not_src_tgt (hW : WF A) {s s' : S f} {y : A} (h : InT s.1 y)
    (h' : InT (wit f s').w y) : False := by
  have e1 := root_unique hW (src_root hW s) (tgt_root hW s') h h'
  exact not_fst_snd hW (wit f s).hp (e1 ▸ (wit f s').hw)

variable (f)

/-- The marks used by some explained pair. -/
def Used (m : A) : Prop := ∃ s : S f, (wit f s).m = m

/-- The representative explained root of a used mark. -/
def rep (m : A) (h : Used f m) : S f := Classical.choose h

theorem rep_spec (m : A) (h : Used f m) : (wit f (rep f m h)).m = m := Classical.choose_spec h

/-- The carrier of the body (`b = false`) or head (`b = true`) of the transformation of a used
mark. -/
def car (m : A) (h : Used f m) : Bool → A
  | false => hole f (rep f m h)
  | true => thole f (rep f m h)

/-- The body or the head of the transformation of `m`. -/
def side (m : A) : Bool → Pattern
  | false => (f m).body
  | true => (f m).head

/-- `x` is at a position of the pattern `σ` read from `r`, labelled `ℓ`. -/
def At (r : A) (σ : Pattern) (x : A) (ℓ : PLabel) : Prop :=
  ∃ w cs, nodeOf r w = some x ∧ σ.subtree? w = some (.node ℓ cs)

variable {f}

theorem car_inT (hW : WF A) (m : A) (h : Used f m) (b : Bool) :
    InT (if b then (wit f (rep f m h)).w else (rep f m h).1) (car f m h b) := by
  cases b
  · exact hole_inT hW _
  · exact thole_inT hW _

/-- A node is at a position of at most one carrier, with a single label. -/
theorem at_unique (hW : WF A) {m1 m2 x : A} {h1 : Used f m1} {h2 : Used f m2} {b1 b2 : Bool}
    {ℓ1 ℓ2 : PLabel} (H1 : At (car f m1 h1 b1) (side f m1 b1) x ℓ1)
    (H2 : At (car f m2 h2 b2) (side f m2 b2) x ℓ2) : m1 = m2 ∧ b1 = b2 ∧ ℓ1 = ℓ2 := by
  obtain ⟨w1, cs1, hx1, hσ1⟩ := H1
  obtain ⟨w2, cs2, hx2, hσ2⟩ := H2
  have i1 := inT_trans hW (car_inT hW m1 h1 b1) (nodeOf_inT hW _ _ _ hx1)
  have i2 := inT_trans hW (car_inT hW m2 h2 b2) (nodeOf_inT hW _ _ _ hx2)
  have key : m1 = m2 ∧ b1 = b2 := by
    cases b1 <;> cases b2 <;> simp only [Bool.false_eq_true, if_false, if_true] at i1 i2
    · have := S_eq_of_src hW i1 i2
      refine ⟨?_, rfl⟩
      rw [← rep_spec f m1 h1, ← rep_spec f m2 h2, this]
    · exact (not_src_tgt hW i1 i2).elim
    · exact (not_src_tgt hW i2 i1).elim
    · have := S_eq_of_tgt hW i1 i2
      refine ⟨?_, rfl⟩
      rw [← rep_spec f m1 h1, ← rep_spec f m2 h2, this]
  obtain ⟨rfl, rfl⟩ := key
  refine ⟨rfl, rfl, ?_⟩
  have := nodeOf_inj hW w1 w2 _ x hx1 hx2
  subst this
  rw [hσ1] at hσ2
  simp only [Option.some.injEq, OTree.node.injEq] at hσ2
  exact hσ2.1

end Data


section Rels

variable (f : A → Transformation)

/-- The source or target root of the rewritten subtree. -/
def tgtOf (s : S f) : Bool → A
  | false => hole f s
  | true => thole f s

/-- The name of the variable `ℓ` of the transformation of `m`: a body node labelled `ℓ`. -/
def nameOf (m : A) (h : Used f m) (ℓ : PLabel) : A :=
  if hh : ∃ x, At (car f m h false) (side f m false) x ℓ then Classical.choose hh
  else car f m h false

/-- `x` is a carrier node labelled `ℓ`. -/
def Lab (x : A) (ℓ : PLabel) : Prop :=
  ∃ m, ∃ h : Used f m, ∃ b, At (car f m h b) (side f m b) x ℓ

/-- The match relations (body for `b = false`, head for `b = true`). -/
def Mt (b : Bool) (x y : A) : Prop :=
  ∃ s : S f, ∃ w σw, (side f (wit f s).m b).subtree? w = some σw ∧
    nodeOf (car f (wit f s).m ⟨s, rfl⟩ b) w = some x ∧ nodeOf (tgtOf f s b) w = some y

/-- The certificate built from a solution. -/
def theRels : Rels A where
  idx c d := sibIdx c = sibIdx d
  e x y := T x = T y
  c x x' := ∃ s : S f, ∃ π, (π = (wit f s).v ∨ ¬(wit f s).v <+: π) ∧ nodeOf s.1 π = some x ∧
    nodeOf (wit f s).w π = some x'
  mb := Mt f false
  mh := Mt f true
  vn x z := ∃ m, ∃ h : Used f m, ∃ b ℓ, ℓ.IsVar ∧ At (car f m h b) (side f m b) x ℓ ∧
    z = nameOf f m h ℓ
  rb m x := ∃ h : Used f m, x = car f m h false
  rh m x := ∃ h : Used f m, x = car f m h true
  hs y := ∃ s : S f, y = hole f s
  ht y := ∃ s : S f, y = thole f s
  tv x := ∃ n, Lab f x (.tvar n)
  nv x := ∃ n, Lab f x (.nvar n)

end Rels

section Proofs

variable {f : A → Transformation} (hW : WF A) (hf : ∀ m, (f m).IsValid)
include hW hf

theorem side_tp (m : A) (b : Bool) : IsTreePattern (side f m b) := by
  cases b
  · exact (hf m).1
  · exact (hf m).2.1

theorem T_tgt (s : S f) (b : Bool) :
    T (tgtOf f s b) = (side f (wit f s).m b).inst (wit f s).β := by
  cases b
  · exact (hole_spec hW s).2
  · exact (thole_spec hW s).2

theorem T_car (m : A) (h : Used f m) (b : Bool) :
    T (car f m h b) = (side f m b).inst (wit f (rep f m h)).β := by
  have := T_tgt hW hf (rep f m h) b
  rw [rep_spec] at this
  cases b <;> exact this

omit hf in
theorem pos_node {r : A} {σ : Pattern} {β : Valuation} (hT : T r = σ.inst β)
    (hσ : IsTreePattern σ) {w : List ℕ} {σw : Pattern} (h : σ.subtree? w = some σw) :
    ∃ x, nodeOf r w = some x ∧ T x = σw.inst β ∧ IsTreePattern σw := by
  obtain ⟨h1, h2⟩ := inst_subtree β w σ σw hσ h
  rw [← hT, subtree_T hW] at h1
  cases hn : nodeOf r w with
  | none => rw [hn] at h1; simp at h1
  | some x =>
    rw [hn, Option.map_some, Option.some.injEq] at h1
    exact ⟨x, rfl, h1, h2⟩

omit hf in
theorem lab_kids_of_T {x : A} {a : ℕ} {cs : List (OTree ℕ)} (h : T x = .node a cs) :
    lab x = a ∧ (kids x).map T = cs := by
  rw [T_eq hW x] at h
  simp only [OTree.node.injEq] at h
  exact h

/-- The children positions of a non-tree-variable pattern node. -/
theorem kids_pos {r1 r2 : A} {σ : Pattern} {β1 β2 : Valuation} {w : List ℕ} {ℓ : PLabel}
    {cs : List Pattern} (hℓ : ∀ n, ℓ ≠ .tvar n) (hσw : σ.subtree? w = some (.node ℓ cs))
    {x y : A} (hx : nodeOf r1 w = some x) (hy : nodeOf r2 w = some y)
    (hTx : T x = Pattern.inst β1 (.node ℓ cs)) (hTy : T y = Pattern.inst β2 (.node ℓ cs)) :
    List.Forall₂ (fun a b => ∃ w' σw', σ.subtree? w' = some σw' ∧ nodeOf r1 w' = some a ∧
      nodeOf r2 w' = some b) (kids x) (kids y) := by
  have hlen : ∀ {z : A} {β : Valuation}, T z = Pattern.inst β (.node ℓ cs) →
      (kids z).length = cs.length := by
    intro z β hz
    cases ℓ with
    | sym a =>
      simp only [Pattern.inst] at hz
      have := congrArg List.length (lab_kids_of_T hW hz).2
      simpa using this
    | nvar n =>
      simp only [Pattern.inst] at hz
      have := congrArg List.length (lab_kids_of_T hW hz).2
      simpa using this
    | tvar n => exact absurd rfl (hℓ n)
  rw [List.forall₂_iff_get]
  refine ⟨(hlen hTx).trans (hlen hTy).symm, fun k h1 h2 => ?_⟩
  simp only [List.get_eq_getElem]
  have hk : k < cs.length := (hlen hTx) ▸ h1
  refine ⟨w ++ [k], cs[k], ?_, ?_, ?_⟩
  · rw [subtree?_append', hσw]
    simp [OTree.subtree?, List.getElem?_eq_getElem hk]
  · rw [nodeOf_append, hx, Option.bind_some, nodeOf_cons, List.getElem?_eq_getElem h1]
    rfl
  · rw [nodeOf_append, hy, Option.bind_some, nodeOf_cons, List.getElem?_eq_getElem h2]
    rfl

/-- What a match pair tells. -/
theorem mt_info {b : Bool} {x y : A} (h : Mt f b x y) :
    ∃ s : S f, ∃ w ℓ cs, (side f (wit f s).m b).subtree? w = some (.node ℓ cs) ∧
      nodeOf (car f (wit f s).m ⟨s, rfl⟩ b) w = some x ∧ nodeOf (tgtOf f s b) w = some y ∧
      T x = Pattern.inst (wit f (rep f (wit f s).m ⟨s, rfl⟩)).β (.node ℓ cs) ∧
      T y = Pattern.inst (wit f s).β (.node ℓ cs) ∧ IsTreePattern (OTree.node ℓ cs) ∧
      At (car f (wit f s).m ⟨s, rfl⟩ b) (side f (wit f s).m b) x ℓ := by
  obtain ⟨s, w, ⟨ℓ, cs⟩, hσ, hx, hy⟩ := h
  obtain ⟨x', hx', hTx, htp⟩ := pos_node hW (T_car hW hf _ ⟨s, rfl⟩ b) (side_tp hW hf _ b) hσ
  obtain ⟨y', hy', hTy, -⟩ := pos_node hW (T_tgt hW hf s b) (side_tp hW hf _ b) hσ
  rw [hx] at hx'
  rw [hy] at hy'
  cases hx'
  cases hy'
  exact ⟨s, w, ℓ, cs, hσ, hx, hy, hTx, hTy, htp, w, cs, hx, hσ⟩

omit hf in
theorem tv_iff_of_at {m x : A} {h : Used f m} {b : Bool} {ℓ : PLabel}
    (hat : At (car f m h b) (side f m b) x ℓ) : (theRels f).tv x ↔ ∃ n, ℓ = .tvar n := by
  constructor
  · rintro ⟨n, m', h', b', hat'⟩
    exact ⟨n, (at_unique hW hat hat').2.2⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, m, h, b, hat⟩

omit hf in
theorem nv_iff_of_at {m x : A} {h : Used f m} {b : Bool} {ℓ : PLabel}
    (hat : At (car f m h b) (side f m b) x ℓ) : (theRels f).nv x ↔ ∃ n, ℓ = .nvar n := by
  constructor
  · rintro ⟨n, m', h', b', hat'⟩
    exact ⟨n, (at_unique hW hat hat').2.2⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, m, h, b, hat⟩

omit hf in
theorem vn_of_at {m x z : A} {h : Used f m} {b : Bool} {ℓ : PLabel}
    (hat : At (car f m h b) (side f m b) x ℓ) (hvn : (theRels f).vn x z) :
    z = nameOf f m h ℓ := by
  obtain ⟨m', h', b', ℓ', -, hat', rfl⟩ := hvn
  obtain ⟨rfl, rfl, rfl⟩ := at_unique hW hat hat'
  rfl

theorem nameOf_spec {m : A} (h : Used f m) {ℓ : PLabel}
    (hℓ : ℓ ∈ (f m).body.labels) : At (car f m h false) (side f m false) (nameOf f m h ℓ) ℓ := by
  obtain ⟨w, cs, hw⟩ := (mem_labels_iff _ ℓ).mp hℓ
  obtain ⟨x, hx, -, -⟩ := pos_node hW (T_car hW hf m h false) (side_tp hW hf m false) hw
  have hex : ∃ x, At (car f m h false) (side f m false) x ℓ := ⟨x, w, cs, hx, hw⟩
  rw [nameOf, dif_pos hex]
  exact Classical.choose_spec hex

theorem nameOf_inj {m : A} (h : Used f m) {ℓ ℓ' : PLabel} (hℓ : ℓ ∈ (f m).body.labels)
    (hℓ' : ℓ' ∈ (f m).body.labels) (he : nameOf f m h ℓ = nameOf f m h ℓ') : ℓ = ℓ' := by
  have h1 := nameOf_spec hW hf h hℓ
  have h2 := nameOf_spec hW hf h hℓ'
  rw [he] at h1
  exact (at_unique hW h1 h2).2.2

theorem at_mem_labels {m x : A} {h : Used f m} {b : Bool} {ℓ : PLabel}
    (hat : At (car f m h b) (side f m b) x ℓ) : ℓ ∈ (side f m b).labels := by
  obtain ⟨w, cs, -, hw⟩ := hat
  exact (mem_labels_iff _ ℓ).mpr ⟨w, cs, hw⟩

theorem body_of_var {m x : A} {h : Used f m} {b : Bool} {ℓ : PLabel} (hv : ℓ.IsVar)
    (hat : At (car f m h b) (side f m b) x ℓ) : ℓ ∈ (f m).body.labels := by
  have hl := at_mem_labels hW hf hat
  cases b
  · exact hl
  · exact (hf m).2.2 ℓ hl hv

theorem cc_mt (b : Bool) {x y : A} (hxy : Mt f b x y) (hnt : ¬(theRels f).tv x) :
    CC (theRels f).idx (Mt f b) x y := by
  obtain ⟨s, w, ℓ, cs, hσ, hx, hy, hTx, hTy, -, hat⟩ := mt_info hW hf hxy
  have hℓ : ∀ n, ℓ ≠ .tvar n := fun n hn => hnt ((tv_iff_of_at hW hat).mpr ⟨n, hn⟩)
  show CC (fun c d : A => sibIdx c = sibIdx d) (Mt f b) x y
  rw [cc_iff hW (idxOK_sibIdx hW)]
  refine (kids_pos hW hf hℓ hσ hx hy hTx hTy).imp fun {a c} ⟨w', σw', h1, h2, h3⟩ => ?_
  exact ⟨s, w', σw', h1, h2, h3⟩

theorem labEq_mt_sym (b : Bool) {x y : A} (hxy : Mt f b x y) (hnt : ¬(theRels f).tv x)
    (hnn : ¬(theRels f).nv x) : LabEq x y := by
  obtain ⟨s, w, ℓ, cs, hσ, hx, hy, hTx, hTy, -, hat⟩ := mt_info hW hf hxy
  rw [labEq_iff hW]
  cases ℓ with
  | sym a =>
    simp only [Pattern.inst] at hTx hTy
    rw [(lab_kids_of_T hW hTx).1, (lab_kids_of_T hW hTy).1]
  | nvar n => exact absurd ((nv_iff_of_at hW hat).mpr ⟨n, rfl⟩) hnn
  | tvar n => exact absurd ((tv_iff_of_at hW hat).mpr ⟨n, rfl⟩) hnt

theorem mb_src {x y : A} (hxy : Mt f false x y) :
    ∃ s : S f, Mt f false x y ∧ InT s.1 y ∧ ∃ w ℓ cs,
      (f (wit f s).m).body.subtree? w = some (.node ℓ cs) ∧
      T y = Pattern.inst (wit f s).β (.node ℓ cs) ∧
      At (car f (wit f s).m ⟨s, rfl⟩ false) (side f (wit f s).m false) x ℓ := by
  obtain ⟨s, w, ℓ, cs, hσ, hx, hy, hTx, hTy, -, hat⟩ := mt_info hW hf hxy
  exact ⟨s, hxy, inT_trans hW (hole_inT hW s) (nodeOf_inT hW _ _ _ hy), w, ℓ, cs, hσ, hTy, hat⟩

/-- Consistency of the body matches. -/
theorem mb_consistent {x y x2 y2 z : A} {ℓ ℓ2 : PLabel} (hv : ℓ.IsVar) (hv2 : ℓ2.IsVar)
    (h1 : Mt f false x y) (h2 : Mt f false x2 y2) (hl1 : Lab f x ℓ) (hl2 : Lab f x2 ℓ2)
    (hz1 : (theRels f).vn x z) (hz2 : (theRels f).vn x2 z) (hst : SameTree y y2) :
    ∃ s : S f, InT s.1 y ∧ ∃ cs cs2, T y = Pattern.inst (wit f s).β (.node ℓ cs) ∧
      T y2 = Pattern.inst (wit f s).β (.node ℓ cs2) ∧ ℓ = ℓ2 := by
  obtain ⟨s, -, hys, w, ℓa, cs, hσ, hTy, hat⟩ := mb_src hW hf h1
  obtain ⟨s2, -, hys2, w2, ℓb, cs2, hσ2, hTy2, hat2⟩ := mb_src hW hf h2
  have es : s2 = s := by
    obtain ⟨r0, hr1, hr2⟩ := hst
    have := inT_of_root hW (src_root hW s) hys hr1
    exact S_eq_of_src hW hys2 (inT_trans hW this hr2)
  subst es
  obtain ⟨m1, h1', b1, hat1⟩ := hl1
  obtain ⟨m2, h2', b2, hat2'⟩ := hl2
  obtain ⟨-, -, rfl⟩ := at_unique hW hat hat1
  obtain ⟨-, -, rfl⟩ := at_unique hW hat2 hat2'
  have e1 := vn_of_at hW hat hz1
  have e2 := vn_of_at hW hat2 hz2
  have hℓ := nameOf_inj hW hf ⟨s2, rfl⟩ (body_of_var hW hf hv hat) (body_of_var hW hf hv2 hat2)
    (e1.symm.trans e2)
  subst hℓ
  exact ⟨s2, hys, cs, cs2, hTy, hTy2, rfl⟩

theorem inPat_of_at {m x : A} {h : Used f m} {b : Bool} {ℓ : PLabel}
    (hat : At (car f m h b) (side f m b) x ℓ) : InPat (theRels f).tv (car f m h b) x := by
  obtain ⟨w, cs, hx, hσ⟩ := hat
  refine ⟨nodeOf_inT hW _ _ _ hx, fun x0 ⟨htv, hin, hanc⟩ => ?_⟩
  obtain ⟨w0, hw0⟩ := (inT_iff_nodeOf hW _ _).mp hin
  obtain ⟨w1, hw1⟩ := (inT_iff_nodeOf hW x0 x).mp (Or.inr hanc)
  have hc : nodeOf (car f m h b) (w0 ++ w1) = some x := by
    rw [nodeOf_append, hw0, Option.bind_some, hw1]
  have e := nodeOf_inj hW _ _ _ _ hx hc
  subst e
  rw [subtree?_append'] at hσ
  cases hσ0 : (side f m b).subtree? w0 with
  | none => rw [hσ0] at hσ; simp at hσ
  | some σ0 =>
    rw [hσ0, Option.bind_some] at hσ
    have htp0 := (inst_subtree (wit f (rep f m h)).β w0 _ σ0 (side_tp hW hf m b) hσ0).2
    obtain ⟨ℓ0, cs0⟩ := σ0
    obtain ⟨n, m', h', b', hat'⟩ := htv
    obtain ⟨-, -, rfl⟩ := at_unique hW ⟨w0, cs0, hw0, hσ0⟩ hat'
    cases htp0
    cases w1 with
    | nil =>
      simp only [nodeOf_nil, Option.some.injEq] at hw1
      subst hw1
      exact anc_irrefl hW _ hanc
    | cons i w1 => simp [OTree.subtree?] at hσ

omit hf in
theorem inPat_pos_aux (TV : A → Prop) : ∀ (π : List ℕ) (r x : A) (σ : Pattern) (β : Valuation),
    T r = σ.inst β → IsTreePattern σ →
    (∀ w n cs x0, σ.subtree? w = some (.node (.tvar n) cs) → nodeOf r w = some x0 → TV x0) →
    nodeOf r π = some x → InPat TV r x → (σ.subtree? π).isSome
  | [], _, _, _, _, _, _, _, _, _ => rfl
  | i :: π, r, x, σ, β, hT, hσ, htv, hx, hin => by
    have hanc := nodeOf_anc hW r x i π hx
    have key : ∀ (ℓ : PLabel) (cs : List Pattern), σ = .node ℓ cs → (∀ c ∈ cs, IsTreePattern c) →
        (∃ a, T r = .node a (cs.map (Pattern.inst β))) → (σ.subtree? (i :: π)).isSome := by
      rintro ℓ cs rfl hcs ⟨a, ha⟩
      rw [nodeOf_cons] at hx
      cases hc : (kids r)[i]? with
      | none => rw [hc] at hx; simp at hx
      | some c =>
        rw [hc, Option.bind_some] at hx
        have hkm := (lab_kids_of_T hW ha).2
        have hci : (cs.map (Pattern.inst β))[i]? = some (T c) := by
          rw [← hkm, List.getElem?_map, hc]; rfl
        rw [List.getElem?_map] at hci
        cases hcs' : cs[i]? with
        | none => rw [hcs'] at hci; simp at hci
        | some ci =>
          rw [hcs', Option.map_some, Option.some.injEq] at hci
          have hchild := child_of_getElem? hc
          have IH := inPat_pos_aux TV π c x ci β hci.symm (hcs ci (List.mem_of_getElem? hcs'))
            (fun w n cs0 x0 h1 h2 => htv (i :: w) n cs0 x0
              (by simp only [OTree.subtree?, hcs', Option.bind_some]; exact h1)
              (by rw [nodeOf_cons, hc, Option.bind_some]; exact h2))
            hx (inPat_child hW hchild (nodeOf_inT hW _ _ _ hx) hin)
          simp only [OTree.subtree?, hcs', Option.bind_some]
          exact IH
    cases hσ with
    | tvar X =>
      exact absurd ⟨htv [] X [] r rfl rfl, Or.inl rfl, hanc⟩ (hin.2 r)
    | sym a cs hcs =>
      exact key _ cs rfl hcs ⟨a, by rw [hT]; simp [Pattern.inst]⟩
    | nvar n cs hcs =>
      exact key _ cs rfl hcs ⟨β.node n, by rw [hT]; simp [Pattern.inst]⟩

theorem at_of_inPat {m x : A} {h : Used f m} {b : Bool}
    (hin : InPat (theRels f).tv (car f m h b) x) : ∃ ℓ, At (car f m h b) (side f m b) x ℓ := by
  obtain ⟨π, hπ⟩ := (inT_iff_nodeOf hW _ _).mp hin.1
  have := inPat_pos_aux hW (theRels f).tv π _ x _ _ (T_car hW hf m h b) (side_tp hW hf m b)
    (fun w n cs x0 h1 h2 => ⟨n, m, h, b, w, cs, h2, h1⟩) hπ hin
  cases hs : (side f m b).subtree? π with
  | none => rw [hs] at this; simp at this
  | some σπ =>
    obtain ⟨ℓ, cs⟩ := σπ
    exact ⟨ℓ, π, cs, hπ, hs⟩

/-- The head variables occur in the body, at a matched node of the same pair. -/
theorem mh_var {x y : A} {ℓ : PLabel} (hv : ℓ.IsVar) (hxy : Mt f true x y) (hl : Lab f x ℓ) :
    ∃ x2 y2 z, (theRels f).vn x z ∧ (theRels f).vn x2 z ∧ Lab f x2 ℓ ∧
      Mt f false x2 y2 ∧ SamePair y2 y ∧ ∃ s : S f, ∃ cs cs',
        T y2 = Pattern.inst (wit f s).β (.node ℓ cs) ∧
        T y = Pattern.inst (wit f s).β (.node ℓ cs') := by
  obtain ⟨s, w, ℓ0, cs, hσ, hx, hy, hTx, hTy, -, hat⟩ := mt_info hW hf hxy
  obtain ⟨m', h', b', hat'⟩ := hl
  obtain ⟨-, -, rfl⟩ := at_unique hW hat hat'
  have hU : Used f (wit f s).m := ⟨s, rfl⟩
  have hb := body_of_var hW hf hv hat
  have hat2 := nameOf_spec hW hf hU hb
  obtain ⟨w3, cs3, hx3, hσ3⟩ := hat2
  obtain ⟨y2, hy2, hTy2, -⟩ := pos_node hW (T_tgt hW hf s false) (side_tp hW hf _ false) hσ3
  refine ⟨nameOf f _ hU ℓ0, y2, nameOf f _ hU ℓ0, ⟨_, hU, true, ℓ0, hv, hat, rfl⟩,
    ⟨_, hU, false, ℓ0, hv, ⟨w3, cs3, hx3, hσ3⟩, rfl⟩, ⟨_, hU, false, ⟨w3, cs3, hx3, hσ3⟩⟩,
    ⟨s, w3, _, hσ3, hx3, hy2⟩, ⟨(wit f s).p, s.1, (wit f s).w, (wit f s).hp, (wit f s).hw,
      inT_trans hW (hole_inT hW s) (nodeOf_inT hW _ _ _ hy2),
      inT_trans hW (thole_inT hW s) (nodeOf_inT hW _ _ _ hy)⟩, s, cs3, cs, hTy2, hTy⟩

omit hf in
theorem forall₂_of_map_eq {g : A → OTree ℕ} : ∀ {l1 l2 : List A}, l1.map g = l2.map g →
    List.Forall₂ (fun a b => g a = g b) l1 l2
  | [], [], _ => .nil
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l1, b :: l2, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact .cons h.1 (forall₂_of_map_eq h.2)

omit hf in
theorem shape_T (x : A) : shape (T x) = (lab x, (kids x).length) := by
  rw [T_eq hW x]
  simp [shape]

/-- **Completeness**: the relations built from a solution form a certificate. -/
theorem cert_theRels (hex : ∀ p u w : A, Fst p u → Snd p w → T u = T w ∨
    ∃ m, IsMark m ∧ Transforms (f m) (T u) (T w)) : Cert (theRels f) where
  idxOK := idxOK_sibIdx hW
  eC := by
    intro x y (h : T x = T y)
    have h' := h
    rw [T_eq hW x, T_eq hW y] at h'
    simp only [OTree.node.injEq] at h'
    refine ⟨(labEq_iff hW x y).mpr h'.1, ?_⟩
    show CC (fun c d : A => sibIdx c = sibIdx d) (fun x y => T x = T y) x y
    rw [cc_iff hW (idxOK_sibIdx hW)]
    exact forall₂_of_map_eq hW h'.2
  cC := by
    rintro x x' ⟨s, π, hπ, hx, hx'⟩
    have hv := (hole_spec hW s).1
    refine ⟨?_, fun hnh => ?_⟩
    · rintro ⟨s', rfl⟩
      have e : s' = s := S_eq_of_src hW (hole_inT hW s') (nodeOf_inT hW _ _ _ hx)
      subst e
      have e2 := nodeOf_inj hW _ _ _ _ hx hv
      subst e2
      rw [(thole_spec hW s').1, Option.some.injEq] at hx'
      exact ⟨s', hx'.symm⟩
    · have hnp : ¬(wit f s).v <+: π := by
        rcases hπ with rfl | h
        · rw [hv, Option.some.injEq] at hx
          exact absurd ⟨s, hx.symm⟩ hnh
        · exact h
      have hsh := shape_replaceAt π (T s.1) (wit f s).v
        ((f (wit f s).m).head.inst (wit f s).β) hnp
      rw [← (wit f s).hrep, subtree_T hW, subtree_T hW, hx, hx'] at hsh
      simp only [Option.map_some, Option.some.injEq, shape_T hW, Prod.mk.injEq] at hsh
      refine ⟨(labEq_iff hW x x').mpr hsh.1.symm, ?_⟩
      show CC (fun c d : A => sibIdx c = sibIdx d) _ x x'
      rw [cc_iff hW (idxOK_sibIdx hW), List.forall₂_iff_get]
      refine ⟨hsh.2.symm, fun k h1 h2 => ⟨s, π ++ [k], ?_, ?_, ?_⟩⟩
      · by_cases hvk : (wit f s).v = π ++ [k]
        · exact Or.inl hvk.symm
        · refine Or.inr fun hp => ?_
          rcases List.prefix_concat_iff.mp hp with e | hp'
          · exact hvk e
          · exact hnp hp'
      · rw [nodeOf_append, hx, Option.bind_some, nodeOf_cons, List.getElem?_eq_getElem h1]
        rfl
      · rw [nodeOf_append, hx', Option.bind_some, nodeOf_cons, List.getElem?_eq_getElem h2]
        rfl
  mbC := by
    intro x y hxy
    refine ⟨?_, fun hnt => ⟨cc_mt hW hf false hxy hnt, ?_, labEq_mt_sym hW hf false hxy hnt⟩⟩
    · rintro ⟨n, hl⟩ x2 y2 z h2 ⟨n2, hl2⟩ hz1 hz2 hst
      obtain ⟨s, -, cs, cs2, h1, h3, he⟩ :=
        mb_consistent hW hf (ℓ := .tvar n) (ℓ2 := .tvar n2) trivial trivial hxy h2 hl hl2 hz1 hz2 hst
      simp only [PLabel.tvar.injEq] at he
      subst he
      show T y = T y2
      rw [h1, h3]
      simp [Pattern.inst]
    · rintro ⟨n, hl⟩ x2 y2 z h2 ⟨n2, hl2⟩ hz1 hz2 hst
      obtain ⟨s, -, cs, cs2, h1, h3, he⟩ :=
        mb_consistent hW hf (ℓ := .nvar n) (ℓ2 := .nvar n2) trivial trivial hxy h2 hl hl2 hz1 hz2 hst
      simp only [PLabel.nvar.injEq] at he
      subst he
      simp only [Pattern.inst] at h1 h3
      rw [labEq_iff hW, (lab_kids_of_T hW h1).1, (lab_kids_of_T hW h3).1]
  mhC := by
    intro x y hxy
    refine ⟨?_, fun hnt => ⟨cc_mt hW hf true hxy hnt, ?_, labEq_mt_sym hW hf true hxy hnt⟩⟩
    · rintro ⟨n, hl⟩
      obtain ⟨x2, y2, z, h1, h2, h3, h4, h5, s, cs, cs', h6, h7⟩ :=
        mh_var hW hf (ℓ := .tvar n) trivial hxy hl
      refine ⟨x2, y2, z, h1, h2, ⟨n, h3⟩, h4, h5, ?_⟩
      show T y2 = T y
      rw [h6, h7]
      simp [Pattern.inst]
    · rintro ⟨n, hl⟩
      obtain ⟨x2, y2, z, h1, h2, h3, h4, h5, s, cs, cs', h6, h7⟩ :=
        mh_var hW hf (ℓ := .nvar n) trivial hxy hl
      refine ⟨x2, y2, z, h1, h2, ⟨n, h3⟩, h4, h5, ?_⟩
      simp only [Pattern.inst] at h6 h7
      rw [labEq_iff hW, (lab_kids_of_T hW h6).1, (lab_kids_of_T hW h7).1]
  kindC := by
    rintro x ⟨⟨n, m, h, b, hat⟩, ⟨n', m', h', b', hat'⟩⟩
    have := (at_unique hW hat hat').2.2
    simp at this
  nameC := by
    rintro x (⟨n, m, h, b, hat⟩ | ⟨n, m, h, b, hat⟩)
    · exact ⟨_, m, h, b, .tvar n, trivial, hat, rfl⟩
    · exact ⟨_, m, h, b, .nvar n, trivial, hat, rfl⟩
  vnFun := by
    rintro x z z' ⟨m, h, b, ℓ, -, hat, rfl⟩ hz'
    exact (vn_of_at hW hat hz').symm
  rbFun := by
    rintro m x x' ⟨h, rfl⟩ ⟨h', rfl⟩
    rfl
  rhFun := by
    rintro m x x' ⟨h, rfl⟩ ⟨h', rfl⟩
    rfl
  validC := by
    rintro m r x ⟨h, rfl⟩ hin hk
    obtain ⟨ℓ, hat⟩ := at_of_inPat hW hf hin
    have hv : ℓ.IsVar := by
      rcases hk with hk | hk
      · obtain ⟨n, rfl⟩ := (tv_iff_of_at hW hat).mp hk; trivial
      · obtain ⟨n, rfl⟩ := (nv_iff_of_at hW hat).mp hk; trivial
    have hat2 := nameOf_spec hW hf h (body_of_var hW hf hv hat)
    refine ⟨car f m h false, nameOf f m h ℓ, nameOf f m h ℓ, ⟨h, rfl⟩, inPat_of_at hW hf hat2,
      ⟨m, h, true, ℓ, hv, hat, rfl⟩, ⟨m, h, false, ℓ, hv, hat2, rfl⟩, ?_⟩
    rcases hk with hk | hk
    · obtain ⟨n, rfl⟩ := (tv_iff_of_at hW hat).mp hk
      exact Or.inl ⟨hk, n, m, h, false, hat2⟩
    · obtain ⟨n, rfl⟩ := (nv_iff_of_at hW hat).mp hk
      exact Or.inr ⟨hk, n, m, h, false, hat2⟩
  pairC := by
    intro p u w hu hw
    by_cases hne : Nonempty (Wit f u)
    · let s : S f := ⟨u, hne⟩
      have hp : (wit f s).p = p := fst_pair_unique hW (wit f s).hp hu
      have hws : (wit f s).w = w := by
        have := (wit f s).hw
        rw [hp] at this
        exact snd_unique hW hw this
      have hU : Used f (wit f s).m := ⟨s, rfl⟩
      refine Or.inr ⟨(wit f s).m, car f _ hU false, car f _ hU true, hole f s, thole f s,
        (wit f s).hm, ⟨hU, rfl⟩, ⟨hU, rfl⟩, hole_inT hW s, hws ▸ thole_inT hW s, ⟨s, rfl⟩,
        ⟨s, rfl⟩, ?_, ?_, ⟨s, [], _, rfl, rfl, rfl⟩, ⟨s, [], _, rfl, rfl, rfl⟩,
        ⟨s, [], ?_, rfl, by rw [nodeOf_nil, hws]⟩⟩
      · rintro y2 hy2 ⟨s2, rfl⟩
        rw [S_eq_of_src hW (hole_inT hW s2) (show InT s.1 (hole f s2) from hy2)]
      · rintro y2 hy2 ⟨s2, rfl⟩
        rw [← hws] at hy2
        rw [S_eq_of_tgt hW (thole_inT hW s2) hy2]
      · by_cases hv0 : (wit f s).v = []
        · exact Or.inl hv0.symm
        · exact Or.inr fun h => hv0 (List.prefix_nil.mp h)
    · rcases hex p u w hu hw with h | ⟨m, hm, htr⟩
      · exact Or.inl h
      · obtain ⟨v, β, h1, h2⟩ := (transforms_iff (hf m) _ _).mp htr
        exact absurd ⟨⟨p, w, m, v, β, hu, hw, hm, h1, h2⟩⟩ hne

end Proofs

/-- **Completeness**: a yes-instance has a certificate. -/
theorem cert_of_holds (hW : WF A) (h : Holds A) : ∃ R : Rels A, Cert R := by
  obtain ⟨f, hf, hex⟩ := holds_marks hW h
  exact ⟨theRels f, cert_theRels hW hf hex⟩


end LTT
