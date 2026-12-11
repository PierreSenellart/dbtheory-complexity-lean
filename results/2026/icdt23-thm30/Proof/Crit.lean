import Proof.Basic

/-!
# The unfolding criterion, on a presentation of the query by handles

A query is presented by finitely many *handles* `x : X` (each standing for an atom `atm x`)
whose argument indices are elements `j : J` (`idx j` is the index). This is how the elements
of a finite structure present the query read off it.

For a tuple `s : Fin m → X` of positive handles (the atoms unfolded) and the negated handle
`nb`, the *slots* are triples `(c, x, j)`: copy `c` (`none` for the query itself, `some i`
for the copy of the tgd used to unfold `s i`), handle `x`, argument index `j`. `Conn` is the
equivalence closure of the unification constraints: within a copy, equal variables are equal;
equal constants are equal everywhere; the `j`-th argument of `s i` in the original equals the
`j`-th argument of the head `nb` in copy `i`. The unfolded tgd is the quotient by `Conn`.

`Crit k nb`: for every `k`-tuple of positive handles whose simultaneous unfolding is
consistent, the head of the unfolding is already in its body (`HIB`), or there is a
homomorphism from the tgd to its unfolding (`HomF`). This is the paper's criterion of
Theorems 29/30 (with the head-in-body case added, which is needed).
-/

namespace Problem

/-- Whether a term is a variable. -/
def Term.IsVar : Term → Prop
  | .var _ => True
  | .const _ => False

/-- A presentation of a query by handles. -/
structure Pres (X J : Type) where
  atm : X → Atom
  isP : X → Prop
  isN : X → Prop
  pj : J → Prop
  idx : J → ℕ
  idx_inj : ∀ j j', pj j → pj j' → idx j = idx j' → j = j'
  idx_surj : ∀ x i, i < (atm x).args.length → ∃ j, pj j ∧ idx j = i

namespace Pres

variable {X J : Type} (P : Pres X J)

/-- `(x, j)` is an argument slot of handle `x`. -/
def valid (x : X) (j : J) : Prop := P.pj j ∧ P.idx j < (P.atm x).args.length

/-- The term of handle `x` at argument index `j`. -/
def tm (x : X) (j : J) : Term := (P.atm x).args.getD (P.idx j) (.const 0)

/-- Same predicate and same arity. -/
def SPA (x x' : X) : Prop :=
  (P.atm x).pred = (P.atm x').pred ∧ (P.atm x).args.length = (P.atm x').args.length

/-- The query presented. -/
noncomputable def query [Fintype X] : Query := by
  classical
  exact ⟨(Finset.univ.filter P.isP).image P.atm, (Finset.univ.filter P.isN).image P.atm⟩

theorem mem_pos [Fintype X] {a : Atom} : a ∈ P.query.pos ↔ ∃ x, P.isP x ∧ P.atm x = a := by
  classical
  simp [query]

theorem mem_neg [Fintype X] {a : Atom} : a ∈ P.query.neg ↔ ∃ x, P.isN x ∧ P.atm x = a := by
  classical
  simp [query]

theorem tm_eq {x : X} {j : J} (h : P.valid x j) : P.tm x j = (P.atm x).args[P.idx j]'h.2 := by
  simp [tm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h.2]

/-- The index `j` of argument `i` of `x`. -/
noncomputable def jx (x : X) (i : Fin (P.atm x).args.length) : J :=
  Classical.choose (P.idx_surj x i i.2)

theorem jx_spec (x : X) (i : Fin (P.atm x).args.length) :
    P.pj (P.jx x i) ∧ P.idx (P.jx x i) = i :=
  Classical.choose_spec (P.idx_surj x i i.2)

theorem valid_jx (x : X) (i : Fin (P.atm x).args.length) : P.valid x (P.jx x i) :=
  ⟨(P.jx_spec x i).1, by rw [(P.jx_spec x i).2]; exact i.2⟩

theorem tm_jx (x : X) (i : Fin (P.atm x).args.length) :
    P.tm x (P.jx x i) = (P.atm x).args[i.1] := by
  rw [P.tm_eq (P.valid_jx x i)]
  simp [(P.jx_spec x i).2]

theorem jx_idx {x : X} {j : J} (h : P.valid x j) : P.jx x ⟨P.idx j, h.2⟩ = j :=
  P.idx_inj _ _ (P.jx_spec x _).1 h.1 (P.jx_spec x _).2

theorem valid_of_SPA {x x' : X} (h : P.SPA x x') {j : J} : P.valid x j ↔ P.valid x' j := by
  simp [valid, h.2]

/-- Two atoms agree when they have the same predicate, the same arity, and the same term at
every slot. -/
theorem atom_ext_of {a b : Atom} (hp : a.pred = b.pred) (hl : a.args.length = b.args.length)
    (h : ∀ (i : ℕ) (h1 : i < a.args.length) (h2 : i < b.args.length), a.args[i] = b.args[i]) :
    a = b := by
  obtain ⟨p, l⟩ := a
  obtain ⟨p', l'⟩ := b
  simp only [Atom.mk.injEq] at *
  exact ⟨hp, List.ext_getElem hl h⟩

/-- Ground atoms agree slot by slot. -/
theorem ground_eq_of_slots {x x' : X} (σ σ' : ℕ → GroundTerm) (h : P.SPA x x')
    (hs : ∀ j, P.valid x j → (P.tm x j).ground σ = (P.tm x' j).ground σ') :
    (P.atm x).ground σ = (P.atm x').ground σ' := by
  simp only [Atom.ground, GroundAtom.mk.injEq]
  refine ⟨h.1, List.ext_getElem (by simp [h.2]) fun i h1 h2 => ?_⟩
  simp only [List.length_map] at h1 h2
  have hv := P.valid_jx x ⟨i, h1⟩
  have := hs _ hv
  rw [P.tm_jx x ⟨i, h1⟩] at this
  have hv' : P.valid x' (P.jx x ⟨i, h1⟩) := (P.valid_of_SPA h).mp hv
  rw [P.tm_eq hv'] at this
  simp only [List.getElem_map]
  rw [this]
  congr 2
  exact (P.jx_spec x ⟨i, h1⟩).2

/-! ### Slots and the unification closure -/

/-- A slot: copy, handle, argument index. -/
abbrev Slot (m : ℕ) (X J : Type) := Option (Fin m) × X × J

variable {m : ℕ}

def svalid (u : Slot m X J) : Prop := P.valid u.2.1 u.2.2

def stm (u : Slot m X J) : Term := P.tm u.2.1 u.2.2

/-- The unification constraints of the unfolding of `s` with head `nb`. -/
def Gen (s : Fin m → X) (nb : X) (u v : Slot m X J) : Prop :=
  P.svalid u ∧ P.svalid v ∧
    ((u.1 = v.1 ∧ P.stm u = P.stm v ∧ (P.stm u).IsVar) ∨
      (¬(P.stm u).IsVar ∧ P.stm u = P.stm v) ∨
      (∃ i, u.1 = none ∧ u.2.1 = s i ∧ v.1 = some i ∧ v.2.1 = nb ∧ u.2.2 = v.2.2) ∨
      (∃ i, v.1 = none ∧ v.2.1 = s i ∧ u.1 = some i ∧ u.2.1 = nb ∧ u.2.2 = v.2.2))

/-- The unification closure. -/
def Conn (s : Fin m → X) (nb : X) : Slot m X J → Slot m X J → Prop :=
  Relation.EqvGen (P.Gen s nb)

theorem conn_refl (s : Fin m → X) (nb : X) (u : Slot m X J) : P.Conn s nb u u :=
  Relation.EqvGen.refl u

theorem conn_symm {s : Fin m → X} {nb : X} {u v : Slot m X J} (h : P.Conn s nb u v) :
    P.Conn s nb v u :=
  Relation.EqvGen.symm _ _ h

theorem conn_trans {s : Fin m → X} {nb : X} {u v w : Slot m X J} (h : P.Conn s nb u v)
    (h' : P.Conn s nb v w) : P.Conn s nb u w :=
  Relation.EqvGen.trans _ _ _ h h'

theorem conn_of_gen {s : Fin m → X} {nb : X} {u v : Slot m X J} (h : P.Gen s nb u v) :
    P.Conn s nb u v :=
  Relation.EqvGen.rel _ _ h

/-- Any map constant on the generators is constant on the closure. -/
theorem conn_eq_of {β : Type} {s : Fin m → X} {nb : X} (γ : Slot m X J → β)
    (hγ : ∀ u v, P.Gen s nb u v → γ u = γ v) {u v : Slot m X J} (h : P.Conn s nb u v) :
    γ u = γ v := by
  induction h with
  | rel x y h => exact hγ x y h
  | refl => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

theorem gen_var {s : Fin m → X} {nb : X} {c : Option (Fin m)} {x x' : X} {j j' : J}
    (h : P.valid x j) (h' : P.valid x' j') (hv : (P.tm x j).IsVar) (he : P.tm x j = P.tm x' j') :
    P.Gen s nb (c, x, j) (c, x', j') :=
  ⟨h, h', Or.inl ⟨rfl, he, hv⟩⟩

theorem gen_const {s : Fin m → X} {nb : X} {c c' : Option (Fin m)} {x x' : X} {j j' : J}
    (h : P.valid x j) (h' : P.valid x' j') (hv : ¬(P.tm x j).IsVar)
    (he : P.tm x j = P.tm x' j') : P.Gen s nb (c, x, j) (c', x', j') :=
  ⟨h, h', Or.inr (Or.inl ⟨hv, he⟩)⟩

theorem gen_unif {s : Fin m → X} {nb : X} (i : Fin m) {j : J} (h : P.valid (s i) j)
    (h' : P.valid nb j) : P.Gen s nb (none, s i, j) (some i, nb, j) :=
  ⟨h, h', Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl, rfl, rfl⟩))⟩

/-- The unfolding is consistent: the unfolded atoms have the head's predicate and arity, and
no two distinct constants are identified. -/
def Consistent (s : Fin m → X) (nb : X) : Prop :=
  (∀ i, P.SPA (s i) nb) ∧
    ∀ u v : Slot m X J, P.svalid u → P.svalid v → P.Conn s nb u v → ¬(P.stm u).IsVar →
      ¬(P.stm v).IsVar → P.stm u = P.stm v

/-- The body atoms of the unfolding: the non-unfolded positive atoms of the original, and
all positive atoms of the copies. -/
def Body (s : Fin m → X) (c : Option (Fin m)) (x : X) : Prop :=
  P.isP x ∧ (c = none → ∀ i, x ≠ s i)

/-- The head of the unfolding is in its body. -/
def HIB (s : Fin m → X) (nb : X) : Prop :=
  ∃ c x', P.Body s c x' ∧ P.SPA x' nb ∧ ∀ j, P.valid nb j → P.Conn s nb (c, x', j) (none, nb, j)

/-- There is a homomorphism from the tgd to its unfolding, given as a map of atoms. -/
def HomF (s : Fin m → X) (nb : X) : Prop :=
  ∃ f : X → Option (Fin m) × X,
    (∀ x, P.isP x → P.Body s (f x).1 (f x).2 ∧ P.SPA x (f x).2) ∧
    (∀ x j x' j', P.isP x → P.isP x' → P.valid x j → P.valid x' j' → (P.tm x j).IsVar →
      P.tm x j = P.tm x' j' → P.Conn s nb ((f x).1, (f x).2, j) ((f x').1, (f x').2, j')) ∧
    (∀ x j, P.isP x → P.valid x j → ¬(P.tm x j).IsVar →
      P.Conn s nb ((f x).1, (f x).2, j) (none, x, j)) ∧
    (∀ x j j', P.isP x → P.valid x j → P.valid nb j' → (P.tm x j).IsVar →
      P.tm x j = P.tm nb j' → P.Conn s nb ((f x).1, (f x).2, j) (none, nb, j'))

/-- The unfolding criterion for the bound `k`. -/
def Crit (k : ℕ) (nb : X) : Prop :=
  ∀ s : Fin k → X, (∀ i, P.isP (s i)) → P.Consistent s nb → P.HIB s nb ∨ P.HomF s nb

/-! ### Representatives of the classes of a consistent unfolding -/

section Rep

variable [Finite X] [Finite J] (s : Fin m → X) (nb : X)

/-- The setoid of the unification closure. -/
def setoid : Setoid (Slot m X J) := Relation.EqvGen.setoid (P.Gen s nb)

/-- A class has the constant `n` if one of its valid slots holds `n`. -/
def CstQ (c : Quotient (P.setoid s nb)) (n : ℕ) : Prop :=
  ∃ v, P.svalid v ∧ Quotient.mk (P.setoid s nb) v = c ∧ P.stm v = .const n

/-- An injective code of the classes. -/
noncomputable def code (c : Quotient (P.setoid s nb)) : ℕ :=
  (Finite.equivFin (Quotient (P.setoid s nb)) c : ℕ)

theorem code_injective : Function.Injective (P.code s nb) := by
  intro a b h
  exact (Finite.equivFin _).injective (Fin.ext h)

/-- The term standing for a class: its constant if it has one, else a fresh variable. -/
noncomputable def repQ (c : Quotient (P.setoid s nb)) : Term := by
  classical
  exact if h : ∃ n, P.CstQ s nb c n then .const (Nat.find h) else .var (P.code s nb c)

/-- The term standing for the class of a slot. -/
noncomputable def rep (u : Slot m X J) : Term := P.repQ s nb (Quotient.mk (P.setoid s nb) u)

variable {s nb}

theorem mk_eq_iff {u v : Slot m X J} :
    Quotient.mk (P.setoid s nb) u = Quotient.mk (P.setoid s nb) v ↔ P.Conn s nb u v :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem rep_congr {u v : Slot m X J} (h : P.Conn s nb u v) : P.rep s nb u = P.rep s nb v := by
  unfold rep
  rw [(P.mk_eq_iff).mpr h]

theorem rep_const (hc : P.Consistent s nb) {c : Option (Fin m)} {x : X} {j : J}
    (hu : P.valid x j) {n : ℕ}
    (hn : P.tm x j = .const n) : P.rep s nb (c, x, j) = .const n := by
  classical
  set u : Slot m X J := (c, x, j)
  change P.svalid u at hu
  change P.stm u = _ at hn
  have hex : ∃ n, P.CstQ s nb (Quotient.mk (P.setoid s nb) u) n := ⟨n, u, hu, rfl, hn⟩
  unfold rep repQ
  rw [dif_pos hex]
  obtain ⟨v, hv, hvu, hvn⟩ := Nat.find_spec hex
  have hc' := hc.2 u v hu hv ((P.mk_eq_iff).mp hvu.symm) (by rw [hn]; exact id)
    (by rw [hvn]; exact id)
  rw [hn, hvn] at hc'
  simp only [Term.const.injEq] at hc'
  rw [hc']

theorem rep_inj {c c' : Option (Fin m)} {x x' : X} {j j' : J} (hu : P.valid x j)
    (hv : P.valid x' j')
    (h : P.rep s nb (c, x, j) = P.rep s nb (c', x', j')) : P.Conn s nb (c, x, j) (c', x', j') := by
  classical
  set u : Slot m X J := (c, x, j)
  set v : Slot m X J := (c', x', j')
  unfold rep repQ at h
  by_cases hu' : ∃ n, P.CstQ s nb (Quotient.mk (P.setoid s nb) u) n <;>
    by_cases hv' : ∃ n, P.CstQ s nb (Quotient.mk (P.setoid s nb) v) n <;>
    simp only [hu', hv', dif_pos, dif_neg, not_false_eq_true] at h
  · simp only [Term.const.injEq] at h
    obtain ⟨u', hu'v, hu'e, hu'n⟩ := Nat.find_spec hu'
    obtain ⟨v', hv'v, hv'e, hv'n⟩ := Nat.find_spec hv'
    rw [h] at hu'n
    have g : P.Gen s nb u' v' :=
      ⟨hu'v, hv'v, Or.inr (Or.inl ⟨by rw [hu'n]; exact id, hu'n.trans hv'n.symm⟩)⟩
    exact P.conn_trans (P.conn_symm ((P.mk_eq_iff).mp hu'e)) (P.conn_trans (P.conn_of_gen g)
      ((P.mk_eq_iff).mp hv'e))
  · cases h
  · cases h
  · simp only [Term.var.injEq] at h
    exact (P.mk_eq_iff).mp (P.code_injective s nb h)

theorem rep_isVar {c : Option (Fin m)} {x : X} {j : J} (hc : P.Consistent s nb)
    (hu : P.valid x j)
    (h : (P.rep s nb (c, x, j)).IsVar) : (P.tm x j).IsVar := by
  cases ht : P.tm x j with
  | var v => trivial
  | const n => rw [P.rep_const hc hu ht] at h; exact h

/-- The atom standing for handle `x` in copy `c`. -/
noncomputable def atomQ (s : Fin m → X) (nb : X) (c : Option (Fin m)) (x : X) : Atom :=
  ⟨(P.atm x).pred, List.ofFn fun i : Fin (P.atm x).args.length => P.rep s nb (c, x, P.jx x i)⟩

theorem atomQ_pred (c : Option (Fin m)) (x : X) : (P.atomQ s nb c x).pred = (P.atm x).pred :=
  rfl

theorem atomQ_length (c : Option (Fin m)) (x : X) :
    (P.atomQ s nb c x).args.length = (P.atm x).args.length := by
  simp [atomQ]

theorem atomQ_get (c : Option (Fin m)) (x : X) {j : J} (hj : P.valid x j) :
    (P.atomQ s nb c x).args[P.idx j]'(by rw [atomQ_length]; exact hj.2) =
      P.rep s nb (c, x, j) := by
  simp only [atomQ, List.getElem_ofFn]
  rw [P.jx_idx hj]

theorem atomQ_eq_iff {c c' : Option (Fin m)} {x x' : X} :
    P.atomQ s nb c x = P.atomQ s nb c' x' ↔
      P.SPA x x' ∧ ∀ j, P.valid x j → P.Conn s nb (c, x, j) (c', x', j) := by
  constructor
  · intro h
    have hp : (P.atm x).pred = (P.atm x').pred := by
      rw [← P.atomQ_pred (s := s) (nb := nb) c x, ← P.atomQ_pred (s := s) (nb := nb) c' x', h]
    have hl : (P.atm x).args.length = (P.atm x').args.length := by
      rw [← P.atomQ_length (s := s) (nb := nb) c x, ← P.atomQ_length (s := s) (nb := nb) c' x', h]
    refine ⟨⟨hp, hl⟩, fun j hj => ?_⟩
    have hj' : P.valid x' j := (P.valid_of_SPA ⟨hp, hl⟩).mp hj
    apply P.rep_inj hj hj'
    rw [← P.atomQ_get c x hj, ← P.atomQ_get c' x' hj']
    simp only [h]
  · rintro ⟨hs, hc⟩
    apply atom_ext_of (by simp [atomQ_pred, hs.1]) (by simp [atomQ_length, hs.2])
    intro i h1 h2
    rw [atomQ_length] at h1 h2
    have hv := P.valid_jx x ⟨i, h1⟩
    have hv' : P.valid x' (P.jx x ⟨i, h1⟩) := (P.valid_of_SPA hs).mp hv
    have e1 := P.atomQ_get (s := s) (nb := nb) c x hv
    have e2 := P.atomQ_get (s := s) (nb := nb) c' x' hv'
    simp only [(P.jx_spec x ⟨i, h1⟩).2] at e1 e2
    rw [e1, e2]
    exact P.rep_congr (hc _ hv)

/-- The substitution of copy `c`: a variable goes to the representative of one of its
occurrences. -/
noncomputable def theta (s : Fin m → X) (nb : X) (c : Option (Fin m)) (v : ℕ) : Term := by
  classical
  exact if h : ∃ x j, P.valid x j ∧ P.tm x j = .var v then
    P.rep s nb (c, Classical.choose h, Classical.choose (Classical.choose_spec h))
  else .var 0

theorem theta_spec (c : Option (Fin m)) {x : X} {j : J} (hj : P.valid x j) {v : ℕ}
    (hv : P.tm x j = .var v) : P.theta s nb c v = P.rep s nb (c, x, j) := by
  classical
  have h : ∃ x j, P.valid x j ∧ P.tm x j = .var v := ⟨x, j, hj, hv⟩
  unfold theta
  rw [dif_pos h]
  have hs := Classical.choose_spec (Classical.choose_spec h)
  apply P.rep_congr
  apply P.conn_of_gen
  exact P.gen_var hs.1 hj (by rw [hs.2]; trivial) (hs.2.trans hv.symm)

theorem subst_theta (hc : P.Consistent s nb) (c : Option (Fin m)) (x : X) :
    (P.atm x).subst (P.theta s nb c) = P.atomQ s nb c x := by
  refine atom_ext_of rfl (by simp [Atom.subst_length, atomQ_length]) ?_
  intro i h1 h2
  rw [Atom.subst_length] at h1
  have hv := P.valid_jx x ⟨i, h1⟩
  have e := P.atomQ_get (s := s) (nb := nb) c x hv
  simp only [(P.jx_spec x ⟨i, h1⟩).2] at e
  rw [e]
  simp only [Atom.subst, List.getElem_map]
  have ht := P.tm_jx x ⟨i, h1⟩
  rw [← ht]
  cases h : P.tm x (P.jx x ⟨i, h1⟩) with
  | var v => exact P.theta_spec c hv h
  | const n => exact (P.rep_const hc hv h).symm

end Rep

/-! ### From membership in `CQ¹¬_HT` to the criterion (completeness half) -/

section Completeness

variable [Fintype X] [Finite J]

theorem safe_occ {nb : X} (hsafe : P.query.Safe) (hnb : P.isN nb) {j : J} (hj : P.valid nb j)
    {w : ℕ} (hw : P.tm nb j = .var w) : ∃ x j', P.isP x ∧ P.valid x j' ∧ P.tm x j' = .var w := by
  have hmem : Term.var w ∈ (P.atm nb).args := by
    rw [← hw, P.tm_eq hj]; exact List.getElem_mem _
  obtain ⟨a, ha, hwa⟩ := hsafe _ ((P.mem_neg).mpr ⟨nb, hnb, rfl⟩) w hmem
  obtain ⟨x, hx, rfl⟩ := (P.mem_pos).mp ha
  obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hwa
  exact ⟨x, P.jx x ⟨i, hi⟩, hx, P.valid_jx x _, by rw [P.tm_jx]; exact hie⟩

/-- If the criterion fails for a tuple, the unfolding gives a query contained in `q` without a
homomorphism, so `q` is not in `CQ¹¬_HT` (completeness half of Corollary 24). -/
theorem not_HT_of_fail {nb : X} (hnb : P.isN nb) (hneg : P.query.neg = {P.atm nb})
    (s : Fin m → X) (hs : ∀ i, P.isP (s i)) (hc : P.Consistent s nb) (hhib : ¬P.HIB s nb)
    (hhom : ¬P.HomF s nb) : ¬P.query.InCQ1HT := by
  classical
  intro hHT
  rw [inCQ1HT_iff] at hHT
  obtain ⟨⟨hsafe, -⟩, hHT⟩ := hHT
  let q₁ : Query := ⟨(Finset.univ.filter fun cx : Option (Fin m) × X => P.Body s cx.1 cx.2).image
    fun cx => P.atomQ s nb cx.1 cx.2, {P.atomQ s nb none nb}⟩
  have hpos : ∀ a, a ∈ q₁.pos ↔ ∃ c x, P.Body s c x ∧ P.atomQ s nb c x = a := by
    intro a; simp [q₁]
  -- safety of q₁
  have hsafe₁ : q₁.Safe := by
    intro b' hb' v hv
    simp only [q₁, Finset.mem_singleton] at hb'
    subst hb'
    obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hv
    have hi' : i < (P.atm nb).args.length := by rwa [atomQ_length] at hi
    have hvj := P.valid_jx nb ⟨i, hi'⟩
    have e := P.atomQ_get (s := s) (nb := nb) none nb hvj
    simp only [(P.jx_spec nb ⟨i, hi'⟩).2] at e
    rw [e] at hie
    set j := P.jx nb ⟨i, hi'⟩
    have hvar : (P.stm ((none : Option (Fin m)), nb, j)).IsVar :=
      P.rep_isVar hc hvj (by rw [hie]; trivial)
    obtain ⟨w, hw⟩ : ∃ w, P.tm nb j = .var w := by
      revert hvar; simp only [stm]; cases P.tm nb j <;> simp [Term.IsVar]
    obtain ⟨x0, j0, hx0, hv0, hw0⟩ := P.safe_occ hsafe hnb hvj hw
    have c0 : P.Conn s nb (none, x0, j0) (none, nb, j) :=
      P.conn_of_gen (P.gen_var hv0 hvj (by rw [hw0]; trivial) (hw0.trans hw.symm))
    by_cases hb0 : P.Body s none x0
    · refine ⟨P.atomQ s nb none x0, (hpos _).mpr ⟨none, x0, hb0, rfl⟩, ?_⟩
      rw [← hie, ← P.rep_congr c0, ← P.atomQ_get none x0 hv0]
      exact List.getElem_mem _
    · obtain ⟨i1, hi1⟩ : ∃ i1, x0 = s i1 := by
        by_contra hne
        push Not at hne
        exact hb0 ⟨hx0, fun _ i => hne i⟩
      subst hi1
      have hv0' : P.valid nb j0 := (P.valid_of_SPA (hc.1 i1)).mp hv0
      have c1 : P.Conn s nb (none, s i1, j0) (some i1, nb, j0) :=
        P.conn_of_gen (P.gen_unif i1 hv0 hv0')
      have c01 := P.conn_trans (P.conn_symm c1) c0
      have hvar' : (P.stm ((some i1 : Option (Fin m)), nb, j0)).IsVar :=
        P.rep_isVar hc hv0' (by rw [P.rep_congr c01, hie]; trivial)
      obtain ⟨w', hw'⟩ : ∃ w, P.tm nb j0 = .var w := by
        revert hvar'; simp only [stm]; cases P.tm nb j0 <;> simp [Term.IsVar]
      obtain ⟨x1, j1, hx1, hv1, hw1⟩ := P.safe_occ hsafe hnb hv0' hw'
      have c2 : P.Conn s nb (some i1, x1, j1) (some i1, nb, j0) :=
        P.conn_of_gen (P.gen_var hv1 hv0' (by rw [hw1]; trivial) (hw1.trans hw'.symm))
      refine ⟨P.atomQ s nb (some i1) x1, (hpos _).mpr ⟨some i1, x1, ⟨hx1, by simp⟩, rfl⟩, ?_⟩
      rw [← hie, ← P.rep_congr c01, ← P.rep_congr c2, ← P.atomQ_get (some i1) x1 hv1]
      exact List.getElem_mem _
  have hq₁ : q₁.InCQ1 := ⟨hsafe₁, by simp [q₁]⟩
  -- q₁ is not contradictory
  have hncon : ¬q₁.Contra := by
    rintro ⟨a, ha, han⟩
    simp only [q₁, Finset.mem_singleton] at han
    subst han
    obtain ⟨c, x, hb, he⟩ := (hpos _).mp ha
    obtain ⟨hspa, hconn⟩ := (P.atomQ_eq_iff).mp he
    exact hhib ⟨c, x, hb, hspa, fun j hj => hconn j ((P.valid_of_SPA hspa).mpr hj)⟩
  -- q₁ is contained in q
  have hcont : Contained q₁ P.query := by
    rintro D ⟨σ₁, hσp, hσn⟩
    by_contra hnot
    have hclosed : ∀ σ : ℕ → GroundTerm, (∀ x, P.isP x → (P.atm x).ground σ ∈ D) →
        (P.atm nb).ground σ ∈ D := by
      intro σ hσ
      by_contra hn
      apply hnot
      refine ⟨σ, fun a ha => ?_, fun b hb => ?_⟩
      · obtain ⟨x, hx, rfl⟩ := (P.mem_pos).mp ha
        exact hσ x hx
      · rw [hneg, Finset.mem_singleton] at hb
        rw [hb]; exact hn
    let θg : Option (Fin m) → ℕ → GroundTerm := fun c v => (P.theta s nb c v).ground σ₁
    have hθ : ∀ c x, (P.atm x).ground (θg c) = (P.atomQ s nb c x).ground σ₁ := by
      intro c x
      rw [← P.subst_theta hc, Atom.ground_subst]
    have hcopy : ∀ i, (P.atm (s i)).ground (θg none) ∈ D := by
      intro i
      have h1 := hclosed (θg (some i)) fun x hx => by
        rw [hθ]; exact hσp _ ((hpos _).mpr ⟨some i, x, ⟨hx, by simp⟩, rfl⟩)
      rw [hθ] at h1 ⊢
      have he : P.atomQ s nb none (s i) = P.atomQ s nb (some i) nb :=
        (P.atomQ_eq_iff).mpr ⟨hc.1 i, fun j hj =>
          P.conn_of_gen (P.gen_unif i hj ((P.valid_of_SPA (hc.1 i)).mp hj))⟩
      rw [he]; exact h1
    have h0 := hclosed (θg none) fun x hx => by
      by_cases hb : P.Body s none x
      · rw [hθ]; exact hσp _ ((hpos _).mpr ⟨none, x, hb, rfl⟩)
      · obtain ⟨i, rfl⟩ : ∃ i, x = s i := by
          by_contra hne; push Not at hne; exact hb ⟨hx, fun _ i => hne i⟩
        exact hcopy i
    rw [hθ] at h0
    exact hσn _ (Finset.mem_singleton_self _) h0
  -- no homomorphism
  have hnohom : ¬Hom P.query q₁ := by
    rintro ⟨σ, hσp, hσn⟩
    apply hhom
    have hex : ∀ x, P.isP x → ∃ cx : Option (Fin m) × X, P.Body s cx.1 cx.2 ∧
        P.atomQ s nb cx.1 cx.2 = (P.atm x).subst σ := by
      intro x hx
      obtain ⟨c, x', hb, he⟩ := (hpos _).mp (hσp _ ((P.mem_pos).mpr ⟨x, hx, rfl⟩))
      exact ⟨(c, x'), hb, he⟩
    let f : X → Option (Fin m) × X := fun x =>
      if hx : P.isP x then Classical.choose (hex x hx) else (none, x)
    have hf : ∀ x (hx : P.isP x), P.Body s (f x).1 (f x).2 ∧
        P.atomQ s nb (f x).1 (f x).2 = (P.atm x).subst σ := by
      intro x hx
      simp only [f, dif_pos hx]
      exact Classical.choose_spec (hex x hx)
    -- slot-wise reading of an equality `atomQ = subst`
    have hslot : ∀ {c x' x}, P.atomQ s nb c x' = (P.atm x).subst σ →
        P.SPA x x' ∧ ∀ j, P.valid x j → P.rep s nb (c, x', j) = (P.tm x j).subst σ := by
      intro c x' x he
      have hp : (P.atm x).pred = (P.atm x').pred := by
        rw [← Atom.subst_pred σ, ← he, atomQ_pred]
      have hl : (P.atm x).args.length = (P.atm x').args.length := by
        rw [← Atom.subst_length σ, ← he, atomQ_length]
      refine ⟨⟨hp, hl⟩, fun j hj => ?_⟩
      have hj' : P.valid x' j := (P.valid_of_SPA ⟨hp, hl⟩).mp hj
      rw [← P.atomQ_get c x' hj', P.tm_eq hj]
      simp only [he, Atom.subst, List.getElem_map]
    refine ⟨f, fun x hx => ⟨(hf x hx).1, ((hslot (hf x hx).2)).1⟩, ?_, ?_, ?_⟩
    · intro x j x' j' hx hx' hj hj' hv he
      obtain ⟨hs1, hr1⟩ := hslot (hf x hx).2
      obtain ⟨hs2, hr2⟩ := hslot (hf x' hx').2
      exact P.rep_inj ((P.valid_of_SPA hs1).mp hj) ((P.valid_of_SPA hs2).mp hj')
        ((hr1 j hj).trans ((congrArg _ he).trans (hr2 j' hj').symm))
    · intro x j hx hj hv
      obtain ⟨hs1, hr1⟩ := hslot (hf x hx).2
      apply P.rep_inj ((P.valid_of_SPA hs1).mp hj) hj
      rw [hr1 j hj]
      cases h : P.tm x j with
      | var v => rw [h] at hv; exact absurd trivial hv
      | const n => exact (P.rep_const hc hj h).symm
    · intro x j j' hx hj hj' hv he
      obtain ⟨hs1, hr1⟩ := hslot (hf x hx).2
      have hnbq : (P.atm nb).subst σ = P.atomQ s nb none nb := by
        have := hσn _ ((P.mem_neg).mpr ⟨nb, hnb, rfl⟩)
        simpa [q₁] using this
      obtain ⟨-, hr3⟩ := hslot hnbq.symm
      apply P.rep_inj ((P.valid_of_SPA hs1).mp hj) hj'
      rw [hr1 j hj, he, hr3 j' hj']
  rcases hHT q₁ hq₁ hcont with h | h
  · exact hncon h
  · exact hnohom h

/-- Membership in `CQ¹¬_HT` implies the criterion. -/
theorem crit_of_HT {nb : X} (hnb : P.isN nb) (hneg : P.query.neg = {P.atm nb}) (k : ℕ)
    (h : P.query.InCQ1HT) : P.Crit k nb := by
  intro s hs hc
  by_contra hn
  push Not at hn
  exact P.not_HT_of_fail hnb hneg s hs hc hn.1 hn.2 h

end Completeness

end Pres

end Problem
