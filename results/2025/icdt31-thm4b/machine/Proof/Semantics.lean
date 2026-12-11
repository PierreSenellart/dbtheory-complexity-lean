import Problem

/-!
# Semantics of datalog^○◇: least models and derivation paths

* `Proof.Rel os t t'`: the timestamps `t'` reached from `t` by the operator sequence `os`.
* `Proof.Der π D`: derivability (the least model), and `Proof.entails_iff_der`.
* `Proof.Step`, `Proof.Init`: the derivation graph of a linear program, and
  `Proof.der_iff_path`: derivability is reachability of an initialization node.
-/

namespace Proof

open Problem

/-- `Rel os t t'`: the operator sequence `os` leads from `t` to `t'`. -/
def Rel : List TOp → ℤ → ℤ → Prop
  | [], t, t' => t' = t
  | TOp.next :: os, t, t' => Rel os (t + 1) t'
  | TOp.prev :: os, t, t' => Rel os (t - 1) t'
  | TOp.future :: os, t, t' => ∃ s, t < s ∧ Rel os s t'
  | TOp.past :: os, t, t' => ∃ s, s < t ∧ Rel os s t'

theorem evalOps_iff (E : Interp) (os : List TOp) (t : ℤ) (a : GroundAtom) :
    evalOps E os t a ↔ ∃ t', Rel os t t' ∧ E t' a := by
  induction os generalizing t with
  | nil => simp [evalOps, Rel]
  | cons o os ih =>
    cases o with
    | next => simp only [evalOps, Rel]; exact ih _
    | prev => simp only [evalOps, Rel]; exact ih _
    | future =>
      simp only [evalOps, Rel]
      constructor
      · rintro ⟨s, hs, h⟩
        obtain ⟨t', h1, h2⟩ := (ih s).1 h
        exact ⟨t', ⟨s, hs, h1⟩, h2⟩
      · rintro ⟨t', ⟨s, hs, h1⟩, h2⟩
        exact ⟨s, hs, (ih s).2 ⟨t', h1, h2⟩⟩
    | past =>
      simp only [evalOps, Rel]
      constructor
      · rintro ⟨s, hs, h⟩
        obtain ⟨t', h1, h2⟩ := (ih s).1 h
        exact ⟨t', ⟨s, hs, h1⟩, h2⟩
      · rintro ⟨t', ⟨s, hs, h1⟩, h2⟩
        exact ⟨s, hs, (ih s).2 ⟨t', h1, h2⟩⟩

/-- The database as an interpretation. -/
def dbI (D : TemporalDB) : Interp := fun t a => D.Holds t a

variable (π : Program) (D : TemporalDB)

/-- Derivability: the least model of `π` and `D`, restricted to the heads of rules. -/
inductive Der : ℤ → GroundAtom → Prop
  | mk (r : Rule) (hr : r ∈ π) (ℓ : ℤ) (ν : ℕ → ℕ)
      (hh : ∀ x ∈ r.head.args, D.InDomain (ν x))
      (hb : ∀ b ∈ r.body, ∀ x ∈ b.atom.args, D.InDomain (ν x))
      (tw : TAtom → ℤ)
      (hrel : ∀ b ∈ r.body, IsIDB π b.atom.rel → Rel b.ops ℓ (tw b))
      (hder : ∀ b ∈ r.body, IsIDB π b.atom.rel → Der (tw b) (b.atom.ground ν))
      (hedb : ∀ b ∈ r.body, ¬ IsIDB π b.atom.rel → evalOps (dbI D) b.ops ℓ (b.atom.ground ν)) :
      Der ℓ (r.head.ground ν)

variable {π D}

theorem isEDB_of_body {r : Rule} (hr : r ∈ π) {b : TAtom} (hb : b ∈ r.body)
    (h : ¬ IsIDB π b.atom.rel) : IsEDB π b.atom.rel :=
  ⟨⟨r, hr, b, hb, rfl⟩, h⟩

theorem der_sound {ℓ : ℤ} {a : GroundAtom} (h : Der π D ℓ a) (E : Interp)
    (hE : IsModel π D E) : E ℓ a := by
  induction h with
  | mk r hr ℓ ν hh hb tw hrel hder hedb ih =>
    apply hE.2 r hr ℓ ν hh hb
    intro b hbm
    by_cases hI : IsIDB π b.atom.rel
    · exact (evalOps_iff E _ _ _).2 ⟨tw b, hrel b hbm hI, ih b hbm hI⟩
    · obtain ⟨t', h1, h2⟩ := (evalOps_iff _ _ _ _).1 (hedb b hbm hI)
      refine (evalOps_iff E _ _ _).2 ⟨t', h1, ?_⟩
      exact (hE.1.2.2 t' _ (isEDB_of_body hr hbm hI)).2 h2

/-- The least model: the atoms of `D` and the derivable atoms. -/
def lm (π : Program) (D : TemporalDB) : Interp := fun t a =>
  (IsEDB π a.rel ∧ D.Holds t a) ∨ (IsIDB π a.rel ∧ Der π D t a)

theorem Der.isIDB {ℓ : ℤ} {a : GroundAtom} (h : Der π D ℓ a) : IsIDB π a.rel := by
  cases h with
  | mk r hr _ ν => exact ⟨r, hr, rfl⟩

theorem holds_mem {ℓ : ℤ} {a : GroundAtom} (h : D.Holds ℓ a) : ∃ S ∈ D.slices, a ∈ S := by
  obtain ⟨i, S, hS, -, ha⟩ := h
  exact ⟨S, List.mem_of_getElem? hS, ha⟩

theorem lm_isModel (hwf : ∀ r ∈ π, r.head.args.length = r.head.rel.arity)
    (hD : ∀ S ∈ D.slices, ∀ a ∈ S, a.args.length = a.rel.arity) : IsModel π D (lm π D) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rintro t a (⟨he, hd⟩ | ⟨hi, hd⟩)
    · obtain ⟨S, hS, ha⟩ := holds_mem hd
      exact ⟨.inl he, hD S hS a ha⟩
    · refine ⟨.inr hi, ?_⟩
      cases hd with
      | mk r hr _ ν => simpa [Atom.ground] using hwf r hr
  · rintro t a (⟨he, hd⟩ | ⟨hi, hd⟩) d hdm
    · obtain ⟨S, hS, ha⟩ := holds_mem hd
      exact ⟨S, hS, a, ha, hdm⟩
    · cases hd with
      | mk r hr _ ν hh =>
        simp only [Atom.ground, List.mem_map] at hdm
        obtain ⟨x, hx, rfl⟩ := hdm
        exact hh x hx
  · intro t a he
    constructor
    · rintro (⟨_, hd⟩ | ⟨hi, _⟩)
      · exact hd
      · exact absurd hi he.2
    · intro hd; exact .inl ⟨he, hd⟩
  · intro r hr ℓ ν hh hb hbody
    refine .inr ⟨⟨r, hr, rfl⟩, ?_⟩
    have key : ∀ b ∈ r.body, IsIDB π b.atom.rel →
        ∃ t', Rel b.ops ℓ t' ∧ Der π D t' (b.atom.ground ν) := by
      intro b hbm hI
      obtain ⟨t', h1, h2⟩ := (evalOps_iff _ _ _ _).1 (hbody b hbm)
      rcases h2 with ⟨he, _⟩ | ⟨_, hd⟩
      · exact absurd hI he.2
      · exact ⟨t', h1, hd⟩
    classical
    refine Der.mk r hr ℓ ν hh hb
      (fun b => if h : b ∈ r.body ∧ IsIDB π b.atom.rel then (key b h.1 h.2).choose else 0)
      (fun b hbm hI => by
        rw [dite_cond_eq_true (eq_true ⟨hbm, hI⟩)]; exact (key b hbm hI).choose_spec.1)
      (fun b hbm hI => by
        rw [dite_cond_eq_true (eq_true ⟨hbm, hI⟩)]; exact (key b hbm hI).choose_spec.2) ?_
    intro b hbm hI
    obtain ⟨t', h1, h2⟩ := (evalOps_iff _ _ _ _).1 (hbody b hbm)
    refine (evalOps_iff _ _ _ _).2 ⟨t', h1, ?_⟩
    rcases h2 with ⟨_, hd⟩ | ⟨hi, _⟩
    · exact hd
    · exact absurd hi hI

theorem entails_iff_der (hwf : ∀ r ∈ π, r.head.args.length = r.head.rel.arity)
    (hD : ∀ S ∈ D.slices, ∀ a ∈ S, a.args.length = a.rel.arity) (ℓ : ℤ) (a : GroundAtom)
    (ha : IsIDB π a.rel) : Entails π D ℓ a ↔ Der π D ℓ a := by
  constructor
  · intro h
    rcases h _ (lm_isModel hwf hD) with ⟨he, _⟩ | ⟨_, hd⟩
    · exact absurd ha he.2
    · exact hd
  · intro h E hE
    exact der_sound h E hE

/-! ### Derivation paths of linear programs -/

/-- A node of the derivation graph: an IDB relation, a tuple of objects, a timestamp. -/
abbrev Node := RelSym × List ℕ × ℤ

/-- The domain conditions on an assignment for a rule. -/
def DomOK (D : TemporalDB) (r : Rule) (ν : ℕ → ℕ) : Prop :=
  (∀ x ∈ r.head.args, D.InDomain (ν x)) ∧ (∀ b ∈ r.body, ∀ x ∈ b.atom.args, D.InDomain (ν x))

/-- The non-IDB atoms of the body of `r` hold at `ℓ` under `ν`. -/
def EdbOK (π : Program) (D : TemporalDB) (r : Rule) (ν : ℕ → ℕ) (ℓ : ℤ) : Prop :=
  ∀ b ∈ r.body, ¬ IsIDB π b.atom.rel → evalOps (dbI D) b.ops ℓ (b.atom.ground ν)

/-- One derivation step: a rule with head `C(c̄)` at `ℓ` whose IDB body atom is `C'(c̄')`,
reached at `ℓ'`. -/
def Step (π : Program) (D : TemporalDB) (u u' : Node) : Prop :=
  ∃ r ∈ π, ∃ ν : ℕ → ℕ, r.head.rel = u.1 ∧ r.head.args.map ν = u.2.1 ∧ DomOK D r ν ∧
    EdbOK π D r ν u.2.2 ∧ ∃ b ∈ r.body, IsIDB π b.atom.rel ∧ b.atom.rel = u'.1 ∧
      b.atom.args.map ν = u'.2.1 ∧ Rel b.ops u.2.2 u'.2.2

/-- An initialization node: a rule without IDB body atoms derives `C(c̄)` at `ℓ`. -/
def Init (π : Program) (D : TemporalDB) (u : Node) : Prop :=
  ∃ r ∈ π, ∃ ν : ℕ → ℕ, r.head.rel = u.1 ∧ r.head.args.map ν = u.2.1 ∧ DomOK D r ν ∧
    EdbOK π D r ν u.2.2 ∧ ∀ b ∈ r.body, ¬ IsIDB π b.atom.rel

theorem path_of_der {ℓ : ℤ} {a : GroundAtom} (h : Der π D ℓ a) :
    ∃ u, Relation.ReflTransGen (Step π D) (a.rel, a.args, ℓ) u ∧ Init π D u := by
  induction h with
  | mk r hr ℓ ν hh hb tw hrel hder hedb ih =>
    by_cases hex : ∃ b ∈ r.body, IsIDB π b.atom.rel
    · obtain ⟨b, hbm, hI⟩ := hex
      obtain ⟨u, hu, hinit⟩ := ih b hbm hI
      refine ⟨u, Relation.ReflTransGen.head ?_ hu, hinit⟩
      exact ⟨r, hr, ν, rfl, rfl, ⟨hh, hb⟩, hedb, b, hbm, hI, rfl, rfl, hrel b hbm hI⟩
    · push Not at hex
      exact ⟨_, .refl, r, hr, ν, rfl, rfl, ⟨hh, hb⟩, hedb, hex⟩

theorem idb_unique {r : Rule} (hlin : r.IsLinear π) {b b' : TAtom} (hb : b ∈ r.body)
    (hb' : b' ∈ r.body) (hI : IsIDB π b.atom.rel) (hI' : IsIDB π b'.atom.rel) : b = b' := by
  obtain ⟨i, rfl⟩ := List.get_of_mem hb
  obtain ⟨j, rfl⟩ := List.get_of_mem hb'
  rw [hlin i j hI hI']

theorem der_of_path (hlin : ∀ r ∈ π, r.IsLinear π) {u v : Node}
    (h : Relation.ReflTransGen (Step π D) u v) (hv : Init π D v) :
    Der π D u.2.2 ⟨u.1, u.2.1⟩ := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    obtain ⟨r, hr, ν, h1, h2, ⟨hh, hb⟩, hedb, hno⟩ := hv
    have := Der.mk (π := π) (D := D) r hr v.2.2 ν hh hb (fun _ => 0)
      (fun b hbm hI => absurd hI (hno b hbm)) (fun b hbm hI => absurd hI (hno b hbm)) hedb
    simpa [Atom.ground, h1, h2] using this
  | @head u w hstep _ ih =>
    obtain ⟨r, hr, ν, h1, h2, ⟨hh, hb⟩, hedb, b, hbm, hI, h3, h4, h5⟩ := hstep
    have := Der.mk (π := π) (D := D) r hr u.2.2 ν hh hb (fun _ => w.2.2)
      (fun b' hbm' hI' => by
        rw [idb_unique (hlin r hr) hbm' hbm hI' hI]; exact h5)
      (fun b' hbm' hI' => by
        rw [idb_unique (hlin r hr) hbm' hbm hI' hI]
        simpa [Atom.ground, h3, h4] using ih) hedb
    simpa [Atom.ground, h1, h2] using this

theorem der_iff_path (hlin : ∀ r ∈ π, r.IsLinear π) (ℓ : ℤ) (a : GroundAtom) :
    Der π D ℓ a ↔ ∃ u, Relation.ReflTransGen (Step π D) (a.rel, a.args, ℓ) u ∧ Init π D u :=
  ⟨path_of_der, fun ⟨_, hu, hi⟩ => der_of_path hlin hu hi⟩

end Proof
