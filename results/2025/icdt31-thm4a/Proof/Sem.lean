import Spec
import Proof.Walk
import Proof.Norm

/-!
# Countermodels as good traces

For a query `q` and a temporal database `D` over objects `O`, a countermodel to
a goal atom is the same as a good trace (`Walk.Good`) for the data of the walk
read off `q` and `D`: the atoms are the relation symbols of `q` applied to
tuples of objects, and a frame passes the check when every rule of `q` holds at
the centre of its window.
-/

namespace Mem

open Problem Spec

variable (q : Query)

/-- The relation symbols of a query, with their arities. -/
def symList : List (ℕ × ℕ) := (q.atoms.map fun a => (a.rel, a.args.length)).dedup

/-- The relation symbols of a query. -/
abbrev Sym : Type := {p : ℕ × ℕ // p ∈ symList q}

/-- Ground atoms over the relation symbols of the query. -/
abbrev At (O : Type) : Type := Σ s : Sym q, (Fin s.1.2 → O)

/-- The maximal number of operators in a literal. -/
def K : ℕ := (q.rules.flatMap fun r => r.body.map fun l => l.ops.length).foldr max 0

/-- A bound on the variables of the rules. -/
def M : ℕ := (q.rules.flatMap Rule.vars).foldr max 0 + 1

theorem le_foldr_max {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

variable {q}

theorem ops_le_K {r : Rule} (hr : r ∈ q.rules) {l : Literal} (hl : l ∈ r.body) :
    l.ops.length ≤ K q :=
  le_foldr_max (List.mem_flatMap.mpr ⟨r, hr, List.mem_map_of_mem hl⟩)

theorem var_lt_M {r : Rule} (hr : r ∈ q.rules) {v : ℕ} (hv : v ∈ r.vars) : v < M q :=
  Nat.lt_succ_of_le (le_foldr_max (List.mem_flatMap.mpr ⟨r, hr, hv⟩))

theorem mem_symList {a : Atom} (h : a ∈ q.atoms) : (a.rel, a.args.length) ∈ symList q :=
  List.mem_dedup.mpr (List.mem_map_of_mem h)

theorem mem_sym_body {r : Rule} (hr : r ∈ q.rules) {l : Literal} (hl : l ∈ r.body) :
    (l.atom.rel, l.atom.args.length) ∈ symList q :=
  mem_symList (List.mem_flatMap.mpr ⟨r, hr, List.mem_cons_of_mem _ (List.mem_map_of_mem hl)⟩)

theorem mem_sym_head {r : Rule} (hr : r ∈ q.rules) :
    (r.head.rel, r.head.args.length) ∈ symList q :=
  mem_symList (List.mem_flatMap.mpr ⟨r, hr, List.mem_cons_self⟩)

theorem hasArity_of_mem {R m : ℕ} (h : (R, m) ∈ symList q) : q.HasArity R m := by
  obtain ⟨a, ha, he⟩ := List.mem_map.mp (List.mem_dedup.mp h)
  simp only [Prod.mk.injEq] at he
  exact ⟨a, ha, he.1, he.2⟩

theorem mem_of_hasArity {R m : ℕ} (h : q.HasArity R m) : (R, m) ∈ symList q := by
  obtain ⟨a, ha, h1, h2⟩ := h
  have := mem_symList ha
  rwa [h1, h2] at this

/-- The atom of `a` under the valuation `ν`. -/
def atomOf {O : Type} (a : Atom) (h : (a.rel, a.args.length) ∈ symList q) (ν : ℕ → O) :
    At q O :=
  ⟨⟨_, h⟩, fun i => ν (a.args.get i)⟩

/-- The value of a normalized literal in a frame whose window is centred at slot `K`. -/
def litVal {A : Type} {w : ℕ} (fr : Walk.Frame A w) (k0 : ℕ) (a : A) : NOp → Prop
  | .pt k => ∃ j : Fin (w + 1), (j : ℤ) = k + k0 ∧ fr.win j a
  | .aft k => (∃ j : Fin (w + 1), k + k0 < j ∧ fr.win j a) ∨ fr.fut a
  | .bef k => fr.past a ∨ ∃ j : Fin (w + 1), (j : ℤ) < k + k0 ∧ fr.win j a
  | .any => fr.past a ∨ (∃ j, fr.win j a) ∨ fr.fut a

theorem litVal_frameAt {A : Type} (k0 : ℕ) (F : ℤ → A → Prop) (t : ℤ) (a : A) (n : NOp)
    (hn : |n.off| ≤ k0) :
    litVal (Walk.frameAt (w := 2 * k0) F (t - k0)) k0 a n ↔ n.eval (fun s => F s a) t := by
  rw [abs_le] at hn
  cases n with
  | pt k =>
    simp only [litVal, NOp.eval, Walk.frameAt, NOp.off] at hn ⊢
    constructor
    · rintro ⟨j, hj, h⟩
      rw [show t - k0 + (j : ℤ) = t + k by omega] at h
      exact h
    · intro h
      refine ⟨⟨(k + k0).toNat, by omega⟩, by simp; omega, ?_⟩
      simp only
      rw [show t - k0 + (((k + k0).toNat : ℕ) : ℤ) = t + k by omega]
      exact h
  | aft k =>
    simp only [litVal, NOp.eval, Walk.frameAt, NOp.off] at hn ⊢
    push_cast
    constructor
    · rintro (⟨j, hj, h⟩ | ⟨s, hs, h⟩)
      · exact ⟨_, by omega, h⟩
      · exact ⟨s, by omega, h⟩
    · rintro ⟨s, hs, h⟩
      by_cases hs' : s ≤ t + k0
      · left
        refine ⟨⟨(s - (t - k0)).toNat, by omega⟩, by simp; omega, ?_⟩
        simp only
        rw [show t - k0 + (((s - (t - k0)).toNat : ℕ) : ℤ) = s by omega]
        exact h
      · exact Or.inr ⟨s, by omega, h⟩
  | bef k =>
    simp only [litVal, NOp.eval, Walk.frameAt, NOp.off] at hn ⊢
    constructor
    · rintro (⟨s, hs, h⟩ | ⟨j, hj, h⟩)
      · exact ⟨s, by omega, h⟩
      · exact ⟨_, by omega, h⟩
    · rintro ⟨s, hs, h⟩
      by_cases hs' : s < t - k0
      · exact Or.inl ⟨s, hs', h⟩
      · right
        refine ⟨⟨(s - (t - k0)).toNat, by omega⟩, by simp; omega, ?_⟩
        simp only
        rw [show t - k0 + (((s - (t - k0)).toNat : ℕ) : ℤ) = s by omega]
        exact h
  | any =>
    simp only [litVal, NOp.eval, Walk.frameAt]
    constructor
    · rintro (⟨s, -, h⟩ | ⟨j, h⟩ | ⟨s, -, h⟩)
      · exact ⟨s, h⟩
      · exact ⟨_, h⟩
      · exact ⟨s, h⟩
    · rintro ⟨s, h⟩
      by_cases h1 : s < t - k0
      · exact Or.inl ⟨s, h1, h⟩
      by_cases h2 : t - k0 + (2 * k0 : ℕ) < s
      · exact Or.inr (Or.inr ⟨s, h2, h⟩)
      · refine Or.inr (Or.inl ⟨⟨(s - (t - k0)).toNat, by omega⟩, ?_⟩)
        simp only
        rw [show t - k0 + (((s - (t - k0)).toNat : ℕ) : ℤ) = s by omega]
        exact h

theorem NOp.eval_congr {P Q : ℤ → Prop} (h : ∀ u, P u ↔ Q u) {n : NOp} {t : ℤ} :
    n.eval P t ↔ n.eval Q t := by
  cases n <;> simp [NOp.eval, h]

theorem evalOps_congr {P Q : ℤ → Prop} (h : ∀ u, P u ↔ Q u) {os : List Op} {t : ℤ} :
    evalOps P os t ↔ evalOps Q os t := by
  rw [evalOps_iff, evalOps_iff]
  exact NOp.eval_congr h

section Check

variable (q) {O : Type} (D : TDB O)

/-- The valuation read off a tuple of `M q` objects. -/
def valOf (x : Fin (M q) → O) : ℕ → O := fun v => x ⟨v % M q, Nat.mod_lt _ (Nat.succ_pos _)⟩

/-- A frame passes the check: every rule holds at the centre of its window. -/
def Check (fr : Walk.Frame (At q O) (2 * K q)) : Prop :=
  ∀ (r : Rule) (hr : r ∈ q.rules) (x : Fin (M q) → O),
    (∀ v ∈ r.vars, D.dom (valOf q x v)) →
    (∀ (l : Literal) (hl : l ∈ r.body),
      litVal fr (K q) (atomOf l.atom (mem_sym_body hr hl) (valOf q x)) (norm l.ops)) →
    fr.win ⟨K q, by omega⟩ (atomOf r.head (mem_sym_head hr) (valOf q x))

/-- The data of the walk for `q` and `D`. -/
def data (n ℓ : ℕ) (g : At q O) : Walk.Data (At q O) (2 * K q) where
  IsE a := a.1.1.1 ∉ q.idb
  Allowed a := ∀ i, D.dom (a.2 i)
  n := n
  DB t a := D.fact t a.1.1.1 (List.ofFn a.2)
  Check := Check q D
  ℓ := ℓ
  g := g

end Check

theorem ofFn_get_map {O : Type} (ν : ℕ → O) (l : List ℕ) :
    List.ofFn (fun i : Fin l.length => ν (l.get i)) = l.map ν :=
  List.ofFn_getElem_eq_map l ν

theorem at_ofFn {O : Type} {R m : ℕ} (x : Fin m → O) (h : (R, (List.ofFn x).length) ∈ symList q)
    (hs : (R, m) ∈ symList q) :
    (⟨⟨_, h⟩, (List.ofFn x).get⟩ : At q O) = ⟨⟨(R, m), hs⟩, x⟩ := by
  have hl : (List.ofFn x).length = m := List.length_ofFn
  refine Sigma.ext (Subtype.ext (by simp [hl])) ?_
  simp only
  refine (Fin.heq_fun_iff hl).mpr fun i => ?_
  simp

theorem valOf_eq {O : Type} (ν : ℕ → O) {v : ℕ} (hv : v < M q) :
    valOf q (fun i => ν i) v = ν v := by
  simp only [valOf, Nat.mod_eq_of_lt hv]

/-- **Countermodels are good traces.** -/
theorem not_certain_iff {O : Type} (D : TDB O) (n ℓ : ℕ) (s : Sym q) (hs : s.1.1 = q.goal)
    (hG : q.goal ∈ q.idb) (tup : Fin s.1.2 → O) :
    ¬ GCertain q D ℓ (List.ofFn tup) ↔ ∃ F, Walk.Good (data q D n ℓ ⟨s, tup⟩) F := by
  classical
  constructor
  · intro hc
    simp only [GCertain, not_forall] at hc
    obtain ⟨E, hE, hnot⟩ := hc
    let F : ℤ → At q O → Prop := fun t a => GHolds q D E t a.1.1.1 (List.ofFn a.2)
    have hconv : ∀ (t : ℤ) (a : Atom) (h : (a.rel, a.args.length) ∈ symList q) (ν : ℕ → O),
        F t (atomOf a h ν) ↔ GHolds q D E t a.rel (a.args.map ν) := by
      intro t a h ν
      simp only [F, atomOf]
      rw [ofFn_get_map]
    refine ⟨F, fun t a ha => ?_, fun t a ha h => ?_, fun t => ?_, ?_⟩
    · simp only [F, GHolds, data] at ha ⊢
      simp [ha]
    · simp only [F, GHolds, data] at ha h ⊢
      push Not at ha
      rcases h with ⟨-, h⟩ | ⟨h', -⟩
      · intro i
        exact (hE.1 _ _ _ h).2.2 _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
      · exact absurd ha h'
    · intro r hr x hdom hbody
      have := hE.2 r hr (t + K q) (valOf q x) hdom (fun l hl => by
        have hb := hbody l hl
        rw [show t = t + K q - K q by ring, litVal_frameAt] at hb
        · rw [evalOps_iff]
          refine (NOp.eval_congr ?_).mp hb
          intro u
          exact hconv u _ _ _
        · exact le_trans (off_norm_le _) (by exact_mod_cast ops_le_K hr hl))
      simp only [Walk.frameAt]
      rw [hconv]
      exact this
    · simp only [F, data, GHolds, hs, hG, true_and]
      rintro (h | ⟨h, -⟩)
      · exact hnot h
      · exact h trivial
  · rintro ⟨F, hF⟩ hc
    let E : ℤ → ℕ → List O → Prop := fun t R args =>
      R ∈ q.idb ∧ ∃ h : (R, args.length) ∈ symList q, F t ⟨⟨_, h⟩, args.get⟩
    have hconv : ∀ (t : ℤ) (sym : Sym q) (x : Fin sym.1.2 → O),
        GHolds q D E t sym.1.1 (List.ofFn x) ↔ F t ⟨sym, x⟩ := by
      intro t sym x
      obtain ⟨⟨R, m⟩, hsym⟩ := sym
      by_cases hR : R ∈ q.idb
      · simp only [GHolds, hR, true_and, not_true_eq_false, false_and, or_false, E]
        constructor
        · rintro ⟨h, hf⟩
          rwa [at_ofFn x h hsym] at hf
        · intro hf
          have h : (R, (List.ofFn x).length) ∈ symList q := by simpa using hsym
          exact ⟨h, by rwa [at_ofFn x h hsym]⟩
      · simp only [GHolds, hR, false_and, false_or, not_false_eq_true, true_and]
        exact (hF.1 t ⟨⟨(R, m), hsym⟩, x⟩ hR).symm
    have hconv' : ∀ (t : ℤ) (a : Atom) (h : (a.rel, a.args.length) ∈ symList q) (ν : ℕ → O),
        F t (atomOf a h ν) ↔ GHolds q D E t a.rel (a.args.map ν) := by
      intro t a h ν
      rw [← ofFn_get_map]
      exact (hconv t _ _).symm
    have hE : GIsModel q D E := by
      refine ⟨fun t R args h => ⟨h.1, hasArity_of_mem h.2.1, fun d hd => ?_⟩, ?_⟩
      · obtain ⟨hR, hm, hf⟩ := h
        have := hF.2.1 t _ (by simpa [data] using hR) hf
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
        exact this ⟨i, hi⟩
      · intro r hr t ν hdom hbody
        let x : Fin (M q) → O := fun i => ν i
        have hval : ∀ v ∈ r.vars, valOf q x v = ν v := fun v hv => valOf_eq ν (var_lt_M hr hv)
        have hmap : ∀ (a : Atom), (∀ v ∈ a.args, v ∈ r.vars) →
            a.args.map (valOf q x) = a.args.map ν := fun a ha =>
          List.map_congr_left (fun v hv => hval v (ha v hv))
        have hbv : ∀ l ∈ r.body, ∀ v ∈ l.atom.args, v ∈ r.vars := fun l hl v hv =>
          List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, hl, hv⟩)
        have hhv : ∀ v ∈ r.head.args, v ∈ r.vars := fun v hv => List.mem_append_left _ hv
        have := hF.2.2.1 (t - K q) r hr x (fun v hv => by rw [hval v hv]; exact hdom v hv)
          (fun l hl => by
            rw [litVal_frameAt]
            · rw [← evalOps_iff]
              refine (evalOps_congr ?_).mpr (hbody l hl)
              intro u
              rw [hconv', hmap _ (hbv l hl)]
            · exact le_trans (off_norm_le _) (by exact_mod_cast ops_le_K hr hl))
        simp only [Walk.frameAt, sub_add_cancel] at this
        rw [hconv', hmap _ hhv] at this
        exact this
    have := hc E hE
    have h2 := (hconv ℓ s tup).mp (by
      simp only [GHolds, hs, hG, true_and]
      exact Or.inl this)
    exact hF.2.2.2 h2

end Mem
