import Proof.Attack
import Proof.Repairs

/-!
# The reduction from SAT to the complement of CERTAINTY(q)

Given a strong cycle `F ⇄ G` of length two (`F ⇝ G` strong), we encode a CNF formula
`φ` into a set of facts for `q`, following Koutris–Wijsen: from `φ` we build an instance
of `q₀ = {R₀(x; y), S₀(y, z; x)}` (nodes for variables, clauses and one tautological
clause `x ∨ ¬x` per variable), whose embeddings are the triples `τ = (X, ℓ, Z)` with
`ℓ` a literal of the clause node `Z` and `X ∈ {Z, var ℓ}`; each variable `u` of `q` then
receives the projection of `τ` on the components `x` (if `u ∉ G⁺`), `y` (if `u ∉ F⁺`)
and `z` (if `u ∉ F*`). Some repair of the resulting database falsifies `q` iff `φ` is
satisfiable.
-/

namespace Proof

open Problem Classical

/-- A CNF formula over a type of elements: clauses, positive and negative occurrences. -/
structure CNF (A : Type) where
  isCl : A → Prop
  pos : A → A → Prop
  neg : A → A → Prop

namespace CNF

variable {A : Type} (φ : CNF A)

/-- Satisfiability. -/
def Sat : Prop :=
  ∃ σ : A → Prop, ∀ c, φ.isCl c → ∃ x, (φ.pos c x ∧ σ x) ∨ (φ.neg c x ∧ ¬ σ x)

/-- No clause is empty. -/
def NoEmpty : Prop :=
  ∀ c, φ.isCl c → ∃ x, φ.pos c x ∨ φ.neg c x

end CNF

/-- Nodes of the `q₀`-instance: variables, clauses, and tautological clauses. -/
inductive Node (A : Type)
  | var (x : A)
  | cl (c : A)
  | taut (x : A)

/-- Triples `(X, ℓ, Z)`. -/
abbrev Trip (A : Type) := Node A × (A × Bool) × Node A

/-- Values: partial triples. -/
abbrev Val (A : Type) := Option (Node A) × Option (A × Bool) × Option (Node A)

variable {A : Type} (φ : CNF A)

/-- The literal `ℓ` occurs in the clause node `Z`. -/
def Occ (ℓ : A × Bool) : Node A → Prop
  | .cl c => φ.isCl c ∧ (if ℓ.2 then φ.pos c ℓ.1 else φ.neg c ℓ.1)
  | .taut x => x = ℓ.1
  | .var _ => False

/-- The embeddings of `q₀` in the `q₀`-instance of `φ`. -/
def Emb (τ : Trip A) : Prop :=
  Occ φ τ.2.1 τ.2.2 ∧ (τ.1 = τ.2.2 ∨ τ.1 = Node.var τ.2.1.1)

section Gadget

variable (keys : KeySpec) (q : Query) (F G : Fin q.length)

/-- The value of the variable `u` of `q` under the triple `τ`. -/
noncomputable def theta (τ : Trip A) (u : ℕ) : Val A :=
  (if ¬ Plus keys q G u then some τ.1 else none,
   if ¬ Plus keys q F u then some τ.2.1 else none,
   if ¬ Star keys q F u then some τ.2.2 else none)

/-- The fact of the `i`-th atom under the triple `τ`, values encoded by `enc`. -/
noncomputable def gfact (enc : Val A → ℕ) (i : Fin q.length) (τ : Trip A) : ℕ × List ℕ :=
  (q[i].rel, q[i].args.map fun u => enc (theta keys q F G τ u))

/-- The database of the reduction. -/
def gFS (enc : Val A → ℕ) : Set (ℕ × List ℕ) :=
  {f | ∃ (i : Fin q.length) (τ : Trip A), Emb φ τ ∧ f = gfact keys q F G enc i τ}

/-- The hypotheses on `F ⇄ G`. -/
structure Cyc : Prop where
  sjf : q.SelfJoinFree
  fg : AEdge keys q F G
  gf : AEdge keys q G F
  strong : ¬ KeyImp keys q F G

variable {keys q F G}

theorem rel_inj (hq : q.SelfJoinFree) {i j : Fin q.length} (h : q[i].rel = q[j].rel) : i = j := by
  have h' : (q.map Atom.rel)[i.1]'(by simp) = (q.map Atom.rel)[j.1]'(by simp) := by
    simpa using h
  exact Fin.ext ((List.Nodup.getElem_inj_iff hq).mp h')

theorem AttR.exists_start {i : Fin q.length} {x : ℕ} (h : AttR keys q i x) :
    ∃ y ∈ nonKeyVars keys q[i], ¬ Plus keys q i y := by
  induction h with
  | start hx hn => exact ⟨_, hx, hn⟩
  | step _ _ _ ih => exact ih

variable (hc : Cyc keys q F G)
include hc

theorem Cyc.ne : F ≠ G := hc.fg.1

/-! ### The typing of the variables of `F`, `G` and the other atoms -/

theorem Cyc.T1 {u : ℕ} (hu : u ∈ keyVars keys q[F]) :
    Plus keys q F u ∧ Star keys q F u :=
  ⟨plus_of_key hu, star_of_plus (plus_of_key hu)⟩

theorem Cyc.T2 : ∃ u ∈ keyVars keys q[F], ¬ Plus keys q G u := by
  obtain ⟨-, k, hk, hatt⟩ := hc.gf
  exact ⟨k, hk, hatt.not_plus⟩

theorem Cyc.T3 {u : ℕ} (hu : u ∈ q[F].args) : Star keys q F u := star_of_args hu

theorem Cyc.T4 : ∃ u ∈ q[F].args, ¬ Plus keys q F u := by
  obtain ⟨-, w, -, hatt⟩ := hc.fg
  obtain ⟨y, hy, hn⟩ := hatt.exists_start
  exact ⟨y, nonKeyVars_subset _ y hy, hn⟩

theorem Cyc.T5 {u : ℕ} (hu : u ∈ keyVars keys q[G]) : Plus keys q G u := plus_of_key hu

theorem Cyc.T6y : ∃ u ∈ keyVars keys q[G], ¬ Plus keys q F u := by
  obtain ⟨-, w, hw, hatt⟩ := hc.fg
  exact ⟨w, hw, hatt.not_plus⟩

theorem Cyc.T6z : ∃ u ∈ keyVars keys q[G], ¬ Star keys q F u := by
  have := hc.strong
  unfold KeyImp at this
  push Not at this
  exact this

theorem Cyc.T7 : ∃ u ∈ q[G].args, ¬ Plus keys q G u := by
  obtain ⟨-, k, -, hatt⟩ := hc.gf
  obtain ⟨y, hy, hn⟩ := hatt.exists_start
  exact ⟨y, nonKeyVars_subset _ y hy, hn⟩

theorem Cyc.T8x {i : Fin q.length} (hiG : i ≠ G) (h : ∃ u ∈ q[i].args, ¬ Plus keys q G u) :
    ∃ k ∈ keyVars keys q[i], ¬ Plus keys q G k := by
  by_contra hn
  push Not at hn
  obtain ⟨u, hu, hnu⟩ := h
  exact hnu (plus_of_keys hiG hn hu)

theorem Cyc.T8y {i : Fin q.length} (hiF : i ≠ F) (h : ∃ u ∈ q[i].args, ¬ Plus keys q F u) :
    ∃ k ∈ keyVars keys q[i], ¬ Plus keys q F k := by
  by_contra hn
  push Not at hn
  obtain ⟨u, hu, hnu⟩ := h
  exact hnu (plus_of_keys hiF hn hu)

omit hc in
theorem T8z {i : Fin q.length} (h : ∃ u ∈ q[i].args, ¬ Star keys q F u) :
    ∃ k ∈ keyVars keys q[i], ¬ Star keys q F k := by
  by_contra hn
  push Not at hn
  obtain ⟨u, hu, hnu⟩ := h
  exact hnu (star_of_keys hn hu)

/-! ### Facts and blocks -/

variable {enc : Val A → ℕ}

omit hc in
theorem gfact_eq_iff {i : Fin q.length} {τ τ' : Trip A} :
    gfact keys q F G enc i τ = gfact keys q F G enc i τ' ↔
      ∀ u ∈ q[i].args, enc (theta keys q F G τ u) = enc (theta keys q F G τ' u) := by
  unfold gfact
  simp only [Prod.mk.injEq, true_and]
  exact List.map_inj_left

omit hc in
theorem sameBlock_iff {i : Fin q.length} {τ τ' : Trip A} :
    SameBlock keys (gfact keys q F G enc i τ) (gfact keys q F G enc i τ') ↔
      ∀ u ∈ keyVars keys q[i], enc (theta keys q F G τ u) = enc (theta keys q F G τ' u) := by
  unfold SameBlock gfact keyVars
  simp only [true_and, ← List.map_take]
  exact List.map_inj_left

omit hc in
theorem sameBlock_rel (hq : q.SelfJoinFree) {i j : Fin q.length} {τ τ' : Trip A}
    (h : SameBlock keys (gfact keys q F G enc i τ) (gfact keys q F G enc j τ')) : i = j :=
  rel_inj hq h.1

omit hc in
theorem theta_x {τ : Trip A} {u : ℕ} (hu : ¬ Plus keys q G u) :
    (theta keys q F G τ u).1 = some τ.1 := by
  simp [theta, hu]

omit hc in
theorem theta_y {τ : Trip A} {u : ℕ} (hu : ¬ Plus keys q F u) :
    (theta keys q F G τ u).2.1 = some τ.2.1 := by
  simp [theta, hu]

omit hc in
theorem theta_z {τ : Trip A} {u : ℕ} (hu : ¬ Star keys q F u) :
    (theta keys q F G τ u).2.2 = some τ.2.2 := by
  simp [theta, hu]

variable (henc : Function.Injective enc)
include henc

theorem sameBlock_F_iff {τ τ' : Trip A} :
    SameBlock keys (gfact keys q F G enc F τ) (gfact keys q F G enc F τ') ↔ τ.1 = τ'.1 := by
  rw [sameBlock_iff]
  constructor
  · intro h
    obtain ⟨u, hu, hn⟩ := hc.T2
    have := henc (h u hu)
    have := congrArg Prod.fst this
    rw [theta_x hn, theta_x hn] at this
    exact Option.some_injective _ this
  · intro h u hu
    obtain ⟨h1, h2⟩ := hc.T1 hu
    simp [theta, h1, h2, h]

theorem gfact_F_eq_iff {τ τ' : Trip A} :
    gfact keys q F G enc F τ = gfact keys q F G enc F τ' ↔ τ.1 = τ'.1 ∧ τ.2.1 = τ'.2.1 := by
  rw [gfact_eq_iff]
  constructor
  · intro h
    refine ⟨(sameBlock_F_iff hc henc).mp ((sameBlock_iff).mpr fun u hu =>
      h u (keyVars_subset _ u hu)), ?_⟩
    obtain ⟨u, hu, hn⟩ := hc.T4
    have := congrArg (fun v => v.2.1) (henc (h u hu))
    simp only [theta_y hn] at this
    exact Option.some_injective _ this
  · rintro ⟨h1, h2⟩ u hu
    have h3 := hc.T3 hu
    simp [theta, h3, h1, h2]

theorem sameBlock_G_iff {τ τ' : Trip A} :
    SameBlock keys (gfact keys q F G enc G τ) (gfact keys q F G enc G τ') ↔
      τ.2.1 = τ'.2.1 ∧ τ.2.2 = τ'.2.2 := by
  rw [sameBlock_iff]
  constructor
  · intro h
    obtain ⟨u, hu, hn⟩ := hc.T6y
    obtain ⟨v, hv, hm⟩ := hc.T6z
    have e1 := congrArg (fun w => w.2.1) (henc (h u hu))
    have e2 := congrArg (fun w => w.2.2) (henc (h v hv))
    simp only [theta_y hn, theta_z hm] at e1 e2
    exact ⟨Option.some_injective _ e1, Option.some_injective _ e2⟩
  · rintro ⟨h1, h2⟩ u hu
    have h3 := hc.T5 hu
    simp [theta, h3, h1, h2]

theorem gfact_G_eq {τ τ' : Trip A}
    (h : gfact keys q F G enc G τ = gfact keys q F G enc G τ') : τ = τ' := by
  have hb0 : SameBlock keys (gfact keys q F G enc G τ) (gfact keys q F G enc G τ') := by
    rw [h]; exact sameBlock_refl _
  have hb := (sameBlock_G_iff hc henc).mp hb0
  rw [gfact_eq_iff] at h
  obtain ⟨u, hu, hn⟩ := hc.T7
  have := congrArg Prod.fst (henc (h u hu))
  simp only [theta_x hn] at this
  exact Prod.ext (Option.some_injective _ this) (Prod.ext hb.1 hb.2)

theorem gfact_other_of_sameBlock {i : Fin q.length} (hiF : i ≠ F) (hiG : i ≠ G) {τ τ' : Trip A}
    (h : SameBlock keys (gfact keys q F G enc i τ) (gfact keys q F G enc i τ')) :
    gfact keys q F G enc i τ = gfact keys q F G enc i τ' := by
  rw [sameBlock_iff] at h
  rw [gfact_eq_iff]
  intro u hu
  congr 1
  have hx : ¬ Plus keys q G u → τ.1 = τ'.1 := by
    intro hn
    obtain ⟨k, hk, hnk⟩ := hc.T8x hiG ⟨u, hu, hn⟩
    have := congrArg Prod.fst (henc (h k hk))
    simp only [theta_x hnk] at this
    exact Option.some_injective _ this
  have hy : ¬ Plus keys q F u → τ.2.1 = τ'.2.1 := by
    intro hn
    obtain ⟨k, hk, hnk⟩ := hc.T8y hiF ⟨u, hu, hn⟩
    have := congrArg (fun w => w.2.1) (henc (h k hk))
    simp only [theta_y hnk] at this
    exact Option.some_injective _ this
  have hz : ¬ Star keys q F u → τ.2.2 = τ'.2.2 := by
    intro hn
    obtain ⟨k, hk, hnk⟩ := T8z ⟨u, hu, hn⟩
    have := congrArg (fun w => w.2.2) (henc (h k hk))
    simp only [theta_z hnk] at this
    exact Option.some_injective _ this
  unfold theta
  by_cases h1 : Plus keys q G u <;> by_cases h2 : Plus keys q F u <;>
    by_cases h3 : Star keys q F u <;> simp_all

/-! ### Embeddings -/

omit hc henc in
theorem gfact_mem_gFS {i : Fin q.length} {τ : Trip A} (h : Emb φ τ) :
    gfact keys q F G enc i τ ∈ gFS φ keys q F G enc := ⟨i, τ, h, rfl⟩

/-- An embedding whose `F`- and `G`-facts are chosen gives an embedding of `q`. -/
theorem embeds_of {r : Set (ℕ × List ℕ)} (hr : SetRepair keys (gFS φ keys q F G enc) r)
    {τ : Trip A} (hτ : Emb φ τ) (hF : gfact keys q F G enc F τ ∈ r)
    (hG : gfact keys q F G enc G τ ∈ r) : Embeds q r := by
  refine ⟨fun u => enc (theta keys q F G τ u), fun a ha => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  change gfact keys q F G enc ⟨i, hi⟩ τ ∈ r
  set j : Fin q.length := ⟨i, hi⟩
  by_cases hjF : j = F
  · rw [hjF]; exact hF
  by_cases hjG : j = G
  · rw [hjG]; exact hG
  obtain ⟨g, hg, hb⟩ := hr.cover _ (gfact_mem_gFS φ hτ (i := j))
  obtain ⟨j', τ', hτ', rfl⟩ := hr.sub hg
  have := sameBlock_rel hc.sjf hb
  subst this
  rw [gfact_other_of_sameBlock hc henc hjF hjG hb]
  exact hg

/-- An embedding into a subset of the facts assigns a triple to every atom. -/
theorem atom_triples {r : Set (ℕ × List ℕ)} (hsub : r ⊆ gFS φ keys q F G enc) {μ : ℕ → ℕ}
    (hμ : ∀ a ∈ q, (a.rel, a.args.map μ) ∈ r) (i : Fin q.length) :
    ∃ τ, Emb φ τ ∧ gfact keys q F G enc i τ ∈ r ∧
      ∀ u ∈ q[i].args, μ u = enc (theta keys q F G τ u) := by
  have hin := hμ q[i] (List.getElem_mem _)
  obtain ⟨j, τ, hτ, he⟩ := hsub hin
  have hij : i = j := rel_inj hc.sjf (congrArg Prod.fst he)
  subst hij
  refine ⟨τ, hτ, he ▸ hin, ?_⟩
  have := congrArg Prod.snd he
  simp only [gfact] at this
  intro u hu
  exact List.map_inj_left.mp this u hu

/-- Along an attack path of `F`, the `y`-component is propagated. -/
theorem path_y {r : Set (ℕ × List ℕ)} (hsub : r ⊆ gFS φ keys q F G enc) {μ : ℕ → ℕ}
    (hμ : ∀ a ∈ q, (a.rel, a.args.map μ) ∈ r) {τF : Trip A}
    (hτF : ∀ u ∈ q[F].args, μ u = enc (theta keys q F G τF u)) :
    ∀ x, AttR keys q F x → ∃ w : Val A, μ x = enc w ∧ w.2.1 = some τF.2.1 := by
  intro x hx
  induction hx with
  | @start x hx hn =>
    exact ⟨_, hτF x (nonKeyVars_subset _ x hx), theta_y hn⟩
  | @step y x hy hco hn ih =>
    obtain ⟨w, hw, hwy⟩ := ih
    obtain ⟨a, ha, hya, hxa⟩ := hco
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨τ, -, -, hτ⟩ := atom_triples φ hc henc hsub hμ ⟨j, hj⟩
    have e1 := henc ((hw.symm.trans (hτ y hya)))
    rw [e1, theta_y hy.not_plus] at hwy
    refine ⟨_, hτ x hxa, ?_⟩
    rw [theta_y hn, hwy]

/-- Along an attack path of `G`, the `x`-component is propagated. -/
theorem path_x {r : Set (ℕ × List ℕ)} (hsub : r ⊆ gFS φ keys q F G enc) {μ : ℕ → ℕ}
    (hμ : ∀ a ∈ q, (a.rel, a.args.map μ) ∈ r) {τG : Trip A}
    (hτG : ∀ u ∈ q[G].args, μ u = enc (theta keys q F G τG u)) :
    ∀ x, AttR keys q G x → ∃ w : Val A, μ x = enc w ∧ w.1 = some τG.1 := by
  intro x hx
  induction hx with
  | @start x hx hn =>
    exact ⟨_, hτG x (nonKeyVars_subset _ x hx), theta_x hn⟩
  | @step y x hy hco hn ih =>
    obtain ⟨w, hw, hwy⟩ := ih
    obtain ⟨a, ha, hya, hxa⟩ := hco
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨τ, -, -, hτ⟩ := atom_triples φ hc henc hsub hμ ⟨j, hj⟩
    have e1 := henc ((hw.symm.trans (hτ y hya)))
    rw [e1, theta_x hy.not_plus] at hwy
    refine ⟨_, hτ x hxa, ?_⟩
    rw [theta_x hn, hwy]

/-- In an embedding, the triples of `F` and `G` agree on `X` and `ℓ`. -/
theorem triples_agree {r : Set (ℕ × List ℕ)} (hsub : r ⊆ gFS φ keys q F G enc) {μ : ℕ → ℕ}
    (hμ : ∀ a ∈ q, (a.rel, a.args.map μ) ∈ r) {τF τG : Trip A}
    (hτF : ∀ u ∈ q[F].args, μ u = enc (theta keys q F G τF u))
    (hτG : ∀ u ∈ q[G].args, μ u = enc (theta keys q F G τG u)) :
    τF.1 = τG.1 ∧ τF.2.1 = τG.2.1 := by
  constructor
  · obtain ⟨-, k, hk, hatt⟩ := hc.gf
    obtain ⟨w, hw, hwx⟩ := path_x φ hc henc hsub hμ hτG k hatt
    have := henc (hw.symm.trans (hτF k (keyVars_subset _ k hk)))
    rw [this, theta_x hatt.not_plus] at hwx
    exact Option.some_injective _ hwx
  · obtain ⟨-, w, hw, hatt⟩ := hc.fg
    obtain ⟨v, hv, hvy⟩ := path_y φ hc henc hsub hμ hτF w hatt
    have := henc (hv.symm.trans (hτG w (keyVars_subset _ w hw)))
    rw [this, theta_y hatt.not_plus] at hvy
    exact (Option.some_injective _ hvy).symm

/-! ### Correctness of the reduction -/

/-- A literal is true under `σ`. -/
def LitTrue (σ : A → Prop) (ℓ : A × Bool) : Prop := if ℓ.2 then σ ℓ.1 else ¬ σ ℓ.1

omit hc henc in
theorem occ_cl_iff {ℓ : A × Bool} {c : A} :
    Occ φ ℓ (.cl c) ↔ φ.isCl c ∧ (if ℓ.2 then φ.pos c ℓ.1 else φ.neg c ℓ.1) := Iff.rfl

/-- A satisfying assignment gives a repair falsifying `q`. -/
theorem falsifying_of_sat [Nonempty A] (hs : φ.Sat) :
    ∃ r, SetRepair keys (gFS φ keys q F G enc) r ∧ ¬ Embeds q r := by
  obtain ⟨σ, hσ⟩ := hs
  -- the literal chosen in the `F`-block of each node
  let rF : Node A → A × Bool := fun X =>
    match X with
    | .var x => (x, decide (¬ σ x))
    | .cl c => if h : ∃ ℓ : A × Bool, Occ φ ℓ (.cl c) ∧ LitTrue σ ℓ then h.choose
        else Classical.arbitrary _
    | .taut x => (x, decide (σ x))
  let rG : (A × Bool) → Node A → Node A := fun ℓ Z => if LitTrue σ ℓ then .var ℓ.1 else Z
  let r : Set (ℕ × List ℕ) := {f | ∃ i τ, Emb φ τ ∧ f = gfact keys q F G enc i τ ∧
    (i = F → τ.2.1 = rF τ.1) ∧ (i = G → τ.1 = rG τ.2.1 τ.2.2)}
  have hne := hc.ne
  -- the chosen literal of a clause node is true and occurs in it
  have hrF_cl : ∀ c, φ.isCl c → Occ φ (rF (.cl c)) (.cl c) ∧ LitTrue σ (rF (.cl c)) := by
    intro c hcl
    have hex : ∃ ℓ : A × Bool, Occ φ ℓ (.cl c) ∧ LitTrue σ ℓ := by
      obtain ⟨x, hx⟩ := hσ c hcl
      rcases hx with ⟨hp, hx⟩ | ⟨hn, hx⟩
      · exact ⟨(x, true), ⟨hcl, by simpa using hp⟩, by simpa [LitTrue] using hx⟩
      · exact ⟨(x, false), ⟨hcl, by simpa using hn⟩, by simpa [LitTrue] using hx⟩
    simp only [rF, dif_pos hex]
    exact hex.choose_spec
  -- a triple whose `F`-fact is in the `F`-block of a node
  have hFcover : ∀ τ : Trip A, Emb φ τ → ∃ τ', Emb φ τ' ∧ τ'.1 = τ.1 ∧ τ'.2.1 = rF τ'.1 := by
    rintro ⟨X, ℓ, Z⟩ ⟨hocc, hX⟩
    simp only at hocc hX ⊢
    cases X with
    | var x =>
      refine ⟨(.var x, rF (.var x), .taut x), ⟨rfl, Or.inr rfl⟩, rfl, rfl⟩
    | cl c =>
      have hZ : Z = .cl c := by
        rcases hX with h | h
        · exact h.symm
        · cases h
      subst hZ
      have := hrF_cl c hocc.1
      exact ⟨(.cl c, rF (.cl c), .cl c), ⟨this.1, Or.inl rfl⟩, rfl, rfl⟩
    | taut x =>
      have hZ : Z = .taut x := by
        rcases hX with h | h
        · exact h.symm
        · cases h
      subst hZ
      exact ⟨(.taut x, rF (.taut x), .taut x), ⟨rfl, Or.inl rfl⟩, rfl, rfl⟩
  refine ⟨r, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro f ⟨i, τ, hτ, rfl, -, -⟩
    exact gfact_mem_gFS φ hτ
  · rintro f ⟨i, τ, hτ, rfl, hiF, hiG⟩ g ⟨j, τ', hτ', rfl, hjF, hjG⟩ hb
    have hij := sameBlock_rel hc.sjf hb
    subst hij
    by_cases h1 : F = i
    · subst h1
      have hX := (sameBlock_F_iff hc henc).mp hb
      rw [gfact_F_eq_iff hc henc]
      exact ⟨hX, by rw [hiF rfl, hjF rfl, hX]⟩
    by_cases h2 : G = i
    · subst h2
      obtain ⟨hl, hz⟩ := (sameBlock_G_iff hc henc).mp hb
      have hX : τ.1 = τ'.1 := by rw [hiG rfl, hjG rfl, hl, hz]
      rw [show τ = τ' from Prod.ext hX (Prod.ext hl hz)]
    · exact gfact_other_of_sameBlock hc henc (Ne.symm h1) (Ne.symm h2) hb
  · rintro f ⟨i, τ, hτ, rfl⟩
    by_cases h1 : F = i
    · subst h1
      obtain ⟨τ', hτ', hX, hl⟩ := hFcover τ hτ
      refine ⟨gfact keys q F G enc F τ', ⟨F, τ', hτ', rfl, fun _ => hl, fun h => absurd h hne⟩,
        (sameBlock_F_iff hc henc).mpr hX.symm⟩
    by_cases h2 : G = i
    · subst h2
      let τ' : Trip A := (rG τ.2.1 τ.2.2, τ.2.1, τ.2.2)
      have hτ' : Emb φ τ' := by
        refine ⟨hτ.1, ?_⟩
        simp only [τ', rG]
        split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl
      refine ⟨gfact keys q F G enc G τ', ⟨G, τ', hτ', rfl, fun h => absurd h.symm hne,
        fun _ => rfl⟩, (sameBlock_G_iff hc henc).mpr ⟨rfl, rfl⟩⟩
    · exact ⟨_, ⟨i, τ, hτ, rfl, fun h => absurd h.symm h1, fun h => absurd h.symm h2⟩,
        sameBlock_refl _⟩
  · rintro ⟨μ, hμ⟩
    have hsub : r ⊆ gFS φ keys q F G enc := by
      rintro f ⟨i, τ, hτ, rfl, -, -⟩
      exact gfact_mem_gFS φ hτ
    have hF := hμ q[F] (List.getElem_mem _)
    have hG := hμ q[G] (List.getElem_mem _)
    obtain ⟨i1, τ1, hτ1, he1, hF1, -⟩ := hF
    obtain ⟨i2, τ2, hτ2, he2, -, hG2⟩ := hG
    have hi1 : i1 = F := (rel_inj hc.sjf (congrArg Prod.fst he1)).symm
    have hi2 : i2 = G := (rel_inj hc.sjf (congrArg Prod.fst he2)).symm
    rw [hi1] at he1
    rw [hi2] at he2
    have hF1 := hF1 hi1
    have hG2 := hG2 hi2
    have hm1 : ∀ u ∈ q[F].args, μ u = enc (theta keys q F G τ1 u) := by
      have := congrArg Prod.snd he1
      simp only [gfact] at this
      exact fun u hu => List.map_inj_left.mp this u hu
    have hm2 : ∀ u ∈ q[G].args, μ u = enc (theta keys q F G τ2 u) := by
      have := congrArg Prod.snd he2
      simp only [gfact] at this
      exact fun u hu => List.map_inj_left.mp this u hu
    obtain ⟨hX, hl⟩ := triples_agree φ hc henc hsub hμ hm1 hm2
    -- `rF X = ℓ` and `rG ℓ Z = X`
    obtain ⟨X, ℓ, Z⟩ := τ2
    simp only at hX hl hG2 hF1
    rw [hX, hl] at hF1
    obtain ⟨hocc, -⟩ := hτ2
    simp only at hocc
    by_cases ht : LitTrue σ ℓ
    · simp only [rG, if_pos ht] at hG2
      rw [hG2] at hF1
      obtain ⟨x, s⟩ := ℓ
      have hs : s = decide (¬ σ x) := congrArg Prod.snd hF1
      subst hs
      simp only [LitTrue] at ht
      by_cases hx : σ x <;> simp [hx] at ht
    · simp only [rG, if_neg ht] at hG2
      rw [hG2] at hF1
      cases Z with
      | var _ => exact hocc.elim
      | cl c =>
        have := hrF_cl c hocc.1
        rw [hF1] at ht
        exact ht this.2
      | taut x =>
        apply ht
        rw [hF1]
        simp only [LitTrue, rF]
        by_cases hx : σ x <;> simp [hx]

/-- A repair falsifying `q` gives a satisfying assignment. -/
theorem sat_of_falsifying (hne : φ.NoEmpty) {r : Set (ℕ × List ℕ)}
    (hr : SetRepair keys (gFS φ keys q F G enc) r) (hno : ¬ Embeds q r) : φ.Sat := by
  have hFG := hc.ne
  -- the `F`-fact chosen in the block of a node
  have hFblock : ∀ τ : Trip A, Emb φ τ → ∃ τ', Emb φ τ' ∧ τ'.1 = τ.1 ∧
      gfact keys q F G enc F τ' ∈ r := by
    intro τ hτ
    obtain ⟨g, hg, hb⟩ := hr.cover _ (gfact_mem_gFS φ hτ (i := F))
    obtain ⟨j, τ', hτ', rfl⟩ := hr.sub hg
    have := sameBlock_rel hc.sjf hb
    subst this
    exact ⟨τ', hτ', ((sameBlock_F_iff hc henc).mp hb).symm, hg⟩
  have hGblock : ∀ τ : Trip A, Emb φ τ → ∃ τ', Emb φ τ' ∧ τ'.2.1 = τ.2.1 ∧ τ'.2.2 = τ.2.2 ∧
      gfact keys q F G enc G τ' ∈ r := by
    intro τ hτ
    obtain ⟨g, hg, hb⟩ := hr.cover _ (gfact_mem_gFS φ hτ (i := G))
    obtain ⟨j, τ', hτ', rfl⟩ := hr.sub hg
    have := sameBlock_rel hc.sjf hb
    subst this
    obtain ⟨h1, h2⟩ := (sameBlock_G_iff hc henc).mp hb
    exact ⟨τ', hτ', h1.symm, h2.symm, hg⟩
  -- uniqueness in an `F`-block
  have hFuniq : ∀ τ τ' : Trip A, τ.1 = τ'.1 → gfact keys q F G enc F τ ∈ r →
      gfact keys q F G enc F τ' ∈ r → τ.2.1 = τ'.2.1 := by
    intro τ τ' hX h1 h2
    have := hr.uniq _ h1 _ h2 ((sameBlock_F_iff hc henc).mpr hX)
    exact ((gfact_F_eq_iff hc henc).mp this).2
  let σ : A → Prop := fun x => ¬ ∃ τ : Trip A, τ.1 = .var x ∧ τ.2.1 = (x, true) ∧
    gfact keys q F G enc F τ ∈ r
  refine ⟨σ, fun c hcl => ?_⟩
  obtain ⟨x0, hx0⟩ := hne c hcl
  -- a literal of `c`
  have hτ0 : ∃ ℓ0 : A × Bool, Occ φ ℓ0 (.cl c) := by
    rcases hx0 with h | h
    · exact ⟨(x0, true), hcl, by simpa using h⟩
    · exact ⟨(x0, false), hcl, by simpa using h⟩
  obtain ⟨ℓ0, hℓ0⟩ := hτ0
  -- the literal chosen by the clause node
  obtain ⟨τ1, hτ1, hX1, hr1⟩ := hFblock (.cl c, ℓ0, .cl c) ⟨hℓ0, Or.inl rfl⟩
  obtain ⟨X1, ℓ, Z1⟩ := τ1
  simp only at hX1
  subst hX1
  have hZ1 : Z1 = .cl c := by
    rcases hτ1.2 with h | h
    · exact h.symm
    · cases h
  subst hZ1
  have hocc : Occ φ ℓ (.cl c) := hτ1.1
  -- the node chosen by the `G`-block `(ℓ, c)`
  obtain ⟨τ2, hτ2, hl2, hZ2, hr2⟩ := hGblock (.cl c, ℓ, .cl c) hτ1
  obtain ⟨X2, ℓ2, Z2⟩ := τ2
  simp only at hl2 hZ2
  subst ℓ2 Z2
  have hX2 : X2 = .var ℓ.1 := by
    rcases hτ2.2 with h | h
    · exfalso
      simp only at h
      subst h
      exact hno (embeds_of φ hc henc hr hτ1 hr1 hr2)
    · exact h
  subst hX2
  -- the literal chosen by the variable node
  obtain ⟨x, s⟩ := ℓ
  obtain ⟨τ3, hτ3, hX3, hr3⟩ := hFblock (.var x, (x, true), .taut x) ⟨rfl, Or.inr rfl⟩
  have hl3 : τ3.2.1 ≠ (x, s) := by
    intro h
    apply hno
    refine embeds_of φ hc henc hr hτ2 ?_ hr2
    have : gfact keys q F G enc F (Node.var x, (x, s), Node.cl c) = gfact keys q F G enc F τ3 :=
      (gfact_F_eq_iff hc henc).mpr ⟨hX3.symm, h.symm⟩
    rw [this]; exact hr3
  have hx3 : τ3.2.1.1 = x := by
    obtain ⟨hocc3, h3⟩ := hτ3
    obtain ⟨X3, ℓ3, Z3⟩ := τ3
    simp only at hX3 h3 hocc3 ⊢
    subst hX3
    rcases h3 with h | h
    · subst h; exact hocc3.elim
    · cases h; rfl
  have hσ : σ x ↔ τ3.2.1 ≠ (x, true) := by
    constructor
    · intro h e
      exact h ⟨τ3, hX3, e, hr3⟩
    · rintro h ⟨τ, hτX, hτl, hτr⟩
      apply h
      rw [← hτl]
      exact (hFuniq τ3 τ (hX3.trans hτX.symm) hr3 hτr)
  have e3 : τ3.2.1 = (x, τ3.2.1.2) := Prod.ext hx3 rfl
  refine ⟨x, ?_⟩
  cases s with
  | true => exact Or.inl ⟨by simpa using hocc.2, hσ.mpr hl3⟩
  | false =>
    refine Or.inr ⟨by simpa using hocc.2, fun h => hσ.mp h ?_⟩
    cases hb : τ3.2.1.2
    · rw [hb] at e3; exact absurd e3 hl3
    · rw [hb] at e3; exact e3

end Gadget

end Proof
