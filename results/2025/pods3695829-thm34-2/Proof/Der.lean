import Spec

/-!
# Derivability for Datalog programs over an arbitrary type of constants

`WhyMin.Der prog S f`: the fact `f` is derivable from the set of facts `S` with the
rules of `prog` (total assignments of the variables). We relate it to the proof
trees of `Spec.Gen`:

* a proof tree whose support is contained in `S` yields derivability from `S`;
* derivability from `S` yields a *canonical* proof tree, which is unambiguous and
  non-recursive and whose support is contained in `S` (Lemma 4.2 of the paper).
-/

open Problem Spec.Gen

namespace WhyMin

variable {A : Type}

/-- Instantiation of a constant-free atom by a total assignment. -/
def sub (h : Var → A) (a : Atom Var) : Atom A := ⟨a.pred, a.args.map h⟩

/-- Derivability of a fact from a set of facts. -/
inductive Der (prog : Program) (S : Set (Atom A)) : Atom A → Prop
  | base {f : Atom A} : f ∈ S → Der prog S f
  | rule {σ : Rule} (hσ : σ ∈ prog) (h : Var → A) :
      (∀ b ∈ σ.body, Der prog S (sub h b)) → Der prog S (sub h σ.head)

/-- Derivability in at most `n` rounds. -/
def DerN (prog : Program) (S : Set (Atom A)) : ℕ → Atom A → Prop
  | 0, f => f ∈ S
  | n + 1, f => DerN prog S n f ∨
      ∃ σ ∈ prog, ∃ h : Var → A, f = sub h σ.head ∧ ∀ b ∈ σ.body, DerN prog S n (sub h b)

variable {prog : Program} {S : Set (Atom A)}

theorem derN_mono {n m : ℕ} (hnm : n ≤ m) {f : Atom A} (h : DerN prog S n f) :
    DerN prog S m f := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact Or.inl ih

private theorem exists_bound {α : Type} (l : List α) (P : ℕ → α → Prop)
    (mono : ∀ n m x, n ≤ m → P n x → P m x) (h : ∀ x ∈ l, ∃ n, P n x) :
    ∃ N, ∀ x ∈ l, P N x := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨n, hn⟩ := h a (List.mem_cons_self ..)
    obtain ⟨N, hN⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨max n N, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact mono _ _ _ (le_max_left _ _) hn
    · exact mono _ _ _ (le_max_right _ _) (hN x hx)

theorem der_iff_exists_derN {f : Atom A} : Der prog S f ↔ ∃ n, DerN prog S n f := by
  constructor
  · intro hf
    induction hf with
    | base hf => exact ⟨0, hf⟩
    | @rule σ hσ h _ ih =>
      obtain ⟨N, hN⟩ := exists_bound σ.body (fun n b => DerN prog S n (sub h b))
        (fun n m x hnm hx => derN_mono hnm hx) ih
      exact ⟨N + 1, Or.inr ⟨σ, hσ, h, rfl, hN⟩⟩
  · rintro ⟨n, hn⟩
    induction n generalizing f with
    | zero => exact Der.base hn
    | succ n ih =>
      rcases hn with hn | ⟨σ, hσ, h, rfl, hb⟩
      · exact ih hn
      · exact Der.rule hσ h fun b hb' => ih (hb b hb')

/-! ### Basic properties -/

/-- Monotonicity in the set of facts. -/
theorem Der.mono {S' : Set (Atom A)} (hSS : S ⊆ S') {f : Atom A} (h : Der prog S f) :
    Der prog S' f := by
  induction h with
  | base hf => exact Der.base (hSS hf)
  | rule hσ h _ ih => exact Der.rule hσ h ih

/-- A derived fact over a predicate that is not intensional is in `S`. -/
theorem Der.mem_of_not_idb {f : Atom A} (h : Der prog S f) (hf : f.pred ∉ idb prog) : f ∈ S := by
  cases h with
  | base h => exact h
  | rule hσ h _ => exact absurd ⟨_, hσ, rfl⟩ hf

/-- The constants of a derived fact occur in `S` (for well-formed programs). -/
theorem Der.args_mem (hWF : prog.WellFormed) {f : Atom A} (h : Der prog S f) :
    ∀ c ∈ f.args, c ∈ gdom S := by
  induction h with
  | base hf => exact fun c hc => ⟨_, hf, hc⟩
  | @rule σ hσ h _ ih =>
    intro c hc
    simp only [sub, List.mem_map] at hc
    obtain ⟨x, hx, rfl⟩ := hc
    obtain ⟨b, hb, hxb⟩ := (hWF σ hσ).2.2.2 x hx
    exact ih b hb (h x) (List.mem_map.mpr ⟨x, hxb, rfl⟩)

/-- Derived facts are well-formed facts over `sch(Σ)` with constants in `S`, provided
the facts of `S` are well-formed facts over `sch(Σ)`. -/
theorem Der.mem_gbase (hWF : prog.WellFormed) (hS : ∀ g ∈ S, g.pred ∈ sch prog ∧ g.WellFormed)
    {f : Atom A} (h : Der prog S f) : f ∈ gbase S prog := by
  refine ⟨?_, ?_, h.args_mem hWF⟩
  · cases h with
    | base hf => exact (hS _ hf).1
    | rule hσ h _ => exact ⟨_, hσ, Or.inl rfl⟩
  · cases h with
    | base hf => exact (hS _ hf).2
    | @rule σ hσ h _ =>
      have := (hWF σ hσ).2.1
      simp only [Atom.WellFormed, sub, List.length_map] at this ⊢
      exact this

theorem gdom_mono {S S' : Set (Atom A)} (h : S ⊆ S') : gdom S ⊆ gdom S' :=
  fun _ ⟨f, hf, hc⟩ => ⟨f, h hf, hc⟩

/-- Transport of derivability along a function on constants. -/
theorem Der.rename {B : Type} (g : A → B) {f : Atom A} (h : Der prog S f) :
    Der prog (renameAtom g '' S) (renameAtom g f) := by
  induction h with
  | base hf => exact Der.base ⟨_, hf, rfl⟩
  | @rule σ hσ h _ ih =>
    have e : ∀ a : Atom Var, renameAtom g (sub h a) = sub (g ∘ h) a := fun a => by
      simp [renameAtom, sub, List.map_map]
    rw [e]
    exact Der.rule hσ (g ∘ h) fun b hb => (e b) ▸ ih b hb

/-! ### Rank and canonical choices -/

open Classical in
/-- The least round in which a fact is derived (`0` if it is not derivable). -/
noncomputable def rk (prog : Program) (S : Set (Atom A)) (f : Atom A) : ℕ :=
  if h : ∃ n, DerN prog S n f then Nat.find h else 0

/-- A rule application deriving `f` from facts of smaller rank. -/
def StepP (prog : Program) (S : Set (Atom A)) (f : Atom A) (p : Rule × (Var → A)) : Prop :=
  p.1 ∈ prog ∧ f = sub p.2 p.1.head ∧
    ∀ b ∈ p.1.body, Der prog S (sub p.2 b) ∧ rk prog S (sub p.2 b) < rk prog S f

open Classical in
/-- The canonical rule application chosen for `f`, if `f` has positive rank. -/
noncomputable def ch (prog : Program) (S : Set (Atom A)) (f : Atom A) :
    Option (Rule × (Var → A)) :=
  if hx : ∃ p : Rule × (Var → A), 0 < rk prog S f ∧ StepP prog S f p then some hx.choose
  else none

theorem ch_spec {f : Atom A} {p : Rule × (Var → A)} (h : ch prog S f = some p) :
    0 < rk prog S f ∧ StepP prog S f p := by
  unfold ch at h
  split at h
  · next hx =>
    cases h
    exact hx.choose_spec
  · cases h

open Classical in
theorem rk_spec {f : Atom A} (hf : Der prog S f) : DerN prog S (rk prog S f) f ∧
    ∀ m < rk prog S f, ¬ DerN prog S m f := by
  have hx := der_iff_exists_derN.mp hf
  unfold rk
  rw [dif_pos hx]
  exact ⟨Nat.find_spec hx, fun m hm => Nat.find_min hx hm⟩

open Classical in
theorem rk_le {f : Atom A} {n : ℕ} (hf : DerN prog S n f) : rk prog S f ≤ n := by
  have hx : ∃ n, DerN prog S n f := ⟨n, hf⟩
  unfold rk
  rw [dif_pos hx]
  exact Nat.find_min' hx hf

theorem mem_of_rk_eq_zero {f : Atom A} (hf : Der prog S f) (h0 : rk prog S f = 0) : f ∈ S := by
  have := (rk_spec hf).1
  rw [h0] at this
  exact this

open Classical in
theorem ch_isSome {f : Atom A} (hf : Der prog S f) (hpos : 0 < rk prog S f) :
    ∃ p, ch prog S f = some p := by
  obtain ⟨hd, hmin⟩ := rk_spec hf
  obtain ⟨n, hn⟩ : ∃ n, rk prog S f = n + 1 := ⟨rk prog S f - 1, by omega⟩
  rw [hn] at hd
  rcases hd with hd | ⟨σ, hσ, h, hfeq, hb⟩
  · exact absurd hd (hmin n (by omega))
  · have hx : ∃ p : Rule × (Var → A), 0 < rk prog S f ∧ StepP prog S f p := by
      refine ⟨(σ, h), hpos, hσ, hfeq, fun b hb' => ?_⟩
      refine ⟨der_iff_exists_derN.mpr ⟨n, hb b hb'⟩, ?_⟩
      have := rk_le (hb b hb')
      dsimp only
      omega
    exact ⟨_, by unfold ch; rw [dif_pos hx]⟩

/-! ### Paths in the canonical unfolding -/

section Paths

variable (prog S)

/-- The bound on the lengths of rule bodies. -/
def M : ℕ := prog.sup fun σ => σ.body.length

/-- The number of children of a node labeled `f`. -/
noncomputable def nch (f : Atom A) : ℕ :=
  match ch prog S f with
  | some p => p.1.body.length
  | none => 0

/-- The label of the `i`-th child of a node labeled `f`. -/
noncomputable def child (f : Atom A) (i : ℕ) : Atom A :=
  match ch prog S f with
  | some p =>
    match p.1.body[i]? with
    | some b => sub p.2 b
    | none => f
  | none => f

/-- The label at the end of a path (paths are listed from the node up to the root). -/
noncomputable def labF (f : Atom A) : List (Fin (M prog)) → Atom A
  | [] => f
  | i :: p => child prog S (labF f p) i

/-- Validity of a path. -/
def validF (f : Atom A) : List (Fin (M prog)) → Prop
  | [] => True
  | i :: p => validF f p ∧ (i : ℕ) < nch prog S (labF prog S f p)

end Paths

theorem nch_le (f : Atom A) : nch prog S f ≤ M prog := by
  unfold nch
  split
  · next p hp =>
    exact Finset.le_sup (f := fun σ : Rule => σ.body.length) (ch_spec hp).2.1
  · exact Nat.zero_le _

theorem labF_append (f : Atom A) (q p : List (Fin (M prog))) :
    labF prog S f (q ++ p) = labF prog S (labF prog S f p) q := by
  induction q with
  | nil => rfl
  | cons i q ih => simp only [List.cons_append, labF, ih]

theorem validF_append (f : Atom A) (q p : List (Fin (M prog))) :
    validF prog S f (q ++ p) ↔ validF prog S f p ∧ validF prog S (labF prog S f p) q := by
  induction q with
  | nil => simp [validF, labF]
  | cons i q ih =>
    simp only [List.cons_append, validF, ih, labF_append, and_assoc]

/-- Children of a node: the chosen rule application. -/
theorem child_spec {f : Atom A} {i : ℕ} (hi : i < nch prog S f) :
    ∃ p, ch prog S f = some p ∧ ∃ hi' : i < p.1.body.length,
      child prog S f i = sub p.2 (p.1.body[i]'hi') := by
  unfold nch at hi
  unfold child
  split at hi
  · next p hp =>
    refine ⟨p, hp, hi, ?_⟩
    simp only [hp, List.getElem?_eq_getElem hi]
  · exact absurd hi (Nat.not_lt_zero _)

theorem rk_child_lt {f : Atom A} {i : ℕ} (hi : i < nch prog S f) :
    rk prog S (child prog S f i) < rk prog S f ∧
      (Der prog S f → Der prog S (child prog S f i)) := by
  obtain ⟨p, hp, hi', he⟩ := child_spec hi
  have := ((ch_spec hp).2.2.2 _ (List.getElem_mem hi'))
  rw [he]
  exact ⟨this.2, fun _ => this.1⟩

theorem validF_der {f : Atom A} (hf : Der prog S f) {p : List (Fin (M prog))}
    (hp : validF prog S f p) : Der prog S (labF prog S f p) := by
  induction p with
  | nil => exact hf
  | cons i p ih => exact (rk_child_lt hp.2).2 (ih hp.1)

theorem validF_length (f : Atom A) {p : List (Fin (M prog))} (hp : validF prog S f p) :
    rk prog S (labF prog S f p) + p.length ≤ rk prog S f := by
  induction p with
  | nil => simp [labF]
  | cons i p ih =>
    have h1 := ih hp.1
    have h2 := (rk_child_lt hp.2).1
    simp only [labF, List.length_cons]
    omega

/-! ### The canonical tree -/

section Canon

variable (prog S)

/-- The nodes of the canonical unfolding of `f`: the valid paths. -/
abbrev Node (f : Atom A) : Type := {p : List (Fin (M prog)) // validF prog S f p}

instance (f : Atom A) : Finite (Node prog S f) := by
  have : {p : List (Fin (M prog)) | validF prog S f p}.Finite :=
    (List.finite_length_le (Fin (M prog)) (rk prog S f)).subset fun p hp => by
      have := validF_length f hp
      simp only [Set.mem_ofPred_eq]
      omega
  exact this.to_subtype

theorem validF_tail {f : Atom A} {p : List (Fin (M prog))} (hp : validF prog S f p) :
    validF prog S f p.tail := by
  cases p with
  | nil => trivial
  | cons i p => exact hp.1

/-- The numbering of the nodes. -/
noncomputable def eqv (f : Atom A) : Node prog S f ≃ Fin (Nat.card (Node prog S f)) :=
  Finite.equivFin _

/-- The canonical tree of `f`. -/
noncomputable abbrev canon (f : Atom A) : GTree A where
  size := Nat.card (Node prog S f)
  root := eqv prog S f ⟨[], trivial⟩
  parent i :=
    let x := (eqv prog S f).symm i
    if x.1 = [] then none
    else some (eqv prog S f ⟨x.1.tail, validF_tail prog S x.2⟩)
  label i := labF prog S f ((eqv prog S f).symm i).1

end Canon

section CanonProps

variable {f : Atom A}


theorem canon_edge (a b : Node prog S f) :
    (canon prog S f).Edge (eqv prog S f a) (eqv prog S f b) ↔ ∃ j, b.1 = j :: a.1 := by
  simp only [GTree.Edge, canon, Equiv.symm_apply_apply]
  split
  · next h => simp [h]
  · next h =>
    simp only [Option.some.injEq, EmbeddingLike.apply_eq_iff_eq]
    constructor
    · intro hab
      obtain ⟨j, t, ht⟩ := List.exists_cons_of_ne_nil h
      refine ⟨j, ?_⟩
      rw [← hab]
      simp [ht]
    · rintro ⟨j, hj⟩
      apply Subtype.ext
      simp [hj]

theorem canon_edge' (v w : Fin (canon prog S f).size) :
    (canon prog S f).Edge v w ↔ ∃ j, ((eqv prog S f).symm w).1 = j :: ((eqv prog S f).symm v).1 := by
  have := canon_edge (prog := prog) (S := S) (f := f) ((eqv prog S f).symm v) ((eqv prog S f).symm w)
  simpa using this

theorem canon_label (v : Fin (canon prog S f).size) :
    (canon prog S f).label v = labF prog S f ((eqv prog S f).symm v).1 := rfl

theorem canon_isTree : (canon prog S f).IsTree := by
  refine ⟨?_, ?_, ?_⟩
  · simp [canon]
  · intro v hv
    simp only [canon] at hv
    split at hv
    · next h =>
      change v = eqv prog S f ⟨[], trivial⟩
      rw [← Equiv.apply_symm_apply (eqv prog S f) v]
      congr 1
      exact Subtype.ext h
    · cases hv
  · refine ⟨fun v => ((eqv prog S f).symm v).1.length, fun v p hp => ?_⟩
    have hp' : (canon prog S f).Edge p v := hp
    obtain ⟨j, hj⟩ := (canon_edge' p v).mp hp'
    simp [hj]

/-- Reachability in the canonical tree is the suffix order on paths. -/
theorem canon_reach (a b : Node prog S f) :
    Relation.ReflTransGen (canon prog S f).Edge (eqv prog S f a) (eqv prog S f b) ↔ a.1 <:+ b.1 := by
  constructor
  · intro h
    generalize ha : eqv prog S f a = x at h
    generalize hb : eqv prog S f b = y at h
    induction h generalizing b with
    | refl =>
      have : a = b := (eqv prog S f).injective (ha.trans hb.symm)
      rw [this]
    | @tail c d _ hcd ih =>
      have h1 := ih ((eqv prog S f).symm c) (by simp)
      obtain ⟨j, hj⟩ := (canon_edge' c d).mp hcd
      rw [← hb, Equiv.symm_apply_apply] at hj
      rw [hj]
      exact h1.trans (List.suffix_cons j _)
  · rintro ⟨t, ht⟩
    induction t generalizing b with
    | nil =>
      have : a = b := Subtype.ext (by simpa using ht)
      rw [this]
    | cons j t ih =>
      have hv : validF prog S f (t ++ a.1) := by
        have := b.2
        rw [← ht] at this
        exact this.1
      have h1 := ih ⟨t ++ a.1, hv⟩ rfl
      refine h1.tail ?_
      exact (canon_edge _ _).mpr ⟨j, by simp [← ht]⟩

theorem canon_rk_lt {v w : Fin (canon prog S f).size} (h : (canon prog S f).Edge v w) :
    rk prog S ((canon prog S f).label w) < rk prog S ((canon prog S f).label v) := by
  obtain ⟨j, hj⟩ := (canon_edge' v w).mp h
  have hvalid := ((eqv prog S f).symm w).2
  rw [canon_label, canon_label, hj]
  rw [hj] at hvalid
  exact (rk_child_lt hvalid.2).1

theorem canon_nonRecursive : (canon prog S f).NonRecursive := by
  intro v u h heq
  have key : ∀ {x y}, Relation.TransGen (canon prog S f).Edge x y →
      rk prog S ((canon prog S f).label y) < rk prog S ((canon prog S f).label x) := by
    intro x y hxy
    induction hxy with
    | single h => exact canon_rk_lt h
    | tail _ h ih => exact lt_trans (canon_rk_lt h) ih
  have := key h
  rw [heq] at this
  exact lt_irrefl _ this

private theorem take_eq {α : Type} {r p x : List α} (h : r ++ p = x) :
    x.take (x.length - p.length) = r := by
  subst h
  rw [List.length_append, Nat.add_sub_cancel]
  exact List.take_left' rfl

/-- Moving a subtree to another root with the same label. -/
private def moveNode {p p' : List (Fin (M prog))} (hp' : validF prog S f p')
    (hl : labF prog S f p = labF prog S f p') (x : Node prog S f) (hx : p <:+ x.1) :
    Node prog S f :=
  ⟨x.1.take (x.1.length - p.length) ++ p', by
    obtain ⟨r, hr⟩ := hx
    rw [take_eq hr, validF_append, ← hl]
    have := x.2
    rw [← hr, validF_append] at this
    exact ⟨hp', this.2⟩⟩

theorem canon_unambiguous : (canon prog S f).Unambiguous := by
  intro v u hvu
  obtain ⟨a, rfl⟩ := (eqv prog S f).surjective v
  obtain ⟨b, rfl⟩ := (eqv prog S f).surjective u
  rw [canon_label, canon_label] at hvu
  simp only [Equiv.symm_apply_apply] at hvu
  have hsub : ∀ (c : Node prog S f) (w : Fin (canon prog S f).size),
      (canon prog S f).InSubtree (eqv prog S f c) w ↔ c.1 <:+ ((eqv prog S f).symm w).1 := by
    intro c w
    have := canon_reach (prog := prog) (S := S) (f := f) c ((eqv prog S f).symm w)
    simp only [Equiv.apply_symm_apply] at this
    exact this
  -- the forward and backward maps
  let F : ∀ (c d : Node prog S f), labF prog S f c.1 = labF prog S f d.1 →
      {w // (canon prog S f).InSubtree (eqv prog S f c) w} → {w // (canon prog S f).InSubtree (eqv prog S f d) w} :=
    fun c d hcd w => ⟨eqv prog S f (moveNode d.2 hcd ((eqv prog S f).symm w.1) ((hsub c w.1).mp w.2)), by
      rw [hsub, Equiv.symm_apply_apply]
      exact List.suffix_append _ _⟩
  have hF : ∀ c d hcd w, ∃ r, ((eqv prog S f).symm w.1).1 = r ++ c.1 ∧
      ((eqv prog S f).symm (F c d hcd w).1).1 = r ++ d.1 := by
    intro c d hcd w
    obtain ⟨r, hr⟩ := (hsub c w.1).mp w.2
    refine ⟨r, hr.symm, ?_⟩
    simp only [F, moveNode, Equiv.symm_apply_apply]
    rw [take_eq hr]
  have hinv : ∀ c d hcd hdc w, F d c hdc (F c d hcd w) = w := by
    intro c d hcd hdc w
    obtain ⟨r, h1, h2⟩ := hF c d hcd w
    obtain ⟨r', h1', h2'⟩ := hF d c hdc (F c d hcd w)
    rw [h2] at h1'
    have hr : r = r' := List.append_cancel_right h1'
    apply Subtype.ext
    rw [← Equiv.apply_symm_apply (eqv prog S f) (F d c hdc (F c d hcd w)).1,
      ← Equiv.apply_symm_apply (eqv prog S f) w.1]
    congr 1
    apply Subtype.ext
    rw [h2', h1, hr]
  refine ⟨⟨F a b hvu, F b a hvu.symm, hinv a b hvu hvu.symm, hinv b a hvu.symm hvu⟩, ?_, ?_⟩
  · intro w
    obtain ⟨r, h1, h2⟩ := hF a b hvu w
    show labF prog S f ((eqv prog S f).symm (F a b hvu w).1).1 =
      labF prog S f ((eqv prog S f).symm w.1).1
    rw [h1, h2, labF_append, labF_append, hvu]
  · intro w w'
    obtain ⟨r, h1, h2⟩ := hF a b hvu w
    obtain ⟨r', h1', h2'⟩ := hF a b hvu w'
    change _ ↔ (canon prog S f).Edge (F a b hvu w).1 (F a b hvu w').1
    rw [canon_edge', canon_edge', h1, h2, h1', h2']
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨j, ?_⟩
      have : r' = j :: r := List.append_cancel_right (by simpa using hj)
      simp [this]
    · rintro ⟨j, hj⟩
      refine ⟨j, ?_⟩
      have : r' = j :: r := List.append_cancel_right (by simpa using hj)
      simp [this]

theorem renameAtom_sub (h : Var → A) (a : Atom Var) :
    renameAtom some (sub h a) = substP (some ∘ h) a := by
  simp [renameAtom, sub, substP, List.map_map]

/-- The canonical tree of a derivable fact is a proof tree. -/
theorem canon_isProofTree (hWF : prog.WellFormed) {D : Set (Atom A)} (hSD : S ⊆ D)
    (hS : ∀ g ∈ S, g.pred ∈ sch prog ∧ g.WellFormed) (hf : Der prog S f) :
    (canon prog S f).IsProofTree prog D f := by
  refine ⟨canon_isTree, fun v => ?_, by simp [canon, labF], fun v hv => ?_, fun v hv => ?_⟩
  · have hd := validF_der hf ((eqv prog S f).symm v).2
    obtain ⟨h1, h2, h3⟩ := hd.mem_gbase hWF hS
    exact ⟨h1, h2, fun c hc => gdom_mono hSD (h3 c hc)⟩
  · -- leaves are labeled by facts of `S`
    have hd := validF_der hf ((eqv prog S f).symm v).2
    rw [canon_label]
    refine hSD (mem_of_rk_eq_zero hd ?_)
    by_contra hne
    obtain ⟨p, hp⟩ := ch_isSome hd (Nat.pos_of_ne_zero hne)
    have hσ := (ch_spec hp).2.1
    have hne' := (hWF p.1 hσ).1
    have hlen : 0 < nch prog S (labF prog S f ((eqv prog S f).symm v).1) := by
      unfold nch
      rw [hp]
      exact List.length_pos_iff.mpr hne'
    have hM : 0 < M prog := lt_of_lt_of_le hlen (nch_le _)
    exact hv (eqv prog S f ⟨⟨0, hM⟩ :: ((eqv prog S f).symm v).1, ((eqv prog S f).symm v).2, hlen⟩)
      ((canon_edge' _ _).mpr ⟨⟨0, hM⟩, by simp⟩)
  · obtain ⟨u, hu⟩ := hv
    obtain ⟨j, hj⟩ := (canon_edge' v u).mp hu
    have hvalid := ((eqv prog S f).symm u).2
    rw [hj] at hvalid
    obtain ⟨p, hp, -, -⟩ := child_spec hvalid.2
    obtain ⟨-, hσ, hhead, -⟩ := (ch_spec hp)
    have hnch : nch prog S (labF prog S f ((eqv prog S f).symm v).1) = p.1.body.length := by
      unfold nch; rw [hp]
    have hlt : ∀ i : Fin p.1.body.length, (i : ℕ) < M prog := fun i =>
      lt_of_lt_of_le (by rw [hnch]; exact i.2) (nch_le _)
    let e : Fin p.1.body.length → {w // (canon prog S f).Edge v w} := fun i =>
      ⟨eqv prog S f ⟨⟨i, hlt i⟩ :: ((eqv prog S f).symm v).1, ((eqv prog S f).symm v).2, by rw [hnch]; exact i.2⟩,
        (canon_edge' _ _).mpr ⟨⟨i, hlt i⟩, by simp⟩⟩
    have he : Function.Bijective e := by
      constructor
      · intro i i' hii
        have := congrArg (fun w => ((eqv prog S f).symm w.1).1) hii
        simp only [e, Equiv.symm_apply_apply, List.cons.injEq, Fin.mk.injEq] at this
        exact Fin.ext this.1
      · rintro ⟨w, hw⟩
        obtain ⟨j, hj⟩ := (canon_edge' v w).mp hw
        have hval := ((eqv prog S f).symm w).2
        rw [hj] at hval
        have hjl : (j : ℕ) < p.1.body.length := hnch ▸ hval.2
        refine ⟨⟨j, hjl⟩, Subtype.ext ?_⟩
        simp only [e]
        rw [← Equiv.apply_symm_apply (eqv prog S f) w]
        congr 1
        exact Subtype.ext hj.symm
    refine ⟨p.1, hσ, some ∘ p.2, Equiv.ofBijective e he, ?_, fun i => ?_⟩
    · rw [canon_label, hhead, renameAtom_sub]
    · change renameAtom some ((canon prog S f).label (e i).1) = _
      simp only [e, canon_label, Equiv.symm_apply_apply, labF]
      obtain ⟨p', hp', hi', hc⟩ := child_spec (prog := prog) (S := S)
        (f := labF prog S f ((eqv prog S f).symm v).1) (i := i) (by rw [hnch]; exact i.2)
      rw [hp] at hp'
      cases hp'
      rw [hc, renameAtom_sub]
      rfl

theorem canon_support_subset (hWF : prog.WellFormed) (hf : Der prog S f) :
    (canon prog S f).support ⊆ S := by
  rintro g ⟨v, hv, rfl⟩
  have hd := validF_der hf ((eqv prog S f).symm v).2
  rw [canon_label]
  refine mem_of_rk_eq_zero hd ?_
  by_contra hne
  obtain ⟨p, hp⟩ := ch_isSome hd (Nat.pos_of_ne_zero hne)
  have hσ := (ch_spec hp).2.1
  have hne' := (hWF p.1 hσ).1
  have hlen : 0 < nch prog S (labF prog S f ((eqv prog S f).symm v).1) := by
    unfold nch
    rw [hp]
    exact List.length_pos_iff.mpr hne'
  have hM : 0 < M prog := lt_of_lt_of_le hlen (nch_le _)
  exact hv (eqv prog S f ⟨⟨0, hM⟩ :: ((eqv prog S f).symm v).1, ((eqv prog S f).symm v).2, hlen⟩)
    ((canon_edge' _ _).mpr ⟨⟨0, hM⟩, by simp⟩)

theorem canon_mem (pt : Case) : Mem pt (canon prog S f) := by
  cases pt with
  | ALL => trivial
  | NR => exact canon_nonRecursive
  | UN => exact canon_unambiguous

end CanonProps

/-! ### From proof trees to derivability -/

theorem sub_getD [Nonempty A] {h : Var → Option A} {a : Atom Var} {L : Atom A}
    (hL : renameAtom some L = substP h a) :
    L = sub (fun x => (h x).getD (Classical.arbitrary A)) a := by
  obtain ⟨P, l⟩ := L
  simp only [renameAtom, substP, Atom.mk.injEq] at hL
  obtain ⟨rfl, hl⟩ := hL
  simp only [sub, Atom.mk.injEq, true_and]
  have := congrArg (List.map fun o => o.getD (Classical.arbitrary A)) hl
  simp only [List.map_map] at this
  simpa [Function.comp_def] using this

theorem der_of_tree [Nonempty A] {T : GTree A} {D : Set (Atom A)} {α : Atom A}
    (hT : T.IsProofTree prog D α) (hS : T.support ⊆ S) : Der prog S α := by
  obtain ⟨⟨-, -, rank, hrank⟩, -, hroot, -, h3⟩ := hT
  let N : ℕ := ∑ v, rank v
  have hle : ∀ v, rank v ≤ N := fun v =>
    Finset.single_le_sum (f := rank) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have key : ∀ n, ∀ v, N - rank v = n → Der prog S (T.label v) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hv
      by_cases hleaf : T.IsLeaf v
      · exact Der.base (hS ⟨v, hleaf, rfl⟩)
      · have hex : ∃ u, T.Edge v u := by
          by_contra hne
          exact hleaf fun u hu => hne ⟨u, hu⟩
        obtain ⟨σ, hσ, h, e, hhead, hbody⟩ := h3 v hex
        rw [sub_getD hhead]
        refine Der.rule hσ _ fun b hb => ?_
        obtain ⟨i, rfl⟩ := List.get_of_mem hb
        rw [← sub_getD (hbody i)]
        have hr := hrank (e i).1 v (e i).2
        have := hle (e i).1
        exact ih (N - rank (e i).1) (by omega) (e i).1 rfl
  rw [← hroot]
  exact key _ T.root rfl

/-! ### Whyminimal-provenance through derivability -/

theorem edb_sub_sch (prog : Program) : edb prog ⊆ sch prog := fun _ h => h.1

/-- Proposition 4.1 and Lemma 4.3 of the paper, for an arbitrary type of constants. -/
theorem inWhyMin_iff [Nonempty A] (pt : Case) (hWF : prog.WellFormed) (R : Pred)
    {D D' : Set (Atom A)} (t : List A) (hD : GDatabaseOver D (edb prog)) (hsub : D' ⊆ D) :
    InWhyMin pt prog R D t D' ↔
      Der prog D' ⟨R, t⟩ ∧ ∀ β ∈ D', ¬ Der prog (D' \ {β}) ⟨R, t⟩ := by
  have hS : ∀ S ⊆ D, ∀ g ∈ S, g.pred ∈ sch prog ∧ g.WellFormed := fun S hSD g hg =>
    ⟨edb_sub_sch prog (hD g (hSD hg)).1, (hD g (hSD hg)).2⟩
  constructor
  · rintro ⟨T, hT, -, hmin, hsupp⟩
    refine ⟨der_of_tree hT hsupp.subset, fun β hβ hder => hmin ?_⟩
    have hSD : D' \ {β} ⊆ D := fun x hx => hsub hx.1
    refine ⟨canon prog (D' \ {β}) ⟨R, t⟩, canon_isProofTree hWF hSD (hS _ hSD) hder,
      canon_mem pt, ?_⟩
    rw [hsupp]
    refine (Set.ssubset_iff_of_subset ?_).mpr ⟨β, hβ, fun hb => ?_⟩
    · exact (canon_support_subset hWF hder).trans Set.diff_subset
    · exact (canon_support_subset hWF hder hb).2 rfl
  · rintro ⟨hder, hmin⟩
    have hsupp_sub := canon_support_subset hWF hder
    have hsupp : (canon prog D' ⟨R, t⟩).support = D' := by
      refine hsupp_sub.antisymm fun β hβ => ?_
      by_contra hn
      refine hmin β hβ ?_
      refine der_of_tree (canon_isProofTree hWF hsub (hS _ hsub) hder) fun x hx => ⟨hsupp_sub hx, ?_⟩
      rintro rfl
      exact hn hx
    refine ⟨canon prog D' ⟨R, t⟩, canon_isProofTree hWF hsub (hS _ hsub) hder, canon_mem pt,
      ?_, hsupp⟩
    rintro ⟨T', hT', -, hss⟩
    rw [hsupp] at hss
    obtain ⟨β, hβ, hn⟩ := Set.exists_of_ssubset hss
    exact hmin β hβ (der_of_tree hT' fun x hx => ⟨hss.subset hx, by rintro rfl; exact hn hx⟩)

/-- The yes-question through derivability. -/
theorem isYes_iff [Nonempty A] (pt : Case) (hWF : prog.WellFormed) (R : Pred)
    {D D' : Set (Atom A)} (t : List A) :
    IsYes pt prog R D t D' ↔
      GDatabaseOver D (edb prog) ∧ t.length = R.arity ∧ D' ⊆ D ∧
        Der prog D' ⟨R, t⟩ ∧ ∀ β ∈ D', ¬ Der prog (D' \ {β}) ⟨R, t⟩ := by
  constructor
  · rintro ⟨hD, hl, -, hsub, hw⟩
    exact ⟨hD, hl, hsub, (inWhyMin_iff pt hWF R t hD hsub).mp hw⟩
  · rintro ⟨hD, hl, hsub, hw⟩
    refine ⟨hD, hl, fun c hc => ?_, hsub, (inWhyMin_iff pt hWF R t hD hsub).mpr hw⟩
    exact gdom_mono hsub (hw.1.args_mem hWF c hc)

end WhyMin
