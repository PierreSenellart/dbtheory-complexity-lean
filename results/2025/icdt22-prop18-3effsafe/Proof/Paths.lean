import Spec

/-!
# Paths in trees, and the preorder layout

A node of a tree is reached by a path (the list of child indices); its position
in the preorder layout is `ppos`, and the order of positions is the
lexicographic order of paths (a proper prefix coming first).
-/

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

namespace Proof

/-- The default tree. -/
def dflt : RTree := .node .root 0 []

/-- A valid path of a tree. -/
def Valid : RTree → List ℕ → Prop
  | _, [] => True
  | .node _ _ cs, k :: p => k < cs.length ∧ Valid (cs.getD k dflt) p

/-- The subtree at a path. -/
def sub : RTree → List ℕ → RTree
  | t, [] => t
  | .node _ _ cs, k :: p => sub (cs.getD k dflt) p

/-- The preorder position of the node at a path. -/
def ppos : RTree → List ℕ → ℕ
  | _, [] => 0
  | .node _ _ cs, k :: p => 1 + offs cs k + ppos (cs.getD k dflt) p

/-- The lexicographic order of paths, a proper prefix coming first. -/
def lexLt : List ℕ → List ℕ → Prop
  | [], [] => False
  | [], _ :: _ => True
  | _ :: _, [] => False
  | a :: p, b :: q => a < b ∨ (a = b ∧ lexLt p q)

@[simp] theorem lexLt_nil_nil : lexLt [] [] ↔ False := Iff.rfl
@[simp] theorem lexLt_nil_cons (b : ℕ) (q : List ℕ) : lexLt [] (b :: q) ↔ True := Iff.rfl
@[simp] theorem lexLt_cons_nil (a : ℕ) (p : List ℕ) : lexLt (a :: p) [] ↔ False := Iff.rfl
@[simp] theorem lexLt_cons_cons (a b : ℕ) (p q : List ℕ) :
    lexLt (a :: p) (b :: q) ↔ a < b ∨ (a = b ∧ lexLt p q) := Iff.rfl

theorem lexLt_irrefl : ∀ p : List ℕ, ¬lexLt p p
  | [] => id
  | a :: p => by simp only [lexLt_cons_cons, lt_irrefl, false_or, true_and]; exact lexLt_irrefl p

theorem lexLt_asymm : ∀ p q : List ℕ, lexLt p q → ¬lexLt q p
  | [], [] => by simp
  | [], _ :: _ => by simp
  | _ :: _, [] => by simp
  | a :: p, b :: q => by
    simp only [lexLt_cons_cons]
    rintro (h | ⟨rfl, h⟩) (h' | ⟨e, h'⟩)
    · omega
    · omega
    · omega
    · exact lexLt_asymm p q h h'

theorem lexLt_total : ∀ p q : List ℕ, p ≠ q → lexLt p q ∨ lexLt q p
  | [], [] => by simp
  | [], _ :: _ => by simp
  | _ :: _, [] => by simp
  | a :: p, b :: q => by
    intro hne
    simp only [lexLt_cons_cons]
    rcases Nat.lt_trichotomy a b with h | rfl | h
    · exact Or.inl (Or.inl h)
    · have : p ≠ q := fun e => hne (by rw [e])
      rcases lexLt_total p q this with h | h
      · exact Or.inl (Or.inr ⟨rfl, h⟩)
      · exact Or.inr (Or.inr ⟨rfl, h⟩)
    · exact Or.inr (Or.inl h)

theorem lexLt_append_left (r : List ℕ) : ∀ p q : List ℕ, lexLt (r ++ p) (r ++ q) ↔ lexLt p q := by
  induction r with
  | nil => simp
  | cons a r ih => intro p q; simp [ih]

theorem lexLt_trans : ∀ p q r : List ℕ, lexLt p q → lexLt q r → lexLt p r
  | [], _ :: _, _ :: _ => by simp
  | [], [], _ => by simp
  | _, _ :: _, [] => by simp
  | _ :: _, [], _ => by simp
  | a :: p, b :: q, c :: r => by
    simp only [lexLt_cons_cons]
    rintro (h | ⟨rfl, h⟩) (h' | ⟨rfl, h'⟩)
    · exact Or.inl (by omega)
    · exact Or.inl h
    · exact Or.inl h'
    · exact Or.inr ⟨rfl, lexLt_trans p q r h h'⟩

theorem valid_cons {l : Lbl} {v : ℕ} {cs : List RTree} {k : ℕ} {p : List ℕ} :
    Valid (.node l v cs) (k :: p) ↔ k < cs.length ∧ Valid (cs.getD k dflt) p := Iff.rfl

/-- Nodes are subtrees in the layout. -/
theorem at_path : ∀ (p : List ℕ) (t : RTree) (o : ℕ) (q : Option ℕ), Valid t p →
    At t o q (sub t p) (o + ppos t p) (if p = [] then q else some (o + ppos t p.dropLast))
  | [], t, o, q, _ => by simpa [sub, ppos] using At.self t o q
  | k :: p, .node l v cs, o, q, ⟨hk, hv⟩ => by
    have ih := at_path p (cs.getD k dflt) (o + 1 + offs cs k) (some o) hv
    rw [List.getD_eq_getElem _ _ hk] at ih
    have := At.child (l := l) (v := v) (p := q) k hk ih
    have e1 : sub (.node l v cs) (k :: p) = sub cs[k] p := by
      simp only [sub, List.getD_eq_getElem _ _ hk]
    have e2 : o + ppos (.node l v cs) (k :: p) = o + 1 + offs cs k + ppos cs[k] p := by
      simp only [ppos, List.getD_eq_getElem _ _ hk]; omega
    have e3 : (if k :: p = [] then q else some (o + ppos (.node l v cs) (k :: p).dropLast)) =
        (if p = [] then some o else some (o + 1 + offs cs k + ppos cs[k] p.dropLast)) := by
      cases p with
      | nil => simp [ppos]
      | cons k' p' =>
        simp only [reduceCtorEq, ite_false, List.dropLast_cons_cons, ppos,
          List.getD_eq_getElem _ _ hk]
        congr 1; omega
    rw [e1, e2, e3]
    exact this

theorem pos_lt_size : ∀ (p : List ℕ) (t : RTree), Valid t p → ppos t p < t.size
  | [], t, _ => by simp [ppos, t.size_pos]
  | k :: p, .node l v cs, ⟨hk, hv⟩ => by
    have ih := pos_lt_size p _ hv
    rw [List.getD_eq_getElem _ _ hk] at ih
    have e1 := offs_succ cs k hk
    have e2 := offs_le_sum cs (k + 1)
    simp only [ppos, List.getD_eq_getElem _ _ hk, RTree.size]
    omega

theorem pos_lt_of_lexLt : ∀ (p q : List ℕ) (t : RTree), Valid t p → Valid t q → lexLt p q →
    ppos t p < ppos t q
  | [], [], _, _, _, h => h.elim
  | [], k :: q, .node l v cs, _, _, _ => by simp only [ppos]; omega
  | _ :: _, [], _, _, _, h => h.elim
  | a :: p, b :: q, .node l v cs, ⟨ha, hp⟩, ⟨hb, hq⟩, h => by
    simp only [lexLt_cons_cons] at h
    rcases h with h | ⟨rfl, h⟩
    · have h1 := pos_lt_size p _ hp
      rw [List.getD_eq_getElem _ _ ha] at h1
      have e1 := offs_succ cs a ha
      have e2 := offs_mono cs (show a + 1 ≤ b by omega)
      simp only [ppos]
      rw [List.getD_eq_getElem _ _ ha]
      omega
    · have := pos_lt_of_lexLt p q _ hp hq h
      simp only [ppos]
      omega

theorem pos_lt_iff {t : RTree} {p q : List ℕ} (hp : Valid t p) (hq : Valid t q) :
    ppos t p < ppos t q ↔ lexLt p q := by
  constructor
  · intro h
    by_contra hn
    by_cases e : p = q
    · subst e; omega
    · rcases lexLt_total p q e with h' | h'
      · exact hn h'
      · have := pos_lt_of_lexLt q p t hq hp h'; omega
  · exact pos_lt_of_lexLt p q t hp hq

theorem pos_inj {t : RTree} {p q : List ℕ} (hp : Valid t p) (hq : Valid t q)
    (h : ppos t p = ppos t q) : p = q := by
  by_contra e
  rcases lexLt_total p q e with h' | h'
  · have := pos_lt_of_lexLt p q t hp hq h'; omega
  · have := pos_lt_of_lexLt q p t hq hp h'; omega

theorem pos_cover : ∀ (t : RTree) (y : ℕ), y < t.size → ∃ p, Valid t p ∧ ppos t p = y := by
  intro t
  induction t using RTree.ind with
  | h l v cs ih =>
    intro y hy
    by_cases h0 : y = 0
    · exact ⟨[], trivial, h0.symm⟩
    · simp only [RTree.size] at hy
      obtain ⟨k, hk, hk1, hk2⟩ := blocks_cover cs 1 y (by omega) (by omega)
      have e1 := offs_succ cs k hk
      obtain ⟨p, hp, e⟩ := ih cs[k] (List.getElem_mem hk) (y - 1 - offs cs k) (by omega)
      refine ⟨k :: p, ⟨hk, by rwa [List.getD_eq_getElem _ _ hk]⟩, ?_⟩
      simp only [ppos, List.getD_eq_getElem _ _ hk, e]
      omega

/-- The cell at a valid path. -/
theorem cellOf_pos (x : Instance) (p : List ℕ) (hp : Valid (instT x) p) :
    cellOf x (ppos (instT x) p) = some ⟨(sub (instT x) p).lab, (sub (instT x) p).val,
      if p = [] then none else some (ppos (instT x) p.dropLast)⟩ := by
  have h := (at_path p (instT x) 0 none hp).look_at
  simp only [zero_add] at h
  exact h

theorem cellOf_none (x : Instance) (y : ℕ) (hy : T x ≤ y) : cellOf x y = none :=
  look_none _ 0 none y (Or.inr (by simpa [T] using hy))

theorem valid_dropLast : ∀ (t : RTree) (p : List ℕ), Valid t p → Valid t p.dropLast
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | .node _ _ cs, k :: k' :: p, ⟨hk, hv⟩ => by
    rw [List.dropLast_cons₂]
    exact ⟨hk, valid_dropLast _ (k' :: p) hv⟩

theorem dropLast_append_singleton (p : List ℕ) (k : ℕ) : (p ++ [k]).dropLast = p := by simp

theorem eq_dropLast_append {p : List ℕ} (h : p ≠ []) : ∃ k, p = p.dropLast ++ [k] :=
  ⟨p.getLast h, (List.dropLast_append_getLast h).symm⟩

/-! ### Recognizing an encoded structure -/

/-- The order of the encoding, on nodes (paths) and bit positions. -/
def ordφ : List ℕ ⊕ ℕ → List ℕ ⊕ ℕ → Prop
  | .inl p, .inl q => lexLt p q
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr a, .inr b => a < b

/-- **Recognition.** A structure whose elements correspond bijectively to the
nodes and bit positions of the tree of `x`, with the relations of the encoding,
is isomorphic to the encoding of `x`. -/
theorem iso_of_paths (x : Instance) (M : Type) [L.Structure M] (φ : M → List ℕ ⊕ ℕ)
    (hinj : Function.Injective φ)
    (hrange : ∀ m, (∀ p, φ m = .inl p → Valid (instT x) p) ∧ (∀ b, φ m = .inr b → b < B x))
    (hsn : ∀ p, Valid (instT x) p → ∃ m, φ m = .inl p)
    (hsb : ∀ b, b < B x → ∃ m, φ m = .inr b)
    (hlab : ∀ (l : Lbl) (m : M), RelMap (L := L) (Rel.lab l) ![m] ↔
      ∃ p, φ m = .inl p ∧ (sub (instT x) p).lab = l)
    (hpos : ∀ m : M, RelMap (L := L) Rel.pos ![m] ↔ ∃ b, φ m = .inr b)
    (hlt : ∀ m m' : M, RelMap (L := L) Rel.lt ![m, m'] ↔ ordφ (φ m) (φ m'))
    (hbit : ∀ m m' : M, RelMap (L := L) Rel.bit ![m, m'] ↔
      ∃ p b, φ m = .inl p ∧ φ m' = .inr b ∧ (sub (instT x) p).val.testBit b = true)
    (hpar : ∀ m m' : M, RelMap (L := L) Rel.par ![m, m'] ↔
      ∃ p k, φ m = .inl p ∧ φ m' = .inl (p ++ [k])) :
    Nonempty (M ≃[L] encoding.Univ x) := by
  classical
  let f : M → ℕ := fun m => match φ m with
    | .inl p => ppos (instT x) p
    | .inr b => T x + b
  have hfl : ∀ m p, φ m = .inl p → f m = ppos (instT x) p := by
    intro m p h; simp only [f, h]
  have hfr : ∀ m b, φ m = .inr b → f m = T x + b := by
    intro m b h; simp only [f, h]
  have hlt' : ∀ m, f m < N x := by
    intro m
    cases h : φ m with
    | inl p =>
      rw [hfl m p h]
      have := pos_lt_size p _ ((hrange m).1 p h)
      simp only [N, T] at this ⊢; omega
    | inr b =>
      rw [hfr m b h]
      have := (hrange m).2 b h
      simp only [N]; omega
  let g : M → Fin (N x) := fun m => ⟨f m, hlt' m⟩
  -- node / bit classification of `f`
  have hnode : ∀ m p, φ m = .inl p → f m < T x := by
    intro m p h; rw [hfl m p h]; exact pos_lt_size p _ ((hrange m).1 p h)
  have hginj : Function.Injective g := by
    intro m m' e
    have e' : f m = f m' := congrArg Fin.val e
    apply hinj
    cases h : φ m with
    | inl p =>
      cases h' : φ m' with
      | inl q =>
        rw [hfl m p h, hfl m' q h'] at e'
        rw [pos_inj ((hrange m).1 p h) ((hrange m').1 q h') e']
      | inr b =>
        have := hnode m p h; rw [hfr m' b h'] at e'; omega
    | inr b =>
      cases h' : φ m' with
      | inl q =>
        have := hnode m' q h'; rw [hfr m b h] at e'; omega
      | inr c =>
        rw [hfr m b h, hfr m' c h'] at e'
        rw [show b = c by omega]
  have hgsurj : Function.Surjective g := by
    intro y
    by_cases hy : (y : ℕ) < T x
    · obtain ⟨p, hp, e⟩ := pos_cover (instT x) y (by simpa [T] using hy)
      obtain ⟨m, hm⟩ := hsn p hp
      exact ⟨m, Fin.ext (by simp only [g]; rw [hfl m p hm, e])⟩
    · obtain ⟨m, hm⟩ := hsb (y - T x) (by have := y.2; simp only [N] at this; omega)
      exact ⟨m, Fin.ext (by simp only [g]; rw [hfr m _ hm]; omega)⟩
  let e := Equiv.ofBijective g ⟨hginj, hgsurj⟩
  have he : ∀ m, ((e m : Fin (N x)) : ℕ) = f m := fun m => rfl
  -- cells
  have hcell_l : ∀ m p, φ m = .inl p → cellOf x (f m) = some ⟨(sub (instT x) p).lab,
      (sub (instT x) p).val, if p = [] then none else some (ppos (instT x) p.dropLast)⟩ := by
    intro m p h; rw [hfl m p h]; exact cellOf_pos x p ((hrange m).1 p h)
  have hcell_r : ∀ m b, φ m = .inr b → cellOf x (f m) = none := by
    intro m b h; rw [hfr m b h]; exact cellOf_none x _ (by omega)
  refine ⟨⟨e, fun f => isEmptyElim f, ?_⟩⟩
  intro n R v
  simp only [Encoding.relMap_iff]
  show encRel x R (e ∘ v) = true ↔ RelMap R v
  cases R with
  | lab l =>
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv, hlab]
    simp only [encRel, Function.comp, Matrix.cons_val_zero, he]
    cases h : φ (v 0) with
    | inl p =>
      rw [hcell_l _ p h]
      simp
    | inr b =>
      rw [hcell_r _ b h]
      simp
  | pos =>
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv, hpos]
    simp only [encRel, Function.comp, Matrix.cons_val_zero, he, decide_eq_true_eq]
    cases h : φ (v 0) with
    | inl p => have := hnode _ p h; simp only [reduceCtorEq, exists_false, iff_false]; omega
    | inr b => rw [hfr _ b h]; simp
  | lt =>
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv, hlt]
    simp only [encRel, Function.comp, Matrix.cons_val_zero, Matrix.cons_val_one, he,
      decide_eq_true_eq]
    cases h0 : φ (v 0) with
    | inl p =>
      cases h1 : φ (v 1) with
      | inl q =>
        rw [hfl _ p h0, hfl _ q h1]
        exact pos_lt_iff ((hrange _).1 p h0) ((hrange _).1 q h1)
      | inr b =>
        have := hnode _ p h0; rw [hfr _ b h1]; simp only [ordφ, iff_true]; omega
    | inr b =>
      cases h1 : φ (v 1) with
      | inl q =>
        have := hnode _ q h1; rw [hfr _ b h0]; simp only [ordφ, iff_false]; omega
      | inr c =>
        rw [hfr _ b h0, hfr _ c h1]; simp only [ordφ]; omega
  | bit =>
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv, hbit]
    simp only [encRel, Function.comp, Matrix.cons_val_zero, Matrix.cons_val_one, he,
      Bool.and_eq_true, decide_eq_true_eq]
    cases h0 : φ (v 0) with
    | inl p =>
      rw [hcell_l _ p h0]
      cases h1 : φ (v 1) with
      | inl q =>
        have := hnode _ q h1
        simp only [Option.map_some, Option.getD_some, reduceCtorEq, false_and, and_false,
          exists_false, iff_false, not_and]
        intro h; omega
      | inr b =>
        rw [hfr _ b h1]
        simp
    | inr b =>
      rw [hcell_r _ b h0]
      simp
  | par =>
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv, hpar]
    simp only [encRel, Function.comp, Matrix.cons_val_zero, Matrix.cons_val_one, he]
    cases h1 : φ (v 1) with
    | inr b =>
      rw [hcell_r _ b h1]
      simp
    | inl q =>
      rw [hcell_l _ q h1]
      simp only [Option.map_some, Option.getD_some, decide_eq_true_eq]
      constructor
      · intro hc
        by_cases hq : q = []
        · simp [hq] at hc
        · simp only [hq, if_false, Option.some.injEq] at hc
          obtain ⟨k, hk⟩ := eq_dropLast_append hq
          have hvq := (hrange _).1 q h1
          obtain ⟨m, hm⟩ := hsn q.dropLast (valid_dropLast _ q hvq)
          have : v 0 = m := by
            apply hginj
            apply Fin.ext
            show f (v 0) = f m
            rw [hfl m _ hm, ← hc]
          subst this
          exact ⟨q.dropLast, k, hm, by rw [← hk]⟩
      · rintro ⟨p, k, h0, e⟩
        cases e
        simp only [List.append_eq_nil_iff, List.cons_ne_self, and_false, if_false,
          dropLast_append_singleton, hfl _ p h0]

end Proof
