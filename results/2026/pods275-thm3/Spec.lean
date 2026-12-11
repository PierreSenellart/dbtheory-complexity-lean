import Problem
import DescriptiveComplexity.RecursivelyEnumerable
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Syntax

/-!
# Theorem 3 of Marcinkowski and Ostropolski-Nalewaja, stated over finite structures

An instance `(βs, βb)` of `Problem.Instance` is encoded as a finite structure whose universe
is `Fin (Problem.size i)`, linearly ordered by `lt`. The element of rank `r` in this order
plays two roles at once:

* it is the *index* of the `r`-th atom of the list `βs ++ βb` (the atoms of `βs` are those of
  ranks `0, …, |βs| - 1`, marked by `inS`, and those of `βb` follow, marked by `inB`);
* it is the *position* `r`, used both as an argument position of an atom and as a bit
  position of a name.

A relation name, a variable name and the name of a named constant are written in binary
(`relBit`, `nameBit`), the arity of an atom is the size of the marked set of its argument
positions (`arg`), and the kind of each argument is given by `isVar`, `isVenus`, `isMars`
(a named constant when none of the three holds). The problem `Spec.problem` reads an
instance off any finite structure in this way, through the ranks of its elements in `lt`,
and asks whether it is a yes-instance of `Problem.IsYes`. The sentence `Spec.wfSentence`
says that `lt` is a strict linear order and that no relation holds outside the places
described above.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

open Problem

/-- The relation symbols of the vocabulary. Below, "atom `a`" is the atom whose index is the
rank of the element `a` in `lt`, and "position `p`" is the rank of the element `p`. -/
inductive Rel : ℕ → Type where
  /-- `lt(x, y)`: the linear order of the universe. -/
  | lt : Rel 2
  /-- `inS(a)`: atom `a` is an atom of `βs`. -/
  | inS : Rel 1
  /-- `inB(a)`: atom `a` is an atom of `βb`. -/
  | inB : Rel 1
  /-- `relBit(a, b)`: bit `b` of the relation name of atom `a` is one. -/
  | relBit : Rel 2
  /-- `arg(a, p)`: atom `a` has an argument at position `p`. -/
  | arg : Rel 2
  /-- `isVar(a, p)`: argument `p` of atom `a` is a variable. -/
  | isVar : Rel 2
  /-- `isVenus(a, p)`: argument `p` of atom `a` is the constant ♀. -/
  | isVenus : Rel 2
  /-- `isMars(a, p)`: argument `p` of atom `a` is the constant ♂. -/
  | isMars : Rel 2
  /-- `nameBit(a, p, b)`: bit `b` of the name of argument `p` of atom `a` (a variable or a
  named constant) is one. -/
  | nameBit : Rel 3
  deriving DecidableEq

/-- The relational vocabulary of encoded instances, with the symbols of `Spec.Rel`. -/
def Lang : Language := ⟨fun _ => Empty, Rel⟩

/-- The vocabulary, for the parameter `q` (it does not depend on `q`). -/
abbrev L (_q : Problem.Param) : Language := Lang

instance : Lang.IsRelational := fun _ => (inferInstance : IsEmpty Empty)

instance (q : Problem.Param) : (L q).IsRelational := inferInstanceAs Lang.IsRelational

/-! ### The encoder -/

/-- The atoms of both queries, those of `βs` first. -/
def atoms (i : Instance) : List Atom := i.βs ++ i.βb

/-- The term at argument `p` of atom number `a`. -/
def termAt (i : Instance) (a p : ℕ) : Option Term :=
  (atoms i)[a]?.bind fun t => t.args[p]?

/-- The relations of the encoded structure of `i`, on natural numbers standing for the
elements of `Fin (size i)`. -/
def relNat (i : Instance) {n : ℕ} (R : Rel n) (x : Fin n → ℕ) : Bool :=
  match n, R with
  | _, .lt => decide (x 0 < x 1)
  | _, .inS => decide (x 0 < i.βs.length)
  | _, .inB => decide (i.βs.length ≤ x 0 ∧ x 0 < (atoms i).length)
  | _, .relBit =>
    match (atoms i)[x 0]? with
    | some t => t.rel.testBit (x 1)
    | none => false
  | _, .arg => (termAt i (x 0) (x 1)).isSome
  | _, .isVar =>
    match termAt i (x 0) (x 1) with
    | some (.var _) => true
    | _ => false
  | _, .isVenus =>
    match termAt i (x 0) (x 1) with
    | some (.const .venus) => true
    | _ => false
  | _, .isMars =>
    match termAt i (x 0) (x 1) with
    | some (.const .mars) => true
    | _ => false
  | _, .nameBit =>
    match termAt i (x 0) (x 1) with
    | some (.var v) => v.testBit (x 2)
    | some (.const (.named c)) => c.testBit (x 2)
    | _ => false

/-- The encoder: the relations of the encoded structure of `i`, on its universe
`Fin (size i)` ordered as usual. -/
def relBool (i : Instance) {n : ℕ} (R : Rel n) (x : Fin n → Fin (size i)) : Bool :=
  relNat i R fun j => (x j).val

/-! ### Reading an instance off a structure -/

/-- The relations of a finite structure other than `lt`, indexed by the ranks of the
elements in `lt` (a relation holds at a tuple of ranks when it holds at some tuple of
elements of these ranks). The number of elements is not part of a view: it is passed
separately, as the argument `c` of the functions below. -/
structure View where
  /-- `inS` at a rank. -/
  inS : ℕ → Bool
  /-- `inB` at a rank. -/
  inB : ℕ → Bool
  /-- `relBit` at ranks. -/
  relBit : ℕ → ℕ → Bool
  /-- `arg` at ranks. -/
  arg : ℕ → ℕ → Bool
  /-- `isVar` at ranks. -/
  isVar : ℕ → ℕ → Bool
  /-- `isVenus` at ranks. -/
  isVenus : ℕ → ℕ → Bool
  /-- `isMars` at ranks. -/
  isMars : ℕ → ℕ → Bool
  /-- `nameBit` at ranks. -/
  nameBit : ℕ → ℕ → ℕ → Bool

namespace View

/-- The number whose binary digits are given by `f` (ranks below `c`, the number of
elements). -/
def num (c : ℕ) (f : ℕ → Bool) : ℕ :=
  ∑ b ∈ Finset.range c, if f b then 2 ^ b else 0

/-- The number of ranks below `c` (the number of elements) satisfying `f`. -/
def count (c : ℕ) (f : ℕ → Bool) : ℕ :=
  ((Finset.range c).filter fun r => f r).card

/-- The term at argument `p` of atom `a`: a variable, ♀, ♂, or (when none of `isVar`,
`isVenus`, `isMars` holds) a named constant; names are read in binary from `nameBit`. -/
def term (c : ℕ) (v : View) (a p : ℕ) : Term :=
  if v.isVar a p then .var (num c (v.nameBit a p))
  else if v.isVenus a p then .const .venus
  else if v.isMars a p then .const .mars
  else .const (.named (num c (v.nameBit a p)))

/-- Atom number `a`: its relation name is read in binary from `relBit`, its arity is the
number of positions marked by `arg`, and its arguments are the terms at positions
`0, …, arity - 1`. -/
def atom (c : ℕ) (v : View) (a : ℕ) : Atom :=
  ⟨num c (v.relBit a), (List.range (count c (v.arg a))).map (term c v a)⟩

/-- The instance read off a view of a structure with `c` elements: `βs` is the list of
atoms `0, …, k - 1` where `k` is the number of ranks marked by `inS`, and `βb` the list of
the next `m` atoms where `m` is the number of ranks marked by `inB`. -/
def toInstance (c : ℕ) (v : View) : Instance :=
  ⟨(List.range (count c v.inS)).map (atom c v),
    (List.range (count c v.inB)).map fun r => atom c v (count c v.inS + r)⟩

end View

section Read

variable {A : Type} [Fintype A] (R : ∀ {n}, Rel n → (Fin n → A) → Bool)

/-- The rank of an element: the number of elements below it in `lt`. -/
def rank (x : A) : ℕ := (Finset.univ.filter fun y => R .lt ![y, x]).card

/-- A unary relation, read at a rank. -/
def at1 (S : Rel 1) (r : ℕ) : Bool := decide (∃ x, rank R x = r ∧ R S ![x] = true)

/-- A binary relation, read at ranks. -/
def at2 (S : Rel 2) (r p : ℕ) : Bool :=
  decide (∃ x y, rank R x = r ∧ rank R y = p ∧ R S ![x, y] = true)

/-- A ternary relation, read at ranks. -/
def at3 (S : Rel 3) (r p b : ℕ) : Bool :=
  decide (∃ x y z, rank R x = r ∧ rank R y = p ∧ rank R z = b ∧ R S ![x, y, z] = true)

/-- The view of a finite structure given by `Bool`-valued relations. -/
def view : View :=
  ⟨at1 R .inS, at1 R .inB, at2 R .relBit, at2 R .arg, at2 R .isVar,
    at2 R .isVenus, at2 R .isMars, at3 R .nameBit⟩

@[simp] theorem view_inS : (view R).inS = at1 R .inS := rfl
@[simp] theorem view_inB : (view R).inB = at1 R .inB := rfl
@[simp] theorem view_relBit : (view R).relBit = at2 R .relBit := rfl
@[simp] theorem view_arg : (view R).arg = at2 R .arg := rfl
@[simp] theorem view_isVar : (view R).isVar = at2 R .isVar := rfl
@[simp] theorem view_isVenus : (view R).isVenus = at2 R .isVenus := rfl
@[simp] theorem view_isMars : (view R).isMars = at2 R .isMars := rfl
@[simp] theorem view_nameBit : (view R).nameBit = at3 R .nameBit := rfl

end Read

theorem comp_vec2 {A B : Type} (σ : A → B) (x y : A) : σ ∘ ![x, y] = ![σ x, σ y] := by
  funext j; fin_cases j <;> rfl

theorem comp_vec1 {A B : Type} (σ : A → B) (x : A) : σ ∘ ![x] = ![σ x] := by
  funext j; fin_cases j; rfl

theorem comp_vec3 {A B : Type} (σ : A → B) (x y z : A) : σ ∘ ![x, y, z] = ![σ x, σ y, σ z] := by
  funext j; fin_cases j <;> rfl

theorem view_congr {A B : Type} [Fintype A] [Fintype B] (σ : A ≃ B)
    (RA : ∀ {n}, Rel n → (Fin n → A) → Bool) (RB : ∀ {n}, Rel n → (Fin n → B) → Bool)
    (h : ∀ {n} (S : Rel n) (x : Fin n → A), RA S x = RB S (σ ∘ x)) :
    view RA = view RB := by
  have hr : ∀ x, rank RB (σ x) = rank RA x := by
    intro x
    refine (Finset.card_equiv σ fun y => ?_).symm
    simp [h, comp_vec2]
  have h1 : ∀ S r, at1 RA S r = at1 RB S r := by
    intro S r
    simp only [at1, σ.surjective.exists, hr, h, comp_vec1]
  have h2 : ∀ S r p, at2 RA S r p = at2 RB S r p := by
    intro S r p
    simp only [at2, σ.surjective.exists, hr, h, comp_vec2]
  have h3 : ∀ S r p b, at3 RA S r p b = at3 RB S r p b := by
    intro S r p b
    simp only [at3, σ.surjective.exists, hr, h, comp_vec3]
  simp only [view]
  congr 1 <;> funext <;> simp [h1, h2, h3]

/-! ### The problem -/

/-- The relations of a `Lang`-structure, as `Bool`-valued functions. -/
noncomputable def relOf (A : Type) [Lang.Structure A] : ∀ {n}, Rel n → (Fin n → A) → Bool :=
  fun S x => by classical exact decide (RelMap (L := Lang) S x)

/-- The instance read off a finite structure (see `Spec.View.toInstance`). -/
noncomputable def read (A : Type) [Lang.Structure A] [Fintype A] : Instance :=
  (view (relOf A)).toInstance (Fintype.card A)

theorem read_iso {A B : Type} [Lang.Structure A] [Lang.Structure B] [Fintype A] [Fintype B]
    (σ : A ≃[Lang] B) : read A = read B :=
  congr (congrArg View.toInstance (Fintype.card_congr σ.toEquiv)) (view_congr σ.toEquiv _ _
    fun S x => by
      simp only [relOf]
      exact decide_eq_decide.mpr (σ.map_rel S x).symm)

/-- The problem on finite structures: the structure is finite and the instance read off it
(`Spec.read`) is a yes-instance of `Problem.IsYes q`. -/
def problem (q : Param) : DecisionProblem (L q) where
  Holds A _ := ∃ _ : Fintype A, IsYes q (read A)
  iso_invariant := fun {A B} _ _ σ => by
    constructor
    · rintro ⟨hA, h⟩
      let : Fintype B := Fintype.ofEquiv A σ.toEquiv
      exact ⟨inferInstance, read_iso σ ▸ h⟩
    · rintro ⟨hB, h⟩
      let : Fintype A := Fintype.ofEquiv B σ.symm.toEquiv
      exact ⟨inferInstance, (read_iso σ).symm ▸ h⟩

/-! ### The encoding -/

/-- The encoding of instances: the universe of the encoding of `i` is `Fin (size i)`, one
element per unit of `Problem.size i`, and its relations are given by `Spec.relBool`. -/
def encoding (q : Param) : Encoding (L q) Instance where
  size := size
  Univ i := Fin (size i)
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool i {_} R x := relBool i R x
  card_le := ⟨1, 1, fun i => by simp⟩
  le_card := ⟨1, 1, fun i => by simp⟩

theorem encoding_size (q : Param) : (encoding q).size = Problem.size := rfl

/-! ### Reading an encoded instance gives the instance back -/

theorem sum_testBit : ∀ (M n : ℕ), n < 2 ^ M →
    ∑ b ∈ Finset.range M, (if n.testBit b then 2 ^ b else 0) = n
  | 0, n, h => by simp at h; simp [h]
  | M + 1, n, h => by
    rw [Finset.sum_range_succ']
    have h2 : n / 2 < 2 ^ M := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num), ← pow_succ]; exact h
    have ih := sum_testBit M (n / 2) h2
    have hs : ∑ b ∈ Finset.range M, (if n.testBit (b + 1) then 2 ^ (b + 1) else 0) =
        2 * ∑ b ∈ Finset.range M, (if (n / 2).testBit b then 2 ^ b else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Nat.testBit_div_two]
      split_ifs <;> ring
    rw [hs, ih, Nat.testBit_zero]
    have := Nat.div_add_mod n 2
    have : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
    by_cases h1 : n % 2 = 1 <;> simp [h1] <;> omega

theorem num_eq (c : ℕ) (f : ℕ → Bool) (n : ℕ) (hn : n < 2 ^ c)
    (hf : ∀ b < c, f b = n.testBit b) : View.num c f = n := by
  rw [View.num, ← sum_testBit c n hn]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [hf b (Finset.mem_range.mp hb)]

theorem count_eq (c : ℕ) (f : ℕ → Bool) (a b : ℕ) (hb : b ≤ c)
    (hf : ∀ r < c, f r = true ↔ a ≤ r ∧ r < b) : View.count c f = b - a := by
  rw [View.count, ← Nat.card_Ico a b]
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩; exact (hf r h1).mp h2
  · rintro ⟨h1, h2⟩; exact ⟨by omega, (hf r (by omega)).mpr ⟨h1, h2⟩⟩

theorem lt_two_pow_of_bits_le {n M : ℕ} (h : bits n ≤ M) : n < 2 ^ M :=
  (Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by norm_num) ((le_max_right _ _).trans h))

section Bounds

variable (i : Instance)

theorem cq_bounds (q : CQ) : q.length < CQ.size q ∧ ∀ t ∈ q, t.size < CQ.size q := by
  constructor
  · have := List.length_le_sum_of_one_le (q.map Atom.size) (by
      intro x hx
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
      simp [Atom.size]; omega)
    simp only [List.length_map] at this
    simp only [CQ.size]; omega
  · intro t ht
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := Atom.size) ht)
    simp only [CQ.size]; omega

theorem length_atoms_lt : (atoms i).length < size i := by
  have h1 := (cq_bounds i.βs).1
  have h2 := (cq_bounds i.βb).1
  simp only [atoms, List.length_append, size]; omega

theorem atom_size_lt {t : Atom} (ht : t ∈ atoms i) : t.size < size i := by
  rcases List.mem_append.mp ht with h | h
  · have := (cq_bounds i.βs).2 t h; simp only [size]; omega
  · have := (cq_bounds i.βb).2 t h; simp only [size]; omega

theorem rel_lt {t : Atom} (ht : t ∈ atoms i) : t.rel < 2 ^ size i := by
  have := atom_size_lt i ht
  exact lt_two_pow_of_bits_le (by simp only [Atom.size] at this; omega)

theorem args_length_lt {t : Atom} (ht : t ∈ atoms i) : t.args.length < size i := by
  have := atom_size_lt i ht
  have h := List.length_le_sum_of_one_le (t.args.map Term.size) (by
    intro x hx
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    rcases u with _ | (_ | _ | _) <;> simp [Term.size])
  simp only [List.length_map] at h
  simp only [Atom.size] at this; omega

theorem term_size_lt {t : Atom} (ht : t ∈ atoms i) {u : Term} (hu : u ∈ t.args) :
    u.size < size i := by
  have := atom_size_lt i ht
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := Term.size) hu)
  simp only [Atom.size] at *; omega

end Bounds

section RoundTrip

variable (i : Instance)

theorem relBool_eq {n : ℕ} (S : Rel n) (x : Fin n → Fin (size i)) :
    relBool i S x = relNat i S (Fin.val ∘ x) := rfl

theorem rank_enc (x : Fin (size i)) : rank (relBool i) x = x.val := by
  unfold rank
  have : (Finset.univ.filter fun y => relBool i .lt ![y, x] = true) =
      Finset.univ.filter (· < x) := by
    ext y; simp [relBool, relNat]
  rw [this, Finset.filter_gt_eq_Iio]; simp

theorem at1_enc (S : Rel 1) (r : ℕ) :
    at1 (relBool i) S r = decide (r < size i ∧ relNat i S ![r] = true) := by
  unfold at1
  refine decide_eq_decide.mpr ⟨?_, ?_⟩
  · rintro ⟨x, hx, h⟩
    rw [rank_enc] at hx; subst hx
    change relNat i S (Fin.val ∘ ![x]) = true at h
    rw [comp_vec1] at h
    exact ⟨x.2, h⟩
  · rintro ⟨hr, h⟩
    refine ⟨⟨r, hr⟩, rank_enc i _, ?_⟩
    change relNat i S (Fin.val ∘ ![_]) = true
    rw [comp_vec1]; exact h

theorem at2_enc (S : Rel 2) (r p : ℕ) :
    at2 (relBool i) S r p = decide (r < size i ∧ p < size i ∧ relNat i S ![r, p] = true) := by
  unfold at2
  refine decide_eq_decide.mpr ⟨?_, ?_⟩
  · rintro ⟨x, y, hx, hy, h⟩
    rw [rank_enc] at hx hy; subst hx hy
    change relNat i S (Fin.val ∘ ![x, y]) = true at h
    rw [comp_vec2] at h
    exact ⟨x.2, y.2, h⟩
  · rintro ⟨hr, hp, h⟩
    refine ⟨⟨r, hr⟩, ⟨p, hp⟩, rank_enc i _, rank_enc i _, ?_⟩
    change relNat i S (Fin.val ∘ ![_, _]) = true
    rw [comp_vec2]; exact h

theorem at3_enc (S : Rel 3) (r p b : ℕ) :
    at3 (relBool i) S r p b =
      decide (r < size i ∧ p < size i ∧ b < size i ∧ relNat i S ![r, p, b] = true) := by
  unfold at3
  refine decide_eq_decide.mpr ⟨?_, ?_⟩
  · rintro ⟨x, y, z, hx, hy, hz, h⟩
    rw [rank_enc] at hx hy hz; subst hx hy hz
    change relNat i S (Fin.val ∘ ![x, y, z]) = true at h
    rw [comp_vec3] at h
    exact ⟨x.2, y.2, z.2, h⟩
  · rintro ⟨hr, hp, hb, h⟩
    refine ⟨⟨r, hr⟩, ⟨p, hp⟩, ⟨b, hb⟩, rank_enc i _, rank_enc i _, rank_enc i _, ?_⟩
    change relNat i S (Fin.val ∘ ![_, _, _]) = true
    rw [comp_vec3]; exact h


theorem termAt_eq {r : ℕ} (hr : r < (atoms i).length) (p : ℕ) :
    termAt i r p = (atoms i)[r].args[p]? := by
  simp [termAt, List.getElem?_eq_getElem hr]

theorem view_atom {r : ℕ} (hr : r < (atoms i).length) :
    (view (relBool i)).atom (size i) r = (atoms i)[r] := by
  have hmem : (atoms i)[r] ∈ atoms i := List.getElem_mem hr
  have hrM : r < size i := hr.trans (length_atoms_lt i)
  set t := (atoms i)[r] with ht
  have hcount : View.count (size i) ((view (relBool i)).arg r) = t.args.length := by
    have := count_eq (size i) ((view (relBool i)).arg r) 0 t.args.length
      (args_length_lt i hmem).le (by
        intro p hp
        simp [at2_enc, relNat, termAt_eq i hr, ← ht, hrM, hp])
    simpa using this
  obtain ⟨rel, args⟩ := t
  simp only [View.atom]
  congr 1
  · apply num_eq
    · exact rel_lt i hmem
    · intro b hb
      simp [at2_enc, relNat, List.getElem?_eq_getElem hr, ← ht, hrM, hb]
  · rw [hcount]
    apply List.ext_getElem (by simp)
    intro p hp _
    simp only [List.getElem_map, List.getElem_range]
    simp only [List.length_map, List.length_range] at hp
    have hpM : p < size i := hp.trans (args_length_lt i hmem)
    have hta : termAt i r p = some args[p] := by
      rw [termAt_eq i hr, ← ht]; exact List.getElem?_eq_getElem hp
    have hu : args[p] ∈ args := List.getElem_mem hp
    have hus := term_size_lt i hmem hu
    simp only [View.term, view_isVar, view_isVenus, view_isMars, view_nameBit, at2_enc, relNat,
      hta, Matrix.cons_val_zero, Matrix.cons_val_one, hrM, hpM, true_and]
    rcases hx : args[p] with v | (_ | _ | c)
    · rw [hx] at hus
      simp only [decide_true, ite_true]
      congr 1
      apply num_eq
      · exact lt_two_pow_of_bits_le (by simp only [Term.size] at hus; omega)
      · intro b hb; simp [at3_enc, hrM, hpM, hb, hta, hx, relNat]
    · simp
    · simp
    · rw [hx] at hus
      simp only [decide_false, Bool.false_eq_true, ite_false]
      congr 2
      apply num_eq
      · exact lt_two_pow_of_bits_le (by simp only [Term.size] at hus; omega)
      · intro b hb; simp [at3_enc, hrM, hpM, hb, hta, hx, relNat]

theorem view_toInstance : (view (relBool i)).toInstance (size i) = i := by
  have hlen := length_atoms_lt i
  have hlen' : (atoms i).length = i.βs.length + i.βb.length := List.length_append
  have hS : View.count (size i) (view (relBool i)).inS = i.βs.length := by
    have := count_eq (size i) (view (relBool i)).inS 0 i.βs.length
      (by omega) (by
        intro r hr
        simp [at1_enc, relNat, hr])
    simpa using this
  have hB : View.count (size i) (view (relBool i)).inB = i.βb.length := by
    have := count_eq (size i) (view (relBool i)).inB i.βs.length (atoms i).length
      (by omega) (by
        intro r hr
        simp [at1_enc, relNat, hr])
    rw [this]; omega
  show _ = (⟨i.βs, i.βb⟩ : Instance)
  simp only [View.toInstance, hS, hB]
  congr 1
  · apply List.ext_getElem (by simp)
    intro r hr _
    simp only [List.length_map, List.length_range] at hr
    simp only [List.getElem_map, List.getElem_range]
    rw [view_atom i (by omega)]
    simp only [atoms, List.getElem_append_left hr]
  · apply List.ext_getElem (by simp)
    intro r hr _
    simp only [List.length_map, List.length_range] at hr
    simp only [List.getElem_map, List.getElem_range]
    rw [view_atom i (by omega)]
    simp only [atoms]
    rw [List.getElem_append_right (by omega)]
    simp

end RoundTrip

/-! ### Well-formedness -/

section Symbols

/-- `lt(x, y)`: the linear order. -/
def ltR : Lang.Relations 2 := Rel.lt
/-- `inS(a)`: `a` is the index of an atom of `βs`. -/
def inSR : Lang.Relations 1 := Rel.inS
/-- `inB(a)`: `a` is the index of an atom of `βb`. -/
def inBR : Lang.Relations 1 := Rel.inB
/-- `relBit(a, b)`: bit `b` of the relation name of atom `a` is one. -/
def relBitR : Lang.Relations 2 := Rel.relBit
/-- `arg(a, p)`: atom `a` has an argument at position `p`. -/
def argR : Lang.Relations 2 := Rel.arg
/-- `isVar(a, p)`: argument `p` of atom `a` is a variable. -/
def isVarR : Lang.Relations 2 := Rel.isVar
/-- `isVenus(a, p)`: argument `p` of atom `a` is ♀. -/
def isVenusR : Lang.Relations 2 := Rel.isVenus
/-- `isMars(a, p)`: argument `p` of atom `a` is ♂. -/
def isMarsR : Lang.Relations 2 := Rel.isMars
/-- `nameBit(a, p, b)`: bit `b` of the name of argument `p` of atom `a` is one. -/
def nameBitR : Lang.Relations 3 := Rel.nameBit

end Symbols

/-- The well-formedness sentence, the conjunction of:
`lt` is a strict linear order (irreflexive, transitive, total); `inS` and `inB` are disjoint;
the elements marked by `inS` are downward closed in `lt`, and so are those marked by `inS` or
`inB` (so that `βs` comes first, then `βb`); `relBit(a, b)` and `arg(a, p)` only hold when
`a` is marked by `inS` or `inB`; the positions marked by `arg(a, ·)` are downward closed;
`isVar`, `isVenus`, `isMars` only hold at an argument and are pairwise exclusive;
`nameBit(a, p, b)` only holds at an argument that is neither ♀ nor ♂. -/
noncomputable def wfSentence (q : Param) : (L q).Sentence :=
  (fo% ∀ x, ¬ ltR(x, x)) ⊓
  ((fo% ∀ x y z, ltR(x, y) → ltR(y, z) → ltR(x, z)) ⊓
  ((fo% ∀ x y, ltR(x, y) ∨ x ≐ y ∨ ltR(y, x)) ⊓
  ((fo% ∀ x, ¬ (inSR(x) ∧ inBR(x))) ⊓
  ((fo% ∀ x y, ltR(x, y) → inSR(y) → inSR(x)) ⊓
  ((fo% ∀ x y, ltR(x, y) → inBR(y) → inSR(x) ∨ inBR(x)) ⊓
  ((fo% ∀ x y, relBitR(x, y) → inSR(x) ∨ inBR(x)) ⊓
  ((fo% ∀ x y, argR(x, y) → inSR(x) ∨ inBR(x)) ⊓
  ((fo% ∀ x y z, ltR(z, y) → argR(x, y) → argR(x, z)) ⊓
  ((fo% ∀ x y, isVarR(x, y) → argR(x, y)) ⊓
  ((fo% ∀ x y, isVenusR(x, y) → argR(x, y)) ⊓
  ((fo% ∀ x y, isMarsR(x, y) → argR(x, y)) ⊓
  ((fo% ∀ x y, ¬ (isVarR(x, y) ∧ isVenusR(x, y))) ⊓
  ((fo% ∀ x y, ¬ (isVarR(x, y) ∧ isMarsR(x, y))) ⊓
  ((fo% ∀ x y, ¬ (isVenusR(x, y) ∧ isMarsR(x, y))) ⊓
  (fo% ∀ x y z, nameBitR(x, y, z) → argR(x, y) ∧ ¬ isVenusR(x, y) ∧ ¬ isMarsR(x, y))))))))))))))))

/-- The well-formed structures: the models of `Spec.wfSentence`. -/
noncomputable def wellFormed (q : Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

theorem fun_vec3 {α β : Type*} (f : α → β) (a b c : α) :
    (fun j => f (![a, b, c] j)) = ![f a, f b, f c] := by
  funext j; fin_cases j <;> rfl

section WF

variable (i : Instance)

theorem termAt_lt {a p : ℕ} (h : (termAt i a p).isSome = true) : a < (atoms i).length := by
  by_contra hc
  simp [termAt, List.getElem?_eq_none (Nat.le_of_not_lt hc)] at h

theorem termAt_mono {a p p' : ℕ} (h : (termAt i a p).isSome = true) (hp : p' < p) :
    (termAt i a p').isSome = true := by
  have ha := termAt_lt i h
  rw [termAt_eq i ha] at h ⊢
  simp only [Option.isSome_iff_ne_none, ne_eq, List.getElem?_eq_none_iff, not_le] at h ⊢
  omega

theorem relBit_lt {a b : ℕ} (h : relNat i .relBit ![a, b] = true) : a < (atoms i).length := by
  by_contra hc
  simp [relNat, List.getElem?_eq_none (Nat.le_of_not_lt hc)] at h

theorem wf_of (q : Param) [Lang.Structure (Fin (size i))]
    (hrel : ∀ {n} (S : Rel n) (x : Fin n → Fin (size i)),
      RelMap (L := Lang) S x ↔ relNat i S (Fin.val ∘ x) = true) :
    Fin (size i) ⊨ wfSentence q := by
  have h1 : ∀ (S : Lang.Relations 1) (S' : Rel 1), S = S' → ∀ (x : Fin 1 → Fin (size i)),
      RelMap S x ↔ relNat i S' (Fin.val ∘ x) = true := by
    rintro _ _ rfl _; exact hrel _ _
  have h2 : ∀ (S : Lang.Relations 2) (S' : Rel 2), S = S' → ∀ (x : Fin 2 → Fin (size i)),
      RelMap S x ↔ relNat i S' (Fin.val ∘ x) = true := by
    rintro _ _ rfl _; exact hrel _ _
  have h3 : ∀ (S : Lang.Relations 3) (S' : Rel 3), S = S' → ∀ (x : Fin 3 → Fin (size i)),
      RelMap S x ↔ relNat i S' (Fin.val ∘ x) = true := by
    rintro _ _ rfl _; exact hrel _ _
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_rel,
    Term.realize_var, Sum.elim_inr, Formula.realize_sup, Formula.realize_not,
    Formula.realize_equal, fun_vec3]
  simp only [h2 ltR Rel.lt rfl, h1 inSR Rel.inS rfl, h1 inBR Rel.inB rfl,
    h2 relBitR Rel.relBit rfl, h2 argR Rel.arg rfl, h2 isVarR Rel.isVar rfl,
    h2 isVenusR Rel.isVenus rfl, h2 isMarsR Rel.isMars rfl, h3 nameBitR Rel.nameBit rfl,
    comp_vec1, comp_vec2, comp_vec3]
  have hl : (atoms i).length = i.βs.length + i.βb.length := List.length_append
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v; simp [relNat]
  · intro v; simp [relNat]; omega
  · intro v; simp [relNat]; omega
  · intro v; simp [relNat]; omega
  · intro v; simp [relNat]; omega
  · intro v; simp [relNat]; omega
  · intro v h
    have := relBit_lt i h
    simp [relNat]; omega
  · intro v h
    have := termAt_lt i (a := (v 0).val) (p := (v 1).val) h
    simp [relNat]; omega
  · intro v h1 h2
    exact termAt_mono i h2 (by simpa [relNat] using h1)
  all_goals
    intro v
    simp only [relNat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    generalize termAt i (v 0).val (v 1).val = t
    rcases t with _ | (_ | ((_ | _ | _)))
    all_goals simp

end WF

theorem relOf_eq {A : Type} [Lang.Structure A] (B : ∀ {n}, Rel n → (Fin n → A) → Bool)
    (hB : ∀ {n} (S : Rel n) (x : Fin n → A), RelMap (L := Lang) S x ↔ B S x = true)
    {n : ℕ} (S : Rel n) (x : Fin n → A) : relOf A S x = B S x := by
  cases hb : B S x <;> simp [relOf, hb, hB]

theorem read_enc (q : Param) (i : Instance) (h : Fintype ((encoding q).Univ i)) :
    @read ((encoding q).Univ i) ((encoding q).str i) h = i := by
  unfold read
  rw [@view_congr _ (Fin (size i)) h (Fin.fintype _)
    (Equiv.refl _ : (encoding q).Univ i ≃ Fin (size i)) _ (relBool i)
    fun S x => @relOf_eq _ ((encoding q).str i) (relBool i) (fun _ _ => Iff.rfl) _ S x]
  have hc : @Fintype.card ((encoding q).Univ i) h = size i :=
    (@Fintype.card_congr _ (Fin (size i)) h (Fin.fintype _) (Equiv.refl _)).trans
      (Fintype.card_fin _)
  rw [hc]
  exact view_toInstance i

/-- The encoding is faithful: an instance is a yes-instance exactly when its encoding is
well-formed and a yes-instance of `Spec.problem`. -/
theorem faithful (q : Param) :
    (encoding q).Faithful (IsYes q) (wellFormed q ⊓ problem q) := by
  intro i
  constructor
  · intro h
    refine ⟨@wf_of i q ((encoding q).str i) (fun _ _ => Iff.rfl), inferInstance, ?_⟩
    rwa [read_enc]
  · rintro ⟨_, hF, h⟩
    rwa [read_enc] at h

/-! ### The decoder -/

/-- The decoder: the instance read off a presented structure (on every presentation, as
`Spec.problem` itself reads every finite structure). -/
def decode (S : FinPresentation Lang) : Option Instance :=
  some ((view (fun {_} R x => S.relBool R x)).toInstance S.card)

theorem decode_sound (q : Param) (S : FinPresentation Lang) (i : Instance) (hi : i ∈ decode S) :
    IsYes q i ↔ problem q (Fin S.card) := by
  simp only [decode, Option.mem_def, Option.some.injEq] at hi
  subst hi
  have key : ∀ h : Fintype (Fin S.card), @read (Fin S.card) S.str h =
      (@view (Fin S.card) (Fin.fintype S.card) (fun {_} R x => S.relBool R x)).toInstance
        S.card := by
    intro h
    unfold read
    congr 1
    · exact (@Fintype.card_congr _ (Fin S.card) h (Fin.fintype _) (Equiv.refl _)).trans
        (Fintype.card_fin _)
    exact @view_congr _ _ h (Fin.fintype _) (Equiv.refl _) _ _
      fun R x => relOf_eq (fun {_} R x => S.relBool R x) (fun _ _ => Iff.rfl) R x
  constructor
  · intro h
    exact ⟨inferInstance, by rwa [key]⟩
  · rintro ⟨hF, h⟩
    rwa [key] at h

/-- The decoding of well-formed structures into instances, by `Spec.decode`. -/
def decoding (q : Param) : Decoding (L q) (wellFormed q) (IsYes q) (problem q) where
  dec := decode
  sound := decode_sound q
  total := fun _ _ _ => rfl

end Spec

/-- Theorem 3: for each rational `ε > 0`, deciding `(1 + ε) · βs ≤∀^nt βb` for Boolean CQs
`βs`, `βb` is co-RE-hard, on well-formed structures. -/
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.coRE.Hard (Spec.wellFormed q ⊓ Spec.problem q)
