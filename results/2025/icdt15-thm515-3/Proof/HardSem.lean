import Proof.CQ
import DescriptiveComplexity.Problems.Qbf

/-!
# The semantic half of the hardness reduction

From a `∀∃` quantified Boolean formula (a structure of `Language.qbf 2`) we build
an instance of `⪯^edit-dist`-repair verification with the empty Boolean query
`q∅`, one positive example `e⁺`, one negative example `e⁻`, and a candidate
`q'`, and prove that it is a yes-instance exactly when the formula is true.

* `e⁺` has a hub `h`, one value `w_c` per clause `c`, two values `z_v`, `y_v` per
  variable, and the facts `Cl_c(h, w_c)`, `Occ_{c,v}(w_c, z_v, y_v)` (for `v`
  occurring in `c`), `T_x(h, z_x)`, `F_x(h, z_x)` (for `x` in the first,
  universal, block) and `Z(h)`. All relation symbols are pairwise distinct.
* `e⁻` is the disjoint union of a *core* part encoding the clauses, and of one
  copy of `e⁺` minus `Cl_c`, minus `Occ_{c,v}`, or minus both `T_x` and `F_x`,
  for each clause, occurrence, and universal variable.
* `q'` consists of `Cl_c`, `Occ_{c,v}`, `F_x` and `Z(h)`.

The edit distance from `q∅` is the size of a core, `q'` has size `d + 1`, and a
fitting CQ with a core of size at most `d` exists iff some assignment of the
universal variables falsifies the formula for every assignment of the
existential ones.
-/

open FirstOrder Language Structure Problem

set_option linter.unusedSectionVars false

namespace PF

namespace Hard

/-! ### Keys -/

/-- The removable items: a clause, an occurrence, a universal variable. -/
inductive IK (A : Type) | cl (c : A) | oc (c v : A) | xx (x : A)
  deriving DecidableEq, Fintype

/-- The values of `e⁺` (and of `q'`). -/
inductive PK (A : Type) | h | w (c : A) | z (v : A) | y (v : A)
  deriving DecidableEq, Fintype

/-- All values. -/
inductive VK (A : Type) | pos (k : PK A) | eta | zero | one | om (c v : A) (s : Bool)
  | cp (i : IK A) (k : PK A)
  deriving DecidableEq, Fintype

/-- The relation symbols, which are also the skeletons of the facts of `e⁺`. -/
inductive SK (A : Type) | cl (c : A) | oc (c v : A) | t (x : A) | f (x : A) | zz
  deriving DecidableEq, Fintype

/-- Injective names for values and relation symbols. -/
structure Naming (A : Type) where
  nv : VK A → ℕ
  ns : SK A → ℕ
  nv_inj : Function.Injective nv
  ns_inj : Function.Injective ns

variable {A : Type}

/-- The arguments of the fact of `e⁺` with a given skeleton. -/
def argsOf : SK A → List (PK A)
  | .cl c => [.h, .w c]
  | .oc c v => [.w c, .z v, .y v]
  | .t x => [.h, .z x]
  | .f x => [.h, .z x]
  | .zz => [.h]

/-- The fact with skeleton `φ` with the values named by `g`. -/
def atomOf (N : Naming A) (g : PK A → ℕ) (φ : SK A) : Atom := ⟨N.ns φ, (argsOf φ).map g⟩

/-- The removed skeletons of the copy for an item. -/
def removed : IK A → SK A → Prop
  | .cl c, φ => φ = .cl c
  | .oc c v, φ => φ = .oc c v
  | .xx x, φ => φ = .t x ∨ φ = .f x

/-- The Boolean value of a truth value. -/
def bitK : Bool → VK A
  | true => .one
  | false => .zero

section Structure

variable [(Language.qbf 2).Structure A]

/-- `c` is a clause. -/
def isCl (c : A) : Prop := RelMap (qbfIsClause (k := 2)) ![c]
/-- `v` occurs positively in `c`. -/
def posIn (c v : A) : Prop := RelMap (qbfPosIn (k := 2)) ![c, v]
/-- `v` occurs negatively in `c`. -/
def negIn (c v : A) : Prop := RelMap (qbfNegIn (k := 2)) ![c, v]
/-- `x` is in the universal block. -/
def inX (x : A) : Prop := RelMap (qbfBlock (k := 2) 0) ![x]
/-- `x` is in the existential block. -/
def inY (x : A) : Prop := RelMap (qbfBlock (k := 2) 1) ![x]
/-- `v` occurs in the clause `c`. -/
def occ (c v : A) : Prop := isCl c ∧ (posIn c v ∨ negIn c v)
/-- The literal `(v, s)` occurs in the clause `c`. -/
def lit (c v : A) (s : Bool) : Prop := isCl c ∧ (if s then posIn c v else negIn c v)

/-- The skeletons of the facts of `e⁺`. -/
def validSk : SK A → Prop
  | .cl c => isCl c
  | .oc c v => occ c v
  | .t x => inX x
  | .f x => inX x
  | .zz => True

/-- The items with a copy in `e⁻`. -/
def validI : IK A → Prop
  | .cl c => isCl c
  | .oc c v => occ c v
  | .xx x => inX x

/-- The required skeletons: clauses and occurrences. -/
def reqSk : SK A → Prop
  | .cl c => isCl c
  | .oc c v => occ c v
  | _ => False

/-- The skeletons of the candidate `q'`. -/
def candSk : SK A → Prop
  | .cl c => isCl c
  | .oc c v => occ c v
  | .t _ => False
  | .f x => inX x
  | .zz => True

/-- The value of a variable given its universal and existential bits. -/
def valB (v : A) (a b : Bool) : Prop := (inX v ∧ a = true) ∨ (inY v ∧ b = true)

open Classical in
/-- The facts of the positive example. -/
noncomputable def ePos [Fintype A] (N : Naming A) : Finset Atom :=
  (Finset.univ.filter validSk).image (atomOf N (N.nv ∘ VK.pos))

/-- The core facts of the negative example. -/
def coreFact (N : Naming A) (a : Atom) : Prop :=
  (∃ c v s, lit c v s ∧ a = ⟨N.ns (.cl c), [N.nv .eta, N.nv (.om c v s)]⟩) ∨
  (∃ x, inX x ∧ a = ⟨N.ns (.t x), [N.nv .eta, N.nv .one]⟩) ∨
  (∃ x, inX x ∧ a = ⟨N.ns (.f x), [N.nv .eta, N.nv .zero]⟩) ∨
  (∃ c v u s a' b', occ c v ∧ lit c u s ∧ (u = v → (valB v a' b' ↔ s = true)) ∧
      a = ⟨N.ns (.oc c v), [N.nv (.om c u s), N.nv (bitK a'), N.nv (bitK b')]⟩)

/-- The copy facts of the negative example. -/
def copyFact (N : Naming A) (a : Atom) : Prop :=
  ∃ ι φ, validI ι ∧ validSk φ ∧ ¬ removed ι φ ∧ a = atomOf N (N.nv ∘ VK.cp ι) φ

/-- The facts of the negative example. -/
def negFact (N : Naming A) (a : Atom) : Prop := coreFact N a ∨ copyFact N a

open Classical in
/-- The candidate's facts. -/
noncomputable def eCand [Fintype A] (N : Naming A) : Finset Atom :=
  (Finset.univ.filter candSk).image (atomOf N (N.nv ∘ VK.pos))

/-! ### Basic facts -/

variable (N : Naming A)

theorem atomOf_rename (g : PK A → ℕ) (f : ℕ → ℕ) (φ : SK A) :
    (atomOf N g φ).rename f = atomOf N (f ∘ g) φ := by
  simp [atomOf, Atom.rename, List.map_map]

theorem atomOf_inj {g g' : PK A → ℕ} {φ φ' : SK A} (h : atomOf N g φ = atomOf N g' φ') :
    φ = φ' :=
  N.ns_inj (congrArg Atom.rel h)

theorem atomOf_injective (g : PK A → ℕ) : Function.Injective (atomOf N g) :=
  fun _ _ h => atomOf_inj N h

theorem nv_pos_injective : Function.Injective (N.nv ∘ VK.pos : PK A → ℕ) :=
  N.nv_inj.comp fun _ _ h => by cases h; rfl

/-- A map on names defined on the values of `e⁺`. -/
noncomputable def extendPos (F : PK A → ℕ) : ℕ → ℕ :=
  Function.extend (N.nv ∘ VK.pos) F id

theorem extendPos_apply (F : PK A → ℕ) (k : PK A) : extendPos N F (N.nv (.pos k)) = F k :=
  (nv_pos_injective N).extend_apply F id k

theorem extendPos_comp (F : PK A → ℕ) : extendPos N F ∘ (N.nv ∘ VK.pos) = F :=
  funext fun k => extendPos_apply N F k

theorem nv_ne {a b : VK A} (h : a ≠ b) : N.nv a ≠ N.nv b := fun h' => h (N.nv_inj h')

theorem atom_mk_eq {r r' : ℕ} {l l' : List ℕ} : (⟨r, l⟩ : Atom) = ⟨r', l'⟩ ↔ r = r' ∧ l = l' := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-! ### Decoding the facts of the negative example by their symbol -/

theorem neg_cl {c : A} {args : List ℕ} (h : negFact N ⟨N.ns (.cl c), args⟩) :
    (∃ v s, lit c v s ∧ args = [N.nv .eta, N.nv (.om c v s)]) ∨
      (∃ ι, validI ι ∧ ι ≠ .cl c ∧ args = [N.nv (.cp ι .h), N.nv (.cp ι (.w c))]) := by
  rcases h with h | h
  · rcases h with ⟨c', v, s, hl, he⟩ | ⟨x, -, he⟩ | ⟨x, -, he⟩ | ⟨c', v, u, s, a', b', -, -, -, he⟩
    · rw [atom_mk_eq] at he
      have := N.ns_inj he.1; cases this
      exact Or.inl ⟨v, s, hl, he.2⟩
    all_goals (rw [atom_mk_eq] at he; exact absurd (N.ns_inj he.1) (by simp))
  · obtain ⟨ι, φ, hι, -, hr, he⟩ := h
    simp only [atomOf, atom_mk_eq] at he
    have := N.ns_inj he.1; subst this
    refine Or.inr ⟨ι, hι, ?_, by simpa [argsOf] using he.2⟩
    rintro rfl; exact hr rfl

theorem neg_oc {c v : A} {args : List ℕ} (h : negFact N ⟨N.ns (.oc c v), args⟩) :
    (∃ u s a' b', lit c u s ∧ (u = v → (valB v a' b' ↔ s = true)) ∧
        args = [N.nv (.om c u s), N.nv (bitK a'), N.nv (bitK b')]) ∨
      (∃ ι, validI ι ∧ ι ≠ .oc c v ∧
        args = [N.nv (.cp ι (.w c)), N.nv (.cp ι (.z v)), N.nv (.cp ι (.y v))]) := by
  rcases h with h | h
  · rcases h with ⟨c', v', s, -, he⟩ | ⟨x, -, he⟩ | ⟨x, -, he⟩ |
        ⟨c', v', u, s, a', b', -, hl, hv, he⟩
    · rw [atom_mk_eq] at he; exact absurd (N.ns_inj he.1) (by simp)
    · rw [atom_mk_eq] at he; exact absurd (N.ns_inj he.1) (by simp)
    · rw [atom_mk_eq] at he; exact absurd (N.ns_inj he.1) (by simp)
    · rw [atom_mk_eq] at he
      have := N.ns_inj he.1
      simp only [SK.oc.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      exact Or.inl ⟨u, s, a', b', hl, hv, he.2⟩
  · obtain ⟨ι, φ, hι, -, hr, he⟩ := h
    simp only [atomOf, atom_mk_eq] at he
    have := N.ns_inj he.1; subst this
    refine Or.inr ⟨ι, hι, ?_, by simpa [argsOf] using he.2⟩
    rintro rfl; exact hr rfl

theorem neg_t {x : A} {args : List ℕ} (h : negFact N ⟨N.ns (.t x), args⟩) :
    args = [N.nv .eta, N.nv .one] ∨
      (∃ ι, validI ι ∧ ι ≠ .xx x ∧ args = [N.nv (.cp ι .h), N.nv (.cp ι (.z x))]) := by
  rcases h with h | h
  · rcases h with ⟨c', v', s, -, he⟩ | ⟨x', -, he⟩ | ⟨x', -, he⟩ |
        ⟨c', v', u, s, a', b', -, -, -, he⟩
    · rw [atom_mk_eq] at he; exact absurd (N.ns_inj he.1) (by simp)
    · rw [atom_mk_eq] at he
      exact Or.inl he.2
    · rw [atom_mk_eq] at he; exact absurd (N.ns_inj he.1) (by simp)
    · rw [atom_mk_eq] at he; exact absurd (N.ns_inj he.1) (by simp)
  · obtain ⟨ι, φ, hι, -, hr, he⟩ := h
    simp only [atomOf, atom_mk_eq] at he
    have := N.ns_inj he.1; subst this
    refine Or.inr ⟨ι, hι, ?_, by simpa [argsOf] using he.2⟩
    rintro rfl; exact hr (Or.inl rfl)

theorem neg_f {x : A} {args : List ℕ} (h : negFact N ⟨N.ns (.f x), args⟩) :
    args = [N.nv .eta, N.nv .zero] ∨
      (∃ ι, validI ι ∧ ι ≠ .xx x ∧ args = [N.nv (.cp ι .h), N.nv (.cp ι (.z x))]) := by
  rcases h with h | h
  · rcases h with ⟨c', v', s, -, he⟩ | ⟨x', -, he⟩ | ⟨x', -, he⟩ |
        ⟨c', v', u, s, a', b', -, -, -, he⟩
    · rw [atom_mk_eq] at he; exact absurd (N.ns_inj he.1) (by simp)
    · rw [atom_mk_eq] at he; exact absurd (N.ns_inj he.1) (by simp)
    · rw [atom_mk_eq] at he
      exact Or.inl he.2
    · rw [atom_mk_eq] at he; exact absurd (N.ns_inj he.1) (by simp)
  · obtain ⟨ι, φ, hι, -, hr, he⟩ := h
    simp only [atomOf, atom_mk_eq] at he
    have := N.ns_inj he.1; subst this
    refine Or.inr ⟨ι, hι, ?_, by simpa [argsOf] using he.2⟩
    rintro rfl; exact hr (Or.inr rfl)

theorem neg_zz {args : List ℕ} (h : negFact N ⟨N.ns .zz, args⟩) :
    ∃ ι, validI ι ∧ args = [N.nv (.cp ι .h)] := by
  rcases h with h | h
  · rcases h with ⟨c', v', s, -, he⟩ | ⟨x', -, he⟩ | ⟨x', -, he⟩ |
        ⟨c', v', u, s, a', b', -, -, -, he⟩ <;>
    (rw [atom_mk_eq] at he; exact absurd (N.ns_inj he.1) (by simp))
  · obtain ⟨ι, φ, hι, -, hr, he⟩ := h
    simp only [atomOf, atom_mk_eq] at he
    have := N.ns_inj he.1; subst this
    exact ⟨ι, hι, by simpa [argsOf] using he.2⟩

/-! ### Homomorphisms into the negative example -/

/-- The naming of the values of `e⁺`. -/
abbrev P : PK A → ℕ := N.nv ∘ VK.pos

theorem img_mem {S En : Finset Atom} {g : ℕ → ℕ} (hg : ∀ a ∈ S, a.rename g ∈ En)
    (hEn : ∀ a, a ∈ En ↔ negFact N a) {φ : SK A} (hφ : atomOf N (P N) φ ∈ S) :
    negFact N ⟨N.ns φ, (argsOf φ).map (g ∘ P N)⟩ := by
  have := (hEn _).mp (hg _ hφ)
  rwa [atomOf_rename] at this

/-- **The hub is mapped to `η`** by every homomorphism into `e⁻` of a set of
facts of `e⁺` containing every clause and occurrence fact and a choice fact
for each universal variable. -/
theorem hub_eta {S En : Finset Atom} (hEn : ∀ a, a ∈ En ↔ negFact N a)
    (hcl : ∀ c, isCl c → atomOf N (P N) (.cl c) ∈ S)
    (hoc : ∀ c v, occ c v → atomOf N (P N) (.oc c v) ∈ S)
    (hx : ∀ x, inX x → atomOf N (P N) (.t x) ∈ S ∨ atomOf N (P N) (.f x) ∈ S)
    {g : ℕ → ℕ} (hg : ∀ a ∈ S, a.rename g ∈ En)
    (h0 : g (N.nv (.pos .h)) = N.nv .eta ∨ ∃ ι, validI ι ∧ g (N.nv (.pos .h)) = N.nv (.cp ι .h)) :
    g (N.nv (.pos .h)) = N.nv .eta := by
  rcases h0 with h0 | ⟨ι, hι, h0⟩
  · exact h0
  exfalso
  cases ι with
  | cl c =>
    have := neg_cl N (img_mem N hg hEn (hcl c hι))
    simp only [argsOf, List.map_cons, List.map_nil, Function.comp, List.cons.injEq,
      and_true] at this
    rcases this with ⟨v, s, -, h1, -⟩ | ⟨ι', -, hne, h1, -⟩
    · rw [h0] at h1; exact nv_ne N (by simp) h1
    · rw [h0] at h1
      have := N.nv_inj h1; simp only [VK.cp.injEq] at this
      exact hne this.1.symm
  | oc c v =>
    have hc : isCl c := hι.1
    have := neg_cl N (img_mem N hg hEn (hcl c hc))
    simp only [argsOf, List.map_cons, List.map_nil, Function.comp, List.cons.injEq,
      and_true] at this
    rcases this with ⟨v', s, -, h1, -⟩ | ⟨ι', -, -, h1, h2⟩
    · rw [h0] at h1; exact nv_ne N (by simp) h1
    · rw [h0] at h1
      have := N.nv_inj h1; simp only [VK.cp.injEq] at this
      obtain ⟨rfl, -⟩ := this
      have := neg_oc N (img_mem N hg hEn (hoc c v hι))
      simp only [argsOf, List.map_cons, List.map_nil, Function.comp, List.cons.injEq,
        and_true] at this
      rcases this with ⟨u, s, a', b', -, -, h3, -⟩ | ⟨ι'', -, hne, h3, -⟩
      · rw [h2] at h3; exact nv_ne N (by simp) h3
      · rw [h2] at h3
        have := N.nv_inj h3; simp only [VK.cp.injEq] at this
        exact hne this.1.symm
  | xx x =>
    rcases hx x hι with hm | hm
    · have := neg_t N (img_mem N hg hEn hm)
      simp only [argsOf, List.map_cons, List.map_nil, Function.comp, List.cons.injEq,
        and_true] at this
      rcases this with ⟨h1, -⟩ | ⟨ι', -, hne, h1, -⟩
      · rw [h0] at h1; exact nv_ne N (by simp) h1
      · rw [h0] at h1
        have := N.nv_inj h1; simp only [VK.cp.injEq] at this
        exact hne this.1.symm
    · have := neg_f N (img_mem N hg hEn hm)
      simp only [argsOf, List.map_cons, List.map_nil, Function.comp, List.cons.injEq,
        and_true] at this
      rcases this with ⟨h1, -⟩ | ⟨ι', -, hne, h1, -⟩
      · rw [h0] at h1; exact nv_ne N (by simp) h1
      · rw [h0] at h1
        have := N.nv_inj h1; simp only [VK.cp.injEq] at this
        exact hne this.1.symm

/-- Where a fact with the hub in first position can go. -/
theorem hub_cases {S En : Finset Atom} (hEn : ∀ a, a ∈ En ↔ negFact N a)
    {g : ℕ → ℕ} (hg : ∀ a ∈ S, a.rename g ∈ En) {φ : SK A}
    (hφ : atomOf N (P N) φ ∈ S) (hφh : (argsOf φ).head? = some .h) :
    g (N.nv (.pos .h)) = N.nv .eta ∨ ∃ ι, validI ι ∧ g (N.nv (.pos .h)) = N.nv (.cp ι .h) := by
  have hm := img_mem N hg hEn hφ
  cases φ with
  | cl c =>
    rcases neg_cl N hm with ⟨v, s, -, h1⟩ | ⟨ι, hι, -, h1⟩ <;>
      simp only [argsOf, List.map_cons, List.map_nil, Function.comp, List.cons.injEq,
        and_true] at h1
    · exact Or.inl h1.1
    · exact Or.inr ⟨ι, hι, h1.1⟩
  | oc c v => simp [argsOf] at hφh
  | t x =>
    rcases neg_t N hm with h1 | ⟨ι, hι, -, h1⟩ <;>
      simp only [argsOf, List.map_cons, List.map_nil, Function.comp, List.cons.injEq,
        and_true] at h1
    · exact Or.inl h1.1
    · exact Or.inr ⟨ι, hι, h1.1⟩
  | f x =>
    rcases neg_f N hm with h1 | ⟨ι, hι, -, h1⟩ <;>
      simp only [argsOf, List.map_cons, List.map_nil, Function.comp, List.cons.injEq,
        and_true] at h1
    · exact Or.inl h1.1
    · exact Or.inr ⟨ι, hι, h1.1⟩
  | zz =>
    obtain ⟨ι, hι, h1⟩ := neg_zz N hm
    simp only [argsOf, List.map_cons, List.map_nil, Function.comp, List.cons.injEq,
      and_true] at h1
    exact Or.inr ⟨ι, hι, h1⟩

/-! ### Escaping into a copy -/

theorem escape {S En : Finset Atom} (hEn : ∀ a, a ∈ En ↔ negFact N a)
    (hS : ∀ a ∈ S, ∃ φ, validSk φ ∧ a = atomOf N (P N) φ) {ι : IK A} (hι : validI ι)
    (hrem : ∀ φ, atomOf N (P N) φ ∈ S → ¬ removed ι φ) :
    ∃ g : ℕ → ℕ, ∀ a ∈ S, a.rename g ∈ En := by
  refine ⟨extendPos N (N.nv ∘ VK.cp ι), fun a ha => ?_⟩
  obtain ⟨φ, hφ, rfl⟩ := hS a ha
  have hc : extendPos N (N.nv ∘ VK.cp ι) ∘ P N = N.nv ∘ VK.cp ι := extendPos_comp N _
  rw [hEn, atomOf_rename, hc]
  exact Or.inr ⟨ι, φ, hι, hφ, hrem φ ha, rfl⟩

/-! ### Assignments and homomorphisms -/

/-- The skeletons of the facts of `S_α`: all clauses and occurrences, and the
choice fact of each universal variable given by `α`. -/
def αSk (α : A → Prop) : SK A → Prop
  | .cl c => isCl c
  | .oc c v => occ c v
  | .t x => inX x ∧ α x
  | .f x => inX x ∧ ¬ α x
  | .zz => False

theorem qbfVal_iff (α ν : A → Prop) (x : A) :
    DescriptiveComplexity.qbfVal (k := 2) ![α, ν] x ↔ (inX x ∧ α x) ∨ (inY x ∧ ν x) := by
  simp only [DescriptiveComplexity.qbfVal, Fin.exists_fin_two, inX, inY]
  rfl

theorem cnfSat_iff (α ν : A → Prop) :
    DescriptiveComplexity.CnfSat (k := 2) ![α, ν] ↔
      ∀ c, isCl c → ∃ u s, lit c u s ∧ ((inX u ∧ α u) ∨ (inY u ∧ ν u) ↔ s = true) := by
  simp only [DescriptiveComplexity.CnfSat, DescriptiveComplexity.CnfSatWith, qbfVal_iff,
    Bool.false_eq_true, ite_false]
  refine forall_congr' fun c => ⟨fun h hc => ?_, fun h hc => ?_⟩
  · obtain ⟨u, ⟨hp, hv⟩ | ⟨hn, hv⟩⟩ := h hc
    · exact ⟨u, true, ⟨hc, by simpa [lit, posIn] using hp⟩, by simpa using hv⟩
    · exact ⟨u, false, ⟨hc, by simpa [lit, negIn] using hn⟩, by simpa using hv⟩
  · obtain ⟨u, s, ⟨-, hl⟩, hv⟩ := h hc
    cases s
    · exact ⟨u, Or.inr ⟨by simpa [negIn] using hl, by simpa using hv⟩⟩
    · exact ⟨u, Or.inl ⟨by simpa [posIn] using hl, by simpa using hv⟩⟩

open Classical in
theorem hom_of_sat {En : Finset Atom} (hEn : ∀ a, a ∈ En ↔ negFact N a) (α ν : A → Prop)
    (hsat : DescriptiveComplexity.CnfSat (k := 2) ![α, ν]) :
    ∃ g : ℕ → ℕ, ∀ φ, αSk α φ → (atomOf N (P N) φ).rename g ∈ En := by
  rw [cnfSat_iff] at hsat
  let W : A → VK A := fun c =>
    if hc : isCl c then .om c (hsat c hc).choose (hsat c hc).choose_spec.choose else .eta
  have hW : ∀ c (hc : isCl c), ∃ u s, lit c u s ∧ ((inX u ∧ α u) ∨ (inY u ∧ ν u) ↔ s = true) ∧
      W c = .om c u s := by
    intro c hc
    refine ⟨_, _, (hsat c hc).choose_spec.choose_spec.1, (hsat c hc).choose_spec.choose_spec.2, ?_⟩
    simp [W, hc]
  let F : PK A → ℕ
    | .h => N.nv .eta
    | .w c => N.nv (W c)
    | .z v => N.nv (bitK (decide (α v)))
    | .y v => N.nv (bitK (decide (ν v)))
  refine ⟨extendPos N F, fun φ hφ => ?_⟩
  rw [hEn, atomOf_rename, P, extendPos_comp]
  left
  cases φ with
  | cl c =>
    obtain ⟨u, s, hl, -, hw⟩ := hW c hφ
    exact Or.inl ⟨c, u, s, hl, by simp [atomOf, argsOf, F, hw]⟩
  | oc c v =>
    obtain ⟨u, s, hl, hv, hw⟩ := hW c hφ.1
    refine Or.inr (Or.inr (Or.inr ⟨c, v, u, s, decide (α v), decide (ν v), hφ, hl, ?_, ?_⟩))
    · rintro rfl
      rw [← hv]; simp [valB]
    · simp [atomOf, argsOf, F, hw]
  | t x =>
    exact Or.inr (Or.inl ⟨x, hφ.1, by simp [atomOf, argsOf, F, hφ.2, bitK]⟩)
  | f x =>
    exact Or.inr (Or.inr (Or.inl ⟨x, hφ.1, by simp [atomOf, argsOf, F, hφ.2, bitK]⟩))
  | zz => exact hφ.elim

theorem bitK_eq_one (b : Bool) : (bitK b : VK A) = .one ↔ b = true := by
  cases b <;> simp [bitK]

theorem bitK_eq_zero (b : Bool) : (bitK b : VK A) = .zero ↔ b = false := by
  cases b <;> simp [bitK]

theorem sat_of_hom [Fintype A] {En : Finset Atom} (hEn : ∀ a, a ∈ En ↔ negFact N a) (α : A → Prop)
    {g : ℕ → ℕ} (hg : ∀ φ, αSk α φ → (atomOf N (P N) φ).rename g ∈ En) :
    ∃ ν : A → Prop, DescriptiveComplexity.CnfSat (k := 2) ![α, ν] := by
  classical
  let S : Finset Atom := (Finset.univ.filter (αSk α)).image (atomOf N (P N))
  have hS : ∀ φ, αSk α φ → atomOf N (P N) φ ∈ S := fun φ hφ =>
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ⟩)
  have hg' : ∀ a ∈ S, a.rename g ∈ En := by
    intro a ha
    obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp ha
    exact hg φ (Finset.mem_filter.mp hφ).2
  refine ⟨fun v => g (N.nv (.pos (.y v))) = N.nv .one, ?_⟩
  rw [cnfSat_iff]
  intro c hc
  have hh : g (N.nv (.pos .h)) = N.nv .eta := by
    refine hub_eta N hEn (fun c hc => hS _ hc) (fun c v hcv => hS _ hcv) (fun x hx => ?_) hg'
      (hub_cases N hEn hg' (hS (.cl c) hc) rfl)
    by_cases hα : α x
    · exact Or.inl (hS (.t x) ⟨hx, hα⟩)
    · exact Or.inr (hS (.f x) ⟨hx, hα⟩)
  have h1 := neg_cl N (img_mem N hg' hEn (hS (.cl c) hc))
  simp only [argsOf, List.map_cons, List.map_nil, Function.comp, List.cons.injEq,
    and_true, hh] at h1
  rcases h1 with ⟨u, s, hl, -, h1⟩ | ⟨ι, -, -, h1, -⟩
  swap
  · exact absurd h1 (nv_ne N (by simp))
  have hoc : occ c u := ⟨hc, by cases s <;> simp_all [lit]⟩
  have h2 := neg_oc N (img_mem N hg' hEn (hS (.oc c u) hoc))
  simp only [argsOf, List.map_cons, List.map_nil, Function.comp, List.cons.injEq,
    and_true, h1] at h2
  rcases h2 with ⟨u', s', a', b', -, hv, h2, h3, h4⟩ | ⟨ι, -, -, h2, -⟩
  swap
  · exact absurd h2 (nv_ne N (by simp))
  have := N.nv_inj h2
  simp only [VK.om.injEq, true_and] at this
  obtain ⟨hu, hs⟩ := this
  subst hu hs
  refine ⟨u, s, hl, ?_⟩
  rw [← hv rfl, valB]
  have hy : g (N.nv (VK.pos (PK.y u))) = N.nv .one ↔ b' = true := by
    rw [h4]; exact N.nv_inj.eq_iff.trans (bitK_eq_one b')
  have hx : inX u → (α u ↔ a' = true) := by
    intro hx
    by_cases hα : α u
    · have h5 := neg_t N (img_mem N hg' hEn (hS (.t u) ⟨hx, hα⟩))
      simp only [argsOf, List.map_cons, List.map_nil, Function.comp, List.cons.injEq,
        and_true, hh] at h5
      rcases h5 with h5 | ⟨ι, -, -, h5, -⟩
      · rw [h3] at h5
        exact ⟨fun _ => (bitK_eq_one a').mp (N.nv_inj h5.2), fun _ => hα⟩
      · exact absurd h5 (nv_ne N (by simp))
    · have h5 := neg_f N (img_mem N hg' hEn (hS (.f u) ⟨hx, hα⟩))
      simp only [argsOf, List.map_cons, List.map_nil, Function.comp, List.cons.injEq,
        and_true, hh] at h5
      rcases h5 with h5 | ⟨ι, -, -, h5, -⟩
      · rw [h3] at h5
        have := (bitK_eq_zero a').mp (N.nv_inj h5.2)
        simp [hα, this]
      · exact absurd h5 (nv_ne N (by simp))
  constructor
  · rintro (⟨hX, hα⟩ | ⟨hY, hν⟩)
    · exact Or.inl ⟨hX, (hx hX).mp hα⟩
    · exact Or.inr ⟨hY, hy.mp hν⟩
  · rintro (⟨hX, ha⟩ | ⟨hY, hb⟩)
    · exact Or.inl ⟨hX, (hx hX).mpr ha⟩
    · exact Or.inr ⟨hY, hy.mpr hb⟩

/-! ### Counting -/

section Count

variable [Fintype A]

open Classical in
/-- A set of skeletons, as a finset. -/
noncomputable def skSet (p : SK A → Prop) : Finset (SK A) := Finset.univ.filter p

/-- The facts of `e⁺` with the given skeletons. -/
noncomputable def atomsP (Φ : Finset (SK A)) : Finset Atom := Φ.image (atomOf N (P N))

theorem mem_skSet {p : SK A → Prop} {φ : SK A} : φ ∈ skSet p ↔ p φ := by
  simp [skSet]

theorem mem_atomsP {Φ : Finset (SK A)} {a : Atom} : a ∈ atomsP N Φ ↔ ∃ φ ∈ Φ, atomOf N (P N) φ = a := by
  simp [atomsP]

theorem card_atomsP (Φ : Finset (SK A)) : (atomsP N Φ).card = Φ.card :=
  Finset.card_image_of_injective _ (atomOf_injective N _)

/-- The budget `d`: the size of the candidate minus one. -/
noncomputable def dd : ℕ := (skSet (candSk (A := A))).card - 1

/-- Exchanging a `T` skeleton for the corresponding `F` skeleton. -/
def swapT : SK A → SK A
  | .t x => .f x
  | φ => φ

theorem card_alpha (α : A → Prop) : (skSet (αSk α)).card = dd (A := A) := by
  classical
  have hzz : (SK.zz : SK A) ∈ skSet (candSk (A := A)) := mem_skSet.mpr trivial
  have h1 : (skSet (αSk α)).card = ((skSet (candSk (A := A))).erase .zz).card := by
    apply Finset.card_nbij swapT
    · intro φ hφ
      rw [Finset.mem_coe, mem_skSet] at hφ
      rw [Finset.mem_coe, Finset.mem_erase, mem_skSet]
      cases φ with
      | cl c => exact ⟨by simp [swapT], hφ⟩
      | oc c v => exact ⟨by simp [swapT], hφ⟩
      | t x => exact ⟨by simp [swapT], hφ.1⟩
      | f x => exact ⟨by simp [swapT], hφ.1⟩
      | zz => exact hφ.elim
    · intro φ hφ ψ hψ h
      rw [Finset.mem_coe, mem_skSet] at hφ hψ
      cases φ <;> cases ψ <;> simp_all [swapT, αSk]
    · intro ψ hψ
      rw [Finset.mem_coe, Finset.mem_erase, mem_skSet] at hψ
      obtain ⟨hne, hψ⟩ := hψ
      cases ψ with
      | cl c => exact ⟨.cl c, by rw [Finset.mem_coe, mem_skSet]; exact hψ, rfl⟩
      | oc c v => exact ⟨.oc c v, by rw [Finset.mem_coe, mem_skSet]; exact hψ, rfl⟩
      | t x => exact hψ.elim
      | f x =>
        by_cases hα : α x
        · exact ⟨.t x, by rw [Finset.mem_coe, mem_skSet]; exact ⟨hψ, hα⟩, rfl⟩
        · exact ⟨.f x, by rw [Finset.mem_coe, mem_skSet]; exact ⟨hψ, hα⟩, rfl⟩
      | zz => exact absurd rfl hne
  rw [h1, Finset.card_erase_of_mem hzz, dd]

theorem dd_succ : (skSet (candSk (A := A))).card = dd (A := A) + 1 := by
  have : (SK.zz : SK A) ∈ skSet (candSk (A := A)) := mem_skSet.mpr trivial
  have := Finset.card_pos.mpr ⟨_, this⟩
  rw [dd]; omega

/-- **Small sets of facts of `e⁺` that do not map into `e⁻`** are exactly the
`S_α`. -/
theorem structure_of_noHom {S En : Finset Atom} (hEn : ∀ a, a ∈ En ↔ negFact N a)
    (hS : ∀ a ∈ S, ∃ φ, validSk φ ∧ a = atomOf N (P N) φ) (hcard : S.card ≤ dd (A := A))
    (hno : ¬ ∃ g : ℕ → ℕ, ∀ a ∈ S, a.rename g ∈ En) :
    ∃ α : A → Prop, S = atomsP N (skSet (αSk α)) := by
  refine ⟨fun x => atomOf N (P N) (.t x) ∈ S, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    obtain ⟨φ, hφ, rfl⟩ := (mem_atomsP N).mp ha
    rw [mem_skSet] at hφ
    by_contra hnot
    apply hno
    cases φ with
    | cl c =>
      refine escape N hEn hS (ι := .cl c) hφ fun ψ hψ hr => hnot ?_
      simp only [removed] at hr; subst hr; exact hψ
    | oc c v =>
      refine escape N hEn hS (ι := .oc c v) hφ fun ψ hψ hr => hnot ?_
      simp only [removed] at hr; subst hr; exact hψ
    | t x => exact absurd hφ.2 hnot
    | f x =>
      refine escape N hEn hS (ι := .xx x) hφ.1 fun ψ hψ hr => ?_
      simp only [removed] at hr
      rcases hr with rfl | rfl
      · exact hφ.2 hψ
      · exact hnot hψ
    | zz => exact hφ.elim
  · rw [card_atomsP, card_alpha]; exact hcard

theorem αSk_valid {α : A → Prop} {φ : SK A} (h : αSk α φ) : validSk φ := by
  cases φ with
  | cl c => exact h
  | oc c v => exact h
  | t x => exact h.1
  | f x => exact h.1
  | zz => exact h.elim

theorem candSk_valid {φ : SK A} (h : candSk φ) : validSk φ := by
  cases φ with
  | cl c => exact h
  | oc c v => exact h
  | t x => exact h.elim
  | f x => exact h
  | zz => trivial

theorem QBFPi_iff : DescriptiveComplexity.QBFPi 2 A ↔
    ∀ ν0 : A → Prop, ∃ ν1 : A → Prop, DescriptiveComplexity.CnfSat (k := 2) ![ν0, ν1] := by
  simp only [DescriptiveComplexity.QBFPi, DescriptiveComplexity.QbfProblem,
    DescriptiveComplexity.altQuant, DescriptiveComplexity.QbfMatrix]
  show (∀ ν0 : A → Prop, ∃ ν1 : A → Prop,
    DescriptiveComplexity.CnfSat (Fin.cons ν0 (Fin.cons ν1 Fin.elim0))) ↔ _
  apply forall_congr'; intro ν0; apply exists_congr; intro ν1
  apply iff_of_eq; congr 1

theorem answers_nil {p : CQ} (hp : p.head = []) (I : Finset Atom) :
    Answers p I [] ↔ ∃ g : ℕ → ℕ, ∀ a ∈ p.body, a.rename g ∈ I := by
  simp [Answers, hp]

/-- **The semantic correctness of the reduction.** -/
theorem isYes_iff (x : Instance) (hq : x.query = qEmpty) (hch : x.candidate.head = [])
    (hcb : ∀ a, a ∈ x.candidate.body ↔ ∃ φ, candSk φ ∧ a = atomOf N (P N) φ)
    (e₁ e₂ : DataExample) (hpos : x.pos = [e₁]) (hneg : x.neg = [e₂])
    (ht₁ : e₁.tuple = []) (ht₂ : e₂.tuple = [])
    (hf₁ : ∀ a, a ∈ e₁.facts ↔ ∃ φ, validSk φ ∧ a = atomOf N (P N) φ)
    (hf₂ : ∀ a, a ∈ e₂.facts ↔ negFact N a) :
    IsYes x ↔ DescriptiveComplexity.QBFPi 2 A := by
  classical
  set Ep := e₁.facts.toFinset with hEpdef
  set En := e₂.facts.toFinset with hEndef
  have hEn : ∀ a, a ∈ En ↔ negFact N a := fun a => by rw [hEndef, List.mem_toFinset, hf₂]
  have hEp : ∀ a, a ∈ Ep ↔ ∃ φ, validSk φ ∧ a = atomOf N (P N) φ := fun a => by
    rw [hEpdef, List.mem_toFinset, hf₁]
  have hfits : ∀ p : CQ, p.head = [] → (Fits p x.pos x.neg ↔
      (∃ g : ℕ → ℕ, ∀ a ∈ p.body, a.rename g ∈ Ep) ∧ ¬ ∃ g : ℕ → ℕ, ∀ a ∈ p.body, a.rename g ∈ En) := by
    intro p hp
    simp only [Fits, hpos, hneg, List.mem_singleton, forall_eq, ht₁, ht₂]
    rw [answers_nil hp, answers_nil hp]
  have hlang : ∀ p : CQ, p.head = [] → (∀ a ∈ p.body, a ∈ Ep) → x.InLanguage p := by
    intro p hp hb
    refine ⟨⟨by simp [hp, hq, qEmpty], by simp [hp], by simp [hp]⟩, fun a ha => Or.inr ?_⟩
    exact ⟨e₁, by simp [hpos], a, by simpa [hEpdef] using hb a ha, rfl⟩
  -- the candidate
  set q' := x.candidate with hq'
  have hbody : q'.body.toFinset = atomsP N (skSet (candSk (A := A))) := by
    ext a; rw [List.mem_toFinset, hcb, mem_atomsP]
    constructor
    · rintro ⟨φ, hφ, rfl⟩; exact ⟨φ, mem_skSet.mpr hφ, rfl⟩
    · rintro ⟨φ, hφ, rfl⟩; exact ⟨φ, mem_skSet.mp hφ, rfl⟩
  have hbody' : ∀ φ, candSk φ → atomOf N (P N) φ ∈ q'.body := fun φ hφ => (hcb _).mpr ⟨φ, hφ, rfl⟩
  have hcand_lang : x.InLanguage q' := hlang q' hch fun a ha => by
    obtain ⟨φ, hφ, rfl⟩ := (hcb a).mp ha
    exact (hEp _).mpr ⟨φ, candSk_valid hφ, rfl⟩
  have hcand_fits : Fits q' x.pos x.neg := by
    rw [hfits q' hch]
    refine ⟨⟨id, fun a ha => ?_⟩, ?_⟩
    · rw [Atom.rename_id']
      obtain ⟨φ, hφ, rfl⟩ := (hcb a).mp ha
      exact (hEp _).mpr ⟨φ, candSk_valid hφ, rfl⟩
    rintro ⟨g, hg⟩
    have hg' : ∀ a ∈ q'.body.toFinset, a.rename g ∈ En := fun a ha => hg a (List.mem_toFinset.mp ha)
    have hmem : ∀ φ, candSk φ → atomOf N (P N) φ ∈ q'.body.toFinset :=
      fun φ hφ => List.mem_toFinset.mpr (hbody' φ hφ)
    have hh := hub_eta N hEn (fun c hc => hmem (.cl c) hc) (fun c v hcv => hmem (.oc c v) hcv)
      (fun x hx => Or.inr (hmem (.f x) hx)) hg' (hub_cases N hEn hg' (hmem .zz trivial) rfl)
    obtain ⟨ι, -, h1⟩ := neg_zz N (img_mem N hg' hEn (hmem .zz trivial))
    simp only [argsOf, List.map_cons, List.map_nil, Function.comp, List.cons.injEq, and_true,
      hh] at h1
    exact nv_ne N (by simp) h1
  -- the edit distance of the candidate
  have hcore_cand : ∀ C₂, IsCoreOf C₂ q' → C₂ = q'.body.toFinset := by
    intro C₂ hC₂
    apply Finset.Subset.antisymm hC₂.1
    obtain ⟨g, -, hg⟩ := hC₂.2.2.1
    intro a ha
    have h1 := hg a ha
    have h2 := hC₂.1 h1
    rw [List.mem_toFinset] at ha h2
    obtain ⟨φ, hφ, rfl⟩ := (hcb a).mp ha
    obtain ⟨φ', hφ', he⟩ := (hcb _).mp h2
    rw [atomOf_rename] at he
    have := atomOf_inj N he; subst this
    have : (atomOf N (P N) φ).rename g = atomOf N (P N) φ := by rw [atomOf_rename]; exact he
    rw [this] at h1; exact h1
  have hdist_cand : editDist qEmpty q' = dd (A := A) + 1 := by
    have hne : (editDistValues qEmpty q').Nonempty := by
      obtain ⟨C, hC⟩ := exists_core q'
      exact ⟨_, (mem_editDistValues_qEmpty hch).mpr ⟨C, hC, rfl⟩⟩
    obtain ⟨C₂, hC₂, he⟩ := (mem_editDistValues_qEmpty hch).mp (editDist_mem hne)
    rw [he, hcore_cand C₂ hC₂, hbody, card_atomsP, dd_succ]
  -- the competitors
  have hcomp : (∃ p, x.InLanguage p ∧ Fits p x.pos x.neg ∧ ProxLT x.query p q') ↔
      ¬ DescriptiveComplexity.QBFPi 2 A := by
    rw [QBFPi_iff]
    constructor
    · rintro ⟨p, hpL, hpF, hlt⟩ hall
      have hph : p.head = [] := List.eq_nil_of_length_eq_zero (by
        have := hpL.1.1; simpa [hq, qEmpty] using this)
      rw [hfits p hph] at hpF
      obtain ⟨⟨f, hf⟩, hno⟩ := hpF
      have hlt' : editDist qEmpty p < dd (A := A) + 1 := by
        have := hlt; simp only [ProxLT, ProxLE, hq] at this; rw [← hdist_cand]; omega
      have hne : (editDistValues qEmpty p).Nonempty :=
        editDistValues_nonempty (by simp [qEmpty]) (by simp [hph]) (by simp [hph, qEmpty])
      obtain ⟨C₂, hC₂, hcard⟩ := (mem_editDistValues_qEmpty hph).mp (editDist_mem hne)
      obtain ⟨c, hc⟩ := hC₂.2.2.1
      let S := C₂.image (Atom.rename f)
      have hS : ∀ a ∈ S, ∃ φ, validSk φ ∧ a = atomOf N (P N) φ := by
        intro a ha
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
        exact (hEp _).mp (hf b (List.mem_toFinset.mp (hC₂.1 hb)))
      have hScard : S.card ≤ dd (A := A) := Finset.card_image_le.trans (by omega)
      have hSno : ¬ ∃ g : ℕ → ℕ, ∀ a ∈ S, a.rename g ∈ En := by
        rintro ⟨g, hg⟩
        apply hno
        refine ⟨g ∘ f ∘ c, fun a ha => ?_⟩
        have h1 : a.rename c ∈ C₂ := hc.2 a (List.mem_toFinset.mpr ha)
        have h2 := hg _ (Finset.mem_image_of_mem (Atom.rename f) h1)
        rwa [Atom.rename_rename, Atom.rename_rename] at h2
      obtain ⟨α, hα⟩ := structure_of_noHom N hEn hS hScard hSno
      obtain ⟨ν, hν⟩ := hall α
      obtain ⟨g, hg⟩ := hom_of_sat N hEn α ν hν
      apply hSno
      refine ⟨g, fun a ha => ?_⟩
      rw [hα, mem_atomsP] at ha
      obtain ⟨φ, hφ, rfl⟩ := ha
      exact hg φ (mem_skSet.mp hφ)
    · intro hnot
      push Not at hnot
      obtain ⟨α, hα⟩ := hnot
      let S := atomsP N (skSet (αSk α))
      let p : CQ := ⟨[], S.toList⟩
      have hpb : ∀ a, a ∈ p.body ↔ a ∈ S := fun a => Finset.mem_toList
      have hSEp : ∀ a ∈ S, a ∈ Ep := by
        intro a ha
        obtain ⟨φ, hφ, rfl⟩ := (mem_atomsP N).mp ha
        exact (hEp _).mpr ⟨φ, αSk_valid (mem_skSet.mp hφ), rfl⟩
      refine ⟨p, hlang p rfl fun a ha => hSEp a ((hpb a).mp ha), ?_, ?_⟩
      · rw [hfits p rfl]
        refine ⟨⟨id, fun a ha => by rw [Atom.rename_id']; exact hSEp a ((hpb a).mp ha)⟩, ?_⟩
        rintro ⟨g, hg⟩
        obtain ⟨ν, hν⟩ := sat_of_hom N hEn α (g := g) fun φ hφ =>
          hg _ ((hpb _).mpr ((mem_atomsP N).mpr ⟨φ, mem_skSet.mpr hφ, rfl⟩))
        exact hα ν hν
      · have hle : editDist qEmpty p ≤ dd (A := A) := by
          obtain ⟨C, hC⟩ := exists_core p
          refine (editDist_le ((mem_editDistValues_qEmpty rfl).mpr ⟨C, hC, rfl⟩)).trans ?_
          refine (Finset.card_le_card hC.1).trans ?_
          have : p.body.toFinset = S := by ext a; rw [List.mem_toFinset, hpb]
          rw [this, card_atomsP, card_alpha]
        simp only [ProxLT, ProxLE, hq, hdist_cand]
        omega
  -- conclusion
  have hwf : x.WellFormed := by
    refine ⟨⟨rfl, by simp [hq, qEmpty], by simp [hq, qEmpty]⟩, ?_⟩
    intro e he
    simp only [hpos, hneg, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff,
      or_false] at he
    rcases he with rfl | rfl <;> simp [ht₁, ht₂, hq, qEmpty]
  rw [IsYes, Instance.IsRepair]
  rw [hq'] at hcomp hcand_lang hcand_fits
  rw [hcomp]
  simp only [hwf, hcand_lang, hcand_fits, true_and, not_not]

end Count

end Structure

end Hard

end PF
