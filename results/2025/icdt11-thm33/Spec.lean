import Problem
import Coding
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.RecursivelyEnumerable
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Vocabulary

/-!
# Termination of equality saturation on all E-graphs, as a problem on finite structures

The decision problem of `Problem` (Theorem 33 of Suciu, Wang, Zhang, *Semantic foundations
of equality saturation*): given a term rewriting system `R` over a signature `Σ`, does EqSat
terminate with `R` and `G` for every finite E-graph `G` over `Σ`?

An instance is encoded as a finite structure of the vocabulary `Language.termRewriting`:

* one element per function symbol of `Σ` (`sym`), carrying the arity of the symbol in binary
  on its *digits* (`bitOf`, with `one` marking the digits equal to `1`);
* one element per rule (`rule`), whose two sides are trees of *nodes* (`node`): `lhs r n`
  and `rhs r n` give the roots, `child p c` the arguments of an application node, in the
  order of the universe;
* a variable node (`isVar`) carries the index of its variable in binary on its digits;
* an application node carries the index of its function symbol in unary, as the number of
  its *tally* elements (`markOf`). The index is first capped at the size of the instance,
  which does not change the answer (every index at least `|Σ|` makes the instance a
  no-instance, and the size is at least `|Σ|`);
* `le` is a linear order on the whole universe: it orders the symbols (hence their
  indices), the rules, the arguments of each node, and the digits of each number (least
  significant first).

The semantics `problem` reads the instance off a structure along the increasing
enumeration of its elements (`readInstance`) and asks `Problem.IsYes` of it. The
well-formedness sentence `wfSentence` states the shape conditions under which a structure
represents exactly one instance: a linear order, a kind for every element, typed and
functional relations, rules with exactly one root per side, nodes forming trees whose arguments
come after their parent, and numbers written without leading zeros.
-/

namespace FirstOrder.Language

/-- The relational vocabulary of encoded term rewriting systems. -/
fo_language termRewriting with trw where
  /-- `le x y`: the linear order of the universe. -/
  le : 2
  /-- `sym s`: the element `s` is a function symbol of the signature. -/
  sym : 1
  /-- `rule r`: the element `r` is a rewrite rule. -/
  rule : 1
  /-- `node n`: the element `n` is a node of the pattern of a side of a rule. -/
  node : 1
  /-- `isVar n`: the node `n` is a variable (otherwise it applies a function symbol). -/
  isVar : 1
  /-- `one b`: the binary digit `b` is `1` (otherwise it is `0`). -/
  one : 1
  /-- `bitOf b o`: `b` is a binary digit of the number carried by `o` (the arity of the
  symbol `o`, or the index of the variable node `o`). -/
  bitOf : 2
  /-- `markOf m n`: `m` is a tally element of the application node `n`; their number is
  the index of the function symbol of `n`. -/
  markOf : 2
  /-- `lhs r n`: the node `n` is the root of the left-hand side of the rule `r`. -/
  lhs : 2
  /-- `rhs r n`: the node `n` is the root of the right-hand side of the rule `r`. -/
  rhs : 2
  /-- `child p c`: the node `c` is an argument of the application node `p`. -/
  child : 2

end FirstOrder.Language

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

/-- The vocabulary of encoded term rewriting systems. -/
abbrev L : Language := Language.termRewriting

open Problem

/-! ## Reading an instance off an enumerated structure -/

/-- The number written by a list of binary digits, least significant first. -/
def numOf : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * numOf bs

section Reader

variable {α : Type} (rel : ∀ {n : ℕ}, L.Relations n → (Fin n → α) → Bool) (l : List α)

/-- The binary digits of the number carried by `o`, in the order of `l`. -/
def digitsOf (o : α) : List α :=
  l.filter fun b => rel trwBitOf ![b, o]

/-- The number carried by `o`: its digits read in binary, least significant first. -/
def valueOf (o : α) : ℕ :=
  numOf ((digitsOf rel l o).map fun b => rel trwOne ![b])

/-- The number of tally elements of the node `n`. -/
def tallyOf (n : α) : ℕ :=
  (l.filter fun m => rel trwMarkOf ![m, n]).length

/-- The arguments of the node `n`, in the order of `l`. -/
def childrenOf (n : α) : List α :=
  l.filter fun c => rel trwChild ![n, c]

/-- The pattern rooted at the node `n`, read to depth `k`. -/
def readPat : ℕ → α → Pat
  | 0, _ => .var 0
  | k + 1, n =>
    if rel trwIsVar ![n] then .var (valueOf rel l n)
    else .app (tallyOf rel l n) ((childrenOf rel l n).map (readPat k))

/-- The pattern rooted at the first node that `side` attaches to the rule `r`, read to depth
the number of elements (in a well-formed structure, the arguments of a node come after it in
the order, so this depth reaches every node). -/
def readRoot (side : L.Relations 2) (r : α) : Pat :=
  match l.find? (fun n => rel side ![r, n]) with
  | some n => readPat rel l l.length n
  | none => .var 0

/-- The instance read off the elements `l` with the relations `rel`: the arities of the
symbols, and the rules with both of their sides, all in the order of `l`. -/
def readInstance : Instance where
  sig := (l.filter fun s => rel trwSym ![s]).map (valueOf rel l)
  rules := (l.filter fun r => rel trwRule ![r]).map fun r =>
    ⟨readRoot rel l trwLhs r, readRoot rel l trwRhs r⟩

end Reader

/-! ## The problem -/

open Classical in
/-- The relations of a structure, as Boolean functions. -/
noncomputable def relOf (A : Type) [L.Structure A] {n : ℕ} (R : L.Relations n)
    (x : Fin n → A) : Bool :=
  decide (RelMap R x)

/-- `l` enumerates the elements of `A` without repetition, in increasing order. -/
def Enumerates {A : Type} [L.Structure A] (l : List A) : Prop :=
  l.Nodup ∧ (∀ a, a ∈ l) ∧ l.Pairwise fun a b => RelMap trwLe ![a, b]


section Naturality

variable {α β : Type} (f : α → β)
  {relα : ∀ {n : ℕ}, L.Relations n → (Fin n → α) → Bool}
  {relβ : ∀ {n : ℕ}, L.Relations n → (Fin n → β) → Bool}
  (h : ∀ {n : ℕ} (R : L.Relations n) (x : Fin n → α), relβ R (f ∘ x) = relα R x)
include h

private theorem nat₁ (R : L.Relations 1) (a : α) : relβ R ![f a] = relα R ![a] := by
  rw [← h]; congr 1; ext i; fin_cases i; rfl

private theorem nat₂ (R : L.Relations 2) (a b : α) : relβ R ![f a, f b] = relα R ![a, b] := by
  rw [← h]; congr 1; ext i; fin_cases i <;> rfl

private theorem filter_nat₂ (l : List α) (R : L.Relations 2) (o : α) :
    (l.map f).filter (fun b => relβ R ![b, f o]) = (l.filter fun b => relα R ![b, o]).map f := by
  rw [List.filter_map]; congr 1; apply List.filter_congr; intro b _; simp [nat₂ f h]

private theorem filter_nat₂' (l : List α) (R : L.Relations 2) (o : α) :
    (l.map f).filter (fun b => relβ R ![f o, b]) = (l.filter fun b => relα R ![o, b]).map f := by
  rw [List.filter_map]; congr 1; apply List.filter_congr; intro b _; simp [nat₂ f h]

private theorem filter_nat₁ (l : List α) (R : L.Relations 1) :
    (l.map f).filter (fun b => relβ R ![b]) = (l.filter fun b => relα R ![b]).map f := by
  rw [List.filter_map]; congr 1; apply List.filter_congr; intro b _; simp [nat₁ f h]

private theorem valueOf_nat (l : List α) (o : α) :
    valueOf relβ (l.map f) (f o) = valueOf relα l o := by
  simp only [valueOf, digitsOf, filter_nat₂ f h, List.map_map]
  congr 2; funext b; simp [nat₁ f h]

private theorem readPat_nat (l : List α) :
    ∀ k (n : α), readPat relβ (l.map f) k (f n) = readPat relα l k n
  | 0, _ => rfl
  | k + 1, n => by
    simp only [readPat, nat₁ f h, valueOf_nat f h, tallyOf, childrenOf, filter_nat₂ f h,
      filter_nat₂' f h, List.length_map, List.map_map]
    congr 2; apply List.map_congr_left; intro c _; exact readPat_nat l k c

/-- The instance read off a structure does not depend on the names of its elements: it is
transported by any map that transports the relations. -/
theorem readInstance_map (l : List α) :
    readInstance relβ (l.map f) = readInstance relα l := by
  have hroot : ∀ (side : L.Relations 2) (r : α),
      readRoot relβ (l.map f) side (f r) = readRoot relα l side r := by
    intro side r
    simp only [readRoot, List.find?_map, List.length_map]
    have : ((fun n => relβ side ![f r, n]) ∘ f) = fun n => relα side ![r, n] := by
      funext n; simp [nat₂ f h]
    rw [this]
    cases l.find? (fun n => relα side ![r, n]) with
    | none => rfl
    | some n => exact readPat_nat f h l _ n
  simp only [readInstance, filter_nat₁ f h, List.map_map]
  congr 1
  · apply List.map_congr_left; intro s _; exact valueOf_nat f h l s
  · apply List.map_congr_left; intro r _; simp [hroot]

end Naturality

/-- **The problem on finite structures**: the elements can be enumerated in increasing
order of `le`, and the instance read off the structure along this enumeration
(`readInstance`) is a yes-instance of `Problem.IsYes`. -/
def problem : DecisionProblem L where
  Holds := fun A _ => ∃ l : List A, Enumerates l ∧ IsYes (readInstance (relOf A) l)
  iso_invariant := by
    intro A B _ _ e
    have key : ∀ {A B : Type} [L.Structure A] [L.Structure B] (e : A ≃[L] B),
        (∃ l : List A, Enumerates l ∧ IsYes (readInstance (relOf A) l)) →
          ∃ l : List B, Enumerates l ∧ IsYes (readInstance (relOf B) l) := by
      intro A B _ _ e ⟨l, ⟨hnd, hall, hpw⟩, hy⟩
      refine ⟨l.map e, ⟨hnd.map e.injective, fun b => ?_, ?_⟩, ?_⟩
      · exact List.mem_map.mpr ⟨e.symm b, hall _, by simp⟩
      · rw [List.pairwise_map]
        refine hpw.imp fun {a b} hab => ?_
        have := e.map_rel trwLe ![a, b]
        rw [show e ∘ ![a, b] = ![e a, e b] by ext i; fin_cases i <;> rfl] at this
        exact this.mpr hab
      · rwa [readInstance_map e (relα := relOf A)]
        intro n R x
        simp only [relOf]
        congr 1
        exact propext (e.map_rel R x)
    exact ⟨key e, key e.symm⟩

/-! ## Addresses of the elements of an encoded instance -/

/-- The elements of an encoded instance, named by their role. In a pattern address,
`r` is the index of the rule, `s` the side (`false` for the left-hand side, `true` for the
right-hand side) and `π` the path from the root (the list of argument positions). -/
inductive Addr where
  /-- The `k`-th function symbol of the signature. -/
  | sym (k : ℕ)
  /-- The binary digit of weight `2 ^ t` of the arity of the `k`-th symbol. -/
  | abit (k t : ℕ)
  /-- The `r`-th rule. -/
  | rule (r : ℕ)
  /-- The node at path `π` of side `s` of rule `r`. -/
  | node (r : ℕ) (s : Bool) (π : List ℕ)
  /-- The `t`-th tally element of the application node at path `π` of side `s` of rule `r`. -/
  | mark (r : ℕ) (s : Bool) (π : List ℕ) (t : ℕ)
  /-- The binary digit of weight `2 ^ t` of the variable at path `π` of side `s` of rule `r`. -/
  | vbit (r : ℕ) (s : Bool) (π : List ℕ) (t : ℕ)
  deriving DecidableEq

/-- The common prefix of the keys of the elements attached to a pattern node. -/
def patKey (r : ℕ) (s : Bool) (π : List ℕ) : List ℕ :=
  [1, r, s.toNat] ++ π.map (· + 3)

/-- The key of an address; addresses are ordered lexicographically by their keys. This puts
the symbols (each followed by its digits) before the rules (each followed by its two sides,
laid out in preorder, each node followed by its tally elements or digits). -/
def Addr.key : Addr → List ℕ
  | .sym k => [0, k]
  | .abit k t => [0, k, t]
  | .rule r => [1, r]
  | .node r s π => patKey r s π ++ [0, 0]
  | .mark r s π t => patKey r s π ++ [1, t]
  | .vbit r s π t => patKey r s π ++ [2, t]

private theorem append_two_inj {X Y : List ℕ} {a b c d : ℕ} :
    X ++ [a, b] = Y ++ [c, d] ↔ X = Y ∧ a = c ∧ b = d := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    simp_all
  · rintro ⟨rfl, rfl, rfl⟩; rfl

private theorem patKey_inj {r r' : ℕ} {s s' : Bool} {π π' : List ℕ} :
    patKey r s π = patKey r' s' π' ↔ r = r' ∧ s = s' ∧ π = π' := by
  simp only [patKey, List.cons_append, List.nil_append, List.cons.injEq, true_and]
  constructor
  · rintro ⟨rfl, hs, hπ⟩
    refine ⟨rfl, ?_, (List.map_injective_iff.mpr (add_left_injective 3)) hπ⟩
    cases s <;> cases s' <;> simp_all
  · rintro ⟨rfl, rfl, rfl⟩; simp

private theorem map3_inj {π π' : List ℕ} : π.map (· + 3) = π'.map (· + 3) ↔ π = π' :=
  (List.map_injective_iff.mpr (add_left_injective 3)).eq_iff

private theorem toNat_inj {s s' : Bool} : s.toNat = s'.toNat ↔ s = s' := by
  cases s <;> cases s' <;> simp

theorem Addr.key_injective : Function.Injective Addr.key := by
  intro a b h
  have hlen := congrArg List.length h
  cases a <;> cases b <;>
    simp_all [Addr.key, append_two_inj, patKey, map3_inj, toNat_inj]

/-- Addresses are linearly ordered by their keys. -/
instance : LinearOrder Addr := LinearOrder.lift' Addr.key Addr.key_injective

theorem Addr.le_iff (a b : Addr) : a ≤ b ↔ a.key ≤ b.key := Iff.rfl

theorem Addr.lt_iff (a b : Addr) : a < b ↔ a.key < b.key := Iff.rfl

/-! ## Subpatterns, paths and capped instances -/

/-- The subpattern of `p` at the path `π`, if `π` is a path of `p`. -/
def subAt : Pat → List ℕ → Option Pat
  | p, [] => some p
  | .var _, _ :: _ => none
  | .app _ ps, t :: π =>
    match ps[t]? with
    | some q => subAt q π
    | none => none

/-- The paths of a pattern, in preorder. -/
def paths : Pat → List (List ℕ)
  | .var _ => [([] : List ℕ)]
  | .app _ ps => [] :: (List.finRange ps.length).flatMap fun t => (paths ps[t]).map (t.val :: ·)
decreasing_by
  have := List.sizeOf_lt_of_mem (List.getElem_mem t.isLt)
  simp_wf; omega

/-- The pattern `p` with the index of every function symbol replaced by its minimum with
`B`. -/
def capPat (B : ℕ) : Pat → Pat
  | .var x => .var x
  | .app f ps => .app (min f B) (ps.attach.map fun ⟨p, _⟩ => capPat B p)

/-- The instance `i` with the index of every function symbol of its rules capped at the size
of `i`. -/
def capInstance (i : Instance) : Instance where
  sig := i.sig
  rules := i.rules.map fun r => ⟨capPat (size i) r.lhs, capPat (size i) r.rhs⟩

/-! ## The encoder -/

section Encoder

variable (j : Instance)

/-- Side `s` of rule `r` of `j` (`false`: left-hand side, `true`: right-hand side). -/
def sideOf (r : ℕ) (s : Bool) : Option Pat :=
  j.rules[r]?.map fun ru => if s then ru.rhs else ru.lhs

/-- The subpattern at path `π` of side `s` of rule `r` of `j`. -/
def subOf (r : ℕ) (s : Bool) (π : List ℕ) : Option Pat :=
  (sideOf j r s).bind fun p => subAt p π

/-- Whether an address names an element of the encoding of `j`. -/
def valid : Addr → Bool
  | .sym k => k < j.sig.length
  | .abit k t => k < j.sig.length && t < Pat.binLen (j.sig.getD k 0)
  | .rule r => r < j.rules.length
  | .node r s π => (subOf j r s π).isSome
  | .mark r s π t =>
    match subOf j r s π with
    | some (.app f _) => t < f
    | _ => false
  | .vbit r s π t =>
    match subOf j r s π with
    | some (.var x) => t < Pat.binLen x
    | _ => false

/-- The node at path `π` of side `s` of rule `r`, followed by its tally elements (for an
application node) or its digits (for a variable node). -/
def nodeAddrs (r : ℕ) (s : Bool) (π : List ℕ) : List Addr :=
  .node r s π ::
    match subOf j r s π with
    | some (.app f _) => (List.range f).map (.mark r s π)
    | some (.var x) => (List.range (Pat.binLen x)).map (.vbit r s π)
    | none => []

/-- The list of the addresses of the elements of the encoding of `j`. -/
def addrs : List Addr :=
  (List.range j.sig.length).map .sym ++
  (List.range j.sig.length).flatMap (fun k => (List.range (Pat.binLen (j.sig.getD k 0))).map
    (.abit k)) ++
  (List.range j.rules.length).map .rule ++
  (List.range j.rules.length).flatMap fun r => [false, true].flatMap fun s =>
    (((sideOf j r s).map paths).getD []).flatMap (nodeAddrs j r s)

/-- The relations of the encoding of `j`, on addresses. -/
def relAddr : ∀ {n : ℕ}, L.Relations n → (Fin n → Addr) → Bool
  | _, .le, x => decide ((x 0).key ≤ (x 1).key)
  | _, .sym, x => match x 0 with
    | .sym _ => true
    | _ => false
  | _, .rule, x => match x 0 with
    | .rule _ => true
    | _ => false
  | _, .node, x => match x 0 with
    | .node _ _ _ => true
    | _ => false
  | _, .isVar, x => match x 0 with
    | .node r s π => match subOf j r s π with
      | some (.var _) => true
      | _ => false
    | _ => false
  | _, .one, x => match x 0 with
    | .abit k t => (j.sig.getD k 0).testBit t
    | .vbit r s π t => match subOf j r s π with
      | some (.var v) => v.testBit t
      | _ => false
    | _ => false
  | _, .bitOf, x => match x 0, x 1 with
    | .abit k _, .sym k' => decide (k = k')
    | .vbit r s π _, .node r' s' π' => decide (r = r' ∧ s = s' ∧ π = π')
    | _, _ => false
  | _, .markOf, x => match x 0, x 1 with
    | .mark r s π _, .node r' s' π' => decide (r = r' ∧ s = s' ∧ π = π')
    | _, _ => false
  | _, .lhs, x => match x 0, x 1 with
    | .rule r, .node r' s π => decide (r = r' ∧ s = false ∧ π = [])
    | _, _ => false
  | _, .rhs, x => match x 0, x 1 with
    | .rule r, .node r' s π => decide (r = r' ∧ s = true ∧ π = [])
    | _, _ => false
  | _, .child, x => match x 0, x 1 with
    | .node r s π, .node r' s' π' => decide (r = r' ∧ s = s' ∧ π' ≠ [] ∧ π'.dropLast = π)
    | _, _ => false

end Encoder

/-- The universe of the encoding of `i`: the addresses of its capped instance. -/
abbrev Univ (i : Instance) : Type := {a : Addr // valid (capInstance i) a = true}

/-- The encoder: the relations of the encoding of `i`, as computations. -/
def encRel (i : Instance) {n : ℕ} (R : L.Relations n) (x : Fin n → Univ i) : Bool :=
  relAddr (capInstance i) R fun k => (x k).val

/-! ## Subpatterns and paths -/

section Paths

theorem subAt_nil (p : Pat) : subAt p [] = some p := by cases p <;> rfl

theorem subAt_app_cons (f t : ℕ) (ps : List Pat) (π : List ℕ) :
    subAt (.app f ps) (t :: π) = ps[t]?.bind fun q => subAt q π := by
  simp only [subAt]; cases ps[t]? <;> rfl

theorem subAt_var_cons (x t : ℕ) (π : List ℕ) : subAt (.var x) (t :: π) = none := rfl

theorem subAt_append_single (p : Pat) (π : List ℕ) (t : ℕ) :
    subAt p (π ++ [t]) = (subAt p π).bind fun q =>
      match q with
      | .app _ ps => ps[t]?
      | .var _ => none := by
  induction π generalizing p with
  | nil => cases p <;> simp [subAt_nil, subAt_app_cons, subAt_var_cons]
  | cons u π ih =>
    cases p with
    | var x => simp [subAt_var_cons]
    | app f ps =>
      simp only [List.cons_append, subAt_app_cons]
      cases ps[u]? with
      | none => rfl
      | some q => exact ih q

theorem mem_paths : ∀ (p : Pat) (ρ : List ℕ), ρ ∈ paths p ↔ (subAt p ρ).isSome
  | .var x, ρ => by cases ρ <;> simp [paths, subAt]
  | .app f ps, ρ => by
    have ih : ∀ q ∈ ps, ∀ ρ, ρ ∈ paths q ↔ (subAt q ρ).isSome := fun q _ => mem_paths q
    cases ρ with
    | nil => simp [paths, subAt]
    | cons t ρ =>
      rw [subAt_app_cons, paths]
      simp only [List.mem_cons, reduceCtorEq, false_or, List.mem_flatMap, List.mem_finRange,
        true_and, List.mem_map, List.cons.injEq]
      constructor
      · rintro ⟨a, b, hb, rfl, rfl⟩
        rw [List.getElem?_eq_getElem a.isLt]
        exact (ih _ (List.getElem_mem _) _).mp hb
      · intro h
        have ht : t < ps.length := by
          by_contra hc
          rw [List.getElem?_eq_none (by omega)] at h
          simp at h
        rw [List.getElem?_eq_getElem ht] at h
        exact ⟨⟨t, ht⟩, ρ, (ih _ (List.getElem_mem _) _).mpr h, rfl, rfl⟩

theorem nodup_paths : ∀ p : Pat, (paths p).Nodup
  | .var x => by simp [paths]
  | .app f ps => by
    have ih : ∀ q ∈ ps, (paths q).Nodup := fun q _ => nodup_paths q
    rw [paths, List.nodup_cons]
    refine ⟨by simp, ?_⟩
    rw [List.nodup_flatMap]
    refine ⟨fun t _ => (ih _ (List.getElem_mem _)).map (List.cons_injective), ?_⟩
    refine (List.nodup_finRange _).pairwise_of_forall_ne fun a _ b _ hab => ?_
    rw [Function.onFun, List.disjoint_left]
    intro c hca hcb
    simp only [List.mem_map] at hca hcb
    obtain ⟨_, _, rfl⟩ := hca
    obtain ⟨_, _, hc⟩ := hcb
    exact hab (Fin.ext (List.cons.inj hc).1.symm)

end Paths

/-! ## The universe of an encoding -/

section Universe

variable (j : Instance)

theorem sideOf_isSome {r : ℕ} {s : Bool} : (sideOf j r s).isSome ↔ r < j.rules.length := by
  simp [sideOf]

theorem lt_of_subOf {r : ℕ} {s : Bool} {π : List ℕ} {q : Pat} (h : subOf j r s π = some q) :
    r < j.rules.length := by
  rw [← sideOf_isSome (s := s)]
  unfold subOf at h
  cases hs : sideOf j r s <;> simp_all

theorem mem_sidePaths (r : ℕ) (s : Bool) (π : List ℕ) :
    π ∈ ((sideOf j r s).map paths).getD [] ↔ (subOf j r s π).isSome := by
  unfold subOf
  cases sideOf j r s with
  | none => simp
  | some p => simpa using mem_paths p π

theorem valid_mark (r : ℕ) (s : Bool) (π : List ℕ) (t : ℕ) :
    valid j (.mark r s π t) = true ↔ ∃ f ps, subOf j r s π = some (.app f ps) ∧ t < f := by
  simp only [valid]
  cases subOf j r s π with
  | none => simp
  | some q => cases q <;> simp

theorem valid_vbit (r : ℕ) (s : Bool) (π : List ℕ) (t : ℕ) :
    valid j (.vbit r s π t) = true ↔ ∃ x, subOf j r s π = some (.var x) ∧ t < Pat.binLen x := by
  simp only [valid]
  cases subOf j r s π with
  | none => simp
  | some q => cases q <;> simp

theorem valid_node (r : ℕ) (s : Bool) (π : List ℕ) :
    valid j (.node r s π) = true ↔ (subOf j r s π).isSome := by
  simp [valid]

theorem mem_nodeAddrs (r : ℕ) (s : Bool) (π : List ℕ) (a : Addr) :
    a ∈ nodeAddrs j r s π ↔ a = .node r s π ∨
      (∃ t, a = .mark r s π t ∧ valid j (.mark r s π t) = true) ∨
      (∃ t, a = .vbit r s π t ∧ valid j (.vbit r s π t) = true) := by
  rw [nodeAddrs]
  simp only [valid_mark, valid_vbit]
  cases h : subOf j r s π with
  | none => simp
  | some q =>
    cases q with
    | var x =>
      simp only [List.mem_cons, List.mem_map, List.mem_range]
      constructor
      · rintro (h | ⟨t, ht, rfl⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨t, rfl, x, rfl, ht⟩)
      · rintro (h | ⟨t, rfl, f, ps, h', _⟩ | ⟨t, rfl, x', h', ht⟩)
        · exact Or.inl h
        · cases h'
        · cases h'; exact Or.inr ⟨t, ht, rfl⟩
    | app f ps =>
      simp only [List.mem_cons, List.mem_map, List.mem_range]
      constructor
      · rintro (h | ⟨t, ht, rfl⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨t, rfl, f, ps, rfl, ht⟩)
      · rintro (h | ⟨t, rfl, f', ps', h', ht⟩ | ⟨t, rfl, x', h', ht⟩)
        · exact Or.inl h
        · cases h'; exact Or.inr ⟨t, ht, rfl⟩
        · cases h'

theorem valid_sub {r : ℕ} {s : Bool} {π : List ℕ} {t : ℕ}
    (h : valid j (.mark r s π t) = true ∨ valid j (.vbit r s π t) = true) :
    (subOf j r s π).isSome := by
  rcases h with h | h
  · obtain ⟨f, ps, h, -⟩ := (valid_mark j r s π t).mp h; simp [h]
  · obtain ⟨x, h, -⟩ := (valid_vbit j r s π t).mp h; simp [h]

theorem mem_addrs (a : Addr) : a ∈ addrs j ↔ valid j a = true := by
  have hs : ∀ s : Bool, s ∈ [false, true] := fun s => by cases s <;> simp
  simp only [addrs, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
    mem_nodeAddrs, mem_sidePaths]
  cases a with
  | sym k => simp [valid]
  | abit k t => simp [valid]
  | rule r => simp [valid]
  | node r s π =>
    simp only [reduceCtorEq, and_false, exists_const, or_self, false_or, Addr.node.injEq,
      false_and, or_false, valid_node]
    constructor
    · rintro ⟨r', -, s', -, π', h, rfl, rfl, rfl⟩
      exact h
    · intro h
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp h
      exact ⟨r, lt_of_subOf j hq, s, hs s, π, h, rfl, rfl, rfl⟩
  | mark r s π t =>
    simp only [reduceCtorEq, and_false, exists_const, or_self, false_or, Addr.mark.injEq,
      false_and, or_false]
    constructor
    · rintro ⟨r', -, s', -, π', -, t', ⟨rfl, rfl, rfl, rfl⟩, h⟩
      exact h
    · intro h
      have hq := valid_sub j (Or.inl h)
      obtain ⟨q, hq'⟩ := Option.isSome_iff_exists.mp hq
      exact ⟨r, lt_of_subOf j hq', s, hs s, π, hq, t, ⟨rfl, rfl, rfl, rfl⟩, h⟩
  | vbit r s π t =>
    simp only [reduceCtorEq, and_false, exists_const, or_self, false_or, Addr.vbit.injEq,
      false_and]
    constructor
    · rintro ⟨r', -, s', -, π', -, t', ⟨rfl, rfl, rfl, rfl⟩, h⟩
      exact h
    · intro h
      have hq := valid_sub j (Or.inr h)
      obtain ⟨q, hq'⟩ := Option.isSome_iff_exists.mp hq
      exact ⟨r, lt_of_subOf j hq', s, hs s, π, hq, t, ⟨rfl, rfl, rfl, rfl⟩, h⟩

end Universe

/-! ## Counting the universe -/

section Counting

/-- The kind of an address: symbol, arity digit, rule, or pattern element. -/
def Addr.kind : Addr → ℕ
  | .sym _ => 0
  | .abit _ _ => 1
  | .rule _ => 2
  | _ => 3

/-- The rule of a pattern element. -/
def Addr.ruleIdx : Addr → ℕ
  | .node r _ _ | .mark r _ _ _ | .vbit r _ _ _ => r
  | _ => 0

/-- The side of a pattern element. -/
def Addr.sideIdx : Addr → Bool
  | .node _ s _ | .mark _ s _ _ | .vbit _ s _ _ => s
  | _ => false

/-- The path of a pattern element. -/
def Addr.pathIdx : Addr → List ℕ
  | .node _ _ π | .mark _ _ π _ | .vbit _ _ π _ => π
  | _ => []

/-- The symbol of an arity digit. -/
def Addr.symIdx : Addr → ℕ
  | .abit k _ => k
  | _ => 0

private theorem nodup_flatMap_tag {α β : Type} {l : List β} {f : β → List α} (g : α → β)
    (hl : l.Nodup) (hf : ∀ x ∈ l, (f x).Nodup) (ht : ∀ x ∈ l, ∀ a ∈ f x, g a = x) :
    (l.flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨hf, hl.pairwise_of_forall_ne fun x hx y hy hxy => ?_⟩
  rw [Function.onFun, List.disjoint_left]
  intro a hax hay
  exact hxy ((ht x hx a hax).symm.trans (ht y hy a hay))

variable (j : Instance)

theorem nodup_nodeAddrs (r : ℕ) (s : Bool) (π : List ℕ) : (nodeAddrs j r s π).Nodup := by
  rw [nodeAddrs]
  cases subOf j r s π with
  | none => simp
  | some q =>
    cases q with
    | var x =>
      refine List.nodup_cons.mpr ⟨by simp, (List.nodup_range).map ?_⟩
      intro a b h; cases h; rfl
    | app f ps =>
      refine List.nodup_cons.mpr ⟨by simp, (List.nodup_range).map ?_⟩
      intro a b h; cases h; rfl

theorem kind_nodeAddrs {r : ℕ} {s : Bool} {π : List ℕ} {a : Addr} (h : a ∈ nodeAddrs j r s π) :
    a.kind = 3 ∧ a.ruleIdx = r ∧ a.sideIdx = s ∧ a.pathIdx = π := by
  rcases (mem_nodeAddrs j r s π a).mp h with rfl | ⟨t, rfl, -⟩ | ⟨t, rfl, -⟩ <;>
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem nodup_addrs : (addrs j).Nodup := by
  have hA : ((List.range j.sig.length).map Addr.sym).Nodup :=
    List.nodup_range.map fun a b h => by cases h; rfl
  have hB : ((List.range j.sig.length).flatMap fun k =>
      (List.range (Pat.binLen (j.sig.getD k 0))).map (Addr.abit k)).Nodup := by
    refine nodup_flatMap_tag Addr.symIdx List.nodup_range (fun k _ => ?_) (fun k _ a ha => ?_)
    · exact List.nodup_range.map fun a b h => by cases h; rfl
    · simp only [List.mem_map] at ha; obtain ⟨_, _, rfl⟩ := ha; rfl
  have hC : ((List.range j.rules.length).map Addr.rule).Nodup :=
    List.nodup_range.map fun a b h => by cases h; rfl
  have hD : ((List.range j.rules.length).flatMap fun r => [false, true].flatMap fun s =>
      (((sideOf j r s).map paths).getD []).flatMap (nodeAddrs j r s)).Nodup := by
    refine nodup_flatMap_tag Addr.ruleIdx List.nodup_range (fun r _ => ?_) ?_
    · refine nodup_flatMap_tag Addr.sideIdx (by simp) (fun s _ => ?_) ?_
      · refine nodup_flatMap_tag Addr.pathIdx ?_ (fun π _ => nodup_nodeAddrs j r s π) ?_
        · cases sideOf j r s with
          | none => simp
          | some p => exact nodup_paths p
        · intro π _ a ha; exact (kind_nodeAddrs j ha).2.2.2
      · intro s _ a ha
        simp only [List.mem_flatMap] at ha
        obtain ⟨π, -, ha⟩ := ha
        exact (kind_nodeAddrs j ha).2.2.1
    · intro r _ a ha
      simp only [List.mem_flatMap] at ha
      obtain ⟨s, -, π, -, ha⟩ := ha
      exact (kind_nodeAddrs j ha).2.1
  have kA : ∀ a ∈ (List.range j.sig.length).map Addr.sym, a.kind = 0 := by
    intro a ha; simp only [List.mem_map] at ha; obtain ⟨_, _, rfl⟩ := ha; rfl
  have kB : ∀ a ∈ ((List.range j.sig.length).flatMap fun k =>
      (List.range (Pat.binLen (j.sig.getD k 0))).map (Addr.abit k)), a.kind = 1 := by
    intro a ha; simp only [List.mem_flatMap, List.mem_map] at ha
    obtain ⟨_, _, _, _, rfl⟩ := ha; rfl
  have kC : ∀ a ∈ (List.range j.rules.length).map Addr.rule, a.kind = 2 := by
    intro a ha; simp only [List.mem_map] at ha; obtain ⟨_, _, rfl⟩ := ha; rfl
  have kD : ∀ a ∈ ((List.range j.rules.length).flatMap fun r => [false, true].flatMap fun s =>
      (((sideOf j r s).map paths).getD []).flatMap (nodeAddrs j r s)), a.kind = 3 := by
    intro a ha; simp only [List.mem_flatMap] at ha
    obtain ⟨_, _, _, _, _, _, ha⟩ := ha
    exact (kind_nodeAddrs j ha).1
  unfold addrs
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr
    ⟨hA, hB, ?_⟩, hC, ?_⟩, hD, ?_⟩
  · intro a ha b hb h; have := kA a ha; have := kB b hb; subst h; omega
  · intro a ha b hb h
    have := kC b hb; subst h
    rcases List.mem_append.mp ha with ha | ha
    · have := kA a ha; omega
    · have := kB a ha; omega
  · intro a ha b hb h
    have := kD b hb; subst h
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · have := kA a ha; omega
      · have := kB a ha; omega
    · have := kC a ha; omega

end Counting

/-! ## Sizes -/

section Sizes

/-- The number of elements attached to a node: the node itself, and its tally elements or its
digits. -/
def weight : Pat → ℕ
  | .var x => 1 + Pat.binLen x
  | .app f _ => 1 + f

/-- The number of elements encoding a pattern. -/
def total (p : Pat) : ℕ :=
  ((paths p).map fun ρ => ((subAt p ρ).map weight).getD 0).sum

private theorem sum_flatMap' {α β : Type} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem sum_finRange_getElem {α : Type} (ps : List α) (g : α → ℕ) :
    ((List.finRange ps.length).map fun t => g ps[t]).sum = (ps.map g).sum := by
  conv_rhs => rw [← List.map_get_finRange ps, List.map_map]
  rfl

private theorem sum_range_getElem? {α : Type} (l : List α) (H : Option α → ℕ) :
    ((List.range l.length).map fun r => H l[r]?).sum = (l.map fun x => H (some x)).sum := by
  induction l generalizing H with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons,
      List.map_cons, List.sum_cons]
    congr 1
    exact ih (fun o => H o)

theorem total_var (x : ℕ) : total (.var x) = 1 + Pat.binLen x := by
  simp [total, paths, subAt, weight]

theorem total_app (f : ℕ) (ps : List Pat) :
    total (.app f ps) = 1 + f + (ps.map total).sum := by
  rw [total, paths, List.map_cons, List.sum_cons, sum_flatMap']
  simp only [subAt_nil, Option.map_some, Option.getD_some, weight]
  congr 1
  rw [← sum_finRange_getElem ps total]
  congr 1
  apply List.map_congr_left
  intro t _
  rw [total, List.map_map]
  congr 1
  apply List.map_congr_left
  intro ρ _
  simp [subAt_app_cons]

theorem capPat_app (B f : ℕ) (ps : List Pat) :
    capPat B (.app f ps) = .app (min f B) (ps.map (capPat B)) := by
  simp [capPat]

theorem capPat_var (B x : ℕ) : capPat B (.var x) = .var x := by
  simp [capPat]

theorem size_app (f : ℕ) (ps : List Pat) :
    (Pat.app f ps).size = 1 + Pat.binLen f + (ps.map Pat.size).sum := by
  simp [Pat.size]

theorem size_var (x : ℕ) : (Pat.var x).size = 1 + Pat.binLen x := by
  simp [Pat.size]

theorem binLen_le (n : ℕ) : Pat.binLen n ≤ n + 1 := by
  have := Nat.log_le_self 2 n
  unfold Pat.binLen; omega

theorem binLen_pos (n : ℕ) : 1 ≤ Pat.binLen n := by
  unfold Pat.binLen; omega

theorem total_cap_le (B : ℕ) : ∀ p : Pat, total (capPat B p) ≤ (B + 1) * p.size
  | .var x => by
    rw [capPat, total_var, size_var]; nlinarith
  | .app f ps => by
    have ih : ∀ q ∈ ps, total (capPat B q) ≤ (B + 1) * q.size := fun q _ => total_cap_le B q
    rw [capPat_app, total_app, size_app, List.map_map]
    have h1 : ((ps.map (total ∘ capPat B))).sum ≤ (ps.map fun q => (B + 1) * q.size).sum :=
      List.sum_le_sum fun q hq => ih q hq
    rw [List.sum_map_mul_left] at h1
    have h2 : min f B ≤ B := min_le_right _ _
    nlinarith

theorem size_le_total (B : ℕ) : ∀ p : Pat, p.size ≤ B → p.size ≤ 2 * total (capPat B p)
  | .var x, _ => by
    rw [capPat, total_var, size_var]; omega
  | .app f ps, hB => by
    have hsum : ∀ q ∈ ps, q.size ≤ (ps.map Pat.size).sum :=
      fun q hq => List.le_sum_of_mem (List.mem_map_of_mem hq)
    rw [size_app] at hB
    have ih : ∀ q ∈ ps, q.size ≤ 2 * total (capPat B q) :=
      fun q hq => size_le_total B q (by have := hsum q hq; omega)
    rw [capPat_app, total_app, size_app, List.map_map]
    have h1 : (ps.map Pat.size).sum ≤ (ps.map fun q => 2 * total (capPat B q)).sum :=
      List.sum_le_sum fun q hq => ih q hq
    rw [List.sum_map_mul_left] at h1
    have h1' : (ps.map Pat.size).sum ≤ 2 * (ps.map (total ∘ capPat B)).sum := h1
    have h2 : Pat.binLen f ≤ 1 + 2 * min f B := by
      have := binLen_le f
      rcases le_total f B with h | h
      · rw [min_eq_left h]; omega
      · rw [min_eq_right h]; omega
    omega

variable (j : Instance)

theorem length_nodeAddrs {r : ℕ} {s : Bool} {π : List ℕ} {q : Pat} (h : subOf j r s π = some q) :
    (nodeAddrs j r s π).length = weight q := by
  rw [nodeAddrs, h]
  cases q <;> simp [weight] <;> omega

theorem length_addrs : (addrs j).length = j.sig.length + (j.sig.map Pat.binLen).sum +
    j.rules.length + (j.rules.map fun ru => total ru.lhs + total ru.rhs).sum := by
  simp only [addrs, List.length_append, List.length_map, List.length_range, List.length_flatMap]
  congr 2
  · have := sum_range_getElem? j.sig fun o => Pat.binLen (o.getD 0)
    simpa [List.getD_eq_getElem?_getD] using this
  · have key : ∀ (r : ℕ) (s : Bool) (p : Pat), sideOf j r s = some p →
        ((((sideOf j r s).map paths).getD []).map fun π => (nodeAddrs j r s π).length).sum =
          total p := by
      intro r s p hp
      rw [hp, Option.map_some, Option.getD_some, total]
      congr 1
      apply List.map_congr_left
      intro π hπ
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp ((mem_paths p π).mp hπ)
      have h' : subOf j r s π = some q := by simp [subOf, hp, hq]
      rw [length_nodeAddrs j h', hq]; rfl
    apply List.ext_getElem (by simp)
    intro r h1 h2
    simp only [List.length_map, List.length_range] at h1
    have h0 : sideOf j r false = some j.rules[r].lhs := by
      simp [sideOf, List.getElem?_eq_getElem h1]
    have h1' : sideOf j r true = some j.rules[r].rhs := by
      simp [sideOf, List.getElem?_eq_getElem h1]
    simp only [List.getElem_map, List.getElem_range, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, key r false _ h0, key r true _ h1']
    omega

end Sizes

/-! ## The encoding -/

/-- The finite universe of the encoding of `i`. -/
instance univFintype (i : Instance) : Fintype (Univ i) :=
  Fintype.subtype (addrs (capInstance i)).toFinset fun a => by
    simp [mem_addrs]

theorem card_univ (i : Instance) : Nat.card (Univ i) = (addrs (capInstance i)).length := by
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype (addrs (capInstance i)).toFinset
    (fun a => by simp [mem_addrs]), List.toFinset_card_of_nodup (nodup_addrs _)]

theorem size_pos (p : Pat) : 1 ≤ p.size := by
  cases p with
  | var x => rw [size_var]; omega
  | app f ps => rw [size_app]; omega

private theorem length_le_sum {α : Type} (l : List α) (g : α → ℕ) (hg : ∀ a, 1 ≤ g a) :
    l.length ≤ (l.map g).sum := by
  have := List.sum_le_sum (l := l) (f := fun _ => 1) (g := g) fun a _ => hg a
  simpa using this

theorem card_univ_eq (i : Instance) : Nat.card (Univ i) = i.sig.length +
    (i.sig.map Pat.binLen).sum + i.rules.length +
    (i.rules.map fun ru => total (capPat (size i) ru.lhs) + total (capPat (size i) ru.rhs)).sum := by
  rw [card_univ, length_addrs]
  simp [capInstance, List.map_map, Function.comp_def]

/-- **The encoding** of term rewriting systems: the universe is the set of addresses of
the instance with its symbol indices capped at its size (`capInstance`), and the relations are
computed by `encRel`. -/
def encoding : Encoding L Instance where
  size := size
  Univ := Univ
  deceq _ := inferInstance
  fintype i := univFintype i
  relBool i _ R x := encRel i R x
  card_le := by
    refine ⟨3, 2, fun i => ?_⟩
    rw [card_univ_eq]
    set S := size i with hS
    have hsize : S = (i.sig.map Pat.binLen).sum +
        (i.rules.map fun r => r.lhs.size + r.rhs.size).sum := rfl
    have h1 : i.sig.length ≤ (i.sig.map Pat.binLen).sum := length_le_sum _ _ binLen_pos
    have h2 : i.rules.length ≤ (i.rules.map fun r => r.lhs.size + r.rhs.size).sum :=
      length_le_sum _ _ fun r => by have := size_pos r.lhs; omega
    have h3 : (i.rules.map fun ru => total (capPat S ru.lhs) + total (capPat S ru.rhs)).sum ≤
        (i.rules.map fun ru => (S + 1) * (ru.lhs.size + ru.rhs.size)).sum :=
      List.sum_le_sum fun ru _ => by
        have := total_cap_le S ru.lhs; have := total_cap_le S ru.rhs; rw [mul_add]; omega
    rw [List.sum_map_mul_left] at h3
    nlinarith
  le_card := by
    refine Encoding.linear_bound (c := 2) fun i => ?_
    rw [card_univ_eq]
    set S := size i with hS
    have hsize : S = (i.sig.map Pat.binLen).sum +
        (i.rules.map fun r => r.lhs.size + r.rhs.size).sum := rfl
    have h3 : (i.rules.map fun r => r.lhs.size + r.rhs.size).sum ≤
        (i.rules.map fun ru => 2 * (total (capPat S ru.lhs) + total (capPat S ru.rhs))).sum :=
      List.sum_le_sum fun ru hru => by
        have hle : ru.lhs.size + ru.rhs.size ≤ S := by
          have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun r : Rule =>
            r.lhs.size + r.rhs.size) hru)
          omega
        have := size_le_total S ru.lhs (by omega)
        have := size_le_total S ru.rhs (by omega)
        omega
    rw [List.sum_map_mul_left] at h3
    show S ≤ _
    omega

theorem encoding_size : encoding.size = size := rfl

/-! ## Capping the symbol indices does not change the answer -/

section Cap

variable {sig : Signature} {B : ℕ}

theorem capPat_of_wf (hB : sig.length ≤ B) {p : Pat} (h : p.WF sig) : capPat B p = p := by
  induction h with
  | var x => exact capPat_var B x
  | app f ps hf _ _ ih =>
    rw [capPat_app, min_eq_left (by omega)]
    congr 1
    conv_rhs => rw [← List.map_id ps]
    exact List.map_congr_left ih

theorem capPat_of_wf_cap (hB : sig.length ≤ B) : ∀ p : Pat, (capPat B p).WF sig → capPat B p = p
  | .var x, _ => capPat_var B x
  | .app f ps, h => by
    have ih : ∀ q ∈ ps, (capPat B q).WF sig → capPat B q = q :=
      fun q _ => capPat_of_wf_cap hB q
    rw [capPat_app] at h ⊢
    cases h with
    | app _ _ hf _ hps =>
      have hf' : min f B = f := by
        rcases le_total f B with h' | h'
        · exact min_eq_left h'
        · rw [min_eq_right h'] at hf ⊢; omega
      rw [hf']
      congr 1
      conv_rhs => rw [← List.map_id ps]
      exact List.map_congr_left fun q hq => ih q hq (hps _ (List.mem_map_of_mem hq))

theorem sig_length_le_size (i : Instance) : i.sig.length ≤ size i := by
  have := length_le_sum i.sig Pat.binLen binLen_pos
  unfold size; omega

theorem capInstance_eq (i : Instance)
    (h : ∀ ru ∈ i.rules, capPat (size i) ru.lhs = ru.lhs ∧ capPat (size i) ru.rhs = ru.rhs) :
    capInstance i = i := by
  obtain ⟨sig, rules⟩ := i
  simp only [capInstance, Instance.mk.injEq, true_and]
  conv_rhs => rw [← List.map_id rules]
  refine List.map_congr_left fun ru hru => ?_
  obtain ⟨h1, h2⟩ := h ru hru
  rw [h1, h2]; rfl

/-- Capping the symbol indices at the size of the instance does not change the answer. -/
theorem isYes_capInstance (i : Instance) : IsYes (capInstance i) ↔ IsYes i := by
  have hB := sig_length_le_size i
  constructor
  · intro h
    have hc : capInstance i = i := by
      refine capInstance_eq i fun ru hru => ?_
      have hw := h.1 ⟨capPat (size i) ru.lhs, capPat (size i) ru.rhs⟩
        (List.mem_map_of_mem (f := fun r : Rule => (⟨capPat (size i) r.lhs,
          capPat (size i) r.rhs⟩ : Rule)) hru)
      exact ⟨capPat_of_wf_cap hB _ hw.1, capPat_of_wf_cap hB _ hw.2.1⟩
    rwa [hc] at h
  · intro h
    have hc : capInstance i = i :=
      capInstance_eq i fun ru hru => ⟨capPat_of_wf hB (h.1 ru hru).1, capPat_of_wf hB (h.1 ru hru).2.1⟩
    rwa [hc]

end Cap

/-! ## Reading back an encoding -/

section RoundTrip

theorem numOf_testBit : ∀ (n a : ℕ), a < 2 ^ n → numOf ((List.range n).map a.testBit) = a
  | 0, a, h => by simp at h; simp [h, numOf]
  | n + 1, a, h => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, numOf]
    have h2 : a / 2 < 2 ^ n := by rw [pow_succ] at h; omega
    have := numOf_testBit n (a / 2) h2
    have hf : (a.testBit ∘ Nat.succ) = (a / 2).testBit := by
      funext t; simp [Nat.testBit_succ]
    rw [hf, this, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one a with h0 | h0 <;> simp [h0] <;> omega

theorem numOf_binLen (a : ℕ) : numOf ((List.range (Pat.binLen a)).map a.testBit) = a :=
  numOf_testBit _ a (Nat.lt_pow_succ_log_self (by norm_num) a)

theorem key_lt_append {P a b : List ℕ} (h : a < b) : P ++ a < P ++ b := List.append_left_lt h

theorem pairwise_range_map {g : ℕ → Addr} (hg : ∀ a b, a < b → g a < g b) (n : ℕ) :
    ((List.range n).map g).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  exact (List.pairwise_lt_range).imp fun h => hg _ _ h

theorem pairwise_singleton (a : Addr) : [a].Pairwise (· < ·) := List.pairwise_singleton _ a

theorem pair_lt {c a b : ℕ} (h : a < b) : [c, a] < [c, b] :=
  List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl, List.cons_lt_cons_of_lt h⟩)

theorem patKey_append (r : ℕ) (s : Bool) (π : List ℕ) (t : ℕ) :
    patKey r s (π ++ [t]) = patKey r s π ++ [t + 3] := by
  simp [patKey]

variable (j : Instance) {M : List Addr} (hM : M.Pairwise (· < ·))
  (hmem : ∀ a, a ∈ M ↔ valid j a = true)
include hM hmem

theorem filter_eq {p : Addr → Bool} {E : List Addr} (hE : E.Pairwise (· < ·))
    (hEm : ∀ a, a ∈ E ↔ valid j a = true ∧ p a = true) : M.filter p = E :=
  List.Pairwise.eq_of_mem_iff (hM.filter p) hE fun a => by simp [hmem, hEm]

theorem filter_sym :
    M.filter (fun a => relAddr j trwSym ![a]) = (List.range j.sig.length).map Addr.sym := by
  refine filter_eq j hM hmem (pairwise_range_map (fun a b h => ?_) _) fun a => ?_
  · show [0] ++ [a] < [0] ++ [b]
    exact key_lt_append (List.cons_lt_cons_of_lt h)
  · cases a <;> simp [relAddr, valid]

theorem filter_rule :
    M.filter (fun a => relAddr j trwRule ![a]) = (List.range j.rules.length).map Addr.rule := by
  refine filter_eq j hM hmem (pairwise_range_map (fun a b h => ?_) _) fun a => ?_
  · show [1] ++ [a] < [1] ++ [b]
    exact key_lt_append (List.cons_lt_cons_of_lt h)
  · cases a <;> simp [relAddr, valid]

theorem digits_sym {k : ℕ} (hk : k < j.sig.length) :
    digitsOf (relAddr j) M (.sym k) =
      (List.range (Pat.binLen (j.sig.getD k 0))).map (Addr.abit k) := by
  refine filter_eq j hM hmem (pairwise_range_map (fun a b h => ?_) _) fun a => ?_
  · show [0, k] ++ [a] < [0, k] ++ [b]
    exact key_lt_append (List.cons_lt_cons_of_lt h)
  · cases a <;> simp [relAddr, valid]
    constructor <;> rintro ⟨h1, h2⟩ <;> subst_vars <;> simp_all

theorem valueOf_sym {k : ℕ} (hk : k < j.sig.length) :
    valueOf (relAddr j) M (.sym k) = j.sig.getD k 0 := by
  rw [valueOf, digits_sym j hM hmem hk, List.map_map]
  conv_rhs => rw [← numOf_binLen (j.sig.getD k 0)]
  congr 1

omit hM hmem in
theorem subOf_append_single (r : ℕ) (s : Bool) (π : List ℕ) (t : ℕ) :
    subOf j r s (π ++ [t]) = (subOf j r s π).bind fun q =>
      match q with
      | .app _ ps => ps[t]?
      | .var _ => none := by
  simp only [subOf, subAt_append_single, Option.bind_assoc]

omit hM hmem in
theorem length_paths_app (f : ℕ) (ps : List Pat) :
    (paths (.app f ps)).length = 1 + (ps.map fun q => (paths q).length).sum := by
  rw [paths, List.length_cons, List.length_flatMap, add_comm]
  congr 1
  rw [← sum_finRange_getElem ps fun q => (paths q).length]
  simp

theorem digits_var {r : ℕ} {s : Bool} {π : List ℕ} {x : ℕ} (h : subOf j r s π = some (.var x)) :
    digitsOf (relAddr j) M (.node r s π) = (List.range (Pat.binLen x)).map (Addr.vbit r s π) := by
  refine filter_eq j hM hmem (pairwise_range_map (fun a b hab => ?_) _) fun a => ?_
  · exact key_lt_append (pair_lt hab)
  · cases a <;> simp [relAddr, valid]
    constructor
    · intro hh; obtain ⟨_, ht, _⟩ := hh; subst_vars; simp_all
    · rintro ⟨hv, h1, h2, h3⟩; subst_vars; rw [h] at hv; simpa using hv

theorem valueOf_var {r : ℕ} {s : Bool} {π : List ℕ} {x : ℕ} (h : subOf j r s π = some (.var x)) :
    valueOf (relAddr j) M (.node r s π) = x := by
  rw [valueOf, digits_var j hM hmem h, List.map_map]
  conv_rhs => rw [← numOf_binLen x]
  congr 1
  apply List.map_congr_left
  intro t _
  simp [relAddr, h]

theorem tally_app {r : ℕ} {s : Bool} {π : List ℕ} {f : ℕ} {ps : List Pat}
    (h : subOf j r s π = some (.app f ps)) : tallyOf (relAddr j) M (.node r s π) = f := by
  rw [tallyOf, filter_eq j hM hmem (p := fun m => relAddr j trwMarkOf ![m, Addr.node r s π])
    (E := (List.range f).map (Addr.mark r s π))
    (pairwise_range_map (fun a b hab => key_lt_append (pair_lt hab)) _)]
  · simp
  · intro a
    cases a <;> simp [relAddr, valid]
    constructor
    · intro hh; obtain ⟨_, ht, _⟩ := hh; subst_vars; simp_all
    · rintro ⟨hv, h1, h2, h3⟩; subst_vars; rw [h] at hv; simpa using hv

theorem children_app {r : ℕ} {s : Bool} {π : List ℕ} {f : ℕ} {ps : List Pat}
    (h : subOf j r s π = some (.app f ps)) :
    childrenOf (relAddr j) M (.node r s π) =
      (List.range ps.length).map fun t => Addr.node r s (π ++ [t]) := by
  refine filter_eq j hM hmem (pairwise_range_map (fun a b hab => ?_) _) fun a => ?_
  · show patKey r s (π ++ [a]) ++ [0, 0] < patKey r s (π ++ [b]) ++ [0, 0]
    rw [patKey_append, patKey_append, List.append_assoc, List.append_assoc]
    exact key_lt_append (List.cons_lt_cons_of_lt (by omega))
  · cases a with
    | node r' s' π' =>
      simp only [List.mem_map, List.mem_range, Addr.node.injEq, valid, relAddr,
        Matrix.cons_val_zero, Matrix.cons_val_one, decide_eq_true_eq]
      constructor
      · rintro ⟨t, ht, rfl, rfl, rfl⟩
        refine ⟨?_, rfl, rfl, by simp, List.dropLast_concat⟩
        simp [subOf_append_single, h, ht]
      · rintro ⟨hv, rfl, rfl, hne, hdl⟩
        have hπ : π' = π ++ [π'.getLast hne] := by
          conv_lhs => rw [← List.dropLast_append_getLast hne]
          rw [hdl]
        rw [hπ, subOf_append_single, h] at hv
        refine ⟨π'.getLast hne, ?_, rfl, rfl, hπ.symm⟩
        by_contra hc
        simp [List.getElem?_eq_none (Nat.le_of_not_lt hc)] at hv
    | _ => simp [relAddr]

theorem readPat_node : ∀ (q : Pat) (r : ℕ) (s : Bool) (π : List ℕ) (k : ℕ),
    subOf j r s π = some q → (paths q).length ≤ k → readPat (relAddr j) M k (.node r s π) = q
  | .var x, r, s, π, k, h, hk => by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [paths] at hk; omega⟩
    have hv : relAddr j trwIsVar ![Addr.node r s π] = true := by simp [relAddr, h]
    rw [readPat]; simp only [hv, ↓reduceIte, valueOf_var j hM hmem h]
  | .app f ps, r, s, π, k, h, hk => by
    have ih : ∀ q ∈ ps, ∀ (r : ℕ) (s : Bool) (π : List ℕ) (k : ℕ),
        subOf j r s π = some q → (paths q).length ≤ k →
          readPat (relAddr j) M k (.node r s π) = q :=
      fun q _ => readPat_node q
    rw [length_paths_app] at hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hv : relAddr j trwIsVar ![Addr.node r s π] = false := by simp [relAddr, h]
    rw [readPat]; simp only [hv, Bool.false_eq_true, ↓reduceIte, tally_app j hM hmem h,
      children_app j hM hmem h]
    congr 1
    apply List.ext_getElem (by simp)
    intro t h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range]
    refine ih _ (List.getElem_mem _) r s _ k ?_ ?_
    · simp [subOf_append_single, h, List.getElem?_eq_getElem h2]
    · have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun q => (paths q).length)
        (List.getElem_mem h2))
      omega

omit hM hmem in
theorem length_paths_le_total (p : Pat) : (paths p).length ≤ total p := by
  have := List.sum_le_sum (l := paths p) (f := fun _ => 1)
    (g := fun ρ => ((subAt p ρ).map weight).getD 0) fun ρ hρ => by
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp ((mem_paths p ρ).mp hρ)
      rw [hq]; cases q <;> simp [weight]
  simpa [total] using this

theorem length_M : M.length = (addrs j).length :=
  ((List.perm_ext_iff_of_nodup hM.nodup (nodup_addrs j)).mpr
    fun a => by rw [hmem, mem_addrs]).length_eq

theorem readRoot_rule {r : ℕ} (hr : r < j.rules.length) (s : Bool) :
    readRoot (relAddr j) M (if s then trwRhs else trwLhs) (.rule r) =
      if s then j.rules[r].rhs else j.rules[r].lhs := by
  have hsub : subOf j r s [] = some (if s then j.rules[r].rhs else j.rules[r].lhs) := by
    simp [subOf, sideOf, List.getElem?_eq_getElem hr, subAt_nil]
  have hf : M.filter (fun n => relAddr j (if s then trwRhs else trwLhs) ![Addr.rule r, n]) =
      [Addr.node r s ([] : List ℕ)] := by
    refine filter_eq j hM hmem (pairwise_singleton _) fun a => ?_
    cases a with
    | node r' s' π' =>
      cases s <;> simp [relAddr, valid] <;>
        constructor <;> intro hh <;> simp_all [subOf, sideOf, subAt_nil]
    | _ => cases s <;> simp [relAddr]
  rw [readRoot, ← List.head?_filter, hf, List.head?_cons]
  refine readPat_node j hM hmem _ r s [] _ hsub ?_
  rw [length_M j hM hmem, length_addrs]
  have h1 := length_paths_le_total (if s then j.rules[r].rhs else j.rules[r].lhs)
  have h2 := List.le_sum_of_mem (List.mem_map_of_mem
    (f := fun ru : Rule => total ru.lhs + total ru.rhs) (List.getElem_mem hr))
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢ <;> omega

/-- Reading the encoding of `j` along the increasing enumeration of its addresses gives back
`j`. -/
theorem readInstance_addrs : readInstance (relAddr j) M = j := by
  obtain ⟨sig, rules⟩ := j
  simp only [readInstance, Instance.mk.injEq]
  constructor
  · rw [filter_sym _ hM hmem]
    apply List.ext_getElem (by simp)
    intro k h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [valueOf_sym _ hM hmem h2]
    simp [List.getElem?_eq_getElem h2]
  · rw [filter_rule _ hM hmem]
    apply List.ext_getElem (by simp)
    intro r h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hl := readRoot_rule ⟨sig, rules⟩ hM hmem h2 false
    have hr := readRoot_rule ⟨sig, rules⟩ hM hmem h2 true
    simp only [Bool.false_eq_true, ↓reduceIte] at hl hr
    rw [hl, hr]

end RoundTrip

/-! ## Well-formedness -/

fo_predicates Language.termRewriting trw

/-- **Well-formedness**, the shape conditions under which a structure encodes exactly one
instance (up to the layout of the order). -/
structure IsWF (A : Type) [L.Structure A] : Prop where
  /-- `le` is reflexive. -/
  le_refl : ∀ x : A, TRWLe x x
  /-- `le` is antisymmetric. -/
  le_antisymm : ∀ x y : A, TRWLe x y → TRWLe y x → x = y
  /-- `le` is transitive. -/
  le_trans : ∀ x y z : A, TRWLe x y → TRWLe y z → TRWLe x z
  /-- `le` is total. -/
  le_total : ∀ x y : A, TRWLe x y ∨ TRWLe y x
  /-- Every element is a symbol, a rule, a node, a digit or a tally element. -/
  kind : ∀ x : A, TRWSym x ∨ TRWRule x ∨ TRWNode x ∨ (∃ o, TRWBitOf x o) ∨ ∃ n, TRWMarkOf x n
  /-- A symbol is neither a rule nor a node. -/
  sym_excl : ∀ x : A, TRWSym x → ¬TRWRule x ∧ ¬TRWNode x
  /-- A rule is not a node. -/
  rule_excl : ∀ x : A, TRWRule x → ¬TRWNode x
  /-- A digit is neither a symbol, nor a rule, nor a node. -/
  bit_excl : ∀ b o : A, TRWBitOf b o → ¬TRWSym b ∧ ¬TRWRule b ∧ ¬TRWNode b
  /-- A tally element is neither a symbol, nor a rule, nor a node. -/
  mark_excl : ∀ m n : A, TRWMarkOf m n → ¬TRWSym m ∧ ¬TRWRule m ∧ ¬TRWNode m
  /-- A digit is not a tally element. -/
  bit_mark_excl : ∀ b o m n : A, TRWBitOf b o → TRWMarkOf m n → b ≠ m
  /-- Variables are nodes. -/
  isVar_node : ∀ x : A, TRWIsVar x → TRWNode x
  /-- Only digits are marked `1`. -/
  one_bit : ∀ x : A, TRWOne x → ∃ o, TRWBitOf x o
  /-- A digit belongs to a symbol or to a variable node. -/
  bitOf_owner : ∀ b o : A, TRWBitOf b o → TRWSym o ∨ TRWIsVar o
  /-- A tally element belongs to an application node. -/
  markOf_owner : ∀ m n : A, TRWMarkOf m n → TRWNode n ∧ ¬TRWIsVar n
  /-- `lhs` attaches nodes to rules. -/
  lhs_typed : ∀ r n : A, TRWLhs r n → TRWRule r ∧ TRWNode n
  /-- `rhs` attaches nodes to rules. -/
  rhs_typed : ∀ r n : A, TRWRhs r n → TRWRule r ∧ TRWNode n
  /-- An argument is a node after its parent, which is an application node. -/
  child_typed : ∀ p c : A, TRWChild p c →
    (TRWNode p ∧ ¬TRWIsVar p) ∧ TRWNode c ∧ TRWLe p c ∧ p ≠ c
  /-- A digit belongs to one number. -/
  bitOf_fun : ∀ b o o' : A, TRWBitOf b o → TRWBitOf b o' → o = o'
  /-- A tally element belongs to one node. -/
  markOf_fun : ∀ m n n' : A, TRWMarkOf m n → TRWMarkOf m n' → n = n'
  /-- Every rule has exactly one left-hand side. -/
  lhs_unique : ∀ r : A, TRWRule r → ∃ n, TRWLhs r n ∧ ∀ m, TRWLhs r m → m = n
  /-- Every rule has exactly one right-hand side. -/
  rhs_unique : ∀ r : A, TRWRule r → ∃ n, TRWRhs r n ∧ ∀ m, TRWRhs r m → m = n
  /-- Every node is the root of a side of a rule, or an argument of a node. -/
  node_attached : ∀ n : A, TRWNode n → ∃ x, TRWLhs x n ∨ TRWRhs x n ∨ TRWChild x n
  /-- A node is attached to one element only. -/
  attach_unique : ∀ n x y : A, (TRWLhs x n ∨ TRWRhs x n ∨ TRWChild x n) →
    (TRWLhs y n ∨ TRWRhs y n ∨ TRWChild y n) → x = y
  /-- No node is the root of both sides of a rule. -/
  lhs_rhs_excl : ∀ x n : A, ¬(TRWLhs x n ∧ TRWRhs x n)
  /-- Every symbol and every variable carries at least one digit. -/
  has_bit : ∀ o : A, TRWSym o ∨ TRWIsVar o → ∃ b, TRWBitOf b o
  /-- No leading zero: the last digit of a number with several digits is `1`. -/
  leading_one : ∀ b o : A, TRWBitOf b o → (∀ c, TRWBitOf c o → TRWLe c b) →
    (∃ c, TRWBitOf c o ∧ c ≠ b) → TRWOne b

/-- **The well-formedness sentence**: the first-order sentence expressing `IsWF`. -/
noncomputable def wfSentence : L.Sentence :=
  fo% (∀ x, trwLe(x, x)) ∧
    (∀ x y, trwLe(x, y) ∧ trwLe(y, x) → x ≐ y) ∧
    (∀ x y z, trwLe(x, y) ∧ trwLe(y, z) → trwLe(x, z)) ∧
    (∀ x y, trwLe(x, y) ∨ trwLe(y, x)) ∧
    (∀ x, trwSym(x) ∨ trwRule(x) ∨ trwNode(x) ∨ (∃ o, trwBitOf(x, o)) ∨
      (∃ n, trwMarkOf(x, n))) ∧
    (∀ x, trwSym(x) → ¬ trwRule(x) ∧ ¬ trwNode(x)) ∧
    (∀ x, trwRule(x) → ¬ trwNode(x)) ∧
    (∀ b o, trwBitOf(b, o) → ¬ trwSym(b) ∧ ¬ trwRule(b) ∧ ¬ trwNode(b)) ∧
    (∀ m n, trwMarkOf(m, n) → ¬ trwSym(m) ∧ ¬ trwRule(m) ∧ ¬ trwNode(m)) ∧
    (∀ b o m n, trwBitOf(b, o) ∧ trwMarkOf(m, n) → ¬ b ≐ m) ∧
    (∀ x, trwIsVar(x) → trwNode(x)) ∧
    (∀ x, trwOne(x) → ∃ o, trwBitOf(x, o)) ∧
    (∀ b o, trwBitOf(b, o) → trwSym(o) ∨ trwIsVar(o)) ∧
    (∀ m n, trwMarkOf(m, n) → trwNode(n) ∧ ¬ trwIsVar(n)) ∧
    (∀ r n, trwLhs(r, n) → trwRule(r) ∧ trwNode(n)) ∧
    (∀ r n, trwRhs(r, n) → trwRule(r) ∧ trwNode(n)) ∧
    (∀ p c, trwChild(p, c) →
      (trwNode(p) ∧ ¬ trwIsVar(p)) ∧ trwNode(c) ∧ trwLe(p, c) ∧ ¬ p ≐ c) ∧
    (∀ b o o', trwBitOf(b, o) ∧ trwBitOf(b, o') → o ≐ o') ∧
    (∀ m n n', trwMarkOf(m, n) ∧ trwMarkOf(m, n') → n ≐ n') ∧
    (∀ r, trwRule(r) → ∃ n, trwLhs(r, n) ∧ ∀ m, trwLhs(r, m) → m ≐ n) ∧
    (∀ r, trwRule(r) → ∃ n, trwRhs(r, n) ∧ ∀ m, trwRhs(r, m) → m ≐ n) ∧
    (∀ n, trwNode(n) → ∃ x, trwLhs(x, n) ∨ trwRhs(x, n) ∨ trwChild(x, n)) ∧
    (∀ n x y, (trwLhs(x, n) ∨ trwRhs(x, n) ∨ trwChild(x, n)) ∧
      (trwLhs(y, n) ∨ trwRhs(y, n) ∨ trwChild(y, n)) → x ≐ y) ∧
    (∀ x n, ¬ (trwLhs(x, n) ∧ trwRhs(x, n))) ∧
    (∀ o, trwSym(o) ∨ trwIsVar(o) → ∃ b, trwBitOf(b, o)) ∧
    (∀ b o, trwBitOf(b, o) ∧ (∀ c, trwBitOf(c, o) → trwLe(c, b)) ∧
      (∃ c, trwBitOf(c, o) ∧ ¬ c ≐ b) → trwOne(b))

/-- The well-formed structures, as a decision problem. -/
noncomputable def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence

theorem realize_wfSentence {A : Type} [L.Structure A] : A ⊨ wfSentence ↔ IsWF A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_inf, Formula.realize_sup, Formula.realize_not,
    Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one, and_imp]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23, h24, h25, h26⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23, h24, h25, h26⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23, h24, h25, h26⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23, h24, h25, h26⟩

/-! ## Encodings are well-formed -/

section EncodingWF

/-- The structure of an encoding, on the addresses of an instance. -/
abbrev addrStr (j : Instance) : L.Structure {a : Addr // valid j a = true} where
  funMap f := isEmptyElim f
  RelMap R x := relAddr j R (fun k => (x k).val) = true

theorem addr_rel₁ (j : Instance) (R : L.Relations 1) (u : {a : Addr // valid j a = true}) :
    @RelMap L _ (addrStr j) _ R ![u] ↔ relAddr j R ![u.val] = true := by
  show relAddr j R _ = true ↔ _
  congr! 2; ext k; fin_cases k; rfl

theorem addr_rel₂ (j : Instance) (R : L.Relations 2) (u v : {a : Addr // valid j a = true}) :
    @RelMap L _ (addrStr j) _ R ![u, v] ↔ relAddr j R ![u.val, v.val] = true := by
  show relAddr j R _ = true ↔ _
  congr! 2; ext k; fin_cases k <;> rfl

theorem subOf_append_isSome {j : Instance} {r : ℕ} {s : Bool} {π : List ℕ} {t : ℕ}
    (h : (subOf j r s (π ++ [t])).isSome) : ∃ f ps, subOf j r s π = some (.app f ps) := by
  rw [subOf_append_single] at h
  cases h' : subOf j r s π with
  | none => simp [h'] at h
  | some q =>
    cases q with
    | var x => simp [h'] at h
    | app f ps => exact ⟨f, ps, rfl⟩

theorem node_key_lt (r : ℕ) (s : Bool) (π : List ℕ) (t : ℕ) :
    (Addr.node r s π).key < (Addr.node r s (π ++ [t])).key := by
  show patKey r s π ++ [0, 0] < patKey r s (π ++ [t]) ++ [0, 0]
  rw [patKey_append, List.append_assoc]
  exact key_lt_append (List.cons_lt_cons_of_lt (by omega))

theorem binLen_ge_two {a : ℕ} (h : 2 ≤ Pat.binLen a) : a ≠ 0 := by
  rintro rfl; simp [Pat.binLen] at h

theorem testBit_top {a : ℕ} (h : 2 ≤ Pat.binLen a) : a.testBit (Pat.binLen a - 1) = true := by
  have := Nat.testBit_log2 (binLen_ge_two h)
  rw [Nat.log2_eq_log_two] at this
  simpa [Pat.binLen] using this

theorem attach_eq {j : Instance} {x n : Addr}
    (h : relAddr j trwLhs ![x, n] = true ∨ relAddr j trwRhs ![x, n] = true ∨
      relAddr j trwChild ![x, n] = true) :
    ∃ r s π, n = .node r s π ∧ x = if π = [] then .rule r else .node r s π.dropLast := by
  cases x <;> cases n <;> simp [relAddr] at h
  · obtain ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ := h <;> simp
  · obtain ⟨rfl, rfl, hne, rfl⟩ := h; simp [hne]

theorem abit_key_lt {k t u : ℕ} (h : t < u) : (Addr.abit k t).key < (Addr.abit k u).key :=
  show [0, k] ++ [t] < [0, k] ++ [u] from key_lt_append (List.cons_lt_cons_of_lt h)

theorem vbit_key_lt {r : ℕ} {s : Bool} {π : List ℕ} {t u : ℕ} (h : t < u) :
    (Addr.vbit r s π t).key < (Addr.vbit r s π u).key :=
  key_lt_append (pair_lt h)

theorem isWF_addr (j : Instance) : @IsWF {a : Addr // valid j a = true} (addrStr j) := by
  let := addrStr j
  constructor
  all_goals simp only [TRWLe, TRWSym, TRWRule, TRWNode, TRWIsVar, TRWOne, TRWBitOf, TRWMarkOf,
    TRWLhs, TRWRhs, TRWChild, addr_rel₁, addr_rel₂, Subtype.forall, Subtype.exists, ne_eq,
    Subtype.mk.injEq]
  case le_refl => intro a _; simp [relAddr]
  case le_antisymm =>
    intro a _ b _ h1 h2
    simp only [relAddr, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    exact Addr.key_injective (le_antisymm (of_decide_eq_true h1) (of_decide_eq_true h2))
  case le_trans =>
    intro a _ b _ c _ h1 h2
    simp only [relAddr, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 ⊢
    exact decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2))
  case le_total =>
    intro a _ b _
    simp only [relAddr, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases le_total a.key b.key with h | h
    · exact Or.inl (decide_eq_true h)
    · exact Or.inr (decide_eq_true h)
  case kind =>
    intro a ha
    cases a with
    | abit k t =>
      simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at ha
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨.sym k, by simp [valid, ha.1], by simp [relAddr]⟩)))
    | mark r s π t =>
      have := valid_sub j (Or.inl ha)
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨.node r s π, by simpa [valid] using this,
        by simp [relAddr]⟩)))
    | vbit r s π t =>
      have := valid_sub j (Or.inr ha)
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨.node r s π, by simpa [valid] using this,
        by simp [relAddr]⟩)))
    | _ => simp [relAddr]
  case sym_excl => intro a _; cases a <;> simp [relAddr]
  case rule_excl => intro a _; cases a <;> simp [relAddr]
  case bit_excl => intro a _ b _; cases a <;> cases b <;> simp [relAddr]
  case mark_excl => intro a _ b _; cases a <;> cases b <;> simp [relAddr]
  case bit_mark_excl =>
    intro a _ b _ c _ d _ h1 h2 h3
    subst h3
    cases a <;> cases b <;> cases d <;> simp [relAddr] at h1 h2
  case isVar_node => intro a _; cases a <;> simp [relAddr]
  case one_bit =>
    intro a ha h
    cases a with
    | abit k t =>
      simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at ha
      exact ⟨.sym k, by simp [valid, ha.1], by simp [relAddr]⟩
    | vbit r s π t =>
      have := valid_sub j (Or.inr ha)
      exact ⟨.node r s π, by simpa [valid] using this, by simp [relAddr]⟩
    | _ => simp [relAddr] at h
  case bitOf_owner =>
    intro a ha b _ h
    cases a <;> cases b <;> simp [relAddr] at h ⊢
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨x, hx, -⟩ := (valid_vbit j _ _ _ _).mp ha
    simp [hx]
  case markOf_owner =>
    intro a ha b _ h
    cases a <;> cases b <;> simp [relAddr] at h ⊢
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨f, ps, hx, -⟩ := (valid_mark j _ _ _ _).mp ha
    simp [hx]
  case lhs_typed => intro a _ b _; cases a <;> cases b <;> simp [relAddr]
  case rhs_typed => intro a _ b _; cases a <;> cases b <;> simp [relAddr]
  case child_typed =>
    intro a _ b hb h
    cases a with
    | node r s π =>
      cases b with
      | node r' s' π' =>
        simp only [relAddr, Matrix.cons_val_zero, Matrix.cons_val_one, decide_eq_true_eq] at h
        obtain ⟨rfl, rfl, hne, hdl⟩ := h
        have hπ : π' = π ++ [π'.getLast hne] := by
          conv_lhs => rw [← List.dropLast_append_getLast hne]
          rw [hdl]
        rw [hπ] at hb ⊢
        obtain ⟨f, ps, hf⟩ := subOf_append_isSome ((valid_node j _ _ _).mp hb)
        refine ⟨⟨by simp [relAddr], by simp [relAddr, hf]⟩, by simp [relAddr], ?_, ?_⟩
        · simp only [relAddr, Matrix.cons_val_zero, Matrix.cons_val_one]
          exact decide_eq_true (le_of_lt (node_key_lt _ _ _ _))
        · intro h
          injection h with _ _ h3
          have := congrArg List.length h3
          simp at this
      | _ => simp [relAddr] at h
    | _ => cases b <;> simp [relAddr] at h
  case bitOf_fun =>
    intro a _ b _ c _ h1 h2
    cases a <;> cases b <;> cases c <;> simp [relAddr] at h1 h2 ⊢ <;> simp_all
  case markOf_fun =>
    intro a _ b _ c _ h1 h2
    cases a <;> cases b <;> cases c <;> simp [relAddr] at h1 h2 ⊢
    simp_all
  case lhs_unique =>
    intro a ha h
    cases a with
    | rule r =>
      have hr : r < j.rules.length := by simpa [valid] using ha
      refine ⟨.node r false [], ?_, by simp [relAddr], fun m _ hm => ?_⟩
      · simp [valid, subOf, sideOf, List.getElem?_eq_getElem hr, subAt_nil]
      · cases m <;> simp [relAddr] at hm; simp [hm]
    | _ => simp [relAddr] at h
  case rhs_unique =>
    intro a ha h
    cases a with
    | rule r =>
      have hr : r < j.rules.length := by simpa [valid] using ha
      refine ⟨.node r true [], ?_, by simp [relAddr], fun m _ hm => ?_⟩
      · simp [valid, subOf, sideOf, List.getElem?_eq_getElem hr, subAt_nil]
      · cases m <;> simp [relAddr] at hm; simp [hm]
    | _ => simp [relAddr] at h
  case node_attached =>
    intro n hn h
    cases n with
    | node r s π =>
      have hs := (valid_node j _ _ _).mp hn
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
      by_cases hπ : π = []
      · subst hπ
        refine ⟨.rule r, by simpa [valid] using lt_of_subOf j hq, ?_⟩
        cases s <;> simp [relAddr]
      · have hπ' : π = π.dropLast ++ [π.getLast hπ] := (List.dropLast_append_getLast hπ).symm
        rw [hπ'] at hs
        obtain ⟨f, ps, hf⟩ := subOf_append_isSome hs
        refine ⟨.node r s π.dropLast, by simp [valid, hf], Or.inr (Or.inr ?_)⟩
        simp [relAddr, hπ]
    | _ => simp [relAddr] at h
  case attach_unique =>
    intro n _ x _ y _ hx hy
    obtain ⟨r, s, π, rfl, rfl⟩ := attach_eq hx
    obtain ⟨r', s', π', h', rfl⟩ := attach_eq hy
    cases h'
    rfl
  case lhs_rhs_excl =>
    intro x _ n _ ⟨h1, h2⟩
    cases x <;> cases n <;> simp [relAddr] at h1 h2
    simp_all
  case has_bit =>
    intro o ho h
    cases o with
    | sym k =>
      have hk : k < j.sig.length := by simpa [valid] using ho
      exact ⟨.abit k 0, by simp [valid, hk]; exact binLen_pos _, by simp [relAddr]⟩
    | node r s π =>
      cases hq : subOf j r s π with
      | none => simp [relAddr, hq] at h
      | some q =>
        cases q with
        | var x =>
          exact ⟨.vbit r s π 0, (valid_vbit j _ _ _ _).mpr ⟨x, hq, binLen_pos x⟩,
            by simp [relAddr]⟩
        | app f ps => simp [relAddr, hq] at h
    | _ => simp [relAddr] at h
  case leading_one =>
    intro b hb o _ h hmax hex
    cases b with
    | abit k t =>
      cases o with
      | sym k' =>
        simp only [relAddr, Matrix.cons_val_zero, Matrix.cons_val_one, decide_eq_true_eq] at h
        subst k'
        simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hb
        obtain ⟨hk, ht⟩ := hb
        obtain ⟨c, hc, hbc, hne⟩ := hex
        cases c with
        | abit k'' u =>
          simp only [relAddr, Matrix.cons_val_zero, Matrix.cons_val_one, decide_eq_true_eq]
            at hbc
          subst k''
          simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hc
          have htop : t = Pat.binLen (j.sig.getD k 0) - 1 := by
            by_contra hcon
            have hle := hmax (.abit k (Pat.binLen (j.sig.getD k 0) - 1))
              (by
                simp only [valid, Bool.and_eq_true, decide_eq_true_eq]
                have := binLen_pos (j.sig.getD k 0); omega)
              (by simp [relAddr])
            simp only [relAddr, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
            exact absurd (of_decide_eq_true hle) (not_le.mpr (abit_key_lt (by omega)))
          have h2 : 2 ≤ Pat.binLen (j.sig.getD k 0) := by
            have : u ≠ t := fun e => hne (by rw [e])
            omega
          simp only [relAddr, Matrix.cons_val_zero]
          rw [htop]
          exact testBit_top h2
        | _ => simp [relAddr] at hbc
      | _ => simp [relAddr] at h
    | vbit r s π t =>
      cases o with
      | node r' s' π' =>
        simp only [relAddr, Matrix.cons_val_zero, Matrix.cons_val_one, decide_eq_true_eq] at h
        obtain ⟨h1, h2, h3⟩ := h
        subst r' s' π'
        obtain ⟨x, hx, ht⟩ := (valid_vbit j _ _ _ _).mp hb
        obtain ⟨c, hc, hbc, hne⟩ := hex
        cases c with
        | vbit r'' s'' π'' u =>
          simp only [relAddr, Matrix.cons_val_zero, Matrix.cons_val_one, decide_eq_true_eq]
            at hbc
          obtain ⟨h1, h2, h3⟩ := hbc
          subst r'' s'' π''
          obtain ⟨x', hx', hu⟩ := (valid_vbit j _ _ _ _).mp hc
          rw [hx] at hx'; cases hx'
          have htop : t = Pat.binLen x - 1 := by
            by_contra hcon
            have hle := hmax (.vbit r s π (Pat.binLen x - 1))
              ((valid_vbit j _ _ _ _).mpr ⟨x, hx, by have := binLen_pos x; omega⟩)
              (by simp [relAddr])
            simp only [relAddr, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
            exact absurd (of_decide_eq_true hle) (not_le.mpr (vbit_key_lt (by omega)))
          have h2 : 2 ≤ Pat.binLen x := by
            have : u ≠ t := fun e => hne (by rw [e])
            omega
          simp only [relAddr, Matrix.cons_val_zero, hx]
          rw [htop]
          exact testBit_top h2
        | _ => simp [relAddr] at hbc
      | _ => simp [relAddr] at h
    | _ => cases o <;> simp [relAddr] at h

theorem encoding_isWF (i : Instance) : IsWF (encoding.Univ i) := isWF_addr (capInstance i)

end EncodingWF

/-! ## Faithfulness -/

section Faithful

theorem relOf_encoding (i : Instance) {n : ℕ} (R : L.Relations n) (x : Fin n → encoding.Univ i) :
    relAddr (capInstance i) R (Subtype.val ∘ x) = relOf (encoding.Univ i) R x := by
  rw [relOf, Encoding.relMap_iff]
  exact Bool.decide_eq_true.symm

theorem le_encoding (i : Instance) (u v : encoding.Univ i) :
    RelMap trwLe ![u, v] ↔ u.val ≤ v.val := by
  rw [Encoding.relMap_iff, Addr.le_iff]
  show relAddr (capInstance i) trwLe (fun k => (![u, v] k).val) = true ↔ _
  simp [relAddr]

theorem exists_sorted (i : Instance) :
    ∃ l : List (Univ i), l.Nodup ∧ (∀ a, a ∈ l) ∧ l.Pairwise (· ≤ ·) :=
  ⟨(Finset.univ : Finset (Univ i)).sort (· ≤ ·), Finset.sort_nodup _ _,
    fun _ => (Finset.mem_sort _).mpr (Finset.mem_univ _), Finset.pairwise_sort _ _⟩

/-- On an encoded instance, the problem asks exactly whether the capped instance is a
yes-instance. -/
theorem problem_encoding (i : Instance) :
    problem (encoding.Univ i) ↔ IsYes (capInstance i) := by
  have key : ∀ l : List (encoding.Univ i), Enumerates l →
      readInstance (relOf (encoding.Univ i)) l = capInstance i := by
    intro l ⟨hnd, hall, hpw⟩
    refine (readInstance_map Subtype.val (relα := relOf (encoding.Univ i))
      (relβ := relAddr (capInstance i)) (fun R x => relOf_encoding i R x) l).symm.trans ?_
    refine readInstance_addrs (capInstance i) ?_ ?_
    · refine List.pairwise_map.mpr ((hpw.and hnd).imp fun {u v} ⟨h1, h2⟩ => ?_)
      exact lt_of_le_of_ne ((le_encoding i u v).mp h1) fun e => h2 (Subtype.ext e)
    · intro a
      constructor
      · intro ha
        obtain ⟨u, -, rfl⟩ := List.mem_map.mp ha
        exact u.property
      · intro ha
        exact List.mem_map.mpr ⟨⟨a, ha⟩, hall _, rfl⟩
  constructor
  · rintro ⟨l, hl, hy⟩
    rwa [key l hl] at hy
  · intro hy
    obtain ⟨l, h1, h2, h3⟩ := exists_sorted i
    have hl : Enumerates (A := encoding.Univ i) l :=
      ⟨h1, h2, h3.imp fun {u v} h => (le_encoding i u v).mpr h⟩
    exact ⟨l, hl, by rwa [key l hl]⟩

/-- **Faithfulness**: an instance is a yes-instance exactly when its encoding is well-formed
and a yes-instance of `problem`. -/
theorem faithful : encoding.Faithful IsYes (wellFormed ⊓ problem) := by
  intro i
  rw [DecisionProblem.min_holds, wellFormed, DecisionProblem.ofSentence_holds,
    realize_wfSentence, problem_encoding, isYes_capInstance]
  exact ⟨fun h => ⟨encoding_isWF i, h⟩, fun h => h.2⟩

end Faithful

/-! ## The decoder -/

/-! ### Reading a pattern on a budget

The decoder reads the patterns with `Coding.Budget.fix`: every node read spends one unit of
a budget, the number of elements of the structure. -/

section BudgetReader

variable {N : ℕ} (rel : ∀ {n : ℕ}, L.Relations n → (Fin n → Fin N) → Bool)
  (l : List (Fin N))

/-- The pattern rooted at the node `n`, read on a budget: every node read spends one unit. -/
def readPatB : Fin N → Coding.Budget Pat :=
  Coding.Budget.fix fun rec n =>
    if rel trwIsVar ![n] then pure (.var (valueOf rel l n))
    else do
      let ps ← (childrenOf rel l n).mapM rec
      pure (.app (tallyOf rel l n) ps)

/-- One step of `readPatB`: the function given to `Coding.Budget.fix`. -/
def readPatF (rec : Fin N → Coding.Budget Pat) (n : Fin N) : Coding.Budget Pat :=
  if rel trwIsVar ![n] then pure (.var (valueOf rel l n))
  else do
    let ps ← (childrenOf rel l n).mapM rec
    pure (.app (tallyOf rel l n) ps)

theorem readPatB_eq : readPatB rel l = Coding.Budget.fix (readPatF rel l) := rfl

theorem readPatF_var (rec : Fin N → Coding.Budget Pat) (n : Fin N)
    (hv : rel trwIsVar ![n] = true) : readPatF rel l rec n = pure (.var (valueOf rel l n)) := by
  simp [readPatF, hv]

theorem readPatF_app (rec : Fin N → Coding.Budget Pat) (n : Fin N)
    (hv : ¬rel trwIsVar ![n] = true) : readPatF rel l rec n =
      (childrenOf rel l n).mapM rec >>= fun ps => pure (.app (tallyOf rel l n) ps) := by
  simp [readPatF, hv]

/-- The pattern rooted at the first node that `side` attaches to the rule `r`, read with a
budget of the number of elements; `none` when the budget does not suffice. -/
def readRootB (side : L.Relations 2) (r : Fin N) : Option Pat :=
  match l.find? (fun n => rel side ![r, n]) with
  | some n => (readPatB rel l n).run l.length
  | none => some (.var 0)

/-- The rule `r` with both of its sides, when both are read within the budget. -/
def readRuleB (r : Fin N) : Option Rule :=
  match readRootB rel l trwLhs r, readRootB rel l trwRhs r with
  | some a, some b => some ⟨a, b⟩
  | _, _ => none

/-- The instance read off the elements `l` with the relations `rel`, as `readInstance`, with
every side of every rule read on a budget; `none` when a budget does not suffice. -/
def readInstanceB : Option Instance :=
  if (l.filter fun r => rel trwRule ![r]).all fun r => (readRuleB rel l r).isSome then
    some { sig := (l.filter fun s => rel trwSym ![s]).map (valueOf rel l)
           rules := (l.filter fun r => rel trwRule ![r]).filterMap (readRuleB rel l) }
  else none

open Coding Budget

theorem mapM_sound {β γ : Type} (g : β → Budget γ) (f : β → γ) :
    ∀ (cs : List β) (m : ℕ) (ps : List γ) (m' : ℕ),
    (∀ c ∈ cs, ∀ m p m', (g c).raw m = some (p, m') → p = f c) →
    (cs.mapM g).raw m = some (ps, m') → ps = cs.map f
  | [], m, ps, m', _, h => by
    simp only [List.mapM_nil, raw_pure, Option.some.injEq, Prod.mk.injEq] at h
    simp [← h.1]
  | c :: cs, m, ps, m', hg, h => by
    simp only [List.mapM_cons, raw_bind] at h
    rcases h1 : (g c).raw m with _ | ⟨p, m1⟩ <;> rw [h1] at h
    · simp at h
    · simp only at h
      rcases h2 : (cs.mapM g).raw m1 with _ | ⟨qs, m2⟩ <;> rw [h2] at h
      · simp at h
      · simp only [raw_pure, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, List.map_cons, hg c (by simp) m p m1 h1,
          mapM_sound g f cs m1 qs m2 (fun c' hc' => hg c' (by simp [hc'])) h2]

theorem mapM_total {β γ : Type} (g : β → Budget γ) (w : β → ℕ) (K : ℕ) :
    ∀ (cs : List β),
    (∀ c ∈ cs, ∀ m, w c ≤ m → m ≤ K → ∃ p, (g c).raw m = some (p, m - w c)) →
    ∀ m, (cs.map w).sum ≤ m → m ≤ K →
      ∃ ps, (cs.mapM g).raw m = some (ps, m - (cs.map w).sum)
  | [], _, m, _, _ => ⟨[], by simp⟩
  | c :: cs, hg, m, hs, hK => by
    simp only [List.map_cons, List.sum_cons] at hs ⊢
    obtain ⟨p, hp⟩ := hg c (by simp) m (by omega) hK
    obtain ⟨qs, hq⟩ := mapM_total g w K cs (fun c' hc' => hg c' (by simp [hc']))
      (m - w c) (by omega) (by omega)
    refine ⟨p :: qs, ?_⟩
    simp only [List.mapM_cons, raw_bind, hp, hq, raw_pure]
    congr 2
    omega

theorem fixAux_sound : ∀ (k : ℕ) (n : Fin N) (m : ℕ) (p : Pat) (m' : ℕ),
    (fixAux (readPatF rel l) k n).raw m = some (p, m') →
    ∀ d, k ≤ d → readPat rel l d n = p
  | 0, n, m, p, m', h, _, _ => by simp at h
  | k + 1, n, 0, p, m', h, _, _ => by simp at h
  | k + 1, n, m + 1, p, m', h, d, hd => by
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rw [raw_fixAux_succ] at h
    rw [readPat]
    split_ifs with hv
    · rw [readPatF_var rel l _ _ hv] at h
      simp only [raw_pure, Option.some.injEq, Prod.mk.injEq] at h
      exact h.1
    · rw [readPatF_app rel l _ _ hv] at h
      simp only [raw_bind] at h
      rcases h1 : ((childrenOf rel l n).mapM (fixAux (readPatF rel l) k)).raw m
        with _ | ⟨ps, m1⟩ <;> rw [h1] at h
      · simp at h
      · simp only [raw_pure, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, mapM_sound _ (readPat rel l d) _ _ _ _
          (fun c _ m p m' hc => (fixAux_sound k c m p m' hc d (by omega)).symm) h1]

theorem readRootB_sound (side : L.Relations 2) (r : Fin N) (p : Pat)
    (h : readRootB rel l side r = some p) : readRoot rel l side r = p := by
  unfold readRootB at h
  unfold readRoot
  split at h <;> rename_i heq
  · simp only [heq]
    obtain ⟨m', hm⟩ := run_eq_some.mp h
    rw [readPatB_eq, raw_fix] at hm
    exact fixAux_sound rel l _ _ _ _ _ hm _ le_rfl
  · simp only [heq]
    exact Option.some.inj h

theorem filterMap_eq_map' {β γ : Type} (f : β → Option γ) (g : β → γ) :
    ∀ L : List β, (∀ r ∈ L, f r = some (g r)) → L.filterMap f = L.map g
  | [], _ => rfl
  | a :: L, h => by
    rw [List.filterMap_cons, h a (by simp), List.map_cons,
      filterMap_eq_map' f g L (fun r hr => h r (by simp [hr]))]

theorem readRuleB_sound (r : Fin N) (h : (readRuleB rel l r).isSome) :
    readRuleB rel l r = some ⟨readRoot rel l trwLhs r, readRoot rel l trwRhs r⟩ := by
  have hl := readRootB_sound rel l trwLhs r
  have hr := readRootB_sound rel l trwRhs r
  unfold readRuleB at h ⊢
  revert h hl hr
  cases readRootB rel l trwLhs r <;> cases readRootB rel l trwRhs r <;> simp
  exact fun h1 h2 => ⟨h1.symm, h2.symm⟩

/-- When the reading on a budget succeeds, it gives the instance that `readInstance` reads. -/
theorem readInstanceB_sound {i : Instance} (h : readInstanceB rel l = some i) :
    readInstance rel l = i := by
  unfold readInstanceB at h
  split_ifs at h with hall
  cases h
  rw [List.all_eq_true] at hall
  simp only [readInstance, Instance.mk.injEq, true_and]
  exact (filterMap_eq_map' _ _ _ fun r hr => readRuleB_sound rel l r (hall r hr)).symm

end BudgetReader

/-! ### The budget suffices on well-formed structures -/

section Budget

variable (S : FinPresentation L)

/-- The `child` relation of a presented structure. -/
def Ch (a b : Fin S.card) : Prop := S.relBool trwChild ![a, b] = true

open Classical in
/-- The descendants of the element `n` (`n` included). -/
noncomputable def desc (n : Fin S.card) : Finset (Fin S.card) :=
  Finset.univ.filter fun x => Relation.ReflTransGen (Ch S) n x

variable {S} (hW : IsWF (Fin S.card))
include hW

theorem le_of_rtg {a b : Fin S.card} (h : Relation.ReflTransGen (Ch S) a b) :
    S.relBool trwLe ![a, b] = true := by
  induction h with
  | refl => exact hW.le_refl a
  | tail _ hc ih => exact hW.le_trans _ _ _ ih (hW.child_typed _ _ hc).2.2.1

theorem not_rtg_of_ch {a b : Fin S.card} (h : Ch S a b) : ¬Relation.ReflTransGen (Ch S) b a :=
  fun h' => (hW.child_typed _ _ h).2.2.2
    (hW.le_antisymm _ _ (hW.child_typed _ _ h).2.2.1 (le_of_rtg hW h'))

theorem ch_parent_unique {p p' c : Fin S.card} (h : Ch S p c) (h' : Ch S p' c) : p = p' :=
  hW.attach_unique c p p' (Or.inr (Or.inr h)) (Or.inr (Or.inr h'))

theorem rtg_comparable {a x : Fin S.card} (h : Relation.ReflTransGen (Ch S) a x) :
    ∀ b, Relation.ReflTransGen (Ch S) b x →
      Relation.ReflTransGen (Ch S) a b ∨ Relation.ReflTransGen (Ch S) b a := by
  induction h with
  | refl => exact fun b hb => Or.inr hb
  | @tail y x hay hyx ih =>
    intro b hb
    rcases Relation.ReflTransGen.cases_tail hb with rfl | ⟨y', hby', hy'x⟩
    · exact Or.inl (hay.tail hyx)
    · rw [ch_parent_unique hW hy'x hyx] at hby'
      exact ih b hby'

omit hW in
theorem mem_desc {n x : Fin S.card} : x ∈ desc S n ↔ Relation.ReflTransGen (Ch S) n x := by
  simp [desc]

theorem desc_var {n : Fin S.card} (hv : S.relBool trwIsVar ![n] = true) : desc S n = {n} := by
  ext x
  rw [mem_desc, Finset.mem_singleton]
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_head h with rfl | ⟨y, hny, _⟩
    · rfl
    · exact absurd hv (hW.child_typed _ _ hny).1.2
  · rintro rfl; exact Relation.ReflTransGen.refl

theorem card_desc_app (l : List (Fin S.card)) (hnd : l.Nodup) (hall : ∀ a, a ∈ l)
    (n : Fin S.card) :
    (desc S n).card = 1 + ((childrenOf S.relBool l n).map fun c => (desc S c).card).sum := by
  classical
  set cs := childrenOf S.relBool l n
  have hcs : ∀ c, c ∈ cs ↔ Ch S n c := by
    intro c; simp [cs, childrenOf, List.mem_filter, hall, Ch]
  have hcsnd : cs.Nodup := hnd.filter _
  have hdesc : desc S n = insert n (cs.toFinset.biUnion (desc S)) := by
    ext x
    rw [mem_desc, Finset.mem_insert, Finset.mem_biUnion]
    constructor
    · intro h
      rcases Relation.ReflTransGen.cases_head h with rfl | ⟨y, hny, hyx⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨y, by simp [hcs, hny], mem_desc.mpr hyx⟩
    · rintro (rfl | ⟨c, hc, hx⟩)
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head ((hcs c).mp (List.mem_toFinset.mp hc))
          (mem_desc.mp hx)
  have hnot : n ∉ cs.toFinset.biUnion (desc S) := by
    rw [Finset.mem_biUnion]
    rintro ⟨c, hc, hn⟩
    exact not_rtg_of_ch hW ((hcs c).mp (List.mem_toFinset.mp hc)) (mem_desc.mp hn)
  have hdisj : (cs.toFinset : Set (Fin S.card)).PairwiseDisjoint (desc S) := by
    intro c hc c' hc' hne
    simp only [List.coe_toFinset, Set.mem_ofPred_eq] at hc hc'
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    have hc1 := (hcs c).mp hc
    have hc2 := (hcs c').mp hc'
    have key : ∀ {a b : Fin S.card}, Ch S n a → Ch S n b → a ≠ b →
        ¬Relation.ReflTransGen (Ch S) a b := by
      intro a b ha hb hab h
      rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨y, hay, hyb⟩
      · exact hab rfl
      · rw [ch_parent_unique hW hyb hb] at hay
        exact not_rtg_of_ch hW ha hay
    rcases rtg_comparable hW (mem_desc.mp hx) c' (mem_desc.mp hx') with h | h
    · exact key hc1 hc2 hne h
    · exact key hc2 hc1 (Ne.symm hne) h
  rw [hdesc, Finset.card_insert_of_notMem hnot, Finset.card_biUnion hdisj,
    List.sum_toFinset _ hcsnd]
  omega

theorem fixAux_total (l : List (Fin S.card)) (hnd : l.Nodup) (hall : ∀ a, a ∈ l) :
    ∀ (k : ℕ) (n : Fin S.card) (m : ℕ), (desc S n).card ≤ m → m ≤ k →
      ∃ p, (Coding.Budget.fixAux (readPatF S.relBool l) k n).raw m =
        some (p, m - (desc S n).card)
  | 0, n, m, h1, h2 => by
    have : 0 < (desc S n).card :=
      Finset.card_pos.mpr ⟨n, mem_desc.mpr Relation.ReflTransGen.refl⟩
    omega
  | k + 1, n, 0, h1, _ => by
    have : 0 < (desc S n).card :=
      Finset.card_pos.mpr ⟨n, mem_desc.mpr Relation.ReflTransGen.refl⟩
    omega
  | k + 1, n, m + 1, h1, h2 => by
    rw [Coding.Budget.raw_fixAux_succ]
    by_cases hv : S.relBool trwIsVar ![n] = true
    · rw [readPatF_var _ _ _ _ hv, desc_var hW hv] at *
      exact ⟨Pat.var (valueOf S.relBool l n), by simp⟩
    · rw [readPatF_app _ _ _ _ hv]
      have hc := card_desc_app hW l hnd hall n
      obtain ⟨ps, hps⟩ := mapM_total (Coding.Budget.fixAux (readPatF S.relBool l) k)
        (fun c => (desc S c).card) k (childrenOf S.relBool l n)
        (fun c _ m hm hk => fixAux_total l hnd hall k c m hm hk) m (by omega) (by omega)
      refine ⟨Pat.app (tallyOf S.relBool l n) ps, ?_⟩
      simp only [Coding.Budget.raw_bind, hps, Coding.Budget.raw_pure]
      congr 2
      omega

theorem readInstanceB_isSome (l : List (Fin S.card)) (hnd : l.Nodup) (hall : ∀ a, a ∈ l) :
    (readInstanceB S.relBool l).isSome := by
  have hlen : l.length = S.card := by
    rw [← List.toFinset_card_of_nodup hnd]
    have : l.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr fun a => by simp [hall]
    rw [this, Finset.card_univ, Fintype.card_fin]
  have hroot : ∀ side r, (readRootB S.relBool l side r).isSome := by
    intro side r
    unfold readRootB
    split
    · rename_i n _
      have hD : (desc S n).card ≤ l.length := by
        rw [hlen]; exact (Finset.card_le_univ _).trans (by simp)
      obtain ⟨p, hp⟩ := fixAux_total hW l hnd hall l.length n l.length hD le_rfl
      rw [readPatB_eq, Coding.Budget.run, Coding.Budget.raw_fix, hp]
      rfl
    · rfl
  have hrule : ∀ r, (readRuleB S.relBool l r).isSome := by
    intro r
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hroot trwLhs r)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hroot trwRhs r)
    simp [readRuleB, ha, hb]
  unfold readInstanceB
  split_ifs with hc
  · rfl
  · exact absurd (List.all_eq_true.mpr fun r _ => hrule r) hc

end Budget

/-! ### The decoder -/

section Decoder

variable (S : FinPresentation L)

/-- The order of a presented structure. -/
def presLe (a b : Fin S.card) : Bool := S.relBool trwLe ![a, b]

/-- The order of a presented structure is a linear order. -/
def linearCheck : Bool :=
  decide (∀ a b c : Fin S.card, presLe S a a = true ∧
    (presLe S a b = true → presLe S b a = true → a = b) ∧
    (presLe S a b = true → presLe S b c = true → presLe S a c = true) ∧
    (presLe S a b = true ∨ presLe S b a = true))

/-- The elements of a presented structure, sorted by its order. -/
def sortedElems : List (Fin S.card) := (List.finRange S.card).mergeSort (presLe S)

/-- **The decoder**: when the order is linear, the instance read off the structure along the
increasing enumeration of its elements, every side of every rule being read on a budget of
the number of elements; `none` when the order is not linear or a budget does not suffice. -/
def decode : Option Instance :=
  if linearCheck S then readInstanceB S.relBool (sortedElems S) else none

theorem linearCheck_spec (h : linearCheck S = true) (a b c : Fin S.card) :
    presLe S a a = true ∧
    (presLe S a b = true → presLe S b a = true → a = b) ∧
    (presLe S a b = true → presLe S b c = true → presLe S a c = true) ∧
    (presLe S a b = true ∨ presLe S b a = true) :=
  of_decide_eq_true h a b c

theorem enumerates_sortedElems (h : linearCheck S = true) :
    Enumerates (A := Fin S.card) (sortedElems S) := by
  refine ⟨(List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_finRange _),
    fun a => List.mem_mergeSort.mpr (List.mem_finRange a), ?_⟩
  have := List.pairwise_mergeSort (le := presLe S)
    (fun a b c hab hbc => (linearCheck_spec S h a b c).2.2.1 hab hbc)
    (fun a b => by
      rcases (linearCheck_spec S h a b a).2.2.2 with h' | h' <;> simp [h'])
    (List.finRange S.card)
  exact this

theorem enumerates_unique (h : linearCheck S = true) {l : List (Fin S.card)}
    (hl : Enumerates l) : l = sortedElems S := by
  obtain ⟨hnd, hall, hpw⟩ := hl
  obtain ⟨hnd', hall', hpw'⟩ := enumerates_sortedElems S h
  refine List.Perm.eq_of_pairwise (le := fun a b => presLe S a b = true)
    (fun a b _ _ hab hba => (linearCheck_spec S h a b a).2.1 hab hba) hpw hpw' ?_
  exact (List.perm_ext_iff_of_nodup hnd hnd').mpr fun a => ⟨fun _ => hall' a, fun _ => hall a⟩

theorem readInstance_pres (l : List (Fin S.card)) :
    readInstance (relOf (Fin S.card)) l = readInstance S.relBool l := by
  have := readInstance_map id (relα := S.relBool) (relβ := relOf (Fin S.card))
    (fun R x => by
      rw [relOf, FinPresentation.relMap_iff]
      exact Bool.decide_eq_true) l
  rwa [List.map_id] at this

theorem decode_sound (i : Instance) (hi : i ∈ decode S) : IsYes i ↔ problem (Fin S.card) := by
  unfold decode at hi
  split_ifs at hi with h
  · have hi' := readInstanceB_sound S.relBool (sortedElems S) (Option.mem_def.mp hi)
    subst hi'
    constructor
    · intro hy
      exact ⟨sortedElems S, enumerates_sortedElems S h, by rwa [readInstance_pres]⟩
    · rintro ⟨l, hl, hy⟩
      rwa [readInstance_pres, enumerates_unique S h hl] at hy
  · simp at hi

theorem decode_total (hW : wellFormed (Fin S.card)) : (decode S).isSome := by
  rw [wellFormed, DecisionProblem.ofSentence_holds, realize_wfSentence] at hW
  have hlin : linearCheck S = true := by
    refine decide_eq_true fun a b c => ⟨hW.le_refl a, fun h1 h2 => hW.le_antisymm a b h1 h2,
      fun h1 h2 => hW.le_trans a b c h1 h2, hW.le_total a b⟩
  obtain ⟨hnd, hall, -⟩ := enumerates_sortedElems S hlin
  simp only [decode, hlin, ite_true]
  exact readInstanceB_isSome hW (sortedElems S) hnd hall

end Decoder

/-- **The decoding** of well-formed structures into term rewriting systems. -/
def decoding : Decoding L wellFormed IsYes problem where
  dec := decode
  sound := decode_sound
  total S _ hW := decode_total S hW

end Spec

/-- **Theorem 33** (Suciu, Wang, Zhang): termination of equality saturation on all E-graphs is
undecidable, stated as RE-hardness of the problem on well-formed structures. -/
def MainStatement : Prop := DescriptiveComplexity.RE.Hard (Spec.wellFormed ⊓ Spec.problem)
