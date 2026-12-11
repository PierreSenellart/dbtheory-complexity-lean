import Spec
import DescriptiveComplexity.Problems.Pcp
import DescriptiveComplexity.Syntax

/-!
# The interpretation of encoded term rewriting systems in PCP instances: static data
and semantics

The universe of the interpreted structure consists of tagged triples of elements of the PCP
instance. The tags (`Tag`) are

* `sym s`: the symbols `ε`, `goal`, `k`, `r` (all coordinates minimal) and one unary symbol
  `u_a` per element `a` (coordinate `0`);
* `abit s j`: the binary digits of the arities;
* `rule k`: the rules, a rule of a family indexed by elements carrying it in coordinate `0`;
* `node k side i`: the nodes of the sides of the rules; the node `i = wc` of a word template
  is a chain of nodes, one per position (coordinate `1`) of the word of the domino;
* `mark k side i s`: the tally elements of a node, one per symbol element smaller than the
  symbol of the node (the symbol element `s` with coordinate `2`);
* `vbit k side i`: the single binary digit of a variable.
-/

namespace Red

open FirstOrder Language Structure DescriptiveComplexity Pcp

/-- Kinds of symbols: `ε`, `goal`, `k`, `r`, and the unary symbols. -/
inductive SK | eps | goal | k | r | u
  deriving DecidableEq

/-- Kinds of rules. -/
inductive RK | stK | stR | fin | gE | gK | gR | gU | wK | wR | wB
  deriving DecidableEq

/-- Local names of the nodes of a template. -/
inductive NId | root | c1 | c2 | wx | wc | wy
  deriving DecidableEq

/-- Leaves of binary templates. -/
inductive Leaf | x | y | e | g
  deriving DecidableEq

/-- Templates of rule sides. `word h bot` is `h(d(x), w(y))` with `w` the top (`bot = false`)
or bottom (`bot = true`) word of the domino `d`. -/
inductive Tmpl
  | bin (h : SK) (l₁ l₂ : Leaf)
  | leaf (s : SK)
  | ug
  | word (h : SK) (bot : Bool)
  deriving DecidableEq

/-- Labels of nodes: a variable (`y = true` for the variable `1`), a fixed symbol (`sym u`
standing for the unary symbol of the coordinate `0`), or the letter at a position. -/
inductive Label
  | var (y : Bool)
  | sym (s : SK)
  | letter (bot : Bool)
  deriving DecidableEq

def SK.rank : SK → Fin 5
  | eps => 0 | goal => 1 | k => 2 | r => 3 | u => 4

def RK.idx : RK → Fin 10
  | stK => 0 | stR => 1 | fin => 2 | gE => 3 | gK => 4 | gR => 5 | gU => 6 | wK => 7 | wR => 8
  | wB => 9

def NId.idx : NId → Fin 6
  | root => 0 | c1 => 1 | c2 => 2 | wx => 3 | wc => 4 | wy => 5

/-- `0` or `1`. -/
def bidx : Bool → Fin 2
  | false => 0 | true => 1

theorem SK.rank_inj {s t : SK} (h : (s.rank : ℕ) = t.rank) : s = t := by
  cases s <;> cases t <;> first | rfl | (simp [SK.rank] at h)
theorem RK.idx_inj {s t : RK} (h : (s.idx : ℕ) = t.idx) : s = t := by
  cases s <;> cases t <;> first | rfl | (simp [RK.idx] at h)
theorem NId.idx_inj {s t : NId} (h : (s.idx : ℕ) = t.idx) : s = t := by
  cases s <;> cases t <;> first | rfl | (simp [NId.idx] at h)
theorem bidx_inj {s t : Bool} (h : (bidx s : ℕ) = bidx t) : s = t := by
  cases s <;> cases t <;> first | rfl | (simp [bidx] at h)

/-- The templates of the sides of the rules. -/
def tmpl : RK → Bool → Tmpl
  | .stK, false => .bin .k .x .y
  | .stK, true => .bin .k .e .e
  | .stR, false => .bin .r .x .y
  | .stR, true => .bin .k .e .e
  | .fin, false => .bin .r .e .e
  | .fin, true => .leaf .goal
  | .gE, false => .leaf .goal
  | .gE, true => .leaf .eps
  | .gK, false => .leaf .goal
  | .gK, true => .bin .k .g .g
  | .gR, false => .leaf .goal
  | .gR, true => .bin .r .g .g
  | .gU, false => .leaf .goal
  | .gU, true => .ug
  | .wK, false => .bin .k .x .y
  | .wK, true => .word .k false
  | .wR, false => .bin .k .x .y
  | .wR, true => .word .r false
  | .wB, false => .word .r true
  | .wB, true => .bin .r .x .y

def Leaf.label : Leaf → Label
  | .x => .var false | .y => .var true | .e => .sym .eps | .g => .sym .goal

/-- The label of a node of a template, if the node exists. -/
def Tmpl.label? : Tmpl → NId → Option Label
  | .bin h _ _, .root => some (.sym h)
  | .bin _ l _, .c1 => some l.label
  | .bin _ _ l, .c2 => some l.label
  | .leaf s, .root => some (.sym s)
  | .ug, .root => some (.sym .u)
  | .ug, .c1 => some (.sym .goal)
  | .word h _, .root => some (.sym h)
  | .word _ _, .c1 => some (.sym .u)
  | .word _ _, .wx => some (.var false)
  | .word _ b, .wc => some (.letter b)
  | .word _ _, .wy => some (.var true)
  | _, _ => none

/-- The label of a node is a variable. -/
def Label.isVar : Label → Bool
  | .var _ => true
  | _ => false

/-- The tags of the interpretation. -/
inductive Tag
  | sym (s : SK)
  | abit (s : SK) (j : Bool)
  | rule (k : RK)
  | node (k : RK) (side : Bool) (i : NId)
  | mark (k : RK) (side : Bool) (i : NId) (s : SK)
  | vbit (k : RK) (side : Bool) (i : NId)
  deriving DecidableEq

/-- The rank of a tag, ordering the elements of the interpreted structure. -/
def Tag.rank : Tag → ℕ
  | sym s => s.rank
  | abit s j => 10 + 2 * s.rank + bidx j
  | rule k => 100 + k.idx
  | node k s i => 1000 + 100 * k.idx + 10 * bidx s + i.idx
  | mark k s i t => 10000 + 1000 * k.idx + 100 * bidx s + 10 * i.idx + t.rank
  | vbit k s i => 100000 + 100 * k.idx + 10 * bidx s + i.idx

theorem Tag.rank_inj {t t' : Tag} (h : t.rank = t'.rank) : t = t' := by
  cases t <;> cases t' <;> simp only [Tag.rank] at h
  all_goals first | omega | skip
  · rename_i s s'; rw [SK.rank_inj (s := s) (t := s') (by omega)]
  · rename_i s j s' j'
    rw [SK.rank_inj (s := s) (t := s') (by omega), bidx_inj (s := j) (t := j') (by omega)]
  · rename_i k k'; rw [RK.idx_inj (s := k) (t := k') (by omega)]
  · rename_i k s i k' s' i'
    rw [RK.idx_inj (s := k) (t := k') (by omega), bidx_inj (s := s) (t := s') (by omega),
      NId.idx_inj (s := i) (t := i') (by omega)]
  · rename_i k s i t k' s' i' t'
    rw [RK.idx_inj (s := k) (t := k') (by omega), bidx_inj (s := s) (t := s') (by omega),
      NId.idx_inj (s := i) (t := i') (by omega), SK.rank_inj (s := t) (t := t') (by omega)]
  · rename_i k s i k' s' i'
    rw [RK.idx_inj (s := k) (t := k') (by omega), bidx_inj (s := s) (t := s') (by omega),
      NId.idx_inj (s := i) (t := i') (by omega)]

theorem Tag.rank_lt (t : Tag) : t.rank < 200000 := by
  cases t <;> simp only [Tag.rank] <;> omega

instance : Finite Tag :=
  Finite.of_injective (fun t : Tag => (⟨t.rank, t.rank_lt⟩ : Fin 200000))
    (fun _ _ h => Tag.rank_inj (congrArg Fin.val h))

/-! ### The source vocabulary and its builders -/

/-- The vocabulary of ordered PCP instances. -/
abbrev Ls : Language := Language.pcp.sum Language.order

/-- The domino symbol. -/
abbrev sDom : Ls.Relations 1 := Sum.inl Language.pcpDomSym
/-- The order of positions. -/
abbrev sLe : Ls.Relations 2 := Sum.inl Language.pcpLeSym
/-- The top letters. -/
abbrev sU : Ls.Relations 3 := Sum.inl Language.pcpUSym
/-- The bottom letters. -/
abbrev sV : Ls.Relations 3 := Sum.inl Language.pcpVSym
/-- The ambient order. -/
abbrev sAmb : Ls.Relations 2 := Sum.inr leSymb

section Builders

variable {α : Type}

/-- `d` is a domino. -/
def domF (x : α) : Ls.Formula α := fo%[x] sDom(x)
/-- `x ≤ y` in the order of the positions. -/
def ordF (x y : α) : Ls.Formula α := fo%[x, y] sLe(x, y)
/-- The top word of `d` has `c` at `p`. -/
def uAtF (d p c : α) : Ls.Formula α :=
  fo%[d, p, c] sU(d, p, c)
/-- The bottom word of `d` has `c` at `p`. -/
def vAtF (d p c : α) : Ls.Formula α :=
  fo%[d, p, c] sV(d, p, c)
/-- `x ≤ y` in the ambient order. -/
def ambF (x y : α) : Ls.Formula α := fo%[x, y] sAmb(x, y)
/-- `x = y`. -/
def eqF (x y : α) : Ls.Formula α := fo%[x, y] x ≐ y
/-- `x < y` in the ambient order. -/
def ambLtF (x y : α) : Ls.Formula α := fo%[x, y] ambF⟨x, y⟩ ∧ ¬ eqF⟨x, y⟩
/-- `x` is minimal in the ambient order. -/
noncomputable def minF (x : α) : Ls.Formula α := fo%[x] ∀ y, ambF⟨x, y⟩
/-- The word (`bot`) of `d` has `c` at `p`. -/
def atF (bot : Bool) (d p c : α) : Ls.Formula α := if bot then vAtF d p c else uAtF d p c
/-- `p` is a position of the word of `d`. -/
noncomputable def usedF (bot : Bool) (d p : α) : Ls.Formula α :=
  fo%[d, p] ∃ c, (atF bot)⟨d, p, c⟩
/-- `p` is the first position of the word of `d`. -/
noncomputable def firstF (bot : Bool) (d p : α) : Ls.Formula α :=
  fo%[d, p] ∀ q, (usedF bot)⟨d, q⟩ → ordF⟨p, q⟩
/-- The word of `d` is empty. -/
noncomputable def noPosF (bot : Bool) (d : α) : Ls.Formula α :=
  fo%[d] ∀ q, ¬ (usedF bot)⟨d, q⟩
/-- `p'` is the position following `p` in the word of `d`. -/
noncomputable def nextF (bot : Bool) (d p p' : α) : Ls.Formula α :=
  fo%[d, p, p'] (ordF⟨p, p'⟩ ∧ ¬ eqF⟨p, p'⟩) ∧ ∀ q, (usedF bot)⟨d, q⟩ → ordF⟨q, p⟩ ∨ ordF⟨p', q⟩
/-- `p` is the last position of the word of `d`. -/
noncomputable def lastF (bot : Bool) (d p : α) : Ls.Formula α :=
  fo%[d, p] ∀ q, (usedF bot)⟨d, q⟩ → ordF⟨q, p⟩
/-- The letter at `p` in the word of `d` is above `a` in the ambient order. -/
noncomputable def letterGtF (bot : Bool) (d p a : α) : Ls.Formula α :=
  fo%[d, p, a] ∃ c, (atF bot)⟨d, p, c⟩ ∧ ambLtF⟨a, c⟩

/-- The source is a well-formed PCP instance with a domino. -/
noncomputable def globalF : Ls.Formula α :=
  fo% (∀ x y z, ordF⟨x, x⟩ ∧ (ordF⟨x, y⟩ → ordF⟨y, z⟩ → ordF⟨x, z⟩) ∧
      (ordF⟨x, y⟩ → ordF⟨y, x⟩ → eqF⟨x, y⟩) ∧ (ordF⟨x, y⟩ ∨ ordF⟨y, x⟩)) ∧
    (∀ d p c c', (uAtF⟨d, p, c⟩ → uAtF⟨d, p, c'⟩ → eqF⟨c, c'⟩) ∧
      (vAtF⟨d, p, c⟩ → vAtF⟨d, p, c'⟩ → eqF⟨c, c'⟩)) ∧ ∃ d, domF⟨d⟩

end Builders

section Semantics

variable {A : Type} [Language.pcp.Structure A] [LinearOrder A]

/-- The word (`bot`) of `d` has `c` at `p`. -/
def At (bot : Bool) (d p c : A) : Prop := if bot then VAt d p c else UAt d p c
/-- `p` is a position of the word of `d`. -/
def Used (bot : Bool) (d p : A) : Prop := ∃ c, At bot d p c
/-- `a` is minimal. -/
def IsMin (a : A) : Prop := ∀ b, a ≤ b
/-- `p` is the first position of the word of `d`. -/
def First (bot : Bool) (d p : A) : Prop := ∀ q, Used bot d q → Ord p q
/-- The word of `d` is empty. -/
def NoPos (bot : Bool) (d : A) : Prop := ∀ q, ¬ Used bot d q
/-- `p'` follows `p` in the word of `d`. -/
def Next (bot : Bool) (d p p' : A) : Prop :=
  (Ord p p' ∧ p ≠ p') ∧ ∀ q, Used bot d q → Ord q p ∨ Ord p' q
/-- `p` is the last position of the word of `d`. -/
def Last (bot : Bool) (d p : A) : Prop := ∀ q, Used bot d q → Ord q p

/-- The source is well formed and has a domino. -/
def Global (A : Type) [Language.pcp.Structure A] : Prop := Pcp.IsWF A ∧ ∃ d : A, DomG d

end Semantics

section Realize

variable {α A : Type} [Language.pcp.Structure A] [LinearOrder A] {v : α → A}

@[simp] theorem realize_domF {x : α} : (domF x).Realize v ↔ DomG (v x) := by
  rw [domF, Formula.realize_rel₁]; exact Iff.rfl
@[simp] theorem realize_ordF {x y : α} : (ordF x y).Realize v ↔ Ord (v x) (v y) := by
  rw [ordF, Formula.realize_rel₂]; exact Iff.rfl
@[simp] theorem realize_uAtF {d p c : α} : (uAtF d p c).Realize v ↔ UAt (v d) (v p) (v c) := by
  rw [uAtF, realize_rel₃]; exact Iff.rfl
@[simp] theorem realize_vAtF {d p c : α} : (vAtF d p c).Realize v ↔ VAt (v d) (v p) (v c) := by
  rw [vAtF, realize_rel₃]; exact Iff.rfl
@[simp] theorem realize_ambF {x y : α} : (ambF x y).Realize v ↔ v x ≤ v y := by
  rw [ambF, Formula.realize_rel₂]; exact Iff.rfl
@[simp] theorem realize_eqF {x y : α} : (eqF x y).Realize v ↔ v x = v y := by
  simp [eqF]
@[simp] theorem realize_ambLtF {x y : α} : (ambLtF x y).Realize v ↔ v x < v y := by
  rw [ambLtF]
  simp only [Formula.realize_inf, realize_ambF, Formula.realize_not, realize_eqF]
  exact ⟨fun h => lt_of_le_of_ne h.1 h.2, fun h => ⟨le_of_lt h, ne_of_lt h⟩⟩
@[simp] theorem realize_minF {x : α} : (minF x).Realize v ↔ IsMin (v x) := by
  rw [minF, IsMin]
  simp only [Formula.realize_iAlls, realize_ambF, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h a => h ![a], fun h i => h (i 0)⟩
@[simp] theorem realize_atF {b : Bool} {d p c : α} :
    (atF b d p c).Realize v ↔ At b (v d) (v p) (v c) := by
  cases b <;> simp [atF, At]
@[simp] theorem realize_usedF {b : Bool} {d p : α} :
    (usedF b d p).Realize v ↔ Used b (v d) (v p) := by
  rw [usedF, Used]
  simp only [Formula.realize_iExs, realize_atF, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun ⟨i, h⟩ => ⟨i 0, h⟩, fun ⟨c, h⟩ => ⟨![c], h⟩⟩
@[simp] theorem realize_firstF {b : Bool} {d p : α} :
    (firstF b d p).Realize v ↔ First b (v d) (v p) := by
  rw [firstF, First]
  simp only [Formula.realize_iAlls, Formula.realize_imp, realize_usedF, realize_ordF,
    Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h a => h ![a], fun h i => h (i 0)⟩
@[simp] theorem realize_noPosF {b : Bool} {d : α} :
    (noPosF b d).Realize v ↔ NoPos b (v d) := by
  rw [noPosF, NoPos]
  simp only [Formula.realize_iAlls, Formula.realize_not, realize_usedF, Sum.elim_inl,
    Sum.elim_inr]
  exact ⟨fun h a => h ![a], fun h i => h (i 0)⟩
@[simp] theorem realize_nextF {b : Bool} {d p p' : α} :
    (nextF b d p p').Realize v ↔ Next b (v d) (v p) (v p') := by
  rw [nextF, Next]
  simp only [Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_sup, Formula.realize_not, realize_usedF, realize_ordF, realize_eqF,
    Sum.elim_inl, Sum.elim_inr]
  exact and_congr Iff.rfl ⟨fun h a => h ![a], fun h i => h (i 0)⟩
@[simp] theorem realize_lastF {b : Bool} {d p : α} :
    (lastF b d p).Realize v ↔ Last b (v d) (v p) := by
  rw [lastF, Last]
  simp only [Formula.realize_iAlls, Formula.realize_imp, realize_usedF, realize_ordF,
    Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h a => h ![a], fun h i => h (i 0)⟩
@[simp] theorem realize_letterGtF {b : Bool} {d p a : α} :
    (letterGtF b d p a).Realize v ↔ ∃ c, At b (v d) (v p) c ∧ v a < c := by
  rw [letterGtF]
  simp only [Formula.realize_iExs, Formula.realize_inf, realize_atF, realize_ambLtF,
    Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun ⟨i, h⟩ => ⟨i 0, h⟩, fun ⟨c, h⟩ => ⟨![c], h⟩⟩

@[simp] theorem realize_globalF : (globalF (α := α)).Realize v ↔ Global A := by
  rw [globalF, Global]
  simp only [Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_sup, Formula.realize_iExs, realize_ordF, realize_eqF, realize_uAtF,
    realize_vAtF, realize_domF, Sum.elim_inr]
  constructor
  · rintro ⟨h1, h2, ⟨i, hi⟩⟩
    refine ⟨⟨fun a => (h1 ![a, a, a]).1,
      fun a b c hab hbc => (h1 ![a, b, c]).2.1 hab hbc,
      fun a b hab hba => (h1 ![a, b, a]).2.2.1 hab hba,
      fun a b => (h1 ![a, b, a]).2.2.2,
      fun d p c c' h h' => (h2 ![d, p, c, c']).1 h h',
      fun d p c c' h h' => (h2 ![d, p, c, c']).2 h h'⟩, i 0, hi⟩
  · rintro ⟨⟨hr, ht, ha, hto, hu, hv⟩, d, hd⟩
    exact ⟨fun i => ⟨hr _, fun h1 h2 => ht _ _ _ h1 h2, fun h1 h2 => ha _ _ h1 h2, hto _ _⟩,
      fun i => ⟨fun h1 h2 => hu _ _ _ _ h1 h2, fun h1 h2 => hv _ _ _ _ h1 h2⟩, ⟨![d], hd⟩⟩

end Realize

/-! ### Static data on tags -/

/-- The tag is a symbol. -/
def Tag.symB : Tag → Bool
  | .sym _ => true
  | _ => false

/-- The tag is a rule. -/
def Tag.ruleB : Tag → Bool
  | .rule _ => true
  | _ => false

/-- The tag is a node. -/
def Tag.nodeB : Tag → Bool
  | .node _ _ _ => true
  | _ => false

/-- The tag is a variable node. -/
def Tag.isVarB : Tag → Bool
  | .node k s i => match (tmpl k s).label? i with
    | some (.var _) => true
    | _ => false
  | _ => false

/-- The tag is a digit `1`. -/
def Tag.oneB : Tag → Bool
  | .abit s j => (s == .u && !j) || ((s == .k || s == .r) && j)
  | .vbit k s i => (tmpl k s).label? i == some (.var true)
  | _ => false

/-- The static part of `bitOf`. -/
def bitOfB : Tag → Tag → Bool
  | .abit s _, .sym s' => s == s'
  | .vbit k s i, .node k' s' i' => k == k' && s == s' && i == i'
  | _, _ => false

/-- The static part of `markOf`. -/
def markOfB : Tag → Tag → Bool
  | .mark k s i _, .node k' s' i' => k == k' && s == s' && i == i'
  | _, _ => false

/-- The static part of `lhs` (`side = false`) and `rhs` (`side = true`). -/
def rootB (side : Bool) : Tag → Tag → Bool
  | .rule k, .node k' s i => k == k' && s == side && i == .root
  | _, _ => false

/-! ### Semantics of the interpretation -/

section TagSemantics

variable {A : Type} [Language.pcp.Structure A] [LinearOrder A]

/-- The coordinate of a rule of the family `k`. -/
def RkDom : RK → A → Prop
  | .gU, _ => True
  | .wK, a => DomG a
  | .wR, a => DomG a
  | .wB, a => DomG a
  | _, a => IsMin a

/-- The position coordinate of a node with label `lab`. -/
def LabDom : Label → A → A → Prop
  | .letter b, d, p => Used b d p
  | _, _, p => IsMin p

/-- The node `i` of the side `s` of the rule family `k` exists at `(d, p)`. -/
def NodeDom (k : RK) (s : Bool) (i : NId) (d p : A) : Prop :=
  match (tmpl k s).label? i with
  | none => False
  | some lab => RkDom k d ∧ LabDom lab d p

/-- The symbol element `(t, a)` is below the symbol of a node with label `lab` at `(d, p)`. -/
def MarkLt : Label → SK → A → A → A → Prop
  | .var _, _, _, _, _ => False
  | .sym s', t, d, _, a =>
    if s' = .u then (if t = .u then a < d else True) else ((t.rank : ℕ) < s'.rank)
  | .letter b, t, d, p, a => if t = .u then ∃ c, At b d p c ∧ a < c else True

/-- The label of the node `i` of side `s` of rule family `k`. -/
def labelOf (k : RK) (s : Bool) (i : NId) : Option Label := (tmpl k s).label? i

/-- The domain of the tags. -/
def Dom : Tag → (Fin 3 → A) → Prop
  | .sym s, w => (if s = .u then True else IsMin (w 0)) ∧ IsMin (w 1) ∧ IsMin (w 2)
  | .abit s j, w => (j = false ∨ s = .k ∨ s = .r) ∧
      (if s = .u then True else IsMin (w 0)) ∧ IsMin (w 1) ∧ IsMin (w 2)
  | .rule k, w => RkDom k (w 0) ∧ IsMin (w 1) ∧ IsMin (w 2)
  | .node k s i, w => NodeDom k s i (w 0) (w 1) ∧ IsMin (w 2)
  | .mark k s i t, w => NodeDom k s i (w 0) (w 1) ∧ (if t = .u then True else IsMin (w 2)) ∧
      match labelOf k s i with
      | none => False
      | some lab => MarkLt lab t (w 0) (w 1) (w 2)
  | .vbit k s i, w => NodeDom k s i (w 0) (w 1) ∧ IsMin (w 2) ∧ (Tag.node k s i).isVarB = true

/-- The template-dependent part of `child`. -/
def ChildT : Tmpl → NId → NId → A → A → A → Prop
  | .bin _ _ _, .root, .c1, _, _, _ => True
  | .bin _ _ _, .root, .c2, _, _, _ => True
  | .ug, .root, .c1, _, _, _ => True
  | .word _ _, .root, .c1, _, _, _ => True
  | .word _ _, .c1, .wx, _, _, _ => True
  | .word _ b, .root, .wc, d, _, p' => First b d p'
  | .word _ b, .root, .wy, d, _, _ => NoPos b d
  | .word _ b, .wc, .wc, d, p, p' => Next b d p p'
  | .word _ b, .wc, .wy, d, p, _ => Last b d p
  | _, _, _, _, _, _ => False

/-- `child`. -/
def ChildS : Tag → Tag → (Fin 3 → A) → (Fin 3 → A) → Prop
  | .node k s i, .node k' s' i', w, w' =>
    (k = k' ∧ s = s') ∧ w 0 = w' 0 ∧ ChildT (tmpl k s) i i' (w 0) (w 1) (w' 1)
  | _, _, _, _ => False

/-- The lexicographic order of coordinates. -/
def Lex (w w' : Fin 3 → A) : Prop :=
  w 0 < w' 0 ∨ (w 0 = w' 0 ∧ ((Ord (w 1) (w' 1) ∧ w 1 ≠ w' 1) ∨ (w 1 = w' 1 ∧ w 2 ≤ w' 2)))

/-- `le`. -/
def LeS (t t' : Tag) (w w' : Fin 3 → A) : Prop :=
  Global A ∧ (t.rank < t'.rank ∨ (t = t' ∧ Lex w w'))

end TagSemantics

/-! ### Formulas of the interpretation -/

section TagFormulas

variable {α : Type}

/-- `RkDom`. -/
noncomputable def rkDomF : RK → α → Ls.Formula α
  | .gU, _ => ⊤
  | .wK, a => domF a
  | .wR, a => domF a
  | .wB, a => domF a
  | .stK, a => minF a
  | .stR, a => minF a
  | .fin, a => minF a
  | .gE, a => minF a
  | .gK, a => minF a
  | .gR, a => minF a

/-- `LabDom`. -/
noncomputable def labDomF : Label → α → α → Ls.Formula α
  | .letter b, d, p => usedF b d p
  | .var _, _, p => minF p
  | .sym _, _, p => minF p

/-- `NodeDom`. -/
noncomputable def nodeDomF (k : RK) (s : Bool) (i : NId) (d p : α) : Ls.Formula α :=
  match labelOf k s i with
  | none => ⊥
  | some lab => rkDomF k d ⊓ labDomF lab d p

/-- `MarkLt`. -/
noncomputable def markLtF : Label → SK → α → α → α → Ls.Formula α
  | .var _, _, _, _, _ => ⊥
  | .sym s', t, d, _, a =>
    if s' = .u then (if t = .u then ambLtF a d else ⊤) else
      (if (t.rank : ℕ) < s'.rank then ⊤ else ⊥)
  | .letter b, t, d, p, a => if t = .u then letterGtF b d p a else ⊤

/-- A static condition. -/
def boolF (b : Bool) : Ls.Formula α := if b then ⊤ else ⊥

/-- The domain formulas. -/
noncomputable def domFormula : Tag → Ls.Formula (Fin 3)
  | .sym s => (if s = .u then ⊤ else minF 0) ⊓ (minF 1 ⊓ minF 2)
  | .abit s j => boolF (j = false ∨ s = .k ∨ s = .r) ⊓
      ((if s = .u then ⊤ else minF 0) ⊓ (minF 1 ⊓ minF 2))
  | .rule k => rkDomF k 0 ⊓ (minF 1 ⊓ minF 2)
  | .node k s i => nodeDomF k s i 0 1 ⊓ minF 2
  | .mark k s i t => nodeDomF k s i 0 1 ⊓ ((if t = .u then ⊤ else minF 2) ⊓
      match labelOf k s i with
      | none => ⊥
      | some lab => markLtF lab t 0 1 2)
  | .vbit k s i => nodeDomF k s i 0 1 ⊓ (minF 2 ⊓ boolF (Tag.node k s i).isVarB)

/-- `ChildT`. -/
noncomputable def childTF : Tmpl → NId → NId → α → α → α → Ls.Formula α
  | .bin _ _ _, .root, .c1, _, _, _ => ⊤
  | .bin _ _ _, .root, .c2, _, _, _ => ⊤
  | .ug, .root, .c1, _, _, _ => ⊤
  | .word _ _, .root, .c1, _, _, _ => ⊤
  | .word _ _, .c1, .wx, _, _, _ => ⊤
  | .word _ b, .root, .wc, d, _, p' => firstF b d p'
  | .word _ b, .root, .wy, d, _, _ => noPosF b d
  | .word _ b, .wc, .wc, d, p, p' => nextF b d p p'
  | .word _ b, .wc, .wy, d, p, _ => lastF b d p
  | _, _, _, _, _, _ => ⊥

/-- Two arguments agree on the coordinates `0` and `1`. -/
def eq01F : Ls.Formula (Fin 2 × Fin 3) := eqF (0, 0) (1, 0) ⊓ eqF (0, 1) (1, 1)

/-- Two arguments agree on all coordinates. -/
def eqAllF : Ls.Formula (Fin 2 × Fin 3) := eq01F ⊓ eqF (0, 2) (1, 2)

/-- `child`. -/
noncomputable def childF : Tag → Tag → Ls.Formula (Fin 2 × Fin 3)
  | .node k s i, .node k' s' i' =>
    boolF (k = k' ∧ s = s') ⊓ (eqF (0, 0) (1, 0) ⊓ childTF (tmpl k s) i i' (0, 0) (0, 1) (1, 1))
  | _, _ => ⊥

/-- `Lex`. -/
noncomputable def lexF : Ls.Formula (Fin 2 × Fin 3) :=
  ambLtF (0, 0) (1, 0) ⊔ (eqF (0, 0) (1, 0) ⊓ ((ordF (0, 1) (1, 1) ⊓ (eqF (0, 1) (1, 1)).not) ⊔
    (eqF (0, 1) (1, 1) ⊓ ambF (0, 2) (1, 2))))

/-- `le`. -/
noncomputable def leF (t t' : Tag) : Ls.Formula (Fin 2 × Fin 3) :=
  globalF ⊓ (boolF (t.rank < t'.rank) ⊔ (boolF (t = t') ⊓ lexF))

end TagFormulas

section TagRealize

variable {α A : Type} [Language.pcp.Structure A] [LinearOrder A] {v : α → A}

@[simp] theorem realize_boolF {b : Bool} : (boolF b : Ls.Formula α).Realize v ↔ b = true := by
  cases b <;> simp [boolF]

@[simp] theorem realize_rkDomF {k : RK} {x : α} : (rkDomF k x).Realize v ↔ RkDom k (v x) := by
  cases k <;> simp [rkDomF, RkDom]

@[simp] theorem realize_labDomF {lab : Label} {d p : α} :
    (labDomF lab d p).Realize v ↔ LabDom lab (v d) (v p) := by
  cases lab <;> simp [labDomF, LabDom]

@[simp] theorem realize_nodeDomF {k : RK} {s : Bool} {i : NId} {d p : α} :
    (nodeDomF k s i d p).Realize v ↔ NodeDom k s i (v d) (v p) := by
  unfold nodeDomF NodeDom
  rw [← labelOf]
  cases labelOf k s i <;> simp

@[simp] theorem realize_markLtF {lab : Label} {t : SK} {d p a : α} :
    (markLtF lab t d p a).Realize v ↔ MarkLt lab t (v d) (v p) (v a) := by
  cases lab with
  | var y => simp [markLtF, MarkLt]
  | sym s' => simp only [markLtF, MarkLt]; split_ifs <;> simp_all
  | letter b => simp only [markLtF, MarkLt]; split_ifs <;> simp_all

theorem realize_domFormula {t : Tag} {w : Fin 3 → A} : (domFormula t).Realize w ↔ Dom t w := by
  cases t with
  | sym s => simp only [domFormula, Dom]; split_ifs <;> simp
  | abit s j => simp only [domFormula, Dom]; split_ifs <;> simp
  | rule k => simp [domFormula, Dom]
  | node k s i => simp [domFormula, Dom]
  | mark k s i t =>
    simp only [domFormula, Dom]
    cases labelOf k s i <;> split_ifs <;> simp
  | vbit k s i => simp [domFormula, Dom]

@[simp] theorem realize_childTF {T : Tmpl} {i i' : NId} {d p p' : α} :
    (childTF T i i' d p p').Realize v ↔ ChildT T i i' (v d) (v p) (v p') := by
  cases T <;> cases i <;> cases i' <;> simp [childTF, ChildT]

theorem realize_childF {t t' : Tag} {v : Fin 2 × Fin 3 → A} :
    (childF t t').Realize v ↔ ChildS t t' (fun j => v (0, j)) (fun j => v (1, j)) := by
  cases t <;> cases t' <;> simp [childF, ChildS]

theorem realize_lexF {v : Fin 2 × Fin 3 → A} :
    lexF.Realize v ↔ Lex (fun j => v (0, j)) (fun j => v (1, j)) := by
  simp [lexF, Lex]

theorem realize_leF {t t' : Tag} {v : Fin 2 × Fin 3 → A} :
    (leF t t').Realize v ↔ LeS t t' (fun j => v (0, j)) (fun j => v (1, j)) := by
  simp only [leF, LeS, Formula.realize_inf, Formula.realize_sup, realize_globalF, realize_boolF,
    decide_eq_true_eq, realize_lexF]

end TagRealize

/-! ### The interpretation -/

/-- The defining formulas of the relations. -/
noncomputable def relFormula :
    ∀ {n : ℕ}, Spec.L.Relations n → (Fin n → Tag) → Ls.Formula (Fin n × Fin 3)
  | _, .le, t => leF (t 0) (t 1)
  | _, .sym, t => boolF (t 0).symB
  | _, .rule, t => boolF (t 0).ruleB
  | _, .node, t => boolF (t 0).nodeB
  | _, .isVar, t => boolF (t 0).isVarB
  | _, .one, t => boolF (t 0).oneB
  | _, .bitOf, t => boolF (bitOfB (t 0) (t 1)) ⊓ eqAllF
  | _, .markOf, t => boolF (markOfB (t 0) (t 1)) ⊓ eq01F
  | _, .lhs, t => boolF (rootB false (t 0) (t 1)) ⊓ eqF (0, 0) (1, 0)
  | _, .rhs, t => boolF (rootB true (t 0) (t 1)) ⊓ eqF (0, 0) (1, 0)
  | _, .child, t => childF (t 0) (t 1)

/-- The interpretation. -/
noncomputable def interp : RelFOInterpretation Ls Spec.L Tag 3 where
  relFormula := relFormula
  domFormula := domFormula

/-- The interpreted structure. -/
abbrev B (A : Type) [Language.pcp.Structure A] [LinearOrder A] : Type := interp.MapRel A

section Rel

variable {A : Type} [Language.pcp.Structure A] [LinearOrder A]

/-- The tag of an element. -/
abbrev tg (x : B A) : Tag := x.1.1
/-- The coordinates of an element. -/
abbrev co (x : B A) : Fin 3 → A := x.1.2

theorem dom_of (x : B A) : Dom (tg x) (co x) := realize_domFormula.mp x.2

/-- Building an element. -/
def mk (t : Tag) (w : Fin 3 → A) (h : Dom t w) : B A := ⟨(t, w), realize_domFormula.mpr h⟩

@[simp] theorem tg_mk {t : Tag} {w : Fin 3 → A} {h : Dom t w} : tg (mk t w h) = t := rfl
@[simp] theorem co_mk {t : Tag} {w : Fin 3 → A} {h : Dom t w} : co (mk t w h) = w := rfl

theorem ext' {x y : B A} (h1 : tg x = tg y) (h2 : co x = co y) : x = y :=
  Subtype.ext (Prod.ext h1 h2)

open Spec

theorem rel_le (x y : B A) : TRWLe x y ↔ LeS (tg x) (tg y) (co x) (co y) := by
  change (leF _ _).Realize _ ↔ _
  rw [realize_leF]; rfl

theorem rel_sym (x : B A) : TRWSym x ↔ (tg x).symB = true := by
  change (boolF _).Realize _ ↔ _
  rw [realize_boolF]; rfl

theorem rel_rule (x : B A) : TRWRule x ↔ (tg x).ruleB = true := by
  change (boolF _).Realize _ ↔ _
  rw [realize_boolF]; rfl

theorem rel_node (x : B A) : TRWNode x ↔ (tg x).nodeB = true := by
  change (boolF _).Realize _ ↔ _
  rw [realize_boolF]; rfl

theorem rel_isVar (x : B A) : TRWIsVar x ↔ (tg x).isVarB = true := by
  change (boolF _).Realize _ ↔ _
  rw [realize_boolF]; rfl

theorem rel_one (x : B A) : TRWOne x ↔ (tg x).oneB = true := by
  change (boolF _).Realize _ ↔ _
  rw [realize_boolF]; rfl

theorem rel_bitOf (x y : B A) : TRWBitOf x y ↔ bitOfB (tg x) (tg y) = true ∧ co x = co y := by
  change (boolF _ ⊓ eqAllF).Realize _ ↔ _
  simp only [Formula.realize_inf, realize_boolF, eqAllF, eq01F, realize_eqF]
  refine and_congr Iff.rfl ⟨fun ⟨⟨h0, h1⟩, h2⟩ => ?_, fun h => ?_⟩
  · funext j; fin_cases j
    · exact h0
    · exact h1
    · exact h2
  · exact ⟨⟨congrFun h 0, congrFun h 1⟩, congrFun h 2⟩

theorem rel_markOf (x y : B A) :
    TRWMarkOf x y ↔ markOfB (tg x) (tg y) = true ∧ co x 0 = co y 0 ∧ co x 1 = co y 1 := by
  change (boolF _ ⊓ eq01F).Realize _ ↔ _
  simp only [Formula.realize_inf, realize_boolF, eq01F, realize_eqF]
  rfl

theorem rel_lhs (x y : B A) : TRWLhs x y ↔ rootB false (tg x) (tg y) = true ∧ co x 0 = co y 0 := by
  change (boolF _ ⊓ eqF _ _).Realize _ ↔ _
  simp only [Formula.realize_inf, realize_boolF, realize_eqF]
  rfl

theorem rel_rhs (x y : B A) : TRWRhs x y ↔ rootB true (tg x) (tg y) = true ∧ co x 0 = co y 0 := by
  change (boolF _ ⊓ eqF _ _).Realize _ ↔ _
  simp only [Formula.realize_inf, realize_boolF, realize_eqF]
  rfl

theorem rel_child (x y : B A) : TRWChild x y ↔ ChildS (tg x) (tg y) (co x) (co y) := by
  change (childF _ _).Realize _ ↔ _
  rw [realize_childF]; rfl

end Rel

end Red
