import Proof.HardSem
import Proof.WordIso
import DescriptiveComplexity.Problems.ThreeColorability
import DescriptiveComplexity.OrderWalk
import DescriptiveComplexity.RelComposition

/-!
# coNP-hardness: from non-3-colorability

A graph `G` is mapped to the Boolean instance whose positive example is `G` (its vertices
numbered `2^r - 1`, `r` the number of vertices up to it) and whose negative example is the
triangle. The word of this instance is laid out by a relativized first-order interpretation
of dimension 3.
-/

set_option linter.unusedSectionVars false

namespace Hard

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

/-- The facts of the triangle, as a list. -/
def triList : List Atom :=
  [⟨0, [0, 1]⟩, ⟨0, [0, 2]⟩, ⟨0, [1, 0]⟩, ⟨0, [1, 2]⟩, ⟨0, [2, 0]⟩, ⟨0, [2, 1]⟩]

theorem triangle_eq : triangle = triList.toFinset := by decide

/-- The tokens of the negative example. -/
def tailToks : List Tok := .neg :: triList.flatMap atomToks

/-- The letters of the negative example. -/
def tailWord : List Sym := tailToks.flatMap Tok.syms

/-- The tags of the interpretation. -/
inductive HTag
  | q | p | er | ee | eu | eue | ev | eve
  | tail (i : Fin tailWord.length)
  deriving DecidableEq

/-- A code of the tags. -/
def HTag.code : HTag → Option (Fin 8 ⊕ Fin tailWord.length)
  | .q => some (.inl 0) | .p => some (.inl 1) | .er => some (.inl 2) | .ee => some (.inl 3)
  | .eu => some (.inl 4) | .eue => some (.inl 5) | .ev => some (.inl 6)
  | .eve => some (.inl 7) | .tail i => some (.inr i)

instance : Finite HTag :=
  Finite.of_injective HTag.code (by intro a b h; cases a <;> cases b <;> simp_all [HTag.code])

/-- Major key of a tag. -/
def HTag.maj : HTag → ℕ
  | .q => 0 | .p => 1 | .tail _ => 3 | _ => 2

/-- Minor key of a tag. -/
def HTag.mnr : HTag → ℕ
  | .er => 0 | .ee => 1 | .eu => 2 | .eue => 3 | .ev => 4 | .eve => 5
  | .tail i => i | _ => 0

theorem HTag.key_inj {s t : HTag} (h1 : s.maj = t.maj) (h2 : s.mnr = t.mnr) : s = t := by
  cases s <;> cases t <;> simp_all [HTag.maj, HTag.mnr, Fin.ext_iff]

/-- The letter carried by the positions of a tag. -/
def HTag.letter : HTag → Sym
  | .q => .query | .p => .pos | .er => .zero | .ee => .endRel | .eu => .one
  | .eue => .endNum | .ev => .one | .eve => .endNum | .tail i => tailWord.get i

/-- The ordered vocabulary of graphs. -/
abbrev GLang : FirstOrder.Language.{0, 0} := FirstOrder.Language.graph.sum FirstOrder.Language.order

/-- Adjacency, as a formula. -/
noncomputable def adjF {α : Type} (x y : α) : GLang.Formula α :=
  Relations.formula₂ (show GLang.Relations 2 from Sum.inl Language.adj) (Term.var x) (Term.var y)

/-- Equality, as a formula. -/
def eqTF {α : Type} (x y : α) : GLang.Formula α := Term.equal (Term.var x) (Term.var y)

section Realize

variable {A : Type} [Language.graph.Structure A] [LinearOrder A] {α : Type} {v : α → A}

@[simp] theorem realize_adjF (x y : α) :
    (adjF x y).Realize v ↔ RelMap Language.adj ![v x, v y] := by
  rw [adjF, Formula.realize_rel₂]
  rfl

@[simp] theorem realize_eqTF (x y : α) : (eqTF x y).Realize v ↔ v x = v y := by
  rw [eqTF, Formula.realize_equal]
  rfl

end Realize

/-- The key ordering the positions. -/
def key {A : Type} [LinearOrder A] (x : HTag × (Fin 3 → A)) : ℕ ×ₗ A ×ₗ A ×ₗ ℕ ×ₗ A :=
  toLex (x.1.maj, toLex (x.2 0, toLex (x.2 1, toLex (x.1.mnr, x.2 2))))

theorem key_lt_iff {A : Type} [LinearOrder A] (s t : HTag) (a b : Fin 3 → A) :
    key (s, a) < key (t, b) ↔ s.maj < t.maj ∨ s.maj = t.maj ∧ (a 0 < b 0 ∨ a 0 = b 0 ∧
      (a 1 < b 1 ∨ a 1 = b 1 ∧ (s.mnr < t.mnr ∨ s.mnr = t.mnr ∧ a 2 < b 2))) := by
  simp only [key, Prod.Lex.toLex_lt_toLex]

/-- The order formula between positions of tags `s` and `t`. -/
noncomputable def ltFormula (s t : HTag) : GLang.Formula (Fin 2 × Fin 3) :=
  if s.maj < t.maj then ⊤ else if t.maj < s.maj then ⊥ else
    ltF (0, 0) (1, 0) ⊔ (eqTF (0, 0) (1, 0) ⊓ (ltF (0, 1) (1, 1) ⊔ (eqTF (0, 1) (1, 1) ⊓
      (if s.mnr < t.mnr then ⊤ else if t.mnr < s.mnr then ⊥ else ltF (0, 2) (1, 2)))))

/-- The domain formula of a tag. -/
noncomputable def domF : HTag → GLang.Formula (Fin 3)
  | .q | .p | .tail _ => minF 0 ⊓ minF 1 ⊓ minF 2
  | .er | .ee | .eue | .eve => adjF 0 1 ⊓ minF 2
  | .eu => adjF 0 1 ⊓ leF 2 0
  | .ev => adjF 0 1 ⊓ leF 2 1

/-- The domain, semantically. -/
def Dom {A : Type} [Language.graph.Structure A] [LinearOrder A] : HTag → (Fin 3 → A) → Prop
  | .q, a | .p, a | .tail _, a => (∀ c, a 0 ≤ c) ∧ (∀ c, a 1 ≤ c) ∧ ∀ c, a 2 ≤ c
  | .er, a | .ee, a | .eue, a | .eve, a => RelMap Language.adj ![a 0, a 1] ∧ ∀ c, a 2 ≤ c
  | .eu, a => RelMap Language.adj ![a 0, a 1] ∧ a 2 ≤ a 0
  | .ev, a => RelMap Language.adj ![a 0, a 1] ∧ a 2 ≤ a 1

/-- The interpretation. -/
noncomputable def interp : RelFOInterpretation GLang Lang HTag 3 where
  relFormula {n} R := match n, R with
    | _, .lt => fun t => ltFormula (t 0) (t 1)
    | _, .letter c => fun t => if (t 0).letter = c then ⊤ else ⊥
  domFormula := domF

section Sem

variable {A : Type} [Language.graph.Structure A] [LinearOrder A]

theorem realize_domF (t : HTag) (a : Fin 3 → A) : (domF t).Realize a ↔ Dom t a := by
  cases t <;> simp [domF, Dom, and_assoc]

theorem relMap_lt (x y : interp.MapRel A) :
    RelMap ltRel ![x, y] ↔ key x.1 < key y.1 := by
  obtain ⟨⟨s, a⟩, _⟩ := x
  obtain ⟨⟨t, b⟩, _⟩ := y
  rw [RelFOInterpretation.relMap_mapRel, key_lt_iff]
  change (ltFormula s t).Realize _ ↔ _
  unfold ltFormula
  split_ifs with h1 h2 h3 h4
  · simp [h1]
  · have e2 : s.maj ≠ t.maj := by omega
    simp [h1, e2]
  · have e : s.maj = t.maj := by omega
    simp [e, h3]
  · have e : s.maj = t.maj := by omega
    have e3 : s.mnr ≠ t.mnr := by omega
    simp [e, h3, e3]
  · have e : s.maj = t.maj := by omega
    have e3 : s.mnr = t.mnr := by omega
    simp [e, e3]

theorem relMap_letter (x : interp.MapRel A) (c : Sym) :
    RelMap (letterRel c) ![x] ↔ x.1.1.letter = c := by
  obtain ⟨⟨s, a⟩, _⟩ := x
  rw [RelFOInterpretation.relMap_mapRel]
  change (if s.letter = c then (⊤ : GLang.Formula _) else ⊥).Realize _ ↔ _
  split_ifs with h <;> simp [h]

end Sem

section Lists

variable (A : Type) [Language.graph.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- The least vertex. -/
noncomputable def mn : A := Finset.univ.min' Finset.univ_nonempty

theorem mn_le (c : A) : mn A ≤ c := Finset.min'_le _ _ (Finset.mem_univ c)

theorem sort_lt {B : Type} [LinearOrder B] (s : Finset B) : (s.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((Finset.pairwise_sort s (· ≤ ·)).and (Finset.sort_nodup s (· ≤ ·))).imp
    fun h => lt_of_le_of_ne h.1 h.2

/-- The vertices, in increasing order. -/
noncomputable def sortedA : List A := (Finset.univ : Finset A).sort (· ≤ ·)

theorem mem_sortedA (a : A) : a ∈ sortedA A := by simp [sortedA]

/-- The vertices up to `u`, in increasing order. -/
noncomputable def leList (u : A) : List A := (Finset.univ.filter (· ≤ u)).sort (· ≤ ·)

/-- The number of vertices up to `u`. -/
noncomputable def cnt (u : A) : ℕ := (Finset.univ.filter (· ≤ u)).card

theorem length_leList (u : A) : (leList A u).length = cnt A u := by
  simp [leList, cnt]

theorem mem_leList (u z : A) : z ∈ leList A u ↔ z ≤ u := by
  simp [leList]

theorem cnt_pos (u : A) : 0 < cnt A u :=
  Finset.card_pos.mpr ⟨u, by simp⟩

theorem cnt_strictMono : StrictMono (cnt A) := by
  intro u v huv
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨v, by simp, by simpa using huv⟩
  intro z hz
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  exact hz.trans huv.le

/-- The number of a vertex: `2 ^ r - 1`, written with `r` binary digits `1`. -/
noncomputable def vid (u : A) : ℕ := 2 ^ cnt A u - 1

theorem vid_injective : Function.Injective (vid A) := by
  intro u v h
  have h' : cnt A u = cnt A v := by
    have hu := Nat.one_le_two_pow (n := cnt A u)
    have hv := Nat.one_le_two_pow (n := cnt A v)
    unfold vid at h
    exact Nat.pow_right_injective (le_refl 2) (show 2 ^ cnt A u = 2 ^ cnt A v by omega)
  exact (cnt_strictMono A).injective h'

open Classical in
/-- The edges, in lexicographic order. -/
noncomputable def edges : List (A × A) :=
  (sortedA A).flatMap fun u =>
    ((sortedA A).filter fun v => RelMap Language.adj ![u, v]).map fun v => (u, v)

theorem mem_edges (e : A × A) : e ∈ edges A ↔ RelMap Language.adj ![e.1, e.2] := by
  classical
  obtain ⟨u, v⟩ := e
  simp [edges, mem_sortedA]

theorem edges_lex :
    (edges A).Pairwise (fun e e' => e.1 < e'.1 ∨ e.1 = e'.1 ∧ e.2 < e'.2) := by
  classical
  unfold edges
  rw [List.pairwise_flatMap]
  refine ⟨fun u _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact ((sort_lt _).filter _).imp fun h => Or.inr ⟨rfl, h⟩
  · refine (sort_lt _).imp fun h => ?_
    intro x hx y hy
    simp only [List.mem_map] at hx hy
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, rfl⟩ := hy
    exact Or.inl h

/-- The constant tuple of least vertices. -/
noncomputable def mnt : Fin 3 → A := ![mn A, mn A, mn A]

/-- The tags and third coordinates of the block of the edge `(u, v)`. -/
noncomputable def blockSeq (u v : A) : List (HTag × A) :=
  [(.er, mn A), (.ee, mn A)] ++ (leList A u).map (fun z => (.eu, z)) ++ [(.eue, mn A)] ++
    (leList A v).map (fun z => (.ev, z)) ++ [(.eve, mn A)]

/-- The positions of the block of the edge `(u, v)`. -/
noncomputable def blockRaw (u v : A) : List (HTag × (Fin 3 → A)) :=
  (blockSeq A u v).map fun p => (p.1, ![u, v, p.2])

/-- All the positions, in increasing order. -/
noncomputable def rawList : List (HTag × (Fin 3 → A)) :=
  [(.q, mnt A), (.p, mnt A)] ++ (edges A).flatMap (fun e => blockRaw A e.1 e.2) ++
    (List.finRange tailWord.length).map (fun i => (.tail i, mnt A))

theorem mem_blockSeq {u v : A} {p : HTag × A} (hp : p ∈ blockSeq A u v) : p.1.maj = 2 := by
  simp only [blockSeq, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil,
    or_false] at hp
  rcases hp with ((((rfl | rfl) | ⟨z, _, rfl⟩) | rfl) | ⟨z, _, rfl⟩) | rfl <;> rfl

theorem mem_blockRaw {u v : A} {x : HTag × (Fin 3 → A)} (hx : x ∈ blockRaw A u v) :
    x.2 0 = u ∧ x.2 1 = v ∧ x.1.maj = 2 := by
  simp only [blockRaw, List.mem_map] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  exact ⟨rfl, rfl, mem_blockSeq A hp⟩

theorem blockSeq_sorted (u v : A) :
    (blockSeq A u v).Pairwise (fun p p' => p.1.mnr < p'.1.mnr ∨ p.1 = p'.1 ∧ p.2 < p'.2) := by
  have h1 : (leList A u).Pairwise (· < ·) := sort_lt _
  have h2 : (leList A v).Pairwise (· < ·) := sort_lt _
  simp [blockSeq, List.pairwise_append, List.pairwise_map, HTag.mnr, h1, h2, or_imp, forall_and,
    and_imp, forall_eq]

theorem blockRaw_sorted (u v : A) :
    (blockRaw A u v).Pairwise (fun r r' => key r < key r') := by
  unfold blockRaw
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ (blockSeq_sorted A u v)
  intro p p' hp hp' h
  rw [key_lt_iff]
  right
  refine ⟨by rw [mem_blockSeq A hp, mem_blockSeq A hp'], Or.inr ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩⟩
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨by rw [h], h'⟩

theorem rawList_sorted : (rawList A).Pairwise (fun r r' => key r < key r') := by
  unfold rawList
  simp only [List.pairwise_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_map]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [key_lt_iff, HTag.maj]
  · rw [List.pairwise_flatMap]
    refine ⟨fun e _ => blockRaw_sorted A e.1 e.2, (edges_lex A).imp fun h => ?_⟩
    intro x hx y hy
    obtain ⟨hx0, hx1, hx2⟩ := mem_blockRaw A hx
    obtain ⟨hy0, hy1, hy2⟩ := mem_blockRaw A hy
    obtain ⟨t, a⟩ := x
    obtain ⟨t', b⟩ := y
    simp only at hx0 hx1 hx2 hy0 hy1 hy2
    rw [key_lt_iff, hx0, hx1, hx2, hy0, hy1, hy2]
    rcases h with h | ⟨h, h'⟩
    · exact Or.inr ⟨rfl, Or.inl h⟩
    · exact Or.inr ⟨rfl, Or.inr ⟨h, Or.inl h'⟩⟩
  · rintro x (rfl | rfl) y ⟨e, _, hy⟩ <;>
    · obtain ⟨_, _, hy2⟩ := mem_blockRaw A hy
      obtain ⟨t', b⟩ := y
      simp only at hy2
      rw [key_lt_iff, hy2]
      simp [HTag.maj]
  · rw [List.pairwise_map]
    refine (List.pairwise_lt_finRange _).imp fun h => ?_
    rw [key_lt_iff]
    exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl h⟩⟩⟩
  · rintro x ((rfl | rfl) | ⟨e, _, hx⟩) y ⟨i, _, rfl⟩
    · simp [key_lt_iff, HTag.maj]
    · simp [key_lt_iff, HTag.maj]
    · obtain ⟨_, _, hx2⟩ := mem_blockRaw A hx
      obtain ⟨t, a⟩ := x
      simp only at hx2
      rw [key_lt_iff, hx2]
      simp [HTag.maj]

theorem fin3_eq (a : Fin 3 → A) : a = ![a 0, a 1, a 2] := by
  ext i
  fin_cases i <;> rfl

theorem rawList_dom : ∀ r ∈ rawList A, Dom r.1 r.2 := by
  intro r hr
  simp only [rawList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_map] at hr
  rcases hr with ((rfl | rfl) | ⟨e, he, hr⟩) | ⟨i, _, rfl⟩
  · exact ⟨mn_le A, mn_le A, mn_le A⟩
  · exact ⟨mn_le A, mn_le A, mn_le A⟩
  · rw [mem_edges] at he
    simp only [blockRaw, blockSeq, List.map_append, List.map_cons, List.map_nil, List.map_map,
      List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false,
      Function.comp_apply] at hr
    rcases hr with ((((rfl | rfl) | ⟨z, hz, rfl⟩) | rfl) | ⟨z, hz, rfl⟩) | rfl
    · exact ⟨he, mn_le A⟩
    · exact ⟨he, mn_le A⟩
    · exact ⟨he, (mem_leList A _ _).mp hz⟩
    · exact ⟨he, mn_le A⟩
    · exact ⟨he, (mem_leList A _ _).mp hz⟩
    · exact ⟨he, mn_le A⟩
  · exact ⟨mn_le A, mn_le A, mn_le A⟩

theorem mem_rawList (t : HTag) (a : Fin 3 → A) (h : Dom t a) : (t, a) ∈ rawList A := by
  have hmin : ∀ i, (∀ c, a i ≤ c) → a i = mn A := fun i hi => le_antisymm (hi _) (mn_le A _)
  have hblock : ∀ (s : HTag) (z : A), (s, z) ∈ blockSeq A (a 0) (a 1) → a 2 = z →
      RelMap Language.adj ![a 0, a 1] → (s, a) ∈ rawList A := by
    intro s z hs hz hadj
    simp only [rawList, List.mem_append, List.mem_flatMap]
    refine Or.inl (Or.inr ⟨(a 0, a 1), (mem_edges A _).mpr hadj, ?_⟩)
    simp only [blockRaw, List.mem_map]
    refine ⟨(s, z), hs, ?_⟩
    rw [fin3_eq A a, hz]
    rfl
  have hconst : ∀ i, a = mnt A → (HTag.tail i, a) ∈ rawList A := by
    intro i ha
    rw [ha]
    simp [rawList]
  cases t with
  | q =>
    have : a = mnt A := by
      rw [fin3_eq A a, hmin 0 h.1, hmin 1 h.2.1, hmin 2 h.2.2]
      rfl
    rw [this]
    simp [rawList]
  | p =>
    have : a = mnt A := by
      rw [fin3_eq A a, hmin 0 h.1, hmin 1 h.2.1, hmin 2 h.2.2]
      rfl
    rw [this]
    simp [rawList]
  | tail i =>
    exact hconst i (by rw [fin3_eq A a, hmin 0 h.1, hmin 1 h.2.1, hmin 2 h.2.2]; rfl)
  | er => exact hblock .er (mn A) (by simp [blockSeq]) (hmin 2 h.2) h.1
  | ee => exact hblock .ee (mn A) (by simp [blockSeq]) (hmin 2 h.2) h.1
  | eue => exact hblock .eue (mn A) (by simp [blockSeq]) (hmin 2 h.2) h.1
  | eve => exact hblock .eve (mn A) (by simp [blockSeq]) (hmin 2 h.2) h.1
  | eu => exact hblock .eu (a 2) (by simp [blockSeq, mem_leList, h.2]) rfl h.1
  | ev => exact hblock .ev (a 2) (by simp [blockSeq, mem_leList, h.2]) rfl h.1

theorem bitsOf_pow (c : ℕ) : bitsOf (2 ^ (c + 1) - 1) = List.replicate (c + 1) true := by
  induction c with
  | zero => rfl
  | succ c ih =>
    have h1 : 2 ^ (c + 1 + 1) - 1 = Nat.bit true (2 ^ (c + 1) - 1) := by
      rw [Nat.bit_val, pow_succ]
      have := Nat.one_le_two_pow (n := c + 1)
      simp only [Bool.toNat_true]
      omega
    have hne : 2 ^ (c + 1) - 1 ≠ 0 := by
      have := Nat.one_lt_two_pow (n := c + 1) (by omega)
      omega
    have hne' : 2 ^ (c + 1 + 1) - 1 ≠ 0 := by
      have := Nat.one_lt_two_pow (n := c + 1 + 1) (by omega)
      omega
    unfold bitsOf at ih ⊢
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne)] at ih
    rw [if_neg hne', h1, Nat.bits_append_bit _ true (fun _ => rfl), ih]
    rfl

theorem syms_vid (u : A) :
    (Tok.num (vid A u)).syms = List.replicate (cnt A u) Sym.one ++ [Sym.endNum] := by
  obtain ⟨c, hc⟩ : ∃ c, cnt A u = c + 1 := ⟨cnt A u - 1, by have := cnt_pos A u; omega⟩
  simp only [Tok.syms, vid, hc, bitsOf_pow, List.map_replicate]
  rfl

/-- The tokens of the instance of a graph. -/
noncomputable def graphToks : List Tok :=
  .query :: .pos :: ((((edges A).map fun e => (⟨0, [vid A e.1, vid A e.2]⟩ : Atom)).flatMap
    atomToks) ++ tailToks)

theorem rawList_letters :
    (rawList A).map (fun r => r.1.letter) = (graphToks A).flatMap Tok.syms := by
  have hblock : ∀ e : A × A, (blockRaw A e.1 e.2).map (fun r => r.1.letter) =
      (atomToks ⟨0, [vid A e.1, vid A e.2]⟩).flatMap Tok.syms := by
    intro e
    simp only [blockRaw, blockSeq, List.map_map, List.map_append, List.map_cons, List.map_nil,
      Function.comp_def, atomToks, List.flatMap_cons, List.flatMap_nil, syms_vid,
      List.map_const', length_leList]
    simp [HTag.letter, Tok.syms, bitsOf, bitSym, List.append_assoc]
  simp only [rawList, graphToks, List.map_append, List.map_cons, List.map_nil, List.map_flatMap,
    List.flatMap_cons, List.flatMap_append, List.flatMap_map, List.flatMap_assoc, hblock,
    List.map_map, Function.comp_def]
  have ht : (List.finRange tailWord.length).map (fun i => (HTag.tail i).letter) = tailWord := by
    simp only [HTag.letter]
    exact List.map_get_finRange tailWord
  rw [ht]
  rfl

theorem parse_graphToks : parse ((graphToks A).flatMap Tok.syms) =
    graphInstance (edges A) (vid A) := by
  rw [parse, tokenize_flatMap, parseToks]
  simp only [graphToks, tailToks, List.foldr_cons, List.foldr_append]
  rw [show ParseState.init = ⟨[], [], [], [], ⟨[], []⟩⟩ from rfl, foldr_atoms]
  simp only [tokStep]
  rw [foldr_atoms]
  simp only [graphInstance, edgeFacts, triangle_eq, List.append_nil]
  rfl

end Lists

section Reduction

/-- The elements of the interpreted structure, in increasing order. -/
noncomputable def elemList (A : Type) [Language.graph.Structure A] [LinearOrder A] [Fintype A]
    [Nonempty A] : List (interp.MapRel A) :=
  (rawList A).pmap (fun r h => (⟨r, (realize_domF r.1 r.2).mpr h⟩ : interp.MapRel A))
    (rawList_dom A)

variable (A : Type) [Language.graph.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

theorem elemList_sorted : (elemList A).Pairwise fun x y => key x.1 < key y.1 := by
  unfold elemList
  exact (List.pairwise_pmap _).mpr ((rawList_sorted A).imp fun h _ _ => h)

theorem mem_elemList (x : interp.MapRel A) : x ∈ elemList A := by
  obtain ⟨⟨t, a⟩, hx⟩ := x
  unfold elemList
  exact List.mem_pmap.mpr ⟨(t, a), mem_rawList A t a ((realize_domF t a).mp hx), rfl⟩

theorem elemList_letters :
    (elemList A).map (fun x => x.1.1.letter) = (graphToks A).flatMap Tok.syms := by
  have key : ∀ (l : List (HTag × (Fin 3 → A))) (H : ∀ r ∈ l, Dom r.1 r.2),
      (l.pmap (fun r h => (⟨r, (realize_domF r.1 r.2).mpr h⟩ : interp.MapRel A)) H).map
        (fun x => x.1.1.letter) = l.map (fun r => r.1.letter) := by
    intro l H
    induction l with
    | nil => rfl
    | cons r l ih =>
      simp only [List.pmap_cons, List.map_cons]
      rw [ih]
  exact (key _ _).trans (rawList_letters A)

/-- The interpreted structure is the word structure of the instance of the graph. -/
theorem correct_aux :
    (wellFormed bTwo ⊓ problem bTwo) (interp.MapRel A) ↔
      IsYes bTwo (graphInstance (edges A) (vid A)) := by
  classical
  have hs := elemList_sorted A
  have hc := mem_elemList A
  have hw := elemList_letters A
  let e := wordEquivOfList (fun x : interp.MapRel A => key x.1) (relMap_lt (A := A))
    (fun x => x.1.1.letter) (relMap_letter (A := A)) (elemList A) hs hc
  rw [DecisionProblem.min_holds, (wellFormed bTwo).iso_invariant e,
    (problem bTwo).iso_invariant e, hw, problem_wordPres_iff, parse_graphToks]
  exact ⟨fun h => h.2, fun h => ⟨wordPres_wellFormed _ _, h⟩⟩

theorem threeColorable_iff_edges :
    ThreeColorable A ↔ ∃ c : A → Fin 3, ∀ e ∈ edges A, c e.1 ≠ c e.2 := by
  unfold ThreeColorable
  refine exists_congr fun c => ⟨fun h e he => h _ _ ((mem_edges A e).mp he), fun h x y hxy =>
    h (x, y) ((mem_edges A (x, y)).mpr hxy)⟩

omit [Language.graph.Structure A] [LinearOrder A] [Fintype A] [Nonempty A] in
/-- The reduction from non-3-colorability. -/
noncomputable def reduction : ThreeColᶜ ≤ʳᶠᵒ[≤] (wellFormed bTwo ⊓ problem bTwo) where
  Tag := HTag
  dim := 3
  toRelInterpretation := interp
  dom_nonempty A _ _ _ _ := by
    let := Fintype.ofFinite A
    exact ⟨.q, mnt A, (realize_domF (A := A) HTag.q (mnt A)).mpr
      (show Dom HTag.q (mnt A) from ⟨mn_le A, mn_le A, mn_le A⟩)⟩
  correct A _ _ _ _ := by
    let := Fintype.ofFinite A
    rw [correct_aux, isYes_graphInstance_iff _ _ (vid_injective A), ← threeColorable_iff_edges]
    rfl

/-- Complementing a relativized reduction. -/
def relCompl {L L' : FirstOrder.Language.{0, 0}} [L.IsRelational] [L'.IsRelational]
    {P : DecisionProblem L} {Q : DecisionProblem L'} (f : P ≤ʳᶠᵒ[≤] Q) : Pᶜ ≤ʳᶠᵒ[≤] Qᶜ :=
  letI := f.tagFinite
  { Tag := f.Tag
    dim := f.dim
    toRelInterpretation := f.toRelInterpretation
    dom_nonempty := f.dom_nonempty
    correct := fun A _ _ _ _ => not_congr (f.correct A) }

theorem hard : coNP.Hard (wellFormed bTwo ⊓ problem bTwo) := by
  refine (hard_piP_succ_iff 0 _).mpr fun Q hQ => ?_
  obtain ⟨g⟩ := (hard_sigmaP_succ_iff 0 ThreeCol).mp threeCol_NP_hard Qᶜ
    ((piSODefinable_iff_compl 1 Q).mp hQ)
  exact ⟨((relCompl g).congrSource fun A _ _ => not_not).trans reduction⟩

end Reduction

end Hard
