import Proof.ReadTally
import Proof.Sem

/-!
# Reading the interpreted structure: the patterns of the rules
-/

set_option linter.unusedSectionVars false

noncomputable section

open Classical

namespace Red

open FirstOrder Language Structure DescriptiveComplexity Pcp Spec Problem

variable {A : Type} [Language.pcp.Structure A] [LinearOrder A]

/-! ### Sorted positions of a word -/

section Positions

variable (hG : Global A)
include hG

theorem ordLt_irrefl (a : A) : ¬ OrdLt a a := fun h => h.2 rfl

theorem exists_posList [Finite A] (b : Bool) (d : A) :
    ∃ ps : List A, ps.Pairwise OrdLt ∧ ∀ p, p ∈ ps ↔ Used b d p := by
  have := Fintype.ofFinite A
  let L := (Finset.univ.filter (Used b d)).toList
  let le : A → A → Bool := fun x y => decide (Ord x y)
  refine ⟨L.mergeSort le, ?_, ?_⟩
  · have hs := List.pairwise_mergeSort (le := le)
      (fun x y z h1 h2 => by simp only [le, decide_eq_true_eq] at *; exact ord_trans' hG h1 h2)
      (fun x y => by
        simp only [le, Bool.or_eq_true, decide_eq_true_eq]; exact ord_total' hG x y) L
    have hnd : (L.mergeSort le).Nodup := (List.mergeSort_perm L le).nodup_iff.mpr
      (Finset.nodup_toList _)
    exact (hs.and hnd).imp fun ⟨h1, h2⟩ => ⟨by simpa [le] using h1, h2⟩
  · intro p
    rw [(List.mergeSort_perm L le).mem_iff]
    simp [L]

/-- The sorted positions of the word `b` of `d`. -/
def posL [Finite A] (b : Bool) (d : A) : List A := Classical.choose (exists_posList hG b d)

theorem posL_pairwise [Finite A] (b : Bool) (d : A) : (posL hG b d).Pairwise OrdLt :=
  (Classical.choose_spec (exists_posList hG b d)).1

theorem mem_posL [Finite A] {b : Bool} {d p : A} : p ∈ posL hG b d ↔ Used b d p :=
  (Classical.choose_spec (exists_posList hG b d)).2 p

variable {ps : List A} (hps : ps.Pairwise OrdLt)
include hps

theorem nodup_of_ordLt : ps.Nodup := hps.imp fun h => h.2

theorem ord_get_iff {i j : ℕ} (hi : i < ps.length) (hj : j < ps.length) :
    Ord ps[i] ps[j] ↔ i ≤ j := by
  have hr := List.pairwise_iff_getElem.mp hps
  constructor
  · intro h
    by_contra hij
    have := hr j i hj hi (by omega)
    exact this.2 (ord_antisymm' hG this.1 h)
  · intro h
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · exact (hr i j hi hj h).1
    · exact ord_refl' hG _

theorem idxOf_get {i : ℕ} (hi : i < ps.length) : ps.idxOf ps[i] = i :=
  (nodup_of_ordLt hG hps).idxOf_getElem i hi

variable {b : Bool} {d : A} (hmem : ∀ p, p ∈ ps ↔ Used b d p)
include hmem

theorem next_iff {i : ℕ} (hi : i < ps.length) (q : A) :
    (Used b d q ∧ Next b d ps[i] q) ↔ ∃ h : i + 1 < ps.length, q = ps[i + 1] := by
  constructor
  · rintro ⟨hu, ⟨h1, h2⟩, h3⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hmem q).mpr hu)
    have hij : i < j := by
      have := (ord_get_iff hG hps hi hj).mp h1
      rcases Nat.lt_or_eq_of_le this with h | rfl
      · exact h
      · exact absurd rfl h2
    refine ⟨by omega, ?_⟩
    rcases h3 ps[i + 1] ((hmem _).mp (List.getElem_mem (by omega))) with h | h
    · have := (ord_get_iff hG hps (by omega) hi).mp h; omega
    · have := (ord_get_iff hG hps hj (by omega)).mp h
      congr 1; omega
  · rintro ⟨h, rfl⟩
    refine ⟨(hmem _).mp (List.getElem_mem h), ⟨(ord_get_iff hG hps hi h).mpr (by omega), ?_⟩, ?_⟩
    · intro e
      have := (nodup_of_ordLt hG hps).getElem_inj_iff.mp e
      omega
    · intro r hr
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ((hmem r).mpr hr)
      by_cases hmi : m ≤ i
      · exact Or.inl ((ord_get_iff hG hps hm hi).mpr hmi)
      · exact Or.inr ((ord_get_iff hG hps h hm).mpr (by omega))

theorem last_iff {i : ℕ} (hi : i < ps.length) : Last b d ps[i] ↔ i + 1 = ps.length := by
  constructor
  · intro h
    by_contra hne
    have := (ord_get_iff hG hps (show i + 1 < ps.length by omega) hi).mp
      (h _ ((hmem _).mp (List.getElem_mem _)))
    omega
  · intro h r hr
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ((hmem r).mpr hr)
    exact (ord_get_iff hG hps hm hi).mpr (by omega)

theorem first_iff (q : A) :
    (Used b d q ∧ First b d q) ↔ ∃ h : 0 < ps.length, q = ps[0] := by
  constructor
  · rintro ⟨hu, h⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hmem q).mpr hu)
    refine ⟨by omega, ?_⟩
    have := (ord_get_iff hG hps hj (show 0 < ps.length by omega)).mp
      (h _ ((hmem _).mp (List.getElem_mem _)))
    congr 1; omega
  · rintro ⟨h, rfl⟩
    refine ⟨(hmem _).mp (List.getElem_mem h), fun r hr => ?_⟩
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ((hmem r).mpr hr)
    exact (ord_get_iff hG hps h hm).mpr (by omega)

theorem noPos_iff : NoPos b d ↔ ps = [] := by
  constructor
  · intro h
    cases ps with
    | nil => rfl
    | cons p ps => exact absurd ((hmem p).mp (by simp)) (h p)
  · rintro rfl q hq
    simpa using (hmem q).mpr hq

end Positions

/-! ### The expected patterns -/

section Expected

variable {mn : A} (hmn : IsMin mn) (hG : Global A) [Finite A] (l : List (B A))

/-- The index of the unary symbol of `a`. -/
def uI (a : A) : ℕ := idx l (symE hmn .u a)

/-- The letters of the word `b` of `d` from the position `p` on, as symbol indices. -/
def sufI (b : Bool) (d p : A) : List ℕ :=
  ((posL hG b d).drop ((posL hG b d).idxOf p)).map fun q => uI hmn l (letterAt b d q)

/-- The word `b` of `d`, as symbol indices. -/
def wordI (b : Bool) (d : A) : List ℕ := (posL hG b d).map fun q => uI hmn l (letterAt b d q)

/-- The pattern of a leaf of a binary template. -/
def leafPat (d : A) : Leaf → Pat
  | .x => .var 0
  | .y => .var 1
  | .e => .app (idx l (symE hmn .eps d)) []
  | .g => .app (idx l (symE hmn .goal d)) []

/-- The pattern rooted at the node `i` of the template `T` at `(d, p)`. -/
def nodePat : Tmpl → NId → A → A → Pat
  | .bin h l₁ l₂, .root, d, _ =>
    .app (idx l (symE hmn h d)) [leafPat hmn l d l₁, leafPat hmn l d l₂]
  | .bin _ l₁ _, .c1, d, _ => leafPat hmn l d l₁
  | .bin _ _ l₂, .c2, d, _ => leafPat hmn l d l₂
  | .leaf s, .root, d, _ => .app (idx l (symE hmn s d)) []
  | .ug, .root, d, _ => .app (idx l (symE hmn .u d)) [.app (idx l (symE hmn .goal d)) [] ]
  | .ug, .c1, d, _ => .app (idx l (symE hmn .goal d)) []
  | .word h b, .root, d, _ =>
    .app (idx l (symE hmn h d)) [.app (uI hmn l d) [.var 0], Sem.wordT (wordI hmn hG l b d) (.var 1)]
  | .word _ _, .c1, d, _ => .app (uI hmn l d) [.var 0]
  | .word _ _, .wx, _, _ => .var 0
  | .word _ b, .wc, d, p => Sem.wordT (sufI hmn hG l b d p) (.var 1)
  | .word _ _, .wy, _, _ => .var 1
  | _, _, _, _ => .var 0

end Expected

section Read

variable {mn : A} (hmn : IsMin mn) (hG : Global A) [Finite A] {l : List (B A)}
  (hl : Spec.Enumerates l)

/-- A node element. -/
def nodeE (k : RK) (s : Bool) (i : NId) (d p : A) (h : NodeDom k s i d p) : B A :=
  mk (.node k s i) ![d, p, mn] ⟨h, hmn⟩

@[simp] theorem co_nodeE0 {k : RK} {s : Bool} {i : NId} {d p : A} {h : NodeDom k s i d p} :
    co (nodeE hmn k s i d p h) 0 = d := rfl
@[simp] theorem co_nodeE1 {k : RK} {s : Bool} {i : NId} {d p : A} {h : NodeDom k s i d p} :
    co (nodeE hmn k s i d p h) 1 = p := rfl

include hmn hG hl

theorem eq_nodeE_iff {y : B A} {k : RK} {s : Bool} {i : NId} {d p : A} {h : NodeDom k s i d p} :
    y = nodeE hmn k s i d p h ↔ tg y = .node k s i ∧ co y 0 = d ∧ co y 1 = p := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    have hd := dom_of y
    rw [h1] at hd
    refine ext' h1 ?_
    funext j
    fin_cases j
    · exact h2
    · exact h3
    · exact isMin_eq hd.2 hmn

theorem child_iff {n y : B A} {k : RK} {s : Bool} {i : NId} (hn : tg n = .node k s i) :
    TRWChild n y ↔ ∃ i', tg y = .node k s i' ∧ co y 0 = co n 0 ∧
      ChildT (tmpl k s) i i' (co n 0) (co n 1) (co y 1) := by
  rw [rel_child, hn]
  cases hy : tg y with
  | node k' s' i' =>
    simp only [ChildS]
    constructor
    · rintro ⟨⟨rfl, rfl⟩, h0, hT⟩
      exact ⟨i', rfl, h0.symm, hT⟩
    · rintro ⟨i'', h1, h0, hT⟩
      simp only [Tag.node.injEq] at h1
      obtain ⟨rfl, rfl, rfl⟩ := h1
      exact ⟨⟨rfl, rfl⟩, h0.symm, hT⟩
  | _ => simp [ChildS]

theorem childrenOf_eq {n : B A} (L : List (B A)) (hL : L.Pairwise Lt)
    (h : ∀ y, TRWChild n y ↔ y ∈ L) : childrenOf (relOf (B A)) l n = L :=
  filter_eq hG hl _ hL fun y => by rw [relOf_iff]; exact (h y).symm

theorem valueOf_var {n : B A} {k : RK} {s : Bool} {i : NId} (hn : tg n = .node k s i) {y : Bool}
    (hlab : labelOf k s i = some (.var y)) :
    valueOf (relOf (B A)) l n = if y then 1 else 0 := by
  have hd := dom_of n
  rw [hn] at hd
  have hv : (Tag.node k s i).isVarB = true := by
    simp only [Tag.isVarB]; rw [← labelOf, hlab]
  let v : B A := mk (.vbit k s i) (co n) ⟨hd.1, hd.2, hv⟩
  unfold valueOf digitsOf
  rw [filter_single hG hl _ v]
  · have : relOf (B A) trwOne ![v] = (Tag.vbit k s i).oneB := by
      rw [Bool.eq_iff_iff, relOf_iff]; exact rel_one v
    simp only [List.map_cons, List.map_nil, this, Tag.oneB]
    rw [← labelOf, hlab]
    cases y <;> simp [numOf]
  · intro b
    rw [relOf_iff]
    change TRWBitOf b n ↔ _
    rw [rel_bitOf, hn]
    constructor
    · rintro ⟨h1, h2⟩
      exact ext' (bitOfB_node h1) h2
    · rintro rfl
      refine ⟨?_, rfl⟩
      show bitOfB (.vbit k s i) (.node k s i) = true
      simp [bitOfB]

theorem readPat_succ (K : ℕ) (n : B A) :
    readPat (relOf (B A)) l (K + 1) n =
      if relOf (B A) trwIsVar ![n] then .var (valueOf (relOf (B A)) l n)
      else .app (tallyOf (relOf (B A)) l n)
        ((childrenOf (relOf (B A)) l n).map (readPat (relOf (B A)) l K)) := rfl

theorem isVar_rel (n : B A) : relOf (B A) trwIsVar ![n] = (tg n).isVarB := by
  rw [Bool.eq_iff_iff, relOf_iff]; exact rel_isVar n

end Read

end Red

end
