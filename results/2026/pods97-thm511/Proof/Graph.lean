import Proof.Names

/-!
# The program of a graph, and its word
-/

namespace Red

open FirstOrder Language Structure DescriptiveComplexity
open Spec (Letter)
open Problem (at0)

section Corr

variable {A : Type} [LinearOrder A] [Fintype A] (V : List A) (a b : A)

theorem map_bitLetter_ones (a : A) :
    (ones V a).map Spec.bitLetter = (V.filter (fun w => decide (w < a))).map (fun _ => .one) := by
  rw [ones, List.map_map]
  rfl

theorem corr_numQ : numQ.flatMap (segL V (a, b)) = Spec.numWord (names V).Q := by
  show [Letter.one] = Spec.numWord (Spec.ofBits [true])
  rw [numWord_ofBits]
  rfl

theorem corr_numZ : numZ.flatMap (segL V (a, b)) = Spec.numWord (names V).Z := by
  show [Letter.one, Letter.zero] = Spec.numWord (Spec.ofBits [true, false])
  rw [numWord_ofBits]
  rfl

theorem corr_numS : numS.flatMap (segL V (a, b)) = Spec.numWord ((names V).s a) := by
  simp only [names, numWord_ofBits, List.map_cons, map_bitLetter_ones]
  simp [numS, segL, Spec.bitLetter]

theorem corr_numX0 : (numX false).flatMap (segL V (a, b)) = Spec.numWord ((names V).x a) := by
  simp only [names, numWord_ofBits, List.map_cons, map_bitLetter_ones]
  simp [numX, segL, Spec.bitLetter]

theorem corr_numX1 : (numX true).flatMap (segL V (a, b)) = Spec.numWord ((names V).x b) := by
  simp only [names, numWord_ofBits, List.map_cons, map_bitLetter_ones]
  simp [numX, segL, Spec.bitLetter]

theorem corr_numP : numP.flatMap (segL V (a, b)) = Spec.numWord ((names V).p a b) := by
  simp only [names, numWord_ofBits, List.map_cons, List.map_append, map_bitLetter_ones]
  simp [numP, segL, Spec.bitLetter]

variable {V a b}

theorem corr_atom {ns : List Seg} {n : ℕ} (h : ns.flatMap (segL V (a, b)) = Spec.numWord n) :
    (atomT ns).flatMap (segL V (a, b)) = Spec.atomWord (at0 n) := by
  simp only [atomT, List.flatMap_cons, List.flatMap_append, h, Spec.atomWord, at0]
  simp [segL, Spec.termWord, Spec.numWord, Spec.toBits_zero, Spec.bitLetter]

theorem corr_rule {hs bs : List Seg} {h n : ℕ} (hh : hs.flatMap (segL V (a, b)) = Spec.numWord h)
    (hb : bs.flatMap (segL V (a, b)) = Spec.numWord n) :
    (ruleT hs bs).flatMap (segL V (a, b)) = Spec.ruleWord ⟨at0 h, [at0 n]⟩ := by
  simp only [ruleT, List.flatMap_cons, List.flatMap_append, corr_atom hh, corr_atom hb,
    Spec.ruleWord]
  simp [segL]

end Corr

variable (A : Type) [Language.graph.Structure A] [LinearOrder A] [Fintype A]

/-- The sorted list of the vertices. -/
noncomputable def verts : List A := (Finset.univ : Finset A).sort (· ≤ ·)

variable {A}

theorem mem_verts (a : A) : a ∈ verts A := by simp [verts]

theorem verts_sorted : (verts A).Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise

theorem verts_nodup : (verts A).Nodup := Finset.sort_nodup _ _

variable (A)

open Classical in
/-- The edges, in lexicographic order. -/
noncomputable def edges : List (A × A) :=
  ((verts A).flatMap (fun a => (verts A).map (fun b => (a, b)))).filter
    (fun e => decide (Phi 2 e.1 e.2))

variable {A}

theorem mem_edges (e : A × A) : e ∈ edges A ↔ Phi 2 e.1 e.2 := by
  simp [edges, mem_verts]

theorem edges_sorted : (edges A).Pairwise (fun p q => p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2) := by
  apply List.Pairwise.filter
  rw [List.pairwise_flatMap]
  refine ⟨fun a _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact verts_sorted.imp fun h => Or.inr ⟨rfl, h⟩
  · refine verts_sorted.imp ?_
    intro a a' h x hx y hy
    simp only [List.mem_map] at hx hy
    obtain ⟨_, -, rfl⟩ := hx
    obtain ⟨_, -, rfl⟩ := hy
    exact Or.inl h

/-- The parameters of the blocks of each family. -/
noncomputable def ps (a0 : A) : ℕ → List (A × A)
  | 0 => [(a0, a0)]
  | 1 => (verts A).map (fun a => (a, a))
  | 2 => edges A
  | 3 => [(a0, a0)]
  | 4 => (verts A).map (fun a => (a, a))
  | _ => edges A

theorem mem_ps (a0 : A) (h0 : ∀ c, a0 ≤ c) (m : ℕ) (a b : A) :
    (a, b) ∈ ps a0 m ↔ Phi m a b := by
  match m with
  | 0 | 3 =>
    simp only [ps, List.mem_singleton, Prod.mk.injEq, Phi]
    constructor
    · rintro ⟨h1, h2⟩
      rw [h2, h1]
      exact ⟨h0, rfl⟩
    · rintro ⟨h1, h2⟩
      have h3 := le_antisymm (h1 a0) (h0 a)
      exact ⟨h3, h2.trans h3⟩
  | 1 | 4 =>
    simp only [ps, List.mem_map, Prod.mk.injEq, Phi, mem_verts, true_and]
    constructor
    · rintro ⟨c, h1, h2⟩
      rw [← h1, ← h2]
    · intro h
      exact ⟨a, rfl, h.symm⟩
  | 2 => exact mem_edges (a, b)
  | n + 5 => exact mem_edges (a, b)

theorem ps_sorted (a0 : A) (m : ℕ) :
    (ps a0 m).Pairwise (fun p q => p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2) := by
  have hd : ((verts A).map (fun a => (a, a))).Pairwise
      (fun p q => p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2) := by
    rw [List.pairwise_map]
    exact verts_sorted.imp Or.inl
  match m with
  | 0 | 3 => simp [ps]
  | 1 | 4 => exact hd
  | 2 => exact edges_sorted
  | n + 5 => exact edges_sorted

variable (A)

/-- The instance of #ADORNMENTS built from the graph. -/
noncomputable def inst : Problem.Instance :=
  ⟨Problem.prog (names (verts A)) (verts A) (edges A), (names (verts A)).Q⟩

variable {A}

theorem word_inst (a0 : A) : Spec.word (inst A) = wordL (verts A) (ps a0) := by
  set V := verts A
  set N := names V
  have h1 : (List.range 6) = [0, 1, 2, 3, 4, 5] := rfl
  rw [wordL, h1]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  simp only [ps, List.flatMap_singleton, List.flatMap_map]
  rw [Spec.word, inst, Problem.prog, List.flatMap_append, List.flatMap_append,
    List.flatMap_assoc, List.flatMap_assoc, List.flatMap_singleton]
  have e0 : (tmpl 0).flatMap (segL V (a0, a0)) = Spec.numWord N.Q := corr_numQ V a0 a0
  have e1 : ∀ a, (tmpl 1).flatMap (segL V (a, a)) =
      (Problem.vRules N a).flatMap Spec.ruleWord := by
    intro a
    simp only [tmpl, List.flatMap_append, Problem.vRules, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [corr_rule (corr_numS V a a) (corr_numX0 V a a),
      corr_rule (corr_numS V a a) (corr_numZ V a a)]
  have e2 : ∀ e : A × A, (tmpl 2).flatMap (segL V e) =
      (Problem.eRules N e).flatMap Spec.ruleWord := by
    rintro ⟨a, b⟩
    simp only [tmpl, List.flatMap_append, Problem.eRules, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [corr_rule (corr_numP V a b) (corr_numX0 V a b),
      corr_rule (corr_numP V a b) (corr_numX1 V a b)]
  have e3 : (tmpl 3).flatMap (segL V (a0, a0)) =
      .rule :: (Spec.atomWord (at0 N.Q) ++ Spec.atomWord (at0 N.Z)) := by
    simp only [tmpl, List.flatMap_cons, List.flatMap_append]
    rw [corr_atom (corr_numQ V a0 a0), corr_atom (corr_numZ V a0 a0)]
    rfl
  have e4 : ∀ a, (tmpl 4).flatMap (segL V (a, a)) = Spec.atomWord (at0 (N.s a)) :=
    fun a => corr_atom (corr_numS V a a)
  have e5 : ∀ e : A × A, (tmpl 5).flatMap (segL V e) = Spec.atomWord (at0 (N.p e.1 e.2)) := by
    rintro ⟨a, b⟩
    exact corr_atom (corr_numP V a b)
  rw [e0, e3]
  simp only [e1, e2, e4, e5]
  simp only [Problem.qRule, Problem.qBody, Spec.ruleWord, List.flatMap_cons, List.flatMap_append,
    List.flatMap_map, List.append_assoc, List.cons_append]
  rfl

end Red
