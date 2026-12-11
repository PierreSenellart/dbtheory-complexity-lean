import Proof.Member
import CslibFrontier.Computability.Complexity.Problems.Coloring

/-!
# coNP-hardness for two examples

Reduction from non-3-colorability (the complement of the NP-complete `ThreeColoring`): a graph `G`
goes to the Boolean annotated CQ `(q∅, E)` with the single positive example `G` (as a symmetric
binary relation) and the single negative example `K₃`. A fitting CQ exists iff `G ↛ K₃`, i.e. iff
`G` is not 3-colorable (fitting existence for a bounded number of examples, [CD15]).

Vertex `i` (the `i`-th distinct declared vertex of `G`) is represented by `nu i = 2^(i+1) - 1`, whose
binary representation is `i + 1` ones; then the encodings of the facts `E(nu i, nu j)` are ordered
like the pairs `(i, j)`, so the list of facts generated in lexicographic order of `(i, j)` is the
sorted listing used by `Spec.enc`.
-/

open Turing.MultiTapeTM Problem Cslib.Complexity

namespace Proof

def nu (i : ℕ) : ℕ := ofBits (List.replicate (i + 1) true)

theorem bits_nu (i : ℕ) : (nu i).bits = List.replicate (i + 1) true := by
  rw [nu, bits_ofBits]
  apply List.rdropWhile_eq_self_iff.2
  intro hl
  simp [List.getLast_eq_getElem]

theorem nu_injective : Function.Injective nu := by
  intro i j h
  have := congrArg Nat.bits h
  rw [bits_nu, bits_nu] at this
  have := congrArg List.length this
  simp at this
  exact this

/-- The facts `E(nu i, nu j)` for `i, j < n` with `adj i j`, in lexicographic order of `(i, j)`. -/
def pairsFacts (n : ℕ) (adj : ℕ → ℕ → Bool) : List Atom :=
  (List.range n).flatMap (fun i =>
    ((List.range n).filter (fun j => adj i j)).map (fun j => (⟨0, [nu i, nu j]⟩ : Atom)))

theorem mem_pairsFacts {n : ℕ} {adj : ℕ → ℕ → Bool} {a : Atom} :
    a ∈ pairsFacts n adj ↔ ∃ i < n, ∃ j < n, adj i j = true ∧ a = ⟨0, [nu i, nu j]⟩ := by
  simp only [pairsFacts, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨i, hi, j, ⟨hj, ha⟩, rfl⟩; exact ⟨i, hi, j, hj, ha, rfl⟩
  · rintro ⟨i, hi, j, hj, ha, rfl⟩; exact ⟨i, hi, j, ⟨hj, ha⟩, rfl⟩

/-! ### Order of the encodings -/

theorem flatMap_replicate_true (m : ℕ) :
    (List.replicate m true).flatMap (fun b => [true, b]) = List.replicate (2 * m) true := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.flatMap_cons, ih,
      show 2 * (m + 1) = (2 * m + 1) + 1 by ring]
    simp [List.replicate_succ]

theorem frame_replicate_true (m : ℕ) :
    frame (List.replicate m true) = List.replicate (2 * m) true ++ [false] := by
  rw [frame, flatMap_replicate_true]

theorem encAtom_pair (i j : ℕ) : Spec.encAtom ⟨0, [nu i, nu j]⟩ =
    false :: (List.replicate (2 * (i + 1)) true ++
      false :: (List.replicate (2 * (j + 1)) true ++ [false])) := by
  show frame (encNat 0) ++ (frame (encNat (nu i)) ++ (frame (encNat (nu j)) ++ [])) = _
  simp only [encNat_apply, bits_nu, frame_replicate_true]
  simp [frame]

theorem replicate_lt {a a' : ℕ} (h : a < a') (X Y : List Bool) :
    List.replicate a true ++ false :: X < List.replicate a' true ++ Y := by
  induction a generalizing a' with
  | zero =>
    obtain ⟨a', rfl⟩ : ∃ b, a' = b + 1 := ⟨a' - 1, by omega⟩
    simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append]
    exact List.Lex.rel (by decide)
  | succ a ih =>
    obtain ⟨a', rfl⟩ : ∃ b, a' = b + 1 := ⟨a' - 1, by omega⟩
    simp only [List.replicate_succ, List.cons_append]
    exact List.Lex.cons (ih (by omega))

theorem append_lt_append {c A B : List Bool} (h : A < B) : c ++ A < c ++ B := by
  induction c with
  | nil => simpa using h
  | cons x c ih => exact List.Lex.cons ih

theorem encAtom_pair_lt {i j i' j' : ℕ} (h : i < i' ∨ (i = i' ∧ j < j')) :
    Spec.encAtom ⟨0, [nu i, nu j]⟩ < Spec.encAtom ⟨0, [nu i', nu j']⟩ := by
  rw [encAtom_pair, encAtom_pair]
  rcases h with h | ⟨rfl, h⟩
  · exact List.Lex.cons (replicate_lt (by omega) _ _)
  · apply List.Lex.cons
    apply append_lt_append
    apply List.Lex.cons
    exact replicate_lt (by omega) _ _

theorem pairsFacts_sorted (n : ℕ) (adj : ℕ → ℕ → Bool) :
    ((pairsFacts n adj).map Spec.encAtom).Pairwise (· < ·) := by
  rw [List.pairwise_map, pairsFacts, List.pairwise_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact ((List.pairwise_lt_range (n := n)).filter _).imp
      (fun h => encAtom_pair_lt (Or.inr ⟨rfl, h⟩))
  · apply (List.pairwise_lt_range (n := n)).imp
    intro i i' hii' a ha a' ha'
    simp only [List.mem_map] at ha ha'
    obtain ⟨j, -, rfl⟩ := ha
    obtain ⟨j', -, rfl⟩ := ha'
    exact encAtom_pair_lt (Or.inl hii')

/-! ### The reduction -/

def graphFacts (G : Graph) : List Atom :=
  pairsFacts G.distinctVertices.length (fun i j =>
    G.adjBool (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0))

def k3Facts : List Atom := pairsFacts 3 (fun i j => decide (i ≠ j))

def redRaw (G : Graph) : RInst := (⟨[], []⟩, [(graphFacts G, [])], [(k3Facts, [])])

def red (G : Graph) : Instance := cook (redRaw G)

theorem nu_pt : ComputableInPolyTime nu encUnary encNat := by
  have := ComputableInPolyTime.bitsToNat
  unfold nu; polytime

theorem graphFacts_pt : ComputableInPolyTime graphFacts encGraph (encList Spec.encAtom) := by
  have := nu_pt
  unfold graphFacts pairsFacts; polytime

theorem redRaw_pt : ComputableInPolyTime redRaw encGraph encRInst := by
  have := graphFacts_pt
  unfold redRaw; polytime

theorem sortedList_singleton {α : Type} [Nonempty α] [DecidableEq α] (e : α ↪ List Bool) (a : α) :
    sortedList e ([a] : List α).toFinset = [a] :=
  sortedList_toFinset e [a] (by simp)

theorem raw_red (G : Graph) : raw (red G) = redRaw G := by
  simp only [raw, red, cook, redRaw, List.map_cons, List.map_nil]
  rw [sortedList_singleton, sortedList_singleton]
  simp only [List.map_cons, List.map_nil, rawEx, toEx, Prod.mk.injEq, List.cons.injEq, and_true,
    true_and]
  exact ⟨sortedList_toFinset _ _ (pairsFacts_sorted _ _),
    sortedList_toFinset _ _ (pairsFacts_sorted _ _)⟩

theorem red_pt : ComputableInPolyTime red encGraph Spec.enc :=
  pt_of_enc_eq redRaw_pt (fun G => by rw [enc_eq, raw_red])

/-! ### Correctness -/

/-- `A → B` as sets of facts of Boolean examples. -/
def HomFacts (A B : List Atom) : Prop := ∃ h : ℕ → ℕ, ∀ a ∈ A, a.map h ∈ B

theorem red_fits_iff (G : Graph) :
    (∃ q', (red G).Candidate q' ∧ q'.Fits (red G).pos (red G).neg) ↔
      ¬ HomFacts (graphFacts G) k3Facts := by
  constructor
  · rintro ⟨q', -, hpos, hneg⟩ ⟨h2, hh2⟩
    obtain ⟨h1, hh1, hhead⟩ := answers_toEx.1
      (hpos (toEx (graphFacts G, [])) (mem_cook_pos.2 ⟨_, by simp [redRaw], rfl⟩))
    have hq : q'.head = [] := List.map_eq_nil_iff.1 hhead
    apply hneg (toEx (k3Facts, [])) (mem_cook_neg.2 ⟨_, by simp [redRaw], rfl⟩)
    refine answers_toEx.2 ⟨h2 ∘ h1, fun α hα => ?_, by simp [hq]⟩
    have := hh2 _ (hh1 α hα)
    simpa [Atom.map, List.map_map] using this
  · intro hnot
    refine ⟨⟨[], graphFacts G⟩, ⟨fun x hx => by simp at hx, List.nodup_nil, rfl, ?_⟩, ?_, ?_⟩
    · intro α hα
      exact ⟨α, cook_atoms.2 (by simp [allAtoms, redRaw, hα]), rfl, rfl⟩
    · intro e he
      obtain ⟨ρ, hρ, rfl⟩ := mem_cook_pos.1 he
      simp only [redRaw, List.mem_singleton] at hρ
      subst hρ
      exact answers_toEx.2 ⟨id, fun α hα => by simpa [Atom.map] using hα, rfl⟩
    · intro e he hans
      obtain ⟨ρ, hρ, rfl⟩ := mem_cook_neg.1 he
      simp only [redRaw, List.mem_singleton] at hρ
      subst hρ
      obtain ⟨h, hh, -⟩ := answers_toEx.1 hans
      exact hnot ⟨h, hh⟩

theorem homFacts_iff (G : Graph) : HomFacts (graphFacts G) k3Facts ↔ G ∈ ThreeColoring := by
  rw [mem_KColoring_iff]
  set vs := G.distinctVertices with hvs
  constructor
  · rintro ⟨h, hh⟩
    classical
    let c : ℕ → ℕ := fun v =>
      ((List.range 3).find? (fun t => decide (nu t = h (nu (vs.idxOf v))))).getD 0
    have hc3 : ∀ v, c v < 3 := by
      intro v
      simp only [c]
      cases hf : (List.range 3).find? (fun t => decide (nu t = h (nu (vs.idxOf v)))) with
      | none => simp
      | some t =>
        have := List.mem_of_find?_eq_some hf
        simpa using this
    have hcval : ∀ v t, t < 3 → h (nu (vs.idxOf v)) = nu t → c v = t := by
      intro v t ht hv
      simp only [c]
      have hex : ∃ t' ∈ List.range 3, decide (nu t' = h (nu (vs.idxOf v))) = true :=
        ⟨t, by simpa using ht, by simp [hv]⟩
      obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 hex)
      rw [ht']
      have := List.find?_some ht'
      simp only [decide_eq_true_eq, hv] at this
      exact nu_injective this
    refine ⟨c, fun v _ => hc3 v, fun u hu v hv hadj => ?_⟩
    have hu' : u ∈ vs := Graph.mem_distinctVertices.2 hu
    have hv' : v ∈ vs := Graph.mem_distinctVertices.2 hv
    have hiu : vs.idxOf u < vs.length := List.idxOf_lt_length_iff.2 hu'
    have hiv : vs.idxOf v < vs.length := List.idxOf_lt_length_iff.2 hv'
    have hmem : (⟨0, [nu (vs.idxOf u), nu (vs.idxOf v)]⟩ : Atom) ∈ graphFacts G := by
      rw [graphFacts, mem_pairsFacts]
      refine ⟨_, hiu, _, hiv, ?_, rfl⟩
      rw [List.getD_eq_getElem _ _ hiu, List.getD_eq_getElem _ _ hiv, List.getElem_idxOf,
        List.getElem_idxOf, Graph.adjBool_eq_true_iff]
      exact hadj
    have := hh _ hmem
    simp only [Atom.map, List.map_cons, List.map_nil, k3Facts, mem_pairsFacts] at this
    obtain ⟨s, hs, t, ht, hst, heq⟩ := this
    simp only [Atom.mk.injEq, List.cons.injEq, and_true, true_and] at heq
    rw [hcval u s hs heq.1, hcval v t ht heq.2]
    simpa using hst
  · rintro ⟨c, hc3, hcadj⟩
    refine ⟨fun v => nu (c (vs.getD (Function.invFun nu v) 0)), fun a ha => ?_⟩
    rw [graphFacts, mem_pairsFacts] at ha
    obtain ⟨i, hi, j, hj, hadj, rfl⟩ := ha
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj, Graph.adjBool_eq_true_iff] at hadj
    have hvi : vs[i] ∈ G.vertices := Graph.mem_distinctVertices.1 (List.getElem_mem hi)
    have hvj : vs[j] ∈ G.vertices := Graph.mem_distinctVertices.1 (List.getElem_mem hj)
    simp only [Atom.map, List.map_cons, List.map_nil, Function.leftInverse_invFun nu_injective _,
      k3Facts, mem_pairsFacts]
    refine ⟨c vs[i], hc3 _ hvi, c vs[j], hc3 _ hvj, ?_, ?_⟩
    · simpa using hcadj _ hvi _ hvj hadj
    · have hi' : i < vs.length := hi
      have hj' : j < vs.length := hj
      simp [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj']

theorem red_wf (G : Graph) : (red G).WellFormed := by
  rw [red, ← wfB_iff]
  have hk3 : ∀ a ∈ k3Facts, a.rel = 0 ∧ a.args.length = 2 := by
    intro a ha
    obtain ⟨i, -, j, -, -, rfl⟩ := mem_pairsFacts.1 ha
    simp
  have hg : ∀ a ∈ graphFacts G, a.rel = 0 ∧ a.args.length = 2 := by
    intro a ha
    obtain ⟨i, -, j, -, -, rfl⟩ := mem_pairsFacts.1 ha
    simp
  have hall : ∀ a ∈ allAtoms (redRaw G), a.rel = 0 ∧ a.args.length = 2 := by
    intro a ha
    simp only [allAtoms, redRaw, List.mem_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] at ha
    rcases ha with (ha | ha) | ha
    · simp at ha
    · exact hg a ha
    · exact hk3 a ha
  simp only [wfB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq]
  refine ⟨⟨⟨⟨by simp [redRaw], by simp [redRaw]⟩, by simp [redRaw]⟩, by simp [redRaw]⟩, ?_⟩
  intro a ha b hb
  right
  rw [(hall a ha).2, (hall b hb).2]

theorem red_numExamples (G : Graph) : (red G).numExamples = 2 := by
  simp [red, cook, redRaw, Instance.numExamples]

theorem red_correct (G : Graph) : G ∈ ThreeColoringᶜ ↔ red G ∈ {i | IsYes (2 : ℕ) i} := by
  have h := isYes_iff (2 : ℕ) (red G)
  show ¬ G ∈ ThreeColoring ↔ IsYes (2 : ℕ) (red G)
  rw [h, red_fits_iff, homFacts_iff, red_numExamples]
  simp [red_wf]

theorem hard : coNPHard Spec.enc {i | IsYes (2 : ℕ) i} :=
  ThreeColoring_npHard.compl.trans ⟨red, red_pt, red_correct⟩

end Proof
