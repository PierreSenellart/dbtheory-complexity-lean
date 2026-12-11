import Proof.MemDefs

open Problem

namespace ProofAux

variable (Q : Param)

def buildT : List Step → PTree
  | [] => .node ⟨0, []⟩ []
  | s :: rest => .node s.2.1 (s.2.2.map fun f => if isInt Q f then buildT rest else .node f [])

def ChainP : List Step → Prop
  | [] => True
  | [s] => s.2.2.filter (isInt Q) = []
  | s :: t :: r => s.2.2.filter (isInt Q) = [t.2.1] ∧ ChainP (t :: r)

variable {Q}

theorem chainOK_iff : ∀ {w : List Step}, w ≠ [] → (chainOK Q w = true ↔ ChainP Q w)
  | [], h => absurd rfl h
  | [s], _ => by simp [chainOK, ChainP]
  | s :: t :: r, _ => by
    have ih := chainOK_iff (w := t :: r) (by simp)
    simp only [chainOK, decide_eq_true_eq, List.map_cons, List.tail_cons, ChainP] at ih ⊢
    rw [← ih]
    constructor
    · intro h
      simp only [List.cons_append, List.cons.injEq] at h
      exact ⟨h.1, by rw [h.2]⟩
    · rintro ⟨h1, h2⟩
      simp only [List.cons_append, List.cons.injEq]
      exact ⟨h1, by rw [h2]⟩

theorem isIntensionalB_iff {prog : List Rule} {p : ℕ} :
    isIntensionalB prog p = true ↔ IsIntensional prog p := by
  simp [isIntensionalB, IsIntensional, List.any_eq_true]

theorem isInt_inst {σ : Rule} (hσ : σ ∈ Q.program) (h : ℕ → ℕ) :
    isInt Q (σ.head.inst h) = true := by
  simp only [isInt, Atom.inst, isIntensionalB_iff]
  exact ⟨σ, hσ, rfl⟩

theorem label_buildT_cons (s : Step) (rest : List Step) : (buildT Q (s :: rest)).label = s.2.1 := rfl

/-- One intensional element in a list. -/
theorem mem_filter_singleton {α : Type} {p : α → Bool} {l : List α} {x a : α}
    (h : l.filter p = [x]) (ha : a ∈ l) (hp : p a = true) : a = x := by
  have : a ∈ l.filter p := List.mem_filter.2 ⟨ha, hp⟩
  rw [h] at this; simpa using this

theorem children_label (s : Step) (rest : List Step) (hc : ChainP Q (s :: rest)) :
    (s.2.2.map fun f => if isInt Q f then buildT Q rest else .node f []).map PTree.label = s.2.2 := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id s.2.2]
  apply List.map_congr_left
  intro f hf
  simp only [Function.comp_apply, id]
  split_ifs with hi
  · cases rest with
    | nil =>
      simp only [ChainP] at hc
      have : f ∈ s.2.2.filter (isInt Q) := List.mem_filter.2 ⟨hf, hi⟩
      rw [hc] at this; simp at this
    | cons t r =>
      simp only [ChainP] at hc
      rw [label_buildT_cons, mem_filter_singleton hc.1 hf hi]
  · rfl

theorem chainP_tail {s : Step} {rest : List Step} (h : ChainP Q (s :: rest)) : ChainP Q rest := by
  cases rest with
  | nil => trivial
  | cons t r => exact h.2

/-- Labels of a built tree are heads of steps or non-intensional facts. -/
theorem labels_buildT {b : Fact} : ∀ {w : List Step}, w ≠ [] → ChainP Q w →
    LabelOccurs b (buildT Q w) → b ∈ w.map (·.2.1) ∨ isInt Q b = false
  | [], h, _, _ => absurd rfl h
  | s :: rest, _, hc, hb => by
    rcases labelOccurs_node.1 hb with rfl | ⟨c, hcm, hb⟩
    · exact Or.inl (by simp)
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hcm
      split_ifs at hb with hi
      · cases rest with
        | nil =>
          simp only [ChainP] at hc
          have : f ∈ s.2.2.filter (isInt Q) := List.mem_filter.2 ⟨hf, hi⟩
          rw [hc] at this; simp at this
        | cons t r =>
          rcases labels_buildT (by simp) (chainP_tail hc) hb with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr h
      · rw [labelOccurs_leaf hb]
        exact Or.inr (by simpa using hi)

/-- Heads of steps occur in the built tree. -/
theorem head_occurs : ∀ {w : List Step}, ChainP Q w → ∀ t ∈ w, LabelOccurs t.2.1 (buildT Q w)
  | [], _, t, ht => by simp at ht
  | s :: rest, hc, t, ht => by
    rcases List.mem_cons.1 ht with rfl | ht
    · exact .root _
    · cases rest with
      | nil => simp at ht
      | cons u r =>
        simp only [ChainP] at hc
        have hu : u.2.1 ∈ t.2.2.filter (isInt Q) ∨ True := Or.inr trivial
        have hmem : u.2.1 ∈ s.2.2 := by
          have : u.2.1 ∈ s.2.2.filter (isInt Q) := by rw [hc.1]; simp
          exact (List.mem_filter.1 this).1
        have hint : isInt Q u.2.1 = true := by
          have : u.2.1 ∈ s.2.2.filter (isInt Q) := by rw [hc.1]; simp
          exact (List.mem_filter.1 this).2
        refine .child _ _ (buildT Q (u :: r)) ?_ (head_occurs hc.2 t ht)
        exact List.mem_map.2 ⟨u.2.1, hmem, by simp [hint]⟩


theorem count_flatMap_ite {α : Type} [DecidableEq α] (p : α → Bool) (L : List α) (a : α) :
    ∀ l : List α, (l.flatMap fun f => if p f then L else [f]).count a =
      (l.filter fun f => !p f).count a + l.countP p * L.count a
  | [] => by simp
  | f :: l => by
    have ih := count_flatMap_ite p L a l
    simp only [List.flatMap_cons, List.count_append, ih, List.filter_cons, List.countP_cons]
    cases hp : p f <;> simp [List.count_cons] <;> ring

theorem stepValid_iff {s : Step} : stepValid Q s = true ↔ ∃ σ ∈ Q.program,
    σ.head.inst (hOf Q s.1) = s.2.1 ∧ σ.body.map (Atom.inst (hOf Q s.1)) = s.2.2 := by
  simp [stepValid, stepOK, List.any_eq_true]

theorem body_ne_nil {s : Step} (h : stepValid Q s = true) : s.2.2 ≠ [] := by
  obtain ⟨σ, hσ, _, hb⟩ := stepValid_iff.1 h
  rw [← hb]
  simpa using (Q.rules_wellFormed σ hσ).1

theorem countP_filter_eq_length {α : Type} (p : α → Bool) (l : List α) :
    l.countP p = (l.filter p).length := List.countP_eq_length_filter

theorem leaves_buildT_count (α : Fact) : ∀ {w : List Step}, w ≠ [] → (∀ s ∈ w, stepValid Q s = true) →
    ChainP Q w → (buildT Q w).leaves.count α = (leavesW Q w).count α
  | [], h, _, _ => absurd rfl h
  | s :: rest, _, hv, hc => by
    have hne := body_ne_nil (hv s (by simp))
    obtain ⟨f0, fs, hf⟩ := List.exists_cons_of_ne_nil hne
    have hleaves : (buildT Q (s :: rest)).leaves =
        s.2.2.flatMap fun f => if isInt Q f then (buildT Q rest).leaves else [f] := by
      simp only [buildT]
      rw [hf, List.map_cons, leaves_cons]
      simp only [List.flatMap_cons, List.flatMap_map]
      congr 1
      · split_ifs <;> simp
      · apply List.flatMap_congr; intro f _; split_ifs <;> simp
    rw [hleaves, count_flatMap_ite, countP_filter_eq_length]
    simp only [leavesW, List.flatMap_cons, List.count_append]
    cases rest with
    | nil => simp only [ChainP] at hc; simp [hc, leavesW]
    | cons t r =>
      simp only [ChainP] at hc
      rw [hc.1, leaves_buildT_count α (by simp) (fun s hs => hv s (List.mem_cons_of_mem _ hs)) hc.2]
      simp [leavesW]


theorem inBase_inst {D : Finset Fact} {σ : Rule} (hσ : σ ∈ Q.program) {b : Atom}
    (hb : b ∈ σ.head :: σ.body) (h : ℕ → ℕ) (hdom : ∀ c ∈ (b.inst h).args, InDom D c) :
    InBase Q D (b.inst h) :=
  ⟨⟨σ, hσ, b, hb, rfl⟩, by simp [Atom.inst, Q.arity_consistent σ hσ b hb], hdom⟩

theorem sound_tree {D : Finset Fact} : ∀ {w : List Step}, w ≠ [] →
    (∀ s ∈ w, stepValid Q s = true) → ChainP Q w →
    (∀ f ∈ labelsW w, ∀ c ∈ f.args, InDom D c) → (∀ f ∈ leavesW Q w, f ∈ D) →
    IsProofTree Q D (buildT Q w)
  | [], h, _, _, _, _ => absurd rfl h
  | s :: rest, _, hv, hc, hdom, hD => by
    obtain ⟨σ, hσ, hhd, hbody⟩ := stepValid_iff.1 (hv s (by simp))
    have hdom_s : ∀ f ∈ s.2.1 :: s.2.2, ∀ c ∈ f.args, InDom D c := fun f hf =>
      hdom f (by simp only [labelsW, List.flatMap_cons]; exact List.mem_append_left _ hf)
    refine .step _ _ σ (hOf Q s.1) ?_ ?_ hσ hhd.symm ?_ ?_
    · rw [← hhd]
      exact inBase_inst hσ (by simp) _ (by rw [hhd]; exact hdom_s _ (by simp))
    · simpa using body_ne_nil (hv s (by simp))
    · rw [children_label s rest hc, hbody]
    · intro c hc'
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hc'
      split_ifs with hi
      · cases rest with
        | nil =>
          simp only [ChainP] at hc
          have : f ∈ s.2.2.filter (isInt Q) := List.mem_filter.2 ⟨hf, hi⟩
          rw [hc] at this; simp at this
        | cons t r =>
          refine sound_tree (by simp) (fun s hs => hv s (List.mem_cons_of_mem _ hs))
            (chainP_tail hc) (fun f hf c hc => hdom f ?_ c hc) (fun f hf => hD f ?_)
          · simp only [labelsW, List.flatMap_cons] at hf ⊢
            exact List.mem_append_right _ hf
          · simp only [leavesW, List.flatMap_cons] at hf ⊢
            exact List.mem_append_right _ hf
      · refine .leaf _ ?_ (hD f ?_)
        · rw [← hbody] at hf
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hf
          exact inBase_inst hσ (List.mem_cons_of_mem _ hb) _
            (hdom_s _ (List.mem_cons_of_mem _ (hbody ▸ List.mem_map_of_mem hb)))
        · simp only [leavesW, List.flatMap_cons]
          exact List.mem_append_left _ (List.mem_filter.2 ⟨hf, by simpa using hi⟩)

theorem sound_nonrec : ∀ {w : List Step}, w ≠ [] → (∀ s ∈ w, stepValid Q s = true) →
    ChainP Q w → (w.map (·.2.1)).Nodup → NonRecursive (buildT Q w)
  | [], h, _, _, _ => absurd rfl h
  | s :: rest, _, hv, hc, hnd => by
    obtain ⟨σ, hσ, hhd, _⟩ := stepValid_iff.1 (hv s (by simp))
    have hint : isInt Q s.2.1 = true := by rw [← hhd]; exact isInt_inst hσ _
    refine .mk _ _ ?_ ?_
    · intro c hc' hocc
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hc'
      split_ifs at hocc with hi
      · cases rest with
        | nil =>
          simp only [ChainP] at hc
          have : f ∈ s.2.2.filter (isInt Q) := List.mem_filter.2 ⟨hf, hi⟩
          rw [hc] at this; simp at this
        | cons t r =>
          rcases labels_buildT (by simp) (chainP_tail hc) hocc with h | h
          · rw [List.map_cons, List.nodup_cons] at hnd
            exact hnd.1 h
          · rw [hint] at h; exact Bool.noConfusion h
      · have := labelOccurs_leaf hocc
        rw [this] at hint
        rw [hint] at hi; exact hi rfl
    · intro c hc'
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hc'
      split_ifs with hi
      · cases rest with
        | nil =>
          simp only [ChainP] at hc
          have : f ∈ s.2.2.filter (isInt Q) := List.mem_filter.2 ⟨hf, hi⟩
          rw [hc] at this; simp at this
        | cons t r =>
          exact sound_nonrec (by simp) (fun s hs => hv s (List.mem_cons_of_mem _ hs))
            (chainP_tail hc) (List.nodup_cons.1 (by simpa using hnd)).2
      · exact nonRecursive_leaf _

end ProofAux
