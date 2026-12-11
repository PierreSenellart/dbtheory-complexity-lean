import Proof.PTree

/-!
# Derivability and canonical proof trees
-/

namespace WM
open Problem

/-- Derivability of a fact from the facts of `X`, with all labels in `base(D, Σ)` and all leaves
in `D`. -/
inductive Deriv (prog : Program) (D : Database) (X : Set Fact) : Fact → Prop
  | leaf {f : Fact} : f ∈ X → f ∈ D → f ∈ base D prog → Deriv prog D X f
  | rule {σ : Rule} {h : Var → Const} : σ ∈ prog → σ.head.subst h ∈ base D prog →
      (∀ a ∈ σ.body, Deriv prog D X (a.subst h)) → Deriv prog D X (σ.head.subst h)

variable {prog : Program} {D : Database} {X Y : Set Fact} {α : Fact}

theorem Deriv.mono (hXY : X ⊆ Y) {f : Fact} (h : Deriv prog D X f) : Deriv prog D Y f := by
  induction h with
  | leaf h1 h2 h3 => exact .leaf (hXY h1) h2 h3
  | rule hσ hb _ ih => exact .rule hσ hb ih

/-- **A proof tree derives its root from its support.** -/
theorem deriv_of_isProofTree {T : LabeledTree} (hT : T.IsProofTree prog D α) :
    Deriv prog D T.support α := by
  obtain ⟨⟨-, -, rank, hrank⟩, hbase, hroot, hleaf, hrule⟩ := hT
  let M := Finset.univ.sup rank + 1
  have hM : ∀ v, rank v < M := fun v =>
    Nat.lt_succ_of_le (Finset.le_sup (f := rank) (Finset.mem_univ v))
  suffices ∀ m v, M - rank v = m → Deriv prog D T.support (T.label v) by
    rw [← hroot]; exact this _ _ rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro v hv
    by_cases hl : T.IsLeaf v
    · exact .leaf ⟨v, hl, rfl⟩ (hleaf v hl) (hbase v)
    · have : ∃ u, T.Edge v u := by
        by_contra hc; push Not at hc; exact hl hc
      obtain ⟨σ, hσ, h, e, hv', hch⟩ := hrule v this
      rw [hv']
      refine .rule hσ (hv' ▸ hbase v) fun a ha => ?_
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
      rw [← hch i]
      have hr := hrank _ _ (e i).2
      exact ih _ (by have := hM (e i).1; omega) _ rfl

/-! ### Stages -/

section Stages

variable (prog D X)

def Leafable (f : Fact) : Prop := f ∈ X ∧ f ∈ D ∧ f ∈ base D prog

/-- Facts derivable within `k` rounds. -/
def S : ℕ → Set Fact
  | 0 => ∅
  | k + 1 => {f | Leafable prog D X f ∨ ∃ σ ∈ prog, ∃ h : Var → Const,
      f = σ.head.subst h ∧ f ∈ base D prog ∧ ∀ a ∈ σ.body, a.subst h ∈ S k}

variable {prog D X}

theorem S_mono_succ : ∀ k, S prog D X k ⊆ S prog D X (k + 1)
  | 0 => by simp [S]
  | k + 1 => by
    intro f hf
    rcases hf with hf | ⟨σ, hσ, h, rfl, hb, hall⟩
    · exact Or.inl hf
    · exact Or.inr ⟨σ, hσ, h, rfl, hb, fun a ha => S_mono_succ k (hall a ha)⟩

theorem S_mono {k l : ℕ} (hkl : k ≤ l) : S prog D X k ⊆ S prog D X l := by
  induction hkl with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (S_mono_succ _)

theorem exists_bound_list {β : Type} (l : List β) (P : β → ℕ → Prop)
    (hmono : ∀ b k k', k ≤ k' → P b k → P b k') (h : ∀ b ∈ l, ∃ k, P b k) :
    ∃ K, ∀ b ∈ l, P b K := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons b l ih =>
    obtain ⟨k, hk⟩ := h b (by simp)
    obtain ⟨K, hK⟩ := ih fun b' hb' => h b' (by simp [hb'])
    refine ⟨max k K, fun b' hb' => ?_⟩
    rcases List.mem_cons.mp hb' with rfl | hb'
    · exact hmono _ _ _ (le_max_left _ _) hk
    · exact hmono _ _ _ (le_max_right _ _) (hK b' hb')

theorem deriv_iff_S {f : Fact} : Deriv prog D X f ↔ ∃ k, f ∈ S prog D X k := by
  constructor
  · intro h
    induction h with
    | leaf h1 h2 h3 => exact ⟨1, Or.inl ⟨h1, h2, h3⟩⟩
    | @rule σ h hσ hb _ ih =>
      obtain ⟨K, hK⟩ := exists_bound_list σ.body (fun a k => a.subst h ∈ S prog D X k)
        (fun _ _ _ hkk' hb => S_mono hkk' hb) ih
      exact ⟨K + 1, Or.inr ⟨σ, hσ, h, rfl, hb, hK⟩⟩
  · rintro ⟨k, hk⟩
    induction k generalizing f with
    | zero => exact absurd hk (by simp [S])
    | succ k ih =>
      rcases hk with ⟨h1, h2, h3⟩ | ⟨σ, hσ, h, rfl, hb, hall⟩
      · exact .leaf h1 h2 h3
      · exact .rule hσ hb fun a ha => ih (hall a ha)

variable (prog D X) in
open Classical in
/-- The stage of a fact: the least round deriving it (`0` if not derivable). -/
noncomputable def stage (f : Fact) : ℕ :=
  if h : ∃ k, f ∈ S prog D X k then Nat.find h else 0

theorem mem_S_stage {f : Fact} (h : ∃ k, f ∈ S prog D X k) : f ∈ S prog D X (stage prog D X f) := by
  classical
  rw [stage, dif_pos h]; exact Nat.find_spec h

theorem stage_le {f : Fact} {k : ℕ} (h : f ∈ S prog D X k) : stage prog D X f ≤ k := by
  classical
  rw [stage, dif_pos ⟨k, h⟩]; exact Nat.find_min' _ h

theorem stage_pos {f : Fact} (h : ∃ k, f ∈ S prog D X k) : 0 < stage prog D X f := by
  have := mem_S_stage h
  rcases hs : stage prog D X f with _ | s
  · rw [hs] at this; simp [S] at this
  · omega

variable (prog D X) in
/-- The rule-application witness at the stage of a fact. -/
def WitP (f : Fact) (p : Rule × (Var → Const)) : Prop :=
  p.1 ∈ prog ∧ f = p.1.head.subst p.2 ∧ f ∈ base D prog ∧
    ∀ a ∈ p.1.body, a.subst p.2 ∈ S prog D X (stage prog D X f - 1)

variable (prog D X) in
open Classical in
noncomputable def wit (f : Fact) : Option (Rule × (Var → Const)) :=
  if h : ∃ p, WitP prog D X f p then some (Classical.choose h) else none

theorem wit_spec {f : Fact} (hd : ∃ k, f ∈ S prog D X k) (hl : ¬ Leafable prog D X f) :
    ∃ p, wit prog D X f = some p ∧ WitP prog D X f p := by
  classical
  have hm := mem_S_stage hd
  have hpos := stage_pos hd
  obtain ⟨s, hs⟩ : ∃ s, stage prog D X f = s + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  rw [hs] at hm
  rcases hm with hm | ⟨σ, hσ, h, hf, hb, hall⟩
  · exact absurd hm hl
  · have hex : ∃ p, WitP prog D X f p := ⟨(σ, h), hσ, hf, hb, by rw [hs]; simpa using hall⟩
    exact ⟨_, by rw [wit, dif_pos hex], Classical.choose_spec hex⟩

variable (prog D X) in
open Classical in
/-- Canonical trees with fuel. -/
noncomputable def canonK : ℕ → Fact → PTree
  | 0, f => .node f 0 Fin.elim0
  | k + 1, f =>
    if Leafable prog D X f then .node f 0 Fin.elim0
    else match wit prog D X f with
      | some p => .node f p.1.body.length fun i => canonK k ((p.1.body.get i).subst p.2)
      | none => .node f 0 Fin.elim0

variable (prog D X) in
/-- The canonical tree of a fact. -/
noncomputable def canon (f : Fact) : PTree :=
  canonK prog D X (stage prog D X f) f

theorem label_canonK : ∀ k f, (canonK prog D X k f).label = f
  | 0, f => rfl
  | k + 1, f => by
    classical
    unfold canonK
    split_ifs
    · rfl
    · split <;> rfl

theorem label_canon (f : Fact) : (canon prog D X f).label = f := label_canonK _ _

theorem stage_child {f : Fact} {p : Rule × (Var → Const)} (hw : WitP prog D X f p)
    {a : Atom Var} (ha : a ∈ p.1.body) :
    (∃ k, a.subst p.2 ∈ S prog D X k) ∧
      stage prog D X (a.subst p.2) <
        stage prog D X f := by
  have h1 := hw.2.2.2 a ha
  refine ⟨⟨_, h1⟩, ?_⟩
  have := stage_le h1
  have hpos : 0 < stage prog D X f := by
    rcases hs : stage prog D X f with _ | s
    · rw [hs] at h1; simp [S] at h1
    · omega
  omega

theorem canonK_eq : ∀ (k : ℕ) (f : Fact), (∃ j, f ∈ S prog D X j) →
    stage prog D X f ≤ k → canonK prog D X k f = canon prog D X f := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro f hd hk
    have hpos := stage_pos hd
    obtain ⟨s, hs⟩ : ∃ s, stage prog D X f = s + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [canon, hs]
    classical
    unfold canonK
    by_cases hl : Leafable prog D X f
    · simp [hl]
    · simp only [hl, ↓reduceIte]
      obtain ⟨p, hp, hw⟩ := wit_spec hd hl
      rw [hp]
      simp only
      congr 1
      funext i
      have hc := stage_child hw (List.get_mem _ i)
      rw [ih k' (by omega) _ hc.1 (by omega), ih s (by omega) _ hc.1 (by omega)]

theorem canon_leaf {f : Fact} (hd : ∃ j, f ∈ S prog D X j) (hl : Leafable prog D X f) :
    canon prog D X f = .node f 0 Fin.elim0 := by
  have hpos := stage_pos hd
  obtain ⟨s, hs⟩ : ∃ s, stage prog D X f = s + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  rw [canon, hs]
  classical
  unfold canonK
  simp [hl]

theorem canon_node {f : Fact} (hd : ∃ j, f ∈ S prog D X j) (hl : ¬ Leafable prog D X f) :
    ∃ p, WitP prog D X f p ∧
      canon prog D X f = .node f p.1.body.length fun i => canon prog D X ((p.1.body.get i).subst p.2) := by
  obtain ⟨p, hp, hw⟩ := wit_spec hd hl
  refine ⟨p, hw, ?_⟩
  have hpos := stage_pos hd
  obtain ⟨s, hs⟩ : ∃ s, stage prog D X f = s + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  conv_lhs => rw [canon, hs]
  classical
  unfold canonK
  simp only [hl, ↓reduceIte, hp]
  congr 1
  funext i
  have hc := stage_child hw (List.get_mem _ i)
  exact canonK_eq _ _ hc.1 (by omega)

/-- Every subtree of a canonical tree is canonical, for a derivable fact, and its label is derivable
with a stage not larger (strictly smaller below the root). -/
theorem get_canon : ∀ (q : List ℕ) (f : Fact) (s : PTree), (∃ j, f ∈ S prog D X j) →
    (canon prog D X f).get q = some s →
    (∃ j, s.label ∈ S prog D X j) ∧ s = canon prog D X s.label ∧
      (q ≠ [] → stage prog D X s.label <
        stage prog D X f)
  | [], f, s, hd, h => by
    simp only [PTree.get_nil, Option.some.injEq] at h
    subst h
    rw [label_canon]
    exact ⟨hd, rfl, fun h => absurd rfl h⟩
  | i :: q, f, s, hd, h => by
    by_cases hl : Leafable prog D X f
    · rw [canon_leaf hd hl, PTree.get_cons] at h
      simp at h
    · obtain ⟨p, hw, hc⟩ := canon_node hd hl
      rw [hc, PTree.get_cons] at h
      split_ifs at h with hi
      have hch := stage_child hw (List.get_mem p.1.body ⟨i, hi⟩)
      obtain ⟨h1, h2, h3⟩ := get_canon q _ s hch.1 h
      refine ⟨h1, h2, fun _ => ?_⟩
      rcases q with _ | ⟨j, q⟩
      · simp only [PTree.get_nil, Option.some.injEq] at h
        rw [← h, label_canon]
        exact hch.2
      · exact (h3 (by simp)).trans hch.2

variable (hwf : prog.WellFormed)
include hwf

theorem valid_canon : ∀ (m : ℕ) (f : Fact), (∃ j, f ∈ S prog D X j) →
    stage prog D X f = m → (canon prog D X f).Valid prog D := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro f hd hm
    by_cases hl : Leafable prog D X f
    · rw [canon_leaf hd hl]
      exact ⟨hl.2.2, fun _ => hl.2.1, fun h => absurd h (lt_irrefl 0), fun i => i.elim0⟩
    · obtain ⟨p, hw, hc⟩ := canon_node hd hl
      rw [hc]
      refine ⟨hw.2.2.1, fun h0 => ?_, fun _ => ⟨p.1, hw.1, p.2, rfl, hw.2.1, fun i => ?_⟩,
        fun i => ?_⟩
      · exact absurd (List.length_eq_zero_iff.mp h0) (hwf _ hw.1).1
      · rw [label_canon]; rfl
      · have hch := stage_child hw (List.get_mem p.1.body i)
        exact ih _ (hm ▸ hch.2) _ hch.1 rfl

/-- **Canonical proof trees.** A derivable fact has a non-recursive, unambiguous proof tree whose
support is contained in `X`. -/
theorem exists_good_tree (h : Deriv prog D X α) :
    ∃ T : LabeledTree, T.IsProofTree prog D α ∧ T.NonRecursive ∧ T.Unambiguous ∧
      T.support ⊆ X := by
  have hd := deriv_iff_S.mp h
  let t := canon prog D X α
  refine ⟨PTree.toLT t, PTree.isProofTree (valid_canon hwf _ _ hd rfl) (label_canon _),
    PTree.nonRecursive ?_, PTree.unambiguous ?_, ?_⟩
  · intro p q s s' hq hs hs'
    obtain ⟨h1, h2, -⟩ := get_canon p α s hd hs
    obtain ⟨-, -, h3⟩ := get_canon q s.label s' h1 (h2 ▸ hs')
    intro he
    have := h3 hq
    rw [he] at this
    exact lt_irrefl _ this
  · intro p p' s s' hs hs' he
    obtain ⟨-, h2, -⟩ := get_canon p α s hd hs
    obtain ⟨-, h2', -⟩ := get_canon p' α s' hd hs'
    rw [h2, h2', he]
  · rw [PTree.support_toLT]
    rintro g ⟨p, s, hs, hn, rfl⟩
    obtain ⟨h1, h2, -⟩ := get_canon p α s hd hs
    by_cases hl : Leafable prog D X s.label
    · exact hl.1
    · obtain ⟨pw, hw, hc⟩ := canon_node h1 hl
      rw [← h2] at hc
      rw [hc] at hn
      exact absurd (List.length_eq_zero_iff.mp hn) (hwf _ hw.1).1

end Stages

end WM

namespace WM
open Problem

/-- A derivable fact whose predicate is not intensional is in `X`. -/
theorem Deriv.mem_of_not_idb {prog : Program} {D : Database} {X : Set Fact} {f : Fact}
    (h : Deriv prog D X f) (hf : f.pred ∉ idb prog) : f ∈ X := by
  cases h with
  | leaf h1 _ _ => exact h1
  | @rule σ _ hσ _ _ => exact absurd ⟨σ, hσ, rfl⟩ hf

/-- Applying a rule, with the conclusion given up to equality. -/
theorem Deriv.rule' {prog : Program} {D : Database} {X : Set Fact} {f : Fact} {σ : Rule}
    {h : Var → Const} (hσ : σ ∈ prog) (hf : σ.head.subst h = f) (hb : f ∈ base D prog)
    (hbody : ∀ a ∈ σ.body, Deriv prog D X (a.subst h)) : Deriv prog D X f :=
  hf ▸ Deriv.rule hσ (hf ▸ hb) hbody

end WM
