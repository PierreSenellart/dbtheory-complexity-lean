import Proof.CaseIIQ
import Proof.Inversion

/-!
# Case I: `Q` not all-hierarchical

Variables `x, y` and atoms `aX ∋ x` (not `y`), `aY ∋ y` (not `x`), `aXY ∋ x, y`. The value function
is the constant `1`, so that the aggregate query is the Boolean query `[Q(D) ≠ ∅]`. The players are
the facts of `aX` (elements) and of `aY` (sets).
-/

open Finset

namespace Problem

/-- The data of case I. -/
structure IData (Q : CQ) where
  x : ℕ
  y : ℕ
  aX : Atom
  aY : Atom
  aXY : Atom
  hxy : x ≠ y
  hQ : Q.Safe
  hsj : Q.SelfJoinFree
  haX : aX ∈ Q.body
  hxX : x ∈ aX.vars
  hyX : y ∉ aX.vars
  haY : aY ∈ Q.body
  hyY : y ∈ aY.vars
  hxY : x ∉ aY.vars
  haXY : aXY ∈ Q.body
  hxXY : x ∈ aXY.vars
  hyXY : y ∈ aXY.vars

variable {Q : CQ} (D : IData Q)

/-- The (atom, key) pair of a player: `inl u` an element, `inr v` a set. -/
def plI : ℤ ⊕ ℤ → KP
  | .inl u => (D.aX, (u, 0))
  | .inr v => (D.aY, (0, v))

/-- The instance of case I. -/
def instI' (M : Finset (ℤ × ℤ)) (Pp : Finset (ℤ ⊕ ℤ)) (i : ℤ ⊕ ℤ) : Instance where
  endo := DBof D.x D.y (Pp.image (plI D))
  exo := DBof D.x D.y (fullPart D.x D.y Q {D.aX, D.aY} M)
  fact := toFact D.x D.y (plI D i)

theorem aX_ne_aY : D.aX ≠ D.aY := fun h => D.hxY (h ▸ D.hxX)

theorem keyOf_aX (u v : ℤ) : keyOf D.x D.y D.aX u v = (u, 0) := by simp [keyOf, D.hxX, D.hyX]

theorem keyOf_aY' (u v : ℤ) : keyOf D.x D.y D.aY u v = (0, v) := by simp [keyOf, D.hyY, D.hxY]

theorem plI_injective : Function.Injective (plI D) := by
  intro a b h
  cases a <;> cases b <;> simp [plI] at h ⊢
  · exact h
  · exact aX_ne_aY D h.1
  · exact aX_ne_aY D h.1.symm
  · exact h

theorem normalOn_plI (P : Finset (ℤ ⊕ ℤ)) : NormalOn D.x D.y Q (P.image (plI D)) := by
  intro q hq
  simp only [mem_image] at hq
  obtain ⟨a, _, rfl⟩ := hq
  cases a with
  | inl u => exact ⟨D.haX, keyOf_aX D u 0⟩
  | inr v => exact ⟨D.haY, keyOf_aY' D 0 v⟩

theorem cond_iffI (M : Finset (ℤ × ℤ)) (C : Finset (ℤ ⊕ ℤ)) (u v : ℤ) :
    (∀ a ∈ Q.body, (a, keyOf D.x D.y a u v) ∈ fullPart D.x D.y Q {D.aX, D.aY} M ∪ C.image (plI D)) ↔
      (u, v) ∈ M ∧ Sum.inl u ∈ C ∧ Sum.inr v ∈ C := by
  have hXY : ∃ a ∈ Q.body, a ∉ ({D.aX, D.aY} : Finset Atom) ∧ D.x ∈ a.vars ∧ D.y ∈ a.vars := by
    refine ⟨D.aXY, D.haXY, ?_, D.hxXY, D.hyXY⟩
    rw [mem_insert, mem_singleton]
    rintro (h | h)
    · exact D.hyX (h ▸ D.hyXY)
    · exact D.hxY (h ▸ D.hxXY)
  have hT : ∀ q ∈ C.image (plI D), q.1 ∈ ({D.aX, D.aY} : Finset Atom) := by
    intro q hq
    simp only [mem_image] at hq
    obtain ⟨a, _, rfl⟩ := hq
    cases a <;> simp [plI]
  rw [cond_iff hXY hT]
  apply and_congr_right'
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, keyOf_aX, keyOf_aY',
    mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨a, ha, hae⟩ := h1 D.haX
    obtain ⟨b, hb, hbe⟩ := h2 D.haY
    refine ⟨?_, ?_⟩
    · have : a = Sum.inl u := plI_injective D (by rw [hae]; rfl)
      rw [← this]; exact ha
    · have : b = Sum.inr v := plI_injective D (by rw [hbe]; rfl)
      rw [← this]; exact hb
  · rintro ⟨h1, h2⟩
    exact ⟨fun _ => ⟨_, h1, rfl⟩, fun _ => ⟨_, h2, rfl⟩⟩

theorem valid_instI' (p : Param) (D : IData p.case.val.1) (M : Finset (ℤ × ℤ))
    (Pp : Finset (ℤ ⊕ ℤ)) (i : ℤ ⊕ ℤ) (hi : i ∈ Pp) : Valid p (instI' D M Pp i) := by
  have hPl : ∀ q ∈ Pp.image (plI D), q.1 ∈ p.case.val.1.body :=
    fun q hq => (normalOn_plI D Pp q hq).1
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    rcases mem_union.1 hg with h | h
    · exact conforms_DBof p _ _ hPl g h
    · exact conforms_DBof p _ _ (fun q hq => (fullPart_atoms _ _ _ _ _ q hq).1) g h
  · apply disjoint_DBof D.hsj D.hxy (normalOn_plI D Pp) (normalOn_fullPart _ _)
    rw [disjoint_left]
    intro q hq hq'
    simp only [mem_image] at hq
    obtain ⟨a, _, rfl⟩ := hq
    apply (fullPart_atoms _ _ _ _ _ _ hq').2
    cases a <;> simp [plI]
  · unfold instI' DBof
    exact mem_image.2 ⟨_, mem_image.2 ⟨i, hi, rfl⟩, rfl⟩

/-- The Boolean game of case I. -/
def nuI (M : Finset (ℤ × ℤ)) (C : Finset (ℤ ⊕ ℤ)) : ℚ :=
  if ∃ q ∈ M, Sum.inl q.1 ∈ C ∧ Sum.inr q.2 ∈ C then 1 else 0

theorem shapley_instI' (p : Param) (D : IData p.case.val.1) (hτ : p.tau = fun _ => 1)
    (M : Finset (ℤ × ℤ)) (Pp : Finset (ℤ ⊕ ℤ)) (i : ℤ ⊕ ℤ) (hi : i ∈ Pp) :
    shapley p (instI' D M Pp i) = shap Pp i (nuI M) := by
  rw [shapley_eq_shap]
  have hinj : Set.InjOn (toFact D.x D.y ∘ plI D) Pp := by
    intro a ha b hb h
    have := toFact_injOn D.hsj D.hxy (normalOn_plI D Pp)
      (mem_coe.2 (mem_image_of_mem _ ha)) (mem_coe.2 (mem_image_of_mem _ hb)) h
    exact plI_injective D this
  have hendo : (instI' D M Pp i).endo = Pp.image (toFact D.x D.y ∘ plI D) := by
    unfold instI' DBof; rw [image_image]
  rw [hendo, show (instI' D M Pp i).fact = (toFact D.x D.y ∘ plI D) i from rfl,
    shap_image _ _ _ hi hinj]
  congr 1
  funext C
  have hS : NormalOn D.x D.y p.case.val.1 (fullPart D.x D.y p.case.val.1 {D.aX, D.aY} M ∪
      C.image (plI D)) := (normalOn_fullPart _ _).union (normalOn_plI D C)
  have hdb : C.image (toFact D.x D.y ∘ plI D) ∪ (instI' D M Pp i).exo =
      DBof D.x D.y (fullPart D.x D.y p.case.val.1 {D.aX, D.aY} M ∪ C.image (plI D)) := by
    show _ ∪ DBof _ _ _ = _
    unfold DBof
    rw [← image_image, image_union, union_comm]
  rw [hdb]
  unfold aggQuery nuI
  rw [hτ, Multiset.map_const', eval_replicate_one p.case.prop.2.2.2, Finset.card_val]
  have hne : (p.case.val.1.answers (DBof D.x D.y (fullPart D.x D.y p.case.val.1 {D.aX, D.aY} M ∪
      C.image (plI D)))).card = 0 ↔ ¬ ∃ q ∈ M, Sum.inl q.1 ∈ C ∧ Sum.inr q.2 ∈ C := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    constructor
    · rintro h ⟨q, hq, h1, h2⟩
      apply h (p.case.val.1.headImage (asg D.x D.y q.1 q.2))
      rw [mem_answers_DBof D.hQ D.hsj D.hxy hS]
      exact ⟨q.1, q.2, (cond_iffI D M C q.1 q.2).2 ⟨hq, h1, h2⟩, rfl⟩
    · intro h t ht
      rw [mem_answers_DBof D.hQ D.hsj D.hxy hS] at ht
      obtain ⟨u, v, hc, _⟩ := ht
      exact h ⟨(u, v), ((cond_iffI D M C u v).1 hc).1, ((cond_iffI D M C u v).1 hc).2⟩
  by_cases h : ∃ q ∈ M, Sum.inl q.1 ∈ C ∧ Sum.inr q.2 ∈ C
  · rw [if_neg (fun h' => (hne.1 h') h), if_pos h]
  · rw [if_pos (hne.2 h), if_neg h]

end Problem
