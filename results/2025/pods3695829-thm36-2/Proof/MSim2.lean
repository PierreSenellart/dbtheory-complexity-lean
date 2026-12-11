import Proof.MSim1

open FirstOrder Language Structure DescriptiveComplexity Problem Spec
open Classical

set_option linter.unusedSectionVars false

namespace Mem

variable {q : Param} {A : Type} [(L q).Structure A] [Inhabited A]

def AncIdx (L : List (Frame q A)) (σ1 σ2 : Prog q) (z1 z2 : Fin (NN q) → A) : Prop :=
  ∃ (k1 k2 : ℕ) (h1 : k1 < L.length) (h2 : k2 < L.length), k1 < k2 ∧ L[k1].σ = σ1 ∧
    L[k1].y = z1 ∧ L[k2].σ = σ2 ∧ L[k2].y = z2

theorem ancIdx_snoc (L : List (Frame q A)) (G : Frame q A) (σ1 σ2 : Prog q)
    (z1 z2 : Fin (NN q) → A) : AncIdx (L ++ [G]) σ1 σ2 z1 z2 ↔ AncIdx L σ1 σ2 z1 z2 ∨
      (σ2 = G.σ ∧ z2 = G.y ∧ ∃ H ∈ L, H.σ = σ1 ∧ H.y = z1) := by
  constructor
  · rintro ⟨k1, k2, hk1, hk2, hlt, e1, e2, e3, e4⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hk1 hk2
    by_cases hk2' : k2 < L.length
    · left
      refine ⟨k1, k2, by omega, hk2', hlt, ?_, ?_, ?_, ?_⟩ <;>
        first
        | (rw [List.getElem_append_left (by omega)] at e1; exact e1)
        | (rw [List.getElem_append_left (by omega)] at e2; exact e2)
        | (rw [List.getElem_append_left hk2'] at e3; exact e3)
        | (rw [List.getElem_append_left hk2'] at e4; exact e4)
    · right
      have : k2 = L.length := by omega
      subst this
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_cons_zero] at e3 e4
      refine ⟨e3.symm, e4.symm, L[k1], List.getElem_mem (by omega), ?_, ?_⟩
      · rw [List.getElem_append_left (by omega)] at e1; exact e1
      · rw [List.getElem_append_left (by omega)] at e2; exact e2
  · rintro (⟨k1, k2, hk1, hk2, hlt, e1, e2, e3, e4⟩ | ⟨e3, e4, H, hH, e1, e2⟩)
    · refine ⟨k1, k2, by simp; omega, by simp; omega, hlt, ?_, ?_, ?_, ?_⟩
      · rw [List.getElem_append_left hk1]; exact e1
      · rw [List.getElem_append_left hk1]; exact e2
      · rw [List.getElem_append_left hk2]; exact e3
      · rw [List.getElem_append_left hk2]; exact e4
    · obtain ⟨k1, hk1, rfl⟩ := List.getElem_of_mem hH
      refine ⟨k1, L.length, by simp; omega, by simp, hk1, ?_, ?_, ?_, ?_⟩
      · rw [List.getElem_append_left hk1]; exact e1
      · rw [List.getElem_append_left hk1]; exact e2
      · simp [e3]
      · simp [e4]

theorem ancIdx_congr {L L' : List (Frame q A)}
    (h : L.map (fun G => (G.σ, G.y)) = L'.map (fun G => (G.σ, G.y))) (σ1 σ2 : Prog q)
    (z1 z2 : Fin (NN q) → A) : AncIdx L σ1 σ2 z1 z2 ↔ AncIdx L' σ1 σ2 z1 z2 := by
  have hlen : L.length = L'.length := by simpa using congrArg List.length h
  have hk : ∀ k (hk : k < L.length), L[k].σ = L'[k].σ ∧ L[k].y = L'[k].y := by
    intro k hk
    have := congrArg (fun l => l[k]?) h
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk,
      List.getElem?_eq_getElem (hlen ▸ hk), Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at this
    exact this
  constructor
  · rintro ⟨k1, k2, hk1, hk2, hlt, e1, e2, e3, e4⟩
    exact ⟨k1, k2, hlen ▸ hk1, hlen ▸ hk2, hlt, (hk k1 hk1).1 ▸ e1, (hk k1 hk1).2 ▸ e2,
      (hk k2 hk2).1 ▸ e3, (hk k2 hk2).2 ▸ e4⟩
  · rintro ⟨k1, k2, hk1, hk2, hlt, e1, e2, e3, e4⟩
    exact ⟨k1, k2, hlen ▸ hk1, hlen ▸ hk2, hlt, (hk k1 (hlen ▸ hk1)).1 ▸ e1,
      (hk k1 (hlen ▸ hk1)).2 ▸ e2, (hk k2 (hlen ▸ hk2)).1 ▸ e3, (hk k2 (hlen ▸ hk2)).2 ▸ e4⟩

theorem CntF_iff {ρ : MSt q A} {β : GFact A} (hp : β.pred ∈ edbPreds q)
    {c : Fin (arity q β.pred) → A} (hc : List.ofFn c = β.args) (x : A) :
    CntF ρ β x ↔ CntR ρ ⟨β.pred, hp⟩ c x := by
  constructor
  · rintro ⟨hp', c', hc', h⟩
    have : c' = c := List.ofFn_inj.mp (hc'.trans hc.symm)
    subst this; exact h
  · intro h; exact ⟨hp, c, hc, h⟩

end Mem
