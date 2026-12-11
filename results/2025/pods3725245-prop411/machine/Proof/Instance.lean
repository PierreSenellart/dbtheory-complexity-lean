import Proof.Construction
import Proof.PathCover

/-!
# The encoding `Ξ` of a graph with a pre-gadget, as a composite of copies of the completion
-/

namespace Proof

open Problem (PreGadget CDom IsWalk walkLabel matchHypergraph)
open Cslib.Complexity

variable {n : ℕ} (Γ : PreGadget n)

/-- A fact of the pre-gadget, as a fact of the completion. -/
def dfact (g : ℕ × Fin n × ℕ) : CDom × Fin n × CDom := (Sum.inl g.1, g.2.1, Sum.inl g.2.2)

/-- Renaming of the elements of the completion in a copy for the edge `(u, v)`. -/
def psiC (i u v : ℕ) : CDom → ℕ
  | Sum.inl x => psi Γ.tIn Γ.tOut i u v x
  | Sum.inr false => 3 * u
  | Sum.inr true => 3 * v

/-- Renaming of the facts of the completion in a copy for the edge `(u, v)`. -/
def phiC (i u v : ℕ) (f : CDom × Fin n × CDom) : ℕ × ℕ × ℕ :=
  (psiC Γ i u v f.1, f.2.1.val, psiC Γ i u v f.2.2)

/-- The facts of the pre-gadget, as a list with labels in `ℕ`. -/
noncomputable def Dl : List (ℕ × ℕ × ℕ) := Γ.D.toList.map (fun g => (g.1, g.2.1.val, g.2.2))

/-- The `i`-th good edge. -/
def edgeAt (G : Graph) (i : ℕ) : ℕ × ℕ := (goodEdges G).getD i (0, 0)

/-- The composite data of the encoding of `G`. -/
def compData (G : Graph) : CompData (CDom × Fin n × CDom) (ℕ × ℕ × ℕ) where
  B := {Γ.fIn, Γ.fOut}
  C := Γ.completion
  M := (goodEdges G).length
  φ := fun i => phiC Γ i (edgeAt G i).1 (edgeAt G i).2
  VF := vfact Γ.a.val '' {u | u ∈ G.vertices}

/-- The facts of the encoding of `G`. -/
noncomputable abbrev Xi (G : Graph) : List (ℕ × ℕ × ℕ) :=
  factList Γ.a.val Γ.tIn Γ.tOut (Dl Γ) G

theorem mem_goodEdges {G : Graph} {e : ℕ × ℕ} :
    e ∈ goodEdges G ↔ e ∈ G.edges ∧ e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ e.1 ≠ e.2 := by
  simp [goodEdges, and_assoc]

theorem edgeAt_mem {G : Graph} {i : ℕ} (hi : i < (goodEdges G).length) :
    edgeAt G i ∈ goodEdges G := by
  unfold edgeAt
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

theorem mem_completion {f : CDom × Fin n × CDom} :
    f ∈ Γ.completion ↔ (∃ g ∈ Γ.D, f = dfact g) ∨ f = Γ.fIn ∨ f = Γ.fOut := by
  simp only [PreGadget.completion, Set.mem_union, Set.mem_setOf_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff, dfact]

theorem dfact_mem {g : ℕ × Fin n × ℕ} (hg : g ∈ Γ.D) : dfact g ∈ Γ.completion :=
  (mem_completion Γ).2 (Or.inl ⟨g, hg, rfl⟩)

theorem fIn_mem : Γ.fIn ∈ Γ.completion := (mem_completion Γ).2 (Or.inr (Or.inl rfl))

theorem fOut_mem : Γ.fOut ∈ Γ.completion := (mem_completion Γ).2 (Or.inr (Or.inr rfl))

section Valid

variable {Γ} (hΓ : Γ.Valid)
include hΓ

theorem phiC_fIn (i u v : ℕ) : phiC Γ i u v Γ.fIn = vfact Γ.a.val u := by
  simp [phiC, PreGadget.fIn, psiC, psi, vfact]

theorem phiC_fOut (i u v : ℕ) : phiC Γ i u v Γ.fOut = vfact Γ.a.val v := by
  simp [phiC, PreGadget.fOut, psiC, psi, vfact, Ne.symm hΓ.1]

theorem phiC_dfact_head (i u v : ℕ) {g : ℕ × Fin n × ℕ} (hg : g ∈ Γ.D) :
    (phiC Γ i u v (dfact g)).2.2 = 3 * Nat.pair i g.2.2 + 2 := by
  have := hΓ.2 g hg
  simp [phiC, dfact, psiC, psi, this.1, this.2]

/-- The possible values of the renaming. -/
theorem psiC_cases (i u v : ℕ) (z : CDom) :
    (z = Sum.inr false ∧ psiC Γ i u v z = 3 * u) ∨ (z = Sum.inr true ∧ psiC Γ i u v z = 3 * v) ∨
    (z = Sum.inl Γ.tIn ∧ psiC Γ i u v z = 3 * u + 1) ∨
    (z = Sum.inl Γ.tOut ∧ psiC Γ i u v z = 3 * v + 1) ∨
    (∃ x, z = Sum.inl x ∧ x ≠ Γ.tIn ∧ x ≠ Γ.tOut ∧ psiC Γ i u v z = 3 * Nat.pair i x + 2) := by
  rcases z with x | (_ | _)
  · by_cases h1 : x = Γ.tIn
    · subst h1; right; right; left; simp [psiC, psi]
    · by_cases h2 : x = Γ.tOut
      · subst h2; right; right; right; left; simp [psiC, psi, h1]
      · right; right; right; right; exact ⟨x, rfl, h1, h2, by simp [psiC, psi, h1, h2]⟩
  · left; simp [psiC]
  · right; left; simp [psiC]

theorem psiC_injective {i u v : ℕ} (huv : u ≠ v) : Function.Injective (psiC Γ i u v) := by
  intro z z' h
  rcases psiC_cases hΓ i u v z with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ |
      ⟨x, rfl, hx1, hx2, h1⟩ <;>
    rcases psiC_cases hΓ i u v z' with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ |
      ⟨x', rfl, hx1', hx2', h2⟩ <;>
    first
    | rfl
    | (exfalso; omega)
    | (rw [h1, h2] at h
       have := Nat.pair_eq_pair.1 (by omega : Nat.pair i x = Nat.pair i x')
       rw [this.2])

theorem phiC_injective {i u v : ℕ} (huv : u ≠ v) : Function.Injective (phiC Γ i u v) := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [phiC, Prod.mk.injEq] at h
  rw [psiC_injective hΓ huv h.1, Fin.val_injective h.2.1, psiC_injective hΓ huv h.2.2]

variable (G : Graph)

theorem edgeAt_ne {i : ℕ} (hi : i < (goodEdges G).length) : (edgeAt G i).1 ≠ (edgeAt G i).2 :=
  (mem_goodEdges.1 (edgeAt_mem hi)).2.2.2

theorem compData_valid : (compData Γ G).Valid where
  inj i hi := phiC_injective hΓ (edgeAt_ne hΓ G hi)
  sep i hi j hj x hx hxB y hy h := by
    simp only [compData, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hxB h
    rcases (mem_completion Γ).1 hx with ⟨g, hg, rfl⟩ | rfl | rfl
    · have h1 := congrArg (fun f => f.2.2) h
      rw [phiC_dfact_head hΓ _ _ _ hg] at h1
      rcases psiC_cases hΓ j (edgeAt G j).1 (edgeAt G j).2 y.2.2 with ⟨_, h2⟩ | ⟨_, h2⟩ |
          ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨x', _, _, _, h2⟩ <;>
        simp only [phiC] at h1 <;> rw [h2] at h1
      · omega
      · omega
      · omega
      · omega
      · exact (Nat.pair_eq_pair.1 (by omega : Nat.pair i g.2.2 = Nat.pair j x')).1
    · exact absurd rfl hxB.1
    · exact absurd rfl hxB.2
  vf i hi x hx hxB h := by
    simp only [compData, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hxB h
    rcases (mem_completion Γ).1 hx with ⟨g, hg, rfl⟩ | rfl | rfl
    · obtain ⟨u, _, hu⟩ := h
      have h1 := congrArg (fun f => f.2.2) hu
      simp only [vfact] at h1
      rw [phiC_dfact_head hΓ _ _ _ hg] at h1
      omega
    · exact hxB.1 rfl
    · exact hxB.2 rfl

theorem mem_Xi {f : ℕ × ℕ × ℕ} :
    f ∈ Xi Γ G ↔ (∃ u ∈ G.vertices, f = vfact Γ.a.val u) ∨
      ∃ i < (goodEdges G).length, ∃ g ∈ Γ.D, f = (compData Γ G).φ i (dfact g) := by
  simp only [Xi, factList, List.mem_append, List.mem_map, List.mem_flatMap, Dl,
    Finset.mem_toList]
  apply or_congr
  · constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩
  · constructor
    · rintro ⟨⟨e, i⟩, hp, _, ⟨g, hg, rfl⟩, rfl⟩
      rw [List.mem_zipIdx_iff_getElem?] at hp
      simp only at hp
      have hi : i < (goodEdges G).length := by
        by_contra h
        rw [List.getElem?_eq_none (by omega)] at hp
        cases hp
      have he : edgeAt G i = e := by
        unfold edgeAt
        rw [List.getD_eq_getElem?_getD, hp, Option.getD_some]
      refine ⟨i, hi, g, hg, ?_⟩
      simp only [compData, he, phiC, dfact, psiC, cfact]
    · rintro ⟨i, hi, g, hg, rfl⟩
      refine ⟨(edgeAt G i, i), ?_, _, ⟨g, hg, rfl⟩, ?_⟩
      · rw [List.mem_zipIdx_iff_getElem?]
        simp only [edgeAt]
        rw [List.getD_eq_getElem _ _ hi, List.getElem?_eq_getElem hi]
      · simp only [compData, phiC, dfact, psiC, cfact]

end Valid

end Proof
