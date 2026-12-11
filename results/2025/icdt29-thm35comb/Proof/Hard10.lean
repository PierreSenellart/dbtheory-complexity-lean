import Proof.Hard9

/-!
# Hardness, part 10: the reduction from SUCCINCT-REACH
-/

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

attribute [local instance low] Classical.propDecidable

namespace LayR

variable {A : Type} [LT.Structure A] [LinearOrder A] [Fintype A]

/-- A condition reads only the coordinates up to `d`. -/
def CondScoped (A : Type) [LT.Structure A] [LinearOrder A] [Fintype A]
    (c : (LT.sum Language.order).Formula (Fin 4)) (d : ℕ) : Prop :=
  ∀ v v' : Fin 4 → A, (∀ i : Fin 4, i.val ≤ d → v i = v' i) → (c.Realize v ↔ c.Realize v')

theorem condScoped_top (d : ℕ) : CondScoped A ⊤ d := fun _ _ _ => by simp

theorem condScoped_le {i j : Fin 4} {d : ℕ} (hi : i.val ≤ d) (hj : j.val ≤ d) :
    CondScoped A (fLe i j) d := fun v v' h => by
  rw [realize_fLe, realize_fLe, h i hi, h j hj]

theorem condScoped_un {R : LT.Relations 1} {i : Fin 4} {d : ℕ} (hi : i.val ≤ d) :
    CondScoped A (fUn R i) d := fun v v' h => by
  rw [realize_fUn, realize_fUn, h i hi]

theorem condScoped_bin {R : LT.Relations 2} {i j : Fin 4} {d : ℕ} (hi : i.val ≤ d) (hj : j.val ≤ d) :
    CondScoped A (fBin R i j) d := fun v v' h => by
  rw [realize_fBin, realize_fBin, h i hi, h j hj]

theorem condScoped_inf {c c' : (LT.sum Language.order).Formula (Fin 4)} {d : ℕ}
    (h : CondScoped A c d) (h' : CondScoped A c' d) : CondScoped A (c ⊓ c') d := fun v v' hv => by
  rw [Formula.realize_inf, Formula.realize_inf, h v v' hv, h' v v' hv]

theorem scoped_app {x y : LayR} {d : ℕ} : Lay.Scoped A (Lay.app x y) d ↔
    Lay.Scoped A x d ∧ Lay.Scoped A y d := Iff.rfl

theorem scoped_each {c : (LT.sum Language.order).Formula (Fin 4)} {body : LayR} {d : ℕ} :
    Lay.Scoped A (Lay.each c body) d ↔ CondScoped A c d ∧ Lay.Scoped A body (d + 1) := Iff.rfl

theorem scoped_tok {κ : Kind} {b : BitS 4} {d : ℕ} : Lay.Scoped A (Lay.tok κ b : LayR) d := trivial

theorem scoped_nil {d : ℕ} : Lay.Scoped A (Lay.nil : LayR) d := trivial

theorem scoped_seqL {xs : List LayR} {d : ℕ} (h : ∀ x ∈ xs, Lay.Scoped A x d) :
    Lay.Scoped A (seqL xs) d := by
  induction xs with
  | nil => exact trivial
  | cons x xs ih =>
    exact ⟨h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

theorem scoped_chunkL {κ : Kind} {body : LayR} {d : ℕ} (h : Lay.Scoped A body d) :
    Lay.Scoped A (chunkL κ body) d := ⟨trivial, h⟩

theorem scoped_bitTok {κ : Kind} {b : Bool} {d : ℕ} : Lay.Scoped A (bitTok κ b) d := trivial

theorem scoped_constD {κ : Kind} {n d : ℕ} : Lay.Scoped A (constD κ n) d :=
  scoped_seqL fun x hx => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
    exact trivial

theorem scoped_elemD {κ : Kind} {ρ : ℕ} {k dd : Fin 4} (hk : k.val < dd.val) :
    Lay.Scoped A (elemD κ ρ k dd) dd.val :=
  scoped_seqL fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact trivial
    · exact trivial
    · exact trivial
    · exact ⟨condScoped_le le_rfl (by omega), trivial⟩

theorem scoped_headsL (ρ : ℕ) : Lay.Scoped A (headsL ρ) 0 :=
  ⟨condScoped_top 0, scoped_chunkL (scoped_elemD (dd := d1) (k := 0) (by decide))⟩

theorem scoped_clL {c : (LT.sum Language.order).Formula (Fin 4)} (hc : CondScoped A c 0) :
    Lay.Scoped A (clL c) 0 :=
  ⟨hc, scoped_chunkL ⟨scoped_elemD (dd := d1) (k := 0) (by decide),
    ⟨condScoped_top 1, scoped_chunkL (scoped_elemD (dd := d2) (k := 1) (by decide))⟩⟩⟩

theorem scoped_readL : Lay.Scoped A readL 0 :=
  ⟨condScoped_un (by decide), scoped_chunkL ⟨scoped_elemD (dd := d1) (k := 0) (by decide),
    scoped_chunkL (scoped_elemD (dd := d1) (k := 0) (by decide))⟩⟩

theorem scoped_selfL (ρ : ℕ) : Lay.Scoped A (selfL ρ) 0 :=
  ⟨condScoped_top 0, scoped_chunkL ⟨scoped_elemD (dd := d1) (k := 0) (by decide),
    scoped_chunkL (scoped_elemD (dd := d1) (k := 0) (by decide))⟩⟩

theorem scoped_reachL : Lay.Scoped A reachL 0 :=
  scoped_chunkL ⟨scoped_constD, ⟨condScoped_top 0,
    scoped_chunkL (scoped_elemD (dd := d1) (k := 0) (by decide))⟩⟩

theorem scoped_writeL : Lay.Scoped A writeL 0 :=
  ⟨condScoped_top 0, ⟨condScoped_inf (condScoped_un (by decide)) (condScoped_bin (by decide) (by decide)),
    scoped_chunkL ⟨scoped_elemD (dd := d2) (k := 1) (by decide),
      scoped_chunkL (scoped_elemD (dd := d2) (k := 0) (by decide))⟩⟩⟩

theorem scoped_litL {sym : LayR} (h : Lay.Scoped A sym 2) : Lay.Scoped A (litL sym) 2 :=
  scoped_chunkL (scoped_seqL fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact scoped_elemD (dd := d2) (k := 0) (by decide)
    · exact ⟨condScoped_top 2, scoped_chunkL (scoped_elemD (dd := d3) (k := 2) (by decide))⟩
    · exact scoped_chunkL ⟨scoped_elemD (dd := d2) (k := 1) (by decide), h⟩
    · exact ⟨condScoped_top 2, scoped_chunkL ⟨scoped_elemD (dd := d3) (k := 2) (by decide),
        scoped_chunkL (scoped_elemD (dd := d3) (k := 2) (by decide))⟩⟩)

theorem scoped_layR : Lay.Scoped A layR 0 := by
  apply scoped_seqL
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact scoped_chunkL scoped_constD
  · exact scoped_chunkL scoped_constD
  · exact scoped_chunkL ⟨scoped_constD, scoped_chunkL scoped_nil⟩
  · exact scoped_chunkL ⟨scoped_constD, scoped_chunkL ⟨condScoped_top 0, scoped_tok⟩⟩
  · exact ⟨condScoped_top 0, scoped_chunkL ⟨scoped_elemD (dd := d1) (by decide),
      scoped_chunkL ⟨condScoped_top 1, scoped_tok⟩⟩⟩
  · exact scoped_chunkL (scoped_seqL fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact scoped_constD
      · exact scoped_headsL 1
      · exact scoped_clL (condScoped_un (by decide))
      · exact scoped_readL
      · exact scoped_selfL 1)
  · exact scoped_chunkL (scoped_seqL fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact scoped_constD
      · exact scoped_headsL 2
      · exact scoped_reachL
      · exact scoped_clL (condScoped_un (by decide))
      · exact scoped_readL
      · exact scoped_writeL
      · exact scoped_selfL 2)
  · exact scoped_chunkL (scoped_seqL fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact scoped_constD
      · exact scoped_reachL
      · exact scoped_clL (condScoped_un (by decide))
      · exact scoped_readL)
  · exact ⟨condScoped_top 0, ⟨condScoped_bin (by decide) (by decide),
      scoped_litL (scoped_chunkL scoped_constD)⟩⟩
  · exact ⟨condScoped_top 0, ⟨condScoped_bin (by decide) (by decide), scoped_litL scoped_nil⟩⟩
  · exact scoped_chunkL scoped_constD

end LayR

end FCD
