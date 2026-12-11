import Proof.Basic

/-!
# List-level checks for the upper bound

Finite maps are lists of pairs read by `lk` (first match, default `0`).
-/

namespace Up

open Problem

def lk (π : List (ℕ × ℕ)) (v : ℕ) : ℕ := ((π.find? (fun p => p.1 == v)).map Prod.snd).getD 0

def mapL (π : List (ℕ × ℕ)) (f : Atom) : Atom := ⟨f.rel, f.args.map (lk π)⟩

def varsL (A : List Atom) : List ℕ := A.flatMap Atom.args

def homCheck (A : List Atom) (a : List ℕ) (B : List Atom) (b : List ℕ) (π : List (ℕ × ℕ)) :
    Bool :=
  A.all (fun f => B.contains (mapL π f)) && (a.map (lk π) == b)

def nseCheck (C : List Atom) (a : List ℕ) (π : List (ℕ × ℕ)) : Bool :=
  homCheck C a C a π && (varsL C).any (fun v => (varsL C).all (fun u => lk π u != v))

def injOnCheck (π : List (ℕ × ℕ)) (V : List ℕ) : Bool :=
  V.all (fun u => V.all (fun w => lk π u != lk π w || u == w))

def validRen (π : List (ℕ × ℕ)) (C₂ : List Atom) (h₂ h₁ : List ℕ) : Bool :=
  injOnCheck π (varsL C₂ ++ h₂) && (h₂.map (lk π) == h₁)

def sdCard (A B : List Atom) : ℕ :=
  (A.filter (fun f => !B.contains f)).length + (B.filter (fun f => !A.contains f)).length

def valL (C₁ C₂ : List Atom) (π : List (ℕ × ℕ)) : ℕ := sdCard C₁ (C₂.map (mapL π))

/-- The graph of a function on a list of points. -/
def graph (h : ℕ → ℕ) (V : List ℕ) : List (ℕ × ℕ) := V.map (fun v => (v, h v))

/-! ### Lemmas -/

lemma mapL_eq (π : List (ℕ × ℕ)) (f : Atom) : mapL π f = f.map (lk π) := rfl

lemma lk_graph (h : ℕ → ℕ) {V : List ℕ} {v : ℕ} (hv : v ∈ V) : lk (graph h V) v = h v := by
  induction V with
  | nil => simp at hv
  | cons a V ih =>
    by_cases hav : a = v
    · subst hav; simp [lk, graph]
    · have hv' : v ∈ V := by simp at hv; tauto
      have := ih hv'
      have hb : (a == v) = false := by simp [hav]
      simp only [lk, graph, List.map_cons, List.find?_cons, hb] at this ⊢
      exact this

lemma mem_varsL {A : List Atom} {v : ℕ} : v ∈ varsL A ↔ ∃ f ∈ A, v ∈ f.args := by
  simp [varsL]

lemma adom_toFinset (A : List Atom) : adom A.toFinset = {v | v ∈ varsL A} := by
  ext v; simp [adom, mem_varsL]

lemma homCheck_iff {A B : List Atom} {a b : List ℕ} {π : List (ℕ × ℕ)} :
    homCheck A a B b π = true ↔ IsHom (lk π) A.toFinset a B.toFinset b := by
  simp [homCheck, IsHom, mapL_eq]

/-- The graph of a homomorphism on the variables of the source is a witness. -/
lemma homCheck_graph {A B : List Atom} {a b : List ℕ} {h : ℕ → ℕ}
    (hh : IsHom h A.toFinset a B.toFinset b) : homCheck A a B b (graph h (varsL A ++ a)) = true := by
  rw [homCheck_iff]
  refine ⟨fun f hf => ?_, ?_⟩
  · have : f.map (lk (graph h (varsL A ++ a))) = f.map h := by
      apply Atom.map_congr
      intro x hx
      apply lk_graph
      simp only [List.mem_toFinset] at hf
      exact List.mem_append_left _ (mem_varsL.2 ⟨f, hf, hx⟩)
    rw [this]; exact hh.1 f hf
  · rw [← hh.2]
    exact List.map_congr_left fun x hx => lk_graph h (List.mem_append_right _ hx)

lemma exists_homCheck_iff {A B : List Atom} {a b : List ℕ} :
    (∃ π, homCheck A a B b π = true) ↔ ∃ h, IsHom h A.toFinset a B.toFinset b :=
  ⟨fun ⟨π, hπ⟩ => ⟨_, homCheck_iff.1 hπ⟩, fun ⟨h, hh⟩ => ⟨_, homCheck_graph hh⟩⟩

lemma isCore_iff {C : List Atom} {a : List ℕ} :
    IsCore C.toFinset a ↔ ¬ ∃ π, nseCheck C a π = true := by
  constructor
  · rintro hcore ⟨π, hπ⟩
    simp only [nseCheck, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, bne_iff_ne,
      ne_eq] at hπ
    obtain ⟨hhom, v, hv, hnot⟩ := hπ
    obtain ⟨u, hu, huv⟩ := hcore _ (homCheck_iff.1 hhom) v (by rw [adom_toFinset]; exact hv)
    rw [adom_toFinset] at hu
    exact hnot u hu huv
  · intro H h hh v hv
    by_contra hns
    push Not at hns
    apply H
    refine ⟨graph h (varsL C ++ a), ?_⟩
    simp only [nseCheck, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, bne_iff_ne,
      ne_eq]
    refine ⟨homCheck_graph hh, v, by rw [adom_toFinset] at hv; exact hv, fun u hu => ?_⟩
    rw [lk_graph h (List.mem_append_left _ hu)]
    exact hns u (by rw [adom_toFinset]; exact hu)

lemma card_sdiff_toFinset {A B : List Atom} (hA : A.Nodup) :
    (A.toFinset \ B.toFinset).card = (A.filter (fun f => !B.contains f)).length := by
  rw [← List.toFinset_card_of_nodup (hA.filter _)]
  congr 1
  ext f
  simp

lemma sdCard_eq {A B : List Atom} (hA : A.Nodup) (hB : B.Nodup) :
    sdCard A B = (symmDiffAtoms A.toFinset B.toFinset).card := by
  rw [symmDiffAtoms, Finset.card_union_of_disjoint disjoint_sdiff_sdiff,
    card_sdiff_toFinset hA, card_sdiff_toFinset hB, sdCard]

lemma injOnCheck_iff {π : List (ℕ × ℕ)} {V : List ℕ} :
    injOnCheck π V = true ↔ Set.InjOn (lk π) {v | v ∈ V} := by
  simp only [injOnCheck, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  constructor
  · intro H u hu w hw e
    rcases H u hu w hw with h | h
    · exact absurd e h
    · exact h
  · intro H u hu w hw
    by_cases e : lk π u = lk π w
    · exact .inr (H hu hw e)
    · exact .inl e

/-- A valid renaming of `C₂` extends to a permutation with the same effect. -/
lemma exists_perm_of_validRen {π : List (ℕ × ℕ)} {C₂ : List Atom} {h₂ h₁ : List ℕ}
    (hv : validRen π C₂ h₂ h₁ = true) :
    ∃ ρ : Equiv.Perm ℕ, h₂.map ρ = h₁ ∧ C₂.toFinset.image (Atom.map ρ) = (C₂.map (mapL π)).toFinset := by
  classical
  simp only [validRen, Bool.and_eq_true, beq_iff_eq] at hv
  obtain ⟨hinj, hhead⟩ := hv
  rw [injOnCheck_iff] at hinj
  obtain ⟨ρ, hρ⟩ := exists_perm_extending (varsL C₂ ++ h₂).toFinset (lk π)
    (by intro u hu w hw e; exact hinj (by simpa using hu) (by simpa using hw) e)
  refine ⟨ρ, ?_, ?_⟩
  · rw [← hhead]
    exact List.map_congr_left fun x hx => hρ x (by simp [hx])
  · ext f
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨g, hg, rfl⟩
      refine ⟨g, hg, ?_⟩
      rw [mapL_eq]
      exact Atom.map_congr fun x hx => (hρ x (by simp [mem_varsL]; exact .inl ⟨g, hg, hx⟩)).symm
    · rintro ⟨g, hg, rfl⟩
      refine ⟨g, hg, ?_⟩
      rw [mapL_eq]
      exact Atom.map_congr fun x hx => hρ x (by simp [mem_varsL]; exact .inl ⟨g, hg, hx⟩)

end Up
