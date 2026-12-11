import Problem

/-!
# General facts about cores, renamings and the edit distance

* A core example has only itself as a core (`Proof.core_eq`), so under the promise the edit
  distance is a minimum over renamings only (`Proof.editDist_le_iff`).
* An injective map on a finite set of variables extends to a permutation of `ℕ`
  (`Proof.exists_perm_extend`).
* Cardinalities of symmetric differences (`Proof.card_symmDiffFacts`).
-/

namespace Proof

open Problem

/-! ### Active domains and renamings -/

/-- The active domain of a finite instance, as a finset. -/
def adomF (I : Finset Atom) : Finset ℕ := I.biUnion fun α => α.args.toFinset

theorem mem_adomF {I : Finset Atom} {v : ℕ} : v ∈ adomF I ↔ v ∈ adom I := by
  simp [adomF, adom]

@[simp] theorem rename_rel (f : ℕ → ℕ) (a : Atom) : (a.rename f).rel = a.rel := rfl
@[simp] theorem rename_args (f : ℕ → ℕ) (a : Atom) : (a.rename f).args = a.args.map f := rfl

theorem hom_mapsTo {h : ℕ → ℕ} {I J : Finset Atom} {a b : List ℕ} (hh : IsHom h I a J b)
    {v : ℕ} (hv : v ∈ adom I) : h v ∈ adom J := by
  obtain ⟨α, hα, hvα⟩ := hv
  exact ⟨_, hh.1 α hα, by simpa using ⟨v, hvα, rfl⟩⟩

/-- Lists over a set on which `f` is injective are determined by their images. -/
theorem map_injOn {f : ℕ → ℕ} {D : Set ℕ} (hf : Set.InjOn f D) :
    ∀ {l1 l2 : List ℕ}, (∀ x ∈ l1, x ∈ D) → (∀ x ∈ l2, x ∈ D) → l1.map f = l2.map f → l1 = l2
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: l1, b :: l2, h1, h2, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hf (h1 a (by simp)) (h2 b (by simp)) h.1,
      map_injOn hf (fun x hx => h1 x (by simp [hx])) (fun x hx => h2 x (by simp [hx])) h.2]

theorem rename_injOn {f : ℕ → ℕ} {I : Finset Atom} (hf : Set.InjOn f (adom I)) :
    Set.InjOn (Atom.rename f) (I : Set Atom) := by
  intro α hα β hβ h
  obtain ⟨r, l⟩ := α
  obtain ⟨r', l'⟩ := β
  simp only [Atom.rename, Atom.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have := map_injOn hf (fun x hx => ⟨_, hα, hx⟩) (fun x hx => ⟨_, hβ, hx⟩) h
  simp only at this
  rw [this]

theorem rename_congr {f g : ℕ → ℕ} {α : Atom} (h : ∀ v ∈ α.args, f v = g v) :
    α.rename f = α.rename g := by
  obtain ⟨r, l⟩ := α
  simp only [Atom.rename, Atom.mk.injEq, true_and]
  exact List.map_congr_left h

/-! ### Cores -/

/-- A core example is its only core. -/
theorem core_eq {C I : Finset Atom} {a : List ℕ} (hI : IsCoreExample I a)
    (hC : IsCoreOf C I a) : C = I := by
  obtain ⟨hsub, -, h, hh⟩ := hC
  have hh' : IsHom h I a I a := ⟨fun α hα => hsub (hh.1 α hα), hh.2⟩
  have hsurj := hI h hh'
  have hinj : Set.InjOn h (adomF I : Set ℕ) := by
    refine Finset.injOn_of_surjOn_of_card_le h (fun v hv => ?_) (fun v hv => ?_) le_rfl
    · exact mem_adomF.2 (hom_mapsTo hh' (mem_adomF.1 hv))
    · obtain ⟨u, hu, rfl⟩ := hsurj v (mem_adomF.1 hv)
      exact ⟨u, mem_adomF.2 hu, rfl⟩
  have hinj' : Set.InjOn h (adom I) := fun u hu v hv => hinj (mem_adomF.2 hu) (mem_adomF.2 hv)
  have himg : I.image (Atom.rename h) ⊆ C := by
    intro β hβ
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 hβ
    exact hh.1 α hα
  have hcard := Finset.card_image_of_injOn (rename_injOn hinj')
  exact Finset.eq_of_subset_of_card_le hsub (hcard ▸ Finset.card_le_card himg)

theorem isCoreOf_self {I : Finset Atom} {a : List ℕ} (hI : IsCoreExample I a) :
    IsCoreOf I I a :=
  ⟨subset_rfl, hI, id, fun α hα => by simpa [Atom.rename] using hα, by simp⟩

/-- A homomorphism from `I` to itself that is injective on the active domain is surjective. -/
theorem isCoreExample_of_injOn {I : Finset Atom} {a : List ℕ}
    (h : ∀ g : ℕ → ℕ, IsHom g I a I a → Set.InjOn g (adom I)) : IsCoreExample I a := by
  intro g hg v hv
  have hsurj := Finset.surjOn_of_injOn_of_card_le g (s := adomF I) (t := adomF I)
    (fun u hu => mem_adomF.2 (hom_mapsTo hg (mem_adomF.1 hu)))
    (fun u hu w hw e => h g hg (mem_adomF.1 hu) (mem_adomF.1 hw) e) le_rfl
    (mem_adomF.2 hv)
  obtain ⟨u, hu, e⟩ := hsurj
  exact ⟨u, mem_adomF.1 hu, e⟩

/-! ### Extending injections to permutations -/

theorem exists_perm_extend (D : Finset ℕ) (f : ℕ → ℕ) (hf : Set.InjOn f (D : Set ℕ)) :
    ∃ ρ : Equiv.Perm ℕ, ∀ u ∈ D, ρ u = f u := by
  let g : (D : Set ℕ) ↪ ℕ := ⟨fun x => f x, fun x y hxy => Subtype.ext (hf x.2 y.2 hxy)⟩
  obtain ⟨ρ, hρ⟩ := Cardinal.extend_function_of_lt g
    (by rw [Cardinal.mk_nat]; exact Cardinal.lt_aleph0_of_finite _) ⟨Equiv.refl ℕ⟩
  exact ⟨ρ, fun u hu => hρ ⟨u, hu⟩⟩

/-- Repetition-free answer tuples of the same length are related by a permutation. -/
theorem exists_perm_head {x y : List ℕ} (hx : x.Nodup) (hy : y.Nodup)
    (hlen : x.length = y.length) : ∃ ρ : Equiv.Perm ℕ, y.map ρ = x := by
  let f : ℕ → ℕ := fun u => x.getD (y.idxOf u) 0
  have hf : Set.InjOn f (y.toFinset : Set ℕ) := by
    intro u hu v hv e
    simp only [List.coe_toFinset, Set.mem_ofPred_eq] at hu hv
    have hu' : y.idxOf u < x.length := hlen ▸ List.idxOf_lt_length_iff.2 hu
    have hv' : y.idxOf v < x.length := hlen ▸ List.idxOf_lt_length_iff.2 hv
    simp only [f, List.getD_eq_getElem _ _ hu', List.getD_eq_getElem _ _ hv'] at e
    exact (List.idxOf_inj hu).1 ((hx.getElem_inj_iff).1 e)
  obtain ⟨ρ, hρ⟩ := exists_perm_extend _ f hf
  refine ⟨ρ, List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_⟩
  simp only [List.getElem_map]
  rw [hρ _ (List.mem_toFinset.2 (List.getElem_mem _))]
  simp only [f, List.Nodup.idxOf_getElem hy i (by simpa [hlen] using h2),
    List.getD_eq_getElem _ _ h2]

/-! ### Symmetric differences -/

theorem card_symmDiffFacts (I J : Finset Atom) :
    (symmDiffFacts I J).card = (I \ J).card + (J \ I).card :=
  Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun _ h1 h2 =>
    (Finset.mem_sdiff.1 h2).2 (Finset.mem_sdiff.1 h1).1)

theorem card_symmDiffFacts_add (I J : Finset Atom) :
    (symmDiffFacts I J).card + 2 * (I ∩ J).card = I.card + J.card := by
  rw [card_symmDiffFacts]
  have h1 := Finset.card_sdiff_add_card_inter I J
  have h2 := Finset.card_sdiff_add_card_inter J I
  rw [Finset.inter_comm] at h2
  omega

/-- `|A ⊕ B| ≤ |B| - |A|` holds exactly when `A ⊆ B`. -/
theorem card_symmDiffFacts_le_iff (A B : Finset Atom) :
    (symmDiffFacts A B).card ≤ B.card - A.card ↔ A ⊆ B := by
  have h := card_symmDiffFacts_add A B
  have hAB : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
  have hBA : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
  constructor
  · intro hle
    have : (A ∩ B).card = A.card := by omega
    have := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := A) (s₂ := B))
      (by omega)
    exact this ▸ Finset.inter_subset_right
  · intro hsub
    rw [Finset.inter_eq_left.2 hsub] at h
    omega

/-! ### The edit distance under the promise -/

/-- The quantity minimised in Definition 5.4 when both queries are cores. -/
noncomputable def dist (q1 q2 : CQ) (ρ : ℕ → ℕ) : ℕ :=
  (symmDiffFacts q1.canonicalInstance (q2.canonicalInstance.image (Atom.rename ρ))).card

theorem editDist_le_iff {q1 q2 : CQ} (h1 : q1.IsCore) (h2 : q2.IsCore)
    (hne : ∃ ρ : Equiv.Perm ℕ, q2.head.map ρ = q1.head) (n : ℕ) :
    editDist q1 q2 ≤ n ↔ ∃ ρ : Equiv.Perm ℕ, q2.head.map ρ = q1.head ∧ dist q1 q2 ρ ≤ n := by
  have hcand : ∀ d, d ∈ editDistCandidates q1 q2 ↔
      ∃ ρ : Equiv.Perm ℕ, q2.head.map ρ = q1.head ∧ d = dist q1 q2 ρ := by
    intro d
    constructor
    · rintro ⟨C1, C2, hC1, hC2, ρ, hρ, rfl⟩
      rw [core_eq h1 hC1, core_eq h2 hC2]
      exact ⟨ρ, hρ, rfl⟩
    · rintro ⟨ρ, hρ, rfl⟩
      exact ⟨_, _, isCoreOf_self h1, isCoreOf_self h2, ρ, hρ, rfl⟩
  constructor
  · intro hle
    obtain ⟨ρ, hρ⟩ := hne
    have hmem := Nat.sInf_mem ⟨_, (hcand _).2 ⟨ρ, hρ, rfl⟩⟩
    obtain ⟨σ, hσ, e⟩ := (hcand _).1 hmem
    exact ⟨σ, hσ, e ▸ hle⟩
  · rintro ⟨ρ, hρ, hle⟩
    exact (Nat.sInf_le ((hcand _).2 ⟨ρ, hρ, rfl⟩)).trans hle

theorem wellFormed_exists_perm {i : Instance} (h : WellFormed i) :
    ∃ ρ : Equiv.Perm ℕ, i.q2.head.map ρ = i.q1.head :=
  exists_perm_head h.2.1 h.2.2.1 h.1

/-- Under the promise, the yes-instances are the well-formed instances with a renaming of cost
at most `n`. -/
theorem isYes_iff {i : Instance} (hp : Promise i) :
    IsYes i ↔ WellFormed i ∧
      ∃ ρ : Equiv.Perm ℕ, i.q2.head.map ρ = i.q1.head ∧ dist i.q1 i.q2 ρ ≤ i.n := by
  constructor
  · rintro ⟨hw, hle⟩
    exact ⟨hw, (editDist_le_iff hp.1 hp.2 (wellFormed_exists_perm hw) _).1 hle⟩
  · rintro ⟨hw, h⟩
    exact ⟨hw, (editDist_le_iff hp.1 hp.2 (wellFormed_exists_perm hw) _).2 h⟩

end Proof
