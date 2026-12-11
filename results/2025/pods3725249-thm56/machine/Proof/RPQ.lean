import Proof.WalkFacts

/-!
# Minimal supports of a regular path query are simple walks

If every simple walk from `c` to `d` in `D` has its label in `L`, then the minimal supports of
`L(c, d)` in `D` are exactly the sets of facts of these simple walks, so their number is the number
of simple walks (`msCount_eq`).
-/

namespace Proof

open Problem

variable (P : Param)

lemma ne_nil_of_label {fs : List Fact} (hw : IsWalk P.c fs P.d) (hl : P.LabelIn fs) :
    fs ≠ [] := by
  rintro rfl
  obtain ⟨word, hword, hL⟩ := hl
  simp only [List.map_nil, List.map_eq_nil_iff] at hword
  subst hword
  exact P.not_eps_and_eq ⟨hL, hw⟩

lemma satisfies_iff_sw {D S : Finset Fact} (hSD : S ⊆ D)
    (hlab : ∀ fs, SWin D P.c P.d fs → P.LabelIn fs) :
    P.Satisfies S ↔ ∃ fs, SWin S P.c P.d fs := by
  constructor
  · rintro ⟨fs, hS, hw, hl⟩
    obtain ⟨gs, hgs, hsub⟩ := exists_sw_of_walk fs.length fs le_rfl hw (ne_nil_of_label P hw hl)
    exact ⟨gs, hgs, fun g hg => hS g (hsub g hg)⟩
  · rintro ⟨fs, hfs, hS⟩
    exact ⟨fs, hS, hfs.1, hlab fs ⟨hfs, fun f hf => hSD (hS f hf)⟩⟩

theorem isMinimalSupport_iff {D S : Finset Fact}
    (hlab : ∀ fs, SWin D P.c P.d fs → P.LabelIn fs) :
    P.IsMinimalSupport D S ↔ ∃ fs ∈ swFin D P.c P.d, fs.toFinset = S := by
  constructor
  · rintro ⟨hSD, hsat, hmin⟩
    obtain ⟨gs, hgs, hS⟩ := (satisfies_iff_sw P hSD hlab).1 hsat
    have hT : gs.toFinset ⊆ S := fun f hf => hS f (List.mem_toFinset.1 hf)
    refine ⟨gs, mem_swFin.2 ⟨hgs, fun f hf => hSD (hS f hf)⟩, ?_⟩
    by_contra hne
    exact hmin _ (Finset.ssubset_iff_subset_ne.2 ⟨hT, hne⟩)
      ((satisfies_iff_sw P (hT.trans hSD) hlab).2 ⟨gs, hgs, fun f hf => List.mem_toFinset.2 hf⟩)
  · rintro ⟨fs, hfs, rfl⟩
    rw [mem_swFin] at hfs
    have hSD : fs.toFinset ⊆ D := fun f hf => hfs.2 f (List.mem_toFinset.1 hf)
    refine ⟨hSD, (satisfies_iff_sw P hSD hlab).2 ⟨fs, hfs.1, fun f hf => List.mem_toFinset.2 hf⟩,
      fun S' hS' hsat => ?_⟩
    obtain ⟨gs, hgs, hS⟩ := (satisfies_iff_sw P (hS'.1.trans hSD) hlab).1 hsat
    have := sw_eq_of_subset hfs.1 hgs fun g hg => List.mem_toFinset.1 (hS'.1 (hS g hg))
    subst this
    exact hS'.2 fun f hf => hS f (List.mem_toFinset.1 hf)

theorem msCount_eq (D : Finset Fact) (hk : ∀ f ∈ D, f.rel < P.k)
    (hlab : ∀ fs, SWin D P.c P.d fs → P.LabelIn fs) :
    msCount P D = (swFin D P.c P.d).card := by
  classical
  unfold msCount
  rw [if_pos hk]
  have hset : D.powerset.filter (P.IsMinimalSupport D) = (swFin D P.c P.d).image List.toFinset := by
    ext S
    rw [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset]
    constructor
    · rintro ⟨-, h⟩; exact (isMinimalSupport_iff P hlab).1 h
    · intro h
      have h' := (isMinimalSupport_iff P hlab).2 h
      exact ⟨h'.1, h'⟩
  rw [hset, Finset.card_image_of_injOn]
  intro fs hfs gs hgs h
  have hfs' := mem_swFin.1 hfs
  have hgs' := mem_swFin.1 hgs
  exact (sw_eq_of_subset hfs'.1 hgs'.1 fun g hg => by
    have : g ∈ gs.toFinset := List.mem_toFinset.2 hg
    rw [← (h : fs.toFinset = gs.toFinset)] at this
    exact List.mem_toFinset.1 this).symm

end Proof
