import Proof.Char
import Proof.Hard.Facts

/-!
# Atoms presented by relations

On a structure satisfying `WFCore`, an atom can be presented by a relation symbol element `s`
and a relation `R m v` ("the argument at the position `m` is `v`"). We relate such presentations
to the list-based atoms of `AbsYes`.
-/

namespace EDF.Mem
open Problem Spec FirstOrder Language

variable {A : Type} [L.Structure A]

/-- The atom `f` is presented by the symbol element `s` and the argument relation `R`. -/
def Presents {V : Type} (s : A) (R : A → V → Prop) (f : GAtom V) : Prop :=
  f.1 = rk s ∧ ∀ i v, f.2[i]? = some v ↔ ∃ m, rk m = i ∧ R m v

theorem presents_unique {V : Type} {s : A} {R : A → V → Prop} {f f' : GAtom V}
    (h : Presents s R f) (h' : Presents s R f') : f = f' := by
  refine Prod.ext (h.1.trans h'.1.symm) (List.ext_getElem? fun i => ?_)
  cases hf : f.2[i]? with
  | some v => exact ((h'.2 i v).2 ((h.2 i v).1 hf)).symm
  | none =>
    cases hf' : f'.2[i]? with
    | none => rfl
    | some v => rw [(h.2 i v).2 ((h'.2 i v).1 hf')] at hf; cases hf

theorem repFactB_iff_presents {a s : A} (hsym : EFSym a s) (hfun : ∀ s', EFSym a s' → s' = s)
    {f : GAtom A} : RepFactB a f ↔ Presents s (fun m w => EFArg a m w) f := by
  constructor
  · rintro ⟨⟨n, hn, hs⟩, -, h3, h4⟩
    refine ⟨by rw [← hn, hfun n hs], fun i v => ⟨fun hi => h3 i v hi, ?_⟩⟩
    rintro ⟨m, rfl, hm⟩; exact h4 m v hm
  · rintro ⟨h1, h2⟩
    exact ⟨⟨s, h1.symm, hsym⟩, fun n hn => by rw [hfun n hn, h1],
      fun i w hi => (h2 i w).1 hi, fun n w hw => (h2 _ w).2 ⟨n, rfl, hw⟩⟩

variable [Finite A] (hwf : WFCore A)
include hwf

/-- Renaming a presented atom. -/
theorem gmap_eq_iff {V W : Type} {s s' : A} {R : A → V → Prop} {R' : A → W → Prop}
    {f : GAtom V} {f' : GAtom W} (hf : Presents s R f) (hf' : Presents s' R' f')
    (hR : ∀ m v, R m v → EFNum m) (hR' : ∀ m v, R' m v → EFNum m)
    (hRf : ∀ m v v', R m v → R m v' → v = v') (hs : EFNum s) (hs' : EFNum s') (h : V → W) :
    gmap h f = f' ↔ s = s' ∧ (∀ m v, R m v → R' m (h v)) ∧ (∀ m w, R' m w → ∃ v, R m v) := by
  constructor
  · intro he
    refine ⟨Hard.rk_inj hwf hs hs' (by rw [← hf.1, ← hf'.1, ← he]; rfl), fun m v hmv => ?_,
      fun m w hmw => ?_⟩
    · have h1 := (hf.2 _ v).2 ⟨m, rfl, hmv⟩
      have h2 : f'.2[rk m]? = some (h v) := by rw [← he]; simp [gmap, h1]
      obtain ⟨m', hm', hR'm⟩ := (hf'.2 _ _).1 h2
      rw [Hard.rk_inj hwf (hR' _ _ hR'm) (hR _ _ hmv) hm'] at hR'm
      exact hR'm
    · have h2 := (hf'.2 _ w).2 ⟨m, rfl, hmw⟩
      rw [← he] at h2
      simp only [gmap_snd, List.getElem?_map, Option.map_eq_some_iff] at h2
      obtain ⟨v, hv, -⟩ := h2
      obtain ⟨m', hm', hRm⟩ := (hf.2 _ v).1 hv
      rw [Hard.rk_inj hwf (hR _ _ hRm) (hR' _ _ hmw) hm'] at hRm
      exact ⟨v, hRm⟩
  · rintro ⟨rfl, h1, h2⟩
    refine Prod.ext (by simp [gmap, hf.1, hf'.1]) (List.ext_getElem? fun i => ?_)
    simp only [gmap_snd, List.getElem?_map]
    cases hi : f.2[i]? with
    | some v =>
      obtain ⟨m, rfl, hm⟩ := (hf.2 _ v).1 hi
      exact ((hf'.2 _ _).2 ⟨m, rfl, h1 m v hm⟩).symm
    | none =>
      cases hi' : f'.2[i]? with
      | none => rfl
      | some w =>
        obtain ⟨m, rfl, hm⟩ := (hf'.2 _ w).1 hi'
        obtain ⟨v, hv⟩ := h2 m w hm
        rw [(hf.2 _ v).2 ⟨m, rfl, hv⟩] at hi; cases hi

/-- **Listing**: a functional argument relation with the positions of a fact presents an
atom. -/
theorem exists_presents {V : Type} {s a₀ : A} {f₀ : GAtom A} (h₀ : RepFactB a₀ f₀)
    {R : A → V → Prop} (hRf : ∀ m v v', R m v → R m v' → v = v')
    (hdom : ∀ m, (∃ v, R m v) ↔ (∃ w, EFArg a₀ m w)) : ∃ f, Presents s R f := by
  classical
  have hpos : ∀ i : Fin f₀.2.length, ∃ m, rk m = i ∧ ∃ v, R m v := by
    intro i
    obtain ⟨m, hm, ha⟩ := h₀.2.2.1 i _ (List.getElem?_eq_getElem i.2)
    exact ⟨m, hm, (hdom m).2 ⟨_, ha⟩⟩
  let mOf : Fin f₀.2.length → A := fun i => Classical.choose (hpos i)
  have hmOf : ∀ i, rk (mOf i) = i ∧ ∃ v, R (mOf i) v := fun i => Classical.choose_spec (hpos i)
  let vOf : Fin f₀.2.length → V := fun i => Classical.choose (hmOf i).2
  have hvOf : ∀ i, R (mOf i) (vOf i) := fun i => Classical.choose_spec (hmOf i).2
  have hnum : ∀ m, (∃ v, R m v) → EFNum m := by
    intro m hm
    obtain ⟨w, hw⟩ := (hdom m).1 hm
    exact hwf.2.2.2.2.2.2.2.2.1 a₀ m w hw
  refine ⟨(rk s, List.ofFn vOf), rfl, fun i v => ⟨fun hi => ?_, ?_⟩⟩
  · rw [List.getElem?_ofFn] at hi
    simp only [Option.dite_none_right_eq_some, Option.some.injEq] at hi
    obtain ⟨hlt, rfl⟩ := hi
    exact ⟨mOf ⟨i, hlt⟩, (hmOf _).1, hvOf _⟩
  · rintro ⟨m, rfl, hm⟩
    obtain ⟨w, hw⟩ := (hdom m).1 ⟨v, hm⟩
    have hlt : rk m < f₀.2.length := by
      have := h₀.2.2.2 m w hw
      exact (List.getElem?_eq_some_iff.1 this).1
    have hmm : mOf ⟨rk m, hlt⟩ = m :=
      Hard.rk_inj hwf (hnum _ (hmOf _).2) (hnum _ ⟨v, hm⟩) (hmOf _).1
    rw [List.getElem?_ofFn]
    simp only [Option.dite_none_right_eq_some, Option.some.injEq]
    refine ⟨hlt, hRf _ _ _ ?_ hm⟩
    have := hvOf ⟨rk m, hlt⟩
    rw [hmm] at this; exact this

end EDF.Mem
