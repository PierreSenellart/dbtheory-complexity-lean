import Mathlib

/-!
# Building derivation forests from multisets of hyperedges

Generic combinatorics behind Lemma 5.1/5.2 of the paper (the Euler-hyperpath
characterization): a multiset `M` of hyperedges (source `src e`, list of targets `tg e`)
together with a multiset `ρ` of roots is the multiset of hyperedges of a forest with roots `ρ`
as soon as

* (conservation) `M.map src = ρ + M.bind tg`, and
* (reachability) the source of every hyperedge of `M` is reachable from `ρ` through `M`.
-/

set_option linter.unusedSectionVars false

namespace Proof

open Multiset

section Reach

variable {V E : Type} (src : E → V) (tg : E → List V)

/-- Reachability from a multiset of roots `ρ` through the hyperedges of `M`. -/
inductive Reach (ρ : Multiset V) (M : Multiset E) : V → Prop
  | base {v : V} : v ∈ ρ → Reach ρ M v
  | step {e : E} {v : V} : Reach ρ M (src e) → e ∈ M → v ∈ tg e → Reach ρ M v

variable {src tg}

theorem Reach.mono_roots {ρ ρ' : Multiset V} {M : Multiset E} {x : V}
    (h : Reach src tg ρ M x) (hρ : ∀ y ∈ ρ, y ∈ ρ') : Reach src tg ρ' M x := by
  induction h with
  | base hv => exact .base (hρ _ hv)
  | step _ he hv ih => exact .step ih he hv

theorem Reach.trans {ρ ρ' : Multiset V} {M : Multiset E} {x : V}
    (h : Reach src tg ρ M x) (hρ : ∀ y ∈ ρ, Reach src tg ρ' M y) : Reach src tg ρ' M x := by
  induction h with
  | base hv => exact hρ _ hv
  | step _ he hv ih => exact .step ih he hv

theorem Reach.roots_ne_zero {ρ : Multiset V} {M : Multiset E} {x : V}
    (h : Reach src tg ρ M x) : ρ ≠ 0 := by
  induction h with
  | base hv => intro h; simp [h] at hv
  | step _ _ _ ih => exact ih

variable [DecidableEq V] [DecidableEq E]

/-- Removing one occurrence of `e` from `M` keeps reachability, if the targets of `e` are
added to the roots. -/
theorem Reach.erase_edge {ρ : Multiset V} {M : Multiset E} {x : V} (e : E)
    (h : Reach src tg ρ M x) : Reach src tg (ρ + (tg e : Multiset V)) (M.erase e) x := by
  induction h with
  | base hv => exact .base (mem_add.mpr (Or.inl hv))
  | @step f v _ hf hv ih =>
    by_cases hfe : f ∈ M.erase e
    · exact .step ih hfe hv
    · have : f = e := by
        by_contra hne
        exact hfe ((mem_erase_of_ne hne).mpr hf)
      subst this
      exact .base (mem_add.mpr (Or.inr (by simpa using hv)))

/-- A node reachable from `ρ` is reachable from `ρ` minus one occurrence of `v`, or from `v`. -/
theorem Reach.split_root {ρ : Multiset V} {M : Multiset E} {x : V} (v : V)
    (h : Reach src tg ρ M x) :
    Reach src tg (ρ.erase v) M x ∨ Reach src tg {v} M x := by
  induction h with
  | @base y hy =>
    by_cases hyv : y = v
    · exact Or.inr (.base (by simp [hyv]))
    · exact Or.inl (.base ((mem_erase_of_ne hyv).mpr hy))
  | step _ hf hv ih =>
    rcases ih with ih | ih
    · exact Or.inl (.step ih hf hv)
    · exact Or.inr (.step ih hf hv)

/-- Reachability from a single node `v`: either the node itself, or through a first
hyperedge out of `v`. -/
theorem Reach.from_single {M : Multiset E} {x v : V} (h : Reach src tg {v} M x) :
    x = v ∨ ∃ e ∈ M, src e = v ∧ Reach src tg (tg e : Multiset V) (M.erase e) x := by
  induction h with
  | base hv => exact Or.inl (by simpa using hv)
  | @step f y _ hf hy ih =>
    rcases ih with ih | ⟨e, he, hsrc, hr⟩
    · exact Or.inr ⟨f, hf, ih, .base (by simpa using hy)⟩
    · by_cases hfe : f ∈ M.erase e
      · exact Or.inr ⟨e, he, hsrc, .step hr hfe hy⟩
      · have : f = e := by
          by_contra hne
          exact hfe ((mem_erase_of_ne hne).mpr hf)
        subst this
        exact Or.inr ⟨f, hf, hsrc, .base (by simpa using hy)⟩

/-- If `v` is the source of no hyperedge of `M`, a node reachable from `v` and `S` is `v` or
reachable from `S`. -/
theorem Reach.drop_unused {S : Multiset V} {M : Multiset E} {x v : V}
    (h : Reach src tg (v ::ₘ S) M x) (hv : ∀ f ∈ M, src f ≠ v) :
    x = v ∨ Reach src tg S M x := by
  induction h with
  | base hy =>
    rcases mem_cons.mp hy with hy | hy
    · exact Or.inl hy
    · exact Or.inr (.base hy)
  | step _ hf hy ih =>
    rcases ih with ih | ih
    · exact absurd ih (hv _ hf)
    · exact Or.inr (.step ih hf hy)

end Reach

section Split

variable {V T : Type} [DecidableEq T]

/-- Extracting from a list of trees some trees with prescribed roots, in order. -/
theorem exists_split (root : T → V) :
    ∀ (l : List V) (Fs : List T), (l : Multiset V) ≤ (Fs.map root : Multiset V) →
      ∃ subs rest : List T, subs.map root = l ∧ Fs.Perm (subs ++ rest)
  | [], Fs, _ => ⟨[], Fs, rfl, List.Perm.refl _⟩
  | a :: l, Fs, h => by
    have ha : a ∈ Fs.map root := by
      have : a ∈ ((a :: l : List V) : Multiset V) := by simp
      exact Multiset.mem_coe.mp (Multiset.mem_of_le h this)
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    have hperm : Fs.Perm (t :: Fs.erase t) := List.perm_cons_erase ht
    have h' : (l : Multiset V) ≤ ((Fs.erase t).map root : Multiset V) := by
      have h1 : ((Fs.map root : List V) : Multiset V) =
          root t ::ₘ (((Fs.erase t).map root : List V) : Multiset V) := by
        rw [Multiset.coe_eq_coe.mpr (hperm.map root)]
        simp
      rw [h1] at h
      have h2 : ((root t :: l : List V) : Multiset V) = root t ::ₘ (l : Multiset V) := rfl
      rw [h2] at h
      exact (Multiset.cons_le_cons_iff _).mp h
    obtain ⟨subs, rest, hs, hp⟩ := exists_split root l (Fs.erase t) h'
    exact ⟨t :: subs, rest, by simp [hs], hperm.trans (by simpa using hp.cons t)⟩

end Split

section Forest

variable {V E F T : Type} [DecidableEq V] [DecidableEq E] [DecidableEq T]
variable (src : E → V) (tg : E → List V) (lv : E → Multiset F)
variable (root : T → V) (leaves : T → Multiset F) (good : T → Prop) (Ok : E → Prop)
variable (mk : E → List T → T)

/-- The choice of the hyperedge to expand at a root `v`: one whose removal keeps the
reachability of every source. -/
private theorem choose_edge {M : Multiset E} {ρ : Multiset V} {v : V}
    (hcons : M.map src = ρ + M.bind (fun e => (tg e : Multiset V)))
    (hreach : ∀ e ∈ M, Reach src tg ρ M (src e)) (hv : v ∈ ρ) :
    ∃ e ∈ M, src e = v ∧
      ∀ f ∈ M.erase e, Reach src tg (ρ.erase v + (tg e : Multiset V)) (M.erase e) (src f) := by
  -- an edge out of `v` exists
  have hvM : v ∈ M.map src := by rw [hcons]; exact mem_add.mpr (Or.inl hv)
  obtain ⟨e₁, he₁, hsrc₁⟩ := Multiset.mem_map.mp hvM
  -- it suffices to find `e` out of `v` such that `v` stays fine
  suffices H : ∃ e ∈ M, src e = v ∧
      (v ∈ ρ.erase v + (tg e : Multiset V) ∨
        Reach src tg (ρ.erase v + (tg e : Multiset V)) (M.erase e) v ∨
        ∀ f ∈ M.erase e, src f ≠ v) by
    obtain ⟨e, he, hsrc, hgood⟩ := H
    refine ⟨e, he, hsrc, fun f hf => ?_⟩
    have hfM : f ∈ M := mem_of_mem_erase hf
    rcases (hreach f hfM).split_root v with h0 | h1
    · exact h0.erase_edge e
    · have h1' := h1.erase_edge e
      -- reachable from `{v} + tg e`
      rcases hgood with hg | hg | hg
      · exact h1'.trans fun y hy => by
          rcases mem_add.mp hy with hy | hy
          · rw [mem_singleton.mp hy]; exact .base hg
          · exact .base (mem_add.mpr (Or.inr hy))
      · exact h1'.trans fun y hy => by
          rcases mem_add.mp hy with hy | hy
          · rw [mem_singleton.mp hy]; exact hg
          · exact .base (mem_add.mpr (Or.inr hy))
      · have h1'' : Reach src tg (v ::ₘ (tg e : Multiset V)) (M.erase e) (src f) := by
          simpa [singleton_add] using h1'
        rcases h1''.drop_unused hg with h2 | h2
        · exact absurd h2 (hg f hf)
        · exact h2.mono_roots fun y hy => mem_add.mpr (Or.inr hy)
  by_cases h2 : 2 ≤ count v ρ
  · refine ⟨e₁, he₁, hsrc₁, Or.inl (mem_add.mpr (Or.inl ?_))⟩
    rw [← count_pos, count_erase_self]
    omega
  by_cases h0 : Reach src tg (ρ.erase v) M v
  · exact ⟨e₁, he₁, hsrc₁, Or.inr (Or.inl (h0.erase_edge e₁))⟩
  by_cases hone : ∀ f ∈ M.erase e₁, src f ≠ v
  · exact ⟨e₁, he₁, hsrc₁, Or.inr (Or.inr hone)⟩
  push Not at hone
  obtain ⟨f₂, hf₂, hsrc₂⟩ := hone
  -- `v` has at least two outgoing edges, hence an incoming one
  have hcnt : count v (M.map src) ≥ 2 := by
    have hM : M = e₁ ::ₘ M.erase e₁ := (cons_erase he₁).symm
    have : count v ((M.erase e₁).map src) ≥ 1 :=
      count_pos.mpr (Multiset.mem_map.mpr ⟨f₂, hf₂, hsrc₂⟩)
    rw [hM, map_cons, count_cons, if_pos hsrc₁.symm]
    omega
  have hρ1 : count v ρ ≤ 1 := by omega
  have hin : v ∈ M.bind (fun e => (tg e : Multiset V)) := by
    have := congrArg (count v) hcons
    rw [count_add] at this
    exact count_pos.mp (by omega)
  obtain ⟨g, hg, hvg⟩ := mem_bind.mp hin
  have hvg' : v ∈ tg g := by simpa using hvg
  rcases (hreach g hg).split_root v with h3 | h3
  · exact absurd (.step h3 hg hvg') h0
  rcases h3.from_single with h4 | ⟨e, he, hsrc, hr⟩
  · refine ⟨g, hg, h4, Or.inl (mem_add.mpr (Or.inr (by simpa using hvg')))⟩
  · refine ⟨e, he, hsrc, Or.inr (Or.inl ?_)⟩
    have hr' : Reach src tg (ρ.erase v + (tg e : Multiset V)) (M.erase e) (src g) :=
      hr.mono_roots fun y hy => mem_add.mpr (Or.inr hy)
    by_cases hge : g ∈ M.erase e
    · exact .step hr' hge hvg'
    · have : g = e := by
        by_contra hne
        exact hge ((mem_erase_of_ne hne).mpr hg)
      subst this
      exact .base (mem_add.mpr (Or.inr (by simpa using hvg')))

/-- **Forest construction.** A multiset of hyperedges satisfying conservation with respect
to a multiset of roots, and in which every source is reachable from the roots, is the
multiset of hyperedges of a forest of trees with these roots. -/
theorem exists_forest
    (hmk : ∀ e subs, Ok e → subs.map root = tg e → (∀ s ∈ subs, good s) →
      good (mk e subs) ∧ root (mk e subs) = src e ∧
        leaves (mk e subs) = lv e + (subs.map leaves).sum) :
    ∀ (M : Multiset E) (ρ : Multiset V), (∀ e ∈ M, Ok e) →
      M.map src = ρ + M.bind (fun e => (tg e : Multiset V)) →
      (∀ e ∈ M, Reach src tg ρ M (src e)) →
      ∃ Fs : List T, (∀ t ∈ Fs, good t) ∧ ((Fs.map root : List V) : Multiset V) = ρ ∧
        (Fs.map leaves).sum = M.bind lv := by
  intro M
  induction hcard : card M generalizing M with
  | zero =>
    intro ρ _ hcons _
    have hM : M = 0 := card_eq_zero.mp hcard
    subst hM
    simp only [Multiset.map_zero, zero_bind, add_zero] at hcons
    exact ⟨[], by simp, by simp [hcons], by simp⟩
  | succ k ih =>
    intro ρ hok hcons hreach
    have hMne : M ≠ 0 := by intro h; rw [h] at hcard; simp at hcard
    obtain ⟨e₀, he₀⟩ := exists_mem_of_ne_zero hMne
    have hρne : ρ ≠ 0 := (hreach e₀ he₀).roots_ne_zero
    obtain ⟨v, hv⟩ := exists_mem_of_ne_zero hρne
    obtain ⟨e, he, hsrc, hgood⟩ := choose_edge src tg hcons hreach hv
    set M' := M.erase e with hM'
    set ρ' := ρ.erase v + (tg e : Multiset V) with hρ'
    have hMe : M = e ::ₘ M' := (cons_erase he).symm
    have hρv : ρ = v ::ₘ ρ.erase v := (cons_erase hv).symm
    have hcard' : card M' = k := by
      have := congrArg card hMe
      rw [card_cons, hcard] at this
      omega
    have hcons' : M'.map src = ρ' + M'.bind (fun e => (tg e : Multiset V)) := by
      have h := hcons
      rw [hMe, map_cons, cons_bind, hsrc] at h
      conv at h => rhs; rw [hρv]
      rw [cons_add] at h
      have h' := (cons_inj_right v).mp h
      rw [h', hρ']
      abel
    obtain ⟨Fs', hgood', hroots', hleaves'⟩ :=
      ih M' hcard' ρ' (fun f hf => hok f (mem_of_mem_erase hf)) hcons' hgood
    have hle : ((tg e : List V) : Multiset V) ≤ ((Fs'.map root : List V) : Multiset V) := by
      rw [hroots', hρ']
      exact le_add_left _ _
    obtain ⟨subs, rest, hsubs, hperm⟩ := exists_split root (tg e) Fs' hle
    have hgsubs : ∀ s ∈ subs, good s := fun s hs =>
      hgood' s (hperm.symm.subset (List.mem_append_left _ hs))
    obtain ⟨hgt, hrt, hlt⟩ := hmk e subs (hok e he) hsubs hgsubs
    refine ⟨mk e subs :: rest, ?_, ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hgt
      · exact hgood' t (hperm.symm.subset (List.mem_append_right _ ht))
    · have h1 : ((Fs'.map root : List V) : Multiset V) =
          ((subs.map root : List V) : Multiset V) + ((rest.map root : List V) : Multiset V) := by
        rw [Multiset.coe_eq_coe.mpr (hperm.map root)]
        simp
      rw [hroots', hsubs, hρ', add_comm] at h1
      have h2 : ((rest.map root : List V) : Multiset V) = ρ.erase v := (add_left_cancel h1).symm
      simp only [List.map_cons, ← Multiset.cons_coe, hrt, hsrc, h2]
      exact hρv.symm
    · have h1 : (Fs'.map leaves).sum = (subs.map leaves).sum + (rest.map leaves).sum := by
        rw [(hperm.map leaves).sum_eq]
        simp
      simp only [List.map_cons, List.sum_cons, hlt]
      rw [hMe, cons_bind, ← hleaves', h1]
      abel

end Forest

end Proof
