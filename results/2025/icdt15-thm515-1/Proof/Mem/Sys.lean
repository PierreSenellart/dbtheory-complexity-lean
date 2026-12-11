import Proof.Mem.Basic

/-!
# Systems of presented atoms
-/

namespace EDF.Mem
open Problem Spec FirstOrder Language

variable {A : Type} [L.Structure A]

/-- The positions of the relation symbol `s`. -/
def PosOf (s m : A) : Prop := ∃ a w, EFSym a s ∧ EFArg a m w

/-- A family of atoms presented by handles. -/
structure Sys (A V : Type) where
  X : Type
  Hd : X → Prop
  sy : X → A
  rel : X → A → V → Prop

namespace Sys
variable {V W : Type}

/-- The atoms of a system. -/
def atoms (S : Sys A V) : Set (GAtom V) := {f | ∃ x, S.Hd x ∧ Presents (S.sy x) (S.rel x) f}

/-- A system is good: symbols are index elements, arguments are functional, positions are the
positions of the symbol, and each handle presents an atom. -/
def Good (S : Sys A V) : Prop :=
  ∀ x, S.Hd x → EFNum (S.sy x) ∧ (∀ m v v', S.rel x m v → S.rel x m v' → v = v') ∧
    (∀ m, (∃ v, S.rel x m v) ↔ PosOf (S.sy x) m) ∧ ∃ f, Presents (S.sy x) (S.rel x) f

variable [Finite A] (hwf : WFCore A)
include hwf

theorem posOf_num {s m : A} (h : PosOf s m) : EFNum m := by
  obtain ⟨a, w, -, hw⟩ := h; exact arg_num hwf hw

theorem hom_iff {S : Sys A V} {T : Sys A W} (hS : S.Good) (hT : T.Good) (h : V → W) :
    (∀ f ∈ S.atoms, gmap h f ∈ T.atoms) ↔
      ∀ x, S.Hd x → ∃ y, T.Hd y ∧ T.sy y = S.sy x ∧ ∀ m v, S.rel x m v → T.rel y m (h v) := by
  constructor
  · intro H x hx
    obtain ⟨hn, hf, hpos, f, hpf⟩ := hS x hx
    obtain ⟨y, hy, hpf'⟩ := H f ⟨x, hx, hpf⟩
    obtain ⟨hn', -, hpos', -⟩ := hT y hy
    have := (gmap_eq_iff hwf hpf hpf' (fun m v h => posOf_num hwf ((hpos m).1 ⟨v, h⟩))
      (fun m v h => posOf_num hwf ((hpos' m).1 ⟨v, h⟩)) hf hn hn' h).1 rfl
    exact ⟨y, hy, this.1.symm, this.2.1⟩
  · rintro H f ⟨x, hx, hpf⟩
    obtain ⟨hn, hf, hpos, -⟩ := hS x hx
    obtain ⟨y, hy, hsy, hrel⟩ := H x hx
    obtain ⟨hn', -, hpos', f', hpf'⟩ := hT y hy
    refine ⟨y, hy, ?_⟩
    have := (gmap_eq_iff hwf hpf hpf' (fun m v h => posOf_num hwf ((hpos m).1 ⟨v, h⟩))
      (fun m v h => posOf_num hwf ((hpos' m).1 ⟨v, h⟩)) hf hn hn' h).2
      ⟨hsy.symm, hrel, fun m w hw => (hpos m).2 (hsy ▸ (hpos' m).1 ⟨w, hw⟩)⟩
    rw [this]; exact hpf'

omit [Finite A] hwf in
theorem mem_gadom {S : Sys A V} {v : V} :
    v ∈ gadom S.atoms ↔ ∃ x m, S.Hd x ∧ ∃ f, Presents (S.sy x) (S.rel x) f ∧ S.rel x m v := by
  constructor
  · rintro ⟨f, ⟨x, hx, hpf⟩, hv⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    obtain ⟨m, -, hm⟩ := (hpf.2 i _).1 (List.getElem?_eq_getElem hi)
    exact ⟨x, m, hx, f, hpf, hm⟩
  · rintro ⟨x, m, hx, f, hpf, hm⟩
    exact ⟨f, ⟨x, hx, hpf⟩, List.mem_of_getElem? ((hpf.2 _ v).2 ⟨m, rfl, hm⟩)⟩

omit [Finite A] in
theorem mem_gadom_good {S : Sys A V} (hS : S.Good) {v : V} :
    v ∈ gadom S.atoms ↔ ∃ x m, S.Hd x ∧ S.rel x m v := by
  rw [mem_gadom]
  constructor
  · rintro ⟨x, m, hx, -, -, hm⟩; exact ⟨x, m, hx, hm⟩
  · rintro ⟨x, m, hx, hm⟩
    obtain ⟨-, -, -, f, hf⟩ := hS x hx
    exact ⟨x, m, hx, f, hf, hm⟩

end Sys

/-! ### Tuples -/

theorem repTupB_get {e : A} {t : List A} (h : RepTupB e t) (i : ℕ) (w : A) :
    t[i]? = some w ↔ ∃ m, rk m = i ∧ EFTup e m w :=
  ⟨h.1 i w, fun ⟨m, hm, hw⟩ => hm ▸ h.2 m w hw⟩

theorem mem_of_repTupB {e : A} {t : List A} (h : RepTupB e t) {w : A} :
    w ∈ t ↔ ∃ m, EFTup e m w := by
  constructor
  · intro hw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    obtain ⟨m, -, hm⟩ := (repTupB_get h i _).1 (List.getElem?_eq_getElem hi)
    exact ⟨m, hm⟩
  · rintro ⟨m, hm⟩
    exact List.mem_of_getElem? (h.2 m w hm)

variable [Finite A] (hwf : WFCore A)
include hwf

theorem tuple_map_iff {W : Type} {e e' : A} (he : EFEx e) (he' : EFEx e') {t : List A}
    {t' : List W} (ht : RepTupB e t) (R : A → W → Prop)
    (ht' : ∀ i w, t'[i]? = some w ↔ ∃ m, rk m = i ∧ R m w)
    (hR : ∀ m w, R m w → ∃ w', EFTup e' m w')
    (h : A → W) :
    t.map h = t' ↔ ∀ m w, EFTup e m w → R m (h w) := by
  constructor
  · rintro rfl m w hw
    have : (t.map h)[rk m]? = some (h w) := by simp [ht.2 m w hw]
    obtain ⟨m', hm', hR'⟩ := (ht' _ _).1 this
    obtain ⟨w'', hw''⟩ := hR m' _ hR'
    rw [Hard.rk_inj hwf (tup_num hwf hw'') ((tup_num hwf hw)) hm'] at hR'
    exact hR'
  · intro H
    refine List.ext_getElem? fun i => ?_
    simp only [List.getElem?_map]
    cases hi : t[i]? with
    | some w =>
      obtain ⟨m, rfl, hm⟩ := (repTupB_get ht _ w).1 hi
      exact ((ht' _ _).2 ⟨m, rfl, H m w hm⟩).symm
    | none =>
      cases hi' : t'[i]? with
      | none => rfl
      | some w' =>
        obtain ⟨m, rfl, hm⟩ := (ht' _ _).1 hi'
        obtain ⟨w'', hw''⟩ := hR m w' hm
        obtain ⟨w, hw⟩ := (same_tpos hwf he he' m).2 ⟨w'', hw''⟩
        rw [ht.2 m w hw] at hi; cases hi

end EDF.Mem
