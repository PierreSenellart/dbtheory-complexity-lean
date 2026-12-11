import Proof.Mem.Cert

/-!
# The systems of the certificate
-/

namespace EDF.Mem
open Problem Spec FirstOrder Language

variable {A : Type} [L.Structure A]

open Classical in
/-- The relation symbol of a fact. -/
noncomputable def symOf (a : A) : A :=
  if h : ∃ s, EFSym a s then Classical.choose h else a

theorem symOf_spec {a : A} (h : ∃ s, EFSym a s) : EFSym a (symOf a) := by
  simp only [symOf, dite_eq_left h]; exact Classical.choose_spec h

section Tau
variable [Finite A]

/-- An injection of triples into `ℕ`. -/
noncomputable def code3 : T3 A → ℕ :=
  letI := Fintype.ofFinite (T3 A)
  fun t => (Fintype.equivFin (T3 A) t : ℕ)

theorem code3_inj : Function.Injective (code3 (A := A)) := by
  intro a b h
  let := Fintype.ofFinite (T3 A)
  exact (Fintype.equivFin (T3 A)).injective (Fin.ext h)

open Classical in
/-- The names of the variables of `Q` in `AbsYes`. -/
noncomputable def tau (t : T3 A) : A ⊕ ℕ :=
  if t.1 = t.2.1 ∧ t.1 = t.2.2 then Sum.inl t.1 else Sum.inr (code3 t)

theorem tau_diag (w : A) : tau (diag w) = Sum.inl w := by simp [tau, diag]

theorem tau_inj : Function.Injective (tau (A := A)) := by
  intro t t' h
  unfold tau at h
  by_cases h1 : t.1 = t.2.1 ∧ t.1 = t.2.2
  · by_cases h2 : t'.1 = t'.2.1 ∧ t'.1 = t'.2.2
    · rw [if_pos h1, if_pos h2] at h
      have e := Sum.inl_injective h
      obtain ⟨a, b, c⟩ := t
      obtain ⟨a', b', c'⟩ := t'
      simp only at h1 h2 e
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl⟩ := h2
      rw [e]
    · rw [if_pos h1, if_neg h2] at h; cases h
  · by_cases h2 : t'.1 = t'.2.1 ∧ t'.1 = t'.2.2
    · rw [if_neg h1, if_pos h2] at h; cases h
    · rw [if_neg h1, if_neg h2] at h; exact code3_inj (Sum.inr_injective h)

theorem tau_eq_inl {t : T3 A} {w : A} : tau t = Sum.inl w ↔ t = diag w := by
  constructor
  · intro h; exact tau_inj (h.trans (tau_diag w).symm)
  · rintro rfl; exact tau_diag w

end Tau

open Classical in
/-- The relation symbol of a new atom. -/
noncomputable def symN (D : QData A) (b : A) : A :=
  if h : ∃ s, D.NSym b s then Classical.choose h else b

theorem symN_spec {D : QData A} {b : A} (h : ∃ s, D.NSym b s) : D.NSym b (symN D b) := by
  simp only [symN, dite_eq_left h]; exact Classical.choose_spec h

/-- The facts of an example. -/
noncomputable def sysEx (e : A) : Sys A A := ⟨A, fun a => EFFactOf a e, symOf, fun a m w => EFArg a m w⟩
/-- The atoms `C₁`. -/
noncomputable def sysC1 (C1 : A → Prop) : Sys A A := ⟨A, C1, symOf, fun a m w => EFArg a m w⟩
/-- The relation of the old atom `a` of `Q`. -/
def relM (a m : A) (v : A ⊕ ℕ) : Prop := ∃ w, EFArg a m w ∧ v = Sum.inl w
/-- The relation of the new atom `b` of `Q`. -/
noncomputable def relN [Finite A] (D : QData A) (b m : A) (v : A ⊕ ℕ) : Prop :=
  ∃ t, D.NAr b m t ∧ v = tau t
/-- The atoms of `Q`. -/
noncomputable def sysQ [Finite A] (D : QData A) : Sys A (A ⊕ ℕ) :=
  ⟨A ⊕ A, Sum.elim D.M D.New, Sum.elim symOf (symN D), Sum.elim relM (relN D)⟩

theorem presents_map {V W : Type} {s : A} {R : A → V → Prop} {f : GAtom V} (h : V → W)
    (hf : Presents s R f) : Presents s (fun m w => ∃ v, R m v ∧ w = h v) (gmap h f) := by
  refine ⟨hf.1, fun i w => ?_⟩
  simp only [gmap_snd, List.getElem?_map, Option.map_eq_some_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨m, hm, hR⟩ := (hf.2 i v).1 hv
    exact ⟨m, hm, v, hR, rfl⟩
  · rintro ⟨m, hm, v, hR, rfl⟩
    exact ⟨v, (hf.2 i v).2 ⟨m, hm, hR⟩, rfl⟩

variable [Finite A] (hwf : WFCore A) (hnb : ∀ a : A, ¬ EFBad a)
include hwf

theorem symOf_eq {a s : A} (h : EFSym a s) : symOf a = s :=
  sym_fun hwf (symOf_spec ⟨s, h⟩) h

theorem posOf_iff {a s : A} (h : EFSym a s) (m : A) : (∃ w, EFArg a m w) ↔ PosOf s m := by
  constructor
  · rintro ⟨w, hw⟩; exact ⟨a, w, h, hw⟩
  · rintro ⟨a', w, h', hw⟩; exact (same_pos hwf h h' m).2 ⟨w, hw⟩

include hnb

/-- A fact of an example is a good handle. -/
theorem fact_good {a e : A} (hf : EFFactOf a e) (he : EFEx e) :
    EFNum (symOf a) ∧ (∀ m w w', EFArg a m w → EFArg a m w' → w = w') ∧
      (∀ m, (∃ w, EFArg a m w) ↔ PosOf (symOf a) m) ∧
      ∃ f, Presents (symOf a) (fun m w => EFArg a m w) f := by
  obtain ⟨s, hs⟩ := exists_sym' hwf hf he
  have hsa := symOf_spec ⟨s, hs⟩
  obtain ⟨f, hf'⟩ := exists_atom hwf hnb hf he
  refine ⟨sym_num hwf hsa, fun m w w' h h' => arg_fun hwf h h', posOf_iff hwf hsa, f, ?_⟩
  exact (repFactB_iff_presents hsa (fun s' h' => sym_fun hwf h' hsa)).1 hf'

theorem good_sysEx {e : A} (he : EFEx e) : (sysEx e).Good := fun a ha => fact_good hwf hnb ha he

theorem atoms_sysEx {e : A} (he : EFEx e) : (sysEx e).atoms = FactsB e := by
  ext f
  constructor
  · rintro ⟨a, ha, hf⟩
    obtain ⟨s, hs⟩ := exists_sym' hwf ha he
    have hsa := symOf_spec ⟨s, hs⟩
    exact ⟨a, ha, (repFactB_iff_presents hsa (fun s' h' => sym_fun hwf h' hsa)).2 hf⟩
  · rintro ⟨a, ha, hf⟩
    obtain ⟨s, hs⟩ := exists_sym' hwf ha he
    have hsa := symOf_spec ⟨s, hs⟩
    exact ⟨a, ha, (repFactB_iff_presents hsa (fun s' h' => sym_fun hwf h' hsa)).1 hf⟩

theorem qf_good {a : A} (h : QF a) :
    EFNum (symOf a) ∧ (∀ m w w', EFArg a m w → EFArg a m w' → w = w') ∧
      (∀ m, (∃ w, EFArg a m w) ↔ PosOf (symOf a) m) ∧
      ∃ f, Presents (symOf a) (fun m w => EFArg a m w) f := by
  obtain ⟨e, he, -, hf⟩ := h
  exact fact_good hwf hnb hf he

theorem good_sysC1 {C1 : A → Prop} (h : ∀ a, C1 a → QF a) : (sysC1 C1).Good :=
  fun a ha => qf_good hwf hnb (h a ha)

theorem good_sysQ {C1 : A → Prop} {D : QData A} (hS : D.Struct C1) : (sysQ D).Good := by
  rintro (a | b) hx
  · obtain ⟨hn, hfun, hpos, f, hf⟩ := qf_good hwf hnb (hS.1 a (hS.2.1 a hx))
    refine ⟨hn, ?_, ?_, gmap Sum.inl f, presents_map Sum.inl hf⟩
    · rintro m v v' ⟨w, hw, rfl⟩ ⟨w', hw', rfl⟩; rw [hfun m w w' hw hw']
    · intro m
      show (∃ v, relM a m v) ↔ PosOf (symOf a) m
      rw [← hpos m]
      exact ⟨fun ⟨_, w, hw, _⟩ => ⟨w, hw⟩, fun ⟨w, hw⟩ => ⟨_, w, hw, rfl⟩⟩
  · obtain ⟨s, hs, e, a₀, he, hfa, hsa, hdom⟩ := hS.2.2.2.1 b hx
    have hsb : symN D b = s := hS.2.2.2.2.1 b _ _ (symN_spec ⟨s, hs⟩) hs
    obtain ⟨f₀, hf₀⟩ := exists_atom hwf hnb hfa he
    have hdom' : ∀ m, (∃ v, relN D b m v) ↔ ∃ w, EFArg a₀ m w := by
      intro m
      rw [← hdom m]
      exact ⟨fun ⟨_, t, ht, _⟩ => ⟨t, ht⟩, fun ⟨t, ht⟩ => ⟨_, t, ht, rfl⟩⟩
    have hfun : ∀ m v v', relN D b m v → relN D b m v' → v = v' := by
      rintro m v v' ⟨t, ht, rfl⟩ ⟨t', ht', rfl⟩; rw [hS.2.2.2.2.2 b m t t' ht ht']
    refine ⟨?_, hfun, fun m => (hdom' m).trans ?_, exists_presents hwf hf₀ hfun hdom'⟩
    · show EFNum (symN D b); rw [hsb]; exact sym_num hwf hsa
    · show _ ↔ PosOf (symN D b) m; rw [hsb]; exact posOf_iff hwf hsa m

omit hwf hnb in
theorem Sys.atoms_finite {V : Type} (S : Sys A V) [Finite S.X] : S.atoms.Finite := by
  classical
  let F : S.X → GAtom V := fun x =>
    if h : ∃ f, Presents (S.sy x) (S.rel x) f then Classical.choose h else (0, [])
  refine (Set.finite_range F).subset ?_
  rintro f ⟨x, -, hf⟩
  refine ⟨x, ?_⟩
  simp only [F, dite_eq_left (⟨f, hf⟩ : ∃ f, Presents (S.sy x) (S.rel x) f)]
  exact presents_unique (Classical.choose_spec (⟨f, hf⟩ : ∃ f, Presents (S.sy x) (S.rel x) f)) hf

end EDF.Mem
