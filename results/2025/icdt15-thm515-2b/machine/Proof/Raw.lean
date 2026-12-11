import Spec
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength

/-!
# Raw representation of instances

An instance is represented as a tuple of lists (`RInst`), the finite sets being listed in the
order of their encodings. The encoding `Spec.enc x` is literally the library encoding
`encRInst (raw x)`, so polynomial-time certificates transfer along `raw`.
-/

open Turing.MultiTapeTM Problem

namespace Proof

instance : Nonempty Atom := ⟨⟨0, []⟩⟩
instance : Nonempty DataExample := ⟨⟨∅, []⟩⟩

/-- A raw data example: the list of facts and the tuple. -/
abbrev REx := List Atom × List ℕ
/-- A raw instance: query, positive and negative raw examples. -/
abbrev RInst := CQ × List REx × List REx
abbrev encREx : REx ↪ List Bool := encPair (encList Spec.encAtom) (encList encNat)
abbrev encRInst : RInst ↪ List Bool :=
  encPair Spec.encCQ (encPair (encList encREx) (encList encREx))

/-! ### Certificates for projections -/

@[fun_prop] theorem atom_rel_pt : ComputableInPolyTime Atom.rel Spec.encAtom encNat := by
  have h : ComputableInPolyTime (fun a : Atom => (a.rel, a.args)) Spec.encAtom
      (encPair encNat (encList encNat)) := ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.fst encNat (encList encNat)).comp h

@[fun_prop] theorem atom_args_pt : ComputableInPolyTime Atom.args Spec.encAtom (encList encNat) := by
  have h : ComputableInPolyTime (fun a : Atom => (a.rel, a.args)) Spec.encAtom
      (encPair encNat (encList encNat)) := ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.snd encNat (encList encNat)).comp h

@[fun_prop] theorem atom_mk_pt : ComputableInPolyTime (fun p : ℕ × List ℕ => Atom.mk p.1 p.2)
    (encPair encNat (encList encNat)) Spec.encAtom :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop] theorem cq_head_pt : ComputableInPolyTime CQ.head Spec.encCQ (encList encNat) := by
  have h : ComputableInPolyTime (fun a : CQ => (a.head, a.body)) Spec.encCQ
      (encPair (encList encNat) (encList Spec.encAtom)) := ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.fst _ _).comp h

@[fun_prop] theorem cq_body_pt : ComputableInPolyTime CQ.body Spec.encCQ (encList Spec.encAtom) := by
  have h : ComputableInPolyTime (fun a : CQ => (a.head, a.body)) Spec.encCQ
      (encPair (encList encNat) (encList Spec.encAtom)) := ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.snd _ _).comp h

@[fun_prop] theorem cq_mk_pt : ComputableInPolyTime (fun p : List ℕ × List Atom => CQ.mk p.1 p.2)
    (encPair (encList encNat) (encList Spec.encAtom)) Spec.encCQ :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-! ### Transfer of certificates along equal encodings -/

theorem pt_of_enc_eq {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {f : α → γ} {g : α → β} (hg : ComputableInPolyTime g encA encB)
    (h : ∀ a, encC (f a) = encB (g a)) : ComputableInPolyTime f encA encC := by
  obtain ⟨t, s, ht, hs, k, State, hfin, tm, htm⟩ := hg
  refine ⟨t, s, ht, hs, k, State, hfin, tm, fun a => ?_⟩
  rw [h a]
  exact htm a

/-! ### Sorted listing of a finite set -/

/-- The elements of `s`, in increasing order of their encodings. -/
noncomputable def sortedList {α : Type} [Nonempty α] (e : α ↪ List Bool) (s : Finset α) : List α :=
  ((s.map e).sort (· ≤ ·)).map (Function.invFun e)

theorem map_sortedList {α : Type} [Nonempty α] (e : α ↪ List Bool) (s : Finset α) :
    (sortedList e s).map e = (s.map e).sort (· ≤ ·) := by
  unfold sortedList
  rw [List.map_map]
  conv_rhs => rw [← List.map_id ((s.map e).sort (· ≤ ·))]
  apply List.map_congr_left
  intro w hw
  rw [Finset.mem_sort, Finset.mem_map] at hw
  obtain ⟨a, -, rfl⟩ := hw
  simp [Function.leftInverse_invFun e.injective a]

theorem mem_sortedList {α : Type} [Nonempty α] (e : α ↪ List Bool) (s : Finset α) (a : α) :
    a ∈ sortedList e s ↔ a ∈ s := by
  constructor
  · intro h
    have : e a ∈ (sortedList e s).map e := List.mem_map_of_mem h
    rw [map_sortedList, Finset.mem_sort, Finset.mem_map] at this
    obtain ⟨b, hb, he⟩ := this
    rwa [← e.injective he]
  · intro h
    unfold sortedList
    rw [List.mem_map]
    exact ⟨e a, by simp [h], Function.leftInverse_invFun e.injective a⟩

theorem length_sortedList {α : Type} [Nonempty α] (e : α ↪ List Bool) (s : Finset α) :
    (sortedList e s).length = s.card := by
  simp [sortedList]

theorem toFinset_sortedList {α : Type} [Nonempty α] [DecidableEq α] (e : α ↪ List Bool)
    (s : Finset α) : (sortedList e s).toFinset = s := by
  ext a; simp [mem_sortedList]

theorem nodup_sortedList {α : Type} [Nonempty α] (e : α ↪ List Bool) (s : Finset α) :
    (sortedList e s).Nodup := by
  have h : ((sortedList e s).map e).Nodup := by rw [map_sortedList]; exact Finset.sort_nodup _ _
  exact List.Nodup.of_map _ h

theorem encFinset_eq {α : Type} [Nonempty α] (e : α ↪ List Bool) (s : Finset α) :
    Spec.encFinset e s = encList e (sortedList e s) := by
  rw [encList_eq_encList_bits_map, map_sortedList]
  rfl

theorem encList_map {α β : Type} (e : α ↪ List Bool) (e' : β ↪ List Bool) (f : α → β)
    (h : ∀ a, e a = e' (f a)) (l : List α) : encList e l = encList e' (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show (a :: l).flatMap (frame ∘ e) = ((a :: l).map f).flatMap (frame ∘ e')
    simp only [List.flatMap_cons, List.map_cons, Function.comp_apply, h a]
    congr 1

/-- If the encodings of the elements of `l` are strictly increasing, then `l` is the sorted listing
of its set of elements. -/
theorem sortedList_toFinset {α : Type} [Nonempty α] [DecidableEq α] (e : α ↪ List Bool)
    (l : List α) (hl : (l.map e).Pairwise (· < ·)) : sortedList e l.toFinset = l := by
  have hsort : (l.toFinset.map e).sort (· ≤ ·) = l.map e := by
    apply List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Finset.pairwise_sort _ _)
      (hl.imp (fun h => le_of_lt h))
    apply List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup _ _)
    · exact hl.imp (fun h => ne_of_lt h)
    · ext w; simp
  unfold sortedList
  rw [hsort, List.map_map]
  conv_rhs => rw [← List.map_id l]
  apply List.map_congr_left
  intro a _
  simp [Function.leftInverse_invFun e.injective a]

/-! ### Raw instances -/

noncomputable def rawEx (d : DataExample) : REx := (sortedList Spec.encAtom d.facts, d.tuple)

noncomputable def raw (x : Instance) : RInst :=
  (x.query, (sortedList Spec.encExample x.pos).map rawEx,
    (sortedList Spec.encExample x.neg).map rawEx)

theorem encExample_eq (d : DataExample) : Spec.encExample d = encREx (rawEx d) := by
  show encPair (Spec.encFinset Spec.encAtom) (encList encNat) (d.facts, d.tuple) = _
  simp only [encPair, Function.Embedding.coeFn_mk, encFinset_eq, rawEx]
  rfl

theorem enc_eq (x : Instance) : Spec.enc x = encRInst (raw x) := by
  show encPair Spec.encCQ (encPair (Spec.encFinset Spec.encExample)
    (Spec.encFinset Spec.encExample)) (x.query, (x.pos, x.neg)) = _
  simp only [encPair, Function.Embedding.coeFn_mk, encFinset_eq, raw]
  rw [encList_map Spec.encExample encREx rawEx encExample_eq,
    encList_map Spec.encExample encREx rawEx encExample_eq]
  rfl

/-- From a raw example back to a data example. -/
def toEx (ρ : REx) : DataExample := ⟨ρ.1.toFinset, ρ.2⟩

/-- From a raw instance back to an instance. -/
def cook (r : RInst) : Instance :=
  ⟨r.1, (r.2.1.map toEx).toFinset, (r.2.2.map toEx).toFinset⟩

theorem toEx_rawEx (d : DataExample) : toEx (rawEx d) = d := by
  simp [toEx, rawEx, toFinset_sortedList]

theorem cook_raw (x : Instance) : cook (raw x) = x := by
  simp only [cook, raw, List.map_map]
  have h : toEx ∘ rawEx = id := funext toEx_rawEx
  rw [h, List.map_id, List.map_id, toFinset_sortedList, toFinset_sortedList]

theorem raw_pos_length (x : Instance) : (raw x).2.1.length = x.pos.card := by
  simp [raw, length_sortedList]

theorem raw_neg_length (x : Instance) : (raw x).2.2.length = x.neg.card := by
  simp [raw, length_sortedList]

theorem raw_pos_nodup_facts (x : Instance) : ∀ ρ ∈ (raw x).2.1, ρ.1.Nodup := by
  intro ρ hρ
  simp only [raw, List.mem_map] at hρ
  obtain ⟨d, -, rfl⟩ := hρ
  exact nodup_sortedList _ _

theorem raw_neg_nodup_facts (x : Instance) : ∀ ρ ∈ (raw x).2.2, ρ.1.Nodup := by
  intro ρ hρ
  simp only [raw, List.mem_map] at hρ
  obtain ⟨d, -, rfl⟩ := hρ
  exact nodup_sortedList _ _

end Proof
