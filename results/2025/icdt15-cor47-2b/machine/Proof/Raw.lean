import Proof.PolyTime

/-!
# From `Spec.enc` to the raw list representation
-/

namespace Proof

open Problem Turing.MultiTapeTM

/-- The elements of a finite set, in the order of the encoding `Spec.encFinset`. -/
noncomputable def toL {α : Type} [Nonempty α] (e : α ↪ List Bool) (s : Finset α) : List α :=
  ((s.map e).sort (· ≤ ·)).map (Function.invFun e)

theorem map_toL {α : Type} [Nonempty α] (e : α ↪ List Bool) (s : Finset α) :
    (toL e s).map e = (s.map e).sort (· ≤ ·) := by
  rw [toL, List.map_map]
  conv_rhs => rw [← List.map_id ((s.map e).sort (· ≤ ·))]
  apply List.map_congr_left
  intro w hw
  rw [Finset.mem_sort, Finset.mem_map] at hw
  obtain ⟨a, _, rfl⟩ := hw
  simp [Function.leftInverse_invFun e.injective a]

theorem mem_toL {α : Type} [Nonempty α] (e : α ↪ List Bool) (s : Finset α) (a : α) :
    a ∈ toL e s ↔ a ∈ s := by
  rw [← List.mem_map_of_injective e.injective, map_toL, Finset.mem_sort]
  exact Finset.mem_map' e

theorem length_toL {α : Type} [Nonempty α] (e : α ↪ List Bool) (s : Finset α) :
    (toL e s).length = s.card := by
  rw [← List.length_map (f := e), map_toL, Finset.length_sort, Finset.card_map]

theorem encList_map {α β : Type} (e : α ↪ List Bool) (e' : β ↪ List Bool) (g : α → β)
    (h : ∀ a, e' (g a) = e a) (l : List α) : encList e' (l.map g) = encList e l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, encList_cons, encList_cons, ih, h]

theorem encFinset_eq {α : Type} [Nonempty α] (e : α ↪ List Bool) (s : Finset α) :
    Spec.encFinset e s = encList e (toL e s) := by
  change encList encBits ((s.map e).sort (· ≤ ·)) = _
  rw [← map_toL]
  exact encList_map e encBits e (fun _ => rfl) _

/-- A data example with its facts listed. -/
noncomputable def rawEx (d : DataExample) : REx := (toL Spec.encFact d.1, d.2)

theorem encExample_eq (d : DataExample) : Spec.encExample d = encRE (rawEx d) := by
  change frame (Spec.encDB d.1) ++ _ = frame (encList encRF (toL Spec.encFact d.1)) ++ _
  rw [Spec.encDB, encFinset_eq]
  rfl

/-- The raw representation of an instance. -/
noncomputable def raw (x : Instance) : RInst :=
  ((x.q.head, x.q.body), (((toL Spec.encExample x.E.pos).map rawEx,
    (toL Spec.encExample x.E.neg).map rawEx), (x.q'.head, x.q'.body)))

theorem encExamples_eq (s : Finset DataExample) :
    Spec.encFinset Spec.encExample s = encList encRE ((toL Spec.encExample s).map rawEx) := by
  rw [encFinset_eq]
  exact (encList_map _ _ _ (fun d => (encExample_eq d).symm) _).symm

theorem enc_raw (x : Instance) : Spec.enc x = encRI (raw x) := by
  rw [Spec.enc_apply]
  change frame (Spec.encCQ x.q) ++ (frame (Spec.encExamples x.E) ++ Spec.encCQ x.q') = _
  rw [Spec.encCQ_apply, Spec.encCQ_apply, Spec.encExamples_apply]
  change _ = frame _ ++ (frame (frame (encList encRE ((toL Spec.encExample x.E.pos).map rawEx)) ++
    encList encRE ((toL Spec.encExample x.E.neg).map rawEx)) ++ _)
  rw [← encExamples_eq, ← encExamples_eq]
  rfl

theorem raw_polytime : ComputableInPolyTime raw Spec.enc encRI :=
  ComputableInPolyTime.of_eq fun x => (enc_raw x).symm

theorem rawPair_polytime {γ : Type} (e : γ ↪ List Bool) :
    ComputableInPolyTime (fun p : Instance × γ => (raw p.1, p.2)) (encPair Spec.enc e)
      (encPair encRI e) :=
  ComputableInPolyTime.of_eq fun p => by
    change frame (encRI (raw p.1)) ++ e p.2 = frame (Spec.enc p.1) ++ e p.2
    rw [enc_raw]

theorem mem_pos (x : Instance) (r : REx) :
    r ∈ (raw x).2.1.1 ↔ ∃ e ∈ x.E.pos, rawEx e = r := by
  simp [raw, mem_toL]

theorem mem_neg (x : Instance) (r : REx) :
    r ∈ (raw x).2.1.2 ↔ ∃ e ∈ x.E.neg, rawEx e = r := by
  simp [raw, mem_toL]

theorem length_pos (x : Instance) : (raw x).2.1.1.length = x.E.pos.card := by
  simp [raw, length_toL]

theorem length_neg (x : Instance) : (raw x).2.1.2.length = x.E.neg.card := by
  simp [raw, length_toL]

theorem mem_rawEx (d : DataExample) (f : RFact) : f ∈ (rawEx d).1 ↔ f ∈ d.1 :=
  mem_toL _ _ _

@[simp] theorem rawEx_snd (d : DataExample) : (rawEx d).2 = d.2 := rfl

end Proof
