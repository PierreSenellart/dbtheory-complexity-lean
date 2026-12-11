import Proof.Basic
import Spec

/-!
# A list view of instances

`view x` replaces every finite set of `x` by the list of its elements, sorted as in `Spec.enc`.
Its encoding with the plain list and pair encoders is exactly `Spec.enc x`.
-/

namespace ProofQR

open Problem Turing.MultiTapeTM

abbrev encF : Fact ↪ List Bool := encPair encNat (encList encNat)
abbrev encEx : Ex ↪ List Bool := encPair (encList encF) (encList encNat)
abbrev View : Type := (List ℕ × List Fact) × (List Ex × List Ex)
abbrev encView : View ↪ List Bool :=
  encPair (encPair (encList encNat) (encList encF)) (encPair (encList encEx) (encList encEx))

/-- The elements of a finite set, in the order of their sorted encodings. -/
noncomputable def sortedElems {α : Type} [Nonempty α] (e : α ↪ List Bool) (s : Finset α) :
    List α :=
  ((s.map e).sort (· ≤ ·)).map (Function.invFun e)

theorem encList_map {α β : Type} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool) (g : β → α)
    (h : ∀ b, e₁ (g b) = e₂ b) (l : List β) : encList e₁ (l.map g) = encList e₂ l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih, h]

theorem encList_sortedElems {α : Type} [Nonempty α] (e : α ↪ List Bool) (s : Finset α) :
    encList e (sortedElems e s) = encList encBits ((s.map e).sort (· ≤ ·)) := by
  unfold sortedElems
  have hL : ∀ w ∈ (s.map e).sort (· ≤ ·), ∃ a, e a = w := by
    intro w hw
    rw [Finset.mem_sort, Finset.mem_map] at hw
    obtain ⟨a, _, rfl⟩ := hw
    exact ⟨a, rfl⟩
  generalize (s.map e).sort (· ≤ ·) = L at hL
  induction L with
  | nil => rfl
  | cons w L ih =>
    simp only [List.map_cons, encList_cons, encBits_apply]
    rw [ih (fun w' hw' => hL w' (by simp [hw'])), Function.invFun_eq (hL w (by simp))]

theorem mem_sortedElems {α : Type} [Nonempty α] (e : α ↪ List Bool) (s : Finset α) (a : α) :
    a ∈ sortedElems e s ↔ a ∈ s := by
  unfold sortedElems
  simp only [List.mem_map, Finset.mem_sort, Finset.mem_map]
  constructor
  · rintro ⟨w, ⟨a', ha', rfl⟩, rfl⟩
    rwa [Function.leftInverse_invFun e.injective a']
  · intro ha
    exact ⟨e a, ⟨a, ha, rfl⟩, Function.leftInverse_invFun e.injective a⟩

theorem length_sortedElems {α : Type} [Nonempty α] (e : α ↪ List Bool) (s : Finset α) :
    (sortedElems e s).length = s.card := by
  simp [sortedElems]

/-- The list view of a data example. -/
noncomputable def exView (d : DataExample) : Ex := (sortedElems Spec.encFact d.1, d.2)

/-- The list view of an instance. -/
noncomputable def view (x : Instance) : View :=
  ((x.query.head, x.query.body),
    ((sortedElems Spec.encExample x.pos).map exView, (sortedElems Spec.encExample x.neg).map exView))

theorem encEx_exView (d : DataExample) : encEx (exView d) = Spec.encExample d := by
  show encPair (encList encF) (encList encNat) (exView d) = encPair Spec.encDB (encList encNat) d
  rw [encPair_apply, encPair_apply]
  congr 2
  exact encList_sortedElems Spec.encFact d.1

theorem encList_view (s : Finset DataExample) :
    encList encEx ((sortedElems Spec.encExample s).map exView) = Spec.encFinset Spec.encExample s := by
  rw [encList_map encEx Spec.encExample exView encEx_exView, encList_sortedElems]
  rfl

theorem encView_view (x : Instance) : encView (view x) = Spec.enc x := by
  show encView (view x) = encPair Spec.encCQ
    (encPair (Spec.encFinset Spec.encExample) (Spec.encFinset Spec.encExample))
    (x.query, x.pos, x.neg)
  simp only [encView, view, encPair_apply, encList_view]
  rfl

theorem rep_exView (d : DataExample) : Rep (exView d) d :=
  ⟨rfl, fun f => mem_sortedElems Spec.encFact d.1 f⟩

theorem mem_view_list (s : Finset DataExample) (t : Ex) :
    t ∈ (sortedElems Spec.encExample s).map exView ↔ ∃ d ∈ s, exView d = t := by
  simp [mem_sortedElems]

end ProofQR
