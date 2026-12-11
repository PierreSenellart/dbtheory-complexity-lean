import Problem

/-!
# Walks as explicit lists of facts

A walk is a list of facts in which the head of each fact is the tail of the next one.
-/

namespace Res

open Problem

/-- The label of a list of facts. -/
def lbl (W : List Fact) : List ℕ := W.map (fun f => f.2.1)

@[simp] theorem lbl_nil : lbl [] = [] := rfl
@[simp] theorem lbl_cons (f : Fact) (W : List Fact) : lbl (f :: W) = f.2.1 :: lbl W := rfl
@[simp] theorem lbl_append (W V : List Fact) : lbl (W ++ V) = lbl W ++ lbl V := by
  simp [lbl]
@[simp] theorem length_lbl (W : List Fact) : (lbl W).length = W.length := by simp [lbl]

/-- Consecutive facts. -/
def IsW : List Fact → Prop
  | [] => True
  | [_] => True
  | f :: g :: W => f.2.2 = g.1 ∧ IsW (g :: W)

@[simp] theorem isW_nil : IsW [] := trivial
@[simp] theorem isW_single (f : Fact) : IsW [f] := trivial
@[simp] theorem isW_cons_cons (f g : Fact) (W : List Fact) :
    IsW (f :: g :: W) ↔ f.2.2 = g.1 ∧ IsW (g :: W) := Iff.rfl

theorem isW_cons_iff (f : Fact) (W : List Fact) :
    IsW (f :: W) ↔ (∀ g ∈ W.head?, f.2.2 = g.1) ∧ IsW W := by
  cases W with
  | nil => simp
  | cons g W => simp

theorem IsW.tail {f : Fact} {W : List Fact} (h : IsW (f :: W)) : IsW W :=
  ((isW_cons_iff f W).1 h).2

theorem isW_append (W V : List Fact) :
    IsW (W ++ V) ↔ IsW W ∧ IsW V ∧
      ∀ f ∈ W.getLast?, ∀ g ∈ V.head?, f.2.2 = g.1 := by
  induction W with
  | nil => simp
  | cons f W ih =>
    rw [List.cons_append, isW_cons_iff, ih, isW_cons_iff]
    cases W with
    | nil =>
      cases V with
      | nil => simp
      | cons g V => simp; tauto
    | cons g W =>
      simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq,
        forall_eq', List.getLast?_cons_cons]
      tauto

theorem IsW.left {W V : List Fact} (h : IsW (W ++ V)) : IsW W := ((isW_append W V).1 h).1
theorem IsW.right {W V : List Fact} (h : IsW (W ++ V)) : IsW V := ((isW_append W V).1 h).2.1

theorem IsW.infix {W V : List Fact} (hV : IsW V) (h : W <:+: V) : IsW W := by
  obtain ⟨s, t, rfl⟩ := h
  exact hV.left.right

theorem IsW.drop {W : List Fact} (h : IsW W) (n : ℕ) : IsW (W.drop n) :=
  h.infix (List.drop_suffix n W).isInfix

theorem IsW.take {W : List Fact} (h : IsW W) (n : ℕ) : IsW (W.take n) :=
  h.infix (List.take_prefix n W).isInfix

/-- Walks from a node, as lists. -/
theorem walkFrom_iff (D : Finset Fact) (v : ℕ) (α : List ℕ) :
    WalkFrom D v α ↔ ∃ W, IsW W ∧ (∀ f ∈ W, f ∈ D) ∧ lbl W = α ∧ ∀ f ∈ W.head?, f.1 = v := by
  induction α generalizing v with
  | nil =>
    simp only [WalkFrom, true_iff]
    exact ⟨[], by simp⟩
  | cons a α ih =>
    simp only [WalkFrom]
    constructor
    · rintro ⟨w, hw, hW⟩
      obtain ⟨W, hW1, hW2, hW3, hW4⟩ := (ih w).1 hW
      refine ⟨(v, a, w) :: W, ?_, ?_, ?_, ?_⟩
      · rw [isW_cons_iff]
        exact ⟨fun g hg => (hW4 g hg).symm, hW1⟩
      · intro f hf
        rcases List.mem_cons.1 hf with rfl | hf
        · exact hw
        · exact hW2 f hf
      · simp [hW3]
      · simp
    · rintro ⟨W, hW1, hW2, hW3, hW4⟩
      cases W with
      | nil => simp at hW3
      | cons f W =>
        simp only [lbl_cons, List.cons.injEq] at hW3
        obtain ⟨rfl, rfl⟩ := hW3
        have hf : f.1 = v := hW4 f (by simp)
        refine ⟨f.2.2, ?_, (ih _).2 ⟨W, hW1.tail, fun g hg => hW2 g (by simp [hg]), rfl, ?_⟩⟩
        · have := hW2 f (by simp)
          rw [← hf]
          exact this
        · intro g hg
          exact (((isW_cons_iff f W).1 hW1).1 g hg).symm

theorem hasWalk_iff (D : Finset Fact) (α : List ℕ) :
    HasWalk D α ↔ ∃ W, IsW W ∧ (∀ f ∈ W, f ∈ D) ∧ lbl W = α := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨W, h1, h2, h3, -⟩ := (walkFrom_iff D v α).1 hv
    exact ⟨W, h1, h2, h3⟩
  · rintro ⟨W, h1, h2, h3⟩
    cases W with
    | nil => exact ⟨0, (walkFrom_iff D 0 α).2 ⟨[], by simp, by simp, h3, by simp⟩⟩
    | cons f W => exact ⟨f.1, (walkFrom_iff D f.1 α).2 ⟨f :: W, h1, h2, h3, by simp⟩⟩

/-- Satisfaction of a language by a set of facts, through explicit walks. -/
def Sat (D : Finset Fact) (L : Finset (List ℕ)) : Prop :=
  ∃ W, IsW W ∧ (∀ f ∈ W, f ∈ D) ∧ lbl W ∈ L

theorem satisfies_iff (D : Finset Fact) (L : Finset (List ℕ)) :
    Satisfies D L ↔ Sat D L := by
  simp only [Satisfies, Sat, hasWalk_iff]
  constructor
  · rintro ⟨α, hα, W, h1, h2, rfl⟩
    exact ⟨W, h1, h2, hα⟩
  · rintro ⟨W, h1, h2, h3⟩
    exact ⟨_, h3, W, h1, h2, rfl⟩

/-- Yes-instances, for an arbitrary alphabet and language. -/
def Yes (Sig : Finset ℕ) (L : Finset (List ℕ)) (D : Finset Fact) (k : ℕ) : Prop :=
  (∀ f ∈ D, f.2.1 ∈ Sig) ∧ ∃ C : Finset Fact, C ⊆ D ∧ ¬ Sat (D \ C) L ∧ C.card ≤ k

theorem isYes_iff (P : Param) (I : Instance) : IsYes P I ↔ Yes P.alphabet P.lang I.db I.k := by
  simp only [IsYes, IsContingencySet, Yes, satisfies_iff]
  constructor
  · rintro ⟨h1, C, ⟨h2, h3⟩, h4⟩
    exact ⟨h1, C, h2, h3, h4⟩
  · rintro ⟨h1, C, h2, h3, h4⟩
    exact ⟨h1, C, ⟨h2, h3⟩, h4⟩

/-! ### Reversal -/

/-- Reversing a fact. -/
def revF (f : Fact) : Fact := (f.2.2, f.2.1, f.1)

@[simp] theorem revF_revF (f : Fact) : revF (revF f) = f := rfl

theorem revF_injective : Function.Injective revF :=
  fun f g h => by rw [← revF_revF f, h, revF_revF]

/-- Reversing a walk. -/
def revW (W : List Fact) : List Fact := (W.map revF).reverse

@[simp] theorem revW_revW (W : List Fact) : revW (revW W) = W := by
  simp [revW, List.map_reverse, Function.comp_def]

@[simp] theorem lbl_revW (W : List Fact) : lbl (revW W) = (lbl W).reverse := by
  simp [revW, lbl, revF, List.map_reverse, Function.comp_def]

@[simp] theorem mem_revW {W : List Fact} {f : Fact} : f ∈ revW W ↔ revF f ∈ W := by
  simp only [revW, List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨g, hg, rfl⟩
    simpa using hg
  · intro h
    exact ⟨revF f, h, rfl⟩

theorem IsW.revW {W : List Fact} (h : IsW W) : IsW (revW W) := by
  induction W with
  | nil => simp [Res.revW]
  | cons f W ih =>
    have h' : Res.revW (f :: W) = Res.revW W ++ [revF f] := by simp [Res.revW]
    rw [h', isW_append]
    refine ⟨ih h.tail, by simp, ?_⟩
    intro g hg g' hg'
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hg'
    subst hg'
    cases W with
    | nil => simp [Res.revW] at hg
    | cons f' W =>
      have : (Res.revW (f' :: W)).getLast? = some (revF f') := by
        simp [Res.revW, List.getLast?_reverse]
      rw [this] at hg
      simp only [Option.mem_def, Option.some.injEq] at hg
      subst hg
      simp only [isW_cons_cons] at h
      simp [revF, h.1]

theorem isW_revW_iff (W : List Fact) : IsW (revW W) ↔ IsW W :=
  ⟨fun h => by simpa using h.revW, fun h => h.revW⟩

/-- The reversed language. -/
def revL (L : Finset (List ℕ)) : Finset (List ℕ) := L.image List.reverse

theorem mem_revL {L : Finset (List ℕ)} {w : List ℕ} : w ∈ revL L ↔ w.reverse ∈ L := by
  simp only [revL, Finset.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    simpa using hv
  · intro h
    exact ⟨w.reverse, h, by simp⟩

theorem sat_image_revF (D : Finset Fact) (L : Finset (List ℕ)) :
    Sat (D.image revF) L ↔ Sat D (revL L) := by
  constructor
  · rintro ⟨W, h1, h2, h3⟩
    refine ⟨revW W, h1.revW, fun f hf => ?_, ?_⟩
    · have := h2 _ (mem_revW.1 hf)
      simp only [Finset.mem_image] at this
      obtain ⟨g, hg, hgf⟩ := this
      rw [← revF_injective hgf]
      exact hg
    · rw [mem_revL, lbl_revW, List.reverse_reverse]
      exact h3
  · rintro ⟨W, h1, h2, h3⟩
    refine ⟨revW W, h1.revW, fun f hf => ?_, ?_⟩
    · have := h2 _ (mem_revW.1 hf)
      simp only [Finset.mem_image]
      exact ⟨revF f, this, by simp⟩
    · rw [mem_revL] at h3
      rw [lbl_revW]
      exact h3

theorem image_revF_sdiff (D C : Finset Fact) :
    D.image revF \ C.image revF = (D \ C).image revF :=
  (Finset.image_sdiff D C revF_injective).symm

theorem yes_image_revF (Sig : Finset ℕ) (L : Finset (List ℕ)) (D : Finset Fact) (k : ℕ) :
    Yes Sig L (D.image revF) k ↔ Yes Sig (revL L) D k := by
  simp only [Yes]
  apply and_congr
  · constructor
    · intro h f hf
      exact h (revF f) (Finset.mem_image_of_mem _ hf)
    · intro h f hf
      simp only [Finset.mem_image] at hf
      obtain ⟨g, hg, rfl⟩ := hf
      exact h g hg
  constructor
  · rintro ⟨C, h1, h2, h3⟩
    refine ⟨C.image revF, ?_, ?_, ?_⟩
    · intro f hf
      simp only [Finset.mem_image] at hf
      obtain ⟨g, hg, rfl⟩ := hf
      have := h1 hg
      simp only [Finset.mem_image] at this
      obtain ⟨g', hg', rfl⟩ := this
      simpa using hg'
    · rw [← sat_image_revF]
      intro h
      apply h2
      have e : (D \ C.image revF).image revF = D.image revF \ C := by
        rw [← image_revF_sdiff]
        congr 1
        ext f
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨g, ⟨g', hg', rfl⟩, rfl⟩
          simpa using hg'
        · intro hf
          exact ⟨revF f, ⟨f, hf, rfl⟩, by simp⟩
      rwa [e] at h
    · exact (Finset.card_image_le).trans h3
  · rintro ⟨C, h1, h2, h3⟩
    refine ⟨C.image revF, Finset.image_subset_image h1, ?_, ?_⟩
    · rw [image_revF_sdiff, sat_image_revF]
      exact h2
    · exact (Finset.card_image_le).trans h3

end Res
