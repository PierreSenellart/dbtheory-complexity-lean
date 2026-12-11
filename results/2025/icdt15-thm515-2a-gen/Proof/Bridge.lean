import Proof.Reader

/-!
# The read instance of a well-formed structure

The instance read from a finite well-formed structure, described through the
relations of the structure: its examples, their facts and tuples, and the
product semantics of `Proof.Semantics` restated on the structure.
-/

set_option linter.unusedSectionVars false

namespace Gen

open FirstOrder Language Structure Spec Problem
open Classical

section Components

variable {A : Type} [Spec.L.Structure A] [Fintype A]

noncomputable def atomS (f : A) : Atom := atomOf (classRel A) (UA A) f
noncomputable def exS (els : List A) (e : A) : DataExample := exOf (classRel A) (UA A) els e
noncomputable def symN (f : A) : ℕ := symName (classRel A) (UA A) f

def aT (f : A) : A → A → Prop := fun p x => SArg f p x
def tT (e : A) : A → A → Prop := fun p x => STup e p x

/-- The positions of the arguments of `f`. -/
noncomputable def argSet (f : A) : Finset A := tS (aT f)
/-- The name of the argument of `f` at position `p`. -/
noncomputable def argN (f p : A) : ℕ := tN (aT f) p
/-- The positions of the tuple of `e`. -/
noncomputable def tupSet (e : A) : Finset A := tS (tT e)
/-- The name of the entry of the tuple of `e` at position `p`. -/
noncomputable def tupN (e p : A) : ℕ := tN (tT e) p

theorem hb_arg (f : A) : ∀ p x, classRel A cgArg ![f, p, x] = true ↔ aT f p x :=
  fun _ _ => classRel_true _ _

theorem hb_tup (e : A) : ∀ p x, classRel A cgTup ![e, p, x] = true ↔ tT e p x :=
  fun _ _ => classRel_true _ _

theorem atomS_rel (f : A) : (atomS f).rel = symN f := rfl

theorem atomS_args (f : A) :
    (atomS f).args = tRead (classRel A) (UA A) (fun p x => classRel A cgArg ![f, p, x]) := rfl

theorem exS_tuple (els : List A) (e : A) :
    (exS els e).tuple = tRead (classRel A) (UA A) (fun p x => classRel A cgTup ![e, p, x]) := rfl

theorem mem_facts_exS (els : List A) (hc : ∀ x, x ∈ els) (e : A) (a : Atom) :
    a ∈ (exS els e).facts ↔ ∃ f, SFactOf f e ∧ atomS f = a := by
  simp only [exS, exOf, exRead, List.mem_map, List.mem_filter, classRel_true]
  constructor
  · rintro ⟨f, ⟨-, hf⟩, rfl⟩; exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩; exact ⟨f, ⟨hc f, hf⟩, rfl⟩

theorem readWith_eq (els : List A) (hn : els.Nodup) (hc : ∀ x, x ∈ els) :
    readWith (classRel A) els = build (classRel A) (UA A) els := by
  unfold readWith; rw [coe_eq_univ hn hc]

theorem mem_pos_build (els : List A) (hc : ∀ x, x ∈ els) (d : DataExample) :
    d ∈ (build (classRel A) (UA A) els).pos ↔ ∃ y, SPosEx y ∧ exS els y = d := by
  simp only [build, List.mem_map, List.mem_filter, classRel_true]
  constructor
  · rintro ⟨y, ⟨-, hy⟩, rfl⟩; exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, ⟨hc y, hy⟩, rfl⟩

theorem mem_neg_build (els : List A) (hc : ∀ x, x ∈ els) (d : DataExample) :
    d ∈ (build (classRel A) (UA A) els).neg ↔ ∃ y, SNegEx y ∧ exS els y = d := by
  simp only [build, List.mem_map, List.mem_filter, classRel_true]
  constructor
  · rintro ⟨y, ⟨-, hy⟩, rfl⟩; exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, ⟨hc y, hy⟩, rfl⟩

variable (hw : WF A)
include hw

theorem goodT_arg (f : A) : GoodT (aT f) :=
  ⟨hw.arg_pos f, hw.arg_fun f, hw.arg_init f⟩

theorem goodT_tup (e : A) : GoodT (tT e) :=
  ⟨hw.tup_pos e, hw.tup_fun e, hw.tup_init e⟩

theorem symN_eq {f s : A} (h : SSym f s) : symN f = nm s := by
  unfold symN symName
  rw [← sum_filter_unique (fun t => SSym f t) nm h (fun t ht => hw.sym_fun f t s ht h),
    Finset.sum_eq_multiset_sum, Finset.filter_val]
  congr 2

theorem query_build (els : List A) {q0 : A} (hq0 : SQry q0) :
    (build (classRel A) (UA A) els).query = ⟨(exS els q0).tuple, (exS els q0).facts⟩ := by
  have huniq : ∀ d, SQry d → d = q0 := by
    obtain ⟨e, he, hu⟩ := hw.qry_ex
    intro d hd; rw [hu d hd, hu q0 hq0]
  have hF : (fun f => mAny (UA A) fun e => classRel A cgQuery ![e] && classRel A cgFactOf ![f, e])
      = fun f => classRel A cgFactOf ![f, q0] := by
    funext f
    rw [Bool.eq_iff_iff, mAny_iff]
    simp only [Finset.mem_val, Finset.mem_univ, true_and, Bool.and_eq_true, classRel_true]
    exact ⟨fun ⟨e, he, h⟩ => huniq e he ▸ h, fun h => ⟨q0, hq0, h⟩⟩
  have hT : (fun p x => mAny (UA A) fun e => classRel A cgQuery ![e] && classRel A cgTup ![e, p, x])
      = fun p x => classRel A cgTup ![q0, p, x] := by
    funext p x
    rw [Bool.eq_iff_iff, mAny_iff]
    simp only [Finset.mem_val, Finset.mem_univ, true_and, Bool.and_eq_true, classRel_true]
    exact ⟨fun ⟨e, he, h⟩ => huniq e he ▸ h, fun h => ⟨q0, hq0, h⟩⟩
  simp only [build, queryOf, exS, exOf]
  rw [hF, hT]

theorem atomS_eq_iff (f g : A) {s : A} (hs : SSym f s) {t : A} (ht : SSym g t) :
    atomS f = atomS g ↔ nm s = nm t ∧ argSet f = argSet g ∧ ∀ p ∈ argSet f, argN f p = argN g p := by
  have : atomS f = atomS g ↔ symN f = symN g ∧ (atomS f).args = (atomS g).args := by
    constructor
    · intro h; exact ⟨congrArg Atom.rel h, congrArg Atom.args h⟩
    · intro ⟨h1, h2⟩
      change (⟨_, _⟩ : Atom) = ⟨_, _⟩
      exact Atom.mk.injEq _ _ _ _ ▸ ⟨h1, h2⟩
  rw [this, symN_eq hw hs, symN_eq hw ht, atomS_args, atomS_args,
    tRead_eq_tRead_iff hw _ _ _ _ (hb_arg f) (hb_arg g) (goodT_arg hw f) (goodT_arg hw g)]
  rfl

end Components

section TList

variable {A : Type} [Spec.L.Structure A] [Fintype A] (hw : WF A)
include hw

theorem mem_tRead (Tb : A → A → Bool) (T : A → A → Prop) (hTb : ∀ p x, Tb p x = true ↔ T p x)
    (hT : GoodT T) (n : ℕ) :
    n ∈ tRead (classRel A) (UA A) Tb ↔ ∃ p ∈ tS T, tN T p = n := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨k, hk⟩
    have hk' : k < (tS T).card := by
      rw [← tRead_length Tb T hTb]; exact (List.getElem?_eq_some_iff.mp hk).1
    obtain ⟨p, hp, rfl⟩ := exists_rk hw hT hk'
    rw [tRead_get hw Tb T hTb hT hp] at hk
    exact ⟨p, hp, Option.some.inj hk⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨rk p, tRead_get hw Tb T hTb hT hp⟩

theorem nodup_tRead (Tb : A → A → Bool) (T : A → A → Prop) (hTb : ∀ p x, Tb p x = true ↔ T p x)
    (hT : GoodT T) :
    (tRead (classRel A) (UA A) Tb).Nodup ↔
      ∀ p ∈ tS T, ∀ p' ∈ tS T, tN T p = tN T p' → p = p' := by
  constructor
  · intro hnd p hp p' hp' he
    have h1 := tRead_get hw Tb T hTb hT hp
    have h2 := tRead_get hw Tb T hTb hT hp'
    have hlt : rk p < (tRead (classRel A) (UA A) Tb).length := by
      rw [tRead_length Tb T hTb]; exact rk_lt_card hw hT hp
    have := (List.Nodup.getElem?_inj (j := rk p') hlt hnd).mp (by rw [h1, h2, he])
    obtain ⟨x, hx⟩ := mem_tS.mp hp
    obtain ⟨y, hy⟩ := mem_tS.mp hp'
    exact rk_inj hw (hT.pos _ _ hx) (hT.pos _ _ hy) this
  · intro hinj
    rw [List.nodup_iff_getElem?_ne_getElem?]
    intro i j hij hj he
    rw [tRead_length Tb T hTb] at hj
    obtain ⟨p, hp, rfl⟩ := exists_rk hw hT (hij.trans hj)
    obtain ⟨p', hp', rfl⟩ := exists_rk hw hT hj
    rw [tRead_get hw Tb T hTb hT hp, tRead_get hw Tb T hTb hT hp'] at he
    rw [hinj p hp p' hp' (Option.some.inj he)] at hij
    exact lt_irrefl _ hij

end TList

section Struct

variable {A : Type} [Spec.L.Structure A] [Fintype A]

variable (A) in
/-- The factors of the product: the query and the positive examples. -/
abbrev Ix : Type := {i : A // SQry i ∨ SPosEx i}

noncomputable instance : Fintype (Ix A) := Subtype.fintype _

/-- A choice of a fact per factor, all with the same symbol and arity. -/
def ValidS (F : Ix A → A) : Prop :=
  (∀ i, SFactOf (F i) i.1) ∧ ∀ i j, symN (F i) = symN (F j) ∧ argSet (F i) = argSet (F j)

/-- The product element at position `p` of a choice. -/
noncomputable def colS (F : Ix A → A) (p : A) : Ix A → ℕ := fun i => argN (F i) p

/-- The product element at position `p` of the tuples. -/
noncomputable def tcolS (p : A) : Ix A → ℕ := fun i => tupN i.1 p

/-- `h` is a homomorphism from the product to the example `e`. -/
def PHs (q0 e : A) (h : (Ix A → ℕ) → ℕ) : Prop :=
  (∀ F, ValidS F → ∀ i, ∃ g, SFactOf g e ∧ symN g = symN (F i) ∧ argSet g = argSet (F i) ∧
      ∀ p ∈ argSet (F i), argN g p = h (colS F p)) ∧
    tupSet e = tupSet q0 ∧ ∀ p ∈ tupSet q0, tupN e p = h (tcolS p)

/-- Condition (a), on the structure. -/
def CondAs (q0 : A) : Prop :=
  ∀ p ∈ tupSet q0, ∃ F : Ix A → A, ValidS F ∧ ∃ p', (∀ i, p' ∈ argSet (F i)) ∧ colS F p' = tcolS p

/-- Being an example: the query, a positive or a negative example. -/
def ExS (e : A) : Prop := SQry e ∨ SPosEx e ∨ SNegEx e

/-- The well-formedness of the read instance, on the structure. -/
def WFs (q0 : A) : Prop :=
  (∀ p ∈ tupSet q0, ∃ f, SFactOf f q0 ∧ ∃ p' ∈ argSet f, argN f p' = tupN q0 p) ∧
  (∀ p ∈ tupSet q0, ∀ p' ∈ tupSet q0, tupN q0 p = tupN q0 p' → p = p') ∧
  (∀ f e g e' : A, ExS e → SFactOf f e → ExS e' → SFactOf g e' → symN f = symN g →
    argSet f = argSet g) ∧
  (∀ e, SPosEx e ∨ SNegEx e → tupSet e = tupSet q0)

end Struct

section ListLemmas

variable {A : Type} [Spec.L.Structure A] [Fintype A] (hw : WF A)
include hw

theorem tRead_eq_map {β : Type} (Tb : A → A → Bool) (T T' : A → A → Prop)
    (hTb : ∀ p x, Tb p x = true ↔ T p x) (hT : GoodT T) (hT' : GoodT T')
    (l : List β) (v : A → β) (h : β → ℕ) (hl : l.length = (tS T').card)
    (hget : ∀ p ∈ tS T', l[rk p]? = some (v p)) :
    tRead (classRel A) (UA A) Tb = l.map h ↔ tS T = tS T' ∧ ∀ p ∈ tS T', tN T p = h (v p) := by
  rw [tRead_eq_iff hw Tb T hTb hT, List.length_map, hl]
  constructor
  · rintro ⟨hcard, hg⟩
    have hS := tS_eq_of_card hw hT hT' hcard
    refine ⟨hS, fun p hp => ?_⟩
    have := hg p (hS ▸ hp)
    rw [List.getElem?_map, hget p hp, Option.map_some] at this
    exact (Option.some.inj this).symm
  · rintro ⟨hS, hN⟩
    refine ⟨by rw [hS], fun p hp => ?_⟩
    rw [hS] at hp
    rw [List.getElem?_map, hget p hp, Option.map_some, hN p hp]

theorem lt_card_iff_rk {T : A → A → Prop} (hT : GoodT T) {P : ℕ → Prop} :
    (∀ j < (tS T).card, P j) ↔ ∀ p ∈ tS T, P (rk p) := by
  constructor
  · intro h p hp; exact h _ (rk_lt_card hw hT hp)
  · intro h j hj
    obtain ⟨p, hp, rfl⟩ := exists_rk hw hT hj
    exact h p hp

theorem card_eq_iff {T T' : A → A → Prop} (hT : GoodT T) (hT' : GoodT T') :
    (tS T).card = (tS T').card ↔ tS T = tS T' :=
  ⟨tS_eq_of_card hw hT hT', fun h => by rw [h]⟩

end ListLemmas

section Main

variable {A : Type} [Spec.L.Structure A] [Fintype A] (hw : WF A) {q0 : A} (hq0 : SQry q0)
  (els : List A) (hc : ∀ x, x ∈ els)

include hw hq0

theorem qry_unique {d : A} (hd : SQry d) : d = q0 := by
  obtain ⟨e, he, hu⟩ := hw.qry_ex
  rw [hu d hd, hu q0 hq0]

theorem exS_rel {f e : A} (hf : SFactOf f e) : ∃ s, SSym f s ∧ symN f = nm s := by
  obtain ⟨s, hs⟩ := hw.sym_ex f e hf
  exact ⟨s, hs, symN_eq hw hs⟩

include hc

theorem mem_allAtoms (α : Atom) :
    α ∈ (build (classRel A) (UA A) els).allAtoms ↔ ∃ f e : A, ExS e ∧ SFactOf f e ∧ atomS f = α := by
  simp only [Instance.allAtoms, List.mem_append, List.mem_flatMap]
  rw [query_build hw els hq0]
  constructor
  · rintro (h | ⟨d, hd, hα⟩)
    · obtain ⟨f, hf, rfl⟩ := (mem_facts_exS els hc q0 α).mp h
      exact ⟨f, q0, Or.inl hq0, hf, rfl⟩
    · rcases hd with hd | hd
      · obtain ⟨y, hy, rfl⟩ := (mem_pos_build els hc d).mp hd
        obtain ⟨f, hf, rfl⟩ := (mem_facts_exS els hc y α).mp hα
        exact ⟨f, y, Or.inr (Or.inl hy), hf, rfl⟩
      · obtain ⟨y, hy, rfl⟩ := (mem_neg_build els hc d).mp hd
        obtain ⟨f, hf, rfl⟩ := (mem_facts_exS els hc y α).mp hα
        exact ⟨f, y, Or.inr (Or.inr hy), hf, rfl⟩
  · rintro ⟨f, e, he, hf, rfl⟩
    rcases he with he | he | he
    · rw [qry_unique hw hq0 he] at hf
      exact Or.inl ((mem_facts_exS els hc q0 _).mpr ⟨f, hf, rfl⟩)
    · exact Or.inr ⟨exS els e, Or.inl ((mem_pos_build els hc _).mpr ⟨e, he, rfl⟩),
        (mem_facts_exS els hc e _).mpr ⟨f, hf, rfl⟩⟩
    · exact Or.inr ⟨exS els e, Or.inr ((mem_neg_build els hc _).mpr ⟨e, he, rfl⟩),
        (mem_facts_exS els hc e _).mpr ⟨f, hf, rfl⟩⟩

theorem args_length (f : A) : (atomS f).args.length = (argSet f).card :=
  tRead_length _ _ (hb_arg f)

theorem tuple_length (e : A) : (exS els e).tuple.length = (tupSet e).card :=
  tRead_length _ _ (hb_tup e)

theorem wellFormed_iff : (build (classRel A) (UA A) els).WellFormed ↔ WFs q0 := by
  unfold Instance.WellFormed WFs CQ.Safe
  rw [query_build hw els hq0]
  dsimp only
  apply and_congr
  · -- safety
    constructor
    · intro h p hp
      obtain ⟨α, hα, hx⟩ := h (tupN q0 p) ((mem_tRead hw _ _ (hb_tup q0) (goodT_tup hw q0) _).mpr
        ⟨p, hp, rfl⟩)
      obtain ⟨f, hf, rfl⟩ := (mem_facts_exS els hc q0 α).mp hα
      obtain ⟨p', hp', he⟩ := (mem_tRead hw _ _ (hb_arg f) (goodT_arg hw f) _).mp hx
      exact ⟨f, hf, p', hp', he⟩
    · intro h x hx
      obtain ⟨p, hp, rfl⟩ := (mem_tRead hw _ _ (hb_tup q0) (goodT_tup hw q0) _).mp hx
      obtain ⟨f, hf, p', hp', he⟩ := h p hp
      exact ⟨atomS f, (mem_facts_exS els hc q0 _).mpr ⟨f, hf, rfl⟩,
        (mem_tRead hw _ _ (hb_arg f) (goodT_arg hw f) _).mpr ⟨p', hp', he⟩⟩
  apply and_congr
  · exact nodup_tRead hw _ _ (hb_tup q0) (goodT_tup hw q0)
  apply and_congr
  · constructor
    · intro h f e g e' he hf he' hg hs
      have := h (atomS f) ((mem_allAtoms hw hq0 els hc _).mpr ⟨f, e, he, hf, rfl⟩)
        (atomS g) ((mem_allAtoms hw hq0 els hc _).mpr ⟨g, e', he', hg, rfl⟩) hs
      rw [args_length hw hq0 els hc, args_length hw hq0 els hc] at this
      exact (card_eq_iff hw (goodT_arg hw f) (goodT_arg hw g)).mp this
    · intro h α hα β hβ hs
      obtain ⟨f, e, he, hf, rfl⟩ := (mem_allAtoms hw hq0 els hc _).mp hα
      obtain ⟨g, e', he', hg, rfl⟩ := (mem_allAtoms hw hq0 els hc _).mp hβ
      rw [args_length hw hq0 els hc, args_length hw hq0 els hc]
      exact congrArg Finset.card (h f e g e' he hf he' hg hs)
  · constructor
    · intro h e he
      have hd : exS els e ∈ (build (classRel A) (UA A) els).pos ++
          (build (classRel A) (UA A) els).neg := by
        rcases he with he | he
        · exact List.mem_append_left _ ((mem_pos_build els hc _).mpr ⟨e, he, rfl⟩)
        · exact List.mem_append_right _ ((mem_neg_build els hc _).mpr ⟨e, he, rfl⟩)
      have := h _ hd
      rw [tuple_length hw hq0 els hc] at this
      rw [tuple_length hw hq0 els hc] at this
      exact (card_eq_iff hw (goodT_tup hw e) (goodT_tup hw q0)).mp this
    · intro h d hd
      rw [tuple_length hw hq0 els hc]
      rcases List.mem_append.mp hd with hd | hd
      · obtain ⟨y, hy, rfl⟩ := (mem_pos_build els hc d).mp hd
        rw [tuple_length hw hq0 els hc, h y (Or.inl hy)]
      · obtain ⟨y, hy, rfl⟩ := (mem_neg_build els hc d).mp hd
        rw [tuple_length hw hq0 els hc, h y (Or.inr hy)]

end Main

section Prod

variable {A : Type} [Spec.L.Structure A] [Fintype A]

/-- The family of factors. -/
noncomputable def exI (els : List A) : Ix A → DataExample := fun i => exS els i.1

/-- The index of the query. -/
def i0 {q0 : A} (hq0 : SQry q0) : Ix A := ⟨q0, Or.inl hq0⟩

variable (hw : WF A) {q0 : A} (hq0 : SQry q0) (els : List A) (hc : ∀ x, x ∈ els)

include hc in
theorem choice_of_valid {c : Ix A → Atom} (hc' : ∀ i, c i ∈ (exI els i).facts) :
    ∃ F : Ix A → A, (∀ i, SFactOf (F i) i.1) ∧ c = fun i => atomS (F i) := by
  have := fun i : Ix A => (mem_facts_exS els hc i.1 (c i)).mp (hc' i)
  choose F hF1 hF2 using this
  exact ⟨F, hF1, funext fun i => (hF2 i).symm⟩

include hw hq0 hc

theorem valid_iff (F : Ix A → A) (hF : ∀ i, SFactOf (F i) i.1) :
    Valid (exI els) (i0 hq0) (fun i => atomS (F i)) ↔ ValidS F := by
  unfold Valid ValidS
  have hm : ∀ i, atomS (F i) ∈ (exI els i).facts :=
    fun i => (mem_facts_exS els hc i.1 _).mpr ⟨F i, hF i, rfl⟩
  simp only [hm, implies_true, true_and, hF, atomS_rel, args_length hw hq0 els hc]
  constructor
  · intro h i j
    obtain ⟨h1, h2⟩ := h i
    obtain ⟨h3, h4⟩ := h j
    refine ⟨h1.trans h3.symm, ?_⟩
    have e2 : argSet (F i) = argSet (F (i0 hq0)) :=
      (card_eq_iff hw (goodT_arg hw _) (goodT_arg hw _)).mp h2
    have e4 : argSet (F j) = argSet (F (i0 hq0)) :=
      (card_eq_iff hw (goodT_arg hw _) (goodT_arg hw _)).mp h4
    rw [e2, e4]
  · intro h i
    exact ⟨(h i _).1, by rw [(h i _).2]⟩

theorem col_eq {F : Ix A → A} (hF : ValidS F) {p : A} (hp : p ∈ argSet (F (i0 hq0))) :
    col (fun i => atomS (F i)) (rk p) = colS F p := by
  funext i
  have hp' : p ∈ argSet (F i) := by rw [(hF.2 i (i0 hq0)).2]; exact hp
  simp only [col, colS, List.getD_eq_getElem?_getD, atomS_args]
  rw [tRead_get hw _ _ (hb_arg (F i)) (goodT_arg hw _) hp']
  rfl

theorem cols_spec {F : Ix A → A} (hF : ValidS F) :
    (cols (i0 hq0) (fun i => atomS (F i))).length = (argSet (F (i0 hq0))).card ∧
      ∀ p ∈ argSet (F (i0 hq0)), (cols (i0 hq0) (fun i => atomS (F i)))[rk p]? = some (colS F p) := by
  refine ⟨by rw [length_cols, args_length hw hq0 els hc], fun p hp => ?_⟩
  have hlt : rk p < (atomS (F (i0 hq0))).args.length := by
    rw [args_length hw hq0 els hc]; exact rk_lt_card hw (goodT_arg hw _) hp
  simp only [cols, List.getElem?_map, List.getElem?_range hlt, Option.map_some]
  rw [col_eq hw hq0 els hc hF hp]

theorem tcol_eq (hWF : WFs q0) {p : A} (hp : p ∈ tupSet q0) :
    tcol (exI els) (rk p) = tcolS p := by
  funext i
  have hp' : p ∈ tupSet i.1 := by
    rcases i.2 with h | h
    · rw [qry_unique hw hq0 h]; exact hp
    · rw [hWF.2.2.2 i.1 (Or.inl h)]; exact hp
  simp only [tcol, tcolS, exI, List.getD_eq_getElem?_getD, exS_tuple]
  rw [tRead_get hw _ _ (hb_tup i.1) (goodT_tup hw _) hp']
  rfl

theorem tcols_spec (hWF : WFs q0) :
    (tcols (exI els) (i0 hq0)).length = (tupSet q0).card ∧
      ∀ p ∈ tupSet q0, (tcols (exI els) (i0 hq0))[rk p]? = some (tcolS p) := by
  refine ⟨by simp [tcols, exI, i0, tuple_length hw hq0 els hc], fun p hp => ?_⟩
  have hlt : rk p < (exI els (i0 hq0)).tuple.length := by
    simp only [exI, i0]; rw [tuple_length hw hq0 els hc]; exact rk_lt_card hw (goodT_tup hw _) hp
  simp only [tcols, List.getElem?_map, List.getElem?_range hlt, Option.map_some]
  rw [tcol_eq hw hq0 els hc hWF hp]

theorem prodFact_iff {F : Ix A → A} (hF : ValidS F) (e : A) (h : (Ix A → ℕ) → ℕ) :
    (⟨symN (F (i0 hq0)), (cols (i0 hq0) (fun i => atomS (F i))).map h⟩ : Atom) ∈ (exS els e).facts ↔
      ∃ g, SFactOf g e ∧ symN g = symN (F (i0 hq0)) ∧ argSet g = argSet (F (i0 hq0)) ∧
        ∀ p ∈ argSet (F (i0 hq0)), argN g p = h (colS F p) := by
  rw [mem_facts_exS els hc]
  obtain ⟨hl, hget⟩ := cols_spec hw hq0 els hc hF
  apply exists_congr
  intro g
  apply and_congr_right
  intro _
  have : atomS g = ⟨symN (F (i0 hq0)), (cols (i0 hq0) (fun i => atomS (F i))).map h⟩ ↔
      symN g = symN (F (i0 hq0)) ∧ (atomS g).args = (cols (i0 hq0) (fun i => atomS (F i))).map h := by
    constructor
    · intro h; exact ⟨congrArg Atom.rel h, congrArg Atom.args h⟩
    · intro ⟨h1, h2⟩
      change (⟨_, _⟩ : Atom) = ⟨_, _⟩
      exact Atom.mk.injEq _ _ _ _ ▸ ⟨h1, h2⟩
  rw [this, atomS_args, tRead_eq_map hw _ (aT g) (aT (F (i0 hq0))) (hb_arg g) (goodT_arg hw g)
    (goodT_arg hw _) _ (colS F) h hl hget]
  rfl

theorem prodHom_iff (hWF : WFs q0) (e : A) (h : (Ix A → ℕ) → ℕ) :
    ProdHom (exI els) (i0 hq0) h (exS els e) ↔ PHs q0 e h := by
  unfold ProdHom PHs
  apply and_congr
  · constructor
    · intro H F hF i
      have hF' : ∀ i, SFactOf (F i) i.1 := hF.1
      have := H _ ((valid_iff hw hq0 els hc F hF').mpr hF)
      obtain ⟨g, hg, h1, h2, h3⟩ := (prodFact_iff hw hq0 els hc hF e h).mp this
      refine ⟨g, hg, ?_, ?_, ?_⟩
      · rw [h1, (hF.2 _ i).1]
      · rw [h2, (hF.2 _ i).2]
      · rw [← (hF.2 _ i).2]; exact h3
    · intro H c hcv
      obtain ⟨F, hF, rfl⟩ := choice_of_valid els hc hcv.1
      have hV := (valid_iff hw hq0 els hc F hF).mp hcv
      exact (prodFact_iff hw hq0 els hc hV e h).mpr (H F hV (i0 hq0))
  · obtain ⟨hl, hget⟩ := tcols_spec hw hq0 els hc hWF
    rw [eq_comm, exS_tuple, tRead_eq_map hw _ (tT e) (tT q0) (hb_tup e) (goodT_tup hw e)
      (goodT_tup hw q0) _ tcolS h hl hget]
    rfl

theorem condA_iff (hWF : WFs q0) : CondA (exI els) (i0 hq0) ↔ CondAs q0 := by
  unfold CondA CondAs
  have hlen : (exI els (i0 hq0)).tuple.length = (tupSet q0).card := tuple_length hw hq0 els hc q0
  rw [hlen]
  refine (lt_card_iff_rk hw (goodT_tup hw q0) (P := fun j => ∃ c, Valid (exI els) (i0 hq0) c ∧
    ∃ p < (c (i0 hq0)).args.length, col c p = tcol (exI els) j)).trans ?_
  apply forall₂_congr
  intro p hp
  rw [tcol_eq hw hq0 els hc hWF hp]
  constructor
  · rintro ⟨c, hcv, k, hk, hck⟩
    obtain ⟨F, hF, rfl⟩ := choice_of_valid els hc hcv.1
    have hV := (valid_iff hw hq0 els hc F hF).mp hcv
    rw [args_length hw hq0 els hc] at hk
    obtain ⟨p', hp', rfl⟩ := exists_rk hw (goodT_arg hw _) hk
    refine ⟨F, hV, p', fun i => ?_, ?_⟩
    · rw [(hV.2 i (i0 hq0)).2]; exact hp'
    · rw [← col_eq hw hq0 els hc hV hp']; exact hck
  · rintro ⟨F, hV, p', hp', hck⟩
    refine ⟨_, (valid_iff hw hq0 els hc F hV.1).mpr hV, rk p', ?_, ?_⟩
    · rw [args_length hw hq0 els hc]; exact rk_lt_card hw (goodT_arg hw _) (hp' _)
    · rw [col_eq hw hq0 els hc hV (hp' _)]; exact hck

end Prod

section Final

variable {A : Type} [Spec.L.Structure A] [Fintype A] (hw : WF A) {q0 : A} (hq0 : SQry q0)
include hw hq0

/-- **The bridge**: on a finite well-formed structure, the problem holds iff the
read instance is well formed, condition (a) holds, and the product maps to no
negative example – all stated on the structure. -/
theorem holds_iff : Spec.Holds A ↔
    WFs q0 ∧ CondAs q0 ∧ ∀ e, SNegEx e → ¬ ∃ h, PHs q0 e h := by
  let els : List A := (Finset.univ : Finset A).toList
  have hn : els.Nodup := Finset.nodup_toList _
  have hc : ∀ x, x ∈ els := fun x => Finset.mem_toList.mpr (Finset.mem_univ x)
  have hH : Spec.Holds A ↔ IsYes (readWith (classRel A) els) := by
    constructor
    · rintro ⟨els', hn', hc', hy⟩
      exact (readWith_instEq (classRel A) hn' hn hc' hc).isYes hy
    · intro hy; exact ⟨els, hn, hc, hy⟩
  rw [hH, readWith_eq els hn hc, isYes_iff, wellFormed_iff hw hq0 els hc]
  apply and_congr_right
  intro hWF
  have hwr := (wellFormed_iff hw hq0 els hc).mpr hWF
  have h0 : exI els (i0 hq0) = qex (build (classRel A) (UA A) els).query := by
    rw [query_build hw els hq0]; rfl
  have hcov : ∀ i, exI els i = qex (build (classRel A) (UA A) els).query ∨
      exI els i ∈ (build (classRel A) (UA A) els).pos := by
    intro i
    rcases i.2 with h | h
    · left
      rw [← h0]
      simp only [exI, i0]
      rw [qry_unique hw hq0 h]
    · exact Or.inr ((mem_pos_build els hc _).mpr ⟨i.1, h, rfl⟩)
  have hcov' : ∀ e ∈ (build (classRel A) (UA A) els).pos, ∃ i, exI els i = e := by
    intro e he
    obtain ⟨y, hy, rfl⟩ := (mem_pos_build els hc e).mp he
    exact ⟨⟨y, Or.inr hy⟩, rfl⟩
  rw [exists_fit_iff (exI els) (i0 hq0) _ hwr h0 hcov hcov', condA_iff hw hq0 els hc hWF]
  apply and_congr_right
  intro _
  constructor
  · intro H e he
    have := H _ ((mem_neg_build els hc _).mpr ⟨e, he, rfl⟩)
    simpa only [prodHom_iff hw hq0 els hc hWF] using this
  · intro H d hd
    obtain ⟨e, he, rfl⟩ := (mem_neg_build els hc d).mp hd
    simpa only [prodHom_iff hw hq0 els hc hWF] using H e he

end Final

end Gen
