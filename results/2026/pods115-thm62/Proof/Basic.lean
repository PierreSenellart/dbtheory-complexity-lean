import Proof.Interp

/-!
# Basic facts on the interpreted structure

Named elements, and the endpoints of the edges as functions.
-/

open FirstOrder Language Structure DescriptiveComplexity Spec

set_option linter.unusedSectionVars false

noncomputable section

namespace FNNRed

variable {A : Type} [Language.markedArcGraph.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

variable (A) in
/-- The least element. -/
noncomputable def m0 : A := (Finite.exists_min (id : A → A)).choose

theorem m0_le (a : A) : m0 A ≤ a := (Finite.exists_min (id : A → A)).choose_spec a

theorem ext_iff' {x y : M A} : x = y ↔ tg x = tg y ∧ co x = co y := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    exact Subtype.ext (Prod.ext h1 h2)

theorem single_co {w : Fin 2 → A} (h : domSem .single w) : w = fun _ => m0 A := by
  obtain ⟨h1, h2⟩ := h
  have h0 : w 0 = m0 A := le_antisymm (h2 _) (m0_le _)
  funext j
  fin_cases j
  · exact h0
  · simp [← h1, h0]

theorem diag_co {w : Fin 2 → A} (h : domSem .diag w) : w = fun _ => w 0 := by
  funext j
  fin_cases j
  · rfl
  · exact (h : w 0 = w 1).symm

/-- An element from its tag, coordinates and domain proof. -/
def mkPt (t : Tag) (w : Fin 2 → A) (h : domSem t.domK w) : M A :=
  ⟨(t, w), (dom_iff t w).mpr h⟩

@[simp] theorem tg_mkPt (t : Tag) (w : Fin 2 → A) (h : domSem t.domK w) :
    tg (mkPt t w h) = t := rfl

@[simp] theorem co_mkPt (t : Tag) (w : Fin 2 → A) (h : domSem t.domK w) :
    co (mkPt t w h) = w := rfl

theorem mkPt_eq_mkPt {t t' : Tag} {w w' : Fin 2 → A} {h : domSem t.domK w}
    {h' : domSem t'.domK w'} : mkPt t w h = mkPt t' w' h' ↔ t = t' ∧ w = w' :=
  ext_iff'

theorem single_dom : domSem (A := A) .single (fun _ => m0 A) := ⟨rfl, m0_le⟩

variable (A) in
/-- The input node. -/
def inpN : M A := mkPt .inp _ single_dom

variable (A) in
/-- The hidden node `H`. -/
def hidN : M A := mkPt .hid _ single_dom

variable (A) in
/-- The output node. -/
def outN : M A := mkPt .out _ single_dom

/-- The nodes `P v` (`q = false`) and `Q v` (`q = true`). -/
def pqN (q : Bool) (v : A) : M A := mkPt (.pq q) (fun _ => v) rfl

/-- A bit position. -/
def posN (v : A) : M A := mkPt .pos (fun _ => v) rfl

@[simp] theorem tg_posN (v : A) : tg (posN v) = .pos := rfl
@[simp] theorem co_posN (v : A) : co (posN v) = fun _ => v := rfl
@[simp] theorem tg_pqN (q : Bool) (v : A) : tg (pqN q v) = .pq q := rfl
@[simp] theorem co_pqN (q : Bool) (v : A) : co (pqN q v) = fun _ => v := rfl
@[simp] theorem tg_inpN : tg (inpN A) = .inp := rfl
@[simp] theorem tg_hidN : tg (hidN A) = .hid := rfl
@[simp] theorem tg_outN : tg (outN A) = .out := rfl
@[simp] theorem co_inpN : co (inpN A) = fun _ => m0 A := rfl
@[simp] theorem co_hidN : co (hidN A) = fun _ => m0 A := rfl
@[simp] theorem co_outN : co (outN A) = fun _ => m0 A := rfl

theorem eq_single {x : M A} (h : (tg x).domK = .single) :
    co x = fun _ => m0 A := by
  have := mem_dom x
  rw [h] at this
  exact single_co this

theorem eq_inpN {x : M A} (h : tg x = .inp) : x = inpN A :=
  ext_iff'.mpr ⟨h, eq_single (by rw [h]; rfl)⟩

theorem eq_hidN {x : M A} (h : tg x = .hid) : x = hidN A :=
  ext_iff'.mpr ⟨h, eq_single (by rw [h]; rfl)⟩

theorem eq_outN {x : M A} (h : tg x = .out) : x = outN A :=
  ext_iff'.mpr ⟨h, eq_single (by rw [h]; rfl)⟩

theorem eq_pqN {x : M A} {q : Bool} (h : tg x = .pq q) : x = pqN q (co x 0) := by
  refine ext_iff'.mpr ⟨h, ?_⟩
  have := mem_dom x
  rw [h] at this
  exact diag_co this

theorem eq_posN {x : M A} (h : tg x = .pos) : x = posN (co x 0) := by
  refine ext_iff'.mpr ⟨h, ?_⟩
  have := mem_dom x
  rw [h] at this
  exact diag_co this

/-! ### Endpoints -/

variable (A) in
/-- The coordinates of an endpoint selected from those of an edge. -/
def selCo : Sel → (Fin 2 → A) → (Fin 2 → A)
  | .any, _ => fun _ => m0 A
  | .same, w => w
  | .d0, w => fun _ => w 0
  | .d1, w => fun _ => w 1

variable (A) in
/-- The endpoint of an edge, as a tagged tuple. -/
def endPt (spec : Tag → Option (Tag × Sel)) (x : Tag × (Fin 2 → A)) :
    Option (Tag × (Fin 2 → A)) :=
  (spec x.1).map fun ts => (ts.1, selCo A ts.2 x.2)

/-- The specifications with the property that `any` only selects single nodes. -/
def GoodSpec (spec : Tag → Option (Tag × Sel)) : Prop :=
  ∀ t t' s, spec t = some (t', s) → s = .any → t'.domK = .single

theorem goodSpec_src : GoodSpec Tag.srcSpec := by
  intro t t' s h hs
  subst hs
  cases t <;> simp [Tag.srcSpec] at h <;> (try split at h) <;> (try simp at h) <;> subst h <;> rfl

theorem goodSpec_tgt : GoodSpec Tag.tgtSpec := by
  intro t t' s h hs
  subst hs
  cases t <;> simp [Tag.tgtSpec] at h <;> subst h <;> rfl

theorem selSem_iff (s : Sel) (e u : Fin 2 → A) (hs : s ≠ .any) :
    selSem s e u ↔ u = selCo A s e := by
  cases s
  · exact absurd rfl hs
  · simp only [selSem, selCo]
    constructor
    · rintro ⟨h0, h1⟩
      funext j; fin_cases j <;> assumption
    · rintro rfl; exact ⟨rfl, rfl⟩
  · simp only [selSem, selCo]
    constructor
    · rintro ⟨h0, h1⟩
      funext j; fin_cases j <;> assumption
    · rintro rfl; exact ⟨rfl, rfl⟩
  · simp only [selSem, selCo]
    constructor
    · rintro ⟨h0, h1⟩
      funext j; fin_cases j <;> assumption
    · rintro rfl; exact ⟨rfl, rfl⟩

theorem endSem_iff {spec : Tag → Option (Tag × Sel)} (hg : GoodSpec spec) (x y : M A) :
    endSem spec x.1 y.1 ↔ endPt A spec x.1 = some y.1 := by
  unfold endSem endPt
  rcases h : spec x.1.1 with _ | ⟨t, s⟩
  · simp
  · simp only [Option.map_some, Option.some.injEq]
    by_cases hs : s = .any
    · subst hs
      have hd := hg _ _ _ h rfl
      simp only [selSem, and_true, selCo]
      constructor
      · intro ht
        refine Prod.ext ht.symm ?_
        have := eq_single (x := y) (by show (y.1.1).domK = _; rw [ht]; exact hd)
        exact this.symm
      · intro he
        exact (congrArg Prod.fst he).symm
    · rw [selSem_iff s _ _ hs]
      constructor
      · rintro ⟨h1, h2⟩
        exact Prod.ext h1.symm h2.symm
      · intro he
        exact ⟨(congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩

theorem src_iff' (x y : M A) : FNSrc x y ↔ endPt A Tag.srcSpec x.1 = some y.1 := by
  rw [src_iff, endSem_iff goodSpec_src]

theorem tgt_iff' (x y : M A) : FNTgt x y ↔ endPt A Tag.tgtSpec x.1 = some y.1 := by
  rw [tgt_iff, endSem_iff goodSpec_tgt]

/-- The endpoints of an edge satisfy their domain formula. -/
theorem endPt_dom_src (x : M A) (t : Tag) (w : Fin 2 → A)
    (h : endPt A Tag.srcSpec x.1 = some (t, w)) : domSem t.domK w := by
  obtain ⟨⟨tx, wx⟩, hx⟩ := x
  have hd := (dom_iff _ _).mp hx
  cases tx <;> simp [endPt, Tag.srcSpec] at h <;>
    (try split at h) <;> obtain ⟨rfl, rfl⟩ := h <;>
    simp_all [Tag.domK, domSem, selCo, m0_le]

theorem endPt_dom_tgt (x : M A) (t : Tag) (w : Fin 2 → A)
    (h : endPt A Tag.tgtSpec x.1 = some (t, w)) : domSem t.domK w := by
  obtain ⟨⟨tx, wx⟩, hx⟩ := x
  have hd := (dom_iff _ _).mp hx
  cases tx <;> simp [endPt, Tag.tgtSpec] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    simp_all [Tag.domK, domSem, selCo, m0_le]

end FNNRed

end
