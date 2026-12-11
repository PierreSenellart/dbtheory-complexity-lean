import Proof.Words

/-!
# The automaton of well-shaped words

`K` accepts exactly the words `▷ R₀ # ⋯ # Rₕ ◁` of nonempty rows of cells, each cell
listing the bits of the digits `ds` in order, followed by a tile.
-/

namespace VM

variable {A : Type} (ds : List A) (isTile : A → Prop)

/-- `d'` follows `d` in `ds`. -/
def Consec (d d' : A) : Prop := ∃ i, ds[i]? = some d ∧ ds[i + 1]? = some d'

/-- States of the shape automaton. -/
inductive KS (A : Type) where
  | k0
  | kB
  | kD (d : A)
  | kT
  | kF

/-- Transitions of the shape automaton. -/
inductive KStep : KS A → Letter A → KS A → Prop
  | start : KStep .k0 .start .kB
  | bitB {d : A} {β : Bool} : ds.head? = some d → KStep .kB (.bit d β) (.kD d)
  | bitT {d : A} {β : Bool} : ds.head? = some d → KStep .kT (.bit d β) (.kD d)
  | tileB {t : A} : ds = [] → isTile t → KStep .kB (.tile t) .kT
  | tileT {t : A} : ds = [] → isTile t → KStep .kT (.tile t) .kT
  | bitD {d d' : A} {β : Bool} : Consec ds d d' → KStep (.kD d) (.bit d' β) (.kD d')
  | tileD {d t : A} : ds.getLast? = some d → isTile t → KStep (.kD d) (.tile t) .kT
  | sep : KStep .kT .sep .kB
  | fin : KStep .kT .fin .kF

/-- The shape automaton. -/
def shapeNFA : NFA (Letter A) (KS A) where
  step s l := {s' | KStep ds isTile s l s'}
  start := {.k0}
  accept := {.kF}

/-- The well-shaped rows. -/
def GoodRows (rows : List (List (Cell A))) : Prop :=
  rows ≠ [] ∧ ∀ row ∈ rows, row ≠ [] ∧ ∀ c ∈ row, isTile c.2

/-! ## Well-shaped words are accepted -/

theorem run_bits_D {α : A → Bool} {t : A} (ht : isTile t) :
    ∀ (suf pre : List A) (d : A), ds = pre ++ d :: suf →
      Run (shapeNFA ds isTile) (.kD d) (encBits suf α ++ [.tile t]) .kT
  | [], pre, d, h => by
    refine Run.single (KStep.tileD ?_ ht)
    rw [h]; simp
  | e :: suf, pre, d, h => by
    refine Run.cons (s1 := .kD e) (KStep.bitD ⟨pre.length, ?_, ?_⟩) ?_
    · rw [h]; simp
    · rw [h]; simp
    · exact run_bits_D ht suf (pre ++ [d]) e (by rw [h]; simp)

theorem run_cell {s : KS A} (hs : s = .kB ∨ s = .kT) {c : Cell A} (ht : isTile c.2) :
    Run (shapeNFA ds isTile) s (encCell ds c) .kT := by
  by_cases hds : ds = []
  · have : encCell ds c = [.tile c.2] := by simp [encCell, encBits, hds]
    rw [this]
    refine Run.single ?_
    rcases hs with rfl | rfl
    · exact KStep.tileB hds ht
    · exact KStep.tileT hds ht
  · obtain ⟨d, ds', hds'⟩ := List.exists_cons_of_ne_nil hds
    have : encCell ds c = .bit d (c.1 d) :: (encBits ds' c.1 ++ [.tile c.2]) := by
      simp [encCell, encBits, hds']
    rw [this]
    refine Run.cons (s1 := .kD d) ?_ ?_
    · rcases hs with rfl | rfl
      · exact KStep.bitB (by simp [hds'])
      · exact KStep.bitT (by simp [hds'])
    · exact run_bits_D ds isTile ht ds' [] d (by simp [hds'])

theorem run_row {s : KS A} (hs : s = .kB ∨ s = .kT) :
    ∀ {row : List (Cell A)}, row ≠ [] → (∀ c ∈ row, isTile c.2) →
      Run (shapeNFA ds isTile) s (encRow ds row) .kT
  | [], h, _ => absurd rfl h
  | [c], _, ht => by
    simpa [encRow] using run_cell ds isTile hs (ht c (by simp))
  | c :: c' :: cs, _, ht => by
    rw [encRow]
    exact (run_cell ds isTile hs (ht c (by simp))).append
      (run_row (Or.inr rfl) (List.cons_ne_nil _ _) fun x hx => ht x (List.mem_cons_of_mem _ hx))

theorem run_rows : ∀ {rows : List (List (Cell A))}, GoodRows isTile rows →
    Run (shapeNFA ds isTile) .kB (encRows ds rows) .kT
  | [], h => absurd rfl h.1
  | [row], h => by
    rw [encRows]
    exact run_row ds isTile (Or.inl rfl) (h.2 row (by simp)).1 (h.2 row (by simp)).2
  | row :: row' :: rs, h => by
    rw [encRows]
    refine (run_row ds isTile (Or.inl rfl) (h.2 row (by simp)).1 (h.2 row (by simp)).2).append
      (Run.cons KStep.sep (run_rows ⟨List.cons_ne_nil _ _, fun x hx => h.2 x ?_⟩))
    exact List.mem_cons_of_mem _ hx

theorem enc_accepted {rows : List (List (Cell A))} (h : GoodRows isTile rows) :
    enc ds rows ∈ (shapeNFA ds isTile).accepts := by
  refine Run.accepts (s0 := .k0) rfl ?_ (show KS.kF ∈ ({.kF} : Set (KS A)) from rfl)
  rw [enc]
  exact Run.cons KStep.start ((run_rows ds isTile h).append (Run.single KStep.fin))

/-! ## Accepted words are well shaped -/

variable {ds isTile}

theorem consec_eq (hnd : ds.Nodup) {pre suf : List A} {d e d' : A}
    (h : ds = pre ++ d :: e :: suf) (hc : Consec ds d d') : d' = e := by
  obtain ⟨i, h1, h2⟩ := hc
  have hi : i < ds.length := by
    by_contra hge; rw [List.getElem?_eq_none (by omega)] at h1; cases h1
  have hp : pre.length < ds.length := by rw [h]; simp
  have e1 : ds[i] = d := by rw [List.getElem?_eq_getElem hi] at h1; exact Option.some.inj h1
  have e2 : ds[pre.length] = d := by simp [h]
  have : i = pre.length := (List.Nodup.getElem_inj_iff hnd).mp (e1.trans e2.symm)
  subst this
  rw [h] at h2
  simp at h2
  exact h2.symm

theorem not_consec_last (hnd : ds.Nodup) {pre : List A} {d d' : A}
    (h : ds = pre ++ [d]) : ¬Consec ds d d' := by
  rintro ⟨i, h1, h2⟩
  have hi : i < ds.length := by
    by_contra hge; rw [List.getElem?_eq_none (by omega)] at h1; cases h1
  have e1 : ds[i] = d := by rw [List.getElem?_eq_getElem hi] at h1; exact Option.some.inj h1
  have hp : pre.length < ds.length := by rw [h]; simp
  have e2 : ds[pre.length] = d := by simp [h]
  have : i = pre.length := (List.Nodup.getElem_inj_iff hnd).mp (e1.trans e2.symm)
  subst this
  rw [List.getElem?_eq_none (by rw [h]; simp)] at h2
  cases h2

theorem not_last_of (hnd : ds.Nodup) {pre suf : List A} {d e : A}
    (h : ds = pre ++ d :: e :: suf) : ds.getLast? ≠ some d := by
  intro hl
  have hne : ds ≠ [] := by rw [h]; simp
  rw [List.getLast?_eq_some_getLast hne] at hl
  have hl' := Option.some.inj hl
  rw [List.getLast_eq_getElem] at hl'
  have hp : pre.length < ds.length := by rw [h]; simp
  have e2 : ds[pre.length] = d := by simp [h]
  have := (List.Nodup.getElem_inj_iff hnd).mp (hl'.trans e2.symm)
  rw [h] at this
  simp at this

theorem parse_D (hnd : ds.Nodup) :
    ∀ (suf pre : List A) (d : A) (w : List (Letter A)), ds = pre ++ d :: suf →
      Run (shapeNFA ds isTile) (.kD d) w .kF →
      ∃ α t w', isTile t ∧ w = encBits suf α ++ .tile t :: w' ∧
        Run (shapeNFA ds isTile) .kT w' .kF
  | suf, pre, d, [], _, hr => by
    rw [Run.nil_iff] at hr; cases hr
  | [], pre, d, l :: w, h, hr => by
    obtain ⟨s1, hs1, hr⟩ := Run.cons_iff.mp hr
    change KStep ds isTile _ _ _ at hs1
    cases hs1 with
    | bitD hc => exact absurd hc (not_consec_last hnd h)
    | tileD _ ht => exact ⟨fun _ => false, _, w, ht, by simp [encBits], hr⟩
  | e :: suf, pre, d, l :: w, h, hr => by
    classical
    obtain ⟨s1, hs1, hr⟩ := Run.cons_iff.mp hr
    change KStep ds isTile _ _ _ at hs1
    cases hs1 with
    | @bitD _ d' β hc =>
      have := consec_eq hnd h hc
      subst this
      obtain ⟨α, t, w', ht, rfl, hr'⟩ := parse_D hnd suf (pre ++ [d]) d' w (by rw [h]; simp) hr
      have hnot : d' ∉ suf := by
        have := hnd; rw [h] at this
        simp [List.nodup_append, List.nodup_cons] at this
        tauto
      refine ⟨fun x => if x = d' then β else α x, t, w', ht, ?_, hr'⟩
      simp only [encBits, List.map_cons, List.cons_append, ite_true]
      congr 2
      refine List.map_congr_left fun x hx => ?_
      have : x ≠ d' := fun hxd => hnot (hxd ▸ hx)
      simp [this]
    | tileD hl _ => exact absurd hl (not_last_of hnd h)

theorem parse_cell (hnd : ds.Nodup) {s : KS A} (hs : s = .kB ∨ s = .kT) {l : Letter A}
    {w : List (Letter A)} {s1 : KS A} (hs1 : KStep ds isTile s l s1)
    (hr : Run (shapeNFA ds isTile) s1 w .kF) (hl : l ≠ .sep ∧ l ≠ .fin) :
    ∃ c w', isTile c.2 ∧ l :: w = encCell ds c ++ w' ∧ Run (shapeNFA ds isTile) .kT w' .kF := by
  classical
  have key : ∀ d β, ds.head? = some d → s1 = .kD d → l = .bit d β →
      ∃ c w', isTile c.2 ∧ l :: w = encCell ds c ++ w' ∧ Run (shapeNFA ds isTile) .kT w' .kF := by
    intro d β hd hs1d hld
    subst hs1d hld
    have hds : ds = [] ++ d :: ds.tail := by
      cases ds with
      | nil => simp at hd
      | cons d0 ds' => simp at hd; simp [hd]
    obtain ⟨α, t, w', ht, rfl, hr'⟩ := parse_D hnd ds.tail [] d w hds hr
    have hnot : d ∉ ds.tail := by
      have := hnd; rw [hds] at this
      simp [List.nodup_cons] at this
      exact this.1
    refine ⟨(fun x => if x = d then β else α x, t), w', ht, ?_, hr'⟩
    have hb : encBits ds (fun x => if x = d then β else α x) = .bit d β :: encBits ds.tail α := by
      conv_lhs => rw [hds]
      simp only [encBits, List.nil_append, List.map_cons, ite_true]
      congr 1
      refine List.map_congr_left fun x hx => ?_
      have : x ≠ d := fun hxd => hnot (hxd ▸ hx)
      simp [this]
    rw [encCell, hb]
    simp
  rcases hs with rfl | rfl
  · cases hs1 with
    | bitB hd => exact key _ _ hd rfl rfl
    | tileB hds ht => exact ⟨(fun _ => false, _), w, ht, by simp [encCell, encBits, hds], hr⟩
  · cases hs1 with
    | bitT hd => exact key _ _ hd rfl rfl
    | tileT hds ht => exact ⟨(fun _ => false, _), w, ht, by simp [encCell, encBits, hds], hr⟩
    | sep => exact absurd rfl hl.1
    | fin => exact absurd rfl hl.2

/-- The end of a word after a row. -/
def tailWord (ds' : List A) : List (List (Cell A)) → List (Letter A)
  | [] => [.fin]
  | row :: rs => .sep :: (encRows ds' (row :: rs) ++ [.fin])

theorem encCell_ne_nil (ds' : List A) (c : Cell A) : encCell ds' c ≠ [] := by simp [encCell]

theorem parse_TB (hnd : ds.Nodup) : ∀ (n : ℕ) (w : List (Letter A)), w.length < n →
    (Run (shapeNFA ds isTile) .kT w .kF → ∃ cs rows, (∀ c ∈ cs, isTile c.2) ∧
      (∀ row ∈ rows, row ≠ [] ∧ ∀ c ∈ row, isTile c.2) ∧ w = encRow ds cs ++ tailWord ds rows) ∧
    (Run (shapeNFA ds isTile) .kB w .kF → ∃ c cs rows, (∀ c' ∈ c :: cs, isTile c'.2) ∧
      (∀ row ∈ rows, row ≠ [] ∧ ∀ c ∈ row, isTile c.2) ∧
      w = encRow ds (c :: cs) ++ tailWord ds rows)
  | 0, w, h => absurd h (Nat.not_lt_zero _)
  | n + 1, [], _ => by
    refine ⟨fun hr => ?_, fun hr => ?_⟩ <;> (rw [Run.nil_iff] at hr; cases hr)
  | n + 1, l :: w, hlen => by
    have ih := parse_TB hnd n
    refine ⟨fun hr => ?_, fun hr => ?_⟩
    · obtain ⟨s1, hs1, hr⟩ := Run.cons_iff.mp hr
      change KStep ds isTile _ _ _ at hs1
      by_cases hsep : l = .sep
      · subst hsep
        cases hs1
        obtain ⟨c, cs, rows, h1, h2, rfl⟩ := (ih w (by simp at hlen; omega)).2 hr
        refine ⟨[], (c :: cs) :: rows, by simp, ?_, ?_⟩
        · intro row hrow
          rcases List.mem_cons.mp hrow with rfl | hrow
          · exact ⟨List.cons_ne_nil _ _, h1⟩
          · exact h2 row hrow
        · cases rows with
          | nil => simp [encRow, tailWord, encRows]
          | cons row' rs => simp [encRow, tailWord, encRows]
      by_cases hfin : l = .fin
      · subst hfin
        cases hs1
        cases w with
        | nil => exact ⟨[], [], by simp, by simp, by simp [encRow, tailWord]⟩
        | cons l' w' =>
          obtain ⟨s2, hs2, -⟩ := Run.cons_iff.mp hr
          change KStep ds isTile _ _ _ at hs2
          cases hs2
      · obtain ⟨c, w', hc, heq, hr'⟩ := parse_cell hnd (Or.inr rfl) hs1 hr ⟨hsep, hfin⟩
        have hlen' : w'.length < n := by
          have := congrArg List.length heq
          simp only [List.length_cons, List.length_append] at this hlen
          have := List.length_pos_iff.mpr (encCell_ne_nil ds c)
          omega
        obtain ⟨cs, rows, h1, h2, rfl⟩ := (ih w' hlen').1 hr'
        refine ⟨c :: cs, rows, ?_, h2, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hc
          · exact h1 x hx
        · rw [heq, encRow, List.append_assoc]
    · obtain ⟨s1, hs1, hr⟩ := Run.cons_iff.mp hr
      change KStep ds isTile _ _ _ at hs1
      have hl : l ≠ .sep ∧ l ≠ .fin := by
        constructor <;> (rintro rfl; cases hs1)
      obtain ⟨c, w', hc, heq, hr'⟩ := parse_cell hnd (Or.inl rfl) hs1 hr hl
      have hlen' : w'.length < n := by
        have := congrArg List.length heq
        simp only [List.length_cons, List.length_append] at this hlen
        have := List.length_pos_iff.mpr (encCell_ne_nil ds c)
        omega
      obtain ⟨cs, rows, h1, h2, rfl⟩ := (ih w' hlen').1 hr'
      refine ⟨c, cs, rows, ?_, h2, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hc
        · exact h1 x hx
      · rw [heq, encRow, List.append_assoc]

/-- **The words of the shape automaton** are exactly the encodings of well-shaped rows. -/
theorem shape_accepts_iff (hnd : ds.Nodup) {w : List (Letter A)} :
    w ∈ (shapeNFA ds isTile).accepts ↔ ∃ rows, GoodRows isTile rows ∧ w = enc ds rows := by
  constructor
  · intro h
    obtain ⟨s0, hs0, sF, hsF, hr⟩ := accepts_iff_run.mp h
    rw [Set.mem_singleton_iff.mp hs0, Set.mem_singleton_iff.mp hsF] at hr
    cases w with
    | nil => rw [Run.nil_iff] at hr; cases hr
    | cons l w =>
      obtain ⟨s1, hs1, hr⟩ := Run.cons_iff.mp hr
      change KStep ds isTile _ _ _ at hs1
      cases hs1
      obtain ⟨c, cs, rows, h1, h2, rfl⟩ := (parse_TB hnd (w.length + 1) w (by omega)).2 hr
      refine ⟨(c :: cs) :: rows, ⟨List.cons_ne_nil _ _, ?_⟩, ?_⟩
      · intro row hrow
        rcases List.mem_cons.mp hrow with rfl | hrow
        · exact ⟨List.cons_ne_nil _ _, h1⟩
        · exact h2 row hrow
      · cases rows with
        | nil => simp [enc, encRows, tailWord]
        | cons row' rs => simp [enc, encRows, tailWord]
  · rintro ⟨rows, h, rfl⟩
    exact enc_accepted ds isTile h

end VM
