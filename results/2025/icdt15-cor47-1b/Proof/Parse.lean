import Spec

/-!
# A closed form of the parser

For a word `w`, the state of the parser `Spec.step` after reading the first `i`
letters is described position by position (`stCF w i`), so that the input read from
`w` can be described by properties of positions of `w`.
-/

namespace Proof

open Spec Classical

variable (w : List Letter)

/-- The letter at position `i` (`stop` outside the word). -/
def lt (i : ℕ) : Letter := w.getD i .stop

/-- No position strictly between `a` and `b` satisfies `P`. -/
def noIn (P : ℕ → Prop) (a b : ℕ) : Prop := ∀ j, a < j → j < b → ¬ P j

/-- Markers: the letters that change the phase. -/
def IsMarkL (c : Letter) : Prop := c = .close ∨ c = .qend ∨ c = .pend ∨ c = .nend

/-- `qend`, `pend` or `nend`. -/
def IsQPNL (c : Letter) : Prop := c = .qend ∨ c = .pend ∨ c = .nend

/-- The last marker before position `i`. -/
noncomputable def lastMark : ℕ → Option Letter
  | 0 => none
  | i + 1 => if IsMarkL (lt w i) then some (lt w i) else lastMark i

/-- Some `qend`, `pend` or `nend` occurs before position `i`. -/
def qpn (i : ℕ) : Prop := ∃ y < i, IsQPNL (lt w y)

/-- The phase determined by the last marker and by `qpn`. -/
noncomputable def phaseOf : Option Letter → Prop → Phase
  | none, _ => .head
  | some .pend, _ => .tupP
  | some .nend, _ => .tupN
  | some .qend, _ => .db
  | some _, b => if b then .db else .body

/-- The phase before position `i`. -/
noncomputable def phaseCF (i : ℕ) : Phase := phaseOf (lastMark w i) (qpn w i)

/-- A close ending a fact (or an atom). -/
def FactClose (c : ℕ) : Prop := lt w c = .close ∧ (phaseCF w c = .body ∨ phaseCF w c = .db)

/-- The close ending the head. -/
def HeadClose (c : ℕ) : Prop := lt w c = .close ∧ phaseCF w c = .head

/-- A close ending a positive example. -/
def PosClose (c : ℕ) : Prop := lt w c = .close ∧ phaseCF w c = .tupP

/-- A close ending a negative example. -/
def NegClose (c : ℕ) : Prop := lt w c = .close ∧ phaseCF w c = .tupN

/-- Positions that reset the list of facts read. -/
def FactsReset (j : ℕ) : Prop := lt w j = .qend ∨ PosClose w j ∨ NegClose w j

/-- An entry digit. -/
def IsD (x : ℕ) : Prop := lt w x = .d0 ∨ lt w x = .d1

/-- A symbol digit. -/
def IsS (x : ℕ) : Prop := lt w x = .s0 ∨ lt w x = .s1

/-- A `sep`. -/
def IsSep (x : ℕ) : Prop := lt w x = .sep

/-- A `close`. -/
def IsClose (x : ℕ) : Prop := lt w x = .close

/-- A `qend`. -/
def IsQ (x : ℕ) : Prop := lt w x = .qend

/-- The digits of the current entry before position `i`. -/
noncomputable def digsCF (i : ℕ) : List Bool :=
  ((List.range i).filter fun x => IsD w x ∧ noIn (IsSep w) x i).map fun x => decide (lt w x = .d1)

/-- The digits of the current symbol before position `i`. -/
noncomputable def symCF (i : ℕ) : List Bool :=
  ((List.range i).filter fun x => IsS w x ∧ noIn (FactClose w) x i).map
    fun x => decide (lt w x = .s1)

/-- The value of the entry ended at position `p`. -/
noncomputable def val (p : ℕ) : ℕ := ofBits (digsCF w p)

/-- The entries of the current tuple before position `i`. -/
noncomputable def tupCF (i : ℕ) : List ℕ :=
  ((List.range i).filter fun p => IsSep w p ∧ noIn (IsClose w) p i).map (val w)

/-- The fact ended at position `c`. -/
noncomputable def factAt (c : ℕ) : Problem.Fact := (ofBits (symCF w c), tupCF w c)

/-- The facts read before position `i`. -/
noncomputable def factsCF (i : ℕ) : List Problem.Fact :=
  ((List.range i).filter fun c => FactClose w c ∧ noIn (FactsReset w) c i).map (factAt w)

/-- The head read before position `i`. -/
noncomputable def headCF (i : ℕ) : List ℕ :=
  (((List.range i).filter fun c => HeadClose w c).map (tupCF w)).headD []

/-- The body read before position `i`. -/
noncomputable def bodyCF (i : ℕ) : List Problem.Fact :=
  (((List.range i).filter fun c => IsQ w c).map (factsCF w)).getLastD []

/-- The example ended at position `c`. -/
noncomputable def exm (c : ℕ) : Problem.DataExample := ((factsCF w c).toFinset, tupCF w c)

/-- The positive examples read before position `i`. -/
noncomputable def posCF (i : ℕ) : List Problem.DataExample :=
  ((List.range i).filter fun c => PosClose w c).map (exm w)

/-- The negative examples read before position `i`. -/
noncomputable def negCF (i : ℕ) : List Problem.DataExample :=
  ((List.range i).filter fun c => NegClose w c).map (exm w)

/-- The closed form of the state of the parser before position `i`. -/
noncomputable def stCF (i : ℕ) : St :=
  ⟨phaseCF w i, digsCF w i, symCF w i, tupCF w i, factsCF w i, headCF w i, bodyCF w i,
    posCF w i, negCF w i⟩

/-! ### Step lemmas -/

theorem filter_range_succ (Q R : ℕ → Prop) (i : ℕ) :
    (List.range (i + 1)).filter (fun x => Q x ∧ noIn R x (i + 1)) =
      (if R i then [] else (List.range i).filter (fun x => Q x ∧ noIn R x i)) ++
        (if Q i then [i] else []) := by
  rw [List.range_succ, List.filter_append]
  congr 1
  · split_ifs with hR
    · apply List.filter_eq_nil_iff.mpr
      intro x hx
      simp only [List.mem_range] at hx
      simp only [decide_eq_true_eq, not_and]
      intro _ h
      exact h i hx (by omega) hR
    · apply List.filter_congr
      intro x hx
      simp only [List.mem_range] at hx
      simp only [decide_eq_decide]
      constructor
      · rintro ⟨hq, hn⟩
        exact ⟨hq, fun j h1 h2 => hn j h1 (by omega)⟩
      · rintro ⟨hq, hn⟩
        refine ⟨hq, fun j h1 h2 => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h | rfl
        · exact hn j h1 h
        · exact hR
  · have : noIn R i (i + 1) := fun j h1 h2 => absurd h2 (by omega)
    split_ifs with hQ <;> simp [hQ, this]

theorem filter_range_succ' (Q : ℕ → Prop) (i : ℕ) :
    (List.range (i + 1)).filter (fun x => Q x) =
      (List.range i).filter (fun x => Q x) ++ (if Q i then [i] else []) := by
  rw [List.range_succ, List.filter_append]
  split_ifs with hQ <;> simp [hQ]

theorem digsCF_succ (i : ℕ) : digsCF w (i + 1) =
    (if IsSep w i then [] else digsCF w i) ++
      (if IsD w i then [decide (lt w i = .d1)] else []) := by
  unfold digsCF
  rw [filter_range_succ]
  split_ifs <;> simp

theorem symCF_succ (i : ℕ) : symCF w (i + 1) =
    (if FactClose w i then [] else symCF w i) ++
      (if IsS w i then [decide (lt w i = .s1)] else []) := by
  unfold symCF
  rw [filter_range_succ]
  split_ifs <;> simp

theorem tupCF_succ (i : ℕ) : tupCF w (i + 1) =
    (if IsClose w i then [] else tupCF w i) ++ (if IsSep w i then [val w i] else []) := by
  unfold tupCF
  rw [filter_range_succ]
  split_ifs <;> simp

theorem factsCF_succ (i : ℕ) : factsCF w (i + 1) =
    (if FactsReset w i then [] else factsCF w i) ++
      (if FactClose w i then [factAt w i] else []) := by
  unfold factsCF
  rw [filter_range_succ]
  split_ifs <;> simp

theorem posCF_succ (i : ℕ) : posCF w (i + 1) =
    posCF w i ++ (if PosClose w i then [exm w i] else []) := by
  unfold posCF
  rw [filter_range_succ']
  split_ifs <;> simp

theorem negCF_succ (i : ℕ) : negCF w (i + 1) =
    negCF w i ++ (if NegClose w i then [exm w i] else []) := by
  unfold negCF
  rw [filter_range_succ']
  split_ifs <;> simp

theorem bodyCF_succ (i : ℕ) : bodyCF w (i + 1) =
    if IsQ w i then factsCF w i else bodyCF w i := by
  unfold bodyCF
  rw [filter_range_succ']
  split_ifs <;> simp

theorem lastMark_succ (i : ℕ) : lastMark w (i + 1) =
    if IsMarkL (lt w i) then some (lt w i) else lastMark w i := rfl

theorem qpn_succ (i : ℕ) : qpn w (i + 1) ↔ qpn w i ∨ IsQPNL (lt w i) := by
  unfold qpn
  constructor
  · rintro ⟨y, hy, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hy | rfl
    · exact Or.inl ⟨y, hy, h⟩
    · exact Or.inr h
  · rintro (⟨y, hy, h⟩ | h)
    · exact ⟨y, by omega, h⟩
    · exact ⟨i, by omega, h⟩

/-- Invariant relating `lastMark` and `qpn`. -/
theorem lastMark_inv (i : ℕ) :
    (lastMark w i = none → ¬ qpn w i) ∧
      (∀ c, lastMark w i = some c → IsQPNL c → qpn w i) ∧
      (∀ c, lastMark w i = some c → IsMarkL c) := by
  induction i with
  | zero => exact ⟨fun _ ⟨y, hy, _⟩ => absurd hy (by omega), fun c h => by simp [lastMark] at h,
      fun c h => by simp [lastMark] at h⟩
  | succ i ih =>
    rw [lastMark_succ]
    split_ifs with hm
    · refine ⟨fun h => by simp at h, fun c h hc => ?_, fun c h => ?_⟩
      · simp only [Option.some.injEq] at h
        subst h
        exact (qpn_succ w i).mpr (Or.inr hc)
      · simp only [Option.some.injEq] at h
        subst h
        exact hm
    · refine ⟨fun h hq => ?_, fun c h hc => (qpn_succ w i).mpr (Or.inl (ih.2.1 c h hc)),
        ih.2.2⟩
      rcases (qpn_succ w i).mp hq with hq | hq
      · exact ih.1 h hq
      · exact hm (by unfold IsQPNL at hq; unfold IsMarkL; tauto)

theorem phaseCF_head_iff (i : ℕ) : phaseCF w i = .head ↔ lastMark w i = none := by
  unfold phaseCF
  rcases h : lastMark w i with _ | c
  · simp [phaseOf]
  · simp only [reduceCtorEq, iff_false]
    cases c <;> simp [phaseOf] <;> split_ifs <;> simp

theorem headClose_nil (i : ℕ) (h : phaseCF w i = .head) :
    (List.range i).filter (fun c => HeadClose w c) = [] := by
  rw [phaseCF_head_iff] at h
  apply List.filter_eq_nil_iff.mpr
  intro c hc
  simp only [List.mem_range] at hc
  have key : ¬ HeadClose w c := by
    rintro ⟨hcl, -⟩
    -- a close before `i` gives a marker
    have : ∀ j, c < j → lastMark w j ≠ none := by
      intro j hj
      induction j with
      | zero => omega
      | succ j ihj =>
        rw [lastMark_succ]
        split_ifs with hm
        · simp
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact ihj hj
          · exact absurd (Or.inl hcl) hm
    exact this i hc h
  simpa using key

theorem headCF_succ (i : ℕ) : headCF w (i + 1) =
    if HeadClose w i then tupCF w i else headCF w i := by
  unfold headCF
  rw [filter_range_succ']
  split_ifs with h
  · rw [headClose_nil w i h.2]
    simp
  · simp only [List.append_nil]

/-- One step of the parser on the closed form. -/
theorem stCF_succ (i : ℕ) : step (stCF w i) (lt w i) = stCF w (i + 1) := by
  have hinv := lastMark_inv w i
  unfold stCF
  rw [digsCF_succ, symCF_succ, tupCF_succ, factsCF_succ, headCF_succ, bodyCF_succ,
    posCF_succ, negCF_succ]
  unfold FactsReset FactClose HeadClose PosClose NegClose IsSep IsD IsS IsClose IsQ
  unfold phaseCF at hinv ⊢
  simp only [lastMark_succ]
  rw [show qpn w (i + 1) ↔ _ from qpn_succ w i]
  generalize hc : lt w i = c
  generalize hm : lastMark w i = m at hinv
  obtain ⟨h1, h2, h3⟩ := hinv
  cases c <;> simp [step, IsMarkL, IsQPNL, phaseOf, val]
  all_goals
    rcases m with _ | m
    · have := h1 rfl
      simp_all
    · cases m <;> by_cases hq : qpn w i <;> simp_all [IsQPNL, IsMarkL, factAt, exm]


end Proof

namespace Proof
open Spec

theorem lt_eq_getElem (w : List Letter) (i : ℕ) (h : i < w.length) : lt w i = w[i] := by
  simp [lt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem foldl_take (w : List Letter) (i : ℕ) (h : i ≤ w.length) :
    (w.take i).foldl step St.init = stCF w i := by
  induction i with
  | zero =>
    simp only [List.take_zero, List.foldl_nil]
    rfl
  | succ i ih =>
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
      List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil,
      ← lt_eq_getElem w i (by omega), stCF_succ]

/-- **The closed form of `parse`.** -/
theorem parse_eq (w : List Letter) :
    parse w = ⟨⟨headCF w w.length, bodyCF w w.length⟩, (posCF w w.length).toFinset,
      (negCF w w.length).toFinset⟩ := by
  unfold parse
  have := foldl_take w w.length le_rfl
  rw [List.take_length] at this
  simp only [this, stCF]

end Proof
