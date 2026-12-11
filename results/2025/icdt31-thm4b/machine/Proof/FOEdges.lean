import Proof.FORules

/-!
# The edges of the unit-step graph on tuples
-/

namespace Proof

open Problem FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered Proof.FO

variable {M : Ordered.Structure tokLang} {i : Instance}

/-! ### Rule bodies -/

/-- The assignment of the variables of a rule given by positions. -/
noncomputable def νval (w : List Tok) {M : Ordered.Structure tokLang} (r : Rule) (dflt : M)
    (s : Fin (varsOf r).length → M) (z : ℕ) : ℕ :=
  bval (runAt w (νget dflt (varsOf r) s z).val)

theorem mem_varsOf_head {r : Rule} {z : ℕ} (h : z ∈ r.head.args) : z ∈ varsOf r := by
  simp [varsOf, h]

theorem mem_varsOf_body {r : Rule} {b : TAtom} (hb : b ∈ r.body) {z : ℕ} (h : z ∈ b.atom.args) :
    z ∈ varsOf r := by
  simp only [varsOf, List.mem_dedup, List.mem_append, List.mem_flatMap]
  exact .inr ⟨b, hb, h⟩

theorem νget_mem {β : Type} (dflt : β) {r : Rule} (s : Fin (varsOf r).length → β) {z : ℕ}
    (hz : z ∈ varsOf r) : ∃ t, νget dflt (varsOf r) s z = s t :=
  ⟨⟨_, List.idxOf_lt_length_of_mem hz⟩, by simp [νget, List.idxOf_lt_length_of_mem hz]⟩

theorem ground_eq (r : Rule) (b : TAtom) (dflt : M) (s : Fin (varsOf r).length → M) :
    b.atom.ground (νval (toks i) r dflt s) =
      ⟨b.atom.rel, valsOf (toks i) (b.atom.args.map (νget dflt (varsOf r) s))⟩ := by
  simp only [Atom.ground, valsOf, νval, List.map_map]; rfl

theorem edbOKF_sound (hM : RepW M (toks i)) {π : Program} {r : Rule} (hr : r ∈ π) {kT : ℕ}
    (hk : 2 ≤ kT) (hW1 : opsBound π ≤ M.size ^ (kT - 1))
    (hW2 : M.size ^ (kT - 1) + M.size + opsBound π < M.size ^ kT) (dflt : M)
    (s : Fin (varsOf r).length → M) (T : Fin kT → M) (h : EdbOKF M π r dflt s T) :
    EdbOK π i.db r (νval (toks i) r dflt s)
      (i.db.start - (M.size ^ (kT - 1) : ℕ) + (lexRank T : ℕ)) := by
  intro b hb hI
  have hob := ops_le_bound hr hb
  have := (edbAtom_sound hM hk b.ops (by omega) (by omega) _ _ T (h b hb hI)).1
  rw [ground_eq]; exact this

theorem edbOKF_complete (hM : RepW M (toks i)) {π : Program} {r : Rule} (hr : r ∈ π) {kT : ℕ}
    (hk : 2 ≤ kT) (hW1 : opsBound π ≤ M.size ^ (kT - 1))
    (hW2 : M.size ^ (kT - 1) + M.size + opsBound π < M.size ^ kT) (dflt : M)
    (s : Fin (varsOf r).length → M) (T : Fin kT → M)
    (hs : ∀ t, runAt (toks i) (s t).val = (bval (runAt (toks i) (s t).val)).bits)
    (h : EdbOK π i.db r (νval (toks i) r dflt s)
      (i.db.start - (M.size ^ (kT - 1) : ℕ) + (lexRank T : ℕ))) : EdbOKF M π r dflt s T := by
  intro b hb hI
  have hob := ops_le_bound hr hb
  refine edbAtom_complete hM hk b.ops (by omega) (by omega) _ _ T ?_ ?_
  · intro z hz
    simp only [List.mem_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨t, ht⟩ := νget_mem dflt s (mem_varsOf_body hb hy)
    rw [ht]; exact hs t
  · rw [← ground_eq]; exact h b hb hI

/-! ### The edge predicates -/

section Edges

variable (π : Program) (A kT : ℕ)

/-- The timestamp digits of a tuple. -/
def timT {M : Ordered.Structure tokLang} (x : Fin (wid A kT) → M) : Fin kT → M :=
  fun d => x (iTim A kT d)

/-- The pairs (rule, body atom) of a program. -/
def pairsList : List (ℕ × ℕ) :=
  (List.range π.length).flatMap fun k =>
    (π[k]?).toList.flatMap fun r => (List.range r.body.length).map fun j => (k, j)

/-- The heads of the rule `r` match the objects of `x` under the positions `s`. -/
def HeadOK (M : Ordered.Structure tokLang) (r : Rule) (dflt : M) (s : Fin (varsOf r).length → M)
    (x : Fin (wid A kT) → M) : Prop :=
  ∀ t (ht : t < r.head.args.length),
    SameRun M (νget dflt (varsOf r) s (r.head.args.getD t 0)) (x (iObj A kT t))

/-- Entering the operators of the body atom `j` of the rule `k`. -/
def EnterK (M : Ordered.Structure tokLang) (k j : ℕ) (x y : Fin (wid A kT) → M) : Prop :=
  ∃ r ∈ (π[k]?).toList, ∃ b ∈ (r.body[j]?).toList, IsIDB π b.atom.rel ∧
    (x (iLab A kT)).val = code π (.node r.head.rel) ∧
    (y (iLab A kT)).val = code π (.tr k j 0 false) ∧
    (∀ d, y (iTim A kT d) = x (iTim A kT d)) ∧
    ∃ s : Fin (varsOf r).length → M, (∀ z, ArgPos M (s z)) ∧ HeadOK A kT M r (x (iLab A kT)) s x ∧
      (∀ t (ht : t < b.atom.args.length),
        SameRun M (νget (x (iLab A kT)) (varsOf r) s (b.atom.args.getD t 0)) (y (iObj A kT t))) ∧
      EdbOKF M π r (x (iLab A kT)) s (timT A kT x)

/-- The successors of a transit vertex. -/
def stepSuccs : Option TOp → Bool → ℕ → List (ℕ × Bool × ℤ)
  | some TOp.next, false, i => [(i + 1, false, 1)]
  | some TOp.prev, false, i => [(i + 1, false, -1)]
  | some TOp.future, false, i => [(i, true, 1)]
  | some TOp.past, false, i => [(i, true, -1)]
  | some TOp.future, true, i => [(i, true, 1), (i + 1, false, 0)]
  | some TOp.past, true, i => [(i, true, -1), (i + 1, false, 0)]
  | _, _, _ => []

theorem trStep_iff (o : Option TOp) (m : Bool) (i i' : ℕ) (m' : Bool) (δ : ℤ) :
    TrStep o m i m' i' δ ↔ (i', m', δ) ∈ stepSuccs o m i := by
  rcases o with _ | o
  · cases m <;> simp [TrStep, stepSuccs]
  · cases o <;> cases m <;> simp [TrStep, stepSuccs] <;> tauto

/-- The successors of the label `l`. -/
def labSuccs : Lab → List (ℕ × Bool × ℤ)
  | .tr k j i m => stepSuccs (opAt π k j i) m i
  | .node _ => []

/-- A move inside an operator sequence. -/
def StepK (M : Ordered.Structure tokLang) : Lab → (ℕ × Bool × ℤ) → (Fin (wid A kT) → M) →
    (Fin (wid A kT) → M) → Prop
  | .tr k j i m, q, x, y =>
      (x (iLab A kT)).val = code π (.tr k j i m) ∧
      (y (iLab A kT)).val = code π (.tr k j q.1 q.2.1) ∧
      (lexRank (timT A kT y) : ℤ) = lexRank (timT A kT x) + q.2.2 ∧
      ∀ t (ht : t < objCount π (.tr k j i m)), SameRun M (x (iObj A kT t)) (y (iObj A kT t))
  | .node _, _, _, _ => False

/-- Leaving the operators of the body atom `j` of the rule `k`. -/
def LeaveK (M : Ordered.Structure tokLang) (k j : ℕ) (x y : Fin (wid A kT) → M) : Prop :=
  ∃ r ∈ (π[k]?).toList, ∃ b ∈ (r.body[j]?).toList, IsIDB π b.atom.rel ∧
    (x (iLab A kT)).val = code π (.tr k j b.ops.length false) ∧
    (y (iLab A kT)).val = code π (.node b.atom.rel) ∧
    (∀ d, y (iTim A kT d) = x (iTim A kT d)) ∧
    ∀ t (ht : t < b.atom.args.length), SameRun M (x (iObj A kT t)) (y (iObj A kT t))

/-- The edges of the unit-step graph on tuples. -/
def EdgeF (M : Ordered.Structure tokLang) (x y : Fin (wid A kT) → M) : Prop :=
  (∃ p ∈ pairsList π, EnterK π A kT M p.1 p.2 x y) ∨
  (∃ l ∈ trLabs π, ∃ q ∈ labSuccs π l, StepK π A kT M l q x y) ∨
  (∃ p ∈ pairsList π, LeaveK π A kT M p.1 p.2 x y)

/-- The targets: initialization nodes. -/
def BaseF (M : Ordered.Structure tokLang) (y : Fin (wid A kT) → M) : Prop :=
  ∃ r ∈ π, (∀ b ∈ r.body, ¬ IsIDB π b.atom.rel) ∧
    (y (iLab A kT)).val = code π (.node r.head.rel) ∧
    ∃ s : Fin (varsOf r).length → M, (∀ z, ArgPos M (s z)) ∧ HeadOK A kT M r (y (iLab A kT)) s y ∧
      EdbOKF M π r (y (iLab A kT)) s (timT A kT y)

end Edges

namespace FO

variable {α : Type} (π : Program) (A kT : ℕ)

theorem def_forall_lt (n : ℕ) {P : ℕ → ∀ M : Ordered.Structure tokLang, (α → M) → Prop}
    (h : ∀ t < n, Def tokLang α (P t)) : Def tokLang α fun M v => ∀ t (_ : t < n), P t M v :=
  (Def.fin_and fun t : Fin n => h t.val t.isLt).congr fun M v =>
    ⟨fun h t ht => h ⟨t, ht⟩, fun h t => h t.val t.isLt⟩

theorem def_headOK (r : Rule) (d : α) (s : Fin (varsOf r).length → α) (X : Fin (wid A kT) → α) :
    Def tokLang α fun M v => HeadOK A kT M r (v d) (v ∘ s) (v ∘ X) :=
  (def_forall_lt r.head.args.length fun t _ =>
    def_sameRun (νget d (varsOf r) s (r.head.args.getD t 0)) (X (iObj A kT t))).congr fun M v => by
    simp only [HeadOK, Function.comp_apply]
    refine forall₂_congr fun t ht => ?_
    rw [νget_comp v]

theorem def_enterK (k j : ℕ) (X Y : Fin (wid A kT) → α) :
    Def tokLang α fun M v => EnterK π A kT M k j (v ∘ X) (v ∘ Y) := by
  refine (Def.list_or _ fun r _ => Def.list_or _ fun b _ => ?_).congr fun M v => Iff.rfl
  have inner : Def tokLang (α ⊕ Fin (varsOf r).length) fun M v =>
      (∀ z, ArgPos M (v (.inr z))) ∧
      HeadOK A kT M r (v (.inl (X (iLab A kT)))) (v ∘ Sum.inr) (v ∘ Sum.inl ∘ X) ∧
      (∀ t (ht : t < b.atom.args.length),
        SameRun M (v (νget (.inl (X (iLab A kT))) (varsOf r) Sum.inr (b.atom.args.getD t 0)))
          (v (.inl (Y (iObj A kT t))))) ∧
      EdbOKF M π r (v (.inl (X (iLab A kT)))) (v ∘ Sum.inr) (v ∘ Sum.inl ∘ X ∘ iTim A kT) :=
    (Def.fin_and fun z => def_argPos (Sum.inr z : α ⊕ Fin (varsOf r).length)).and
      ((def_headOK A kT r (Sum.inl (X (iLab A kT))) Sum.inr (Sum.inl ∘ X)).and
      ((def_forall_lt _ fun t _ => def_sameRun _ _).and
      (def_edbOKF π r (Sum.inl (X (iLab A kT))) Sum.inr (Sum.inl ∘ X ∘ iTim A kT))))
  refine ((Def.ofProp (IsIDB π b.atom.rel)).and ((def_isConst (X (iLab A kT))
    (code π (.node r.head.rel))).and ((def_isConst (Y (iLab A kT)) (code π (.tr k j 0 false))).and
    ((Def.fin_and fun d => Def.eq (Y (iTim A kT d)) (X (iTim A kT d))).and inner.exs)))).congr
    fun M v => ?_
  simp only [Function.comp_apply]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
  refine exists_congr fun xs => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ Iff.rfl))
  refine forall₂_congr fun t ht => ?_
  rw [νget_comp (Sum.elim v xs)]; rfl

theorem def_stepK (l : Lab) (q : ℕ × Bool × ℤ) (X Y : Fin (wid A kT) → α) :
    Def tokLang α fun M v => StepK π A kT M l q (v ∘ X) (v ∘ Y) := by
  cases l with
  | node C => exact Def.false_.congr fun M v => Iff.rfl
  | tr k j i m =>
    exact ((def_isConst (X (iLab A kT)) (code π (.tr k j i m))).and
      ((def_isConst (Y (iLab A kT)) (code π (.tr k j q.1 q.2.1))).and
      ((def_tShift (X ∘ iTim A kT) (Y ∘ iTim A kT) q.2.2).and
      (def_forall_lt (objCount π (.tr k j i m)) fun t _ =>
        def_sameRun (X (iObj A kT t)) (Y (iObj A kT t)))))).congr fun M v => Iff.rfl

theorem def_leaveK (k j : ℕ) (X Y : Fin (wid A kT) → α) :
    Def tokLang α fun M v => LeaveK π A kT M k j (v ∘ X) (v ∘ Y) :=
  (Def.list_or _ fun r _ => Def.list_or _ fun b _ => (Def.ofProp (IsIDB π b.atom.rel)).and
    ((def_isConst (X (iLab A kT)) (code π (.tr k j b.ops.length false))).and
    ((def_isConst (Y (iLab A kT)) (code π (.node b.atom.rel))).and
    ((Def.fin_and fun d => Def.eq (Y (iTim A kT d)) (X (iTim A kT d))).and
    (def_forall_lt b.atom.args.length fun t _ =>
      def_sameRun (X (iObj A kT t)) (Y (iObj A kT t))))))).congr fun M v => Iff.rfl

theorem def_edgeF (X Y : Fin (wid A kT) → α) :
    Def tokLang α fun M v => EdgeF π A kT M (v ∘ X) (v ∘ Y) :=
  ((Def.list_or _ fun p _ => def_enterK π A kT p.1 p.2 X Y).or
    ((Def.list_or _ fun l _ => Def.list_or _ fun q _ => def_stepK π A kT l q X Y).or
    (Def.list_or _ fun p _ => def_leaveK π A kT p.1 p.2 X Y))).congr fun M v => Iff.rfl

theorem def_baseF (Y : Fin (wid A kT) → α) :
    Def tokLang α fun M v => BaseF π A kT M (v ∘ Y) := by
  refine (Def.list_or π fun r _ => ?_).congr fun M v => Iff.rfl
  have inner : Def tokLang (α ⊕ Fin (varsOf r).length) fun M v =>
      (∀ z, ArgPos M (v (.inr z))) ∧
      HeadOK A kT M r (v (.inl (Y (iLab A kT)))) (v ∘ Sum.inr) (v ∘ Sum.inl ∘ Y) ∧
      EdbOKF M π r (v (.inl (Y (iLab A kT)))) (v ∘ Sum.inr) (v ∘ Sum.inl ∘ Y ∘ iTim A kT) :=
    (Def.fin_and fun z => def_argPos (Sum.inr z : α ⊕ Fin (varsOf r).length)).and
      ((def_headOK A kT r (Sum.inl (Y (iLab A kT))) Sum.inr (Sum.inl ∘ Y)).and
      (def_edbOKF π r (Sum.inl (Y (iLab A kT))) Sum.inr (Sum.inl ∘ Y ∘ iTim A kT)))
  exact ((Def.ofProp (∀ b ∈ r.body, ¬ IsIDB π b.atom.rel)).and
    ((def_isConst (Y (iLab A kT)) (code π (.node r.head.rel))).and inner.exs)).congr
    fun M v => Iff.rfl

end FO

/-! ### Soundness -/

section Sound

variable {π : Program} {A kT : ℕ}

theorem decV_node {x : Fin (wid A kT) → M} {C : RelSym} (hC : Lab.node C ∈ labList π)
    (hx : (x (iLab A kT)).val = code π (.node C)) :
    decV π i x = (.node C (objVals (toks i) x C.arity), timeOf i x) := by
  simp only [decV, hx, getElem_code hC]

theorem decV_tr {x : Fin (wid A kT) → M} {k j ii : ℕ} {m : Bool} (hl : Lab.tr k j ii m ∈ labList π)
    (hx : (x (iLab A kT)).val = code π (.tr k j ii m)) :
    decV π i x = (.tr k j ii (objVals (toks i) x (objCount π (.tr k j ii m))) m, timeOf i x) := by
  simp only [decV, hx, getElem_code hl]

theorem timeOf_congr {x y : Fin (wid A kT) → M} (h : ∀ d, y (iTim A kT d) = x (iTim A kT d)) :
    timeOf i y = timeOf i x := by
  unfold timeOf; congr 3; funext d; exact h d

theorem argPos_val (hM : RepW M (toks i)) {f : M} (h : ArgPos M f) :
    ∃ d, i.db.InDomain d ∧ runAt (toks i) f.val = d.bits := by
  obtain ⟨t, ht, u, hu, j, hj, hf⟩ := (argPos_iff hM f).1 h
  refine ⟨(atomAt i t u).args.getD j 0, ?_, ?_⟩
  · have hmem : atomAt i t u ∈ i.db.slices[t] := by
      have : atomAt i t u ∈ gsAt i t := by
        simp only [atomAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu,
          Option.getD_some]; exact List.getElem_mem hu
      rw [gsAt, mem_sliceAtoms] at this
      simpa [List.getD_eq_getElem?_getD, ht] using this
    refine ⟨_, List.getElem_mem ht, _, hmem, ?_⟩
    simp [List.getD_eq_getElem?_getD, hj]
  · rw [hf, runAt_field i ht hu (by simp [fieldNums]; omega)]
    simp [fieldNums]

theorem objVals_eq {x : Fin (wid A kT) → M} {l : List ℕ} (f : ℕ → ℕ)
    (h : ∀ t < l.length, bval (runAt (toks i) (x (iObj A kT t)).val) = f (l.getD t 0)) :
    objVals (toks i) x l.length = l.map f := by
  refine List.ext_getElem (by simp [objVals]) fun t h1 h2 => ?_
  simp only [objVals, List.getElem_map, List.getElem_range]
  rw [h t (by simpa [objVals] using h1), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simpa using h2)]; rfl

theorem sameRun_bval (hM : RepW M (toks i)) {p q : M} (h : SameRun M p q) :
    bval (runAt (toks i) p.val) = bval (runAt (toks i) q.val) := by
  rw [(sameRun_iff hM p q).1 h]

theorem domOK_of_argPos (hM : RepW M (toks i)) {r : Rule} (dflt : M)
    {s : Fin (varsOf r).length → M} (hs : ∀ z, ArgPos M (s z)) :
    DomOK i.db r (νval (toks i) r dflt s) := by
  have key : ∀ z ∈ varsOf r, i.db.InDomain (νval (toks i) r dflt s z) := by
    intro z hz
    obtain ⟨t, ht⟩ := νget_mem dflt s hz
    obtain ⟨d, hd, hrun⟩ := argPos_val hM (hs t)
    simp only [νval, ht, hrun, bval_bits]; exact hd
  exact ⟨fun z hz => key z (mem_varsOf_head hz),
    fun b hb z hz => key z (mem_varsOf_body hb hz)⟩

theorem objCount_tr {k j ii : ℕ} {m : Bool} {r : Rule} {b : TAtom} (hr : π[k]? = some r)
    (hb : r.body[j]? = some b) : objCount π (.tr k j ii m) = b.atom.args.length := by
  simp [objCount, bodyAt, hr, hb]

theorem stepSuccs_spec {o : Option TOp} {m : Bool} {ii : ℕ} {q : ℕ × Bool × ℤ}
    (h : q ∈ stepSuccs o m ii) : q.1 ≤ ii + 1 ∧ ∃ o', o = some o' := by
  rcases o with _ | o
  · cases m <;> simp [stepSuccs] at h
  · refine ⟨?_, o, rfl⟩
    obtain ⟨q1, q2, q3⟩ := q
    cases o <;> cases m <;> simp [stepSuccs] at h ⊢ <;> omega

theorem mem_trLabs {k j ii : ℕ} {m : Bool} (h : Lab.tr k j ii m ∈ trLabs π) :
    ∃ r b, π[k]? = some r ∧ r.body[j]? = some b ∧ ii ≤ b.ops.length := by
  simp only [trLabs, List.mem_flatMap, List.mem_range, Option.mem_toList, List.mem_cons,
    List.not_mem_nil, or_false] at h
  obtain ⟨k', -, r, hr, j', -, b, hb, ii', hii, h⟩ := h
  rcases h with h | h <;> cases h <;> exact ⟨r, b, hr, hb, by omega⟩

/-- The rules are well formed. -/
def WFR (π : Program) : Prop :=
  ∀ r ∈ π, r.head.args.length = r.head.rel.arity ∧
    ∀ b ∈ r.body, b.atom.args.length = b.atom.rel.arity

theorem edgeF_sound (hM : RepW M (toks i)) (hk : 2 ≤ kT)
    (hW1 : opsBound π ≤ M.size ^ (kT - 1))
    (hW2 : M.size ^ (kT - 1) + M.size + opsBound π < M.size ^ kT) (hwf : WFR π)
    {x y : Fin (wid A kT) → M} (h : EdgeF π A kT M x y) : U π i.db (decV π i x) (decV π i y) := by
  rcases h with ⟨p, -, r, hr, b, hb, hI, hx, hy, ht, s, hs, hhead, hargs, hedb⟩ |
    ⟨l, hl, q, hq, hstep⟩ | ⟨p, -, r, hr, b, hb, hI, hx, hy, ht, hobj⟩
  · rw [Option.mem_toList] at hr hb
    have hrm : r ∈ π := List.mem_of_getElem? hr
    rw [decV_node (mem_labList_node hrm) hx,
      decV_tr (mem_labList_tr hr hb (Nat.zero_le _) false) hy, objCount_tr hr hb]
    refine ⟨rfl, rfl, timeOf_congr ht, r, b, hr, hb, hI, rfl, νval (toks i) r (x (iLab A kT)) s,
      ?_, domOK_of_argPos hM _ hs, edbOKF_sound hM hrm hk hW1 hW2 _ s _ hedb, ?_⟩
    · rw [← (hwf r hrm).1]
      exact (objVals_eq _ fun t ht' => (sameRun_bval hM (hhead t ht')).symm).symm
    · exact (objVals_eq _ fun t ht' => (sameRun_bval hM (hargs t ht')).symm).symm
  · cases l with
    | node C => exact absurd hstep id
    | tr k j ii m =>
      obtain ⟨hx, hy, hδ, hobj⟩ := hstep
      obtain ⟨r, b, hr, hb, hii⟩ := mem_trLabs hl
      obtain ⟨hq1, o, ho⟩ := stepSuccs_spec (o := opAt π k j ii) hq
      have hii' : ii < b.ops.length := by
        rw [opAt_eq hr hb] at ho; exact (List.getElem?_eq_some_iff.1 ho).1
      rw [decV_tr (mem_labList_tr hr hb hii m) hx,
        decV_tr (mem_labList_tr hr hb (by omega) q.2.1) hy]
      refine ⟨rfl, rfl, ?_, ?_⟩
      · rw [objCount_tr hr hb, objCount_tr hr hb]
        refine List.ext_getElem (by simp [objVals]) fun t h1 h2 => ?_
        simp only [objVals, List.getElem_map, List.getElem_range]
        simp only [objVals, List.length_map, List.length_range] at h1
        rw [sameRun_bval hM (hobj t (by rw [objCount_tr hr hb]; exact h1))]
      · have e : timeOf i y - timeOf i x = q.2.2 := by
          unfold timeOf; unfold timT at hδ; omega
        rw [trStep_iff, e]
        exact hq
  · rw [Option.mem_toList] at hr hb
    have hrm : r ∈ π := List.mem_of_getElem? hr
    rw [decV_tr (mem_labList_tr hr hb le_rfl false) hx,
      decV_node (mem_labList_node' hI) hy, objCount_tr hr hb]
    refine ⟨rfl, timeOf_congr ht, ?_, r, b, hr, hb, hI, rfl, rfl⟩
    rw [← (hwf r hrm).2 b (List.mem_of_getElem? hb)]
    refine List.ext_getElem (by simp [objVals]) fun t h1 h2 => ?_
    simp only [objVals, List.getElem_map, List.getElem_range]
    simp only [objVals, List.length_map, List.length_range] at h1
    rw [sameRun_bval hM (hobj t h1)]

theorem baseF_sound (hM : RepW M (toks i)) (hk : 2 ≤ kT)
    (hW1 : opsBound π ≤ M.size ^ (kT - 1))
    (hW2 : M.size ^ (kT - 1) + M.size + opsBound π < M.size ^ kT) (hwf : WFR π)
    {y : Fin (wid A kT) → M} (h : BaseF π A kT M y) : Base π i.db (decV π i y) := by
  obtain ⟨r, hr, hno, hy, s, hs, hhead, hedb⟩ := h
  rw [decV_node (mem_labList_node hr) hy]
  refine ⟨r, hr, νval (toks i) r (y (iLab A kT)) s, rfl, ?_, domOK_of_argPos hM _ hs,
    edbOKF_sound hM hr hk hW1 hW2 _ s _ hedb, hno⟩
  rw [← (hwf r hr).1]
  exact (objVals_eq _ fun t ht' => (sameRun_bval hM (hhead t ht')).symm).symm

end Sound

/-! ### Completeness: helpers -/

section Helpers

variable {A kT : ℕ}

/-- A tuple from a label, objects and timestamp digits. -/
def mkTuple {β : Type} (lab : β) (obj : ℕ → β) (tim : Fin kT → β) : Fin (wid A kT) → β :=
  fun idx => if idx.val = 0 then lab else if h : idx.val < 1 + A then obj (idx.val - 1)
    else tim ⟨idx.val - 1 - A, by have := idx.isLt; unfold wid at this; omega⟩

@[simp] theorem mkTuple_lab {β : Type} (lab : β) (obj : ℕ → β) (tim : Fin kT → β) :
    mkTuple (A := A) lab obj tim (iLab A kT) = lab := by simp [mkTuple, iLab]

theorem mkTuple_obj {β : Type} (lab : β) (obj : ℕ → β) (tim : Fin kT → β) {t : ℕ} (ht : t < A) :
    mkTuple (A := A) lab obj tim (iObj A kT t) = obj t := by
  simp [mkTuple, iObj, ht, show 1 + t < 1 + A by omega]

@[simp] theorem mkTuple_tim {β : Type} (lab : β) (obj : ℕ → β) (tim : Fin kT → β) (d : Fin kT) :
    mkTuple (A := A) lab obj tim (iTim A kT d) = tim d := by
  unfold mkTuple
  have h1 : (iTim A kT d).val ≠ 0 := by simp [iTim]
  have h2 : ¬ (iTim A kT d).val < 1 + A := by simp [iTim]
  rw [if_neg h1, dif_neg h2]
  congr 1; apply Fin.ext; simp [iTim]; omega

theorem sameRun_refl {w : List Tok} (hM : RepW M w) (p : M) : SameRun M p p :=
  (sameRun_iff hM p p).2 rfl

theorem exists_argPos (hM : RepW M (toks i)) {d : ℕ} (hd : i.db.InDomain d) :
    ∃ f : M, ArgPos M f ∧ runAt (toks i) f.val = d.bits := by
  obtain ⟨S, hS, g, hg, hdg⟩ := hd
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hS
  have hg' : g ∈ gsAt i t := by
    rw [gsAt, mem_sliceAtoms]; simpa [List.getD_eq_getElem?_getD, ht] using hg
  obtain ⟨u, hu, hgu⟩ := List.getElem_of_mem hg'
  have hat : atomAt i t u = g := by simp [atomAt, List.getD_eq_getElem?_getD, hu, hgu]
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hdg
  have hlt := sStart_add_sLen_lt i ht
  have hend := aStart_lt_end i ht hu
  have hjF : j + 2 ≤ (fieldNums (atomAt i t u)).length := by simp [fieldNums, hat]; omega
  have hle := fStart_le_end i t u hjF
  refine ⟨⟨fStart i t u (j + 2), by have := hM.1; omega⟩,
    (argPos_iff hM _).2 ⟨t, ht, u, hu, j, by rw [hat]; exact hj, rfl⟩, ?_⟩
  rw [runAt_field i ht hu (by simp [fieldNums, hat]; omega)]
  simp [fieldNums, hat, List.getD_eq_getElem?_getD, hj]

theorem runAt_posL (i : Instance) : runAt (toks i) (posL i) = [] :=
  runAt_eq_of _ _ _ (fun d hd => by simp at hd) (fun x => by simp [toks_getElem_L])

theorem edbOK_congr {π : Program} {r : Rule} {ν ν' : ℕ → ℕ}
    (h : ∀ b ∈ r.body, ∀ z ∈ b.atom.args, ν z = ν' z) (τ : ℤ) :
    EdbOK π i.db r ν τ ↔ EdbOK π i.db r ν' τ := by
  have e : ∀ b ∈ r.body, b.atom.ground ν = b.atom.ground ν' := fun b hb => by
    simp only [Atom.ground, GroundAtom.mk.injEq, true_and]
    exact List.map_congr_left (h b hb)
  exact forall₂_congr fun b hb => by rw [e b hb]

theorem domOK_congr {r : Rule} {ν ν' : ℕ → ℕ} (h : ∀ z ∈ varsOf r, ν z = ν' z) :
    DomOK i.db r ν ↔ DomOK i.db r ν' := by
  simp only [DomOK]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun z hz => h z (mem_varsOf_head hz) ▸ h1 z hz,
      fun b hb z hz => h z (mem_varsOf_body hb hz) ▸ h2 b hb z hz⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun z hz => (h z (mem_varsOf_head hz)).symm ▸ h1 z hz,
      fun b hb z hz => (h z (mem_varsOf_body hb hz)).symm ▸ h2 b hb z hz⟩

theorem mem_pairsList {π : Program} {k j : ℕ} {r : Rule} {b : TAtom} (hr : π[k]? = some r)
    (hb : r.body[j]? = some b) : (k, j) ∈ pairsList π := by
  simp only [pairsList, List.mem_flatMap, List.mem_range, Option.mem_toList, List.mem_map]
  exact ⟨k, (List.getElem?_eq_some_iff.1 hr).1, r, hr, j, (List.getElem?_eq_some_iff.1 hb).1, rfl⟩

theorem mem_trLabs_of_labList {π : Program} {k j ii : ℕ} {m : Bool}
    (h : Lab.tr k j ii m ∈ labList π) : Lab.tr k j ii m ∈ trLabs π := by
  simp only [labList, List.mem_append, List.mem_map] at h
  rcases h with ⟨C, -, hC⟩ | h
  · cases hC
  · exact h

/-- The positions at the object slots `t < A` have canonical runs. -/
def Canon (i : Instance) {M : Ordered.Structure tokLang} (x : Fin (wid A kT) → M) : Prop :=
  ∀ t < A, runAt (toks i) (x (iObj A kT t)).val = (bval (runAt (toks i) (x (iObj A kT t)).val)).bits

theorem canon_of_bits {w : List Tok} {p : M} {d : ℕ} (h : runAt w p.val = d.bits) :
    runAt w p.val = (bval (runAt w p.val)).bits := by
  rw [h, bval_bits]

end Helpers

/-! ### Completeness -/

section Complete

variable {π : Program} {A kT : ℕ}

/-- Positions of arguments for the variables of a rule, with the values of an assignment. -/
noncomputable def posOf (hM : RepW M (toks i)) (r : Rule) (ν : ℕ → ℕ)
    (hdom : ∀ z ∈ varsOf r, i.db.InDomain (ν z)) : Fin (varsOf r).length → M :=
  fun t => Classical.choose (exists_argPos hM (hdom ((varsOf r)[t.val]'t.isLt)
    (List.getElem_mem t.isLt)))

theorem posOf_spec (hM : RepW M (toks i)) (r : Rule) (ν : ℕ → ℕ)
    (hdom : ∀ z ∈ varsOf r, i.db.InDomain (ν z)) (t : Fin (varsOf r).length) :
    ArgPos M (posOf hM r ν hdom t) ∧
      runAt (toks i) (posOf hM r ν hdom t).val = (ν ((varsOf r)[t.val]'t.isLt)).bits :=
  Classical.choose_spec (exists_argPos hM (hdom ((varsOf r)[t.val]'t.isLt)
    (List.getElem_mem t.isLt)))

theorem posOf_get (hM : RepW M (toks i)) (r : Rule) (ν : ℕ → ℕ)
    (hdom : ∀ z ∈ varsOf r, i.db.InDomain (ν z)) (dflt : M) {z : ℕ} (hz : z ∈ varsOf r) :
    runAt (toks i) (νget dflt (varsOf r) (posOf hM r ν hdom) z).val = (ν z).bits := by
  have h := List.idxOf_lt_length_of_mem hz
  have := (posOf_spec hM r ν hdom ⟨_, h⟩).2
  have e : (varsOf r)[(varsOf r).idxOf z] = z := List.getElem_idxOf h
  rw [e] at this
  simp only [νget, dif_pos h]
  exact this

theorem dom_of_domOK {r : Rule} {ν : ℕ → ℕ} (h : DomOK i.db r ν) :
    ∀ z ∈ varsOf r, i.db.InDomain (ν z) := by
  intro z hz
  simp only [varsOf, List.mem_dedup, List.mem_append, List.mem_flatMap] at hz
  rcases hz with hz | ⟨b, hb, hz⟩
  · exact h.1 z hz
  · exact h.2 b hb z hz

theorem νval_posOf (hM : RepW M (toks i)) (r : Rule) (ν : ℕ → ℕ)
    (hdom : ∀ z ∈ varsOf r, i.db.InDomain (ν z)) (dflt : M) {z : ℕ} (hz : z ∈ varsOf r) :
    νval (toks i) r dflt (posOf hM r ν hdom) z = ν z := by
  rw [νval, posOf_get hM r ν hdom dflt hz, bval_bits]

/-- The filler position, whose run is empty. -/
noncomputable def filler (hM : RepW M (toks i)) : M :=
  ⟨posL i, by have := posS_lt_size hM; simp [posS] at this; omega⟩

theorem filler_run (hM : RepW M (toks i)) : runAt (toks i) (filler hM).val = [] := runAt_posL i

/-- Good representations: canonical objects and a valid label code. -/
def GoodRep (π : Program) (i : Instance) {M : Ordered.Structure tokLang}
    (x : Fin (wid A kT) → M) : Prop :=
  Canon i x ∧ (decV π i x).1.lab ∈ labList π ∧ (x (iLab A kT)).val = code π (decV π i x).1.lab

theorem labPos_lt (hlab : (labList π).length ≤ M.size) {l : Lab} (hl : l ∈ labList π) :
    code π l < M.size := lt_of_lt_of_le (code_lt hl) hlab

theorem edgeF_complete (hM : RepW M (toks i)) (hk : 2 ≤ kT)
    (hW1 : opsBound π ≤ M.size ^ (kT - 1))
    (hW2 : M.size ^ (kT - 1) + M.size + opsBound π < M.size ^ kT) (hwf : WFR π)
    (hA : ∀ l ∈ labList π, objCount π l ≤ A) (hlab : (labList π).length ≤ M.size)
    {x : Fin (wid A kT) → M} (hx : GoodRep π i x) {v : Vx × ℤ}
    (huv : U π i.db (decV π i x) v)
    (hv : ∃ rr < M.size ^ kT, v.2 = i.db.start - (M.size ^ (kT - 1) : ℕ) + (rr : ℕ)) :
    ∃ y, GoodRep π i y ∧ decV π i y = v ∧ EdgeF π A kT M x y := by
  classical
  obtain ⟨hxc, hxm, hxl⟩ := hx
  obtain ⟨rr, hrr, hv2⟩ := hv
  obtain ⟨w', τ'⟩ := v
  simp only at hv2
  generalize hdx : decV π i x = u at huv hxm hxl
  obtain ⟨vx, τ⟩ := u
  simp only at hxm hxl
  cases vx with
  | node C c =>
    have hd := decV_node (i := i) hxm hxl
    rw [hdx] at hd
    simp only [Prod.mk.injEq, Vx.node.injEq] at hd
    obtain ⟨⟨-, hc⟩, hτ⟩ := hd
    cases w' with
    | node => exact absurd huv id
    | tr k j ii d m =>
      obtain ⟨rfl, rfl, hττ, r, b, hr, hb, hI, rfl, ν, hhc, hdom, hedb, hhd⟩ := huv
      subst hττ
      have hrm : r ∈ π := List.mem_of_getElem? hr
      have hbm : b ∈ r.body := List.mem_of_getElem? hb
      have hdom' := dom_of_domOK hdom
      let ps := posOf hM r ν hdom'
      have hlm := mem_labList_tr hr hb (Nat.zero_le _) false
      have hAc : b.atom.args.length ≤ A := by
        have := hA _ hlm; rwa [objCount_tr hr hb] at this
      have hAh : r.head.args.length ≤ A := by
        have := hA _ (mem_labList_node hrm); simp only [objCount] at this
        rw [(hwf r hrm).1]; exact this
      let y : Fin (wid A kT) → M := mkTuple (A := A) ⟨code π (.tr k j 0 false), labPos_lt hlab hlm⟩
        (fun t => if t < b.atom.args.length then
          νget (filler hM) (varsOf r) ps (b.atom.args.getD t 0) else filler hM) (timT A kT x)
      have hyo : ∀ t < b.atom.args.length, runAt (toks i) (y (iObj A kT t)).val =
          (ν (b.atom.args.getD t 0)).bits := by
        intro t ht
        simp only [y, mkTuple_obj _ _ _ (show t < A by omega), if_pos ht]
        exact posOf_get hM r ν hdom' _ (mem_varsOf_body hbm (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]; exact List.getElem_mem ht))
      have hyl : (y (iLab A kT)).val = code π (.tr k j 0 false) := by simp [y]
      have hdy : decV π i y = (.tr k j 0 d false, τ') := by
        rw [decV_tr hlm hyl, objCount_tr hr hb, ← hhd, hτ]
        refine Prod.ext ?_ (timeOf_congr fun dd => by simp [y, timT])
        simp only [Vx.tr.injEq, true_and, and_true]
        refine objVals_eq _ fun t ht => ?_
        rw [hyo t ht, bval_bits]
      refine ⟨y, ⟨fun t ht => ?_, by rw [hdy]; exact hlm, by rw [hdy]; exact hyl⟩, hdy,
        .inl ⟨(k, j), mem_pairsList hr hb, r, Option.mem_toList.2 hr, b, Option.mem_toList.2 hb,
          hI, hxl, hyl, fun dd => by simp [y, timT], ps, fun z => (posOf_spec hM r ν hdom' z).1,
          fun t ht => ?_, fun t ht => ?_, ?_⟩⟩
      · by_cases h : t < b.atom.args.length
        · exact canon_of_bits (hyo t h)
        · have e : y (iObj A kT t) = filler hM := by simp only [y, mkTuple_obj _ _ _ ht, if_neg h]
          rw [e]; exact canon_of_bits (d := 0) (filler_run hM)
      · rw [sameRun_iff hM, posOf_get hM r ν hdom' _ (mem_varsOf_head (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]; exact List.getElem_mem ht)),
          hxc t (by omega)]
        congr 1
        have this : c = r.head.args.map ν := hhc.symm
        rw [hc] at this
        have e1 : ((List.range r.head.rel.arity).map fun t =>
            bval (runAt (toks i) (x (iObj A kT t)).val))[t]? = (r.head.args.map ν)[t]? := by
          rw [← this]; rfl
        rw [List.getElem?_map, List.getElem?_range (by rw [← (hwf r hrm).1]; exact ht),
          List.getElem?_map, List.getElem?_eq_getElem ht] at e1
        simp only [Option.map_some, Option.some.injEq] at e1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
        exact e1.symm
      · have hz : b.atom.args.getD t 0 ∈ varsOf r := mem_varsOf_body hbm (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]; exact List.getElem_mem ht)
        rw [sameRun_iff hM, posOf_get hM r ν hdom' _ hz, hyo t ht]
      · refine edbOKF_complete hM hrm hk hW1 hW2 _ ps _ (fun t => canon_of_bits
          (posOf_spec hM r ν hdom' t).2) ?_
        rw [edbOK_congr (ν' := ν) (fun b' hb' z hz => νval_posOf hM r ν hdom' _
          (mem_varsOf_body hb' hz))]
        rw [hτ] at hedb
        exact hedb
  | tr k j ii d0 m =>
    have hd := decV_tr (i := i) hxm hxl
    rw [hdx] at hd
    simp only [Prod.mk.injEq, Vx.tr.injEq] at hd
    obtain ⟨⟨-, -, -, hd0, -⟩, hτ⟩ := hd
    obtain ⟨r, b, hr, hb, hii⟩ := mem_trLabs (mem_trLabs_of_labList hxm)
    have hcnt : objCount π (.tr k j ii m) ≤ A := hA _ hxm
    rw [objCount_tr hr hb] at hcnt
    cases w' with
    | node C c =>
      obtain ⟨rfl, rfl, rfl, r', b', hr', hb', hI, hlen, rfl⟩ := huv
      rw [hr] at hr'; cases hr'
      rw [hb] at hb'; cases hb'
      have hlm := mem_labList_node' hI
      let y : Fin (wid A kT) → M := mkTuple (A := A) ⟨code π (.node b.atom.rel), labPos_lt hlab hlm⟩
        (fun t => x (iObj A kT t)) (timT A kT x)
      have hyl : (y (iLab A kT)).val = code π (.node b.atom.rel) := by simp [y]
      have harity := (hwf r (List.mem_of_getElem? hr)).2 b (List.mem_of_getElem? hb)
      have hdy : decV π i y = (.node b.atom.rel c, τ') := by
        rw [decV_node hlm hyl, hτ]
        refine Prod.ext ?_ (timeOf_congr fun dd => by simp [y, timT])
        simp only [Vx.node.injEq, true_and]
        rw [hd0, objCount_tr hr hb, ← harity]
        refine List.ext_getElem (by simp [objVals]) fun t h1 h2 => ?_
        simp only [objVals, List.getElem_map, List.getElem_range]
        simp only [objVals, List.length_map, List.length_range] at h1
        simp [y, mkTuple_obj _ _ _ (show t < A by omega)]
      refine ⟨y, ⟨fun t ht => by simp only [y, mkTuple_obj _ _ _ ht]; exact hxc t ht,
        by rw [hdy]; exact hlm, by rw [hdy]; exact hyl⟩, hdy,
        .inr (.inr ⟨(k, j), mem_pairsList hr hb, r, Option.mem_toList.2 hr, b,
          Option.mem_toList.2 hb, hI, by rw [hlen]; exact hxl, hyl, fun dd => by simp [y, timT],
          fun t ht => ?_⟩)⟩
      simp only [y, mkTuple_obj _ _ _ (show t < A by omega)]
      exact sameRun_refl hM _
    | tr k' j' ii' d' m' =>
      obtain ⟨hk', hj', hd', hst⟩ := huv
      subst k' j' d'
      have hτ' : timeOf i x = τ := hτ.symm
      rw [opAt_eq hr hb] at hst
      have hq : (ii', m', τ' - τ) ∈ stepSuccs (opAt π k j ii) m ii := by
        rw [← trStep_iff, opAt_eq hr hb]; exact hst
      obtain ⟨hq1, o, ho⟩ := stepSuccs_spec hq
      have hii2 : ii < b.ops.length := by
        rw [opAt_eq hr hb] at ho; exact (List.getElem?_eq_some_iff.1 ho).1
      have hlm := mem_labList_tr hr hb (show ii' ≤ b.ops.length by simp at hq1; omega) m'
      let T' : Fin kT → M := ofRank M kT rr hrr
      let y : Fin (wid A kT) → M := mkTuple (A := A) ⟨code π (.tr k j ii' m'), labPos_lt hlab hlm⟩
        (fun t => x (iObj A kT t)) T'
      have hyl : (y (iLab A kT)).val = code π (.tr k j ii' m') := by simp [y]
      have hty : timeOf i y = τ' := by
        rw [hv2]; unfold timeOf
        have : (fun d => y (iTim A kT d)) = T' := by funext d; simp [y]
        rw [this, lexRank_ofRank]
      have hdy : decV π i y = (.tr k j ii' d0 m', τ') := by
        rw [decV_tr hlm hyl, hty, hd0, objCount_tr hr hb, objCount_tr hr hb]
        congr 2
        refine List.ext_getElem (by simp [objVals]) fun t h1 h2 => ?_
        simp only [objVals, List.getElem_map, List.getElem_range]
        simp only [objVals, List.length_map, List.length_range] at h1
        simp [y, mkTuple_obj _ _ _ (show t < A by omega)]
      refine ⟨y, ⟨fun t ht => by simp only [y, mkTuple_obj _ _ _ ht]; exact hxc t ht,
        by rw [hdy]; exact hlm, by rw [hdy]; exact hyl⟩, hdy,
        .inr (.inl ⟨.tr k j ii m, mem_trLabs_of_labList hxm, (ii', m', τ' - τ), hq,
          hxl, hyl, ?_, fun t ht => ?_⟩)⟩
      · have hyT : timT A kT y = T' := by funext d; simp [y, timT]
        have e1 : i.db.start - ((M.size ^ (kT - 1) : ℕ) : ℤ) + ((lexRank (timT A kT x) : ℕ) : ℤ) =
            τ := hτ'
        have e2 : i.db.start - ((M.size ^ (kT - 1) : ℕ) : ℤ) + ((lexRank T' : ℕ) : ℤ) = τ' := by
          rw [← hty]; unfold timeOf; rw [← hyT]; rfl
        rw [hyT]
        show (lexRank T' : ℤ) = lexRank (timT A kT x) + (τ' - τ)
        omega
      · rw [objCount_tr hr hb] at ht
        simp only [y, mkTuple_obj _ _ _ (show t < A by omega)]
        exact sameRun_refl hM _

theorem baseF_complete (hM : RepW M (toks i)) (hk : 2 ≤ kT)
    (hW1 : opsBound π ≤ M.size ^ (kT - 1))
    (hW2 : M.size ^ (kT - 1) + M.size + opsBound π < M.size ^ kT) (hwf : WFR π)
    (hA : ∀ l ∈ labList π, objCount π l ≤ A)
    {y : Fin (wid A kT) → M} (hy : GoodRep π i y) (hb : Base π i.db (decV π i y)) :
    BaseF π A kT M y := by
  classical
  obtain ⟨hyc, hym, hyl⟩ := hy
  generalize hdy : decV π i y = u at hb hym hyl
  obtain ⟨vy, τ⟩ := u
  cases vy with
  | tr => exact absurd hb id
  | node C c =>
    simp only at hym hyl
    have hd := decV_node (i := i) hym hyl
    rw [hdy] at hd
    simp only [Prod.mk.injEq, Vx.node.injEq] at hd
    obtain ⟨⟨-, hc⟩, hτ⟩ := hd
    obtain ⟨r, hr, ν, hC, hhc, hdom, hedb, hno⟩ := hb
    simp only at hC hhc hedb
    subst hC
    have hdom' := dom_of_domOK hdom
    have hAh : r.head.args.length ≤ A := by
      have := hA _ (mem_labList_node hr); simp only [objCount] at this
      rw [(hwf r hr).1]; exact this
    refine ⟨r, hr, hno, hyl, posOf hM r ν hdom', fun z => (posOf_spec hM r ν hdom' z).1,
      fun t ht => ?_, ?_⟩
    · rw [sameRun_iff hM, posOf_get hM r ν hdom' _ (mem_varsOf_head (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]; exact List.getElem_mem ht)),
        hyc t (by omega)]
      congr 1
      have this : c = r.head.args.map ν := hhc.symm
      rw [hc] at this
      have e1 : ((List.range r.head.rel.arity).map fun t =>
          bval (runAt (toks i) (y (iObj A kT t)).val))[t]? = (r.head.args.map ν)[t]? := by
        rw [← this]; rfl
      rw [List.getElem?_map, List.getElem?_range (by rw [← (hwf r hr).1]; exact ht),
        List.getElem?_map, List.getElem?_eq_getElem ht] at e1
      simp only [Option.map_some, Option.some.injEq] at e1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
      exact e1.symm
    · refine edbOKF_complete hM hr hk hW1 hW2 _ _ _ (fun t => canon_of_bits
        (posOf_spec hM r ν hdom' t).2) ?_
      rw [edbOK_congr (ν' := ν) (fun b' hb' z hz => νval_posOf hM r ν hdom' _
        (mem_varsOf_body hb' hz))]
      rw [hτ] at hedb
      exact hedb

end Complete

end Proof
