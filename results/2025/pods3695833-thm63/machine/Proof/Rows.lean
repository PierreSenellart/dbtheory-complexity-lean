import Proof.Syms

/-! # Structure of the state words -/

namespace ProofSyms

def clauseRows (cls : List (List Ent)) (γ : List Bool) : List Row :=
  cls.filterMap (fun c => if satPre c γ then none else some ⟨c.drop γ.length, γ, false⟩)

def clauseSyms (cls : List (List Ent)) (γ : List Bool) : List Sym :=
  symsOfRows (clauseRows cls γ)

theorem symsOfRows_rowsOf (cls : List (List Ent)) (n : ℕ) (γ : List Bool) :
    symsOfRows (rowsOf cls n γ) =
      (List.replicate (n - γ.length) Ent.Z).map .ent ++ γ.map .mark ++ .eoh :: clauseSyms cls γ := by
  simp [symsOfRows, rowsOf, rowSyms, termOf, clauseSyms, clauseRows]

/-- The marks of the header row. -/
def hdrMarks (syms : List Sym) : List Bool :=
  ((syms.dropWhile isEnt).takeWhile isMark).map markBit

theorem dropWhile_ents (es : List Ent) (l : List Sym) :
    (es.map Sym.ent ++ l).dropWhile isEnt = l.dropWhile isEnt := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, List.cons_append, List.dropWhile_cons_of_pos (by rfl)]; exact ih

theorem markBit_map (ms : List Bool) : (ms.map Sym.mark).map markBit = ms := by
  simp [List.map_map, Function.comp_def, markBit]

theorem takeWhile_marks (ms : List Bool) (t : Sym) (ht : isMark t = false) (rest : List Sym) :
    (ms.map Sym.mark ++ t :: rest).takeWhile isMark = ms.map Sym.mark := by
  induction ms with
  | nil => simp [ht]
  | cons m ms ih =>
    rw [List.map_cons, List.cons_append, List.takeWhile_cons_of_pos (by rfl), ih]

theorem hdrMarks_eq (es : List Ent) (ms : List Bool) (t : Sym) (ht : isMark t = false)
    (ht' : isEnt t = false) (rest : List Sym) :
    hdrMarks (es.map .ent ++ ms.map .mark ++ t :: rest) = ms := by
  simp only [hdrMarks]
  rw [List.append_assoc, dropWhile_ents]
  have h1 : (ms.map Sym.mark ++ t :: rest).dropWhile isEnt = ms.map .mark ++ t :: rest := by
    cases ms with
    | nil => simp [ht']
    | cons m ms => simp [isEnt]
  rw [h1, takeWhile_marks ms t ht rest, markBit_map]

theorem st_hdrMarks (cls : List (List Ent)) (n : ℕ) (hv : Valid cls n) (γ : List Bool)
    (hγ : γ.length ≤ n) : hdrMarks (symsOf (st (encF cls n) γ)) = γ := by
  rw [st_eq cls n hv γ hγ, symsOf_encSyms, symsOfRows_rowsOf]
  exact hdrMarks_eq _ _ _ rfl rfl _

theorem st_inj (cls : List (List Ent)) (n : ℕ) (hv : Valid cls n) {γ γ' : List Bool}
    (hγ : γ.length ≤ n) (hγ' : γ'.length ≤ n) (h : st (encF cls n) γ = st (encF cls n) γ') :
    γ = γ' := by
  rw [← st_hdrMarks cls n hv γ hγ, ← st_hdrMarks cls n hv γ' hγ', h]

theorem symsOfRows_eq_concat (rows : List Row) (h : rows ≠ []) :
    ∃ pre hd, symsOfRows rows = pre ++ [termOf hd] := by
  induction rows using List.reverseRecOn with
  | nil => exact absurd rfl h
  | append_singleton rows r _ =>
    refine ⟨symsOfRows rows ++ r.ents.map .ent ++ r.marks.map .mark, r.hdr, ?_⟩
    simp [symsOfRows, rowSyms]

theorem symsOf_append_code (L : List Sym) (s : Sym) :
    symsOf (encSyms L ++ scode s) = L ++ [s] := by
  have : encSyms L ++ scode s = encSyms (L ++ [s]) := by simp [encSyms]
  rw [this, symsOf_encSyms]

theorem st_ne_leaf (cls : List (List Ent)) (n : ℕ) (hv : Valid cls n) (γ γ' : List Bool)
    (hγ : γ.length ≤ n) (hγ' : γ'.length ≤ n) (b : Bool) :
    st (encF cls n) γ ≠ st (encF cls n) γ' ++ scode (.mark b) := by
  intro h
  rw [st_eq cls n hv γ hγ, st_eq cls n hv γ' hγ'] at h
  have h2 := congrArg symsOf h
  rw [symsOf_encSyms, symsOf_append_code] at h2
  obtain ⟨pre, hd, hpre⟩ := symsOfRows_eq_concat (rowsOf cls n γ) (by simp [rowsOf])
  rw [hpre] at h2
  have := congrArg List.getLast? h2
  simp only [List.getLast?_append, List.getLast?_singleton] at this
  cases hd <;> simp [termOf] at this

/-- The number of variables: the number of leading entries (of the header row). -/
def nOf (I : List Bool) : ℕ := ((symsOf I).takeWhile isEnt).length

theorem takeWhile_ents (es : List Ent) (t : Sym) (ht : isEnt t = false) (rest : List Sym) :
    (es.map Sym.ent ++ t :: rest).takeWhile isEnt = es.map Sym.ent := by
  induction es with
  | nil => simp [ht]
  | cons e es ih =>
    rw [List.map_cons, List.cons_append, List.takeWhile_cons_of_pos (by rfl), ih]

theorem nOf_encF (cls : List (List Ent)) (n : ℕ) : nOf (encF cls n) = n := by
  simp only [nOf, encF, symsOf_encSyms, symsOfRows_rowsOf, List.length_nil, Nat.sub_zero,
    List.map_nil, List.append_nil]
  rw [takeWhile_ents _ _ rfl]
  simp

/-- The state reached by `γ` consists of the header row only. -/
def IsModel (I γ : List Bool) : Prop := ∃ ms : List Bool, symsOf (st I γ) = ms.map .mark ++ [.eoh]

theorem marks_eoh_inj (xs ys : List Bool) (R R' : List Sym)
    (h : xs.map Sym.mark ++ .eoh :: R = ys.map Sym.mark ++ .eoh :: R') : xs = ys ∧ R = R' := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simpa using h
    | cons y ys => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Sym.mark.injEq] at h
      obtain ⟨rfl, h⟩ := h
      exact ⟨by rw [(ih ys h).1], (ih ys h).2⟩

theorem clauseSyms_eq_nil_iff (cls : List (List Ent)) (γ : List Bool) :
    clauseSyms cls γ = [] ↔ ∀ c ∈ cls, satPre c γ = true := by
  simp only [clauseSyms, symsOfRows, List.flatMap_eq_nil_iff, clauseRows]
  constructor
  · intro h c hc
    by_contra hs
    have := h ⟨c.drop γ.length, γ, false⟩ (List.mem_filterMap.2 ⟨c, hc, by simp [hs]⟩)
    simp [rowSyms] at this
  · intro h r hr
    obtain ⟨c, hc, hr⟩ := List.mem_filterMap.1 hr
    simp [h c hc] at hr

theorem isModel_iff (cls : List (List Ent)) (n : ℕ) (hv : Valid cls n) (γ : List Bool)
    (hγ : γ.length = n) : IsModel (encF cls n) γ ↔ ∀ c ∈ cls, satPre c γ = true := by
  rw [← clauseSyms_eq_nil_iff]
  simp only [IsModel, st_eq cls n hv γ hγ.le, symsOf_encSyms, symsOfRows_rowsOf, hγ,
    Nat.sub_self, List.replicate_zero, List.map_nil, List.nil_append]
  constructor
  · rintro ⟨ms, h⟩
    exact (marks_eoh_inj _ _ _ _ h).2
  · intro h; exact ⟨γ, by rw [h]⟩

theorem length_rowSyms_rowsOf (cls : List (List Ent)) (n : ℕ) (hv : Valid cls n)
    (γ : List Bool) (hγ : γ.length ≤ n) :
    (symsOfRows (rowsOf cls n γ)).length = (n + 1) * (1 + (clauseRows cls γ).length) := by
  have key : ∀ rows : List Row, (∀ r ∈ rows, (rowSyms r).length = n + 1) →
      (symsOfRows rows).length = (n + 1) * rows.length := by
    intro rows h
    induction rows with
    | nil => rfl
    | cons r rows ih =>
      simp only [symsOfRows, List.flatMap_cons, List.length_append, List.length_cons] at *
      rw [h r (List.mem_cons_self ..), ih (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))]
      ring
  rw [key]
  · simp [rowsOf, clauseRows]; ring
  · intro r hr
    simp only [rowsOf, List.mem_cons, List.mem_filterMap] at hr
    rcases hr with rfl | ⟨c, hc, hr⟩
    · simp [rowSyms]; omega
    · split at hr
      · cases hr
      · cases hr; simp [rowSyms, hv c hc]; omega

theorem clauseRows_nil (cls : List (List Ent)) : (clauseRows cls []).length = cls.length := by
  simp [clauseRows, satPre]

theorem length_st_le (cls : List (List Ent)) (n : ℕ) (hv : Valid cls n) (γ : List Bool)
    (hγ : γ.length ≤ n) : (st (encF cls n) γ).length ≤ (encF cls n).length := by
  rw [st_eq cls n hv γ hγ, encF, length_encSyms, length_encSyms,
    length_rowSyms_rowsOf cls n hv γ hγ, length_rowSyms_rowsOf cls n hv [] (by simp)]
  have : (clauseRows cls γ).length ≤ (clauseRows cls []).length := by
    rw [clauseRows_nil]; exact List.length_filterMap_le _ _
  have := Nat.mul_le_mul_left (n + 1) (Nat.add_le_add_left this 1)
  omega

theorem clauseSyms_last (cls : List (List Ent)) (γ : List Bool) :
    (clauseSyms cls γ).getLastD .eoh ≠ .mark true := by
  by_cases h : clauseRows cls γ = []
  · simp [clauseSyms, h, symsOfRows]
  · obtain ⟨pre, hd, hpre⟩ := symsOfRows_eq_concat _ h
    simp only [clauseSyms, hpre]
    simp [List.getLastD_eq_getLast?, termOf]
    split <;> simp

end ProofSyms
