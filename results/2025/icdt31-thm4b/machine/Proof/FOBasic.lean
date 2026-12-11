import Proof.Reduce

/-!
# Basic definable predicates on token structures

Position arithmetic, tokens and runs of bits, with their FO(TC) definitions and their meaning
on the structure of a list of tokens.
-/

namespace Proof

open FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered Proof.FO

/-- The structure of `M` is that of the token list `w`, padded. -/
def RepW (M : Ordered.Structure tokLang) (w : List Tok) : Prop :=
  w.length < M.size ∧ ∀ (x : Tok) (p : M), TokAt M x p ↔ w[p.val]? = some x

/-! ### Runs of bits in lists of tokens -/

/-- The bits at the head of a list of tokens. -/
def run : List Tok → List Bool
  | [] => []
  | Tok.b x :: w => x :: run w
  | _ :: _ => []

/-- The run of bits at a position. -/
def runAt (w : List Tok) (n : ℕ) : List Bool := run (w.drop n)

theorem run_length_le (w : List Tok) : (run w).length ≤ w.length := by
  induction w with
  | nil => simp [run]
  | cons t w ih => cases t <;> simp [run] <;> omega

theorem run_getElem (w : List Tok) {d : ℕ} (hd : d < (run w).length) :
    w[d]? = some (Tok.b ((run w)[d])) := by
  induction w generalizing d with
  | nil => simp [run] at hd
  | cons t w ih =>
    cases t with
    | b x =>
      cases d with
      | zero => simp [run]
      | succ d =>
        simp only [run, List.length_cons] at hd
        simp only [run, List.getElem?_cons_succ, List.getElem_cons_succ]
        exact ih (by omega)
    | _ => simp [run] at hd

theorem run_end (w : List Tok) : ∀ x, w[(run w).length]? ≠ some (Tok.b x) := by
  induction w with
  | nil => simp [run]
  | cons t w ih => cases t <;> simp [run, ih]

theorem runAt_length_le (w : List Tok) (n : ℕ) : n + (runAt w n).length ≤ w.length ∨
    w.length ≤ n := by
  have := run_length_le (w.drop n)
  simp only [runAt, List.length_drop] at *
  omega

theorem runAt_getElem (w : List Tok) (n : ℕ) {d : ℕ} (hd : d < (runAt w n).length) :
    w[n + d]? = some (Tok.b ((runAt w n)[d])) := by
  have := run_getElem (w.drop n) hd
  rwa [List.getElem?_drop] at this

theorem runAt_end (w : List Tok) (n : ℕ) (x : Bool) :
    w[n + (runAt w n).length]? ≠ some (Tok.b x) := by
  have := run_end (w.drop n) x
  rwa [List.getElem?_drop] at this

theorem run_bits (l : List Bool) (t : Tok) (ht : ∀ x, t ≠ Tok.b x) (rest : List Tok) :
    run (l.map Tok.b ++ t :: rest) = l := by
  induction l with
  | nil => cases t <;> simp_all [run]
  | cons x l ih => simp [run, ih]

theorem runAt_eq_of (w : List Tok) (n : ℕ) (l : List Bool)
    (h1 : ∀ d (hd : d < l.length), w[n + d]? = some (Tok.b l[d]))
    (h2 : ∀ x, w[n + l.length]? ≠ some (Tok.b x)) : runAt w n = l := by
  simp only [runAt]
  induction l generalizing n with
  | nil =>
    rcases h : w.drop n with _ | ⟨t, w'⟩
    · simp [run]
    · have : w[n]? = some t := by
        have := congrArg (·[0]?) h
        simpa [List.getElem?_drop] using this
      cases t with
      | b x => exact absurd this (by simpa using h2 x)
      | _ => simp [run]
  | cons x l ih =>
    have hx := h1 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hx
    rw [List.drop_eq_getElem_cons (by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at hx; cases hx)]
    rw [List.getElem?_eq_getElem (by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at hx; cases hx)] at hx
    simp only [Option.some.injEq] at hx
    rw [hx]
    simp only [run]
    rw [ih (n + 1) (fun d hd => by
      have := h1 (d + 1) (by simp; omega); simpa [Nat.add_assoc, Nat.add_comm 1 d] using this)
      (fun y => by have := h2 y; simpa [Nat.add_assoc, Nat.add_comm 1] using this)]

/-! ### Position arithmetic -/

namespace FO

variable {α : Type}

theorem def_succ (a b : α) : Def tokLang α fun _ v => (v b).val = (v a).val + 1 :=
  ((Def.isOne (L := tokLang) (α := Option α) none).and (Def.add (some a) none (some b))).ex.congr
    fun M v => by
      constructor
      · rintro ⟨o, h1, h2⟩; simp only [Option.elim] at h1 h2; omega
      · intro h; exact ⟨⟨1, by have := M.size_ge_two; omega⟩, rfl, by simp only [Option.elim]; omega⟩

theorem def_addC (a b : α) (c : ℕ) : Def tokLang α fun _ v => (v b).val = (v a).val + c := by
  induction c generalizing b α with
  | zero => exact (Def.eq a b).congr fun M v => by rw [Fin.ext_iff]; simp [eq_comm]
  | succ c ih =>
    refine ((ih (some a) none).and (def_succ none (some b))).ex.congr fun M v => ?_
    simp only [Option.elim]
    constructor
    · rintro ⟨o, h1, h2⟩; omega
    · intro h; exact ⟨⟨(v a).val + c, by omega⟩, rfl, by simp only; omega⟩

theorem def_isConst (a : α) (c : ℕ) : Def tokLang α fun _ v => (v a).val = c :=
  ((Def.isZero (L := tokLang) (α := Option α) none).and (def_addC none (some a) c)).ex.congr
    fun M v => by
      simp only [Option.elim]
      constructor
      · rintro ⟨o, h1, h2⟩; omega
      · intro h; exact ⟨⟨0, by have := M.size_ge_two; omega⟩, rfl, by simp only; omega⟩

theorem def_tok (x : Tok) (a : α) : Def tokLang α fun M v => TokAt M x (v a) :=
  Def.rel (tokRel x) a

end FO

/-! ### Bits and runs -/

/-- A bit token. -/
def IsBit (M : Ordered.Structure tokLang) (p : M) : Prop :=
  TokAt M (.b false) p ∨ TokAt M (.b true) p

/-- `e` ends the run of bits starting at `p`. -/
def RunEnd (M : Ordered.Structure tokLang) (p e : M) : Prop :=
  p ≤ e ∧ ¬ IsBit M e ∧ ∀ q : M, p ≤ q → q < e → IsBit M q

/-- The runs of bits at `p` and `q` are equal. -/
def SameRun (M : Ordered.Structure tokLang) (p q : M) : Prop :=
  ∃ e₁ e₂ d : M, RunEnd M p e₁ ∧ RunEnd M q e₂ ∧ p.val + d.val = e₁.val ∧
    q.val + d.val = e₂.val ∧ ∀ d' u u' : M, p.val + d'.val = u.val → q.val + d'.val = u'.val →
      u < e₁ → (TokAt M (.b true) u ↔ TokAt M (.b true) u')

namespace FO

variable {α : Type}

theorem def_isBit (a : α) : Def tokLang α fun M v => IsBit M (v a) :=
  (def_tok _ a).or (def_tok _ a)

theorem def_runEnd (a b : α) : Def tokLang α fun M v => RunEnd M (v a) (v b) :=
  ((Def.le a b).and ((def_isBit b).not.and
    (((Def.le (some a) none).imp ((Def.lt none (some b)).imp (def_isBit none))).all))).congr
    fun M v => Iff.rfl

theorem def_sameRun (a b : α) : Def tokLang α fun M v => SameRun M (v a) (v b) := by
  have inner : Def tokLang (α ⊕ Fin 3) fun M v =>
      RunEnd M (v (.inl a)) (v (.inr 0)) ∧ RunEnd M (v (.inl b)) (v (.inr 1)) ∧
      (v (.inl a)).val + (v (.inr 2)).val = (v (.inr 0)).val ∧
      (v (.inl b)).val + (v (.inr 2)).val = (v (.inr 1)).val ∧
      ∀ ys : Fin 3 → M, (v (.inl a)).val + (ys 0).val = (ys 1).val →
        (v (.inl b)).val + (ys 0).val = (ys 2).val → ys 1 < v (.inr 0) →
          (TokAt M (.b true) (ys 1) ↔ TokAt M (.b true) (ys 2)) := by
    refine (def_runEnd _ _).and ((def_runEnd _ _).and ((Def.add _ _ _).and
      ((Def.add _ _ _).and ?_)))
    exact ((Def.add (L := tokLang) (α := (α ⊕ Fin 3) ⊕ Fin 3) (.inl (.inl a)) (.inr 0) (.inr 1)).imp
      ((Def.add (L := tokLang) (α := (α ⊕ Fin 3) ⊕ Fin 3) (.inl (.inl b)) (.inr 0) (.inr 2)).imp
      ((Def.lt (L := tokLang) (α := (α ⊕ Fin 3) ⊕ Fin 3) (.inr 1) (.inl (.inr 0))).imp
      ((def_tok _ (.inr 1)).iff (def_tok _ (.inr 2)))))).alls
  refine inner.exs.congr fun M v => ?_
  simp only [SameRun, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨xs, h1, h2, h3, h4, h5⟩
    exact ⟨xs 0, xs 1, xs 2, h1, h2, h3, h4, fun d' u u' hu hu' hlt => h5 ![d', u, u'] hu hu' hlt⟩
  · rintro ⟨e₁, e₂, d, h1, h2, h3, h4, h5⟩
    exact ⟨![e₁, e₂, d], h1, h2, h3, h4, fun ys hu hu' hlt => h5 (ys 0) (ys 1) (ys 2) hu hu' hlt⟩

end FO

section Correct

variable {M : Ordered.Structure tokLang} {w : List Tok}

theorem isBit_iff (hM : RepW M w) (p : M) : IsBit M p ↔ ∃ x, w[p.val]? = some (Tok.b x) := by
  simp only [IsBit, hM.2]
  constructor
  · rintro (h | h) <;> exact ⟨_, h⟩
  · rintro ⟨x, h⟩; cases x <;> simp [h]

theorem runAt_le_size (hM : RepW M w) (p : M) : p.val + (runAt w p.val).length < M.size := by
  have := hM.1
  rcases runAt_length_le w p.val with h | h
  · omega
  · have : runAt w p.val = [] := by simp [runAt, List.drop_eq_nil_of_le h, run]
    rw [this]; simp

theorem runEnd_iff (hM : RepW M w) (p e : M) :
    RunEnd M p e ↔ e.val = p.val + (runAt w p.val).length := by
  constructor
  · rintro ⟨hpe, hne, hbits⟩
    by_contra hne'
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · apply hne
      rw [isBit_iff hM]
      rw [Fin.le_def] at hpe
      have hd : e.val - p.val < (runAt w p.val).length := by omega
      have := runAt_getElem w p.val hd
      rw [show p.val + (e.val - p.val) = e.val by omega] at this
      exact ⟨_, this⟩
    · have hlt : p.val + (runAt w p.val).length < M.size := runAt_le_size hM p
      obtain ⟨x, hx⟩ := (isBit_iff hM _).1 (hbits ⟨_, hlt⟩ (by rw [Fin.le_def]; simp)
        (by rw [Fin.lt_def]; simp; omega))
      exact runAt_end w p.val x hx
  · intro he
    refine ⟨by rw [Fin.le_def]; omega, fun hb => ?_, fun q hpq hqe => ?_⟩
    · obtain ⟨x, hx⟩ := (isBit_iff hM _).1 hb
      rw [he] at hx
      exact runAt_end w p.val x hx
    · rw [isBit_iff hM]
      rw [Fin.le_def] at hpq; rw [Fin.lt_def] at hqe
      have hd : q.val - p.val < (runAt w p.val).length := by omega
      have := runAt_getElem w p.val hd
      rw [show p.val + (q.val - p.val) = q.val by omega] at this
      exact ⟨_, this⟩

theorem tok_true_iff_of_run (p : M) {d : ℕ} (hd : d < (runAt w p.val).length) (u : M)
    (hu : u.val = p.val + d) (hM : RepW M w) :
    TokAt M (.b true) u ↔ (runAt w p.val)[d] = true := by
  rw [hM.2, hu, runAt_getElem w p.val hd]
  simp

theorem sameRun_iff (hM : RepW M w) (p q : M) :
    SameRun M p q ↔ runAt w p.val = runAt w q.val := by
  constructor
  · rintro ⟨e₁, e₂, d, h1, h2, h3, h4, h5⟩
    rw [runEnd_iff hM] at h1 h2
    have hlen : (runAt w p.val).length = (runAt w q.val).length := by omega
    refine List.ext_getElem hlen fun j hj hj' => ?_
    have hp := runAt_le_size hM p
    have hq := runAt_le_size hM q
    have hdj : j < M.size := by omega
    have := h5 ⟨j, hdj⟩ ⟨p.val + j, by omega⟩ ⟨q.val + j, by omega⟩ rfl rfl
      (by rw [Fin.lt_def]; simp; omega)
    rw [tok_true_iff_of_run p hj _ rfl hM, tok_true_iff_of_run q hj' _ rfl hM] at this
    cases h : (runAt w p.val)[j] <;> cases h' : (runAt w q.val)[j] <;> simp_all
  · intro h
    have hp := runAt_le_size hM p
    have hq := runAt_le_size hM q
    have hlen : (runAt w p.val).length = (runAt w q.val).length := by rw [h]
    refine ⟨⟨_, hp⟩, ⟨_, hq⟩, ⟨(runAt w p.val).length, by omega⟩,
      (runEnd_iff hM _ _).2 rfl, (runEnd_iff hM _ _).2 rfl, rfl, by simp [hlen],
      fun d' u u' hu hu' hlt => ?_⟩
    rw [Fin.lt_def] at hlt
    simp only at hlt
    have hd : d'.val < (runAt w p.val).length := by omega
    have hd' : d'.val < (runAt w q.val).length := by omega
    rw [tok_true_iff_of_run p hd u hu.symm hM, tok_true_iff_of_run q hd' u' hu'.symm hM]
    simp only [h]

end Correct

end Proof
