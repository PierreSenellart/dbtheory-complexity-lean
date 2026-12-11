import Mathlib

/-! # Symbols, rows and the state transducer (pure layer) -/

namespace ProofSyms

/-- Entries of a clause row for a variable: positive, negative, absent, both. -/
inductive Ent | P | N | Z | T
  deriving DecidableEq

/-- Symbols of the state words. -/
inductive Sym | ent (e : Ent) | mark (b : Bool) | eor | eoh
  deriving DecidableEq

/-- 3-bit scode of a symbol; the first bit tells entries (false) from the others. -/
def scode : Sym → List Bool
  | .ent .P => [false, false, false]
  | .ent .N => [false, false, true]
  | .ent .Z => [false, true, false]
  | .ent .T => [false, true, true]
  | .mark false => [true, false, false]
  | .mark true => [true, false, true]
  | .eor => [true, true, false]
  | .eoh => [true, true, true]

def decode3 : Bool → Bool → Bool → Sym
  | false, false, false => .ent .P
  | false, false, true => .ent .N
  | false, true, false => .ent .Z
  | false, true, true => .ent .T
  | true, false, false => .mark false
  | true, false, true => .mark true
  | true, true, false => .eor
  | true, true, true => .eoh

theorem code_decode (s : Sym) : ∃ a b c, scode s = [a, b, c] ∧ decode3 a b c = s := by
  rcases s with (_ | _ | _ | _) | (_ | _) | _ | _ <;> exact ⟨_, _, _, rfl, rfl⟩

@[simp] theorem length_code (s : Sym) : (scode s).length = 3 := by
  obtain ⟨a, b, c, h, -⟩ := code_decode s; simp [h]

def encSyms (l : List Sym) : List Bool := l.flatMap scode

def symsOf : List Bool → List Sym
  | a :: b :: c :: rest => decode3 a b c :: symsOf rest
  | _ => []

@[simp] theorem encSyms_nil : encSyms [] = [] := rfl
@[simp] theorem encSyms_cons (s : Sym) (l : List Sym) :
    encSyms (s :: l) = scode s ++ encSyms l := rfl
@[simp] theorem encSyms_append (l l' : List Sym) :
    encSyms (l ++ l') = encSyms l ++ encSyms l' := by simp [encSyms]

@[simp] theorem length_encSyms (l : List Sym) : (encSyms l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons s l ih => simp [ih]; ring

theorem symsOf_code_append (s : Sym) (w : List Bool) :
    symsOf (scode s ++ w) = s :: symsOf w := by
  obtain ⟨a, b, c, h, hd⟩ := code_decode s
  rw [h]; simp [symsOf, hd]

@[simp] theorem symsOf_encSyms (l : List Sym) : symsOf (encSyms l) = l := by
  induction l with
  | nil => rfl
  | cons s l ih => rw [encSyms_cons, symsOf_code_append, ih]

/-- Whether a clause entry is satisfied by the value `b` of its variable. -/
def entSat : Ent → Bool → Bool
  | .P, b => b
  | .N, b => !b
  | .Z, _ => false
  | .T, _ => true

def isTerm : Sym → Bool
  | .eor => true
  | .eoh => true
  | _ => false

def isEnt : Sym → Bool
  | .ent _ => true
  | _ => false

def isMark : Sym → Bool
  | .mark _ => true
  | _ => false

def markBit : Sym → Bool
  | .mark b => b
  | _ => false

/-- States of the transducer. -/
inductive TS | start | copy | skip
  deriving DecidableEq

/-- One step of the transducer for the value `b`: output symbols and next state. -/
def tstep (b : Bool) : TS → Sym → List Sym × TS
  | .start, .ent e => if entSat e b then ([], .skip) else ([], .copy)
  | .start, s => ([s], .start)
  | .copy, .eor => ([.mark b, .eor], .start)
  | .copy, .eoh => ([.mark b, .eoh], .start)
  | .copy, s => ([s], .copy)
  | .skip, .eor => ([], .start)
  | .skip, .eoh => ([], .start)
  | .skip, _ => ([], .skip)

theorem length_tstep_le (b : Bool) (q : TS) (s : Sym) : (tstep b q s).1.length ≤ 2 := by
  rcases q with _ | _ | _ <;> rcases s with (_ | _ | _ | _) | (_ | _) | _ | _ <;>
    simp [tstep] <;> split <;> simp

def trans (b : Bool) : TS → List Sym → List Sym
  | _, [] => []
  | q, s :: r => (tstep b q s).1 ++ trans b (tstep b q s).2 r

@[simp] theorem trans_nil (b : Bool) (q : TS) : trans b q [] = [] := rfl
theorem trans_cons (b : Bool) (q : TS) (s : Sym) (r : List Sym) :
    trans b q (s :: r) = (tstep b q s).1 ++ trans b (tstep b q s).2 r := rfl

/-! ### Rows -/

/-- A row: remaining entries, marks (values chosen so far, oldest first), and whether it is the
header row (terminated by `eoh`) or a clause row (terminated by `eor`). -/
structure Row where
  ents : List Ent
  marks : List Bool
  hdr : Bool

def termOf (h : Bool) : Sym := if h then .eoh else .eor

def rowSyms (r : Row) : List Sym :=
  r.ents.map .ent ++ r.marks.map .mark ++ [termOf r.hdr]

def rowStep (b : Bool) (r : Row) : Option Row :=
  match r.ents with
  | [] => some r
  | e :: es => if entSat e b then none else some ⟨es, r.marks ++ [b], r.hdr⟩

theorem trans_skip (b : Bool) (es : List Ent) (ms : List Bool) (h : Bool) (rest : List Sym) :
    trans b .skip (es.map .ent ++ ms.map .mark ++ termOf h :: rest) = trans b .start rest := by
  induction es with
  | nil =>
    induction ms with
    | nil => cases h <;> simp [termOf, trans_cons, tstep]
    | cons m ms ih => simpa [trans_cons, tstep] using ih
  | cons e es ih => simpa [trans_cons, tstep] using ih

theorem trans_copy (b : Bool) (es : List Ent) (ms : List Bool) (h : Bool) (rest : List Sym) :
    trans b .copy (es.map .ent ++ ms.map .mark ++ termOf h :: rest) =
      es.map .ent ++ (ms ++ [b]).map .mark ++ termOf h :: trans b .start rest := by
  induction es with
  | nil =>
    induction ms with
    | nil => cases h <;> simp [termOf, trans_cons, tstep]
    | cons m ms ih => simpa [trans_cons, tstep] using ih
  | cons e es ih => simpa [trans_cons, tstep] using ih

theorem trans_rows (b : Bool) (rows : List Row) (hne : ∀ r ∈ rows, r.ents ≠ []) :
    trans b .start (rows.flatMap rowSyms) = (rows.filterMap (rowStep b)).flatMap rowSyms := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    obtain ⟨ents, ms, h⟩ := r
    have ih' := ih (fun r hr => hne r (List.mem_cons_of_mem _ hr))
    cases ents with
    | nil => exact absurd rfl (hne _ (List.mem_cons_self ..))
    | cons e es =>
      simp only [List.flatMap_cons, rowSyms, List.map_cons, List.cons_append, trans_cons,
        tstep, List.filterMap_cons, rowStep]
      by_cases he : entSat e b = true
      · simp only [he, if_true, List.nil_append]
        have e1 : List.map Sym.ent es ++ List.map Sym.mark ms ++ [termOf h] ++
            List.flatMap rowSyms rows = List.map Sym.ent es ++ List.map Sym.mark ms ++
            termOf h :: List.flatMap rowSyms rows := by simp
        rw [e1, trans_skip, ih']
      · simp only [he, Bool.false_eq_true, if_false, List.nil_append, List.flatMap_cons]
        have e1 : List.map Sym.ent es ++ List.map Sym.mark ms ++ [termOf h] ++
            List.flatMap rowSyms rows = List.map Sym.ent es ++ List.map Sym.mark ms ++
            termOf h :: List.flatMap rowSyms rows := by simp
        rw [e1, trans_copy, ih']
        simp [rowSyms]

/-! ### Formulas as rows -/

/-- Whether a clause row is satisfied by the partial assignment `γ` (on its first `|γ|`
entries). -/
def satPre : List Ent → List Bool → Bool
  | e :: es, x :: xs => entSat e x || satPre es xs
  | _, _ => false

theorem satPre_append (cl : List Ent) (γ : List Bool) (b : Bool) (h : γ.length < cl.length) :
    satPre cl (γ ++ [b]) = (satPre cl γ || entSat (cl[γ.length]) b) := by
  induction γ generalizing cl with
  | nil =>
    cases cl with
    | nil => simp at h
    | cons e es => cases es <;> simp [satPre]
  | cons x xs ih =>
    cases cl with
    | nil => simp at h
    | cons e es =>
      simp only [List.cons_append, satPre]
      rw [ih es (by simpa using h)]
      simp [Bool.or_assoc]

/-- The rows of the state reached after the partial assignment `γ`: the header row first, then
the clause rows not yet satisfied. -/
def rowsOf (cls : List (List Ent)) (n : ℕ) (γ : List Bool) : List Row :=
  ⟨List.replicate (n - γ.length) .Z, γ, true⟩ ::
    cls.filterMap (fun c => if satPre c γ then none else some ⟨c.drop γ.length, γ, false⟩)

def Valid (cls : List (List Ent)) (n : ℕ) : Prop := ∀ c ∈ cls, c.length = n

theorem rowsOf_step (cls : List (List Ent)) (n : ℕ) (hv : Valid cls n) (γ : List Bool) (b : Bool)
    (hγ : γ.length < n) :
    (rowsOf cls n γ).filterMap (rowStep b) = rowsOf cls n (γ ++ [b]) := by
  simp only [rowsOf, List.filterMap_cons, List.length_append, List.length_singleton]
  obtain ⟨k, hk⟩ : ∃ k, n - γ.length = k + 1 := ⟨n - γ.length - 1, by omega⟩
  rw [hk, List.replicate_succ]
  simp only [rowStep, entSat, Bool.false_eq_true, if_false]
  rw [show n - (γ.length + 1) = k by omega, List.filterMap_filterMap]
  congr 1
  apply List.filterMap_congr
  intro cl hc
  have hcl := hv cl hc
  rw [satPre_append cl γ b (by omega)]
  by_cases hs : satPre cl γ = true
  · simp [hs]
  · simp only [hs, Bool.false_eq_true, if_false, Option.bind_some, Bool.false_or]
    rw [List.drop_eq_getElem_cons (by omega)]
    simp only [rowStep]

def symsOfRows (rows : List Row) : List Sym := rows.flatMap rowSyms

/-- The implicit representation of a formula: the encoded initial state. -/
def encF (cls : List (List Ent)) (n : ℕ) : List Bool := encSyms (symsOfRows (rowsOf cls n []))

/-- One transducer pass on a bit word. -/
def passBits (b : Bool) (w : List Bool) : List Bool := encSyms (trans b .start (symsOf w))

/-- The state word reached from `I` along the partial assignment `γ`. -/
def st (I : List Bool) (γ : List Bool) : List Bool := γ.foldl (fun w b => passBits b w) I

theorem st_append (I γ : List Bool) (b : Bool) : st I (γ ++ [b]) = passBits b (st I γ) := by
  simp [st, List.foldl_append]

theorem st_eq (cls : List (List Ent)) (n : ℕ) (hv : Valid cls n) (γ : List Bool)
    (hγ : γ.length ≤ n) : st (encF cls n) γ = encSyms (symsOfRows (rowsOf cls n γ)) := by
  induction γ using List.reverseRecOn with
  | nil => rfl
  | append_singleton γ b ih =>
    simp only [List.length_append, List.length_singleton] at hγ
    rw [st_append, ih (by omega), passBits, symsOf_encSyms, symsOfRows, trans_rows,
      rowsOf_step cls n hv γ b (by omega)]
    · rfl
    · intro r hr
      simp only [rowsOf, List.mem_cons, List.mem_filterMap] at hr
      rcases hr with rfl | ⟨c, hc, hr⟩
      · simp; omega
      · split at hr
        · cases hr
        · cases hr; simp [hv c hc]; omega

end ProofSyms
