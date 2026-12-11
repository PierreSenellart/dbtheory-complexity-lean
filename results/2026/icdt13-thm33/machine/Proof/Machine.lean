import Spec

/-!
# A finite-state parser of encoded instances

Content machines are Mealy machines reading the symbols `some b` (a bit) and `none` (the end of
the enclosing frame). They emit at most one event per symbol. Combinators follow the shape of
the encodings: numbers, pairs, lists and sums.
-/

namespace Proof

open Turing.MultiTapeTM

/-- The kinds of number occurrences in an encoded instance. -/
inductive Kind
  | nodeId | edgeId | edgeSrc | edgeTgt | propObjN | propObjE | propKey | propVal
  | labObjN | labObjE | labVal | tupN | tupE | tupD
  deriving DecidableEq, Repr

instance : Fintype Kind :=
  ⟨{.nodeId, .edgeId, .edgeSrc, .edgeTgt, .propObjN, .propObjE, .propKey, .propVal,
    .labObjN, .labObjE, .labVal, .tupN, .tupE, .tupD}, by intro k; cases k <;> simp⟩

/-- Events: a data bit of a number, or its end; `first` marks the first event of a number. -/
inductive Ev
  | data (k : Kind) (first : Bool) (b : Bool)
  | fin (k : Kind) (first : Bool)
  deriving DecidableEq, Repr

/-- The role of an event, forgetting the bit. -/
def Ev.role : Ev → Kind × Bool × Bool
  | .data k f _ => (k, false, f)
  | .fin k f => (k, true, f)

/-- A content machine. -/
structure CM (S : Type) where
  init : S
  step : S → Option Bool → S × Option Ev

namespace CM

variable {S T : Type}

/-- The state after a list of symbols. -/
def runS (m : CM S) (s : S) : List (Option Bool) → S
  | [] => s
  | a :: l => m.runS (m.step s a).1 l

/-- The outputs along a list of symbols. -/
def outs (m : CM S) (s : S) : List (Option Bool) → List (Option Ev)
  | [] => []
  | a :: l => (m.step s a).2 :: m.outs (m.step s a).1 l

@[simp] theorem runS_nil (m : CM S) (s : S) : m.runS s [] = s := rfl
@[simp] theorem runS_cons (m : CM S) (s : S) (a l) : m.runS s (a :: l) = m.runS (m.step s a).1 l :=
  rfl
@[simp] theorem outs_nil (m : CM S) (s : S) : m.outs s [] = [] := rfl
@[simp] theorem outs_cons (m : CM S) (s : S) (a l) :
    m.outs s (a :: l) = (m.step s a).2 :: m.outs (m.step s a).1 l := rfl

theorem runS_append (m : CM S) (s : S) (l₁ l₂ : List (Option Bool)) :
    m.runS s (l₁ ++ l₂) = m.runS (m.runS s l₁) l₂ := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons a l ih => exact ih _

theorem outs_append (m : CM S) (s : S) (l₁ l₂ : List (Option Bool)) :
    m.outs s (l₁ ++ l₂) = m.outs s l₁ ++ m.outs (m.runS s l₁) l₂ := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons a l ih => simp [ih]

@[simp] theorem length_outs (m : CM S) (s : S) (l : List (Option Bool)) :
    (m.outs s l).length = l.length := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem runS_take_succ (m : CM S) (s : S) (l : List (Option Bool)) (i : ℕ) (hi : i < l.length) :
    m.runS s (l.take (i + 1)) = (m.step (m.runS s (l.take i)) l[i]).1 := by
  rw [← List.take_append_getElem hi, runS_append]
  rfl

theorem outs_getElem (m : CM S) (s : S) (l : List (Option Bool)) (i : ℕ)
    (hi : i < (m.outs s l).length) :
    (m.outs s l)[i] = (m.step (m.runS s (l.take i)) (l[i]'(by simpa using hi))).2 := by
  induction l generalizing s i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => simp only [outs_cons, List.getElem_cons_succ, ih, List.take_succ_cons, runS_cons]

/-- Data events carry the bit they read. -/
def Faithful (m : CM S) : Prop :=
  ∀ s a k f b, (m.step s a).2 = some (.data k f b) → a = some b

theorem Faithful.outs {m : CM S} (h : m.Faithful) (s : S) (l : List (Option Bool)) (i : ℕ)
    (hi : i < l.length) {k f b} (he : (m.outs s l)[i]'(by simpa using hi) = some (.data k f b)) :
    l[i] = some b := by
  rw [outs_getElem] at he
  exact h _ _ _ _ _ he

end CM

/-! ### Combinators -/

/-- The step of `natM`. -/
def natStep (k : Kind) (s : Bool) : Option Bool → Bool × Option Ev
  | some b => (true, some (.data k (!s) b))
  | none => (s, some (.fin k (!s)))

/-- Numbers: every bit is a data event, the end of the frame is the end event. -/
def natM (k : Kind) : CM Bool := ⟨false, natStep k⟩

/-- The events of the number with binary digits `l`, from a state `s` (`true` once started). -/
def natEvs (k : Kind) : Bool → List Bool → List Ev
  | s, [] => [.fin k (!s)]
  | s, b :: l => .data k (!s) b :: natEvs k true l

/-- Reading framed content: `some (false, s)` expects a marker or the terminator,
`some (true, s)` a bit, `none` is done. -/
def fiStep {S : Type} (m : CM S) : Option (Bool × S) → Option Bool → Option (Bool × S) × Option Ev
  | some (false, s), some true => (some (true, s), none)
  | some (false, s), some false => (none, (m.step s none).2)
  | some (true, s), some b => (some (false, (m.step s (some b)).1), (m.step s (some b)).2)
  | _, _ => (none, none)

/-- The step of `pairM`. -/
def pairStep {S T : Type} (A : CM S) (B : CM T) (x : Option (Bool × S) ⊕ T) (a : Option Bool) :
    (Option (Bool × S) ⊕ T) × Option Ev :=
  match x with
  | .inl fs => match fiStep A fs a with
    | (none, o) => (.inr B.init, o)
    | (some fs', o) => (.inl (some fs'), o)
  | .inr t => (.inr (B.step t a).1, (B.step t a).2)

/-- Pairs: a framed left component, then the right component. -/
def pairM {S T : Type} (A : CM S) (B : CM T) : CM (Option (Bool × S) ⊕ T) :=
  ⟨.inl (some (false, A.init)), pairStep A B⟩

/-- The step of `listM`. -/
def listStep {S : Type} (A : CM S) (x : Option (Bool × S)) (a : Option Bool) :
    Option (Bool × S) × Option Ev :=
  match x, a with
  | none, some b => fiStep A (some (false, A.init)) (some b)
  | none, none => (none, none)
  | some fs, a => fiStep A (some fs) a

/-- Lists: framed elements; `none` is the boundary between elements. -/
def listM {S : Type} (A : CM S) : CM (Option (Bool × S)) := ⟨none, listStep A⟩

/-- The step of `sumM`. -/
def sumStep {S T : Type} (A : CM S) (B : CM T) (x : Option (S ⊕ T)) (a : Option Bool) :
    Option (S ⊕ T) × Option Ev :=
  match x, a with
  | none, some false => (some (.inl A.init), none)
  | none, some true => (some (.inr B.init), none)
  | none, none => (none, none)
  | some (.inl s), a => (some (.inl (A.step s a).1), (A.step s a).2)
  | some (.inr t), a => (some (.inr (B.step t a).1), (B.step t a).2)

/-- Sums: a tag bit, then the component. -/
def sumM {S T : Type} (A : CM S) (B : CM T) : CM (Option (S ⊕ T)) := ⟨none, sumStep A B⟩

@[simp] theorem natM_step (k : Kind) : (natM k).step = natStep k := rfl
@[simp] theorem natM_init (k : Kind) : (natM k).init = false := rfl
@[simp] theorem pairM_step {S T : Type} (A : CM S) (B : CM T) :
    (pairM A B).step = pairStep A B := rfl
@[simp] theorem pairM_init {S T : Type} (A : CM S) (B : CM T) :
    (pairM A B).init = .inl (some (false, A.init)) := rfl
@[simp] theorem listM_step {S : Type} (A : CM S) : (listM A).step = listStep A := rfl
@[simp] theorem listM_init {S : Type} (A : CM S) : (listM A).init = none := rfl
@[simp] theorem sumM_step {S T : Type} (A : CM S) (B : CM T) :
    (sumM A B).step = sumStep A B := rfl
@[simp] theorem sumM_init {S T : Type} (A : CM S) (B : CM T) : (sumM A B).init = none := rfl

/-! ### Correctness -/

/-- A content machine produces the events `ev x` on the content `e x` followed by the end. -/
def Spec {S α : Type} (m : CM S) (e : α → List Bool) (ev : α → List Ev) : Prop :=
  ∀ x, (m.outs m.init ((e x).map some ++ [none])).filterMap id = ev x

theorem natM_outs (k : Kind) (s : Bool) (l : List Bool) :
    (natM k).outs s (l.map some ++ [none]) = (natEvs k s l).map some := by
  induction l generalizing s with
  | nil => rfl
  | cons b l ih => simp [natStep, natEvs, ih]

theorem natM_spec (k : Kind) : Spec (natM k) Nat.bits (fun n => natEvs k false n.bits) := by
  intro n
  rw [natM_init, natM_outs]
  simp

theorem natM_faithful (k : Kind) : (natM k).Faithful := by
  intro s a k' f b h
  cases a with
  | none => simp [natStep] at h
  | some c => simp only [natM_step, natStep, Option.some.injEq, Ev.data.injEq] at h; rw [h.2.2]

theorem frame_nil' : frame [] = [false] := rfl

theorem frame_cons' (b : Bool) (u : List Bool) : frame (b :: u) = true :: b :: frame u := by
  simp [frame]

theorem pairM_outs_inr {S T : Type} (A : CM S) (B : CM T) (t : T) (l : List (Option Bool)) :
    (pairM A B).outs (.inr t) l = B.outs t l := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih => simp only [CM.outs_cons, pairM_step, pairStep, ih]

theorem pairM_frame {S T : Type} (A : CM S) (B : CM T) (s : S) (u : List Bool)
    (rest : List (Option Bool)) :
    ((pairM A B).outs (.inl (some (false, s))) ((frame u).map some ++ rest)).filterMap id =
      (A.outs s (u.map some ++ [none])).filterMap id ++ (B.outs B.init rest).filterMap id := by
  induction u generalizing s with
  | nil =>
    simp only [frame_nil', List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      CM.outs_cons, pairM_step, pairStep, fiStep, pairM_outs_inr, CM.outs_nil]
    cases (A.step s none).2 <;> simp
  | cons b u ih =>
    simp only [frame_cons', List.map_cons, List.cons_append, CM.outs_cons, pairM_step, pairStep,
      fiStep]
    rw [List.filterMap_cons, List.filterMap_cons, ih]
    cases (A.step s (some b)).2 <;> simp

theorem listM_frame {S : Type} (A : CM S) (s : S) (u : List Bool)
    (rest : List (Option Bool)) :
    ((listM A).outs (some (false, s)) ((frame u).map some ++ rest)).filterMap id =
      (A.outs s (u.map some ++ [none])).filterMap id ++ ((listM A).outs none rest).filterMap id := by
  induction u generalizing s with
  | nil =>
    simp only [frame_nil', List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      CM.outs_cons, listM_step, listStep, fiStep, CM.outs_nil]
    cases (A.step s none).2 <;> simp
  | cons b u ih =>
    simp only [frame_cons', List.map_cons, List.cons_append, CM.outs_cons, listM_step, listStep,
      fiStep]
    rw [List.filterMap_cons, List.filterMap_cons, ih]
    cases (A.step s (some b)).2 <;> simp

theorem listM_boundary {S : Type} (A : CM S) (u : List Bool) (rest : List (Option Bool)) :
    ((listM A).outs none ((frame u).map some ++ rest)).filterMap id =
      (A.outs A.init (u.map some ++ [none])).filterMap id ++
        ((listM A).outs none rest).filterMap id := by
  rw [← listM_frame A A.init u rest]
  cases u with
  | nil => rfl
  | cons b u => rfl

theorem Spec.congr {S α : Type} {m : CM S} {e e' : α → List Bool} {ev ev' : α → List Ev}
    (h : Spec m e ev) (he : ∀ x, e' x = e x) (hev : ∀ x, ev' x = ev x) : Spec m e' ev' := by
  intro x; rw [he, hev]; exact h x

theorem Spec.comap {S α β : Type} {m : CM S} {e : α → List Bool} {ev : α → List Ev}
    (h : Spec m e ev) (f : β → α) : Spec m (fun y => e (f y)) (fun y => ev (f y)) :=
  fun y => h (f y)

theorem pairM_spec {S T α β : Type} {A : CM S} {B : CM T} {eA : α → List Bool}
    {eB : β → List Bool} {evA : α → List Ev} {evB : β → List Ev}
    (hA : Spec A eA evA) (hB : Spec B eB evB) :
    Spec (pairM A B) (fun p : α × β => frame (eA p.1) ++ eB p.2)
      (fun p : α × β => evA p.1 ++ evB p.2) := by
  intro ⟨a, b⟩
  simp only [pairM_init, List.map_append, List.append_assoc]
  rw [pairM_frame, hA, hB]

theorem sumM_outs_inl {S T : Type} (A : CM S) (B : CM T) (s : S) (l : List (Option Bool)) :
    (sumM A B).outs (some (.inl s)) l = A.outs s l := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => simp only [CM.outs_cons, sumM_step, sumStep, ih]

theorem sumM_outs_inr {S T : Type} (A : CM S) (B : CM T) (t : T) (l : List (Option Bool)) :
    (sumM A B).outs (some (.inr t)) l = B.outs t l := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih => simp only [CM.outs_cons, sumM_step, sumStep, ih]

theorem sumM_spec {S T α β : Type} {A : CM S} {B : CM T} {eA : α → List Bool}
    {eB : β → List Bool} {evA : α → List Ev} {evB : β → List Ev}
    (hA : Spec A eA evA) (hB : Spec B eB evB) :
    Spec (sumM A B) (Sum.elim (fun a => false :: eA a) (fun b => true :: eB b))
      (Sum.elim evA evB) := by
  rintro (a | b)
  · simp only [sumM_init, Sum.elim_inl, List.map_cons, List.cons_append, CM.outs_cons,
      sumM_step, sumStep, sumM_outs_inl, List.filterMap_cons]
    exact hA a
  · simp only [sumM_init, Sum.elim_inr, List.map_cons, List.cons_append, CM.outs_cons,
      sumM_step, sumStep, sumM_outs_inr, List.filterMap_cons]
    exact hB b

theorem listM_outs {S α : Type} {A : CM S} {e : α → List Bool} {ev : α → List Ev}
    (hA : Spec A e ev) (l : List α) (rest : List (Option Bool)) :
    ((listM A).outs none ((l.flatMap (fun x => frame (e x))).map some ++ rest)).filterMap id =
      l.flatMap ev ++ ((listM A).outs none rest).filterMap id := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons, List.map_append, List.append_assoc]
    rw [listM_boundary, hA, ih]

theorem listM_spec {S α : Type} {A : CM S} {e : α → List Bool} {ev : α → List Ev}
    (hA : Spec A e ev) :
    Spec (listM A) (fun l : List α => l.flatMap (fun x => frame (e x)))
      (fun l : List α => l.flatMap ev) := by
  intro l
  rw [listM_init, listM_outs hA]
  simp [listStep]

/-! ### Faithfulness of the combinators -/

theorem fiStep_faithful {S : Type} {A : CM S} (hA : A.Faithful) (fs : Option (Bool × S))
    (a : Option Bool) {k f b} (h : (fiStep A fs a).2 = some (.data k f b)) : a = some b := by
  rcases fs with _ | ⟨_ | _, s⟩ <;> rcases a with _ | _ | _ <;> simp only [fiStep] at h
  all_goals first | exact absurd h (by simp) | exact hA _ _ _ _ _ h |
    exact absurd (hA _ _ _ _ _ h) (by simp)

theorem pairM_faithful {S T : Type} {A : CM S} {B : CM T} (hA : A.Faithful) (hB : B.Faithful) :
    (pairM A B).Faithful := by
  intro x a k f b h
  rcases x with fs | t
  · simp only [pairM_step, pairStep] at h
    have h' : (fiStep A fs a).2 = some (.data k f b) := by
      revert h; rcases fiStep A fs a with ⟨_ | _, o⟩ <;> simp
    exact fiStep_faithful hA fs a h'
  · exact hB _ _ _ _ _ h

theorem listM_faithful {S : Type} {A : CM S} (hA : A.Faithful) : (listM A).Faithful := by
  intro x a k f b h
  rcases x with _ | fs <;> rcases a with _ | c
  · simp [listStep] at h
  · exact fiStep_faithful hA _ _ h
  · exact fiStep_faithful hA _ _ h
  · exact fiStep_faithful hA _ _ h

theorem sumM_faithful {S T : Type} {A : CM S} {B : CM T} (hA : A.Faithful) (hB : B.Faithful) :
    (sumM A B).Faithful := by
  intro x a k f b h
  rcases x with _ | s | t
  · rcases a with _ | _ | _ <;> simp [sumStep] at h
  · exact hA _ _ _ _ _ h
  · exact hB _ _ _ _ _ h

end Proof
