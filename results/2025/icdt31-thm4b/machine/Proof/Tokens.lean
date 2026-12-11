import Spec

/-!
# Tokenizing the encoded instances

A finite-state decoder turns the nested framed encoding `Spec.enc i` into a flat stream of
tokens: the bits of the numbers, and end markers for each level of framing.
-/

namespace Proof

open Problem Turing.MultiTapeTM

/-- Tokens. -/
inductive Tok
  /-- A bit of a number. -/
  | b (x : Bool)
  /-- End of the first timestamp. -/
  | eL
  /-- End of the list of slices. -/
  | eS
  /-- End of the tuple. -/
  | eT
  /-- End of a slice. -/
  | eSl
  /-- End of an atom. -/
  | eA
  /-- End of a field (name, arity, argument) of an atom. -/
  | eF
  /-- End of an element of the tuple. -/
  | eE
  deriving DecidableEq

/-- Run a decoder. -/
def runD {S : Type} (st : S → Bool → S × Option Tok) : S → List Bool → List Tok
  | _, [] => []
  | s, x :: w => (st s x).2.toList ++ runD st (st s x).1 w

@[simp] theorem runD_nil {S : Type} (st : S → Bool → S × Option Tok) (s : S) :
    runD st s [] = [] := rfl

@[simp] theorem runD_cons {S : Type} (st : S → Bool → S × Option Tok) (s : S) (x : Bool)
    (w : List Bool) : runD st s (x :: w) = (st s x).2.toList ++ runD st (st s x).1 w := rfl

/-- Raw bits. -/
def rawStep : Unit → Bool → Unit × Option Tok := fun _ x => ((), some (.b x))

theorem runD_raw (w : List Bool) : runD rawStep () w = w.map Tok.b := by
  induction w with
  | nil => rfl
  | cons x w ih => simp [rawStep, ih]

/-- A list of frames whose contents are decoded by `st`; each frame ends with `e`. -/
def flStep {S : Type} (st : S → Bool → S × Option Tok) (s₀ : S) (e : Tok) :
    Bool × S → Bool → (Bool × S) × Option Tok
  | (false, s), true => ((true, s), none)
  | (false, _), false => ((false, s₀), some e)
  | (true, s), x => ((false, (st s x).1), (st s x).2)

theorem runD_fl_frame {S : Type} (st : S → Bool → S × Option Tok) (s₀ : S) (e : Tok)
    (w rest : List Bool) (s : S) :
    runD (flStep st s₀ e) (false, s) (frame w ++ rest) =
      runD st s w ++ e :: runD (flStep st s₀ e) (false, s₀) rest := by
  induction w generalizing s with
  | nil => simp [frame_nil, flStep]
  | cons x w ih => simp [frame_cons, flStep, ih]

theorem runD_fl_frames {S : Type} (st : S → Bool → S × Option Tok) (s₀ : S) (e : Tok)
    (ws : List (List Bool)) (rest : List Bool) :
    runD (flStep st s₀ e) (false, s₀) (ws.flatMap frame ++ rest) =
      ws.flatMap (fun w => runD st s₀ w ++ [e]) ++ runD (flStep st s₀ e) (false, s₀) rest := by
  induction ws with
  | nil => simp
  | cons w ws ih => simp [List.flatMap_cons, List.append_assoc, runD_fl_frame, ih]

/-- One frame decoded by `st` and ended by `e`, followed by the decoder `nt`. -/
def thenStep {S T : Type} (st : S → Bool → S × Option Tok) (e : Tok)
    (nt : T → Bool → T × Option Tok) (t₀ : T) :
    (Bool × S) ⊕ T → Bool → ((Bool × S) ⊕ T) × Option Tok
  | .inl (false, s), true => (.inl (true, s), none)
  | .inl (false, _), false => (.inr t₀, some e)
  | .inl (true, s), x => (.inl (false, (st s x).1), (st s x).2)
  | .inr t, x => (.inr (nt t x).1, (nt t x).2)

theorem runD_then_inr {S T : Type} (st : S → Bool → S × Option Tok) (e : Tok)
    (nt : T → Bool → T × Option Tok) (t₀ : T) (t : T) (w : List Bool) :
    runD (thenStep st e nt t₀) (.inr t) w = runD nt t w := by
  induction w generalizing t with
  | nil => rfl
  | cons x w ih => simp [thenStep, ih]

theorem runD_then_frame {S T : Type} (st : S → Bool → S × Option Tok) (e : Tok)
    (nt : T → Bool → T × Option Tok) (t₀ : T) (w rest : List Bool) (s : S) :
    runD (thenStep st e nt t₀) (.inl (false, s)) (frame w ++ rest) =
      runD st s w ++ e :: runD nt t₀ rest := by
  induction w generalizing s with
  | nil => simp [frame_nil, thenStep, runD_then_inr]
  | cons x w ih => simp [frame_cons, thenStep, ih]

/-! ### The decoder of the instances -/

/-- Fields of an atom. -/
abbrev fieldStep := flStep rawStep () Tok.eF
/-- Atoms of a slice. -/
abbrev atomStep := flStep fieldStep (false, ()) Tok.eA
/-- Slices. -/
abbrev sliceStep := flStep atomStep (false, (false, ())) Tok.eSl
/-- Elements of the tuple. -/
abbrev elemStep := flStep rawStep () Tok.eE

/-- The state space of the decoder. -/
abbrev QTop := (Bool × Unit) ⊕ ((Bool × (Bool × (Bool × (Bool × Unit)))) ⊕
  ((Bool × (Bool × Unit)) ⊕ Unit))

/-- The decoder of the instances. -/
def topStep : QTop → Bool → QTop × Option Tok :=
  thenStep rawStep Tok.eL
    (thenStep sliceStep Tok.eS (thenStep elemStep Tok.eT rawStep ()) (.inl (false, (false, ()))))
    (.inl (false, (false, (false, (false, ())))))

/-- The initial state. -/
def topInit : QTop := .inl (false, ())

/-- The tokens of a number. -/
def numToks (n : ℕ) : List Tok := n.bits.map Tok.b

/-- The tokens of an atom. -/
def atomToks (a : GroundAtom) : List Tok :=
  numToks a.rel.name ++ Tok.eF :: numToks a.rel.arity ++ Tok.eF ::
    a.args.flatMap (fun n => numToks n ++ [Tok.eF])

/-- The tokens of an atom code. -/
noncomputable def codeToks (c : List Bool) : List Tok := runD fieldStep (false, ()) c

theorem codeToks_encAtom (a : GroundAtom) : codeToks (Spec.encAtom a) = atomToks a := by
  have h1 : Spec.encAtom a = frame a.rel.name.bits ++ frame a.rel.arity.bits ++
      (a.args.map Nat.bits).flatMap frame := by
    simp [Spec.encAtom, Spec.atomFields, encPair_apply, encList, encNat_apply,
      List.flatMap_map, Function.comp_def]
  rw [codeToks, h1, List.append_assoc, runD_fl_frame, runD_fl_frame,
    ← List.append_nil ((a.args.map Nat.bits).flatMap frame), runD_fl_frames]
  simp [atomToks, numToks, runD_raw, List.flatMap_map]

/-- The tokens of a slice. -/
noncomputable def sliceToks (S : Finset GroundAtom) : List Tok :=
  (Spec.sliceCodes S).flatMap (fun c => codeToks c ++ [Tok.eA]) ++ [Tok.eSl]

/-- The tokens of an instance. -/
noncomputable def toks (i : Instance) : List Tok :=
  (encIntBin i.db.start).map Tok.b ++ Tok.eL ::
    (i.db.slices.flatMap sliceToks ++ Tok.eS ::
      (i.tuple.flatMap (fun d => numToks d ++ [Tok.eE]) ++ Tok.eT ::
        (encIntBin i.time).map Tok.b))

theorem encSlice_eq (S : Finset GroundAtom) :
    Spec.encSlice S = (Spec.sliceCodes S).flatMap frame := by
  simp [Spec.encSlice, encList, Function.comp_def]

theorem runD_enc (i : Instance) : runD topStep topInit (Spec.enc i) = toks i := by
  have h : Spec.enc i = frame (encIntBin i.db.start) ++
      (frame ((i.db.slices.map Spec.encSlice).flatMap frame) ++
        (frame ((i.tuple.map Nat.bits).flatMap frame) ++ encIntBin i.time)) := by
    simp [Spec.enc, Spec.instFields, encPair_apply, encList, encNat_apply, List.flatMap_map,
      Function.comp_def]
  rw [h, topInit, topStep, runD_then_frame, runD_then_frame, runD_then_frame,
    ← List.append_nil ((i.db.slices.map Spec.encSlice).flatMap frame), runD_fl_frames,
    ← List.append_nil ((i.tuple.map Nat.bits).flatMap frame), runD_fl_frames]
  simp only [runD_raw, runD_nil, List.append_nil, toks, List.flatMap_map, encSlice_eq]
  have e1 : (i.db.slices.flatMap fun a =>
      runD atomStep (false, false, ()) ((Spec.sliceCodes a).flatMap frame) ++ [Tok.eSl]) =
      i.db.slices.flatMap sliceToks := by
    refine List.flatMap_congr fun S _ => ?_
    rw [← List.append_nil ((Spec.sliceCodes S).flatMap frame), runD_fl_frames]
    simp [sliceToks, codeToks]
  rw [e1]
  rfl

end Proof
