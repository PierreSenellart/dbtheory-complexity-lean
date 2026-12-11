import Proof.Rainworm.Proof.TM
import CslibFrontier.Computability.Machines.Turing.SingleTape.TM0Restrict

/-!
# Correctness of the simulation

One cycle of the rainworm `delta M l` performs one step of the machine `M` (on the contents,
`cycleC`), and the preamble produces the encoding of the initial configuration on input `l`.
Consequently the rainworm creeps forever iff `M` does not halt on `l`.
-/

namespace RW.Sim

open Rainworm Turing Letter Mode

set_option linter.unusedSectionVars false

variable {Γ Λ : Type} [Fintype Γ] [DecidableEq Γ] [Inhabited Γ] [Fintype Λ] [DecidableEq Λ]
  [Inhabited Λ]

variable (M : TM0.Machine Γ Λ) (l : List Γ)

/-! ### The cycle on cells -/

def rrunC : Cell Γ Λ × Mode Λ → List (Cell Γ Λ) → Option (List (Cell Γ Λ))
  | s, [] => some [s.1]
  | s, x :: xs => match rdC M s x with
    | none => none
    | some (w, s') => (rrunC s' xs).map (w :: ·)

def cycleC (cs : List (Cell Γ Λ)) : Option (List (Cell Γ Λ)) :=
  match cs ++ [dflt] with
  | [] => none
  | x :: rest => (consC M x).bind fun s => rrunC M s rest

theorem rrun_lift : ∀ (xs : List (Cell Γ Λ)) (p : Cell Γ Λ) (m : Mode Λ),
    rrun (mach M l) (cell p, m) (xs.map cell ++ [raw]) =
      (rrunC M (p, m) (xs ++ [dflt])).map (List.map cell)
  | [], p, m => by
    simp only [List.map_nil, List.nil_append, rrun, rrunC, mach, rdT]
    cases hr : rdC M (p, m) dflt with
    | none => rfl
    | some r =>
      obtain ⟨w, p', m'⟩ := r
      simp [liftR, rrun, rrunC, mach, finT]
  | x :: xs, p, m => by
    simp only [List.map_cons, List.cons_append, rrun, rrunC]
    have e : (mach M l).rd (cell p, m) (cell x) = (rdC M (p, m) x).map liftR := rfl
    rw [e]
    cases hr : rdC M (p, m) x with
    | none => rfl
    | some r =>
      obtain ⟨w, p', m'⟩ := r
      simp only [Option.map_some, liftR]
      rw [rrun_lift xs p' m']
      simp [Option.map_map, Function.comp_def]

theorem cycle_lift (c : Cell Γ Λ) (cs : List (Cell Γ Λ)) :
    cycle (mach M l) ((c :: cs).map cell) = (cycleC M (c :: cs)).map (List.map cell) := by
  simp only [cycle, cycleC, List.map_cons, List.cons_append]
  have e : (mach M l).cons (cell c) = (consC M c).map fun s => (cell s.1, s.2) := rfl
  rw [e]
  cases hc : consC M c with
  | none => rfl
  | some s =>
    obtain ⟨p, m⟩ := s
    simp only [Option.map_some, Option.bind_some]
    exact rrun_lift M l cs p m

/-! ### The relation between contents and configurations -/

def strip (c : Cell Γ Λ) : Γ × Γ := (c.1, c.2.1)

/-- The symbol at tape position `p` (position `n ≥ 0` is the right track of cell `n`, position
`-n-1` the left track of cell `n`). -/
def val (cs : List (Cell Γ Λ)) (p : ℤ) : Γ :=
  if 0 ≤ p then (cs.getD p.toNat dflt).2.1 else (cs.getD (-p - 1).toNat dflt).1

def posOf (i : ℕ) (t : Bool) : ℤ := if t then -(i : ℤ) - 1 else i

def NoHead (A : List (Cell Γ Λ)) : Prop := ∀ c ∈ A, c.2.2 = none

def Rel (cs : List (Cell Γ Λ)) (C : TM0.Cfg Γ Λ) : Prop :=
  ∃ A h B t, cs = A ++ h :: B ∧ NoHead A ∧ NoHead B ∧ h.2.2 = some (C.q, t) ∧
    ∀ z : ℤ, C.Tape.nth z = val cs (posOf A.length t + z)

@[simp] theorem strip_withHd (c : Cell Γ Λ) (h : Option (Λ × Bool)) :
    strip (withHd c h) = strip c := rfl

@[simp] theorem withHd_hd (c : Cell Γ Λ) (h : Option (Λ × Bool)) : (withHd c h).2.2 = h := rfl

@[simp] theorem sym_withHd (t : Bool) (c : Cell Γ Λ) (h : Option (Λ × Bool)) :
    sym t (withHd c h) = sym t c := rfl

theorem sym_setSym_same (t : Bool) (c : Cell Γ Λ) (b : Γ) : sym t (setSym t c b) = b := by
  cases t <;> rfl

theorem sym_setSym_other (t : Bool) (c : Cell Γ Λ) (b : Γ) :
    sym (!t) (setSym t c b) = sym (!t) c := by
  cases t <;> rfl

@[simp] theorem noHead_nil : NoHead ([] : List (Cell Γ Λ)) := by simp [NoHead]

@[simp] theorem noHead_cons {c : Cell Γ Λ} {A : List (Cell Γ Λ)} :
    NoHead (c :: A) ↔ c.2.2 = none ∧ NoHead A := by simp [NoHead]

@[simp] theorem noHead_append {A B : List (Cell Γ Λ)} :
    NoHead (A ++ B) ↔ NoHead A ∧ NoHead B := by
  simp only [NoHead, List.mem_append]
  constructor
  · intro h; exact ⟨fun c hc => h c (Or.inl hc), fun c hc => h c (Or.inr hc)⟩
  · rintro ⟨h1, h2⟩ c (hc | hc)
    · exact h1 c hc
    · exact h2 c hc

@[simp] theorem dflt_hd : (dflt : Cell Γ Λ).2.2 = none := rfl

theorem getD_strip (cs cs' : List (Cell Γ Λ)) (h : cs'.map strip = cs.map strip ++ [strip (dflt : Cell Γ Λ)])
    (n : ℕ) : strip (cs'.getD n dflt) = strip (cs.getD n dflt) := by
  have e := List.getD_map (l := cs') (n := n) (d := dflt) strip
  rw [← e, h]
  rcases lt_or_ge n cs.length with hn | hn
  · rw [List.getD_append _ _ _ _ (by simpa using hn), List.getD_map]
  · rw [List.getD_append_right _ _ _ _ (by simpa using hn), List.getD_eq_default _ _ hn]
    simp only [List.length_map]
    rcases Nat.eq_or_lt_of_le hn with h' | h'
    · rw [← h']; simp
    · rw [List.getD_eq_default _ _ (by simp; omega)]

theorem val_congr {cs cs' : List (Cell Γ Λ)} (h : cs'.map strip = cs.map strip ++ [strip (dflt : Cell Γ Λ)]) :
    val cs' = val cs := by
  funext p
  unfold val
  split_ifs
  · have := getD_strip cs cs' h p.toNat
    simp only [strip, Prod.mk.injEq] at this; exact this.2
  · have := getD_strip cs cs' h (-p - 1).toNat
    simp only [strip, Prod.mk.injEq] at this; exact this.1

theorem getD_mid (A B : List (Cell Γ Λ)) (x x' : Cell Γ Λ) (n : ℕ) (hn : n ≠ A.length) :
    (A ++ x' :: B).getD n dflt = (A ++ x :: B).getD n dflt := by
  rcases lt_or_gt_of_ne hn with h | h
  · rw [List.getD_append _ _ _ _ h, List.getD_append _ _ _ _ h]
  · rw [List.getD_append_right _ _ _ _ h.le, List.getD_append_right _ _ _ _ h.le]
    obtain ⟨k, hk⟩ : ∃ k, n - A.length = k + 1 := ⟨n - A.length - 1, by omega⟩
    rw [hk]; rfl

theorem getD_at (A B : List (Cell Γ Λ)) (x : Cell Γ Λ) :
    (A ++ x :: B).getD A.length dflt = x := by
  rw [List.getD_append_right _ _ _ _ le_rfl]; simp

theorem val_pos (A B : List (Cell Γ Λ)) (h : Cell Γ Λ) (t : Bool) :
    val (A ++ h :: B) (posOf A.length t) = sym t h := by
  cases t
  · simp [val, posOf, sym, getD_at]
  · simp only [val, posOf, ite_true, sym]
    rw [if_neg (by omega)]
    have : (-(-(A.length : ℤ) - 1) - 1).toNat = A.length := by omega
    rw [this, getD_at]

theorem val_write (A B : List (Cell Γ Λ)) (x x' : Cell Γ Λ) (t : Bool)
    (hx : sym (!t) x' = sym (!t) x) (p : ℤ) :
    val (A ++ x' :: B) p = if p = posOf A.length t then sym t x' else val (A ++ x :: B) p := by
  split_ifs with hp
  · subst hp; exact val_pos A B x' t
  · unfold val
    split_ifs with h0
    · by_cases hn : p.toNat = A.length
      · rw [hn, getD_at, getD_at]
        cases t
        · exfalso; apply hp; simp [posOf]; omega
        · exact hx
      · rw [getD_mid A B x x' _ hn]
    · by_cases hn : (-p - 1).toNat = A.length
      · rw [hn, getD_at, getD_at]
        cases t
        · exact hx
        · exfalso; apply hp; simp [posOf]; omega
      · rw [getD_mid A B x x' _ hn]

/-! ### Computing a cycle -/

theorem rrunC_done : ∀ (xs : List (Cell Γ Λ)) (p : Cell Γ Λ),
    rrunC M (p, done) xs = some (p :: xs)
  | [], p => rfl
  | x :: xs, p => by simp [rrunC, rdC, rrunC_done xs x]

theorem rrunC_mark (x : Cell Γ Λ) (xs : List (Cell Γ Λ)) (p : Cell Γ Λ) (q : Λ) (t : Bool) :
    rrunC M (p, mark q t) (x :: xs) = some (p :: withHd x (some (q, t)) :: xs) := by
  simp [rrunC, rdC, rrunC_done]

theorem rrunC_copy (rest : List (Cell Γ Λ)) : ∀ (xs : List (Cell Γ Λ)) (p : Cell Γ Λ), NoHead xs →
    ∃ init last, p :: xs = init ++ [last] ∧
      rrunC M (p, normal) (xs ++ rest) = (rrunC M (last, normal) rest).map (init ++ ·)
  | [], p, _ => ⟨[], p, rfl, by simp⟩
  | x :: xs, p, hx => by
    simp only [noHead_cons] at hx
    obtain ⟨init, last, he, hr⟩ := rrunC_copy rest xs x hx.2
    refine ⟨p :: init, last, by rw [he]; rfl, ?_⟩
    simp only [List.cons_append, rrunC, rdC, hx.1, hr, Option.map_map]
    rfl

theorem cycleC_nil (h : Cell Γ Λ) (B : List (Cell Γ Λ)) :
    cycleC M (h :: B) = (consC M h).bind fun s => rrunC M s (B ++ [dflt]) := rfl

theorem cycleC_cons (A B : List (Cell Γ Λ)) (h : Cell Γ Λ) (hA : NoHead A) (hne : A ≠ []) :
    ∃ init last, A = init ++ [last] ∧
      cycleC M (A ++ h :: B) = (rrunC M (last, normal) (h :: (B ++ [dflt]))).map (init ++ ·) := by
  obtain ⟨a, A', rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [noHead_cons] at hA
  obtain ⟨init, last, he, hr⟩ := rrunC_copy M (h :: (B ++ [dflt])) A' a hA.2
  refine ⟨init, last, he, ?_⟩
  simp only [cycleC, List.cons_append, List.append_assoc, consC, hA.1, Option.bind_some]
  rw [← hr]


theorem step_eq (q : Λ) (T : Tape Γ) : TM0.step M ⟨q, T⟩ =
    (M q T.head).map (fun x => ⟨x.1, match x.2 with
      | .move d => T.move d
      | .write a => T.write a⟩) := by
  simp only [TM0.step]
  rfl

/-- The cycle on contents `A ++ h :: B` whose head cell `h` performs action `a`. -/
theorem cycleC_act (A B : List (Cell Γ Λ)) (h : Cell Γ Λ) (hA : NoHead A) {q : Λ} {t : Bool}
    (hh : h.2.2 = some (q, t)) :
    (A = [] → act M h true = none → cycleC M (A ++ h :: B) = none) ∧
    (A ≠ [] → act M h false = none → cycleC M (A ++ h :: B) = none) ∧
    (∀ h', act M h (decide (A = [])) = some (.loc h') →
      cycleC M (A ++ h :: B) = some (A ++ h' :: (B ++ [dflt]))) ∧
    (∀ q' t' b B', act M h (decide (A = [])) = some (.cr q' t') → B ++ [dflt] = b :: B' →
      cycleC M (A ++ h :: B) =
        some (A ++ withHd h none :: withHd b (some (q', t')) :: B')) ∧
    (∀ q' t' init last, A = init ++ [last] → act M h false = some (.cl q' t') →
      cycleC M (A ++ h :: B) =
        some (init ++ withHd last (some (q', t')) :: withHd h none :: (B ++ [dflt]))) := by
  by_cases hA0 : A = []
  · subst hA0
    simp only [List.nil_append, cycleC_nil, consC, hh, decide_true]
    refine ⟨fun _ ha => by simp [ha], fun h => absurd rfl h, fun h' ha => ?_,
      fun q' t' b B' ha hb => ?_, fun q' t' init last he => by simp at he⟩
    · simp [ha, rrunC_done]
    · simp [ha, hb, rrunC_mark]
  · obtain ⟨init, last, he, hc⟩ := cycleC_cons M A B h hA hA0
    rw [hc]
    simp only [rrunC, rdC, hh, hA0, decide_false]
    refine ⟨fun h => h.elim, fun _ ha => by simp [ha], fun h' ha => ?_,
      fun q' t' b B' ha hb => ?_, fun q' t' init' last' he' ha => ?_⟩
    · simp [ha, rrunC_done, he]
    · simp [ha, hb, rrunC_mark, he]
    · rw [he] at he'
      obtain ⟨rfl, h2⟩ := List.append_inj' he' rfl
      simp only [List.cons.injEq, and_true] at h2
      subst h2
      simp [ha, rrunC_done]

theorem act_none {h : Cell Γ Λ} {q : Λ} {t : Bool} (hh : h.2.2 = some (q, t))
    (hM : M q (sym t h) = none) (z : Bool) : act M h z = none := by
  simp [act, hh, hM]

theorem act_write {h : Cell Γ Λ} {q q' : Λ} {t : Bool} {b : Γ} (hh : h.2.2 = some (q, t))
    (hM : M q (sym t h) = some (q', .write b)) (z : Bool) :
    act M h z = some (.loc (withHd (setSym t h b) (some (q', t)))) := by
  simp [act, hh, hM]

theorem act_cr {h : Cell Γ Λ} {q q' : Λ} {t : Bool} {d : Dir} (hh : h.2.2 = some (q, t))
    (hM : M q (sym t h) = some (q', .move d)) (hd : cRight t d = true) (z : Bool) :
    act M h z = some (.cr q' t) := by
  simp [act, hh, hM, hd]

theorem act_fold {h : Cell Γ Λ} {q q' : Λ} {t : Bool} {d : Dir} (hh : h.2.2 = some (q, t))
    (hM : M q (sym t h) = some (q', .move d)) (hd : cRight t d = false) :
    act M h true = some (.loc (withHd h (some (q', !t)))) := by
  simp [act, hh, hM, hd]

theorem act_cl {h : Cell Γ Λ} {q q' : Λ} {t : Bool} {d : Dir} (hh : h.2.2 = some (q, t))
    (hM : M q (sym t h) = some (q', .move d)) (hd : cRight t d = false) :
    act M h false = some (.cl q' t) := by
  simp [act, hh, hM, hd]

theorem strip_app (A B : List (Cell Γ Λ)) :
    (A ++ B).map strip = A.map strip ++ B.map strip := List.map_append

/-- One cycle simulates one step of the machine. -/
theorem sim (cs : List (Cell Γ Λ)) (C : TM0.Cfg Γ Λ) (hR : Rel cs C) :
    (TM0.step M C = none → cycleC M cs = none) ∧
    (∀ C', TM0.step M C = some C' → ∃ cs', cycleC M cs = some cs' ∧ Rel cs' C') := by
  obtain ⟨A, h, B, t, rfl, hA, hB, hh, hnth⟩ := hR
  obtain ⟨q, T⟩ := C
  simp only at hh hnth
  have hhead : T.head = sym t h := by
    rw [← Tape.nth_zero, hnth 0, add_zero, val_pos]
  have hc := cycleC_act M A B h hA hh
  rw [step_eq, hhead]
  cases hM : M q (sym t h) with
  | none =>
    refine ⟨fun _ => ?_, fun C' h => by simp at h⟩
    by_cases hA0 : A = []
    · exact hc.1 hA0 (act_none M hh hM true)
    · exact hc.2.1 hA0 (act_none M hh hM false)
  | some x =>
    obtain ⟨q', a⟩ := x
    refine ⟨fun h => by simp at h, fun C' hC' => ?_⟩
    simp only [Option.map_some, Option.some.injEq] at hC'
    subst hC'
    cases a with
    | write b =>
      refine ⟨_, hc.2.2.1 _ (act_write M hh hM _), A, withHd (setSym t h b) (some (q', t)),
        B ++ [dflt], t, rfl, hA,
        by simp [hB], rfl, fun z => ?_⟩
      simp only
      rw [Tape.write_nth, val_congr (cs := A ++ setSym t h b :: B) (by simp),
        val_write A B h _ t (sym_setSym_other t h b)]
      by_cases hz : z = 0
      · simp [hz, sym_setSym_same]
      · rw [if_neg hz, if_neg (by omega), hnth z]
    | move d =>
      obtain ⟨b, B', hb⟩ : ∃ b B', B ++ [dflt] = b :: B' :=
        List.exists_cons_of_ne_nil (by simp)
      have hsB : (b :: B').map strip = B.map strip ++ [strip (dflt : Cell Γ Λ)] := by
        rw [← hb]; simp
      have hB' : NoHead B' := by
        have : NoHead (B ++ [dflt]) := by simp [hB]
        rw [hb] at this; exact (noHead_cons.1 this).2
      cases hd : cRight t d
      · by_cases hA0 : A = []
        · subst hA0
          refine ⟨_, hc.2.2.1 _ (by simpa using act_fold M hh hM hd), [],
            withHd h (some (q', !t)), B ++ [dflt], !t,
            rfl, by simp, by simp [hB], rfl, fun z => ?_⟩
          simp only
          rw [val_congr (cs := [] ++ h :: B) (by simp)]
          cases t <;> cases d <;> simp [cRight] at hd
          · rw [Tape.move_left_nth, hnth]; congr 1; simp [posOf]; omega
          · rw [Tape.move_right_nth, hnth]; congr 1; simp [posOf]
        · obtain ⟨init, last, he⟩ : ∃ init last, A = init ++ [last] :=
            ⟨A.dropLast, A.getLast hA0, (List.dropLast_append_getLast hA0).symm⟩
          have hlen : A.length = init.length + 1 := by rw [he]; simp
          refine ⟨_, hc.2.2.2.2 _ _ _ _ he (act_cl M hh hM hd), init,
            withHd last (some (q', t)),
            withHd h none :: (B ++ [dflt]), t, rfl, ?_, by simp [hB], rfl, fun z => ?_⟩
          · rw [he] at hA; exact (noHead_append.1 hA).1
          simp only
          rw [val_congr (cs := A ++ h :: B) (by rw [he]; simp)]
          cases t <;> cases d <;> simp [cRight] at hd
          · rw [Tape.move_left_nth, hnth]; congr 1; simp [posOf]; omega
          · rw [Tape.move_right_nth, hnth]; congr 1; simp [posOf]; omega
      · refine ⟨_, hc.2.2.2.1 _ _ _ _ (act_cr M hh hM hd _) hb, A ++ [withHd h none],
          withHd b (some (q', t)), B', t,
          by simp, by simp [hA], hB', rfl, fun z => ?_⟩
        simp only
        rw [val_congr (cs := A ++ h :: B) (by simp only [List.map_append, List.map_cons, strip_withHd, List.append_assoc, List.cons_append]; rw [← List.map_cons, hsB])]
        cases t <;> cases d <;> simp [cRight] at hd
        · rw [Tape.move_right_nth, hnth]; congr 1; simp [posOf]; omega
        · rw [Tape.move_left_nth, hnth]; congr 1; simp [posOf]; omega

end RW.Sim
