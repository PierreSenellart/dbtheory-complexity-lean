import Proof.Rainworm.Problem

/-!
# Generic facts about rainworm machines

* every word reachable from `α η₁₁` has exactly one state symbol, and on such words the
  computation step of a partial-function `∆` is deterministic;
* "creeps forever" is equivalent to "no reachable configuration is stuck";
* an abstract description (`Mach`) of a rainworm working in *cycles*: in each cycle the left
  sweep is the identity, the rear symbol is consumed into the state (`cons`), the right sweep
  rewrites letter by letter (`rd`), and the last letter is emitted (`fin`).  Under the
  hypotheses `Good` on `∆`, one cycle of the rainworm computes `cycle` on the contents of the
  rainworm.
-/

namespace RW

open Rainworm RSym Relation

/-! ### State symbols -/

/-- Whether a symbol is a state. -/
def isState : RSym → Bool
  | eta11 | eta0 | eta1 | qL0 _ | qR0 _ | qL1 _ | qR1 _ | qG0 _ | qG1 _ => true
  | _ => false

/-- A word without state symbols. -/
def SF (l : List RSym) : Prop := ∀ x ∈ l, isState x = false

@[simp] theorem sf_nil : SF [] := fun _ h => by simp at h

@[simp] theorem sf_cons {x : RSym} {l : List RSym} : SF (x :: l) ↔ isState x = false ∧ SF l := by
  simp [SF]

@[simp] theorem sf_append {a b : List RSym} : SF (a ++ b) ↔ SF a ∧ SF b := by
  simp only [SF, List.mem_append]
  constructor
  · intro h; exact ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩
  · rintro ⟨h1, h2⟩ x (hx | hx)
    · exact h1 x hx
    · exact h2 x hx

/-- The left part, state symbol and right part of the left hand side of an instruction. -/
def _root_.Rainworm.Instr.pre : Instr → List RSym
  | .d4 _ _ _ b' => [a1 b']
  | .d4' _ _ b _ => [a0 b]
  | .d5 _ _ => [gamma1]
  | .d5' _ _ => [gamma0]
  | _ => []

def _root_.Rainworm.Instr.st : Instr → RSym
  | .d1 => eta11
  | .d2 _ => eta0
  | .d3 _ => eta1
  | .d4 q _ _ _ => qL0 q
  | .d4' _ q' _ _ => qL1 q'
  | .d5 q _ => qL0 q
  | .d5' q _ => qL1 q
  | .d6 q _ _ => qG1 q
  | .d6' q _ _ => qG0 q
  | .d7 _ q' _ _ => qR1 q'
  | .d7' q _ _ _ => qR0 q
  | .d8 q _ => qR1 q

def _root_.Rainworm.Instr.post : Instr → List RSym
  | .d6 _ _ b => [a0 b]
  | .d6' _ _ b => [a1 b]
  | .d7 _ _ b _ => [a0 b]
  | .d7' _ _ _ b' => [a1 b']
  | .d8 _ _ => [omega0]
  | _ => []

theorem _root_.Rainworm.Instr.lhs_eq (i : Instr) : i.lhs = i.pre ++ i.st :: i.post := by
  cases i <;> rfl

theorem _root_.Rainworm.Instr.sf_pre (i : Instr) : SF i.pre := by
  cases i <;> simp [Instr.pre, isState]

theorem _root_.Rainworm.Instr.sf_post (i : Instr) : SF i.post := by
  cases i <;> simp [Instr.post, isState]

theorem _root_.Rainworm.Instr.isState_st (i : Instr) : isState i.st = true := by
  cases i <;> rfl

/-- The length of the left part of a left hand side is determined by its state symbol. -/
def preLen : RSym → ℕ
  | qL0 _ | qL1 _ => 1
  | _ => 0

def postLen : RSym → ℕ
  | qG0 _ | qG1 _ | qR0 _ | qR1 _ => 1
  | _ => 0

theorem _root_.Rainworm.Instr.pre_length (i : Instr) : i.pre.length = preLen i.st := by
  cases i <;> rfl

theorem _root_.Rainworm.Instr.post_length (i : Instr) : i.post.length = postLen i.st := by
  cases i <;> rfl

/-- The right hand side of an instruction also has exactly one state symbol. -/
theorem _root_.Rainworm.Instr.rhs_one (i : Instr) :
    ∃ a s b, i.rhs = a ++ s :: b ∧ SF a ∧ isState s = true ∧ SF b := by
  cases i
  · exact ⟨[gamma1], eta0, [], rfl, by simp [isState], rfl, by simp⟩
  · exact ⟨[a0 _], eta1, [], rfl, by simp [isState], rfl, by simp⟩
  · exact ⟨[], qL1 _, [omega0], rfl, by simp, rfl, by simp [isState]⟩
  · exact ⟨[], qL1 _, [a0 _], rfl, by simp, rfl, by simp [isState]⟩
  · exact ⟨[], qL0 _, [a1 _], rfl, by simp, rfl, by simp [isState]⟩
  · exact ⟨[beta1], qG0 _, [], rfl, by simp [isState], rfl, by simp⟩
  · exact ⟨[beta0], qG1 _, [], rfl, by simp [isState], rfl, by simp⟩
  · exact ⟨[gamma1], qR0 _, [], rfl, by simp [isState], rfl, by simp⟩
  · exact ⟨[gamma0], qR1 _, [], rfl, by simp [isState], rfl, by simp⟩
  · exact ⟨[a1 _], qR0 _, [], rfl, by simp [isState], rfl, by simp⟩
  · exact ⟨[a0 _], qR1 _, [], rfl, by simp [isState], rfl, by simp⟩
  · exact ⟨[a1 _], eta0, [], rfl, by simp [isState], rfl, by simp⟩

/-- Unique decomposition around the only state symbol. -/
theorem split_unique {a b c d : List RSym} {s t : RSym} (ha : SF a) (hb : SF b)
    (ht : isState t = true) (h : a ++ s :: b = c ++ t :: d) : a = c ∧ s = t ∧ b = d := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => simp only [List.nil_append, List.cons.injEq] at h; exact ⟨rfl, h.1, h.2⟩
    | cons y c =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      have : t ∈ b := by rw [h.2]; simp
      have := hb t this
      simp [ht] at this
  | cons x a ih =>
    cases c with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      have := ha x (by simp)
      rw [h.1] at this; simp [ht] at this
    | cons y c =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨h1, h2, h3⟩ := ih (fun z hz => ha z (by simp [hz])) h.2
      exact ⟨by rw [h.1, h1], h2, h3⟩

/-- A word with exactly one state symbol. -/
def One (w : List RSym) : Prop := ∃ a s b, w = a ++ s :: b ∧ SF a ∧ isState s = true ∧ SF b

theorem step_mem {Δ : Instance} {i : Instr} (hi : i ∈ Δ) (u v : List RSym) :
    Step Δ (u ++ i.lhs ++ v) (u ++ i.rhs ++ v) := ⟨i, hi, u, v, rfl, rfl⟩

/-- Inversion of a step on a word with one state symbol. -/
theorem step_inv {Δ : Instance} {a b v : List RSym} {s : RSym} (ha : SF a) (hb : SF b)
    (h : Step Δ (a ++ s :: b) v) :
    ∃ i ∈ Δ, ∃ w1 w2, a = w1 ++ i.pre ∧ i.st = s ∧ b = i.post ++ w2 ∧
      v = w1 ++ i.rhs ++ w2 := by
  obtain ⟨i, hi, w1, w2, hw, hv⟩ := h
  rw [Instr.lhs_eq] at hw
  have hw' : a ++ s :: b = (w1 ++ i.pre) ++ i.st :: (i.post ++ w2) := by
    rw [hw]; simp
  obtain ⟨h1, h2, h3⟩ := split_unique ha hb i.isState_st hw'
  exact ⟨i, hi, w1, w2, h1, h2.symm, h3, hv⟩

theorem one_step {Δ : Instance} {w v : List RSym} (hw : One w) (h : Step Δ w v) : One v := by
  obtain ⟨a, s, b, rfl, ha, hs, hb⟩ := hw
  obtain ⟨i, -, w1, w2, h1, -, h3, rfl⟩ := step_inv ha hb h
  obtain ⟨x, t, y, hr, hx, ht, hy⟩ := i.rhs_one
  refine ⟨w1 ++ x, t, y ++ w2, by rw [hr]; simp, ?_, ht, ?_⟩
  · rw [h1] at ha; simp only [sf_append] at ha ⊢; exact ⟨ha.1, hx⟩
  · rw [h3] at hb; simp only [sf_append] at hb ⊢; exact ⟨hy, hb.2⟩

/-- Determinism of the computation on words with one state symbol. -/
theorem step_det {Δ : Instance} (hpf : IsPartialFunction Δ) {w v v' : List RSym} (hw : One w)
    (h : Step Δ w v) (h' : Step Δ w v') : v = v' := by
  obtain ⟨a, s, b, rfl, ha, hs, hb⟩ := hw
  obtain ⟨i, hi, w1, w2, h1, h2, h3, rfl⟩ := step_inv ha hb h
  obtain ⟨j, hj, w1', w2', h1', h2', h3', rfl⟩ := step_inv ha hb h'
  have hpre : i.pre.length = j.pre.length := by rw [i.pre_length, j.pre_length, h2, h2']
  have hpost : i.post.length = j.post.length := by rw [i.post_length, j.post_length, h2, h2']
  rw [h1] at h1'
  obtain ⟨e1, e2⟩ := List.append_inj' h1' hpre
  rw [h3] at h3'
  obtain ⟨e3, e4⟩ := List.append_inj h3' hpost
  have : i.lhs = j.lhs := by rw [i.lhs_eq, j.lhs_eq, e2, e3, h2, h2']
  have := hpf i hi j hj this
  subst this; rw [e1, e4]

theorem one_initial : One initial := ⟨[alpha], eta11, [], rfl, by simp [isState], rfl, by simp⟩

/-! ### Creeping forever -/

/-- Reachability. -/
abbrev Reach (Δ : Instance) := ReflTransGen (Step Δ)

theorem one_reach {Δ : Instance} {w : List RSym} (h : Reach Δ initial w) : One w := by
  induction h with
  | refl => exact one_initial
  | tail _ hs ih => exact one_step ih hs

theorem creeps_iff {Δ : Instance} (hpf : IsPartialFunction Δ) :
    CreepsForever Δ ↔ ∀ w, Reach Δ initial w → ∃ v, Step Δ w v := by
  constructor
  · rintro ⟨c, h0, hc⟩ w hw
    have : ∃ n, c n = w := by
      induction hw with
      | refl => exact ⟨0, h0⟩
      | @tail b d hb hs ih =>
        obtain ⟨n, rfl⟩ := ih
        exact ⟨n + 1, step_det hpf (one_reach hb) (hc n) hs⟩
    obtain ⟨n, rfl⟩ := this
    exact ⟨_, hc n⟩
  · intro h
    classical
    let c : ℕ → List RSym := fun n =>
      Nat.rec initial (fun _ w => if hw : ∃ v, Step Δ w v then hw.choose else w) n
    have hr : ∀ n, Reach Δ initial (c n) ∧ Step Δ (c n) (c (n + 1)) := by
      intro n
      induction n with
      | zero =>
        have h0 := h initial ReflTransGen.refl
        refine ⟨ReflTransGen.refl, ?_⟩
        change Step Δ initial (if hw : ∃ v, Step Δ initial v then hw.choose else initial)
        rw [dif_pos h0]; exact h0.choose_spec
      | succ n ih =>
        have hreach : Reach Δ initial (c (n + 1)) := ih.1.tail ih.2
        refine ⟨hreach, ?_⟩
        have h0 := h _ hreach
        change Step Δ (c (n + 1)) (if hw : ∃ v, Step Δ (c (n + 1)) v then hw.choose else _)
        rw [dif_pos h0]; exact h0.choose_spec
    exact ⟨c, rfl, fun n => (hr n).2⟩

/-- `n`-step paths. -/
def Path (Δ : Instance) : ℕ → List RSym → List RSym → Prop
  | 0, a, b => a = b
  | n + 1, a, b => ∃ c, Step Δ a c ∧ Path Δ n c b

theorem path_of_reach {Δ : Instance} {a b : List RSym} (h : Reach Δ a b) : ∃ n, Path Δ n a b := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | head hs _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, _, hs, hn⟩

theorem path_trans {Δ : Instance} : ∀ {n m : ℕ} {a b c : List RSym},
    Path Δ n a b → Path Δ m b c → Path Δ (n + m) a c
  | 0, m, a, b, c, h1, h2 => by
    cases h1; simpa using h2
  | n + 1, m, a, b, c, ⟨d, hd, h1⟩, h2 => by
    rw [Nat.add_right_comm]
    exact ⟨d, hd, path_trans h1 h2⟩

theorem path_of_transGen {Δ : Instance} {a b : List RSym} (h : TransGen (Step Δ) a b) :
    ∃ n, 1 ≤ n ∧ Path Δ n a b := by
  obtain ⟨c, hc, hr⟩ := TransGen.head'_iff.1 h
  obtain ⟨n, hn⟩ := path_of_reach hr
  exact ⟨n + 1, by omega, c, hc, hn⟩

theorem det_path {Δ : Instance} (hpf : IsPartialFunction Δ) :
    ∀ {n m : ℕ} {a w W : List RSym}, One a → Path Δ n a w → Path Δ m a W → n < m →
      ∃ v, Step Δ w v
  | 0, m + 1, a, w, W, _, h1, ⟨c, hc, _⟩, _ => by
    cases h1; exact ⟨c, hc⟩
  | n + 1, m + 1, a, w, W, ha, ⟨c, hc, h1⟩, ⟨c', hc', h2⟩, hlt => by
    have := step_det hpf ha hc hc'
    subst this
    exact det_path hpf (one_step ha hc) h1 h2 (by omega)
  | _ + 1, 0, _, _, _, _, _, _, hlt => by omega

theorem creeps_of_unbounded {Δ : Instance} (hpf : IsPartialFunction Δ)
    (h : ∀ m, ∃ n, m ≤ n ∧ ∃ W, Path Δ n initial W) : CreepsForever Δ := by
  rw [creeps_iff hpf]
  intro w hw
  obtain ⟨n, hn⟩ := path_of_reach hw
  obtain ⟨n', hn', W, hW⟩ := h (n + 1)
  exact det_path hpf one_initial hn hW (by omega)

theorem not_creeps_of_stuck {Δ : Instance} (hpf : IsPartialFunction Δ) {w : List RSym}
    (hw : Reach Δ initial w) (hs : ∀ v, ¬ Step Δ w v) : ¬ CreepsForever Δ := by
  rw [creeps_iff hpf]
  intro h
  obtain ⟨v, hv⟩ := h w hw
  exact hs v hv

/-! ### Parity-indexed symbols and instructions -/

def aS : Bool → ℕ → RSym
  | true, x => a1 x
  | false, x => a0 x

def qLs : Bool → ℕ → RSym
  | true, x => qL1 x
  | false, x => qL0 x

def qRs : Bool → ℕ → RSym
  | true, x => qR1 x
  | false, x => qR0 x

def qGs : Bool → ℕ → RSym
  | true, x => qG1 x
  | false, x => qG0 x

def gam : Bool → RSym
  | true => gamma1
  | false => gamma0

def bet : Bool → RSym
  | true => beta1
  | false => beta0

@[simp] theorem isState_aS (p : Bool) (x : ℕ) : isState (aS p x) = false := by cases p <;> rfl
@[simp] theorem isState_gam (p : Bool) : isState (gam p) = false := by cases p <;> rfl
@[simp] theorem isState_bet (p : Bool) : isState (bet p) = false := by cases p <;> rfl
@[simp] theorem isState_alpha : isState alpha = false := rfl
@[simp] theorem isState_omega0 : isState omega0 = false := rfl
@[simp] theorem isState_eta0 : isState eta0 = true := rfl
@[simp] theorem isState_qLs (p : Bool) (x : ℕ) : isState (qLs p x) = true := by cases p <;> rfl
@[simp] theorem isState_qRs (p : Bool) (x : ℕ) : isState (qRs p x) = true := by cases p <;> rfl
@[simp] theorem isState_qGs (p : Bool) (x : ℕ) : isState (qGs p x) = true := by cases p <;> rfl

/-- Letters with alternating parities. -/
def enc : Bool → List ℕ → List RSym
  | _, [] => []
  | p, x :: xs => aS p x :: enc (!p) xs

@[simp] theorem enc_nil (p : Bool) : enc p [] = [] := rfl
@[simp] theorem enc_cons (p : Bool) (x : ℕ) (xs : List ℕ) :
    enc p (x :: xs) = aS p x :: enc (!p) xs := rfl

theorem enc_concat (p : Bool) (xs : List ℕ) (x : ℕ) :
    enc p (xs ++ [x]) = enc p xs ++ [aS (p ^^ xs.length.bodd) x] := by
  induction xs generalizing p with
  | nil => simp
  | cons y xs ih =>
    simp only [List.cons_append, enc_cons, ih, List.length_cons, Nat.bodd_succ]
    cases p <;> simp

@[simp] theorem sf_enc (p : Bool) (xs : List ℕ) : SF (enc p xs) := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- The slime trail after `n` cycles. -/
def trail : ℕ → List RSym
  | 0 => []
  | n + 1 => trail n ++ [bet (!n.bodd)]

@[simp] theorem sf_trail (n : ℕ) : SF (trail n) := by
  induction n with
  | zero => simp [trail]
  | succ n ih => simp [trail, ih]

/-- The configuration at the start of a cycle, with contents `cs`. -/
def cfg (cs : List ℕ) : List RSym :=
  [alpha] ++ trail cs.length ++ [gam (!cs.length.bodd)] ++ enc cs.length.bodd cs ++ [eta0]

def leftI : Bool → ℕ → Instr
  | true, x => .d4 0 0 x x
  | false, x => .d4' 0 0 x x

def gamI : Bool → Instr
  | true => .d5 0 0
  | false => .d5' 0 0

def consI : Bool → ℕ → ℕ → Instr
  | true, s, x => .d6' 0 s x
  | false, s, x => .d6 0 s x

def rdI : Bool → ℕ → ℕ → ℕ → ℕ → Instr
  | true, s, x, w, s' => .d7 s' s x w
  | false, s, x, w, s' => .d7' s s' w x

theorem leftI_lhs (p : Bool) (x : ℕ) : (leftI p x).lhs = [aS p x, qLs (!p) 0] := by
  cases p <;> rfl
theorem leftI_rhs (p : Bool) (x : ℕ) : (leftI p x).rhs = [qLs p 0, aS (!p) x] := by
  cases p <;> rfl
theorem gamI_lhs (g : Bool) : (gamI g).lhs = [gam g, qLs (!g) 0] := by cases g <;> rfl
theorem gamI_rhs (g : Bool) : (gamI g).rhs = [bet g, qGs (!g) 0] := by cases g <;> rfl
theorem consI_lhs (g : Bool) (s x : ℕ) : (consI g s x).lhs = [qGs (!g) 0, aS g x] := by
  cases g <;> rfl
theorem consI_rhs (g : Bool) (s x : ℕ) : (consI g s x).rhs = [gam (!g), qRs g s] := by
  cases g <;> rfl
theorem rdI_lhs (p : Bool) (s x w s' : ℕ) : (rdI p s x w s').lhs = [qRs p s, aS (!p) x] := by
  cases p <;> rfl
theorem rdI_rhs (p : Bool) (s x w s' : ℕ) :
    (rdI p s x w s').rhs = [aS p w, qRs (!p) s'] := by
  cases p <;> rfl

/-- Instructions whose state symbol is a right-moving state read one symbol to the right. -/
theorem st_qRs {i : Instr} {p : Bool} {s : ℕ} (h : i.st = qRs p s) :
    i.pre = [] ∧ ∃ y, i.post = [y] ∧ i.lhs = [qRs p s, y] := by
  cases p <;> cases i <;> simp_all [Instr.st, qRs, Instr.pre, Instr.post, Instr.lhs]

theorem st_qGs {i : Instr} {p : Bool} {s : ℕ} (h : i.st = qGs p s) :
    i.pre = [] ∧ ∃ y, i.post = [y] ∧ i.lhs = [qGs p s, y] := by
  cases p <;> cases i <;> simp_all [Instr.st, qGs, Instr.pre, Instr.post, Instr.lhs]

/-- A word stuck at a right-moving or `γ`-state: no instruction has the left hand side formed
by the state and the next symbol. -/
theorem stuck_of {Δ : Instance} {w a b : List RSym} {s y : RSym} (hw : w = a ++ s :: y :: b)
    (ha : SF a) (hb : SF (y :: b))
    (hst : ∀ i ∈ Δ, i.st = s → i.pre = [] ∧ ∃ z, i.post = [z] ∧ i.lhs = [s, z])
    (hno : ∀ i ∈ Δ, i.lhs ≠ [s, y]) : ∀ v, ¬ Step Δ w v := by
  intro v hv
  subst hw
  obtain ⟨i, hi, w1, w2, -, h2, h3, -⟩ := step_inv ha hb hv
  obtain ⟨-, z, hz, hl⟩ := hst i hi h2
  rw [hz] at h3
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at h3
  rw [← h3.1] at hl
  exact hno i hi hl

/-! ### Abstract cycle machines -/

/-- An abstract description of a cycle-based rainworm: letters `L` and right-sweep states `S`
with injective codes, the letter `raw` appended by `♦₂`, letters allowed in the left sweep,
the consumption of the rear letter, the right sweep and the final emission. -/
structure Mach (L S : Type) where
  cL : L → ℕ
  cS : S → ℕ
  raw : L
  lok : L → Prop
  cons : L → Option S
  rd : S → L → Option (L × S)
  fin : S → Option L

variable {L S : Type}

/-- The right sweep. -/
def rrun (R : Mach L S) : S → List L → Option (List L)
  | s, [] => (R.fin s).map fun w => [w]
  | s, x :: xs => match R.rd s x with
    | none => none
    | some (w, s') => (rrun R s' xs).map (w :: ·)

/-- One cycle on the contents of the rainworm. -/
def cycle (R : Mach L S) (xs : List L) : Option (List L) :=
  match xs ++ [R.raw] with
  | [] => none
  | x :: rest => (R.cons x).bind fun s => rrun R s rest

theorem rrun_length (R : Mach L S) : ∀ (s : S) (xs ys : List L), rrun R s xs = some ys →
    ys.length = xs.length + 1
  | s, [], ys, h => by
    simp only [rrun, Option.map_eq_some_iff] at h
    obtain ⟨w, -, rfl⟩ := h; rfl
  | s, x :: xs, ys, h => by
    simp only [rrun] at h
    split at h
    · cases h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨ys', h', rfl⟩ := h
      simp [rrun_length R _ xs ys' h']

theorem cycle_length (R : Mach L S) {xs ys : List L} (h : cycle R xs = some ys) :
    ys.length = xs.length + 1 := by
  unfold cycle at h
  generalize hx : xs ++ [R.raw] = full at h
  cases full with
  | nil => simp at hx
  | cons x rest =>
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨s, -, h⟩ := h
    have := congrArg List.length hx
    simp at this
    rw [rrun_length R s rest ys h]; omega

/-- Hypotheses on `∆` making it implement the abstract machine `R`. -/
structure Good (Δ : Instance) (R : Mach L S) : Prop where
  pf : IsPartialFunction Δ
  h1 : Instr.d1 ∈ Δ
  h2 : Instr.d2 (R.cL R.raw) ∈ Δ
  h3 : Instr.d3 0 ∈ Δ
  h5 : ∀ g, gamI g ∈ Δ
  hL : ∀ x, R.lok x → ∀ p, leftI p (R.cL x) ∈ Δ
  hC : ∀ x s, R.cons x = some s → ∀ g, consI g (R.cS s) (R.cL x) ∈ Δ
  hR : ∀ s x w s', R.rd s x = some (w, s') → ∀ p, rdI p (R.cS s) (R.cL x) (R.cL w) (R.cS s') ∈ Δ
  hF : ∀ s w, R.fin s = some w → Instr.d8 (R.cS s) (R.cL w) ∈ Δ
  nC : ∀ x, R.cons x = none → ∀ g, ∀ i ∈ Δ, i.lhs ≠ [qGs (!g) 0, aS g (R.cL x)]
  nR : ∀ s x, R.rd s x = none → ∀ p, ∀ i ∈ Δ, i.lhs ≠ [qRs p (R.cS s), aS (!p) (R.cL x)]
  nF : ∀ s, R.fin s = none → ∀ i ∈ Δ, i.lhs ≠ [qRs true (R.cS s), omega0]

variable {Δ : Instance} {R : Mach L S}

theorem reach_step {i : Instr} (hi : i ∈ Δ) {w v : List RSym} (u t : List RSym)
    (hw : w = u ++ i.lhs ++ t) (hv : v = u ++ i.rhs ++ t) : Step Δ w v := by
  subst hw hv; exact step_mem hi u t

theorem left_sweep (hG : Good Δ R) : ∀ (xs : List L), (∀ x ∈ xs, R.lok x) →
    ∀ (u v : List RSym) (p : Bool),
    Reach Δ (u ++ enc p (xs.map R.cL) ++ qLs (p ^^ xs.length.bodd) 0 :: v)
      (u ++ qLs p 0 :: enc (!p) (xs.map R.cL) ++ v)
  | [], _, u, v, p => by simpa using (ReflTransGen.refl : Reach Δ (u ++ qLs p 0 :: v) _)
  | x :: xs, hx, u, v, p => by
    have ih := left_sweep hG xs (fun y hy => hx y (by simp [hy])) (u ++ [aS p (R.cL x)]) v (!p)
    have e : (p ^^ (x :: xs).length.bodd) = ((!p) ^^ xs.length.bodd) := by
      simp [Nat.bodd_succ]
    rw [e]
    refine ReflTransGen.tail (b := u ++ [aS p (R.cL x)] ++ qLs (!p) 0 :: enc (!!p) (xs.map R.cL)
      ++ v) ?_ ?_
    · simpa using ih
    · refine reach_step (hG.hL x (hx x (by simp)) p) u (enc p (xs.map R.cL) ++ v) ?_ ?_
      · rw [leftI_lhs]; simp
      · rw [leftI_rhs]; simp

theorem right_sweep (hG : Good Δ R) : ∀ (xs : List L) (s : S) (ys : List L),
    rrun R s xs = some ys → ∀ (u v : List RSym) (p : Bool), (p ^^ xs.length.bodd) = true →
    Reach Δ (u ++ qRs p (R.cS s) :: enc (!p) (xs.map R.cL) ++ omega0 :: v)
      (u ++ enc p (ys.map R.cL) ++ eta0 :: v)
  | [], s, ys, h, u, v, p, hp => by
    simp only [rrun, Option.map_eq_some_iff] at h
    obtain ⟨w, hw, rfl⟩ := h
    simp only [List.length_nil, Nat.bodd_zero, Bool.xor_false] at hp
    subst hp
    refine ReflTransGen.single (reach_step (hG.hF s w hw) u v ?_ ?_) <;> simp [Instr.lhs,
      Instr.rhs, qRs, aS]
  | x :: xs, s, ys, h, u, v, p, hp => by
    simp only [rrun] at h
    split at h
    · cases h
    · rename_i w s' hrd
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨ys', h', rfl⟩ := h
      have hp' : ((!p) ^^ xs.length.bodd) = true := by
        simpa [Nat.bodd_succ] using hp
      have ih := right_sweep hG xs s' ys' h' (u ++ [aS p (R.cL w)]) v (!p) hp'
      refine ReflTransGen.head (b := u ++ [aS p (R.cL w)] ++ qRs (!p) (R.cS s') ::
        enc (!!p) (xs.map R.cL) ++ omega0 :: v) ?_ ?_
      · refine reach_step (hG.hR s x w s' hrd p) u (enc p (xs.map R.cL) ++ omega0 :: v) ?_ ?_
        · rw [rdI_lhs]; simp
        · rw [rdI_rhs]; simp
      · simpa using ih

theorem right_stuck (hG : Good Δ R) : ∀ (xs : List L) (s : S),
    rrun R s xs = none → ∀ (u v : List RSym) (p : Bool), SF u → SF v →
    (p ^^ xs.length.bodd) = true →
    ∃ w, Reach Δ (u ++ qRs p (R.cS s) :: enc (!p) (xs.map R.cL) ++ omega0 :: v) w ∧
      ∀ v', ¬ Step Δ w v'
  | [], s, h, u, v, p, hu, hv, hp => by
    simp only [rrun, Option.map_eq_none_iff] at h
    simp only [List.length_nil, Nat.bodd_zero, Bool.xor_false] at hp
    subst hp
    refine ⟨_, ReflTransGen.refl, ?_⟩
    exact stuck_of (a := u) (b := v) (by simp) hu (by simp [hv]) (fun i _ h => st_qRs h)
      (hG.nF s h)
  | x :: xs, s, h, u, v, p, hu, hv, hp => by
    simp only [rrun] at h
    split at h
    · rename_i hrd
      refine ⟨_, ReflTransGen.refl, ?_⟩
      exact stuck_of (a := u) (b := enc p (xs.map R.cL) ++ omega0 :: v) (by simp) hu
        (by simp [hv]) (fun i _ h => st_qRs h) (hG.nR s x hrd p)
    · rename_i w s' hrd
      simp only [Option.map_eq_none_iff] at h
      have hp' : ((!p) ^^ xs.length.bodd) = true := by
        simpa [Nat.bodd_succ] using hp
      obtain ⟨w', hr, hs⟩ := right_stuck hG xs s' h (u ++ [aS p (R.cL w)]) v (!p)
        (by simp [hu]) hv hp'
      refine ⟨w', ReflTransGen.head ?_ (by simpa using hr), hs⟩
      refine reach_step (hG.hR s x w s' hrd p) u (enc p (xs.map R.cL) ++ omega0 :: v) ?_ ?_
      · rw [rdI_lhs]; simp
      · rw [rdI_rhs]; simp

/-- The first part of a cycle: growing, the left sweep and the move of the rear end. -/
theorem cycle_start (hG : Good Δ R) (xs : List L) (hx : ∀ x ∈ xs, R.lok x) (hraw : R.lok R.raw)
    (x : L) (rest : List L) (he : xs ++ [R.raw] = x :: rest) :
    TransGen (Step Δ) (cfg (xs.map R.cL))
      ([alpha] ++ trail xs.length ++ [bet (!xs.length.bodd)] ++
        qGs xs.length.bodd 0 :: aS (!xs.length.bodd) (R.cL x) ::
          enc xs.length.bodd (rest.map R.cL) ++ [omega0]) := by
  set n := xs.length with hn
  have hall : ∀ y ∈ xs ++ [R.raw], R.lok y := by
    intro y hy; simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact hx y hy
    · exact hraw
  -- ♦₂
  have s1 : Step Δ (cfg (xs.map R.cL))
      ([alpha] ++ trail n ++ [gam (!n.bodd)] ++ enc n.bodd (xs.map R.cL) ++
        [aS false (R.cL R.raw), eta1]) := by
    refine reach_step hG.h2 ([alpha] ++ trail n ++ [gam (!n.bodd)] ++ enc n.bodd (xs.map R.cL))
      [] ?_ ?_
    · simp [cfg, Instr.lhs, hn]
    · simp [Instr.rhs, aS]
  -- ♦₃
  have s2 : Step Δ ([alpha] ++ trail n ++ [gam (!n.bodd)] ++ enc n.bodd (xs.map R.cL) ++
        [aS false (R.cL R.raw), eta1])
      ([alpha] ++ trail n ++ [gam (!n.bodd)] ++ enc n.bodd (xs.map R.cL) ++
        [aS false (R.cL R.raw), qLs true 0, omega0]) := by
    refine reach_step hG.h3 ([alpha] ++ trail n ++ [gam (!n.bodd)] ++ enc n.bodd (xs.map R.cL) ++
      [aS false (R.cL R.raw)]) [] ?_ ?_
    · simp [Instr.lhs]
    · simp [Instr.rhs, qLs]
  -- left sweep
  have s3 := left_sweep hG (xs ++ [R.raw]) hall ([alpha] ++ trail n ++ [gam (!n.bodd)])
    [omega0] n.bodd
  have e3 : (n.bodd ^^ (xs ++ [R.raw]).length.bodd) = true := by
    simp [hn, Nat.bodd_succ]
  rw [e3] at s3
  have e4 : enc n.bodd ((xs ++ [R.raw]).map R.cL) =
      enc n.bodd (xs.map R.cL) ++ [aS false (R.cL R.raw)] := by
    rw [List.map_append, List.map_singleton, enc_concat]; simp [hn]
  rw [e4] at s3
  -- ♦₅
  have s4 : Step Δ ([alpha] ++ trail n ++ [gam (!n.bodd)] ++ qLs n.bodd 0 ::
        enc (!n.bodd) ((xs ++ [R.raw]).map R.cL) ++ [omega0])
      ([alpha] ++ trail n ++ [bet (!n.bodd)] ++ qGs n.bodd 0 ::
        enc (!n.bodd) ((xs ++ [R.raw]).map R.cL) ++ [omega0]) := by
    refine reach_step (hG.h5 (!n.bodd)) ([alpha] ++ trail n)
      (enc (!n.bodd) ((xs ++ [R.raw]).map R.cL) ++ [omega0]) ?_ ?_
    · rw [gamI_lhs]; simp
    · rw [gamI_rhs]; simp
  rw [he] at s4 s3
  simp only [List.map_cons, enc_cons, Bool.not_not] at s4 s3
  have s3' : Reach Δ ([alpha] ++ trail n ++ [gam (!n.bodd)] ++ enc n.bodd (xs.map R.cL) ++
        [aS false (R.cL R.raw), qLs true 0, omega0])
      ([alpha] ++ trail n ++ [gam (!n.bodd)] ++ qLs n.bodd 0 :: aS (!n.bodd) (R.cL x) ::
        enc n.bodd (rest.map R.cL) ++ [omega0]) := by
    simpa using s3
  exact TransGen.head' s1 (ReflTransGen.head s2 (ReflTransGen.tail s3' s4))

theorem cycle_some (hG : Good Δ R) (xs ys : List L) (hx : ∀ x ∈ xs, R.lok x) (hraw : R.lok R.raw)
    (h : cycle R xs = some ys) : TransGen (Step Δ) (cfg (xs.map R.cL)) (cfg (ys.map R.cL)) := by
  have hlen := cycle_length R h
  unfold cycle at h
  generalize he : xs ++ [R.raw] = full at h
  cases full with
  | nil => simp at he
  | cons x rest =>
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨s, hs, h⟩ := h
    have hrl : rest.length = xs.length := by
      have := congrArg List.length he; simp at this; omega
    refine TransGen.trans_left (cycle_start hG xs hx hraw x rest he) ?_
    have s5 := reach_step (Δ := Δ) (hG.hC x s hs (!xs.length.bodd))
      ([alpha] ++ trail xs.length ++ [bet (!xs.length.bodd)])
      (enc xs.length.bodd (rest.map R.cL) ++ [omega0])
      (w := [alpha] ++ trail xs.length ++ [bet (!xs.length.bodd)] ++
        qGs xs.length.bodd 0 :: aS (!xs.length.bodd) (R.cL x) ::
          enc xs.length.bodd (rest.map R.cL) ++ [omega0])
      (v := [alpha] ++ trail xs.length ++ [bet (!xs.length.bodd), gam xs.length.bodd] ++
        qRs (!xs.length.bodd) (R.cS s) :: enc xs.length.bodd (rest.map R.cL) ++ [omega0])
      (by rw [consI_lhs]; simp) (by rw [consI_rhs]; simp)
    refine ReflTransGen.head s5 ?_
    have s6 := right_sweep hG rest s ys h
      ([alpha] ++ trail xs.length ++ [bet (!xs.length.bodd), gam xs.length.bodd]) []
      (!xs.length.bodd) (by rw [hrl]; simp)
    simp only [Bool.not_not] at s6
    convert s6 using 1
    all_goals simp [cfg, hlen, trail, Nat.bodd_succ]

theorem cycle_none (hG : Good Δ R) (xs : List L) (hx : ∀ x ∈ xs, R.lok x) (hraw : R.lok R.raw)
    (h : cycle R xs = none) : ∃ w, Reach Δ (cfg (xs.map R.cL)) w ∧ ∀ v, ¬ Step Δ w v := by
  unfold cycle at h
  generalize he : xs ++ [R.raw] = full at h
  cases full with
  | nil => simp at he
  | cons x rest =>
    have hrl : rest.length = xs.length := by
      have := congrArg List.length he; simp at this; omega
    have h0 := cycle_start hG xs hx hraw x rest he
    cases hc : R.cons x with
    | none =>
      refine ⟨_, h0.to_reflTransGen, ?_⟩
      refine stuck_of (a := [alpha] ++ trail xs.length ++ [bet (!xs.length.bodd)])
        (s := qGs xs.length.bodd 0) (y := aS (!xs.length.bodd) (R.cL x))
        (b := enc xs.length.bodd (rest.map R.cL) ++ [omega0]) (by simp) (by simp) (by simp)
        (fun i _ h => st_qGs h) ?_
      simpa using hG.nC x hc (!xs.length.bodd)
    | some s =>
      simp only [hc, Option.bind_some] at h
      obtain ⟨w, hr, hs⟩ := right_stuck hG rest s h
        ([alpha] ++ trail xs.length ++ [bet (!xs.length.bodd), gam xs.length.bodd]) []
        (!xs.length.bodd) (by simp) (by simp) (by rw [hrl]; simp)
      refine ⟨w, ReflTransGen.trans h0.to_reflTransGen (ReflTransGen.head ?_ (by simpa using hr)),
        hs⟩
      exact reach_step (Δ := Δ) (hG.hC x s hc (!xs.length.bodd))
        ([alpha] ++ trail xs.length ++ [bet (!xs.length.bodd)])
        (enc xs.length.bodd (rest.map R.cL) ++ [omega0])
        (by rw [consI_lhs]; simp) (by rw [consI_rhs]; simp)

theorem init_step (hG : Good Δ R) : Step Δ initial (cfg []) :=
  reach_step hG.h1 [alpha] [] (by rfl) (by rfl)

end RW
