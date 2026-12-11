import Proof.Rainworm.Proof.Basic
import Mathlib

/-!
# A rainworm simulating a `TM0` machine

The two-way infinite tape is folded at a fixed position: the contents of the rainworm are cells
carrying a left-track symbol, a right-track symbol and possibly the head.  In each cycle the
right sweep (with a delay of one letter, so that the consumed rear letter is written back)
performs one step of the machine.  Before the simulation starts, a preamble writes the input,
one cell per cycle; the preamble letters `pre j` carry their index.
-/

namespace RW.Sim

open Rainworm Turing

set_option linter.unusedSectionVars false

variable {Γ Λ : Type} [Fintype Γ] [DecidableEq Γ] [Inhabited Γ] [Fintype Λ] [DecidableEq Λ]
  [Inhabited Λ]

/-- A cell: left-track symbol, right-track symbol and the head (state and track; track `true`
is the left track). -/
abbrev Cell (Γ Λ : Type) := Γ × Γ × Option (Λ × Bool)

inductive Letter (Γ Λ : Type) where
  | raw
  | pre (j : ℕ)
  | cell (c : Cell Γ Λ)

instance : Nonempty (Letter Γ Λ) := ⟨.raw⟩

inductive Mode (Λ : Type) where
  | normal
  | done
  | mark (q : Λ) (t : Bool)

instance : Nonempty (Mode Λ) := ⟨.normal⟩

abbrev St (Γ Λ : Type) := Letter Γ Λ × Mode Λ

open Letter Mode

/-! ### Codes -/

noncomputable def eC (c : Cell Γ Λ) : ℕ := (Fintype.equivFin (Cell Γ Λ) c : ℕ)

theorem eC_inj : Function.Injective (eC : Cell Γ Λ → ℕ) := by
  intro a b h
  exact (Fintype.equivFin (Cell Γ Λ)).injective (Fin.ext h)

noncomputable def eM (x : Λ × Bool) : ℕ := (Fintype.equivFin (Λ × Bool) x : ℕ)

theorem eM_inj : Function.Injective (eM : Λ × Bool → ℕ) := by
  intro a b h
  exact (Fintype.equivFin (Λ × Bool)).injective (Fin.ext h)

noncomputable def cL : Letter Γ Λ → ℕ
  | raw => 0
  | pre j => 2 * j + 1
  | cell c => 2 * eC c + 2

noncomputable def cM : Mode Λ → ℕ
  | normal => 0
  | done => 1
  | mark q t => eM (q, t) + 2

noncomputable def cS (s : St Γ Λ) : ℕ := Nat.pair (cL s.1) (cM s.2)

theorem cL_inj : Function.Injective (cL : Letter Γ Λ → ℕ) := by
  intro a b h
  cases a with
  | raw => cases b <;> simp only [cL] at h <;> first | rfl | omega
  | pre j =>
    cases b with
    | pre j' => simp only [cL] at h; congr 1; omega
    | _ => simp only [cL] at h; omega
  | cell c =>
    cases b with
    | cell c' => simp only [cL] at h; congr 1; exact eC_inj (by omega)
    | _ => simp only [cL] at h; omega

theorem cM_inj : Function.Injective (cM : Mode Λ → ℕ) := by
  intro a b h
  cases a with
  | normal => cases b <;> simp only [cM] at h <;> first | rfl | omega
  | done => cases b <;> simp only [cM] at h <;> first | rfl | omega
  | mark q t =>
    cases b with
    | mark q' t' =>
      simp only [cM] at h
      have := eM_inj (by omega : eM (q, t) = eM (q', t'))
      simp only [Prod.mk.injEq] at this
      rw [this.1, this.2]
    | _ => simp only [cM] at h; omega

theorem cS_inj : Function.Injective (cS : St Γ Λ → ℕ) := by
  intro a b h
  simp only [cS, Nat.pair_eq_pair] at h
  exact Prod.ext (cL_inj h.1) (cM_inj h.2)

noncomputable def decL : ℕ → Letter Γ Λ := Function.invFun cL
noncomputable def decS : ℕ → St Γ Λ := Function.invFun cS

@[simp] theorem decL_cL (x : Letter Γ Λ) : decL (cL x) = x :=
  Function.leftInverse_invFun cL_inj x
@[simp] theorem decS_cS (x : St Γ Λ) : decS (cS x) = x :=
  Function.leftInverse_invFun cS_inj x

/-! ### The machine -/

variable (M : TM0.Machine Γ Λ) (l : List Γ)

def sym (t : Bool) (c : Cell Γ Λ) : Γ := if t then c.1 else c.2.1
def setSym (t : Bool) (c : Cell Γ Λ) (b : Γ) : Cell Γ Λ :=
  if t then (b, c.2.1, c.2.2) else (c.1, b, c.2.2)
def withHd (c : Cell Γ Λ) (h : Option (Λ × Bool)) : Cell Γ Λ := (c.1, c.2.1, h)
def dflt : Cell Γ Λ := (default, default, none)

inductive Act (Γ Λ : Type) where
  | loc (c : Cell Γ Λ)
  | cl (q : Λ) (t : Bool)
  | cr (q : Λ) (t : Bool)

/-- Whether a move of the machine head moves right in the contents of the rainworm. -/
def cRight : Bool → Dir → Bool
  | false, .right => true
  | true, .left => true
  | _, _ => false

/-- The action of the machine on the head cell `c` (`zero`: `c` is the cell at the fold). -/
def act (c : Cell Γ Λ) (zero : Bool) : Option (Act Γ Λ) :=
  match c.2.2 with
  | none => none
  | some (q, t) => match M q (sym t c) with
    | none => none
    | some (q', .write b) => some (.loc (withHd (setSym t c b) (some (q', t))))
    | some (q', .move d) =>
      if cRight t d then some (.cr q' t)
      else if zero then some (.loc (withHd c (some (q', !t)))) else some (.cl q' t)

def consC (c : Cell Γ Λ) : Option (Cell Γ Λ × Mode Λ) :=
  match c.2.2 with
  | none => some (c, normal)
  | some _ => match act M c true with
    | some (.loc c') => some (c', done)
    | some (.cr q t) => some (withHd c none, mark q t)
    | _ => none

def rdC : Cell Γ Λ × Mode Λ → Cell Γ Λ → Option (Cell Γ Λ × (Cell Γ Λ × Mode Λ))
  | (p, normal), x => match x.2.2 with
    | none => some (p, (x, normal))
    | some _ => match act M x false with
      | none => none
      | some (.loc x') => some (p, (x', done))
      | some (.cl q t) => some (withHd p (some (q, t)), (withHd x none, done))
      | some (.cr q t) => some (p, (withHd x none, mark q t))
  | (p, done), x => some (p, (x, done))
  | (p, mark q t), x => some (p, (withHd x (some (q, t)), done))

/-- The preamble cell holding the `j`-th letter of the reversed input. -/
def untag (j : ℕ) : Cell Γ Λ := (l.reverse.getI j, default, none)
/-- The cell holding the first input letter, with the head in the initial state. -/
def headCell (j : ℕ) : Cell Γ Λ := (l.reverse.getI j, default, some (default, true))

def nxt (j : ℕ) : Letter Γ Λ :=
  if j + 2 = l.length then cell (headCell l (j + 1)) else pre (j + 1)

def first : Letter Γ Λ :=
  if l.length = 0 then cell (default, default, some (default, false))
  else if l.length = 1 then cell (headCell l 0) else pre 0

def liftR (r : Cell Γ Λ × (Cell Γ Λ × Mode Λ)) : Letter Γ Λ × St Γ Λ :=
  (cell r.1, (cell r.2.1, r.2.2))

def consT : Letter Γ Λ → Option (St Γ Λ)
  | raw => some (first l, normal)
  | pre j => if j < l.length then some (pre j, normal) else none
  | cell c => (consC M c).map fun s => (cell s.1, s.2)

def rdT : St Γ Λ → Letter Γ Λ → Option (Letter Γ Λ × St Γ Λ)
  | (cell p, m), cell x => (rdC M (p, m) x).map liftR
  | (cell p, m), raw => (rdC M (p, m) dflt).map liftR
  | (cell p, normal), pre j => if j < l.length then some (cell p, (pre j, normal)) else none
  | (pre j, normal), raw =>
    if j < l.length then some (cell (untag l j), (nxt l j, normal)) else none
  | _, _ => none

def finT : St Γ Λ → Option (Letter Γ Λ)
  | (cell p, _) => some (cell p)
  | (pre j, normal) => if j < l.length then some (pre j) else none
  | _ => none

def lok : Letter Γ Λ → Prop
  | pre j => j < l.length
  | _ => True

noncomputable def mach : Mach (Letter Γ Λ) (St Γ Λ) where
  cL := cL
  cS := cS
  raw := raw
  lok := lok l
  cons := consT M l
  rd := rdT M l
  fin := finT l

/-! ### The instruction set -/

noncomputable def allCells : List (Cell Γ Λ) := (Finset.univ : Finset (Cell Γ Λ)).toList

noncomputable def allModes : List (Mode Λ) :=
  normal :: done :: ((Finset.univ : Finset (Λ × Bool)).toList.map fun x => mark x.1 x.2)

theorem mem_allCells (c : Cell Γ Λ) : c ∈ (allCells : List (Cell Γ Λ)) := by
  simp [allCells]

theorem mem_allModes (m : Mode Λ) : m ∈ (allModes : List (Mode Λ)) := by
  cases m <;> simp [allModes]

/-- The letter read for an optional cell (`none` is the raw letter, read as a blank cell). -/
def optL : Option (Cell Γ Λ) → Letter Γ Λ
  | none => raw
  | some c => cell c

def bothRd (s x w s' : ℕ) : List Instr := [rdI true s x w s', rdI false s x w s']

/-! The part of `∆` not depending on the input. -/

def fix1 : List Instr := [.d1, .d2 0, .d3 0, gamI true, gamI false]

noncomputable def fix2 : List Instr :=
  (none :: (allCells : List (Cell Γ Λ)).map some).flatMap
    (fun x => [leftI true (cL (optL x)), leftI false (cL (optL x))])

noncomputable def fix3 : List Instr :=
  (allCells : List (Cell Γ Λ)).flatMap (fun c => match consC M c with
    | some s => [consI true (cS (cell s.1, s.2)) (cL (cell c)),
        consI false (cS (cell s.1, s.2)) (cL (cell c))]
    | none => [])

noncomputable def fix4 : List Instr :=
  (allCells : List (Cell Γ Λ)).flatMap (fun p => (allModes : List (Mode Λ)).flatMap (fun m =>
    (none :: (allCells : List (Cell Γ Λ)).map some).flatMap (fun x =>
      match rdC M (p, m) (x.getD dflt) with
      | some r => bothRd (cS (cell p, m)) (cL (optL x)) (cL (cell r.1)) (cS (cell r.2.1, r.2.2))
      | none => [])))

noncomputable def fix5 : List Instr :=
  (allCells : List (Cell Γ Λ)).flatMap (fun p => (allModes : List (Mode Λ)).map (fun m =>
    .d8 (cS (cell p, m)) (cL (cell p))))

noncomputable def fixList : List Instr :=
  fix1 ++ fix2 (Γ := Γ) (Λ := Λ) ++ fix3 M ++ fix4 M ++ fix5 (Γ := Γ) (Λ := Λ)

/-! The part of `∆` depending on the input. -/

noncomputable def var1 : List Instr :=
  (List.range l.length).flatMap (fun j =>
    [leftI true (cL (pre j : Letter Γ Λ)), leftI false (cL (pre j : Letter Γ Λ)),
     consI true (cS ((pre j, normal) : St Γ Λ)) (cL (pre j : Letter Γ Λ)),
     consI false (cS ((pre j, normal) : St Γ Λ)) (cL (pre j : Letter Γ Λ)),
     rdI true (cS ((pre j, normal) : St Γ Λ)) (cL (raw : Letter Γ Λ))
       (cL (cell (untag l j) : Letter Γ Λ)) (cS ((nxt l j, normal) : St Γ Λ)),
     rdI false (cS ((pre j, normal) : St Γ Λ)) (cL (raw : Letter Γ Λ))
       (cL (cell (untag l j) : Letter Γ Λ)) (cS ((nxt l j, normal) : St Γ Λ)),
     .d8 (cS ((pre j, normal) : St Γ Λ)) (cL (pre j : Letter Γ Λ))])

noncomputable def var2 : List Instr :=
  [consI true (cS ((first l, normal) : St Γ Λ)) (cL (raw : Letter Γ Λ)),
   consI false (cS ((first l, normal) : St Γ Λ)) (cL (raw : Letter Γ Λ))]

noncomputable def var3 : List Instr :=
  (List.range l.length).flatMap (fun j => (allCells : List (Cell Γ Λ)).flatMap (fun c =>
    bothRd (cS ((cell c, normal) : St Γ Λ)) (cL (pre j : Letter Γ Λ)) (cL (cell c : Letter Γ Λ))
      (cS ((pre j, normal) : St Γ Λ))))

noncomputable def varList : List Instr :=
  var1 (Γ := Γ) (Λ := Λ) l ++ var2 (Γ := Γ) (Λ := Λ) l ++ var3 (Γ := Γ) (Λ := Λ) l

noncomputable def delta : Instance := (fixList M ++ varList (Γ := Γ) (Λ := Λ) l).toFinset

/-! ### Classification of the instructions of `∆` -/

/-- The forms of the instructions of `∆`. -/
def Form (i : Instr) : Prop :=
  i = .d1 ∨ i = .d2 0 ∨ i = .d3 0 ∨ (∃ g, i = gamI g) ∨
  (∃ (X : Letter Γ Λ) (p : Bool), i = leftI p (cL X)) ∨
  (∃ (X : Letter Γ Λ) (s : St Γ Λ) (g : Bool), consT M l X = some s ∧ i = consI g (cS s) (cL X)) ∨
  (∃ (S : St Γ Λ) (X w : Letter Γ Λ) (s' : St Γ Λ) (p : Bool), rdT M l S X = some (w, s') ∧
    i = rdI p (cS S) (cL X) (cL w) (cS s')) ∨
  (∃ (S : St Γ Λ) (w : Letter Γ Λ), finT l S = some w ∧ i = .d8 (cS S) (cL w))

theorem rdT_optL (p : Cell Γ Λ) (m : Mode Λ) (x : Option (Cell Γ Λ)) :
    rdT M l (cell p, m) (optL x) = (rdC M (p, m) (x.getD dflt)).map liftR := by
  cases x <;> rfl

theorem form_of_mem {i : Instr} (h : i ∈ delta M l) : Form M l i := by
  simp only [delta, fixList, varList, List.mem_toFinset, List.mem_append] at h
  rcases h with ((((h | h) | h) | h) | h) | ((h | h) | h)
  · simp only [fix1, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))
  · simp only [fix2, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨x, -, rfl | rfl⟩ := h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
  · simp only [fix3, List.mem_flatMap] at h
    obtain ⟨c, -, hc⟩ := h
    revert hc
    cases hcs : consC M c with
    | none => simp
    | some s =>
      have : consT M l (cell c) = some (cell s.1, s.2) := by simp [consT, hcs]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, this, rfl⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, this, rfl⟩)))))
  · simp only [fix4, List.mem_flatMap] at h
    obtain ⟨p, -, m, -, x, -, hx⟩ := h
    revert hx
    cases hr : rdC M (p, m) (x.getD dflt) with
    | none => simp
    | some r =>
      have : rdT M l (cell p, m) (optL x) = some (cell r.1, (cell r.2.1, r.2.2)) := by
        rw [rdT_optL, hr]; rfl
      simp only [bothRd, List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨_, _, _, _, _, this, rfl⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨_, _, _, _, _, this, rfl⟩))))))
  · simp only [fix5, List.mem_flatMap, List.mem_map] at h
    obtain ⟨p, -, m, -, rfl⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨(cell p, m), cell p, rfl, rfl⟩))))))
  · simp only [var1, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at h
    obtain ⟨j, hj, h⟩ := h
    have hc : consT M l (pre j) = some (pre j, normal) := by simp [consT, hj]
    have hr : rdT M l (pre j, normal) raw = some (cell (untag l j), (nxt l j, normal)) := by
      simp [rdT, hj]
    have hf : finT l ((pre j, normal) : St Γ Λ) = some (pre j) := by simp [finT, hj]
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, hc, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, hc, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨_, _, _, _, _, hr, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨_, _, _, _, _, hr, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, hf, rfl⟩))))))
  · have hc : consT M l raw = some (first l, normal) := rfl
    simp only [var2, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, hc, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, hc, rfl⟩)))))
  · simp only [var3, List.mem_flatMap, List.mem_range, bothRd, List.mem_cons, List.not_mem_nil,
      or_false] at h
    obtain ⟨j, hj, c, -, h⟩ := h
    have hr : rdT M l (cell c, normal) (pre j) = some (cell c, (pre j, normal)) := by
      simp [rdT, hj]
    rcases h with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨_, _, _, _, _, hr, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨_, _, _, _, _, hr, rfl⟩))))))

/-- Recovering an instruction of `∆` from its left hand side. -/
noncomputable def G : List RSym → Instr
  | [.eta11] => .d1
  | [.eta0] => .d2 0
  | [.eta1] => .d3 0
  | [.a1 x, .qL0 _] => .d4 0 0 x x
  | [.a0 x, .qL1 _] => .d4' 0 0 x x
  | [.gamma1, .qL0 _] => .d5 0 0
  | [.gamma0, .qL1 _] => .d5' 0 0
  | [.qG1 _, .a0 x] => match consT M l (decL x) with
    | some s => consI false (cS s) x
    | none => .d1
  | [.qG0 _, .a1 x] => match consT M l (decL x) with
    | some s => consI true (cS s) x
    | none => .d1
  | [.qR1 s, .a0 x] => match rdT M l (decS s) (decL x) with
    | some (w, s') => rdI true s x (cL w) (cS s')
    | none => .d1
  | [.qR0 s, .a1 x] => match rdT M l (decS s) (decL x) with
    | some (w, s') => rdI false s x (cL w) (cS s')
    | none => .d1
  | [.qR1 s, .omega0] => match finT (Λ := Λ) l (decS s) with
    | some w => .d8 s (cL w)
    | none => .d1
  | _ => .d1

theorem G_cons (X : Letter Γ Λ) (g : Bool) (s : ℕ) :
    G M l [qGs (!g) s, aS g (cL X)] =
      match consT M l X with
      | some s => consI g (cS s) (cL X)
      | none => .d1 := by
  cases g <;> simp only [G, qGs, aS, decL_cL, Bool.not_true, Bool.not_false] <;> rfl

theorem G_rd (S : St Γ Λ) (X : Letter Γ Λ) (p : Bool) :
    G M l [qRs p (cS S), aS (!p) (cL X)] =
      match rdT M l S X with
      | some (w, s') => rdI p (cS S) (cL X) (cL w) (cS s')
      | none => .d1 := by
  cases p <;> simp only [G, qRs, aS, decL_cL, decS_cS, Bool.not_true, Bool.not_false] <;> rfl

theorem G_fin (S : St Γ Λ) :
    G M l [qRs true (cS S), .omega0] =
      match finT l S with
      | some w => .d8 (cS S) (cL w)
      | none => .d1 := by
  simp only [G, qRs, decS_cS]

theorem G_form {i : Instr} (h : Form M l i) : G M l i.lhs = i := by
  rcases h with rfl | rfl | rfl | ⟨g, rfl⟩ | ⟨X, p, rfl⟩ | ⟨X, s, g, h, rfl⟩ |
    ⟨S, X, w, s', p, h, rfl⟩ | ⟨S, w, h, rfl⟩
  · rfl
  · rfl
  · rfl
  · cases g <;> rfl
  · cases p <;> rfl
  · rw [consI_lhs, G_cons, h]
  · rw [rdI_lhs, G_rd, h]
  · have : (Instr.d8 (cS S) (cL w)).lhs = [qRs true (cS S), .omega0] := rfl
    rw [this, G_fin, h]

theorem pf : IsPartialFunction (delta M l) := fun i hi j hj h => by
  rw [← G_form M l (form_of_mem M l hi), ← G_form M l (form_of_mem M l hj), h]

theorem mem_fix {i : Instr} (h : i ∈ fixList M) : i ∈ delta M l := by
  simp [delta, h]

theorem mem_var {i : Instr} (h : i ∈ varList (Γ := Γ) (Λ := Λ) l) : i ∈ delta M l := by
  simp [delta, h]

theorem good : Good (delta M l) (mach M l) where
  pf := pf M l
  h1 := mem_fix M l (by simp [fixList, fix1])
  h2 := mem_fix M l (by simp [fixList, fix1, mach, cL])
  h3 := mem_fix M l (by simp [fixList, fix1])
  h5 g := mem_fix M l (by cases g <;> simp [fixList, fix1])
  hL X hX p := by
    cases X with
    | raw =>
      apply mem_fix; simp only [fixList, fix2, List.mem_append, List.mem_flatMap]
      left; left; left; right
      exact ⟨none, by simp, by cases p <;> simp [mach, optL]⟩
    | pre j =>
      apply mem_var; simp only [varList, var1, List.mem_append, List.mem_flatMap, List.mem_range]
      left; left
      exact ⟨j, hX, by cases p <;> simp [mach]⟩
    | cell c =>
      apply mem_fix; simp only [fixList, fix2, List.mem_append, List.mem_flatMap]
      left; left; left; right
      exact ⟨some c, by simp [mem_allCells], by cases p <;> simp [mach, optL]⟩
  hC X s h g := by
    cases X with
    | raw =>
      simp only [mach, consT, Option.some.injEq] at h; subst h
      apply mem_var; simp only [varList, var2, List.mem_append]
      left; right; cases g <;> simp [mach, cL]
    | pre j =>
      simp only [mach, consT] at h
      split_ifs at h with hj
      cases h
      apply mem_var; simp only [varList, var1, List.mem_append, List.mem_flatMap, List.mem_range]
      left; left
      exact ⟨j, hj, by cases g <;> simp [mach]⟩
    | cell c =>
      simp only [mach, consT, Option.map_eq_some_iff] at h
      obtain ⟨s', hs', rfl⟩ := h
      apply mem_fix; simp only [fixList, fix3, List.mem_append, List.mem_flatMap]
      left; left; right
      exact ⟨c, mem_allCells c, by rw [hs']; cases g <;> simp [mach]⟩
  hR S X w s' h p := by
    obtain ⟨P, m⟩ := S
    simp only [mach] at h ⊢
    cases P with
    | raw => cases X <;> simp [rdT] at h
    | pre j =>
      cases m <;> cases X <;> simp only [rdT, reduceCtorEq] at h
      split_ifs at h with hj
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      apply mem_var; simp only [varList, var1, List.mem_append, List.mem_flatMap, List.mem_range]
      left; left
      exact ⟨j, hj, by cases p <;> simp⟩
    | cell c =>
      cases X with
      | raw =>
        simp only [rdT, Option.map_eq_some_iff] at h
        obtain ⟨r, hr, hr'⟩ := h
        simp only [liftR, Prod.mk.injEq] at hr'
        obtain ⟨rfl, rfl⟩ := hr'
        apply mem_fix; simp only [fixList, fix4, List.mem_append, List.mem_flatMap]
        left; right
        refine ⟨c, mem_allCells c, m, mem_allModes m, none, by simp, ?_⟩
        simp only [Option.getD_none, hr, bothRd]
        cases p <;> simp [optL]
      | cell x =>
        simp only [rdT, Option.map_eq_some_iff] at h
        obtain ⟨r, hr, hr'⟩ := h
        simp only [liftR, Prod.mk.injEq] at hr'
        obtain ⟨rfl, rfl⟩ := hr'
        apply mem_fix; simp only [fixList, fix4, List.mem_append, List.mem_flatMap]
        left; right
        refine ⟨c, mem_allCells c, m, mem_allModes m, some x, by simp [mem_allCells], ?_⟩
        simp only [Option.getD_some, hr, bothRd]
        cases p <;> simp [optL]
      | pre j =>
        cases m <;> simp only [rdT, reduceCtorEq] at h
        split_ifs at h with hj
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        apply mem_var; simp only [varList, var3, List.mem_append, List.mem_flatMap,
          List.mem_range]
        right
        exact ⟨j, hj, c, mem_allCells c, by cases p <;> simp [bothRd]⟩
  hF S w h := by
    obtain ⟨P, m⟩ := S
    simp only [mach] at h ⊢
    cases P with
    | raw => simp [finT] at h
    | pre j =>
      cases m <;> simp only [finT, reduceCtorEq] at h
      split_ifs at h with hj
      cases h
      apply mem_var; simp only [varList, var1, List.mem_append, List.mem_flatMap, List.mem_range]
      left; left
      exact ⟨j, hj, by simp⟩
    | cell c =>
      simp only [finT, Option.some.injEq] at h; subst h
      apply mem_fix; simp only [fixList, fix5, List.mem_append, List.mem_flatMap, List.mem_map]
      right
      exact ⟨c, mem_allCells c, m, mem_allModes m, rfl⟩
  nC X h g i hi hl := by
    have := G_form M l (form_of_mem M l hi)
    simp only [mach] at hl h
    rw [hl, G_cons, h] at this
    subst this
    simp [Instr.lhs] at hl
  nR S X h p i hi hl := by
    have := G_form M l (form_of_mem M l hi)
    simp only [mach] at hl h
    rw [hl, G_rd, h] at this
    subst this
    simp [Instr.lhs] at hl
  nF S h i hi hl := by
    have := G_form M l (form_of_mem M l hi)
    simp only [mach] at hl h
    rw [hl, G_fin, h] at this
    subst this
    simp [Instr.lhs] at hl

end RW.Sim
