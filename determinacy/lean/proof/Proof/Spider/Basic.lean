import Proof.CQ3.Problem

/-!
# Spiders: level 0 (conjunctive queries) and level 1 (swarms)

Ideal spiders, spider queries `f^I_J`, binary spider queries `f & f'`, `f / f'` (GM15,
Section V of the paper), the CQfDP.3 instance `inst s R` built from a list `R` of level-1 rules,
and the semantics of its queries.
-/

namespace Spider

open CQ3

/-! ## Level 1: ideal spiders, spider queries, swarm rules -/

def _root_.CQ3.Color.flip : Color → Color
  | .green => .red
  | .red => .green

@[simp] theorem _root_.CQ3.Color.flip_flip (c : Color) : c.flip.flip = c := by cases c <;> rfl
@[simp] theorem _root_.CQ3.Color.flip_ne (c : Color) : c.flip ≠ c := by cases c <;> simp [Color.flip]
@[simp] theorem _root_.CQ3.Color.ne_flip (c : Color) : c ≠ c.flip := by cases c <;> simp [Color.flip]

instance : Fintype Color where
  elems := {.green, .red}
  complete := fun c => by cases c <;> simp

/-- An ideal spider: colour of its body, and the index of its upper (resp. lower) calf of the
opposite colour, if any. -/
structure Sp where
  col : Color
  up : Option ℕ
  lo : Option ℕ
  deriving DecidableEq

/-- The full spider of colour `c`. -/
def full (c : Color) : Sp := ⟨c, none, none⟩

/-- A spider query `f^I_J`: the full spider without its upper calf `I` and its lower calf `J`. -/
structure Q1 where
  I : Option ℕ
  J : Option ℕ
  deriving DecidableEq

/-- `u ⊆ i` for subsets of size at most one. -/
def osub (u i : Option ℕ) : Prop := u = none ∨ u = i

instance (u i : Option ℕ) : Decidable (osub u i) := by unfold osub; infer_instance

/-- `i \ u` for subsets of size at most one (used when `u ⊆ i`). -/
def odiff (i u : Option ℕ) : Option ℕ :=
  match u with
  | none => i
  | some _ => none

/-- `f` can be applied to `S` (rule of spider algebra ♣). -/
def appl (f : Q1) (S : Sp) : Prop := osub S.up f.I ∧ osub S.lo f.J

instance (f : Q1) (S : Sp) : Decidable (appl f S) := by unfold appl; infer_instance

/-- `f(S)`, by the rule of spider algebra ♣. -/
def app (f : Q1) (S : Sp) : Sp := ⟨S.col.flip, odiff f.I S.up, odiff f.J S.lo⟩

/-- Colour of the lower calf `i` of the ideal spider `S`. -/
def calfL (S : Sp) (i : ℕ) : Color := if S.lo = some i then S.col.flip else S.col

/-- Colour of the upper calf `i` of the ideal spider `S`. -/
def calfU (S : Sp) (i : ℕ) : Color := if S.up = some i then S.col.flip else S.col

theorem calfL_app {f : Q1} {S : Sp} (h : appl f S) {j : ℕ} (hj : f.J = some j) :
    calfL (app f S) j = calfL S j := by
  obtain ⟨-, h2⟩ := h
  unfold calfL app odiff
  rcases h2 with h2 | h2 <;> rw [h2] <;> simp [hj]

theorem calfU_app {f : Q1} {S : Sp} (h : appl f S) {j : ℕ} (hj : f.I = some j) :
    calfU (app f S) j = calfU S j := by
  obtain ⟨h2, -⟩ := h
  unfold calfU app odiff
  rcases h2 with h2 | h2 <;> rw [h2] <;> simp [hj]

theorem calfL_app_ne (f : Q1) (S : Sp) {i : ℕ} (hi : f.J ≠ some i) :
    calfL (app f S) i = S.col.flip := by
  unfold calfL app odiff
  cases h : S.lo <;> simp_all

theorem calfU_app_ne (f : Q1) (S : Sp) {i : ℕ} (hi : f.I ≠ some i) :
    calfU (app f S) i = S.col.flip := by
  unfold calfU app odiff
  cases h : S.up <;> simp_all

theorem calfL_of_appl {f : Q1} {S : Sp} (h : appl f S) {i : ℕ} (hi : f.J ≠ some i) :
    calfL S i = S.col := by
  obtain ⟨-, h2⟩ := h
  unfold calfL
  rcases h2 with h2 | h2 <;> simp [h2, hi]

theorem calfU_of_appl {f : Q1} {S : Sp} (h : appl f S) {i : ℕ} (hi : f.I ≠ some i) :
    calfU S i = S.col := by
  obtain ⟨h2, -⟩ := h
  unfold calfU
  rcases h2 with h2 | h2 <;> simp [h2, hi]

/-- A level-1 (swarm) rule `f1 &· f2` (`amp = true`) or `f1 /· f2` (`amp = false`). -/
structure Rule where
  amp : Bool
  f1 : Q1
  f2 : Q1
  deriving DecidableEq

/-- A swarm `E` satisfies a rule (both colour directions). -/
def Rule.Sat {V : Type} (E : Sp → V → V → Prop) (ρ : Rule) : Prop :=
  match ρ.amp with
  | true => ∀ S1 S2 x x' y, E S1 x y → E S2 x' y → S1.col = S2.col → appl ρ.f1 S1 →
      appl ρ.f2 S2 → ∃ y', E (app ρ.f1 S1) x y' ∧ E (app ρ.f2 S2) x' y'
  | false => ∀ S1 S2 x y y', E S1 x y → E S2 x y' → S1.col = S2.col → appl ρ.f1 S1 →
      appl ρ.f2 S2 → ∃ x', E (app ρ.f1 S1) x' y ∧ E (app ρ.f2 S2) x' y'

/-- Indices of an optional index are `< s`. -/
def obnd (s : ℕ) : Option ℕ → Prop
  | none => True
  | some i => i < s

def Q1.Bnd (s : ℕ) (f : Q1) : Prop := obnd s f.I ∧ obnd s f.J
def Rule.Bnd (s : ℕ) (ρ : Rule) : Prop := ρ.f1.Bnd s ∧ ρ.f2.Bnd s

/-! ## Level 0: the signature and the queries -/

/-- Relation indices. -/
def rH : ℕ := 0
def rTL (i : ℕ) : ℕ := 1 + 4 * i
def rTU (i : ℕ) : ℕ := 2 + 4 * i
def rCL (i : ℕ) : ℕ := 3 + 4 * i
def rCU (i : ℕ) : ℕ := 4 + 4 * i
/-- Constant indices. -/
def cL (i : ℕ) : ℕ := 2 * i
def cU (i : ℕ) : ℕ := 2 * i + 1

/-- The signature for `s`-legged spiders. -/
def sig (s : ℕ) : Signature := ⟨3 :: List.replicate (4 * s) 2, 2 * s⟩

/-- Variable names of one copy of a spider. -/
structure Names where
  head : ℕ
  tail : ℕ
  ant : ℕ
  kl : ℕ → ℕ
  ku : ℕ → ℕ

/-- The atoms of a spider with names `nm`, without the upper calf `oU` and the lower calf `oL`. -/
def legAtoms (nm : Names) (oU oL : Option ℕ) (i : ℕ) : List Atom :=
  [⟨rTL i, [.var nm.head, .var (nm.kl i)]⟩, ⟨rTU i, [.var nm.head, .var (nm.ku i)]⟩] ++
    ((if oL = some i then [] else [⟨rCL i, [.var (nm.kl i), .const (cL i)]⟩]) ++
    (if oU = some i then [] else [⟨rCU i, [.var (nm.ku i), .const (cU i)]⟩]))

def spBody (s : ℕ) (nm : Names) (oU oL : Option ℕ) : List Atom :=
  ⟨rH, [.var nm.head, .var nm.tail, .var nm.ant]⟩ :: (List.range s).flatMap (legAtoms nm oU oL)

/-- Names of copy `c` (`n = 2 * role + c`). -/
def nmC (c : ℕ) : Names := ⟨c, 2 + c, 4 + c, fun i => 6 + 4 * i + c, fun i => 8 + 4 * i + c⟩

/-- Names of the second copy in `f & f'` (antenna shared) / `f / f'` (tail shared). -/
def nm1 (amp : Bool) : Names :=
  match amp with
  | true => { nmC 1 with ant := 4 }
  | false => { nmC 1 with tail := 2 }

def kneeFree (nm : Names) (f : Q1) : List ℕ :=
  (match f.J with | none => [] | some j => [nm.kl j]) ++
    (match f.I with | none => [] | some i => [nm.ku i])

/-- The binary query of a level-1 rule. -/
def query (s : ℕ) (ρ : Rule) : CQ where
  free := (match ρ.amp with | true => [2, 3] | false => [4, 5]) ++
    kneeFree (nmC 0) ρ.f1 ++ kneeFree (nm1 ρ.amp) ρ.f2
  body := spBody s (nmC 0) ρ.f1.I ρ.f1.J ++ spBody s (nm1 ρ.amp) ρ.f2.I ρ.f2.J

/-- The query `Q0 = ∃* dalt(full spider)`. -/
def query0 (s : ℕ) : CQ where
  free := []
  body := spBody s (nmC 0) none none

/-- The CQfDP.3 instance of a list of level-1 rules. -/
def inst (s : ℕ) (R : List Rule) : Instance where
  sig := sig s
  views := R.map (query s)
  query := query0 s

end Spider
