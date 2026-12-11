import Spec
import Proof.Reg

/-!
# Token templates

A template describes a word over `Spec.Tok` whose regular-expression parts may contain
loops (`fold`) over the elements of an ordered structure; a loop at depth `d` binds the
coordinate `d` of a tuple of `D` coordinates. The elements of the word are pairs of a
*slot* (a path in the template) and a tuple of coordinates; this is the universe of the
first-order interpretation built from the template.
-/

namespace Tmpl

open FirstOrder Language Structure Spec

variable {L : FirstOrder.Language.{0, 0}} {D : ℕ}

/-- Templates at depth `d` (the number of coordinates bound by the enclosing loops). -/
inductive TT (L : FirstOrder.Language.{0, 0}) (D : ℕ) : ℕ → Type
  | raw {d : ℕ} (t : Tok) : TT L D d
  | seq {d : ℕ} (a b : TT L D d) : TT L D d
  | zero {d : ℕ} : TT L D d
  | eps {d : ℕ} : TT L D d
  | char {d : ℕ} (hd : d ≤ D) (a b : ℕ) (φ : (L.sum Language.order).Formula (Fin d)) : TT L D d
  | plus {d : ℕ} (r s : TT L D d) : TT L D d
  | comp {d : ℕ} (r s : TT L D d) : TT L D d
  | star {d : ℕ} (r : TT L D d) : TT L D d
  | fold {d : ℕ} (isPlus : Bool) (hd : d < D) (φ : (L.sum Language.order).Formula (Fin (d + 1)))
      (body : TT L D (d + 1)) (last : TT L D d) : TT L D d

abbrev Elem (D : ℕ) (A : Type) := List ℕ × (Fin D → A)

def pre {A : Type} (c : ℕ) (e : Elem D A) : Elem D A := (c :: e.1, e.2)
def pre2 {A : Type} (e : Elem D A) : Elem D A := (0 :: 1 :: e.1, e.2)

def opTok (isPlus : Bool) : Tok := if isPlus then .plus else .comp
def opRE (isPlus : Bool) : Reg.RE → Reg.RE → Reg.RE := if isPlus then .plus else .comp

/-- Number of digits of the letter of a `char` template. -/
def nd (a : ℕ) : ℕ := (binDigits a).length

section Sem

variable {A : Type} [L.Structure A] [LinearOrder A]

def castW {d : ℕ} (h : d ≤ D) (w : Fin D → A) : Fin d → A := w ∘ Fin.castLE h

def upd {d : ℕ} (hd : d < D) (w : Fin D → A) (p : A) : Fin D → A := Function.update w ⟨d, hd⟩ p

open Classical in
/-- The loop range of a `fold`. -/
noncomputable def range (els : List A) {d : ℕ} (hd : d < D) (φ : (L.sum Language.order).Formula (Fin (d + 1)))
    (w : Fin D → A) : List A :=
  els.filter fun p => decide (φ.Realize (castW (Nat.succ_le_of_lt hd) (upd hd w p)))

open Classical in
noncomputable def letter {d : ℕ} (hd : d ≤ D) (a b : ℕ) (φ : (L.sum Language.order).Formula (Fin d))
    (w : Fin D → A) : ℕ :=
  if φ.Realize (castW hd w) then a else b

/-- The regular expression of a template. -/
noncomputable def reg (els : List A) : ∀ {d : ℕ}, TT L D d → (Fin D → A) → Reg.RE
  | _, .raw _, _ => .zero
  | _, .seq _ _, _ => .zero
  | _, .zero, _ => .zero
  | _, .eps, _ => .epsilon
  | _, .char hd a b φ, w => .char (letter hd a b φ w)
  | _, .plus r s, w => .plus (reg els r w) (reg els s w)
  | _, .comp r s, w => .comp (reg els r w) (reg els s w)
  | _, .star r, w => .star (reg els r w)
  | _, .fold isPlus hd φ body last, w =>
      Reg.pfold (opRE isPlus) (range els hd φ w) (fun p => reg els body (upd hd w p)) (reg els last w)

/-- The word of a template. -/
noncomputable def toks (els : List A) : ∀ {d : ℕ}, TT L D d → (Fin D → A) → List Tok
  | _, .raw t, _ => [t]
  | _, .seq a b, w => toks els a w ++ toks els b w
  | _, .zero, _ => [.zero]
  | _, .eps, _ => [.eps]
  | _, .char hd a b φ, w => .char :: numToks .charLetter (letter hd a b φ w)
  | _, .plus r s, w => .plus :: (toks els r w ++ toks els s w)
  | _, .comp r s, w => .comp :: (toks els r w ++ toks els s w)
  | _, .star r, w => .star :: toks els r w
  | _, .fold isPlus hd φ body last, w =>
      (range els hd φ w).flatMap (fun p => opTok isPlus :: toks els body (upd hd w p)) ++ toks els last w

/-- The elements of the word of a template. -/
noncomputable def elems (els : List A) : ∀ {d : ℕ}, TT L D d → (Fin D → A) → List (Elem D A)
  | _, .raw _, w => [([], w)]
  | _, .seq a b, w => (elems els a w).map (pre 0) ++ (elems els b w).map (pre 1)
  | _, .zero, w => [([], w)]
  | _, .eps, w => [([], w)]
  | _, .char _ a _ _, w => ([0], w) :: (List.range (nd a)).map (fun i => ([i + 1], w))
  | _, .plus r s, w => ([0], w) :: ((elems els r w).map (pre 1) ++ (elems els s w).map (pre 2))
  | _, .comp r s, w => ([0], w) :: ((elems els r w).map (pre 1) ++ (elems els s w).map (pre 2))
  | _, .star r, w => ([0], w) :: (elems els r w).map (pre 1)
  | _, .fold _ hd φ body last, w =>
      (range els hd φ w).flatMap (fun p => ([0, 0], upd hd w p) ::
        (elems els body (upd hd w p)).map pre2) ++ (elems els last w).map (pre 1)

open Classical in
/-- The token at a slot, for the coordinates `w` of the element. -/
noncomputable def tokAt : ∀ {d : ℕ}, TT L D d → List ℕ → (Fin D → A) → Tok
  | _, .raw t, _, _ => t
  | _, .seq a _, 0 :: π, w => tokAt a π w
  | _, .seq _ b, _ :: π, w => tokAt b π w
  | _, .zero, _, _ => .zero
  | _, .eps, _, _ => .eps
  | _, .char _ _ _ _, [0], _ => .char
  | _, .char hd a b φ, (i + 1) :: _, w =>
      .digit .charLetter ((binDigits (letter hd a b φ w)).getD i false)
  | _, .plus _ _, [0], _ => .plus
  | _, .plus r _, 1 :: π, w => tokAt r π w
  | _, .plus _ s, _ :: π, w => tokAt s π w
  | _, .comp _ _, [0], _ => .comp
  | _, .comp r _, 1 :: π, w => tokAt r π w
  | _, .comp _ s, _ :: π, w => tokAt s π w
  | _, .star _, [0], _ => .star
  | _, .star r, _ :: π, w => tokAt r π w
  | _, .fold isPlus _ _ _ _, [0, 0], _ => opTok isPlus
  | _, .fold _ _ _ body _, 0 :: _ :: π, w => tokAt body π w
  | _, .fold _ _ _ _ last, _ :: π, w => tokAt last π w
  | _, _, _, _ => .zero

end Sem

/-! ## Static data of slots -/

/-- The slots of a template. -/
def slots : ∀ {d : ℕ}, TT L D d → List (List ℕ)
  | _, .raw _ => [([] : List ℕ)]
  | _, .seq a b => (slots a).map (List.cons 0) ++ (slots b).map (List.cons 1)
  | _, .zero => [([] : List ℕ)]
  | _, .eps => [([] : List ℕ)]
  | _, .char _ a _ _ => [0] :: (List.range (nd a)).map (fun i => [i + 1])
  | _, .plus r s => [0] :: ((slots r).map (List.cons 1) ++ (slots s).map (List.cons 2))
  | _, .comp r s => [0] :: ((slots r).map (List.cons 1) ++ (slots s).map (List.cons 2))
  | _, .star r => [0] :: (slots r).map (List.cons 1)
  | _, .fold _ _ _ body last =>
      [0, 0] :: ((slots body).map (fun π => 0 :: 1 :: π) ++ (slots last).map (List.cons 1))

/-- The order key of a slot: constants and coordinates. -/
def key : ∀ {d : ℕ}, TT L D d → List ℕ → List (ℕ ⊕ Fin D)
  | _, .seq a _, 0 :: π => .inl 0 :: key a π
  | _, .seq _ b, _ :: π => .inl 1 :: key b π
  | _, .char _ _ _ _, [i] => [.inl i]
  | _, .plus _ _, [0] => [.inl 0]
  | _, .plus r _, 1 :: π => .inl 1 :: key r π
  | _, .plus _ s, _ :: π => .inl 2 :: key s π
  | _, .comp _ _, [0] => [.inl 0]
  | _, .comp r _, 1 :: π => .inl 1 :: key r π
  | _, .comp _ s, _ :: π => .inl 2 :: key s π
  | _, .star _, [0] => [.inl 0]
  | _, .star r, _ :: π => .inl 1 :: key r π
  | _, .fold _ hd _ _ _, [0, 0] => [.inl 0, .inr ⟨_, hd⟩, .inl 0]
  | _, .fold _ hd _ body _, 0 :: _ :: π => .inl 0 :: .inr ⟨_, hd⟩ :: .inl 1 :: key body π
  | _, .fold _ _ _ _ last, _ :: π => .inl 1 :: key last π
  | _, _, _ => []

/-- The depth of a slot. -/
def depth : ∀ {d : ℕ}, TT L D d → List ℕ → ℕ
  | _, .seq a _, 0 :: π => depth a π
  | _, .seq _ b, _ :: π => depth b π
  | d, .plus _ _, [0] => d
  | _, .plus r _, 1 :: π => depth r π
  | _, .plus _ s, _ :: π => depth s π
  | d, .comp _ _, [0] => d
  | _, .comp r _, 1 :: π => depth r π
  | _, .comp _ s, _ :: π => depth s π
  | d, .star _, [0] => d
  | _, .star r, _ :: π => depth r π
  | d, .fold _ _ _ _ _, [0, 0] => d + 1
  | _, .fold _ _ _ body _, 0 :: _ :: π => depth body π
  | _, .fold _ _ _ _ last, _ :: π => depth last π
  | d, _, _ => d

/-- The last slot of a template. -/
def lastPath : ∀ {d : ℕ}, TT L D d → List ℕ
  | _, .seq _ b => 1 :: lastPath b
  | _, .char _ a _ _ => [nd a]
  | _, .plus _ s => 2 :: lastPath s
  | _, .comp _ s => 2 :: lastPath s
  | _, .star r => 1 :: lastPath r
  | _, .fold _ _ _ _ last => 1 :: lastPath last
  | _, _ => []

/-- Whether a slot starts a regular expression. -/
def isStart : ∀ {d : ℕ}, TT L D d → List ℕ → Bool
  | _, .raw _, _ => false
  | _, .seq a _, 0 :: π => isStart a π
  | _, .seq _ b, _ :: π => isStart b π
  | _, .zero, _ => true
  | _, .eps, _ => true
  | _, .char _ _ _ _, [0] => true
  | _, .char _ _ _ _, _ => false
  | _, .plus _ _, [0] => true
  | _, .plus r _, 1 :: π => isStart r π
  | _, .plus _ s, _ :: π => isStart s π
  | _, .comp _ _, [0] => true
  | _, .comp r _, 1 :: π => isStart r π
  | _, .comp _ s, _ :: π => isStart s π
  | _, .star _, [0] => true
  | _, .star r, _ :: π => isStart r π
  | _, .fold _ _ _ _ _, [0, 0] => true
  | _, .fold _ _ _ body _, 0 :: _ :: π => isStart body π
  | _, .fold _ _ _ _ last, _ :: π => isStart last π
  | _, _, _ => false

/-- The slot where the regular expression starting at a slot ends. -/
def endPath : ∀ {d : ℕ}, TT L D d → List ℕ → List ℕ
  | _, .seq a _, 0 :: π => 0 :: endPath a π
  | _, .seq _ b, _ :: π => 1 :: endPath b π
  | _, .char _ a _ _, _ => [nd a]
  | _, .plus _ s, [0] => 2 :: lastPath s
  | _, .plus r _, 1 :: π => 1 :: endPath r π
  | _, .plus _ s, _ :: π => 2 :: endPath s π
  | _, .comp _ s, [0] => 2 :: lastPath s
  | _, .comp r _, 1 :: π => 1 :: endPath r π
  | _, .comp _ s, _ :: π => 2 :: endPath s π
  | _, .star r, [0] => 1 :: lastPath r
  | _, .star r, _ :: π => 1 :: endPath r π
  | _, .fold _ _ _ _ last, [0, 0] => 1 :: lastPath last
  | _, .fold _ _ _ body _, 0 :: _ :: π => 0 :: 1 :: endPath body π
  | _, .fold _ _ _ _ last, _ :: π => 1 :: endPath last π
  | _, _, _ => []

/-- Templates without `raw`/`seq` (regular-expression templates), whose `char`s have letters
of equal binary length. -/
def IsRegT : ∀ {d : ℕ}, TT L D d → Prop
  | _, .raw _ => False
  | _, .seq _ _ => False
  | _, .zero => True
  | _, .eps => True
  | _, .char _ a b _ => nd a = nd b
  | _, .plus r s => IsRegT r ∧ IsRegT s
  | _, .comp r s => IsRegT r ∧ IsRegT s
  | _, .star r => IsRegT r
  | _, .fold _ _ _ body last => IsRegT body ∧ IsRegT last

end Tmpl
