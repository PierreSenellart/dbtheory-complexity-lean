import Problem
import Coding
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits

/-!
# Statement of Proposition 12

Encoding of the instances of `Problem` (a pattern transformation `body ⇝ head` with interval
variables and two trees) as bit strings, its polynomial relation with `Problem.size`, and the
statement `MainStatement`: the yes-instances form an NP-complete problem under this encoding.

A tree is serialised as the list, in preorder, of the tokens `(label, number of children)` of its
nodes; this list is encoded with the library's list, pair and binary-natural encodings
(`Turing.MultiTapeTM.encList`, `encPair`, `encNat`). The four trees of an instance are combined
with `encPair`. See `Spec.NOTES.md`.

The encoder computes the preorder serialisation with a recursion on a budget (`Coding.Budget`)
over a stack of trees (`serB`); `encFun_eq` shows that it equals the encoding described above. The
decoder `dec` splits the word into its frames, reads the list of encoded tokens from the right
with a stack of trees, and decodes the labels, each pass being a recursion on a budget; `dec_enc`
shows that it inverts `enc`.
-/

namespace Spec

open Problem Turing.MultiTapeTM

/-! ## Preorder serialisation of trees -/

mutual
/-- Preorder list of the tokens `(label, number of children)` of the nodes of a tree. -/
def ser {α : Type} : OTree α → List (α × ℕ)
  | .node a cs => (a, cs.length) :: serF cs

/-- Concatenation of the serialisations of a list of trees. -/
def serF {α : Type} : List (OTree α) → List (α × ℕ)
  | [] => []
  | c :: cs => ser c ++ serF cs
end

mutual
/-- A serialised tree followed by any tokens determines the tree and the remaining tokens. -/
theorem ser_append_inj {α : Type} :
    ∀ (t t' : OTree α) (r r' : List (α × ℕ)), ser t ++ r = ser t' ++ r' → t = t' ∧ r = r'
  | .node a cs, .node a' cs', r, r', h => by
    simp only [ser, List.cons_append, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, hl⟩, h⟩ := h
    obtain ⟨rfl, rfl⟩ := serF_append_inj cs cs' r r' hl h
    exact ⟨rfl, rfl⟩

/-- Serialised lists of trees of the same length, followed by any tokens, determine the lists
and the remaining tokens. -/
theorem serF_append_inj {α : Type} :
    ∀ (cs cs' : List (OTree α)) (r r' : List (α × ℕ)),
      cs.length = cs'.length → serF cs ++ r = serF cs' ++ r' → cs = cs' ∧ r = r'
  | [], [], r, r', _, h => ⟨rfl, by simpa [serF] using h⟩
  | c :: cs, c' :: cs', r, r', hl, h => by
    simp only [serF, List.append_assoc] at h
    obtain ⟨rfl, h2⟩ := ser_append_inj c c' _ _ h
    obtain ⟨rfl, rfl⟩ := serF_append_inj cs cs' r r' (by simpa using hl) h2
    exact ⟨rfl, rfl⟩
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
end

theorem ser_injective {α : Type} : Function.Injective (ser (α := α)) := fun t t' h =>
  (ser_append_inj t t' [] [] (by simpa using h)).1

/-! ## Encodings -/

/-- Encoding of a tree whose labels are encoded by `e`: the preorder list of its tokens
`(label, number of children)`, each token encoded by `encPair e encNat`, the list by `encList`. -/
def encTree {α : Type} (e : α ↪ List Bool) : OTree α ↪ List Bool :=
  ⟨fun t => encList (encPair e encNat) (ser t),
    fun _ _ h => ser_injective ((encList (encPair e encNat)).injective h)⟩

theorem encTree_apply {α : Type} (e : α ↪ List Bool) (t : OTree α) :
    encTree e t = encList (encPair e encNat) (ser t) := rfl

/-- Bits of a pattern label: two tag bits for the kind (`00` label, `01` node variable,
`10` tree variable, `11` interval variable), then the binary digits of the number,
least significant first. -/
def plabelBits : PLabel → List Bool
  | .sym n => false :: false :: encNat n
  | .nodeVar n => false :: true :: encNat n
  | .treeVar n => true :: false :: encNat n
  | .intVar n => true :: true :: encNat n

/-- Encoding of pattern labels by `plabelBits`. -/
def encPLabel : PLabel ↪ List Bool :=
  ⟨plabelBits, by
    rintro (n | n | n | n) (m | m | m | m) h <;>
      simp only [plabelBits, List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false,
        false_and, and_false, true_and] at h <;>
      rw [encNat.injective h]⟩

/-- The four components of an instance. -/
def toTuple (i : Instance) : Pattern × Pattern × OTree ℕ × OTree ℕ :=
  (i.body, i.head, i.source, i.target)

theorem toTuple_injective : Function.Injective toTuple := by
  rintro ⟨b, h, s, t⟩ ⟨b', h', s', t'⟩ e
  simp only [toTuple, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  rfl

/-! ## Serialisation on a budget

`Spec.ser` is the specification of the serialisation. The encoder computes it with
`serB`, a recursion on a budget over a stack of trees still to be written. -/

open Coding

/-- One step of the serialisation of a stack of trees: the token of the first tree, then the
serialisation of the stack where that tree is replaced by its children. -/
def serStep {α : Type} (rec : List (OTree α) → Budget (List (α × ℕ))) :
    List (OTree α) → Budget (List (α × ℕ))
  | [] => pure []
  | .node a cs :: rest => do
      let r ← rec (cs ++ rest)
      pure ((a, cs.length) :: r)

/-- The serialisation of a tree, computed on the budget `n` (the empty list if the budget does
not suffice; it suffices when `n` is larger than the number of nodes, see `serB_eq`). -/
def serB {α : Type} (n : ℕ) (t : OTree α) : List (α × ℕ) :=
  ((Budget.fix serStep [t]).run n).getD []

/-- The bits of a tree, computed with the budget `n`: as `encTree e t` when `n` is larger than
the number of nodes. -/
def treeBits {α : Type} (e : α ↪ List Bool) (n : ℕ) (t : OTree α) : List Bool :=
  encList (encPair e encNat) (serB n t)

theorem encSize_node {α : Type} (w : α → ℕ) (a : α) (cs : List (OTree α)) :
    OTree.encSize w (.node a cs) = 1 + w a + (cs.map (OTree.encSize w)).sum := by
  rw [OTree.encSize]
  congr 2
  exact List.attach_map_val (f := OTree.encSize w)

theorem serF_append {α : Type} (l₁ l₂ : List (OTree α)) :
    serF (l₁ ++ l₂) = serF l₁ ++ serF l₂ := by
  induction l₁ with
  | nil => rfl
  | cons c l ih => simp [serF, ih]

theorem serF_cons_node {α : Type} (a : α) (cs rest : List (OTree α)) :
    serF (.node a cs :: rest) = (a, cs.length) :: serF (cs ++ rest) := by
  simp [serF, ser, serF_append]

theorem serF_singleton {α : Type} (t : OTree α) : serF [t] = ser t := by
  simp [serF]

/-- The serialisation on a budget computes `serF` of the stack, with one unit of budget per node
and one more. -/
theorem fixAux_serStep {α : Type} :
    ∀ (d : ℕ) (l : List (OTree α)) (m : ℕ), (serF l).length + 1 ≤ d → (serF l).length + 1 ≤ m →
      (Budget.fixAux serStep d l).raw m = some (serF l, m - ((serF l).length + 1))
  | 0, _, _, hd, _ => by omega
  | d + 1, [], m, _, hm => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp [serStep, serF]
  | d + 1, .node a cs :: rest, m, hd, hm => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [serF_cons_node] at hd hm ⊢
    simp only [List.length_cons] at hd hm
    rw [Budget.raw_fixAux_succ]
    simp only [serStep, Budget.raw_bind]
    rw [fixAux_serStep d (cs ++ rest) m (by omega) (by omega)]
    simp only [Budget.raw_pure, List.length_cons]
    congr 2
    omega

theorem serB_eq {α : Type} (n : ℕ) (t : OTree α) (h : (ser t).length + 1 ≤ n) :
    serB n t = ser t := by
  have := fixAux_serStep n [t] n (by rwa [serF_singleton]) (by rwa [serF_singleton])
  simp [serB, Budget.run, Budget.raw_fix, this, serF_singleton]

section Count

variable {α : Type} (w : α → ℕ)

mutual
theorem length_ser_le_encSize : ∀ t : OTree α, (ser t).length ≤ OTree.encSize w t
  | .node a cs => by
    have := length_serF_le_encSize cs
    rw [ser, encSize_node, List.length_cons]
    omega

theorem length_serF_le_encSize :
    ∀ cs : List (OTree α), (serF cs).length ≤ (cs.map (OTree.encSize w)).sum
  | [] => by simp [serF]
  | c :: cs => by
    have := length_ser_le_encSize c
    have := length_serF_le_encSize cs
    rw [serF, List.length_append, List.map_cons, List.sum_cons]
    omega
end

end Count

theorem treeBits_eq {α : Type} (e : α ↪ List Bool) (n : ℕ) (t : OTree α)
    (h : (ser t).length + 1 ≤ n) : treeBits e n t = encTree e t := by
  rw [treeBits, serB_eq n t h, encTree_apply]

/-- The budget of the serialisations of the trees of an instance `i`, for the size function `sz`:
`sz i + 1`. It is used with `sz = Problem.size`. -/
def budget (sz : Problem.Instance → ℕ) (i : Problem.Instance) : ℕ := sz i + 1

/-- The function of the encoding: the bits of the body, the head, the source tree and the target
tree, combined with `encPair` (each of the first three components is framed). The budget of the
serialisations is `Problem.size i + 1`, which exceeds the number of nodes of every tree. -/
def encFun (i : Problem.Instance) : List Bool :=
  encPair encBits (encPair encBits (encPair encBits encBits))
    (treeBits encPLabel (budget Problem.size i) i.body,
      (treeBits encPLabel (budget Problem.size i) i.head,
        (treeBits encNat (budget Problem.size i) i.source,
          treeBits encNat (budget Problem.size i) i.target)))

theorem encFun_eq (i : Problem.Instance) :
    encFun i = encPair (encTree encPLabel)
      (encPair (encTree encPLabel) (encPair (encTree encNat) (encTree encNat))) (toTuple i) := by
  have hb := length_ser_le_encSize PLabel.encSize i.body
  have hh := length_ser_le_encSize PLabel.encSize i.head
  have hs := length_ser_le_encSize Nat.size i.source
  have ht := length_ser_le_encSize Nat.size i.target
  have hz : Problem.size i = i.body.encSize PLabel.encSize + i.head.encSize PLabel.encSize +
      i.source.encSize Nat.size + i.target.encSize Nat.size := rfl
  simp only [encFun, budget, encPair_apply, encBits_apply, toTuple]
  rw [treeBits_eq _ _ _ (by omega), treeBits_eq _ _ _ (by omega), treeBits_eq _ _ _ (by omega),
    treeBits_eq _ _ _ (by omega)]

/-- Encoding of an instance: the encodings `encTree` of the body, the head, the source tree and
the target tree, combined with `encPair` (each of the first three components is framed). -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨encFun, fun _ _ h => toTuple_injective
      ((encPair (encTree encPLabel)
        (encPair (encTree encPLabel) (encPair (encTree encNat) (encTree encNat)))).injective
        (by simpa only [encFun_eq] using h))⟩

/-! ## Decoder -/

/-- The word framed at the start of a word (see `Turing.MultiTapeTM.frame`) and what follows the
frame, or `none` if the word does not start with a frame. -/
def splitFrame : List Bool → Option (List Bool × List Bool)
  | true :: b :: v =>
    match splitFrame v with
    | some (w, r) => some (b :: w, r)
    | none => none
  | false :: v => some ([], v)
  | _ => none

/-- The number whose binary digits, least significant first, are the given bits
(inverse of `encNat`). -/
def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * bitsVal l

/-- Decoding of a pattern label (inverse of `encPLabel`). -/
def decPLabel : List Bool → Option PLabel
  | false :: false :: l => some (.sym (bitsVal l))
  | false :: true :: l => some (.nodeVar (bitsVal l))
  | true :: false :: l => some (.treeVar (bitsVal l))
  | true :: true :: l => some (.intVar (bitsVal l))
  | _ => none

/-- Decoding of a tree label (inverse of `encNat`). -/
def decNatLabel (l : List Bool) : Option ℕ := some (bitsVal l)

/-- One step of the splitting of a word into the list of the words framed in it. -/
def framesStep (rec : List Bool → Budget (List (List Bool))) :
    List Bool → Budget (List (List Bool))
  | [] => pure []
  | false :: v => do
      let fs ← rec v
      pure ([] :: fs)
  | true :: b :: v =>
    match splitFrame v with
    | some (f, r) => do
        let fs ← rec r
        pure ((b :: f) :: fs)
    | none => Budget.fail
  | [true] => Budget.fail

/-- The number of children written in an encoded token `(label, number of children)` (encoded by
`encPair e encNat`): the number whose binary digits follow the frame of the label. -/
def decArity (f : List Bool) : Option ℕ :=
  match splitFrame f with
  | some (_, r) => some (bitsVal r)
  | none => none

/-- The label of an encoded token `(label, number of children)`, for a decoder `d` of the labels:
the frame of the label, decoded by `d`. -/
def decLabel {α : Type} (d : List Bool → Option α) (f : List Bool) : Option α :=
  match splitFrame f with
  | some (x, _) => d x
  | none => none

/-- One step of the reading of a preorder list of encoded tokens from the right, with a stack of
the trees read so far. The state is `(toks, kids, st)`: `toks` are the encoded tokens still to be
read (the last token of the preorder list first), `st` is the stack, and `kids` are the trees
already taken from the stack for the token at the head of `toks`. When `kids` has as many trees
as the token has children, the tree with the token as root label and `kids` as children is pushed
on the stack; otherwise one more tree is taken from the stack. The labels of the trees built are
the encoded tokens; they are decoded by `labelStep`. -/
def parseStep
    (rec : List (List Bool) × List (OTree (List Bool)) × List (OTree (List Bool)) →
      Budget (List (OTree (List Bool)))) :
    List (List Bool) × List (OTree (List Bool)) × List (OTree (List Bool)) →
      Budget (List (OTree (List Bool)))
  | ([], _, st) => pure st
  | (f :: toks, kids, st) =>
    match decArity f with
    | none => Budget.fail
    | some m =>
      if kids.length = m then rec (toks, [], .node f kids :: st)
      else
        match st with
        | [] => Budget.fail
        | t :: st' => rec (f :: toks, kids ++ [t], st')

/-- One step of the decoding of the labels of a list of trees labelled by encoded tokens, for a
decoder `d` of the labels. -/
def labelStep {α : Type} (d : List Bool → Option α)
    (rec : List (OTree (List Bool)) → Budget (List (OTree α))) :
    List (OTree (List Bool)) → Budget (List (OTree α))
  | [] => pure []
  | .node f cs :: rest => do
      let a ← Budget.ofOption (decLabel d f)
      let cs' ← rec cs
      let rest' ← rec rest
      pure (.node a cs' :: rest')

/-- Decoding of a tree (inverse of `encTree e`, for a decoder `d` of the labels): the word is
split into the list of its frames (the encoded tokens), the list is read from the right into a
stack of trees labelled by encoded tokens (`parseStep`), which must hold exactly one tree, and the
labels of that tree are decoded (`labelStep`). -/
def decTree {α : Type} (d : List Bool → Option α) (x : List Bool) : Option (OTree α) :=
  match (Budget.fix framesStep x).run (x.length + 1) with
  | none => none
  | some fs =>
    match (Budget.fix parseStep (fs.reverse, [], [])).run (2 * fs.length + 1) with
    | none => none
    | some st =>
      match (Budget.fix (labelStep d) st).run (2 * fs.length + 1) with
      | some [t] => some t
      | _ => none

/-- The decoder: the three framed components and the last component of the word, each decoded
as a tree. -/
def dec (w : List Bool) : Option Problem.Instance :=
  match splitFrame w with
  | none => none
  | some (b, w₁) =>
    match splitFrame w₁ with
    | none => none
    | some (h, w₂) =>
      match splitFrame w₂ with
      | none => none
      | some (s, t) =>
        match decTree decPLabel b, decTree decPLabel h, decTree decNatLabel s,
            decTree decNatLabel t with
        | some b, some h, some s, some t => some ⟨b, h, s, t⟩
        | _, _, _, _ => none

/-! ## The decoder inverts the encoder -/

theorem splitFrame_frame_append (w r : List Bool) : splitFrame (frame w ++ r) = some (w, r) := by
  induction w with
  | nil => simp [splitFrame]
  | cons b w ih => simp [splitFrame, ih]

theorem bitsVal_bits (n : ℕ) : bitsVal n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [bitsVal]
  | bit b n h ih =>
    rw [Nat.bits_append_bit _ _ h, bitsVal, ih, Nat.bit_val]
    omega

theorem decPLabel_encPLabel (l : PLabel) : decPLabel (encPLabel l) = some l := by
  show decPLabel (plabelBits l) = _
  cases l <;> simp [plabelBits, decPLabel, bitsVal_bits]

theorem decNatLabel_encNat (n : ℕ) : decNatLabel (encNat n) = some n := by
  simp [decNatLabel, bitsVal_bits]

theorem decArity_token {α : Type} (e : α ↪ List Bool) (a : α) (k : ℕ) :
    decArity (encPair e encNat (a, k)) = some k := by
  simp [decArity, splitFrame_frame_append, bitsVal_bits]

theorem decLabel_token {α : Type} (e : α ↪ List Bool) (d : List Bool → Option α)
    (hd : ∀ a, d (e a) = some a) (a : α) (k : ℕ) :
    decLabel d (encPair e encNat (a, k)) = some a := by
  simp [decLabel, splitFrame_frame_append, hd]

/-- Splitting a concatenation of frames gives the framed words, with one unit of budget per frame
and one more. -/
theorem fixAux_framesStep :
    ∀ (ws : List (List Bool)) (d m : ℕ), ws.length + 1 ≤ d → ws.length + 1 ≤ m →
      (Budget.fixAux framesStep d (ws.flatMap frame)).raw m = some (ws, m - (ws.length + 1))
  | _, 0, _, hd, _ => by omega
  | [], d + 1, m, _, hm => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp [framesStep]
  | [] :: ws, d + 1, m, hd, hm => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [List.length_cons] at hd hm
    simp only [List.flatMap_cons, frame_nil, List.cons_append, List.nil_append,
      Budget.raw_fixAux_succ, framesStep, Budget.raw_bind]
    rw [fixAux_framesStep ws d m (by omega) (by omega)]
    simp only [Budget.raw_pure, List.length_cons]
    congr 2
    omega
  | (b :: w) :: ws, d + 1, m, hd, hm => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [List.length_cons] at hd hm
    simp only [List.flatMap_cons, frame_cons, List.cons_append, Budget.raw_fixAux_succ,
      framesStep, splitFrame_frame_append, Budget.raw_bind]
    rw [fixAux_framesStep ws d m (by omega) (by omega)]
    simp only [Budget.raw_pure, List.length_cons]
    congr 2
    omega

/-! The trees labelled by encoded tokens that `parseStep` builds. -/

mutual
/-- The tree `t` with the label `a` of every node with `k` children replaced by `g a k`. -/
def relabel {α : Type} (g : α → ℕ → List Bool) : OTree α → OTree (List Bool)
  | .node a cs => .node (g a cs.length) (relabelF g cs)

/-- `relabel` on every tree of a list. -/
def relabelF {α : Type} (g : α → ℕ → List Bool) : List (OTree α) → List (OTree (List Bool))
  | [] => []
  | c :: cs => relabel g c :: relabelF g cs
end

theorem length_relabelF {α : Type} (g : α → ℕ → List Bool) (ts : List (OTree α)) :
    (relabelF g ts).length = ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [relabelF, ih]

theorem length_le_serF {α : Type} (ts : List (OTree α)) : ts.length ≤ (serF ts).length := by
  induction ts with
  | nil => simp
  | cons t ts ih => cases t; simp [serF, ser]; omega

/-- Taking the trees `l` from the stack for the token `f` with `kids.length + l.length` children,
then pushing the tree they form: `l.length + 1` steps. -/
theorem fixAux_parseStep_pop (f : List Bool) (k : ℕ) (hf : decArity f = some k)
    (toks : List (List Bool)) (st : List (OTree (List Bool))) :
    ∀ (l kids : List (OTree (List Bool))) (d m : ℕ), kids.length + l.length = k →
      l.length + 1 ≤ d → l.length + 1 ≤ m →
      (Budget.fixAux parseStep d (f :: toks, kids, l ++ st)).raw m =
        (Budget.fixAux parseStep (d - (l.length + 1)) (toks, [], .node f (kids ++ l) :: st)).raw
          (m - (l.length + 1))
  | [], kids, d, m, hk, hd, hm => by
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hk' : kids.length = k := by simpa using hk
    simp [parseStep, hf, hk']
  | t :: l, kids, d, m, hk, hd, hm => by
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [List.length_cons] at hk hd hm
    have hne : kids.length ≠ k := by omega
    simp only [Budget.raw_fixAux_succ, parseStep, hf, hne, ite_false, List.cons_append]
    rw [fixAux_parseStep_pop f k hf toks st l (kids ++ [t]) d m (by simp; omega) (by omega)
      (by omega)]
    simp only [List.append_assoc, List.singleton_append, List.length_cons]
    rw [show d + 1 - (l.length + 1 + 1) = d - (l.length + 1) by omega,
      show m + 1 - (l.length + 1 + 1) = m - (l.length + 1) by omega]

/-- Reading the encoded tokens of the preorder serialisation of a list of trees `ts`, from the
right, pushes the trees `ts` (labelled by their encoded tokens) on the stack. -/
theorem fixAux_parseStep_forest {α : Type} (e : α ↪ List Bool) :
    ∀ (N : ℕ) (ts : List (OTree α)), (serF ts).length ≤ N →
      ∀ (more : List (List Bool)) (st : List (OTree (List Bool))) (d m : ℕ),
      2 * (serF ts).length ≤ d + ts.length → 2 * (serF ts).length ≤ m + ts.length →
      (Budget.fixAux parseStep d
          (((serF ts).map (encPair e encNat)).reverse ++ more, [], st)).raw m =
        (Budget.fixAux parseStep (d + ts.length - 2 * (serF ts).length)
          (more, [], relabelF (fun a k => encPair e encNat (a, k)) ts ++ st)).raw
          (m + ts.length - 2 * (serF ts).length)
  | _, [], _, more, st, d, m, _, _ => by simp [serF, relabelF]
  | 0, .node a cs :: ts, hN, _, _, _, _, _, _ => by simp [serF, ser] at hN
  | N + 1, .node a cs :: ts, hN, more, st, d, m, hd, hm => by
    have e1 : serF (.node a cs :: ts) = (a, cs.length) :: (serF cs ++ serF ts) := by
      simp [serF, ser]
    rw [e1] at hN hd hm ⊢
    simp only [List.length_cons, List.length_append] at hN hd hm ⊢
    have hcs := length_le_serF cs
    have hts := length_le_serF ts
    simp only [List.map_cons, List.map_append, List.reverse_cons, List.reverse_append,
      List.append_assoc]
    rw [fixAux_parseStep_forest e N ts (by omega) _ st d m (by omega) (by omega)]
    rw [fixAux_parseStep_forest e N cs (by omega) _ _ _ _ (by omega) (by omega)]
    simp only [List.singleton_append]
    rw [fixAux_parseStep_pop _ cs.length (decArity_token e a cs.length) more
      (relabelF (fun a k => encPair e encNat (a, k)) ts ++ st)
      (relabelF (fun a k => encPair e encNat (a, k)) cs) [] _ _
      (by simp [length_relabelF]) (by simp [length_relabelF]; omega)
      (by simp [length_relabelF]; omega)]
    simp only [relabelF, relabel, List.nil_append, length_relabelF, List.cons_append]
    rw [show d + ts.length - 2 * (serF ts).length + cs.length - 2 * (serF cs).length -
        (cs.length + 1) = d + (ts.length + 1) - 2 * ((serF cs).length + (serF ts).length + 1) by
        omega,
      show m + ts.length - 2 * (serF ts).length + cs.length - 2 * (serF cs).length -
        (cs.length + 1) = m + (ts.length + 1) - 2 * ((serF cs).length + (serF ts).length + 1) by
        omega]

/-- Decoding the labels of the trees `ts` labelled by their encoded tokens gives the trees `ts`,
with two units of budget per node and one more. -/
theorem fixAux_labelStep {α : Type} (e : α ↪ List Bool) (dl : List Bool → Option α)
    (hd : ∀ a, dl (e a) = some a) :
    ∀ (N : ℕ) (ts : List (OTree α)), (serF ts).length ≤ N → ∀ (d m : ℕ),
      2 * (serF ts).length + 1 ≤ d → 2 * (serF ts).length + 1 ≤ m →
      (Budget.fixAux (labelStep dl) d (relabelF (fun a k => encPair e encNat (a, k)) ts)).raw m =
        some (ts, m - (2 * (serF ts).length + 1))
  | _, [], _, d, m, hd', hm => by
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by simp [serF] at hd'; omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp [serF] at hm; omega⟩
    simp [relabelF, labelStep, serF]
  | 0, .node a cs :: ts, hN, _, _, _, _ => by simp [serF, ser] at hN
  | N + 1, .node a cs :: ts, hN, d, m, hd', hm => by
    have e1 : serF (.node a cs :: ts) = (a, cs.length) :: (serF cs ++ serF ts) := by
      simp [serF, ser]
    rw [e1] at hN hd' hm ⊢
    simp only [List.length_cons, List.length_append] at hN hd' hm ⊢
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [relabelF, relabel, Budget.raw_fixAux_succ, labelStep, Budget.raw_bind,
      decLabel_token e dl hd, Budget.raw_ofOption_some]
    rw [fixAux_labelStep e dl hd N cs (by omega) d m (by omega) (by omega)]
    simp only
    rw [fixAux_labelStep e dl hd N ts (by omega) d _ (by omega) (by omega)]
    simp only [Budget.raw_pure]
    congr 2
    omega

theorem length_le_flatMap_frame (ws : List (List Bool)) : ws.length ≤ (ws.flatMap frame).length := by
  induction ws with
  | nil => simp
  | cons w ws ih => simp [length_frame]; omega

theorem decTree_encTree {α : Type} (e : α ↪ List Bool) (dl : List Bool → Option α)
    (hd : ∀ a, dl (e a) = some a) (t : OTree α) : decTree dl (encTree e t) = some t := by
  set ws := (ser t).map (encPair e encNat) with hws
  have hx : encTree e t = ws.flatMap frame := by
    rw [encTree_apply, hws, List.flatMap_map]
    rfl
  have hlen := length_le_flatMap_frame ws
  have h1 : (Budget.fix framesStep (encTree e t)).run ((encTree e t).length + 1) = some ws := by
    rw [Budget.run, Budget.raw_fix, hx,
      fixAux_framesStep ws _ _ (by omega) (by omega)]
    rfl
  have hwl : ws.length = (ser t).length := by simp [hws]
  have hpos : 1 ≤ (ser t).length := by cases t; simp [ser]
  have h2 : (Budget.fix parseStep (ws.reverse, [], [])).run (2 * ws.length + 1) =
      some [relabel (fun a k => encPair e encNat (a, k)) t] := by
    rw [Budget.run, Budget.raw_fix]
    have := fixAux_parseStep_forest e _ [t] le_rfl [] [] (2 * ws.length + 1) (2 * ws.length + 1)
      (by simp [serF_singleton]; omega) (by simp [serF_singleton]; omega)
    simp only [serF_singleton, List.append_nil, ← hws] at this
    rw [this]
    obtain ⟨n, hn⟩ : ∃ n, 2 * ws.length + 1 + [t].length - 2 * (ser t).length = n + 1 :=
      ⟨1, by simp; omega⟩
    rw [hn]
    simp [parseStep, relabelF]
  have h3 : (Budget.fix (labelStep dl) [relabel (fun a k => encPair e encNat (a, k)) t]).run
      (2 * ws.length + 1) = some [t] := by
    rw [Budget.run, Budget.raw_fix]
    have := fixAux_labelStep e dl hd _ [t] le_rfl (2 * ws.length + 1) (2 * ws.length + 1)
      (by simp [serF_singleton]; omega) (by simp [serF_singleton]; omega)
    simp only [relabelF] at this
    rw [this]
    rfl
  rw [decTree, h1]
  simp only
  rw [h2]
  simp only
  rw [h3]

theorem dec_enc : ∀ i : Problem.Instance, dec (enc i) = some i := by
  rintro ⟨b, h, s, t⟩
  show dec (encFun _) = _
  rw [encFun_eq]
  simp only [toTuple, encPair_apply, dec, splitFrame_frame_append,
    decTree_encTree encPLabel decPLabel decPLabel_encPLabel,
    decTree_encTree encNat decNatLabel decNatLabel_encNat]

/-! ## Length bounds -/

theorem one_le_encSize {α : Type} (w : α → ℕ) (t : OTree α) : 1 ≤ OTree.encSize w t := by
  cases t; rw [encSize_node]; omega

theorem length_token {α : Type} (e : α ↪ List Bool) (a : α) (k : ℕ) :
    (frame (encPair e encNat (a, k))).length = 2 * (2 * (e a).length + 1 + Nat.size k) + 1 := by
  simp [length_frame, Nat.size_eq_bits_len]

section Bounds

variable {α : Type} (e : α ↪ List Bool) (w : α → ℕ)

mutual
theorem length_ser_le (hw : ∀ a, (e a).length ≤ w a + 2) :
    ∀ t : OTree α, (encList (encPair e encNat) (ser t)).length + 2 ≤ 13 * OTree.encSize w t
  | .node a cs => by
    have h1 := length_serF_le hw cs
    have h2 : Nat.size cs.length ≤ cs.length := Nat.size_le.2 Nat.lt_two_pow_self
    have h3 := hw a
    rw [ser, encList_cons, List.length_append, length_token, encSize_node]
    nlinarith

theorem length_serF_le (hw : ∀ a, (e a).length ≤ w a + 2) :
    ∀ cs : List (OTree α), (encList (encPair e encNat) (serF cs)).length + 2 * cs.length ≤
      13 * (cs.map (OTree.encSize w)).sum
  | [] => by simp [serF]
  | c :: cs => by
    have h1 := length_ser_le hw c
    have h2 := length_serF_le hw cs
    rw [serF, encList_append, List.length_append, List.map_cons, List.sum_cons,
      List.length_cons]
    omega
end

mutual
theorem encSize_le_length_ser (hw : ∀ a, w a ≤ (e a).length) :
    ∀ t : OTree α, OTree.encSize w t ≤ (encList (encPair e encNat) (ser t)).length
  | .node a cs => by
    have h1 := encSize_le_length_serF hw cs
    have h3 := hw a
    rw [ser, encList_cons, List.length_append, length_token, encSize_node]
    omega

theorem encSize_le_length_serF (hw : ∀ a, w a ≤ (e a).length) :
    ∀ cs : List (OTree α),
      (cs.map (OTree.encSize w)).sum ≤ (encList (encPair e encNat) (serF cs)).length
  | [] => by simp [serF]
  | c :: cs => by
    have h1 := encSize_le_length_ser hw c
    have h2 := encSize_le_length_serF hw cs
    rw [serF, encList_append, List.length_append, List.map_cons, List.sum_cons]
    omega
end

end Bounds

theorem length_encPLabel (l : PLabel) : (encPLabel l).length = l.encSize + 2 := by
  show (plabelBits l).length = _
  cases l <;> simp [plabelBits, PLabel.encSize, Nat.size_eq_bits_len]

theorem length_encNat (n : ℕ) : (encNat n).length = Nat.size n := by
  simp [Nat.size_eq_bits_len]

theorem length_enc (i : Instance) :
    (enc i).length = 2 * (encTree encPLabel i.body).length + 1 +
      (2 * (encTree encPLabel i.head).length + 1 +
        (2 * (encTree encNat i.source).length + 1 + (encTree encNat i.target).length)) := by
  show (encFun i).length = _
  rw [encFun_eq]
  simp only [toTuple, length_encPair]

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨29, 1, fun i => ?_⟩
  have hb := length_ser_le encPLabel PLabel.encSize (fun l => (length_encPLabel l).le) i.body
  have hh := length_ser_le encPLabel PLabel.encSize (fun l => (length_encPLabel l).le) i.head
  have hs := length_ser_le encNat Nat.size (fun n => by rw [length_encNat]; omega) i.source
  have ht := length_ser_le encNat Nat.size (fun n => by rw [length_encNat]; omega) i.target
  rw [length_enc, Problem.size, pow_one]
  simp only [encTree_apply]
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun i => ?_⟩
  have hb := encSize_le_length_ser encPLabel PLabel.encSize
    (fun l => by rw [length_encPLabel]; omega) i.body
  have hh := encSize_le_length_ser encPLabel PLabel.encSize
    (fun l => by rw [length_encPLabel]; omega) i.head
  have hs := encSize_le_length_ser encNat Nat.size (fun n => (length_encNat n).ge) i.source
  have ht := encSize_le_length_ser encNat Nat.size (fun n => (length_encNat n).ge) i.target
  rw [length_enc, Problem.size, pow_one]
  simp only [encTree_apply]
  omega

end Spec

/-- Proposition 12: testing whether a tree pattern transformation with interval variables
transforms a tree `t` into a tree `t⋆` is NP-complete, for the encoding `Spec.enc`. -/
def MainStatement : Prop := Cslib.Complexity.NPComplete Spec.enc {i | Problem.IsYes i}
