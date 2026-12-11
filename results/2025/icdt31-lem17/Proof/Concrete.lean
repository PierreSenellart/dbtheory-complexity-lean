import Proof.Word
import Proof.TMSeq

/-!
# The concrete program and its word

Everything is described at the level of *semantic descriptors*: a rule descriptor `RD`,
a token descriptor `TD` (a token of a rule) and a digit descriptor `DD` (a position in the
chunk of a token: its marker, the leading `1`, or one slot of the one-hot part).

Names are *one-hot*: the name of a slot `σ` is the number written `1` followed by one
binary digit per slot, `1` exactly at `σ`. So every chunk has the same length.
-/

namespace Proof

open DescriptiveComplexity Spec

inductive Slot (A : Type) where
  | G | F | N | Q (ℓ : Lab A) | Va | Vb | Vp (x : A) | Vc | Vl
  deriving DecidableEq

inductive RD (A : Type) where
  | gf | ch (ℓ : Lab A) | ini (σ : Slot A) (ℓ : Lab A) | win (a b c d : Lab A) | goal

inductive TD (A : Type) where
  | hd (j : Fin 2) | pa (σ : Slot A) (j : Fin 3) | tl (a : Fin 4) (j : Fin 2)

inductive DD (A : Type) where
  | mk | ld | sl (σ : Slot A)

/-- The tags of the output elements. -/
abbrev Tg := (Fin 5 × (Fin 4 → Fin 11)) × (Fin 3 × Fin 11 × Fin 3) × (Fin 3 × Fin 11)

/-- The output elements: tagged `11`-tuples. -/
abbrev E (A : Type) := Tg × (Fin 11 → A)

namespace Conc

noncomputable section

open Classical

variable {A : Type} [LinearOrder A] [Fintype A] [Nonempty A]

/-! ### Sorted lists of elements, labels and slots -/

variable (A) in
def as : List A := (Finset.univ : Finset A).sort (· ≤ ·)

variable (A) in
def m : A := (Finset.univ : Finset A).min' Finset.univ_nonempty

theorem mem_as (x : A) : x ∈ as A := by simp [as, Finset.mem_sort]

theorem as_sorted : (as A).Pairwise (· < ·) := by
  have h1 := Finset.pairwise_sort (Finset.univ : Finset A) (· ≤ ·)
  have h2 := Finset.sort_nodup (Finset.univ : Finset A) (· ≤ ·)
  exact (h1.and h2).imp fun h => lt_of_le_of_ne h.1 h.2

def labT : Lab A → Fin 11
  | .sep => 0 | .c0 _ => 1 | .c1 _ _ => 2
def labX : Lab A → A
  | .sep => m A | .c0 s => s | .c1 s _ => s
def labY : Lab A → A
  | .sep => m A | .c0 _ => m A | .c1 _ q => q

def slotT : Slot A → Fin 11
  | .G => 0 | .F => 1 | .N => 2 | .Q .sep => 3 | .Q (.c0 _) => 4 | .Q (.c1 _ _) => 5
  | .Va => 6 | .Vb => 7 | .Vp _ => 8 | .Vc => 9 | .Vl => 10
def slotX : Slot A → A
  | .Q ℓ => labX ℓ | .Vp x => x | _ => m A
def slotY : Slot A → A
  | .Q ℓ => labY ℓ | _ => m A

variable (A) in
def labs : List (Lab A) :=
  [Lab.sep] ++ (as A).map Lab.c0 ++ (as A).flatMap fun s => (as A).map (Lab.c1 s)

variable (A) in
def slots : List (Slot A) :=
  [Slot.G, Slot.F, Slot.N] ++ (labs A).map Slot.Q ++ [Slot.Va, Slot.Vb] ++ (as A).map Slot.Vp ++
    [Slot.Vc, Slot.Vl]

theorem mem_labs (ℓ : Lab A) : ℓ ∈ labs A := by
  cases ℓ <;> simp [labs, mem_as]

theorem mem_slots (σ : Slot A) : σ ∈ slots A := by
  cases σ <;> simp [slots, mem_labs, mem_as]

def keyL (ℓ : Lab A) : List (ℕ ⊕ A) := [.inl (labT ℓ), .inr (labX ℓ), .inr (labY ℓ)]
def keyS (σ : Slot A) : List (ℕ ⊕ A) := [.inl (slotT σ), .inr (slotX σ), .inr (slotY σ)]

theorem m_le (x : A) : m A ≤ x := Finset.min'_le _ _ (Finset.mem_univ x)

@[simp] theorem KLt_inl {a b : ℕ} {r s : List (ℕ ⊕ A)} :
    KLt (.inl a :: r) (.inl b :: s) ↔ a < b ∨ (a = b ∧ KLt r s) := Iff.rfl
@[simp] theorem KLt_inr {a b : A} {r s : List (ℕ ⊕ A)} :
    KLt (.inr a :: r) (.inr b :: s) ↔ a < b ∨ (a = b ∧ KLt r s) := Iff.rfl
@[simp] theorem KLt_nil {k : List (ℕ ⊕ A)} : KLt [] k ↔ False := by cases k <;> rfl

/-- Two segments of a list, separated by their first (tag) component. -/
theorem pairwise_append_tag {β : Type} (key : β → List (ℕ ⊕ A)) (l1 l2 : List β)
    (t1 t2 : β → ℕ) (h1 : ∀ a ∈ l1, ∃ r, key a = .inl (t1 a) :: r)
    (h2 : ∀ b ∈ l2, ∃ r, key b = .inl (t2 b) :: r) (hlt : ∀ a ∈ l1, ∀ b ∈ l2, t1 a < t2 b)
    (p1 : l1.Pairwise fun a b => KLt (key a) (key b))
    (p2 : l2.Pairwise fun a b => KLt (key a) (key b)) :
    (l1 ++ l2).Pairwise fun a b => KLt (key a) (key b) := by
  rw [List.pairwise_append]
  refine ⟨p1, p2, fun a ha b hb => ?_⟩
  obtain ⟨r, hr⟩ := h1 a ha
  obtain ⟨s, hs⟩ := h2 b hb
  rw [hr, hs, KLt_inl]
  exact Or.inl (hlt a ha b hb)

theorem pairwise_map_as {β : Type} (key : β → List (ℕ ⊕ A)) (g : A → β)
    (hg : ∀ x y : A, x < y → KLt (key (g x)) (key (g y))) :
    ((as A).map g).Pairwise fun a b => KLt (key a) (key b) := by
  rw [List.pairwise_map]
  exact as_sorted.imp fun h => hg _ _ h

theorem labs_sorted : (labs A).Pairwise fun a b => KLt (keyL a) (keyL b) := by
  have hs := as_sorted (A := A)
  unfold labs
  refine pairwise_append_tag keyL _ _ (fun a => labT a) (fun a => labT a)
    (fun a _ => ⟨_, rfl⟩) (fun a _ => ⟨_, rfl⟩) ?_ ?_ ?_
  · intro a ha b hb
    simp only [List.singleton_append, List.mem_cons, List.mem_map, List.mem_flatMap] at ha hb
    obtain ⟨x, -, y, -, rfl⟩ := hb
    rcases ha with rfl | ⟨z, -, rfl⟩ <;> simp [labT]
  · refine pairwise_append_tag keyL _ _ (fun a => labT a) (fun a => labT a)
      (fun a _ => ⟨_, rfl⟩) (fun a _ => ⟨_, rfl⟩) ?_ (by simp) ?_
    · intro a ha b hb
      simp only [List.mem_singleton, List.mem_map] at ha hb
      obtain ⟨x, -, rfl⟩ := hb
      subst ha; simp [labT]
    · exact pairwise_map_as keyL _ fun x y h => by simp [keyL, labT, labX, labY, h]
  · rw [List.pairwise_flatMap]
    refine ⟨fun x _ => pairwise_map_as keyL _ fun y z h => by simp [keyL, labT, labX, labY, h], ?_⟩
    refine hs.imp fun {x y} h => ?_
    intro a ha b hb
    simp only [List.mem_map] at ha hb
    obtain ⟨_, -, rfl⟩ := ha; obtain ⟨_, -, rfl⟩ := hb
    simp [keyL, labT, labX, labY, h]

theorem keyS_Q (ℓ : Lab A) : keyS (Slot.Q ℓ) = .inl (3 + (labT ℓ : ℕ)) :: (keyL ℓ).tail := by
  cases ℓ <;> rfl

theorem slots_sorted : (slots A).Pairwise fun a b => KLt (keyS a) (keyS b) := by
  have hl := labs_sorted (A := A)
  have hlt : ∀ ℓ : Lab A, (labT ℓ : ℕ) < 3 := fun ℓ => by cases ℓ <;> simp [labT]
  unfold slots
  have hk : ∀ σ : Slot A, ∃ r, keyS σ = .inl (slotT σ : ℕ) :: r := fun σ => ⟨_, rfl⟩
  have hQ : ∀ ℓ : Lab A, (slotT (Slot.Q ℓ) : ℕ) = 3 + labT ℓ := fun ℓ => by
    cases ℓ <;> rfl
  refine pairwise_append_tag keyS _ _ (fun a => slotT a) (fun a => slotT a)
    (fun a _ => hk a) (fun a _ => hk a) ?_ ?_ (by simp [keyS, slotT])
  · intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    simp only [List.append_assoc, List.mem_append, List.mem_cons, List.mem_map,
      List.not_mem_nil, or_false] at ha
    rcases hb with rfl | rfl <;>
      rcases ha with (rfl | rfl | rfl) | ⟨ℓ, -, rfl⟩ | (rfl | rfl) | ⟨x, -, rfl⟩ <;>
      (try simp only [hQ]) <;> (try simp [slotT]) <;> (try have := hlt ℓ) <;> omega
  refine pairwise_append_tag keyS _ _ (fun a => slotT a) (fun a => slotT a)
    (fun a _ => hk a) (fun a _ => hk a) ?_ ?_ ?_
  · intro a ha b hb
    simp only [List.mem_map] at hb
    obtain ⟨x, -, rfl⟩ := hb
    simp only [List.append_assoc, List.mem_append, List.mem_cons, List.mem_map,
      List.not_mem_nil, or_false] at ha
    rcases ha with (rfl | rfl | rfl) | ⟨ℓ, -, rfl⟩ | (rfl | rfl) <;>
      (try simp only [hQ]) <;> (try simp [slotT]) <;> (try have := hlt ℓ) <;> omega
  · refine pairwise_append_tag keyS _ _ (fun a => slotT a) (fun a => slotT a)
      (fun a _ => hk a) (fun a _ => hk a) ?_ ?_ (by simp [keyS, slotT])
    · intro a ha b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at ha
      rcases hb with rfl | rfl <;> rcases ha with (rfl | rfl | rfl) | ⟨ℓ, -, rfl⟩ <;>
        (try simp only [hQ]) <;> (try simp [slotT]) <;> (try have := hlt ℓ) <;> omega
    · refine pairwise_append_tag keyS _ _ (fun a => slotT a) (fun a => slotT a)
        (fun a _ => hk a) (fun a _ => hk a) ?_ (by simp [keyS, slotT]) ?_
      · intro a ha b hb
        simp only [List.mem_map] at hb
        obtain ⟨ℓ, -, rfl⟩ := hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> (try simp only [hQ]) <;> (try simp [slotT]) <;> (try have := hlt ℓ) <;> omega
      · rw [List.pairwise_map]
        refine hl.imp fun {a b} h => ?_
        rw [keyS_Q, keyS_Q]
        cases a <;> cases b <;> simp_all [keyL, labT, labX, labY]
  · exact pairwise_map_as keyS _ fun x y h => by simp [keyS, slotT, slotX, slotY, h]

/-! ### Names -/

variable (A) in
/-- The one-hot digits of the name of `σ`. -/
def hot (σ : Slot A) : List Letter := (slots A).map fun τ => if τ = σ then .bit1 else .bit0

def nm (σ : Slot A) : ℕ := value (.bit1 :: hot A σ)

theorem numeral_nm (σ : Slot A) : numeral (nm σ) = .bit1 :: hot A σ := by
  apply numeral_value
  intro c hc
  simp only [hot, List.mem_map] at hc
  obtain ⟨τ, -, rfl⟩ := hc
  split_ifs <;> simp

theorem nm_inj {σ τ : Slot A} (h : nm σ = nm τ) : σ = τ := by
  have h1 := congrArg numeral h
  rw [numeral_nm, numeral_nm, List.cons.injEq] at h1
  have h2 := (List.map_inj_left.mp h1.2) σ (mem_slots σ)
  simp only [if_true] at h2
  by_contra hne
  rw [if_neg hne] at h2
  exact absurd h2 (by simp)

/-! ### The machine-dependent data -/

variable (M : TMData A)

def posAs : List A := (as A).filter fun x => M.Posn x

def srcs : List (Slot A) := [Slot.Va, Slot.Vb] ++ (posAs M).map Slot.Vp ++ [Slot.Vc]

def pminE : A := if h : ∃ p, MinPos M.Le M.Posn p then Classical.choose h else m A

def pmin : Slot A := if h : ∃ p, MinPos M.Le M.Posn p then Slot.Vp (Classical.choose h) else Slot.Vc

def succV : Slot A → Slot A
  | .Va => .Vb
  | .Vb => pmin M
  | .Vp p => if h : ∃ q, SuccPos M.Le M.Posn p q then .Vp (Classical.choose h) else .Vc
  | .Vc => .Vl
  | _ => .Vl

def initSym (p : A) : A :=
  if h : ∃ a, M.Inp p a then Classical.choose h else
    if h' : ∃ b, M.Blank b then Classical.choose h' else m A

def startSt : A := if h : ∃ q, M.Start q then Classical.choose h else m A

/-- The initial configuration. -/
def initCfg : Config A := ⟨startSt M, pminE M, initSym M⟩

/-- The label expected at a path variable in the initial segment. -/
def initLabV : Slot A → Lab A
  | .Vp p => TMP.Ctx.labOf (initCfg M) p
  | _ => .sep

def InitErrC (σ : Slot A) (ℓ : Lab A) : Prop := ℓ ≠ initLabV M σ

def ErrC (a b c d : Lab A) : Prop := ¬ TMP.Succ3 M a b c d ∨ TMP.Stop M b

def initPs : List (Slot A × Lab A) := (srcs M).flatMap fun σ => (labs A).map fun ℓ => (σ, ℓ)

variable (A) in
def winPs : List (Lab A × Lab A × Lab A × Lab A) :=
  (labs A).flatMap fun a => (labs A).flatMap fun b => (labs A).flatMap fun c =>
    (labs A).map fun d => (a, b, c, d)

def rdReal : List (RD A) :=
  [RD.gf] ++ (labs A).map RD.ch ++
    ((initPs M).filter fun p => decide (InitErrC M p.1 p.2)).map (fun p => RD.ini p.1 p.2) ++
    ((winPs A).filter fun p => decide (ErrC M p.1 p.2.1 p.2.2.1 p.2.2.2)).map
      (fun p => RD.win p.1 p.2.1 p.2.2.1 p.2.2.2)

def rdList : List (RD A) := rdReal M ++ [RD.goal]

theorem mem_rdReal (r : RD A) : r ∈ rdReal M ↔ r = .gf ∨ (∃ ℓ, r = .ch ℓ) ∨
    (∃ σ ℓ, σ ∈ srcs M ∧ InitErrC M σ ℓ ∧ r = .ini σ ℓ) ∨
    (∃ a b c d, ErrC M a b c d ∧ r = .win a b c d) := by
  simp only [rdReal, List.mem_append, List.mem_singleton, List.mem_map, List.mem_filter,
    decide_eq_true_eq, initPs, winPs, List.mem_flatMap, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro (((rfl | ⟨ℓ, -, rfl⟩) | ⟨_, _, ⟨⟨σ, hσ, ℓ, -, rfl, rfl⟩, herr⟩, rfl⟩) |
      ⟨a, b, c, d, ⟨-, herr⟩, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨ℓ, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨σ, ℓ, hσ, herr, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a, b, c, d, herr, rfl⟩))
  · rintro (rfl | ⟨ℓ, rfl⟩ | ⟨σ, ℓ, hσ, herr, rfl⟩ | ⟨a, b, c, d, herr, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr ⟨ℓ, mem_labs ℓ, rfl⟩))
    · exact Or.inl (Or.inr ⟨σ, ℓ, ⟨⟨σ, hσ, ℓ, mem_labs ℓ, rfl, rfl⟩, herr⟩, rfl⟩)
    · exact Or.inr ⟨a, b, c, d, ⟨⟨a, mem_labs a, b, mem_labs b, c, mem_labs c, d, mem_labs d,
        rfl, rfl, rfl, rfl⟩, herr⟩, rfl⟩

/-! ### The program -/

def pathA : List Problem.Atom :=
  (srcs M).map fun σ => ⟨nm (Slot.N : Slot A), [nm σ, nm (succV M σ)]⟩

def ruleOf : RD A → Problem.Rule
  | .gf => ⟨⟨nm (Slot.G : Slot A), [nm (Slot.Va : Slot A)]⟩,
      pathA M ++ [⟨nm (Slot.F : Slot A), [nm (Slot.Va : Slot A)]⟩]⟩
  | .ch ℓ => ⟨⟨nm (Slot.F : Slot A), [nm (Slot.Va : Slot A)]⟩,
      pathA M ++ [⟨nm (Slot.Q ℓ), [nm (Slot.Va : Slot A)]⟩,
        ⟨nm (Slot.F : Slot A), [nm (Slot.Vb : Slot A)]⟩]⟩
  | .ini σ ℓ => ⟨⟨nm (Slot.G : Slot A), [nm (Slot.Va : Slot A)]⟩,
      pathA M ++ [⟨nm (Slot.Q ℓ), [nm σ]⟩]⟩
  | .win a b c d => ⟨⟨nm (Slot.F : Slot A), [nm (Slot.Va : Slot A)]⟩,
      pathA M ++ [⟨nm (Slot.Q a), [nm (Slot.Va : Slot A)]⟩, ⟨nm (Slot.Q b), [nm (Slot.Vb : Slot A)]⟩,
        ⟨nm (Slot.Q c), [nm (succV M Slot.Vb)]⟩, ⟨nm (Slot.Q d), [nm (Slot.Vl : Slot A)]⟩]⟩
  | .goal => ⟨⟨nm (Slot.G : Slot A), []⟩, []⟩

/-- **The instance produced by the reduction.** -/
def inst : Problem.Instance := ⟨(rdReal M).map (ruleOf M), nm (Slot.G : Slot A)⟩

/-! ### Tokens and digits -/

def tails : RD A → List (TD A)
  | .gf => [.tl 0 0, .tl 0 1]
  | .ch _ => [.tl 0 0, .tl 0 1, .tl 1 0, .tl 1 1]
  | .ini _ _ => [.tl 0 0, .tl 0 1]
  | .win _ _ _ _ => [.tl 0 0, .tl 0 1, .tl 1 0, .tl 1 1, .tl 2 0, .tl 2 1, .tl 3 0, .tl 3 1]
  | .goal => []

def tdList : RD A → List (TD A)
  | .goal => [.hd 0]
  | r => [.hd 0, .hd 1] ++ (srcs M).flatMap (fun σ => [.pa σ 0, .pa σ 1, .pa σ 2]) ++ tails r

def headSlot : RD A → Slot A
  | .ch _ => .F
  | .win _ _ _ _ => .F
  | _ => .G

def tailSlot : RD A → Fin 4 → Fin 2 → Slot A
  | .gf, 0, 0 => .F
  | .gf, 0, 1 => .Va
  | .ch ℓ, 0, 0 => .Q ℓ
  | .ch _, 0, 1 => .Va
  | .ch _, 1, 0 => .F
  | .ch _, 1, 1 => .Vb
  | .ini _ ℓ, 0, 0 => .Q ℓ
  | .ini σ _, 0, 1 => σ
  | .win a _ _ _, 0, 0 => .Q a
  | .win _ _ _ _, 0, 1 => .Va
  | .win _ b _ _, 1, 0 => .Q b
  | .win _ _ _ _, 1, 1 => .Vb
  | .win _ _ c _, 2, 0 => .Q c
  | .win _ _ _ _, 2, 1 => succV M .Vb
  | .win _ _ _ d, 3, 0 => .Q d
  | .win _ _ _ _, 3, 1 => .Vl
  | _, _, _ => .G

def nameSlot (r : RD A) : TD A → Slot A
  | .hd 0 => headSlot r
  | .hd 1 => .Va
  | .pa _ 0 => .N
  | .pa σ 1 => σ
  | .pa σ 2 => succV M σ
  | .tl a j => tailSlot M r a j

def markerOf : RD A → TD A → Letter
  | .goal, _ => .goal
  | _, .hd 0 => .rule
  | _, .hd 1 => .arg
  | _, .pa _ 0 => .body
  | _, .pa _ _ => .arg
  | _, .tl _ 0 => .body
  | _, .tl _ _ => .arg

def tok (r : RD A) (t : TD A) : Token := (markerOf r t, nm (nameSlot M r t))

variable (A) in
def ddList : List (DD A) := [.mk, .ld] ++ (slots A).map DD.sl

def letterSem : RD A × TD A × DD A → Letter
  | (r, t, .mk) => markerOf r t
  | (_, _, .ld) => .bit1
  | (r, t, .sl σ) => if σ = nameSlot M r t then .bit1 else .bit0

def enumS : List (RD A × TD A × DD A) :=
  (rdList M).flatMap fun r => (tdList M r).flatMap fun t => (ddList A).map fun d => (r, t, d)

theorem chunk_tok (r : RD A) (t : TD A) :
    chunk (tok M r t) = (ddList A).map (fun d => letterSem M (r, t, d)) := by
  simp only [chunk, tok, numeral_nm, ddList, List.cons_append, List.nil_append, List.map_cons,
    List.map_map, letterSem, hot]
  rfl

theorem pathTokens :
    (pathA M).flatMap (atomTokens .body) =
      ((srcs M).flatMap fun σ => [TD.pa σ 0, TD.pa σ 1, TD.pa σ 2]).map
        (fun t => (markerOf (A := A) .gf t, nm (nameSlot M .gf t))) := by
  simp [pathA, atomTokens, List.flatMap_map, List.map_flatMap, markerOf, nameSlot]

theorem ruleTokens_ruleOf (r : RD A) (hr : r ≠ .goal) :
    ruleTokens (ruleOf M r) = (tdList M r).map (tok M r) := by
  have hp : ∀ r : RD A, r ≠ .goal → (pathA M).flatMap (atomTokens .body) =
      ((srcs M).flatMap fun σ => [TD.pa σ 0, TD.pa σ 1, TD.pa σ 2]).map (tok M r) := by
    intro r hr
    rw [pathTokens]
    simp only [List.map_flatMap, tok]
    congr 1; funext σ
    cases r <;> simp_all [markerOf, nameSlot, tok]
  cases r with
  | goal => exact absurd rfl hr
  | gf => simp [ruleTokens, ruleOf, tdList, hp _ hr, atomTokens, tails, tok, markerOf, nameSlot,
      headSlot, tailSlot]
  | ch ℓ => simp [ruleTokens, ruleOf, tdList, hp _ hr, atomTokens, tails, tok, markerOf, nameSlot,
      headSlot, tailSlot]
  | ini σ ℓ => simp [ruleTokens, ruleOf, tdList, hp _ hr, atomTokens, tails, tok, markerOf,
      nameSlot, headSlot, tailSlot]
  | win a b c d => simp [ruleTokens, ruleOf, tdList, hp _ hr, atomTokens, tails, tok, markerOf,
      nameSlot, headSlot, tailSlot]

theorem goal_not_mem_rdReal : RD.goal ∉ rdReal M := by
  simp [rdReal]

/-- **The word of the instance is the enumeration, read letter by letter.** -/
theorem word_inst : word (inst M) = (enumS M).map (letterSem M) := by
  have htok : tokens (inst M) = (rdList M).flatMap fun r => (tdList M r).map (tok M r) := by
    rw [tokens, inst, rdList, List.flatMap_append, List.flatMap_map]
    congr 1
    apply List.flatMap_congr
    intro r hr
    exact ruleTokens_ruleOf M r (fun h => goal_not_mem_rdReal M (h ▸ hr))
  rw [word, htok, enumS, List.flatMap_assoc, List.map_flatMap]
  apply List.flatMap_congr
  intro r _
  rw [List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro t _
  rw [chunk_tok, List.map_map]
  rfl


end

end Conc

end Proof
