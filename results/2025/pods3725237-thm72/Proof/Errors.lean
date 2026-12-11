import Proof.Binary

/-!
# The error automata

A word of the shape automaton encodes a tiling of the corridor iff none of its factors is
an *error*. Every error but the vertical one is detected by a single automaton; vertical
errors are detected by the intersection of the automata `V j`, one for every digit `d`
(`j = some d`, checking that the two cells agree on `d`) and one more (`j = none`).
-/

namespace VM

variable {A : Type}

/-- The tile system read off an instance. -/
structure TSys (A : Type) where
  le : A → A → Prop
  dig : A → Prop
  tile : A → Prop
  acc : A → Prop
  base : A → Prop
  start : A → Prop
  edgeL : A → Prop
  edgeR : A → Prop
  horiz : A → A → Prop
  vert : A → A → Prop
  first : A → A → Prop

/-- The elements the bottom row is described at. -/
def TSys.hasFirst (S : TSys A) (x : A) : Prop := ∃ t, S.first x t

variable (S : TSys A)

/-! ## Increment errors -/

/-- A delimiter: a letter after which a cell starts. -/
def IsDelim : Letter A → Prop
  | .start => True
  | .sep => True
  | .tile _ => True
  | _ => False

inductive IncS (A : Type) where
  | i0
  | sc
  | cC (d : A) (β f : Bool)
  | cD (d : A) (β f : Bool)
  | so
  | ov
  | iF

inductive IncStep : IncS A → Letter A → IncS A → Prop
  | dsc {l : Letter A} : IsDelim l → IncStep .i0 l .sc
  | dso {l : Letter A} : IsDelim l → IncStep .i0 l .so
  | scan {e : A} {γ : Bool} : IncStep .sc (.bit e γ) .sc
  | pick {d : A} {β : Bool} : IncStep .sc (.bit d β) (.cC d β true)
  | cbit {d : A} {β f : Bool} {e : A} {γ : Bool} : IncStep (.cC d β f) (.bit e γ) (.cC d β (f && γ))
  | ctile {d : A} {β f : Bool} {t : A} : IncStep (.cC d β f) (.tile t) (.cD d β f)
  | dbit {d : A} {β f : Bool} {e : A} {γ : Bool} : IncStep (.cD d β f) (.bit e γ) (.cD d β f)
  | err {d : A} {β f γ : Bool} : γ ≠ xor β f → IncStep (.cD d β f) (.bit d γ) .iF
  | ones {e : A} : IncStep .so (.bit e true) .so
  | otile {t : A} : IncStep .so (.tile t) .ov
  | obit {e : A} {γ : Bool} : IncStep .ov (.bit e γ) .iF
  | otile2 {t : A} : IncStep .ov (.tile t) .iF

/-- Increment errors (and overflows) between consecutive cells of a row. -/
def incNFA : NFA (Letter A) (IncS A) where
  step s l := {s' | IncStep s l s'}
  start := {.i0}
  accept := {.iF}

/-! ## Horizontal errors -/

inductive HorS (A : Type) where
  | h0
  | h1 (t : A)
  | hF

inductive HorStep : HorS A → Letter A → HorS A → Prop
  | t1 {t : A} : HorStep .h0 (.tile t) (.h1 t)
  | b {t e : A} {γ : Bool} : HorStep (.h1 t) (.bit e γ) (.h1 t)
  | t2 {t t' : A} : ¬S.horiz t t' → HorStep (.h1 t) (.tile t') .hF

def horNFA : NFA (Letter A) (HorS A) where
  step s l := {s' | HorStep S s l s'}
  start := {.h0}
  accept := {.hF}

/-! ## The first cell of a row -/

inductive FstS where
  | f0
  | f1
  | f2
  | fF

inductive FstStep : FstS → Letter A → FstS → Prop
  | st : FstStep .f0 .start .f1
  | sp : FstStep .f0 .sep .f1
  | z {e : A} {γ : Bool} : FstStep .f1 (.bit e γ) .f1
  | o {e : A} : FstStep .f1 (.bit e true) .f2
  | b {e : A} {γ : Bool} : FstStep .f2 (.bit e γ) .f2
  | t {t : A} : FstStep .f2 (.tile t) .fF
  | e {t : A} : ¬S.edgeL t → FstStep .f1 (.tile t) .fF

def fstNFA : NFA (Letter A) FstS where
  step s l := {s' | FstStep S s l s'}
  start := {.f0}
  accept := {.fF}

/-! ## The last cell of a row -/

inductive LstS where
  | l0
  | l1
  | l2
  | lF

inductive LstStep : LstS → Letter A → LstS → Prop
  | z {e : A} : LstStep .l0 (.bit e false) .l1
  | b {e : A} {γ : Bool} : LstStep .l1 (.bit e γ) .l1
  | t {t : A} : LstStep .l1 (.tile t) .l2
  | e {t : A} : ¬S.edgeR t → LstStep .l0 (.tile t) .l2
  | sp : LstStep .l2 .sep .lF
  | fn : LstStep .l2 .fin .lF

def lstNFA : NFA (Letter A) LstS where
  step s l := {s' | LstStep S s l s'}
  start := {.l0}
  accept := {.lF}

/-! ## The start tile -/

inductive StS where
  | s0
  | s1
  | sF

inductive StStep : StS → Letter A → StS → Prop
  | st : StStep .s0 .start .s1
  | b {e : A} {γ : Bool} : StStep .s1 (.bit e γ) .s1
  | t {t : A} : ¬S.start t → StStep .s1 (.tile t) .sF

def stNFA : NFA (Letter A) StS where
  step s l := {s' | StStep S s l s'}
  start := {.s0}
  accept := {.sF}

/-! ## The accepting tile -/

inductive AccS where
  | a0
  | a1
  | aF

inductive AccStep : AccS → Letter A → AccS → Prop
  | st : AccStep .a0 .start .a1
  | sp : AccStep .a0 .sep .a1
  | b {e : A} {γ : Bool} : AccStep .a1 (.bit e γ) .a1
  | t {t : A} : ¬S.acc t → AccStep .a1 (.tile t) .a1
  | fn : AccStep .a1 .fin .aF

def accNFA : NFA (Letter A) AccS where
  step s l := {s' | AccStep S s l s'}
  start := {.a0}
  accept := {.aF}

/-! ## The bottom row -/

/-- The bit of `e` in the address of the segment cut by `x`. -/
def segBit (x e : A) (γ : Bool) : Prop := (γ = true ↔ (S.le e x ∧ S.hasFirst e))

/-- The segment cut by `x` is an address. -/
def segOK (x : A) : Prop := S.hasFirst x ∧ ∀ y, S.hasFirst y → S.le y x → S.dig y

/-- A one bit at `e` shows that the address is no segment. -/
def violOne (e : A) : Prop :=
  ¬S.hasFirst e ∨ ∃ y, S.hasFirst y ∧ ¬S.dig y ∧ S.le y e ∧ y ≠ e

inductive BotS (A : Type) where
  | b0
  | b1
  | b2
  | bS (x : A)
  | bN
  | bP
  | bV
  | bF

inductive BotStep : BotS A → Letter A → BotS A → Prop
  | st : BotStep .b0 .start .b1
  | skipT {t : A} : BotStep .b1 (.tile t) .b1
  | skip1 {e : A} {γ : Bool} : BotStep .b1 (.bit e γ) .b2
  | skip2 {e : A} {γ : Bool} : BotStep .b2 (.bit e γ) .b2
  | skip3 {t : A} : BotStep .b2 (.tile t) .b1
  | seg1 {x e : A} {γ : Bool} : segOK S x → segBit S x e γ → BotStep .b1 (.bit e γ) (.bS x)
  | seg2 {x e : A} {γ : Bool} : segBit S x e γ → BotStep (.bS x) (.bit e γ) (.bS x)
  | segE {x t : A} : ¬S.first x t → BotStep (.bS x) (.tile t) .bF
  | ns1 {e : A} {γ : Bool} : BotStep .b1 (.bit e γ) .bN
  | ns2 {e : A} {γ : Bool} : BotStep .bN (.bit e γ) .bN
  | nv1 {e : A} : violOne S e → BotStep .b1 (.bit e true) .bV
  | nv2 {e : A} : violOne S e → BotStep .bN (.bit e true) .bV
  | np1 {e : A} : S.hasFirst e → BotStep .b1 (.bit e false) .bP
  | np2 {e : A} : S.hasFirst e → BotStep .bN (.bit e false) .bP
  | pp {e : A} {γ : Bool} : BotStep .bP (.bit e γ) .bP
  | pv {e : A} : BotStep .bP (.bit e true) .bV
  | vv {e : A} {γ : Bool} : BotStep .bV (.bit e γ) .bV
  | vE {t : A} : ¬S.base t → BotStep .bV (.tile t) .bF

def botNFA : NFA (Letter A) (BotS A) where
  step s l := {s' | BotStep S s l s'}
  start := {.b0}
  accept := {.bF}

/-! ## Vertical errors -/

inductive VS (A : Type) where
  | w0
  | w1 (β : Bool)
  | w2 (β : Bool) (t : A)
  | w3 (β : Bool) (t : A)
  | w4 (t : A)
  | wF

inductive VStep (j : Option A) : VS A → Letter A → VS A → Prop
  | b {e : A} {γ : Bool} : VStep j .w0 (.bit e γ) .w0
  | pick {d : A} {β : Bool} : j = some d → VStep j .w0 (.bit d β) (.w1 β)
  | t0 {t : A} : j = none → VStep j .w0 (.tile t) (.w2 false t)
  | b1 {β : Bool} {e : A} {γ : Bool} : VStep j (.w1 β) (.bit e γ) (.w1 β)
  | t1 {β : Bool} {t : A} : VStep j (.w1 β) (.tile t) (.w2 β t)
  | b2 {β : Bool} {t e : A} {γ : Bool} : VStep j (.w2 β t) (.bit e γ) (.w2 β t)
  | t2 {β : Bool} {t t' : A} : VStep j (.w2 β t) (.tile t') (.w2 β t)
  | sp {β : Bool} {t : A} : VStep j (.w2 β t) .sep (.w3 β t)
  | b3 {β : Bool} {t e : A} {γ : Bool} : VStep j (.w3 β t) (.bit e γ) (.w3 β t)
  | t3 {β : Bool} {t t' : A} : VStep j (.w3 β t) (.tile t') (.w3 β t)
  | pick2 {d : A} {β : Bool} {t : A} : j = some d → VStep j (.w3 β t) (.bit d β) (.w4 t)
  | b4 {t e : A} {γ : Bool} : VStep j (.w4 t) (.bit e γ) (.w4 t)
  | e4 {t t' : A} : ¬S.vert t t' → VStep j (.w4 t) (.tile t') .wF
  | e3 {β : Bool} {t t' : A} : j = none → ¬S.vert t t' → VStep j (.w3 β t) (.tile t') .wF

def vNFA (j : Option A) : NFA (Letter A) (VS A) where
  step s l := {s' | VStep S j s l s'}
  start := {.w0}
  accept := {.wF}

/-! ## The marker word `c` -/

inductive McS where
  | m0
  | mF

inductive McStep : McS → Letter A → McS → Prop
  | c : McStep .m0 .mc .mF

def mcNFA : NFA (Letter A) McS where
  step s l := {s' | McStep s l s'}
  start := {.m0}
  accept := {.mF}

/-! ## Unions -/

/-- The union of two automata. -/
def nfaUnion {α σ₁ σ₂ : Type} (M₁ : NFA α σ₁) (M₂ : NFA α σ₂) : NFA α (σ₁ ⊕ σ₂) where
  step
    | .inl s, a => Sum.inl '' M₁.step s a
    | .inr s, a => Sum.inr '' M₂.step s a
  start := Sum.inl '' M₁.start ∪ Sum.inr '' M₂.start
  accept := Sum.inl '' M₁.accept ∪ Sum.inr '' M₂.accept

section Union

variable {α σ₁ σ₂ : Type} (M₁ : NFA α σ₁) (M₂ : NFA α σ₂)

theorem run_union_inl : ∀ {w : List α} {s : σ₁} {s' : σ₁ ⊕ σ₂},
    Run (nfaUnion M₁ M₂) (.inl s) w s' ↔ ∃ s'', s' = .inl s'' ∧ Run M₁ s w s''
  | [], s, s' => by simp [Run.nil_iff, eq_comm]
  | a :: w, s, s' => by
    rw [Run.cons_iff]
    constructor
    · rintro ⟨s1, hs1, hr⟩
      obtain ⟨s2, hs2, rfl⟩ := hs1
      obtain ⟨s'', rfl, hr2⟩ := (run_union_inl).mp hr
      exact ⟨s'', rfl, Run.cons hs2 hr2⟩
    · rintro ⟨s'', rfl, hr⟩
      obtain ⟨s1, hs1, hr⟩ := Run.cons_iff.mp hr
      exact ⟨.inl s1, ⟨s1, hs1, rfl⟩, (run_union_inl).mpr ⟨s'', rfl, hr⟩⟩

theorem run_union_inr : ∀ {w : List α} {s : σ₂} {s' : σ₁ ⊕ σ₂},
    Run (nfaUnion M₁ M₂) (.inr s) w s' ↔ ∃ s'', s' = .inr s'' ∧ Run M₂ s w s''
  | [], s, s' => by simp [Run.nil_iff, eq_comm]
  | a :: w, s, s' => by
    rw [Run.cons_iff]
    constructor
    · rintro ⟨s1, hs1, hr⟩
      obtain ⟨s2, hs2, rfl⟩ := hs1
      obtain ⟨s'', rfl, hr2⟩ := (run_union_inr).mp hr
      exact ⟨s'', rfl, Run.cons hs2 hr2⟩
    · rintro ⟨s'', rfl, hr⟩
      obtain ⟨s1, hs1, hr⟩ := Run.cons_iff.mp hr
      exact ⟨.inr s1, ⟨s1, hs1, rfl⟩, (run_union_inr).mpr ⟨s'', rfl, hr⟩⟩

theorem mem_union {w : List α} :
    w ∈ (nfaUnion M₁ M₂).accepts ↔ w ∈ M₁.accepts ∨ w ∈ M₂.accepts := by
  simp only [accepts_iff_run]
  constructor
  · rintro ⟨s0, h0, sF, hF, hr⟩
    rcases h0 with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · obtain ⟨s'', rfl, hr2⟩ := (run_union_inl M₁ M₂).mp hr
      rcases hF with ⟨f, hf, he⟩ | ⟨f, hf, he⟩
      · obtain rfl := Sum.inl_injective he; exact Or.inl ⟨s, hs, f, hf, hr2⟩
      · cases he
    · obtain ⟨s'', rfl, hr2⟩ := (run_union_inr M₁ M₂).mp hr
      rcases hF with ⟨f, hf, he⟩ | ⟨f, hf, he⟩
      · cases he
      · obtain rfl := Sum.inr_injective he; exact Or.inr ⟨s, hs, f, hf, hr2⟩
  · rintro (⟨s0, h0, sF, hF, hr⟩ | ⟨s0, h0, sF, hF, hr⟩)
    · exact ⟨.inl s0, Or.inl ⟨s0, h0, rfl⟩, .inl sF, Or.inl ⟨sF, hF, rfl⟩,
        (run_union_inl M₁ M₂).mpr ⟨sF, rfl, hr⟩⟩
    · exact ⟨.inr s0, Or.inr ⟨s0, h0, rfl⟩, .inr sF, Or.inr ⟨sF, hF, rfl⟩,
        (run_union_inr M₁ M₂).mpr ⟨sF, rfl, hr⟩⟩

end Union

/-- All the errors but the vertical ones. -/
def errNFA := nfaUnion (incNFA (A := A)) <| nfaUnion (horNFA S) <| nfaUnion (fstNFA (A := A) S) <|
  nfaUnion (lstNFA (A := A) S) <| nfaUnion (stNFA (A := A) S) <| nfaUnion (accNFA (A := A) S) <|
  botNFA S

theorem mem_errNFA {w : List (Letter A)} : w ∈ (errNFA S).accepts ↔
    w ∈ (incNFA (A := A)).accepts ∨ w ∈ (horNFA S).accepts ∨ w ∈ (fstNFA (A := A) S).accepts ∨
    w ∈ (lstNFA (A := A) S).accepts ∨ w ∈ (stNFA (A := A) S).accepts ∨
    w ∈ (accNFA (A := A) S).accepts ∨ w ∈ (botNFA S).accepts := by
  simp only [errNFA, mem_union]

/-- The automaton of the atom `j`: vertical errors of kind `j`, all other errors, and the
marker word `c`. -/
def lNFA (j : Option A) := nfaUnion (vNFA S j) <| nfaUnion (errNFA S) (mcNFA (A := A))

theorem mem_lNFA {j : Option A} {w : List (Letter A)} : w ∈ (lNFA S j).accepts ↔
    w ∈ (vNFA S j).accepts ∨ w ∈ (errNFA S).accepts ∨ w ∈ (mcNFA (A := A)).accepts := by
  simp only [lNFA, mem_union]

theorem mcNFA_accepts {w : List (Letter A)} : w ∈ (mcNFA (A := A)).accepts ↔ w = [.mc] := by
  rw [accepts_iff_run]
  constructor
  · rintro ⟨s0, h0, sF, hF, hr⟩
    rw [Set.mem_singleton_iff.mp h0, Set.mem_singleton_iff.mp hF] at hr
    cases w with
    | nil => rw [Run.nil_iff] at hr; cases hr
    | cons l w =>
      obtain ⟨s1, hs1, hr⟩ := Run.cons_iff.mp hr
      change McStep _ _ _ at hs1
      cases hs1
      cases w with
      | nil => rfl
      | cons l' w =>
        obtain ⟨s2, hs2, -⟩ := Run.cons_iff.mp hr
        change McStep _ _ _ at hs2
        cases hs2
  · rintro rfl
    exact ⟨.m0, rfl, .mF, rfl, Run.single McStep.c⟩

end VM
