import Proof.Hard.ProgLib

/-!
# Loops over classes, and paths
-/

set_option linter.unusedSimpArgs false

namespace Hard

open FirstOrder Language Structure DescriptiveComplexity StrProg StrProg.Prog

variable {A : Type} [L0.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-! ### Loops over classes -/

/-- Loop over the classes, with extra filters and a body per kind of class. In the bodies, the
components of the class are the last loop variables. -/
noncomputable def forCls {n : ℕ} (gK : F (n + 1)) (gE0 gE1 : F (n + 2)) (gX : F (n + 1))
    (bK : P (n + 1)) (bE0 bE1 : P (n + 2)) (bX : P (n + 1)) : P n :=
  seqs [.loop (fCl (Fin.last n) ⊓ gK) bK,
    .loop ⊤ (.loop (fCl (Fin.castSucc (Fin.last n)) ⊓ fB 0 (Fin.last (n + 1)) ⊓ gE0) bE0),
    .loop ⊤ (.loop (fCl (Fin.castSucc (Fin.last n)) ⊓ fB 1 (Fin.last (n + 1)) ⊓ gE1) bE1),
    .loop (fB 0 (Fin.last n) ⊓ gX) bX]

open Classical in
/-- What the body of `forCls` emits for a class. -/
noncomputable def clsBody {n : ℕ} (gK : F (n + 1)) (gE0 gE1 : F (n + 2)) (gX : F (n + 1))
    (bK : P (n + 1)) (bE0 bE1 : P (n + 2)) (bX : P (n + 1)) (v : Fin n → A) :
    Cls A → List Spec.Tok
  | .K c => if gK.Realize (Fin.snoc v c) then eval (sorted A) bK (Fin.snoc v c) else []
  | .E false c x =>
      if gE0.Realize (Fin.snoc (Fin.snoc v c) x) then
        eval (sorted A) bE0 (Fin.snoc (Fin.snoc v c) x) else []
  | .E true c x =>
      if gE1.Realize (Fin.snoc (Fin.snoc v c) x) then
        eval (sorted A) bE1 (Fin.snoc (Fin.snoc v c) x) else []
  | .X x => if gX.Realize (Fin.snoc v x) then eval (sorted A) bX (Fin.snoc v x) else []

theorem flatMap_ite_single {α β γ : Type} (l : List α) (p : α → Prop) [DecidablePred p]
    (f : α → β) (g : β → List γ) :
    (l.flatMap fun a => if p a then [f a] else []).flatMap g =
      l.flatMap fun a => if p a then g (f a) else [] := by
  rw [List.flatMap_assoc]
  congr 1; funext a; split <;> simp

theorem flatMap_flatMap_ite_single {α β γ : Type} (l l' : List α) (p : α → α → Prop)
    [∀ a b, Decidable (p a b)] (f : α → α → β) (g : β → List γ) :
    (l.flatMap fun a => l'.flatMap fun b => if p a b then [f a b] else []).flatMap g =
      l.flatMap fun a => l'.flatMap fun b => if p a b then g (f a b) else [] := by
  rw [List.flatMap_assoc]
  congr 1; funext a
  rw [flatMap_ite_single]

theorem eval_forCls {n : ℕ} (gK : F (n + 1)) (gE0 gE1 : F (n + 2)) (gX : F (n + 1))
    (bK : P (n + 1)) (bE0 bE1 : P (n + 2)) (bX : P (n + 1)) (v : Fin n → A) :
    eval (sorted A) (forCls gK gE0 gE1 gX bK bE0 bE1 bX) v =
      (qdata A).cls.flatMap (clsBody gK gE0 gE1 gX bK bE0 bE1 bX v) := by
  classical
  have hK : eval (sorted A) (.loop (fCl (Fin.last n) ⊓ gK) bK) v =
      ((sorted A).flatMap fun c => if (qdata A).cl c then [Cls.K c] else []).flatMap
        (clsBody gK gE0 gE1 gX bK bE0 bE1 bX v) := by
    rw [flatMap_ite_single, eval_loop]
    congr 1; funext c
    simp only [Formula.realize_inf, realize_fCl, Fin.snoc_last, clsBody, qdata]
    by_cases h1 : RelMap (qbfIsClause (k := 2)) ![c] <;>
      by_cases h2 : gK.Realize (Fin.snoc v c) <;> simp [h1, h2]
  have hE : ∀ (b : Bool) (g : F (n + 2)) (bE : P (n + 2)),
      (∀ c x, clsBody gK gE0 gE1 gX bK bE0 bE1 bX v (Cls.E b c x) =
        if g.Realize (Fin.snoc (Fin.snoc v c) x) then
          eval (sorted A) bE (Fin.snoc (Fin.snoc v c) x) else []) →
      eval (sorted A) (.loop ⊤ (.loop (fCl (Fin.castSucc (Fin.last n)) ⊓
        fB (if b then 1 else 0) (Fin.last (n + 1)) ⊓ g) bE)) v =
      ((sorted A).flatMap fun c => (sorted A).flatMap fun x =>
        if (qdata A).cl c ∧ (if b then (qdata A).b1 x else (qdata A).b0 x) then [Cls.E b c x]
        else []).flatMap (clsBody gK gE0 gE1 gX bK bE0 bE1 bX v) := by
    intro b g bE hb
    rw [flatMap_flatMap_ite_single, eval_loop]
    congr 1; funext c
    simp only [Formula.realize_top, if_true, eval_loop]
    congr 1; funext x
    rw [hb]
    simp only [Formula.realize_inf, realize_fCl, realize_fB, Fin.snoc_last, Fin.snoc_castSucc,
      qdata]
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
    · by_cases h1 : RelMap (qbfIsClause (k := 2)) ![c] <;>
        by_cases h3 : g.Realize (Fin.snoc (Fin.snoc v c) x) <;> simp [h1, h3]
  have hX : eval (sorted A) (.loop (fB 0 (Fin.last n) ⊓ gX) bX) v =
      ((sorted A).flatMap fun x => if (qdata A).b0 x then [Cls.X x] else []).flatMap
        (clsBody gK gE0 gE1 gX bK bE0 bE1 bX v) := by
    rw [flatMap_ite_single, eval_loop]
    congr 1; funext c
    simp only [Formula.realize_inf, realize_fB, Fin.snoc_last, clsBody, qdata]
    by_cases h1 : RelMap (qbfBlock (0 : Fin 2)) ![c] <;>
      by_cases h2 : gX.Realize (Fin.snoc v c) <;> simp [h1, h2]
  have hE0 := hE false gE0 bE0 (fun c x => rfl)
  have hE1 := hE true gE1 bE1 (fun c x => rfl)
  simp only [Bool.false_eq_true, if_false, if_true] at hE0 hE1
  simp only [forCls, eval_seqs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [hK, hE0, hE1, hX]
  simp only [QData.cls, List.flatMap_append, List.append_assoc]
  rfl

/-- The same loop, without extra filters. -/
noncomputable def forClsT {n : ℕ} (bK : P (n + 1)) (bE0 bE1 : P (n + 2)) (bX : P (n + 1)) : P n :=
  forCls ⊤ ⊤ ⊤ ⊤ bK bE0 bE1 bX

/-! ### The order of classes -/

/-- The size of the universe. -/
noncomputable def card' (A : Type) [LinearOrder A] [Fintype A] : ℕ := (sorted A).length

theorem rk_lt_card (a : A) : rk a < card' A := by
  unfold rk card'
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨a, mem_sorted a, by simp⟩

/-- A key ordering the classes as in `cls`. -/
noncomputable def ckey (κ : Cls A) : ℕ :=
  let M := card' A
  match κ with
  | .K c => rk c
  | .E false c x => M * M + rk c * M + rk x
  | .E true c x => 2 * M * M + rk c * M + rk x
  | .X x => 3 * M * M + rk x

theorem lex_lt {M a b a' b' : ℕ} (hb : b < M) (hb' : b' < M) :
    a * M + b < a' * M + b' ↔ a < a' ∨ (a = a' ∧ b < b') := by
  constructor
  · intro h
    rcases lt_trichotomy a a' with h1 | rfl | h1
    · exact Or.inl h1
    · exact Or.inr ⟨rfl, by omega⟩
    · have : a' * M + M ≤ a * M := by
        have := Nat.mul_le_mul_right M h1; rw [Nat.succ_mul] at this; exact this
      omega
  · rintro (h1 | ⟨rfl, h2⟩)
    · have : a * M + M ≤ a' * M := by
        have := Nat.mul_le_mul_right M h1; rw [Nat.succ_mul] at this; exact this
      omega
    · omega

theorem rk_mul_lt {a b : A} : rk a * card' A + rk b < card' A * card' A := by
  have h1 := rk_lt_card a
  have h2 := rk_lt_card b
  have : rk a * card' A + card' A ≤ card' A * card' A := by
    have := Nat.mul_le_mul_right (card' A) h1; rw [Nat.succ_mul] at this; linarith
  omega

theorem cls_pairwise : (qdata A).cls.Pairwise fun κ κ' => ckey κ < ckey κ' := by
  classical
  have hs := sorted_pairwise (A := A)
  have hrk : ∀ {a b : A}, a < b → rk a < rk b := fun h => rk_lt_iff.mpr h
  have hM := fun a => rk_lt_card (A := A) a
  have hmul := fun a b => rk_mul_lt (A := A) (a := a) (b := b)
  -- keys of each group
  have gK : ∀ κ ∈ ((sorted A).flatMap fun c => if (qdata A).cl c then [Cls.K c] else []),
      ckey κ < card' A * card' A := by
    intro κ hκ
    simp only [List.mem_flatMap] at hκ
    obtain ⟨c, -, hκ⟩ := hκ
    split at hκ <;> simp at hκ; subst hκ
    simp only [ckey]
    have := hM c
    nlinarith
  have gE : ∀ (b : Bool) (Q : A → A → Prop) [∀ c x, Decidable (Q c x)],
      ∀ κ ∈ ((sorted A).flatMap fun c => (sorted A).flatMap fun x =>
        if Q c x then [Cls.E b c x] else []),
      (if b then 2 else 1) * card' A * card' A ≤ ckey κ ∧
        ckey κ < (if b then 3 else 2) * card' A * card' A := by
    intro b Q _ κ hκ
    simp only [List.mem_flatMap] at hκ
    obtain ⟨c, -, x, -, hκ⟩ := hκ
    split at hκ <;> simp at hκ; subst hκ
    have := hmul c x
    cases b <;> simp only [ckey, Bool.false_eq_true, ↓reduceIte] <;> constructor <;> nlinarith
  have gX : ∀ κ ∈ ((sorted A).flatMap fun x => if (qdata A).b0 x then [Cls.X x] else []),
      3 * card' A * card' A ≤ ckey κ := by
    intro κ hκ
    simp only [List.mem_flatMap] at hκ
    obtain ⟨x, -, hκ⟩ := hκ
    split at hκ <;> simp at hκ; subst hκ
    simp only [ckey]; omega
  have pK : ((sorted A).flatMap fun c => if (qdata A).cl c then [Cls.K c] else []).Pairwise
      fun κ κ' => ckey κ < ckey κ' := by
    rw [List.pairwise_flatMap]
    refine ⟨fun a _ => by split <;> simp, hs.imp fun {a b} hab => ?_⟩
    intro x hx y hy
    split at hx <;> split at hy <;> simp at hx hy
    subst hx; subst hy
    exact hrk hab
  have pE : ∀ (b : Bool) (Q : A → A → Prop) [∀ c x, Decidable (Q c x)],
      ((sorted A).flatMap fun c => (sorted A).flatMap fun x =>
        if Q c x then [Cls.E b c x] else []).Pairwise fun κ κ' => ckey κ < ckey κ' := by
    intro b Q _
    rw [List.pairwise_flatMap]
    refine ⟨fun c _ => ?_, hs.imp fun {c c'} hcc' => ?_⟩
    · rw [List.pairwise_flatMap]
      refine ⟨fun a _ => by split <;> simp, hs.imp fun {x x'} hxx' => ?_⟩
      intro y hy z hz
      split at hy <;> split at hz <;> simp at hy hz
      subst hy; subst hz
      have := hrk hxx'
      cases b <;> simp only [ckey] <;> omega
    · intro y hy z hz
      simp only [List.mem_flatMap] at hy hz
      obtain ⟨x, -, hy⟩ := hy
      obtain ⟨x', -, hz⟩ := hz
      split at hy <;> split at hz <;> simp at hy hz
      subst hy; subst hz
      have h1 := hrk hcc'
      have h2 := (lex_lt (M := card' A) (hM x) (hM x')).mpr (Or.inl h1)
      cases b <;> simp only [ckey] <;> omega
  have pX : ((sorted A).flatMap fun x => if (qdata A).b0 x then [Cls.X x] else []).Pairwise
      fun κ κ' => ckey κ < ckey κ' := by
    rw [List.pairwise_flatMap]
    refine ⟨fun a _ => by split <;> simp, hs.imp fun {a b} hab => ?_⟩
    intro x hx y hy
    split at hx <;> split at hy <;> simp at hx hy
    subst hx; subst hy
    have := hrk hab
    simp only [ckey]; omega
  simp only [QData.cls]
  rw [List.pairwise_append, List.pairwise_append, List.pairwise_append]
  refine ⟨⟨⟨pK, pE false _, ?_⟩, pE true _, ?_⟩, pX, ?_⟩
  · intro a ha b hb
    have h1 := gK a ha
    have h2 := (gE false _ b hb).1
    simp only [Bool.false_eq_true, if_false, one_mul] at h2
    omega
  · intro a ha b hb
    have h2 := (gE true _ b hb).1
    simp only [if_true] at h2
    rw [List.mem_append] at ha
    rcases ha with ha | ha
    · have := gK a ha; nlinarith
    · have := (gE false _ a ha).2; simp only [Bool.false_eq_true, if_false] at this; omega
  · intro a ha b hb
    have h2 := gX b hb
    rw [List.mem_append, List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · have := gK a ha; nlinarith
    · have := (gE false _ a ha).2; simp only [Bool.false_eq_true, if_false] at this; nlinarith
    · have := (gE true _ a ha).2; simp only [if_true] at this; omega

/-- Indices along a list sorted by a key. -/
theorem flatMap_idx {α β : Type} (key : α → ℕ) {l : List α} (hl : l.Pairwise fun a b => key a < key b)
    (g : ℕ → List β) :
    (l.flatMap fun a => g (l.filter fun b => key b < key a).length) =
      (List.range l.length).flatMap g := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l z ih =>
    rw [List.pairwise_append] at hl
    obtain ⟨hl1, -, hl3⟩ := hl
    have hz : ∀ b ∈ l, key b < key z := fun b hb => hl3 b hb z (List.mem_singleton_self z)
    rw [List.flatMap_append, List.length_append, List.length_singleton, List.range_succ,
      List.flatMap_append]
    congr 1
    · rw [← ih hl1]
      apply List.flatMap_congr
      intro a ha
      congr 2
      rw [List.filter_append]
      have : (List.filter (fun b => decide (key b < key a)) [z]) = [] := by
        simp only [List.filter_cons, List.filter_nil]
        have := hz a ha
        simp only [decide_eq_true_eq]; rw [if_neg (by omega)]
      rw [this, List.append_nil]
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      congr 1
      rw [List.filter_append, List.filter_eq_self.mpr (fun b hb => by simp [hz b hb])]
      simp

/-! ### Class references -/

/-- A class whose components are variables in scope. -/
inductive CRef (m : ℕ) where
  | K (i : Fin m)
  | E (b : Bool) (i j : Fin m)
  | X (i : Fin m)

def CRef.val {m : ℕ} (v : Fin m → A) : CRef m → Cls A
  | .K i => .K (v i)
  | .E b i j => .E b (v i) (v j)
  | .X i => .X (v i)

def CRef.lift {m : ℕ} : CRef m → CRef (m + 1)
  | .K i => .K i.castSucc
  | .E b i j => .E b i.castSucc j.castSucc
  | .X i => .X i.castSucc

theorem CRef.val_lift {m : ℕ} (r : CRef m) (v : Fin m → A) (a : A) :
    (r.lift).val (Fin.snoc v a) = r.val v := by
  cases r <;> simp [CRef.lift, CRef.val]

/-- Lexicographic comparison of two pairs of variables. -/
def fLex {n : ℕ} (i j i' j' : Fin n) : F n := fLt i i' ⊔ (fEq i i' ⊓ fLt j j')

/-- Filter of the `K`-classes before `r`. -/
def befK {m : ℕ} : CRef m → F (m + 1)
  | .K i => fLt (Fin.last m) i.castSucc
  | _ => ⊤

/-- Filter of the `E b`-classes before `r`. -/
def befE (b : Bool) {m : ℕ} : CRef m → F (m + 2)
  | .K _ => ⊥
  | .E b' i j =>
      if b = b' then fLex (Fin.castSucc (Fin.last m)) (Fin.last (m + 1))
        i.castSucc.castSucc j.castSucc.castSucc
      else if b = false then ⊤ else ⊥
  | .X _ => ⊤

/-- Filter of the `X`-classes before `r`. -/
def befX {m : ℕ} : CRef m → F (m + 1)
  | .X i => fLt (Fin.last m) i.castSucc
  | _ => ⊥

section Keys

variable (b b' : Bool) (c x c' x' : A)

theorem key_KK : ckey (Cls.K c) < ckey (Cls.K c') ↔ c < c' := by
  simp only [ckey]; exact rk_lt_iff

theorem key_KE : ckey (Cls.K c) < ckey (Cls.E b c' x') := by
  have := rk_lt_card c; have := rk_mul_lt (a := c') (b := x')
  cases b <;> simp only [ckey] <;> nlinarith

theorem key_KX : ckey (Cls.K c) < ckey (Cls.X x') := by
  have := rk_lt_card c; simp only [ckey]; nlinarith

theorem key_EK : ¬ ckey (Cls.E b c x) < ckey (Cls.K c') := by
  have := rk_lt_card c'; cases b <;> simp only [ckey] <;> nlinarith

theorem key_EE : ckey (Cls.E b c x) < ckey (Cls.E b' c' x') ↔
    (b = false ∧ b' = true) ∨ (b = b' ∧ (c < c' ∨ (c = c' ∧ x < x'))) := by
  have h1 := rk_mul_lt (a := c) (b := x)
  have h2 := rk_mul_lt (a := c') (b := x')
  have hl := lex_lt (M := card' A) (a := rk c) (a' := rk c') (rk_lt_card x) (rk_lt_card x')
  rw [rk_lt_iff, rk_lt_iff, rk_injective.eq_iff] at hl
  cases b <;> cases b' <;> simp only [ckey, Bool.false_eq_true, Bool.true_eq_false, false_and,
    and_false, true_and, false_or, or_false, and_self]
  · rw [← hl]; omega
  · constructor
    · intro; trivial
    · intro; nlinarith
  · constructor
    · intro; nlinarith
    · intro h; exact h.elim
  · rw [← hl]; omega

theorem key_EX : ckey (Cls.E b c x) < ckey (Cls.X x') := by
  have := rk_mul_lt (a := c) (b := x); cases b <;> simp only [ckey] <;> nlinarith

theorem key_XK : ¬ ckey (Cls.X x) < ckey (Cls.K c') := by
  have := rk_lt_card c'; simp only [ckey]; nlinarith

theorem key_XE : ¬ ckey (Cls.X x) < ckey (Cls.E b c' x') := by
  have := rk_mul_lt (a := c') (b := x'); cases b <;> simp only [ckey] <;> nlinarith

theorem key_XX : ckey (Cls.X x) < ckey (Cls.X x') ↔ x < x' := by
  simp only [ckey]
  constructor
  · intro h; exact rk_lt_iff.mp (by omega)
  · intro h; have := rk_lt_iff.mpr h; omega

end Keys

theorem lex_contra {a b c d : A} (h1 : b ≤ a ∧ (a = b → d ≤ c)) (h2 : a < b ∨ (a = b ∧ c < d)) :
    False := by
  rcases h2 with h | ⟨rfl, h⟩
  · exact absurd h (not_lt.mpr h1.1)
  · exact absurd h (not_lt.mpr (h1.2 rfl))

open Classical in
theorem clsBody_bef {m : ℕ} (r : CRef m) (v : Fin m → A) (bK : P (m + 1)) (bE0 bE1 : P (m + 2))
    (bX : P (m + 1)) (κ : Cls A) :
    clsBody (befK r) (befE false r) (befE true r) (befX r) bK bE0 bE1 bX v κ =
      if ckey κ < ckey (r.val v) then clsBody ⊤ ⊤ ⊤ ⊤ bK bE0 bE1 bX v κ else [] := by
  cases κ with
  | K c =>
    cases r <;> simp [clsBody, befK, CRef.val, key_KK, key_KE, key_KX, Fin.snoc_last,
      Fin.snoc_castSucc]
  | E b c x =>
    cases r with
    | K i => cases b <;> simp [clsBody, befE, CRef.val, key_EK]
    | E b' i j =>
      cases b <;> cases b' <;>
        simp [clsBody, befE, CRef.val, key_EE, fLex, Fin.snoc_last, Fin.snoc_castSucc,
          Formula.realize_sup, Formula.realize_inf]
    | X i => cases b <;> simp [clsBody, befE, CRef.val, key_EX]
  | X x =>
    cases r <;> simp [clsBody, befX, CRef.val, key_XK, key_XE, key_XX, Fin.snoc_last,
      Fin.snoc_castSucc]

end Hard
