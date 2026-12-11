import Proof.LayIso

/-!
# Program templates

A template describes an instance whose lists are produced by loops over the elements of the
input structure, and whose numbers have binary digits read off first-order conditions. Each
template has a layout, and the serialization of the instance is the word of the layout.
-/

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

variable (LB : FirstOrder.Language.{0, 0}) (D : ℕ)

/-- Number templates. -/
inductive NumT
  | zero
  | one
  | zo (c : Cond LB D)
  | bits (b0 : Cond LB D) (dc : Fin D) (ind : Cond LB D)

/-- List templates. -/
inductive LT (α : Type)
  | nil
  | one (a : α)
  | app (l1 l2 : LT α)
  | loop (i : Fin D) (c : Cond LB D) (l : LT α)

/-- Pattern symbol templates. -/
inductive PSymT
  | term (n : NumT LB D)
  | var (n : NumT LB D)

/-- Atom templates. -/
inductive AtomT
  | eq (x : NumT LB D) (α : LT LB D (PSymT LB D))
  | rel (R : NumT LB D) (args : LT LB D (NumT LB D))

/-- Rule templates. -/
structure RuleT where
  head : NumT LB D
  args : LT LB D (NumT LB D)
  body : LT LB D (AtomT LB D)

/-- Declaration templates. -/
structure RelT where
  name : NumT LB D
  arity : LT LB D Unit

/-- Instance templates. -/
structure ProgT where
  univ : NumT LB D
  rels : LT LB D (RelT LB D)
  ans : NumT LB D
  rules : LT LB D (RuleT LB D)
  word : LT LB D (NumT LB D)

variable {LB D}

/-- The always-true condition. -/
def ctop : Cond LB D := ⟨[], ⊤⟩

/-- The value of a list of bits after a leading one. -/
def numVal (bl : List Bool) : ℕ := bl.foldl (fun a b => 2 * a + b.toNat) 1

section Eval

variable {A : Type} [LB.Structure A] [LinearOrder A] [Fintype A]

open Classical in
/-- The value of a number template. -/
noncomputable def NumT.val : NumT LB D → (Fin D → A) → ℕ
  | .zero, _ => 0
  | .one, _ => 1
  | .zo c, x => if c.eval x then 1 else 0
  | .bits b0 dc ind, x =>
      numVal (decide (b0.eval x) :: (els A).map fun d => decide (ind.eval (Function.update x dc d)))

open Classical in
/-- The list described by a list template. -/
noncomputable def LT.eval {α β : Type} (f : α → (Fin D → A) → β) : LT LB D α → (Fin D → A) → List β
  | .nil, _ => []
  | .one a, x => [f a x]
  | .app l1 l2, x => l1.eval f x ++ l2.eval f x
  | .loop i c l, x => ((els A).filter fun a => decide (c.eval (Function.update x i a))).flatMap
      fun a => l.eval f (Function.update x i a)

noncomputable def PSymT.eval : PSymT LB D → (Fin D → A) → PSym
  | .term n, x => .term (n.val x)
  | .var n, x => .var (n.val x)

noncomputable def AtomT.eval : AtomT LB D → (Fin D → A) → Atom
  | .eq y α, x => .eq (y.val x) (α.eval PSymT.eval x)
  | .rel R args, x => .rel (R.val x) (args.eval NumT.val x)

noncomputable def RuleT.eval (ρ : RuleT LB D) (x : Fin D → A) : Rule :=
  ⟨ρ.head.val x, ρ.args.eval NumT.val x, ρ.body.eval AtomT.eval x⟩

noncomputable def RelT.eval (r : RelT LB D) (x : Fin D → A) : RelSym × ℕ :=
  (r.name.val x, (r.arity.eval (fun _ _ => ()) x).length)

noncomputable def ProgT.eval (T : ProgT LB D) (x : Fin D → A) : Instance :=
  ⟨⟨T.univ.val x, T.rels.eval RelT.eval x, T.ans.val x, T.rules.eval RuleT.eval x⟩,
    T.word.eval NumT.val x⟩

end Eval

/-! ### Layouts of templates -/

def NumT.lay (K : Kind) : NumT LB D → Lay LB D
  | .zero => .leaf (.const (.zero K))
  | .one => .leaf (.const (.one K))
  | .zo c => .leaf (.zo K c)
  | .bits b0 dc ind =>
      .cat (.leaf (.const (.one K))) (.cat (.leaf (.bitF K b0)) (.loop dc ctop (.leaf (.bitF K ind))))

def LT.lay {α : Type} (g : α → Lay LB D) : LT LB D α → Lay LB D
  | .nil => .nil
  | .one a => g a
  | .app l1 l2 => .cat (l1.lay g) (l2.lay g)
  | .loop i c l => .loop i c (l.lay g)

def PSymT.lay : PSymT LB D → Lay LB D
  | .term n => n.lay .pterm
  | .var n => n.lay .pvar

def AtomT.lay : AtomT LB D → Lay LB D
  | .eq y α => .cat (y.lay .eqv) (α.lay PSymT.lay)
  | .rel R args => .cat (R.lay .rsym) (args.lay (NumT.lay .rarg))

def RuleT.lay (ρ : RuleT LB D) : Lay LB D :=
  .cat (ρ.head.lay .head) (.cat (ρ.args.lay (NumT.lay .harg)) (ρ.body.lay AtomT.lay))

def RelT.lay (r : RelT LB D) : Lay LB D :=
  .cat (r.name.lay .rel) (r.arity.lay fun _ => .leaf (.const .tally))

def ProgT.lay (T : ProgT LB D) : Lay LB D :=
  .cat (T.univ.lay .univ) (.cat (T.rels.lay RelT.lay) (.cat (T.ans.lay .ans)
    (.cat (T.rules.lay RuleT.lay) (T.word.lay (NumT.lay .letter)))))

/-! ### The serialization is the word of the layout -/

section Ser

variable {A : Type} [LB.Structure A] [LinearOrder A] [Fintype A]

theorem cond_ctop (x : Fin D → A) : (ctop : Cond LB D).eval x := by
  simp [ctop, Cond.eval, Cond.formula]

theorem map_fst_pre (s : PStep D) (l : List (Sym × List (PStep D) × (Fin D → A))) :
    (l.map (pre s)).map Prod.fst = l.map Prod.fst := by
  simp [List.map_map, Function.comp_def, pre]

theorem numSyms_val (K : Kind) (n : NumT LB D) (x : Fin D → A) :
    numSyms K (n.val x) = (enum (n.lay K) x).map Prod.fst := by
  cases n with
  | zero => simp [NumT.val, NumT.lay, enum, numSyms, LSpec.eval]
  | one => simp [NumT.val, NumT.lay, enum, numSyms, LSpec.eval, binTail_lt]
  | zo c =>
    by_cases h : c.eval x <;> simp [NumT.val, NumT.lay, enum, numSyms, LSpec.eval, h, binTail_lt]
  | bits b0 dc ind =>
    simp only [NumT.val, numVal, numSyms_foldl, NumT.lay, enum, List.map_append, map_fst_pre,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    simp only [LSpec.eval, pre, List.cons.injEq, true_and]
    simp only [cond_ctop, decide_true, List.filter_true]
    rw [← List.map_eq_flatMap, List.map_map, List.map_map]
    rfl

theorem LT.ser {α β : Type} (f : α → (Fin D → A) → β) (g : α → Lay LB D) (S : β → List Sym)
    (h : ∀ a x, S (f a x) = (enum (g a) x).map Prod.fst) (l : LT LB D α) (x : Fin D → A) :
    (l.eval f x).flatMap S = (enum (l.lay g) x).map Prod.fst := by
  induction l generalizing x with
  | nil => simp [LT.eval, LT.lay, enum]
  | one a => simp [LT.eval, LT.lay, h]
  | app l1 l2 ih1 ih2 =>
    simp only [LT.eval, LT.lay, enum, List.flatMap_append, List.map_append, map_fst_pre, ih1, ih2]
  | loop i c l ih =>
    simp only [LT.eval, LT.lay, enum, List.flatMap_assoc, List.map_flatMap, map_fst_pre]
    rw [List.flatMap_def, List.flatMap_def]
    congr 1
    apply List.map_congr_left
    intro a _
    exact ih _

theorem PSymT.ser (σ : PSymT LB D) (x : Fin D → A) :
    (psymTok (σ.eval x)).syms = (enum σ.lay x).map Prod.fst := by
  cases σ with
  | term n => exact numSyms_val .pterm n x
  | var n => exact numSyms_val .pvar n x

theorem AtomT.ser (φ : AtomT LB D) (x : Fin D → A) :
    (atomToks (φ.eval x)).flatMap Tok.syms = (enum φ.lay x).map Prod.fst := by
  cases φ with
  | eq y α =>
    simp only [AtomT.eval, atomToks, AtomT.lay, enum, List.flatMap_cons, List.map_append,
      map_fst_pre, List.flatMap_map]
    rw [show (Tok.num .eqv (y.val x)).syms = numSyms .eqv (y.val x) from rfl, numSyms_val]
    congr 1
    exact LT.ser PSymT.eval PSymT.lay (fun σ => (psymTok σ).syms) (fun σ x => PSymT.ser σ x) α x
  | rel R args =>
    simp only [AtomT.eval, atomToks, AtomT.lay, enum, List.flatMap_cons, List.map_append,
      map_fst_pre, List.flatMap_map]
    rw [show (Tok.num .rsym (R.val x)).syms = numSyms .rsym (R.val x) from rfl, numSyms_val]
    congr 1
    exact LT.ser _ _ _ (fun n x => numSyms_val .rarg n x) args x

theorem RuleT.ser (ρ : RuleT LB D) (x : Fin D → A) :
    (ruleToks (ρ.eval x)).flatMap Tok.syms = (enum ρ.lay x).map Prod.fst := by
  simp only [RuleT.eval, ruleToks, RuleT.lay, enum, List.flatMap_cons, List.flatMap_append,
    List.map_append, map_fst_pre, List.flatMap_map]
  rw [show (Tok.num .head (ρ.head.val x)).syms = numSyms .head (ρ.head.val x) from rfl,
    numSyms_val]
  congr 2
  · exact LT.ser _ _ _ (fun n x => numSyms_val .harg n x) ρ.args x
  · rw [List.flatMap_assoc]
    exact LT.ser AtomT.eval AtomT.lay (fun φ => (atomToks φ).flatMap Tok.syms)
      (fun φ x => AtomT.ser φ x) ρ.body x

theorem RelT.ser (r : RelT LB D) (x : Fin D → A) :
    (relToks (r.eval x)).flatMap Tok.syms = (enum r.lay x).map Prod.fst := by
  simp only [RelT.eval, relToks, RelT.lay, enum, List.flatMap_cons, List.map_append,
    map_fst_pre]
  rw [show (Tok.num .rel (r.name.val x)).syms = numSyms .rel (r.name.val x) from rfl,
    numSyms_val]
  congr 1
  have := LT.ser (fun _ _ => ()) (fun _ => (.leaf (.const .tally) : Lay LB D))
    (fun _ => [Sym.tally]) (fun _ x => by simp [enum, LSpec.eval]) r.arity x
  rw [← this]
  generalize LT.eval (fun _ _ => ()) r.arity x = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.length_cons, List.replicate_succ, List.flatMap_cons]
    rw [ih]; rfl

theorem ProgT.ser (T : ProgT LB D) (x : Fin D → A) :
    ser (T.eval x) = (enum T.lay x).map Prod.fst := by
  simp only [Spec.ser, Spec.toks, ProgT.eval, ProgT.lay, enum, List.flatMap_cons, List.flatMap_append,
    List.map_append, map_fst_pre, List.flatMap_map]
  rw [show (Tok.num .univ (T.univ.val x)).syms = numSyms .univ (T.univ.val x) from rfl,
    show (Tok.num .ans (T.ans.val x)).syms = numSyms .ans (T.ans.val x) from rfl,
    numSyms_val, numSyms_val, List.flatMap_assoc, List.flatMap_assoc]
  congr 2
  · exact LT.ser RelT.eval RelT.lay (fun r => (relToks r).flatMap Tok.syms)
      (fun r x => RelT.ser r x) T.rels x
  · congr 1
    congr 1
    · exact LT.ser RuleT.eval RuleT.lay (fun ρ => (ruleToks ρ).flatMap Tok.syms)
        (fun ρ x => RuleT.ser ρ x) T.rules x
    · exact LT.ser NumT.val (NumT.lay .letter) (fun n => (Tok.num .letter n).syms)
        (fun n x => numSyms_val .letter n x) T.word x

end Ser

end FCD
