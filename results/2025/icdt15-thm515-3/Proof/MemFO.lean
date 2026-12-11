import Proof.MemDir
import DescriptiveComplexity.SecondOrderReplicate

/-!
# The first-order kernel

The second-order block, the vocabulary of the kernel, and first-order formulas
expressing the semantic kernel `KS`.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace PF

namespace MFO

/-- The relation variables. -/
abbrev V := Fin 25

/-- Their arities. -/
def ar : V → ℕ := ![2, 2, 1, 4, 1, 1, 2, 4, 4, 4, 5, 4, 4, 5, 1, 1, 2, 4, 2, 2, 2, 2, 5, 5, 4]

namespace V
def off : V := 0
def ix : V := 1
def rc : V := 2
def hc : V := 3
def del1 : V := 4
def sl1 : V := 5
def src1 : V := 6
def arg1 : V := 7
def mqc : V := 8
def mcq : V := 9
def fp : V := 10
def ec : V := 11
def eq2 : V := 12
def fn : V := 13
def del2 : V := 14
def sl2 : V := 15
def src2 : V := 16
def arg2 : V := 17
def i00 : V := 18
def i01 : V := 19
def i10 : V := 20
def i11 : V := 21
def hp : V := 22
def hn : V := 23
def em : V := 24
end V

/-- The block of relation variables, used in each of the three rounds. -/
abbrev B : SOBlock := ⟨V, ar⟩

/-- The vocabulary of the kernel. -/
abbrev K : FirstOrder.Language.{0, 0} := Spec.L.sum (repMerged B 3).lang

/-- The symbol of a relation variable at a round. -/
def sv (r : Fin 3) (x : V) : K.Relations (ar x) := Sum.inr (repSym B x rfl 3 r)

/-- The order and the tokens. -/
def ltS : K.Relations 2 := Sum.inl erwLt
def tokS (t : Spec.Tok) : K.Relations 1 := Sum.inl (Spec.tokRel t)

/-- The word structure on the positions of `w`. -/
@[instance_reducible]
def wordStr (w : List Spec.Tok) : Spec.L.Structure (Fin w.length) where
  funMap f := isEmptyElim f
  RelMap R xs := Spec.relOf w R xs = true

/-- The positions of `w`, with the relations guessed in the three rounds. -/
def KW (w : List Spec.Tok) (_ρs : Fin 3 → B.Assignment (Fin w.length)) : Type := Fin w.length

/-- A position. -/
def KW.pos {w : List Spec.Tok} {ρs : Fin 3 → B.Assignment (Fin w.length)} (a : KW w ρs) :
    Fin w.length := a

instance (w : List Spec.Tok) (ρs : Fin 3 → B.Assignment (Fin w.length)) : K.Structure (KW w ρs) :=
  @sumStructure Spec.L (repMerged B 3).lang (Fin w.length) (wordStr w)
    ((repMerged B 3).structure (repBlockAssign B (Fin w.length) 3 ρs))

section Base

variable {w : List Spec.Tok} {ρs : Fin 3 → B.Assignment (Fin w.length)}

theorem relMap_lt (a b : KW w ρs) : RelMap ltS ![a, b] ↔ a.pos < b.pos := by
  show Spec.relOf w _ _ = true ↔ _
  simp [Spec.relOf, KW.pos]

theorem relMap_tok (t : Spec.Tok) (a : KW w ρs) : RelMap (tokS t) ![a] ↔ WPos.τ w a.pos = t := by
  show Spec.relOf w (Spec.tokRel t) ![a] = true ↔ _
  have := Spec.relOf_tokRel w t ![a]
  rw [this]; exact decide_eq_true_iff

theorem relMap_sv (r : Fin 3) (x : V) (v : Fin (ar x) → KW w ρs) : RelMap (sv r x) v ↔ ρs r x v := by
  show @RelMap (repMerged B 3).lang (Fin w.length) ((repMerged B 3).structure
    (repBlockAssign B (Fin w.length) 3 ρs)) _ (repSym B x rfl 3 r) v ↔ _
  exact relMap_repSym B x rfl 3 ρs r v

end Base

/-! ### Quantifiers -/

section Quant

variable {M : Type} [K.Structure M] {γ : Type}

@[simp] theorem realize_all1 (φ : K.Formula (γ ⊕ Fin 1)) (v : γ → M) :
    (Formula.iAlls (Fin 1) φ).Realize v ↔ ∀ a : M, φ.Realize (Sum.elim v fun _ => a) := by
  rw [Formula.realize_iAlls]
  constructor
  · intro h a; exact h _
  · intro h f
    have : f = fun _ => f 0 := funext fun i => by fin_cases i; rfl
    rw [this]; exact h _

@[simp] theorem realize_ex1 (φ : K.Formula (γ ⊕ Fin 1)) (v : γ → M) :
    (Formula.iExs (Fin 1) φ).Realize v ↔ ∃ a : M, φ.Realize (Sum.elim v fun _ => a) := by
  rw [Formula.realize_iExs]
  constructor
  · rintro ⟨f, hf⟩
    have : f = fun _ => f 0 := funext fun i => by fin_cases i; rfl
    rw [this] at hf; exact ⟨_, hf⟩
  · rintro ⟨a, ha⟩; exact ⟨_, ha⟩

end Quant

/-! ### Basic formulas -/

section Builders

variable {γ : Type}

/-- `x < y`. -/
def ltF (x y : γ) : K.Formula γ := Relations.formula₂ ltS (Term.var x) (Term.var y)
/-- `x = y`. -/
def eqF (x y : γ) : K.Formula γ := Term.equal (Term.var x) (Term.var y)
/-- `x ≤ y`. -/
def leF (x y : γ) : K.Formula γ := ∼(ltF y x)
/-- The token at `x` is `t`. -/
def tokF (t : Spec.Tok) (x : γ) : K.Formula γ := Relations.formula₁ (tokS t) (Term.var x)
/-- The token at `x` satisfies `P`. -/
noncomputable def tokPF (P : Spec.Tok → Prop) [DecidablePred P] (x : γ) : K.Formula γ :=
  Formula.iSup fun t : Spec.Tok => if P t then tokF t x else ⊥
/-- A relation variable. -/
def svF (r : Fin 3) (x : V) (vs : Fin (ar x) → γ) : K.Formula γ :=
  Relations.formula (sv r x) fun i => Term.var (vs i)

end Builders

section Sem

variable {w : List Spec.Tok} {ρs : Fin 3 → B.Assignment (Fin w.length)} {γ : Type} (v : γ → KW w ρs)

@[simp] theorem realize_ltF (x y : γ) : (ltF x y).Realize v ↔ (v x).pos < (v y).pos := by
  simp only [ltF, Formula.realize_rel₂, Term.realize_var]; exact relMap_lt _ _

@[simp] theorem realize_eqF (x y : γ) : (eqF x y).Realize v ↔ v x = v y := by
  simp [eqF]

@[simp] theorem realize_leF (x y : γ) : (leF x y).Realize v ↔ (v x).pos ≤ (v y).pos := by
  simp [leF, not_lt]

@[simp] theorem realize_tokF (t : Spec.Tok) (x : γ) : (tokF t x).Realize v ↔ WPos.τ w (v x).pos = t := by
  simp only [tokF, Formula.realize_rel₁, Term.realize_var]; exact relMap_tok _ _

@[simp] theorem realize_tokPF (P : Spec.Tok → Prop) [DecidablePred P] (x : γ) :
    (tokPF P x).Realize v ↔ P (WPos.τ w (v x).pos) := by
  simp only [tokPF, Formula.realize_iSup]
  constructor
  · rintro ⟨t, ht⟩
    split_ifs at ht with hp
    · rw [realize_tokF] at ht; rw [ht]; exact hp
    · simp at ht
  · intro h
    refine ⟨WPos.τ w (v x).pos, ?_⟩
    rw [if_pos h, realize_tokF]

@[simp] theorem realize_svF (r : Fin 3) (x : V) (vs : Fin (ar x) → γ) :
    (svF r x vs).Realize v ↔ ρs r x fun i => (v (vs i)).pos := by
  simp only [svF, Formula.realize_rel, Term.realize_var]; exact relMap_sv _ _ _

end Sem

/-! ### The guessed relations -/

section Rels

variable {γ : Type}

def offF (a b : γ) : K.Formula γ := svF 0 V.off ![a, b]
def ixF (a b : γ) : K.Formula γ := svF 0 V.ix ![a, b]
def rcF (a : γ) : K.Formula γ := svF 0 V.rc ![a]
def hcF (a b c d : γ) : K.Formula γ := svF 0 V.hc ![a, b, c, d]
def del1F (a : γ) : K.Formula γ := svF 0 V.del1 ![a]
def sl1F (a : γ) : K.Formula γ := svF 0 V.sl1 ![a]
def src1F (a b : γ) : K.Formula γ := svF 0 V.src1 ![a, b]
def arg1F (a b c d : γ) : K.Formula γ := svF 0 V.arg1 ![a, b, c, d]
def mqcF (a b c d : γ) : K.Formula γ := svF 0 V.mqc ![a, b, c, d]
def mcqF (a b c d : γ) : K.Formula γ := svF 0 V.mcq ![a, b, c, d]
def fpF (a b c d e : γ) : K.Formula γ := svF 0 V.fp ![a, b, c, d, e]
def ecF (a b c d : γ) : K.Formula γ := svF 1 V.ec ![a, b, c, d]
def eq2F (a b c d : γ) : K.Formula γ := svF 1 V.eq2 ![a, b, c, d]
def fnF (a b c d e : γ) : K.Formula γ := svF 1 V.fn ![a, b, c, d, e]
def del2F (a : γ) : K.Formula γ := svF 1 V.del2 ![a]
def sl2F (a : γ) : K.Formula γ := svF 1 V.sl2 ![a]
def src2F (a b : γ) : K.Formula γ := svF 1 V.src2 ![a, b]
def arg2F (a b c d : γ) : K.Formula γ := svF 1 V.arg2 ![a, b, c, d]
def i00F (a b : γ) : K.Formula γ := svF 1 V.i00 ![a, b]
def i01F (a b : γ) : K.Formula γ := svF 1 V.i01 ![a, b]
def i10F (a b : γ) : K.Formula γ := svF 1 V.i10 ![a, b]
def i11F (a b : γ) : K.Formula γ := svF 1 V.i11 ![a, b]
def hpF (a b c d e : γ) : K.Formula γ := svF 1 V.hp ![a, b, c, d, e]
def hnF (a b c d e : γ) : K.Formula γ := svF 2 V.hn ![a, b, c, d, e]
def emF (a b c d : γ) : K.Formula γ := svF 2 V.em ![a, b, c, d]

end Rels

section RelSem

variable {w : List Spec.Tok} {ρs : Fin 3 → B.Assignment (Fin w.length)} {γ : Type} (v : γ → KW w ρs)

@[simp] theorem realize_offF (a b : γ) :
    (offF a b).Realize v ↔ ρs 0 V.off ![(v a).pos, (v b).pos] := by
  have key : ∀ f : γ → Fin w.length, (fun i => f (![a, b] i) : Fin 2 → _) = ![f a, f b] :=
    fun f => funext fun i => by fin_cases i <;> rfl
  exact (realize_svF v 0 V.off ![a, b]).trans
    (iff_of_eq (congrArg (ρs 0 V.off) (key fun x => (v x).pos)))

@[simp] theorem realize_ixF (a b : γ) :
    (ixF a b).Realize v ↔ ρs 0 V.ix ![(v a).pos, (v b).pos] := by
  have key : ∀ f : γ → Fin w.length, (fun i => f (![a, b] i) : Fin 2 → _) = ![f a, f b] :=
    fun f => funext fun i => by fin_cases i <;> rfl
  exact (realize_svF v 0 V.ix ![a, b]).trans
    (iff_of_eq (congrArg (ρs 0 V.ix) (key fun x => (v x).pos)))

@[simp] theorem realize_rcF (a : γ) :
    (rcF a).Realize v ↔ ρs 0 V.rc ![(v a).pos] := by
  have key : ∀ f : γ → Fin w.length, (fun i => f (![a] i) : Fin 1 → _) = ![f a] :=
    fun f => funext fun i => by fin_cases i <;> rfl
  exact (realize_svF v 0 V.rc ![a]).trans
    (iff_of_eq (congrArg (ρs 0 V.rc) (key fun x => (v x).pos)))

@[simp] theorem realize_hcF (a b c d : γ) :
    (hcF a b c d).Realize v ↔ ρs 0 V.hc ![(v a).pos, (v b).pos, (v c).pos, (v d).pos] := by
  have key : ∀ f : γ → Fin w.length, (fun i => f (![a, b, c, d] i) : Fin 4 → _) = ![f a, f b, f c, f d] :=
    fun f => funext fun i => by fin_cases i <;> rfl
  exact (realize_svF v 0 V.hc ![a, b, c, d]).trans
    (iff_of_eq (congrArg (ρs 0 V.hc) (key fun x => (v x).pos)))

@[simp] theorem realize_del1F (a : γ) :
    (del1F a).Realize v ↔ ρs 0 V.del1 ![(v a).pos] := by
  have key : ∀ f : γ → Fin w.length, (fun i => f (![a] i) : Fin 1 → _) = ![f a] :=
    fun f => funext fun i => by fin_cases i <;> rfl
  exact (realize_svF v 0 V.del1 ![a]).trans
    (iff_of_eq (congrArg (ρs 0 V.del1) (key fun x => (v x).pos)))

@[simp] theorem realize_sl1F (a : γ) :
    (sl1F a).Realize v ↔ ρs 0 V.sl1 ![(v a).pos] := by
  have key : ∀ f : γ → Fin w.length, (fun i => f (![a] i) : Fin 1 → _) = ![f a] :=
    fun f => funext fun i => by fin_cases i <;> rfl
  exact (realize_svF v 0 V.sl1 ![a]).trans
    (iff_of_eq (congrArg (ρs 0 V.sl1) (key fun x => (v x).pos)))

@[simp] theorem realize_src1F (a b : γ) :
    (src1F a b).Realize v ↔ ρs 0 V.src1 ![(v a).pos, (v b).pos] := by
  have key : ∀ f : γ → Fin w.length, (fun i => f (![a, b] i) : Fin 2 → _) = ![f a, f b] :=
    fun f => funext fun i => by fin_cases i <;> rfl
  exact (realize_svF v 0 V.src1 ![a, b]).trans
    (iff_of_eq (congrArg (ρs 0 V.src1) (key fun x => (v x).pos)))

@[simp] theorem realize_arg1F (a b c d : γ) :
    (arg1F a b c d).Realize v ↔ ρs 0 V.arg1 ![(v a).pos, (v b).pos, (v c).pos, (v d).pos] := by
  have key : ∀ f : γ → Fin w.length, (fun i => f (![a, b, c, d] i) : Fin 4 → _) = ![f a, f b, f c, f d] :=
    fun f => funext fun i => by fin_cases i <;> rfl
  exact (realize_svF v 0 V.arg1 ![a, b, c, d]).trans
    (iff_of_eq (congrArg (ρs 0 V.arg1) (key fun x => (v x).pos)))

@[simp] theorem realize_mqcF (a b c d : γ) :
    (mqcF a b c d).Realize v ↔ ρs 0 V.mqc ![(v a).pos, (v b).pos, (v c).pos, (v d).pos] := by
  have key : ∀ f : γ → Fin w.length, (fun i => f (![a, b, c, d] i) : Fin 4 → _) = ![f a, f b, f c, f d] :=
    fun f => funext fun i => by fin_cases i <;> rfl
  exact (realize_svF v 0 V.mqc ![a, b, c, d]).trans
    (iff_of_eq (congrArg (ρs 0 V.mqc) (key fun x => (v x).pos)))

@[simp] theorem realize_mcqF (a b c d : γ) :
    (mcqF a b c d).Realize v ↔ ρs 0 V.mcq ![(v a).pos, (v b).pos, (v c).pos, (v d).pos] := by
  have key : ∀ f : γ → Fin w.length, (fun i => f (![a, b, c, d] i) : Fin 4 → _) = ![f a, f b, f c, f d] :=
    fun f => funext fun i => by fin_cases i <;> rfl
  exact (realize_svF v 0 V.mcq ![a, b, c, d]).trans
    (iff_of_eq (congrArg (ρs 0 V.mcq) (key fun x => (v x).pos)))

@[simp] theorem realize_fpF (a b c d e : γ) :
    (fpF a b c d e).Realize v ↔ ρs 0 V.fp ![(v a).pos, (v b).pos, (v c).pos, (v d).pos, (v e).pos] := by
  have key : ∀ f : γ → Fin w.length, (fun i => f (![a, b, c, d, e] i) : Fin 5 → _) = ![f a, f b, f c, f d, f e] :=
    fun f => funext fun i => by fin_cases i <;> rfl
  exact (realize_svF v 0 V.fp ![a, b, c, d, e]).trans
    (iff_of_eq (congrArg (ρs 0 V.fp) (key fun x => (v x).pos)))

@[simp] theorem realize_ecF (a b c d : γ) :
    (ecF a b c d).Realize v ↔ ρs 1 V.ec ![(v a).pos, (v b).pos, (v c).pos, (v d).pos] := by
  have key : ∀ f : γ → Fin w.length, (fun i => f (![a, b, c, d] i) : Fin 4 → _) = ![f a, f b, f c, f d] :=
    fun f => funext fun i => by fin_cases i <;> rfl
  exact (realize_svF v 1 V.ec ![a, b, c, d]).trans
    (iff_of_eq (congrArg (ρs 1 V.ec) (key fun x => (v x).pos)))

@[simp] theorem realize_eq2F (a b c d : γ) :
    (eq2F a b c d).Realize v ↔ ρs 1 V.eq2 ![(v a).pos, (v b).pos, (v c).pos, (v d).pos] := by
  have key : ∀ f : γ → Fin w.length, (fun i => f (![a, b, c, d] i) : Fin 4 → _) = ![f a, f b, f c, f d] :=
    fun f => funext fun i => by fin_cases i <;> rfl
  exact (realize_svF v 1 V.eq2 ![a, b, c, d]).trans
    (iff_of_eq (congrArg (ρs 1 V.eq2) (key fun x => (v x).pos)))

@[simp] theorem realize_fnF (a b c d e : γ) :
    (fnF a b c d e).Realize v ↔ ρs 1 V.fn ![(v a).pos, (v b).pos, (v c).pos, (v d).pos, (v e).pos] := by
  have key : ∀ f : γ → Fin w.length, (fun i => f (![a, b, c, d, e] i) : Fin 5 → _) = ![f a, f b, f c, f d, f e] :=
    fun f => funext fun i => by fin_cases i <;> rfl
  exact (realize_svF v 1 V.fn ![a, b, c, d, e]).trans
    (iff_of_eq (congrArg (ρs 1 V.fn) (key fun x => (v x).pos)))

@[simp] theorem realize_del2F (a : γ) :
    (del2F a).Realize v ↔ ρs 1 V.del2 ![(v a).pos] := by
  have key : ∀ f : γ → Fin w.length, (fun i => f (![a] i) : Fin 1 → _) = ![f a] :=
    fun f => funext fun i => by fin_cases i <;> rfl
  exact (realize_svF v 1 V.del2 ![a]).trans
    (iff_of_eq (congrArg (ρs 1 V.del2) (key fun x => (v x).pos)))

@[simp] theorem realize_sl2F (a : γ) :
    (sl2F a).Realize v ↔ ρs 1 V.sl2 ![(v a).pos] := by
  have key : ∀ f : γ → Fin w.length, (fun i => f (![a] i) : Fin 1 → _) = ![f a] :=
    fun f => funext fun i => by fin_cases i <;> rfl
  exact (realize_svF v 1 V.sl2 ![a]).trans
    (iff_of_eq (congrArg (ρs 1 V.sl2) (key fun x => (v x).pos)))

@[simp] theorem realize_src2F (a b : γ) :
    (src2F a b).Realize v ↔ ρs 1 V.src2 ![(v a).pos, (v b).pos] := by
  have key : ∀ f : γ → Fin w.length, (fun i => f (![a, b] i) : Fin 2 → _) = ![f a, f b] :=
    fun f => funext fun i => by fin_cases i <;> rfl
  exact (realize_svF v 1 V.src2 ![a, b]).trans
    (iff_of_eq (congrArg (ρs 1 V.src2) (key fun x => (v x).pos)))

@[simp] theorem realize_arg2F (a b c d : γ) :
    (arg2F a b c d).Realize v ↔ ρs 1 V.arg2 ![(v a).pos, (v b).pos, (v c).pos, (v d).pos] := by
  have key : ∀ f : γ → Fin w.length, (fun i => f (![a, b, c, d] i) : Fin 4 → _) = ![f a, f b, f c, f d] :=
    fun f => funext fun i => by fin_cases i <;> rfl
  exact (realize_svF v 1 V.arg2 ![a, b, c, d]).trans
    (iff_of_eq (congrArg (ρs 1 V.arg2) (key fun x => (v x).pos)))

@[simp] theorem realize_i00F (a b : γ) :
    (i00F a b).Realize v ↔ ρs 1 V.i00 ![(v a).pos, (v b).pos] := by
  have key : ∀ f : γ → Fin w.length, (fun i => f (![a, b] i) : Fin 2 → _) = ![f a, f b] :=
    fun f => funext fun i => by fin_cases i <;> rfl
  exact (realize_svF v 1 V.i00 ![a, b]).trans
    (iff_of_eq (congrArg (ρs 1 V.i00) (key fun x => (v x).pos)))

@[simp] theorem realize_i01F (a b : γ) :
    (i01F a b).Realize v ↔ ρs 1 V.i01 ![(v a).pos, (v b).pos] := by
  have key : ∀ f : γ → Fin w.length, (fun i => f (![a, b] i) : Fin 2 → _) = ![f a, f b] :=
    fun f => funext fun i => by fin_cases i <;> rfl
  exact (realize_svF v 1 V.i01 ![a, b]).trans
    (iff_of_eq (congrArg (ρs 1 V.i01) (key fun x => (v x).pos)))

@[simp] theorem realize_i10F (a b : γ) :
    (i10F a b).Realize v ↔ ρs 1 V.i10 ![(v a).pos, (v b).pos] := by
  have key : ∀ f : γ → Fin w.length, (fun i => f (![a, b] i) : Fin 2 → _) = ![f a, f b] :=
    fun f => funext fun i => by fin_cases i <;> rfl
  exact (realize_svF v 1 V.i10 ![a, b]).trans
    (iff_of_eq (congrArg (ρs 1 V.i10) (key fun x => (v x).pos)))

@[simp] theorem realize_i11F (a b : γ) :
    (i11F a b).Realize v ↔ ρs 1 V.i11 ![(v a).pos, (v b).pos] := by
  have key : ∀ f : γ → Fin w.length, (fun i => f (![a, b] i) : Fin 2 → _) = ![f a, f b] :=
    fun f => funext fun i => by fin_cases i <;> rfl
  exact (realize_svF v 1 V.i11 ![a, b]).trans
    (iff_of_eq (congrArg (ρs 1 V.i11) (key fun x => (v x).pos)))

@[simp] theorem realize_hpF (a b c d e : γ) :
    (hpF a b c d e).Realize v ↔ ρs 1 V.hp ![(v a).pos, (v b).pos, (v c).pos, (v d).pos, (v e).pos] := by
  have key : ∀ f : γ → Fin w.length, (fun i => f (![a, b, c, d, e] i) : Fin 5 → _) = ![f a, f b, f c, f d, f e] :=
    fun f => funext fun i => by fin_cases i <;> rfl
  exact (realize_svF v 1 V.hp ![a, b, c, d, e]).trans
    (iff_of_eq (congrArg (ρs 1 V.hp) (key fun x => (v x).pos)))

@[simp] theorem realize_hnF (a b c d e : γ) :
    (hnF a b c d e).Realize v ↔ ρs 2 V.hn ![(v a).pos, (v b).pos, (v c).pos, (v d).pos, (v e).pos] := by
  have key : ∀ f : γ → Fin w.length, (fun i => f (![a, b, c, d, e] i) : Fin 5 → _) = ![f a, f b, f c, f d, f e] :=
    fun f => funext fun i => by fin_cases i <;> rfl
  exact (realize_svF v 2 V.hn ![a, b, c, d, e]).trans
    (iff_of_eq (congrArg (ρs 2 V.hn) (key fun x => (v x).pos)))

@[simp] theorem realize_emF (a b c d : γ) :
    (emF a b c d).Realize v ↔ ρs 2 V.em ![(v a).pos, (v b).pos, (v c).pos, (v d).pos] := by
  have key : ∀ f : γ → Fin w.length, (fun i => f (![a, b, c, d] i) : Fin 4 → _) = ![f a, f b, f c, f d] :=
    fun f => funext fun i => by fin_cases i <;> rfl
  exact (realize_svF v 2 V.em ![a, b, c, d]).trans
    (iff_of_eq (congrArg (ρs 2 V.em) (key fun x => (v x).pos)))

end RelSem

/-! ### Decoding the rounds -/

section Dec

variable {w : List Spec.Tok} (ρs : Fin 3 → B.Assignment (Fin w.length))

open MK

def d1 : R₁ w where
  off i k := ρs 0 V.off ![i, k]
  ix p k := ρs 0 V.ix ![p, k]
  rc d := ρs 0 V.rc ![d]
  hc t u := ρs 0 V.hc ![t.1, t.2, u.1, u.2]
  del d := ρs 0 V.del1 ![d]
  sl s := ρs 0 V.sl1 ![s]
  src s a := ρs 0 V.src1 ![s, a]
  arg s j t := ρs 0 V.arg1 ![s, j, t.1, t.2]
  mqc t u := ρs 0 V.mqc ![t.1, t.2, u.1, u.2]
  mcq t u := ρs 0 V.mcq ![t.1, t.2, u.1, u.2]
  fp e t u := ρs 0 V.fp ![e, t.1, t.2, u.1, u.2]

def d2 : R₂ w where
  ec t u := ρs 1 V.ec ![t.1, t.2, u.1, u.2]
  eq' t u := ρs 1 V.eq2 ![t.1, t.2, u.1, u.2]
  fn e t u := ρs 1 V.fn ![e, t.1, t.2, u.1, u.2]
  del d := ρs 1 V.del2 ![d]
  sl s := ρs 1 V.sl2 ![s]
  src s a := ρs 1 V.src2 ![s, a]
  arg s j t := ρs 1 V.arg2 ![s, j, t.1, t.2]
  inj x y := match x.1, y.1 with
    | false, false => ρs 1 V.i00 ![x.2, y.2]
    | false, true => ρs 1 V.i01 ![x.2, y.2]
    | true, false => ρs 1 V.i10 ![x.2, y.2]
    | true, true => ρs 1 V.i11 ![x.2, y.2]
  hp e t u := ρs 1 V.hp ![e, t.1, t.2, u.1, u.2]

def d3 : R₃ w where
  hn e t u := ρs 2 V.hn ![e, t.1, t.2, u.1, u.2]
  em t u := ρs 2 V.em ![t.1, t.2, u.1, u.2]

end Dec

/-! ### Positional predicates -/

section Preds

variable {γ : Type}

noncomputable def lvP (P : ℕ → Prop) [DecidablePred P] (x : γ) : K.Formula γ :=
  tokPF (fun t => P t.level) x
def isDF (k : ℕ) (x : γ) : K.Formula γ := tokF (WPos.delim k) x
noncomputable def inF (k : ℕ) (i d : γ) : K.Formula γ :=
  fo%[i, d] ltF⟨i, d⟩ ∧ ∀ j, leF⟨i, j⟩ → ltF⟨j, d⟩ → (lvP (· < k))⟨j⟩
def d1F (x : γ) : K.Formula γ := tokF .digit1 x
noncomputable def numEqF (p p' : γ) : K.Formula γ :=
  fo%[p, p'] (∀ i, ∀ k, (inF 1)⟨i, p⟩ → offF⟨i, k⟩ → d1F⟨i⟩ →
      ∃ i', (inF 1)⟨i', p'⟩ ∧ offF⟨i', k⟩ ∧ d1F⟨i'⟩) ∧
    (∀ i, ∀ k, (inF 1)⟨i, p'⟩ → offF⟨i, k⟩ → d1F⟨i⟩ →
      ∃ i', (inF 1)⟨i', p⟩ ∧ offF⟨i', k⟩ ∧ d1F⟨i'⟩)
noncomputable def tEqF (t₁ t₂ u₁ u₂ : γ) : K.Formula γ :=
  fo%[t₁, t₂, u₁, u₂] (eqF⟨t₁, t₂⟩ ∧ eqF⟨u₁, u₂⟩ ∧ numEqF⟨t₁, u₁⟩) ∨
    (¬ eqF⟨t₁, t₂⟩ ∧ ¬ eqF⟨u₁, u₂⟩ ∧ eqF⟨t₁, u₁⟩ ∧ eqF⟨t₂, u₂⟩)
noncomputable def numInF (p d : γ) : K.Formula γ := fo%[p, d] (isDF 1)⟨p⟩ ∧ (inF 2)⟨p, d⟩
noncomputable def argOfF (j d : γ) : K.Formula γ :=
  fo%[j, d] numInF⟨j, d⟩ ∧ ∃ p, numInF⟨p, d⟩ ∧ ltF⟨p, j⟩
noncomputable def firstNumF (p d : γ) : K.Formula γ :=
  fo%[p, d] numInF⟨p, d⟩ ∧ ∀ p', numInF⟨p', d⟩ → ¬ ltF⟨p', p⟩
noncomputable def zeroSF (d : γ) : K.Formula γ :=
  fo%[d] ∀ p, firstNumF⟨p, d⟩ → ∀ i, (inF 1)⟨i, p⟩ → ¬ d1F⟨i⟩
noncomputable def relEqSF (a b : γ) : K.Formula γ :=
  fo%[a, b] (∃ p, ∃ p', firstNumF⟨p, a⟩ ∧ firstNumF⟨p', b⟩ ∧ numEqF⟨p, p'⟩) ∨ (zeroSF⟨a⟩ ∧ zeroSF⟨b⟩)
noncomputable def arEqSF (a b : γ) : K.Formula γ :=
  fo%[a, b] ∀ k, (∃ j, argOfF⟨j, a⟩ ∧ ixF⟨j, k⟩) ↔ (∃ j', argOfF⟨j', b⟩ ∧ ixF⟨j', k⟩)
noncomputable def symEqSF (a b : γ) : K.Formula γ := fo%[a, b] relEqSF⟨a, b⟩ ∧ arEqSF⟨a, b⟩
noncomputable def argPairSF (a j b j' : γ) : K.Formula γ :=
  fo%[a, j, b, j'] argOfF⟨j, a⟩ ∧ argOfF⟨j', b⟩ ∧ ∃ k, ixF⟨j, k⟩ ∧ ixF⟨j', k⟩

end Preds

section PredSem

variable {w : List Spec.Tok} {ρs : Fin 3 → B.Assignment (Fin w.length)} {γ : Type} (v : γ → KW w ρs)

open WPos MF

@[simp] theorem realize_lvP (P : ℕ → Prop) [DecidablePred P] (x : γ) :
    (lvP P x).Realize v ↔ P (lv w (v x).pos) := by
  simp [lvP, lv]

@[simp] theorem realize_isDF (k : ℕ) (x : γ) : (isDF k x).Realize v ↔ IsD w k (v x).pos := by
  simp [isDF, IsD]

@[simp] theorem realize_inF (k : ℕ) (i d : γ) : (inF k i d).Realize v ↔ In w k (v i).pos (v d).pos := by
  simp only [inF, Formula.realize_inf, realize_all1, Formula.realize_imp, realize_ltF, realize_leF,
    realize_lvP, Sum.elim_inl, Sum.elim_inr]
  rfl

@[simp] theorem realize_d1F (x : γ) : (d1F x).Realize v ↔ D1 (v x).pos := by
  simp [d1F, D1]

@[simp] theorem realize_numEqF (p p' : γ) :
    (numEqF p p').Realize v ↔ NumEqS (d1 ρs).off (v p).pos (v p').pos := by
  simp only [numEqF, Formula.realize_inf, realize_all1, Formula.realize_imp, realize_ex1,
    realize_inF, realize_offF, realize_d1F, Sum.elim_inl, Sum.elim_inr]
  rfl

@[simp] theorem realize_tEqF (t₁ t₂ u₁ u₂ : γ) :
    (tEqF t₁ t₂ u₁ u₂).Realize v ↔ TEq (d1 ρs).off ((v t₁).pos, (v t₂).pos) ((v u₁).pos, (v u₂).pos) := by
  simp only [tEqF, Formula.realize_inf, Formula.realize_sup, Formula.realize_not, realize_eqF,
    realize_numEqF, TEq, ne_eq, Prod.mk.injEq]
  rfl

@[simp] theorem realize_numInF (p d : γ) : (numInF p d).Realize v ↔ NumIn (v p).pos (v d).pos := by
  simp only [numInF, Formula.realize_inf, realize_isDF, realize_inF]; rfl

@[simp] theorem realize_argOfF (j d : γ) : (argOfF j d).Realize v ↔ ArgOf (v j).pos (v d).pos := by
  simp only [argOfF, Formula.realize_inf, realize_ex1, realize_numInF, realize_ltF, Sum.elim_inl,
    Sum.elim_inr]; rfl

@[simp] theorem realize_firstNumF (p d : γ) : (firstNumF p d).Realize v ↔ FirstNum (v p).pos (v d).pos := by
  simp only [firstNumF, Formula.realize_inf, realize_all1, Formula.realize_imp, Formula.realize_not,
    realize_numInF, realize_ltF, Sum.elim_inl, Sum.elim_inr]; rfl

@[simp] theorem realize_zeroSF (d : γ) : (zeroSF d).Realize v ↔ ZeroS (v d).pos := by
  simp only [zeroSF, realize_all1, Formula.realize_imp, Formula.realize_not, realize_firstNumF,
    realize_inF, realize_d1F, Sum.elim_inl, Sum.elim_inr]; rfl

@[simp] theorem realize_relEqSF (a b : γ) :
    (relEqSF a b).Realize v ↔ RelEqS (d1 ρs).off (v a).pos (v b).pos := by
  simp only [relEqSF, Formula.realize_sup, Formula.realize_inf, realize_ex1, realize_firstNumF,
    realize_numEqF, realize_zeroSF, Sum.elim_inl, Sum.elim_inr]; rfl

@[simp] theorem realize_arEqSF (a b : γ) :
    (arEqSF a b).Realize v ↔ ArEqS (d1 ρs).ix (v a).pos (v b).pos := by
  simp only [arEqSF, realize_all1, Formula.realize_iff, realize_ex1, Formula.realize_inf,
    realize_argOfF, realize_ixF, Sum.elim_inl, Sum.elim_inr]; rfl

@[simp] theorem realize_symEqSF (a b : γ) :
    (symEqSF a b).Realize v ↔ SymEqS (d1 ρs).off (d1 ρs).ix (v a).pos (v b).pos := by
  simp only [symEqSF, Formula.realize_inf, realize_relEqSF, realize_arEqSF]; rfl

@[simp] theorem realize_argPairSF (a j b j' : γ) :
    (argPairSF a j b j').Realize v ↔ ArgPairS (d1 ρs).ix (v a).pos (v j).pos (v b).pos (v j').pos := by
  simp only [argPairSF, Formula.realize_inf, realize_ex1, realize_argOfF, realize_ixF,
    Sum.elim_inl, Sum.elim_inr]; rfl

end PredSem

section Preds2

variable {γ : Type}

noncomputable def listInF (d e : γ) : K.Formula γ := fo%[d, e] (isDF 2)⟨d⟩ ∧ (inF 3)⟨d, e⟩
noncomputable def firstListF (d e : γ) : K.Formula γ :=
  fo%[d, e] listInF⟨d, e⟩ ∧ ∀ d', listInF⟨d', e⟩ → ¬ ltF⟨d', d⟩
noncomputable def atomListF (d e : γ) : K.Formula γ :=
  fo%[d, e] listInF⟨d, e⟩ ∧ ∃ d', listInF⟨d', e⟩ ∧ ltF⟨d', d⟩
noncomputable def headOfF (p e : γ) : K.Formula γ :=
  fo%[p, e] ∃ d, firstListF⟨d, e⟩ ∧ numInF⟨p, d⟩
noncomputable def gcF (k : ℕ) (e : γ) : K.Formula γ :=
  match k with
  | 0 => fo%[e] ∀ j, ltF⟨j, e⟩ → ¬ (isDF 4)⟨j⟩
  | 1 => fo%[e] ∃ g₁, ltF⟨g₁, e⟩ ∧ (isDF 4)⟨g₁⟩ ∧ ∀ j, ltF⟨j, e⟩ → (isDF 4)⟨j⟩ → eqF⟨j, g₁⟩
  | 2 => fo%[e] ∃ g₁, ∃ g₂, ltF⟨g₁, e⟩ ∧ (isDF 4)⟨g₁⟩ ∧ ltF⟨g₂, e⟩ ∧ (isDF 4)⟨g₂⟩ ∧
      ¬ eqF⟨g₁, g₂⟩ ∧ ∀ j, ltF⟨j, e⟩ → (isDF 4)⟨j⟩ → eqF⟨j, g₁⟩ ∨ eqF⟨j, g₂⟩
  | _ => fo%[e] ∃ g₁, ∃ g₂, ∃ g₃, ltF⟨g₁, e⟩ ∧ (isDF 4)⟨g₁⟩ ∧ ltF⟨g₂, e⟩ ∧ (isDF 4)⟨g₂⟩ ∧
      ltF⟨g₃, e⟩ ∧ (isDF 4)⟨g₃⟩ ∧ ¬ eqF⟨g₁, g₂⟩ ∧ ¬ eqF⟨g₁, g₃⟩ ∧ ¬ eqF⟨g₂, g₃⟩ ∧
      ∀ j, ltF⟨j, e⟩ → (isDF 4)⟨j⟩ → eqF⟨j, g₁⟩ ∨ eqF⟨j, g₂⟩ ∨ eqF⟨j, g₃⟩
noncomputable def itemOfF (k : ℕ) (e : γ) : K.Formula γ :=
  fo%[e] (isDF 3)⟨e⟩ ∧ (gcF k)⟨e⟩ ∧ ∃ g, ltF⟨e, g⟩ ∧ (isDF 4)⟨g⟩
noncomputable def firstItemOfF (k : ℕ) (e : γ) : K.Formula γ :=
  fo%[e] (itemOfF k)⟨e⟩ ∧ ∀ e', ltF⟨e', e⟩ → (isDF 3)⟨e'⟩ → ¬ (gcF k)⟨e'⟩
noncomputable def headQF (p : γ) : K.Formula γ := fo%[p] ∃ e, (firstItemOfF 0)⟨e⟩ ∧ headOfF⟨p, e⟩
noncomputable def headCF (p : γ) : K.Formula γ := fo%[p] ∃ e, (firstItemOfF 1)⟨e⟩ ∧ headOfF⟨p, e⟩
noncomputable def qAtomF (d : γ) : K.Formula γ := fo%[d] ∃ e, (firstItemOfF 0)⟨e⟩ ∧ atomListF⟨d, e⟩
noncomputable def cAtomF (d : γ) : K.Formula γ := fo%[d] ∃ e, (firstItemOfF 1)⟨e⟩ ∧ atomListF⟨d, e⟩
noncomputable def pItemF (e : γ) : K.Formula γ := itemOfF 2 e
noncomputable def nItemF (e : γ) : K.Formula γ := itemOfF 3 e
noncomputable def symOccF (a : γ) : K.Formula γ :=
  fo%[a] qAtomF⟨a⟩ ∨ ∃ e, (pItemF⟨e⟩ ∨ nItemF⟨e⟩) ∧ atomListF⟨a, e⟩

/-- `k` is the first position. -/
noncomputable def zeroF (k : γ) : K.Formula γ := fo%[k] ∀ m, ¬ ltF⟨m, k⟩
/-- `k` is the successor of `k'`. -/
noncomputable def succF (k' k : γ) : K.Formula γ := fo%[k', k] ltF⟨k', k⟩ ∧ ∀ m, ltF⟨k', m⟩ → ¬ ltF⟨m, k⟩

noncomputable def offPrevF (i' i : γ) : K.Formula γ :=
  fo%[i', i] (lvP (· = 0))⟨i'⟩ ∧ ltF⟨i', i⟩ ∧ (∀ j, leF⟨i', j⟩ → ltF⟨j, i⟩ → ¬ (lvP (· ≠ 0))⟨j⟩) ∧
    ∀ m, ltF⟨i', m⟩ → ltF⟨m, i⟩ → ¬ (lvP (· = 0))⟨m⟩
noncomputable def offStepF (i k : γ) : K.Formula γ :=
  fo%[i, k] (lvP (· = 0))⟨i⟩ ∧ (((¬ ∃ i', offPrevF⟨i', i⟩) ∧ zeroF⟨k⟩) ∨
    ∃ i', ∃ k', offPrevF⟨i', i⟩ ∧ offF⟨i', k'⟩ ∧ succF⟨k', k⟩)
noncomputable def ixPrevF (i' i : γ) : K.Formula γ :=
  fo%[i', i] (isDF 1)⟨i'⟩ ∧ ltF⟨i', i⟩ ∧ (∀ j, leF⟨i', j⟩ → ltF⟨j, i⟩ → ¬ (lvP (2 ≤ ·))⟨j⟩) ∧
    ∀ m, ltF⟨i', m⟩ → ltF⟨m, i⟩ → ¬ (isDF 1)⟨m⟩
noncomputable def ixStepF (i k : γ) : K.Formula γ :=
  fo%[i, k] (isDF 1)⟨i⟩ ∧ (((¬ ∃ i', ixPrevF⟨i', i⟩) ∧ zeroF⟨k⟩) ∨
    ∃ i', ∃ k', ixPrevF⟨i', i⟩ ∧ ixF⟨i', k'⟩ ∧ succF⟨k', k⟩)

end Preds2

section PredSem2

variable {w : List Spec.Tok} {ρs : Fin 3 → B.Assignment (Fin w.length)} {γ : Type} (v : γ → KW w ρs)

open WPos MF MK MP

@[simp] theorem realize_listInF (d e : γ) : (listInF d e).Realize v ↔ ListIn (v d).pos (v e).pos := by
  simp only [listInF, Formula.realize_inf, realize_isDF, realize_inF]; rfl
@[simp] theorem realize_firstListF (d e : γ) : (firstListF d e).Realize v ↔ FirstList (v d).pos (v e).pos := by
  simp only [firstListF, Formula.realize_inf, realize_all1, Formula.realize_imp, Formula.realize_not,
    realize_listInF, realize_ltF, Sum.elim_inl, Sum.elim_inr]; rfl
@[simp] theorem realize_atomListF (d e : γ) : (atomListF d e).Realize v ↔ AtomList (v d).pos (v e).pos := by
  simp only [atomListF, Formula.realize_inf, realize_ex1, realize_listInF, realize_ltF, Sum.elim_inl,
    Sum.elim_inr]; rfl
@[simp] theorem realize_headOfF (p e : γ) : (headOfF p e).Realize v ↔ HeadOf (v p).pos (v e).pos := by
  simp only [headOfF, realize_ex1, Formula.realize_inf, realize_firstListF, realize_numInF,
    Sum.elim_inl, Sum.elim_inr]; rfl

@[simp] theorem realize_gcF (k : ℕ) (e : γ) : (gcF k e).Realize v ↔ GC (v e).pos k := by
  rcases k with _ | _ | _ | k
  · simp only [gcF, realize_all1, Formula.realize_imp, Formula.realize_not, realize_ltF, realize_isDF,
      Sum.elim_inl, Sum.elim_inr]; rfl
  · simp only [gcF, realize_all1, realize_ex1, Formula.realize_inf, Formula.realize_imp,
      realize_ltF, realize_isDF, realize_eqF, Sum.elim_inl, Sum.elim_inr]; rfl
  · simp only [gcF, realize_all1, realize_ex1, Formula.realize_inf, Formula.realize_imp,
      Formula.realize_not, Formula.realize_sup, realize_ltF, realize_isDF, realize_eqF, Sum.elim_inl,
      Sum.elim_inr]; rfl
  · simp only [gcF, realize_all1, realize_ex1, Formula.realize_inf, Formula.realize_imp,
      Formula.realize_not, Formula.realize_sup, realize_ltF, realize_isDF, realize_eqF, Sum.elim_inl,
      Sum.elim_inr]; rfl

@[simp] theorem realize_itemOfF (k : ℕ) (e : γ) : (itemOfF k e).Realize v ↔ ItemOf k (v e).pos := by
  simp only [itemOfF, Formula.realize_inf, realize_isDF, realize_gcF, realize_ex1, realize_ltF,
    Sum.elim_inl, Sum.elim_inr]; rfl
@[simp] theorem realize_firstItemOfF (k : ℕ) (e : γ) :
    (firstItemOfF k e).Realize v ↔ FirstItemOf k (v e).pos := by
  simp only [firstItemOfF, Formula.realize_inf, realize_itemOfF, realize_all1, Formula.realize_imp,
    Formula.realize_not, realize_ltF, realize_isDF, realize_gcF, Sum.elim_inl, Sum.elim_inr]; rfl
@[simp] theorem realize_headQF (p : γ) : (headQF p).Realize v ↔ HeadQ (v p).pos := by
  simp only [headQF, realize_ex1, Formula.realize_inf, realize_firstItemOfF, realize_headOfF,
    Sum.elim_inl, Sum.elim_inr]; rfl
@[simp] theorem realize_headCF (p : γ) : (headCF p).Realize v ↔ HeadC (v p).pos := by
  simp only [headCF, realize_ex1, Formula.realize_inf, realize_firstItemOfF, realize_headOfF,
    Sum.elim_inl, Sum.elim_inr]; rfl
@[simp] theorem realize_qAtomF (d : γ) : (qAtomF d).Realize v ↔ QAtom (v d).pos := by
  simp only [qAtomF, realize_ex1, Formula.realize_inf, realize_firstItemOfF, realize_atomListF,
    Sum.elim_inl, Sum.elim_inr]; rfl
@[simp] theorem realize_cAtomF (d : γ) : (cAtomF d).Realize v ↔ CAtom (v d).pos := by
  simp only [cAtomF, realize_ex1, Formula.realize_inf, realize_firstItemOfF, realize_atomListF,
    Sum.elim_inl, Sum.elim_inr]; rfl
@[simp] theorem realize_pItemF (e : γ) : (pItemF e).Realize v ↔ PItem (v e).pos := by
  simp only [pItemF, realize_itemOfF]; rfl
@[simp] theorem realize_nItemF (e : γ) : (nItemF e).Realize v ↔ NItem (v e).pos := by
  simp only [nItemF, realize_itemOfF]; rfl
@[simp] theorem realize_symOccF (a : γ) : (symOccF a).Realize v ↔ SymOcc (v a).pos := by
  simp only [symOccF, Formula.realize_sup, realize_qAtomF, realize_ex1, Formula.realize_inf,
    realize_pItemF, realize_nItemF, realize_atomListF, Sum.elim_inl, Sum.elim_inr]; rfl

theorem zero_iff (k : Fin w.length) : (∀ m : Fin w.length, ¬ m < k) ↔ (k : ℕ) = 0 := by
  constructor
  · intro h; by_contra hne
    exact h ⟨0, by omega⟩ (by rw [Fin.lt_def]; simp; omega)
  · intro h m hm; rw [Fin.lt_def] at hm; omega

theorem succ_iff (k' k : Fin w.length) :
    (k' < k ∧ ∀ m : Fin w.length, k' < m → ¬ m < k) ↔ (k : ℕ) = k' + 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [Fin.lt_def] at h1
    by_contra hne
    exact h2 ⟨k' + 1, by omega⟩ (by rw [Fin.lt_def]; simp) (by rw [Fin.lt_def]; simp; omega)
  · intro h
    refine ⟨by rw [Fin.lt_def]; omega, fun m h1 h2 => ?_⟩
    rw [Fin.lt_def] at h1 h2; omega

@[simp] theorem realize_zeroF (k : γ) : (zeroF k).Realize v ↔ ((v k).pos : ℕ) = 0 := by
  simp only [zeroF, realize_all1, Formula.realize_not, realize_ltF, Sum.elim_inl, Sum.elim_inr]
  exact zero_iff _

@[simp] theorem realize_succF (k' k : γ) : (succF k' k).Realize v ↔ ((v k).pos : ℕ) = (v k').pos + 1 := by
  simp only [succF, Formula.realize_inf, realize_all1, Formula.realize_imp, Formula.realize_not,
    realize_ltF, Sum.elim_inl, Sum.elim_inr]
  exact succ_iff _ _

@[simp] theorem realize_offStepF (i k : γ) :
    (offStepF i k).Realize v ↔ IdxStep (fun i => lv w i = 0) (fun i => lv w i ≠ 0) (d1 ρs).off
      (v i).pos (v k).pos := by
  simp only [offStepF, offPrevF, Formula.realize_inf, Formula.realize_sup, Formula.realize_not,
    realize_ex1, realize_all1, Formula.realize_imp, realize_lvP, realize_ltF, realize_leF,
    realize_zeroF, realize_succF, realize_offF, Sum.elim_inl, Sum.elim_inr]
  rfl

@[simp] theorem realize_ixStepF (i k : γ) :
    (ixStepF i k).Realize v ↔ IdxStep (fun p => IsD w 1 p) (fun j => 2 ≤ lv w j) (d1 ρs).ix
      (v i).pos (v k).pos := by
  simp only [ixStepF, ixPrevF, Formula.realize_inf, Formula.realize_sup, Formula.realize_not,
    realize_ex1, realize_all1, Formula.realize_imp, realize_lvP, realize_isDF, realize_ltF,
    realize_leF, realize_zeroF, realize_succF, realize_ixF, Sum.elim_inl, Sum.elim_inr]
  rfl

end PredSem2

/-! ### Families and homomorphisms -/

/-- A family of atoms, as formula builders with a parameter `e`. -/
structure FamB where
  mem : {γ : Type} → γ → γ → K.Formula γ
  src : {γ : Type} → γ → γ → γ → K.Formula γ
  trm : {γ : Type} → γ → γ → γ → γ → γ → K.Formula γ

/-- A finite conjunction over a list. -/
def lAll {β : Type _} {γ : Type} (l : List β) (f : β → K.Formula γ) : K.Formula γ := l.foldr (fun b φ => f b ⊓ φ) ⊤
/-- A finite disjunction over a list. -/
def lAny {β : Type _} {γ : Type} (l : List β) (f : β → K.Formula γ) : K.Formula γ := l.foldr (fun b φ => f b ⊔ φ) ⊥

section Fams

variable {γ : Type}

noncomputable def matchOneF (F G : FamB) (M : {γ : Type} → γ → γ → γ → γ → γ → K.Formula γ)
    (e s a : γ) : K.Formula γ :=
  fo%[e, s, a] ∃ s', ∃ a', (G.mem)⟨e, s'⟩ ∧ (G.src)⟨e, s', a'⟩ ∧ symEqSF⟨a, a'⟩ ∧
    ∀ j, ∀ j', argPairSF⟨a, j, a', j'⟩ → ∀ t₁, ∀ t₂, (F.trm)⟨e, s, j, t₁, t₂⟩ →
      ∃ t₁', ∃ t₂', (G.trm)⟨e, s', j', t₁', t₂'⟩ ∧ ∃ u₁, ∃ u₂, M⟨e, t₁, t₂, u₁, u₂⟩ ∧
        tEqF⟨u₁, u₂, t₁', t₂'⟩
noncomputable def anyMatchF (F : FamB) (Gs : List FamB)
    (M : {γ : Type} → γ → γ → γ → γ → γ → K.Formula γ) (e s a : γ) : K.Formula γ :=
  lAny Gs fun G => matchOneF F G M e s a
noncomputable def atomOneF (F : FamB) (Gs : List FamB)
    (M : {γ : Type} → γ → γ → γ → γ → γ → K.Formula γ) (e : γ) : K.Formula γ :=
  fo%[e] ∀ s, (F.mem)⟨e, s⟩ → ∀ a, (F.src)⟨e, s, a⟩ → (anyMatchF F Gs M)⟨e, s, a⟩
noncomputable def funcF (M : {γ : Type} → γ → γ → γ → γ → γ → K.Formula γ) (e : γ) : K.Formula γ :=
  fo%[e] ∀ t₁, ∀ t₂, ∀ u₁, ∀ u₂, ∀ t₁', ∀ t₂', ∀ u₁', ∀ u₂', M⟨e, t₁, t₂, u₁, u₂⟩ →
    M⟨e, t₁', t₂', u₁', u₂'⟩ → tEqF⟨t₁, t₂, t₁', t₂'⟩ → tEqF⟨u₁, u₂, u₁', u₂'⟩
noncomputable def headLenF (hs ht : {γ : Type} → γ → γ → K.Formula γ) (e : γ) : K.Formula γ :=
  fo%[e] ∀ k, (∃ p, hs⟨e, p⟩ ∧ ixF⟨p, k⟩) ↔ (∃ p', ht⟨e, p'⟩ ∧ ixF⟨p', k⟩)
noncomputable def headPairF (hs ht : {γ : Type} → γ → γ → K.Formula γ)
    (M : {γ : Type} → γ → γ → γ → γ → γ → K.Formula γ) (e : γ) : K.Formula γ :=
  fo%[e] ∀ p, ∀ p', hs⟨e, p⟩ → ht⟨e, p'⟩ → (∃ k, ixF⟨p, k⟩ ∧ ixF⟨p', k⟩) →
    ∃ u₁, ∃ u₂, M⟨e, p, p, u₁, u₂⟩ ∧ tEqF⟨u₁, u₂, p', p'⟩
/-- **The homomorphism condition.** -/
noncomputable def homSF (Fs Gs : List FamB) (hs ht : {γ : Type} → γ → γ → K.Formula γ)
    (M : {γ : Type} → γ → γ → γ → γ → γ → K.Formula γ) (e : γ) : K.Formula γ :=
  funcF M e ⊓ (lAll Fs fun F => atomOneF F Gs M e) ⊓ headLenF hs ht e ⊓ headPairF hs ht M e

noncomputable def surjAnyF (Fs : List FamB) (M : {γ : Type} → γ → γ → γ → γ → γ → K.Formula γ)
    (e t₁ t₂ : γ) : K.Formula γ :=
  lAny Fs fun F' => fo%[e, t₁, t₂] ∃ s', ∃ a', ∃ j', ∃ t₁', ∃ t₂', ∃ u₁, ∃ u₂,
    (F'.mem)⟨e, s'⟩ ∧ (F'.src)⟨e, s', a'⟩ ∧ argOfF⟨j', a'⟩ ∧ (F'.trm)⟨e, s', j', t₁', t₂'⟩ ∧
    M⟨e, t₁', t₂', u₁, u₂⟩ ∧ tEqF⟨u₁, u₂, t₁, t₂⟩
/-- **Surjectivity.** -/
noncomputable def surjF (Fs : List FamB) (M : {γ : Type} → γ → γ → γ → γ → γ → K.Formula γ)
    (e : γ) : K.Formula γ :=
  lAll Fs fun F => fo%[e] ∀ s, ∀ a, ∀ j, ∀ t₁, ∀ t₂, (F.mem)⟨e, s⟩ → (F.src)⟨e, s, a⟩ →
    argOfF⟨j, a⟩ → (F.trm)⟨e, s, j, t₁, t₂⟩ → (surjAnyF Fs M)⟨e, t₁, t₂⟩

end Fams

section FamSem

variable {w : List Spec.Tok} {ρs : Fin 3 → B.Assignment (Fin w.length)}

open WPos MF MK

theorem realize_lAll {β : Type _} {γ : Type} (v : γ → KW w ρs) (l : List β) (f : β → K.Formula γ) :
    (lAll l f).Realize v ↔ ∀ b ∈ l, (f b).Realize v := by
  induction l with
  | nil => simp [lAll]
  | cons b l ih => simp only [lAll, List.foldr_cons] at ih ⊢; simp [ih]

theorem realize_lAny {β : Type _} {γ : Type} (v : γ → KW w ρs) (l : List β) (f : β → K.Formula γ) :
    (lAny l f).Realize v ↔ ∃ b ∈ l, (f b).Realize v := by
  induction l with
  | nil => simp [lAny]
  | cons b l ih => simp only [lAny, List.foldr_cons] at ih ⊢; simp [ih]

/-- The meaning of a family builder. -/
def FamB.Sem (F : FamB) (S : Fin w.length → Fam w) (ρs : Fin 3 → B.Assignment (Fin w.length)) : Prop :=
  (∀ (γ : Type) (v : γ → KW w ρs) (e s : γ), (F.mem e s).Realize v ↔ (S (v e).pos).mem (v s).pos) ∧
  (∀ (γ : Type) (v : γ → KW w ρs) (e s a : γ),
    (F.src e s a).Realize v ↔ (S (v e).pos).src (v s).pos (v a).pos) ∧
  (∀ (γ : Type) (v : γ → KW w ρs) (e s j t₁ t₂ : γ),
    (F.trm e s j t₁ t₂).Realize v ↔ (S (v e).pos).trm (v s).pos (v j).pos ((v t₁).pos, (v t₂).pos))

/-- The meaning of a head builder. -/
def HdSem (hs : {γ : Type} → γ → γ → K.Formula γ) (S : Fin w.length → Fin w.length → Prop)
    (ρs : Fin 3 → B.Assignment (Fin w.length)) : Prop :=
  ∀ (γ : Type) (v : γ → KW w ρs) (e p : γ), (hs e p).Realize v ↔ S (v e).pos (v p).pos

/-- The meaning of a map builder. -/
def MSem (M : {γ : Type} → γ → γ → γ → γ → γ → K.Formula γ)
    (S : Fin w.length → MS.Tm w → MS.Tm w → Prop) (ρs : Fin 3 → B.Assignment (Fin w.length)) : Prop :=
  ∀ (γ : Type) (v : γ → KW w ρs) (e t₁ t₂ u₁ u₂ : γ),
    (M e t₁ t₂ u₁ u₂).Realize v ↔ S (v e).pos ((v t₁).pos, (v t₂).pos) ((v u₁).pos, (v u₂).pos)

theorem exists_mem_map' {α β : Type _} (l : List α) (f : α → β) (P : β → Prop) :
    (∃ x ∈ l.map f, P x) ↔ ∃ x ∈ l, P (f x) := by simp

variable {M : {γ : Type} → γ → γ → γ → γ → γ → K.Formula γ}
  {MS : Fin w.length → MS.Tm w → MS.Tm w → Prop}

/-- A family builder with its meaning. -/
abbrev FS (w : List Spec.Tok) := FamB × (Fin w.length → Fam w)

theorem realize_matchOneF {F G : FS w} (hF : F.1.Sem F.2 ρs) (hG : G.1.Sem G.2 ρs) (hM : MSem M MS ρs)
    {γ : Type} (v : γ → KW w ρs) (e s a : γ) :
    (matchOneF F.1 G.1 M e s a).Realize v ↔
      ∃ s' a', (G.2 (v e).pos).mem s' ∧ (G.2 (v e).pos).src s' a' ∧
        SymEqS (d1 ρs).off (d1 ρs).ix (v a).pos a' ∧
        ∀ j j', ArgPairS (d1 ρs).ix (v a).pos j a' j' → ∀ t, (F.2 (v e).pos).trm (v s).pos j t →
          ∃ t', (G.2 (v e).pos).trm s' j' t' ∧ ∃ u, MS (v e).pos t u ∧ TEq (d1 ρs).off u t' := by
  unfold MSem at hM
  simp only [matchOneF, realize_ex1, Formula.realize_inf, realize_all1, Formula.realize_imp,
    hF.1, hF.2.1, hF.2.2, hG.1, hG.2.1, hG.2.2, hM, realize_symEqSF, realize_argPairSF, realize_tEqF,
    Sum.elim_inl, Sum.elim_inr, Prod.forall, Prod.exists]
  rfl

theorem realize_atomOneF {F : FS w} {Gs : List (FS w)} (hF : F.1.Sem F.2 ρs)
    (hGs : ∀ G ∈ Gs, G.1.Sem G.2 ρs) (hM : MSem M MS ρs) {γ : Type} (v : γ → KW w ρs) (e : γ) :
    (atomOneF F.1 (Gs.map Prod.fst) M e).Realize v ↔
      ∀ s, (F.2 (v e).pos).mem s → ∀ a, (F.2 (v e).pos).src s a →
        ∃ G ∈ Gs.map (fun G => G.2 (v e).pos), ∃ s' a', G.mem s' ∧ G.src s' a' ∧
          SymEqS (d1 ρs).off (d1 ρs).ix a a' ∧
          ∀ j j', ArgPairS (d1 ρs).ix a j a' j' → ∀ t, (F.2 (v e).pos).trm s j t →
            ∃ t', G.trm s' j' t' ∧ ∃ u, MS (v e).pos t u ∧ TEq (d1 ρs).off u t' := by
  simp only [atomOneF, realize_all1, Formula.realize_imp, hF.1, hF.2.1, Sum.elim_inl, Sum.elim_inr]
  refine forall_congr' fun s => imp_congr_right fun _ => forall_congr' fun a => imp_congr_right fun _ => ?_
  rw [anyMatchF, realize_lAny, exists_mem_map', exists_mem_map']
  refine exists_congr fun G => and_congr_right fun hG => ?_
  exact realize_matchOneF (hF := hF) (hGs G hG) hM _ _ _ _

theorem realize_funcF (hM : MSem M MS ρs) {γ : Type} (v : γ → KW w ρs) (e : γ) :
    (funcF M e).Realize v ↔ ∀ t u t' u', MS (v e).pos t u → MS (v e).pos t' u' →
      TEq (d1 ρs).off t t' → TEq (d1 ρs).off u u' := by
  unfold MSem at hM
  simp only [funcF, realize_all1, Formula.realize_imp, hM, realize_tEqF, Sum.elim_inl, Sum.elim_inr,
    Prod.forall]
  rfl

theorem realize_headLenF {hs ht : {γ : Type} → γ → γ → K.Formula γ} {hsS htS : Fin w.length → Fin w.length → Prop}
    (hhs : HdSem hs hsS ρs) (hht : HdSem ht htS ρs) {γ : Type} (v : γ → KW w ρs) (e : γ) :
    (headLenF hs ht e).Realize v ↔ ∀ k, (∃ p, hsS (v e).pos p ∧ (d1 ρs).ix p k) ↔
      (∃ p', htS (v e).pos p' ∧ (d1 ρs).ix p' k) := by
  unfold HdSem at hhs hht
  simp only [headLenF, realize_all1, Formula.realize_iff, realize_ex1, Formula.realize_inf, hhs, hht,
    realize_ixF, Sum.elim_inl, Sum.elim_inr]
  rfl

theorem realize_headPairF {hs ht : {γ : Type} → γ → γ → K.Formula γ}
    {hsS htS : Fin w.length → Fin w.length → Prop}
    (hhs : HdSem hs hsS ρs) (hht : HdSem ht htS ρs) (hM : MSem M MS ρs) {γ : Type} (v : γ → KW w ρs)
    (e : γ) :
    (headPairF hs ht M e).Realize v ↔ ∀ p p', hsS (v e).pos p → htS (v e).pos p' →
      (∃ k, (d1 ρs).ix p k ∧ (d1 ρs).ix p' k) → ∃ u, MS (v e).pos (p, p) u ∧ TEq (d1 ρs).off u (p', p') := by
  unfold HdSem at hhs hht
  unfold MSem at hM
  simp only [headPairF, realize_all1, Formula.realize_imp, realize_ex1, Formula.realize_inf, hhs, hht,
    hM, realize_ixF, realize_tEqF, Sum.elim_inl, Sum.elim_inr, Prod.exists]
  rfl

/-- **The homomorphism formula.** -/
theorem realize_homSF {Fs Gs : List (FS w)} (hFs : ∀ F ∈ Fs, F.1.Sem F.2 ρs)
    (hGs : ∀ G ∈ Gs, G.1.Sem G.2 ρs) {hs ht : {γ : Type} → γ → γ → K.Formula γ}
    {hsS htS : Fin w.length → Fin w.length → Prop}
    (hhs : HdSem hs hsS ρs) (hht : HdSem ht htS ρs) (hM : MSem M MS ρs) {γ : Type} (v : γ → KW w ρs)
    (e : γ) :
    (homSF (Fs.map Prod.fst) (Gs.map Prod.fst) hs ht M e).Realize v ↔
      HomS (d1 ρs).off (d1 ρs).ix (Fs.map fun F => F.2 (v e).pos) (Gs.map fun G => G.2 (v e).pos)
        (hsS (v e).pos) (htS (v e).pos) (MS (v e).pos) := by
  simp only [homSF, Formula.realize_inf, realize_funcF hM, realize_headLenF hhs hht,
    realize_headPairF hhs hht hM, realize_lAll, HomS, and_assoc]
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  rw [List.forall_mem_map, List.forall_mem_map]
  exact forall_congr' fun F => imp_congr_right fun hF => realize_atomOneF (hFs F hF) hGs hM v e

/-- **The surjectivity formula.** -/
theorem realize_surjF {Fs : List (FS w)} (hFs : ∀ F ∈ Fs, F.1.Sem F.2 ρs) (hM : MSem M MS ρs)
    {γ : Type} (v : γ → KW w ρs) (e : γ) :
    (surjF (Fs.map Prod.fst) M e).Realize v ↔
      Surj (d1 ρs).off (Fs.map fun F => F.2 (v e).pos) (MS (v e).pos) := by
  simp only [surjF, realize_lAll, Surj, List.forall_mem_map]
  refine forall_congr' fun F => imp_congr_right fun hF => ?_
  simp only [realize_all1, Formula.realize_imp, (hFs F hF).1, (hFs F hF).2.1, (hFs F hF).2.2,
    realize_argOfF, Sum.elim_inl, Sum.elim_inr, Prod.forall]
  refine forall_congr' fun s => forall_congr' fun a => forall_congr' fun j => forall_congr' fun t₁ =>
    forall_congr' fun t₂ => imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
      imp_congr_right fun _ => ?_
  rw [surjAnyF, realize_lAny, exists_mem_map', exists_mem_map']
  refine exists_congr fun F' => and_congr_right fun hF' => ?_
  unfold MSem at hM
  simp only [realize_ex1, Formula.realize_inf, (hFs F' hF').1, (hFs F' hF').2.1, (hFs F' hF').2.2,
    realize_argOfF, hM, realize_tEqF, Sum.elim_inl, Sum.elim_inr, Prod.exists]
  rfl

end FamSem

/-! ### Concrete families -/

/-- A diagonal family. -/
def diagFB (A : {γ : Type} → γ → γ → K.Formula γ) : FamB :=
  ⟨A, fun _ s a => eqF a s, fun _ _ j t₁ t₂ => eqF t₁ j ⊓ eqF t₂ j⟩

/-- The slots of a round. -/
def slot1 : FamB := ⟨fun _ s => sl1F s, fun _ s a => src1F s a, fun _ s j t₁ t₂ => arg1F s j t₁ t₂⟩
def slot2 : FamB := ⟨fun _ s => sl2F s, fun _ s a => src2F s a, fun _ s j t₁ t₂ => arg2F s j t₁ t₂⟩

section Conc

variable {w : List Spec.Tok} {ρs : Fin 3 → B.Assignment (Fin w.length)}

open MK MF WPos

theorem diagFB_sem {A : {γ : Type} → γ → γ → K.Formula γ} {AS : Fin w.length → Fin w.length → Prop}
    (hA : HdSem A AS ρs) : (diagFB A).Sem (fun e => diagFam (AS e)) ρs := by
  refine ⟨fun γ v e s => hA γ v e s, fun γ v e s a => ?_, fun γ v e s j t₁ t₂ => ?_⟩
  · simp only [diagFB, realize_eqF]; rfl
  · simp only [diagFB, Formula.realize_inf, realize_eqF, diagFam, Prod.mk.injEq]; rfl

theorem slot1_sem : slot1.Sem (fun _ => (⟨(d1 ρs).sl, (d1 ρs).src, (d1 ρs).arg⟩ : Fam w)) ρs :=
  ⟨fun γ v e s => by simp only [slot1, realize_sl1F]; rfl,
   fun γ v e s a => by simp only [slot1, realize_src1F]; rfl,
   fun γ v e s j t₁ t₂ => by simp only [slot1, realize_arg1F]; rfl⟩

theorem slot2_sem : slot2.Sem (fun _ => (⟨(d2 ρs).sl, (d2 ρs).src, (d2 ρs).arg⟩ : Fam w)) ρs :=
  ⟨fun γ v e s => by simp only [slot2, realize_sl2F]; rfl,
   fun γ v e s a => by simp only [slot2, realize_src2F]; rfl,
   fun γ v e s j t₁ t₂ => by simp only [slot2, realize_arg2F]; rfl⟩

end Conc

/-! ### Representations, safety, injections -/

section Rep

variable {γ : Type}

noncomputable def repOKF (delB slB : {γ : Type} → γ → K.Formula γ) (srcB : {γ : Type} → γ → γ → K.Formula γ)
    (argB : {γ : Type} → γ → γ → γ → γ → K.Formula γ) : K.Formula γ :=
  fo% (∀ d, delB⟨d⟩ → rcF⟨d⟩) ∧ (∀ s, slB⟨s⟩ → ∃ a, srcB⟨s, a⟩) ∧
    (∀ s, ∀ a, ∀ a', srcB⟨s, a⟩ → srcB⟨s, a'⟩ → eqF⟨a, a'⟩) ∧
    (∀ s, ∀ a, srcB⟨s, a⟩ → slB⟨s⟩ ∧ symOccF⟨a⟩) ∧
    (∀ s, ∀ a, ∀ j, slB⟨s⟩ → srcB⟨s, a⟩ → argOfF⟨j, a⟩ → ∃ t₁, ∃ t₂, argB⟨s, j, t₁, t₂⟩) ∧
    (∀ s, ∀ j, ∀ t₁, ∀ t₂, ∀ t₁', ∀ t₂', argB⟨s, j, t₁, t₂⟩ → argB⟨s, j, t₁', t₂'⟩ →
      eqF⟨t₁, t₁'⟩ ∧ eqF⟨t₂, t₂'⟩)

noncomputable def safeF : K.Formula γ :=
  fo% ∀ p, headQF⟨p⟩ → (∃ d, ∃ j, (rcF⟨d⟩ ∧ ¬ del2F⟨d⟩) ∧ argOfF⟨j, d⟩ ∧ numEqF⟨j, p⟩) ∨
    ∃ s, ∃ a, ∃ j, ∃ t₁, ∃ t₂, sl2F⟨s⟩ ∧ src2F⟨s, a⟩ ∧ argOfF⟨j, a⟩ ∧ arg2F⟨s, j, t₁, t₂⟩ ∧
      tEqF⟨t₁, t₂, p, p⟩

/-- The tagged domains. -/
def domB (b : Bool) (p : γ) : K.Formula γ := if b then sl2F p else del2F p
def codB (b : Bool) (p : γ) : K.Formula γ := if b then sl1F p else del1F p
/-- The tagged injection. -/
def injB (b b' : Bool) (p q : γ) : K.Formula γ :=
  match b, b' with
  | false, false => i00F p q
  | false, true => i01F p q
  | true, false => i10F p q
  | true, true => i11F p q
/-- Equality of tagged positions. -/
def teqB (b b' : Bool) (p q : γ) : K.Formula γ := if b = b' then eqF p q else ⊥

noncomputable def injOKF : K.Formula γ :=
  fo% (⋀ b : Bool, ∀ p, (domB b)⟨p⟩ → ⋁ b' : Bool, ∃ q, (codB b')⟨q⟩ ∧ (injB b b')⟨p, q⟩) ∧
    (⋀ b : Bool, ∀ p, ⋀ b' : Bool, ∀ q, ⋀ b'' : Bool, ∀ q', (domB b)⟨p⟩ → (codB b')⟨q⟩ →
      (codB b'')⟨q'⟩ → (injB b b')⟨p, q⟩ → (injB b b'')⟨p, q'⟩ → (teqB b' b'')⟨q, q'⟩) ∧
    (⋀ b : Bool, ∀ p, ⋀ b' : Bool, ∀ p', ⋀ b'' : Bool, ∀ q, (domB b)⟨p⟩ → (domB b')⟨p'⟩ →
      (codB b'')⟨q⟩ → (injB b b'')⟨p, q⟩ → (injB b' b'')⟨p', q⟩ → (teqB b b')⟨p, p'⟩) ∧
    (⋁ b' : Bool, ∃ q, (codB b')⟨q⟩ ∧ ⋀ b : Bool, ∀ p, (domB b)⟨p⟩ → ¬ (injB b b')⟨p, q⟩)

end Rep

section RepSem

variable {w : List Spec.Tok} {ρs : Fin 3 → B.Assignment (Fin w.length)} {γ : Type} (v : γ → KW w ρs)

open MK MF WPos

theorem realize_repOKF1 :
    (repOKF (fun s => del1F s) (fun s => sl1F s) (fun s a => src1F s a) (fun s j t₁ t₂ => arg1F s j t₁ t₂)).Realize v ↔
      RepOK (d1 ρs).rc (d1 ρs).del (d1 ρs).sl (d1 ρs).src (d1 ρs).arg := by
  simp only [repOKF, Formula.realize_inf, realize_all1, realize_ex1, Formula.realize_imp,
    realize_del1F, realize_rcF, realize_sl1F, realize_src1F, realize_eqF, realize_symOccF,
    realize_argOfF, realize_arg1F, Sum.elim_inl, Sum.elim_inr, RepOK, Prod.forall, Prod.exists,
    Prod.mk.injEq]
  rfl

theorem realize_repOKF2 :
    (repOKF (fun s => del2F s) (fun s => sl2F s) (fun s a => src2F s a) (fun s j t₁ t₂ => arg2F s j t₁ t₂)).Realize v ↔
      RepOK (d1 ρs).rc (d2 ρs).del (d2 ρs).sl (d2 ρs).src (d2 ρs).arg := by
  simp only [repOKF, Formula.realize_inf, realize_all1, realize_ex1, Formula.realize_imp,
    realize_del2F, realize_rcF, realize_sl2F, realize_src2F, realize_eqF, realize_symOccF,
    realize_argOfF, realize_arg2F, Sum.elim_inl, Sum.elim_inr, RepOK, Prod.forall, Prod.exists,
    Prod.mk.injEq]
  rfl

theorem realize_safeF :
    (safeF : K.Formula γ).Realize v ↔ Safe (d1 ρs).off (d1 ρs).rc (d2 ρs).del (d2 ρs).sl (d2 ρs).src
      (d2 ρs).arg := by
  simp only [safeF, Safe, realize_all1, Formula.realize_imp, realize_headQF, Formula.realize_sup,
    realize_ex1, Formula.realize_inf, Formula.realize_not, realize_rcF, realize_del2F, realize_argOfF,
    realize_numEqF, realize_sl2F, realize_src2F, realize_arg2F, realize_tEqF, Sum.elim_inl,
    Sum.elim_inr, Prod.exists]
  rfl

theorem realize_domB (b : Bool) (p : γ) :
    (domB b p).Realize v ↔ tagged (d2 ρs).del (d2 ρs).sl (b, (v p).pos) := by
  cases b <;> simp [domB, tagged] <;> rfl

theorem realize_codB (b : Bool) (p : γ) :
    (codB b p).Realize v ↔ tagged (d1 ρs).del (d1 ρs).sl (b, (v p).pos) := by
  cases b <;> simp [codB, tagged] <;> rfl

theorem realize_injB (b b' : Bool) (p q : γ) :
    (injB b b' p q).Realize v ↔ (d2 ρs).inj (b, (v p).pos) (b', (v q).pos) := by
  cases b <;> cases b' <;> simp [injB, d2]

theorem realize_teqB (b b' : Bool) (p q : γ) :
    (teqB b b' p q).Realize v ↔ ((b, (v p).pos) : Bool × Fin w.length) = (b', (v q).pos) := by
  unfold teqB
  split_ifs with h
  · subst h
    simp only [realize_eqF]
    exact ⟨fun h => by rw [h], fun h => (Prod.ext_iff.mp h).2⟩
  · simp [h]

theorem realize_injOKF :
    (injOKF : K.Formula γ).Realize v ↔
      InjOK (tagged (d2 ρs).del (d2 ρs).sl) (tagged (d1 ρs).del (d1 ρs).sl) (d2 ρs).inj := by
  simp only [injOKF, InjOK, Formula.realize_inf, Formula.realize_iInf, Formula.realize_iSup,
    realize_all1, realize_ex1, Formula.realize_imp, Formula.realize_not, realize_domB, realize_codB,
    realize_injB, realize_teqB, Sum.elim_inl, Sum.elim_inr, Prod.forall, Prod.exists]
  rfl

end RepSem

/-! ### The families of the kernel -/

noncomputable def cFB : List FamB := [diagFB fun _ s => cAtomF s]
noncomputable def eFB : List FamB := [diagFB fun e s => atomListF s e]
noncomputable def qAtFB : List FamB := [diagFB fun _ s => qAtomF s]
noncomputable def CFB : List FamB := [diagFB fun _ s => rcF s]
noncomputable def Q'FB : List FamB := [diagFB (fun _ s => rcF s ⊓ ∼(del1F s)), slot1]
noncomputable def QFB : List FamB := [diagFB (fun _ s => rcF s ⊓ ∼(del2F s)), slot2]

section KSem

variable {w : List Spec.Tok} {ρs : Fin 3 → B.Assignment (Fin w.length)}

open MK MF WPos

noncomputable def cFS : List (FS w) := [(diagFB fun _ s => cAtomF s, fun _ => diagFam CAtom)]
noncomputable def eFS : List (FS w) := [(diagFB fun e s => atomListF s e, fun e => diagFam fun d => AtomList d e)]
noncomputable def qAtFS : List (FS w) := [(diagFB fun _ s => qAtomF s, fun _ => diagFam QAtom)]
noncomputable def CFS (ρs : Fin 3 → B.Assignment (Fin w.length)) : List (FS w) :=
  [(diagFB fun _ s => rcF s, fun _ => diagFam (d1 ρs).rc)]
noncomputable def Q'FS (ρs : Fin 3 → B.Assignment (Fin w.length)) : List (FS w) :=
  [(diagFB (fun _ s => rcF s ⊓ ∼(del1F s)), fun _ => diagFam fun d => (d1 ρs).rc d ∧ ¬ (d1 ρs).del d),
   (slot1, fun _ => ⟨(d1 ρs).sl, (d1 ρs).src, (d1 ρs).arg⟩)]
noncomputable def QFS (ρs : Fin 3 → B.Assignment (Fin w.length)) : List (FS w) :=
  [(diagFB (fun _ s => rcF s ⊓ ∼(del2F s)), fun _ => diagFam fun d => (d1 ρs).rc d ∧ ¬ (d2 ρs).del d),
   (slot2, fun _ => ⟨(d2 ρs).sl, (d2 ρs).src, (d2 ρs).arg⟩)]

theorem cFS_sem : ∀ F ∈ (cFS : List (FS w)), F.1.Sem F.2 ρs := by
  intro F hF; simp only [cFS, List.mem_singleton] at hF; subst hF
  exact diagFB_sem fun γ v e s => by simp only [realize_cAtomF]
theorem eFS_sem : ∀ F ∈ (eFS : List (FS w)), F.1.Sem F.2 ρs := by
  intro F hF; simp only [eFS, List.mem_singleton] at hF; subst hF
  exact diagFB_sem fun γ v e s => by simp only [realize_atomListF]
theorem qAtFS_sem : ∀ F ∈ (qAtFS : List (FS w)), F.1.Sem F.2 ρs := by
  intro F hF; simp only [qAtFS, List.mem_singleton] at hF; subst hF
  exact diagFB_sem fun γ v e s => by simp only [realize_qAtomF]
theorem CFS_sem : ∀ F ∈ CFS ρs, F.1.Sem F.2 ρs := by
  intro F hF; simp only [CFS, List.mem_singleton] at hF; subst hF
  exact diagFB_sem fun γ v e s => by simp only [realize_rcF]; rfl
theorem Q'FS_sem : ∀ F ∈ Q'FS ρs, F.1.Sem F.2 ρs := by
  intro F hF; simp only [Q'FS, List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact diagFB_sem fun γ v e s => by
      simp only [Formula.realize_inf, Formula.realize_not, realize_rcF, realize_del1F]; rfl
  · exact slot1_sem
theorem QFS_sem : ∀ F ∈ QFS ρs, F.1.Sem F.2 ρs := by
  intro F hF; simp only [QFS, List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact diagFB_sem fun γ v e s => by
      simp only [Formula.realize_inf, Formula.realize_not, realize_rcF, realize_del2F]; rfl
  · exact slot2_sem

theorem hq_sem : HdSem (fun _ p => headQF p) (fun _ p => HeadQ p) ρs :=
  fun γ v e p => by simp only [realize_headQF]
theorem hc_sem : HdSem (fun _ p => headCF p) (fun _ p => HeadC p) ρs :=
  fun γ v e p => by simp only [realize_headCF]
theorem he_sem : HdSem (fun e p => headOfF p e) (fun e p => HeadOf p e) ρs :=
  fun γ v e p => by simp only [realize_headOfF]

end KSem

/-! ### The kernel -/

section KernelDef

/-- The maps of the kernel. -/
def fpM {γ : Type} (e t₁ t₂ u₁ u₂ : γ) : K.Formula γ := fpF e t₁ t₂ u₁ u₂
def fnM {γ : Type} (e t₁ t₂ u₁ u₂ : γ) : K.Formula γ := fnF e t₁ t₂ u₁ u₂
def hpM {γ : Type} (e t₁ t₂ u₁ u₂ : γ) : K.Formula γ := hpF e t₁ t₂ u₁ u₂
def hnM {γ : Type} (e t₁ t₂ u₁ u₂ : γ) : K.Formula γ := hnF e t₁ t₂ u₁ u₂
def hcM {γ : Type} (_e t₁ t₂ u₁ u₂ : γ) : K.Formula γ := hcF t₁ t₂ u₁ u₂
def ecM {γ : Type} (_e t₁ t₂ u₁ u₂ : γ) : K.Formula γ := ecF t₁ t₂ u₁ u₂
def eq2M {γ : Type} (_e t₁ t₂ u₁ u₂ : γ) : K.Formula γ := eq2F t₁ t₂ u₁ u₂
def mqcM {γ : Type} (_e t₁ t₂ u₁ u₂ : γ) : K.Formula γ := mqcF t₁ t₂ u₁ u₂
def mcqM {γ : Type} (_e t₁ t₂ u₁ u₂ : γ) : K.Formula γ := mcqF t₁ t₂ u₁ u₂
def emM {γ : Type} (_e t₁ t₂ u₁ u₂ : γ) : K.Formula γ := emF t₁ t₂ u₁ u₂
noncomputable def hqH {γ : Type} (_e p : γ) : K.Formula γ := headQF p
noncomputable def hcH {γ : Type} (_e p : γ) : K.Formula γ := headCF p
noncomputable def heH {γ : Type} (e p : γ) : K.Formula γ := headOfF p e

/-- **The first-order kernel.** -/
noncomputable def KF : K.Sentence :=
  fo% (∀ i, ∀ k, offF⟨i, k⟩ ↔ offStepF⟨i, k⟩) ∧ (∀ p, ∀ k, ixF⟨p, k⟩ ↔ ixStepF⟨p, k⟩) ∧
  (∀ p, ∀ p', headQF⟨p⟩ → headQF⟨p'⟩ → numEqF⟨p, p'⟩ → p ≐ p') ∧
  (∀ p, headQF⟨p⟩ → ∃ d, ∃ j, qAtomF⟨d⟩ ∧ argOfF⟨j, d⟩ ∧ numEqF⟨j, p⟩) ∧
  (∀ e, pItemF⟨e⟩ ∨ nItemF⟨e⟩ → ∀ k, (∃ p, headOfF⟨p, e⟩ ∧ ixF⟨p, k⟩) ↔ (∃ p, headQF⟨p⟩ ∧ ixF⟨p, k⟩)) ∧
  (∀ k, (∃ p, headCF⟨p⟩ ∧ ixF⟨p, k⟩) ↔ (∃ p, headQF⟨p⟩ ∧ ixF⟨p, k⟩)) ∧
  (∀ p, ∀ p', headCF⟨p⟩ → headCF⟨p'⟩ → numEqF⟨p, p'⟩ → p ≐ p') ∧
  (∀ p, headCF⟨p⟩ → ∃ d, ∃ j, cAtomF⟨d⟩ ∧ argOfF⟨j, d⟩ ∧ numEqF⟨j, p⟩) ∧
  (∀ d, cAtomF⟨d⟩ → ∃ a, symOccF⟨a⟩ ∧ symEqSF⟨d, a⟩) ∧
  (∀ e, pItemF⟨e⟩ → (homSF cFB eFB hcH heH fpM)⟨e⟩) ∧
  (∀ e, nItemF⟨e⟩ → ¬ (homSF cFB eFB hcH heH fnM)⟨e⟩) ∧
  (∀ d, rcF⟨d⟩ → qAtomF⟨d⟩) ∧
  (∀ d, ∀ d', rcF⟨d⟩ → rcF⟨d'⟩ → symEqSF⟨d, d'⟩ →
    (∀ j, ∀ j', argPairSF⟨d, j, d', j'⟩ → numEqF⟨j, j'⟩) → d ≐ d') ∧
  (∀ e, (homSF qAtFB CFB hqH hqH hcM)⟨e⟩) ∧
  (∀ e, (homSF CFB CFB hqH hqH ecM)⟨e⟩ → (surjF CFB ecM)⟨e⟩) ∧
  !(repOKF (fun s => del1F s) (fun s => sl1F s) (fun s a => src1F s a)
      (fun s j t₁ t₂ => arg1F s j t₁ t₂)) ∧
  (∀ e, (homSF Q'FB cFB hqH hcH mqcM)⟨e⟩) ∧
  (∀ e, (homSF cFB Q'FB hcH hqH mcqM)⟨e⟩) ∧
  (∀ e, (homSF Q'FB Q'FB hqH hqH eq2M)⟨e⟩ → (surjF Q'FB eq2M)⟨e⟩) ∧
  (!(repOKF (fun s => del2F s) (fun s => sl2F s) (fun s a => src2F s a)
      (fun s j t₁ t₂ => arg2F s j t₁ t₂)) → !injOKF → ¬ !safeF ∨
    (∃ e, pItemF⟨e⟩ ∧ ¬ (homSF QFB eFB hqH heH hpM)⟨e⟩) ∨
    (∃ e, nItemF⟨e⟩ ∧ (homSF QFB eFB hqH heH hnM)⟨e⟩) ∨
    (∃ e, (homSF QFB QFB hqH hqH emM)⟨e⟩ ∧ ¬ (surjF QFB emM)⟨e⟩))

end KernelDef

section KernelSem

variable {w : List Spec.Tok} {ρs : Fin 3 → B.Assignment (Fin w.length)}

open MK MF WPos

theorem realize_homSF_of {Fs Gs : List (FS w)} {FB GB : List FamB} (hF : Fs.map Prod.fst = FB)
    (hG : Gs.map Prod.fst = GB) (hFs : ∀ F ∈ Fs, F.1.Sem F.2 ρs)
    (hGs : ∀ G ∈ Gs, G.1.Sem G.2 ρs) {hs ht : {γ : Type} → γ → γ → K.Formula γ}
    {hsS htS : Fin w.length → Fin w.length → Prop} (hhs : HdSem hs hsS ρs) (hht : HdSem ht htS ρs)
    {M : {γ : Type} → γ → γ → γ → γ → γ → K.Formula γ} {MS : Fin w.length → MS.Tm w → MS.Tm w → Prop}
    (hM : MSem M MS ρs) {γ : Type} (v : γ → KW w ρs) (e : γ) :
    (homSF FB GB hs ht M e).Realize v ↔
      HomS (d1 ρs).off (d1 ρs).ix (Fs.map fun F => F.2 (v e).pos) (Gs.map fun G => G.2 (v e).pos)
        (hsS (v e).pos) (htS (v e).pos) (MS (v e).pos) := by
  subst hF hG; exact realize_homSF hFs hGs hhs hht hM v e

theorem realize_surjF_of {Fs : List (FS w)} {FB : List FamB} (hF : Fs.map Prod.fst = FB)
    (hFs : ∀ F ∈ Fs, F.1.Sem F.2 ρs)
    {M : {γ : Type} → γ → γ → γ → γ → γ → K.Formula γ} {MS : Fin w.length → MS.Tm w → MS.Tm w → Prop}
    (hM : MSem M MS ρs) {γ : Type} (v : γ → KW w ρs) (e : γ) :
    (surjF FB M e).Realize v ↔ Surj (d1 ρs).off (Fs.map fun F => F.2 (v e).pos) (MS (v e).pos) := by
  subst hF; exact realize_surjF hFs hM v e

theorem fp_sem : MSem fpM (d1 ρs).fp ρs := fun γ v e _ _ _ _ => by simp only [fpM, realize_fpF]; rfl
theorem fn_sem : MSem fnM (d2 ρs).fn ρs := fun γ v e _ _ _ _ => by simp only [fnM, realize_fnF]; rfl
theorem hp_sem : MSem hpM (d2 ρs).hp ρs := fun γ v e _ _ _ _ => by simp only [hpM, realize_hpF]; rfl
theorem hn_sem : MSem hnM (d3 ρs).hn ρs := fun γ v e _ _ _ _ => by simp only [hnM, realize_hnF]; rfl
theorem hc_sem' : MSem hcM (fun _ => (d1 ρs).hc) ρs := fun γ v e _ _ _ _ => by
  simp only [hcM, realize_hcF]; rfl
theorem ec_sem : MSem ecM (fun _ => (d2 ρs).ec) ρs := fun γ v e _ _ _ _ => by
  simp only [ecM, realize_ecF]; rfl
theorem eq2_sem : MSem eq2M (fun _ => (d2 ρs).eq') ρs := fun γ v e _ _ _ _ => by
  simp only [eq2M, realize_eq2F]; rfl
theorem mqc_sem : MSem mqcM (fun _ => (d1 ρs).mqc) ρs := fun γ v e _ _ _ _ => by
  simp only [mqcM, realize_mqcF]; rfl
theorem mcq_sem : MSem mcqM (fun _ => (d1 ρs).mcq) ρs := fun γ v e _ _ _ _ => by
  simp only [mcqM, realize_mcqF]; rfl
theorem em_sem : MSem emM (fun _ => (d3 ρs).em) ρs := fun γ v e _ _ _ _ => by
  simp only [emM, realize_emF]; rfl
theorem hqH_sem : HdSem hqH (fun _ p => HeadQ p) ρs := fun γ v e p => by simp only [hqH, realize_headQF]
theorem hcH_sem : HdSem hcH (fun _ p => HeadC p) ρs := fun γ v e p => by simp only [hcH, realize_headCF]
theorem heH_sem : HdSem heH (fun e p => HeadOf p e) ρs := fun γ v e p => by simp only [heH, realize_headOfF]

/-- **The kernel, semantically.** -/
theorem realize_KF (hw : 0 < w.length) :
    Formula.Realize (KF : K.Formula Empty) (default : Empty → KW w ρs) ↔ KS (d1 ρs) (d2 ρs) (d3 ρs) := by
  have : Nonempty (KW w ρs) := ⟨(⟨0, hw⟩ : Fin w.length)⟩
  have h1 := fun {γ : Type} (v : γ → KW w ρs) (e : γ) => realize_homSF_of (w := w) (ρs := ρs) (Fs := cFS) (Gs := eFS) (FB := cFB) (GB := eFB)
    rfl rfl cFS_sem eFS_sem (hs := @hcH) (ht := @heH) hcH_sem heH_sem (M := @fpM) fp_sem v e
  have h2 := fun {γ : Type} (v : γ → KW w ρs) (e : γ) => realize_homSF_of (w := w) (ρs := ρs) (Fs := cFS) (Gs := eFS) (FB := cFB) (GB := eFB)
    rfl rfl cFS_sem eFS_sem (hs := @hcH) (ht := @heH) hcH_sem heH_sem (M := @fnM) fn_sem v e
  have h3 := fun {γ : Type} (v : γ → KW w ρs) (e : γ) => realize_homSF_of (w := w) (ρs := ρs) (Fs := qAtFS) (Gs := (CFS ρs)) (FB := qAtFB) (GB := CFB)
    rfl rfl qAtFS_sem CFS_sem (hs := @hqH) (ht := @hqH) hqH_sem hqH_sem (M := @hcM) hc_sem' v e
  have h4 := fun {γ : Type} (v : γ → KW w ρs) (e : γ) => realize_homSF_of (w := w) (ρs := ρs) (Fs := (CFS ρs)) (Gs := (CFS ρs)) (FB := CFB) (GB := CFB)
    rfl rfl CFS_sem CFS_sem (hs := @hqH) (ht := @hqH) hqH_sem hqH_sem (M := @ecM) ec_sem v e
  have h6 := fun {γ : Type} (v : γ → KW w ρs) (e : γ) => realize_homSF_of (w := w) (ρs := ρs) (Fs := (Q'FS ρs)) (Gs := cFS) (FB := Q'FB) (GB := cFB)
    rfl rfl Q'FS_sem cFS_sem (hs := @hqH) (ht := @hcH) hqH_sem hcH_sem (M := @mqcM) mqc_sem v e
  have h7 := fun {γ : Type} (v : γ → KW w ρs) (e : γ) => realize_homSF_of (w := w) (ρs := ρs) (Fs := cFS) (Gs := (Q'FS ρs)) (FB := cFB) (GB := Q'FB)
    rfl rfl cFS_sem Q'FS_sem (hs := @hcH) (ht := @hqH) hcH_sem hqH_sem (M := @mcqM) mcq_sem v e
  have h8 := fun {γ : Type} (v : γ → KW w ρs) (e : γ) => realize_homSF_of (w := w) (ρs := ρs) (Fs := (Q'FS ρs)) (Gs := (Q'FS ρs)) (FB := Q'FB) (GB := Q'FB)
    rfl rfl Q'FS_sem Q'FS_sem (hs := @hqH) (ht := @hqH) hqH_sem hqH_sem (M := @eq2M) eq2_sem v e
  have h10 := fun {γ : Type} (v : γ → KW w ρs) (e : γ) => realize_homSF_of (w := w) (ρs := ρs) (Fs := (QFS ρs)) (Gs := eFS) (FB := QFB) (GB := eFB)
    rfl rfl QFS_sem eFS_sem (hs := @hqH) (ht := @heH) hqH_sem heH_sem (M := @hpM) hp_sem v e
  have h11 := fun {γ : Type} (v : γ → KW w ρs) (e : γ) => realize_homSF_of (w := w) (ρs := ρs) (Fs := (QFS ρs)) (Gs := eFS) (FB := QFB) (GB := eFB)
    rfl rfl QFS_sem eFS_sem (hs := @hqH) (ht := @heH) hqH_sem heH_sem (M := @hnM) hn_sem v e
  have h12 := fun {γ : Type} (v : γ → KW w ρs) (e : γ) => realize_homSF_of (w := w) (ρs := ρs) (Fs := (QFS ρs)) (Gs := (QFS ρs)) (FB := QFB) (GB := QFB)
    rfl rfl QFS_sem QFS_sem (hs := @hqH) (ht := @hqH) hqH_sem hqH_sem (M := @emM) em_sem v e
  have h5 := fun {γ : Type} (v : γ → KW w ρs) (e : γ) => realize_surjF_of (w := w) (ρs := ρs) (Fs := (CFS ρs)) (FB := CFB) rfl CFS_sem
    (M := @ecM) ec_sem v e
  have h9 := fun {γ : Type} (v : γ → KW w ρs) (e : γ) => realize_surjF_of (w := w) (ρs := ρs) (Fs := (Q'FS ρs)) (FB := Q'FB) rfl Q'FS_sem
    (M := @eq2M) eq2_sem v e
  have h13 := fun {γ : Type} (v : γ → KW w ρs) (e : γ) => realize_surjF_of (w := w) (ρs := ρs) (Fs := (QFS ρs)) (FB := QFB) rfl QFS_sem
    (M := @emM) em_sem v e
  simp only [KF, Formula.realize_inf, realize_all1, Formula.realize_iff, Formula.realize_imp,
    Formula.realize_sup, Formula.realize_not, realize_ex1, Formula.realize_equal, Term.realize_var,
    realize_offF, realize_offStepF, realize_ixF, realize_ixStepF, realize_headQF, realize_headCF,
    realize_numEqF, realize_qAtomF, realize_cAtomF, realize_argOfF, realize_pItemF, realize_nItemF,
    realize_headOfF, realize_symOccF, realize_symEqSF, realize_rcF, realize_argPairSF,
    realize_repOKF1, realize_repOKF2, realize_injOKF, realize_safeF, h1, h2, h3, h4, h5, h6, h7, h8,
    h9, h10, h11, h12, h13, Sum.elim_inl, Sum.elim_inr]
  simp only [KS, cFS, eFS, qAtFS, CFS, Q'FS, QFS, cFams, eFams, qAtFams, CFams, qFams, List.map_cons,
    List.map_nil]
  simp only [forall_const, exists_const]
  rfl

end KernelSem

end MFO

end PF
