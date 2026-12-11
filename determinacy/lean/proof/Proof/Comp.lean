import Proof.CQ3.Spec
import Proof.L2.B
import Proof.Rainworm.Spec

/-!
# Computability of the reduction: `Δl ↦ instOf (TList Δl)` is primitive recursive
-/

namespace Comp

open L2 Green Spider CQ3

attribute [local instance] RainwormSpec.denumerableInstr RainwormSpec.primcodableInstr
  CQ3Spec.primcodableTerm CQ3Spec.primcodableAtom CQ3Spec.primcodableCQ CQ3Spec.primcodableSignature
  CQ3Spec.primcodable

/-! ## Codings of the intermediate data -/

def gruleEquiv : GRule ≃ Bool × Option ℕ × Option ℕ × Option ℕ × Option ℕ where
  toFun r := (r.amp, r.l1, r.l2, r.l3, r.l4)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[instance_reducible] def primcodableGRule : Primcodable GRule := Primcodable.ofEquiv _ gruleEquiv
attribute [local instance] primcodableGRule

def q1Equiv : Q1 ≃ Option ℕ × Option ℕ where
  toFun f := (f.I, f.J)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[instance_reducible] def primcodableQ1 : Primcodable Q1 := Primcodable.ofEquiv _ q1Equiv
attribute [local instance] primcodableQ1

def ruleEquiv : Rule ≃ Bool × Q1 × Q1 where
  toFun r := (r.amp, r.f1, r.f2)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[instance_reducible] def primcodableRule : Primcodable Rule := Primcodable.ofEquiv _ ruleEquiv
attribute [local instance] primcodableRule

instance : Inhabited GRule := ⟨⟨false, none, none, none, none⟩⟩

/-! ## Constructors and projections -/

section
variable {α : Type} [Primcodable α]

theorem pr_grule {a : α → Bool} {b c d e : α → Option ℕ} (ha : Primrec a) (hb : Primrec b)
    (hc : Primrec c) (hd : Primrec d) (he : Primrec e) :
    Primrec fun x => (⟨a x, b x, c x, d x, e x⟩ : GRule) :=
  (Primrec.of_equiv_symm (e := gruleEquiv)).comp (ha.pair (hb.pair (hc.pair (hd.pair he))))

theorem pr_q1 {a b : α → Option ℕ} (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => (⟨a x, b x⟩ : Q1) :=
  (Primrec.of_equiv_symm (e := q1Equiv)).comp (ha.pair hb)

theorem pr_rule {a : α → Bool} {b c : α → Q1} (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Primrec fun x => (⟨a x, b x, c x⟩ : Rule) :=
  (Primrec.of_equiv_symm (e := ruleEquiv)).comp (ha.pair (hb.pair hc))

theorem pr_var {a : α → ℕ} (ha : Primrec a) : Primrec fun x => Term.var (a x) :=
  (Primrec.of_equiv_symm (e := CQ3Spec.termEquiv)).comp (Primrec.sumInl.comp ha)

theorem pr_const {a : α → ℕ} (ha : Primrec a) : Primrec fun x => Term.const (a x) :=
  (Primrec.of_equiv_symm (e := CQ3Spec.termEquiv)).comp (Primrec.sumInr.comp ha)

theorem pr_atom {a : α → ℕ} {b : α → List Term} (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => (⟨a x, b x⟩ : Atom) :=
  (Primrec.of_equiv_symm (e := CQ3Spec.atomEquiv)).comp (ha.pair hb)

theorem pr_cq {a : α → List ℕ} {b : α → List Atom} (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => (⟨a x, b x⟩ : CQ) :=
  (Primrec.of_equiv_symm (e := CQ3Spec.cqEquiv)).comp (ha.pair hb)

theorem pr_sig {a : α → List ℕ} {b : α → ℕ} (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => (⟨a x, b x⟩ : Signature) :=
  (Primrec.of_equiv_symm (e := CQ3Spec.signatureEquiv)).comp (ha.pair hb)

theorem pr_inst {a : α → Signature} {b : α → List CQ} {c : α → CQ} (ha : Primrec a)
    (hb : Primrec b) (hc : Primrec c) :
    Primrec fun x => (⟨a x, b x, c x⟩ : CQ3.Instance) :=
  (Primrec.of_equiv_symm (e := CQ3Spec.instanceEquiv)).comp (ha.pair (hb.pair hc))

theorem pr_amp : Primrec GRule.amp :=
  (Primrec.fst.comp (Primrec.of_equiv (e := gruleEquiv))).of_eq fun _ => rfl
theorem pr_l1 : Primrec GRule.l1 :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := gruleEquiv)))).of_eq fun _ => rfl
theorem pr_l2 : Primrec GRule.l2 :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := gruleEquiv))))).of_eq
    fun _ => rfl
theorem pr_l3 : Primrec GRule.l3 :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := gruleEquiv)))))).of_eq fun _ => rfl
theorem pr_l4 : Primrec GRule.l4 :=
  (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := gruleEquiv)))))).of_eq fun _ => rfl

theorem pr_ramp : Primrec Rule.amp :=
  (Primrec.fst.comp (Primrec.of_equiv (e := ruleEquiv))).of_eq fun _ => rfl
theorem pr_f1 : Primrec Rule.f1 :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := ruleEquiv)))).of_eq fun _ => rfl
theorem pr_f2 : Primrec Rule.f2 :=
  (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := ruleEquiv)))).of_eq fun _ => rfl
theorem pr_I : Primrec Q1.I :=
  (Primrec.fst.comp (Primrec.of_equiv (e := q1Equiv))).of_eq fun _ => rfl
theorem pr_J : Primrec Q1.J :=
  (Primrec.snd.comp (Primrec.of_equiv (e := q1Equiv))).of_eq fun _ => rfl

end

/-! ## The queries -/

/-- Names of a copy, with the knees named as in `nmC`. -/
def NM (c t a : ℕ) : Names := ⟨c, t, a, fun i => 6 + 4 * i + c, fun i => 8 + 4 * i + c⟩

theorem nmC_eq (c : ℕ) : nmC c = NM c (2 + c) (4 + c) := rfl

theorem nm1_eq (amp : Bool) : nm1 amp = NM 1 (bif amp then 3 else 2) (bif amp then 4 else 5) := by
  cases amp <;> rfl

section
variable {α : Type} [Primcodable α]

theorem pr_lin {a : α → ℕ} {c : α → ℕ} (k : ℕ) (ha : Primrec a) (hc : Primrec c) :
    Primrec fun x => k + 4 * a x + c x :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const k)
    (Primrec.nat_mul.comp (Primrec.const 4) ha)) hc

theorem pr_legAtoms {c t a : α → ℕ} {oU oL : α → Option ℕ} {i : α → ℕ} (hc : Primrec c)
    (ht : Primrec t) (ha : Primrec a) (hU : Primrec oU) (hL : Primrec oL) (hi : Primrec i) :
    Primrec fun x => legAtoms (NM (c x) (t x) (a x)) (oU x) (oL x) (i x) := by
  have kl := pr_lin 6 hi hc
  have ku := pr_lin 8 hi hc
  have rTL' : Primrec fun x => rTL (i x) := Primrec.nat_add.comp (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.const 4) hi)
  have rTU' : Primrec fun x => rTU (i x) := Primrec.nat_add.comp (Primrec.const 2)
    (Primrec.nat_mul.comp (Primrec.const 4) hi)
  have rCL' : Primrec fun x => rCL (i x) := Primrec.nat_add.comp (Primrec.const 3)
    (Primrec.nat_mul.comp (Primrec.const 4) hi)
  have rCU' : Primrec fun x => rCU (i x) := Primrec.nat_add.comp (Primrec.const 4)
    (Primrec.nat_mul.comp (Primrec.const 4) hi)
  have cL' : Primrec fun x => cL (i x) := Primrec.nat_mul.comp (Primrec.const 2) hi
  have cU' : Primrec fun x => cU (i x) := Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hi)
  have two : ∀ {f g : α → Term}, Primrec f → Primrec g → Primrec fun x => [f x, g x] :=
    fun hf hg => Primrec.list_cons.comp hf (Primrec.list_cons.comp hg (Primrec.const []))
  have aTL : Primrec fun x => (⟨rTL (i x), [.var (c x), .var (6 + 4 * i x + c x)]⟩ : Atom) :=
    pr_atom rTL' (two (pr_var hc) (pr_var kl))
  have aTU : Primrec fun x => (⟨rTU (i x), [.var (c x), .var (8 + 4 * i x + c x)]⟩ : Atom) :=
    pr_atom rTU' (two (pr_var hc) (pr_var ku))
  have aCL : Primrec fun x => (⟨rCL (i x), [.var (6 + 4 * i x + c x), .const (cL (i x))]⟩ : Atom) :=
    pr_atom rCL' (two (pr_var kl) (pr_const cL'))
  have aCU : Primrec fun x => (⟨rCU (i x), [.var (8 + 4 * i x + c x), .const (cU (i x))]⟩ : Atom) :=
    pr_atom rCU' (two (pr_var ku) (pr_const cU'))
  have one : ∀ {f : α → Atom}, Primrec f → Primrec fun x => [f x] :=
    fun hf => Primrec.list_cons.comp hf (Primrec.const [])
  have eqL : PrimrecPred fun x => oL x = some (i x) :=
    Primrec.eq.comp hL (Primrec.option_some.comp hi)
  have eqU : PrimrecPred fun x => oU x = some (i x) :=
    Primrec.eq.comp hU (Primrec.option_some.comp hi)
  refine (Primrec.list_append.comp (Primrec.list_cons.comp aTL (one aTU))
    (Primrec.list_append.comp (Primrec.ite eqL (Primrec.const []) (one aCL))
      (Primrec.ite eqU (Primrec.const []) (one aCU)))).of_eq fun x => ?_
  rfl

theorem pr_spBody {s c t a : α → ℕ} {oU oL : α → Option ℕ} (hs : Primrec s) (hc : Primrec c)
    (ht : Primrec t) (ha : Primrec a) (hU : Primrec oU) (hL : Primrec oL) :
    Primrec fun x => spBody (s x) (NM (c x) (t x) (a x)) (oU x) (oL x) := by
  have hH : Primrec fun x => (⟨rH, [.var (c x), .var (t x), .var (a x)]⟩ : Atom) :=
    pr_atom (Primrec.const _) (Primrec.list_cons.comp (pr_var hc) (Primrec.list_cons.comp
      (pr_var ht) (Primrec.list_cons.comp (pr_var ha) (Primrec.const []))))
  have hleg : Primrec₂ fun x (i : ℕ) => legAtoms (NM (c x) (t x) (a x)) (oU x) (oL x) i :=
    pr_legAtoms (hc.comp Primrec.fst) (ht.comp Primrec.fst) (ha.comp Primrec.fst)
      (hU.comp Primrec.fst) (hL.comp Primrec.fst) Primrec.snd
  exact (Primrec.list_cons.comp hH (Primrec.list_flatMap (Primrec.list_range.comp hs) hleg)).of_eq
    fun x => rfl

theorem pr_kneeFree {c t a : α → ℕ} {f : α → Q1} (hc : Primrec c) (hf : Primrec f) :
    Primrec fun x => kneeFree (NM (c x) (t x) (a x)) (f x) := by
  have hJ : Primrec fun x => (match (f x).J with | none => [] | some j => [6 + 4 * j + c x] :
      List ℕ) :=
    (Primrec.option_casesOn (pr_J.comp hf) (Primrec.const [])
      (Primrec.list_cons.comp (pr_lin 6 Primrec.snd (hc.comp Primrec.fst))
        (Primrec.const [])).to₂).of_eq fun x => by cases (f x).J <;> rfl
  have hI : Primrec fun x => (match (f x).I with | none => [] | some j => [8 + 4 * j + c x] :
      List ℕ) :=
    (Primrec.option_casesOn (pr_I.comp hf) (Primrec.const [])
      (Primrec.list_cons.comp (pr_lin 8 Primrec.snd (hc.comp Primrec.fst))
        (Primrec.const [])).to₂).of_eq fun x => by cases (f x).I <;> rfl
  exact (Primrec.list_append.comp hJ hI).of_eq fun x => rfl

end

theorem pr_query : Primrec₂ query := by
  have hρ : Primrec fun x : ℕ × Rule => x.2 := Primrec.snd
  have hamp := pr_ramp.comp hρ
  have hf1 := pr_f1.comp hρ
  have hf2 := pr_f2.comp hρ
  have hT : Primrec fun x : ℕ × Rule => (bif x.2.amp then 3 else 2 : ℕ) :=
    Primrec.cond hamp (Primrec.const _) (Primrec.const _)
  have hA : Primrec fun x : ℕ × Rule => (bif x.2.amp then 4 else 5 : ℕ) :=
    Primrec.cond hamp (Primrec.const _) (Primrec.const _)
  have hends : Primrec fun x : ℕ × Rule =>
      (match x.2.amp with | true => [2, 3] | false => [4, 5] : List ℕ) :=
    (Primrec.cond hamp (Primrec.const [2, 3]) (Primrec.const [4, 5])).of_eq
      fun x => by cases x.2.amp <;> rfl
  have hfree : Primrec fun x : ℕ × Rule => (query x.1 x.2).free :=
    (Primrec.list_append.comp (Primrec.list_append.comp hends
      (pr_kneeFree (t := fun _ => 2) (a := fun _ => 4) (Primrec.const 0) hf1))
      (pr_kneeFree (t := fun x => bif x.2.amp then 3 else 2)
        (a := fun x => bif x.2.amp then 4 else 5) (Primrec.const 1) hf2)).of_eq fun x => by
      simp only [query, nmC_eq, nm1_eq]; rfl
  have hbody : Primrec fun x : ℕ × Rule => (query x.1 x.2).body :=
    (Primrec.list_append.comp
      (pr_spBody Primrec.fst (Primrec.const 0) (Primrec.const 2) (Primrec.const 4)
        (pr_I.comp hf1) (pr_J.comp hf1))
      (pr_spBody Primrec.fst (Primrec.const 1) hT hA (pr_I.comp hf2) (pr_J.comp hf2))).of_eq
      fun x => by simp only [query, nmC_eq, nm1_eq]
  exact (pr_cq hfree hbody).of_eq fun x => rfl

theorem pr_query0 : Primrec query0 :=
  (pr_cq (Primrec.const []) (pr_spBody Primrec.id (Primrec.const 0) (Primrec.const 2)
    (Primrec.const 4) (Primrec.const none) (Primrec.const none))).of_eq fun s => rfl

theorem pr_sigF : Primrec sig := by
  have h : Primrec fun s : ℕ => 3 :: (List.range (4 * s)).map (fun _ => (2 : ℕ)) :=
    Primrec.list_cons.comp (Primrec.const 3)
      (Primrec.list_map (Primrec.list_range.comp (Primrec.nat_mul.comp (Primrec.const 4)
        Primrec.id)) (Primrec.const 2).to₂)
  refine (pr_sig h (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)).of_eq fun s => ?_
  simp [sig, List.map_const']

theorem pr_instF : Primrec₂ inst :=
  (pr_inst (pr_sigF.comp Primrec.fst) (Primrec.list_map Primrec.snd
    (pr_query.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)
    (pr_query0.comp Primrec.fst)).of_eq fun _ => rfl

/-! ## Precompilation -/

theorem preList_eq : ∀ (T : List GRule) (i : ℕ),
    preList i T = (List.range T.length).flatMap fun j => pre (i + j) (T.getD j default)
  | [], i => rfl
  | r :: T, i => by
    rw [preList, preList_eq T (i + 1), List.length_cons, List.range_succ_eq_map,
      List.flatMap_cons, List.flatMap_map]
    simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ]
    congr 1
    congr 1; funext j; congr 1; omega

theorem pr_pre : Primrec₂ pre := by
  have hJ : Primrec fun x : ℕ × GRule => some (K + 2 * x.1) :=
    Primrec.option_some.comp (Primrec.nat_add.comp (Primrec.const K)
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst))
  have hJ' : Primrec fun x : ℕ × GRule => some (K + 2 * x.1 + 1) :=
    Primrec.option_some.comp (Primrec.succ.comp (Primrec.nat_add.comp (Primrec.const K)
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)))
  have hr := (Primrec.snd : Primrec fun x : ℕ × GRule => x.2)
  have ρ1 : Primrec fun x : ℕ × GRule => (⟨x.2.amp, ⟨x.2.l1, some (K + 2 * x.1)⟩,
      ⟨x.2.l2, some (K + 2 * x.1 + 1)⟩⟩ : Rule) :=
    pr_rule (pr_amp.comp hr) (pr_q1 (pr_l1.comp hr) hJ) (pr_q1 (pr_l2.comp hr) hJ')
  have ρ2 : Primrec fun x : ℕ × GRule => (⟨x.2.amp, ⟨x.2.l3, some (K + 2 * x.1)⟩,
      ⟨x.2.l4, some (K + 2 * x.1 + 1)⟩⟩ : Rule) :=
    pr_rule (pr_amp.comp hr) (pr_q1 (pr_l3.comp hr) hJ) (pr_q1 (pr_l4.comp hr) hJ')
  exact (Primrec.list_cons.comp ρ1 (Primrec.list_cons.comp ρ2 (Primrec.const []))).of_eq
    fun x => rfl

theorem pr_precompile : Primrec precompile := by
  have h : Primrec fun T : List GRule => (List.range T.length).flatMap
      fun j => pre (0 + j) (T.getD j default) :=
    Primrec.list_flatMap (Primrec.list_range.comp Primrec.list_length)
      (pr_pre.comp (Primrec.nat_add.comp (Primrec.const 0) Primrec.snd)
        ((Primrec.list_getD default).comp Primrec.fst Primrec.snd)).to₂
  refine (Primrec.list_append.comp (Primrec.const [r1, r2, r3]) h).of_eq fun T => ?_
  rw [precompile, preList_eq]

theorem pr_sOf : Primrec sOf := by
  have hlab : Primrec lab := (Primrec.option_getD.comp Primrec.id (Primrec.const 0)).of_eq
    fun _ => rfl
  have hrsum : Primrec rsum :=
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (hlab.comp pr_l1)
      (hlab.comp pr_l2)) (hlab.comp pr_l3)) (hlab.comp pr_l4)).of_eq fun _ => rfl
  exact (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const (5 + K))
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.list_length))
    (Primrec.list_sum (Primrec.list_map Primrec.id (hrsum.comp Primrec.snd).to₂))).of_eq
    fun T => by simp [sOf]

theorem pr_instOf : Primrec instOf :=
  (pr_instF.comp pr_sOf pr_precompile).of_eq fun _ => rfl

/-! ## The rules of the instructions -/

open Rainworm RSym in
/-- `ruleOf` on the codes of instructions. -/
def ruleCode (c : RainwormSpec.InstrCode) : GRule :=
  Option.elim c (ruleOf .d1) (Sum.elim (fun b => ruleOf (.d2 b))
    (Sum.elim (fun q => ruleOf (.d3 q))
    (Sum.elim (fun t => ruleOf (.d4 t.1 t.2.1 t.2.2.1 t.2.2.2))
    (Sum.elim (fun t => ruleOf (.d4' t.1 t.2.1 t.2.2.1 t.2.2.2))
    (Sum.elim (fun t => ruleOf (.d5 t.1 t.2))
    (Sum.elim (fun t => ruleOf (.d5' t.1 t.2))
    (Sum.elim (fun t => ruleOf (.d6 t.1 t.2.1 t.2.2))
    (Sum.elim (fun t => ruleOf (.d6' t.1 t.2.1 t.2.2))
    (Sum.elim (fun t => ruleOf (.d7 t.1 t.2.1 t.2.2.1 t.2.2.2))
    (Sum.elim (fun t => ruleOf (.d7' t.1 t.2.1 t.2.2.1 t.2.2.2))
      (fun t => ruleOf (.d8 t.1 t.2))))))))))))

theorem ruleCode_eq (i : Rainworm.Instr) : ruleCode (RainwormSpec.instrToCode i) = ruleOf i := by
  cases i <;> rfl

section
variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

theorem pr_elim {σ : Type} [Primcodable σ] {f : β → σ} {g : γ → σ} (hf : Primrec f)
    (hg : Primrec g) : Primrec (Sum.elim f g) :=
  (Primrec.sumCasesOn Primrec.id (hf.comp Primrec.snd).to₂ (hg.comp Primrec.snd).to₂).of_eq
    fun x => by cases x <;> rfl

theorem pr_rl (k : ℕ) {a : α → ℕ} (ha : Primrec a) :
    Primrec fun x => some (64 + Nat.pair k (a x)) :=
  Primrec.option_some.comp (Primrec.nat_add.comp (Primrec.const 64)
    (Primrec₂.natPair.comp (Primrec.const k) ha))

end

open Rainworm RSym in
theorem pr_ruleCode : Primrec ruleCode := by
  have p1 : Primrec (Prod.fst : ℕ × ℕ × ℕ × ℕ → ℕ) := Primrec.fst
  have p2 : Primrec (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) := Primrec.fst.comp Primrec.snd
  have p3 : Primrec (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have p4 : Primrec (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have q1 : Primrec (Prod.fst : ℕ × ℕ × ℕ → ℕ) := Primrec.fst
  have q2 : Primrec (fun t : ℕ × ℕ × ℕ => t.2.1) := Primrec.fst.comp Primrec.snd
  have q3 : Primrec (fun t : ℕ × ℕ × ℕ => t.2.2) := Primrec.snd.comp Primrec.snd
  have r1' : Primrec (Prod.fst : ℕ × ℕ → ℕ) := Primrec.fst
  have r2' : Primrec (Prod.snd : ℕ × ℕ → ℕ) := Primrec.snd
  have c := fun {δ : Type} [Primcodable δ] (b : Bool) => (Primrec.const b : Primrec fun _ : δ => b)
  have k := fun {δ : Type} [Primcodable δ] (o : Option ℕ) =>
    (Primrec.const o : Primrec fun _ : δ => o)
  have h2 : Primrec fun b : ℕ => ruleOf (.d2 b) :=
    (pr_grule (c true) (k _) (k _) (pr_rl 6 Primrec.id) (k _)).of_eq fun _ => rfl
  have h3 : Primrec fun q : ℕ => ruleOf (.d3 q) :=
    (pr_grule (c false) (k _) (k _) (pr_rl 13 Primrec.id) (k _)).of_eq fun _ => rfl
  have h4 : Primrec fun t : ℕ × ℕ × ℕ × ℕ => ruleOf (.d4 t.1 t.2.1 t.2.2.1 t.2.2.2) :=
    (pr_grule (c false) (pr_rl 7 p4) (pr_rl 11 p1) (pr_rl 13 p2) (pr_rl 6 p3)).of_eq
      fun _ => rfl
  have h4' : Primrec fun t : ℕ × ℕ × ℕ × ℕ => ruleOf (.d4' t.1 t.2.1 t.2.2.1 t.2.2.2) :=
    (pr_grule (c true) (pr_rl 6 p3) (pr_rl 13 p2) (pr_rl 11 p1) (pr_rl 7 p4)).of_eq
      fun _ => rfl
  have h5 : Primrec fun t : ℕ × ℕ => ruleOf (.d5 t.1 t.2) :=
    (pr_grule (c false) (k _) (pr_rl 11 r1') (k _) (pr_rl 15 r2')).of_eq fun _ => rfl
  have h5' : Primrec fun t : ℕ × ℕ => ruleOf (.d5' t.1 t.2) :=
    (pr_grule (c true) (k _) (pr_rl 13 r1') (k _) (pr_rl 16 r2')).of_eq fun _ => rfl
  have h6 : Primrec fun t : ℕ × ℕ × ℕ => ruleOf (.d6 t.1 t.2.1 t.2.2) :=
    (pr_grule (c false) (pr_rl 16 q1) (pr_rl 6 q3) (k _) (pr_rl 12 q2)).of_eq fun _ => rfl
  have h6' : Primrec fun t : ℕ × ℕ × ℕ => ruleOf (.d6' t.1 t.2.1 t.2.2) :=
    (pr_grule (c true) (pr_rl 15 q1) (pr_rl 7 q3) (k _) (pr_rl 14 q2)).of_eq fun _ => rfl
  have h7 : Primrec fun t : ℕ × ℕ × ℕ × ℕ => ruleOf (.d7 t.1 t.2.1 t.2.2.1 t.2.2.2) :=
    (pr_grule (c false) (pr_rl 14 p2) (pr_rl 6 p3) (pr_rl 7 p4) (pr_rl 12 p1)).of_eq
      fun _ => rfl
  have h7' : Primrec fun t : ℕ × ℕ × ℕ × ℕ => ruleOf (.d7' t.1 t.2.1 t.2.2.1 t.2.2.2) :=
    (pr_grule (c true) (pr_rl 12 p1) (pr_rl 7 p4) (pr_rl 6 p3) (pr_rl 14 p2)).of_eq
      fun _ => rfl
  have h8 : Primrec fun t : ℕ × ℕ => ruleOf (.d8 t.1 t.2) :=
    (pr_grule (c false) (pr_rl 14 r1') (k _) (pr_rl 7 r2') (k _)).of_eq fun _ => rfl
  have hs := pr_elim h2 (pr_elim h3 (pr_elim h4 (pr_elim h4' (pr_elim h5 (pr_elim h5'
    (pr_elim h6 (pr_elim h6' (pr_elim h7 (pr_elim h7' h8)))))))))
  exact (Primrec.option_casesOn Primrec.id (Primrec.const (ruleOf .d1))
    (hs.comp Primrec.snd).to₂).of_eq fun x => by cases x <;> rfl

theorem pr_instrToCode : Primrec RainwormSpec.instrToCode :=
  Primrec.encode_iff.1 ((Primrec.encode (α := Rainworm.Instr)).of_eq fun _ => rfl)

theorem pr_ruleOf : Primrec ruleOf :=
  (pr_ruleCode.comp pr_instrToCode).of_eq ruleCode_eq

theorem pr_TList : Primrec TList :=
  (Primrec.list_cons.comp (Primrec.const initRule) (Primrec.list_append.comp
    (Primrec.list_map Primrec.id (pr_ruleOf.comp Primrec.snd).to₂)
    (Primrec.const gridRules))).of_eq fun _ => rfl

theorem primrec_instOf_TList : Primrec fun Δl : List Rainworm.Instr => instOf (TList Δl) :=
  pr_instOf.comp pr_TList

end Comp
