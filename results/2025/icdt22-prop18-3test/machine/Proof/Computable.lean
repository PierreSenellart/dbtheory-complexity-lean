import Spec
import Proof.Translate

/-!
# Primitive recursiveness of the translation and of the reduction

For the coding of `Spec` (expressions coded by `Spec.Expr.toNat`, instances by
`Spec.primcodable`).
-/

namespace Proof

open Problem Cslib.Logic.FO RawFormula Primrec

/-- The `Primcodable` structure of expressions given by their (bijective) coding. -/
instance exprPrimcodable : Primcodable Expr := Primcodable.ofDenumerable Expr

theorem encode_expr (e : Expr) : Encodable.encode e = Spec.Expr.toNat e := rfl

section Constructors

variable {α : Type*} [Primcodable α]

theorem primrec_db {f : α → ℕ} (hf : Primrec f) : Primrec fun a => Expr.db (f a) :=
  Primrec.encode_iff.1 <| (nat_mul.comp (const 8) hf).of_eq fun _ => rfl

theorem primrec_ext {f : α → ℕ} (hf : Primrec f) : Primrec fun a => Expr.ext (f a) :=
  Primrec.encode_iff.1 <| (nat_add.comp (nat_mul.comp (const 8) hf) (const 1)).of_eq fun _ => rfl

theorem primrec_const {f : α → List ℕ} (hf : Primrec f) : Primrec fun a => Expr.const (f a) :=
  Primrec.encode_iff.1 <| (nat_add.comp (nat_mul.comp (const 8) (Primrec.encode_iff.2 hf))
    (const 2)).of_eq fun _ => rfl

theorem primrec_union {f g : α → Expr} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => Expr.union (f a) (g a) :=
  Primrec.encode_iff.1 <| (nat_add.comp (nat_mul.comp (const 8)
    (Primrec₂.natPair.comp (Primrec.encode_iff.2 hf) (Primrec.encode_iff.2 hg))) (const 3)).of_eq
    fun _ => rfl

theorem primrec_diff {f g : α → Expr} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => Expr.diff (f a) (g a) :=
  Primrec.encode_iff.1 <| (nat_add.comp (nat_mul.comp (const 8)
    (Primrec₂.natPair.comp (Primrec.encode_iff.2 hf) (Primrec.encode_iff.2 hg))) (const 4)).of_eq
    fun _ => rfl

theorem primrec_prod {f g : α → Expr} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => Expr.prod (f a) (g a) :=
  Primrec.encode_iff.1 <| (nat_add.comp (nat_mul.comp (const 8)
    (Primrec₂.natPair.comp (Primrec.encode_iff.2 hf) (Primrec.encode_iff.2 hg))) (const 5)).of_eq
    fun _ => rfl

theorem primrec_select {f g : α → ℕ} {h : α → Expr} (hf : Primrec f) (hg : Primrec g)
    (hh : Primrec h) : Primrec fun a => Expr.select (f a) (g a) (h a) :=
  Primrec.encode_iff.1 <| (nat_add.comp (nat_mul.comp (const 8)
    (Primrec₂.natPair.comp hf (Primrec₂.natPair.comp hg (Primrec.encode_iff.2 hh))))
    (const 6)).of_eq fun _ => rfl

theorem primrec_proj {f : α → List ℕ} {g : α → Expr} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => Expr.proj (f a) (g a) :=
  Primrec.encode_iff.1 <| (nat_add.comp (nat_mul.comp (const 8)
    (Primrec₂.natPair.comp (Primrec.encode_iff.2 hf) (Primrec.encode_iff.2 hg))) (const 7)).of_eq
    fun _ => rfl

end Constructors

/-! ## The translation -/

theorem dom_eq_iterate (n : ℕ) :
    Dom n = (fun d => Expr.prod (.proj [1] (.db 1)) d)^[n] (.const []) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; rfl

theorem primrec_dom : Primrec Dom :=
  (Primrec.nat_iterate (h := fun (_ : ℕ) d => Expr.prod (.proj [1] (.db 1)) d) Primrec.id
    (const (Expr.const []))
    (primrec_prod (const _) snd).to₂).of_eq fun n => (dom_eq_iterate n).symm

theorem primrec_emptyE : Primrec emptyE := primrec_diff primrec_dom primrec_dom

theorem primrec_relE : Primrec fun p : ℕ × ℕ × ℕ => relE p.1 p.2.1 p.2.2 := by
  have hn : Primrec fun p : ℕ × ℕ × ℕ => p.1 := fst
  refine primrec_proj (list_map (list_range.comp hn) (succ.comp snd).to₂) ?_
  refine primrec_select (succ.comp (fst.comp snd)) (succ.comp hn) ?_
  refine primrec_select (succ.comp (snd.comp snd)) (nat_add.comp hn (const 2)) ?_
  exact primrec_prod (primrec_dom.comp hn) (primrec_db (const 0))

theorem primrec_selPairs : Primrec₂ selPairs := by
  have hg : Primrec₂ fun (a : ℕ × ℕ) (i : ℕ) => if i = a.2 then (1, 1) else (i + 1, a.1 + i + 1) :=
    (Primrec.ite (Primrec.eq.comp snd (snd.comp fst)) (const (1, 1))
      (Primrec.pair (succ.comp snd) (succ.comp (nat_add.comp (fst.comp fst) snd)))).to₂
  exact (list_map (list_range.comp fst) hg).to₂.of_eq fun n x => rfl

theorem primrec_selChain : Primrec₂ selChain := by
  have h := Primrec.list_foldr (α := List (ℕ × ℕ) × Expr) (f := Prod.fst) (g := Prod.snd)
    (h := fun _ q => Expr.select q.1.1 q.1.2 q.2) fst snd
    (primrec_select (fst.comp (fst.comp snd)) (snd.comp (fst.comp snd)) (snd.comp snd)).to₂
  exact h.to₂.of_eq fun L e => rfl

theorem primrec_exE : Primrec fun p : (ℕ × ℕ) × Expr => exE p.1.1 p.1.2 p.2 := by
  have hn : Primrec fun p : (ℕ × ℕ) × Expr => p.1.1 := fst.comp fst
  refine primrec_proj (list_map (list_range.comp hn) (succ.comp (nat_add.comp snd
    (hn.comp fst))).to₂) ?_
  exact primrec_selChain.comp (primrec_selPairs.comp hn (snd.comp fst))
    (primrec_prod snd (primrec_dom.comp hn))

theorem primrec_tr : Primrec₂ tr := by
  refine primrec₂_of_rec (α := ℕ) (σ := Expr) tr primrec_emptyE
    (e := fun n p => .select (p.1 + 1) (p.2 + 1) (Dom n))
    (primrec_select (succ.comp (fst.comp snd)) (succ.comp (snd.comp snd))
      (primrec_dom.comp fst)).to₂
    (r := fun n p => if p.1 = 0 ∧ p.2.length = 2 then relE n (p.2.getD 0 0) (p.2.getD 1 0)
      else emptyE n)
    (Primrec.ite (PrimrecPred.and (Primrec.eq.comp (fst.comp snd) (const 0))
        (Primrec.eq.comp (list_length.comp (snd.comp snd)) (const 2)))
      (primrec_relE.comp (Primrec.pair fst (Primrec.pair
        ((list_getD 0).comp (snd.comp snd) (const 0))
        ((list_getD 0).comp (snd.comp snd) (const 1)))))
      (primrec_emptyE.comp fst)).to₂
    (i := fun n p => .union (.diff (Dom n) p.2.1) p.2.2)
    (primrec_union (primrec_diff (primrec_dom.comp fst) (fst.comp (snd.comp snd)))
      (snd.comp (snd.comp snd))).to₂
    (l := fun n p => .diff (Dom n) (exE n p.1.1 (.diff (Dom n) p.2)))
    (primrec_diff (primrec_dom.comp fst) (primrec_exE.comp (Primrec.pair
      (Primrec.pair fst (fst.comp (fst.comp snd)))
      (primrec_diff (primrec_dom.comp fst) (snd.comp snd))))).to₂
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

end Proof
