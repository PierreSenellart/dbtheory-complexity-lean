import Proof.Defs

namespace RAProof

open Problem Cslib.Logic.FO RawFormula Primrec

/-- The `Primcodable` structure of expressions given by the coding of `Spec`. -/
instance exprPrimcodable : Primcodable Expr := Primcodable.ofDenumerable Expr

section Constructors

variable {α : Type*} [Primcodable α]

theorem primrec_rel {f : α → ℕ} (hf : Primrec f) : Primrec fun a => Expr.rel (f a) :=
  Primrec.encode_iff.1 <| (nat_mul.comp (const 8) hf).of_eq fun _ => rfl

theorem primrec_ext {f : α → ℕ} (hf : Primrec f) : Primrec fun a => Expr.ext (f a) :=
  Primrec.encode_iff.1 <| (nat_add.comp (nat_mul.comp (const 8) hf) (const 1)).of_eq
    fun _ => rfl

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

theorem primrec_sel {f g : α → ℕ} {h : α → Expr} (hf : Primrec f) (hg : Primrec g)
    (hh : Primrec h) : Primrec fun a => Expr.sel (f a) (g a) (h a) :=
  Primrec.encode_iff.1 <| (nat_add.comp (nat_mul.comp (const 8)
    (Primrec₂.natPair.comp hf (Primrec₂.natPair.comp hg (Primrec.encode_iff.2 hh))))
    (const 6)).of_eq fun _ => rfl

theorem primrec_proj {f : α → List ℕ} {g : α → Expr} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => Expr.proj (f a) (g a) :=
  Primrec.encode_iff.1 <| (nat_add.comp (nat_mul.comp (const 8)
    (Primrec₂.natPair.comp (Primrec.encode_iff.2 hf) (Primrec.encode_iff.2 hg))) (const 7)).of_eq
    fun _ => rfl

end Constructors

theorem pow_eq_iterate (k : ℕ) : pow k = (fun e => Expr.prod (.rel 0) e)^[k] (.const []) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih]; rfl

theorem primrec_pow : Primrec pow :=
  (nat_iterate (h := fun (_ : ℕ) e => Expr.prod (.rel 0) e) Primrec.id
    (primrec_const (const ([] : List ℕ)))
    (primrec_prod (primrec_rel (const 0)) snd).to₂).of_eq fun k => (pow_eq_iterate k).symm

theorem primrec₂_selAll : Primrec₂ selAll :=
  (list_foldr (h := fun (_ : List (ℕ × ℕ) × Expr) (q : (ℕ × ℕ) × Expr) =>
      Expr.sel q.1.1 q.1.2 q.2) fst snd
    (primrec_sel (fst.comp (fst.comp snd)) (snd.comp (fst.comp snd)) (snd.comp snd)).to₂).of_eq
    fun _ => rfl

theorem primrec_idProj : Primrec idProj :=
  list_map list_range (succ.comp snd).to₂

theorem primrec₂_relPairs : Primrec₂ relPairs :=
  list_map (list_range.comp (list_length.comp snd))
    (Primrec.pair (nat_add.comp (succ.comp (fst.comp fst)) snd)
      (succ.comp ((Primrec.list_getD 0).comp (snd.comp fst) snd))).to₂

theorem primrec_trRel : Primrec fun p : ℕ × ℕ × List ℕ => trRel p.1 p.2.1 p.2.2 :=
  primrec_proj (primrec_idProj.comp fst)
    (primrec₂_selAll.comp (primrec₂_relPairs.comp fst (snd.comp snd))
      (primrec_prod (primrec_pow.comp fst)
        (primrec_rel (succ.comp (Primrec₂.natPair.comp (fst.comp snd)
          (list_length.comp (snd.comp snd)))))))

theorem primrec₂_exPairs : Primrec₂ exPairs :=
  list_map (list_range.comp fst)
    (Primrec.pair (succ.comp snd)
      (Primrec.ite (Primrec.eq.comp snd (snd.comp fst)) (succ.comp snd)
        (succ.comp (nat_add.comp (fst.comp fst) snd)))).to₂

theorem primrec_exProj : Primrec fun p : (ℕ × ℕ) × Expr => exProj p.1.1 p.1.2 p.2 :=
  primrec_proj (primrec_idProj.comp (fst.comp fst))
    (primrec₂_selAll.comp (primrec₂_exPairs.comp (fst.comp fst) (snd.comp fst))
      (primrec_prod (primrec_pow.comp (fst.comp fst)) snd))

theorem primrec₂_tr : Primrec₂ tr := by
  have hp : Primrec fun p : ℕ × ((RawFormula × RawFormula) × (Expr × Expr)) => pow p.1 :=
    primrec_pow.comp fst
  refine primrec₂_of_rec (α := ℕ) (σ := Expr) tr
    (z := fun N => .diff (pow N) (pow N)) (primrec_diff primrec_pow primrec_pow)
    (e := fun N p => .sel (p.1 + 1) (p.2 + 1) (pow N))
    (primrec_sel (succ.comp (fst.comp snd)) (succ.comp (snd.comp snd))
      (primrec_pow.comp fst)).to₂
    (r := fun N p => trRel N p.1 p.2)
    (primrec_trRel.comp (Primrec.pair fst (Primrec.pair (fst.comp snd) (snd.comp snd)))).to₂
    (i := fun N p => .diff (pow N) (.diff p.2.1 p.2.2))
    (primrec_diff hp (primrec_diff (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd)))).to₂
    (l := fun N p => .diff (pow N) (exProj N p.1.1 (.diff (pow N) p.2)))
    (primrec_diff (primrec_pow.comp fst)
      (primrec_exProj.comp (Primrec.pair (Primrec.pair fst (fst.comp (fst.comp snd)))
        (primrec_diff (primrec_pow.comp fst) (snd.comp snd))))).to₂
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

theorem primrec_bnd : Primrec bnd :=
  list_foldr (h := fun (_ : RawFormula) (q : ℕ × ℕ) => max q.1 q.2)
    (list_map primrec_atoms
      (succ.comp (succ.comp (Primrec₂.natPair.comp (fst.comp snd) (snd.comp snd)))).to₂)
    (const 1) (nat_max.comp (fst.comp snd) (snd.comp snd)).to₂

theorem primrec_schema : Primrec schema :=
  list_map (list_range.comp primrec_bnd)
    (Primrec.ite (Primrec.eq.comp snd (const 0)) (const 1)
      (snd.comp (Primrec.unpair.comp (nat_sub.comp snd (const 1))))).to₂

theorem primrec_inst : @Primrec RawFormula Instance _ Spec.primcodable inst := by
  let _ := Spec.primcodable
  refine Primrec.encode_iff.1 ?_
  have h : Primrec fun φ : RawFormula =>
      Nat.pair (Encodable.encode (schema φ))
        (Nat.pair (Encodable.encode accS)
          (Encodable.encode (Expr.prod (.ext 0) (tr (φ.varBound + 1) φ)))) :=
    Primrec₂.natPair.comp (Primrec.encode.comp primrec_schema)
      (Primrec₂.natPair.comp (const _)
        (Primrec.encode.comp (primrec_prod (primrec_ext (const 0))
          (primrec₂_tr.comp (succ.comp primrec_varBound) Primrec.id))))
  exact h.of_eq fun _ => rfl

end RAProof
