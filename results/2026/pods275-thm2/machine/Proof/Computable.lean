import Spec
import Proof.Defs

/-!
# The reduction is primitive recursive
-/

open Problem Cslib.Logic.FO Primrec

namespace Red

/-! ### Terms and atoms -/

theorem pr_rel : Primrec Atom.rel :=
  fst.comp (Primrec.of_equiv (e := Spec.atomEquiv))

theorem pr_args : Primrec Atom.args :=
  snd.comp (Primrec.of_equiv (e := Spec.atomEquiv))

theorem pr_atom {α : Type*} [Primcodable α] {f : α → ℕ} {g : α → List Term} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => (⟨f a, g a⟩ : Atom) :=
  Spec.primrec_atom_mk.comp hf hg

theorem pr_var' {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec fun a => Term.var (f a) :=
  Spec.primrec_var.comp hf

theorem pr_sumElim {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → σ} {g : β → σ} (hf : Primrec f) (hg : Primrec g) : Primrec (Sum.elim f g) :=
  (sumCasesOn (f := id) (g := fun _ a => f a) (h := fun _ b => g b) Primrec.id
    (hf.comp snd).to₂ (hg.comp snd).to₂).of_eq fun x => by cases x <;> rfl

theorem pr_sumElim₂ {γ α β σ : Type*} [Primcodable γ] [Primcodable α] [Primcodable β]
    [Primcodable σ] {f : γ → α → σ} {g : γ → β → σ} (hf : Primrec₂ f) (hg : Primrec₂ g) :
    Primrec₂ fun c (x : α ⊕ β) => Sum.elim (f c) (g c) x := by
  have h : Primrec fun p : γ × (α ⊕ β) => Sum.elim (f p.1) (g p.1) p.2 :=
    (sumCasesOn (f := Prod.snd) (g := fun p a => f p.1 a) (h := fun p b => g p.1 b) snd
      (hf.comp (fst.comp fst) snd).to₂ (hg.comp (fst.comp fst) snd).to₂).of_eq
      (fun x => by rcases x with ⟨c, x | x⟩ <;> rfl)
  exact h.to₂

theorem pr_renameTerm : Primrec₂ renameTerm := by
  have h1 : Primrec₂ fun (j : ℕ) (s : ℕ) => (Sum.inl (Nat.pair j (s + 1)) : ℕ ⊕ (ℕ ⊕ Bool)) :=
    (sumInl.comp (Primrec₂.natPair.comp fst (succ.comp snd))).to₂
  have h2 : Primrec₂ fun (_ : ℕ) (x : ℕ ⊕ Bool) => (Sum.inr x : ℕ ⊕ (ℕ ⊕ Bool)) :=
    (sumInr.comp snd).to₂
  have h3 := pr_sumElim₂ h1 h2
  have h4 : Primrec₂ fun (j : ℕ) (t : Term) => Spec.termEquiv.symm
      (Sum.elim (fun s => Sum.inl (Nat.pair j (s + 1))) (fun x => Sum.inr x)
        (Spec.termEquiv t)) :=
    ((Primrec.of_equiv_symm (e := Spec.termEquiv)).comp
      (h3.comp fst ((Primrec.of_equiv (e := Spec.termEquiv)).comp snd))).to₂
  refine h4.of_eq fun j t => ?_
  cases t <;> rfl

theorem pr_renameAtom : Primrec₂ renameAtom := by
  have h : Primrec fun p : ℕ × Atom => (⟨p.2.rel, p.2.args.map (renameTerm p.1)⟩ : Atom) :=
    pr_atom (pr_rel.comp snd) (list_map (pr_args.comp snd)
      (pr_renameTerm.comp (fst.comp fst) snd).to₂)
  exact h.to₂

theorem pr_venusAtom : Primrec venusAtom :=
  pr_atom pr_rel (list_map pr_args (const Term.venus).to₂)

theorem pr_tup : Primrec tup :=
  (list_map list_range (pr_var' (α := ℕ × ℕ) snd).to₂).of_eq fun _ => rfl

theorem pr_tupSub : Primrec₂ tupSub := by
  have h : Primrec fun p : ℕ × ℕ => (List.range (p.1 + 1)).map fun k =>
      if k = p.2 + 1 then Term.var (p.1 + 1) else Term.var k :=
    list_map (list_range.comp (succ.comp fst))
      (Primrec.ite (Primrec.eq.comp snd (succ.comp (snd.comp fst)))
        (pr_var' (succ.comp (fst.comp fst))) (pr_var' snd)).to₂
  exact h.to₂

theorem pr_atT : Primrec₂ atT :=
  (pr_atom ((nat_add.comp (nat_mul.comp (const 4) snd) (const 4)))
    (pr_tup.comp (succ.comp fst))).to₂

theorem pr_atTSub {α : Type*} [Primcodable α] {f g h : α → ℕ} (hf : Primrec f) (hg : Primrec g)
    (hh : Primrec h) : Primrec fun a => atTSub (f a) (g a) (h a) :=
  pr_atom (nat_add.comp (nat_mul.comp (const 4) hg) (const 4)) (pr_tupSub.comp hf hh)

theorem pr_atS : Primrec₂ atS :=
  (pr_atom ((nat_add.comp (nat_mul.comp (const 4) snd) (const 5)))
    (list_append.comp (pr_tup.comp (succ.comp fst))
      (list_cons.comp (pr_var' (succ.comp fst)) (const [])))).to₂

theorem pr_atE : Primrec₂ atE :=
  (pr_atom (const nE) (list_cons.comp (const (Term.var 0))
    (list_cons.comp (pr_var' (succ.comp fst))
      (list_cons.comp (pr_var' (succ.comp snd)) (const []))))).to₂

theorem pr_atP : Primrec₂ atP :=
  (pr_atom (nat_add.comp (nat_mul.comp (const 4)
      (Primrec₂.natPair.comp fst (list_length.comp snd))) (const 3))
    (list_cons.comp (const (Term.var 0))
      (list_map snd (pr_var' (succ.comp snd)).to₂))).to₂

/-! ### Pieces -/

def pieceEquiv : Piece ≃ (CQ × ℕ) ⊕ ((CQ × Atom × ℕ) ⊕ ((CQ × Atom × Atom × ℕ) ⊕ (ℕ × ℕ))) where
  toFun
    | .p0 P K => .inl (P, K)
    | .p1 P X K => .inr (.inl (P, X, K))
    | .p2 P X Y K => .inr (.inr (.inl (P, X, Y, K)))
    | .deg s n => .inr (.inr (.inr (s, n)))
  invFun
    | .inl (P, K) => .p0 P K
    | .inr (.inl (P, X, K)) => .p1 P X K
    | .inr (.inr (.inl (P, X, Y, K))) => .p2 P X Y K
    | .inr (.inr (.inr (s, n))) => .deg s n
  left_inv p := by cases p <;> rfl
  right_inv s := by rcases s with ⟨P, K⟩ | ⟨P, X, K⟩ | ⟨P, X, Y, K⟩ | ⟨s, n⟩ <;> rfl

instance primcodablePiece : Primcodable Piece := Primcodable.ofEquiv _ pieceEquiv

theorem pr_p1 {α : Type*} [Primcodable α] {f : α → CQ} {g : α → Atom} {h : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => Piece.p1 (f a) (g a) (h a) :=
  ((Primrec.of_equiv_symm (e := pieceEquiv)).comp
    (sumInr.comp (sumInl.comp (Primrec.pair hf (Primrec.pair hg hh))))).of_eq fun _ => rfl

theorem pr_p0 {α : Type*} [Primcodable α] {f : α → CQ} {h : α → ℕ}
    (hf : Primrec f) (hh : Primrec h) : Primrec fun a => Piece.p0 (f a) (h a) :=
  ((Primrec.of_equiv_symm (e := pieceEquiv)).comp
    (sumInl.comp (Primrec.pair hf hh))).of_eq fun _ => rfl

theorem pr_p2 {α : Type*} [Primcodable α] {f : α → CQ} {g g' : α → Atom} {h : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) (hg' : Primrec g') (hh : Primrec h) :
    Primrec fun a => Piece.p2 (f a) (g a) (g' a) (h a) :=
  ((Primrec.of_equiv_symm (e := pieceEquiv)).comp
    (sumInr.comp (sumInr.comp (sumInl.comp
      (Primrec.pair hf (Primrec.pair hg (Primrec.pair hg' hh))))))).of_eq fun _ => rfl

theorem pr_deg {α : Type*} [Primcodable α] {f h : α → ℕ}
    (hf : Primrec f) (hh : Primrec h) : Primrec fun a => Piece.deg (f a) (h a) :=
  ((Primrec.of_equiv_symm (e := pieceEquiv)).comp
    (sumInr.comp (sumInr.comp (sumInr.comp (Primrec.pair hf hh))))).of_eq fun _ => rfl

theorem pr_degAt : Primrec₂ degAt :=
  (pr_atom fst (list_append.comp (pr_tup.comp snd)
    (list_cons.comp (pr_var' snd) (const [])))).to₂

theorem pr_degAt' : Primrec₂ degAt' :=
  (pr_atom fst (list_append.comp (pr_tup.comp snd)
    (list_cons.comp (pr_var' (succ.comp snd)) (const [])))).to₂

def posSum : (CQ × ℕ) ⊕ ((CQ × Atom × ℕ) ⊕ ((CQ × Atom × Atom × ℕ) ⊕ (ℕ × ℕ))) →
    List (CQ × ℕ) :=
  Sum.elim (fun x => [(x.1, x.2)]) (Sum.elim (fun x => [(x.1, x.2.2)])
    (Sum.elim (fun x => [(x.1, x.2.2.2), (x.1 ++ [x.2.1, x.2.2.1], x.2.2.2)])
      (fun x => [([degAt x.1 x.2, degAt' x.1 x.2], x.2 + 2), ([], x.2)])))

def negSum : (CQ × ℕ) ⊕ ((CQ × Atom × ℕ) ⊕ ((CQ × Atom × Atom × ℕ) ⊕ (ℕ × ℕ))) →
    List (CQ × ℕ) :=
  Sum.elim (fun _ => []) (Sum.elim (fun x => [(x.1 ++ [x.2.1], x.2.2)])
    (Sum.elim (fun x => [(x.1 ++ [x.2.1], x.2.2.2), (x.1 ++ [x.2.2.1], x.2.2.2)])
      (fun x => [([degAt x.1 x.2], x.2 + 1), ([degAt x.1 x.2], x.2 + 1)])))

theorem pr_posSum : Primrec posSum := by
  have h0 : Primrec fun x : CQ × ℕ => [(x.1, x.2)] :=
    list_cons.comp (Primrec.pair fst snd) (const [])
  have h1 : Primrec fun x : CQ × Atom × ℕ => [(x.1, x.2.2)] :=
    list_cons.comp (Primrec.pair fst (snd.comp snd)) (const [])
  have h2 : Primrec fun x : CQ × Atom × Atom × ℕ =>
      [(x.1, x.2.2.2), (x.1 ++ [x.2.1, x.2.2.1], x.2.2.2)] :=
    list_cons.comp (Primrec.pair fst (snd.comp (snd.comp snd)))
      (list_cons.comp (Primrec.pair (list_append.comp fst
        (list_cons.comp (fst.comp snd) (list_cons.comp (fst.comp (snd.comp snd)) (const []))))
        (snd.comp (snd.comp snd))) (const []))
  have h3 : Primrec fun x : ℕ × ℕ => [([degAt x.1 x.2, degAt' x.1 x.2], x.2 + 2), ([], x.2)] :=
    list_cons.comp (Primrec.pair (list_cons.comp (pr_degAt.comp fst snd)
        (list_cons.comp (pr_degAt'.comp fst snd) (const []))) (nat_add.comp snd (const 2)))
      (list_cons.comp (Primrec.pair (const []) snd) (const []))
  exact pr_sumElim h0 (pr_sumElim h1 (pr_sumElim h2 h3))

theorem pr_negSum : Primrec negSum := by
  have h0 : Primrec fun _ : CQ × ℕ => ([] : List (CQ × ℕ)) := const []
  have h1 : Primrec fun x : CQ × Atom × ℕ => [(x.1 ++ [x.2.1], x.2.2)] :=
    list_cons.comp (Primrec.pair (list_append.comp fst (list_cons.comp (fst.comp snd) (const [])))
      (snd.comp snd)) (const [])
  have h2 : Primrec fun x : CQ × Atom × Atom × ℕ =>
      [(x.1 ++ [x.2.1], x.2.2.2), (x.1 ++ [x.2.2.1], x.2.2.2)] :=
    list_cons.comp (Primrec.pair (list_append.comp fst (list_cons.comp (fst.comp snd) (const [])))
        (snd.comp (snd.comp snd)))
      (list_cons.comp (Primrec.pair (list_append.comp fst
        (list_cons.comp (fst.comp (snd.comp snd)) (const [])))
        (snd.comp (snd.comp snd))) (const []))
  have h3 : Primrec fun x : ℕ × ℕ => [([degAt x.1 x.2], x.2 + 1), ([degAt x.1 x.2], x.2 + 1)] :=
    list_cons.comp (Primrec.pair (list_cons.comp (pr_degAt.comp fst snd) (const []))
        (succ.comp snd))
      (list_cons.comp (Primrec.pair (list_cons.comp (pr_degAt.comp fst snd) (const []))
        (succ.comp snd)) (const []))
  exact pr_sumElim h0 (pr_sumElim h1 (pr_sumElim h2 h3))

theorem pr_pos : Primrec Piece.pos :=
  (pr_posSum.comp (Primrec.of_equiv (e := pieceEquiv))).of_eq fun p => by cases p <;> rfl

theorem pr_neg : Primrec Piece.neg :=
  (pr_negSum.comp (Primrec.of_equiv (e := pieceEquiv))).of_eq fun p => by cases p <;> rfl

/-! ### Pieces of formulas -/

theorem pr_code {α : Type*} [Primcodable α] {f : α → RawFormula} (hf : Primrec f) :
    Primrec fun a => (f a).toNat :=
  Primrec.encode.comp hf

theorem pr_own_falsum : Primrec fun N => own N .falsum := by
  have h : Primrec fun N : ℕ => [Piece.p0 [atT N 0] (N + 1)] :=
    list_cons.comp (pr_p0 (list_cons.comp (pr_atT.comp Primrec.id (const 0)) (const []))
      succ) (const [])
  exact h.of_eq fun _ => rfl

theorem pr_own_equal : Primrec₂ fun N (p : ℕ × ℕ) => own N (.equal p.1 p.2) := by
  have hc : Primrec fun q : ℕ × (ℕ × ℕ) => (RawFormula.equal q.2.1 q.2.2).toNat :=
    pr_code (RawFormula.primrec_equal (fst.comp snd) (snd.comp snd))
  have hE : Primrec fun q : ℕ × (ℕ × ℕ) => atE q.2.1 q.2.2 :=
    pr_atE.comp (fst.comp snd) (snd.comp snd)
  have hT : Primrec fun q : ℕ × (ℕ × ℕ) => atT q.1 (RawFormula.equal q.2.1 q.2.2).toNat :=
    pr_atT.comp fst hc
  have h : Primrec fun q : ℕ × (ℕ × ℕ) =>
      [Piece.p1 [atT q.1 (RawFormula.equal q.2.1 q.2.2).toNat] (atE q.2.1 q.2.2) (q.1 + 1),
        Piece.p1 [atE q.2.1 q.2.2] (atT q.1 (RawFormula.equal q.2.1 q.2.2).toNat) (q.1 + 1)] :=
    list_cons.comp (pr_p1 (list_cons.comp hT (const [])) hE (succ.comp fst))
      (list_cons.comp (pr_p1 (list_cons.comp hE (const [])) hT (succ.comp fst)) (const []))
  exact (h.of_eq fun _ => rfl).to₂

theorem pr_own_rel : Primrec₂ fun N (p : ℕ × List ℕ) => own N (.rel p.1 p.2) := by
  have hc : Primrec fun q : ℕ × (ℕ × List ℕ) => (RawFormula.rel q.2.1 q.2.2).toNat :=
    pr_code (RawFormula.primrec_rel (fst.comp snd) (snd.comp snd))
  have hE : Primrec fun q : ℕ × (ℕ × List ℕ) => atP q.2.1 q.2.2 :=
    pr_atP.comp (fst.comp snd) (snd.comp snd)
  have hT : Primrec fun q : ℕ × (ℕ × List ℕ) => atT q.1 (RawFormula.rel q.2.1 q.2.2).toNat :=
    pr_atT.comp fst hc
  have h : Primrec fun q : ℕ × (ℕ × List ℕ) =>
      [Piece.p1 [atT q.1 (RawFormula.rel q.2.1 q.2.2).toNat] (atP q.2.1 q.2.2) (q.1 + 1),
        Piece.p1 [atP q.2.1 q.2.2] (atT q.1 (RawFormula.rel q.2.1 q.2.2).toNat) (q.1 + 1)] :=
    list_cons.comp (pr_p1 (list_cons.comp hT (const [])) hE (succ.comp fst))
      (list_cons.comp (pr_p1 (list_cons.comp hE (const [])) hT (succ.comp fst)) (const []))
  exact (h.of_eq fun _ => rfl).to₂

theorem pr_own_imp : Primrec₂ fun N (p : (RawFormula × RawFormula) × (List Piece × List Piece)) =>
    own N (.imp p.1.1 p.1.2) ++ (p.2.1 ++ p.2.2) := by
  let A := (RawFormula × RawFormula) × (List Piece × List Piece)
  have hc : Primrec fun q : ℕ × A => (RawFormula.imp q.2.1.1 q.2.1.2).toNat :=
    pr_code (RawFormula.primrec_imp (fst.comp (fst.comp snd)) (snd.comp (fst.comp snd)))
  have hT : Primrec fun q : ℕ × A => atT q.1 (RawFormula.imp q.2.1.1 q.2.1.2).toNat :=
    pr_atT.comp fst hc
  have hT1 : Primrec fun q : ℕ × A => atT q.1 q.2.1.1.toNat :=
    pr_atT.comp fst (pr_code (fst.comp (fst.comp snd)))
  have hT2 : Primrec fun q : ℕ × A => atT q.1 q.2.1.2.toNat :=
    pr_atT.comp fst (pr_code (snd.comp (fst.comp snd)))
  have h : Primrec fun q : ℕ × A =>
      [Piece.p1 [atT q.1 (RawFormula.imp q.2.1.1 q.2.1.2).toNat, atT q.1 q.2.1.1.toNat]
          (atT q.1 q.2.1.2.toNat) (q.1 + 1),
        Piece.p1 [atT q.1 q.2.1.2.toNat] (atT q.1 (RawFormula.imp q.2.1.1 q.2.1.2).toNat)
          (q.1 + 1),
        Piece.p2 [] (atT q.1 (RawFormula.imp q.2.1.1 q.2.1.2).toNat) (atT q.1 q.2.1.1.toNat)
          (q.1 + 1)] ++ (q.2.2.1 ++ q.2.2.2) :=
    list_append.comp
      (list_cons.comp (pr_p1 (list_cons.comp hT (list_cons.comp hT1 (const []))) hT2
          (succ.comp fst))
        (list_cons.comp (pr_p1 (list_cons.comp hT2 (const [])) hT (succ.comp fst))
          (list_cons.comp (pr_p2 (const []) hT hT1 (succ.comp fst)) (const []))))
      (list_append.comp (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd)))
  exact (h.of_eq fun _ => rfl).to₂

theorem pr_own_all : Primrec₂ fun N (p : (ℕ × RawFormula) × List Piece) =>
    own N (.all p.1.1 p.1.2) ++ p.2 := by
  let A := (ℕ × RawFormula) × List Piece
  have hc : Primrec fun q : ℕ × A => (RawFormula.all q.2.1.1 q.2.1.2).toNat :=
    pr_code (RawFormula.primrec_all (fst.comp (fst.comp snd)) (snd.comp (fst.comp snd)))
  have hT : Primrec fun q : ℕ × A => atT q.1 (RawFormula.all q.2.1.1 q.2.1.2).toNat :=
    pr_atT.comp fst hc
  have hTs : Primrec fun q : ℕ × A => atTSub q.1 q.2.1.2.toNat q.2.1.1 :=
    pr_atTSub fst (pr_code (snd.comp (fst.comp snd))) (fst.comp (fst.comp snd))
  have hS : Primrec fun q : ℕ × A => atS q.1 (RawFormula.all q.2.1.1 q.2.1.2).toNat :=
    pr_atS.comp fst hc
  have h : Primrec fun q : ℕ × A =>
      [Piece.p1 [atT q.1 (RawFormula.all q.2.1.1 q.2.1.2).toNat]
          (atTSub q.1 q.2.1.2.toNat q.2.1.1) (q.1 + 2),
        Piece.p1 [atS q.1 (RawFormula.all q.2.1.1 q.2.1.2).toNat,
            atTSub q.1 q.2.1.2.toNat q.2.1.1]
          (atT q.1 (RawFormula.all q.2.1.1 q.2.1.2).toNat) (q.1 + 2),
        Piece.deg (nS (RawFormula.all q.2.1.1 q.2.1.2).toNat) (q.1 + 1)] ++ q.2.2 :=
    list_append.comp
      (list_cons.comp (pr_p1 (list_cons.comp hT (const [])) hTs (nat_add.comp fst (const 2)))
        (list_cons.comp (pr_p1 (list_cons.comp hS (list_cons.comp hTs (const []))) hT
            (nat_add.comp fst (const 2)))
          (list_cons.comp (pr_deg (nat_add.comp (nat_mul.comp (const 4) hc) (const 5))
            (succ.comp fst)) (const []))))
      (snd.comp snd)
  exact (h.of_eq fun _ => rfl).to₂

theorem pr_pieces : Primrec₂ pieces :=
  RawFormula.primrec₂_of_rec pieces pr_own_falsum pr_own_equal pr_own_rel pr_own_imp
    pr_own_all (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl)

theorem pr_clo : Primrec clo := by
  have h : Primrec fun ψ : RawFormula =>
      (List.range ψ.varBound).foldr (fun i φ => RawFormula.ex i φ) ψ :=
    list_foldr (list_range.comp RawFormula.primrec_varBound) Primrec.id
      (RawFormula.primrec_ex (fst.comp snd) (snd.comp snd)).to₂
  exact h.of_eq fun _ => rfl

theorem pr_NN : Primrec NN := RawFormula.primrec_varBound.comp pr_clo

theorem pr_allPieces : Primrec allPieces := by
  have h : Primrec fun ψ : RawFormula =>
      Piece.p1 [] (atT (NN ψ) (clo ψ).toNat) (NN ψ + 1) :: Piece.p1 [] atErefl 2 ::
        Piece.deg nE 2 :: pieces (NN ψ) (clo ψ) :=
    list_cons.comp (pr_p1 (const []) (pr_atT.comp pr_NN (pr_code pr_clo)) (succ.comp pr_NN))
      (list_cons.comp (const _) (list_cons.comp (const _) (pr_pieces.comp pr_NN pr_clo)))
  exact h.of_eq fun _ => rfl

theorem pr_srcA : Primrec srcA :=
  (list_flatMap pr_allPieces (pr_pos.comp snd).to₂).of_eq fun _ => rfl

theorem pr_srcB : Primrec srcB :=
  (list_flatMap pr_allPieces (pr_neg.comp snd).to₂).of_eq fun _ => rfl

theorem pr_srcSmall : Primrec srcSmall :=
  (list_append.comp (list_append.comp pr_srcB pr_srcB) (const _)).of_eq fun _ => rfl

theorem pr_srcBig : Primrec srcBig :=
  (list_append.comp pr_srcA pr_srcA).of_eq fun _ => rfl

theorem pr_goodOf : Primrec goodOf := by
  have h : Primrec fun ψ : RawFormula =>
      (⟨nV, [Term.venus, Term.venus]⟩ : Atom) :: ⟨nR, [Term.venus, Term.venus]⟩ ::
        ((srcSmall ψ ++ srcBig ψ).flatMap Prod.fst).map venusAtom :=
    list_cons.comp (const _) (list_cons.comp (const _)
      (list_map (list_flatMap (list_append.comp pr_srcSmall pr_srcBig) (fst.comp snd).to₂)
        (pr_venusAtom.comp snd).to₂))
  exact h.of_eq fun _ => rfl

theorem pr_relat_mars : Primrec fun p : CQ × ℕ => relat Term.mars p.1 p.2 := by
  have h : Primrec fun p : CQ × ℕ => p.1 ++ planet Term.mars ++
      (List.range p.2).map fun j => (⟨nV, [Term.mars, Term.var j]⟩ : Atom) :=
    list_append.comp (list_append.comp fst (const _))
      (list_map (list_range.comp snd) (pr_atom (const nV) (list_cons.comp (const _)
        (list_cons.comp (pr_var' snd) (const [])))).to₂)
  exact h.of_eq fun _ => rfl

theorem pr_small : Primrec small := by
  have h : Primrec fun ψ : RawFormula => (srcSmall ψ).map fun p =>
      goodOf ψ ++ planet Term.mars ++ relat Term.mars p.1 p.2 :=
    list_map pr_srcSmall (list_append.comp (list_append.comp (pr_goodOf.comp fst) (const _))
      (pr_relat_mars.comp snd)).to₂
  exact h.of_eq fun _ => rfl

theorem pr_alien {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec fun a => alien (f a) :=
  pr_var' (Primrec₂.natPair.comp hf (const 0))

theorem pr_planet {α : Type*} [Primcodable α] {f : α → Term} (hf : Primrec f) :
    Primrec fun a => planet (f a) :=
  list_cons.comp (pr_atom (const nR) (list_cons.comp (const _) (list_cons.comp hf (const []))))
    (list_cons.comp (pr_atom (const nR) (list_cons.comp hf (list_cons.comp (const _)
      (const [])))) (const []))

theorem pr_clique : Primrec clique := by
  have h : Primrec fun m : ℕ => (List.range m).flatMap fun a =>
      (List.range m).flatMap fun b =>
        if b = a then [] else [(⟨nR, [alien a, alien b]⟩ : Atom)] :=
    list_flatMap list_range (list_flatMap (list_range.comp fst)
      (Primrec.ite (Primrec.eq.comp snd (snd.comp fst)) (const [])
        (list_cons.comp (pr_atom (const nR) (list_cons.comp (pr_alien (snd.comp fst))
          (list_cons.comp (pr_alien snd) (const [])))) (const []))).to₂).to₂
  exact h.of_eq fun _ => rfl

theorem pr_disj : Primrec₂ disj := by
  have h : Primrec fun q : ℕ × (CQ × ℕ) => q.2.1.map (renameAtom q.1) ++ planet (alien q.1) ++
      (List.range q.2.2).map fun s =>
        (⟨nV, [alien q.1, Term.var (Nat.pair q.1 (s + 1))]⟩ : Atom) :=
    list_append.comp (list_append.comp
        (list_map (fst.comp snd) (pr_renameAtom.comp (fst.comp fst) snd).to₂)
        (pr_planet (pr_alien fst)))
      (list_map (list_range.comp (snd.comp snd)) (pr_atom (const nV)
        (list_cons.comp (pr_alien (fst.comp fst)) (list_cons.comp
          (pr_var' (Primrec₂.natPair.comp (fst.comp fst) (succ.comp snd))) (const [])))).to₂)
  exact (h.of_eq fun _ => rfl).to₂

theorem pr_cqize : Primrec cqize := by
  have h1 : Primrec₂ fun (L : List (CQ × ℕ)) (j : ℕ) =>
      Option.casesOn (motive := fun _ => CQ) L[j]? [] fun p => disj j p :=
    (option_casesOn (list_getElem?.comp fst snd) (const [])
      (pr_disj.comp (snd.comp fst) snd).to₂).to₂
  have h : Primrec fun L : List (CQ × ℕ) => clique L.length ++
      (List.range L.length).flatMap fun j =>
        Option.casesOn (motive := fun _ => CQ) L[j]? [] fun p => disj j p :=
    list_append.comp (pr_clique.comp list_length)
      (list_flatMap (list_range.comp list_length) h1)
  refine h.of_eq fun L => ?_
  unfold cqize
  congr 1
  congr 1
  funext j
  cases L[j]? <;> rfl

theorem pr_big : Primrec big := pr_cqize.comp pr_srcBig

attribute [local instance] Spec.primcodable

theorem computable_T : Computable T :=
  (Spec.primrec_mk.comp pr_small pr_big).to_comp

end Red
