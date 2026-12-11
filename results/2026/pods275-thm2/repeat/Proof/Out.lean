import Proof.Glue
import Proof.Defin

/-!
# The output structure of the reduction, described semantically

Elements are tagged 10-tuples of elements of the FINSAT instance `A`:

* `cq t` (a disjunct of `Φ_s`, for a small monomial `(t, ii)`), `big` (the CQ `φ_b`);
* atoms: `am t ak` (an atom of a monomial), `gd t sk`, `gR t`, `gV t`, `pS1 t`, `pS2 t`,
  `vS t r` (the gadget atoms of a disjunct of `Φ_s`), `cl t t'`, `pB1 t`, `pB2 t`, `vB t r`
  (the gadget atoms of `φ_b`);
* positions: `slot` (one per element of `A`: argument indices), `extra` (the last argument
  index), and name positions `nSym sk`, `nR`, `nV`, `nVar t r`, `nAl t` (every tuple).

A monomial index `ii` sits in the coordinates `0..4`; the parameter of an atom (or the element of
a variable) in coordinate `5`; the second index of a clique atom in coordinates `5..9`.
-/

namespace Proof

open Problem DescriptiveComplexity FinSat

/-- Output tags. -/
inductive OT
  | cq (t : MT) | big
  | am (t : MT) (ak : AK) | gd (t : MT) (sk : SK) | gR (t : MT) | gV (t : MT)
  | pS1 (t : MT) | pS2 (t : MT) | vS (t : MT) (r : RK)
  | cl (t t' : MT) | pB1 (t : MT) | pB2 (t : MT) | vB (t : MT) (r : RK)
  | slot | extra | nSym (sk : SK) | nR | nV | nVar (t : MT) (r : RK) | nAl (t : MT)
  deriving DecidableEq

/-- An injective code of the output tags into a finite type. -/
def OT.code : OT → Fin 21 × MT × MT × AK × SK × RK
  | .cq t => (0, t, .one, .gX, .U, .X)
  | .big => (1, .one, .one, .gX, .U, .X)
  | .am t ak => (2, t, .one, ak, .U, .X)
  | .gd t sk => (3, t, .one, .gX, sk, .X)
  | .gR t => (4, t, .one, .gX, .U, .X)
  | .gV t => (5, t, .one, .gX, .U, .X)
  | .pS1 t => (6, t, .one, .gX, .U, .X)
  | .pS2 t => (7, t, .one, .gX, .U, .X)
  | .vS t r => (8, t, .one, .gX, .U, r)
  | .cl t t' => (9, t, t', .gX, .U, .X)
  | .pB1 t => (10, t, .one, .gX, .U, .X)
  | .pB2 t => (11, t, .one, .gX, .U, .X)
  | .vB t r => (12, t, .one, .gX, .U, r)
  | .slot => (13, .one, .one, .gX, .U, .X)
  | .extra => (14, .one, .one, .gX, .U, .X)
  | .nSym sk => (15, .one, .one, .gX, sk, .X)
  | .nR => (16, .one, .one, .gX, .U, .X)
  | .nV => (17, .one, .one, .gX, .U, .X)
  | .nVar t r => (18, t, .one, .gX, .U, r)
  | .nAl t => (19, t, .one, .gX, .U, .X)

theorem OT.code_injective : Function.Injective OT.code := by
  intro x y h
  cases x <;> cases y <;> simp_all [OT.code]

instance : Finite OT := Finite.of_injective _ OT.code_injective

/-- Atom tags. -/
def OT.isAtom : OT → Prop
  | .am _ _ | .gd _ _ | .gR _ | .gV _ | .pS1 _ | .pS2 _ | .vS _ _ | .cl _ _ | .pB1 _ | .pB2 _
  | .vB _ _ => True
  | _ => False

/-- Position tags. -/
def OT.isPos : OT → Prop
  | .slot | .extra | .nSym _ | .nR | .nV | .nVar _ _ | .nAl _ => True
  | _ => False

/-- Index of a clause kind. -/
def Kind.idx : Kind → ℕ
  | .and => 0 | .or => 1 | .all => 2 | .ex => 3 | .eq => 4 | .neq => 5 | .pos => 6 | .neg => 7

theorem Kind.idx_lt (k : Kind) : k.idx < 8 := by cases k <;> decide

theorem Kind.idx_inj {k k' : Kind} (h : k.idx = k'.idx) : k = k' := by
  cases k <;> cases k' <;> simp_all [Kind.idx]

/-- Index of a symbol kind. -/
def SK.idx : SK → ℕ
  | .U => 0 | .T => 1 | .R => 2 | .Sel k => 3 + k.idx

/-- Index of a role. -/
def RK.idx : RK → ℕ
  | .X => 0 | .Y => 1 | .Y2 => 2 | .Z => 3 | .Z0 => 4 | .W => 5

/-- Index of a monomial tag. -/
def MT.idx : MT → ℕ
  | .one => 0 | .wfA => 1 | .sRoot => 2 | .sAnd => 3 | .sOr => 4 | .sAll => 5 | .sEx => 6
  | .sEq => 7 | .sPos => 8 | .bRoot => 9 | .bNode1 => 10 | .bAnd => 11 | .bOr => 12
  | .bAll => 13 | .bEx => 14 | .bEq => 15 | .bNeq => 16 | .bPos => 17 | .bNeg => 18
  | .sNode k c => 19 + 2 * k.idx + (if c then 1 else 0)
  | .bNode2 k k' => 35 + 8 * k.idx + k'.idx

theorem SK.idx_lt (sk : SK) : sk.idx < 11 := by
  cases sk with
  | Sel k => simp [SK.idx]; have := Kind.idx_lt k; omega
  | _ => simp [SK.idx]

theorem RK.idx_lt (r : RK) : r.idx < 6 := by cases r <;> simp [RK.idx]

theorem MT.idx_lt (t : MT) : t.idx < 99 := by
  cases t <;> simp [MT.idx]
  · rename_i k c; have := Kind.idx_lt k; split_ifs <;> omega
  · rename_i k k'; have := Kind.idx_lt k; have := Kind.idx_lt k'; omega

/-- Decoding a kind index. -/
def Kind.ofIdx : ℕ → Kind
  | 0 => .and | 1 => .or | 2 => .all | 3 => .ex | 4 => .eq | 5 => .neq | 6 => .pos | _ => .neg

theorem Kind.ofIdx_idx (k : Kind) : Kind.ofIdx k.idx = k := by cases k <;> rfl

/-- Decoding a symbol kind index. -/
def SK.ofIdx : ℕ → SK
  | 0 => .U | 1 => .T | 2 => .R | n => .Sel (Kind.ofIdx (n - 3))

theorem SK.ofIdx_idx (sk : SK) : SK.ofIdx sk.idx = sk := by
  cases sk with
  | Sel k => cases k <;> rfl
  | _ => rfl

/-- Decoding a role index. -/
def RK.ofIdx : ℕ → RK
  | 0 => .X | 1 => .Y | 2 => .Y2 | 3 => .Z | 4 => .Z0 | _ => .W

theorem RK.ofIdx_idx (r : RK) : RK.ofIdx r.idx = r := by cases r <;> rfl

/-- Decoding a monomial tag index. -/
def MT.ofIdx (n : ℕ) : MT :=
  match n with
  | 0 => .one | 1 => .wfA | 2 => .sRoot | 3 => .sAnd | 4 => .sOr | 5 => .sAll | 6 => .sEx
  | 7 => .sEq | 8 => .sPos | 9 => .bRoot | 10 => .bNode1 | 11 => .bAnd | 12 => .bOr
  | 13 => .bAll | 14 => .bEx | 15 => .bEq | 16 => .bNeq | 17 => .bPos | 18 => .bNeg
  | n => if n < 35 then .sNode (Kind.ofIdx ((n - 19) / 2)) ((n - 19) % 2 == 1)
    else .bNode2 (Kind.ofIdx ((n - 35) / 8)) (Kind.ofIdx ((n - 35) % 8))

theorem MT.ofIdx_idx (t : MT) : MT.ofIdx t.idx = t := by
  cases t with
  | sNode k c => cases k <;> cases c <;> rfl
  | bNode2 k k' => cases k <;> cases k' <;> rfl
  | _ => rfl

theorem SK.idx_inj {x y : SK} (h : x.idx = y.idx) : x = y := by
  rw [← SK.ofIdx_idx x, h, SK.ofIdx_idx]

theorem RK.idx_inj {x y : RK} (h : x.idx = y.idx) : x = y := by
  rw [← RK.ofIdx_idx x, h, RK.ofIdx_idx]

theorem MT.idx_inj {x y : MT} (h : x.idx = y.idx) : x = y := by
  rw [← MT.ofIdx_idx x, h, MT.ofIdx_idx]

/-- The rank of a position tag in the order of the positions. -/
def OT.posRank : OT → ℕ
  | .slot => 0
  | .extra => 1
  | .nR => 2
  | .nV => 3
  | .nSym sk => 4 + sk.idx
  | .nVar t r => 100 + t.idx * 10 + r.idx
  | .nAl t => 2000 + t.idx
  | _ => 0

theorem OT.posRank_injective {x y : OT} (hx : x.isPos) (hy : y.isPos)
    (h : x.posRank = y.posRank) : x = y := by
  cases x <;> cases y <;> simp only [OT.isPos, OT.posRank] at hx hy h ⊢ <;>
    first
    | rfl
    | exact hx.elim
    | exact hy.elim
    | omega
    | (rename_i a; have := SK.idx_lt a; omega)
    | (rename_i a; have := MT.idx_lt a; omega)
    | (rename_i a b; have := MT.idx_lt a; have := RK.idx_lt b; omega)
    | skip
  all_goals first
    | (rename_i a b; rw [SK.idx_inj (by omega : a.idx = b.idx)])
    | (rename_i a b; rw [MT.idx_inj (by omega : a.idx = b.idx)])
    | (exfalso; rename_i a t r; have := SK.idx_lt a; omega)
    | (exfalso; rename_i a t; have := SK.idx_lt a; omega)
    | (exfalso; rename_i t r t'; have := MT.idx_lt t; have := RK.idx_lt r; omega)
    | (rename_i t r t' r'
       have h1 := RK.idx_lt r; have h2 := RK.idx_lt r'
       have h3 : t.idx = t'.idx := by omega
       have h4 : r.idx = r'.idx := by omega
       rw [MT.idx_inj h3, RK.idx_inj h4])


/-! ### Tuples -/

/-- The tuples of the output. -/
abbrev Tup (A : Type) : Type := Fin 10 → A

section Tuples

variable {A : Type}

/-- The monomial index (coordinates `0..4`). -/
def ix (w : Tup A) : Fin 5 → A := fun j => w ⟨j.1, by omega⟩

/-- The second monomial index (coordinates `5..9`). -/
def ix2 (w : Tup A) : Fin 5 → A := fun j => w ⟨j.1 + 5, by omega⟩

/-- A monomial index followed by a parameter, padded. -/
def tupI (ii : Fin 5 → A) (x a0 : A) : Tup A :=
  fun j => if h : j.1 < 5 then ii ⟨j.1, h⟩ else if j.1 = 5 then x else a0

/-- Two monomial indices. -/
def tup2 (ii jj : Fin 5 → A) : Tup A :=
  fun j => if h : j.1 < 5 then ii ⟨j.1, h⟩ else jj ⟨j.1 - 5, by omega⟩

/-- The constant tuple. -/
def cTup (a0 : A) : Tup A := fun _ => a0

/-- The tuple of a slot. -/
def slotTup (a a0 : A) : Tup A := fun j => if j.1 = 0 then a else a0

/-- The kind of a symbol. -/
def Sym.key : Sym A → SK
  | .U => .U
  | .T _ => .T
  | .Sel k _ _ _ => .Sel k
  | .R _ => .R

/-- The three indices of a symbol. -/
def Sym.idx3 (a0 : A) : Sym A → Fin 3 → A
  | .U => fun _ => a0
  | .T g => ![g, a0, a0]
  | .Sel _ g a b => ![g, a, b]
  | .R s => ![s, a0, a0]

/-- The tuple naming a symbol. -/
def symTup (a0 : A) (s : Sym A) : Tup A :=
  fun j => if h : j.1 < 3 then s.idx3 a0 ⟨j.1, h⟩ else a0

/-- The tuple of a `Good` atom: the monomial index, then the indices of the symbol. -/
def gdTup (ii : Fin 5 → A) (a0 : A) (s : Sym A) : Tup A :=
  fun j => if h : j.1 < 5 then ii ⟨j.1, h⟩ else if h' : j.1 < 8 then s.idx3 a0 ⟨j.1 - 5, by omega⟩
    else a0

end Tuples

/-! ### The data of the output structure -/

section Data

variable {A : Type} [FirstOrder.Language.finsat.Structure A] (a0 : A)

/-- The occurring variables of a monomial. -/
def OccV (t : MT) (ii : Fin 5 → A) (v : RK × A) : Prop :=
  ∃ ak b, aex a0 t ak ii b ∧ ((∃ p, aarg a0 t ak ii b p = v) ∨ aext a0 ak = some v)

/-- The domain of the output. -/
def OutDom : OT × Tup A → Prop
  | (.cq t, w) => t.isBig = false ∧ mex a0 t (ix w) ∧ w = tupI (ix w) a0 a0
  | (.big, w) => w = cTup a0
  | (.am t ak, w) => mex a0 t (ix w) ∧ aex a0 t ak (ix w) (w 5) ∧ w = tupI (ix w) (w 5) a0
  | (.gd t sk, w) => t.isBig = false ∧ mex a0 t (ix w) ∧
      ∃ s : Sym A, symex s ∧ s.key = sk ∧ w = gdTup (ix w) a0 s
  | (.gR t, w) | (.gV t, w) | (.pS1 t, w) | (.pS2 t, w) =>
      t.isBig = false ∧ mex a0 t (ix w) ∧ w = tupI (ix w) a0 a0
  | (.vS t r, w) => t.isBig = false ∧ mex a0 t (ix w) ∧ OccV a0 t (ix w) (r, w 5) ∧
      w = tupI (ix w) (w 5) a0
  | (.cl t t', w) => t.isBig = true ∧ t'.isBig = true ∧ mex a0 t (ix w) ∧ mex a0 t' (ix2 w) ∧
      (t ≠ t' ∨ ix w ≠ ix2 w)
  | (.pB1 t, w) | (.pB2 t, w) => t.isBig = true ∧ mex a0 t (ix w) ∧ w = tupI (ix w) a0 a0
  | (.vB t r, w) => t.isBig = true ∧ mex a0 t (ix w) ∧ OccV a0 t (ix w) (r, w 5) ∧
      w = tupI (ix w) (w 5) a0
  | (.slot, w) => w = slotTup (w 0) a0
  | (.extra, w) => w = cTup a0
  | (.nSym _, _) | (.nR, _) | (.nV, _) | (.nVar _ _, _) | (.nAl _, _) => True

/-- The CQ element an atom element belongs to. -/
def owner : OT × Tup A → OT × Tup A
  | (.am t _, w) => if t.isBig then (.big, cTup a0) else (.cq t, tupI (ix w) a0 a0)
  | (.gd t _, w) | (.gR t, w) | (.gV t, w) | (.pS1 t, w) | (.pS2 t, w) | (.vS t _, w) =>
      (.cq t, tupI (ix w) a0 a0)
  | _ => (.big, cTup a0)

/-- The position naming a symbol. -/
def symPos (s : Sym A) : OT × Tup A := (.nSym s.key, symTup a0 s)

/-- The position naming a variable of a monomial. -/
def varPos (t : MT) (ii : Fin 5 → A) (v : RK × A) : OT × Tup A := (.nVar t v.1, tupI ii v.2 a0)

/-- The position naming the alien of a big monomial. -/
def alPos (t : MT) (ii : Fin 5 → A) : OT × Tup A := (.nAl t, tupI ii a0 a0)

/-- The position naming the relation of an atom element. -/
def relPos : OT × Tup A → OT × Tup A
  | (.am t ak, w) => symPos a0 (asym t ak (ix w))
  | (.gd _ sk, w) => (.nSym sk, fun j => if h : j.1 < 3 then w ⟨j.1 + 5, by omega⟩ else a0)
  | (.gV _, _) | (.vS _ _, _) | (.vB _ _, _) => (.nV, cTup a0)
  | _ => (.nR, cTup a0)

/-- Whether an atom element has the extra argument. -/
def hasExtra : OT → Bool
  | .am _ ak => (aext a0 ak).isSome
  | .gd _ sk => match sk with | .Sel _ => true | _ => false
  | _ => true

/-- The specification of a term: a variable named by a position, `♂`, or `♀`. -/
inductive TSpec (A : Type)
  | var (p : OT × Tup A)
  | mars
  | venus

open Classical in
/-- The argument of an atom element at the slot `q` (`some q`) or at the extra position
(`none`). -/
noncomputable def argT : OT × Tup A → Option A → TSpec A
  | (.am t ak, w), some q => .var (varPos a0 t (ix w) (aarg a0 t ak (ix w) (w 5) q))
  | (.am t ak, w), none =>
      match aext a0 ak with
      | some v => .var (varPos a0 t (ix w) v)
      | none => .venus
  | (.pS1 _, _), o => if o = some a0 then .venus else .mars
  | (.pS2 _, _), o => if o = some a0 then .mars else .venus
  | (.vS t r, w), o => if o = some a0 then .mars else .var (varPos a0 t (ix w) (r, w 5))
  | (.cl t t', w), o => if o = some a0 then .var (alPos a0 t (ix w)) else
      .var (alPos a0 t' (ix2 w))
  | (.pB1 t, w), o => if o = some a0 then .venus else .var (alPos a0 t (ix w))
  | (.pB2 t, w), o => if o = some a0 then .var (alPos a0 t (ix w)) else .venus
  | (.vB t r, w), o => if o = some a0 then .var (alPos a0 t (ix w)) else
      .var (varPos a0 t (ix w) (r, w 5))
  | _, _ => .venus

/-- The argument index a position stands for, for an atom element: a slot, or the extra
position when the atom has it. -/
def argOf (a p : OT × Tup A) : Option (Option A) :=
  match p.1 with
  | .slot => some (some (p.2 0))
  | .extra => if hasExtra a0 a.1 then some none else none
  | _ => none

/-- The lexicographic order on positions. -/
def PosLt (p q : OT × Tup A) [LinearOrder A] : Prop :=
  p.1.isPos ∧ q.1.isPos ∧ (p.1.posRank < q.1.posRank ∨ (p.1 = q.1 ∧ toLex p.2 < toLex q.2))

end Data

end Proof
