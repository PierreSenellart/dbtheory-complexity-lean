import Problem

/-!
# Statement of Theorem 33 (undecidability of all-E-graph EqSat termination)

Instances of `Problem` are coded as natural numbers through a `Primcodable` structure:

* a pattern is coded by an explicit computable bijection `Pat ≃ ℕ`
  (`var x ↦ 2 * x`, `app f ps ↦ 2 * Nat.pair f ⌜ps⌝ + 1`, where `⌜ps⌝` is Mathlib's coding of
  lists: `⌜[]⌝ = 0`, `⌜p :: ps⌝ = Nat.pair ⌜p⌝ ⌜ps⌝ + 1`);
* a rule is coded as the pair `(lhs, rhs)`;
* an instance is coded as the pair `(sig, rules)`, with Mathlib's codings of `ℕ`, lists and
  pairs.

`MainStatement` says that `Problem.IsYes` is not a computable predicate under this coding.
-/

namespace Spec

open Problem

/-! ## A bijection between patterns and natural numbers -/

mutual

/-- Code of a pattern: `var x ↦ 2 * x` and `app f ps ↦ 2 * Nat.pair f (patListToNat ps) + 1`. -/
def patToNat : Pat → ℕ
  | .var x => 2 * x
  | .app f ps => 2 * Nat.pair f (patListToNat ps) + 1

/-- Code of a list of patterns: `[] ↦ 0` and `p :: ps ↦ Nat.pair (patToNat p) (patListToNat ps) + 1`
(Mathlib's coding of lists). -/
def patListToNat : List Pat → ℕ
  | [] => 0
  | p :: ps => Nat.pair (patToNat p) (patListToNat ps) + 1

end

theorem unpair_snd_div_two_lt {n : ℕ} (h : n % 2 ≠ 0) : (n / 2).unpair.2 < n :=
  lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)

theorem unpair_fst_lt_succ (m : ℕ) : m.unpair.1 < m + 1 :=
  Nat.lt_succ_of_le (Nat.unpair_left_le _)

theorem unpair_snd_lt_succ (m : ℕ) : m.unpair.2 < m + 1 :=
  Nat.lt_succ_of_le (Nat.unpair_right_le _)

mutual

/-- Decoding of a pattern, inverse of `patToNat`. -/
def natToPat (n : ℕ) : Pat :=
  if h : n % 2 = 0 then .var (n / 2)
  else
    have := unpair_snd_div_two_lt h
    .app (n / 2).unpair.1 (natToPatList (n / 2).unpair.2)
termination_by n

/-- Decoding of a list of patterns, inverse of `patListToNat`. -/
def natToPatList : ℕ → List Pat
  | 0 => []
  | m + 1 =>
    have := unpair_fst_lt_succ m
    have := unpair_snd_lt_succ m
    natToPat m.unpair.1 :: natToPatList m.unpair.2
termination_by n => n

end

mutual

theorem natToPat_patToNat : ∀ p : Pat, natToPat (patToNat p) = p
  | .var x => by
    rw [patToNat, natToPat]
    split_ifs with h
    · congr 1
      omega
    · omega
  | .app f ps => by
    rw [patToNat, natToPat]
    split_ifs with h0
    · omega
    have h : (2 * Nat.pair f (patListToNat ps) + 1) / 2 = Nat.pair f (patListToNat ps) := by
      omega
    simp only [h, Nat.unpair_pair]
    rw [natToPatList_patListToNat ps]

theorem natToPatList_patListToNat : ∀ ps : List Pat, natToPatList (patListToNat ps) = ps
  | [] => by rw [patListToNat, natToPatList]
  | p :: ps => by
    rw [patListToNat, natToPatList]
    simp only [Nat.unpair_pair]
    rw [natToPat_patToNat p, natToPatList_patListToNat ps]

end

theorem patToNat_natToPat_and (n : ℕ) :
    patToNat (natToPat n) = n ∧ patListToNat (natToPatList n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    constructor
    · rw [natToPat]
      split_ifs with h
      · rw [patToNat]
        omega
      · rw [patToNat, (ih _ (unpair_snd_div_two_lt h)).2, Nat.pair_unpair]
        omega
    · cases n with
      | zero => rw [natToPatList, patListToNat]
      | succ m =>
        rw [natToPatList, patListToNat, (ih _ (unpair_fst_lt_succ m)).1,
          (ih _ (unpair_snd_lt_succ m)).2, Nat.pair_unpair]

theorem patToNat_natToPat (n : ℕ) : patToNat (natToPat n) = n :=
  (patToNat_natToPat_and n).1

/-- The computable bijection between patterns and natural numbers. -/
def patEquiv : Pat ≃ ℕ where
  toFun := patToNat
  invFun := natToPat
  left_inv := natToPat_patToNat
  right_inv := patToNat_natToPat

/-- Patterns are denumerable through `patEquiv`. -/
instance : Denumerable Pat := Denumerable.mk' patEquiv

/-- The coding of patterns: `encode = patToNat`, `decode = some ∘ natToPat`. -/
instance : Primcodable Pat := Primcodable.ofDenumerable Pat

theorem encode_pat (p : Pat) : Encodable.encode p = patToNat p := rfl

theorem decode_pat (n : ℕ) : (Encodable.decode n : Option Pat) = some (natToPat n) := rfl

/-- `patListToNat` is Mathlib's code of a list of patterns. -/
theorem encode_patList : ∀ ps : List Pat, Encodable.encode ps = patListToNat ps
  | [] => rfl
  | p :: ps => by
    rw [Encodable.encode_list_cons, encode_patList ps, patListToNat, encode_pat]

/-- The coding of a pattern is `2 * x` for a variable and `2 * ⟨f, ⌜ps⌝⟩ + 1` for an
application, where `⌜ps⌝` is the code of the argument list in Mathlib's coding of lists. -/
theorem encode_pat_var (x : ℕ) : Encodable.encode (Pat.var x) = 2 * x := rfl

theorem encode_pat_app (f : ℕ) (ps : List Pat) :
    Encodable.encode (Pat.app f ps) = 2 * Nat.pair f (Encodable.encode ps) + 1 := by
  rw [encode_pat, patToNat, encode_patList]

/-- The constructors of patterns are primitive recursive under this coding. -/
theorem primrec_var : Primrec Pat.var := by
  refine Primrec.encode_iff.mp ?_
  refine (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).of_eq fun x => ?_
  rw [encode_pat_var]
  rfl

theorem primrec_app : Primrec₂ Pat.app := by
  refine Primrec.encode_iff.mp ?_
  refine (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
    (Primrec₂.natPair.comp Primrec.fst (Primrec.encode.comp Primrec.snd)))).of_eq fun x => ?_
  rw [encode_pat_app]

/-! ## Rules and instances -/

/-- A rule is the pair `(lhs, rhs)`. -/
def ruleEquiv : Rule ≃ Pat × Pat where
  toFun r := (r.lhs, r.rhs)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The coding of rules, through `ruleEquiv`. -/
instance : Primcodable Rule := Primcodable.ofEquiv _ ruleEquiv

/-- An instance is the pair `(sig, rules)`. -/
def instanceEquiv : Instance ≃ List ℕ × List Rule where
  toFun I := (I.sig, I.rules)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The coding of instances: `encode I = Nat.pair ⌜I.sig⌝ ⌜I.rules⌝`, with Mathlib's codings
of lists of natural numbers and of lists of rules. -/
@[instance_reducible]
def primcodable : Primcodable Instance := Primcodable.ofEquiv _ instanceEquiv

theorem encode_instance (I : Instance) :
    @Encodable.encode _ primcodable.toEncodable I =
      Nat.pair (Encodable.encode I.sig) (Encodable.encode I.rules) := rfl

end Spec

/-- Theorem 33: whether EqSat terminates with `R` and `G` for all E-graphs `G` is
undecidable. -/
def MainStatement : Prop := ¬ @ComputablePred Problem.Instance Spec.primcodable Problem.IsYes
