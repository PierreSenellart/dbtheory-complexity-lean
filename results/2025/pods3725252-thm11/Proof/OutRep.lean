import Proof.OutWF
import Proof.Concrete

/-!
# The output represents the instance `MCS(A)`

The variables of the concrete instance (`Proof.Concrete`) are the ranks of the
elements of `A` in the linear order; the symbol of the literal `(k, p)` is the
all-ones number `σ (k, p) = 2 ^ (2k + p + 1) - 1`. Each string element of the
output spells the corresponding concrete word, read along an explicit sorted list
of its positions (`spells_of_list`), the symbol of each position being read along
the sorted list of its digits (`encodes_of_list`).
-/

namespace AMProof

open FirstOrder Language Structure DescriptiveComplexity Spec

/-! ### Symbols -/

/-- The symbol of a literal. -/
def sym (x : Concrete.Lit) : ℕ := 2 ^ (2 * x.1 + x.2.toNat + 1) - 1

theorem sym_injective : Function.Injective sym := by
  rintro ⟨k, p⟩ ⟨k', p'⟩ h
  simp only [sym] at h
  have h1 : 2 ^ (2 * k + p.toNat + 1) = 2 ^ (2 * k' + p'.toNat + 1) := by
    have := Nat.one_le_two_pow (n := 2 * k + p.toNat + 1)
    have := Nat.one_le_two_pow (n := 2 * k' + p'.toNat + 1)
    omega
  have h2 := Nat.pow_right_injective le_rfl h1
  cases p <;> cases p' <;> simp at h2 <;> simp <;> omega

/-! ### The sorted list of the elements -/

section Sorted

variable {A : Type} [LinearOrder A] [Fintype A]

/-- The order isomorphism with an initial segment of `ℕ`. -/
noncomputable def oiso (A : Type) [LinearOrder A] [Fintype A] : Fin (Fintype.card A) ≃o A :=
  Fintype.orderIsoFinOfCardEq A rfl

/-- The rank of an element. -/
noncomputable def rk (a : A) : ℕ := ((oiso A).symm a).val

/-- The elements, in increasing order. -/
noncomputable def sorted (A : Type) [LinearOrder A] [Fintype A] : List A := List.ofFn (oiso A)

theorem rk_lt (a : A) : rk a < Fintype.card A := ((oiso A).symm a).isLt

theorem rk_lt_rk {a b : A} : rk a < rk b ↔ a < b := by
  simp only [rk]
  rw [← Fin.lt_def]
  exact (oiso A).symm.lt_iff_lt

theorem rk_inj {a b : A} : rk a = rk b ↔ a = b := by
  simp only [rk]
  rw [← Fin.ext_iff]
  exact (oiso A).symm.injective.eq_iff

theorem oiso_rk (a : A) : oiso A ⟨rk a, rk_lt a⟩ = a := by
  simp [rk]

theorem rk_oiso (k : Fin (Fintype.card A)) : rk (oiso A k) = k := by
  simp [rk]

theorem mem_sorted (a : A) : a ∈ sorted A := List.mem_ofFn.mpr ⟨_, (oiso A).apply_symm_apply a⟩

theorem sorted_pairwise : (sorted A).Pairwise (· < ·) :=
  List.pairwise_ofFn.mpr fun _ _ h => (oiso A).strictMono h

theorem map_rk_sorted : (sorted A).map rk = List.range (Fintype.card A) := by
  rw [sorted, List.map_ofFn]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [rk_oiso]

theorem flatMap_sorted {β : Type*} (G : ℕ → List β) :
    (sorted A).flatMap (fun a => G (rk a)) = (List.range (Fintype.card A)).flatMap G := by
  rw [← map_rk_sorted, List.flatMap_map]

theorem flatMap_sorted_reverse {β : Type*} (G : ℕ → List β) :
    (sorted A).reverse.flatMap (fun a => G (rk a)) =
      (List.range (Fintype.card A)).reverse.flatMap G := by
  rw [← map_rk_sorted, ← List.map_reverse, List.flatMap_map]

theorem mem_take_sorted {a b : A} : b ∈ (sorted A).take (rk a) ↔ b < a := by
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simp only [sorted, List.getElem_ofFn]
    rw [← rk_lt_rk, rk_oiso]
    simp only [sorted, List.length_ofFn] at hj
    exact lt_of_lt_of_le hj (min_le_left _ _)
  · intro h
    refine ⟨rk b, by simp [sorted, rk_lt_rk.mpr h, rk_lt b], ?_⟩
    simp only [sorted, List.getElem_ofFn]
    exact oiso_rk b

theorem length_take_sorted (a : A) : ((sorted A).take (rk a)).length = rk a := by
  simp [sorted, (rk_lt a).le]

theorem rk_eq_zero_iff {m a : A} (hm : IsMin m) : rk a = 0 ↔ a = m := by
  constructor
  · intro h
    refine le_antisymm ?_ (hm a)
    by_contra hlt
    push Not at hlt
    have := rk_lt_rk.mpr hlt
    omega
  · rintro rfl
    by_contra h
    have : 0 < rk a := Nat.pos_of_ne_zero h
    have h0 : rk (oiso A ⟨0, by have := rk_lt a; omega⟩) = 0 := by rw [rk_oiso]
    have := rk_lt_rk.mp (show rk (oiso A ⟨0, by have := rk_lt a; omega⟩) < rk a by omega)
    exact absurd (hm _) (not_le.mpr this)

end Sorted

/-! ### Digits -/

section Digits

variable {A : Type} [LinearOrder A] [Fintype A] [Language.sat.Structure A]

/-- The literal carried by a position. -/
def posLit : XT A → A × Bool
  | (.s0p p, w) => (w 0, p)
  | (.zp p, w) => (w 1, p)
  | (.cll p, w) => (w 1, p)
  | (.clr p, w) => (w 2, p)
  | (_, w) => (w 0, false)

/-- The symbol written at a position. -/
noncomputable def symAt (x : XT A) : ℕ := sym (rk (posLit x).1, (posLit x).2)

variable (m : A)

/-- The digit of a position for the literal `(a, q)`. -/
def dmk : XT A → A → Bool → XT A
  | (.s0p p, w), a, q => (.s0d p q, ![w 0, a, m, m])
  | (.zp p, w), a, q => (.zd p q, ![w 0, w 1, a, m])
  | (.cll p, w), a, q => (.clld p q, ![w 0, w 1, a, m])
  | (.clr p, w), a, q => (.clrd p q, ![w 0, w 1, w 2, a])
  | x, _, _ => x

/-- The digits of a position, in increasing order. -/
noncomputable def dlist (x : XT A) : List (XT A) :=
  (((sorted A).take (rk (posLit x).1)).flatMap fun a => [dmk m x a false, dmk m x a true]) ++
    (dmk m x (posLit x).1 false :: if (posLit x).2 then [dmk m x (posLit x).1 true] else [])

variable {m}

/-- `(a, q)` is at most the literal `(b, p)`. -/
def LexLe (a : A) (q : Bool) (b : A) (p : Bool) : Prop := a < b ∨ (a = b ∧ q ≤ p)

theorem dmk_facts (hm : IsMin m) {x : XT A} (hx : DomSem x.1 x.2) (hs : (posStr x).isSome)
    (a : A) (q : Bool) :
    pidDig (dmk m x a q) = pidPos x ∧ dkey (dmk m x a q) = toLex (a, q) ∧
      (LexLe a q (posLit x).1 (posLit x).2 → DomSem (dmk m x a q).1 (dmk m x a q).2) := by
  obtain ⟨t, w⟩ := x
  cases t <;> simp [posStr] at hs <;>
    simp_all [dmk, pidDig, pidPos, dkey, DomSem, posLit, LexLe]

theorem digit_shape (hm : IsMin m) {x d : XT A} (hx : DomSem x.1 x.2) (hd : DomSem d.1 d.2)
    (hs : (posStr x).isSome) (h : pidPos x = pidDig d) :
    ∃ a q, d = dmk m x a q ∧ LexLe a q (posLit x).1 (posLit x).2 := by
  rw [← canon_eq hm hx, ← canon_eq hm hd] at *
  obtain ⟨t, w⟩ := x
  obtain ⟨t', w'⟩ := d
  cases t <;> simp [posStr] at hs <;> cases t' <;> simp_all [pidPos, pidDig, canon]
  all_goals (rename_i q; cases q <;> simp_all [dmk, LexLe, posLit, DomSem])

theorem mem_dlist (hm : IsMin m) {x : XT A} (d : XT A) :
    d ∈ dlist m x ↔ ∃ a q, d = dmk m x a q ∧ LexLe a q (posLit x).1 (posLit x).2 := by
  constructor
  · intro hd
    simp only [dlist, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_singleton,
      mem_take_sorted] at hd
    rcases hd with ⟨a, ha, hd⟩ | hd | hd
    · rcases hd with rfl | rfl | hd
      · exact ⟨a, false, rfl, Or.inl ha⟩
      · exact ⟨a, true, rfl, Or.inl ha⟩
      · simp at hd
    · exact ⟨_, false, hd, Or.inr ⟨rfl, Bool.false_le _⟩⟩
    · split_ifs at hd with hp
      · rw [List.mem_singleton] at hd
        exact ⟨_, true, hd, Or.inr ⟨rfl, by simp [hp]⟩⟩
      · simp at hd
  · rintro ⟨a, q, rfl, hle | ⟨rfl, hle⟩⟩
    · simp only [dlist, List.mem_append, List.mem_flatMap, mem_take_sorted]
      exact Or.inl ⟨a, hle, by cases q <;> simp⟩
    · simp only [dlist, List.mem_append, List.mem_cons]
      cases q
      · exact Or.inr (Or.inl rfl)
      · have : (posLit x).2 = true := by
          revert hle; cases (posLit x).2 <;> simp
        simp [this]

theorem length_dlist (x : XT A) :
    (dlist m x).length = 2 * rk (posLit x).1 + (posLit x).2.toNat + 1 := by
  simp only [dlist, List.length_append, List.length_cons, List.length_flatMap]
  rw [List.map_const', List.sum_replicate, length_take_sorted]
  cases (posLit x).2 <;> simp <;> ring

theorem pairwise_dlist (hm : IsMin m) {x : XT A} (hx : DomSem x.1 x.2) (hs : (posStr x).isSome) :
    (dlist m x).Pairwise SemDigitLt := by
  have hf := dmk_facts hm hx hs
  have key : ∀ a q a' q', toLex (a, q) < toLex (a', q') →
      SemDigitLt (dmk m x a q) (dmk m x a' q') := by
    intro a q a' q' h
    refine ⟨?_, by rw [(hf a q).1, (hf a' q').1], by rw [(hf a q).2.1, (hf a' q').2.1]; exact h⟩
    rw [(hf a q).1]; exact (posStr_isSome_iff _).mp hs
  simp only [dlist]
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_flatMap]
    refine ⟨fun a _ => ?_, ?_⟩
    · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
        List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
      exact key _ _ _ _ (by simp [Prod.Lex.toLex_lt_toLex])
    · refine ((sorted_pairwise (A := A)).sublist (List.take_sublist _ _)).imp ?_
      intro a a' h d hd d' hd'
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd hd'
      rcases hd with rfl | rfl <;> rcases hd' with rfl | rfl <;>
        exact key _ _ _ _ (by simp [Prod.Lex.toLex_lt_toLex, h])
  · split_ifs
    · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
        List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
      exact key _ _ _ _ (by simp [Prod.Lex.toLex_lt_toLex])
    · simp
  · intro d hd d' hd'
    simp only [List.mem_flatMap, mem_take_sorted, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hd
    obtain ⟨a, ha, hd⟩ := hd
    have hd'' : ∃ q', d' = dmk m x (posLit x).1 q' := by
      simp only [List.mem_cons] at hd'
      rcases hd' with rfl | hd'
      · exact ⟨false, rfl⟩
      · split_ifs at hd' <;> simp at hd'
        exact ⟨true, hd'⟩
    obtain ⟨q', rfl⟩ := hd''
    rcases hd with rfl | rfl <;> exact key _ _ _ _ (by simp [Prod.Lex.toLex_lt_toLex, ha])

theorem out_digitLt_asymm (b c : Out A) : DigitLt b c → ¬ DigitLt c b := by
  simp only [DigitLt, out_digitLt]
  rintro ⟨-, -, h⟩ ⟨-, -, h'⟩
  exact lt_asymm h h'

theorem out_posLt_asymm (b c : Out A) : PosLt b c → ¬ PosLt c b := by
  simp only [PosLt, out_posLt]
  rintro ⟨-, -, h⟩ ⟨-, -, h'⟩
  exact lt_asymm h h'

/-- Every position encodes its symbol. -/
theorem encodes_pos (hm : IsMin m) {x : XT A} (hx : DomSem x.1 x.2) (hs : (posStr x).isSome) :
    Encodes (mkOut x hx) (symAt x) := by
  have hf := dmk_facts hm hx hs
  have hval : ∀ d ∈ dlist m x, DomSem d.1 d.2 := by
    intro d hd
    obtain ⟨a, q, rfl, hle⟩ := (mem_dlist hm d).mp hd
    exact (hf a q).2.2 hle
  have hpid : ∀ d ∈ dlist m x, pidDig d = pidPos x := by
    intro d hd
    obtain ⟨a, q, rfl, -⟩ := (mem_dlist hm d).mp hd
    exact (hf a q).1
  have hsome : (pidPos x).isSome := (posStr_isSome_iff _).mp hs
  have hn : symAt x = 2 ^ (2 * rk (posLit x).1 + (posLit x).2.toNat + 1) - 1 := rfl
  refine encodes_of_list (ds := (dlist m x).pmap mkOut hval) ?_ out_digitLt_asymm ?_ ?_ ?_
  · rw [List.pairwise_pmap]
    refine (pairwise_dlist hm hx hs).imp ?_
    intro a b h ha hb
    show RelMap amDigitLt ![_, _]
    rw [out_digitLt]
    exact h
  · intro b
    simp only [DigitOf, out_digit, mkOut_val, List.mem_pmap]
    constructor
    · rintro ⟨-, h⟩
      obtain ⟨a, q, hb, hle⟩ := digit_shape hm hx (out_dom b) hs h
      exact ⟨b.1, (mem_dlist hm _).mpr ⟨a, q, hb, hle⟩, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨hsome, (hpid d hd).symm⟩
  · rw [List.length_pmap, length_dlist, hn, size_two_pow_sub_one]
  · intro j hj
    rw [List.getElem_pmap]
    simp only [IsOne, out_one, mkOut_val, hn, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    rw [List.length_pmap, length_dlist] at hj
    refine ⟨fun _ => hj, fun _ => ?_⟩
    rw [SemOne, hpid _ (List.getElem_mem _)]
    exact hsome

/-- A string element spells the word read along a sorted list of its positions. -/
theorem spells_out (hm : IsMin m) {s : XT A} (hs : DomSem s.1 s.2) (hsome : (strOf s).isSome)
    (rs : List (XT A)) (hval : ∀ x ∈ rs, DomSem x.1 x.2) (hpos : ∀ x ∈ rs, posStr x = strOf s)
    (hpw : rs.Pairwise fun x y => pkey x < pkey y)
    (hcover : ∀ x : XT A, DomSem x.1 x.2 → posStr x = strOf s → x ∈ rs) :
    Spells (mkOut s hs) (rs.map symAt) := by
  refine spells_of_list (ps := rs.pmap mkOut hval) ?_ out_posLt_asymm ?_ (by simp) ?_
  · rw [List.pairwise_pmap]
    refine List.Pairwise.imp_of_mem ?_ hpw
    intro x y hx hy h _ _
    show RelMap amPosLt ![_, _]
    rw [out_posLt]
    show SemPosLt x y
    exact ⟨by rw [hpos x hx]; exact hsome, by rw [hpos x hx, hpos y hy], h⟩
  · intro q
    simp only [PosOf, out_pos, mkOut_val, List.mem_pmap]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨q.1, hcover q.1 (out_dom q) h.symm, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hsome, (hpos x hx).symm⟩
  · intro i hi
    have hi' : i < rs.length := by simpa using hi
    rw [List.getElem_pmap, List.getElem_map]
    have hx := hval _ (List.getElem_mem (l := rs) hi')
    have hp : (posStr rs[i]).isSome := by
      rw [hpos _ (List.getElem_mem _)]; exact hsome
    exact encodes_pos hm hx hp

end Digits

/-! ### The strings -/

section Strings

variable {A : Type} [LinearOrder A] [Fintype A] [Language.sat.Structure A] (m : A)

/-- A position of `S₀`. -/
def pS0 (a : A) (p : Bool) : XT A := (.s0p p, ![a, m, m, m])

/-- A position of `Z_i`. -/
def pZ (i a : A) (p : Bool) : XT A := (.zp p, ![i, a, m, m])

/-- A literal position of the string of `c`. -/
def pL (c a : A) (p : Bool) : XT A := (.cll p, ![c, a, m, m])

/-- A position of a copy of `R` in the string of `c`. -/
def pR (c b a : A) (p : Bool) : XT A := (.clr p, ![c, b, a, m])

/-- The positions of `S₀`. -/
noncomputable def rsS0 : List (XT A) := (sorted A).flatMap fun a => [pS0 m a false, pS0 m a true]

/-- The positions of `Z_i`. -/
noncomputable def rsZ (i : A) : List (XT A) :=
  (sorted A).flatMap fun a => if a = i then [] else [pZ m i a false, pZ m i a true]

/-- The positions of the copy of `R` of the block of `b` in the string of `c`. -/
noncomputable def rsR (c b : A) : List (XT A) :=
  (sorted A).reverse.flatMap fun a => [pR m c b a false, pR m c b a true]

open Classical in
/-- The literal position of the block of `a` in the string of `c`. -/
noncomputable def rsLit (c a : A) : List (XT A) :=
  if RelMap satPosIn ![c, a] then [pL m c a false]
  else if RelMap satNegIn ![c, a] then [pL m c a true] else []

/-- The positions of the string of `c`. -/
noncomputable def rsC (c : A) : List (XT A) :=
  (sorted A).flatMap fun a => (if a = m then [] else rsR m c a) ++ rsLit m c a

open Classical in
/-- The polarity of `a` in the clause `c`. -/
noncomputable def litOf (c a : A) : Option Bool :=
  if RelMap satPosIn ![c, a] then some false
  else if RelMap satNegIn ![c, a] then some true else none

/-- The concrete clause of `c`. -/
noncomputable def litfun (c : A) : Concrete.Clause :=
  fun k => if h : k < Fintype.card A then litOf c (oiso A ⟨k, h⟩) else none

theorem litfun_rk (c a : A) : litfun c (rk a) = litOf c a := by
  simp [litfun, rk_lt a, oiso_rk]

/-! #### The words -/

theorem word_pairL (k : ℕ) : Concrete.word sym (Concrete.pairL k) = [sym (k, false), sym (k, true)] :=
  rfl

theorem rsS0_word : (rsS0 m).map symAt = Concrete.word sym (Concrete.L0 (Fintype.card A)) := by
  rw [rsS0, List.map_flatMap, Concrete.word, Concrete.L0, List.map_flatMap,
    ← flatMap_sorted (fun k => (Concrete.pairL k).map sym)]
  rfl

theorem rsZ_word (i : A) :
    (rsZ m i).map symAt = Concrete.word sym (Concrete.LZ (Fintype.card A) (rk i)) := by
  rw [rsZ, List.map_flatMap, Concrete.word, Concrete.LZ, List.map_flatMap,
    ← flatMap_sorted (fun k => (if k = rk i then [] else Concrete.pairL k).map sym)]
  refine List.flatMap_congr fun a _ => ?_
  by_cases h : a = i
  · simp [h]
  · rw [if_neg h, if_neg (fun h' => h (rk_inj.mp h'))]
    rfl

theorem rsR_word (c b : A) :
    (rsR m c b).map symAt = Concrete.word sym (Concrete.LR (Fintype.card A)) := by
  rw [rsR, List.map_flatMap, Concrete.word, Concrete.LR, List.map_flatMap,
    ← flatMap_sorted_reverse (fun k => (Concrete.pairL k).map sym)]
  rfl

theorem rsLit_word (c a : A) :
    (rsLit m c a).map symAt = Concrete.word sym (Concrete.litL (litfun c) (rk a)) := by
  rw [Concrete.litL, litfun_rk, rsLit, litOf]
  split_ifs <;> rfl

theorem rsC_word {m : A} (hm : IsMin m) (c : A) :
    (rsC m c).map symAt = Concrete.word sym (Concrete.LC (Fintype.card A) (litfun c)) := by
  rw [rsC, List.map_flatMap, Concrete.word, Concrete.LC, List.map_flatMap,
    ← flatMap_sorted (fun k => (Concrete.blk (Fintype.card A) (litfun c) k).map sym)]
  refine List.flatMap_congr fun a _ => ?_
  rw [List.map_append, Concrete.blk, List.map_append]
  congr 1
  · by_cases h : a = m
    · simp [h, (rk_eq_zero_iff hm).mpr rfl]
    · rw [if_neg h, if_neg (fun h' => h ((rk_eq_zero_iff hm).mp h'))]
      exact rsR_word m c a
  · exact rsLit_word m c a

/-! #### Sortedness -/

theorem pkey_lt_iff_s0 {a a' : A} {p p' : Bool} :
    pkey (pS0 m a p) < pkey (pS0 m a' p') ↔ a < a' ∨ (a = a' ∧ p < p') := by
  simp [pkey, pS0, Prod.Lex.toLex_lt_toLex]

theorem rsS0_pw : (rsS0 m).Pairwise fun x y => pkey x < pkey y := by
  rw [rsS0, List.pairwise_flatMap]
  refine ⟨fun a _ => by simp [pkey_lt_iff_s0], sorted_pairwise.imp fun h x hx y hy => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [pkey_lt_iff_s0, h]

theorem rsZ_pw (i : A) : (rsZ m i).Pairwise fun x y => pkey x < pkey y := by
  rw [rsZ, List.pairwise_flatMap]
  refine ⟨fun a _ => ?_, sorted_pairwise.imp fun h x hx y hy => ?_⟩
  · split_ifs <;> simp [pkey, pZ, Prod.Lex.toLex_lt_toLex]
  · split_ifs at hx hy <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy <;>
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp [pkey, pZ, Prod.Lex.toLex_lt_toLex, h]

theorem rsC_pw (c : A) : (rsC m c).Pairwise fun x y => pkey x < pkey y := by
  have hR : ∀ b, (rsR m c b).Pairwise fun x y => pkey x < pkey y := by
    intro b
    rw [rsR, List.pairwise_flatMap]
    refine ⟨fun a _ => by simp [pkey, pR, Prod.Lex.toLex_lt_toLex], ?_⟩
    rw [List.pairwise_reverse]
    refine sorted_pairwise.imp fun h x hx y hy => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp [pkey, pR, Prod.Lex.toLex_lt_toLex, h]
  have hfst : ∀ a, ∀ x ∈ (if a = m then [] else rsR m c a) ++ rsLit m c a, (ofLex (pkey x)).1 = a := by
    intro a x hx
    simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · split_ifs at hx
      · simp at hx
      · simp only [rsR, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
        obtain ⟨a', -, rfl | rfl⟩ := hx <;> rfl
    · simp only [rsLit] at hx
      split_ifs at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
        subst hx <;> rfl
  rw [rsC, List.pairwise_flatMap]
  refine ⟨fun a _ => ?_, sorted_pairwise.imp fun {a a'} h x hx y hy => ?_⟩
  · rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · split_ifs
      · simp
      · exact hR a
    · simp only [rsLit]
      split_ifs <;> simp
    · intro x hx y hy
      split_ifs at hx
      · simp at hx
      · simp only [rsR, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
        simp only [rsLit] at hy
        obtain ⟨a', -, rfl | rfl⟩ := hx <;>
          split_ifs at hy <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hy <;>
          subst hy <;> simp [pkey, pR, pL, Prod.Lex.toLex_lt_toLex]
  · have h1 := hfst a x hx
    have h2 := hfst a' y hy
    rw [Prod.Lex.lt_iff]
    left
    rw [h1, h2]
    exact h

/-! #### Validity, string, coverage -/

variable {m}

theorem rsS0_val (hm : IsMin m) : ∀ x ∈ rsS0 m, DomSem x.1 x.2 := by
  intro x hx
  simp only [rsS0, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain ⟨a, -, rfl | rfl⟩ := hx <;> simp [pS0, DomSem, hm]

theorem rsS0_pos : ∀ x ∈ rsS0 m, posStr x = some .s0 := by
  intro x hx
  simp only [rsS0, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain ⟨a, -, rfl | rfl⟩ := hx <;> rfl

theorem rsS0_cover (hm : IsMin m) (x : XT A) (hx : DomSem x.1 x.2) (h : posStr x = some .s0) :
    x ∈ rsS0 m := by
  rw [← canon_eq hm hx]
  obtain ⟨t, w⟩ := x
  cases t <;> simp [posStr] at h
  case s0p p =>
    simp only [rsS0, List.mem_flatMap]
    exact ⟨w 0, mem_sorted _, by cases p <;> simp [canon, pS0]⟩

theorem rsZ_val (hm : IsMin m) (i : A) : ∀ x ∈ rsZ m i, DomSem x.1 x.2 := by
  intro x hx
  simp only [rsZ, List.mem_flatMap] at hx
  obtain ⟨a, -, hx⟩ := hx
  split_ifs at hx with h
  · simp at hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp [pZ, DomSem, hm, h]

theorem rsZ_pos (i : A) : ∀ x ∈ rsZ m i, posStr x = some (.z i) := by
  intro x hx
  simp only [rsZ, List.mem_flatMap] at hx
  obtain ⟨a, -, hx⟩ := hx
  split_ifs at hx with h
  · simp at hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> rfl

theorem rsZ_cover (hm : IsMin m) (i : A) (x : XT A) (hx : DomSem x.1 x.2)
    (h : posStr x = some (.z i)) : x ∈ rsZ m i := by
  rw [← canon_eq hm hx]
  obtain ⟨t, w⟩ := x
  cases t <;> simp [posStr] at h
  case zp p =>
    subst h
    have hne : w 1 ≠ w 0 := hx.1
    simp only [rsZ, List.mem_flatMap]
    exact ⟨w 1, mem_sorted _, by rw [if_neg hne]; cases p <;> simp [canon, pZ]⟩

theorem rsC_val (hm : IsMin m) {c : A} (hc : RelMap satIsClause ![c]) :
    ∀ x ∈ rsC m c, DomSem x.1 x.2 := by
  intro x hx
  simp only [rsC, List.mem_flatMap, List.mem_append] at hx
  obtain ⟨a, -, hx | hx⟩ := hx
  · split_ifs at hx with ha
    · simp at hx
    · simp only [rsR, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
      have hna : ¬ IsMin a := fun h => ha (isMin_eq h hm)
      obtain ⟨a', -, rfl | rfl⟩ := hx <;> simp [pR, DomSem, hm, hc, hna]
  · simp only [rsLit] at hx
    split_ifs at hx with h1 h2 <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
      subst hx <;> simp_all [pL, DomSem, LitIn]

theorem rsC_pos (c : A) : ∀ x ∈ rsC m c, posStr x = some (.cl c) := by
  intro x hx
  simp only [rsC, List.mem_flatMap, List.mem_append] at hx
  obtain ⟨a, -, hx | hx⟩ := hx
  · split_ifs at hx with ha
    · simp at hx
    · simp only [rsR, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
      obtain ⟨a', -, rfl | rfl⟩ := hx <;> rfl
  · simp only [rsLit] at hx
    split_ifs at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
      subst hx <;> rfl

theorem rsC_cover (hm : IsMin m) (hnice : IsNice A) (c : A) (x : XT A) (hx : DomSem x.1 x.2)
    (h : posStr x = some (.cl c)) : x ∈ rsC m c := by
  rw [← canon_eq hm hx]
  obtain ⟨t, w⟩ := x
  cases t <;> simp [posStr] at h
  case cll p =>
    subst h
    obtain ⟨hcl, hlit, -⟩ := hx
    simp only [rsC, List.mem_flatMap, List.mem_append]
    refine ⟨w 1, mem_sorted _, Or.inr ?_⟩
    simp only [rsLit]
    cases p
    · simp only [LitIn, Bool.false_eq_true, if_false] at hlit
      simp [hlit, canon, pL]
    · simp only [LitIn, if_true] at hlit
      have hnp : ¬ RelMap satPosIn ![w 0, w 1] := fun hp => hnice.1 _ hcl _ ⟨hp, hlit⟩
      simp [hlit, hnp, canon, pL]
  case clr p =>
    subst h
    obtain ⟨-, hb, -⟩ := hx
    have hbm : w 1 ≠ m := fun h => hb (by simp only [h]; exact hm)
    simp only [rsC, List.mem_flatMap, List.mem_append]
    refine ⟨w 1, mem_sorted _, Or.inl ?_⟩
    rw [if_neg hbm]
    simp only [rsR, List.mem_flatMap, List.mem_reverse]
    exact ⟨w 2, mem_sorted _, by cases p <;> simp [canon, pR]⟩

end Strings

end AMProof
