import Spec

/-!
# Reading a structure whose `lt` is a strict linear order

For a finite nonempty structure `A` of the vocabulary `Spec.L b` whose relation `lt` is a strict
linear order, the rank is a bijection onto `0, …, card A - 1`, and the instance read from `A`
(`Spec.readInst`) is described element by element:

* a number is `numE S`, the sum of `2 ^ rank a` over the elements `a` with `S a`;
* a list is `lstE P f`, the `f a` for the elements with `P a`, in increasing order;
* a finite set is `fsetE P f`, the image by `f` of the elements with `P a`.
-/

open FirstOrder Language Structure

namespace Spec

open Classical

section Read

variable {b : Problem.Param} {A : Type} [(L b).Structure A]

/-- The relation `lt` of a structure. -/
abbrev Lt (b : Problem.Param) {A : Type} [(L b).Structure A] (x y : A) : Prop :=
  RelMap (L := L b) Rel.lt ![x, y]

/-- `lt` is a strict linear order. -/
structure LinLt (b : Problem.Param) (A : Type) [(L b).Structure A] : Prop where
  irrefl : ∀ x : A, ¬ Lt b x x
  trans : ∀ x y z : A, Lt b x y → Lt b y z → Lt b x z
  total : ∀ x y : A, Lt b x y ∨ x = y ∨ Lt b y x

variable [Finite A] (hl : LinLt b A)
include hl

theorem rank_lt_of_lt {x y : A} (h : Lt b x y) : rank b A x < rank b A y := by
  unfold rank
  have := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype]
  apply Finset.card_lt_card
  refine ⟨fun z hz => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hl.trans _ _ _ hz h
  · have : x ∈ Finset.univ.filter fun z => Lt b z y := by simp [h]
    have := hsub this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact hl.irrefl x this

theorem rank_injective : Function.Injective (rank b A) := by
  intro x y h
  rcases hl.total x y with h' | h' | h'
  · exact absurd h (Nat.ne_of_lt (rank_lt_of_lt hl h'))
  · exact h'
  · exact absurd h.symm (Nat.ne_of_lt (rank_lt_of_lt hl h'))

theorem rank_lt_card (x : A) : rank b A x < Nat.card A := by
  unfold rank
  have := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
  have := hsub (Finset.mem_univ x)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact hl.irrefl x this

theorem rank_surj (i : ℕ) (hi : i < Nat.card A) : ∃ x : A, rank b A x = i := by
  have := Fintype.ofFinite A
  have hinj : Function.Injective fun x : A => (⟨rank b A x, rank_lt_card hl x⟩ : Fin (Nat.card A)) :=
    fun x y h => rank_injective hl (congrArg Fin.val h)
  have hbij : Function.Bijective fun x : A => (⟨rank b A x, rank_lt_card hl x⟩ : Fin (Nat.card A)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [Nat.card_eq_fintype_card]⟩
  obtain ⟨x, hx⟩ := hbij.2 ⟨i, hi⟩
  exact ⟨x, congrArg Fin.val hx⟩

omit hl in
variable (b) in
/-- The element of rank `i`. -/
noncomputable def elt [Nonempty A] (i : ℕ) : A :=
  Function.invFun (rank b A) i

variable [Nonempty A]

theorem rank_elt {i : ℕ} (hi : i < Nat.card A) : rank b A (elt b i) = i := by
  obtain ⟨x, hx⟩ := rank_surj hl i hi
  exact Function.invFun_eq ⟨x, hx⟩

theorem elt_rank (x : A) : elt b (rank b A x) = x :=
  Function.leftInverse_invFun (rank_injective hl) x

omit [Nonempty A] in
theorem lt_iff_rank (x y : A) : Lt b x y ↔ rank b A x < rank b A y := by
  refine ⟨rank_lt_of_lt hl, fun h => ?_⟩
  rcases hl.total x y with h' | h' | h'
  · exact h'
  · subst h'; omega
  · have := rank_lt_of_lt hl h'; omega

theorem holdsAt_iff {k : ℕ} (R : Rel k) (r : Fin k → ℕ) (hr : ∀ j, r j < Nat.card A) :
    HoldsAt b A k R r ↔ RelMap (L := L b) R (fun j => elt (A := A) b (r j)) := by
  constructor
  · rintro ⟨v, hv, hR⟩
    convert hR using 2 with j
    rw [← hv j, elt_rank hl]
  · intro h
    exact ⟨_, fun j => rank_elt hl (hr j), h⟩

omit hl in
variable (b A) in
/-- The table of a structure, read through `elt`. -/
noncomputable def eTab : Tab :=
  fun _ R r => decide (RelMap (L := L b) R (fun j => elt (A := A) b (r j)))

end Read

/-! ## Congruence of the decoding -/

section Congr

theorem num_congr {M : ℕ} {f g : ℕ → Bool} (h : ∀ j < M, f j = g j) : num M f = num M g := by
  unfold num
  exact Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.mp hj)]

theorem lst_congr {α : Type} {M : ℕ} {p p' : ℕ → Bool} {f f' : ℕ → α}
    (hp : ∀ i < M, p i = p' i) (hf : ∀ i < M, f i = f' i) : lst M p f = lst M p' f' := by
  unfold lst
  rw [List.filter_congr (fun i hi => hp i (List.mem_range.mp hi))]
  exact List.map_congr_left fun i hi =>
    hf i (List.mem_range.mp (List.mem_of_mem_filter hi))

theorem fset_congr {α : Type} [DecidableEq α] {M : ℕ} {p p' : ℕ → Bool} {f f' : ℕ → α}
    (hp : ∀ i < M, p i = p' i) (hf : ∀ i < M, f i = f' i) : fset M p f = fset M p' f' := by
  unfold fset
  rw [Finset.filter_congr (fun i hi => by rw [hp i (Finset.mem_range.mp hi)])]
  exact Finset.image_congr fun i hi =>
    hf i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)

/-- The decoding only reads a table at indices below `M`. -/
theorem decodeT_congr {M : ℕ} {T T' : Tab}
    (h : ∀ k (R : Rel k) (r : Fin k → ℕ), (∀ j, r j < M) → T k R r = T' k R r) :
    decodeT M T = decodeT M T' := by
  have h1 : ∀ (R : Rel 1) i, i < M → T 1 R ![i] = T' 1 R ![i] := fun R i hi =>
    h 1 R _ fun j => by fin_cases j; simpa
  have h2 : ∀ (R : Rel 2) i j, i < M → j < M → T 2 R ![i, j] = T' 2 R ![i, j] :=
    fun R i j hi hj => h 2 R _ fun x => by fin_cases x <;> simpa
  have h3 : ∀ (R : Rel 3) i j k, i < M → j < M → k < M →
      T 3 R ![i, j, k] = T' 3 R ![i, j, k] :=
    fun R i j k hi hj hk => h 3 R _ fun x => by fin_cases x <;> simpa
  have h4 : ∀ (R : Rel 4) i j k l, i < M → j < M → k < M → l < M →
      T 4 R ![i, j, k, l] = T' 4 R ![i, j, k, l] :=
    fun R i j k l hi hj hk hl => h 4 R _ fun x => by fin_cases x <;> simpa
  have hcq : ∀ s, decodeCQ M T s = decodeCQ M T' s := by
    intro s
    unfold decodeCQ
    congr 1
    · exact lst_congr (fun i hi => h1 _ i hi) fun i hi => num_congr fun j hj => h2 _ i j hi hj
    · refine lst_congr (fun i hi => h1 _ i hi) fun i hi => ?_
      congr 1
      · exact num_congr fun j hj => h2 _ i j hi hj
      · exact lst_congr (fun k hk => h2 _ i k hi hk) fun k hk =>
          num_congr fun j hj => h3 _ i k j hi hk hj
  have hex : ∀ p e, e < M → decodeEx M T p e = decodeEx M T' p e := by
    intro p e he
    unfold decodeEx decodeFact
    congr 1
    · refine fset_congr (fun f hf => h2 _ e f he hf) fun f hf => ?_
      congr 1
      · exact num_congr fun j hj => h3 _ e f j he hf hj
      · exact lst_congr (fun k hk => h3 _ e f k he hf hk) fun k hk =>
          num_congr fun j hj => h4 _ e f k j he hf hk hj
    · exact lst_congr (fun k hk => h2 _ e k he hk) fun k hk =>
        num_congr fun j hj => h3 _ e k j he hk hj
  unfold decodeT
  rw [hcq true, hcq false]
  congr 2
  · exact fset_congr (fun e he => h1 _ e he) fun e he => hex true e he
  · exact fset_congr (fun e he => h1 _ e he) fun e he => hex false e he

end Congr

section ReadInst

variable {b : Problem.Param} {A : Type} [(L b).Structure A] [Finite A] [Nonempty A]

theorem readInst_eq_eTab (hl : LinLt b A) : readInst b A = decodeT (Nat.card A) (eTab b A) := by
  unfold readInst
  apply decodeT_congr
  intro k R r hr
  unfold readTab eTab
  exact decide_eq_decide.mpr (holdsAt_iff hl R r hr)

end ReadInst

/-! ## Element-level readers -/

section Readers

variable {b : Problem.Param} {A : Type} [(L b).Structure A] [Finite A] [Nonempty A]

variable (b A) in
/-- The number whose bits are the ranks of the elements satisfying `S`. -/
noncomputable def numE (S : A → Prop) : ℕ :=
  num (Nat.card A) fun j => decide (S (elt b j))

variable (b A) in
/-- The list of the `f a` for the elements `a` satisfying `P`, in increasing rank. -/
noncomputable def lstE {α : Type} (P : A → Prop) (f : A → α) : List α :=
  lst (Nat.card A) (fun i => decide (P (elt b i))) fun i => f (elt b i)

variable (b A) in
/-- The finite set of the `f a` for the elements `a` satisfying `P`. -/
noncomputable def fsetE {α : Type} [DecidableEq α] (P : A → Prop) (f : A → α) : Finset α :=
  fset (Nat.card A) (fun i => decide (P (elt b i))) fun i => f (elt b i)

variable (hl : LinLt b A)
include hl

theorem numE_eq_iff (S S' : A → Prop) : numE b A S = numE b A S' ↔ ∀ a, S a ↔ S' a := by
  constructor
  · intro h a
    have key : ∀ (T : A → Prop), numE b A T =
        ∑ i ∈ (Finset.range (Nat.card A)).filter (fun i => T (elt b i)), 2 ^ i := by
      intro T
      unfold numE num
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ => by simp
    rw [key, key] at h
    have h' := Finset.geomSum_injective (le_refl 2) h
    have hm := congrArg (fun s => rank b A a ∈ s) h'
    simp only [Finset.mem_filter, Finset.mem_range, rank_lt_card hl a, true_and,
      elt_rank hl] at hm
    exact Iff.of_eq hm
  · intro h
    unfold numE
    exact num_congr fun j _ => by simp [h]

theorem mem_lstE {α : Type} (P : A → Prop) (f : A → α) (y : α) :
    y ∈ lstE b A P f ↔ ∃ a, P a ∧ f a = y := by
  unfold lstE lst
  simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨i, ⟨-, hi⟩, rfl⟩
    exact ⟨_, hi, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨rank b A a, ⟨rank_lt_card hl a, by rwa [elt_rank hl]⟩, by rw [elt_rank hl]⟩

theorem mem_fsetE {α : Type} [DecidableEq α] (P : A → Prop) (f : A → α) (y : α) :
    y ∈ fsetE b A P f ↔ ∃ a, P a ∧ f a = y := by
  unfold fsetE fset
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨i, ⟨-, hi⟩, rfl⟩
    exact ⟨_, hi, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨rank b A a, ⟨rank_lt_card hl a, by rwa [elt_rank hl]⟩, by rw [elt_rank hl]⟩

omit hl in
variable (b) in
/-- A predicate is downward closed for `lt`. -/
def DownClosed (P : A → Prop) : Prop :=
  ∀ x y : A, P y → Lt b x y → P x

omit hl in
variable (b) in
/-- The number of elements satisfying `P`. -/
noncomputable def cnt (P : A → Prop) : ℕ :=
  ((Finset.range (Nat.card A)).filter fun i => P (elt b i)).card

theorem downClosed_iff_lt (P : A → Prop) (hP : DownClosed b P) (a : A) :
    P a ↔ rank b A a < cnt b P := by
  have hset : (Finset.range (Nat.card A)).filter (fun i => P (elt b i)) =
      Finset.range (cnt b P) := by
    -- the filtered set is an initial segment of the naturals
    have hdown : ∀ i j, i < j → j < Nat.card A → P (elt b j) → P (elt b i) := by
      intro i j hij hj hPj
      refine hP _ _ hPj ?_
      rw [lt_iff_rank hl, rank_elt hl (by omega), rank_elt hl hj]
      exact hij
    set s := (Finset.range (Nat.card A)).filter (fun i => P (elt b i)) with hs
    have hsub : ∀ i j, i < j → j ∈ s → i ∈ s := by
      intro i j hij hj
      simp only [hs, Finset.mem_filter, Finset.mem_range] at hj ⊢
      exact ⟨by omega, hdown i j hij hj.1 hj.2⟩
    -- an initial segment of ℕ is `range` of its card
    ext i
    simp only [Finset.mem_range]
    constructor
    · intro hi
      have : Finset.range (i + 1) ⊆ s := fun j hj =>
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).eq_or_lt.elim (fun h => h ▸ hi)
          (fun h => hsub j i h hi)
      have := Finset.card_le_card this
      simp only [Finset.card_range] at this
      unfold cnt
      rw [← hs]
      omega
    · intro hi
      by_contra hni
      have : s ⊆ Finset.range i := by
        intro j hj
        simp only [Finset.mem_range]
        by_contra hji
        rcases Nat.eq_or_lt_of_le (not_lt.mp hji) with h | h
        · exact hni (h ▸ hj)
        · exact hni (hsub i j h hj)
      have := Finset.card_le_card this
      simp only [Finset.card_range] at this
      unfold cnt at hi
      rw [← hs] at hi
      omega
  have := congrArg (fun s => rank b A a ∈ s) hset
  simp only [Finset.mem_filter, Finset.mem_range, rank_lt_card hl a, true_and,
    elt_rank hl] at this
  exact Iff.of_eq this

omit [Finite A] hl in
theorem cnt_le (P : A → Prop) : cnt b P ≤ Nat.card A := by
  unfold cnt
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem lstE_of_downClosed {α : Type} (P : A → Prop) (hP : DownClosed b P) (f : A → α) :
    lstE b A P f = (List.range (cnt b P)).map fun i => f (elt b i) := by
  unfold lstE lst
  congr 1
  rw [← range_filter_lt (Nat.card A) (cnt b P) (cnt_le P)]
  refine List.filter_congr fun i hi => ?_
  have hi' := List.mem_range.mp hi
  have := downClosed_iff_lt hl P hP (elt b i)
  rw [rank_elt hl hi'] at this
  simp [this]

end Readers

/-! ## The instance read, element by element -/

section EInst

variable (b : Problem.Param) (A : Type) [(L b).Structure A] [Finite A] [Nonempty A]

/-- The `a`-th atom of the query `s`. -/
noncomputable def eAtom (s : Bool) (a : A) : Problem.Atom :=
  (numE b A fun c => RelMap (L := L b) (Rel.atomName s) ![a, c],
    lstE b A (fun k => RelMap (L := L b) (Rel.atomArity s) ![a, k]) fun k =>
      numE b A fun c => RelMap (L := L b) (Rel.atomArg s) ![a, k, c])

/-- The query `s`. -/
noncomputable def eCQ (s : Bool) : Problem.CQ where
  head := lstE b A (fun a => RelMap (L := L b) (Rel.headLen s) ![a]) fun a =>
    numE b A fun c => RelMap (L := L b) (Rel.headBit s) ![a, c]
  body := lstE b A (fun a => RelMap (L := L b) (Rel.bodyLen s) ![a]) (eAtom b A s)

/-- The `f`-th fact of the `e`-th example of side `p`. -/
noncomputable def eFact (p : Bool) (e f : A) : Problem.Fact :=
  (numE b A fun c => RelMap (L := L b) (Rel.factName p) ![e, f, c],
    lstE b A (fun k => RelMap (L := L b) (Rel.factArity p) ![e, f, k]) fun k =>
      numE b A fun c => RelMap (L := L b) (Rel.factArg p) ![e, f, k, c])

/-- The `e`-th example of side `p`. -/
noncomputable def eEx (p : Bool) (e : A) : Problem.DataExample :=
  (fsetE b A (fun f => RelMap (L := L b) (Rel.fact p) ![e, f]) (eFact b A p e),
    lstE b A (fun k => RelMap (L := L b) (Rel.tupLen p) ![e, k]) fun k =>
      numE b A fun c => RelMap (L := L b) (Rel.tupBit p) ![e, k, c])

/-- The examples of side `p`. -/
noncomputable def eExs (p : Bool) : Finset Problem.DataExample :=
  fsetE b A (fun e => RelMap (L := L b) (Rel.ex p) ![e]) (eEx b A p)

/-- The instance read, element by element. -/
noncomputable def eInst : Problem.Instance where
  q := eCQ b A true
  E := ⟨eExs b A true, eExs b A false⟩
  q' := eCQ b A false

variable {b A}

theorem decodeFact_eTab (p : Bool) (e : ℕ) :
    decodeFact (Nat.card A) (eTab b A) p e = fun f => eFact b A p (elt b e) (elt b f) := by
  funext f
  simp only [decodeFact, eTab, fun_vecCons, fun_vecEmpty, eFact, numE, lstE]

theorem decodeEx_eTab (p : Bool) :
    decodeEx (Nat.card A) (eTab b A) p = fun e => eEx b A p (elt b e) := by
  funext e
  simp only [decodeEx, decodeFact_eTab, eTab, fun_vecCons, fun_vecEmpty, eEx, numE, lstE,
    fsetE]

theorem readInst_eq (hl : LinLt b A) : readInst b A = eInst b A := by
  rw [readInst_eq_eTab hl]
  simp only [decodeEx_eTab, decodeT, decodeCQ, decodeEx, decodeFact, eTab, fun_vecCons, fun_vecEmpty, eInst,
    eCQ, eAtom, eExs, eEx, eFact, numE, lstE, fsetE]

end EInst

end Spec
