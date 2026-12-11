import Proof.Struct

/-!
# The canonical conditions, read structurally

On a finite well-formed structure, the conditions of `CcqProof.Canon` for the
equivalence `Eocc` and the well-formedness of the query read off the structure are
expressed with first-order conditions on the structure and on a few auxiliary relations
(the chains `T`, a counter `Cnt` and a guessed map `G`).
-/

set_option linter.unusedSectionVars false

namespace CcqProof

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

/-- Reachability, as a 4-ary relation. -/
def Reach4 {A : Type} [L.Structure A] (x s y t : A) : Prop := Reach (x, s) (y, t)

/-- Distinct constants are never identified. -/
def C1T {A : Type} [L.Structure A] (T : A → A → A → A → Prop) : Prop :=
  ∀ x s y t, T x s y t → ¬ ArgVar x s → ¬ ArgVar y t → SameTerm x s y t

/-- The two sides of an inequality are never identified. -/
def C2T {A : Type} [L.Structure A] (T : A → A → A → A → Prop) : Prop :=
  ∀ x s t, Neqp x → HasArg x s → HasArg x t → s ≠ t → ¬ T x s x t

/-- `G` maps the atoms of the negated conjunction `b` into the canonical database. -/
def ValidB {A : Type} [L.Structure A] (b : A) (G : A → A → Prop)
    (T : A → A → A → A → Prop) : Prop :=
  (∀ x, InBlk x b → ∃ y, G x y) ∧
  (∀ x y, InBlk x b → G x y → PAtom y ∧ SameName x y ∧ (∀ s, HasArg x s ↔ HasArg y s) ∧
    ∀ s, HasArg x s → (¬ ArgVar x s ∨ PVarT x s) → T x s y s) ∧
  (∀ x y x' y' s s', InBlk x b → InBlk x' b → G x y → G x' y' → HasArg x s → HasArg x' s' →
    ArgVar x s → ¬ PVarT x s → SameTerm x s x' s' → T y s y' s')

theorem validB_mono {A : Type} [L.Structure A] {b : A} {G : A → A → Prop}
    {T T' : A → A → A → A → Prop} (hT : ∀ x s y t, T x s y t → T' x s y t)
    (h : ValidB b G T) : ValidB b G T' :=
  ⟨h.1, fun x y hx hy => let ⟨h1, h2, h3, h4⟩ := h.2.1 x y hx hy
    ⟨h1, h2, h3, fun s hs hv => hT _ _ _ _ (h4 s hs hv)⟩,
    fun x y x' y' s s' h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      hT _ _ _ _ (h.2.2 x y x' y' s s' h1 h2 h3 h4 h5 h6 h7 h8 h9)⟩

/-- The atoms of the negated conjunction `b`. -/
def blkAtoms {A : Type} [L.Structure A] (b : A) : Set Problem.Atom :=
  {a | ∃ x, InBlk x b ∧ a = atomAt x}

theorem read_negConj {A : Type} [L.Structure A] :
    (Spec.read A).negConj = {B | ∃ b : A, Blk b ∧ B = blkAtoms b} := rfl

section CanonS

variable {A : Type} [L.Structure A] [Finite A] (hw : WF A)
include hw

theorem c1_iff : (∀ c c', Eocc A (.const c) (.const c') → c = c') ↔ C1T (Reach4 (A := A)) := by
  constructor
  · intro h x s y t hr hx hy
    obtain ⟨hxs, hyt⟩ := reach_occ hr
    rw [sameTerm_iff hw]
    have he := (eocc_iff_reach hw (o := (x, s)) (o' := (y, t)) hxs hyt).mpr hr
    simp only at he
    rw [(occTerm_eq_const x s _).mpr ⟨hx, rfl⟩, (occTerm_eq_const y t _).mpr ⟨hy, rfl⟩] at he ⊢
    rw [h _ _ he]
  · rintro h c c' (he | ⟨o, o', h1, h2, hr⟩)
    · cases he
      rfl
    · obtain ⟨hx, -⟩ := (occTerm_eq_const _ _ _).mp h1
      obtain ⟨hy, -⟩ := (occTerm_eq_const _ _ _).mp h2
      have := (sameTerm_iff hw _ _ _ _).mp (h _ _ _ _ hr hx hy)
      rw [h1, h2] at this
      cases this
      rfl

theorem c2_iff : (∀ e ∈ (Spec.read A).neqs, ¬ Eocc A e.1 e.2) ↔ C2T (Reach4 (A := A)) := by
  constructor
  · intro h x s t hx hs ht hst hr
    obtain ⟨hN, -, hz0, hz1, hu⟩ := eq_slots hw x (Or.inr hx)
    have hne := h (termAt x 0, termAt x 1) ⟨x, hx, rfl⟩
    simp only [hz0, hz1] at hne
    rcases (hu s).mp hs with rfl | rfl <;> rcases (hu t).mp ht with rfl | rfl
    · exact hst rfl
    · exact hne ((eocc_iff_reach hw (o := (x, _)) (o' := (x, _)) hs ht).mpr hr)
    · exact hne ((eocc_iff_reach hw (o := (x, _)) (o' := (x, _)) ht hs).mpr (reach_symm hr))
    · exact hst rfl
  · rintro h e ⟨x, hx, rfl⟩ he
    obtain ⟨hN, -, hz0, hz1, hu⟩ := eq_slots hw x (Or.inr hx)
    simp only [hz0, hz1] at he
    have hs := (hu (penum hw ⟨0, by omega⟩)).mpr (Or.inl rfl)
    have ht := (hu (penum hw ⟨1, by omega⟩)).mpr (Or.inr rfl)
    exact h x _ _ hx hs ht (penum_zero_ne_one hw hN)
      ((eocc_iff_reach hw (o := (x, _)) (o' := (x, _)) hs ht).mp he)

/-- Same slots means same number of arguments. -/
theorem nargs_eq_of_slots {x y : A} (h : ∀ s, HasArg x s ↔ HasArg y s) : nargs x = nargs y := by
  unfold nargs
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq, h s]

theorem slots_of_nargs {x y : A} (h : nargs x = nargs y) (s : A) : HasArg x s ↔ HasArg y s := by
  constructor
  · intro hs
    obtain ⟨k, rfl⟩ := (posn_iff_penum hw s).mp (hasArg_posn hw hs)
    rw [hasArg_penum_iff hw] at hs ⊢
    omega
  · intro hs
    obtain ⟨k, rfl⟩ := (posn_iff_penum hw s).mp (hasArg_posn hw hs)
    rw [hasArg_penum_iff hw] at hs ⊢
    omega

theorem argAt_atomAt' (x : A) (k : Fin (NP A)) (hk : (k : ℕ) < nargs x) :
    argAt (atomAt x) k = occTerm x (penum hw k) := argAt_atomAt hw x hk

theorem homE_iff (b : A) :
    HomE (Spec.read A) (Eocc A) (blkAtoms b) ↔ ∃ G, ValidB b G (Reach4 (A := A)) := by
  classical
  constructor
  · rintro ⟨σ, hσ1, hσ2, hσ3⟩
    have hy : ∀ x, InBlk x b → ∃ y : A, PAtom y ∧ atomAt y = σ (atomAt x) := by
      intro x hx
      obtain ⟨y, hy, he⟩ := (hσ1 _ ⟨x, hx, rfl⟩).1
      exact ⟨y, hy, he.symm⟩
    refine ⟨fun x y => InBlk x b ∧ PAtom y ∧ atomAt y = σ (atomAt x),
      fun x hx => let ⟨y, h⟩ := hy x hx; ⟨y, hx, h⟩, ?_, ?_⟩
    · rintro x y hx ⟨-, hyP, hyσ⟩
      obtain ⟨-, hpred, hlen⟩ := hσ1 _ ⟨x, hx, rfl⟩
      rw [← hyσ] at hpred hlen
      simp only [atomAt, List.length_map, List.length_range] at hpred hlen
      have hslots := slots_of_nargs hw hlen
      refine ⟨hyP, (name_eq_iff hw x y).mp hpred.symm, fun s => (hslots s).symm, ?_⟩
      intro s hs hcond
      obtain ⟨k, rfl⟩ := (posn_iff_penum hw s).mp (hasArg_posn hw hs)
      have hk := (hasArg_penum_iff hw x k).mp hs
      have hky : (k : ℕ) < nargs y := by rw [hlen]; exact hk
      have h3 := hσ3 _ ⟨x, hx, rfl⟩ k (by rw [atomAt_length hw]; exact hk) (by
        intro z hz
        rw [argAt_atomAt' hw x k hk] at hz
        obtain ⟨hv, rfl⟩ := (occTerm_eq_var _ _ _).mp hz
        rcases hcond with hc | hc
        · exact absurd hv hc
        · exact (pvarT_iff hw x _ hv).mp hc)
      rw [← hyσ, argAt_atomAt' hw x k hk, argAt_atomAt' hw y k hky] at h3
      exact (eocc_iff_reach hw (o := (x, _)) (o' := (y, _)) hs
        ((hasArg_penum_iff hw y k).mpr hky)).mp h3
    · rintro x y x' y' s s' hx hx' ⟨-, -, hyσ⟩ ⟨-, -, hyσ'⟩ hs hs' hv hnp hst
      obtain ⟨k, rfl⟩ := (posn_iff_penum hw s).mp (hasArg_posn hw hs)
      obtain ⟨k', rfl⟩ := (posn_iff_penum hw s').mp (hasArg_posn hw hs')
      have hk := (hasArg_penum_iff hw x k).mp hs
      have hk' := (hasArg_penum_iff hw x' k').mp hs'
      obtain ⟨-, -, hlen⟩ := hσ1 _ ⟨x, hx, rfl⟩
      obtain ⟨-, -, hlen'⟩ := hσ1 _ ⟨x', hx', rfl⟩
      rw [← hyσ] at hlen
      rw [← hyσ'] at hlen'
      simp only [atomAt, List.length_map, List.length_range] at hlen hlen'
      have hky : (k : ℕ) < nargs y := by rw [hlen]; exact hk
      have hky' : (k' : ℕ) < nargs y' := by rw [hlen']; exact hk'
      have hterm : occTerm x (penum hw k) = .var (numOf (ArgBit x (penum hw k))) :=
        (occTerm_eq_var _ _ _).mpr ⟨hv, rfl⟩
      have hterm' : occTerm x' (penum hw k') = .var (numOf (ArgBit x (penum hw k))) := by
        rw [← hterm]
        exact ((sameTerm_iff hw _ _ _ _).mp hst).symm
      have h2 := hσ2 _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ k k' (numOf (ArgBit x (penum hw k)))
        (by rw [atomAt_length hw]; exact hk) (by rw [atomAt_length hw]; exact hk')
        (by rw [argAt_atomAt' hw x k hk]; exact hterm)
        (by rw [argAt_atomAt' hw x' k' hk']; exact hterm')
        (fun hp => hnp ((pvarT_iff hw x _ hv).mpr hp))
      rw [← hyσ, ← hyσ', argAt_atomAt' hw y k hky, argAt_atomAt' hw y' k' hky'] at h2
      exact (eocc_iff_reach hw (o := (y, _)) (o' := (y', _))
        ((hasArg_penum_iff hw y k).mpr hky) ((hasArg_penum_iff hw y' k').mpr hky')).mp h2
  · rintro ⟨G, hG1, hG2, hG3⟩
    -- for each atom of the block, a chosen element carrying it and a chosen image
    have hchoose : ∀ a ∈ blkAtoms b, ∃ x y, InBlk x b ∧ a = atomAt x ∧ G x y := by
      rintro a ⟨x, hx, rfl⟩
      obtain ⟨y, hy⟩ := hG1 x hx
      exact ⟨x, y, hx, rfl, hy⟩
    let xa : Problem.Atom → A := fun a =>
      if h : a ∈ blkAtoms b then (hchoose a h).choose else b
    let ya : Problem.Atom → A := fun a =>
      if h : a ∈ blkAtoms b then (hchoose a h).choose_spec.choose else b
    have hxy : ∀ a ∈ blkAtoms b, InBlk (xa a) b ∧ a = atomAt (xa a) ∧ G (xa a) (ya a) := by
      intro a ha
      simp only [xa, ya, dif_T ha]
      exact (hchoose a ha).choose_spec.choose_spec
    -- the facts about one atom of the block
    have hfacts : ∀ a ∈ blkAtoms b, InBlk (xa a) b ∧ G (xa a) (ya a) ∧
        a.args.length = nargs (xa a) ∧ nargs (ya a) = nargs (xa a) ∧
        (∀ i, i < nargs (xa a) → argAt a i = argAt (atomAt (xa a)) i) ∧
        (∀ s, HasArg (xa a) s ↔ HasArg (ya a) s) := by
      intro a ha
      obtain ⟨hx, ha_eq, hg⟩ := hxy _ ha
      obtain ⟨-, -, hsl, -⟩ := hG2 _ _ hx hg
      refine ⟨hx, hg, ?_, (nargs_eq_of_slots hw hsl).symm, fun i _ => ?_, hsl⟩
      · rw [← atomAt_length hw]
        exact congrArg (fun a => a.args.length) ha_eq
      · exact congrArg (fun a => argAt a i) ha_eq
    refine ⟨fun a => atomAt (ya a), ?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨hx, ha_eq, hg⟩ := hxy _ ha
      obtain ⟨hP, hn, -, -⟩ := hG2 _ _ hx hg
      obtain ⟨-, -, hlen, hny, -, -⟩ := hfacts a ha
      refine ⟨⟨_, hP, rfl⟩, ?_, ?_⟩
      · have : a.pred = name (xa a) := congrArg Problem.Atom.pred ha_eq
        rw [this]
        exact ((name_eq_iff hw _ _).mpr hn).symm
      · rw [atomAt_length hw, hlen, hny]
    · intro a ha a' ha' i j z hi hj hai haj hnp
      obtain ⟨hx, hg, hlen, hny, harg, hsl⟩ := hfacts a ha
      obtain ⟨hx', hg', hlen', hny', harg', hsl'⟩ := hfacts a' ha'
      rw [hlen] at hi
      rw [hlen'] at hj
      have hiN := lt_of_lt_of_le hi (nargs_le hw _)
      have hjN := lt_of_lt_of_le hj (nargs_le hw _)
      rw [harg i hi, argAt_atomAt hw _ hi] at hai
      rw [harg' j hj, argAt_atomAt hw _ hj] at haj
      have hs := (hasArg_penum_iff hw _ ⟨i, hiN⟩).mpr hi
      have hs' := (hasArg_penum_iff hw _ ⟨j, hjN⟩).mpr hj
      obtain ⟨hv, hz⟩ := (occTerm_eq_var _ _ _).mp hai
      have hst : SameTerm (xa a) (penum hw ⟨i, hiN⟩) (xa a') (penum hw ⟨j, hjN⟩) :=
        (sameTerm_iff hw _ _ _ _).mpr (hai.trans haj.symm)
      have hr := hG3 _ _ _ _ _ _ hx hx' hg hg' hs hs' hv
        (fun hp => hnp (hz ▸ (pvarT_iff hw _ _ hv).mp hp)) hst
      have hy := (hsl _).mp hs
      have hy' := (hsl' _).mp hs'
      have hi' : i < nargs (ya a) := by rw [hny]; exact hi
      have hj' : j < nargs (ya a') := by rw [hny']; exact hj
      rw [argAt_atomAt hw _ hi', argAt_atomAt hw _ hj']
      exact (eocc_iff_reach hw (o := (ya a, _)) (o' := (ya a', _)) hy hy').mpr hr
    · intro a ha i hi hcond
      obtain ⟨hx, hg, hlen, hny, harg, hsl⟩ := hfacts a ha
      obtain ⟨-, -, -, h4⟩ := hG2 _ _ hx hg
      rw [hlen] at hi
      have hiN := lt_of_lt_of_le hi (nargs_le hw _)
      have hs := (hasArg_penum_iff hw _ ⟨i, hiN⟩).mpr hi
      have hy := (hsl _).mp hs
      have hi' : i < nargs (ya a) := by rw [hny]; exact hi
      rw [harg i hi, argAt_atomAt hw _ hi] at hcond ⊢
      rw [argAt_atomAt hw _ hi']
      refine (eocc_iff_reach hw (o := (xa a, _)) (o' := (ya a, _)) hs hy).mpr ?_
      refine h4 _ hs ?_
      by_cases hv : ArgVar (xa a) (penum hw ⟨i, hiN⟩)
      · right
        exact (pvarT_iff hw _ _ hv).mpr (hcond _ ((occTerm_eq_var _ _ _).mpr ⟨hv, rfl⟩))
      · exact Or.inl hv

theorem c3_iff : (∀ B ∈ (Spec.read A).negConj, ¬ HomE (Spec.read A) (Eocc A) B) ↔
    ∀ b, Blk b → ¬ ∃ G, ValidB b G (Reach4 (A := A)) := by
  rw [read_negConj]
  constructor
  · intro h b hb
    rw [← homE_iff hw]
    exact h _ ⟨b, hb, rfl⟩
  · rintro h B ⟨b, hb, rfl⟩
    rw [homE_iff hw]
    exact h b hb

end CanonS

/-! ### The binary counter and well-formedness -/

theorem testBit_succ_iff : ∀ (j k : ℕ), (k + 1).testBit j = true ↔
    (k.testBit j = true ↔ ¬ ∀ i < j, k.testBit i = true)
  | 0, k => by
    simp only [Nat.testBit_zero, decide_eq_true_eq, Nat.not_lt_zero, IsEmpty.forall_iff,
      implies_true, not_true_eq_false, iff_false]
    omega
  | j + 1, k => by
    rw [Nat.testBit_add_one, Nat.testBit_add_one]
    have hall : (∀ i < j + 1, k.testBit i = true) ↔
        k % 2 = 1 ∧ ∀ i < j, (k / 2).testBit i = true := by
      constructor
      · intro h
        refine ⟨?_, fun i hi => ?_⟩
        · have := h 0 (by omega)
          simpa [Nat.testBit_zero] using this
        · rw [Nat.testBit_div_two]
          exact h (i + 1) (by omega)
      · rintro ⟨h0, h⟩ i hi
        cases i with
        | zero => simpa [Nat.testBit_zero] using h0
        | succ i =>
          rw [← Nat.testBit_div_two]
          exact h i (by omega)
    rw [hall]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · have : (k + 1) / 2 = k / 2 := by omega
      rw [this]
      simp [hk]
    · have : (k + 1) / 2 = k / 2 + 1 := by omega
      rw [this, testBit_succ_iff j (k / 2)]
      simp [hk]

/-- `Cnt p q`: bit `q` of `rank p + 1`, characterized by increments along the positions. -/
def CntOK {A : Type} [L.Structure A] (Cnt : A → A → Prop) : Prop :=
  (∀ p q, MinPos Le Posn p → Posn q → (Cnt p q ↔ q = p)) ∧
  (∀ p p' q, SuccPos Le Posn p p' → Posn q →
    (Cnt p' q ↔ (Cnt p q ↔ ¬ ∀ r, Posn r → Le r q → r ≠ q → Cnt p r)))

/-- The arity of the schema entry `y` is the number of arguments of `x`. -/
def ArityOK {A : Type} [L.Structure A] (Cnt : A → A → Prop) (y x : A) : Prop :=
  ((∀ s, ¬ HasArg x s) ∧ ∀ q, ¬ ABit y q) ∨
  ∃ s, HasArg x s ∧ (∀ t, HasArg x t → Le t s) ∧ ∀ q, Posn q → (ABit y q ↔ Cnt s q)

/-- Well-formedness of the query read off the structure, structurally. -/
def InstWFS {A : Type} [L.Structure A] (Cnt : A → A → Prop) : Prop :=
  (∀ x : A, Sch x → ∃ q, ABit x q) ∧
  (∀ x y : A, Sch x → Sch y → SameName x y → SameArity x y) ∧
  (∀ x : A, PAtom x → ∃ y, Sch y ∧ SameName x y ∧ ArityOK Cnt y x) ∧
  (∀ x b : A, InBlk x b → ∃ y, Sch y ∧ SameName x y ∧ ArityOK Cnt y x) ∧
  (∃ x : A, PAtom x) ∧
  (∀ x : A, Ans x → ∃ y t, PosOcc y t ∧ ∀ p, Bit x p ↔ ArgBit y t p) ∧
  (∀ x s : A, Neqp x → ArgVar x s → PVarT x s) ∧
  (∀ b : A, Blk b → ∃ x, InBlk x b)

section Counter

variable {A : Type} [L.Structure A] [Finite A] (hw : WF A)
include hw

theorem minPos_penum (i : Fin (NP A)) : MinPos Le Posn (penum hw i) ↔ (i : ℕ) = 0 := by
  constructor
  · rintro ⟨-, h⟩
    have := (le_penum hw _ _).mp (h _ (posn_penum hw ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.2⟩))
    rw [Fin.le_def] at this
    simp at this
    exact this
  · intro h
    refine ⟨posn_penum hw i, fun q hq => ?_⟩
    obtain ⟨j, rfl⟩ := (posn_iff_penum hw q).mp hq
    rw [le_penum hw, Fin.le_def, h]
    exact Nat.zero_le _

theorem succPos_penum (i i' : Fin (NP A)) :
    SuccPos Le Posn (penum hw i) (penum hw i') ↔ (i' : ℕ) = i + 1 := by
  constructor
  · rintro ⟨-, -, hle, hne, h⟩
    rw [le_penum hw, Fin.le_def] at hle
    have hne' : (i : ℕ) ≠ i' := fun he => hne (congrArg _ (Fin.ext he))
    by_contra hc
    have hi'2 := i'.2
    have hlt : (i : ℕ) + 1 < NP A := by omega
    rcases h (penum hw ⟨i + 1, hlt⟩) (posn_penum hw _) ((le_penum hw _ _).mpr
      (by rw [Fin.le_def]; simp)) ((le_penum hw _ _).mpr (by rw [Fin.le_def]; simp; omega))
      with h1 | h1
    · have := congrArg Fin.val (penum_injective hw h1)
      simp at this
    · have := congrArg Fin.val (penum_injective hw h1)
      simp at this
      omega
  · intro h
    refine ⟨posn_penum hw i, posn_penum hw i', (le_penum hw _ _).mpr (by
      rw [Fin.le_def]; omega), fun he => ?_, fun r hr h1 h2 => ?_⟩
    · have := congrArg Fin.val (penum_injective hw he)
      omega
    · obtain ⟨k, rfl⟩ := (posn_iff_penum hw r).mp hr
      rw [le_penum hw, Fin.le_def] at h1 h2
      rcases Nat.eq_or_lt_of_le h1 with h3 | h3
      · left
        exact congrArg _ (Fin.ext h3.symm)
      · right
        exact congrArg _ (Fin.ext (by omega))

theorem forall_below_penum (j : Fin (NP A)) (P : A → Prop) :
    (∀ r, Posn r → Le r (penum hw j) → r ≠ penum hw j → P r) ↔
      ∀ k : Fin (NP A), k < j → P (penum hw k) := by
  constructor
  · intro h k hk
    refine h _ (posn_penum hw k) ((le_penum hw _ _).mpr hk.le) fun he => ?_
    exact absurd (penum_injective hw he) (ne_of_lt hk)
  · intro h r hr hle hne
    obtain ⟨k, rfl⟩ := (posn_iff_penum hw r).mp hr
    rw [le_penum hw] at hle
    exact h k (lt_of_le_of_ne hle fun he => hne (congrArg _ he))

/-- The counter is determined by its defining conditions. -/
theorem cntOK_iff (Cnt : A → A → Prop) :
    CntOK Cnt ↔ ∀ i j : Fin (NP A),
      (Cnt (penum hw i) (penum hw j) ↔ ((i : ℕ) + 1).testBit j = true) := by
  have hone : ∀ j : ℕ, (0 + 1).testBit j = true ↔ j = 0 := by
    intro j
    rw [testBit_succ_iff]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff, not_not]
    constructor
    · intro h
      by_contra hj
      exact absurd (h 0 (by omega)) (by simp)
    · rintro rfl i hi
      omega
  constructor
  · rintro ⟨h1, h2⟩ i
    obtain ⟨i, hi⟩ := i
    induction i with
    | zero =>
      intro j
      rw [h1 _ _ ((minPos_penum hw _).mpr rfl) (posn_penum hw j)]
      rw [hone]
      constructor
      · intro he
        exact congrArg Fin.val (penum_injective hw he)
      · intro he
        exact congrArg _ (Fin.ext he)
    | succ i ih =>
      intro j
      have hi' : i < NP A := by omega
      rw [h2 (penum hw ⟨i, hi'⟩) _ _ ((succPos_penum hw _ _).mpr rfl) (posn_penum hw j),
        forall_below_penum hw]
      simp only [ih hi']
      have key : (∀ k : Fin (NP A), k < j → (i + 1).testBit k = true) ↔
          ∀ n < (j : ℕ), (i + 1).testBit n = true :=
        ⟨fun h n hn => h ⟨n, by omega⟩ hn, fun h k hk => h k hk⟩
      rw [key, testBit_succ_iff (j : ℕ) (i + 1)]
  · intro h
    refine ⟨fun p q hp hq => ?_, fun p p' q hpp hq => ?_⟩
    · obtain ⟨i, rfl⟩ := (posn_iff_penum hw p).mp hp.1
      obtain ⟨j, rfl⟩ := (posn_iff_penum hw q).mp hq
      have hi := (minPos_penum hw i).mp hp
      rw [h, hi, hone]
      constructor
      · intro he
        exact congrArg _ (Fin.ext (by rw [he, hi]))
      · intro he
        have := congrArg Fin.val (penum_injective hw he)
        omega
    · obtain ⟨i, rfl⟩ := (posn_iff_penum hw p).mp hpp.1
      obtain ⟨i', rfl⟩ := (posn_iff_penum hw p').mp hpp.2.1
      obtain ⟨j, rfl⟩ := (posn_iff_penum hw q).mp hq
      have hii := (succPos_penum hw i i').mp hpp
      rw [forall_below_penum hw, h, hii, h]
      simp only [h]
      have key : (∀ k : Fin (NP A), k < j → ((i : ℕ) + 1).testBit k = true) ↔
          ∀ n < (j : ℕ), ((i : ℕ) + 1).testBit n = true :=
        ⟨fun h n hn => h ⟨n, by omega⟩ hn, fun h k hk => h k hk⟩
      rw [key, testBit_succ_iff (j : ℕ) (i + 1)]

theorem cntOK_exists : ∃ Cnt : A → A → Prop, CntOK Cnt := by
  refine ⟨fun p q => ∃ i j : Fin (NP A), p = penum hw i ∧ q = penum hw j ∧
    ((i : ℕ) + 1).testBit j = true, (cntOK_iff hw _).mpr fun i j => ?_⟩
  constructor
  · rintro ⟨i', j', h1, h2, h3⟩
    rw [penum_injective hw h1, penum_injective hw h2]
    exact h3
  · exact fun h => ⟨i, j, rfl, rfl, h⟩

theorem nargs_eq_zero_iff (x : A) : nargs x = 0 ↔ ∀ s, ¬ HasArg x s := by
  constructor
  · intro h s hs
    obtain ⟨k, rfl⟩ := (posn_iff_penum hw s).mp (hasArg_posn hw hs)
    have := (hasArg_penum_iff hw x k).mp hs
    omega
  · intro h
    unfold nargs
    rw [Set.ncard_eq_zero]
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun _ => h s

theorem arity_eq_zero_iff (y : A) : arity y = 0 ↔ ∀ q, ¬ ABit y q := by
  unfold arity
  rw [numOf_eq_zero_iff hw]
  exact ⟨fun h q hq => h q (wf_abit hw _ _ hq).2 hq, fun h q _ => h q⟩

theorem arityOK_iff {Cnt : A → A → Prop} (hc : CntOK Cnt) (y x : A) :
    ArityOK Cnt y x ↔ arity y = nargs x := by
  have hcnt := (cntOK_iff hw Cnt).mp hc
  rcases Nat.eq_zero_or_pos (nargs x) with h0 | hpos
  · rw [h0]
    have hno := (nargs_eq_zero_iff hw x).mp h0
    rw [arity_eq_zero_iff hw]
    constructor
    · rintro (⟨-, h⟩ | ⟨s, hs, -⟩)
      · exact h
      · exact absurd hs (hno s)
    · exact fun h => Or.inl ⟨hno, h⟩
  · obtain ⟨m, hm⟩ : ∃ m, nargs x = m + 1 := ⟨nargs x - 1, by omega⟩
    have hmN : m < NP A := by have := nargs_le hw x; omega
    have hlast : HasArg x (penum hw ⟨m, hmN⟩) := (hasArg_penum_iff hw x _).mpr (by simp; omega)
    rw [hm]
    constructor
    · rintro (⟨h, -⟩ | ⟨s, hs, hmax, hbits⟩)
      · exact absurd hlast (h _)
      · obtain ⟨k, rfl⟩ := (posn_iff_penum hw s).mp (hasArg_posn hw hs)
        have hk := (hasArg_penum_iff hw x k).mp hs
        have hkm := (le_penum hw _ _).mp (hmax _ hlast)
        rw [Fin.le_def] at hkm
        have hk' : (k : ℕ) = m := by simp at hkm; omega
        unfold arity
        refine numOf_eq_of_testBit hw _ _ ?_ fun j => ?_
        · calc m + 1 ≤ NP A := by omega
            _ < 2 ^ NP A := Nat.lt_two_pow_self
        · rw [hbits _ (posn_penum hw j), hcnt, hk']
    · intro ha
      refine Or.inr ⟨_, hlast, fun t ht => ?_, fun q hq => ?_⟩
      · obtain ⟨k, rfl⟩ := (posn_iff_penum hw t).mp (hasArg_posn hw ht)
        have hk := (hasArg_penum_iff hw x k).mp ht
        rw [le_penum hw, Fin.le_def]
        simp
        omega
      · obtain ⟨j, rfl⟩ := (posn_iff_penum hw q).mp hq
        rw [hcnt]
        unfold arity at ha
        rw [← ha, testBit_numOf hw]

theorem instWF_iff {Cnt : A → A → Prop} (hc : CntOK Cnt) :
    InstWFS Cnt ↔ (Spec.read A).WellFormed := by
  unfold InstWFS AbsInstance.WellFormed
  have hsch : ∀ P : ℕ × ℕ → Prop, (∀ p ∈ (Spec.read A).schema, P p) ↔
      ∀ x : A, Sch x → P (name x, arity x) := by
    intro P
    simp only [Spec.read, Set.mem_ofPred_eq]
    exact ⟨fun h x hx => h _ ⟨x, hx, rfl⟩, by rintro h p ⟨x, hx, rfl⟩; exact h x hx⟩
  have hmemsch : ∀ x : A, ((atomAt x).pred, (atomAt x).args.length) ∈ (Spec.read A).schema ↔
      ∃ y, Sch y ∧ SameName x y ∧ ArityOK Cnt y x := by
    intro x
    simp only [Spec.read, Set.mem_ofPred_eq, Prod.mk.injEq]
    refine exists_congr fun y => and_congr_right fun _ => ?_
    rw [arityOK_iff hw hc, ← name_eq_iff hw, atomAt_length hw]
    exact and_congr Iff.rfl eq_comm
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_
    (and_congr ?_ (and_congr ?_ ?_))))))
  · rw [hsch (fun p => 0 < p.2)]
    refine forall_congr' fun x => imp_congr_right fun _ => ?_
    rw [Nat.pos_iff_ne_zero, ne_eq, arity_eq_zero_iff hw]
    simp
  · constructor
    · rintro h p ⟨x, hx, rfl⟩ p' ⟨y, hy, rfl⟩ he
      exact (arity_eq_iff hw _ _).mpr (h x y hx hy ((name_eq_iff hw _ _).mp he))
    · intro h x y hx hy hn
      exact (arity_eq_iff hw _ _).mp (h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ((name_eq_iff hw _ _).mpr hn))
  · simp only [Spec.read, Set.mem_ofPred_eq]
    constructor
    · rintro h a ⟨x, hx, rfl⟩
      exact (hmemsch x).mpr (h x hx)
    · intro h x hx
      exact (hmemsch x).mp (h _ ⟨x, hx, rfl⟩)
  · rw [read_negConj]
    constructor
    · rintro h B ⟨b, hb, rfl⟩ a ⟨x, hx, rfl⟩
      exact (hmemsch x).mpr (h x b hx)
    · intro h x b hx
      exact (hmemsch x).mp (h _ ⟨b, (wf_inBlk hw _ _ hx).1, rfl⟩ _ ⟨x, hx, rfl⟩)
  · simp only [Spec.read]
    exact ⟨fun ⟨x, hx⟩ => ⟨_, x, hx, rfl⟩, fun ⟨_, x, hx, _⟩ => ⟨x, hx⟩⟩
  · constructor
    · rintro h v ⟨x, hx, rfl⟩
      obtain ⟨y, t, ho, hb⟩ := h x hx
      rw [read_posVar hw]
      refine ⟨y, t, ho, ?_⟩
      unfold name
      rw [numOf_eq_iff hw]
      exact fun p _ => (hb p).symm
    · intro h x hx
      obtain ⟨y, t, ho, hb⟩ := (read_posVar hw _).mp (h _ ⟨x, hx, rfl⟩)
      refine ⟨y, t, ho, fun p => ?_⟩
      unfold name at hb
      have := (numOf_eq_iff hw _ _).mp hb
      constructor
      · intro hp
        exact ((this p (wf_bit hw _ _ hp).2).mpr hp)
      · intro hp
        exact ((this p (wf_argBit hw _ _ _ hp).2).mp hp)
  · simp only [Problem.Term.HasVar]
    constructor
    · rintro h e ⟨x, hx, rfl⟩ v hv
      obtain ⟨hN, -, hz0, hz1, hu⟩ := eq_slots hw x (Or.inr hx)
      simp only [hz0, hz1] at hv
      rcases hv with hv | hv <;>
      · obtain ⟨hav, rfl⟩ := (occTerm_eq_var _ _ _).mp hv
        exact (pvarT_iff hw _ _ hav).mp (h x _ hx hav)
    · intro h x s hx hv
      obtain ⟨hN, -, hz0, hz1, hu⟩ := eq_slots hw x (Or.inr hx)
      rw [pvarT_iff hw _ _ hv]
      have hh := h _ ⟨x, hx, rfl⟩ (numOf (ArgBit x s))
      simp only [hz0, hz1] at hh
      apply hh
      rcases (hu s).mp (wf_argVar hw _ _ hv) with rfl | rfl
      · exact Or.inl ((occTerm_eq_var _ _ _).mpr ⟨hv, rfl⟩)
      · exact Or.inr ((occTerm_eq_var _ _ _).mpr ⟨hv, rfl⟩)
  · rw [read_negConj]
    constructor
    · rintro h B ⟨b, hb, rfl⟩
      obtain ⟨x, hx⟩ := h b hb
      exact ⟨_, x, hx, rfl⟩
    · intro h b hb
      obtain ⟨_, x, hx, -⟩ := h _ ⟨b, hb, rfl⟩
      exact ⟨x, hx⟩

end Counter

/-! ### Justified chains -/

/-- `T` is a set of pairs of slots, each justified by a step or by two `Ord`-smaller pairs
of `T`, `Ord` being a strict order. -/
def Justified {A : Type} [L.Structure A] (T : A → A → A → A → Prop)
    (Ord : A → A → A → A → A → A → A → A → Prop) : Prop :=
  (∀ x s y t, T x s y t → HasArg x s ∧ HasArg y t ∧ (BaseRel x s y t ∨
      ∃ z u, T x s z u ∧ T z u y t ∧ Ord x s z u x s y t ∧ Ord z u y t x s y t)) ∧
  (∀ a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : A, Ord a1 a2 a3 a4 b1 b2 b3 b4 →
      Ord b1 b2 b3 b4 c1 c2 c3 c4 → Ord a1 a2 a3 a4 c1 c2 c3 c4) ∧
  (∀ a1 a2 a3 a4 : A, ¬ Ord a1 a2 a3 a4 a1 a2 a3 a4)

section Just

variable {A : Type} [L.Structure A] [Finite A]

theorem justified_sound {T : A → A → A → A → Prop}
    {Ord : A → A → A → A → A → A → A → A → Prop} (hj : Justified T Ord) :
    ∀ x s y t, T x s y t → Reach4 x s y t := by
  let r : (A × A × A × A) → (A × A × A × A) → Prop := fun q q' =>
    Ord q.1 q.2.1 q.2.2.1 q.2.2.2 q'.1 q'.2.1 q'.2.2.1 q'.2.2.2
  have : IsTrans _ r := ⟨fun _ _ _ h1 h2 => hj.2.1 _ _ _ _ _ _ _ _ _ _ _ _ h1 h2⟩
  have : Std.Irrefl r := ⟨fun _ => hj.2.2 _ _ _ _⟩
  have wf := Finite.wellFounded_of_trans_of_irrefl r
  suffices H : ∀ q : A × A × A × A, T q.1 q.2.1 q.2.2.1 q.2.2.2 →
      Reach4 q.1 q.2.1 q.2.2.1 q.2.2.2 from
    fun x s y t h => H (x, s, y, t) h
  intro q
  induction q using wf.induction with
  | _ q ih =>
    intro hT
    obtain ⟨h1, h2, hb | ⟨z, u, hT1, hT2, hO1, hO2⟩⟩ := hj.1 _ _ _ _ hT
    · exact reach_of_base ⟨h1, h2, hb⟩
    · exact reach_trans (ih (q.1, q.2.1, z, u) hO1 hT1) (ih (z, u, q.2.2.1, q.2.2.2) hO2 hT2)

theorem justified_reach :
    ∃ Ord : A → A → A → A → A → A → A → A → Prop, Justified (Reach4 (A := A)) Ord := by
  classical
  let dist : A × A × A × A → ℕ := fun q =>
    if h : ∃ n, Path n (q.1, q.2.1) (q.2.2.1, q.2.2.2) then Nat.find h else 0
  refine ⟨fun a1 a2 a3 a4 b1 b2 b3 b4 => dist (a1, a2, a3, a4) < dist (b1, b2, b3, b4),
    ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 => lt_trans h1 h2, fun _ _ _ _ => lt_irrefl _⟩
  intro x s y t hr
  obtain ⟨h1, h2⟩ := reach_occ hr
  refine ⟨h1, h2, ?_⟩
  have hr' : ∃ n, Path n (x, s) (y, t) := hr
  have hd : dist (x, s, y, t) = Nat.find hr' := by simp only [dist, dif_T hr']
  have hp := Nat.find_spec hr'
  rcases hn : Nat.find hr' with _ | n
  · rw [hn] at hp
    exact Or.inl hp.2.2
  · rw [hn] at hp
    obtain ⟨⟨z, u⟩, hp1, hp2⟩ := hp
    right
    have hr1 : ∃ k, Path k (x, s) (z, u) := ⟨n, hp1⟩
    have hr2 : ∃ k, Path k (z, u) (y, t) := ⟨0, hp2⟩
    refine ⟨z, u, hr1, hr2, ?_, ?_⟩
    · show dist (x, s, z, u) < dist (x, s, y, t)
      rw [hd, hn]
      simp only [dist, dif_T hr1]
      exact Nat.lt_succ_of_le (Nat.find_min' _ hp1)
    · show dist (z, u, y, t) < dist (x, s, y, t)
      rw [hd, hn]
      simp only [dist, dif_T hr2]
      exact lt_of_le_of_lt (Nat.find_min' _ (show Path 0 _ _ from hp2)) (Nat.succ_pos n)

end Just

/-! ### The kernel, in Lean terms -/

/-- What the first-order kernel says about the relation variables. -/
def KSem {A : Type} [L.Structure A] (Cnt : A → A → Prop) (T : A → A → A → A → Prop)
    (Ord : A → A → A → A → A → A → A → A → Prop) (G : A → A → Prop) : Prop :=
  (CntOK Cnt → InstWFS Cnt) ∧
  (Justified T Ord → C1T T ∧ C2T T ∧ ∀ b, Blk b → ¬ ValidB b G T)

/-- **The universal second-order characterization**, in Lean terms. -/
theorem ksem_iff {A : Type} [L.Structure A] [Finite A] (hw : WF A) :
    (∀ Cnt T Ord G, KSem (A := A) Cnt T Ord G) ↔ (Spec.read A).IsYes := by
  rw [isYes_iff_canon (canonHyp_read hw)]
  unfold Canon
  rw [c1_iff hw, c2_iff hw, c3_iff hw]
  constructor
  · intro h
    obtain ⟨Cnt, hc⟩ := cntOK_exists hw
    obtain ⟨Ord, hj⟩ := justified_reach (A := A)
    have h0 := (h Cnt Reach4 Ord fun _ _ => False).2 hj
    refine ⟨(instWF_iff hw hc).mp ((h Cnt Reach4 Ord fun _ _ => False).1 hc), h0.1, h0.2.1, ?_⟩
    rintro b hb ⟨G, hG⟩
    exact ((h Cnt Reach4 Ord G).2 hj).2.2 b hb hG
  · rintro ⟨hwf, h1, h2, h3⟩ Cnt T Ord G
    refine ⟨fun hc => (instWF_iff hw hc).mpr hwf, fun hj => ⟨?_, ?_, ?_⟩⟩
    · intro x s y t hT
      exact h1 x s y t (justified_sound hj _ _ _ _ hT)
    · intro x s t hx hs ht hst hT
      exact h2 x s t hx hs ht hst (justified_sound hj _ _ _ _ hT)
    · intro b hb hv
      exact h3 b hb ⟨G, validB_mono (justified_sound hj) hv⟩

end CcqProof
