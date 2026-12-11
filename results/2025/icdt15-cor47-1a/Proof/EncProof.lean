import Proof.Enc

/-!
# The hardness interpretation: what its output is
-/

set_option linter.unusedSectionVars false

namespace Proof

open DescriptiveComplexity FirstOrder Language Structure Spec

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A]

/-- The output of the interpretation. -/
abbrev MM (A : Type) [Language.wtile.Structure A] [LinearOrder A] := interp.MapRel A

/-- The tag of an element. -/
def tg (m : MM A) : Tg := m.1.1

/-- The coordinates of an element. -/
def co (m : MM A) : Fin 3 → A := m.1.2

theorem dom (m : MM A) : (domF (tg m)).Realize (co m) := m.2

theorem mm_ext {m m' : MM A} (h1 : tg m = tg m') (h2 : co m = co m') : m = m' :=
  Subtype.ext (Prod.ext h1 h2)

/-! ### Domains -/

/-- The domain of atoms, read. -/
def DomAt : Sd → Fm → Pat → (Fin 3 → A) → Prop
  | .q, F, _, c => Valid (symOf F (c 0) (c 1))
  | .p, F, pat, c => WTDig (c 0) ∧ Valid (symOf F (c 1) (c 2)) ∧
      PAllowed (c 0) (symOf F (c 1) (c 2)) (patL F pat)
  | .n, F, pat, c => IsLinOrd (WTLe (A := A)) ∧ Valid (symOf F (c 0) (c 1)) ∧
      NAllowed (symOf F (c 0) (c 1)) (tileL F c pat)

theorem realize_domAt (sd : Sd) (F : Fm) (pat : Pat) (c : Fin 3 → A) :
    (domAt sd F pat).Realize c ↔ DomAt sd F pat c := by
  cases sd <;> simp only [domAt, DomAt, Formula.realize_inf, realize_validF, realize_r1F,
    realize_pAllowF, realize_linF, realize_nAllowF] <;> rfl

theorem realize_minAll (c : Fin 3 → A) : (minAll : LO.Formula (Fin 3)).Realize c ↔ ∀ k a, c k ≤ a := by
  simp only [minAll, Formula.realize_inf, realize_minF]
  constructor
  · rintro ⟨h0, h1, h2⟩ k a
    fin_cases k
    · exact h0 a
    · exact h1 a
    · exact h2 a
  · intro h; exact ⟨h 0, h 1, h 2⟩

theorem realize_min12 (c : Fin 3 → A) : (min12 : LO.Formula (Fin 3)).Realize c ↔ (∀ a, c 1 ≤ a) ∧ ∀ a, c 2 ≤ a := by
  simp only [min12, Formula.realize_inf, realize_minF]

theorem eq_of_min {x y : A} (hx : ∀ a, x ≤ a) (hy : ∀ a, y ≤ a) : x = y :=
  le_antisymm (hx y) (hy x)

/-! ### The relations, read -/

theorem pt_iff (m : MM A) : Pt m ↔ (tg m).isPt = true := by
  change RelMap _ _ ↔ _
  rw [RelFOInterpretation.relMap_mapRel]
  simp only [interp, relF, realize_pF]; rfl

theorem qry_iff (m : MM A) : Qry m ↔ tg m = .bq := by
  change RelMap _ _ ↔ _
  rw [RelFOInterpretation.relMap_mapRel]
  simp only [interp, relF, realize_pF]; rfl

theorem pex_iff (m : MM A) : Pex m ↔ tg m = .bp := by
  change RelMap _ _ ↔ _
  rw [RelFOInterpretation.relMap_mapRel]
  simp only [interp, relF, realize_pF]; rfl

theorem nex_iff (m : MM A) : Nex m ↔ tg m = .bn := by
  change RelMap _ _ ↔ _
  rw [RelFOInterpretation.relMap_mapRel]
  simp only [interp, relF, realize_pF]; rfl

theorem lt_iff (m m' : MM A) : Lt m m' ↔ (tg m).isPt = true ∧ (tg m').isPt = true ∧
    ((tg m).ord < (tg m').ord ∨ (¬(tg m).ord < (tg m').ord ∧ tg m = tg m' ∧
      (tg m).multi = true ∧ co m 0 < co m' 0)) := by
  change RelMap _ _ ↔ _
  rw [RelFOInterpretation.relMap_mapRel]
  simp only [interp, relF, ltRel]
  change (ltRel (tg m) (tg m')).Realize _ ↔ _
  unfold ltRel
  split_ifs with h1 h2 h3
  · simp only [Formula.realize_top, true_iff]; exact ⟨h1.1, h1.2, Or.inl h2⟩
  · simp only [realize_ltF]
    constructor
    · intro h; exact ⟨h1.1, h1.2, Or.inr ⟨h2, h3.1, h3.2, h⟩⟩
    · rintro ⟨-, -, h | ⟨-, -, -, h⟩⟩
      · exact absurd h h2
      · exact h
  · simp only [Formula.realize_bot, false_iff]
    rintro ⟨-, -, h | ⟨-, h4, h5, -⟩⟩
    · exact h2 h
    · exact h3 ⟨h4, h5⟩
  · simp only [Formula.realize_bot, false_iff]
    rintro ⟨h4, h5, -⟩
    exact h1 ⟨h4, h5⟩

theorem tup_iff (o b : MM A) : ¬RelMap cgTup ![o, b] := by
  rw [RelFOInterpretation.relMap_mapRel]
  simp [interp, relF]

/-- The entries of an atom. -/
theorem arg_iff (o a : MM A) : RelMap cgArg ![o, a] ↔
    ∃ sd F pat k, tg o = .en sd F pat k ∧ tg a = .at sd F pat ∧ co o = co a := by
  rw [RelFOInterpretation.relMap_mapRel]
  change (argRel (tg o) (tg a)).Realize _ ↔ _
  rcases ho : tg o with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨sd, F, pat, k⟩ <;>
    rcases ha : tg a with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨sd', F', pat'⟩ | _ <;>
    simp only [argRel, Formula.realize_bot, false_iff, not_exists, reduceCtorEq, false_and,
      and_false, imp_false, not_false_eq_true, implies_true]
  split_ifs with h
  · obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [Formula.realize_inf, realize_eqF, Tg.en.injEq, Tg.at.injEq, true_and]
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨sd, F, pat, k, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, funext fun i => ?_⟩
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    · rintro ⟨_, _, _, _, -, -, hc⟩
      exact ⟨congrFun hc 0, congrFun hc 1, congrFun hc 2⟩
  · simp only [Formula.realize_bot, false_iff, not_exists, Tg.en.injEq, Tg.at.injEq]
    rintro _ _ _ _ ⟨⟨rfl, rfl, rfl, -⟩, ⟨h1, h2, h3⟩, -⟩
    exact h ⟨h1.symm, h2.symm, h3.symm⟩

/-- The position of an entry. -/
theorem idx_iff {o : MM A} {sd F pat k} (ho : tg o = .en sd F pat k) (p : MM A) :
    Idx o p ↔ tg p = (if k then .p1 else .p0) := by
  change RelMap _ _ ↔ _
  rw [RelFOInterpretation.relMap_mapRel]
  change (idxRel (tg o) (tg p)).Realize _ ↔ _
  rw [ho]
  rcases tg p with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    cases k <;> simp [idxRel]

/-- The atoms of the query block. -/
theorem inb_q {a b : MM A} (hb : tg b = .bq) : Inb a b ↔ ∃ F pat, tg a = .at .q F pat := by
  change RelMap _ _ ↔ _
  rw [RelFOInterpretation.relMap_mapRel]
  change (inbRel (tg a) (tg b)).Realize _ ↔ _
  rw [hb]
  rcases tg a with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨sd, F, pat⟩ | _ <;>
    (try cases sd) <;> simp [inbRel]

/-- The atoms of a positive block. -/
theorem inb_p {a b : MM A} (hb : tg b = .bp) :
    Inb a b ↔ ∃ F pat, tg a = .at .p F pat ∧ co a 0 = co b 0 := by
  change RelMap _ _ ↔ _
  rw [RelFOInterpretation.relMap_mapRel]
  change (inbRel (tg a) (tg b)).Realize _ ↔ _
  rw [hb]
  rcases tg a with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨sd, F, pat⟩ | _ <;>
    (try cases sd) <;> simp [inbRel, co]

/-- The atoms of the negative block. -/
theorem inb_n {a b : MM A} (hb : tg b = .bn) : Inb a b ↔ ∃ F pat, tg a = .at .n F pat := by
  change RelMap _ _ ↔ _
  rw [RelFOInterpretation.relMap_mapRel]
  change (inbRel (tg a) (tg b)).Realize _ ↔ _
  rw [hb]
  rcases tg a with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨sd, F, pat⟩ | _ <;>
    (try cases sd) <;> simp [inbRel]


/-- The bits of an atom. -/
theorem bit_at {a : MM A} {sd F pat} (ha : tg a = .at sd F pat) (p : MM A) :
    Bit a p ↔ tg p = .pm F ∨ (tg p = .pi1 ∧ 1 ≤ F.nIdx ∧ co p 0 = co a (i1pos sd)) ∨
      (tg p = .pi2 ∧ F.nIdx = 2 ∧ co p 0 = co a (i2pos sd)) := by
  change RelMap _ _ ↔ _
  rw [RelFOInterpretation.relMap_mapRel]
  change (bitRel (tg a) (tg p)).Realize _ ↔ _
  rw [ha]
  rcases hp : tg p with _ | _ | _ | F' | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp [bitRel, eq_comm, co]

theorem bit_en_q {o : MM A} {F pat k} (ho : tg o = .en .q F pat k) (p : MM A) : ¬Bit o p := by
  change ¬RelMap _ _
  rw [RelFOInterpretation.relMap_mapRel]
  change ¬(bitRel (tg o) (tg p)).Realize _
  rw [ho]
  rcases tg p with _ | _ | _ | F' | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [bitRel]

theorem bit_en_p {o : MM A} {F pat k} (ho : tg o = .en .p F pat k) (p : MM A) :
    Bit o p ↔ (tg p = .p0 ∧ (bitsOf pat k).1 = true) ∨ (tg p = .p1 ∧ (bitsOf pat k).2 = true) := by
  change RelMap _ _ ↔ _
  rw [RelFOInterpretation.relMap_mapRel]
  change (bitRel (tg o) (tg p)).Realize _ ↔ _
  rw [ho]
  rcases tg p with _ | _ | _ | F' | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [bitRel]

theorem bit_en_n {o : MM A} {F pat k} (ho : tg o = .en .n F pat k) (p : MM A) :
    Bit o p ↔ (tg p = .pt ∧ co p 0 = co o (tpos F k)) ∨ (tg p = .pf ∧ flagOf pat k = true) := by
  change RelMap _ _ ↔ _
  rw [RelFOInterpretation.relMap_mapRel]
  change (bitRel (tg o) (tg p)).Realize _ ↔ _
  rw [ho]
  rcases tg p with _ | _ | _ | F' | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [bitRel, co]

/-! ### Points -/

theorem isPt_cases (t : Tg) : t.isPt = true ↔
    t = .p0 ∨ t = .p1 ∨ t = .pf ∨ (∃ F, t = .pm F) ∨ t = .pi1 ∨ t = .pi2 ∨ t = .pt := by
  cases t <;> simp [Tg.isPt]

theorem ord_inj {t t' : Tg} (h1 : t.isPt = true) (h2 : t'.isPt = true) (h : t.ord = t'.ord) :
    t = t' := by
  cases t <;> cases t' <;> simp [Tg.isPt, Tg.ord] at h1 h2 h ⊢
  all_goals first
    | omega
    | (have := Fm.idx_inj (by omega : _); exact this)
    | (rename_i F; cases F <;> simp [Fm.idx] at h)

/-- Coordinates of a point beyond the first are the least element. -/
theorem pt_co12 {p : MM A} (hp : (tg p).isPt = true) : (∀ a, co p 1 ≤ a) ∧ ∀ a, co p 2 ≤ a := by
  have hd := dom p
  rcases (isPt_cases _).mp hp with h | h | h | ⟨F, h⟩ | h | h | h <;> rw [h] at hd <;>
    simp only [domF, realize_minAll, realize_min12] at hd
  all_goals first | exact hd | exact ⟨hd 1, hd 2⟩

/-- Single points have all coordinates least. -/
theorem pt_co0 {p : MM A} (hp : (tg p).isPt = true) (hm : (tg p).multi = false) :
    ∀ a, co p 0 ≤ a := by
  have hd := dom p
  rcases (isPt_cases _).mp hp with h | h | h | ⟨F, h⟩ | h | h | h <;> rw [h] at hd hm <;>
    simp only [domF, realize_minAll, realize_min12, Tg.multi] at hd hm
  all_goals first | exact hd 0 | exact absurd hm (by decide)

theorem pt_eq {p p' : MM A} (hp : (tg p).isPt = true) (ht : tg p = tg p')
    (h0 : co p 0 = co p' 0) : p = p' := by
  have hp' : (tg p').isPt = true := ht ▸ hp
  refine mm_ext ht (funext fun k => ?_)
  fin_cases k
  · exact h0
  · exact eq_of_min (pt_co12 hp).1 (pt_co12 hp').1
  · exact eq_of_min (pt_co12 hp).2 (pt_co12 hp').2

theorem pt_eq_single {p p' : MM A} (hp : (tg p).isPt = true) (ht : tg p = tg p')
    (hm : (tg p).multi = false) : p = p' :=
  pt_eq hp ht (eq_of_min (pt_co0 hp hm) (pt_co0 (ht ▸ hp) (ht ▸ hm)))

/-! ### Well-formedness -/

variable [Finite A] [Nonempty A]

theorem exists_mn : ∃ m : A, ∀ a, m ≤ a := by
  obtain ⟨m, hm⟩ := Finite.exists_min (id : A → A)
  exact ⟨m, hm⟩

/-- The least element. -/
noncomputable def mn : A := (exists_mn (A := A)).choose

theorem mn_le (a : A) : mn ≤ a := (exists_mn (A := A)).choose_spec a

/-- The element of a tag whose coordinates are all least. -/
noncomputable def mkMin (t : Tg) (h : domF t = minAll) : MM A :=
  ⟨(t, fun _ => mn), by
    change (domF t).Realize (fun _ => mn)
    rw [h, realize_minAll]; exact fun _ => mn_le⟩

/-- The element of a tag whose first coordinate is `a`, the others least. -/
noncomputable def mk12 (t : Tg) (h : domF t = min12) (a : A) : MM A :=
  ⟨(t, ![a, mn, mn]), by
    change (domF t).Realize _
    rw [h, realize_min12]; exact ⟨mn_le, mn_le⟩⟩

/-- The points and blocks. -/
noncomputable def p0E : MM A := mkMin .p0 rfl
noncomputable def p1E : MM A := mkMin .p1 rfl
noncomputable def pfE : MM A := mkMin .pf rfl
noncomputable def pmE (F : Fm) : MM A := mkMin (.pm F) rfl
noncomputable def bqE : MM A := mkMin .bq rfl
noncomputable def bnE : MM A := mkMin .bn rfl
noncomputable def pi1E (a : A) : MM A := mk12 .pi1 rfl a
noncomputable def pi2E (a : A) : MM A := mk12 .pi2 rfl a
noncomputable def ptE (a : A) : MM A := mk12 .pt rfl a

@[simp] theorem tg_p0E : tg (p0E (A := A)) = .p0 := rfl
@[simp] theorem tg_p1E : tg (p1E (A := A)) = .p1 := rfl
@[simp] theorem tg_pfE : tg (pfE (A := A)) = .pf := rfl
@[simp] theorem tg_pmE (F : Fm) : tg (pmE (A := A) F) = .pm F := rfl
@[simp] theorem tg_bqE : tg (bqE (A := A)) = .bq := rfl
@[simp] theorem tg_bnE : tg (bnE (A := A)) = .bn := rfl
@[simp] theorem tg_pi1E (a : A) : tg (pi1E a) = .pi1 := rfl
@[simp] theorem tg_pi2E (a : A) : tg (pi2E a) = .pi2 := rfl
@[simp] theorem tg_ptE (a : A) : tg (ptE a) = .pt := rfl
@[simp] theorem co_pi1E (a : A) : co (pi1E a) 0 = a := rfl
@[simp] theorem co_pi2E (a : A) : co (pi2E a) 0 = a := rfl
@[simp] theorem co_ptE (a : A) : co (ptE a) 0 = a := rfl

theorem eq_p0E {p : MM A} (h : tg p = .p0) : p = p0E :=
  pt_eq_single (by rw [h]; rfl) (by rw [h]; rfl) (by rw [h]; rfl)
theorem eq_p1E {p : MM A} (h : tg p = .p1) : p = p1E :=
  pt_eq_single (by rw [h]; rfl) (by rw [h]; rfl) (by rw [h]; rfl)
theorem eq_pfE {p : MM A} (h : tg p = .pf) : p = pfE :=
  pt_eq_single (by rw [h]; rfl) (by rw [h]; rfl) (by rw [h]; rfl)
theorem eq_pmE {p : MM A} {F : Fm} (h : tg p = .pm F) : p = pmE F :=
  pt_eq_single (by rw [h]; rfl) (by rw [h]; rfl) (by rw [h]; rfl)
theorem eq_pi1E {p : MM A} (h : tg p = .pi1) : p = pi1E (co p 0) :=
  pt_eq (by rw [h]; rfl) (by rw [h]; rfl) rfl
theorem eq_pi2E {p : MM A} (h : tg p = .pi2) : p = pi2E (co p 0) :=
  pt_eq (by rw [h]; rfl) (by rw [h]; rfl) rfl
theorem eq_ptE {p : MM A} (h : tg p = .pt) : p = ptE (co p 0) :=
  pt_eq (by rw [h]; rfl) (by rw [h]; rfl) rfl

theorem eq_bqE {b : MM A} (h : tg b = .bq) : b = bqE := by
  have hd := dom b
  rw [h] at hd
  simp only [domF, realize_minAll] at hd
  exact mm_ext h (funext fun k => eq_of_min (hd k) mn_le)

theorem eq_bnE {b : MM A} (h : tg b = .bn) : b = bnE := by
  have hd := dom b
  rw [h] at hd
  simp only [domF, realize_minAll] at hd
  exact mm_ext h (funext fun k => eq_of_min (hd k) mn_le)

theorem pi1E_inj : Function.Injective (pi1E (A := A)) := fun a b h => by
  have := congrArg (fun m => co m 0) h; simpa using this
theorem pi2E_inj : Function.Injective (pi2E (A := A)) := fun a b h => by
  have := congrArg (fun m => co m 0) h; simpa using this
theorem ptE_inj : Function.Injective (ptE (A := A)) := fun a b h => by
  have := congrArg (fun m => co m 0) h; simpa using this

/-- The entry of an atom at a position. -/
noncomputable def enE (a : MM A) {sd F pat} (ha : tg a = .at sd F pat) (k : Bool)
    (hk : k = true → F.bin = true) : MM A :=
  ⟨(.en sd F pat k, co a), by
    have hd := dom a
    rw [ha] at hd
    change (domAt sd F pat ⊓ pF (k = true → F.bin = true)).Realize (co a)
    simp only [Formula.realize_inf, realize_pF]
    exact ⟨hd, hk⟩⟩

@[simp] theorem tg_enE (a : MM A) {sd F pat} (ha : tg a = .at sd F pat) (k : Bool) (hk) :
    tg (enE a ha k hk) = .en sd F pat k := rfl
@[simp] theorem co_enE (a : MM A) {sd F pat} (ha : tg a = .at sd F pat) (k : Bool) (hk) :
    co (enE a ha k hk) = co a := rfl

theorem en_bin {o : MM A} {sd F pat} (ho : tg o = .en sd F pat true) : F.bin = true := by
  have hd := dom o
  rw [ho] at hd
  simp only [domF, Formula.realize_inf, realize_pF] at hd
  simpa using hd.2

theorem en_domAt {o : MM A} {sd F pat k} (ho : tg o = .en sd F pat k) :
    DomAt sd F pat (co o) := by
  have hd := dom o
  rw [ho] at hd
  simp only [domF, Formula.realize_inf, realize_pF] at hd
  exact (realize_domAt _ _ _ _).mp hd.1

theorem at_domAt {a : MM A} {sd F pat} (ha : tg a = .at sd F pat) : DomAt sd F pat (co a) := by
  have hd := dom a
  rw [ha] at hd
  exact (realize_domAt _ _ _ _).mp hd

theorem wf : WF (MM A) := by
  refine ⟨⟨bqE, (qry_iff _).mpr rfl, fun b hb => eq_bqE ((qry_iff b).mp hb)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro p _ h
    rcases (lt_iff p p).mp h with ⟨-, -, h | ⟨-, -, -, h⟩⟩
    · exact lt_irrefl _ h
    · exact lt_irrefl _ h
  · intro p q r hp hq hr h1 h2
    rw [lt_iff] at h1 h2 ⊢
    obtain ⟨hp', hq', h1⟩ := h1
    obtain ⟨-, hr', h2⟩ := h2
    refine ⟨hp', hr', ?_⟩
    rcases h1 with h1 | ⟨h1n, h1t, h1m, h1c⟩ <;> rcases h2 with h2 | ⟨h2n, h2t, h2m, h2c⟩
    · exact Or.inl (h1.trans h2)
    · rw [← h2t]; exact Or.inl h1
    · rw [h1t]; exact Or.inl h2
    · right
      refine ⟨by rw [h1t, h2t]; exact lt_irrefl _, h1t.trans h2t, h1m, h1c.trans h2c⟩
  · intro p q hp hq
    rw [pt_iff] at hp hq
    rcases lt_trichotomy (tg p).ord (tg q).ord with h | h | h
    · exact Or.inl ((lt_iff p q).mpr ⟨hp, hq, Or.inl h⟩)
    · have ht := ord_inj hp hq h
      cases hm : (tg p).multi
      · exact Or.inr (Or.inl (pt_eq_single hp ht hm))
      · rcases lt_trichotomy (co p 0) (co q 0) with hc | hc | hc
        · exact Or.inl ((lt_iff p q).mpr ⟨hp, hq, Or.inr ⟨by rw [h]; exact lt_irrefl _,
            ht, hm, hc⟩⟩)
        · exact Or.inr (Or.inl (pt_eq hp ht hc))
        · exact Or.inr (Or.inr ((lt_iff q p).mpr ⟨hq, hp, Or.inr ⟨by rw [h]; exact lt_irrefl _,
            ht.symm, ht ▸ hm, hc⟩⟩))
    · exact Or.inr (Or.inr ((lt_iff q p).mpr ⟨hq, hp, Or.inl h⟩))
  · refine ⟨fun o a h => ?_, fun o o' a p h h' _ hi hi' => ?_, fun o a p p' h _ hi _ hlt => ?_⟩
    · obtain ⟨sd, F, pat, k, ho, -, -⟩ := (arg_iff o a).mp h
      refine ⟨if k then p1E else p0E, ?_, ?_, fun p' _ hp' => ?_⟩
      · rw [pt_iff]; cases k <;> rfl
      · rw [idx_iff ho]; cases k <;> rfl
      · rw [idx_iff ho] at hp'
        cases k
        · exact eq_p0E hp'
        · exact eq_p1E hp'
    · obtain ⟨sd, F, pat, k, ho, ha, hc⟩ := (arg_iff o a).mp h
      obtain ⟨sd', F', pat', k', ho', ha', hc'⟩ := (arg_iff o' a).mp h'
      rw [ha] at ha'
      cases ha'
      rw [idx_iff ho] at hi
      rw [idx_iff ho'] at hi'
      have hk : k = k' := by
        rw [hi] at hi'; cases k <;> cases k' <;> simp_all
      subst hk
      exact mm_ext (ho.trans ho'.symm) (hc.trans hc'.symm)
    · obtain ⟨sd, F, pat, k, ho, ha, hc⟩ := (arg_iff o a).mp h
      rw [idx_iff ho] at hi
      rw [lt_iff] at hlt
      obtain ⟨hp', -, hlt⟩ := hlt
      cases k
      · simp only [Bool.false_eq_true, ↓reduceIte] at hi
        rw [hi] at hlt
        rcases hlt with h1 | ⟨-, h2, h3, -⟩
        · simp [Tg.ord] at h1
        · rw [h2] at h3; simp [Tg.multi] at h3
      · simp only [↓reduceIte] at hi
        rw [hi] at hlt
        have hp0 : tg p' = .p0 := by
          rcases hlt with h1 | ⟨-, h2, h3, -⟩
          · have h0 : (tg p').ord = 0 := by
              have : Tg.p1.ord = 1 := rfl
              omega
            exact ord_inj hp' rfl (by rw [h0]; rfl)
          · rw [h2] at h3; simp [Tg.multi] at h3
        refine ⟨enE a ha false (by simp), (arg_iff _ a).mpr ⟨sd, F, pat, false, rfl, ha, rfl⟩, ?_⟩
        rw [idx_iff (tg_enE a ha false _)]
        exact hp0
  · refine ⟨fun o a h => absurd h (tup_iff o a), fun o o' a p h => absurd h (tup_iff o a),
      fun o a p p' h => absurd h (tup_iff o a)⟩

end Proof
