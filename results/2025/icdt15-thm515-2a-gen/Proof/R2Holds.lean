import Proof.R2WF

/-!
# Reduction 2: correctness
-/

set_option linter.unusedSectionVars false

namespace Gen

open FirstOrder Language Structure DescriptiveComplexity Spec
open Classical

variable {A : Type} [Language.php.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

noncomputable instance : Fintype (interp2.Map A) := inferInstanceAs (Fintype (T2 × (Fin 3 → A)))

local notation "M2" => interp2.Map A

/-- The least element. -/
noncomputable def bot2 (A : Type) [LinearOrder A] [Fintype A] [Nonempty A] : A :=
  (Finite.exists_min (id : A → A)).choose
theorem bot2_spec : IsBot (bot2 A) := (Finite.exists_min (id : A → A)).choose_spec

/-- The constant element with a tag. -/
noncomputable def cst (t : T2) : O2 A := (t, ![bot2 A, bot2 A, bot2 A])
/-- The element with a tag and one significant coordinate. -/
noncomputable def el1 (t : T2) (a : A) : O2 A := (t, ![a, bot2 A, bot2 A])
/-- The element with a tag and two significant coordinates. -/
noncomputable def el2 (t : T2) (a b : A) : O2 A := (t, ![a, b, bot2 A])

theorem valid_cst {t : T2} (ht : t.sig = 0) (he : ExtraV t ![bot2 A, bot2 A, bot2 A]) :
    Valid2 (cst (A := A) t) := valid2_const bot2_spec ht he

theorem valid_el1 {t : T2} (ht : t.sig = 1) (a : A) (he : ExtraV t ![a, bot2 A, bot2 A]) :
    Valid2 (el1 t a) := valid2_mk1 bot2_spec ht a he

theorem valid_el2 {t : T2} (ht : t.sig = 2) (a b : A) (he : ExtraV t ![a, b, bot2 A]) :
    Valid2 (el2 t a b) := by
  refine ⟨fun j hj => ?_, he⟩
  fin_cases j
  · simp [el2, ht] at hj
  · simp [el2, ht] at hj
  · exact bot2_spec

theorem eq_cst {x : O2 A} (hx : Valid2 x) (ht : x.1.sig = 0) : x = cst x.1 :=
  valid2_ext hx ⟨fun j _ => by fin_cases j <;> exact bot2_spec, by
    obtain ⟨t, w⟩ := x
    have : w = ![bot2 A, bot2 A, bot2 A] := funext fun j =>
      isBot_unique (hx.1 j (by change t.sig ≤ (j : ℕ); simp only at ht; omega))
        (by fin_cases j <;> exact bot2_spec)
    simpa [cst, this] using hx.2⟩ rfl (fun j hj => by
      change (j : ℕ) < x.1.sig at hj; omega)

theorem eq_el1 {x : O2 A} (hx : Valid2 x) (ht : x.1.sig = 1) : x = el1 x.1 (x.2 0) := by
  obtain ⟨t, w⟩ := x
  refine Prod.ext rfl (funext fun j => ?_)
  fin_cases j
  · rfl
  · exact isBot_unique (hx.1 1 (by simp only at ht; simp [ht])) bot2_spec
  · exact isBot_unique (hx.1 2 (by simp only at ht; simp [ht])) bot2_spec

theorem eq_el2 {x : O2 A} (hx : Valid2 x) (ht : x.1.sig = 2) : x = el2 x.1 (x.2 0) (x.2 1) := by
  obtain ⟨t, w⟩ := x
  refine Prod.ext rfl (funext fun j => ?_)
  fin_cases j
  · rfl
  · rfl
  · exact isBot_unique (hx.1 2 (by simp only at ht; simp [ht])) bot2_spec

/-- An element of the output, as an element of the interpreted structure. -/
abbrev toM2 (x : O2 A) : M2 := x

theorem wf2' : WF M2 := wf_of_wellFormed (realize_wfSentence.mpr wf2)

theorem sBit2 (x p : M2) : SBit x p ↔ OBit (x : O2 A) p := rm2_bit' x p
theorem sArg2 (f p x : M2) : SArg f p x ↔ OArg (f : O2 A) p x := rm2_arg' f p x
theorem sSym2 (f s : M2) : SSym f s ↔ OSym (f : O2 A) s := rm2_sym' f s
theorem sFactOf2 (f e : M2) : SFactOf f e ↔ OFactOf (f : O2 A) e := rm2_factOf' f e
theorem sQry2 (x : M2) : SQry x ↔ OQry (x : O2 A) := rm2_query' x
theorem sPosEx2 (x : M2) : SPosEx x ↔ OPosEx (x : O2 A) := rm2_posEx' x
theorem sNegEx2 (x : M2) : SNegEx x ↔ ONegEx (x : O2 A) := rm2_negEx' x
theorem sTup2 (e p x : M2) : ¬ STup e p x := rm2_tup e p x

theorem oBit_ne (a : A) (p : O2 A) : OBit (el1 .ne a) p ↔ p = el1 .pe a := by
  constructor
  · rintro ⟨-, hp, h | ⟨-, h1, h2⟩⟩
    · cases h.1
    · rw [eq_el1 hp (by rw [h1]; rfl), h1, ← h2]; rfl
  · rintro rfl
    exact ⟨valid_el1 rfl a trivial, valid_el1 rfl a trivial, Or.inr ⟨rfl, rfl, rfl⟩⟩

theorem oBit_v1 (p : O2 A) : OBit (cst .v1) p ↔ p = cst .p0 := by
  constructor
  · rintro ⟨-, hp, ⟨-, h⟩ | ⟨h, -⟩⟩
    · rw [eq_cst hp (by rw [h]; rfl), h]
    · cases h
  · rintro rfl
    exact ⟨valid_cst rfl trivial, valid_cst rfl trivial, Or.inl ⟨rfl, rfl⟩⟩

theorem oBit_v0 (p : O2 A) : ¬ OBit (cst .v0) p := by
  rintro ⟨-, -, ⟨h, -⟩ | ⟨h, -⟩⟩ <;> cases h

theorem el1_inj {t t' : T2} {a b : A} (h : el1 t a = el1 t' b) : t = t' ∧ a = b := by
  have h1 := congrArg Prod.fst h
  have h2 := congrFun (congrArg Prod.snd h) 0
  exact ⟨h1, h2⟩

theorem nm_ne_inj (a b : A) : nm (toM2 (el1 .ne a)) = nm (toM2 (el1 .ne b)) ↔ a = b := by
  rw [nm_eq_iff wf2']
  have key : ∀ (c : A) (p : M2), SBit (toM2 (el1 .ne c)) p ↔ (p : O2 A) = el1 .pe c :=
    fun c p => (sBit2 _ _).trans (oBit_ne c p)
  constructor
  · intro h
    have := (h (toM2 (el1 .pe a))).mp ((key a _).mpr rfl)
    exact (el1_inj ((key b _).mp this)).2
  · rintro rfl p; rfl

theorem nm_v0_ne_v1 : nm (toM2 (A := A) (cst .v0)) ≠ nm (toM2 (A := A) (cst .v1)) := by
  intro h
  rw [nm_eq_iff wf2'] at h
  exact oBit_v0 _ ((sBit2 _ _).mp ((h (toM2 (cst .p0))).mpr ((sBit2 _ _).mpr ((oBit_v1 _).mpr rfl))))

/-- The value element given by an argument specification. -/
noncomputable def valOf (t : T2) (oj : Option (Fin 3)) (f : O2 A) : O2 A :=
  match oj with
  | none => cst t
  | some j => el1 t (f.2 j)

theorem oArg_iff {f : O2 A} (hf : Valid2 f) (p y : O2 A) : OArg f p y ↔
    ∃ tp t oj, T2.argSpec f.1 tp = some (t, oj) ∧ p = cst tp ∧ y = valOf t oj f := by
  constructor
  · rintro ⟨-, hp, hy, t, oj, hs, hyt, hj⟩
    have hp' : p.1.sig = 0 := by rcases T2.argSpec_pos hs with h | h <;> rw [h] <;> rfl
    refine ⟨p.1, t, oj, hs, eq_cst hp hp', ?_⟩
    rcases T2.argSpec_val hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, j, rfl⟩
    · rw [eq_cst hy (by rw [hyt]; rfl), hyt]; rfl
    · rw [eq_cst hy (by rw [hyt]; rfl), hyt]; rfl
    · rw [eq_el1 hy (by rw [hyt]; rfl), hyt, hj j rfl]; rfl
  · rintro ⟨tp, t, oj, hs, rfl, rfl⟩
    have hp : Valid2 (cst (A := A) tp) := by
      rcases T2.argSpec_pos hs with rfl | rfl <;> exact valid_cst rfl trivial
    rcases T2.argSpec_val hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, j, rfl⟩
    · exact ⟨hf, hp, valid_cst rfl trivial, _, _, hs, rfl, fun j hj => by cases hj⟩
    · exact ⟨hf, hp, valid_cst rfl trivial, _, _, hs, rfl, fun j hj => by cases hj⟩
    · exact ⟨hf, hp, valid_el1 rfl _ trivial, _, _, hs, rfl, fun j' hj => by cases hj; rfl⟩

theorem mem_argSet2 {f : O2 A} (hf : Valid2 f) (p : M2) :
    p ∈ argSet (toM2 (f)) ↔ ∃ tp r, T2.argSpec f.1 tp = some r ∧ (p : O2 A) = cst tp := by
  rw [argSet, mem_tS]
  have key : ∀ x, aT (toM2 f) p x ↔ ∃ tp t oj, T2.argSpec f.1 tp = some (t, oj) ∧
      (p : O2 A) = cst tp ∧ (x : O2 A) = valOf t oj f :=
    fun x => (sArg2 _ _ _).trans (oArg_iff hf _ _)
  simp only [key]
  constructor
  · rintro ⟨y, tp, t, oj, hs, hp, -⟩; exact ⟨tp, _, hs, hp⟩
  · rintro ⟨tp, ⟨t, oj⟩, hs, hp⟩; exact ⟨valOf t oj f, tp, t, oj, hs, hp, rfl⟩

theorem argN2 {f : O2 A} (hf : Valid2 f) {tp t : T2} {oj : Option (Fin 3)}
    (hs : T2.argSpec f.1 tp = some (t, oj)) :
    argN (toM2 (f)) (toM2 (cst tp)) = nm (toM2 (valOf t oj f)) := by
  unfold argN
  apply tN_eq (goodT_arg wf2' _)
  show SArg _ _ _
  rw [sArg2, oArg_iff hf]
  exact ⟨tp, t, oj, hs, rfl, rfl⟩

theorem symN2 {f : O2 A} (hf : Valid2 f) (hfact : f.1.isFact = true) :
    symN (toM2 (f)) = nm (toM2 (el1 .ne (f.2 f.1.symCoord))) := by
  apply symN_eq wf2'
  rw [sSym2]
  exact ⟨hf, valid_el1 rfl _ trivial, hfact, rfl, rfl⟩

namespace T2

/-- Binary fact tags. -/
def bin : T2 → Bool
  | qf2 | xb00 | xb01 | xb10 | xb11 | bf2 => true
  | _ => false

theorem argSpec_p0 {t : T2} (h : t.isFact = true) : ∃ r, argSpec t p0 = some r := by
  cases t <;> simp_all [isFact, argSpec]

theorem argSpec_p1 {t : T2} (h : t.isFact = true) : (argSpec t p1).isSome = t.bin := by
  cases t <;> simp_all [isFact, argSpec, bin]

end T2

/-- The symbol of a fact. -/
def symIdx (f : O2 A) : A := f.2 f.1.symCoord

theorem fact_sym {f : O2 A} (hf : Valid2 f) (hfact : f.1.isFact = true) :
    (f.1.bin = true → PSym2 (symIdx f)) ∧ (f.1.bin = false → PSym1 (symIdx f)) := by
  obtain ⟨t, w⟩ := f
  obtain ⟨-, he⟩ := hf
  cases t <;> simp_all [T2.isFact, T2.bin, symIdx, T2.symCoord, ExtraV, PF1, PF2]

theorem argSet_fact {f : O2 A} (hf : Valid2 f) (hfact : f.1.isFact = true) :
    argSet (toM2 f) = if f.1.bin then {toM2 (cst .p0), toM2 (cst .p1)} else {toM2 (cst .p0)} := by
  ext p
  rw [mem_argSet2 hf]
  have h0 := T2.argSpec_p0 hfact
  have h1 := T2.argSpec_p1 hfact
  constructor
  · rintro ⟨tp, r, hs, hp⟩
    rcases T2.argSpec_pos hs with rfl | rfl
    · have hp' : p = toM2 (cst .p0) := hp
      rw [hp']
      split_ifs
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_singleton_self _
    · rw [hs] at h1
      simp only [Option.isSome_some] at h1
      have hp' : p = toM2 (cst .p1) := hp
      rw [hp', ← h1, if_pos rfl]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · intro hp
    split_ifs at hp with hb
    · rcases Finset.mem_insert.mp hp with hp | hp
      · obtain ⟨r, hr⟩ := h0
        exact ⟨.p0, r, hr, hp⟩
      · rw [Finset.mem_singleton.mp hp]
        rw [hb, Option.isSome_iff_exists] at h1
        obtain ⟨r, hr⟩ := h1
        exact ⟨.p1, r, hr, rfl⟩
    · rw [Finset.mem_singleton.mp hp]
      obtain ⟨r, hr⟩ := h0
      exact ⟨.p0, r, hr, rfl⟩

theorem cst_p0_ne_p1 : toM2 (A := A) (cst .p0) ≠ toM2 (cst .p1) := by
  intro h; cases congrArg Prod.fst h

theorem argSet_eq_iff {f g : O2 A} (hf : Valid2 f) (hff : f.1.isFact = true) (hg : Valid2 g)
    (hgf : g.1.isFact = true) : argSet (toM2 f) = argSet (toM2 g) ↔ f.1.bin = g.1.bin := by
  rw [argSet_fact hf hff, argSet_fact hg hgf]
  cases hb : f.1.bin <;> cases hb' : g.1.bin <;> simp
  · intro h
    have := Finset.ext_iff.mp h (toM2 (cst .p1))
    simp [cst_p0_ne_p1.symm] at this
  · intro h
    have := Finset.ext_iff.mp h (toM2 (cst .p1))
    simp [cst_p0_ne_p1.symm] at this

theorem symN_fact {f : O2 A} (hf : Valid2 f) (hfact : f.1.isFact = true) :
    symN (toM2 f) = nm (toM2 (el1 .ne (symIdx f))) := symN2 hf hfact

/-- The arity is determined by the symbol. -/
theorem bin_eq_of_sym {f g : O2 A} (hf : Valid2 f) (hff : f.1.isFact = true) (hg : Valid2 g)
    (hgf : g.1.isFact = true) (h : symIdx f = symIdx g) : f.1.bin = g.1.bin := by
  have h1 := fact_sym hf hff
  have h2 := fact_sym hg hgf
  rw [h] at h1
  cases hb : f.1.bin <;> cases hb' : g.1.bin
  · rfl
  · exact absurd (h2.1 hb') (h1.2 hb).2
  · exact absurd (h1.1 hb) (h2.2 hb').2
  · rfl

theorem sQry_iff (y : M2) : SQry y ↔ y = toM2 (cst .q) := by
  rw [sQry2]
  constructor
  · rintro ⟨hv, ht⟩
    have := eq_cst hv (by rw [ht]; rfl)
    rw [ht] at this; exact this
  · intro h; rw [h]; exact ⟨valid_cst rfl trivial, rfl⟩

theorem sPosEx_iff (y : M2) : SPosEx y ↔ ∃ c, PCrd c ∧ y = toM2 (el1 .x c) := by
  rw [sPosEx2]
  constructor
  · rintro ⟨hv, ht⟩
    have := eq_el1 hv (by rw [ht]; rfl)
    rw [ht] at this
    have hc : PCrd ((y : O2 A).2 0) := by
      have := hv.2; rw [show (y : O2 A).1 = .x from ht] at this; exact this
    exact ⟨_, hc, this⟩
  · rintro ⟨c, hc, rfl⟩; exact ⟨valid_el1 rfl c hc, rfl⟩

theorem sNegEx_iff (y : M2) : SNegEx y ↔ y = toM2 (cst .b) := by
  rw [sNegEx2]
  constructor
  · rintro ⟨hv, ht⟩
    have := eq_cst hv (by rw [ht]; rfl)
    rw [ht] at this; exact this
  · intro h; rw [h]; exact ⟨valid_cst rfl trivial, rfl⟩

theorem sFactOf_iff (f e : O2 A) : SFactOf (toM2 f) (toM2 e) ↔
    Valid2 f ∧ Valid2 e ∧ f.1.exOf = some e.1 ∧ (e.1 = .x → e.2 0 = f.2 0) := sFactOf2 _ _

theorem tupSet2 (e : M2) : tupSet e = ∅ := by
  ext p
  simp only [tupSet, mem_tS, tT, Finset.notMem_empty, iff_false, not_exists]
  exact fun x => sTup2 e p x

/-- The index of the query among the factors. -/
noncomputable def iQ : Ix M2 := ⟨toM2 (cst .q), Or.inl ((sQry_iff _).mpr rfl)⟩
/-- The index of a coordinate among the factors. -/
noncomputable def iX (c : A) (hc : PCrd c) : Ix M2 :=
  ⟨toM2 (el1 .x c), Or.inr ((sPosEx_iff _).mpr ⟨c, hc, rfl⟩)⟩

theorem ix_cases (i : Ix M2) : i = iQ ∨ ∃ c hc, i = iX c hc := by
  rcases i with ⟨y, hy | hy⟩
  · left; exact Subtype.ext ((sQry_iff y).mp hy)
  · obtain ⟨c, hc, rfl⟩ := (sPosEx_iff y).mp hy
    right; exact ⟨c, hc, rfl⟩

/-- The cell of a vector of names: the coordinates whose name is that of `1`. -/
noncomputable def cellOf (v : Ix M2 → ℕ) : A → Bool := fun c =>
  if hc : PCrd c then decide (v (iX c hc) = nm (toM2 (A := A) (cst .v1))) else false

/-- The vector of names of a cell. -/
noncomputable def vecOf (s : A → Bool) : Ix M2 → ℕ := fun i =>
  if ((i.1 : M2) : O2 A).1 = .q then nm (toM2 (A := A) (cst .v0))
  else nm (toM2 (A := A) (cst (if s (((i.1 : M2) : O2 A).2 0) then .v1 else .v0)))

theorem vecOf_iQ (s : A → Bool) : vecOf s iQ = nm (toM2 (A := A) (cst .v0)) := by
  simp [vecOf, iQ, cst, toM2]

theorem vecOf_iX (s : A → Bool) (c : A) (hc : PCrd c) :
    vecOf s (iX c hc) = nm (toM2 (A := A) (cst (if s c then .v1 else .v0))) := by
  unfold vecOf
  rw [if_neg (by simp [iX, el1, toM2])]
  rfl

theorem cellOf_vecOf (s : A → Bool) (c : A) (hc : PCrd c) : cellOf (vecOf s) c = s c := by
  simp only [cellOf, dite_eq_left hc, vecOf_iX]
  cases s c
  · simpa using nm_v0_ne_v1
  · simp

theorem iX_ne_iQ (c : A) (hc : PCrd c) : iX c hc ≠ iQ := by
  intro h
  have := congrArg (fun i : Ix M2 => ((i.1 : M2) : O2 A).1) h
  simp [iX, iQ, el1, cst, toM2] at this

theorem iX_inj {c c' : A} {hc : PCrd c} {hc' : PCrd c'} (h : iX c hc = iX c' hc') : c = c' := by
  have := congrArg (fun i : Ix M2 => ((i.1 : M2) : O2 A).2 0) h
  simpa [iX, el1, toM2] using this

/-- A choice over the factors, given per kind of factor. -/
noncomputable def mkF (fq : O2 A) (fx : A → O2 A) : Ix M2 → M2 := fun i =>
  if i = iQ then toM2 fq else toM2 (fx (((i.1 : M2) : O2 A).2 0))

theorem mkF_iQ (fq : O2 A) (fx : A → O2 A) : mkF fq fx iQ = toM2 fq := by simp [mkF]

theorem mkF_iX (fq : O2 A) (fx : A → O2 A) (c : A) (hc : PCrd c) :
    mkF fq fx (iX c hc) = toM2 (fx c) := by
  simp only [mkF, if_neg (iX_ne_iQ c hc)]; rfl

/-- A choice whose facts are valid, of the symbol `r`, of one arity. -/
theorem validS_mkF {fq : O2 A} {fx : A → O2 A} (r : A) (bn : Bool)
    (hq : Valid2 fq ∧ fq.1.exOf = some .q ∧ symIdx fq = r ∧ fq.1.bin = bn)
    (hx : ∀ c, PCrd c → Valid2 (fx c) ∧ (fx c).1.exOf = some .x ∧ (fx c).2 0 = c ∧
      symIdx (fx c) = r ∧ (fx c).1.bin = bn) :
    ValidS (mkF fq fx) := by
  have hall : ∀ i, Valid2 ((mkF fq fx i : M2) : O2 A) ∧
      (((mkF fq fx i : M2) : O2 A)).1.isFact = true ∧
      symIdx ((mkF fq fx i : M2) : O2 A) = r ∧ (((mkF fq fx i : M2) : O2 A)).1.bin = bn := by
    intro i
    rcases ix_cases i with rfl | ⟨c, hc, rfl⟩
    · rw [mkF_iQ]; exact ⟨hq.1, T2.isFact_of_exOf hq.2.1, hq.2.2.1, hq.2.2.2⟩
    · rw [mkF_iX]
      obtain ⟨h1, h2, -, h4, h5⟩ := hx c hc
      exact ⟨h1, T2.isFact_of_exOf h2, h4, h5⟩
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · rcases ix_cases i with rfl | ⟨c, hc, rfl⟩
    · rw [mkF_iQ]
      exact (sFactOf_iff _ _).mpr ⟨hq.1, valid_cst rfl trivial, hq.2.1, fun h => by cases h⟩
    · rw [mkF_iX]
      obtain ⟨h1, h2, h3, -, -⟩ := hx c hc
      exact (sFactOf_iff _ _).mpr ⟨h1, valid_el1 rfl c hc, h2, fun _ => h3.symm⟩
  · obtain ⟨vi, fi, si, bi⟩ := hall i
    obtain ⟨vj, fj, sj, bj⟩ := hall j
    refine ⟨?_, ?_⟩
    · rw [show mkF fq fx i = toM2 ((mkF fq fx i : M2) : O2 A) from rfl,
        show mkF fq fx j = toM2 ((mkF fq fx j : M2) : O2 A) from rfl,
        symN_fact vi fi, symN_fact vj fj, si, sj]
    · rw [show mkF fq fx i = toM2 ((mkF fq fx i : M2) : O2 A) from rfl,
        show mkF fq fx j = toM2 ((mkF fq fx j : M2) : O2 A) from rfl,
        argSet_eq_iff vi fi vj fj, bi, bj]

/-- The tag of the binary factor fact `r(b, b')`. -/
def xbTag (b b' : Bool) : T2 :=
  match b, b' with
  | false, false => .xb00
  | false, true => .xb01
  | true, false => .xb10
  | true, true => .xb11

theorem xbTag_spec (b b' : Bool) :
    T2.argSpec (xbTag b b') .p0 = some (if b then .v1 else .v0, none) ∧
    T2.argSpec (xbTag b b') .p1 = some (if b' then .v1 else .v0, none) ∧
    (xbTag b b').exOf = some .x ∧ (xbTag b b').bin = true ∧ (xbTag b b').symCoord = 1 := by
  cases b <;> cases b' <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem xbTag_extra (b b' : Bool) (w : Fin 3 → A) :
    ExtraV (xbTag b b') w ↔ PCrd (w 0) ∧ PSym2 (w 1) ∧ PB2 (w 1) (w 0) b b' := by
  cases b <;> cases b' <;> rfl

theorem bfact {g : O2 A} (hg : SFactOf (toM2 g) (toM2 (A := A) (cst .b))) :
    (g.1 = .bf1 ∧ PF1 (g.2 0) (g.2 1)) ∨ (g.1 = .bf2 ∧ PF2 (g.2 0) (g.2 1) (g.2 2)) := by
  obtain ⟨hv, -, hex, -⟩ := (sFactOf_iff _ _).mp hg
  obtain ⟨t, w⟩ := g
  obtain ⟨-, he⟩ := hv
  cases t <;> simp_all [T2.exOf, cst, ExtraV]

theorem symIdx_b {g : O2 A} (h : g.1 = .bf1 ∨ g.1 = .bf2) : symIdx g = g.2 0 := by
  obtain ⟨t, w⟩ := g
  rcases h with h | h <;> simp only at h <;> subst h <;> rfl

/-- **From a homomorphism of the product to a PHP homomorphism.** -/
theorem php_of_phs (h : (Ix M2 → ℕ) → ℕ) (hPH : PHs (toM2 (A := A) (cst .q)) (toM2 (cst .b)) h) :
    PHP A := by
  let hP : (A → Bool) → A := fun s =>
    if hx : ∃ a, nm (toM2 (el1 .ne a)) = h (vecOf s) then hx.choose else bot2 A
  have hP_spec : ∀ s v, nm (toM2 (el1 .ne v)) = h (vecOf s) → hP s = v := by
    intro s v hv
    have hx : ∃ a, nm (toM2 (el1 .ne a)) = h (vecOf s) := ⟨v, hv⟩
    simp only [hP, dif_pos hx]
    exact (nm_ne_inj _ _).mp (hx.choose_spec.trans hv.symm)
  -- the target fact obtained for a valid choice
  have key : ∀ (fq : O2 A) (fx : A → O2 A) (r : A) (bn : Bool)
      (hq : Valid2 fq ∧ fq.1.exOf = some .q ∧ symIdx fq = r ∧ fq.1.bin = bn)
      (hx : ∀ c, PCrd c → Valid2 (fx c) ∧ (fx c).1.exOf = some .x ∧ (fx c).2 0 = c ∧
        symIdx (fx c) = r ∧ (fx c).1.bin = bn),
      ∃ g : O2 A, SFactOf (toM2 g) (toM2 (A := A) (cst .b)) ∧ symIdx g = r ∧ g.1.bin = bn ∧
        ∀ p ∈ argSet (toM2 fq), argN (toM2 g) p = h (colS (mkF fq fx) p) := by
    intro fq fx r bn hq hx
    have hV := validS_mkF r bn hq hx
    obtain ⟨g, hg, hsym, hargs, hval⟩ := hPH.1 _ hV iQ
    rw [mkF_iQ] at hsym hargs hval
    have hgv := ((sFactOf_iff g _).mp hg)
    have hgf := T2.isFact_of_exOf hgv.2.2.1
    refine ⟨g, hg, ?_, ?_, hval⟩
    · rw [show g = toM2 (g : O2 A) from rfl, symN_fact hgv.1 hgf,
        symN_fact hq.1 (T2.isFact_of_exOf hq.2.1), nm_ne_inj] at hsym
      rw [hsym, hq.2.2.1]
    · rw [show g = toM2 (g : O2 A) from rfl, argSet_eq_iff hgv.1 hgf hq.1
        (T2.isFact_of_exOf hq.2.1)] at hargs
      rw [hargs, hq.2.2.2]
  refine ⟨hP, ?_, ?_⟩
  · intro r hr s hs
    let fx : A → O2 A := fun c => el2 (if s c then .xu1 else .xu0) c r
    have hfx : ∀ c, PCrd c → fx c = el2 (if s c then .xu1 else .xu0) c r := fun _ _ => rfl
    have hfxv : ∀ c, PCrd c → Valid2 (fx c) := by
      intro c hc
      have := hs c hc
      rcases Bool.eq_false_or_eq_true (s c) with hsc | hsc <;> rw [hsc] at this <;>
        rw [hfx c hc, hsc] <;> exact valid_el2 rfl c r ⟨hc, hr, this⟩
    have hfxt : ∀ c, PCrd c → (fx c).1 = .xu0 ∨ (fx c).1 = .xu1 := by
      intro c hc
      rcases Bool.eq_false_or_eq_true (s c) with hsc | hsc <;> simp [fx, hsc, el2]
    obtain ⟨g, hg, hsym, hbin, hval⟩ := key (el1 .qf1 r) fx r false
      ⟨valid_el1 (t := .qf1) rfl r hr, rfl, rfl, rfl⟩ (fun c hc => by
        refine ⟨hfxv c hc, ?_, rfl, ?_, ?_⟩ <;> rcases hfxt c hc with h | h <;>
          simp only [h, symIdx, T2.symCoord, T2.exOf, T2.bin] <;> rfl)
    rcases bfact hg with ⟨hb1, hF⟩ | ⟨hb2, -⟩
    · rw [symIdx_b (Or.inl hb1)] at hsym
      rw [hsym] at hF
      have hP0 : toM2 (cst .p0) ∈ argSet (toM2 (A := A) (el1 .qf1 r)) := by
        rw [argSet_fact (valid_el1 (t := .qf1) rfl r hr) rfl]; exact Finset.mem_singleton_self _
      have h1 := hval _ hP0
      have hs1 : T2.argSpec g.1 .p0 = some (.ne, some 1) := by rw [hb1]; rfl
      rw [argN2 ((sFactOf_iff g _).mp hg).1 hs1] at h1
      have hcol : colS (mkF (el1 .qf1 r) fx) (toM2 (cst .p0)) = vecOf s := by
        funext i
        rcases ix_cases i with rfl | ⟨c, hc, rfl⟩
        · simp only [colS, mkF_iQ, vecOf_iQ]
          have := argN2 (valid_el1 (t := .qf1) rfl r hr) (tp := .p0) (t := .v0) (oj := none) rfl
          rw [show valOf .v0 none (el1 .qf1 r) = cst (A := A) .v0 from rfl] at this
          exact this
        · simp only [colS, mkF_iX, vecOf_iX]
          rcases Bool.eq_false_or_eq_true (s c) with hsc | hsc
          · have e : fx c = el2 .xu1 c r := by simp [fx, hsc]
            have := argN2 (e ▸ hfxv c hc) (tp := .p0) (t := .v1) (oj := none) rfl
            rw [show valOf .v1 none (el2 .xu1 c r) = cst (A := A) .v1 from rfl] at this
            rw [e, hsc, if_pos rfl]
            exact this
          · have e : fx c = el2 .xu0 c r := by simp [fx, hsc]
            have := argN2 (e ▸ hfxv c hc) (tp := .p0) (t := .v0) (oj := none) rfl
            rw [show valOf .v0 none (el2 .xu0 c r) = cst (A := A) .v0 from rfl] at this
            rw [e, hsc]
            exact this
      rw [hcol] at h1
      rw [hP_spec s _ h1]
      exact hF
    · rw [hb2] at hbin; cases hbin
  · intro r hr s s' hs
    let fx : A → O2 A := fun c => el2 (xbTag (s c) (s' c)) c r
    have hfxv : ∀ c, PCrd c → Valid2 (fx c) :=
      fun c hc => valid_el2 (by cases s c <;> cases s' c <;> rfl) c r
        ((xbTag_extra _ _ _).mpr ⟨hc, hr, hs c hc⟩)
    obtain ⟨g, hg, hsym, hbin, hval⟩ := key (el1 .qf2 r) fx r true
      ⟨valid_el1 (t := .qf2) rfl r hr, rfl, rfl, rfl⟩ (fun c hc => by
        obtain ⟨-, -, h3, h4, h5⟩ := xbTag_spec (s c) (s' c)
        exact ⟨hfxv c hc, h3, rfl, by simp only [symIdx, fx, el2, h5]; rfl, h4⟩)
    rcases bfact hg with ⟨hb1, -⟩ | ⟨hb2, hF⟩
    · rw [hb1] at hbin; cases hbin
    · rw [symIdx_b (Or.inr hb2)] at hsym
      rw [hsym] at hF
      have hqs : argSet (toM2 (A := A) (el1 .qf2 r)) = {toM2 (cst .p0), toM2 (cst .p1)} := by
        rw [argSet_fact (valid_el1 (t := .qf2) rfl r hr) rfl]; rfl
      have h1 := hval _ (by rw [hqs]; exact Finset.mem_insert_self _ _)
      have h2 := hval _ (by rw [hqs]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hs1 : T2.argSpec g.1 .p0 = some (.ne, some 1) := by rw [hb2]; rfl
      have hs2 : T2.argSpec g.1 .p1 = some (.ne, some 2) := by rw [hb2]; rfl
      have hgv := ((sFactOf_iff g _).mp hg).1
      rw [argN2 hgv hs1] at h1
      rw [argN2 hgv hs2] at h2
      have hcol : ∀ (s₀ : A → Bool) (tp : T2), (tp = .p0 ∧ s₀ = s) ∨ (tp = .p1 ∧ s₀ = s') →
          colS (mkF (el1 .qf2 r) fx) (toM2 (cst tp)) = vecOf s₀ := by
        intro s₀ tp htp
        funext i
        rcases ix_cases i with rfl | ⟨c, hc, rfl⟩
        · simp only [colS, mkF_iQ, vecOf_iQ]
          have hsp : T2.argSpec .qf2 tp = some (.v0, none) := by
            rcases htp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
          have := argN2 (valid_el1 (t := .qf2) rfl r hr) hsp
          rw [show valOf .v0 none (el1 .qf2 r) = cst (A := A) .v0 from rfl] at this
          exact this
        · simp only [colS, mkF_iX, vecOf_iX]
          obtain ⟨hp0, hp1, -⟩ := xbTag_spec (s c) (s' c)
          have hsp : T2.argSpec (xbTag (s c) (s' c)) tp =
              some (if s₀ c then .v1 else .v0, none) := by
            rcases htp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hp0
            · exact hp1
          have := argN2 (hfxv c hc) hsp
          rw [show valOf (if s₀ c then .v1 else .v0) none (fx c) =
            cst (A := A) (if s₀ c then .v1 else .v0) from rfl] at this
          exact this
      rw [hcol s .p0 (Or.inl ⟨rfl, rfl⟩)] at h1
      rw [hcol s' .p1 (Or.inr ⟨rfl, rfl⟩)] at h2
      rw [hP_spec s _ h1, hP_spec s' _ h2]
      exact hF

theorem xfact {f : O2 A} {c : A} (hf : SFactOf (toM2 f) (toM2 (el1 .x c))) :
    Valid2 f ∧ f.2 0 = c ∧ symIdx f = f.2 1 ∧
      ((∃ b, f.1 = (if b then .xu1 else .xu0) ∧ PSym1 (f.2 1) ∧ PU (f.2 1) c b) ∨
       (∃ b b', f.1 = xbTag b b' ∧ PSym2 (f.2 1) ∧ PB2 (f.2 1) c b b')) := by
  obtain ⟨hv, -, hex, hc⟩ := (sFactOf_iff _ _).mp hf
  have hc' : f.2 0 = c := (hc rfl).symm
  refine ⟨hv, hc', ?_⟩
  obtain ⟨t, w⟩ := f
  obtain ⟨-, he⟩ := hv
  simp only at hc' hex ⊢
  subst hc'
  cases t <;> simp only [T2.exOf, el1, reduceCtorEq, Option.some.injEq] at hex <;>
    simp only [ExtraV] at he
  · exact ⟨rfl, Or.inl ⟨false, rfl, he.2.1, he.2.2⟩⟩
  · exact ⟨rfl, Or.inl ⟨true, rfl, he.2.1, he.2.2⟩⟩
  · exact ⟨rfl, Or.inr ⟨false, false, rfl, he.2.1, he.2.2⟩⟩
  · exact ⟨rfl, Or.inr ⟨false, true, rfl, he.2.1, he.2.2⟩⟩
  · exact ⟨rfl, Or.inr ⟨true, false, rfl, he.2.1, he.2.2⟩⟩
  · exact ⟨rfl, Or.inr ⟨true, true, rfl, he.2.1, he.2.2⟩⟩

theorem qfact {f : O2 A} (hf : SFactOf (toM2 f) (toM2 (A := A) (cst .q))) :
    Valid2 f ∧ symIdx f = f.2 0 ∧ ((f.1 = .qf1 ∧ PSym1 (f.2 0)) ∨ (f.1 = .qf2 ∧ PSym2 (f.2 0))) := by
  obtain ⟨hv, -, hex, -⟩ := (sFactOf_iff _ _).mp hf
  refine ⟨hv, ?_⟩
  obtain ⟨t, w⟩ := f
  obtain ⟨-, he⟩ := hv
  cases t <;> simp only [T2.exOf, cst, reduceCtorEq, Option.some.injEq] at hex <;>
    simp only [ExtraV] at he
  · exact ⟨rfl, Or.inl ⟨rfl, he⟩⟩
  · exact ⟨rfl, Or.inr ⟨rfl, he⟩⟩

/-- **From a PHP homomorphism to a homomorphism of the product.** -/
theorem phs_of_php (hp : PHP A) :
    ∃ h, PHs (toM2 (A := A) (cst .q)) (toM2 (cst .b)) h := by
  obtain ⟨hP, hP1, hP2⟩ := hp
  refine ⟨fun v => nm (toM2 (el1 .ne (hP (cellOf v)))), ?_, ?_, ?_⟩
  · intro F hV i
    -- the facts of the choice
    have hfq := qfact (hV.1 iQ)
    set r := symIdx ((F iQ : M2) : O2 A) with hr
    have hall : ∀ j, Valid2 ((F j : M2) : O2 A) ∧ ((F j : M2) : O2 A).1.isFact = true ∧
        symIdx ((F j : M2) : O2 A) = r ∧
        ((F j : M2) : O2 A).1.bin = ((F iQ : M2) : O2 A).1.bin := by
      intro j
      have hvj := (sFactOf_iff _ _).mp (hV.1 j)
      have hfj := T2.isFact_of_exOf hvj.2.2.1
      have hfq' := T2.isFact_of_exOf ((sFactOf_iff _ _).mp (hV.1 iQ)).2.2.1
      have hs := (hV.2 j iQ).1
      have ha := (hV.2 j iQ).2
      rw [show F j = toM2 ((F j : M2) : O2 A) from rfl,
        show F iQ = toM2 ((F iQ : M2) : O2 A) from rfl] at hs ha
      rw [symN_fact hvj.1 hfj, symN_fact hfq.1 hfq', nm_ne_inj] at hs
      rw [argSet_eq_iff hvj.1 hfj hfq.1 hfq'] at ha
      exact ⟨hvj.1, hfj, hs, ha⟩
    -- the value of a column at a coordinate, from the kind of the fact chosen there
    have hcolX : ∀ (c : A) (hc : PCrd c) (tp t : T2),
        T2.argSpec ((F (iX c hc) : M2) : O2 A).1 tp = some (t, none) →
        colS F (toM2 (cst tp)) (iX c hc) = nm (toM2 (A := A) (cst t)) := by
      intro c hc tp t hs
      have := argN2 (hall (iX c hc)).1 hs
      rw [show valOf t none ((F (iX c hc) : M2) : O2 A) = cst (A := A) t from rfl] at this
      exact this
    have hcell : ∀ (c : A) (hc : PCrd c) (tp : T2) (b : Bool),
        T2.argSpec ((F (iX c hc) : M2) : O2 A).1 tp = some (if b then .v1 else .v0, none) →
        cellOf (colS F (toM2 (cst tp))) c = b := by
      intro c hc tp b hs
      simp only [cellOf, dite_eq_left hc, hcolX c hc tp _ hs]
      cases b
      · simpa using nm_v0_ne_v1
      · simp
    rcases hfq.2.2 with ⟨hq1, hrs⟩ | ⟨hq2, hrs⟩
    · -- unary symbol
      rw [← hfq.2.1] at hrs
      have hbin0 : ((F iQ : M2) : O2 A).1.bin = false := by rw [hq1]; rfl
      have hkind : ∀ c (hc : PCrd c), ∃ b, ((F (iX c hc) : M2) : O2 A).1 = (if b then .xu1 else .xu0) ∧
          PU r c b := by
        intro c hc
        obtain ⟨-, -, hsi, hk⟩ := xfact (hV.1 (iX c hc))
        have hsr := (hall (iX c hc)).2.2.1
        rw [hsi] at hsr
        rcases hk with ⟨b, hb, -, hpu⟩ | ⟨b, b', hb, -, -⟩
        · exact ⟨b, hb, hsr ▸ hpu⟩
        · have := (hall (iX c hc)).2.2.2
          rw [hb, hbin0, (xbTag_spec b b').2.2.2.1] at this
          cases this
      let s : A → Bool := cellOf (colS F (toM2 (cst .p0)))
      have hs : ∀ c, PCrd c → PU r c (s c) := by
        intro c hc
        obtain ⟨b, hb, hpu⟩ := hkind c hc
        have : s c = b := hcell c hc .p0 b (by rw [hb]; cases b <;> rfl)
        rw [this]; exact hpu
      have hF := hP1 r hrs s hs
      have hgv : Valid2 (el2 (A := A) .bf1 r (hP s)) := valid_el2 (t := .bf1) rfl r _ hF
      refine ⟨toM2 (el2 .bf1 r (hP s)), (sFactOf_iff _ _).mpr ⟨hgv,
        valid_cst rfl trivial, rfl, fun h => by cases h⟩, ?_, ?_, ?_⟩
      · rw [show F i = toM2 ((F i : M2) : O2 A) from rfl, symN_fact hgv rfl,
          symN_fact (hall i).1 (hall i).2.1, (hall i).2.2.1]
        rfl
      · rw [show F i = toM2 ((F i : M2) : O2 A) from rfl,
          argSet_eq_iff hgv rfl (hall i).1 (hall i).2.1, (hall i).2.2.2, hbin0]
        rfl
      · intro p hp
        rw [show F i = toM2 ((F i : M2) : O2 A) from rfl, argSet_fact (hall i).1 (hall i).2.1,
          (hall i).2.2.2, hbin0, if_neg (by simp)] at hp
        rw [Finset.mem_singleton.mp hp]
        have e := argN2 hgv (rfl : T2.argSpec .bf1 .p0 = some (.ne, some 1))
        rw [show valOf .ne (some 1) (el2 .bf1 r (hP s)) = el1 (A := A) .ne (hP s) from rfl] at e
        exact e
    · -- binary symbol
      rw [← hfq.2.1] at hrs
      have hbin0 : ((F iQ : M2) : O2 A).1.bin = true := by rw [hq2]; rfl
      have hkind : ∀ c (hc : PCrd c), ∃ b b', ((F (iX c hc) : M2) : O2 A).1 = xbTag b b' ∧
          PB2 r c b b' := by
        intro c hc
        obtain ⟨-, -, hsi, hk⟩ := xfact (hV.1 (iX c hc))
        have hsr := (hall (iX c hc)).2.2.1
        rw [hsi] at hsr
        rcases hk with ⟨b, hb, -, -⟩ | ⟨b, b', hb, -, hpb⟩
        · have := (hall (iX c hc)).2.2.2
          rw [hb, hbin0] at this
          cases b <;> cases this
        · exact ⟨b, b', hb, hsr ▸ hpb⟩
      let s : A → Bool := cellOf (colS F (toM2 (cst .p0)))
      let s' : A → Bool := cellOf (colS F (toM2 (cst .p1)))
      have hs : ∀ c, PCrd c → PB2 r c (s c) (s' c) := by
        intro c hc
        obtain ⟨b, b', hb, hpb⟩ := hkind c hc
        have e1 : s c = b := hcell c hc .p0 b (by rw [hb]; exact (xbTag_spec b b').1)
        have e2 : s' c = b' := hcell c hc .p1 b' (by rw [hb]; exact (xbTag_spec b b').2.1)
        rw [e1, e2]; exact hpb
      have hF := hP2 r hrs s s' hs
      let g : O2 A := (.bf2, ![r, hP s, hP s'])
      have hgv : Valid2 g := ⟨fun j hj => absurd hj (by simp [g, T2.sig]), hF⟩
      refine ⟨toM2 g, (sFactOf_iff _ _).mpr ⟨hgv, valid_cst rfl trivial, rfl, fun h => by cases h⟩,
        ?_, ?_, ?_⟩
      · rw [show F i = toM2 ((F i : M2) : O2 A) from rfl, symN_fact hgv rfl,
          symN_fact (hall i).1 (hall i).2.1, (hall i).2.2.1]
        rfl
      · rw [show F i = toM2 ((F i : M2) : O2 A) from rfl,
          argSet_eq_iff hgv rfl (hall i).1 (hall i).2.1, (hall i).2.2.2, hbin0]
        rfl
      · intro p hp
        rw [show F i = toM2 ((F i : M2) : O2 A) from rfl, argSet_fact (hall i).1 (hall i).2.1,
          (hall i).2.2.2, hbin0, if_pos rfl] at hp
        rcases Finset.mem_insert.mp hp with hp | hp
        · rw [hp]
          have e := argN2 hgv (rfl : T2.argSpec .bf2 .p0 = some (.ne, some 1))
          rw [show valOf .ne (some 1) g = el1 (A := A) .ne (hP s) from rfl] at e
          exact e
        · rw [Finset.mem_singleton.mp hp]
          have e := argN2 hgv (rfl : T2.argSpec .bf2 .p1 = some (.ne, some 2))
          rw [show valOf .ne (some 2) g = el1 (A := A) .ne (hP s') from rfl] at e
          exact e
  · rw [tupSet2, tupSet2]
  · intro p hp; rw [tupSet2] at hp; exact absurd hp (Finset.notMem_empty p)

end Gen
