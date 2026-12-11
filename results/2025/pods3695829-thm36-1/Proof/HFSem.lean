import Proof.HF

/-!
# The meaning of the hyperflow sentence

`Proof.hf_iff`: on finite nonempty structures, `Proof.HF` holds exactly when there are
multiplicities, below `2 ^ #positions`, satisfying conservation, the bag equations and
reachability (`Proof.HFSem`).
-/

set_option linter.unusedSectionVars false

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

theorem forall_fin1 {A : Type} {P : (Fin 1 → A) → Prop} : (∀ w, P w) ↔ ∀ a, P ![a] :=
  ⟨fun h a => h _, fun h w => by
    have := h (w 0); convert this using 2; ext i; fin_cases i; rfl⟩
theorem forall_fin2 {A : Type} {P : (Fin 2 → A) → Prop} : (∀ w, P w) ↔ ∀ a b, P ![a, b] :=
  ⟨fun h a b => h _, fun h w => by
    have := h (w 0) (w 1); convert this using 2; ext i; fin_cases i <;> rfl⟩
theorem forall_fin3 {A : Type} {P : (Fin 3 → A) → Prop} : (∀ w, P w) ↔ ∀ a b c, P ![a, b, c] :=
  ⟨fun h a b c => h _, fun h w => by
    have := h (w 0) (w 1) (w 2); convert this using 2; ext i; fin_cases i <;> rfl⟩
theorem forall_fin4 {A : Type} {P : (Fin 4 → A) → Prop} :
    (∀ w, P w) ↔ ∀ a b c d, P ![a, b, c, d] :=
  ⟨fun h a b c d => h _, fun h w => by
    have := h (w 0) (w 1) (w 2) (w 3); convert this using 2; ext i; fin_cases i <;> rfl⟩
theorem forall_fin5 {A : Type} {P : (Fin 5 → A) → Prop} :
    (∀ w, P w) ↔ ∀ a b c d e, P ![a, b, c, d, e] :=
  ⟨fun h a b c d e => h _, fun h w => by
    have := h (w 0) (w 1) (w 2) (w 3) (w 4); convert this using 2; ext i; fin_cases i <;> rfl⟩
theorem exists_fin1 {A : Type} {P : (Fin 1 → A) → Prop} : (∃ w, P w) ↔ ∃ a, P ![a] :=
  ⟨fun ⟨w, h⟩ => ⟨w 0, by convert h using 2; ext i; fin_cases i; rfl⟩, fun ⟨a, h⟩ => ⟨_, h⟩⟩
theorem exists_fin2 {A : Type} {P : (Fin 2 → A) → Prop} : (∃ w, P w) ↔ ∃ a b, P ![a, b] :=
  ⟨fun ⟨w, h⟩ => ⟨w 0, w 1, by convert h using 2; ext i; fin_cases i <;> rfl⟩,
    fun ⟨a, b, h⟩ => ⟨_, h⟩⟩

section Sem

variable {A : Type} [Language.hflow.Structure A]

/-- The number of positions. -/
noncomputable def hfW (A : Type) [Language.hflow.Structure A] : ℕ :=
  ({p : A | HFPosn p} : Set A).ncard

/-- The number carried by a fact. -/
noncomputable def hfVal (f : A) : ℕ := binNum HFOrd HFPosn (HFBit f)

/-- The meaning of the hyperflow sentence. -/
def HFSem (A : Type) [Language.hflow.Structure A] : Prop :=
  IsLinOrd (HFOrd (A := A)) ∧ (∃ p : A, HFOne p) ∧
  ∃ (n : A → ℕ) (prec : A → A → Prop),
    (∀ x, n x < 2 ^ hfW A) ∧ (∀ p, HFOne p → n p = 1) ∧ (∀ p e, HFPe p e → n p = n e) ∧
    (∀ v, (∑ᶠ e ∈ {e | HFSrc e v}, n e) = ∑ᶠ p ∈ {p | HFPt p v}, n p) ∧
    (∀ v, (∑ᶠ p ∈ {p | HFPt p v}, n p) < 2 ^ hfW A) ∧
    (∀ f, (∑ᶠ p ∈ {p | HFLf p f}, n p) = hfVal f) ∧
    (∀ x y z, prec x y → prec y z → prec x z) ∧ (∀ x, ¬ prec x x) ∧
    (∀ v e, HFSrc e v → n e ≠ 0 → ∃ p, HFPt p v ∧ n p ≠ 0 ∧
      (HFOne p ∨ ∃ e' u, HFPe p e' ∧ HFSrc e' u ∧ prec u v))

end Sem

/-! ### Two facts on binary numbers -/

section Bin

variable {A : Type} [Finite A] {Le : A → A → Prop} {Posn : A → Prop}

theorem binNum_ne_zero_iff (hlin : IsLinOrd Le) (b : A → Prop) :
    binNum Le Posn b ≠ 0 ↔ ∃ p, Posn p ∧ b p := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    apply h
    rw [binNum_congr_on (b' := fun _ => False) fun p hp => ⟨fun h => hcon p hp h, False.elim⟩]
    exact binNum_bot _ _
  · rintro ⟨p, hp, hb⟩ h0
    have := binNum_inj_on hlin _ Posn rfl b (fun _ => False) (by rw [h0, binNum_bot]) p hp
    exact this.mp hb

theorem binNum_minPos (hlin : IsLinOrd Le) (hne : ∃ p, Posn p) :
    binNum Le Posn (MinPos Le Posn) = 1 := by
  obtain ⟨p₀, hp₀, hmin⟩ := exists_minPos' hlin hne
  rw [binNum_peel_min hlin hp₀ hmin, if_pos ⟨hp₀, hmin⟩]
  have : binNum Le (fun q => Posn q ∧ q ≠ p₀) (MinPos Le Posn) = 0 := by
    rw [binNum_congr_on (b' := fun _ => False) fun q hq =>
      ⟨fun h => hq.2 (hlin.2.2.1 q p₀ (h.2 p₀ hp₀) (hmin q hq.1)), False.elim⟩]
    exact binNum_bot _ _
  rw [this]

end Bin

/-! ### Realization of the kernel -/

section Realize

variable {A : Type} [Language.hflow.Structure A] (ρ : hfBlock.Assignment A)

/-- The selecting relation of a walk. -/
def selR : WalkKind → A → A → Prop
  | .out, v, x => HFSrc x v
  | .inn, v, x => HFPt x v
  | .fact, v, x => HFLf x v

/-- The running totals of a walk. -/
def psR (k : WalkKind) (v x b : A) : Prop :=
  match k with
  | .out => ρ .sa ![v, x, b]
  | .inn => ρ .sb ![v, x, b]
  | .fact => ρ .sc ![v, x, b]

/-- The carries of a walk. -/
def cyR (k : WalkKind) (v x b : A) : Prop :=
  match k with
  | .out => ρ .ca ![v, x, b]
  | .inn => ρ .cb ![v, x, b]
  | .fact => ρ .cc ![v, x, b]

/-- The walk of kind `k` for the row `v`. -/
def WalkOK (k : WalkKind) (v : A) : Prop :=
  DescriptiveComplexity.IsChain HFOrd (fun _ => True) HFOrd HFPosn (selR k v) (fun x b => ρ .n ![x, b])
    (psR ρ k v) (cyR ρ k v)

theorem realize_walkClauses (k : WalkKind) :
    (@Sentence.Realize hfSOLang A (@sumStructure _ _ A _ (hfBlock.structure ρ))
      (walkClauses k)) ↔ ∀ v, WalkOK ρ k v := by
  let := hfBlock.structure ρ
  have hsubN : ∀ w : Fin 2 → A, RelMap (L := hfSOLang) (M := A) hsNSym w ↔ ρ .n w :=
    fun _ => Iff.rfl
  have hsubP : ∀ w : Fin 3 → A, RelMap (L := hfSOLang) (M := A) (psSym k) w ↔
      psR ρ k (w 0) (w 1) (w 2) := by
    intro w
    have : w = ![w 0, w 1, w 2] := by ext i; fin_cases i <;> rfl
    cases k <;> (rw [this]; exact Iff.rfl)
  have hsubC : ∀ w : Fin 3 → A, RelMap (L := hfSOLang) (M := A) (cySym k) w ↔
      cyR ρ k (w 0) (w 1) (w 2) := by
    intro w
    have : w = ![w 0, w 1, w 2] := by ext i; fin_cases i <;> rfl
    cases k <;> (rw [this]; exact Iff.rfl)
  have hsubS : ∀ (v x : A) (α : Type) (val : α → A) (a b : α),
      val a = v → val b = x →
      ((hSelF k a b).Realize val ↔ selR k v x) := by
    intro v x α val a b ha hb
    cases k <;> simp [hSelF, selR, hSrcF, hPtF, hLfF, Formula.realize_rel₂, ha, hb] <;> rfl
  simp only [walkClauses, hAddF, h3F, hXor3F, hMaj3F, hMinItemF, hSuccItemF, hMinPosnF,
    hMaxPosnF, hSuccPosnF, hOrdF, hPosnF, hNF, hEqF, Sentence.Realize, Formula.realize_inf,
    Formula.realize_sup, Formula.realize_imp, Formula.realize_iff, Formula.realize_not,
    Formula.realize_iAlls, Formula.realize_rel₁, Formula.realize_rel₂, realize_rel₃,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    Language.relMap_sumInl, hsubN, hsubP, hsubC, forall_fin1, forall_fin3, forall_fin4,
    forall_fin5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  simp only [hsubS _ _ _ _ _ _ rfl rfl]
  unfold WalkOK DescriptiveComplexity.IsChain ChainAdd MinPos MaxPos SuccPos
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩ v
    refine ⟨fun i b hi hb => h1 v i b ⟨fun y => hi.2 y trivial, hb⟩,
      fun i j b hij hb => h2 v i j b ⟨⟨hij.2.2.1, hij.2.2.2.1,
        fun y h h' => hij.2.2.2.2 y trivial h h'⟩, hb⟩,
      fun i j b c hij hbc => h3 v i j b c ⟨⟨hij.2.2.1, hij.2.2.2.1,
        fun y h h' => hij.2.2.2.2 y trivial h h'⟩, hbc⟩,
      fun i j b hij hb => h4 v i j b ⟨⟨hij.2.2.1, hij.2.2.2.1,
        fun y h h' => hij.2.2.2.2 y trivial h h'⟩, hb⟩,
      fun i j b hij hb => h5 v i j b ⟨⟨hij.2.2.1, hij.2.2.2.1,
        fun y h h' => hij.2.2.2.2 y trivial h h'⟩, hb⟩⟩
  · intro h
    refine ⟨fun v i b hi => (h v).1 i b ⟨trivial, fun y _ => hi.1 y⟩ hi.2,
      fun v i j b hij => (h v).2.1 i j b ⟨trivial, trivial, hij.1.1, hij.1.2.1,
        fun y _ h1 h2 => hij.1.2.2 y h1 h2⟩ hij.2,
      fun v i j b c hij => (h v).2.2.1 i j b c ⟨trivial, trivial, hij.1.1, hij.1.2.1,
        fun y _ h1 h2 => hij.1.2.2 y h1 h2⟩ hij.2,
      fun v i j b hij => (h v).2.2.2.1 i j b ⟨trivial, trivial, hij.1.1, hij.1.2.1,
        fun y _ h1 h2 => hij.1.2.2 y h1 h2⟩ hij.2,
      fun v i j b hij => (h v).2.2.2.2 i j b ⟨trivial, trivial, hij.1.1, hij.1.2.1,
        fun y _ h1 h2 => hij.1.2.2 y h1 h2⟩ hij.2⟩

/-- What the base clauses say. -/
def BaseOK : Prop :=
  IsLinOrd (HFOrd (A := A)) ∧ (∃ p : A, HFOne p) ∧ (∃ b : A, HFPosn b) ∧
  (∀ p b : A, HFOne p → HFPosn b → (ρ .n ![p, b] ↔ MinPos HFOrd HFPosn b)) ∧
  (∀ p e b : A, HFPe p e → HFPosn b → (ρ .n ![p, b] ↔ ρ .n ![e, b])) ∧
  (∀ v m b : A, (∀ y, HFOrd y m) → HFPosn b → (ρ .sa ![v, m, b] ↔ ρ .sb ![v, m, b])) ∧
  (∀ f m b : A, (∀ y, HFOrd y m) → HFPosn b → (ρ .sc ![f, m, b] ↔ HFBit f b)) ∧
  (∀ x y z : A, ρ .prec ![x, y] → ρ .prec ![y, z] → ρ .prec ![x, z]) ∧
  (∀ x : A, ¬ ρ .prec ![x, x]) ∧
  (∀ v e : A, HFSrc e v → (∃ b, HFPosn b ∧ ρ .n ![e, b]) →
    ∃ p, HFPt p v ∧ (∃ b, HFPosn b ∧ ρ .n ![p, b]) ∧
      (HFOne p ∨ ∃ e' u, HFPe p e' ∧ HFSrc e' u ∧ ρ .prec ![u, v]))

theorem realize_baseClauses :
    (@Sentence.Realize hfSOLang A (@sumStructure _ _ A _ (hfBlock.structure ρ))
      baseClauses) ↔ BaseOK ρ := by
  let := hfBlock.structure ρ
  have hsubN : ∀ w : Fin 2 → A, RelMap (L := hfSOLang) (M := A) hsNSym w ↔ ρ .n w :=
    fun _ => Iff.rfl
  have hsubPr : ∀ w : Fin 2 → A, RelMap (L := hfSOLang) (M := A) hsPrecSym w ↔ ρ .prec w :=
    fun _ => Iff.rfl
  have hsubA : ∀ w : Fin 3 → A, RelMap (L := hfSOLang) (M := A) hsSaSym w ↔ ρ .sa w :=
    fun _ => Iff.rfl
  have hsubB : ∀ w : Fin 3 → A, RelMap (L := hfSOLang) (M := A) hsSbSym w ↔ ρ .sb w :=
    fun _ => Iff.rfl
  have hsubC : ∀ w : Fin 3 → A, RelMap (L := hfSOLang) (M := A) hsScSym w ↔ ρ .sc w :=
    fun _ => Iff.rfl
  simp only [baseClauses, h3F, hMaxItemF, hMinPosnF, hUsedF, hOrdF, hPosnF, hNF, hEqF, hOneF,
    hPeF, hSrcF, hPtF, hBitF, hPrecF, Sentence.Realize, Formula.realize_inf,
    Formula.realize_sup, Formula.realize_imp, Formula.realize_iff, Formula.realize_not,
    Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_rel₁, Formula.realize_rel₂,
    realize_rel₃, Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    Language.relMap_sumInl, hsubN, hsubPr, hsubA, hsubB, hsubC, forall_fin1, forall_fin2,
    forall_fin3, exists_fin1, exists_fin2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  unfold BaseOK IsLinOrd MinPos
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    exact ⟨⟨h1, fun a b c hab hbc => h2 a b c ⟨hab, hbc⟩, fun a b hab hba => h3 a b ⟨hab, hba⟩,
      h4⟩, h5, h6, fun p b hp hb => h7 p b ⟨hp, hb⟩, fun p e b hpe hb => h8 p e b ⟨hpe, hb⟩,
      fun v m b hm hb => h9 v m b ⟨hm, hb⟩, fun f m b hm hb => h10 f m b ⟨hm, hb⟩,
      fun x y z hxy hyz => h11 x y z ⟨hxy, hyz⟩, h12, fun v e he hu => h13 v e ⟨he, hu⟩⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    exact ⟨h1, fun a b c h => h2 a b c h.1 h.2, fun a b h => h3 a b h.1 h.2, h4, h5, h6,
      fun p b h => h7 p b h.1 h.2, fun p e b h => h8 p e b h.1 h.2,
      fun v m b h => h9 v m b h.1 h.2, fun f m b h => h10 f m b h.1 h.2,
      fun x y z h => h11 x y z h.1 h.2, h12, fun v e h => h13 v e h.1 h.2⟩

theorem realize_hfKernel :
    (@Sentence.Realize hfSOLang A (@sumStructure _ _ A _ (hfBlock.structure ρ)) hfKernel) ↔
      BaseOK ρ ∧ ∀ k v, WalkOK ρ k v := by
  let := hfBlock.structure ρ
  have h : (@Sentence.Realize hfSOLang A (@sumStructure _ _ A _ (hfBlock.structure ρ))
      hfKernel) ↔ (@Sentence.Realize hfSOLang A (@sumStructure _ _ A _ (hfBlock.structure ρ))
      baseClauses) ∧ ((@Sentence.Realize hfSOLang A (@sumStructure _ _ A _ (hfBlock.structure ρ))
      (walkClauses .out)) ∧ ((@Sentence.Realize hfSOLang A
        (@sumStructure _ _ A _ (hfBlock.structure ρ)) (walkClauses .inn)) ∧
        (@Sentence.Realize hfSOLang A (@sumStructure _ _ A _ (hfBlock.structure ρ))
          (walkClauses .fact)))) := by
    simp only [hfKernel, Sentence.Realize, Formula.realize_inf]
  rw [h, realize_baseClauses, realize_walkClauses, realize_walkClauses, realize_walkClauses]
  constructor
  · rintro ⟨hb, ho, hi, hf⟩
    exact ⟨hb, fun k => by cases k <;> assumption⟩
  · rintro ⟨hb, hw⟩
    exact ⟨hb, hw .out, hw .inn, hw .fact⟩

end Realize

/-! ### The meaning -/

section Meaning

variable {A : Type} [Language.hflow.Structure A] [Finite A] [Nonempty A]

theorem walk_total {ρ : hfBlock.Assignment A} (hlin : IsLinOrd (HFOrd (A := A)))
    {k : WalkKind} {v : A} (hw : WalkOK ρ k v) {m : A} (hm : ∀ y, HFOrd y m) :
    binNum HFOrd HFPosn (psR ρ k v m) =
      ∑ᶠ j ∈ {j | selR k v j}, binNum HFOrd HFPosn (fun b => ρ .n ![j, b]) := by
  rw [chain_sound hlin hlin (fun _ _ => trivial) hw m trivial]
  exact partSum_max' (fun _ _ => trivial) ⟨trivial, fun q _ => hm q⟩

/-- **The meaning of the hyperflow sentence.** -/
theorem hf_iff : HF A ↔ HFSem A := by
  classical
  constructor
  · rintro ⟨ρ, hρ⟩
    obtain ⟨⟨hlin, hone, hpos, hbone, hbpe, hfinAB, hfinC, hptrans, hpirr, hpar⟩, hw⟩ :=
      (realize_hfKernel ρ).mp hρ
    obtain ⟨m, -, hm⟩ := exists_maxPos' (Posn := fun _ : A => True) hlin
      ⟨Classical.arbitrary A, trivial⟩
    have hm' : ∀ y, HFOrd y m := fun y => hm y trivial
    let n : A → ℕ := fun x => binNum HFOrd HFPosn (fun b => ρ .n ![x, b])
    have htot : ∀ k v, (∑ᶠ j ∈ {j | selR k v j}, n j) =
        binNum HFOrd HFPosn (psR ρ k v m) := fun k v => (walk_total hlin (hw k v) hm').symm
    refine ⟨hlin, hone, n, fun x y => ρ .prec ![x, y], ?_, ?_, ?_, ?_, ?_, ?_, hptrans, hpirr, ?_⟩
    · exact fun x => binNum_lt_two_pow hlin _ HFPosn rfl _
    · intro p hp
      show binNum HFOrd HFPosn _ = 1
      rw [binNum_congr_on fun b hb => hbone p b hp hb]
      exact binNum_minPos hlin hpos
    · intro p e hpe
      exact binNum_congr_on fun b hb => hbpe p e b hpe hb
    · intro v
      have h1 := htot .out v
      have h2 := htot .inn v
      simp only [selR] at h1 h2
      rw [h1, h2]
      exact binNum_congr_on fun b hb => hfinAB v m b hm' hb
    · intro v
      have h2 := htot .inn v
      simp only [selR] at h2
      rw [h2]
      exact binNum_lt_two_pow hlin _ HFPosn rfl _
    · intro f
      have h3 := htot .fact f
      simp only [selR] at h3
      rw [h3]
      exact binNum_congr_on fun b hb => hfinC f m b hm' hb
    · intro v e hev hne
      obtain ⟨p, hpt, hpu, hp⟩ := hpar v e hev ((binNum_ne_zero_iff hlin _).mp hne)
      exact ⟨p, hpt, (binNum_ne_zero_iff hlin _).mpr hpu, hp⟩
  · rintro ⟨hlin, hone, n, prec, hn, hn1, hnpe, hcons, hfit, hbag, hptrans, hpirr, hpar⟩
    have hB : ∀ x, ∃ B : A → Prop, binNum HFOrd HFPosn B = n x := fun x =>
      exists_binNum' hlin _ HFPosn rfl (n x) (hn x)
    choose B hB using hB
    have hbound : ∀ k (v : A), (∑ᶠ j ∈ {j | selR k v j}, binNum HFOrd HFPosn (B j)) <
        2 ^ ({p : A | HFPosn p} : Set A).ncard := by
      intro k v
      have : (∑ᶠ j ∈ {j | selR k v j}, binNum HFOrd HFPosn (B j)) =
          ∑ᶠ j ∈ {j | selR k v j}, n j := finsum_congr fun j => by rw [hB j]
      rw [this]
      cases k
      · simp only [selR]; rw [hcons v]; exact hfit v
      · exact hfit v
      · simp only [selR]; rw [hbag v]; exact binNum_lt_two_pow hlin _ HFPosn rfl _
    have hch : ∀ k (v : A), ∃ PS CY : A → A → Prop,
        DescriptiveComplexity.IsChain HFOrd (fun _ => True) HFOrd HFPosn (selR k v)
          (fun x b => B x b) PS CY := fun k v =>
      exists_chain hlin hlin (fun _ _ => trivial) (hbound k v)
    choose PS CY hPS using hch
    let ρ : hfBlock.Assignment A := fun idx => match idx with
      | .n => fun w : Fin 2 → A => B (w 0) (w 1)
      | .prec => fun w : Fin 2 → A => prec (w 0) (w 1)
      | .sa => fun w : Fin 3 → A => PS .out (w 0) (w 1) (w 2)
      | .ca => fun w : Fin 3 → A => CY .out (w 0) (w 1) (w 2)
      | .sb => fun w : Fin 3 → A => PS .inn (w 0) (w 1) (w 2)
      | .cb => fun w : Fin 3 → A => CY .inn (w 0) (w 1) (w 2)
      | .sc => fun w : Fin 3 → A => PS .fact (w 0) (w 1) (w 2)
      | .cc => fun w : Fin 3 → A => CY .fact (w 0) (w 1) (w 2)
    have hwalk : ∀ k v, WalkOK ρ k v := by
      intro k v
      cases k <;> exact hPS _ v
    have hnρ : ∀ x, binNum HFOrd HFPosn (fun b => ρ .n ![x, b]) = n x := fun x => hB x
    obtain ⟨p₀, hp₀⟩ := hone
    have hpos : ∃ b : A, HFPosn b := by
      by_contra hcon
      push Not at hcon
      have h0 : hfW A = 0 := by
        unfold hfW
        rw [Set.ncard_eq_zero (Set.toFinite _)]
        ext b; simp [hcon b]
      have := hn p₀
      rw [hn1 p₀ hp₀, h0] at this
      omega
    obtain ⟨m, -, hm⟩ := exists_maxPos' (Posn := fun _ : A => True) hlin
      ⟨Classical.arbitrary A, trivial⟩
    have hm' : ∀ y, HFOrd y m := fun y => hm y trivial
    have htot : ∀ k v, binNum HFOrd HFPosn (psR ρ k v m) = ∑ᶠ j ∈ {j | selR k v j}, n j := by
      intro k v
      rw [walk_total hlin (hwalk k v) hm']
      exact finsum_congr fun j => by rw [hnρ j]
    refine ⟨‹_›, ?_⟩
    refine (realize_hfKernel ρ).mpr ⟨⟨hlin, ⟨p₀, hp₀⟩, hpos, ?_, ?_, ?_, ?_, hptrans, hpirr, ?_⟩,
      hwalk⟩
    · intro p b hp hb
      refine binNum_inj_on hlin _ HFPosn rfl (fun b => ρ .n ![p, b]) (MinPos HFOrd HFPosn)
        ?_ b hb
      rw [hnρ, hn1 p hp, binNum_minPos hlin hpos]
    · intro p e b hpe hb
      exact binNum_inj_on hlin _ HFPosn rfl (fun b => ρ .n ![p, b]) (fun b => ρ .n ![e, b])
        (by rw [hnρ, hnρ, hnpe p e hpe]) b hb
    · intro v m' b hm'' hb
      have hmm : m' = m := hlin.2.2.1 m' m (hm' m') (hm'' m)
      subst hmm
      have h1 := htot .out v
      have h2 := htot .inn v
      simp only [selR] at h1 h2
      exact binNum_inj_on hlin _ HFPosn rfl (psR ρ .out v m') (psR ρ .inn v m')
        (by rw [h1, h2, hcons v]) b hb
    · intro f m' b hm'' hb
      have hmm : m' = m := hlin.2.2.1 m' m (hm' m') (hm'' m)
      subst hmm
      have h3 := htot .fact f
      simp only [selR] at h3
      exact binNum_inj_on hlin _ HFPosn rfl (psR ρ .fact f m') (HFBit f)
        (by rw [h3, hbag f]; rfl) b hb
    · intro v e hev hu
      have hne : n e ≠ 0 := by rw [← hnρ]; exact (binNum_ne_zero_iff hlin _).mpr hu
      obtain ⟨p, hpt, hpn, hp⟩ := hpar v e hev hne
      refine ⟨p, hpt, ?_, hp⟩
      rw [← hnρ] at hpn
      exact (binNum_ne_zero_iff hlin _).mp hpn

end Meaning

end Proof
