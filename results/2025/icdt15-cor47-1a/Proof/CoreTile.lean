import Proof.CoreHom

/-!
# From a tiling to a homomorphism of the product, and the equivalence
-/

set_option linter.unusedSectionVars false

namespace Proof

open DescriptiveComplexity FirstOrder Language Structure

variable {A : Type} [Language.wtile.Structure A] [Nonempty A] (E : Enc A)

open Classical

/-- The order of the instance is linear as soon as that of the tiling is. -/
theorem isLinOrd_of_wtp (h : IsLinOrd ((wideTileData A).Le)) : IsLinOrd (WTLe (A := A)) :=
  ⟨fun a => h.1 (Sum.inr a), fun a b c => h.2.1 (Sum.inr a) (Sum.inr b) (Sum.inr c),
    fun a b h1 h2 => Sum.inr_injective (h.2.2.1 (Sum.inr a) (Sum.inr b) h1 h2),
    fun a b => h.2.2.2 (Sum.inr a) (Sum.inr b)⟩

theorem isLinOrd_wtp [Finite A] (h : IsLinOrd (WTLe (A := A))) :
    IsLinOrd ((wideTileData A).Le) := by
  have hs := isLinOrd_wmSetLe h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (s | x)
    · exact hs.1 s
    · exact h.1 x
  · rintro (s | x) (t | y) (u | z) h1 h2 <;>
      first
        | exact trivial
        | exact False.elim h1
        | exact False.elim h2
        | exact hs.2.1 _ _ _ h1 h2
        | exact h.2.1 _ _ _ h1 h2
  · rintro (s | x) (t | y) h1 h2 <;>
      first
        | exact False.elim h1
        | exact False.elim h2
        | exact congrArg Sum.inl (hs.2.2.1 _ _ h1 h2)
        | exact congrArg Sum.inr (h.2.2.1 _ _ h1 h2)
  · rintro (s | x) (t | y)
    · exact hs.2.2.2 s t
    · exact Or.inl trivial
    · exact Or.inr trivial
    · exact h.2.2.2 x y

section Tile

variable (τ : WPoint A → WPoint A → WPoint A)

/-- The tile a tiling puts on a cell. -/
noncomputable def tileAt (X Y : Dg A → Prop) : A :=
  match τ (Sum.inl (addr X)) (Sum.inl (addr Y)) with
  | Sum.inr t => t
  | Sum.inl _ => Classical.arbitrary A

/-- An accepting cell at or before the cell, in the row-major order. -/
def flag (X Y : Dg A → Prop) : Prop :=
  ∃ X' Y', WTAcc (tileAt τ X' Y') ∧ (WMSetLt LeD Y' Y ∨ (Y' = Y ∧ WMSetLe LeD X' X))

variable {τ} (hτ : (wideTileData A).IsTiling τ)

include hτ

theorem tau_eq (X Y : Dg A → Prop) :
    τ (Sum.inl (addr X)) (Sum.inl (addr Y)) = Sum.inr (tileAt τ X Y) := by
  have := hτ.1 _ _ ((posn_iff _).mpr ⟨X, rfl⟩) ((posn_iff _).mpr ⟨Y, rfl⟩)
  unfold tileAt
  revert this
  rcases τ (Sum.inl (addr X)) (Sum.inl (addr Y)) with s | t
  · intro h; exact absurd h (fun h => h)
  · intro _; rfl

theorem T_cell (X Y : Dg A → Prop) : WTTile (tileAt τ X Y) := by
  have := hτ.1 _ _ ((posn_iff _).mpr ⟨X, rfl⟩) ((posn_iff _).mpr ⟨Y, rfl⟩)
  rw [tau_eq hτ] at this; exact this

variable [Finite A] (hl : IsLinOrd (WTLe (A := A)))

include hl

theorem minPos_emp : MinPos (wideTileData A).Le (wideTileData A).Posn (Sum.inl (addr (emp (A := A)))) :=
  (minPos_iff hl _).mpr fun _ h => h

theorem T_st : WTStart (tileAt τ emp emp) := by
  have := (hτ.2.1 _ _ ((posn_iff _).mpr ⟨emp, rfl⟩) (minPos_emp hτ hl)).1 (minPos_emp hτ hl)
  rw [tau_eq hτ] at this; exact this

theorem T_el (Y : Dg A → Prop) : WTEdgeL (tileAt τ emp Y) := by
  have := hτ.2.2.1 _ _ ((posn_iff _).mpr ⟨Y, rfl⟩) (minPos_emp hτ hl)
  rw [tau_eq hτ] at this; exact this

theorem T_er (Y : Dg A → Prop) : WTEdgeR (tileAt τ ful Y) := by
  have := hτ.2.2.2.1 _ _ ((posn_iff _).mpr ⟨Y, rfl⟩) ((maxPos_iff hl ful).mpr fun _ => trivial)
  rw [tau_eq hτ] at this; exact this

theorem T_h {i : Dg A} {X X' : Dg A → Prop} (Y : Dg A → Prop) (hi : IncrAt i X X') :
    WTHoriz (tileAt τ X Y) (tileAt τ X' Y) := by
  have := hτ.2.2.2.2.1 _ _ _ ((succPos_iff hl X X').mpr ⟨i, hi⟩) ((posn_iff _).mpr ⟨Y, rfl⟩)
  rw [tau_eq hτ, tau_eq hτ] at this; exact this

theorem T_v {i : Dg A} (X : Dg A → Prop) {Y Y' : Dg A → Prop} (hi : IncrAt i Y Y') :
    WTVert (tileAt τ X Y) (tileAt τ X Y') := by
  have := hτ.2.2.2.2.2.1 _ _ _ ((posn_iff _).mpr ⟨X, rfl⟩) ((succPos_iff hl Y Y').mpr ⟨i, hi⟩)
  rw [tau_eq hτ, tau_eq hτ] at this; exact this

/-- The bottom row at a nonempty column. -/
theorem firstTile {X : Dg A → Prop} (hne : ∃ j, X j) :
    (wideTileData A).FirstTile (Sum.inl (addr X)) (Sum.inr (tileAt τ X emp)) := by
  have := (hτ.2.1 _ _ ((posn_iff _).mpr ⟨X, rfl⟩) (minPos_emp hτ hl)).2 (fun hc => by
    obtain ⟨j, hj⟩ := hne
    exact (minPos_iff hl X).mp hc j hj)
  rw [tau_eq hτ] at this; exact this

theorem T_s (d : A) (hv : Valid (Sym.s d)) :
    WTFirst d (tileAt τ (fun j => WTLe j.1 d ∧ WTHasFirst j.1) emp) := by
  obtain ⟨hd, hg⟩ := hv
  set X : Dg A → Prop := fun j => WTLe j.1 d ∧ WTHasFirst j.1
  have hseg : WMFileSeg WTLe WTHasFirst (addr X) d := fun a =>
    ⟨fun ⟨_, h⟩ => h, fun h => ⟨hg a h.2 h.1, h⟩⟩
  have hdd : WTDig d := hg d hd (hl.1 d)
  have hne : ∃ j, X j := ⟨⟨d, hdd⟩, hl.1 d, hd⟩
  rcases firstTile hτ hl hne with ⟨d', hs', hf'⟩ | ⟨hno, -⟩
  · have hd' : WTHasFirst d' := ⟨_, hf'⟩
    have h1 : addr X d' := (hs' d').mpr ⟨hl.1 d', hd'⟩
    have h2 : addr X d := (hseg d).mpr ⟨hl.1 d, hd⟩
    have e : d' = d := hl.2.2.1 _ _ ((hseg d').mp h1).1 ((hs' d).mp h2).1
    subst e
    exact hf'
  · obtain ⟨u, hu⟩ := hd
    exact absurd ⟨d, hseg, hu⟩ (hno (Sum.inr u))

theorem T_nz (z : A) (hv : Valid (Sym.nz z)) (X : Dg A → Prop) (hX : X ⟨z, hv.1⟩) :
    WTBase (tileAt τ X emp) := by
  rcases firstTile hτ hl ⟨_, hX⟩ with ⟨d', hs', -⟩ | ⟨-, hb⟩
  · exact absurd ((hs' z).mp ⟨hv.1, hX⟩).2 hv.2
  · exact hb

theorem T_nyy (y y' : A) (hv : Valid (Sym.nyy y y')) (X : Dg A → Prop) (hX : X ⟨y', hv.2.1⟩)
    (hy : ∀ hy : WTDig y, ¬X ⟨y, hy⟩) : WTBase (tileAt τ X emp) := by
  rcases firstTile hτ hl ⟨_, hX⟩ with ⟨d', hs', -⟩ | ⟨-, hb⟩
  · have h1 := (hs' y').mp ⟨hv.2.1, hX⟩
    have h2 : addr X y := (hs' y).mpr ⟨hl.2.1 _ _ _ hv.2.2.1 h1.1, hv.1⟩
    obtain ⟨hd, hc⟩ := h2
    exact absurd hc (hy hd)
  · exact hb

/-! ### The flags -/

theorem le_iff_lt_or_eq' (a b : Dg A → Prop) :
    WMSetLe LeD a b ↔ WMSetLt LeD a b ∨ a = b := by
  have hS := isLinOrd_setD hl
  rw [← wmLt_wmSetLe_iff (isLinOrd_leD hl)]
  constructor
  · intro h
    by_cases hba : WMSetLe LeD b a
    · exact Or.inr (hS.2.2.1 _ _ h hba)
    · exact Or.inl ⟨h, hba⟩
  · rintro (h | rfl)
    · exact h.1
    · exact hS.1 a

theorem T_st_flag : flag τ emp emp ↔ WTAcc (tileAt τ emp emp) := by
  constructor
  · rintro ⟨X', Y', hacc, ⟨x, -, -, hx⟩ | ⟨rfl, hle⟩⟩
    · exact hx.elim
    · rcases hle with hag | ⟨x, -, -, hx⟩
      · have : X' = emp := eq_emp_of fun j => (hag j).mp
        rw [this] at hacc; exact hacc
      · exact hx.elim
  · intro h
    exact ⟨emp, emp, h, Or.inr ⟨rfl, Or.inl fun _ => Iff.rfl⟩⟩

theorem T_tr_flag : flag τ ful ful := by
  obtain ⟨x, y, hx, hy, hacc⟩ := hτ.2.2.2.2.2.2
  obtain ⟨X, rfl⟩ := (posn_iff x).mp hx
  obtain ⟨Y, rfl⟩ := (posn_iff y).mp hy
  rw [tau_eq hτ] at hacc
  refine ⟨X, Y, hacc, ?_⟩
  have h1 := wmSetLe_of_full (isLinOrd_leD hl) (t := ful) (fun _ => trivial) Y
  rcases (le_iff_lt_or_eq' hτ hl Y ful).mp h1 with h | rfl
  · exact Or.inl h
  · exact Or.inr ⟨rfl, wmSetLe_of_full (isLinOrd_leD hl) (fun _ => trivial) X⟩

theorem T_h_flag {i : Dg A} {X X' : Dg A → Prop} (Y : Dg A → Prop) (hi : IncrAt i X X') :
    flag τ X' Y ↔ (flag τ X Y ∨ WTAcc (tileAt τ X' Y)) := by
  have hinc := (incrAt_iff hl X X').mpr ⟨i, hi⟩
  have key : ∀ Z, WMSetLe LeD Z X' ↔ (WMSetLe LeD Z X ∨ Z = X') := fun Z => by
    rw [le_iff_lt_or_eq' hτ hl, wmSetLt_iff_of_wmIncr (isLinOrd_leD hl) hinc]
  simp only [flag, key]
  constructor
  · rintro ⟨X'', Y', hacc, h | ⟨rfl, h | rfl⟩⟩
    · exact Or.inl ⟨X'', Y', hacc, Or.inl h⟩
    · exact Or.inl ⟨X'', Y', hacc, Or.inr ⟨rfl, h⟩⟩
    · exact Or.inr hacc
  · rintro (⟨X'', Y', hacc, h | ⟨rfl, h⟩⟩ | h)
    · exact ⟨X'', Y', hacc, Or.inl h⟩
    · exact ⟨X'', Y', hacc, Or.inr ⟨rfl, Or.inl h⟩⟩
    · exact ⟨X', Y, h, Or.inr ⟨rfl, Or.inr rfl⟩⟩

theorem T_w_flag {i : Dg A} {Y Y' : Dg A → Prop} (hi : IncrAt i Y Y') :
    flag τ emp Y' ↔ (flag τ ful Y ∨ WTAcc (tileAt τ emp Y')) := by
  have hinc := (incrAt_iff hl Y Y').mpr ⟨i, hi⟩
  have hlt : ∀ Z, WMSetLt LeD Z Y' ↔ WMSetLe LeD Z Y := fun Z =>
    wmSetLt_iff_of_wmIncr (isLinOrd_leD hl) hinc Z
  have hemp : ∀ Z, WMSetLe LeD Z emp ↔ Z = emp := fun Z => by
    constructor
    · rintro (hag | ⟨x, -, -, hx⟩)
      · exact eq_emp_of (A := A) fun j => (hag j).mp
      · exact hx.elim
    · rintro rfl; exact Or.inl fun _ => Iff.rfl
  have hful : ∀ Z, WMSetLe LeD Z ful :=
    fun Z => wmSetLe_of_full (isLinOrd_leD hl) (t := ful) (fun _ => trivial) Z
  simp only [flag, hlt, hemp]
  constructor
  · rintro ⟨X'', Y'', hacc, h | ⟨rfl, rfl⟩⟩
    · refine Or.inl ⟨X'', Y'', hacc, ?_⟩
      rcases (le_iff_lt_or_eq' hτ hl _ _).mp h with h | rfl
      · exact Or.inl h
      · exact Or.inr ⟨rfl, hful _⟩
    · exact Or.inr hacc
  · rintro (⟨X'', Y'', hacc, h | ⟨rfl, -⟩⟩ | h)
    · exact ⟨X'', Y'', hacc, Or.inl ((le_iff_lt_or_eq' hτ hl _ _).mpr (Or.inl h))⟩
    · exact ⟨X'', Y'', hacc, Or.inl ((isLinOrd_setD hl).1 _)⟩
    · exact ⟨emp, Y', h, Or.inr ⟨rfl, rfl⟩⟩

end Tile

section Main

variable [Finite A]

/-- The homomorphism a tiling gives. -/
noncomputable def homOf (τ : WPoint A → WPoint A → WPoint A) : (Option (Dg A) → ℕ) → ℕ :=
  fun g =>
    let XY := Function.invFun (fun p : (Dg A → Prop) × (Dg A → Prop) => pos E p.1 p.2) g
    E.W (tileAt τ XY.1 XY.2, decide (flag τ XY.1 XY.2))

theorem homOf_pos (τ : WPoint A → WPoint A → WPoint A) (X Y : Dg A → Prop) :
    homOf E τ (pos E X Y) = E.W (tileAt τ X Y, decide (flag τ X Y)) := by
  have hinj : Function.Injective
      (fun p : (Dg A → Prop) × (Dg A → Prop) => pos E p.1 p.2) := fun p q h => by
    obtain ⟨h1, h2⟩ := pos_injective E h; exact Prod.ext h1 h2
  simp only [homOf]
  rw [show pos E X Y = (fun p : (Dg A → Prop) × (Dg A → Prop) => pos E p.1 p.2) (X, Y) from rfl,
    Function.leftInverse_invFun hinj (X, Y)]

/-- The tile and flag of the cell given by bits. -/
noncomputable def tfB (τ : WPoint A → WPoint A → WPoint A) (e : Dg A → Bool × Bool) : A × Bool :=
  (tileAt τ (fun j => (e j).1 = true) (fun j => (e j).2 = true),
    decide (flag τ (fun j => (e j).1 = true) (fun j => (e j).2 = true)))

theorem homOf_posB (τ : WPoint A → WPoint A → WPoint A) (e : Dg A → Bool × Bool) :
    homOf E τ (posB E e) = E.W (tfB τ e) := by
  rw [posB_eq_pos, homOf_pos]; rfl

theorem unary_val (τ : WPoint A → WPoint A → WPoint A) {σ : Sym A} (h1 : σ.arity = 1)
    {L : Dg A → List (Bool × Bool)} (e : Dg A → Bool × Bool) (hL : ∀ j, L j = [e j]) :
    List.ofFn (fun p : Fin σ.arity => homOf E τ (argOf (cOf E σ L) p)) = [(tfB τ e)].map E.W := by
  apply List.ext_getElem (by simp [h1])
  intro n hn _
  have hn' : n = 0 := by simp [h1] at hn; omega
  subst hn'
  simp only [List.getElem_ofFn, List.map_cons, List.map_nil, List.getElem_cons_zero]
  rw [argOf_cOf E (e := e) (fun j => by simp [hL j]), homOf_posB]

theorem binary_val (τ : WPoint A → WPoint A → WPoint A) {σ : Sym A} (h2 : σ.arity = 2)
    {L : Dg A → List (Bool × Bool)} (e₀ e₁ : Dg A → Bool × Bool) (hL : ∀ j, L j = [e₀ j, e₁ j]) :
    List.ofFn (fun p : Fin σ.arity => homOf E τ (argOf (cOf E σ L) p)) =
      [tfB τ e₀, tfB τ e₁].map E.W := by
  apply List.ext_getElem (by simp [h2])
  intro n hn _
  have hn' : n = 0 ∨ n = 1 := by simp [h2] at hn; omega
  rcases hn' with rfl | rfl
  · simp only [List.getElem_ofFn, List.map_cons, List.map_nil, List.getElem_cons_zero]
    rw [argOf_cOf E (e := e₀) (fun j => by simp [hL j]), homOf_posB]
  · simp only [List.getElem_ofFn, List.map_cons, List.map_nil, List.getElem_cons_succ,
      List.getElem_cons_zero]
    rw [argOf_cOf E (e := e₁) (fun j => by simp [hL j]), homOf_posB]

theorem prodHom_of_tiling (hl : IsLinOrd (WTLe (A := A))) (τ : WPoint A → WPoint A → WPoint A)
    (hτ : (wideTileData A).IsTiling τ) : ProdHom (Fam E) 0 (Bex E) := by
  refine ⟨homOf E τ, fun R m c hc => ?_, rfl⟩
  obtain ⟨σ, L, hv, hL, rfl, rfl, rfl⟩ := choice_decomp E hc
  refine ⟨hl, σ, ?_⟩
  cases σ with
  | cell =>
    choose e he using hL
    refine ⟨[tfB τ e], hv, ⟨_, _, rfl, T_cell hτ _ _⟩, ?_⟩
    rw [unary_val E τ rfl e he]
  | st =>
    have hX : (fun j : Dg A => ((false, false) : Bool × Bool).1 = true) = emp :=
      funext fun _ => by simp [emp]
    have hY : (fun j : Dg A => ((false, false) : Bool × Bool).2 = true) = emp :=
      funext fun _ => by simp [emp]
    refine ⟨[tfB τ fun _ => (false, false)], hv, ⟨_, _, rfl, T_cell hτ _ _, ?_, ?_⟩, ?_⟩
    · simp only [tfB, hX, hY]; exact T_st hτ hl
    · simp only [tfB, hX, hY, decide_eq_true_iff]; exact T_st_flag hτ hl
    · rw [unary_val E τ rfl (fun _ => (false, false)) hL]
  | tr =>
    have hX : (fun j : Dg A => ((true, true) : Bool × Bool).1 = true) = ful :=
      funext fun _ => by simp [ful]
    have hY : (fun j : Dg A => ((true, true) : Bool × Bool).2 = true) = ful :=
      funext fun _ => by simp [ful]
    have hf : (tfB τ fun _ => ((true, true) : Bool × Bool)).2 = true := by
      simp only [tfB, hX, hY]; exact decide_eq_true (T_tr_flag hτ hl)
    refine ⟨[tfB τ fun _ => (true, true)], hv, ⟨(tfB τ fun _ => (true, true)).1, ?_,
      T_cell hτ _ _⟩, ?_⟩
    · congr 1; exact Prod.ext rfl hf
    · rw [unary_val E τ rfl (fun _ => (true, true)) hL]
  | el =>
    choose b hb using hL
    have hX : (fun j : Dg A => ((false, b j) : Bool × Bool).1 = true) = emp :=
      funext fun _ => by simp [emp]
    refine ⟨[tfB τ fun j => (false, b j)], hv, ⟨_, _, rfl, T_cell hτ _ _, ?_⟩, ?_⟩
    · simp only [tfB, hX]; exact T_el hτ hl _
    · rw [unary_val E τ rfl (fun j => (false, b j)) hb]
  | er =>
    choose b hb using hL
    have hX : (fun j : Dg A => ((true, b j) : Bool × Bool).1 = true) = ful :=
      funext fun _ => by simp [ful]
    refine ⟨[tfB τ fun j => (true, b j)], hv, ⟨_, _, rfl, T_cell hτ _ _, ?_⟩, ?_⟩
    · simp only [tfB, hX]; exact T_er hτ hl _
    · rw [unary_val E τ rfl (fun j => (true, b j)) hb]
  | h i =>
    choose b b' y hb hi using hL
    have hinc : IncrAt ⟨i, hv⟩ (fun j => b j = true) (fun j => b' j = true) := hi
    refine ⟨[tfB τ fun j => (b j, y j), tfB τ fun j => (b' j, y j)], hv,
      ⟨_, _, _, _, rfl, T_cell hτ _ _, T_cell hτ _ _, T_h hτ hl _ hinc, ?_⟩, ?_⟩
    · simp only [decide_eq_true_iff]; exact T_h_flag hτ hl _ hinc
    · rw [binary_val E τ rfl _ _ hb]
  | v i =>
    choose x b b' hb hi using hL
    have hinc : IncrAt ⟨i, hv⟩ (fun j => b j = true) (fun j => b' j = true) := hi
    refine ⟨[tfB τ fun j => (x j, b j), tfB τ fun j => (x j, b' j)], hv,
      ⟨_, _, _, _, rfl, T_cell hτ _ _, T_cell hτ _ _, T_v hτ hl _ hinc⟩, ?_⟩
    rw [binary_val E τ rfl _ _ hb]
  | w i =>
    choose b b' hb hi using hL
    have hinc : IncrAt ⟨i, hv⟩ (fun j => b j = true) (fun j => b' j = true) := hi
    have hX : (fun j : Dg A => ((true, b j) : Bool × Bool).1 = true) = ful :=
      funext fun _ => by simp [ful]
    have hX' : (fun j : Dg A => ((false, b' j) : Bool × Bool).1 = true) = emp :=
      funext fun _ => by simp [emp]
    refine ⟨[tfB τ fun j => (true, b j), tfB τ fun j => (false, b' j)], hv,
      ⟨_, _, _, _, rfl, T_cell hτ _ _, T_cell hτ _ _, ?_⟩, ?_⟩
    · simp only [tfB, hX, hX', decide_eq_true_iff]; exact T_w_flag hτ hl hinc
    · rw [binary_val E τ rfl _ _ hb]
  | s d =>
    choose b hb hbd using hL
    have hX : (fun j : Dg A => ((b j, false) : Bool × Bool).1 = true) =
        fun j => WTLe j.1 d ∧ WTHasFirst j.1 := funext fun j => propext (hbd j)
    have hY : (fun j : Dg A => ((b j, false) : Bool × Bool).2 = true) = emp :=
      funext fun _ => by simp [emp]
    refine ⟨[tfB τ fun j => (b j, false)], hv, ⟨_, _, rfl, T_cell hτ _ _, ?_⟩, ?_⟩
    · simp only [tfB, hX, hY]; exact T_s hτ hl d hv
    · rw [unary_val E τ rfl _ hb]
  | nz z =>
    choose b hb hbz using hL
    have hY : (fun j : Dg A => ((b j, false) : Bool × Bool).2 = true) = emp :=
      funext fun _ => by simp [emp]
    refine ⟨[tfB τ fun j => (b j, false)], hv, ⟨_, _, rfl, T_cell hτ _ _, ?_⟩, ?_⟩
    · simp only [tfB, hY]; exact T_nz hτ hl z hv _ (hbz ⟨z, hv.1⟩ rfl)
    · rw [unary_val E τ rfl _ hb]
  | nyy y y' =>
    choose b hb hby' hby using hL
    have hY : (fun j : Dg A => ((b j, false) : Bool × Bool).2 = true) = emp :=
      funext fun _ => by simp [emp]
    refine ⟨[tfB τ fun j => (b j, false)], hv, ⟨_, _, rfl, T_cell hτ _ _, ?_⟩, ?_⟩
    · simp only [tfB, hY]
      exact T_nyy hτ hl y y' hv _ (hby' ⟨y', hv.2.1⟩ rfl)
        (fun hd => by simp [hby ⟨y, hd⟩ rfl])
    · rw [unary_val E τ rfl _ hb]

/-- **The product maps to `B` exactly when the wide square can be tiled.** -/
theorem prodHom_iff_wideTiling : ProdHom (Fam E) 0 (Bex E) ↔ WideTiling A := by
  constructor
  · rintro ⟨h, hf, -⟩
    have hl : IsLinOrd (WTLe (A := A)) :=
      (hf _ _ _ (isChoice_cOf E (σ := .cell) trivial (L := fun _ => [(false, false)])
        (fun _ => ⟨_, rfl⟩))).1
    exact ⟨⟨isLinOrd_wtp hl, ⟨Sum.inl (addr emp), (posn_iff _).mpr ⟨emp, rfl⟩⟩⟩,
      tileable_of_hom E hl h hf⟩
  · rintro ⟨⟨hlin, -⟩, τ, hτ⟩
    exact prodHom_of_tiling E (isLinOrd_of_wtp hlin) τ hτ

end Main

end Proof
