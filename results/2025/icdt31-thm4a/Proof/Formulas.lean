import Proof.Block

/-!
# First-order formulas over the block

Every formula is built over an arbitrary vocabulary `L'` given with a map of
the relation symbols of `L q` (`B`) and of the relation variables of the block
(`V`), so that the same builders serve over one copy and over two copies of the
block. Realization lemmas assume that `B` and `V` are read as the base
structure and as an assignment.
-/

namespace Mem

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

variable {q : PQ} {L' : FirstOrder.Language.{0, 0}} {α : Type}

/-- The symbols of the block and of the base vocabulary in `L'`. -/
structure Syms (q : PQ) (L' : FirstOrder.Language.{0, 0}) where
  B : ∀ {n}, (L q).Relations n → L'.Relations n
  V : ∀ i : Slot (Sym q.1) (Wd q), L'.Relations (ar q i)

/-- `B` and `V` are read as the base structure and as the assignment `ρ`. -/
structure Reads (S : Syms q L') (A : Type) [L'.Structure A] [(L q).Structure A]
    (ρ : Asg q A) : Prop where
  hB : ∀ {n} (R : (L q).Relations n) (x : Fin n → A), RelMap (S.B R) x ↔ RelMap R x
  hV : ∀ i x, RelMap (S.V i) x ↔ ρ i x

/-! ### Generic builders -/

/-- `R(x̄) ↔ S(x̄)` for all `x̄`. -/
noncomputable def eqRelF {m : ℕ} (R S : L'.Relations m) : L'.Formula α :=
  Formula.iAlls (Fin m) ((Relations.formula R fun k => Term.var (Sum.inr k)).iff
    (Relations.formula S fun k => Term.var (Sum.inr k)))

/-- `R(x̄) ↔ S(x̄) ∨ T(x̄)` for all `x̄`. -/
noncomputable def supRelF {m : ℕ} (R S T : L'.Relations m) : L'.Formula α :=
  Formula.iAlls (Fin m) ((Relations.formula R fun k => Term.var (Sum.inr k)).iff
    ((Relations.formula S fun k => Term.var (Sum.inr k)) ⊔
      (Relations.formula T fun k => Term.var (Sum.inr k))))

/-- `R(x̄) → S(x̄)` for all `x̄`. -/
noncomputable def leRelF {m : ℕ} (R S : L'.Relations m) : L'.Formula α :=
  Formula.iAlls (Fin m) ((Relations.formula R fun k => Term.var (Sum.inr k)).imp
    (Relations.formula S fun k => Term.var (Sum.inr k)))

/-- `¬ R(x̄)` for all `x̄`. -/
noncomputable def emptyF {m : ℕ} (R : L'.Relations m) : L'.Formula α :=
  Formula.iAlls (Fin m) (∼(Relations.formula R fun k => Term.var (Sum.inr k)))

/-- A nullary atom. -/
def nullF (R : L'.Relations 0) : L'.Formula α := Relations.formula R Fin.elim0

section GenericRealize

variable {Mx : Type} [L'.Structure Mx] {v : α → Mx}

@[simp] theorem realize_eqRelF {m : ℕ} (R S : L'.Relations m) :
    (eqRelF R S : L'.Formula α).Realize v ↔ ∀ x : Fin m → Mx, RelMap R x ↔ RelMap S x := by
  simp only [eqRelF, Formula.realize_iAlls, Formula.realize_iff, Formula.realize_rel,
    Term.realize_var, Sum.elim_inr]

@[simp] theorem realize_supRelF {m : ℕ} (R S T : L'.Relations m) :
    (supRelF R S T : L'.Formula α).Realize v ↔
      ∀ x : Fin m → Mx, RelMap R x ↔ RelMap S x ∨ RelMap T x := by
  simp only [supRelF, Formula.realize_iAlls, Formula.realize_iff, Formula.realize_rel,
    Formula.realize_sup, Term.realize_var, Sum.elim_inr]

@[simp] theorem realize_leRelF {m : ℕ} (R S : L'.Relations m) :
    (leRelF R S : L'.Formula α).Realize v ↔ ∀ x : Fin m → Mx, RelMap R x → RelMap S x := by
  simp only [leRelF, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_rel,
    Term.realize_var, Sum.elim_inr]

@[simp] theorem realize_emptyF {m : ℕ} (R : L'.Relations m) :
    (emptyF R : L'.Formula α).Realize v ↔ ∀ x : Fin m → Mx, ¬ RelMap R x := by
  simp only [emptyF, Formula.realize_iAlls, Formula.realize_not, Formula.realize_rel,
    Term.realize_var, Sum.elim_inr]

@[simp] theorem realize_nullF (R : L'.Relations 0) :
    (nullF R : L'.Formula α).Realize v ↔ RelMap R (![] : Fin 0 → Mx) := by
  simp only [nullF, Formula.realize_rel]
  exact iff_of_eq (congrArg _ (funext fun i => i.elim0))

end GenericRealize

/-! ### The active domain -/

theorem mem_edbSyms_of_sym {s : Sym q.1} (h : s.1.1 ∉ q.1.idb) : s.1 ∈ edbSyms q.1 := by
  have := hasArity_of_mem (q := q.1) (R := s.1.1) (m := s.1.2) s.2
  rw [show s.1 = (s.1.1, s.1.2) from rfl, mem_edbSyms]
  exact ⟨⟨⟨_, this.choose_spec.1, this.choose_spec.2.1⟩, h⟩, this⟩

variable (S : Syms q L')

/-- `x` is in the active domain. -/
noncomputable def domF (x : α) : L'.Formula α :=
  Formula.iSup fun p : {p : ℕ × ℕ // p ∈ edbSyms q.1} =>
    Formula.iExs (Fin (p.1.2 + 1))
      ((Relations.formula (S.B (timeR q)) fun _ => Term.var (Sum.inr 0)) ⊓
        (Relations.formula (S.B (edbR q p.1.1 p.1.2 p.2)) fun k => Term.var (Sum.inr k)) ⊓
        Formula.iSup fun k : Fin p.1.2 =>
          Term.equal (Term.var (Sum.inr k.succ)) (Term.var (Sum.inl x)))

theorem dom_iff {A : Type} [(L q).Structure A] (d : A) :
    (absTDB q A).dom d ↔ ∃ (p : {p : ℕ × ℕ // p ∈ edbSyms q.1}) (y : Fin (p.1.2 + 1) → A),
      IsTime q (y 0) ∧ RelMap (edbR q p.1.1 p.1.2 p.2) y ∧ ∃ k : Fin p.1.2, y k.succ = d := by
  constructor
  · rintro ⟨t, R, ds, ⟨a, ha, -, m, h, es, rfl, hrel⟩, hd⟩
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hd
    exact ⟨⟨(R, m), h⟩, Matrix.vecCons a es, ha, hrel, k, rfl⟩
  · rintro ⟨⟨⟨R, m⟩, h⟩, y, hy, hrel, k, rfl⟩
    refine ⟨rank q (y 0), R, List.ofFn fun k : Fin m => y k.succ,
      ⟨y 0, hy, rfl, m, h, _, rfl, ?_⟩, List.mem_ofFn.mpr ⟨k, rfl⟩⟩
    rwa [show (Matrix.vecCons (y 0) fun k : Fin m => y k.succ) = y from
      Matrix.cons_head_tail y]

theorem realize_domF {A : Type} [L'.Structure A] [(L q).Structure A] {ρ : Asg q A}
    (hr : Reads S A ρ) (x : α) (v : α → A) :
    (domF S x).Realize v ↔ (absTDB q A).dom (v x) := by
  rw [dom_iff]
  simp only [domF, Formula.realize_iSup, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_rel, Term.realize_var, Sum.elim_inr, Sum.elim_inl, Formula.realize_equal,
    hr.hB]
  constructor
  · rintro ⟨p, y, ⟨h1, h2⟩, k, h3⟩
    have : (fun _ : Fin 1 => y 0) = ![y 0] := funext fun i => by fin_cases i; rfl
    rw [this] at h1
    exact ⟨p, y, h1, h2, k, h3⟩
  · rintro ⟨p, y, h1, h2, k, h3⟩
    refine ⟨p, y, ⟨?_, h2⟩, k, h3⟩
    have : (fun _ : Fin 1 => y 0) = ![y 0] := funext fun i => by fin_cases i; rfl
    simp only [IsTime, timeR] at h1
    rw [this]
    exact h1

/-! ### Atoms of the block and the rule check -/

/-- An atom of the block. -/
def atomV (i : Slot (Sym q.1) (Wd q)) (t : Fin (ar q i) → α) : L'.Formula α :=
  Relations.formula (S.V i) fun k => Term.var (t k)

theorem realize_atomV {A : Type} [L'.Structure A] [(L q).Structure A] {ρ : Asg q A}
    (hr : Reads S A ρ) (i : Slot (Sym q.1) (Wd q)) (t : Fin (ar q i) → α) (v : α → A) :
    (atomV S i t).Realize v ↔ ρ i (fun k => v (t k)) := by
  simp only [atomV, Formula.realize_rel, Term.realize_var]
  exact hr.hV i _

/-- The variable standing for the rule variable `u`. -/
def rv (u : ℕ) : Fin (M q.1) := ⟨u % M q.1, Nat.mod_lt _ (Nat.succ_pos _)⟩

/-- The formula of a normalized literal on the symbol `s`. -/
noncomputable def litFOf (s : Sym q.1) (t : Fin s.1.2 → α) : NOp → L'.Formula α
  | .pt k => Formula.iSup fun j : Fin (Wd q + 1) =>
      if (j : ℤ) = k + K q.1 then atomV S (.win s j) t else ⊥
  | .aft k => (Formula.iSup fun j : Fin (Wd q + 1) =>
      if k + K q.1 < j then atomV S (.win s j) t else ⊥) ⊔ atomV S (.fut s) t
  | .bef k => atomV S (.past s) t ⊔ Formula.iSup fun j : Fin (Wd q + 1) =>
      if (j : ℤ) < k + K q.1 then atomV S (.win s j) t else ⊥
  | .any => atomV S (.past s) t ⊔ (Formula.iSup fun j : Fin (Wd q + 1) => atomV S (.win s j) t) ⊔
      atomV S (.fut s) t

theorem realize_litFOf {A : Type} [L'.Structure A] [(L q).Structure A] {ρ : Asg q A}
    (hr : Reads S A ρ) (s : Sym q.1) (t : Fin s.1.2 → α) (v : α → A) (n : NOp) :
    (litFOf S s t n).Realize v ↔ litVal (frameOf ρ) (K q.1) ⟨s, fun k => v (t k)⟩ n := by
  have hw : ∀ j, (atomV S (.win s j) t).Realize v ↔ (frameOf ρ).win j ⟨s, fun k => v (t k)⟩ :=
    fun j => realize_atomV S hr _ _ v
  have hf : (atomV S (.fut s) t).Realize v ↔ (frameOf ρ).fut ⟨s, fun k => v (t k)⟩ :=
    realize_atomV S hr _ _ v
  have hp : (atomV S (.past s) t).Realize v ↔ (frameOf ρ).past ⟨s, fun k => v (t k)⟩ :=
    realize_atomV S hr _ _ v
  cases n with
  | pt k =>
    simp only [litFOf, litVal, Formula.realize_iSup]
    refine exists_congr fun j => ?_
    split_ifs with h
    · exact (hw j).trans ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
    · exact ⟨fun h' => h'.elim, fun h' => absurd h'.1 h⟩
  | aft k =>
    simp only [litFOf, litVal, Formula.realize_iSup, Formula.realize_sup]
    refine or_congr (exists_congr fun j => ?_) hf
    split_ifs with h
    · exact (hw j).trans ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
    · exact ⟨fun h' => h'.elim, fun h' => absurd h'.1 h⟩
  | bef k =>
    simp only [litFOf, litVal, Formula.realize_iSup, Formula.realize_sup]
    refine or_congr hp (exists_congr fun j => ?_)
    split_ifs with h
    · exact (hw j).trans ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
    · exact ⟨fun h' => h'.elim, fun h' => absurd h'.1 h⟩
  | any =>
    simp only [litFOf, litVal, Formula.realize_iSup, Formula.realize_sup, or_assoc]
    exact or_congr hp (or_congr (exists_congr hw) hf)

/-- The formula of a rule: for all values of its variables in the active domain,
if its body holds then its head holds at the centre of the window. -/
noncomputable def ruleF (r : Rule) (hr : r ∈ q.1.rules) : L'.Formula α :=
  Formula.iAlls (Fin (M q.1))
    (((Formula.iInf fun k : Fin r.vars.length => domF S (Sum.inr (rv (r.vars.get k)))) ⊓
      (Formula.iInf fun k : Fin r.body.length =>
        litFOf S ⟨_, mem_sym_body hr (List.get_mem _ k)⟩
          (fun i => Sum.inr (rv ((r.body.get k).atom.args.get i))) (norm (r.body.get k).ops))).imp
      (atomV S (.win ⟨_, mem_sym_head hr⟩ ⟨K q.1, by unfold Wd; omega⟩)
        (fun i => Sum.inr (rv (r.head.args.get i)))))

/-- The check of a frame. -/
noncomputable def checkF : L'.Formula α :=
  Formula.iInf fun i : Fin q.1.rules.length => ruleF S (q.1.rules.get i) (List.get_mem _ _)

theorem realize_checkF {A : Type} [L'.Structure A] [(L q).Structure A] {ρ : Asg q A}
    (hr : Reads S A ρ) (v : α → A) :
    (checkF S).Realize v ↔ Check q.1 (absTDB q A) (frameOf ρ) := by
  simp only [checkF, ruleF, Formula.realize_iInf, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, realize_litFOf S hr, realize_domF S hr, realize_atomV S hr,
    Sum.elim_inr]
  constructor
  · intro h r hr' x hdom hbody
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr'
    refine h i x ⟨fun k => hdom _ (List.get_mem _ _), fun k => ?_⟩
    exact hbody _ (List.get_mem _ _)
  · intro h i x ⟨hdom, hbody⟩
    refine h _ (List.get_mem _ _) x (fun u hu => ?_) (fun l hl => ?_)
    · obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hu
      exact hdom k
    · obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hl
      exact hbody k

/-! ### Shape, frame equalities, shift -/

/-- A phase flag. -/
def phF (k : Fin 5) : L'.Formula α := nullF (S.V (.ph k))

/-- The moved flag. -/
def mvF : L'.Formula α := nullF (S.V .mv)

/-- No position. -/
noncomputable def noCurF : L'.Formula α := emptyF (S.V .cur)

/-- The assignment stores a state. -/
noncomputable def shapedF : L'.Formula α :=
  (Formula.iSup fun k : Fin 5 => phF S k ⊓
    Formula.iInf fun k' : Fin 5 => if k' = k then ⊤ else ∼(phF S k')) ⊓
  (Formula.iAlls (Fin 2) ((Relations.formula (S.V .cur) fun _ => Term.var (Sum.inr 0)).imp
    ((Relations.formula (S.V .cur) fun _ => Term.var (Sum.inr 1)).imp
      (Term.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))))) ⊓
  Formula.iAlls (Fin 1) ((Relations.formula (S.V .cur) fun _ => Term.var (Sum.inr 0)).imp
    (Relations.formula (S.B (timeR q)) fun _ => Term.var (Sum.inr 0))))

theorem one_fun {A : Type} (c : A) : (fun _ : Fin 1 => c) = ![c] :=
  funext fun i => by fin_cases i; rfl

section ReadsLemmas

variable {A : Type} [L'.Structure A] [(L q).Structure A] {ρ : Asg q A} (hr : Reads S A ρ)
include hr

theorem realize_phF (k : Fin 5) (v : α → A) : (phF S k).Realize v ↔ PhF ρ k := by
  simp only [phF, realize_nullF]
  exact (hr.hV _ _).trans (iff_of_eq (congrArg _ (funext fun i => i.elim0)))

theorem realize_mvF (v : α → A) : (mvF S).Realize v ↔ ρ .mv ![] := by
  simp only [mvF, realize_nullF]
  exact (hr.hV _ _).trans (iff_of_eq (congrArg _ (funext fun i => i.elim0)))

theorem realize_noCurF (v : α → A) : (noCurF S).Realize v ↔ ¬ ∃ c, IsCur ρ c := by
  simp only [noCurF, realize_emptyF, not_exists]
  constructor
  · intro h c hc
    exact h ![c] ((hr.hV _ _).mpr hc)
  · intro h x hx
    refine h (x 0) ?_
    have := (hr.hV _ _).mp hx
    have e : (![x 0] : Fin 1 → A) = x := by funext i; fin_cases i; rfl
    unfold IsCur
    rw [e]
    exact this

theorem isCur_iff (c : A) : RelMap (S.V .cur) (fun _ : Fin 1 => c) ↔ IsCur ρ c :=
  (hr.hV .cur _).trans (iff_of_eq (congrArg _ (one_fun c)))

theorem realize_shapedF (v : α → A) : (shapedF S).Realize v ↔ Shaped ρ := by
  simp only [shapedF, Formula.realize_inf, Formula.realize_iSup, Formula.realize_iInf,
    Formula.realize_iAlls, Formula.realize_imp, Formula.realize_rel, Term.realize_var,
    Sum.elim_inr, Formula.realize_equal, hr.hB]
  refine and_congr ?_ (and_congr ?_ ?_)
  · refine exists_congr fun k => and_congr (realize_phF S hr k v) (forall_congr' fun k' => ?_)
    split_ifs with h
    · simp [h]
    · simp only [Formula.realize_not, realize_phF S hr]
      exact ⟨fun h' h'' => absurd h'' h', fun h' h'' => h (h' h'')⟩
  · constructor
    · intro h c c' hc hc'
      have := h ![c, c'] ((isCur_iff S hr c).mpr hc) ((isCur_iff S hr c').mpr hc')
      simpa using this
    · intro h x h0 h1
      exact h _ _ ((isCur_iff S hr _).mp h0) ((isCur_iff S hr _).mp h1)
  · constructor
    · intro h c hc
      have := h ![c] ((isCur_iff S hr c).mpr hc)
      simp only [Matrix.cons_val_zero] at this
      unfold IsTime timeR
      rw [← one_fun]
      exact this
    · intro h x h0
      have := h _ ((isCur_iff S hr _).mp h0)
      unfold IsTime timeR at this
      rw [← one_fun] at this
      exact this

end ReadsLemmas

/-- Two frames are equal, given by their symbols. -/
noncomputable def frEqF (W1 W2 : (s : Sym q.1) → Fin (Wd q + 1) → L'.Relations s.1.2)
    (F1 F2 P1 P2 : (s : Sym q.1) → L'.Relations s.1.2) : L'.Formula α :=
  (Formula.iInf fun s : Sym q.1 => Formula.iInf fun j : Fin (Wd q + 1) =>
    eqRelF (W1 s j) (W2 s j)) ⊓
  (Formula.iInf fun s : Sym q.1 => eqRelF (F1 s) (F2 s)) ⊓
  (Formula.iInf fun s : Sym q.1 => eqRelF (P1 s) (P2 s))

theorem realize_frEqF {A : Type} [L'.Structure A]
    (W1 W2 : (s : Sym q.1) → Fin (Wd q + 1) → L'.Relations s.1.2)
    (F1 F2 P1 P2 : (s : Sym q.1) → L'.Relations s.1.2) (v : α → A)
    (f1 f2 : Walk.Frame (At q.1 A) (Wd q))
    (h1 : ∀ s j x, RelMap (W1 s j) x ↔ f1.win j ⟨s, x⟩)
    (h2 : ∀ s j x, RelMap (W2 s j) x ↔ f2.win j ⟨s, x⟩)
    (h3 : ∀ s x, RelMap (F1 s) x ↔ f1.fut ⟨s, x⟩) (h4 : ∀ s x, RelMap (F2 s) x ↔ f2.fut ⟨s, x⟩)
    (h5 : ∀ s x, RelMap (P1 s) x ↔ f1.past ⟨s, x⟩) (h6 : ∀ s x, RelMap (P2 s) x ↔ f2.past ⟨s, x⟩) :
    (frEqF W1 W2 F1 F2 P1 P2).Realize v ↔ f1 = f2 := by
  simp only [frEqF, Formula.realize_inf, Formula.realize_iInf, realize_eqRelF, h1, h2, h3, h4,
    h5, h6]
  constructor
  · rintro ⟨⟨hw, hf⟩, hp⟩
    refine Walk.Frame.ext (funext fun j => funext fun a => propext (hw a.1 j a.2))
      (funext fun a => propext (hf a.1 a.2)) (funext fun a => propext (hp a.1 a.2))
  · rintro rfl
    exact ⟨⟨fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩, fun _ _ => Iff.rfl⟩

/-- Consecutive frames: `S'` holds the frame following that of `S`. -/
noncomputable def shiftF (S S' : Syms q L') : L'.Formula α :=
  (Formula.iInf fun s : Sym q.1 => Formula.iInf fun j : Fin (Wd q) =>
    eqRelF (S'.V (.win s j.castSucc)) (S.V (.win s j.succ))) ⊓
  (Formula.iInf fun s : Sym q.1 => supRelF (S'.V (.past s)) (S.V (.past s)) (S.V (.win s 0))) ⊓
  (Formula.iInf fun s : Sym q.1 =>
    supRelF (S.V (.fut s)) (S'.V (.win s (Fin.last _))) (S'.V (.fut s)))

theorem realize_shiftF {A : Type} [L'.Structure A] [(L q).Structure A] (S S' : Syms q L')
    {ρ σ : Asg q A} (hr : Reads S A ρ) (hr' : Reads S' A σ) (v : α → A) :
    (shiftF S S').Realize v ↔ Walk.Shift (frameOf ρ) (frameOf σ) := by
  simp only [shiftF, Formula.realize_inf, Formula.realize_iInf, realize_eqRelF, realize_supRelF,
    hr.hV, hr'.hV]
  constructor
  · rintro ⟨⟨hw, hp⟩, hf⟩
    refine ⟨fun j => funext fun a => propext (hw a.1 j a.2), funext fun a => propext ?_,
      funext fun a => propext ?_⟩
    · exact hp a.1 a.2
    · exact hf a.1 a.2
  · rintro ⟨hw, hp, hf⟩
    refine ⟨⟨fun s j x => ?_, fun s x => ?_⟩, fun s x => ?_⟩
    · exact iff_of_eq (congrFun (hw j) ⟨s, x⟩)
    · exact iff_of_eq (congrFun hp ⟨s, x⟩)
    · exact iff_of_eq (congrFun hf ⟨s, x⟩)

/-! ### The data of the walk for a structure -/

/-- The data of the walk for the structure `A`, the time `ℓ` and the goal atom `g`. -/
noncomputable def dat (q : PQ) (A : Type) [(L q).Structure A] (ℓ : ℕ) (g : At q.1 A) :
    Walk.Data (At q.1 A) (Wd q) :=
  data q.1 (absTDB q A) (nT q A) ℓ g

theorem edbAt_iff {A : Type} [(L q).Structure A] {R m : ℕ} (h : (R, m) ∈ edbSyms q.1) (c : A)
    (x : Fin m → A) :
    EdbAt q c R (List.ofFn x) ↔ RelMap (edbR q R m h) (Matrix.vecCons c x) := by
  constructor
  · rintro ⟨m', h', es, hes, hrel⟩
    have hm : m' = m := by simpa using congrArg List.length hes
    subst hm
    rw [List.ofFn_injective hes] at hrel
    exact hrel
  · intro hrel
    exact ⟨m, h, x, rfl, hrel⟩

/-! ### The entering slot -/

/-- The entering slot agrees with the database at the position, and its IDB atoms
are over the active domain. -/
noncomputable def enterF : L'.Formula α :=
  Formula.iInf fun s : Sym q.1 =>
    if h : s.1.1 ∉ q.1.idb then
      Formula.iAlls (Fin s.1.2)
        ((Relations.formula (S.V (.win s (Fin.last _))) fun k => Term.var (Sum.inr k)).iff
          (Formula.iExs (Fin 1)
            ((Relations.formula (S.V .cur) fun _ => Term.var (Sum.inr 0)) ⊓
              Relations.formula (S.B (edbR q s.1.1 s.1.2 (mem_edbSyms_of_sym h)))
                (Fin.cons (Term.var (Sum.inr 0)) fun k => Term.var (Sum.inl (Sum.inr k))))))
    else
      Formula.iAlls (Fin s.1.2)
        ((Relations.formula (S.V (.win s (Fin.last _))) fun k => Term.var (Sum.inr k)).imp
          (Formula.iInf fun k : Fin s.1.2 => domF S (Sum.inr k)))

theorem vecCons_eq {A : Type} {m : ℕ} (c : A) (x : Fin m → A) :
    (fun i : Fin (m + 1) => (Fin.cons c x : Fin (m + 1) → A) i) = Matrix.vecCons c x := rfl

theorem realize_cons {β : Type} {A : Type} {m : ℕ} (t0 : L'.Term β) (tf : Fin m → L'.Term β)
    (w : β → A) [L'.Structure A] :
    (fun i : Fin (m + 1) => ((Fin.cons t0 tf : Fin (m + 1) → L'.Term β) i).realize w) =
      Matrix.vecCons (t0.realize w) fun k => (tf k).realize w := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i <;> simp

theorem dbat_iff {A : Type} [(L q).Structure A] [Finite A] (hw : WF q A) {ρ : Asg q A}
    (hs : Shaped ρ) (ℓ : ℕ) (g : At q.1 A) (s : Sym q.1) (h : s.1.1 ∉ q.1.idb)
    (x : Fin s.1.2 → A) :
    Walk.DBat (dat q A ℓ g) (curOf ρ) ⟨s, x⟩ ↔
      ∃ c, IsCur ρ c ∧ RelMap (edbR q s.1.1 s.1.2 (mem_edbSyms_of_sym h)) (Matrix.vecCons c x) := by
  rcases hc : curOf ρ with _ | i
  · simp only [Walk.DBat, false_iff]
    rintro ⟨c, hc', -⟩
    exact (curOf_none.mp hc) ⟨c, hc'⟩
  · obtain ⟨c, hcc, hrc⟩ := (curOf_some hw hs).mp hc
    simp only [Walk.DBat, dat, data, absTDB]
    constructor
    · rintro ⟨a, ha, hra, hed⟩
      have hct := hs.2.2 c hcc
      have : a = c := rank_inj hw ha hct (by rw [hrc]; exact_mod_cast hra)
      subst this
      exact ⟨a, hcc, (edbAt_iff _ a x).mp hed⟩
    · rintro ⟨c', hc', hrel⟩
      have := hs.2.1 _ _ hc' hcc
      subst this
      exact ⟨c', hs.2.2 c' hc', by rw [hrc], (edbAt_iff _ c' x).mpr hrel⟩

theorem realize_enterF {A' : Type} [L'.Structure A'] [(L q).Structure A'] [Finite A']
    {ρ : Asg q A'} (hr : Reads S A' ρ) (hw : WF q A') (hs : Shaped ρ) (ℓ : ℕ) (g : At q.1 A')
    (v : α → A') :
    (enterF S).Realize v ↔ Walk.Enter (dat q A' ℓ g) (frameOf ρ) (curOf ρ) := by
  have key : ∀ s : Sym q.1, ((if h : s.1.1 ∉ q.1.idb then
      Formula.iAlls (Fin s.1.2)
        ((Relations.formula (S.V (.win s (Fin.last _))) fun k => Term.var (Sum.inr k)).iff
          (Formula.iExs (Fin 1)
            ((Relations.formula (S.V .cur) fun _ => Term.var (Sum.inr 0)) ⊓
              Relations.formula (S.B (edbR q s.1.1 s.1.2 (mem_edbSyms_of_sym h)))
                (Fin.cons (Term.var (Sum.inr 0)) fun k => Term.var (Sum.inl (Sum.inr k))))))
    else
      Formula.iAlls (Fin s.1.2)
        ((Relations.formula (S.V (.win s (Fin.last _))) fun k => Term.var (Sum.inr k)).imp
          (Formula.iInf fun k : Fin s.1.2 => domF S (Sum.inr k))) : L'.Formula α).Realize v ↔
      (∀ h : s.1.1 ∉ q.1.idb, ∀ x, ρ (.win s (Fin.last _)) x ↔
        Walk.DBat (dat q A' ℓ g) (curOf ρ) ⟨s, x⟩) ∧
      (s.1.1 ∈ q.1.idb → ∀ x, ρ (.win s (Fin.last _)) x → ∀ k, (absTDB q A').dom (x k))) := by
    intro s
    by_cases h' : s.1.1 ∈ q.1.idb
    swap
    · have h : s.1.1 ∉ q.1.idb := h'
      rw [dif_pos h]
      simp only [Formula.realize_iAlls, Formula.realize_iff, Formula.realize_rel,
        Formula.realize_iExs, Formula.realize_inf, Term.realize_var, Sum.elim_inr,
        realize_cons, Sum.elim_inl, hr.hV, hr.hB]
      refine ⟨fun H => ⟨fun _ x => ?_, fun h' => absurd h' h⟩, fun H x => ?_⟩
      · rw [H x, dbat_iff hw hs ℓ g s h x]
        constructor
        · rintro ⟨y, hy, hrel⟩
          refine ⟨y 0, ?_, hrel⟩
          have := (hr.hV .cur _).mp ((hr.hV .cur _).mpr hy)
          unfold IsCur
          rw [← one_fun]
          exact hy
        · rintro ⟨c, hc, hrel⟩
          refine ⟨fun _ => c, ?_, hrel⟩
          unfold IsCur at hc
          rw [← one_fun] at hc
          exact hc
      · rw [(H.1 h x), dbat_iff hw hs ℓ g s h x]
        constructor
        · rintro ⟨c, hc, hrel⟩
          refine ⟨fun _ => c, ?_, hrel⟩
          unfold IsCur at hc
          rw [← one_fun] at hc
          exact hc
        · rintro ⟨y, hy, hrel⟩
          refine ⟨y 0, ?_, hrel⟩
          unfold IsCur
          rw [← one_fun]
          exact hy
    · rw [dif_neg (not_not.mpr h')]
      simp only [Formula.realize_iAlls, Formula.realize_imp, Formula.realize_rel,
        Formula.realize_iInf, Term.realize_var, Sum.elim_inr, hr.hV, realize_domF S hr]
      exact ⟨fun H => ⟨fun h'' => absurd h' h'', fun _ x hx k => H x hx k⟩,
        fun H x hx k => H.2 h' x hx k⟩
  simp only [enterF, Formula.realize_iInf, key, Walk.Enter]
  constructor
  · intro H
    refine ⟨fun a ha => (H a.1).1 ha a.2, fun a ha hw' => ?_⟩
    simp only [dat, data, not_not] at ha
    exact (H a.1).2 ha a.2 hw'
  · intro H s
    refine ⟨fun h x => H.1 ⟨s, x⟩ h, fun h x hx => H.2 ⟨s, x⟩ (by simpa [dat, data] using h) hx⟩

/-! ### The goal -/

/-- The symbol of the goal predicate. -/
def sG (q : PQ) : Sym q.1 :=
  ⟨(q.1.goal, goalArity q.1), mem_of_hasArity (hasArity_goalArity q.1 q.2)⟩

/-- The goal does not hold at the entering slot when it is the time `ℓ`. -/
noncomputable def goalF : L'.Formula α :=
  Formula.iAlls (Fin 1) ((Relations.formula₁ (S.V .cur) (Term.var (Sum.inr 0))).imp
    ((Relations.formula₁ (S.B (nowR q)) (Term.var (Sum.inr 0))).imp
      (Formula.iAlls (Fin (goalArity q.1))
        ((Formula.iInf fun i => Relations.formula₁ (S.B (goalR q i)) (Term.var (Sum.inr i))).imp
          ∼(Relations.formula (S.V (.win (sG q) (Fin.last _))) fun k => Term.var (Sum.inr k))))))

theorem realize_goalF {A : Type} [L'.Structure A] [(L q).Structure A] [Finite A]
    {ρ : Asg q A} (hr : Reads S A ρ) (hw : WF q A) (hs : Shaped ρ) (a0 : A) (ha0t : IsTime q a0)
    (ha0 : IsNow q a0) (tup : Fin (goalArity q.1) → A) (htup : ∀ i, IsGoal q i (tup i))
    (v : α → A) :
    (goalF S).Realize v ↔
      Walk.GoalOK (dat q A (rank q a0) ⟨sG q, tup⟩) (frameOf ρ) (curOf ρ) := by
  simp only [goalF, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_rel₁,
    Formula.realize_iInf, Formula.realize_not, Formula.realize_rel, Term.realize_var,
    Sum.elim_inr, hr.hV, hr.hB, Walk.GoalOK, dat, data, frameOf]
  constructor
  · intro H hc0
    obtain ⟨c, hc, hrc⟩ := (curOf_some hw hs).mp hc0
    have hca : c = a0 := rank_inj hw (hs.2.2 c hc) ha0t hrc
    subst hca
    exact H ![c] hc ha0 tup htup
  · intro H y hc hn z hz
    have hy : y 0 = a0 := hw.2.2.2.2.2.1 _ _ ⟨hn, ha0⟩
    have hzt : z = tup := funext fun i => hw.2.2.2.2.2.2.2.1 i _ _ ⟨hz i, htup i⟩
    subst hzt
    refine H ?_
    rw [curOf_some hw hs]
    exact ⟨y 0, hc, by rw [hy]⟩

/-! ### The change of phase -/

section TransPieces

variable (S' : Syms q L')

/-- The saved frame of `S'` is that of `S`. -/
noncomputable def svEqF : L'.Formula α :=
  frEqF (fun s j => S'.V (.swin s j)) (fun s j => S.V (.swin s j)) (fun s => S'.V (.sfut s))
    (fun s => S.V (.sfut s)) (fun s => S'.V (.spast s)) (fun s => S.V (.spast s))

/-- The frame of `S'` is the saved frame of `S`. -/
noncomputable def frSvF : L'.Formula α :=
  frEqF (fun s j => S'.V (.win s j)) (fun s j => S.V (.swin s j)) (fun s => S'.V (.fut s))
    (fun s => S.V (.sfut s)) (fun s => S'.V (.past s)) (fun s => S.V (.spast s))

/-- The saved frame of `S` is its frame. -/
noncomputable def svFrF : L'.Formula α :=
  frEqF (fun s j => S.V (.swin s j)) (fun s j => S.V (.win s j)) (fun s => S.V (.sfut s))
    (fun s => S.V (.fut s)) (fun s => S.V (.spast s)) (fun s => S.V (.past s))

/-- The accumulator of `S'` adds the first slot of `S` to that of `S`. -/
noncomputable def accSupF : L'.Formula α :=
  Formula.iInf fun s : Sym q.1 => supRelF (S'.V (.acc s)) (S.V (.acc s)) (S.V (.win s 0))

/-- The accumulator of `S'` adds the last slot of `S'` to that of `S`. -/
noncomputable def accSupF' : L'.Formula α :=
  Formula.iInf fun s : Sym q.1 =>
    supRelF (S'.V (.acc s)) (S.V (.acc s)) (S'.V (.win s (Fin.last _)))

/-- The accumulator is empty. -/
noncomputable def accEmptyF : L'.Formula α :=
  Formula.iInf fun s : Sym q.1 => emptyF (S.V (.acc s))

/-- The saved past of `S` is in the accumulator of `S'`. -/
noncomputable def pastLeF : L'.Formula α :=
  Formula.iInf fun s : Sym q.1 => leRelF (S.V (.spast s)) (S'.V (.acc s))

/-- The saved future is in the accumulator. -/
noncomputable def futLeF : L'.Formula α :=
  Formula.iInf fun s : Sym q.1 => leRelF (S.V (.sfut s)) (S.V (.acc s))

/-- The position is the first time point. -/
noncomputable def curMinF : L'.Formula α :=
  Formula.iExs (Fin 1) ((Relations.formula₁ (S.V .cur) (Term.var (Sum.inr 0))) ⊓
    Formula.iAlls (Fin 1) ((Relations.formula₁ (S.B (timeR q)) (Term.var (Sum.inr 0))).imp
      ∼(Relations.formula₂ (S.B (ltR q)) (Term.var (Sum.inr 0))
        (Term.var (Sum.inl (Sum.inr 0))))))

/-- The position of `S'` follows that of `S`. -/
noncomputable def curSuccF : L'.Formula α :=
  Formula.iExs (Fin 2) ((Relations.formula₁ (S.V .cur) (Term.var (Sum.inr 0))) ⊓
    ((Relations.formula₁ (S'.V .cur) (Term.var (Sum.inr 1))) ⊓
      ((Relations.formula₂ (S.B (ltR q)) (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))) ⊓
        Formula.iAlls (Fin 1) ((Relations.formula₁ (S.B (timeR q)) (Term.var (Sum.inr 0))).imp
          ∼((Relations.formula₂ (S.B (ltR q)) (Term.var (Sum.inl (Sum.inr 0)))
              (Term.var (Sum.inr 0))) ⊓
            (Relations.formula₂ (S.B (ltR q)) (Term.var (Sum.inr 0))
              (Term.var (Sum.inl (Sum.inr 1)))))))))

/-- The position is the last time point. -/
noncomputable def curMaxF : L'.Formula α :=
  Formula.iExs (Fin 1) ((Relations.formula₁ (S.V .cur) (Term.var (Sum.inr 0))) ⊓
    Formula.iAlls (Fin 1) ((Relations.formula₁ (S.B (timeR q)) (Term.var (Sum.inr 0))).imp
      ∼(Relations.formula₂ (S.B (ltR q)) (Term.var (Sum.inl (Sum.inr 0)))
        (Term.var (Sum.inr 0)))))

/-- The change of phase, position, saved frame and accumulator. -/
noncomputable def transF : L'.Formula α :=
  (phF S 0 ⊓ (noCurF S' ⊓ (svEqF S S' ⊓ (accSupF S S' ⊓
    (phF S' 0 ⊔ (phF S' 1 ⊓ (frSvF S S' ⊓ pastLeF S S'))))))) ⊔
  ((phF S 1 ⊓ ((phF S' 1 ⊓ noCurF S') ⊔ (phF S' 2 ⊓ curMinF S'))) ⊔
  ((phF S 2 ⊓ ((phF S' 2 ⊓ curSuccF S S') ⊔ (phF S' 3 ⊓ (curMaxF S ⊓ noCurF S')))) ⊔
  ((phF S 3 ⊓ (noCurF S' ⊓ (phF S' 3 ⊔ (phF S' 4 ⊓ (svFrF S' ⊓ (accEmptyF S' ⊓ ∼(mvF S'))))))) ⊔
  (phF S 4 ⊓ (phF S' 4 ⊓ (noCurF S' ⊓ (svEqF S S' ⊓ (accSupF' S S' ⊓ mvF S'))))))))

section Realize

variable {A : Type} [L'.Structure A] [(L q).Structure A] {ρ σ : Asg q A}
  (hr : Reads S A ρ) (hr' : Reads S' A σ) (v : α → A)
include hr hr'

theorem realize_svEqF : (svEqF S S' : L'.Formula α).Realize v ↔ savedOf σ = savedOf ρ :=
  realize_frEqF _ _ _ _ _ _ v _ _ (fun s j x => hr'.hV (.swin s j) x)
    (fun s j x => hr.hV (.swin s j) x) (fun s x => hr'.hV (.sfut s) x)
    (fun s x => hr.hV (.sfut s) x) (fun s x => hr'.hV (.spast s) x)
    (fun s x => hr.hV (.spast s) x)

theorem realize_frSvF : (frSvF S S' : L'.Formula α).Realize v ↔ frameOf σ = savedOf ρ :=
  realize_frEqF _ _ _ _ _ _ v _ _ (fun s j x => hr'.hV (.win s j) x)
    (fun s j x => hr.hV (.swin s j) x) (fun s x => hr'.hV (.fut s) x)
    (fun s x => hr.hV (.sfut s) x) (fun s x => hr'.hV (.past s) x)
    (fun s x => hr.hV (.spast s) x)

theorem realize_accSupF :
    (accSupF S S' : L'.Formula α).Realize v ↔ accOf σ = accOf ρ ⊔ (frameOf ρ).win 0 := by
  simp only [accSupF, Formula.realize_iInf, realize_supRelF, hr.hV, hr'.hV]
  exact ⟨fun h => funext fun a => propext (h a.1 a.2),
    fun h s x => iff_of_eq (congrFun h ⟨s, x⟩)⟩

theorem realize_accSupF' : (accSupF' S S' : L'.Formula α).Realize v ↔
    accOf σ = accOf ρ ⊔ (frameOf σ).win (Fin.last _) := by
  simp only [accSupF', Formula.realize_iInf, realize_supRelF, hr.hV, hr'.hV]
  exact ⟨fun h => funext fun a => propext (h a.1 a.2),
    fun h s x => iff_of_eq (congrFun h ⟨s, x⟩)⟩

theorem realize_pastLeF : (pastLeF S S' : L'.Formula α).Realize v ↔ (savedOf ρ).past ≤ accOf σ := by
  simp only [pastLeF, Formula.realize_iInf, realize_leRelF, hr.hV, hr'.hV]
  exact ⟨fun h a => h a.1 a.2, fun h s x => h ⟨s, x⟩⟩

theorem realize_curSuccF [Finite A] (hw : WF q A) (hs : Shaped ρ) (hs' : Shaped σ) :
    (curSuccF S S' : L'.Formula α).Realize v ↔
      ∃ i, curOf ρ = some i ∧ i + 1 < nT q A ∧ curOf σ = some (i + 1) := by
  simp only [curSuccF, Formula.realize_iExs, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_not, Formula.realize_rel₁, Formula.realize_rel₂,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, hr.hV, hr'.hV, hr.hB]
  constructor
  · rintro ⟨y, h1, h2, h3, h4⟩
    have t1 := hs.2.2 _ h1
    have t2 := hs'.2.2 _ h2
    have hsucc := (rank_succ_iff hw t1 t2).mp ⟨h3, fun c hc hh => h4 ![c] hc hh⟩
    refine ⟨rank q (y 0), (curOf_some hw hs).mpr ⟨_, h1, rfl⟩, ?_,
      (curOf_some hw hs').mpr ⟨_, h2, hsucc⟩⟩
    have := rank_lt_nT hw t2
    omega
  · rintro ⟨i, h1, h2, h3⟩
    obtain ⟨c, hc, hrc⟩ := (curOf_some hw hs).mp h1
    obtain ⟨c', hc', hrc'⟩ := (curOf_some hw hs').mp h3
    have hsucc := (rank_succ_iff hw (hs.2.2 _ hc) (hs'.2.2 _ hc')).mpr (by omega)
    exact ⟨![c, c'], hc, hc', hsucc.1, fun z hz hh => hsucc.2 _ hz hh⟩

end Realize

section Realize1

variable {A : Type} [L'.Structure A] [(L q).Structure A] {ρ : Asg q A}
  (hr : Reads S A ρ) (v : α → A)
include hr

theorem realize_svFrF : (svFrF S : L'.Formula α).Realize v ↔ savedOf ρ = frameOf ρ :=
  realize_frEqF _ _ _ _ _ _ v _ _ (fun s j x => hr.hV (.swin s j) x)
    (fun s j x => hr.hV (.win s j) x) (fun s x => hr.hV (.sfut s) x)
    (fun s x => hr.hV (.fut s) x) (fun s x => hr.hV (.spast s) x)
    (fun s x => hr.hV (.past s) x)

theorem realize_accEmptyF : (accEmptyF S : L'.Formula α).Realize v ↔ accOf ρ = ⊥ := by
  simp only [accEmptyF, Formula.realize_iInf, realize_emptyF, hr.hV]
  constructor
  · intro h; funext a; exact propext ⟨fun h' => h a.1 a.2 h', fun h' => h'.elim⟩
  · intro h s x hx; exact (congrFun h ⟨s, x⟩ ▸ hx : (⊥ : At q.1 A → Prop) ⟨s, x⟩)

theorem realize_futLeF : (futLeF S : L'.Formula α).Realize v ↔ (savedOf ρ).fut ≤ accOf ρ := by
  simp only [futLeF, Formula.realize_iInf, realize_leRelF, hr.hV]
  exact ⟨fun h a => h a.1 a.2, fun h s x => h ⟨s, x⟩⟩

theorem realize_noCurF' : (noCurF S : L'.Formula α).Realize v ↔ curOf ρ = none :=
  (realize_noCurF S hr v).trans curOf_none.symm

theorem realize_curMinF [Finite A] (hw : WF q A) (hs : Shaped ρ) :
    (curMinF S : L'.Formula α).Realize v ↔ curOf ρ = some 0 := by
  simp only [curMinF, Formula.realize_iExs, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_not, Formula.realize_rel₁, Formula.realize_rel₂,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, hr.hV, hr.hB]
  rw [curOf_some hw hs]
  constructor
  · rintro ⟨y, h1, h2⟩
    exact ⟨y 0, h1, (rank_zero_iff hw (hs.2.2 _ h1)).mp fun c hc hh => h2 ![c] hc hh⟩
  · rintro ⟨c, hc, h0⟩
    exact ⟨![c], hc, fun z hz hh => (rank_zero_iff hw (hs.2.2 _ hc)).mpr h0 _ hz hh⟩

theorem realize_curMaxF [Finite A] (hw : WF q A) (hs : Shaped ρ) :
    (curMaxF S : L'.Formula α).Realize v ↔ ∃ i, curOf ρ = some i ∧ i + 1 = nT q A := by
  simp only [curMaxF, Formula.realize_iExs, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_not, Formula.realize_rel₁, Formula.realize_rel₂,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, hr.hV, hr.hB]
  constructor
  · rintro ⟨y, h1, h2⟩
    exact ⟨_, (curOf_some hw hs).mpr ⟨_, h1, rfl⟩,
      (rank_max_iff hw (hs.2.2 _ h1)).mp fun c hc hh => h2 ![c] hc hh⟩
  · rintro ⟨i, h1, h2⟩
    obtain ⟨c, hc, rfl⟩ := (curOf_some hw hs).mp h1
    exact ⟨![c], hc, fun z hz hh => (rank_max_iff hw (hs.2.2 _ hc)).mpr h2 _ hz hh⟩

end Realize1

theorem realize_transF {A : Type} [L'.Structure A] [(L q).Structure A] [Finite A]
    {ρ σ : Asg q A} (hr : Reads S A ρ) (hr' : Reads S' A σ) (hw : WF q A) (hs : Shaped ρ)
    (hs' : Shaped σ) (ℓ : ℕ) (g : At q.1 A) (v : α → A) :
    (transF S S' : L'.Formula α).Realize v ↔ Walk.Trans (dat q A ℓ g) (absSt ρ) (absSt σ) := by
  have p1 : ∀ ph, (absSt ρ).ph = ph ↔ PhF ρ (phIdx ph) := fun ph => phOf_eq hs
  have p2 : ∀ ph, (absSt σ).ph = ph ↔ PhF σ (phIdx ph) := fun ph => phOf_eq hs'
  simp only [transF, Formula.realize_sup, Formula.realize_inf, Formula.realize_not,
    realize_phF S hr, realize_phF S' hr', realize_noCurF' S' hr', realize_svEqF S S' hr hr',
    realize_accSupF S S' hr hr', realize_frSvF S S' hr hr', realize_pastLeF S S' hr hr',
    realize_curMinF S' hr' v hw hs', realize_curSuccF S S' hr hr' v hw hs hs',
    realize_curMaxF S hr v hw hs, realize_svFrF S' hr', realize_accEmptyF S' hr',
    realize_mvF S' hr', realize_accSupF' S S' hr hr', Walk.Trans, p1, p2, phIdx]
  simp only [absSt, dat, data]
  refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr ?_ (or_congr Iff.rfl Iff.rfl)))
  constructor
  · rintro ⟨h1, ⟨h2, i, hi, hn, hc⟩ | ⟨h2, ⟨i, hi, hn⟩, hc⟩⟩
    · exact ⟨h1, i, hi, Or.inl ⟨h2, hn, hc⟩⟩
    · exact ⟨h1, i, hi, Or.inr ⟨h2, hn, hc⟩⟩
  · rintro ⟨h1, i, hi, ⟨h2, hn, hc⟩ | ⟨h2, hn, hc⟩⟩
    · exact ⟨h1, Or.inl ⟨h2, i, hi, hn, hc⟩⟩
    · exact ⟨h1, Or.inr ⟨h2, ⟨i, hi, hn⟩, hc⟩⟩

end TransPieces

/-! ### Start, accept, step -/

/-- The window holds no EDB atom and its IDB atoms are over the active domain. -/
noncomputable def windowsF : L'.Formula α :=
  Formula.iInf fun s : Sym q.1 => Formula.iInf fun j : Fin (Wd q + 1) =>
    if s.1.1 ∉ q.1.idb then emptyF (S.V (.win s j))
    else Formula.iAlls (Fin s.1.2)
      ((Relations.formula (S.V (.win s j)) fun k => Term.var (Sum.inr k)).imp
        (Formula.iInf fun k : Fin s.1.2 => domF S (Sum.inr k)))

/-- The starting states. -/
noncomputable def srcF : L'.Formula α :=
  phF S 0 ⊓ (svFrF S ⊓ (accEmptyF S ⊓ (noCurF S ⊓ (checkF S ⊓ (windowsF S ⊓ shapedF S)))))

/-- The accepting states. -/
noncomputable def tgtF : L'.Formula α :=
  phF S 4 ⊓ (mvF S ⊓ (svFrF S ⊓ (futLeF S ⊓ shapedF S)))

/-- A step. -/
noncomputable def stepF (S' : Syms q L') : L'.Formula α :=
  shapedF S ⊓ (shapedF S' ⊓ (shiftF S S' ⊓ (enterF S' ⊓ (checkF S' ⊓ (goalF S' ⊓ transF S S')))))

section RealizeStates

variable {A : Type} [L'.Structure A] [(L q).Structure A] [Finite A] (hw : WF q A)
include hw

theorem realize_windowsF {ρ : Asg q A} (hr : Reads S A ρ) (ℓ : ℕ) (g : At q.1 A) (v : α → A) :
    (windowsF S).Realize v ↔ ∀ j a, ((dat q A ℓ g).IsE a → ¬ (frameOf ρ).win j a) ∧
      (¬ (dat q A ℓ g).IsE a → (frameOf ρ).win j a → (dat q A ℓ g).Allowed a) := by
  have key : ∀ (s : Sym q.1) (j : Fin (Wd q + 1)), ((if s.1.1 ∉ q.1.idb then emptyF (S.V (.win s j))
      else Formula.iAlls (Fin s.1.2)
        ((Relations.formula (S.V (.win s j)) fun k => Term.var (Sum.inr k)).imp
          (Formula.iInf fun k : Fin s.1.2 => domF S (Sum.inr k))) : L'.Formula α).Realize v ↔
      ∀ x, (s.1.1 ∉ q.1.idb → ¬ ρ (.win s j) x) ∧
        (s.1.1 ∈ q.1.idb → ρ (.win s j) x → ∀ k, (absTDB q A).dom (x k))) := by
    intro s j
    by_cases h : s.1.1 ∈ q.1.idb
    · rw [if_neg (not_not.mpr h)]
      simp only [Formula.realize_iAlls, Formula.realize_imp, Formula.realize_rel,
        Formula.realize_iInf, Term.realize_var, Sum.elim_inr, hr.hV, realize_domF S hr]
      exact ⟨fun H x => ⟨fun h' => absurd h h', fun _ hx k => H x hx k⟩,
        fun H x hx k => (H x).2 h hx k⟩
    · rw [if_pos h]
      simp only [realize_emptyF, hr.hV]
      exact ⟨fun H x => ⟨fun _ => H x, fun h' => absurd h' h⟩, fun H x => (H x).1 h⟩
  simp only [windowsF, Formula.realize_iInf, key]
  constructor
  · intro H j a
    exact ⟨fun ha => (H a.1 j a.2).1 ha, fun ha hx => (H a.1 j a.2).2 (by simpa [dat, data] using ha) hx⟩
  · intro H s j x
    exact ⟨fun h => (H j ⟨s, x⟩).1 h, fun h hx => (H j ⟨s, x⟩).2 (by simpa [dat, data] using h) hx⟩

theorem realize_srcF {ρ : Asg q A} (hr : Reads S A ρ) (ℓ : ℕ) (g : At q.1 A) (v : α → A) :
    (srcF S).Realize v ↔ Shaped ρ ∧ Walk.Src (dat q A ℓ g) (absSt ρ) := by
  simp only [srcF, Formula.realize_inf, realize_phF S hr, realize_svFrF S hr,
    realize_accEmptyF S hr, realize_noCurF' S hr, realize_checkF S hr,
    realize_windowsF S hw hr ℓ g, realize_shapedF S hr, Walk.Src, absSt]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h7, (phOf_eq h7).mpr h1, h2, h3, h4, h5, h6⟩
  · rintro ⟨h7, h1, h2, h3, h4, h5, h6⟩
    exact ⟨(phOf_eq h7).mp h1, h2, h3, h4, h5, h6, h7⟩

theorem realize_tgtF {ρ : Asg q A} (hr : Reads S A ρ) (v : α → A) :
    (tgtF S).Realize v ↔ Shaped ρ ∧ Walk.Tgt (absSt ρ) := by
  simp only [tgtF, Formula.realize_inf, realize_phF S hr, realize_mvF S hr,
    realize_svFrF S hr, realize_futLeF S hr, realize_shapedF S hr, Walk.Tgt, absSt]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h5, (phOf_eq h5).mpr h1, h2, h3.symm, h4⟩
  · rintro ⟨h5, h1, h2, h3, h4⟩
    exact ⟨(phOf_eq h5).mp h1, h2, h3.symm, h4, h5⟩

theorem realize_stepF (S' : Syms q L') {ρ σ : Asg q A} (hr : Reads S A ρ) (hr' : Reads S' A σ)
    (a0 : A) (ha0t : IsTime q a0) (ha0 : IsNow q a0) (tup : Fin (goalArity q.1) → A)
    (htup : ∀ i, IsGoal q i (tup i)) (v : α → A) :
    (stepF S S').Realize v ↔ Shaped ρ ∧ Shaped σ ∧
      Walk.Step (dat q A (rank q a0) ⟨sG q, tup⟩) (absSt ρ) (absSt σ) := by
  simp only [stepF, Formula.realize_inf, realize_shapedF S hr, realize_shapedF S' hr']
  constructor
  · rintro ⟨hs, hs', h1, h2, h3, h4, h5⟩
    exact ⟨hs, hs', (realize_shiftF S S' hr hr' v).mp h1, (realize_enterF S' hr' hw hs' _ _ v).mp h2,
      (realize_checkF S' hr' v).mp h3, (realize_goalF S' hr' hw hs' a0 ha0t ha0 tup htup v).mp h4,
      (realize_transF S S' hr hr' hw hs hs' _ _ v).mp h5⟩
  · rintro ⟨hs, hs', h1, h2, h3, h4, h5⟩
    exact ⟨hs, hs', (realize_shiftF S S' hr hr' v).mpr h1,
      (realize_enterF S' hr' hw hs' _ _ v).mpr h2, (realize_checkF S' hr' v).mpr h3,
      (realize_goalF S' hr' hw hs' a0 ha0t ha0 tup htup v).mpr h4,
      (realize_transF S S' hr hr' hw hs hs' _ _ v).mpr h5⟩

end RealizeStates

end Mem
