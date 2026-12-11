import Proof.Red.Interp

/-!
# The reduction to hyperflows: what the interpreted relations mean
-/

set_option linter.unusedSectionVars false

namespace Proof.Red

open FirstOrder Language Structure DescriptiveComplexity Problem

variable {q : Param} {A : Type} [(Spec.L q).Structure A] [LinearOrder A]

/-! ### Semantic counterparts of the builders -/

/-- The coordinates of `x` from `m` on are the least element. -/
def Canon (x : Fin (dimq q) → A) (m : ℕ) : Prop := ∀ c : Fin (dimq q), m ≤ c.val → ∀ y, x c ≤ y

/-- `z` is in the active domain. -/
def InDomA (z : A) : Prop :=
  ∃ (P : Pred) (h : Spec.IsEdb q P) (ys : Fin P.arity → A) (j : Fin P.arity),
    RelMap (L := Spec.L q) (Spec.Sym.db P h) ys ∧ ys j = z

/-- `x` is a hyperedge of the rule `i`. -/
def ValidA (i : Fin q.query.prog.length) (x : Fin (dimq q) → A) : Prop :=
  Canon x (nvar i) ∧ (∀ c : Fin (dimq q), c.val < nvar i → InDomA (q := q) (x c)) ∧
    ∀ (j : Fin (ruleOf i).body.length) (h : Spec.IsEdb q ((ruleOf i).body.get j).pred),
      RelMap (L := Spec.L q) (Spec.Sym.db _ h) (atomCoords (ruleOf i) ((ruleOf i).body.get j) x _)

/-- The point `y` has as coordinates the instantiated arguments of `a`. -/
def MatchA (σ : Rule) (a : RAtom) (x y : Fin (dimq q) → A) : Prop :=
  ∀ t : Fin (dimq q), t.val < a.args.length → y t = x (ix (vix σ (a.args.getD t 0)))

/-- The semantic guard. -/
def GuardA (q : Param) (A : Type) [(Spec.L q).Structure A] : Prop :=
  Spec.WF q A ∧ (∀ a : A, ¬ Spec.Foreign q a) ∧
  (∃ t : Fin q.query.ans.arity → A, RelMap (L := Spec.L q) Spec.Sym.ans t ∧
    ∀ s, RelMap (L := Spec.L q) Spec.Sym.ans s → s = t) ∧
  (∀ t : Fin q.query.ans.arity → A, RelMap (L := Spec.L q) Spec.Sym.ans t →
    ∀ s, InDomA (q := q) (t s)) ∧
  (∀ (P : Pred) (h : Spec.IsEdb q P) (e : A) (c : Fin P.arity → A),
    RelMap (L := Spec.L q) (Spec.Sym.bag P h) (Fin.cons e c) →
      RelMap (L := Spec.L q) (Spec.Sym.db P h) c ∧ (∃ b, Spec.Bit q e b) ∧
      ∀ e', RelMap (L := Spec.L q) (Spec.Sym.bag P h) (Fin.cons e' c) →
        ∀ b, Spec.Bit q e b ↔ Spec.Bit q e' b)

/-! ### Realization of the builders -/

section RealizeB

variable {α : Type} {v : α → A}

theorem realize_dbAtF (P : Pred) (h : Spec.IsEdb q P) (xs : Fin P.arity → α) :
    (dbAtF P h xs).Realize v ↔ RelMap (L := Spec.L q) (Spec.Sym.db P h) (v ∘ xs) :=
  realize_symF _ _

theorem realize_bagAtF (P : Pred) (h : Spec.IsEdb q P) (e : α) (xs : Fin P.arity → α) :
    (bagAtF P h e xs).Realize v ↔
      RelMap (L := Spec.L q) (Spec.Sym.bag P h) (Fin.cons (v e) (v ∘ xs)) := by
  rw [bagAtF, realize_symF]
  have : v ∘ (Fin.cons e xs : Fin (P.arity + 1) → α) = Fin.cons (v e) (v ∘ xs) := by
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [this]

theorem realize_ansAtF (xs : Fin q.query.ans.arity → α) :
    (ansAtF xs).Realize v ↔ RelMap (L := Spec.L q) Spec.Sym.ans (v ∘ xs) :=
  realize_symF _ _

/-- Membership in `edbL`. -/
theorem mem_edbL {P : Pred} : P ∈ edbL q ↔ Spec.IsEdb q P := by
  simp [edbL, Spec.mem_edbList]

theorem realize_inDomF (z : α) : (inDomF (q := q) z).Realize v ↔ InDomA (q := q) (v z) := by
  simp only [inDomF, Formula.realize_iSup, Formula.realize_iExs, Formula.realize_inf,
    realize_dbAtF, realize_eqF, Sum.elim_inr, Sum.elim_inl]
  constructor
  · rintro ⟨k, j, ys, hdb, hj⟩
    exact ⟨_, _, ys, j, by simpa [Function.comp_def] using hdb, hj⟩
  · rintro ⟨P, hP, ys, j, hdb, hj⟩
    obtain ⟨k, hk⟩ := List.get_of_mem (mem_edbL.mpr hP)
    subst hk
    exact ⟨k, j, ys, by simpa [Function.comp_def] using hdb, hj⟩

theorem realize_validF (i : Fin q.query.prog.length) (x : Fin (dimq q) → α) :
    (validF i x).Realize v ↔ ValidA i (v ∘ x) := by
  simp only [validF, ValidA, Formula.realize_inf, Formula.realize_iInf, realize_canonF, Canon,
    Function.comp_apply]
  refine and_congr Iff.rfl (and_congr (forall_congr' fun c => ?_) (forall_congr' fun j => ?_))
  · split_ifs with h
    · simp [h, realize_inDomF]
    · simp [h]
  · split_ifs with h
    · rw [realize_dbAtF]
      simp only [h, forall_true_left]
      rfl
    · simp only [Formula.realize_top, true_iff]
      exact fun h' => absurd h' h

theorem realize_matchF (σ : Rule) (a : RAtom) (x y : Fin (dimq q) → α) :
    (matchF (q := q) σ a x y).Realize v ↔ MatchA σ a (v ∘ x) (v ∘ y) := by
  simp only [matchF, MatchA, Formula.realize_iInf, Function.comp_apply]
  refine forall_congr' fun t => ?_
  split_ifs with h
  · simp [h]
  · simp [h]

theorem realize_wfLiftF : (wfLiftF (q := q) (α := α)).Realize v ↔ Spec.WF q A := by
  rw [wfLiftF, Formula.realize_relabel]
  rw [← Spec.realize_wfSentence]
  have := LHom.realize_onSentence (L' := Lq q) (M := A) (LHom.sumInl : Spec.L q →ᴸ Lq q)
    (Spec.wfSentence q)
  rw [← this, Sentence.Realize]
  have : (v ∘ Empty.elim : Empty → A) = default := funext fun e => e.elim
  rw [this]

theorem realize_guardF : (guardF (q := q) (α := α)).Realize v ↔ GuardA q A := by
  simp only [guardF, GuardA, Formula.realize_inf, realize_wfLiftF]
  refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · simp [noForeignF]
    exact ⟨fun h a => h (fun _ => a), fun h i => h (i ())⟩
  · simp only [ansOneF, Formula.realize_iExs, Formula.realize_inf, realize_ansAtF,
      Formula.realize_iAlls, Formula.realize_imp, Formula.realize_iInf, realize_eqF]
    constructor
    · rintro ⟨t, ht, hu⟩
      refine ⟨t, by simpa [Function.comp_def] using ht, fun s hs => ?_⟩
      funext i
      exact hu s (by simpa [Function.comp_def] using hs) i
    · rintro ⟨t, ht, hu⟩
      refine ⟨t, by simpa [Function.comp_def] using ht, fun s hs i => ?_⟩
      have := hu s (by simpa [Function.comp_def] using hs)
      simp [this]
  · simp only [ansDomF, Formula.realize_iAlls, Formula.realize_imp, realize_ansAtF,
      Formula.realize_iInf, realize_inDomF]
    constructor
    · intro h t ht s
      simpa using h t (by simpa [Function.comp_def] using ht) s
    · intro h t ht s
      simpa using h t (by simpa [Function.comp_def] using ht) s
  · simp only [bagOKF, Formula.realize_iInf, Formula.realize_iAlls, Formula.realize_imp,
      Formula.realize_inf, Formula.realize_iExs, Formula.realize_iff, realize_bagAtF,
      realize_dbAtF, realize_bitF, Sum.elim_inl, Sum.elim_inr]
    constructor
    · intro h P hP e c hb
      obtain ⟨k, hk⟩ := List.get_of_mem (mem_edbL.mpr hP)
      subst hk
      have h1 := h k (Fin.cons e c)
      simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_def] at h1
      obtain ⟨hdb, ⟨b, hbit⟩, hfun⟩ := h1 (by simpa [Function.comp_def] using hb)
      refine ⟨by simpa [Function.comp_def] using hdb, ⟨b (), hbit⟩, fun e' he' b' => ?_⟩
      exact hfun (fun _ => e') (by simpa [Function.comp_def] using he') (fun _ => b')
    · intro h k w hb
      have hw : w = Fin.cons (w 0) (fun s => w s.succ) := by
        funext i; refine Fin.cases rfl (fun j => rfl) i
      rw [hw] at hb
      have hb' : RelMap (L := Spec.L q) (Spec.Sym.bag _ (edbL_get_isEdb k))
          (Fin.cons (w 0) (fun s => w s.succ)) := by simpa [Function.comp_def] using hb
      obtain ⟨hdb, ⟨b, hbit⟩, hfun⟩ := h _ _ (w 0) (fun s => w s.succ) hb'
      refine ⟨by simpa [Function.comp_def] using hdb, ⟨fun _ => b, hbit⟩, fun e' he' b' => ?_⟩
      exact hfun (e' ()) (by simpa [Function.comp_def] using he') (b' ())

end RealizeB

end Proof.Red

/-! ### The interpreted relations -/

namespace Proof.Red

open FirstOrder Language Structure DescriptiveComplexity Problem

variable {q : Param} {A : Type} [(Spec.L q).Structure A] [LinearOrder A]

/-- The universe of the interpreted structure. -/
abbrev MA (q : Param) (A : Type) [(Spec.L q).Structure A] [LinearOrder A] : Type :=
  (interp q).Map A

@[simp] theorem val_co {n : ℕ} (f : Fin n → MA q A) (a : Fin n) :
    (fun p : Fin n × Fin (dimq q) => (f p.1).2 p.2) ∘ co a = (f a).2 := rfl

theorem vals2 (a b : MA q A) : (fun p : Fin 2 × Fin (dimq q) => ((![a, b] : Fin 2 → MA q A) p.1).2 p.2) ∘ co 0 = a.2 := by
  funext c; rfl

theorem vals2' (a b : MA q A) : (fun p : Fin 2 × Fin (dimq q) => ((![a, b] : Fin 2 → MA q A) p.1).2 p.2) ∘ co 1 = b.2 := by
  funext c; rfl

theorem hfSrc_iff (a b : MA q A) :
    Proof.HFSrc a b ↔ ∃ i k, a.1 = .edge i ∧ b.1 = .node k ∧
      (idbL q).get k = (ruleOf i).head.pred ∧ ValidA i a.2 ∧
      Canon b.2 ((idbL q).get k).arity ∧ MatchA (ruleOf i) (ruleOf i).head a.2 b.2 := by
  obtain ⟨t0, x⟩ := a
  obtain ⟨t1, y⟩ := b
  show (srcForm ![t0, t1]).Realize _ ↔ _
  cases t0 <;> cases t1 <;> simp only [srcForm, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] <;> (try split_ifs) <;>
    simp_all [realize_validF, realize_matchF, Canon, val_co]


theorem exists_unit_fun {X : Type} {P : X → Prop} : (∃ f : Unit → X, P (f ())) ↔ ∃ a, P a :=
  ⟨fun ⟨f, h⟩ => ⟨f (), h⟩, fun ⟨a, h⟩ => ⟨fun _ => a, h⟩⟩

theorem hfPe_iff (a b : MA q A) :
    Proof.HFPe a b ↔ ∃ i j, a.1 = .port i j ∧ b.1 = .edge i ∧ j.val < (ruleOf i).body.length ∧
      ValidA i b.2 ∧ a.2 = b.2 := by
  obtain ⟨t0, x⟩ := a
  obtain ⟨t1, y⟩ := b
  show (peForm ![t0, t1]).Realize _ ↔ _
  cases t0 <;> cases t1 <;> simp only [peForm, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    try simp
  case port.edge i j i' =>
    by_cases h : i = i' ∧ j.val < (ruleOf i).body.length
    · rw [if_pos h]
      obtain ⟨rfl, hj⟩ := h
      simp [realize_validF, val_co, funext_iff, hj]
    · rw [if_neg h]
      simp only [Formula.realize_bot, false_iff, not_and]
      intro h1 h2 _ _
      exact h ⟨h1.symm, h1 ▸ h2⟩

theorem hfPt_iff (a b : MA q A) :
    Proof.HFPt a b ↔
      (∃ i j k, ∃ h : j.val < (ruleOf i).body.length, a.1 = .port i j ∧ b.1 = .node k ∧
        idb q.query.prog ((ruleOf i).body.get ⟨j, h⟩).pred ∧
        (idbL q).get k = ((ruleOf i).body.get ⟨j, h⟩).pred ∧ ValidA i a.2 ∧
        Canon b.2 ((idbL q).get k).arity ∧
        MatchA (ruleOf i) ((ruleOf i).body.get ⟨j, h⟩) a.2 b.2) ∨
      (∃ k, a.1 = .root ∧ b.1 = .node k ∧ (idbL q).get k = q.query.ans ∧ Canon a.2 0 ∧
        GuardA q A ∧ Canon b.2 q.query.ans.arity ∧
        RelMap (L := Spec.L q) Spec.Sym.ans (fun s => b.2 (ix s))) := by
  obtain ⟨t0, x⟩ := a
  obtain ⟨t1, y⟩ := b
  show (ptForm ![t0, t1]).Realize _ ↔ _
  cases t0 <;> cases t1 <;> simp only [ptForm, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] <;> (try split_ifs) <;>
    simp_all [realize_validF, realize_matchF, realize_guardF, realize_ansAtF, Canon, val_co,
      Function.comp_def]

theorem hfLf_iff (a b : MA q A) :
    Proof.HFLf a b ↔
      ∃ i j k, ∃ h : j.val < (ruleOf i).body.length, a.1 = .port i j ∧ b.1 = .fact k ∧
        ¬ idb q.query.prog ((ruleOf i).body.get ⟨j, h⟩).pred ∧
        (edbL q).get k = ((ruleOf i).body.get ⟨j, h⟩).pred ∧ ValidA i a.2 ∧
        Canon b.2 ((edbL q).get k).arity ∧
        MatchA (ruleOf i) ((ruleOf i).body.get ⟨j, h⟩) a.2 b.2 := by
  obtain ⟨t0, x⟩ := a
  obtain ⟨t1, y⟩ := b
  show (lfForm ![t0, t1]).Realize _ ↔ _
  cases t0 <;> cases t1 <;> simp only [lfForm, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] <;> (try split_ifs) <;>
    simp_all [realize_validF, realize_matchF, Canon, val_co]
  all_goals aesop

theorem hfOne_iff (a : MA q A) :
    Proof.HFOne a ↔ a.1 = .root ∧ Canon a.2 0 ∧ GuardA q A := by
  obtain ⟨t0, x⟩ := a
  show (oneForm ![t0]).Realize _ ↔ _
  cases t0 <;> simp [oneForm, realize_guardF, Canon, val_co]

theorem hfPosn_iff (a : MA q A) :
    Proof.HFPosn a ↔ (a.1 = .posLow ∧ Spec.Posn q (a.2 (ix 0)) ∧ Canon a.2 1) ∨
      a.1 = .posHigh := by
  obtain ⟨t0, x⟩ := a
  show (posnForm ![t0]).Realize _ ↔ _
  cases t0 <;> simp [posnForm, Canon, val_co]

theorem hfBit_iff (a b : MA q A) :
    Proof.HFBit a b ↔ ∃ k, a.1 = .fact k ∧ b.1 = .posLow ∧
      Canon a.2 ((edbL q).get k).arity ∧ Canon b.2 1 ∧ Spec.Posn q (b.2 (ix 0)) ∧
      ∃ e, RelMap (L := Spec.L q) (Spec.Sym.bag _ (edbL_get_isEdb k))
        (Fin.cons e (fun s => a.2 (ix s))) ∧ Spec.Bit q e (b.2 (ix 0)) := by
  obtain ⟨t0, x⟩ := a
  obtain ⟨t1, y⟩ := b
  show (bitForm ![t0, t1]).Realize _ ↔ _
  cases t0 <;> cases t1 <;> simp [bitForm, realize_bagAtF, Canon, Function.comp_def]
  intro _ _ _
  constructor <;> rintro ⟨w, h1, h2⟩
  exacts [⟨w (), h1, h2⟩, ⟨fun _ => w, h1, h2⟩]

theorem hfOrd_iff (a b : MA q A) :
    Proof.HFOrd a b ↔ a.1.idx < b.1.idx ∨ (a.1 = b.1 ∧ lexTup (le' (q := q)) a.2 b.2) := by
  obtain ⟨t0, x⟩ := a
  obtain ⟨t1, y⟩ := b
  show (ordForm ![t0, t1]).Realize _ ↔ _
  simp only [ordForm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  by_cases h1 : t0.idx < t1.idx
  · simp [h1]
  · by_cases h2 : t0 = t1
    · subst h2
      simp [realize_lexF, val_co]
    · simp [h1, h2]

end Proof.Red
