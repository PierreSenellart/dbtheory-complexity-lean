import Proof.Hard.ProgPath

/-!
# The string program of the hardness reduction
-/

set_option linter.unusedSimpArgs false

namespace Hard

open FirstOrder Language Structure DescriptiveComplexity StrProg StrProg.Prog

variable {A : Type} [L0.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-! ### Bodies of class loops -/

/-- If the bodies emit `G κ`, the loop emits `cls.flatMap G`. -/
theorem eval_forClsT_of {n : ℕ} {bK : P (n + 1)} {bE0 bE1 : P (n + 2)} {bX : P (n + 1)}
    {v : Fin n → A} (G : Cls A → List Spec.Tok)
    (hK : ∀ c, eval (sorted A) bK (Fin.snoc v c) = G (.K c))
    (hE0 : ∀ c x, eval (sorted A) bE0 (Fin.snoc (Fin.snoc v c) x) = G (.E false c x))
    (hE1 : ∀ c x, eval (sorted A) bE1 (Fin.snoc (Fin.snoc v c) x) = G (.E true c x))
    (hX : ∀ x, eval (sorted A) bX (Fin.snoc v x) = G (.X x)) :
    eval (sorted A) (forClsT bK bE0 bE1 bX) v = (qdata A).cls.flatMap G := by
  rw [forClsT, eval_forCls]
  congr 1; funext κ
  cases κ with
  | K c => simp [clsBody, hK]
  | E b c x => cases b <;> simp [clsBody, hE0, hE1]
  | X x => simp [clsBody, hX]

/-! ### Digit programs of the names -/

/-- Variables of a class body at level `m + 1`. -/
abbrev v1 (m : ℕ) : Fin (m + 1) := Fin.last m
/-- Variables of a class body at level `m + 2`. -/
abbrev w1 (m : ℕ) : Fin (m + 2) := (Fin.last m).castSucc
abbrev w2 (m : ℕ) : Fin (m + 2) := Fin.last (m + 1)

def dU2 {n : ℕ} (j : ℕ) (i : Fin n) : DP n := dCat (dConst (un j)) (dVar i)
def dU3 {n : ℕ} (j : ℕ) (i i' : Fin n) : DP n := dCat (dConst (un j)) (dCat (dVar i) (dVar i'))

theorem dU2_sem {n : ℕ} (j : ℕ) (i : Fin n) :
    DSem (A := A) (dU2 j i) fun v => un j ++ un (rk (v i)) :=
  dCat_sem (dConst_sem _) (dVar_sem i)

theorem dU3_sem {n : ℕ} (j : ℕ) (i i' : Fin n) :
    DSem (A := A) (dU3 j i i') fun v => un j ++ un (rk (v i)) ++ un (rk (v i')) := by
  have := dCat_sem (A := A) (dConst_sem (n := n) (un j)) (dCat_sem (dVar_sem i) (dVar_sem i'))
  intro k c v
  rw [show dU3 j i i' k c = dCat (dConst (un j)) (dCat (dVar i) (dVar i')) k c from rfl, this k c v]
  simp only [List.append_assoc]

/-! ### The query block -/

/-- `S(1, 1)`. -/
noncomputable def qAtom {n : ℕ} (s : DP n) : P n := atom2 .query s (dConst []) (dConst [])

noncomputable def qBlock : P 0 :=
  seqs [.emit (.head .query), qAtom (dConst (un 0)),
    forClsT (qAtom (dU2 3 (v1 0))) (qAtom (dU3 4 (w1 0) (w2 0))) (qAtom (dU3 5 (w1 0) (w2 0)))
      (.seq (qAtom (dU2 1 (v1 0))) (qAtom (dU2 2 (v1 0))))]

theorem nm_nil : nm [] = 1 := rfl

@[simp] theorem snoc_zero (v : Fin 0 → A) (c : A) : Fin.snoc (α := fun _ => A) v c 0 = c := rfl
@[simp] theorem snoc_one (v : Fin 1 → A) (c : A) : Fin.snoc (α := fun _ => A) v c 1 = c := rfl
@[simp] theorem snoc_two (v : Fin 2 → A) (c : A) : Fin.snoc (α := fun _ => A) v c 2 = c := rfl
@[simp] theorem snoc_three (v : Fin 3 → A) (c : A) : Fin.snoc (α := fun _ => A) v c 3 = c := rfl
@[simp] theorem snoc_four (v : Fin 4 → A) (c : A) : Fin.snoc (α := fun _ => A) v c 4 = c := rfl

theorem eval_qBlock (v : Fin 0 → A) :
    eval (sorted A) qBlock v = Spec.blockToks .query ([], (qdata A).qmax.body) := by
  have hq : ∀ {n : ℕ} {s : DP n} {f : (Fin n → A) → List Bool}, DSem s f → ∀ w,
      eval (sorted A) (qAtom s) w = Spec.atomToks .query (nm (f w), [1, 1]) := by
    intro n s f hs w
    rw [qAtom, eval_atom2 hs (dConst_sem _) (dConst_sem _)]; rfl
  have hcls : eval (sorted A) (forClsT (qAtom (dU2 3 (v1 0))) (qAtom (dU3 4 (w1 0) (w2 0)))
      (qAtom (dU3 5 (w1 0) (w2 0))) (.seq (qAtom (dU2 1 (v1 0))) (qAtom (dU2 2 (v1 0))))) v =
      (qdata A).cls.flatMap fun κ =>
        ((qdata A).symsOf κ).flatMap fun s => Spec.atomToks .query (s, [1, 1]) := by
    apply eval_forClsT_of
    · intro c; rw [hq (dU2_sem _ _)]; simp [QData.symsOf, QData.sK, qdata]
    · intro c x; rw [hq (dU3_sem _ _ _)]; simp [QData.symsOf, QData.sE, qdata]
    · intro c x; rw [hq (dU3_sem _ _ _)]; simp [QData.symsOf, QData.sE, qdata]
    · intro x; rw [eval_seq, hq (dU2_sem _ _), hq (dU2_sem _ _)]
      simp [QData.symsOf, QData.sT, QData.sF, qdata]
  simp only [qBlock, eval_seqs, List.flatMap_cons, List.flatMap_nil, List.append_nil, eval_emit,
    hq (dConst_sem _), hcls, Spec.blockToks, List.flatMap_nil, List.nil_append, QData.qmax,
    List.map_cons, List.flatMap_map, List.flatMap_assoc, List.cons_append, List.singleton_append]
  rfl

/-! ### The positive example -/

noncomputable def posBlock : P 0 :=
  seqs [.emit (.head .pos),
    forClsT (atom2 .pos (dU2 3 (v1 0)) (dU2 3 (v1 0)) (dConst (un 0)))
      (atom2 .pos (dU3 4 (w1 0) (w2 0)) (dU2 3 (w1 0)) (dU2 1 (w2 0)))
      (atom2 .pos (dU3 5 (w1 0) (w2 0)) (dU2 3 (w1 0)) (dU2 2 (w2 0)))
      (.seq (atom2 .pos (dU2 1 (v1 0)) (dU2 1 (v1 0)) (dConst (un 0)))
        (atom2 .pos (dU2 2 (v1 0)) (dU2 1 (v1 0)) (dConst (un 0)))),
    pathCls1 .pos]

theorem eval_posBlock (v : Fin 0 → A) :
    eval (sorted A) posBlock v = Spec.blockToks .pos ([], (qdata A).posEx.facts) := by
  have hcls : eval (sorted A) (forClsT (atom2 .pos (dU2 3 (v1 0)) (dU2 3 (v1 0)) (dConst (un 0)))
      (atom2 .pos (dU3 4 (w1 0) (w2 0)) (dU2 3 (w1 0)) (dU2 1 (w2 0)))
      (atom2 .pos (dU3 5 (w1 0) (w2 0)) (dU2 3 (w1 0)) (dU2 2 (w2 0)))
      (.seq (atom2 .pos (dU2 1 (v1 0)) (dU2 1 (v1 0)) (dConst (un 0)))
        (atom2 .pos (dU2 2 (v1 0)) (dU2 1 (v1 0)) (dConst (un 0))))) v =
      (qdata A).cls.flatMap fun κ => ((qdata A).pf κ).flatMap (Spec.atomToks .pos) := by
    apply eval_forClsT_of
    · intro c
      rw [eval_atom2 (dU2_sem _ _) (dU2_sem _ _) (dConst_sem _)]
      simp [QData.pf, QData.sK, QData.pU, pK, qdata]
    · intro c x
      rw [eval_atom2 (dU3_sem _ _ _) (dU2_sem _ _) (dU2_sem _ _)]
      simp [QData.pf, QData.sE, QData.pU, QData.pZ, qdata]
    · intro c x
      rw [eval_atom2 (dU3_sem _ _ _) (dU2_sem _ _) (dU2_sem _ _)]
      simp [QData.pf, QData.sE, QData.pU, QData.pW, qdata]
    · intro x
      rw [eval_seq, eval_atom2 (dU2_sem _ _) (dU2_sem _ _) (dConst_sem _),
        eval_atom2 (dU2_sem _ _) (dU2_sem _ _) (dConst_sem _)]
      simp [QData.pf, QData.sT, QData.sF, QData.pZ, pK, qdata]
  simp only [posBlock, eval_seqs, List.flatMap_cons, List.flatMap_nil, List.append_nil, eval_emit,
    hcls, eval_pathCls1, Spec.blockToks, List.nil_append, QData.posEx, List.flatMap_append,
    List.flatMap_assoc, List.cons_append, List.singleton_append]

/-! ### The main negative example -/

/-- The atom `R(occ, val)` of the main negative example. -/
noncomputable def nAtom {n : ℕ} (s o w : DP n) : P n := atom2 .neg s o w

/-- The allowed values for an occurrence, as a program. -/
noncomputable def allowedP {n : ℕ} (s o : DP n) (gOne gZero : F n) : P n :=
  .seq (.cond gOne (nAtom s o (dConst (un 0)))) (.cond gZero (nAtom s o (dConst (un 1))))

/-- Body of the main negative example for the `K`-class at level `1`. -/
noncomputable def nKBody : P 1 :=
  .loop ⊤ (seqs [
    .cond (fPos (w1 0) (w2 0) ⊓ fB 0 (w2 0)) (nAtom (dU2 3 (w1 0)) (dU3 3 (w1 0) (w2 0)) (dConst (un 2))),
    .cond (fPos (w1 0) (w2 0) ⊓ fB 1 (w2 0)) (nAtom (dU2 3 (w1 0)) (dU3 4 (w1 0) (w2 0)) (dConst (un 2))),
    .cond (fNeg (w1 0) (w2 0)) (nAtom (dU2 3 (w1 0)) (dU3 5 (w1 0) (w2 0)) (dConst (un 2)))])

/-- Body of the main negative example for an `E b`-class at level `2`. -/
noncomputable def nEBody (b : Bool) : P 2 :=
  let c : Fin 3 := (w1 0).castSucc
  let x : Fin 3 := (w2 0).castSucc
  let x' : Fin 3 := Fin.last 2
  let s : DP 3 := dU3 (if b then 5 else 4) c x
  .loop ⊤ (seqs [
    .cond (fPos c x' ⊓ fB 0 x') (allowedP s (dU3 3 c x') ⊤ (if b = false then ∼(fEq x' x) else ⊤)),
    .cond (fPos c x' ⊓ fB 1 x') (allowedP s (dU3 4 c x') ⊤ (if b = true then ∼(fEq x' x) else ⊤)),
    .cond (fNeg c x') (allowedP s (dU3 5 c x') (∼(fEq x' x)) ⊤)])

noncomputable def mainBlock : P 0 :=
  seqs [.emit (.head .neg),
    forClsT nKBody (nEBody false) (nEBody true)
      (.seq (nAtom (dU2 1 (v1 0)) (dConst (un 0)) (dConst (un 2)))
        (nAtom (dU2 2 (v1 0)) (dConst (un 1)) (dConst (un 2)))),
    pathCls .neg]

theorem flatMap_ite_nil {α β : Type} (p : Prop) [Decidable p] (l : List α) (f : α → List β) :
    (if p then l else []).flatMap f = if p then l.flatMap f else [] := by
  split <;> rfl

theorem eval_nKBody (c : A) :
    eval (sorted A) nKBody (Fin.snoc (Fin.elim0 : Fin 0 → A) c) =
      ((qdata A).nf (.K c)).flatMap (Spec.atomToks .neg) := by
  classical
  simp only [nKBody, eval_loop, Formula.realize_top, if_true, eval_seqs, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, eval_cond]
  simp only [QData.nf, QData.occs, List.flatMap_map, List.flatMap_assoc, List.flatMap_append]
  congr 1; funext x'
  simp only [Formula.realize_inf, realize_fPos, realize_fB, realize_fNeg, nAtom,
    eval_atom2 (dU2_sem _ _) (dU3_sem _ _ _) (dConst_sem _), flatMap_ite_nil]
  simp [qdata, QData.sK, QData.occNm, nA]

open Classical in
theorem eval_allowedP {n : ℕ} {s o : DP n} {fs fo : (Fin n → A) → List Bool} (hs : DSem s fs)
    (ho : DSem o fo) (gOne gZero : F n) (w : Fin n → A) :
    eval (sorted A) (allowedP s o gOne gZero) w =
      (if gOne.Realize w then Spec.atomToks .neg (nm (fs w), [nm (fo w), nOne]) else []) ++
      (if gZero.Realize w then Spec.atomToks .neg (nm (fs w), [nm (fo w), nZero]) else []) := by
  simp only [allowedP, nAtom, eval_seq, eval_cond, eval_atom2 hs ho (dConst_sem _)]
  rfl

open Classical in
theorem allowed_flatMap (o : Occ A) (b : Bool) (x : A) (f : ℕ → List Spec.Tok) :
    (allowed o b x).flatMap f =
      (if o = Occ.n x then [] else f nOne) ++ (if o = Occ.p x b then [] else f nZero) := by
  unfold allowed
  rw [List.flatMap_append]
  congr 1 <;> split <;> simp

theorem eval_nEBody (b : Bool) (c x : A) :
    eval (sorted A) (nEBody b) (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → A) c) x) =
      ((qdata A).nf (.E b c x)).flatMap (Spec.atomToks .neg) := by
  classical
  simp only [nEBody, eval_loop, Formula.realize_top, if_true, eval_seqs, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, eval_cond]
  simp only [QData.nf, QData.occs, List.flatMap_assoc, List.flatMap_append, List.flatMap_map]
  congr 1; funext x'
  simp only [flatMap_ite_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    allowed_flatMap, Formula.realize_inf, realize_fPos, realize_fB, realize_fNeg,
    eval_allowedP (dU3_sem _ _ _) (dU3_sem _ _ _), Formula.realize_top, if_true]
  have e1 : ∀ b' : Bool, (Occ.p x' b' = Occ.n x) = False := fun b' => by simp
  have e2 : (Occ.n x' = Occ.p x b) = False := by simp
  have e3 : ∀ b' : Bool, (Occ.p x' b' = Occ.p x b) = (x' = x ∧ b' = b) := fun b' => by simp
  have e4 : (Occ.n x' = Occ.n x) = (x' = x) := by simp
  simp only [e1, e2, e3, e4, if_false, Formula.realize_not, realize_fEq, Fin.snoc_last,
    Fin.snoc_castSucc]
  cases b <;> simp [qdata, QData.sE, QData.occNm, Fin.snoc_last, Fin.snoc_castSucc]

theorem eval_mainBlock (v : Fin 0 → A) :
    eval (sorted A) mainBlock v = Spec.blockToks .neg ([], (qdata A).mainNeg.facts) := by
  have hv : v = Fin.elim0 := funext fun i => i.elim0
  subst hv
  have hcls : eval (sorted A) (forClsT nKBody (nEBody false) (nEBody true)
      (.seq (nAtom (dU2 1 (v1 0)) (dConst (un 0)) (dConst (un 2)))
        (nAtom (dU2 2 (v1 0)) (dConst (un 1)) (dConst (un 2))))) Fin.elim0 =
      (qdata A).cls.flatMap fun κ => ((qdata A).nf κ).flatMap (Spec.atomToks .neg) := by
    apply eval_forClsT_of
    · intro c; exact eval_nKBody c
    · intro c x; exact eval_nEBody false c x
    · intro c x; exact eval_nEBody true c x
    · intro x
      rw [eval_seq, nAtom, nAtom, eval_atom2 (dU2_sem _ _) (dConst_sem _) (dConst_sem _),
        eval_atom2 (dU2_sem _ _) (dConst_sem _) (dConst_sem _)]
      simp [QData.nf, QData.sT, QData.sF, nOne, nZero, nA, qdata]
  simp only [mainBlock, eval_seqs, List.flatMap_cons, List.flatMap_nil, List.append_nil, eval_emit,
    hcls, eval_pathCls, Spec.blockToks, List.nil_append, QData.mainNeg, List.flatMap_append,
    List.flatMap_assoc, List.cons_append, List.singleton_append]

/-! ### The forcing examples -/

/-- Filters of the classes different from `r`. -/
def neK {m : ℕ} : CRef m → F (m + 1)
  | .K i => ∼(fEq (Fin.last m) i.castSucc)
  | _ => ⊤

def neE (b : Bool) {m : ℕ} : CRef m → F (m + 2)
  | .E b' i j =>
      if b = b' then ∼(fEq (Fin.castSucc (Fin.last m)) i.castSucc.castSucc ⊓
        fEq (Fin.last (m + 1)) j.castSucc.castSucc) else ⊤
  | _ => ⊤

def neX {m : ℕ} : CRef m → F (m + 1)
  | .X i => ∼(fEq (Fin.last m) i.castSucc)
  | _ => ⊤

open Classical in
theorem clsBody_ne {m : ℕ} (r : CRef m) (v : Fin m → A) (bK : P (m + 1)) (bE0 bE1 : P (m + 2))
    (bX : P (m + 1)) (κ : Cls A) :
    clsBody (neK r) (neE false r) (neE true r) (neX r) bK bE0 bE1 bX v κ =
      if κ = r.val v then [] else clsBody ⊤ ⊤ ⊤ ⊤ bK bE0 bE1 bX v κ := by
  cases κ with
  | K c =>
    cases r <;> simp [clsBody, neK, CRef.val, Formula.realize_not, realize_fEq, Fin.snoc_last,
      Fin.snoc_castSucc]
  | E b c x =>
    cases r with
    | E b' i j =>
      cases b <;> cases b' <;> simp [clsBody, neE, CRef.val, Formula.realize_not, realize_fEq,
        Formula.realize_inf, Fin.snoc_last, Fin.snoc_castSucc] <;> split_ifs <;> simp_all
    | _ => cases b <;> simp [clsBody, neE, CRef.val]
  | X x =>
    cases r <;> simp [clsBody, neX, CRef.val, Formula.realize_not, realize_fEq, Fin.snoc_last,
      Fin.snoc_castSucc]

/-- The facts `S(m, m)` of the forcing example of class `r`, at level `m`. -/
noncomputable def mfP {m : ℕ} (r : CRef m) : P m :=
  forCls (neK r) (neE false r) (neE true r) (neX r)
    (nAtom (dU2 3 (v1 m)) (dConst (un 0)) (dConst (un 0)))
    (nAtom (dU3 4 (w1 m) (w2 m)) (dConst (un 0)) (dConst (un 0)))
    (nAtom (dU3 5 (w1 m) (w2 m)) (dConst (un 0)) (dConst (un 0)))
    (.seq (nAtom (dU2 1 (v1 m)) (dConst (un 0)) (dConst (un 0)))
      (nAtom (dU2 2 (v1 m)) (dConst (un 0)) (dConst (un 0))))

theorem eval_mfP {m : ℕ} (r : CRef m) (v : Fin m → A) :
    eval (sorted A) (mfP r) v = ((qdata A).mf (r.val v)).flatMap (Spec.atomToks .neg) := by
  classical
  rw [mfP, eval_forCls]
  have hb : ∀ κ, clsBody (A := A) ⊤ ⊤ ⊤ ⊤ (nAtom (dU2 3 (v1 m)) (dConst (un 0)) (dConst (un 0)))
      (nAtom (dU3 4 (w1 m) (w2 m)) (dConst (un 0)) (dConst (un 0)))
      (nAtom (dU3 5 (w1 m) (w2 m)) (dConst (un 0)) (dConst (un 0)))
      (.seq (nAtom (dU2 1 (v1 m)) (dConst (un 0)) (dConst (un 0)))
        (nAtom (dU2 2 (v1 m)) (dConst (un 0)) (dConst (un 0)))) v κ =
      ((qdata A).symsOf κ).flatMap fun s => Spec.atomToks .neg (s, [mM, mM]) := by
    intro κ
    cases κ with
    | K c =>
      simp only [clsBody, Formula.realize_top, if_true, nAtom,
        eval_atom2 (dU2_sem _ _) (dConst_sem _) (dConst_sem _)]
      simp [QData.symsOf, QData.sK, mM, qdata]
    | E b c x =>
      cases b <;>
      · simp only [clsBody, Formula.realize_top, if_true, nAtom,
          eval_atom2 (dU3_sem _ _ _) (dConst_sem _) (dConst_sem _)]
        simp [QData.symsOf, QData.sE, mM, qdata]
    | X x =>
      simp only [clsBody, Formula.realize_top, if_true, nAtom, eval_seq,
        eval_atom2 (dU2_sem _ _) (dConst_sem _) (dConst_sem _)]
      simp [QData.symsOf, QData.sT, QData.sF, mM, qdata]
  rw [show (clsBody (neK r) (neE false r) (neE true r) (neX r)
      (nAtom (dU2 3 (v1 m)) (dConst (un 0)) (dConst (un 0)))
      (nAtom (dU3 4 (w1 m) (w2 m)) (dConst (un 0)) (dConst (un 0)))
      (nAtom (dU3 5 (w1 m) (w2 m)) (dConst (un 0)) (dConst (un 0)))
      (.seq (nAtom (dU2 1 (v1 m)) (dConst (un 0)) (dConst (un 0)))
        (nAtom (dU2 2 (v1 m)) (dConst (un 0)) (dConst (un 0)))) v) = fun κ =>
      if κ = r.val v then [] else
        ((qdata A).symsOf κ).flatMap fun s => Spec.atomToks .neg (s, [mM, mM]) from
      (funext fun κ => by rw [clsBody_ne, hb])]
  simp only [QData.mf, List.flatMap_assoc]
  congr 1; funext κ
  split <;> simp [List.flatMap_map]

/-- A forcing example, for the class `r`. -/
noncomputable def forceP {m : ℕ} (r : CRef m) : P m :=
  seqs [.emit (.head .neg), mfP r, pathCls .neg]

theorem eval_forceP {m : ℕ} (r : CRef m) (v : Fin m → A) :
    eval (sorted A) (forceP r) v = Spec.blockToks .neg ([], ((qdata A).forceNeg (r.val v)).facts) := by
  simp only [forceP, eval_seqs, List.flatMap_cons, List.flatMap_nil, List.append_nil, eval_emit,
    eval_mfP, eval_pathCls, Spec.blockToks, List.nil_append, QData.forceNeg, List.flatMap_append,
    List.cons_append, List.singleton_append]

noncomputable def forceBlock : P 0 :=
  forClsT (forceP (.K (Fin.last 0))) (forceP (.E false (Fin.last 0).castSucc (Fin.last 1)))
    (forceP (.E true (Fin.last 0).castSucc (Fin.last 1))) (forceP (.X (Fin.last 0)))

theorem eval_forceBlock (v : Fin 0 → A) :
    eval (sorted A) forceBlock v =
      ((qdata A).cls.map (qdata A).forceNeg).flatMap fun e => Spec.blockToks .neg ([], e.facts) := by
  rw [List.flatMap_map]
  apply eval_forClsT_of
  · intro c; rw [eval_forceP]; rfl
  · intro c x; rw [eval_forceP]; simp [CRef.val]
  · intro c x; rw [eval_forceP]; simp [CRef.val]
  · intro x; rw [eval_forceP]; rfl

/-! ### The candidate, and the whole program -/

noncomputable def candBlock : P 0 := .seq (.emit (.head .cand)) (pathCls1 .cand)

theorem eval_candBlock (v : Fin 0 → A) :
    eval (sorted A) candBlock v = Spec.blockToks .cand ([], (qdata A).cand.body) := by
  simp [candBlock, eval_seq, eval_emit, eval_pathCls1, Spec.blockToks, QData.cand]

/-- The string program of the reduction. -/
noncomputable def prog : P 0 := seqs [qBlock, posBlock, mainBlock, forceBlock, candBlock]

theorem eval_prog : eval (sorted A) prog Fin.elim0 = Spec.serialize (qdata A).inst := by
  simp only [prog, eval_seqs, List.flatMap_cons, List.flatMap_nil, List.append_nil, eval_qBlock,
    eval_posBlock, eval_mainBlock, eval_forceBlock, eval_candBlock]
  simp only [Spec.serialize, Spec.toBlocks, Spec.blocksToks, QData.inst, List.map_cons,
    List.map_nil, List.cons_append, List.singleton_append, List.flatMap_cons, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.map_map, List.flatMap_map, List.append_assoc]
  rfl

end Hard
