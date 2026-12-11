import Proof.Hard.Defs

/-!
# The output structure of the reduction, read in Lean
-/

set_option linter.unusedSimpArgs false

namespace EDF.Hard
open FirstOrder Language Structure DescriptiveComplexity Spec

variable {A : Type} [QL.Structure A] [LinearOrder A]

/-- The output structure. -/
abbrev U (A : Type) [QL.Structure A] [LinearOrder A] := interp.MapRel A

/-- Lexicographic order on coordinates. -/
def LexLt (w w' : Fin 4 → A) : Prop :=
  w 0 < w' 0 ∨ (w 0 = w' 0 ∧ (w 1 < w' 1 ∨ (w 1 = w' 1 ∧
    (w 2 < w' 2 ∨ (w 2 = w' 2 ∧ w 3 < w' 3)))))

/-- The arguments of facts, in Lean. -/
def ArgP (f : FK) (k : IK) (tw : Tag) (wa ww : Fin 4 → A) : Prop :=
  match f with
  | .pcl => (k = .pos0 ∧ tw = .val .w) ∧ ww 0 = wa 0
  | .pocc b => ((k = .pos0 ∧ tw = .val .w) ∧ ww 0 = wa 0) ∨
      ((k = .pos1 ∧ tw = .val (.z b)) ∧ ww 1 = wa 1)
  | .plab b => (k = .pos0 ∧ tw = .val (.z b)) ∧ ww 1 = wa 1
  | .ncl => (k = .pos0 ∧ tw = .val .s) ∧ ww 0 = wa 0 ∧ ww 1 = wa 1
  | .nocc b => ((k = .pos0 ∧ tw = .val .s) ∧ ww 0 = wa 0 ∧ ww 1 = wa 1) ∨
      (k = .pos1 ∧ tw = .val (.nb b))
  | .nlab _ b => k = .pos0 ∧ tw = .val (.nb b)
  | .e σ r => ((k = .pos0 ∨ (k = .pos1 ∧ r = .occ)) ∧ tw = .ex (ekOf σ)) ∧
      ww 0 = wa 0 ∧ ww 1 = wa 1

theorem realize_argF (f : FK) (k : IK) (tw : Tag) (v : Fin 3 × Fin 4 → A) :
    (argF f k tw).Realize v ↔ ArgP f k tw (fun j => v (0, j)) (fun j => v (2, j)) := by
  cases f <;> simp [argF, ArgP, c3]

/-! ### The relations -/

section Rel
variable (x y z : U A)

theorem num_iff : EFNum x ↔ ∃ k, x.1.1 = .idx k := by
  simp only [EFNum, RelFOInterpretation.relMap_mapRel, interp]
  rcases x with ⟨⟨t, w⟩, h⟩
  cases t <;> simp [relF]

theorem lt_iff : EFLt x y ↔ ∃ k k', x.1.1 = .idx k ∧ y.1.1 = .idx k' ∧
    (rkI k < rkI k' ∨ (rkI k = rkI k' ∧ LexLt x.1.2 y.1.2)) := by
  simp only [EFLt, RelFOInterpretation.relMap_mapRel, interp]
  rcases x with ⟨⟨t, w⟩, h⟩
  rcases y with ⟨⟨t', w'⟩, h'⟩
  cases t <;> cases t' <;> simp only [relF, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] <;> try simp
  rename_i k k'
  split_ifs with h1 h2
  · simp [h1]
  · simp only [lexF, Formula.realize_sup, Formula.realize_inf, realize_ltF, realize_eqF,
      LexLt, h2, lt_irrefl, false_or, true_and]
    simp
  · simp only [Formula.realize_bot, false_iff, not_or, not_and]
    omega

theorem bnd_iff : EFBnd x ↔ x.1.1 = .idx .cl ∨ x.1.1 = .idx .occ ∨ x.1.1 = .idx (.lab true) := by
  simp only [EFBnd, RelFOInterpretation.relMap_mapRel, interp]
  rcases x with ⟨⟨t, w⟩, h⟩
  rcases t with k | k | k | k <;> try cases k
  all_goals simp [relF]
  all_goals rename_i b; cases b <;> simp [relF]

theorem ex_iff : EFEx x ↔ ∃ k, x.1.1 = .ex k := by
  simp only [EFEx, RelFOInterpretation.relMap_mapRel, interp]
  rcases x with ⟨⟨t, w⟩, h⟩
  cases t <;> simp [relF]

theorem query_iff : EFQuery x ↔ x.1.1 = .ex .q := by
  simp only [EFQuery, RelFOInterpretation.relMap_mapRel, interp]
  rcases x with ⟨⟨t, w⟩, h⟩
  rcases t with k | k | k | k <;> try cases k
  all_goals simp [relF]

theorem pos_iff : EFPos x ↔ x.1.1 = .ex .p := by
  simp only [EFPos, RelFOInterpretation.relMap_mapRel, interp]
  rcases x with ⟨⟨t, w⟩, h⟩
  rcases t with k | k | k | k <;> try cases k
  all_goals simp [relF]

theorem factOf_iff : EFFactOf x y ↔ ∃ f, x.1.1 = .fact f ∧ y.1.1 = .ex (exOf f) ∧
    ((∃ σ r, f = .e σ r) → x.1.2 0 = y.1.2 0 ∧ x.1.2 1 = y.1.2 1) := by
  simp only [EFFactOf, RelFOInterpretation.relMap_mapRel, interp]
  rcases x with ⟨⟨t, w⟩, h⟩
  rcases y with ⟨⟨t', w'⟩, h'⟩
  rcases t with k | k | k | f <;> cases t' <;> simp [relF]
  cases f <;> simp [relF, eq_comm]

theorem sym_iff : EFSym x y ↔ ∃ f, x.1.1 = .fact f ∧ y.1.1 = .idx (symKind f) ∧
    y.1.2 0 = x.1.2 (sc0 f) ∧ y.1.2 1 = x.1.2 (sc1 f) := by
  simp only [EFSym, RelFOInterpretation.relMap_mapRel, interp]
  rcases x with ⟨⟨t, w⟩, h⟩
  rcases y with ⟨⟨t', w'⟩, h'⟩
  rcases t with k | k | k | f <;> cases t' <;> simp [relF, eq_comm]

theorem arg_iff : EFArg x y z ↔ ∃ f k, x.1.1 = .fact f ∧ y.1.1 = .idx k ∧
    ArgP f k z.1.1 x.1.2 z.1.2 := by
  simp only [EFArg, RelFOInterpretation.relMap_mapRel, interp]
  rcases x with ⟨⟨t, w⟩, h⟩
  rcases y with ⟨⟨t', w'⟩, h'⟩
  rcases t with k | k | k | f <;> cases t' <;> simp [relF, realize_argF]

theorem not_tup : ¬ EFTup x y z := by
  simp only [EFTup, RelFOInterpretation.relMap_mapRel, interp]
  simp [relF]

theorem not_bad : ¬ EFBad x := by
  simp only [EFBad, RelFOInterpretation.relMap_mapRel, interp]
  simp [relF]

end Rel

/-! ### The least element, domains, extensionality -/

section Dom
variable [Finite A] [Nonempty A]

variable (A) in
/-- The least element of the source. -/
noncomputable def bot : A := Classical.choose (Finite.exists_min (id : A → A))

omit [QL.Structure A] in
theorem bot_le (y : A) : bot A ≤ y := Classical.choose_spec (Finite.exists_min (id : A → A)) y

theorem eq_bot_iff' {a : A} : (∀ y, a ≤ y) ↔ a = bot A :=
  ⟨fun h => le_antisymm (h _) (bot_le a), fun h y => h ▸ bot_le y⟩

omit [QL.Structure A] [LinearOrder A] [Finite A] [Nonempty A] in
theorem forall_fin4 {P : Fin 4 → Prop} : (∀ j, P j) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨h0, h1, h2, h3⟩ j
    fin_cases j <;> assumption

theorem realize_minIf (t : Tag) (j : Fin 4) (w : Fin 4 → A) :
    (minIf t j).Realize w ↔ (used t j = false → w j = bot A) := by
  unfold minIf
  split_ifs with h
  · simp [h]
  · simp only [realize_botF, eq_bot_iff']
    simp at h; simp [h]

theorem realize_domF (t : Tag) (w : Fin 4 → A) :
    (domF t).Realize w ↔ (validF t).Realize w ∧ ∀ j, used t j = false → w j = bot A := by
  simp only [domF, Formula.realize_inf, realize_minIf, forall_fin4]

theorem dom (x : U A) : (validF x.1.1).Realize x.1.2 ∧
    ∀ j, used x.1.1 j = false → x.1.2 j = bot A := (realize_domF _ _).1 x.2

/-- Two elements with the same tag and the same used coordinates are equal. -/
theorem ext' {x y : U A} (ht : x.1.1 = y.1.1) (hw : ∀ j, used x.1.1 j = true → x.1.2 j = y.1.2 j) :
    x = y := by
  apply Subtype.ext
  apply Prod.ext ht
  funext j
  by_cases hj : used x.1.1 j = true
  · exact hw j hj
  · have hj' : used x.1.1 j = false := by simpa using hj
    rw [(dom x).2 j hj', (dom y).2 j (ht ▸ hj')]

/-- Building an element. -/
def mk (t : Tag) (w : Fin 4 → A) (h : (validF t).Realize w ∧ ∀ j, used t j = false → w j = bot A) :
    U A := ⟨(t, w), (realize_domF t w).2 h⟩

@[simp] theorem mk_tag (t : Tag) (w : Fin 4 → A) h : (mk t w h).1.1 = t := rfl
@[simp] theorem mk_w (t : Tag) (w : Fin 4 → A) h : (mk t w h).1.2 = w := rfl

omit [QL.Structure A] [LinearOrder A] [Finite A] [Nonempty A] in
/-- Coordinates. -/
def cv (a b c d : A) : Fin 4 → A := ![a, b, c, d]

omit [QL.Structure A] [LinearOrder A] [Finite A] [Nonempty A] in
@[simp] theorem cv0 (a b c d : A) : cv a b c d 0 = a := rfl
omit [QL.Structure A] [LinearOrder A] [Finite A] [Nonempty A] in
@[simp] theorem cv1 (a b c d : A) : cv a b c d 1 = b := rfl
omit [QL.Structure A] [LinearOrder A] [Finite A] [Nonempty A] in
@[simp] theorem cv2 (a b c d : A) : cv a b c d 2 = c := rfl
omit [QL.Structure A] [LinearOrder A] [Finite A] [Nonempty A] in
@[simp] theorem cv3 (a b c d : A) : cv a b c d 3 = d := rfl

variable (A) in
/-- The index element of rank `0`. -/
noncomputable def pos0E : U A :=
  mk (.idx .pos0) (cv (bot A) (bot A) (bot A) (bot A)) (by simp [validF, used, usedIK, forall_fin4])
variable (A) in
/-- The index element of rank `1`. -/
noncomputable def pos1E : U A :=
  mk (.idx .pos1) (cv (bot A) (bot A) (bot A) (bot A)) (by simp [validF, used, usedIK, forall_fin4])

theorem eq_pos0E {x : U A} (h : x.1.1 = .idx .pos0) : x = pos0E A :=
  ext' (by simp [pos0E, h]) (by simp [h, used, usedIK])

theorem eq_pos1E {x : U A} (h : x.1.1 = .idx .pos1) : x = pos1E A :=
  ext' (by simp [pos1E, h]) (by simp [h, used, usedIK])

/-! ### The order on index elements -/

omit [QL.Structure A] [Finite A] [Nonempty A] in
theorem lexLt_iff (w w' : Fin 4 → A) : LexLt w w' ↔
    toLex (w 0, toLex (w 1, toLex (w 2, w 3))) < toLex (w' 0, toLex (w' 1, toLex (w' 2, w' 3))) := by
  simp [LexLt, Prod.Lex.toLex_lt_toLex]

/-- The rank of a tag (`0` for non-index tags). -/
def rkT : Tag → ℕ
  | .idx k => rkI k
  | _ => 0

/-- The sort key of an index element. -/
def key (x : U A) : Lex (ℕ × Lex (A × Lex (A × Lex (A × A)))) :=
  toLex (rkT x.1.1, toLex (x.1.2 0, toLex (x.1.2 1, toLex (x.1.2 2, x.1.2 3))))

omit [Finite A] [Nonempty A] in
theorem lt_iff_key (x y : U A) : EFLt x y ↔ EFNum x ∧ EFNum y ∧ key x < key y := by
  rw [lt_iff, num_iff, num_iff]
  constructor
  · rintro ⟨k, k', hx, hy, h⟩
    refine ⟨⟨k, hx⟩, ⟨k', hy⟩, ?_⟩
    rw [key, key, hx, hy, Prod.Lex.toLex_lt_toLex, ← lexLt_iff]
    exact h
  · rintro ⟨⟨k, hx⟩, ⟨k', hy⟩, h⟩
    rw [key, key, hx, hy, Prod.Lex.toLex_lt_toLex, ← lexLt_iff] at h
    exact ⟨k, k', hx, hy, h⟩

theorem rkI_inj {k k' : IK} (h : rkI k = rkI k') : k = k' := by
  rcases k with _ | _ | _ | _ | b <;> rcases k' with _ | _ | _ | _ | b' <;>
    (try cases b) <;> (try cases b') <;> simp_all [rkI]

omit [Finite A] [Nonempty A] in
theorem key_inj {x y : U A} (hx : EFNum x) (hy : EFNum y) (h : key x = key y) : x = y := by
  rw [num_iff] at hx hy
  obtain ⟨k, hk⟩ := hx
  obtain ⟨k', hk'⟩ := hy
  simp only [key, hk, hk', rkT, toLex_inj, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  apply Subtype.ext
  apply Prod.ext
  · rw [hk, hk', rkI_inj h1]
  · funext j; fin_cases j <;> assumption

/-! ### Symbols and arguments of facts exist -/

theorem exists_sym (a : U A) (f : FK) (ha : a.1.1 = .fact f) : ∃ n, EFSym a n := by
  obtain ⟨hv, hb⟩ := dom a
  rw [ha] at hv hb
  refine ⟨mk (.idx (symKind f)) (cv (a.1.2 (sc0 f)) (a.1.2 (sc1 f)) (bot A) (bot A)) ?_,
    (sym_iff _ _).2 ⟨f, ha, rfl, rfl, rfl⟩⟩
  simp only [forall_fin4] at hb ⊢
  rcases f with _ | b | b | _ | b | ⟨t, b⟩ | ⟨_ | _ | _, _ | _ | _ | _ | b⟩ <;>
    simp [validF, validSK, validR, notInF, used, usedIK, usedSK, symKind, sc0, sc1, occF,
      Occ] at hv hb ⊢
  all_goals tauto

omit [QL.Structure A] [LinearOrder A] [Finite A] [Nonempty A] in
/-- The tag of the argument at position `0`. -/
def arg0T : FK → Tag
  | .pcl | .pocc _ => .val .w
  | .plab b => .val (.z b)
  | .ncl | .nocc _ => .val .s
  | .nlab _ b => .val (.nb b)
  | .e σ _ => .ex (ekOf σ)

variable (A) in
/-- The coordinates of the argument at position `0`. -/
noncomputable def arg0W (f : FK) (w : Fin 4 → A) : Fin 4 → A :=
  match f with
  | .pcl | .pocc _ => cv (w 0) (bot A) (bot A) (bot A)
  | .plab _ => cv (bot A) (w 1) (bot A) (bot A)
  | .ncl | .nocc _ | .e _ _ => cv (w 0) (w 1) (bot A) (bot A)
  | .nlab _ _ => cv (bot A) (bot A) (bot A) (bot A)

theorem exists_arg0 (a : U A) (f : FK) (ha : a.1.1 = .fact f) : ∃ w, EFArg a (pos0E A) w := by
  obtain ⟨hv, hb⟩ := dom a
  rw [ha] at hv hb
  refine ⟨mk (arg0T f) (arg0W A f a.1.2) ?_, (arg_iff _ _ _).2 ⟨f, .pos0, ha, rfl, ?_⟩⟩
  · simp only [forall_fin4] at hb ⊢
    rcases f with _ | b | b | _ | b | ⟨t, b⟩ | ⟨_ | _ | _, _ | _ | _ | _ | b⟩ <;>
      simp [validF, validSK, validR, notInF, used, usedIK, usedSK, arg0T, arg0W, ekOf, occF,
        Occ] at hv hb ⊢
    all_goals tauto
  · rcases f with _ | b | b | _ | b | ⟨t, b⟩ | ⟨_ | _ | _, _ | _ | _ | _ | b⟩ <;>
      simp [ArgP, arg0T, arg0W]

omit [QL.Structure A] [LinearOrder A] [Finite A] [Nonempty A] in
/-- The tag of the argument at position `1`. -/
def arg1T : FK → Tag
  | .pocc b => .val (.z b)
  | .nocc b => .val (.nb b)
  | .e σ _ => .ex (ekOf σ)
  | _ => .val .w

variable (A) in
/-- The coordinates of the argument at position `1`. -/
noncomputable def arg1W (f : FK) (w : Fin 4 → A) : Fin 4 → A :=
  match f with
  | .pocc _ => cv (bot A) (w 1) (bot A) (bot A)
  | .e _ _ => cv (w 0) (w 1) (bot A) (bot A)
  | _ => cv (bot A) (bot A) (bot A) (bot A)

theorem exists_arg1 (a : U A) (f : FK) (ha : a.1.1 = .fact f) (hf : symKind f = .occ) :
    ∃ w, EFArg a (pos1E A) w := by
  obtain ⟨hv, hb⟩ := dom a
  rw [ha] at hv hb
  refine ⟨mk (arg1T f) (arg1W A f a.1.2) ?_, (arg_iff _ _ _).2 ⟨f, .pos1, ha, rfl, ?_⟩⟩
  · simp only [forall_fin4] at hb ⊢
    rcases f with _ | b | b | _ | b | ⟨t, b⟩ | ⟨_ | _ | _, _ | _ | _ | _ | b⟩ <;>
      simp [symKind] at hf <;>
      simp [validF, validSK, validR, notInF, used, usedIK, usedSK, arg1T, arg1W, ekOf, occF,
        Occ] at hv hb ⊢
    all_goals tauto
  · rcases f with _ | b | b | _ | b | ⟨t, b⟩ | ⟨_ | _ | _, _ | _ | _ | _ | b⟩ <;>
      simp [symKind] at hf <;> simp [ArgP, arg1T, arg1W]

theorem not_lt_pos0 (m : U A) : ¬ EFLt m (pos0E A) := by
  rw [lt_iff]
  rintro ⟨k, k', hm, h0, h⟩
  simp only [pos0E, mk_tag, Tag.idx.injEq] at h0
  subst h0
  rcases h with h | ⟨h1, h2⟩
  · simp [rkI] at h
  · have := rkI_inj (k := k) (k' := .pos0) h1
    subst this
    have hw : ∀ j, m.1.2 j = bot A := fun j => (dom m).2 j (by rw [hm]; simp [used, usedIK])
    simp [LexLt, pos0E, hw] at h2

theorem lt_pos1_iff (m : U A) : EFLt m (pos1E A) ↔ m = pos0E A := by
  constructor
  · rw [lt_iff]
    rintro ⟨k, k', hm, h0, h⟩
    simp only [pos1E, mk_tag, Tag.idx.injEq] at h0
    subst h0
    rcases h with h | ⟨h1, h2⟩
    · rcases k with _ | _ | _ | _ | b <;> (try cases b) <;> simp [rkI] at h
      exact eq_pos0E hm
    · have := rkI_inj (k := k) (k' := .pos1) h1
      subst this
      have hw : ∀ j, m.1.2 j = bot A := fun j => (dom m).2 j (by rw [hm]; simp [used, usedIK])
      simp [LexLt, pos1E, hw] at h2
  · rintro rfl
    rw [lt_iff]
    exact ⟨.pos0, .pos1, rfl, rfl, Or.inl (by simp [rkI])⟩

omit [Finite A] [Nonempty A] in
theorem argP_pos {f : FK} {k : IK} {tw : Tag} {wa ww : Fin 4 → A} (h : ArgP f k tw wa ww) :
    k = .pos0 ∨ (k = .pos1 ∧ symKind f = .occ) := by
  rcases f with _ | b | b | _ | b | ⟨t, b⟩ | ⟨σ, r⟩ <;> simp [ArgP, symKind] at h ⊢ <;> tauto

omit [Finite A] [Nonempty A] in
theorem argP_det {f : FK} {k : IK} {tw tw' : Tag} {wa ww ww' : Fin 4 → A}
    (h : ArgP f k tw wa ww) (h' : ArgP f k tw' wa ww') :
    tw = tw' ∧ ∀ j, used tw j = true → ww j = ww' j := by
  rcases f with _ | b | b | _ | b | ⟨t, b⟩ | ⟨σ, r⟩ <;> simp only [ArgP] at h h'
  · obtain ⟨⟨-, rfl⟩, h1⟩ := h; obtain ⟨⟨-, rfl⟩, h1'⟩ := h'
    refine ⟨rfl, fun j hj => ?_⟩
    fin_cases j <;> simp_all [used]
  · rcases h with ⟨⟨rfl, rfl⟩, h1⟩ | ⟨⟨rfl, rfl⟩, h1⟩ <;>
      rcases h' with ⟨⟨h2, rfl⟩, h1'⟩ | ⟨⟨h2, rfl⟩, h1'⟩ <;> try cases h2
    · refine ⟨rfl, fun j hj => ?_⟩; fin_cases j <;> simp_all [used]
    · refine ⟨rfl, fun j hj => ?_⟩; fin_cases j <;> simp_all [used]
  · obtain ⟨⟨-, rfl⟩, h1⟩ := h; obtain ⟨⟨-, rfl⟩, h1'⟩ := h'
    refine ⟨rfl, fun j hj => ?_⟩
    fin_cases j <;> simp_all [used]
  · obtain ⟨⟨-, rfl⟩, h1, h2⟩ := h; obtain ⟨⟨-, rfl⟩, h1', h2'⟩ := h'
    refine ⟨rfl, fun j hj => ?_⟩
    fin_cases j <;> simp_all [used]
  · rcases h with ⟨⟨rfl, rfl⟩, h1, h2⟩ | ⟨rfl, rfl⟩ <;>
      rcases h' with ⟨⟨h3, rfl⟩, h1', h2'⟩ | ⟨h3, rfl⟩ <;> try cases h3
    · refine ⟨rfl, fun j hj => ?_⟩
      fin_cases j <;> simp_all [used]
    · exact ⟨rfl, fun j hj => by simp [used] at hj⟩
  · obtain ⟨-, rfl⟩ := h; obtain ⟨-, rfl⟩ := h'
    exact ⟨rfl, fun j hj => by simp [used] at hj⟩
  · obtain ⟨⟨-, rfl⟩, h1, h2⟩ := h; obtain ⟨⟨-, rfl⟩, h1', h2'⟩ := h'
    refine ⟨rfl, fun j hj => ?_⟩
    cases σ <;> fin_cases j <;> simp_all [used, ekOf]

theorem idx_of_arg {a n w : U A} (h : EFArg a n w) :
    n = pos0E A ∨ (n = pos1E A ∧ ∃ f, a.1.1 = .fact f ∧ symKind f = .occ) := by
  obtain ⟨f, k, ha, hn, hp⟩ := (arg_iff _ _ _).1 h
  rcases argP_pos hp with rfl | ⟨rfl, hf⟩
  · exact Or.inl (eq_pos0E hn)
  · exact Or.inr ⟨eq_pos1E hn, f, ha, hf⟩

variable (A) in
/-- The query example. -/
noncomputable def exQE : U A :=
  mk (.ex .q) (cv (bot A) (bot A) (bot A) (bot A)) (by simp [validF, used, forall_fin4])

theorem used_idx {k : IK} {j : Fin 4} (h : used (.idx k) j = true) : j = 0 ∨ j = 1 := by
  rcases k with _ | _ | _ | _ | b <;> fin_cases j <;> simp_all [used, usedIK]

/-- **The output structure is well formed.** -/
theorem wfCore : WFCore (U A) := by
  refine ⟨fun a b h => ⟨((lt_iff_key a b).1 h).1, ((lt_iff_key a b).1 h).2.1⟩,
    fun a h => lt_irrefl _ ((lt_iff_key a a).1 h).2.2,
    fun a b c h1 h2 => (lt_iff_key a c).2 ⟨((lt_iff_key a b).1 h1).1, ((lt_iff_key b c).1 h2).2.1,
      lt_trans ((lt_iff_key a b).1 h1).2.2 ((lt_iff_key b c).1 h2).2.2⟩,
    fun a b ha hb => ?_, ⟨exQE A, (ex_iff _).2 ⟨_, rfl⟩, (query_iff _).2 rfl, fun e _ he => ?_⟩,
    fun a n h => ?_, fun a n n' h h' => ?_, fun a e h _ => ?_, fun a n w h => ?_,
    fun a n w w' h h' => ?_, fun a n w m h hm => ?_, fun e n w h => absurd h (not_tup _ _ _),
    fun e n w w' h => absurd h (not_tup _ _ _), fun e n w m h => absurd h (not_tup _ _ _),
    fun a a' s n w hs hs' h => ?_, fun e e' n w _ _ h => absurd h (not_tup _ _ _),
    fun e n n' w _ _ h => absurd h (not_tup _ _ _), fun e n w _ _ h => absurd h (not_tup _ _ _)⟩
  · rcases lt_trichotomy (key a) (key b) with h | h | h
    · exact Or.inr (Or.inl ((lt_iff_key a b).2 ⟨ha, hb, h⟩))
    · exact Or.inl (key_inj ha hb h)
    · exact Or.inr (Or.inr ((lt_iff_key b a).2 ⟨hb, ha, h⟩))
  · exact ext' (by rw [(query_iff _).1 he]; rfl) (by rw [(query_iff _).1 he]; simp [used])
  · obtain ⟨f, -, hn, -⟩ := (sym_iff _ _).1 h
    exact (num_iff _).2 ⟨_, hn⟩
  · obtain ⟨f, ha, hn, h0, h1⟩ := (sym_iff _ _).1 h
    obtain ⟨f', ha', hn', h0', h1'⟩ := (sym_iff _ _).1 h'
    rw [ha] at ha'
    obtain rfl := Tag.fact.inj ha'
    refine ext' (hn.trans hn'.symm) (fun j hj => ?_)
    rw [hn] at hj
    rcases used_idx hj with rfl | rfl
    · rw [h0, h0']
    · rw [h1, h1']
  · obtain ⟨f, ha, -, -⟩ := (factOf_iff _ _).1 h
    exact exists_sym a f ha
  · obtain ⟨f, k, -, hn, -⟩ := (arg_iff _ _ _).1 h
    exact (num_iff _).2 ⟨_, hn⟩
  · obtain ⟨f, k, ha, hn, hp⟩ := (arg_iff _ _ _).1 h
    obtain ⟨f', k', ha', hn', hp'⟩ := (arg_iff _ _ _).1 h'
    rw [ha] at ha'; obtain rfl := Tag.fact.inj ha'
    rw [hn] at hn'; obtain rfl := Tag.idx.inj hn'
    obtain ⟨ht, hw⟩ := argP_det hp hp'
    exact ext' ht hw
  · rcases idx_of_arg h with rfl | ⟨rfl, f, ha, -⟩
    · exact absurd hm (not_lt_pos0 m)
    · rw [(lt_pos1_iff m).1 hm]
      exact exists_arg0 a f ha
  · obtain ⟨f', ha', -, -⟩ := (sym_iff _ _).1 hs'
    rcases idx_of_arg h with rfl | ⟨rfl, f, ha, hf⟩
    · exact exists_arg0 a' f' ha'
    · refine exists_arg1 a' f' ha' ?_
      obtain ⟨f₁, ha₁, hs₁, -⟩ := (sym_iff _ _).1 hs
      obtain ⟨f₂, ha₂, hs₂, -⟩ := (sym_iff _ _).1 hs'
      rw [ha] at ha₁; obtain rfl := Tag.fact.inj ha₁
      rw [ha'] at ha₂; obtain rfl := Tag.fact.inj ha₂
      rw [hs₁] at hs₂
      rw [← Tag.idx.inj hs₂, hf]

end Dom

end EDF.Hard