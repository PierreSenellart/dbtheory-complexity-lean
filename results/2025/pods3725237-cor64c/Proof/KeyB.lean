import Proof.KeyA

/-!
# Named elements of the gadget and their sources, targets and letters
-/

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

namespace PQ

open PF PF.Gadget

variable {A : Type} [(Language.qbf 2).Structure A] [LinearOrder A] [Finite A] [Nonempty A]

variable (A) in
/-- The value `false`. -/
noncomputable def Nn0 : G.M A := E (.var .n0) (m0 A) (m0 A) (m0 A)
variable (A) in
/-- The value `true`. -/
noncomputable def Nn1 : G.M A := E (.var .n1) (m0 A) (m0 A) (m0 A)
/-- The universal variable `x`. -/
noncomputable def Gg (x : A) : G.M A := E (.var .g) x x x
/-- The selector. -/
noncomputable def Ss (m : Mode) (c x : A) : G.M A := E (.var (.s m)) c x x
/-- The clause variable. -/
noncomputable def Cc (c : A) : G.M A := E (.var .c) c c c
/-- The existential value. -/
noncomputable def Yy (x : A) : G.M A := E (.var .y) x x x
/-- The positive reader. -/
noncomputable def Rp (c x : A) : G.M A := E (.var .rp) c x x
/-- The negative reader. -/
noncomputable def Rn (c x : A) : G.M A := E (.var .rn) c x x
/-- An atom. -/
noncomputable def At (k : AK) (a b d : A) : G.M A := E (.atom (.inl k)) a b d
/-- A letter. -/
noncomputable def Lt (l : LK) (a : A) : G.M A := E (.letter (.inl l)) a a a

/-- Letters of arity `0` do not depend on their coordinate. -/
theorem Lt_t (a b : A) : Lt .t a = Lt .t b := E_congr (by simp [tar, lar, G]) (by simp [tar, lar, G])
  (by simp [tar, lar, G])
theorem Lt_f (a b : A) : Lt .f a = Lt .f b := E_congr (by simp [tar, lar, G]) (by simp [tar, lar, G])
  (by simp [tar, lar, G])

theorem Lt_ne {l l' : LK} {a a' : A} (h : Lt l a = Lt l' a') : l = l' := by
  have := (E_inj (V_letter l a a a) (V_letter l' a' a' a') h).1
  simpa using this

theorem Lt_inj {l : LK} {a a' : A} (hl : 0 < G.let_ar l) (h : Lt l a = Lt l a') : a = a' := by
  have := (E_inj (V_letter l a a a) (V_letter l a' a' a') h).2 0 hl
  simpa using this

/-- The facts on an atom kind: source, target and letters. -/
def Facts (T S U : G.M A) (L : G.M A → Prop) : Prop :=
  srcOf T = S ∧ tgtOf T = U ∧ ∀ ℓ, LetE T ℓ ↔ L ℓ

theorem facts_aux {k : AK} {a b d : A} (h : V (.atom (.inl k)) a b d) {S U : G.M A}
    {L : G.M A → Prop}
    (hS : E (.var (G.src k).1) (vec a b d ((G.src k).2 0)) (vec a b d ((G.src k).2 1))
      (vec a b d ((G.src k).2 2)) = S)
    (hU : E (.var (G.tgt k).1) (vec a b d ((G.tgt k).2 0)) (vec a b d ((G.tgt k).2 1))
      (vec a b d ((G.tgt k).2 2)) = U)
    (hL : ∀ ℓ, (∃ (l : LK) (σ : Sel), (l, σ) ∈ G.letsK k ∧
      ℓ = E (.letter (.inl l)) (vec a b d (σ 0)) (vec a b d (σ 1)) (vec a b d (σ 2))) ↔ L ℓ) :
    Facts (At k a b d) S U L :=
  ⟨(srcOf_E h).trans hS, (tgtOf_E h).trans hU, fun ℓ => (letE_E h ℓ).trans (hL ℓ)⟩

/-- Normalize an element equation. -/
macro "norm_E" : tactic =>
  `(tactic| (apply E_congr <;> simp [tar, lar, aar, G, vec, k1, k2]))

theorem letters_single {k : AK} {a b d : A} (l : LK) (σ : Sel) (hk : G.letsK k = [(l, σ)])
    (ℓ : G.M A) :
    (∃ (l' : LK) (σ' : Sel), (l', σ') ∈ G.letsK k ∧
      ℓ = E (.letter (.inl l')) (vec a b d (σ' 0)) (vec a b d (σ' 1)) (vec a b d (σ' 2))) ↔
      ℓ = E (.letter (.inl l)) (vec a b d (σ 0)) (vec a b d (σ 1)) (vec a b d (σ 2)) := by
  rw [hk]; simp

theorem facts_csel {c b d : A} (h : V (.atom (.inl .csel)) c b d) :
    Facts (At .csel c b d) (Cc c) (Cc c) (· = Lt .sel c) :=
  facts_aux h (by simp only [Cc, Yy, Rp, Rn, Ss, Gg, Nn0, Nn1]; norm_E)
    (by simp only [Cc, Yy, Rp, Rn, Ss, Gg, Nn0, Nn1]; norm_E) (fun ℓ => by
    rw [letters_single _ _ rfl]
    have he : E (.letter (.inl (G.l1 .csel).1)) (vec c b d ((G.l1 .csel).2 0))
        (vec c b d ((G.l1 .csel).2 1)) (vec c b d ((G.l1 .csel).2 2)) = Lt .sel c := by
      unfold Lt; norm_E
    exact ⟨fun hℓ => hℓ.trans he, fun hℓ => hℓ.trans he.symm⟩)

theorem facts_cev {c z d : A} (h : V (.atom (.inl .cev)) c z d) :
    Facts (At .cev c z d) (Cc c) (Yy z) (· = Lt .ev z) :=
  facts_aux h (by simp only [Cc, Yy, Rp, Rn, Ss, Gg, Nn0, Nn1]; norm_E)
    (by simp only [Cc, Yy, Rp, Rn, Ss, Gg, Nn0, Nn1]; norm_E) (fun ℓ => by
    rw [letters_single _ _ rfl]
    have he : E (.letter (.inl (G.l1 .cev).1)) (vec c z d ((G.l1 .cev).2 0))
        (vec c z d ((G.l1 .cev).2 1)) (vec c z d ((G.l1 .cev).2 2)) = Lt .ev z := by
      unfold Lt; norm_E
    exact ⟨fun hℓ => hℓ.trans he, fun hℓ => hℓ.trans he.symm⟩)

theorem facts_clp {c z d : A} (h : V (.atom (.inl .clp)) c z d) :
    Facts (At .clp c z d) (Cc c) (Rp c z) (· = Lt .lp z) :=
  facts_aux h (by simp only [Cc, Yy, Rp, Rn, Ss, Gg, Nn0, Nn1]; norm_E)
    (by simp only [Cc, Yy, Rp, Rn, Ss, Gg, Nn0, Nn1]; norm_E) (fun ℓ => by
    rw [letters_single _ _ rfl]
    have he : E (.letter (.inl (G.l1 .clp).1)) (vec c z d ((G.l1 .clp).2 0))
        (vec c z d ((G.l1 .clp).2 1)) (vec c z d ((G.l1 .clp).2 2)) = Lt .lp z := by
      unfold Lt; norm_E
    exact ⟨fun hℓ => hℓ.trans he, fun hℓ => hℓ.trans he.symm⟩)

theorem facts_rpt {c z d : A} (h : V (.atom (.inl .rpt)) c z d) :
    Facts (At .rpt c z d) (Rp c z) (Rp c z) (· = Lt .t c) :=
  facts_aux h (by simp only [Cc, Yy, Rp, Rn, Ss, Gg, Nn0, Nn1]; norm_E)
    (by simp only [Cc, Yy, Rp, Rn, Ss, Gg, Nn0, Nn1]; norm_E) (fun ℓ => by
    rw [letters_single _ _ rfl]
    have he : E (.letter (.inl (G.l1 .rpt).1)) (vec c z d ((G.l1 .rpt).2 0))
        (vec c z d ((G.l1 .rpt).2 1)) (vec c z d ((G.l1 .rpt).2 2)) = Lt .t c := by
      unfold Lt; norm_E
    exact ⟨fun hℓ => hℓ.trans he, fun hℓ => hℓ.trans he.symm⟩)

theorem facts_cln {c z d : A} (h : V (.atom (.inl .cln)) c z d) :
    Facts (At .cln c z d) (Cc c) (Rn c z) (· = Lt .ln z) :=
  facts_aux h (by simp only [Cc, Yy, Rp, Rn, Ss, Gg, Nn0, Nn1]; norm_E)
    (by simp only [Cc, Yy, Rp, Rn, Ss, Gg, Nn0, Nn1]; norm_E) (fun ℓ => by
    rw [letters_single _ _ rfl]
    have he : E (.letter (.inl (G.l1 .cln).1)) (vec c z d ((G.l1 .cln).2 0))
        (vec c z d ((G.l1 .cln).2 1)) (vec c z d ((G.l1 .cln).2 2)) = Lt .ln z := by
      unfold Lt; norm_E
    exact ⟨fun hℓ => hℓ.trans he, fun hℓ => hℓ.trans he.symm⟩)

theorem facts_rnf {c z d : A} (h : V (.atom (.inl .rnf)) c z d) :
    Facts (At .rnf c z d) (Rn c z) (Rn c z) (· = Lt .f c) :=
  facts_aux h (by simp only [Cc, Yy, Rp, Rn, Ss, Gg, Nn0, Nn1]; norm_E)
    (by simp only [Cc, Yy, Rp, Rn, Ss, Gg, Nn0, Nn1]; norm_E) (fun ℓ => by
    rw [letters_single _ _ rfl]
    have he : E (.letter (.inl (G.l1 .rnf).1)) (vec c z d ((G.l1 .rnf).2 0))
        (vec c z d ((G.l1 .rnf).2 1)) (vec c z d ((G.l1 .rnf).2 2)) = Lt .f c := by
      unfold Lt; norm_E
    exact ⟨fun hℓ => hℓ.trans he, fun hℓ => hℓ.trans he.symm⟩)

theorem facts_sel {m : Mode} {c x d : A} (h : V (.atom (.inl (.sel m))) c x d) :
    Facts (At (.sel m) c x d) (Ss m c x) (Ss m c x) (· = Lt .sel c) :=
  facts_aux h (by simp only [Cc, Yy, Rp, Rn, Ss, Gg, Nn0, Nn1]; norm_E)
    (by simp only [Cc, Yy, Rp, Rn, Ss, Gg, Nn0, Nn1]; norm_E) (fun ℓ => by
    rw [letters_single _ _ rfl]
    have he : E (.letter (.inl (G.l1 (.sel m)).1)) (vec c x d ((G.l1 (.sel m)).2 0))
        (vec c x d ((G.l1 (.sel m)).2 1)) (vec c x d ((G.l1 (.sel m)).2 2)) = Lt .sel c := by
      unfold Lt; norm_E
    exact ⟨fun hℓ => hℓ.trans he, fun hℓ => hℓ.trans he.symm⟩)

theorem facts_ev1 {m : Mode} {c x z : A} (h : V (.atom (.inl (.ev1 m))) c x z) :
    Facts (At (.ev1 m) c x z) (Ss m c x) (Nn1 A) (· = Lt .ev z) :=
  facts_aux h (by simp only [Cc, Yy, Rp, Rn, Ss, Gg, Nn0, Nn1]; norm_E)
    (by simp only [Cc, Yy, Rp, Rn, Ss, Gg, Nn0, Nn1]; norm_E) (fun ℓ => by
    rw [letters_single _ _ rfl]
    have he : E (.letter (.inl (G.l1 (.ev1 m)).1)) (vec c x z ((G.l1 (.ev1 m)).2 0))
        (vec c x z ((G.l1 (.ev1 m)).2 1)) (vec c x z ((G.l1 (.ev1 m)).2 2)) = Lt .ev z := by
      unfold Lt; norm_E
    exact ⟨fun hℓ => hℓ.trans he, fun hℓ => hℓ.trans he.symm⟩)

theorem facts_ev0 {m : Mode} {c x z : A} (h : V (.atom (.inl (.ev0 m))) c x z) :
    Facts (At (.ev0 m) c x z) (Ss m c x) (Nn0 A) (· = Lt .ev z) :=
  facts_aux h (by simp only [Cc, Yy, Rp, Rn, Ss, Gg, Nn0, Nn1]; norm_E)
    (by simp only [Cc, Yy, Rp, Rn, Ss, Gg, Nn0, Nn1]; norm_E) (fun ℓ => by
    rw [letters_single _ _ rfl]
    have he : E (.letter (.inl (G.l1 (.ev0 m)).1)) (vec c x z ((G.l1 (.ev0 m)).2 0))
        (vec c x z ((G.l1 (.ev0 m)).2 1)) (vec c x z ((G.l1 (.ev0 m)).2 2)) = Lt .ev z := by
      unfold Lt; norm_E
    exact ⟨fun hℓ => hℓ.trans he, fun hℓ => hℓ.trans he.symm⟩)

theorem facts_lp {m : Mode} {c x z : A} (h : V (.atom (.inl (.lp m))) c x z) :
    Facts (At (.lp m) c x z) (Ss m c x) (Nn0 A) (· = Lt .lp z) :=
  facts_aux h (by simp only [Cc, Yy, Rp, Rn, Ss, Gg, Nn0, Nn1]; norm_E)
    (by simp only [Cc, Yy, Rp, Rn, Ss, Gg, Nn0, Nn1]; norm_E) (fun ℓ => by
    rw [letters_single _ _ rfl]
    have he : E (.letter (.inl (G.l1 (.lp m)).1)) (vec c x z ((G.l1 (.lp m)).2 0))
        (vec c x z ((G.l1 (.lp m)).2 1)) (vec c x z ((G.l1 (.lp m)).2 2)) = Lt .lp z := by
      unfold Lt; norm_E
    exact ⟨fun hℓ => hℓ.trans he, fun hℓ => hℓ.trans he.symm⟩)

theorem facts_lpg {c x d : A} (h : V (.atom (.inl .lpg)) c x d) :
    Facts (At .lpg c x d) (Ss .pu c x) (Gg x) (· = Lt .lp x) :=
  facts_aux h (by simp only [Cc, Yy, Rp, Rn, Ss, Gg, Nn0, Nn1]; norm_E)
    (by simp only [Cc, Yy, Rp, Rn, Ss, Gg, Nn0, Nn1]; norm_E) (fun ℓ => by
    rw [letters_single _ _ rfl]
    have he : E (.letter (.inl (G.l1 .lpg).1)) (vec c x d ((G.l1 .lpg).2 0))
        (vec c x d ((G.l1 .lpg).2 1)) (vec c x d ((G.l1 .lpg).2 2)) = Lt .lp x := by
      unfold Lt; norm_E
    exact ⟨fun hℓ => hℓ.trans he, fun hℓ => hℓ.trans he.symm⟩)

theorem facts_ln {m : Mode} {c x z : A} (h : V (.atom (.inl (.ln m))) c x z) :
    Facts (At (.ln m) c x z) (Ss m c x) (Nn0 A) (· = Lt .ln z) :=
  facts_aux h (by simp only [Cc, Yy, Rp, Rn, Ss, Gg, Nn0, Nn1]; norm_E)
    (by simp only [Cc, Yy, Rp, Rn, Ss, Gg, Nn0, Nn1]; norm_E) (fun ℓ => by
    rw [letters_single _ _ rfl]
    have he : E (.letter (.inl (G.l1 (.ln m)).1)) (vec c x z ((G.l1 (.ln m)).2 0))
        (vec c x z ((G.l1 (.ln m)).2 1)) (vec c x z ((G.l1 (.ln m)).2 2)) = Lt .ln z := by
      unfold Lt; norm_E
    exact ⟨fun hℓ => hℓ.trans he, fun hℓ => hℓ.trans he.symm⟩)

theorem facts_lng {c x d : A} (h : V (.atom (.inl .lng)) c x d) :
    Facts (At .lng c x d) (Ss .ng c x) (Gg x) (· = Lt .ln x) :=
  facts_aux h (by simp only [Cc, Yy, Rp, Rn, Ss, Gg, Nn0, Nn1]; norm_E)
    (by simp only [Cc, Yy, Rp, Rn, Ss, Gg, Nn0, Nn1]; norm_E) (fun ℓ => by
    rw [letters_single _ _ rfl]
    have he : E (.letter (.inl (G.l1 .lng).1)) (vec c x d ((G.l1 .lng).2 0))
        (vec c x d ((G.l1 .lng).2 1)) (vec c x d ((G.l1 .lng).2 2)) = Lt .ln x := by
      unfold Lt; norm_E
    exact ⟨fun hℓ => hℓ.trans he, fun hℓ => hℓ.trans he.symm⟩)

theorem facts_n0t {a b d : A} (h : V (.atom (.inl .n0t)) a b d) :
    Facts (At .n0t a b d) (Nn0 A) (Nn0 A) (· = Lt .t a) :=
  facts_aux h (by simp only [Cc, Yy, Rp, Rn, Ss, Gg, Nn0, Nn1]; norm_E)
    (by simp only [Cc, Yy, Rp, Rn, Ss, Gg, Nn0, Nn1]; norm_E) (fun ℓ => by
    rw [letters_single _ _ rfl]
    have he : E (.letter (.inl (G.l1 .n0t).1)) (vec a b d ((G.l1 .n0t).2 0))
        (vec a b d ((G.l1 .n0t).2 1)) (vec a b d ((G.l1 .n0t).2 2)) = Lt .t a := by
      unfold Lt; norm_E
    exact ⟨fun hℓ => hℓ.trans he, fun hℓ => hℓ.trans he.symm⟩)

theorem facts_n0f {a b d : A} (h : V (.atom (.inl .n0f)) a b d) :
    Facts (At .n0f a b d) (Nn0 A) (Nn0 A) (· = Lt .f a) :=
  facts_aux h (by simp only [Cc, Yy, Rp, Rn, Ss, Gg, Nn0, Nn1]; norm_E)
    (by simp only [Cc, Yy, Rp, Rn, Ss, Gg, Nn0, Nn1]; norm_E) (fun ℓ => by
    rw [letters_single _ _ rfl]
    have he : E (.letter (.inl (G.l1 .n0f).1)) (vec a b d ((G.l1 .n0f).2 0))
        (vec a b d ((G.l1 .n0f).2 1)) (vec a b d ((G.l1 .n0f).2 2)) = Lt .f a := by
      unfold Lt; norm_E
    exact ⟨fun hℓ => hℓ.trans he, fun hℓ => hℓ.trans he.symm⟩)

theorem facts_choice {x b d : A} (h : V (.atom (.inl .choice)) x b d) :
    Facts (At .choice x b d) (Gg x) (Gg x) (fun ℓ => ℓ = Lt .t x ∨ ℓ = Lt .f x) :=
  facts_aux h (by simp only [Gg]; norm_E) (by simp only [Gg]; norm_E) (fun ℓ => by
    have he1 : E (.letter (.inl .t)) (vec x b d (id 0)) (vec x b d (id 1)) (vec x b d (id 2)) =
        Lt .t x := by unfold Lt; norm_E
    have he2 : E (.letter (.inl .f)) (vec x b d (id 0)) (vec x b d (id 1)) (vec x b d (id 2)) =
        Lt .f x := by unfold Lt; norm_E
    simp only [letsK, G, Option.toList, List.mem_cons, List.mem_nil_iff, or_false,
      Prod.mk.injEq]
    constructor
    · rintro ⟨l, σ, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), rfl⟩
      · exact Or.inl he1
      · exact Or.inr he2
    · rintro (rfl | rfl)
      · exact ⟨.t, id, Or.inl ⟨rfl, rfl⟩, he1.symm⟩
      · exact ⟨.f, id, Or.inr ⟨rfl, rfl⟩, he2.symm⟩)

end PQ
