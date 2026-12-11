import Proof.MemConc

/-!
# Membership: the yes-instances as a list of conditions on positions
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

open Classical

variable {b : Problem.Param} {A : Type} [(L b).Structure A]

/-! ## Consequences of well-formedness -/

variable (b) in
/-- `e` is an example of side `p`. -/
def ExP (p : Bool) (e : A) : Prop := RelMap (L := L b) (Rel.ex p) ![e]

variable (b A) in
/-- What the decoding uses of well-formedness. -/
structure WFProps : Prop where
  lin : LinLt b A
  qwf : ∀ s, (rQ b s : Rd A).WF b
  ewf : ∀ p (e : A), (rE b p e).WF b
  tb_sup : ∀ p (e k j : A), (rE b p e).TB k j → (rE b p e).TL k
  g_sup : ∀ p (e f k j : A), (rE b p e).G f k j → (rE b p e).Ar f k
  distinct : ∀ p (e e' : A), ExP b p e → ExP b p e' → SameEx b p e e' → e = e'

section Extract

variable {L' : FirstOrder.Language.{0, 0}} {M : Type} [L'.Structure M]

theorem of_linSentence (lt : L'.Relations 2) (h : M ⊨ linSentence lt) :
    (∀ x : M, ¬ RelMap lt ![x, x]) ∧
    (∀ x y z : M, RelMap lt ![x, y] → RelMap lt ![y, z] → RelMap lt ![x, z]) ∧
    (∀ x y : M, RelMap lt ![x, y] ∨ x = y ∨ RelMap lt ![y, x]) := by
  simp only [linSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_not, Formula.realize_sup, Formula.realize_rel₂,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr] at h
  exact ⟨fun x => h.1.1 fun _ => x, fun x y z h1 h2 => h.1.2 ![x, y, z] ⟨h1, h2⟩,
    fun x y => h.2 ![x, y]⟩

theorem of_prefix1 (lt : L'.Relations 2) (U : L'.Relations 1) (h : M ⊨ prefix1 lt U) :
    ∀ x y : M, RelMap U ![y] → RelMap lt ![x, y] → RelMap U ![x] := by
  simp only [prefix1, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_rel₁, Formula.realize_rel₂, Term.realize_var,
    Sum.elim_inr] at h
  exact fun x y h1 h2 => h ![x, y] ⟨h1, h2⟩

theorem of_prefix2 (lt rB : L'.Relations 2) (h : M ⊨ prefix2 lt rB) :
    ∀ a x y : M, RelMap rB ![a, y] → RelMap lt ![x, y] → RelMap rB ![a, x] := by
  simp only [prefix2, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_rel₂, Term.realize_var, Sum.elim_inr] at h
  exact fun a x y h1 h2 => h ![a, x, y] ⟨h1, h2⟩

theorem of_prefix3 (lt : L'.Relations 2) (rC : L'.Relations 3) (h : M ⊨ prefix3 lt rC) :
    ∀ a c x y : M, RelMap rC ![a, c, y] → RelMap lt ![x, y] → RelMap rC ![a, c, x] := by
  simp only [prefix3, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_rel, Formula.realize_rel₂, Term.realize_var,
    Sum.elim_inr] at h
  intro a c x y h1 h2
  have := h ![a, c, x, y] ⟨by convert h1 using 2 with j; fin_cases j <;> rfl, h2⟩
  convert this using 2 with j; fin_cases j <;> rfl

theorem of_supp32 (rC : L'.Relations 3) (rB : L'.Relations 2) (h : M ⊨ supp32 rC rB) :
    ∀ a c d : M, RelMap rC ![a, c, d] → RelMap rB ![a, c] := by
  simp only [supp32, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_rel, Formula.realize_rel₂, Term.realize_var, Sum.elim_inr] at h
  intro a c d h1
  exact h ![a, c, d] (by convert h1 using 2 with j; fin_cases j <;> rfl)

theorem of_supp43 (rD : L'.Relations 4) (rC : L'.Relations 3) (h : M ⊨ supp43 rD rC) :
    ∀ a c d e : M, RelMap rD ![a, c, d, e] → RelMap rC ![a, c, d] := by
  simp only [supp43, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_rel] at h
  intro a c d e h1
  have := h ![a, c, d, e] (by convert h1 using 2 with j; fin_cases j <;> rfl)
  convert this using 2 with j; fin_cases j <;> rfl

end Extract

theorem of_distinctExamples (p : Bool) (h : A ⊨ distinctExamples b p) :
    ∀ e e' : A, ExP b p e → ExP b p e' → SameEx b p e e' → e = e' := by
  simp only [distinctExamples, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_rel₁, realize_sameExF, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr] at h
  exact fun e e' h1 h2 h3 => h ![e, e'] ⟨h1, h2, h3⟩

theorem wfProps_of (h : A ⊨ wfSentence b) : WFProps b A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf] at h
  obtain ⟨⟨⟨⟨hlin, hq1⟩, hq2⟩, he1⟩, he2⟩ := h
  have hq : ∀ s, A ⊨ wfQuery b s := by
    intro s; cases s
    · exact hq2
    · exact hq1
  have he : ∀ p, A ⊨ wfExamples b p := by
    intro p; cases p
    · exact he2
    · exact he1
  obtain ⟨h1, h2, h3⟩ := of_linSentence _ hlin
  refine ⟨⟨h1, h2, h3⟩, fun s => ?_, fun p e => ?_, fun p e k j => ?_, fun p e f k j => ?_,
    fun p => ?_⟩
  · have := hq s
    simp only [wfQuery, Sentence.Realize, Formula.realize_inf] at this
    obtain ⟨⟨⟨⟨⟨⟨hh, -⟩, ha⟩, -⟩, -⟩, -⟩, -⟩ := this
    exact ⟨fun a => fun x y hy hxy => of_prefix2 _ _ ha a x y hy hxy,
      fun x y hy hxy => of_prefix1 _ _ hh x y hy hxy⟩
  · have := he p
    simp only [wfExamples, Sentence.Realize, Formula.realize_inf] at this
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, ha⟩, ht⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := this
    exact ⟨fun f => fun x y hy hxy => of_prefix3 _ _ ha e f x y hy hxy,
      fun x y hy hxy => of_prefix2 _ _ ht e x y hy hxy⟩
  · have := he p
    simp only [wfExamples, Sentence.Realize, Formula.realize_inf] at this
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hs⟩, -⟩, -⟩ := this
    exact of_supp32 _ _ hs e k j
  · have := he p
    simp only [wfExamples, Sentence.Realize, Formula.realize_inf] at this
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hs⟩, -⟩, -⟩, -⟩, -⟩ := this
    exact of_supp43 _ _ hs e f k j
  · have := he p
    simp only [wfExamples, Sentence.Realize, Formula.realize_inf] at this
    exact of_distinctExamples p this.2


/-! ## Translation lemmas -/

section Translate

variable [Finite A] [Nonempty A] (hl : LinLt b A)
include hl

omit hl in
theorem Rd.atom_snd (r : Rd A) (a : A) :
    (r.atom b a).2 = lstE b A (r.Ar a) (fun k => numE b A (r.G a k)) := rfl

theorem cq_safe_iff (r : Rd A) (hr : r.WF b) : (r.cq b).Safe ↔ r.Safe := by
  unfold Problem.CQ.Safe Rd.Safe
  simp only [Rd.cq, Rd.tup]
  constructor
  · intro h m hm
    obtain ⟨α, hα, hx⟩ := h _ ((mem_lstE hl _ _ _).mpr ⟨m, hm, rfl⟩)
    obtain ⟨a, ha, rfl⟩ := (mem_lstE hl _ _ _).mp hα
    rw [Rd.atom_snd] at hx
    obtain ⟨k, hk, he⟩ := (mem_lstE hl _ _ _).mp hx
    exact ⟨a, k, ha, hk, fun j => ((numE_eq_iff hl _ _).mp he j).symm⟩
  · intro h x hx
    obtain ⟨m, hm, rfl⟩ := (mem_lstE hl _ _ _).mp hx
    obtain ⟨a, k, ha, hk, he⟩ := h m hm
    refine ⟨r.atom b a, (mem_lstE hl _ _ _).mpr ⟨a, ha, rfl⟩, ?_⟩
    rw [Rd.atom_snd]
    exact (mem_lstE hl _ _ _).mpr ⟨k, hk, ((numE_eq_iff hl _ _).mpr he).symm⟩

theorem tup_length_eq_iff (r r' : Rd A) (hr : r.WF b) (hr' : r'.WF b) :
    (r.tup b).length = (r'.tup b).length ↔ ∀ m, r.TL m ↔ r'.TL m := by
  unfold Rd.tup
  rw [length_lstE hl hr.2, length_lstE hl hr'.2, cnt_eq_iff hl hr.2 hr'.2]

theorem adom_iff (r : Rd A) :
    (∀ a ∈ (r.ex b).2, a ∈ Problem.adom (r.ex b).1) ↔ AdomP r := by
  unfold AdomP Problem.adom
  simp only [Rd.ex, Rd.tup, Set.mem_setOf_eq]
  constructor
  · intro h k hk
    obtain ⟨φ, hφ, hx⟩ := h _ ((mem_lstE hl _ _ _).mpr ⟨k, hk, rfl⟩)
    obtain ⟨f, hf, rfl⟩ := (mem_fsetE hl _ _ _).mp hφ
    rw [Rd.atom_snd] at hx
    obtain ⟨k', hk', he⟩ := (mem_lstE hl _ _ _).mp hx
    exact ⟨f, k', hf, hk', fun j => ((numE_eq_iff hl _ _).mp he j).symm⟩
  · intro h x hx
    obtain ⟨k, hk, rfl⟩ := (mem_lstE hl _ _ _).mp hx
    obtain ⟨f, k', hf, hk', he⟩ := h k hk
    refine ⟨r.atom b f, (mem_fsetE hl _ _ _).mpr ⟨f, hf, rfl⟩, ?_⟩
    rw [Rd.atom_snd]
    exact (mem_lstE hl _ _ _).mpr ⟨k', hk', ((numE_eq_iff hl _ _).mpr he).symm⟩

theorem eval_iff_homSem (s t : Rd A) :
    (t.ex b).2 ∈ (s.cq b).eval (t.ex b).1 ↔ HomSem b s t := by
  unfold Problem.CQ.eval HomSem
  simp only [Set.mem_setOf_eq, Rd.cq, Rd.ex]
  refine exists_congr fun g => and_congr ?_ Iff.rfl
  constructor
  · intro h a ha
    obtain ⟨f, hf, he⟩ := (mem_fsetE hl _ _ _).mp (h _ ((mem_lstE hl _ _ _).mpr ⟨a, ha, rfl⟩))
    exact ⟨f, hf, he⟩
  · intro h α hα
    obtain ⟨a, ha, rfl⟩ := (mem_lstE hl _ _ _).mp hα
    obtain ⟨f, hf, he⟩ := h a ha
    exact (mem_fsetE hl _ _ _).mpr ⟨f, hf, he⟩

theorem cqHom_iff_homSem (s t : Rd A) : Problem.CQHom (s.cq b) (t.cq b) ↔ HomSem b s t := by
  unfold Problem.CQHom HomSem
  simp only [Rd.cq]
  refine exists_congr fun g => and_congr ?_ Iff.rfl
  constructor
  · intro h a ha
    obtain ⟨f, hf, he⟩ := (mem_lstE hl _ _ _).mp (h _ ((mem_lstE hl _ _ _).mpr ⟨a, ha, rfl⟩))
    exact ⟨f, hf, he⟩
  · intro h α hα
    obtain ⟨a, ha, rfl⟩ := (mem_lstE hl _ _ _).mp hα
    obtain ⟨f, hf, he⟩ := h a ha
    exact (mem_lstE hl _ _ _).mpr ⟨f, hf, he⟩

theorem mem_eExs (p : Bool) (d : Problem.DataExample) :
    d ∈ eExs b A p ↔ ∃ e : A, ExP b p e ∧ (rE b p e).ex b = d :=
  mem_fsetE hl _ _ d

end Translate

/-! ## Distinctness of decoded examples -/

section Distinct

variable [Finite A] [Nonempty A] (hw : WFProps b A)
include hw

theorem sameEx_of_eq {p : Bool} {e e' : A} (h : (rE b p e).ex b = (rE b p e').ex b) :
    SameEx b p e e' := by
  have hl := hw.lin
  simp only [Rd.ex, Prod.mk.injEq] at h
  obtain ⟨hf, ht⟩ := h
  unfold Rd.tup at ht
  rw [lstE_eq_iff hl (hw.ewf p e).2 (hw.ewf p e').2] at ht
  have hfact : ∀ f, (rE b p e).T f → ∃ g, (rE b p e').T g ∧ SameFact b p e f e' g := by
    intro f hf'
    have hm : (rE b p e).atom b f ∈ fsetE b A (rE b p e').T ((rE b p e').atom b) := by
      rw [← hf]; exact (mem_fsetE hl _ _ _).mpr ⟨f, hf', rfl⟩
    obtain ⟨g, hg, he⟩ := (mem_fsetE hl _ _ _).mp hm
    refine ⟨g, hg, ?_⟩
    simp only [Rd.atom, Prod.mk.injEq] at he
    obtain ⟨hn, ha⟩ := he
    rw [lstE_eq_iff hl ((hw.ewf p e').1 g) ((hw.ewf p e).1 f)] at ha
    refine ⟨fun j => ((numE_eq_iff hl _ _).mp hn j).symm, fun k => (ha.1 k).symm,
      fun k j => ?_⟩
    by_cases hk : (rE b p e).Ar f k
    · exact ((numE_eq_iff hl _ _).mp (ha.2 k ((ha.1 k).mpr hk)) j).symm
    · constructor
      · intro h'; exact absurd (hw.g_sup p e f k j h') hk
      · intro h'; exact absurd ((ha.1 k).mp (hw.g_sup p e' g k j h')) hk
  have hfact' : ∀ g, (rE b p e').T g → ∃ f, (rE b p e).T f ∧ SameFact b p e f e' g := by
    intro g hg'
    have hm : (rE b p e').atom b g ∈ fsetE b A (rE b p e).T ((rE b p e).atom b) := by
      rw [hf]; exact (mem_fsetE hl _ _ _).mpr ⟨g, hg', rfl⟩
    obtain ⟨f, hf', he⟩ := (mem_fsetE hl _ _ _).mp hm
    refine ⟨f, hf', ?_⟩
    simp only [Rd.atom, Prod.mk.injEq] at he
    obtain ⟨hn, ha⟩ := he
    rw [lstE_eq_iff hl ((hw.ewf p e).1 f) ((hw.ewf p e').1 g)] at ha
    refine ⟨fun j => (numE_eq_iff hl _ _).mp hn j, fun k => ha.1 k, fun k j => ?_⟩
    by_cases hk : (rE b p e).Ar f k
    · exact (numE_eq_iff hl _ _).mp (ha.2 k hk) j
    · constructor
      · intro h'; exact absurd (hw.g_sup p e f k j h') hk
      · intro h'; exact absurd ((ha.1 k).mpr (hw.g_sup p e' g k j h')) hk
  refine ⟨hfact, hfact', ht.1, fun k j => ?_⟩
  by_cases hk : (rE b p e).TL k
  · exact (numE_eq_iff hl _ _).mp (ht.2 k hk) j
  · constructor
    · intro h'; exact absurd (hw.tb_sup p e k j h') hk
    · intro h'; exact absurd ((ht.1 k).mpr (hw.tb_sup p e' k j h')) hk

/-- An enumeration of the examples of side `p` without repetitions, of length the number of
examples. -/
theorem exists_enum (p : Bool) :
    ∃ (k : ℕ) (ev : Fin k → A), (∀ i, ExP b p (ev i)) ∧ (∀ x, ExP b p x → ∃ i, x = ev i) ∧
      (eExs b A p).card = k := by
  have hl := hw.lin
  let S : Finset ℕ := (Finset.range (Nat.card A)).filter fun i => ExP b p (elt (A := A) b i)
  refine ⟨S.card, fun i => elt b (S.equivFin.symm i).1, fun i => ?_, fun x hx => ?_, ?_⟩
  · have := (S.equivFin.symm i).2
    simp only [S, Finset.mem_filter] at this
    exact this.2
  · have hS : rank b A x ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨rank_lt_card hl x, by rwa [elt_rank hl]⟩
    refine ⟨S.equivFin ⟨_, hS⟩, ?_⟩
    simp [elt_rank hl]
  · unfold eExs fsetE fset
    rw [Finset.card_image_of_injOn]
    · rfl
    · intro i hi i' hi' he
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq,
        decide_eq_true_eq] at hi hi'
      have := hw.distinct p _ _ hi.2 hi'.2 (sameEx_of_eq hw he)
      have := congrArg (rank b A) this
      rwa [rank_elt hl hi.1, rank_elt hl hi'.1] at this

end Distinct


/-! ## The conditions -/

section Main

variable [Finite A] [Nonempty A]

variable (b A) in
/-- Every symbol of `q'` occurs in `q` or in an example. -/
def SymP : Prop :=
  ∀ a : A, (rQ b false).T a → (∃ a', (rQ b true).T a' ∧ SameSym (rQ b false) a (rQ b true) a') ∨
    ∃ (p : Bool) (e f : A), ExP b p e ∧ (rE b p e).T f ∧ SameSym (rQ b false) a (rE b p e) f

variable (b) in
/-- `ev` enumerates the examples of side `p`. -/
def Cover (p : Bool) {n : ℕ} (ev : Fin n → A) : Prop :=
  (∀ i, ExP b p (ev i)) ∧ ∀ x, ExP b p x → ∃ i, x = ev i

variable (b A) in
/-- The first-order conditions. -/
def CondsFO : Prop :=
  (rQ b true : Rd A).Safe ∧ (rQ b false : Rd A).Safe ∧
    (∀ m : A, (rQ b false).TL m ↔ (rQ b true).TL m) ∧
    (∀ p (e : A), ExP b p e → (∀ m, (rE b p e).TL m ↔ (rQ b true).TL m) ∧ AdomP (rE b p e)) ∧
    SymP b A

variable (b A) in
/-- The bound on the number of examples, and the homomorphism from the product. -/
def BoundProd : Prop :=
  ∃ k1 k2 : ℕ, k1 + k2 ≤ b ∧ ∃ ev : Fin k1 → A, Cover b true ev ∧
    ∃ ev' : Fin k2 → A, Cover b false ev' ∧
      ∃ F, PKernel (rQ b true) (rQ b false) (fun i => rE b true (ev i)) F

variable (b A) in
/-- The conditions checked by the `Σ₁` sentence. -/
def CondsS : Prop :=
  CondsFO b A ∧ BoundProd b A ∧
    (∀ e : A, ExP b true e → ∃ H, Kernel (rQ b false) (rE b true e) H) ∧
    (∃ H, Kernel (rQ b false : Rd A) (rQ b true) H)

variable (b A) in
/-- The condition checked by the `Π₁` sentence. -/
def CondsN : Prop :=
  ∀ e : A, ExP b false e → ¬ ∃ H, Kernel (rQ b false) (rE b false e) H

theorem isYes_iff (hw : WFProps b A) : Problem.IsYes b (eInst b A) ↔ CondsS b A ∧ CondsN b A := by
  have hl := hw.lin
  have hq := hw.qwf
  have he := hw.ewf
  have memE : ∀ d, d ∈ (eInst b A).E.pos ∪ (eInst b A).E.neg ↔
      ∃ (p : Bool) (e : A), ExP b p e ∧ (rE b p e).ex b = d := by
    intro d
    rw [Finset.mem_union]
    change d ∈ eExs b A true ∨ d ∈ eExs b A false ↔ _
    rw [mem_eExs hl, mem_eExs hl]
    constructor
    · rintro (⟨e, h1, h2⟩ | ⟨e, h1, h2⟩)
      · exact ⟨true, e, h1, h2⟩
      · exact ⟨false, e, h1, h2⟩
    · rintro ⟨p, e, h1, h2⟩
      cases p
      · exact Or.inr ⟨e, h1, h2⟩
      · exact Or.inl ⟨e, h1, h2⟩
  have harity : (eInst b A).q'.arity = (eInst b A).q.arity ↔
      ∀ m : A, (rQ b false).TL m ↔ (rQ b true).TL m :=
    tup_length_eq_iff hl _ _ (hq false) (hq true)
  have hWF : Problem.WellFormed (eInst b A) ↔ (rQ b true : Rd A).Safe ∧ (rQ b false : Rd A).Safe ∧
      (∀ m : A, (rQ b false).TL m ↔ (rQ b true).TL m) ∧
      (∀ p (e : A), ExP b p e → (∀ m, (rE b p e).TL m ↔ (rQ b true).TL m) ∧ AdomP (rE b p e)) := by
    unfold Problem.WellFormed
    rw [show (eInst b A).q = (rQ b true : Rd A).cq b from rfl,
      show (eInst b A).q' = (rQ b false : Rd A).cq b from rfl,
      cq_safe_iff hl _ (hq true), cq_safe_iff hl _ (hq false)]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr harity ?_))
    constructor
    · intro h p e hpe
      have := h _ ((memE _).mpr ⟨p, e, hpe, rfl⟩)
      exact ⟨(tup_length_eq_iff hl _ _ (he p e) (hq true)).mp this.1, (adom_iff hl _).mp this.2⟩
    · intro h d hd
      obtain ⟨p, e, hpe, rfl⟩ := (memE d).mp hd
      exact ⟨(tup_length_eq_iff hl _ _ (he p e) (hq true)).mpr (h p e hpe).1,
        (adom_iff hl _).mpr (h p e hpe).2⟩
  have hSym : ((rQ b false : Rd A).cq b).symbols ⊆ ((rQ b true : Rd A).cq b).symbols ∪
      (eInst b A).E.symbols ↔ SymP b A := by
    constructor
    · intro h a ha
      have hm := h ⟨_, (mem_lstE hl _ _ _).mpr ⟨a, ha, rfl⟩, rfl⟩
      rcases hm with ⟨β, hβ, hs⟩ | ⟨d, hd, f, hf, hs⟩
      · obtain ⟨a', ha', rfl⟩ := (mem_lstE hl _ _ _).mp hβ
        exact Or.inl ⟨a', ha', (relSym_iff hl _ _ (hq false) (hq true) a a').mp hs⟩
      · obtain ⟨p, e, hpe, rfl⟩ := (memE d).mp hd
        obtain ⟨f', hf', rfl⟩ := (mem_fsetE hl _ _ _).mp hf
        exact Or.inr ⟨p, e, f', hpe, hf', (relSym_iff hl _ _ (hq false) (he p e) a f').mp hs⟩
    · rintro h _ ⟨α, hα, rfl⟩
      obtain ⟨a, ha, rfl⟩ := (mem_lstE hl _ _ _).mp hα
      rcases h a ha with ⟨a', ha', hs⟩ | ⟨p, e, f, hpe, hf, hs⟩
      · exact Or.inl ⟨_, (mem_lstE hl _ _ _).mpr ⟨a', ha', rfl⟩,
          (relSym_iff hl _ _ (hq false) (hq true) a a').mpr hs⟩
      · exact Or.inr ⟨_, (memE _).mpr ⟨p, e, hpe, rfl⟩, _,
          (mem_fsetE hl _ _ _).mpr ⟨f, hf, rfl⟩, (relSym_iff hl _ _ (hq false) (he p e) a f).mpr hs⟩
  have hFits : (rQ b false : Rd A).Safe → (Problem.Fits ((rQ b false : Rd A).cq b) (eInst b A).E ↔
      (∀ e : A, ExP b true e → ∃ H, Kernel (rQ b false) (rE b true e) H) ∧ CondsN b A) := by
    intro hs
    unfold Problem.Fits CondsN
    refine and_congr ⟨fun h e hpe => ?_, fun h d hd => ?_⟩ ⟨fun h e hpe => ?_, fun h d hd => ?_⟩
    · have := h _ ((mem_eExs hl true _).mpr ⟨e, hpe, rfl⟩)
      rw [eval_iff_homSem hl, homSem_iff_kernel hl _ _ (hq false) (he true e) hs] at this
      exact this
    · obtain ⟨e, hpe, rfl⟩ := (mem_eExs hl true _).mp hd
      rw [eval_iff_homSem hl, homSem_iff_kernel hl _ _ (hq false) (he true e) hs]
      exact h e hpe
    · have := h _ ((mem_eExs hl false _).mpr ⟨e, hpe, rfl⟩)
      rw [eval_iff_homSem hl, homSem_iff_kernel hl _ _ (hq false) (he false e) hs] at this
      exact this
    · obtain ⟨e, hpe, rfl⟩ := (mem_eExs hl false _).mp hd
      rw [eval_iff_homSem hl, homSem_iff_kernel hl _ _ (hq false) (he false e) hs]
      exact h e hpe
  have hCont : (rQ b false : Rd A).Safe → (Problem.Contained ((rQ b true : Rd A).cq b)
      ((rQ b false : Rd A).cq b) ↔ ∃ H, Kernel (rQ b false : Rd A) (rQ b true) H) := by
    intro hs
    rw [Problem.contained_iff_hom, cqHom_iff_homSem hl,
      homSem_iff_kernel hl _ _ (hq false) (hq true) hs]
  -- the generalization, for a covering enumeration
  have hGen : ∀ {k1 : ℕ} (ev : Fin k1 → A), Cover b true ev →
      (∀ p (e : A), ExP b p e → ∀ m, (rE b p e).TL m ↔ (rQ b true).TL m) →
      (∀ m : A, (rQ b false).TL m ↔ (rQ b true).TL m) → (rQ b false : Rd A).Safe →
      (Problem.IsCodGeneralization (eInst b A).q (eInst b A).E (eInst b A).q' ↔
        SymP b A ∧ (∀ e : A, ExP b true e → ∃ H, Kernel (rQ b false) (rE b true e) H) ∧
          CondsN b A ∧ (∃ H, Kernel (rQ b false : Rd A) (rQ b true) H) ∧
          ∃ F, PKernel (rQ b true) (rQ b false) (fun i => rE b true (ev i)) F) := by
    intro k1 ev hcov htl htl' hs
    have hex : ∀ d, d ∈ (eInst b A).E.pos ↔ ∃ i, (fun i => (rE b true (ev i)).ex b) i = d := by
      intro d
      change d ∈ eExs b A true ↔ _
      rw [mem_eExs hl]
      constructor
      · rintro ⟨e, hpe, rfl⟩
        obtain ⟨i, rfl⟩ := hcov.2 e hpe
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨ev i, hcov.1 i, rfl⟩
    rw [Problem.isCodGeneralization_iff _ _ _ _ hex]
    rw [show (eInst b A).q = (rQ b true : Rd A).cq b from rfl,
      show (eInst b A).q' = (rQ b false : Rd A).cq b from rfl,
      prodHom_iff_pkernel hl _ _ _ (hq true) (hq false) (fun i => he true (ev i))
        (fun i m => htl true (ev i) (hcov.1 i) m) htl', hFits hs, hCont hs]
    have hcand : Problem.Candidate ((rQ b true : Rd A).cq b) (eInst b A).E
        ((rQ b false : Rd A).cq b) ↔ SymP b A := by
      unfold Problem.Candidate
      rw [cq_safe_iff hl _ (hq false), ← hSym]
      exact ⟨fun h => h.2.2, fun h => ⟨hs, harity.mpr htl', h⟩⟩
    rw [hcand]
    tauto
  unfold Problem.IsYes CondsS CondsFO
  rw [hWF]
  constructor
  · rintro ⟨⟨hsq, hsq', htl', hex⟩, hnum, hgen⟩
    obtain ⟨k1, ev, hc1, hc1', hcard1⟩ := exists_enum hw true
    obtain ⟨k2, ev', hc2, hc2', hcard2⟩ := exists_enum hw false
    have := (hGen ev ⟨hc1, hc1'⟩ (fun p e h => (hex p e h).1) htl' hsq').mp hgen
    refine ⟨⟨⟨hsq, hsq', htl', hex, this.1⟩, ⟨k1, k2, ?_, ev, ⟨hc1, hc1'⟩, ev', ⟨hc2, hc2'⟩,
      this.2.2.2.2⟩, this.2.1, this.2.2.2.1⟩, this.2.2.1⟩
    unfold Problem.Instance.numExamples at hnum
    change (eExs b A true).card + (eExs b A false).card ≤ b at hnum
    omega
  · rintro ⟨⟨⟨hsq, hsq', htl', hex, hsym⟩, ⟨k1, k2, hk, ev, hc1, ev', hc2, hF⟩, hpos, hH⟩, hneg⟩
    refine ⟨⟨hsq, hsq', htl', hex⟩, ?_, (hGen ev hc1 (fun p e h => (hex p e h).1) htl' hsq').mpr
      ⟨hsym, hpos, hneg, hH, hF⟩⟩
    have hcard : ∀ (p : Bool) {k : ℕ} (ev : Fin k → A), Cover b p ev → (eExs b A p).card ≤ k := by
      intro p k ev hc
      have hsub : eExs b A p ⊆ Finset.univ.image fun i => (rE b p (ev i)).ex b := by
        intro d hd
        obtain ⟨e, hpe, rfl⟩ := (mem_eExs hl p d).mp hd
        obtain ⟨i, rfl⟩ := hc.2 e hpe
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    unfold Problem.Instance.numExamples
    change (eExs b A true).card + (eExs b A false).card ≤ b
    have := hcard true ev hc1
    have := hcard false ev' hc2
    omega

end Main

end Spec
