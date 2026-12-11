import Proof.SY

/-!
# From instances to structures, part 1

For a finite structure satisfying `WFProp` that reads an instance `x`: the input conditions,
the language, fitting and containment, each restated on the structure.
-/

namespace Bridge

open FirstOrder Language Structure DescriptiveComplexity Problem Spec Read SY

set_option linter.unusedSectionVars false
set_option linter.deprecated false

noncomputable section

open Classical

variable {A : Type} [L.Structure A] [Finite A]

theorem mem_body_iff {S : A → Prop} {body : List Atom} (h : BodyIs S body) (α : Atom) :
    α ∈ body ↔ ∃ a : A, S a ∧ AtomIs a α := by
  rw [← List.count_pos_iff, h.2 α, Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨⟨a, ha⟩⟩, -⟩; exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩; exact ⟨⟨⟨a, ha⟩⟩, inferInstance⟩

theorem mem_pos_iff {pos : List DataExample} (h : PosIs (A := A) pos) (d : DataExample) :
    d ∈ pos ↔ ∃ e : A, Ex e ∧ ExIs e d := by
  rw [← List.count_pos_iff, h.2 d, Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨⟨a, ha⟩⟩, -⟩; exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩; exact ⟨⟨⟨a, ha⟩⟩, inferInstance⟩

/-- The entries of the list of examples correspond to the example elements. -/
theorem exists_sigma {pos : List DataExample} (hpos : PosIs (A := A) pos) :
    ∃ σ : Fin pos.length ≃ {e : A // Ex e}, ∀ k, ExIs (σ k).1 pos[k] := by
  choose rd hrd using fun e : {e : A // Ex e} => hpos.1 e.1 e.2
  have fib : ∀ d, Nonempty ({k : Fin pos.length // pos[k] = d} ≃
      {e : {e : A // Ex e} // rd e = d}) := by
    intro d
    apply Finite.card_eq.mp
    rw [Nat.card_eq_fintype_card, ← count_eq_card, hpos.2 d]
    apply Nat.card_congr
    exact
      { toFun := fun e => ⟨⟨e.1, e.2.1⟩, exIs_unique (hrd _) e.2.2⟩
        invFun := fun e => ⟨e.1.1, e.1.2, by have := hrd e.1; rwa [e.2] at this⟩
        left_inv := fun e => rfl
        right_inv := fun e => rfl }
  refine ⟨Equiv.ofFiberEquiv (fun d => (fib d).some), fun k => ?_⟩
  have := Equiv.ofFiberEquiv_map (fun d => (fib d).some) k
  rw [← this]
  exact hrd _

variable (hW : WFProp A)
include hW

/-! ### Atoms occurring in the instance -/

theorem rep_of_mem {S : A → Prop} {body : List Atom} (h : BodyIs S body) {α : Atom}
    (hα : α ∈ body) : ∃ a : A, S a ∧ AtomIs a α := (mem_body_iff h α).mp hα

theorem fct_rep {pos : List DataExample} (hpos : PosIs (A := A) pos) {f : A} (hf : Fct f) :
    ∃ e d, FactOf f e ∧ Ex e ∧ ExIs e d ∧ d ∈ pos ∧ atomOf f ∈ d.facts := by
  obtain ⟨e, he⟩ := c26 hW f hf
  have hEx := (c24 hW f e he).2
  obtain ⟨d, hd⟩ := hpos.1 e hEx
  refine ⟨e, d, he, hEx, hd, (mem_pos_iff hpos d).mpr ⟨e, hEx, hd⟩, ?_⟩
  exact (hd.1 _).mpr ⟨f, he, atomIs_atomOf hW (Or.inr (Or.inr hf))⟩

theorem inAnnotated_iff {x : Instance} (hx : Reads A x) (α : Atom) :
    InAnnotated x.q x.pos α ↔ ∃ b : A, (QAtom b ∨ Fct b) ∧ AtomIs b α := by
  obtain ⟨-, hqb, hpos, -, -⟩ := hx
  constructor
  · rintro (h | ⟨d, hd, hα⟩)
    · obtain ⟨a, ha, hα⟩ := rep_of_mem hW hqb h
      exact ⟨a, Or.inl ha, hα⟩
    · obtain ⟨e, he, hed⟩ := (mem_pos_iff hpos d).mp hd
      obtain ⟨g, hg, hgα⟩ := (hed.1 α).mp hα
      exact ⟨g, Or.inr (c24 hW g e hg).1, hgα⟩
  · rintro ⟨b, hb | hb, hα⟩
    · exact Or.inl ((mem_body_iff hqb α).mpr ⟨b, hb, hα⟩)
    · obtain ⟨e, d, hfe, -, hed, hd, -⟩ := fct_rep hW hpos hb
      exact Or.inr ⟨d, hd, (hed.1 α).mpr ⟨b, hfe, hα⟩⟩

theorem occurs_iff {x : Instance} (hx : Reads A x) (α : Atom) :
    (InAnnotated x.q x.pos α ∨ α ∈ x.cand.body) ↔ ∃ b : A, Atm b ∧ AtomIs b α := by
  rw [inAnnotated_iff hW hx, mem_body_iff hx.2.2.2.2]
  constructor
  · rintro (⟨b, hb | hb, hα⟩ | ⟨b, hb, hα⟩)
    · exact ⟨b, Or.inl hb, hα⟩
    · exact ⟨b, Or.inr (Or.inr hb), hα⟩
    · exact ⟨b, Or.inr (Or.inl hb), hα⟩
  · rintro ⟨b, hb | hb | hb, hα⟩
    · exact Or.inl ⟨b, Or.inl hb, hα⟩
    · exact Or.inr ⟨b, hb, hα⟩
    · exact Or.inl ⟨b, Or.inr hb, hα⟩

/-! ### Safety and lengths -/

theorem safe_iff {PHd : A → A → Prop} {PB : A → Prop} {p : CQ} (hh : ListIs PHd p.head)
    (hb : BodyIs PB p.body) : p.Safe ↔ ∀ i n, PHd i n → ∃ a j, PB a ∧ Arg a j n := by
  constructor
  · intro hs i n hin
    obtain ⟨hr, hn⟩ := listIs_get hW hh hin
    obtain ⟨α, hα, hv⟩ := hs _ (List.getElem_mem hr)
    obtain ⟨a, ha, haα⟩ := rep_of_mem hW hb hα
    obtain ⟨r, hr', hrv⟩ := List.mem_iff_getElem.mp hv
    obtain ⟨j, n', -, hj, hjn⟩ := haα.2.2.2 r hr'
    subst hj
    obtain ⟨_, hn'⟩ := listIs_get hW haα.2.2 hjn
    refine ⟨a, j, ha, ?_⟩
    have : n' = n := numIs_inj hW hn' (by rw [hrv]; exact hn)
    rw [← this]; exact hjn
  · intro hs v hv
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hv
    obtain ⟨i, n, -, hi, hin⟩ := hh.2 r hr
    obtain ⟨a, j, ha, hajn⟩ := hs i n hin
    obtain ⟨α, hα⟩ := hb.1 a ha
    refine ⟨α, (mem_body_iff hb α).mpr ⟨a, ha, hα⟩, ?_⟩
    obtain ⟨hr1, hn1⟩ := listIs_get hW hα.2.2 hajn
    obtain ⟨_, hn2⟩ := listIs_get hW hh hin
    have : α.args[rank j] = p.head[rank i] := numIs_unique hn1 hn2
    subst hi
    rw [← this]
    exact List.getElem_mem _

theorem length_iff {R R' : A → A → Prop} {l l' : List ℕ} (hl : ListIs R l) (hl' : ListIs R' l') :
    l.length = l'.length ↔ ∀ i, (∃ n, R i n) ↔ (∃ n, R' i n) :=
  ⟨fun h => listIs_positions hW hl hl' h, fun h => length_eq_of_listIs hW hl hl' fun i _ => h i⟩

/-! ### The input conditions -/

theorem wellFormed_iff {x : Instance} (hx : Reads A x) : WellFormed x ↔ SWF (A := A) := by
  obtain ⟨hq, hqb, hpos, hc, hcb⟩ := hx
  unfold WellFormed SWF
  refine and_congr (safe_iff hW hq hqb) (and_congr (safe_iff hW hc hcb)
    (and_congr (length_iff hW hc hq) (and_congr ?_ ?_)))
  · constructor
    · intro h e he i
      obtain ⟨d, hd⟩ := hpos.1 e he
      exact (length_iff hW hd.2 hq).mp (h d ((mem_pos_iff hpos d).mpr ⟨e, he, hd⟩)) i
    · intro h d hd
      obtain ⟨e, he, hed⟩ := (mem_pos_iff hpos d).mp hd
      exact (length_iff hW hed.2 hq).mpr (h e he)
  · constructor
    · intro h a b ha hb hab
      have hα := atomIs_atomOf hW ha
      have hβ := atomIs_atomOf hW hb
      have := h (atomOf a) (atomOf b) ((occurs_iff hW ⟨hq, hqb, hpos, hc, hcb⟩ _).mpr ⟨a, ha, hα⟩)
        ((occurs_iff hW ⟨hq, hqb, hpos, hc, hcb⟩ _).mpr ⟨b, hb, hβ⟩)
        ((rel_eq_iff hW hα hβ).mp hab)
      exact (arity_eq_iff hW hα hβ).mpr this
    · intro h α β hα hβ hr
      obtain ⟨a, ha, haα⟩ := (occurs_iff hW ⟨hq, hqb, hpos, hc, hcb⟩ α).mp hα
      obtain ⟨b, hb, hbβ⟩ := (occurs_iff hW ⟨hq, hqb, hpos, hc, hcb⟩ β).mp hβ
      exact (arity_eq_iff hW haα hbβ).mp (h a b ha hb ((rel_eq_iff hW haα hbβ).mpr hr))

theorem inLanguage_iff {x : Instance} (hx : Reads A x) (hwf : WellFormed x) :
    InLanguage x.q x.pos x.cand ↔ SLang (A := A) := by
  have hcb := hx.2.2.2.2
  unfold InLanguage SLang
  rw [and_iff_right hwf.2.1, and_iff_right hwf.2.2.1]
  constructor
  · intro h c hc
    obtain ⟨γ, hγ⟩ := hcb.1 c hc
    obtain ⟨β, hβ, hr, hl⟩ := h γ ((mem_body_iff hcb γ).mpr ⟨c, hc, hγ⟩)
    obtain ⟨b, hb, hbβ⟩ := (inAnnotated_iff hW hx β).mp hβ
    exact ⟨b, hb, (rel_eq_iff hW hbβ hγ).mpr hr, (arity_eq_iff hW hbβ hγ).mpr hl⟩
  · intro h γ hγ
    obtain ⟨c, hc, hcγ⟩ := rep_of_mem hW hcb hγ
    obtain ⟨b, hb, hr, hl⟩ := h c hc
    have hbβ := atomIs_atomOf hW (a := b) (by rcases hb with hb | hb <;> simp [Atm, hb])
    exact ⟨atomOf b, (inAnnotated_iff hW hx _).mpr ⟨b, hb, hbβ⟩,
      (rel_eq_iff hW hbβ hcγ).mp hr, (arity_eq_iff hW hbβ hcγ).mp hl⟩

/-! ### Homomorphisms -/

variable [Nonempty A]

/-- A CQ read on the structure answers an example read on the structure iff there is a
homomorphism between the elements. -/
theorem answers_iff {PHd : A → A → Prop} {PB : A → Prop} {p : CQ} (hph : ListIs PHd p.head)
    (hpb : BodyIs PB p.body) {TT : A → A → Prop} {TF : A → Prop} {I : Finset Fact}
    {a : List ℕ} (hTT : ListIs TT a) (hI : ∀ α, α ∈ I ↔ ∃ f, TF f ∧ AtomIs f α)
    (hTF : ∀ f, TF f → Atm f) (hlen : p.head.length = a.length) :
    p.Answers I a ↔ ∃ g : A → A,
      (∀ c, PB c → ∃ f, TF f ∧ MapsTo g c f) ∧ ∀ i n, PHd i n → TT i (g n) := by
  constructor
  · rintro ⟨h, hh, hb⟩
    refine ⟨fun n => numOf n (h (numVal n)), fun c hc => ?_, fun i n hin => ?_⟩
    · obtain ⟨γ, hγ⟩ := hpb.1 c hc
      obtain ⟨f, hf, hfγ⟩ := (hI _).mp (hb γ ((mem_body_iff hpb γ).mpr ⟨c, hc, hγ⟩))
      refine ⟨f, hf, (rel_eq_iff hW hγ hfγ).mpr rfl, (arity_eq_iff hW hγ hfγ).mpr (by simp),
        fun i n hin => ?_⟩
      obtain ⟨hr, hv⟩ := listIs_val hW hγ.2.2 hin
      have hi := (c18 hW c i n hin).2.1
      obtain ⟨n', hn'⟩ := (listIs_mem_iff hW hfγ.2.2 hi).mpr (by simpa using hr)
      obtain ⟨_, hn''⟩ := listIs_get hW hfγ.2.2 hn'
      simp only [List.getElem_map, hv] at hn''
      show Arg f i (numOf n (h (numVal n)))
      rw [numOf_of_numIs hW hn'']
      exact hn'
    · obtain ⟨hr, hv⟩ := listIs_val hW hph hin
      have hi := (hph.1 i n hin).1
      obtain ⟨n', hn'⟩ := (listIs_mem_iff hW hTT hi).mpr (by omega)
      obtain ⟨_, hn''⟩ := listIs_get hW hTT hn'
      have : a[rank i] = h (numVal n) := by
        simp only [← hh, List.getElem_map, hv]
      rw [this] at hn''
      simp only
      rw [numOf_of_numIs hW hn'']
      exact hn'
  · rintro ⟨g, hg, hhd⟩
    let d : A := Classical.arbitrary A
    refine ⟨fun m => numVal (g (numOf d m)), ?_, fun γ hγ => ?_⟩
    · apply List.ext_getElem (by simp [hlen])
      intro r h1 h2
      obtain ⟨i, n, -, hi, hin⟩ := hph.2 r (by simpa using h1)
      obtain ⟨hr, hv⟩ := listIs_val hW hph hin
      simp only [List.getElem_map]
      subst hi
      rw [hv, numOf_spec hW (listIs_get hW hph hin).2.1]
      obtain ⟨_, hv'⟩ := listIs_val hW hTT (hhd i n hin)
      exact hv'.symm
    · obtain ⟨c, hc, hcγ⟩ := rep_of_mem hW hpb hγ
      obtain ⟨f, hf, hrel, har, harg⟩ := hg c hc
      have hfφ := atomIs_atomOf hW (hTF f hf)
      rw [hI]
      refine ⟨f, hf, ?_⟩
      have heq : (⟨γ.rel, γ.args.map fun m => numVal (g (numOf d m))⟩ : Fact) = atomOf f := by
        have hl := (arity_eq_iff hW hcγ hfφ).mp har
        cases hφ : atomOf f with
        | mk r args =>
          rw [hφ] at hfφ hl
          congr 1
          · exact (rel_eq_iff hW hcγ hfφ).mp hrel
          · apply List.ext_getElem (by simpa using hl)
            intro k h1 h2
            simp only [List.getElem_map]
            obtain ⟨i, n, -, hi, hin⟩ := hcγ.2.2.2 k (by simpa using h1)
            obtain ⟨_, hv⟩ := listIs_val hW hcγ.2.2 hin
            obtain ⟨_, hv'⟩ := listIs_val hW hfφ.2.2 (harg i n hin)
            simp only at hv'
            subst hi
            rw [hv, numOf_spec hW (c18 hW c i n hin).2.2, hv']
      rw [heq]
      exact hfφ

theorem fitsPos_iff {x : Instance} (hx : Reads A x) (hwf : WellFormed x) :
    FitsPos x.cand x.pos ↔ SFits (A := A) := by
  obtain ⟨hq, hqb, hpos, hc, hcb⟩ := hx
  have key : ∀ e d, Ex e → ExIs e d → d ∈ x.pos → (x.cand.Answers d.facts d.tuple ↔
      ∃ g : A → A, (∀ c, CAtom c → ∃ f, FactOf f e ∧ MapsTo g c f) ∧
        ∀ i n, CHead i n → Tup e i (g n)) := by
    intro e d he hd hdp
    exact answers_iff hW hc hcb hd.2 (fun α => hd.1 α)
      (fun f hf => Or.inr (Or.inr (c24 hW f e hf).1))
      (hwf.2.2.1.trans (hwf.2.2.2.1 d hdp).symm)
  constructor
  · intro h e he
    obtain ⟨d, hd⟩ := hpos.1 e he
    have hdp := (mem_pos_iff hpos d).mpr ⟨e, he, hd⟩
    exact (key e d he hd hdp).mp (h d hdp)
  · intro h d hdp
    obtain ⟨e, he, hd⟩ := (mem_pos_iff hpos d).mp hdp
    exact (key e d he hd hdp).mpr (h e he)

theorem contained_iff' {x : Instance} (hx : Reads A x) (hwf : WellFormed x) :
    Contained x.q x.cand ↔ SCont (A := A) := by
  obtain ⟨hq, hqb, hpos, hc, hcb⟩ := hx
  rw [Core.contained_iff]
  exact answers_iff hW hc hcb hq (fun α => by rw [List.mem_toFinset]; exact mem_body_iff hqb α)
    (fun f hf => Or.inl hf) hwf.2.2.1

end

end Bridge
