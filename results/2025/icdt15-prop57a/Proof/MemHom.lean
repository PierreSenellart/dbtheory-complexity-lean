import Proof.MemStruct

/-!
# Homomorphisms and cores, read off the structure

Translation between homomorphisms of read facts (maps on names) and their graphs as
relations on the elements of the structure.
-/

open Problem FirstOrder Language Structure DescriptiveComplexity Spec

set_option linter.unusedSectionVars false

namespace EDMem

variable {A : Type} [Language.editDist.Structure A]

theorem match_mono {G G' : A → A → Prop} (h : ∀ y z, G y z → G' y z) {a b : A}
    (hm : Match G a b) : Match G' a b :=
  ⟨hm.1, hm.2.1, fun p y z hp hy hz => h y z (hm.2.2 p y z hp hy hz)⟩

/-- The fact read off an atom (a default fact if there is none). -/
noncomputable def rfact (ν τ : A → ℕ) (a : A) : Fact :=
  open Classical in if h : ∃ f, FactRead ν τ a f then h.choose else default

theorem rfact_spec {ν τ : A → ℕ} {a : A} (h : ∃ f, FactRead ν τ a f) :
    FactRead ν τ a (rfact ν τ a) := by
  rw [rfact, dite_eq_left h]
  exact h.choose_spec

/-- The map on names whose graph is `G`, through the naming `ν`. -/
noncomputable def liftG (ν : A → ℕ) (G : A → A → Prop) (n : ℕ) : ℕ :=
  open Classical in if h : ∃ p : A × A, ν p.1 = n ∧ G p.1 p.2 then ν h.choose.2 else n

theorem liftG_spec {ν : A → ℕ} (hν : Function.Injective ν) {G : A → A → Prop} (hF : Func G)
    {v w : A} (hvw : G v w) : liftG ν G (ν v) = ν w := by
  have h : ∃ p : A × A, ν p.1 = ν v ∧ G p.1 p.2 := ⟨(v, w), rfl, hvw⟩
  rw [liftG, dite_eq_left h]
  have hs := h.choose_spec
  generalize h.choose = P at hs ⊢
  obtain ⟨e1, e2⟩ := hs
  have hv : P.1 = v := hν e1
  rw [hv] at e2
  rw [hF v P.2 w e2 hvw]

section HT

variable [Fintype A] (hW : WFProp A) {ν τ : A → ℕ} (hν : Function.Injective ν)
  (hτ : Function.Injective τ) {Ans : A → A → Prop} {Atom : A → Prop} {q : CQ}
  (hq : CQRead Ans Atom ν τ q)
include hW hν hτ hq

theorem homC_of_isHom {Atom' S : A → Prop} {X C : DBInstance}
    (hX : ∀ f, f ∈ X ↔ ∃ a, Atom' a ∧ FactRead ν τ a f)
    (hC : ∀ f, f ∈ C ↔ ∃ a, S a ∧ FactRead ν τ a f)
    (hAtom' : ∀ a, Atom' a → ∃ s, EDSym a s)
    {h : ℕ → ℕ} (H : IsHom h X q.answerVars C q.answerVars) :
    HomC Atom' Ans S (fun v w => h (ν v) = ν w) := by
  refine ⟨fun v w w' e e' => hν (e.symm.trans e'), fun a ha => ?_, fun p v hp hv => ?_⟩
  · obtain ⟨f, hf⟩ := exists_factRead hW ν τ (hAtom' a ha)
    have := H.1 f ((hX f).mpr ⟨a, ha, hf⟩)
    obtain ⟨b, hb, hg⟩ := (hC _).mp this
    exact ⟨b, hb, (map_eq_iff hW hτ hf hg h).mp rfl⟩
  · exact (lr_map_eq_self hW hq.1 h).mp H.2 p v hp hv

theorem isHom_of_homC {Atom' S : A → Prop} {X C : DBInstance}
    (hX : ∀ f, f ∈ X ↔ ∃ a, Atom' a ∧ FactRead ν τ a f)
    (hC : ∀ f, f ∈ C ↔ ∃ a, S a ∧ FactRead ν τ a f)
    (hS : ∀ a, S a → ∃ s, EDSym a s)
    {G : A → A → Prop} (H : HomC Atom' Ans S G) :
    IsHom (liftG ν G) X q.answerVars C q.answerVars := by
  refine ⟨fun f hf => ?_, ?_⟩
  · obtain ⟨a, ha, hfa⟩ := (hX f).mp hf
    obtain ⟨b, hb, hm⟩ := H.2.1 a ha
    obtain ⟨g, hg⟩ := exists_factRead hW ν τ (hS b hb)
    have : (f.1, f.2.map (liftG ν G)) = g :=
      (map_eq_iff hW hτ hfa hg _).mpr (match_mono (fun y z hyz => liftG_spec hν H.1 hyz) hm)
    rw [this]
    exact (hC g).mpr ⟨b, hb, hg⟩
  · exact (lr_map_eq_self hW hq.1 _).mpr fun p v hp hv => liftG_spec hν H.1 (H.2.2 p v hp hv)

theorem mem_adom_iff {S : A → Prop} {C : DBInstance}
    (hC : ∀ f, f ∈ C ↔ ∃ a, S a ∧ FactRead ν τ a f) (hS : ∀ a, S a → ∃ s, EDSym a s)
    (n : ℕ) : n ∈ adom C ↔ ∃ w, Adom S w ∧ ν w = n := by
  simp only [adom, Finset.mem_biUnion, List.mem_toFinset]
  constructor
  · rintro ⟨f, hf, hn⟩
    obtain ⟨a, ha, hfa⟩ := (hC f).mp hf
    obtain ⟨p, y, hp, hy, rfl⟩ := (lr_mem hW hfa.2).mp hn
    exact ⟨y, ⟨a, p, ha, hp, hy⟩, rfl⟩
  · rintro ⟨w, ⟨a, p, ha, hp, hw⟩, rfl⟩
    obtain ⟨f, hf⟩ := exists_factRead hW ν τ (hS a ha)
    exact ⟨f, (hC f).mpr ⟨a, ha, hf⟩, (lr_mem hW hf.2).mpr ⟨p, w, hp, hw, rfl⟩⟩

theorem core_iff {S : A → Prop} {C : DBInstance}
    (hC : ∀ f, f ∈ C ↔ ∃ a, S a ∧ FactRead ν τ a f) (hS : ∀ a, S a → ∃ s, EDSym a s) :
    IsCoreExample C q.answerVars ↔ ∀ H, CoreC Ans S H := by
  constructor
  · intro hcore H hH w hw
    have hh := isHom_of_homC hW hν hτ hq hC hC hS hH
    obtain ⟨u, hu, huw⟩ := hcore _ hh _ ((mem_adom_iff hW hν hτ hq hC hS _).mpr ⟨w, hw, rfl⟩)
    obtain ⟨u', hu', rfl⟩ := (mem_adom_iff hW hν hτ hq hC hS _).mp hu
    obtain ⟨a, p, ha, hp, hau⟩ := hu'
    obtain ⟨b, -, hm⟩ := hH.2.1 a ha
    obtain ⟨z, hz⟩ := (hm.2.1 p hp).mp ⟨u', hau⟩
    have hHz := hm.2.2 p u' z hp hau hz
    rw [liftG_spec hν hH.1 hHz] at huw
    rw [← hν huw]
    exact ⟨u', ⟨a, p, ha, hp, hau⟩, hHz⟩
  · intro hcore h hh n hn
    have hH := homC_of_isHom hW hν hτ hq hC hC hS hh
    obtain ⟨w, hw, rfl⟩ := (mem_adom_iff hW hν hτ hq hC hS _).mp hn
    obtain ⟨u, hu, huw⟩ := hcore _ hH w hw
    exact ⟨ν u, (mem_adom_iff hW hν hτ hq hC hS _).mpr ⟨u, hu, rfl⟩, huw⟩

end HT

end EDMem
