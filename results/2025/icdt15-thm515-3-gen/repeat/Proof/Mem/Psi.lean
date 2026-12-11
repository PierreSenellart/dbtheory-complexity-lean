import Proof.Mem.Rep3

/-!
# The semantic `∃∀∃` statement
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Mem

open Problem

variable {W : Type} [Fintype W] [DecidableEq W] [Inhabited W] {α σ : Type}

/-- The first block: certificates for the candidate. -/
structure R1 (W : Type) where
  c1 : W → Prop
  c2 : W → Prop
  rs : W → W → Prop
  hp : W → W → W → Prop
  hcq : W → W → Prop
  h1 : W → W → Prop
  h2 : W → W → Prop

/-- The second block: a potential counterexample, and the universal checks. -/
structure R2 (W : Type) where
  e1 : W → W → Prop
  e2 : W → W → Prop
  hn : W → W → W → Prop
  rep : Rep W
  Rho : Occ W → W → Prop
  Hp : W → Occ W → W → Prop
  Hc : Occ W → W → Prop

/-- The third block: refutations of the counterexample. -/
structure R3 (W : Type) where
  Hn : W → Occ W → W → Prop
  N : Occ W → Occ W → Prop
  F : W ⊕ W → W ⊕ (W × W) → Prop

namespace PD

variable (P : PD W)

/-- Argument positions of the query. -/
def QArg (w : W) : Prop := ∃ s ∈ P.al P.hq, w ∈ P.args s

noncomputable abbrev SQ : Side W W := P.side P.hq fun _ => True
noncomputable abbrev SC : Side W W := P.side P.hc fun _ => True
noncomputable abbrev SE (e : W) : Side W W := P.side e fun _ => True

theorem answers_side_iff (S : Side α σ) (T : Side W W) {p : CQ}
    (hf : canonicalFacts p = S.facts) (ha : p.answer = S.tuple) {I : Finset Atom} {a : List ℕ}
    (hI : I = T.facts) (ha' : a = T.tuple) :
    Answers p I a ↔ ∃ H, HomRel S T H := by
  rw [answers_iff_hom, hf, ha, hI, ha', exists_homRel_iff]

theorem sq_facts : P.SQ.facts = canonicalFacts P.inst.query := P.side_facts_top _
theorem sc_facts : P.SC.facts = canonicalFacts P.inst.candidate := P.side_facts_top _
theorem se_facts (e : W) : (P.SE e).facts = (P.exOf e).facts.toFinset := P.side_facts_ex _
theorem sq_tuple : P.SQ.tuple = P.inst.query.answer := rfl
theorem sc_tuple : P.SC.tuple = P.inst.candidate.answer := rfl

theorem fits_iff {p : CQ} (S : Side α σ) (hf : canonicalFacts p = S.facts)
    (ha : p.answer = S.tuple) :
    Fits p P.inst.pos P.inst.neg ↔ (∀ e ∈ P.pos, ∃ H, HomRel S (P.SE e) H) ∧
      (∀ e ∈ P.neg, ∀ H, ¬ HomRel S (P.SE e) H) := by
  simp only [Fits, inst, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine and_congr (forall₂_congr fun e _ => ?_) (forall₂_congr fun e _ => ?_)
  · exact answers_side_iff S _ hf ha (P.se_facts e).symm rfl
  · rw [answers_side_iff (p := p) (I := (P.exOf e).facts.toFinset) (a := (P.exOf e).tuple) S
      (P.SE e) hf ha (P.se_facts e).symm rfl]; simp

theorem contained_iff' {p : CQ} (S : Side α σ) (hf : canonicalFacts p = S.facts)
    (ha : p.answer = S.tuple) :
    Contained P.inst.query p ↔ ∃ H, HomRel S P.SQ H := by
  rw [contained_iff]
  exact answers_side_iff S _ hf ha P.sq_facts.symm rfl

/-- A filtered block side describes a core. -/
theorem isCoreOf_side_iff (h : W) (c : W → Prop) :
    IsCoreOf (P.cqOf h) (P.side h c).facts ↔
      (∀ H, HomRel (P.side h c) (P.side h c) H → Surj (P.side h c) H) ∧
        ∃ H, HomRel (P.side h fun _ => True) (P.side h c) H := by
  classical
  have hsub : (P.side h c).facts ⊆ canonicalFacts (P.cqOf h) := by
    intro β hβ
    obtain ⟨a, ha, rfl⟩ := (Side.mem_facts _).mp hβ
    rw [P.side_ids] at ha
    exact mem_canonicalFacts.mpr (List.mem_map.mpr ⟨a, ha.1, rfl⟩)
  unfold IsCoreOf
  rw [← isCoreExample_iff]
  have e1 : (P.cqOf h).answer = (P.side h c).tuple := rfl
  have e2 : (P.side h fun _ => True).facts = canonicalFacts (P.cqOf h) := P.side_facts_top h
  have e3 : (P.side h fun _ => True).tuple = (P.cqOf h).answer := rfl
  constructor
  · rintro ⟨-, h2, ⟨f, hf⟩, -⟩
    refine ⟨by rw [← e1]; exact h2, ?_⟩
    rw [exists_homRel_iff]
    exact ⟨f, by rw [e2, e3]; exact hf⟩
  · rintro ⟨h2, hH⟩
    rw [exists_homRel_iff] at hH
    obtain ⟨f, hf⟩ := hH
    rw [e2, e3] at hf
    exact ⟨hsub, by rw [e1]; exact h2, ⟨f, hf⟩, ⟨id, isHom_id_of_subset hsub _⟩⟩

/-- No two atom positions of `c` carry the same atom. -/
def NoDupAt (h : W) (c : W → Prop) : Prop := Set.InjOn P.atm ((P.side h c).ids : Set W)

/-- The answer condition on a renaming of the candidate. -/
def RsAns (rs : W → W → Prop) : Prop :=
  (P.tl P.hc).length = (P.tl P.hq).length ∧
    ∀ (i : ℕ) (hi : i < (P.tl P.hc).length) (hi' : i < (P.tl P.hq).length),
      ∃ w, rs ((P.tl P.hc)[i]) w ∧ P.val w = P.val ((P.tl P.hq)[i])

/-- The answer condition on a renaming of a representation. -/
def RhoAns (r : Rep W) (Rho : Occ W → W → Prop) : Prop :=
  ∀ t ∈ P.tl P.hq, ∀ o, r.Ans t o → ∃ w, Rho o w ∧ P.val w = P.val t

open Classical in
/-- The symmetric difference of `C₁` and the renamed `C₂`, as tagged positions. -/
noncomputable def Sstar (r1 : R1 W) : Finset (W ⊕ W) :=
  (((P.side P.hq r1.c1).ids.filter fun t =>
      ¬ ∃ a ∈ (P.side P.hc r1.c2).ids, Hit P (P.side P.hc r1.c2) r1.rs a t).map
    Function.Embedding.inl) ∪
  (((P.side P.hc r1.c2).ids.filter fun a =>
      ¬ ∃ t ∈ (P.side P.hq r1.c1).ids, Hit P (P.side P.hc r1.c2) r1.rs a t).map
    Function.Embedding.inr)

open Classical in
/-- The symmetric difference of `C₁` and the renamed representation, as tagged positions. -/
noncomputable def Srep (r1 : R1 W) (r2 : R2 W) : Finset (W ⊕ (W × W)) :=
  (((P.side P.hq r1.c1).ids.filter fun t =>
      ¬ ∃ a ∈ (Rep.side P r2.rep).ids, Hit P (Rep.side P r2.rep) r2.Rho a t).map
    Function.Embedding.inl) ∪
  (((Rep.side P r2.rep).ids.filter fun a =>
      ¬ ∃ t ∈ (P.side P.hq r1.c1).ids, Hit P (Rep.side P r2.rep) r2.Rho a t).map
    Function.Embedding.inr)

theorem card_tagged {β γ : Type} [DecidableEq β] [DecidableEq γ] (X : Finset β) (Y : Finset γ) :
    ((X.map Function.Embedding.inl) ∪ (Y.map Function.Embedding.inr)).card = X.card + Y.card := by
  rw [Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
  rw [Finset.disjoint_left]
  intro z hz hz'
  simp only [Finset.mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hz hz'
  obtain ⟨_, -, rfl⟩ := hz
  obtain ⟨_, -, h⟩ := hz'
  exact Sum.inr_ne_inl h

/-- The semantic kernel. -/
def Psi (r1 : R1 W) (r2 : R2 W) (r3 : R3 W) : Prop :=
  -- the instance and the candidate
  (WellFormed P.inst ∧ InLanguage P.inst P.inst.candidate) ∧
  -- first block
  (P.NoDupAt P.hq r1.c1 ∧ P.NoDupAt P.hc r1.c2 ∧
    HomRel P.SQ (P.side P.hq r1.c1) r1.h1 ∧ HomRel P.SC (P.side P.hc r1.c2) r1.h2 ∧
    (∀ e ∈ P.pos, HomRel P.SC (P.SE e) (r1.hp e)) ∧ HomRel P.SC P.SQ r1.hcq ∧
    RenRel P.val (fun _ => True) P.val P.QArg r1.rs ∧ P.RsAns r1.rs) ∧
  -- universal checks
  ((HomRel (P.side P.hq r1.c1) (P.side P.hq r1.c1) r2.e1 → Surj (P.side P.hq r1.c1) r2.e1) ∧
    (HomRel (P.side P.hc r1.c2) (P.side P.hc r1.c2) r2.e2 → Surj (P.side P.hc r1.c2) r2.e2) ∧
    (∀ e ∈ P.neg, ¬ HomRel P.SC (P.SE e) (r2.hn e))) ∧
  -- the counterexample is not one
  ((¬ Rep.OK P r2.rep ∨ (∃ e ∈ P.pos, ¬ HomRel (Rep.side P r2.rep) (P.SE e) (r2.Hp e)) ∨
      ¬ HomRel (Rep.side P r2.rep) P.SQ r2.Hc ∨
      ¬ RenRel (Rep.rvar P r2.rep) (Rep.OccOK P r2.rep) P.val P.QArg r2.Rho ∨
      ¬ P.RhoAns r2.rep r2.Rho) ∨
    ((∃ e ∈ P.neg, HomRel (Rep.side P r2.rep) (P.SE e) (r3.Hn e)) ∨
      (HomRel (Rep.side P r2.rep) (Rep.side P r2.rep) r3.N ∧ ¬ Surj (Rep.side P r2.rep) r3.N) ∨
      InjRel (· ∈ P.Sstar r1) (· ∈ P.Srep r1 r2) r3.F))

end PD

end Mem
