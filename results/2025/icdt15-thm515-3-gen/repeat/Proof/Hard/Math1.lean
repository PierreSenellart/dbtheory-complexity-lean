import Proof.Hard.Path

/-!
# The hardness instance: language, `q_max`, edit distances
-/

set_option linter.unusedSimpArgs false

namespace Hard

open Problem

variable {A : Type}

namespace QData

open Classical

variable {D : QData A}

/-! ### Classes -/

/-- Which classes are present. -/
def clsOk (D : QData A) : Cls A → Prop
  | .K c => D.cl c
  | .E false c x => D.cl c ∧ D.b0 x
  | .E true c x => D.cl c ∧ D.b1 x
  | .X x => D.b0 x

theorem mem_cls (hD : D.Good) {κ : Cls A} : κ ∈ D.cls ↔ D.clsOk κ := by
  cases κ with
  | K c => simp [cls, clsOk, List.mem_flatMap, hD.mem]
  | E b c x => cases b <;> simp [cls, clsOk, List.mem_flatMap, hD.mem]
  | X x => simp [cls, clsOk, List.mem_flatMap, hD.mem]

/-- Nodup of a `flatMap` whose pieces are tagged by their index. -/
theorem nodup_flatMap_key {α β : Type} {l : List α} {f : α → List β} (key : β → α)
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup) (hk : ∀ a ∈ l, ∀ y ∈ f a, key y = a) :
    (l.flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨hf, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ hl
  intro a b ha hb hab y hy hy'
  exact hab ((hk a ha y hy).symm.trans (hk b hb y hy'))

theorem ite_nodup {β : Type} (p : Prop) [Decidable p] (b : β) :
    (if p then [b] else []).Nodup := by split <;> simp

def clsKey (_dflt : A) : Cls A → A
  | .K c => c
  | .E _ c _ => c
  | .X x => x

def clsKey2 (_dflt : A) : Cls A → A
  | .K c => c
  | .E _ _ x => x
  | .X x => x

theorem cls_nodup (hD : D.Good) : D.cls.Nodup := by
  have hn := hD.nodup
  unfold cls
  have h1 : (D.as.flatMap fun c => if D.cl c then [Cls.K c] else []).Nodup := by
    refine nodup_flatMap_key (fun κ => match κ with | .K c => c | .E _ c _ => c | .X x => x)
      hn (fun _ _ => ite_nodup _ _) ?_
    intro a _ y hy; split at hy <;> simp_all
  have hE : ∀ b : Bool, ∀ P : A → A → Prop, ∀ [∀ c x, Decidable (P c x)],
      (D.as.flatMap fun c => D.as.flatMap fun x =>
        if P c x then [Cls.E b c x] else []).Nodup := by
    intro b P _
    refine nodup_flatMap_key (fun κ => match κ with | .K c => c | .E _ c _ => c | .X x => x)
      hn ?_ ?_
    · intro c _
      refine nodup_flatMap_key (fun κ => match κ with | .K c => c | .E _ _ x => x | .X x => x)
        hn (fun _ _ => ite_nodup _ _) ?_
      intro a _ y hy; split at hy <;> simp_all
    · intro a _ y hy
      simp only [List.mem_flatMap] at hy
      obtain ⟨x, _, hy⟩ := hy
      split at hy <;> simp_all
  have h4 : (D.as.flatMap fun x => if D.b0 x then [Cls.X x] else []).Nodup := by
    refine nodup_flatMap_key (fun κ => match κ with | .K c => c | .E _ c _ => c | .X x => x)
      hn (fun _ _ => ite_nodup _ _) ?_
    intro a _ y hy; split at hy <;> simp_all
  have hdisj : ∀ (P : Cls A → Prop) (Q : Cls A → Prop) (l l' : List (Cls A)),
      (∀ y ∈ l, P y) → (∀ y ∈ l', Q y) → (∀ y, P y → Q y → False) → l.Disjoint l' := by
    intro P Q l l' hl hl' hPQ y hy hy'
    exact hPQ y (hl y hy) (hl' y hy')
  simp only [List.nodup_append]
  refine ⟨⟨⟨h1, hE false _, ?_⟩, hE true _, ?_⟩, h4, ?_⟩
  · intro a ha b hb
    simp only [List.mem_flatMap] at ha hb
    obtain ⟨_, _, ha⟩ := ha; obtain ⟨_, _, _, _, hb⟩ := hb
    split at ha <;> split at hb <;> simp_all
  · intro a ha b hb
    simp only [List.mem_append, List.mem_flatMap] at ha hb
    obtain ⟨_, _, _, _, hb⟩ := hb
    rcases ha with ⟨_, _, ha⟩ | ⟨_, _, _, _, ha⟩ <;> split at ha <;> split at hb <;> simp_all
  · intro a ha b hb
    simp only [List.mem_append, List.mem_flatMap] at ha hb
    obtain ⟨_, _, hb⟩ := hb
    rcases ha with (⟨_, _, ha⟩ | ⟨_, _, _, _, ha⟩) | ⟨_, _, _, _, ha⟩ <;>
      split at ha <;> split at hb <;> simp_all

theorem card_cls (hD : D.Good) : D.cls.toFinset.card = D.d :=
  List.toFinset_card_of_nodup (cls_nodup hD)

/-! ### Symbols and atoms -/

/-- All the relation symbols. -/
noncomputable def syms (D : QData A) : List ℕ := sR :: D.cls.flatMap D.symsOf

theorem pf_sym {κ : Cls A} {α : Atom} (h : α ∈ D.pf κ) :
    α.1 ∈ D.symsOf κ ∧ ∃ u v, α.2 = [u, v] ∧ u ≠ v := by
  cases κ with
  | K c =>
    simp only [pf, List.mem_singleton] at h; subst h
    exact ⟨by simp [symsOf], _, _, rfl, nm_un_ne' (by decide)⟩
  | E b c x =>
    cases b <;> simp only [pf, List.mem_singleton] at h <;> subst h
    · exact ⟨by simp [symsOf], _, _, rfl, by unfold pU pZ; exact nm_un_ne (by decide)⟩
    · exact ⟨by simp [symsOf], _, _, rfl, by unfold pU pW; exact nm_un_ne (by decide)⟩
  | X x =>
    simp only [pf, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨by simp [symsOf], _, _, rfl, by unfold pZ pK; exact nm_un_ne' (by decide)⟩
    · exact ⟨by simp [symsOf], _, _, rfl, by unfold pZ pK; exact nm_un_ne' (by decide)⟩

theorem nf_sym {κ : Cls A} {α : Atom} (h : α ∈ D.nf κ) :
    α.1 ∈ D.symsOf κ ∧ ∃ u v, α.2 = [u, v] := by
  cases κ with
  | K c =>
    simp only [nf, List.mem_map] at h; obtain ⟨o, -, rfl⟩ := h
    simp [symsOf]
  | E b c x =>
    simp only [nf, List.mem_flatMap, List.mem_map] at h
    obtain ⟨o, -, v, -, rfl⟩ := h
    simp [symsOf]
  | X x =>
    simp [nf, symsOf] at h ⊢
    rcases h with rfl | rfl <;> simp

theorem mf_sym {κ : Cls A} {α : Atom} (h : α ∈ D.mf κ) :
    ∃ κ' ∈ D.cls, κ' ≠ κ ∧ α.1 ∈ D.symsOf κ' ∧ α.2 = [mM, mM] := by
  simp only [mf, List.mem_flatMap] at h
  obtain ⟨κ', hκ', h⟩ := h
  split at h
  · simp at h
  · simp only [List.mem_map] at h
    obtain ⟨s, hs, rfl⟩ := h
    exact ⟨κ', hκ', by assumption, hs, rfl⟩

theorem mem_syms_of_cls {κ : Cls A} (hκ : κ ∈ D.cls) {s : ℕ} (hs : s ∈ D.symsOf κ) :
    s ∈ D.syms := by
  simp only [syms, List.mem_cons, List.mem_flatMap]
  exact Or.inr ⟨κ, hκ, hs⟩

theorem pathF_atom {m : ℕ} {α : Atom} (h : α ∈ pathF m) :
    α.1 = sR ∧ ∃ u v, α.2 = [u, v] ∧ u ≠ v := by
  obtain ⟨i, -, rfl⟩ := mem_pathF.mp h
  exact ⟨rfl, _, _, rfl, fun h => by have := pi_inj h; omega⟩

theorem mem_posEx {α : Atom} :
    α ∈ D.posEx.facts ↔ (∃ κ ∈ D.cls, α ∈ D.pf κ) ∨ α ∈ pathF (D.d + 1) := by
  simp [posEx, List.mem_flatMap]

theorem mem_mainNeg {α : Atom} :
    α ∈ D.mainNeg.facts ↔ (∃ κ ∈ D.cls, α ∈ D.nf κ) ∨ α ∈ pathF D.d := by
  simp [mainNeg, List.mem_flatMap]

theorem mem_forceNeg {κ : Cls A} {α : Atom} :
    α ∈ (D.forceNeg κ).facts ↔ α ∈ D.mf κ ∨ α ∈ pathF D.d := by
  simp [forceNeg]

theorem mem_annotated {β : Atom} : β ∈ annotatedAtoms D.inst ↔
    β ∈ D.qmax.body ∨ β ∈ D.posEx.facts ∨ β ∈ D.mainNeg.facts ∨
      ∃ κ ∈ D.cls, β ∈ (D.forceNeg κ).facts := by
  simp [annotatedAtoms, QData.inst]

/-- Every atom of the annotated query has a symbol of `syms` and two arguments. -/
theorem annotated_ok {β : Atom} (hβ : β ∈ annotatedAtoms D.inst) :
    β.1 ∈ D.syms ∧ β.2.length = 2 := by
  rcases mem_annotated.mp hβ with hβ | hβ | hβ | ⟨κ, hκ, hβ⟩
  · simp only [qmax, List.mem_map] at hβ
    obtain ⟨s, hs, rfl⟩ := hβ
    exact ⟨hs, rfl⟩
  · rcases mem_posEx.mp hβ with ⟨κ, hκ, h⟩ | h
    · obtain ⟨h1, u, v, h2, -⟩ := pf_sym h
      exact ⟨mem_syms_of_cls hκ h1, by simp [h2]⟩
    · obtain ⟨h1, u, v, h2, -⟩ := pathF_atom h
      exact ⟨by simp [syms, h1], by simp [h2]⟩
  · rcases mem_mainNeg.mp hβ with ⟨κ, hκ, h⟩ | h
    · obtain ⟨h1, u, v, h2⟩ := nf_sym h
      exact ⟨mem_syms_of_cls hκ h1, by simp [h2]⟩
    · obtain ⟨h1, u, v, h2, -⟩ := pathF_atom h
      exact ⟨by simp [syms, h1], by simp [h2]⟩
  · rcases mem_forceNeg.mp hβ with h | h
    · obtain ⟨κ', hκ', -, h1, h2⟩ := mf_sym h
      exact ⟨mem_syms_of_cls hκ' h1, by simp [h2]⟩
    · obtain ⟨h1, u, v, h2, -⟩ := pathF_atom h
      exact ⟨by simp [syms, h1], by simp [h2]⟩

theorem mem_schema {s n : ℕ} : (s, n) ∈ schema D.inst ↔ s ∈ D.syms ∧ n = 2 := by
  constructor
  · intro h
    simp only [schema, List.mem_map] at h
    obtain ⟨β, hβ, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨h1, h2⟩ := annotated_ok hβ
    exact ⟨he.1 ▸ h1, he.2 ▸ h2⟩
  · rintro ⟨hs, rfl⟩
    simp only [schema, List.mem_map]
    refine ⟨(s, [1, 1]), ?_, rfl⟩
    rw [mem_annotated]
    left
    simp only [qmax, List.mem_map]
    exact ⟨s, by simpa [syms] using hs, rfl⟩

theorem inLanguage_iff {p : CQ} :
    InLanguage D.inst p ↔ p.answer = [] ∧ ∀ α ∈ p.body, α.1 ∈ D.syms ∧ α.2.length = 2 := by
  simp only [InLanguage, IsCQ, mem_schema]
  have : D.inst.query.answer.length = 0 := rfl
  rw [this, List.length_eq_zero_iff]
  constructor
  · rintro ⟨h1, -, -, h4⟩; exact ⟨h1, h4⟩
  · rintro ⟨h1, h4⟩
    refine ⟨h1, by simp [h1], by simp [h1], h4⟩

theorem atom_pair {α : Atom} (h : α.2.length = 2) : ∃ u v, α = (α.1, [u, v]) := by
  obtain ⟨s, l⟩ := α
  match l, h with
  | [u, v], _ => exact ⟨u, v, rfl⟩

theorem contained_of_inLanguage {p : CQ} (hp : InLanguage D.inst p) : Contained D.qmax p := by
  rw [inLanguage_iff] at hp
  rw [contained_iff]
  refine ⟨fun _ => 1, fun α hα => ?_, by simp [hp.1, qmax]⟩
  obtain ⟨h1, h2⟩ := hp.2 α hα
  obtain ⟨u, v, he⟩ := atom_pair h2
  rw [he, renameAtom_pair]
  simp only [canonicalFacts, qmax, List.mem_toFinset, List.mem_map]
  exact ⟨α.1, by simpa [syms] using h1, rfl⟩

/-! ### Cores of `q_max` and edit distances to it -/

theorem mem_cf_qmax {β : Atom} : β ∈ canonicalFacts D.qmax ↔ β.1 ∈ D.syms ∧ β.2 = [1, 1] := by
  simp only [canonicalFacts, qmax, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩; exact ⟨by simpa [syms] using hs, rfl⟩
  · rintro ⟨hs, he⟩; exact ⟨β.1, by simpa [syms] using hs, by rw [← he]⟩

theorem isCoreOf_qmax {C : Finset Atom} (hC : IsCoreOf D.qmax C) : C = canonicalFacts D.qmax := by
  obtain ⟨hsub, -, ⟨f, hf⟩, -⟩ := hC
  apply le_antisymm hsub
  intro β hβ
  have h1 := hf.1 β hβ
  have h2 := hsub h1
  rw [mem_cf_qmax] at hβ h2
  obtain ⟨s, l⟩ := β
  simp only at hβ
  obtain ⟨-, rfl⟩ := hβ
  simp only [renameAtom, List.map_cons, List.map_nil] at h1 h2
  obtain ⟨-, h2⟩ := h2
  simp only [List.cons.injEq, and_true] at h2
  rw [h2.1] at h1
  exact h1

theorem isCoreOf_qmax_self : IsCoreOf D.qmax (canonicalFacts D.qmax) := by
  refine ⟨subset_refl _, ?_, ⟨id, isHom_id _ _⟩, ⟨id, isHom_id _ _⟩⟩
  intro h hh v hv
  obtain ⟨α, hα, hvα⟩ := hv
  have hα' := (mem_cf_qmax.mp hα)
  rw [hα'.2] at hvα
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hvα
  subst hvα
  have := mem_cf_qmax.mp (hh.1 α hα)
  simp only [renameAtom, hα'.2, List.map_cons, List.map_nil, List.cons.injEq, and_true,
    and_self] at this
  exact ⟨1, ⟨α, hα, by simp [hα'.2]⟩, this.2⟩

/-- Minimal size of a core. -/
noncomputable def mc (p : CQ) : ℕ := sInf {n | ∃ C, IsCoreOf p C ∧ C.card = n}

theorem mc_nonempty (p : CQ) : {n | ∃ C, IsCoreOf p C ∧ C.card = n}.Nonempty := by
  obtain ⟨C, hC⟩ := exists_core p
  exact ⟨_, C, hC, rfl⟩

theorem sInf_add_image (l : ℕ) {S : Set ℕ} (hS : S.Nonempty) :
    sInf ((fun n => l + n) '' S) = l + sInf S := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨_, Nat.sInf_mem hS, rfl⟩
  · apply le_csInf (hS.image _)
    rintro _ ⟨n, hn, rfl⟩
    have := Nat.sInf_le hn
    show l + sInf S ≤ l + n
    omega

theorem renameAtom_injective {ρ : ℕ → ℕ} (hρ : Function.Injective ρ) :
    Function.Injective (renameAtom ρ) := by
  intro α β h
  simp only [renameAtom, Prod.mk.injEq] at h
  exact Prod.ext h.1 (List.map_injective_iff.mpr hρ h.2)

/-- Edit distance from `q_max` to a Boolean query without reflexive binary atoms. -/
theorem editDist_qmax {p : CQ} (hpa : p.answer = [])
    (hirr : ∀ α ∈ p.body, ∃ u v, α.2 = [u, v] ∧ u ≠ v) :
    editDist D.qmax p = (canonicalFacts D.qmax).card + mc p := by
  have hvals : editDistValues D.qmax p =
      (fun n => (canonicalFacts D.qmax).card + n) '' {n | ∃ C, IsCoreOf p C ∧ C.card = n} := by
    ext n
    have key : ∀ (C : Finset Atom) (ρ : Equiv.Perm ℕ), IsCoreOf p C →
        (symmDiff (canonicalFacts D.qmax) (C.image (renameAtom ρ))).card =
          (canonicalFacts D.qmax).card + C.card := by
      intro C ρ hC
      have hdisj : Disjoint (canonicalFacts D.qmax) (C.image (renameAtom ρ)) := by
        rw [Finset.disjoint_left]
        intro β hβ hβ'
        rw [Finset.mem_image] at hβ'
        obtain ⟨α, hα, rfl⟩ := hβ'
        have hαp : α ∈ p.body := mem_canonicalFacts.mp (hC.1 hα)
        obtain ⟨u, v, huv, hne⟩ := hirr α hαp
        have := (mem_cf_qmax.mp hβ).2
        simp only [renameAtom, huv, List.map_cons, List.map_nil, List.cons.injEq,
          and_true] at this
        exact hne (ρ.injective (this.1.trans this.2.symm))
      rw [hdisj.symmDiff_eq_sup, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (renameAtom_injective ρ.injective)]
    constructor
    · rintro ⟨C1, C2, ρ, h1, h2, -, rfl⟩
      rw [isCoreOf_qmax h1]
      exact ⟨C2.card, ⟨C2, h2, rfl⟩, (key C2 ρ h2).symm⟩
    · rintro ⟨m, ⟨C, hC, rfl⟩, rfl⟩
      exact ⟨_, C, 1, isCoreOf_qmax_self, hC, by simp [hpa, qmax], key C 1 hC⟩
  rw [editDist, hvals, sInf_add_image _ (mc_nonempty p)]
  rfl

theorem mc_le_card (p : CQ) : mc p ≤ (canonicalFacts p).card := by
  obtain ⟨C, hC⟩ := exists_core p
  have : mc p ≤ C.card := Nat.sInf_le ⟨C, hC, rfl⟩
  exact this.trans (Finset.card_le_card hC.1)

theorem mc_of_core {p : CQ} (hp : IsCoreExample (canonicalFacts p) p.answer) :
    mc p = (canonicalFacts p).card := by
  apply le_antisymm (mc_le_card p)
  apply le_csInf (mc_nonempty p)
  rintro _ ⟨C, hC, rfl⟩
  rw [isCoreOf_eq_of_core hp hC]

theorem exists_core_card (p : CQ) : ∃ C, IsCoreOf p C ∧ C.card = mc p :=
  Nat.sInf_mem (mc_nonempty p)

end QData

end Hard
