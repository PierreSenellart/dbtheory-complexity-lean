import Proof.Inst
import DescriptiveComplexity.Problems.SuccinctReach
import DescriptiveComplexity.PSpaceCompl
import DescriptiveComplexity.RelComposition

/-!
# The reduction from the complement of SUCCINCT-REACH
-/

set_option linter.unusedSectionVars false

namespace Inst

open FirstOrder Language Structure Spec DescriptiveComplexity Tmpl Reg Classical

theorem nd_8 : nd 8 = 4 := by simp [nd, binDigits]
theorem nd_9 : nd 9 = 4 := by simp [nd, binDigits]

theorem toks_rawsT {A : Type} [TL.Structure A] [LinearOrder A] (els : List A) (w : Fin 3 → A) :
    ∀ l : List Tok, l ≠ [] → toks els (rawsT l) w = l
  | [], h => absurd rfl h
  | [t], _ => rfl
  | t :: t' :: l, _ => by
    simp only [rawsT, toks]
    rw [toks_rawsT els w (t' :: l) (by simp)]
    rfl

theorem isRegT_r1T : IsRegT r1T := by
  simp [IsRegT, r1T, FT, cit, chr]

theorem isRegT_r2T : IsRegT r2T := by
  simp [IsRegT, r2T, RT, K1T, K2T, term1T, term2T, clT, qT, sigT, cit, chr, nd_8, nd_9]

theorem wf_rawsT : ∀ l : List Tok, (∀ t ∈ l, t.isReg = false) → WF (rawsT l)
  | [], _ => rfl
  | [t], h => h t (by simp)
  | t :: t' :: l, h => ⟨h t (by simp), wf_rawsT (t' :: l) (fun x hx => h x (by simp [hx]))⟩

def dl (b : Bool) : Tok := .digit .letter b

/-- Binary digits of small numbers. -/
def bdv : ℕ → List Bool
  | 0 => [false] | 1 => [true] | 2 => [true, false] | 3 => [true, true]
  | 8 => [true, false, false, false] | 9 => [true, false, false, true]
  | 10 => [true, false, true, false] | 11 => [true, false, true, true]
  | 12 => [true, true, false, false] | 13 => [true, true, false, true]
  | 14 => [true, true, true, false] | _ => []

theorem bd (n : ℕ) (h : n ≤ 3 ∨ (8 ≤ n ∧ n ≤ 14) := by decide) : binDigits n = bdv n := by
  rcases h with h | ⟨h1, h2⟩
  · interval_cases n <;> simp [binDigits, bdv]
  · interval_cases n <;> simp [binDigits, bdv]

theorem letToks_eq : letToks = [.letMark, dl true, dl false, dl false, dl false,
    .letMark, dl true, dl false, dl false, dl true,
    .letMark, dl true, dl false, dl true, dl false,
    .letMark, dl true, dl false, dl true, dl true,
    .letMark, dl true, dl true, dl false, dl false,
    .letMark, dl true, dl true, dl false, dl true,
    .letMark, dl true, dl true, dl true, dl false] := by
  simp only [letToks, List.flatMap_cons, List.flatMap_nil, numToks, bd 8, bd 9, bd 10, bd 11,
    bd 12, bd 13, bd 14, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.append_nil, dl]
  rfl

theorem wf_T0 : WF T0 := by
  refine ⟨wf_rawsT _ (by rw [Pt, letToks_eq]; decide), ?_, wf_rawsT _ (by decide), ?_,
    wf_rawsT _ (by decide)⟩
  · simp [WF, r1T, FT, cit, chr]
  · simp [WF, r2T, RT, K1T, K2T, term1T, term2T, clT, qT, sigT, cit, chr, nd_8, nd_9]

theorem A0_sort : Gadget.A0.sort (· ≤ ·) = [8, 9, 10, 11, 12, 13, 14] := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Finset.pairwise_sort _ _) (by decide)
  apply List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup _ _) (by decide)
  rw [Finset.sort_toFinset]; decide

theorem instToks_eq (F R : RE) : instToks (Gadget.inst F R) =
    Pt ++ (regToks (Gadget.r1 F) ++ (Mt ++ (regToks (Gadget.r2 R) ++ St))) := by
  simp only [instToks, Gadget.inst, A0_sort, Gadget.gam, List.flatMap_cons, List.flatMap_nil,
    crpqToks, numsToks, atomToks, numToks, bd 0, bd 1, bd 2, bd 3, bdv, Pt, Mt, St, letToks,
    List.map_cons, List.map_nil, List.append_nil, List.append_assoc, List.cons_append,
    List.nil_append, List.singleton_append]

variable {A : Type} [TL.Structure A] [LinearOrder A]

theorem toks_T0 (els : List A) (w : Fin 3 → A) :
    toks els T0 w = instToks (Gadget.inst (Sem.regF els) (Sem.regR els)) := by
  rw [instToks_eq]
  simp only [T0, toks]
  rw [toks_rawsT els w _ (by simp [Pt]), toks_rawsT els w _ (by simp [Mt]),
    toks_rawsT els w _ (by simp [St]), toks_reg els _ isRegT_r1T, toks_reg els _ isRegT_r2T,
    reg_r1T, reg_r2T]

theorem subReady_rawsT (els : List A) (w : Fin 3 → A) :
    ∀ (l : List Tok) (rest : List Tok), SubReady els (rawsT l) w rest
  | [], _ => trivial
  | [_], _ => trivial
  | t :: t' :: l, rest => ⟨trivial, subReady_rawsT els w (t' :: l) rest⟩

theorem subReady_T0 (els : List A) (w : Fin 3 → A) : SubReady els T0 w [] := by
  refine ⟨subReady_rawsT els w _ _, ⟨isRegT_r1T, ?_⟩, subReady_rawsT els w _ _,
    ⟨isRegT_r2T, ?_⟩, subReady_rawsT els w _ _⟩
  · simp only [toks]
    rw [toks_rawsT els w _ (by simp [Mt])]
    exact ⟨_, _, rfl, Or.inr rfl⟩
  · rw [toks_rawsT els w _ (by simp [St])]
    exact ⟨_, _, rfl, Or.inr rfl⟩

/-! ## Letters -/

def Good (r : RE) : Prop := ∀ a ∈ Problem.regLetters r, 8 ≤ a ∧ a ≤ 12

theorem good_char {a : ℕ} (h1 : 8 ≤ a) (h2 : a ≤ 12) : Good (.char a) := by
  intro x hx; simp [Problem.regLetters] at hx; omega
theorem good_plus {x y : RE} (hx : Good x) (hy : Good y) : Good (.plus x y) := by
  intro a ha; simp only [Problem.regLetters, List.mem_append] at ha
  rcases ha with h | h; exacts [hx a h, hy a h]
theorem good_comp {x y : RE} (hx : Good x) (hy : Good y) : Good (.comp x y) := by
  intro a ha; simp only [Problem.regLetters, List.mem_append] at ha
  rcases ha with h | h; exacts [hx a h, hy a h]
theorem good_star {x : RE} (hx : Good x) : Good (.star x) := fun a ha => hx a ha
theorem good_zero : Good .zero := by intro a ha; simp [Problem.regLetters] at ha
theorem good_eps : Good .epsilon := by intro a ha; simp [Problem.regLetters] at ha

theorem good_item {a b : ℕ} (h1 : 8 ≤ a) (h2 : a ≤ 12) (h3 : 8 ≤ b) (h4 : b ≤ 12) :
    Good (item a b) := good_plus (good_char h1 h2) (good_char h3 h4)

theorem good_sigStar : Good sigStar :=
  good_star (good_plus (good_char (by omega) (by omega)) (good_plus (good_char (by omega) (by omega))
    (good_plus (good_char (by omega) (by omega)) (good_plus (good_char (by omega) (by omega))
      (good_char (by omega) (by omega))))))

theorem good_pfold {α : Type} (op : RE → RE → RE)
    (hop : ∀ x y, Good x → Good y → Good (op x y)) (ps : List α) (f : α → RE) (last : RE)
    (hf : ∀ p, Good (f p)) (hl : Good last) : Good (pfold op ps f last) := by
  induction ps with
  | nil => exact hl
  | cons p ps ih => exact hop _ _ (hf p) ih

theorem good_ite (P : Prop) [Decidable P] {a b : ℕ} (h1 : 8 ≤ a ∧ a ≤ 12) (h2 : 8 ≤ b ∧ b ≤ 12) :
    8 ≤ (if P then a else b) ∧ (if P then a else b) ≤ 12 := by
  split <;> assumption

theorem good_regF (els : List A) : Good (Sem.regF els) := by
  have hb : Good (item 8 9) := good_item (by omega) (by omega) (by omega) (by omega)
  refine good_comp (good_item (by omega) (by omega) (by omega) (by omega)) ?_
  refine good_pfold _ (fun _ _ => good_comp) _ _ _ (fun _ => hb) ?_
  refine good_comp (good_star (good_comp (good_item (by omega) (by omega) (by omega) (by omega))
    (good_pfold _ (fun _ _ => good_comp) _ _ _ (fun _ => hb) good_eps))) ?_
  exact good_comp (good_item (by omega) (by omega) (by omega) (by omega))
    (good_pfold _ (fun _ _ => good_comp) _ _ _ (fun _ => hb) good_eps)

theorem good_K1 (els : List A) (s : ℕ) (hs1 : 8 ≤ s) (hs2 : s ≤ 12) : Good (Sem.K1 els s) := by
  refine good_pfold _ (fun _ _ => good_plus) _ _ _ (fun c => ?_) good_zero
  refine good_comp good_sigStar (good_comp (good_item hs1 hs2 hs1 hs2) ?_)
  refine good_pfold _ (fun _ _ => good_comp) _ _ _ (fun p => ?_) good_sigStar
  have h1 := good_ite (Sem.negI c p) (a := 9) (b := 8) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have h2 := good_ite (Sem.posI c p) (a := 8) (b := 9) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  exact good_item h1.1 h1.2 h2.1 h2.2

theorem good_K2 (els : List A) (s : ℕ) (hs1 : 8 ≤ s) (hs2 : s ≤ 12) (b : Bool) :
    Good (Sem.K2 els s b) := by
  have hq : ∀ (b : Bool) (z p : A), Good (item (Sem.qA b z p) (Sem.qB b z p)) := by
    intro b z p
    apply good_item <;> (simp only [Sem.qA, Sem.qB]; split <;> omega)
  refine good_pfold _ (fun _ _ => good_plus) _ _ _ (fun x => ?_) good_zero
  refine good_pfold _ (fun _ _ => good_plus) _ _ _ (fun z => ?_) good_zero
  refine good_comp good_sigStar (good_comp (good_item hs1 hs2 hs1 hs2) ?_)
  refine good_pfold _ (fun _ _ => good_comp) _ _ _ (fun p => hq _ _ _) ?_
  refine good_comp (good_item (by omega) (by omega) (by omega) (by omega)) ?_
  exact good_pfold _ (fun _ _ => good_comp) _ _ _ (fun p => hq _ _ _) good_sigStar

theorem good_regR (els : List A) : Good (Sem.regR els) := by
  refine good_plus (good_K1 els 10 (by omega) (by omega)) (good_plus (good_K1 els 11 (by omega)
    (by omega)) (good_plus (good_K1 els 12 (by omega) (by omega)) (good_plus (good_K2 els 10
    (by omega) (by omega) _) (good_plus (good_K2 els 10 (by omega) (by omega) _) (good_plus
    (good_K2 els 11 (by omega) (by omega) _) (good_K2 els 11 (by omega) (by omega) _))))))

theorem A0_of_good {r : RE} (h : Good r) : ∀ a ∈ Problem.regLetters r, a ∈ Gadget.A0 := by
  intro a ha
  obtain ⟨h1, h2⟩ := h a ha
  interval_cases a <;> decide

theorem regF_words (els : List A) (hnd : els.Nodup) :
    ∀ w ∈ (Sem.regF els).matches', 13 ∉ w ∧ 14 ∉ w := by
  intro w hw
  obtain ⟨β0, βs, βG, rfl⟩ := (Sem.mem_regF els hnd).mp hw
  have := Sem.wordOf_letters els _ (Sem.fCh_sep β0 βs βG)
  exact ⟨fun h => by have := this 13 h; omega, fun h => by have := this 14 h; omega⟩

/-! ## The reduction -/

theorem sorted_univ [Fintype A] :
    ((Finset.univ : Finset A).sort (· ≤ ·)).Pairwise (· < ·) :=
  (Finset.sortedLT_sort _).pairwise

end Inst

namespace Inst

open FirstOrder Language Structure Spec DescriptiveComplexity Tmpl Reg Classical

/-- **The reduction**: from the complement of SUCCINCT-REACH to the minimization problem
restricted to forest-shaped queries, for both fixed parts. -/
noncomputable def red (q : Problem.Param) :
    SUCCINCTREACHᶜ ≤ʳᶠᵒ[≤] (Spec.wellFormed q ⊓ Spec.problem q) where
  Tag := {π // π ∈ slots T0}
  tagFinite := inferInstance
  dim := 3
  toRelInterpretation := Tmpl.interp q T0
  dom_nonempty A _ _ _ _ := by
    haveI := Fintype.ofFinite A
    let els := (Finset.univ : Finset A).sort (· ≤ ·)
    have hall : ∀ a, a ∈ els := fun a => (Finset.mem_sort _).mpr (Finset.mem_univ a)
    obtain ⟨m0, hm0⟩ : ∃ m0 : A, ∀ a : A, m0 ≤ a :=
      ⟨Finset.univ.min' Finset.univ_nonempty, fun a => Finset.min'_le _ _ (Finset.mem_univ a)⟩
    have hne : elems els T0 (fun _ => m0) ≠ [] := by
      intro h
      have := elems_toks els T0 wf_T0 (fun _ => m0)
      rw [h, toks_T0] at this
      simp [instToks_eq, Pt] at this
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
    have hm := (mem_elems els m0 hall T0 (fun _ => m0) (fun _ _ => rfl) e).mp he
    refine ⟨⟨e.1, elems_slots els T0 _ e he⟩, e.2, ?_⟩
    show (domF T0 e.1 ⊓ padF (depth T0 e.1)).Realize e.2
    rw [Formula.realize_inf, realize_padF]
    exact ⟨hm.1, fun j hj y => by rw [hm.2.2 j hj]; exact hm0 y⟩
  correct A _ _ _ _ := by
    haveI := Fintype.ofFinite A
    let els := (Finset.univ : Finset A).sort (· ≤ ·)
    have hall : ∀ a, a ∈ els := fun a => (Finset.mem_sort _).mpr (Finset.mem_univ a)
    have hnd : els.Nodup := Finset.sort_nodup _ _
    obtain ⟨m0, hm0⟩ : ∃ m0 : A, ∀ a : A, m0 ≤ a :=
      ⟨Finset.univ.min' Finset.univ_nonempty, fun a => Finset.min'_le _ _ (Finset.mem_univ a)⟩
    obtain ⟨iso⟩ := mapRel_iso q T0 els m0 (Gadget.inst (Sem.regF els) (Sem.regR els))
      sorted_univ hall hm0 wf_T0 (subReady_T0 els _) (toks_T0 els _)
    rw [(Spec.wellFormed q ⊓ Spec.problem q).iso_invariant iso, ← Spec.faithful q,
      Gadget.isYes_iff q (regF_words els hnd) (A0_of_good (good_regF els))
        (A0_of_good (good_regR els)), Sem.contain_iff els hnd hall]
    rfl

end Inst
