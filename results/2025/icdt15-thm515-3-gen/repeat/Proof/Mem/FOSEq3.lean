import Proof.Mem.FOSEq2

/-!
# First-order shaped conditions: endomorphisms, injections, and the kernel
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Mem

open Problem

variable {W : Type} [Fintype W] [DecidableEq W] [Inhabited W]

namespace PD

variable (P : PD W) (hP : P.Good) {r : Rep W}

include hP

theorem existsN_iff (hr : Rep.OK P r) :
    (∃ N, HomRel (Rep.side P r) (Rep.side P r) N ∧ ¬ Surj (Rep.side P r) N) ↔
      ∃ N, P.intf.HomRR P.hq r N ∧ ¬ P.intf.SurjR r N := by
  classical
  have htm := P.tmOK_of_ok r hr
  have hve : ∀ o o', Rep.OccOK P r o → Rep.OccOK P r o' →
      (r.VE o o' ↔ Rep.rvar P r o = Rep.rvar P r o') := fun o o' ho ho' =>
    (Rep.rvar_eq_iff P r hr ho ho').symm
  set S := Rep.side P r
  have hslot : ∀ o, S.IsSlot o ↔ Rep.OccOK P r o := fun o => Rep.isSlot_iff P r
  have hrel : ∀ o, S.Rel o ↔ Rep.OccOK P r o := P.rel_iff hP hr
  constructor
  · rintro ⟨N, hN, hns⟩
    have hh := isHom_of_homRel hN
    set h := homOf S S N
    -- atoms are sent onto atoms
    have hatom : ∀ a ∈ S.ids, ∃ a' ∈ S.ids, renameAtom h (S.atom a) = S.atom a' := by
      intro a ha
      obtain ⟨a', ha', he⟩ := (S.mem_facts).mp (hh.1 _ ((S.mem_facts).mpr ⟨a, ha, rfl⟩))
      exact ⟨a', ha', he.symm⟩
    have hslotval : ∀ a ∈ S.ids, ∀ a' ∈ S.ids, renameAtom h (S.atom a) = S.atom a' →
        (S.slots a).length = (S.slots a').length ∧
        ∀ (j : ℕ) (hj : j < (S.slots a).length) (hj' : j < (S.slots a').length),
          h (Rep.rvar P r ((S.slots a)[j])) = Rep.rvar P r ((S.slots a')[j]) := by
      intro a _ a' _ he
      simp only [renameAtom, Side.atom, Prod.mk.injEq, List.map_map] at he
      have hl : (S.slots a).length = (S.slots a').length := by
        have := congrArg List.length he.2; simpa using this
      refine ⟨hl, fun j hj hj' => ?_⟩
      have := congrArg (fun l => l[j]?) he.2
      simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj',
        Option.map_some, Option.some.injEq, Function.comp_apply] at this
      exact this
    let N' : Occ W → Occ W → Prop := fun o w => P.intf.OccR r w ∧
      Rep.rvar P r w = h (Rep.rvar P r o)
    refine ⟨N', ⟨fun o w hw => hw.1, ?_, ?_, ?_, ?_⟩, fun hs => hns ?_⟩
    · intro o o' w w' ho ho' he hw hw'
      rw [P.occR_iff r htm] at ho ho'
      have hw1 := (P.occR_iff r htm w).mp hw.1
      have hw2 := (P.occR_iff r htm w').mp hw'.1
      rw [hve w w' hw1 hw2, hw.2, hw'.2, (hve o o' ho ho').mp he]
    · intro o ho
      rw [P.occR_iff r htm] at ho
      obtain ⟨a, ha, hoa⟩ := (hslot o).mpr ho
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hoa
      obtain ⟨a', ha', he⟩ := hatom a ha
      obtain ⟨hl, hv⟩ := hslotval a ha a' ha' he
      refine ⟨(S.slots a')[j]'(by omega), (P.occR_iff r htm _).mpr ((hslot _).mp
        ⟨a', ha', List.getElem_mem _⟩), (hv j hj (by omega)).symm⟩
    · intro a1 a2 ha
      have haS : (a1, a2) ∈ S.ids := by simp [S, Rep.side, ha]
      obtain ⟨a', ha', he⟩ := hatom _ haS
      obtain ⟨hl, hv⟩ := hslotval _ haS a' ha' he
      have ha'A : r.At a'.1 a'.2 := by simpa [S, Rep.side] using ha'
      refine ⟨_, (P.tm_iff r htm (a := (a1, a2)) ha _).mpr rfl, a'.1, a'.2, _, ha'A,
        (P.tm_iff r htm ha'A _).mpr rfl, ?_, ?_, ?_⟩
      · simp only [renameAtom, Side.atom, Prod.mk.injEq] at he
        exact he.1
      · rw [P.aritEq_iff hP]; simpa [S, Rep.side] using hl
      · refine (P.aligned_args_iff hP _ _ (fun b b' => ∀ w, N' (a1, a2, b) w →
          r.VE w (a'.1, a'.2, b'))).mp ?_
        intro j hj hj' w hw
        have hj1 : j < (S.slots (a1, a2)).length := by simpa [S, Rep.side] using hj
        have hj2 : j < (S.slots a').length := by simpa [S, Rep.side] using hj'
        have := hv j hj1 hj2
        simp only [S, Rep.side, List.getElem_map] at this
        have hwv := (P.occR_iff r htm w).mp hw.1
        rw [hve _ _ hwv ⟨ha'A, List.getElem_mem _⟩, hw.2, this]
    · intro t ht o o' ho ho' w hw
      have hok := hr.ans_ok t ht o ho
      have hok' := hr.ans_ok t ht o' ho'
      obtain ⟨hoa, hoa'⟩ := Rep.ansOcc_spec P r hr ht
      have hw1 := (P.occR_iff r htm w).mp hw.1
      rw [hve w o' hw1 hok', hw.2, (hve o _ hok hoa).mp (hr.ans_fun t ht o _ ho hoa'),
        (hve o' _ hok' hoa).mp (hr.ans_fun t ht o' _ ho' hoa')]
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      have := getElem_of_map_eq hh.2 i (by simpa [S, Side.tuple, Rep.side] using hi)
      simpa [S, Side.tuple, Rep.side] using this
    · intro w hw
      obtain ⟨s, hs, w', hw', hwe⟩ := hs w ((P.occR_iff r htm w).mpr ((hslot w).mp hw))
      rw [P.occR_iff r htm] at hs
      obtain ⟨w'', hw''⟩ := hN.total s ((hslot s).mpr hs)
      refine ⟨s, (hslot s).mpr hs, w'', hw'', ?_⟩
      have e1 : h (Rep.rvar P r s) = Rep.rvar P r w'' := homOf_spec hN ((hrel s).mpr hs) hw''
      change Rep.rvar P r w'' = Rep.rvar P r w
      rw [← e1, ← hw'.2]
      exact (hve _ _ ((P.occR_iff r htm _).mp hw'.1) ((hslot w).mp hw)).mp hwe
  · rintro ⟨N, ⟨hran, hf, ht, hat, hans⟩, hns⟩
    simp only [P.occR_iff r htm] at hran hf ht hns
    refine ⟨N, ⟨fun s s' w w' hs hs' he h h' => ?_, fun s hs => ht s ((hslot s).mp hs),
      fun s hs => ht s ((hrel s).mp (Or.inr hs)), fun a ha => ?_, rfl, ?_⟩, fun hs => hns ?_⟩
    · have h1 := (hrel s).mp hs
      have h2 := (hrel s').mp hs'
      exact (hve w w' (hran s w h) (hran s' w' h')).mp (hf s s' w w' h1 h2 ((hve s s' h1 h2).mpr he) h h')
    · have haA : r.At a.1 a.2 := by simpa [S, Rep.side] using ha
      obtain ⟨tm, htm', a1', a2', tm', ha', htm'', e1, e2, e3⟩ := hat a.1 a.2 haA
      rw [(P.tm_iff r htm haA tm).mp htm'] at e1 e2 e3
      have ha'A : r.At (a1', a2').1 (a1', a2').2 := ha'
      rw [(P.tm_iff r htm ha'A tm').mp htm''] at e1 e2 e3
      refine ⟨(a1', a2'), by simp [S, Rep.side, ha'], e1, ?_, ?_⟩
      · simp only [S, Rep.side, List.length_map]; exact (P.aritEq_iff hP _ _).mp e2
      · intro j hj hj' w hw
        simp only [S, Rep.side, List.length_map] at hj hj'
        simp only [S, Rep.side, List.getElem_map] at hw ⊢
        have := (P.aligned_args_iff hP _ _ (fun b b' => ∀ w, N (a.1, a.2, b) w →
          r.VE w (a1', a2', b'))).mpr e3 j hj hj' w hw
        exact (hve _ _ (hran _ _ hw) ⟨ha', List.getElem_mem _⟩).mp this
    · intro j hj hj' w hw
      simp only [S, Rep.side, List.length_map] at hj
      simp only [S, Rep.side, List.getElem_map] at hw ⊢
      have ht' : (P.tl P.hq)[j] ∈ P.tl P.hq := List.getElem_mem _
      obtain ⟨hoa, hoa'⟩ := Rep.ansOcc_spec P r hr ht'
      exact (hve _ _ (hran _ _ hw) hoa).mp (hans _ ht' _ _ hoa' hoa' w hw)
    · intro w hw
      rw [P.occR_iff r htm] at hw
      obtain ⟨s, hs, w', hw', hwe⟩ := hs w ((hslot w).mpr hw)
      exact ⟨s, (P.occR_iff r htm s).mpr ((hslot s).mp hs), w', hw',
        (hve _ _ (hran _ _ hw') hw).mpr hwe⟩

end PD

end Mem
