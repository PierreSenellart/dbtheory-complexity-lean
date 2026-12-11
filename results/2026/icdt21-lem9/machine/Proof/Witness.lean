import Proof.Paths

namespace Proof
open Problem Spec

variable {q : Instance}

def w0 : W := ((.const 0, .const 0), [], [], [], [])

noncomputable def wAB (q : Instance) (s t : Term) : W := ((s, t), [], [], [], [pathOf q s t])

noncomputable def wC (q : Instance) (B : List Atom) (Gt : Term → Term) (f : Atom → Atom) : W :=
  ((.const 0, .const 0), B, (B.flatMap Atom.args).map (fun u => (u, Gt u)), B.map f,
    B.flatMap (fun a => (a.args.zip (f a).args).map (fun xy => pathOf q (mapS q Gt xy.1) xy.2)))

theorem check_w0 (h : ¬ q.WellFormed) : check (q, w0) = true := by
  have : wfB q = false := by rw [← Bool.not_eq_true, wfB_iff]; exact h
  simp [check, this]

theorem wfB_true (h : q.WellFormed) : wfB q = true := wfB_iff.2 h

theorem check_wA (hwf : q.WellFormed) {c c' : ℕ} (hne : c ≠ c')
    (h : Eqv q (.const c) (.const c')) : check (q, wAB q (.const c) (.const c')) = true := by
  simp only [check, wfB_true hwf, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    List.all_eq_true, Bool.or_eq_true]
  refine ⟨fun l hl => ?_, Or.inl ?_⟩
  · simp only [wAB, List.mem_singleton] at hl; subst hl; exact pathOf_valid _ _
  · simp only [checkAB, wAB, Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨conn_of_mem h (by simp), Or.inl ⟨⟨rfl, rfl⟩, by simpa using hne⟩⟩

theorem check_wB (hwf : q.WellFormed) {e : Term × Term} (he : e ∈ q.neqs)
    (h : Eqv q e.1 e.2) : check (q, wAB q e.1 e.2) = true := by
  simp only [check, wfB_true hwf, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    List.all_eq_true, Bool.or_eq_true]
  refine ⟨fun l hl => ?_, Or.inl ?_⟩
  · simp only [wAB, List.mem_singleton] at hl; subst hl; exact pathOf_valid _ _
  · simp only [checkAB, wAB, Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨conn_of_mem h (by simp), Or.inr (by simpa using he)⟩

theorem zip_map_self {α β : Type} (f : α → β) :
    ∀ l : List α, l.zip (l.map f) = l.map (fun a => (a, f a))
  | [] => rfl
  | a :: l => by simp [zip_map_self f l]

theorem check_wC (hwf : q.WellFormed) {B : List Atom} (hB : B ∈ q.negConj) {Gt : Term → Term}
    {f : Atom → Atom}
    (hf : ∀ a ∈ B, f a ∈ q.posAtoms ∧ (f a).pred = a.pred ∧
      ∃ hlen : a.args.length = (f a).args.length,
        ∀ j (hj : j < a.args.length), Eqv q (mapS q Gt (a.args[j])) ((f a).args[j]'(hlen ▸ hj))) :
    check (q, wC q B Gt f) = true := by
  simp only [check, wfB_true hwf, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    List.all_eq_true, Bool.or_eq_true]
  refine ⟨fun l hl => ?_, Or.inr ?_⟩
  · simp only [wC, List.mem_flatMap, List.mem_map] at hl
    obtain ⟨_, _, _, _, rfl⟩ := hl
    exact pathOf_valid _ _
  · simp only [checkC, wC, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.length_map, zip_map_self, List.mem_map]
    refine ⟨⟨?_, by simp⟩, ?_⟩
    · exact decide_eq_true hB
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨hp, hpred, hlen, hj⟩ := hf a ha
    refine ⟨⟨⟨hp, hpred.symm⟩, hlen⟩, ?_⟩
    intro xy hxy
    obtain ⟨j, hj', hxyj⟩ := List.getElem_of_mem hxy
    have hjl : j < a.args.length := by simp at hj'; omega
    simp only [List.getElem_zip, List.getElem_map] at hxyj
    subst hxyj
    have hmap : mapT q ((B.flatMap Atom.args).map (fun u => (u, Gt u))) (a.args[j]) =
        mapS q Gt (a.args[j]) := by
      simp only [mapT, mapS]
      split_ifs
      · rfl
      · exact lookupG_map Gt _ _ (List.mem_flatMap.2 ⟨a, ha, List.getElem_mem _⟩)
    simp only [hmap]
    refine conn_of_mem (hj j hjl) ?_
    simp only [List.mem_flatMap, List.mem_map]
    refine ⟨a, ha, (a.args[j], (f a).args[j]'(hlen ▸ hjl)), ?_, rfl⟩
    have hj2 : j < (a.args.zip (f a).args).length := by simp [← hlen, hjl]
    have := List.getElem_mem hj2
    simpa [List.getElem_zip] using this

end Proof
