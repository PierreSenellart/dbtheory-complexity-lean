import Proof.Defs
import Proof.Generic

namespace Reduction

open Problem Cslib.Logic.PL

variable (φ : CNF ℕ)

theorem mem_program {R : Rule} : R ∈ program φ ↔ R = bRuleP 0 ∨ R = bRuleP 1 ∨ R = qRuleP φ ∨
    ∃ c j, (c, j) ∈ φ.zipIdx ∧ (R = recRuleP j c ∨ ∃ l ∈ c, R = litRuleP j c l) := by
  simp only [program, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, clauseRulesP, List.mem_map, or_assoc]
  refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl ?_))
  constructor
  · rintro ⟨⟨c, j⟩, h, hR⟩
    refine ⟨c, j, h, ?_⟩
    rcases hR with hR | ⟨l, hl, rfl⟩
    · exact Or.inl hR
    · exact Or.inr ⟨l, hl, rfl⟩
  · rintro ⟨c, j, h, hR⟩
    refine ⟨(c, j), h, ?_⟩
    rcases hR with hR | ⟨l, hl, rfl⟩
    · exact Or.inl hR
    · exact Or.inr ⟨l, hl, rfl⟩

theorem isIDB_iff (p : ℕ) : isIDB (program φ) p = true ↔
    ∃ R ∈ program φ, R.head.pred = p ∧ R.body ≠ [] := by
  simp [isIDB, List.any_eq_true]

theorem isIDB_zero : isIDB (program φ) 0 = true :=
  (isIDB_iff φ 0).2 ⟨bRuleP 0, (mem_program φ).2 (Or.inl rfl), rfl, by simp [bRuleP]⟩

theorem isIDB_two : isIDB (program φ) 2 = true :=
  (isIDB_iff φ 2).2 ⟨qRuleP φ, (mem_program φ).2 (Or.inr (Or.inr (Or.inl rfl))), rfl,
    by simp [qRuleP]⟩

theorem isIDB_sat {c : Clause ℕ} {j : ℕ} (h : (c, j) ∈ φ.zipIdx) :
    isIDB (program φ) (j + 3) = true :=
  (isIDB_iff φ _).2 ⟨recRuleP j c,
    (mem_program φ).2 (Or.inr (Or.inr (Or.inr ⟨c, j, h, Or.inl rfl⟩))), rfl, by simp [recRuleP]⟩

theorem isIDB_one : isIDB (program φ) 1 = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨R, hR, hp, -⟩ := (isIDB_iff φ 1).1 h
  rcases (mem_program φ).1 hR with rfl | rfl | rfl | ⟨c, j, -, rfl | ⟨l, -, rfl⟩⟩ <;>
    simp [bRuleP, qRuleP, recRuleP, clAtom, litRuleP] at hp

theorem mem_zipIdx_eq {c c' : Clause ℕ} {j : ℕ} (h : (c, j) ∈ φ.zipIdx) (h' : (c', j) ∈ φ.zipIdx) :
    c = c' := by
  rw [List.mem_zipIdx_iff_getElem?] at h h'
  rw [h] at h'
  exact Option.some.inj h'

theorem idb_bRule (c : ℕ) : idbAtoms (program φ) (bRuleP c) = [] := by
  simp [idbAtoms, bRuleP, isIDB_one]

theorem idb_qRule : idbAtoms (program φ) (qRuleP φ) = (qRuleP φ).body := by
  simp only [idbAtoms, List.filter_eq_self]
  intro a ha
  simp only [qRuleP, List.mem_cons, List.mem_map] at ha
  rcases ha with rfl | ⟨⟨c, j⟩, hp, rfl⟩
  · exact isIDB_zero φ
  · exact isIDB_sat φ hp

theorem idb_recRule {c : Clause ℕ} {j : ℕ} (h : (c, j) ∈ φ.zipIdx) :
    idbAtoms (program φ) (recRuleP j c) = [clAtom j c] := by
  simp [idbAtoms, recRuleP, clAtom, isIDB_sat φ h]

theorem idb_litRule (c : Clause ℕ) (j : ℕ) (l : Literal ℕ) :
    idbAtoms (program φ) (litRuleP j c l) = (litRuleP j c l).body := by
  simp only [idbAtoms, List.filter_eq_self]
  intro a ha
  simp only [litRuleP, List.mem_map] at ha
  obtain ⟨t, -, rfl⟩ := ha
  exact isIDB_zero φ

theorem edb_nil {R : Rule} (hR : R ∈ program φ) :
    ∀ a ∈ R.body, isIDB (program φ) a.pred = false → a.args = [] := by
  intro a ha hidb
  rcases (mem_program φ).1 hR with rfl | rfl | rfl | ⟨c, j, hcj, rfl | ⟨l, -, rfl⟩⟩
  · simp only [bRuleP, List.mem_singleton] at ha; subst ha; rfl
  · simp only [bRuleP, List.mem_singleton] at ha; subst ha; rfl
  · have : a ∈ idbAtoms (program φ) (qRuleP φ) := by rw [idb_qRule]; exact ha
    simp [idbAtoms, hidb] at this
  · have : a ∈ idbAtoms (program φ) (recRuleP j c) := by
      simp only [idbAtoms, List.mem_filter]; exact ⟨ha, by
        simp only [recRuleP, List.mem_singleton] at ha; subst ha; exact isIDB_sat φ hcj⟩
    simp [idbAtoms, hidb] at this
  · have : a ∈ idbAtoms (program φ) (litRuleP j c l) := by rw [idb_litRule]; exact ha
    simp [idbAtoms, hidb] at this


theorem mem_termVars {v : ℕ} {ts : List Term} : v ∈ termVars ts ↔ Term.var v ∈ ts := by
  simp only [termVars, List.mem_filterMap]
  constructor
  · rintro ⟨t, ht, h⟩
    cases t with
    | var w => simp only [Option.some.injEq] at h; subst h; exact ht
    | const c => simp at h
  · intro h
    exact ⟨_, h, rfl⟩

theorem exists_zipIdx {c : Clause ℕ} (h : c ∈ φ) : ∃ j, (c, j) ∈ φ.zipIdx := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 h
  exact ⟨j, List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hj)⟩

theorem mem_vars {v : ℕ} : v ∈ φ.vars ↔ ∃ c ∈ φ, ∃ l ∈ c, l.1 = v := by
  simp [CNF.vars, List.mem_flatten]

theorem safe_all : (program φ).all Rule.safe = true := by
  rw [List.all_eq_true]
  intro R hR
  simp only [Rule.safe, List.all_eq_true, List.any_eq_true, List.contains_iff_mem, mem_termVars]
  intro v hv
  rcases (mem_program φ).1 hR with rfl | rfl | rfl | ⟨c, j, hcj, rfl | ⟨l, -, rfl⟩⟩
  · simp [bRuleP] at hv
  · simp [bRuleP] at hv
  · simp only [qRuleP, List.mem_map] at hv
    obtain ⟨w, hw, he⟩ := hv
    simp only [Term.var.injEq] at he
    subst he
    obtain ⟨c, hc, l, hl, rfl⟩ := (mem_vars φ).1 hw
    obtain ⟨j, hj⟩ := exists_zipIdx φ hc
    refine ⟨clAtom j c, ?_, ?_⟩
    · simp only [qRuleP, List.mem_cons, List.mem_map]
      exact Or.inr ⟨(c, j), hj, rfl⟩
    · simp only [clAtom, List.mem_map]
      exact ⟨l, hl, rfl⟩
  · exact ⟨clAtom j c, by simp [recRuleP], hv⟩
  · refine ⟨⟨0, [Term.var v]⟩, ?_, by simp⟩
    simp only [litRuleP, List.mem_map]
    exact ⟨_, hv, rfl⟩

def AtomOK (a : Atom) : Prop :=
  (a.pred = 0 ∧ a.args.length = 1) ∨ (a.pred = 1 ∧ a.args.length = 0) ∨
    (a.pred = 2 ∧ a.args.length = φ.vars.length) ∨
    ∃ c j, (c, j) ∈ φ.zipIdx ∧ a.pred = j + 3 ∧ a.args.length = c.length

theorem atomOK_all {a : Atom} (ha : a ∈ allAtoms (program φ)) : AtomOK φ a := by
  simp only [allAtoms, List.mem_flatMap, List.mem_cons] at ha
  obtain ⟨R, hR, ha⟩ := ha
  rcases (mem_program φ).1 hR with rfl | rfl | rfl | ⟨c, j, hcj, rfl | ⟨l, -, rfl⟩⟩
  · rcases ha with rfl | ha
    · left; simp [bRuleP]
    · simp only [bRuleP, List.mem_singleton] at ha; subst ha; right; left; simp
  · rcases ha with rfl | ha
    · left; simp [bRuleP]
    · simp only [bRuleP, List.mem_singleton] at ha; subst ha; right; left; simp
  · rcases ha with rfl | ha
    · right; right; left; simp [qRuleP]
    · simp only [qRuleP, List.mem_cons, List.mem_map] at ha
      rcases ha with rfl | ⟨⟨c, j⟩, hcj, rfl⟩
      · left; simp
      · right; right; right; exact ⟨c, j, hcj, rfl, by simp [clAtom]⟩
  · have : a = clAtom j c := by
      rcases ha with rfl | ha
      · rfl
      · simpa [recRuleP] using ha
    subst this
    right; right; right; exact ⟨c, j, hcj, rfl, by simp [clAtom]⟩
  · rcases ha with rfl | ha
    · right; right; right; exact ⟨c, j, hcj, rfl, by simp [litRuleP, litHeadP]⟩
    · simp only [litRuleP, List.mem_map] at ha
      obtain ⟨t, -, rfl⟩ := ha
      left; simp

theorem arityConsistent_program : arityConsistent (program φ) = true := by
  simp only [arityConsistent, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  intro a ha b hb
  by_contra hne
  rw [not_or, not_not] at hne
  obtain ⟨hp, hl⟩ := hne
  rcases atomOK_all φ ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨c, j, hcj, h1, h2⟩ <;>
  rcases atomOK_all φ hb with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨c', j', hcj', h3, h4⟩ <;>
  try omega
  have : j = j' := by omega
  subst this
  have := mem_zipIdx_eq φ hcj hcj'
  subst this
  omega

theorem valid_reduce : (reduce φ).valid = true := by
  simp only [Instance.valid, reduce, isIDB_two, safe_all, arityConsistent_program, Bool.and_self]

theorem roundBound_ge : 2 ≤ roundBound (program φ) := by
  unfold roundBound
  simp only
  have h1 : 3 ≤ (program φ).length := by simp [program]
  generalize hn : (List.map (fun R => R.head.args.length) (program φ)).foldr max 0 = n
  generalize hC : (List.flatMap (fun a => List.filter (fun t => match t with
    | .const _ => true
    | .var _ => false) a.args) (allAtoms (program φ))).length = C
  have h2 : 1 ≤ C := by
    rw [← hC]
    simp [program, allAtoms, bRuleP]
  have h3 : 1 ≤ (n + C) ^ n := Nat.one_le_pow _ _ (by omega)
  have h4 := Nat.one_le_two_pow (n := (List.flatMap Rule.body (program φ)).length *
    (n + 1) ^ (List.foldr max 0 (List.map (fun a => a.args.length) (List.flatMap Rule.body (program φ)))))
  calc 2 ≤ 3 * 1 * 1 := by norm_num
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h1 h3) h4

end Reduction
