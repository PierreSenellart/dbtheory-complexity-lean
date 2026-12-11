import Proof.Complete2

/-!
# Completeness, part 3: the boundary indices of a frame, from a substitution
-/

namespace FCD

open Spec Problem

variable {l : List Token}

/-- An occurrence of a factor in the word. -/
noncomputable def occ (l : List Token) (u : List ℕ) : ℕ :=
  Classical.epsilon fun i => i + u.length ≤ (letters l).length ∧ wf l i (i + u.length) = u

theorem wordL_length : (wordL l).length = (letters l).length := by simp [wordL]

theorem occ_spec {u : List ℕ} (h : u <:+: wordL l) :
    occ l u + u.length ≤ (letters l).length ∧ wf l (occ l u) (occ l u + u.length) = u := by
  apply Classical.epsilon_spec (p := fun i => i + u.length ≤ (letters l).length ∧
    wf l i (i + u.length) = u)
  obtain ⟨s, t, hst⟩ := h
  refine ⟨s.length, ?_, ?_⟩
  · have := congrArg List.length hst
    simp only [List.length_append] at this
    rw [← wordL_length]; omega
  · unfold wf
    rw [← hst, show s.length + u.length - s.length = u.length by omega, List.append_assoc,
      List.drop_left, List.take_left]

/-- The word of a pattern symbol under `θ`. -/
def piece (l : List Token) (θ : ℕ → List ℕ) (s : ℕ) : List ℕ := applySubst θ [symV l s]

/-- The atom containing a position. -/
noncomputable def atomOf (l : List Token) (o : ℕ) : ℕ := Classical.epsilon fun a => InAtom l a o

/-- The offset of a symbol in the factor of its pattern equation. -/
noncomputable def offs (l : List Token) (θ : ℕ → List ℕ) (a s : ℕ) : ℕ :=
  (((syms l a).take ((syms l a).idxOf s)).map (piece l θ)).flatten.length

/-- The boundary indices of the slots of a frame with substitution `θ`. -/
noncomputable def thOf (l : List Token) (θ : ℕ → List ℕ) (o : ℕ) : ℕ × ℕ :=
  if kk l o = .eqAtom then (occ l (θ (nameAt l o)), occ l (θ (nameAt l o)) + (θ (nameAt l o)).length)
  else if isSymK (kk l o) = true then
    (occ l (θ (nameAt l (atomOf l o))) + offs l θ (atomOf l o) o,
      occ l (θ (nameAt l (atomOf l o))) + offs l θ (atomOf l o) o + (piece l θ o).length)
  else (occ l (θ (nameAt l o)), occ l (θ (nameAt l o)) + (θ (nameAt l o)).length)

theorem flatten_take_succ (ws : List (List ℕ)) (k : ℕ) (hk : k < ws.length) :
    (ws.take (k + 1)).flatten.length = (ws.take k).flatten.length + ws[k].length := by
  rw [List.take_succ, List.flatten_append, List.length_append, List.getElem?_eq_getElem hk]
  simp

theorem flatten_take_le (ws : List (List ℕ)) (k : ℕ) :
    (ws.take k).flatten.length ≤ ws.flatten.length := by
  conv_rhs => rw [← List.take_append_drop k ws]
  rw [List.flatten_append, List.length_append]; omega

/-- A piece of a factor cut into consecutive pieces. -/
theorem wf_flatten {i1 : ℕ} {ws : List (List ℕ)}
    (h : wf l i1 (i1 + ws.flatten.length) = ws.flatten) (k : ℕ) (hk : k < ws.length) :
    wf l (i1 + (ws.take k).flatten.length) (i1 + (ws.take k).flatten.length + ws[k].length) =
      ws[k] := by
  unfold wf at h ⊢
  set p := (ws.take k).flatten.length
  set q := ws[k].length
  rw [show i1 + ws.flatten.length - i1 = ws.flatten.length by omega] at h
  rw [show i1 + p + q - (i1 + p) = q by omega, ← List.drop_drop]
  have hpq : p + q ≤ ws.flatten.length := by
    have := flatten_take_le ws (k + 1)
    rw [flatten_take_succ ws k hk] at this; omega
  have e1 : (((wordL l).drop i1).drop p).take q = ((((wordL l).drop i1).take (p + q)).drop p) := by
    rw [List.drop_take]; congr 1; omega
  rw [e1]
  have e2 : ((wordL l).drop i1).take (p + q) = (ws.flatten).take (p + q) := by
    rw [← h, List.take_take, min_eq_left hpq]
  rw [e2]
  have e3 : ws.flatten = (ws.take k).flatten ++ (ws[k] ++ (ws.drop (k + 1)).flatten) := by
    conv_lhs => rw [← List.take_append_drop k ws]
    rw [List.flatten_append, List.drop_eq_getElem_cons hk, List.flatten_cons]
  rw [e3, ← List.append_assoc, List.take_left' (by simp [p, q]), List.drop_left' rfl]

section WithGrammar

variable (hg : GrammarOK l) (hn : 0 < l.length)
include hg hn

theorem atomOf_spec {r s : ℕ} (hrs : InRule l r s) (hsym : isSymK (kk l s) = true) :
    InRule l r (atomOf l s) ∧ kk l (atomOf l s) = .eqAtom ∧ InAtom l (atomOf l s) s := by
  obtain ⟨a, hra, hae, has⟩ := sym_in_eqAtom hg s hrs hsym
  have h := Classical.epsilon_spec (p := fun a => InAtom l a s) ⟨a, has⟩
  have : atomOf l s = a := inAtom_unique h has
  rw [this]; exact ⟨hra, hae, has⟩

theorem atomOf_of_mem {a s : ℕ} (hak : isAtomK (kk l a) = true) (hs : s ∈ syms l a) :
    atomOf l s = a := by
  have has := ((mem_syms hak).mp hs).2
  exact inAtom_unique (Classical.epsilon_spec (p := fun a => InAtom l a s) ⟨a, has⟩) has

theorem wf_succ {i : ℕ} {t : ℕ} (h : wf l i (i + 1) = [t]) : (wordL l)[i]? = some t := by
  unfold wf at h
  rw [show i + 1 - i = 1 by omega, List.take_one, List.head?_drop] at h
  cases hw : (wordL l)[i]? with
  | none => rw [hw] at h; simp at h
  | some x => rw [hw] at h; simp at h; rw [h]

/-- **The constructed boundary indices are good.** -/
theorem good_thOf {r : ℕ} (hr : kd l .rule r) {θ : ℕ → List ℕ}
    (hb : ∀ x ∈ (ruleV l r).bodyVars, θ x <:+: wordL l)
    (he : ∀ x α, Atom.eq x α ∈ (ruleV l r).body →
      θ x = applySubst θ α ∧ θ x <:+: wordL l ∧ applySubst θ α <:+: wordL l)
    (hh : ∀ x ∈ (ruleV l r).headArgs, ∃ φ ∈ (ruleV l r).body, x ∈ φ.vars) :
    GoodTh l θ r (thOf l θ) := by
  have hbl := length_bnds (l := l)
  -- facts on pattern equations
  have heq : ∀ a, InRule l r a → kk l a = .eqAtom →
      θ (nameAt l a) = ((syms l a).map (piece l θ)).flatten ∧ θ (nameAt l a) <:+: wordL l := by
    intro a hra hea
    have hmem : Atom.eq (nameAt l a) ((syms l a).map (symV l)) ∈ (ruleV l r).body := by
      rw [ruleV_eq]
      exact List.mem_map.mpr ⟨a, (mem_atoms hr.2).mpr ⟨⟨inRule_lt hra, by rw [hea]; rfl⟩, hra⟩,
        atomV_eq hea⟩
    obtain ⟨h1, h2, -⟩ := he _ _ hmem
    refine ⟨?_, h2⟩
    rw [h1, applySubst_map, List.flatMap_def]
    rfl
  -- names of body occurrences are factors
  have hbv : ∀ o, InRule l r o → kp l isBodyVarK o → θ (nameAt l o) <:+: wordL l := by
    intro o hro hob
    obtain ⟨φ, hφ, hx⟩ := (bodyvar_iff hg hn hr).mpr ⟨o, inRule_lt hro, hro, hob, rfl⟩
    exact hb _ (List.mem_flatMap.mpr ⟨φ, hφ, hx⟩)
  have hvs : ∀ o, InRule l r o → kp l isVSlotK o → θ (nameAt l o) <:+: wordL l := by
    intro o hro hov
    by_cases hhead : kk l o = .head
    · obtain ⟨φ, hφ, hx⟩ := hh (nameAt l o) (by
        rw [ruleV_eq]
        exact List.mem_map.mpr ⟨o, (mem_heads hr.2).mpr ⟨⟨inRule_lt hro, hhead⟩, hro⟩, rfl⟩)
      exact hb _ (List.mem_flatMap.mpr ⟨φ, hφ, hx⟩)
    · exact hbv o hro ⟨hov.1, by
        have := hov.2; revert this hhead; cases kk l o <;> simp [isVSlotK, isBodyVarK]⟩
  -- the default case of `thOf`
  have hdef : ∀ o, InRule l r o → kp l isVSlotK o → isSymK (kk l o) = false →
      (thOf l θ o).1 ≤ (thOf l θ o).2 ∧ (thOf l θ o).2 < (bnds l).length ∧
        wf l (thOf l θ o).1 (thOf l θ o).2 = θ (nameAt l o) := by
    intro o hro hov hns
    have hthe : thOf l θ o = (occ l (θ (nameAt l o)), occ l (θ (nameAt l o)) +
        (θ (nameAt l o)).length) := by
      unfold thOf; split
      · rfl
      · rw [if_neg (by rw [hns]; decide)]
    obtain ⟨h1, h2⟩ := occ_spec (hvs o hro hov)
    rw [hthe]
    exact ⟨by simp, by simp; omega, h2⟩
  -- the symbol case of `thOf`
  have hsym : ∀ s, InRule l r s → isSymK (kk l s) = true →
      ∃ hk : (syms l (atomOf l s)).idxOf s < (syms l (atomOf l s)).length,
      thOf l θ s =
        (occ l (θ (nameAt l (atomOf l s))) + (((syms l (atomOf l s)).map (piece l θ)).take
            ((syms l (atomOf l s)).idxOf s)).flatten.length,
          occ l (θ (nameAt l (atomOf l s))) + (((syms l (atomOf l s)).map (piece l θ)).take
            ((syms l (atomOf l s)).idxOf s)).flatten.length + (piece l θ s).length) ∧
        (thOf l θ s).2 ≤ (letters l).length ∧
        wf l (thOf l θ s).1 (thOf l θ s).2 = piece l θ s := by
    intro s hrs hss
    obtain ⟨hra, hae, has⟩ := atomOf_spec hg hn hrs hss
    set a := atomOf l s with ha
    set S := syms l a with hS
    have hsS : s ∈ S := (mem_syms (by rw [hae]; rfl)).mpr ⟨⟨inAtom_lt has, hss⟩, has⟩
    set k := S.idxOf s with hkdef
    have hk : k < S.length := List.idxOf_lt_length_of_mem hsS
    have hSk : S[k] = s := List.getElem_idxOf hk
    obtain ⟨hfl, hinf⟩ := heq a hra hae
    obtain ⟨ho1, ho2⟩ := occ_spec hinf
    set i1 := occ l (θ (nameAt l a)) with hi1
    set ws := S.map (piece l θ) with hws
    have hlen : (θ (nameAt l a)).length = ws.flatten.length := by rw [hfl]
    rw [hfl] at ho2
    have hkw : k < ws.length := by simpa [hws] using hk
    have hwk : ws[k] = piece l θ s := by simp [hws, hSk]
    have hthe : thOf l θ s = (i1 + (ws.take k).flatten.length,
        i1 + (ws.take k).flatten.length + (piece l θ s).length) := by
      unfold thOf
      rw [if_neg (by revert hss; cases kk l s <;> decide), if_pos hss]
      unfold offs
      rw [List.map_take]
    refine ⟨hk, hthe, ?_, ?_⟩
    · have := flatten_take_le ws (k + 1)
      rw [flatten_take_succ ws k hkw, hwk] at this
      rw [hthe]; simp only; omega
    · rw [hthe, ← hwk]
      exact wf_flatten ho2 k hkw
  refine ⟨fun o hro hos => ?_, fun o hro hov => ?_, fun s hrs hst => ?_, fun a hra hea => ?_⟩
  · by_cases hss : isSymK (kk l o) = true
    · obtain ⟨hk, hthe, hle, -⟩ := hsym o hro hss
      refine ⟨by rw [hthe]; simp, by omega⟩
    · have hov : kp l isVSlotK o := ⟨hos.1, by
        have := hos.2; revert this hss; cases kk l o <;> simp [isSlotK, isVSlotK, isSymK]⟩
      obtain ⟨h1, h2, -⟩ := hdef o hro hov (by simpa using hss)
      exact ⟨h1, h2⟩
  · by_cases hss : isSymK (kk l o) = true
    · obtain ⟨-, -, -, hw⟩ := hsym o hro hss
      rw [hw]
      have hnt : kk l o ≠ .term := by
        intro h; have := hov.2; rw [h] at this; exact absurd this (by decide)
      unfold piece symV; rw [if_neg hnt, applySubst_var]
    · exact (hdef o hro hov (by simpa using hss)).2.2
  · obtain ⟨hk, hthe, -, hw⟩ := hsym s hrs (by rw [hst.2]; rfl)
    have hp : piece l θ s = [nameAt l s] := by unfold piece symV; rw [if_pos hst.2, applySubst_term]
    rw [hp] at hw
    have h2 : (thOf l θ s).2 = (thOf l θ s).1 + 1 := by
      rw [hthe, hp]; rfl
    refine ⟨h2, ?_⟩
    rw [h2] at hw
    exact wf_succ hg hn hw
  · have hak : isAtomK (kk l a) = true := by rw [hea.2]; rfl
    obtain ⟨hfl, hinf⟩ := heq a hra hea.2
    set S := syms l a with hS
    set ws := S.map (piece l θ) with hws
    have hthea : thOf l θ a = (occ l (θ (nameAt l a)), occ l (θ (nameAt l a)) +
        (θ (nameAt l a)).length) := by
      unfold thOf; rw [if_pos hea.2]
    have hsmem : ∀ k (hk : k < S.length), thOf l θ S[k] =
        (occ l (θ (nameAt l a)) + (ws.take k).flatten.length,
          occ l (θ (nameAt l a)) + (ws.take k).flatten.length + (ws[k]'(by simpa [hws] using hk)).length) := by
      intro k hk
      have hm : S[k] ∈ S := List.getElem_mem hk
      have hss : isSymK (kk l S[k]) = true := ((mem_syms hak).mp hm).1.2
      have hrs : InRule l r S[k] := inRule_of_inAtom hra ((mem_syms hak).mp hm).2
      obtain ⟨hk', hthe, -, -⟩ := hsym S[k] hrs hss
      rw [hthe]
      have e1 : atomOf l S[k] = a := atomOf_of_mem hg hn hak hm
      have e2 : (syms l (atomOf l S[k])).idxOf S[k] = k := by
        rw [e1]; exact List.Nodup.idxOf_getElem (posIn_nodup _ _ _) k hk
      have e3 : piece l θ S[k] = ws[k]'(by simpa [hws] using hk) := by simp [hws]
      rw [e2, e3, e1]
    rw [hthea]
    apply chain_of_get
    · intro h0
      have : (θ (nameAt l a)).length = 0 := by rw [hfl, hws, h0]; rfl
      simp only; omega
    · intro h0
      rw [hsmem 0 h0]; simp
    · intro k hk
      rw [hsmem k (by omega), hsmem (k + 1) hk]
      simp only
      have hkw : k < ws.length := by simp [hws]; omega
      rw [flatten_take_succ ws k hkw]
      omega
    · intro h0
      rw [hsmem _ (by omega)]
      simp only
      have hkw : S.length - 1 < ws.length := by simp [hws]; omega
      have := flatten_take_succ ws _ hkw
      rw [show S.length - 1 + 1 = ws.length by simp [hws]; omega, List.take_length] at this
      have hl : (θ (nameAt l a)).length = ws.flatten.length := by rw [hfl]
      omega

end WithGrammar

end FCD
