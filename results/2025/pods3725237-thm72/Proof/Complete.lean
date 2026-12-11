import Proof.Sound
import Proof.Shape

/-!
# Completeness of the error automata

If a well-shaped word has no factor accepted by every automaton `lNFA j`, it encodes a
tiling of the corridor.
-/

namespace VM

variable {A : Type} (ds : List A)

/-! ## Locating factors -/

theorem encRow_append (a b : List (Cell A)) : encRow ds (a ++ b) = encRow ds a ++ encRow ds b := by
  induction a with
  | nil => rfl
  | cons c a ih => simp [encRow, ih]

theorem encRow_split (cs : List (Cell A)) (k : ℕ) (hk : k < cs.length) :
    encRow ds cs = encRow ds (cs.take k) ++ encCell ds cs[k] ++ encRow ds (cs.drop (k + 1)) := by
  conv_lhs => rw [← List.take_append_drop k cs, List.drop_eq_getElem_cons hk]
  rw [encRow_append]
  simp [encRow]

/-- The delimiter before row `r`. -/
def delimL (r : ℕ) : Letter A := if r = 0 then .start else .sep

/-- The delimiter after row `r` of `n` rows. -/
def endL (r n : ℕ) : Letter A := if r + 1 < n then .sep else .fin

theorem enc_row_aux : ∀ (rs : List (List (Cell A))) (X : Letter A) (r : ℕ) (hr : r < rs.length),
    ∃ P Q, X :: (encRows ds rs ++ [.fin]) =
      P ++ (if r = 0 then X else .sep) :: (encRow ds rs[r] ++ endL r rs.length :: Q)
  | [], _, _, hr => absurd hr (by simp)
  | [row], X, r, hr => by
    have : r = 0 := by simp at hr; omega
    subst this
    exact ⟨[], [], by simp [encRows, endL]⟩
  | row :: row' :: rest, X, 0, _ => by
    refine ⟨[], encRows ds (row' :: rest) ++ [.fin], ?_⟩
    simp [encRows, endL]
  | row :: row' :: rest, X, r + 1, hr => by
    obtain ⟨P, Q, h⟩ := enc_row_aux (row' :: rest) .sep r (by simp at hr ⊢; omega)
    refine ⟨X :: encRow ds row ++ P, Q, ?_⟩
    simp only [encRows, List.cons_append, List.append_assoc, if_neg (Nat.succ_ne_zero r)]
    have e : (if r = 0 then Letter.sep else Letter.sep) = (Letter.sep : Letter A) := by split <;> rfl
    rw [e] at h
    rw [h]
    simp [endL]

/-- Row `r` of the word, with the delimiters around it. -/
theorem enc_row (rows : List (List (Cell A))) (r : ℕ) (hr : r < rows.length) :
    ∃ P Q, enc ds rows = P ++ delimL r :: (encRow ds rows[r] ++ endL r rows.length :: Q) := by
  obtain ⟨P, Q, h⟩ := enc_row_aux ds rows .start r hr
  exact ⟨P, Q, by rw [enc, h]; rfl⟩

theorem enc_two_rows_aux : ∀ (rs : List (List (Cell A))) (X : Letter A) (r : ℕ)
    (hr : r + 1 < rs.length),
    ∃ P Q, X :: (encRows ds rs ++ [.fin]) =
      P ++ encRow ds rs[r] ++ .sep :: (encRow ds rs[r + 1] ++ Q)
  | [], _, _, hr => absurd hr (by simp)
  | [_], _, _, hr => absurd hr (by simp)
  | row :: row' :: rest, X, 0, _ => by
    refine ⟨[X], ?_, ?_⟩
    · exact (if rest = [] then [] else .sep :: encRows ds rest) ++ [.fin]
    · cases rest with
      | nil => simp [encRows]
      | cons r3 rest => simp [encRows]
  | row :: row' :: rest, X, r + 1, hr => by
    obtain ⟨P, Q, h⟩ := enc_two_rows_aux (row' :: rest) .sep r (by simp at hr ⊢; omega)
    refine ⟨X :: encRow ds row ++ P, Q, ?_⟩
    simp only [encRows, List.cons_append, List.append_assoc]
    simp only [List.append_assoc] at h
    rw [h]
    simp

/-- Two consecutive rows of the word. -/
theorem enc_two_rows (rows : List (List (Cell A))) (r : ℕ) (hr : r + 1 < rows.length) :
    ∃ P Q, enc ds rows = P ++ encRow ds rows[r] ++ .sep :: (encRow ds rows[r + 1] ++ Q) := by
  obtain ⟨P, Q, h⟩ := enc_two_rows_aux ds rows .start r hr
  exact ⟨P, Q, by rw [enc, h]⟩

theorem infix_of_eq {l z : List (Letter A)} {P Q : List (Letter A)} (h : l = P ++ z ++ Q) :
    z <:+: l := ⟨P, Q, h.symm⟩

/-! ## Letters of rows and cells -/

theorem mem_encBits {α : A → Bool} {l : Letter A} :
    ∀ {ds' : List A}, l ∈ encBits ds' α → ∃ e, l = .bit e (α e)
  | [], h => by simp [encBits] at h
  | d :: ds', h => by
    simp only [encBits, List.map_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨d, rfl⟩
    · exact mem_encBits h

theorem mem_encRow {l : Letter A} : ∀ {cs : List (Cell A)}, l ∈ encRow ds cs →
    (∃ e γ, l = .bit e γ) ∨ (∃ t, l = .tile t)
  | [], h => by simp [encRow] at h
  | c :: cs, h => by
    simp only [encRow, encCell, List.mem_append, List.mem_singleton] at h
    rcases h with (h | rfl) | h
    · obtain ⟨e, rfl⟩ := mem_encBits h; exact Or.inl ⟨e, _, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
    · exact mem_encRow h

/-! ## Runs on bits -/

section RunBits

variable {σ : Type} {M : NFA (Letter A) σ}

theorem run_bits_loop {s : σ} (h : ∀ e γ, s ∈ M.step s (.bit e γ)) (L : List A) (α : A → Bool) :
    Run M s (encBits L α) s :=
  Run.loop fun l hl => by obtain ⟨e, rfl⟩ := mem_encBits hl; exact h e _

theorem run_row_loop {s : σ} (hb : ∀ e γ, s ∈ M.step s (.bit e γ))
    (ht : ∀ t, s ∈ M.step s (.tile t)) (cs : List (Cell A)) : Run M s (encRow ds cs) s :=
  Run.loop fun l hl => by
    rcases mem_encRow ds hl with ⟨e, γ, rfl⟩ | ⟨t, rfl⟩
    · exact hb e γ
    · exact ht t

end RunBits

theorem encBits_split {d : A} {i : ℕ} (hi : ds[i]? = some d) (α : A → Bool) :
    encBits ds α = encBits (ds.take i) α ++ .bit d (α d) :: encBits (ds.drop (i + 1)) α := by
  have hil : i < ds.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at hi; cases hi
  have hd : ds[i] = d := by rw [List.getElem?_eq_getElem hil] at hi; exact Option.some.inj hi
  conv_lhs => rw [← List.take_append_drop i ds, List.drop_eq_getElem_cons hil]
  simp [encBits, hd]

theorem take_succ_bits {d : A} {i : ℕ} (hi : ds[i]? = some d) (α : A → Bool) :
    encBits (ds.take (i + 1)) α = encBits (ds.take i) α ++ [.bit d (α d)] := by
  rw [List.take_succ, hi]
  simp [encBits]

variable (S : TSys A)

/-! ## The first cell of a row -/

theorem comp_fst {rows : List (List (Cell A))} {r : ℕ} (hr : r < rows.length)
    (hne : rows[r] ≠ [])
    (hviol : ¬AllZero ds (rows[r][0]'(List.length_pos_iff.mpr hne)).1 ∨
      ¬S.edgeL (rows[r][0]'(List.length_pos_iff.mpr hne)).2) :
    ∃ z, z <:+: enc ds rows ∧ z ∈ (fstNFA (A := A) S).accepts := by
  set c := rows[r][0]'(List.length_pos_iff.mpr hne) with hc
  obtain ⟨P, Q, hPQ⟩ := enc_row ds rows r hr
  have hrow : encRow ds rows[r] = encCell ds c ++ encRow ds (rows[r].drop 1) := by
    have := encRow_split ds rows[r] 0 (List.length_pos_iff.mpr hne)
    simpa [encRow] using this
  refine ⟨delimL r :: encCell ds c, infix_of_eq (P := P) (Q := encRow ds (rows[r].drop 1) ++
    endL r rows.length :: Q) (by rw [hPQ, hrow]; simp), ?_⟩
  have h0 : FstS.f1 ∈ (fstNFA (A := A) S).step .f0 (delimL r) := by
    unfold delimL; split
    · exact FstStep.st
    · exact FstStep.sp
  suffices hrun : Run (fstNFA (A := A) S) .f1 (encCell ds c) .fF from
    Run.accepts (s0 := .f0) rfl (Run.cons h0 hrun) rfl
  by_cases hz : AllZero ds c.1
  · have hno : ¬S.edgeL c.2 := hviol.resolve_left (fun h => h hz)
    rw [encCell]
    exact (run_bits_loop (fun e γ => FstStep.z) ds c.1).append (Run.single (FstStep.e hno))
  · simp only [AllZero, not_forall] at hz
    obtain ⟨d, hd, hd1⟩ := hz
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    rw [encCell, encBits_split ds (d := ds[i]) (i := i) (by simp [hi]) c.1]
    have hdt : c.1 ds[i] = true := by simpa using hd1
    rw [hdt]
    simp only [List.append_assoc, List.cons_append]
    exact (run_bits_loop (fun e γ => FstStep.z) _ c.1).append
      (Run.cons FstStep.o ((run_bits_loop (fun e γ => FstStep.b) _ c.1).append
        (Run.single FstStep.t)))

theorem encRow_cons_drop (cs : List (Cell A)) (k : ℕ) (hk : k < cs.length) :
    encRow ds (cs.drop k) = encCell ds cs[k] ++ encRow ds (cs.drop (k + 1)) := by
  rw [List.drop_eq_getElem_cons hk]; rfl

/-! ## The last cell of a row -/

theorem comp_lst {rows : List (List (Cell A))} {r : ℕ} (hr : r < rows.length)
    (hne : rows[r] ≠ [])
    (hviol : ¬AllOnes ds (rows[r].getLast hne).1 ∨ ¬S.edgeR (rows[r].getLast hne).2) :
    ∃ z, z <:+: enc ds rows ∧ z ∈ (lstNFA (A := A) S).accepts := by
  set c := rows[r].getLast hne with hc
  obtain ⟨P, Q, hPQ⟩ := enc_row ds rows r hr
  have hrow : encRow ds rows[r] = encRow ds rows[r].dropLast ++ encCell ds c := by
    conv_lhs => rw [← List.dropLast_append_getLast hne]
    rw [encRow_append]; simp [encRow, c]
  have hend : (LstS.lF) ∈ (lstNFA (A := A) S).step .l2 (endL r rows.length) := by
    unfold endL; split
    · exact LstStep.sp
    · exact LstStep.fn
  by_cases ho : AllOnes ds c.1
  · have hno : ¬S.edgeR c.2 := hviol.resolve_left (fun h => h ho)
    refine ⟨[.tile c.2, endL r rows.length], infix_of_eq (P := P ++ delimL r ::
      (encRow ds rows[r].dropLast ++ encBits ds c.1)) (Q := Q) (by rw [hPQ, hrow, encCell]; simp), ?_⟩
    exact Run.accepts (s0 := .l0) rfl (Run.cons (LstStep.e hno) (Run.single hend)) rfl
  · simp only [AllOnes, not_forall] at ho
    obtain ⟨d, hd, hd1⟩ := ho
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    have hdf : c.1 ds[i] = false := by simpa using hd1
    refine ⟨.bit ds[i] false :: (encBits (ds.drop (i + 1)) c.1 ++ [.tile c.2, endL r rows.length]),
      infix_of_eq (P := P ++ delimL r :: (encRow ds rows[r].dropLast ++ encBits (ds.take i) c.1))
        (Q := Q) ?_, ?_⟩
    · rw [hPQ, hrow, encCell, encBits_split ds (d := ds[i]) (i := i) (by simp [hi]) c.1, hdf]
      simp
    · exact Run.accepts (s0 := .l0) rfl (Run.cons LstStep.z
        ((run_bits_loop (fun e γ => LstStep.b) _ c.1).append
          (Run.cons LstStep.t (Run.single hend)))) rfl

/-! ## The start tile -/

theorem comp_st {rows : List (List (Cell A))} (h0 : rows ≠ []) (hne : rows[0]'(List.length_pos_iff.mpr h0) ≠ [])
    (hviol : ¬S.start ((rows[0]'(List.length_pos_iff.mpr h0))[0]'(List.length_pos_iff.mpr hne)).2) :
    ∃ z, z <:+: enc ds rows ∧ z ∈ (stNFA (A := A) S).accepts := by
  have hr : 0 < rows.length := List.length_pos_iff.mpr h0
  set c := (rows[0]'hr)[0]'(List.length_pos_iff.mpr hne) with hc
  obtain ⟨P, Q, hPQ⟩ := enc_row ds rows 0 hr
  have hrow : encRow ds rows[0] = encCell ds c ++ encRow ds (rows[0].drop 1) := by
    have := encRow_split ds rows[0] 0 (List.length_pos_iff.mpr hne)
    simpa [encRow] using this
  refine ⟨.start :: encCell ds c, infix_of_eq (P := P) (Q := encRow ds (rows[0].drop 1) ++
    endL 0 rows.length :: Q) (by rw [hPQ, hrow]; simp [delimL]), ?_⟩
  exact Run.accepts (s0 := .s0) rfl (Run.cons StStep.st
    ((run_bits_loop (fun e γ => StStep.b) ds c.1).append (Run.single (StStep.t hviol)))) rfl

/-! ## The accepting tile -/

theorem run_acc_row : ∀ (cs : List (Cell A)), (∀ c ∈ cs, ¬S.acc c.2) →
    Run (accNFA (A := A) S) .a1 (encRow ds cs) .a1
  | [], _ => Run.nil _ _
  | c :: cs, h => by
    rw [encRow, encCell]
    exact ((run_bits_loop (fun e γ => AccStep.b) ds c.1).append
      (Run.single (AccStep.t (h c (List.mem_cons_self ..))))).append
      (run_acc_row cs fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))

theorem comp_acc {rows : List (List (Cell A))} (h0 : rows ≠ [])
    (hviol : ∀ c ∈ rows[rows.length - 1]'(by have := List.length_pos_iff.mpr h0; omega),
      ¬S.acc c.2) :
    ∃ z, z <:+: enc ds rows ∧ z ∈ (accNFA (A := A) S).accepts := by
  have hr : rows.length - 1 < rows.length := by have := List.length_pos_iff.mpr h0; omega
  obtain ⟨P, Q, hPQ⟩ := enc_row ds rows (rows.length - 1) hr
  have hend : endL (rows.length - 1) rows.length = (Letter.fin : Letter A) := by
    simp [endL]; omega
  refine ⟨delimL (rows.length - 1) :: (encRow ds rows[rows.length - 1] ++ [.fin]),
    infix_of_eq (P := P) (Q := Q) (by rw [hPQ, hend]; simp), ?_⟩
  have hs : AccS.a1 ∈ (accNFA (A := A) S).step .a0 (delimL (rows.length - 1)) := by
    unfold delimL; split
    · exact AccStep.st
    · exact AccStep.sp
  exact Run.accepts (s0 := .a0) rfl (Run.cons hs ((run_acc_row ds S _ hviol).append
    (Run.single AccStep.fn))) rfl

/-! ## Horizontal errors -/

theorem comp_hor {rows : List (List (Cell A))} {r k : ℕ} (hr : r < rows.length)
    (hk : k + 1 < rows[r].length)
    (hviol : ¬S.horiz (rows[r][k]'(by omega)).2 (rows[r][k + 1]'hk).2) :
    ∃ z, z <:+: enc ds rows ∧ z ∈ (horNFA S).accepts := by
  obtain ⟨P, Q, hPQ⟩ := enc_row ds rows r hr
  have hrow := encRow_split ds rows[r] k (by omega)
  rw [encRow_cons_drop ds _ (k + 1) hk] at hrow
  refine ⟨.tile (rows[r][k]'(by omega)).2 :: encCell ds (rows[r][k + 1]'hk),
    infix_of_eq (P := P ++ delimL r :: (encRow ds (rows[r].take k) ++
      encBits ds (rows[r][k]'(by omega)).1))
      (Q := encRow ds (rows[r].drop (k + 2)) ++ endL r rows.length :: Q)
      (by rw [hPQ, hrow, encCell]; simp), ?_⟩
  rw [encCell]
  exact Run.accepts (s0 := .h0) rfl (Run.cons HorStep.t1
    ((run_bits_loop (fun e γ => HorStep.b) ds _).append (Run.single (HorStep.t2 hviol)))) rfl

/-! ## Increment errors -/

open Classical

theorem run_bits_cond {σ : Type} {M : NFA (Letter A) σ} {s : σ} {α : A → Bool} :
    ∀ {L : List A}, (∀ e ∈ L, s ∈ M.step s (.bit e (α e))) → Run M s (encBits L α) s
  | [], _ => Run.nil _ _
  | e :: L, h => Run.cons (h e (List.mem_cons_self ..))
      (run_bits_cond fun e' he' => h e' (List.mem_cons_of_mem _ he'))

theorem run_flag {d : A} {β : Bool} (α : A → Bool) :
    ∀ (L : List A) (f : Bool), Run (incNFA (A := A)) (.cC d β f) (encBits L α)
      (.cC d β (f && L.all α))
  | [], f => by
    simp only [encBits, List.map_nil, List.all_nil, Bool.and_true]; exact Run.nil _ _
  | e :: L, f => by
    have := run_flag (d := d) (β := β) α L (f && α e)
    rw [show (f && (e :: L).all α) = ((f && α e) && L.all α) by simp [Bool.and_assoc]]
    exact Run.cons (l := .bit e (α e)) IncStep.cbit this

theorem flag_all (hnd : ds.Nodup) {i : ℕ} {d : A} (hi : ds[i]? = some d) (α : A → Bool) :
    (ds.drop (i + 1)).all α = decide (Flag ds α d) := by
  have hil : i < ds.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at hi; cases hi
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true, decide_eq_true_iff]
  constructor
  · rintro hall e ⟨i', m, him, hi', hm⟩
    have hil' : i' < ds.length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at hi'; cases hi'
    have : i' = i := by
      rw [List.getElem?_eq_getElem hil] at hi
      rw [List.getElem?_eq_getElem hil'] at hi'
      exact (List.Nodup.getElem_inj_iff hnd).mp ((Option.some.inj hi').trans (Option.some.inj hi).symm)
    subst this
    have hml : m < ds.length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at hm; cases hm
    apply hall
    rw [List.mem_iff_getElem?]
    refine ⟨m - (i' + 1), ?_⟩
    rw [List.getElem?_drop, show i' + 1 + (m - (i' + 1)) = m by omega, hm]
  · intro hf e he
    rw [List.mem_iff_getElem?] at he
    obtain ⟨m, hm⟩ := he
    rw [List.getElem?_drop] at hm
    exact hf e ⟨i, i + 1 + m, by omega, hi, hm⟩

/-- The letter before cell `k` of row `r` is a delimiter. -/
theorem delim_before {rows : List (List (Cell A))} {r k : ℕ} (hr : r < rows.length)
    (hk : k + 1 < rows[r].length) :
    ∃ D P Q, IsDelim D ∧ enc ds rows = P ++ D :: (encCell ds (rows[r][k]'(by omega)) ++
      encCell ds (rows[r][k + 1]'hk) ++ Q) := by
  obtain ⟨P, Q, hPQ⟩ := enc_row ds rows r hr
  have hrow := encRow_split ds rows[r] k (by omega)
  rw [encRow_cons_drop ds _ (k + 1) hk] at hrow
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · refine ⟨delimL r, P, encRow ds (rows[r].drop 2) ++ endL r rows.length :: Q, ?_, ?_⟩
    · unfold delimL; split <;> trivial
    · rw [hPQ, hrow]; simp [encRow]
  · have htake : rows[r].take k = rows[r].take (k - 1) ++ [rows[r][k - 1]'(by omega)] := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [List.take_succ, List.getElem?_eq_getElem (by omega)]
      simp
    refine ⟨.tile (rows[r][k - 1]'(by omega)).2, P ++ delimL r :: (encRow ds (rows[r].take (k - 1)) ++
      encBits ds (rows[r][k - 1]'(by omega)).1), encRow ds (rows[r].drop (k + 2)) ++
      endL r rows.length :: Q, trivial, ?_⟩
    rw [hPQ, hrow, htake, encRow_append]
    simp [encRow, encCell]

theorem comp_inc (hnd : ds.Nodup) {rows : List (List (Cell A))} {r k : ℕ} (hr : r < rows.length)
    (hk : k + 1 < rows[r].length)
    (hviol : AllOnes ds (rows[r][k]'(by omega)).1 ∨
      ¬Incr ds (rows[r][k]'(by omega)).1 (rows[r][k + 1]'hk).1) :
    ∃ z, z <:+: enc ds rows ∧ z ∈ (incNFA (A := A)).accepts := by
  obtain ⟨D, P, Q, hD, hPQ⟩ := delim_before ds hr hk
  set c := rows[r][k]'(by omega) with hc
  set c' := rows[r][k + 1]'hk with hc'
  by_cases ho : AllOnes ds c.1
  · obtain ⟨l1, rest, hl1⟩ : ∃ l1 rest, encCell ds c' = l1 :: rest :=
      List.exists_cons_of_ne_nil (encCell_ne_nil ds c')
    refine ⟨D :: (encCell ds c ++ [l1]), infix_of_eq (P := P) (Q := rest ++ Q)
      (by rw [hPQ, hl1]; simp), ?_⟩
    have hl1' : IncS.iF ∈ (incNFA (A := A)).step .ov l1 := by
      have : l1 ∈ encCell ds c' := by rw [hl1]; exact List.mem_cons_self ..
      simp only [encCell, List.mem_append, List.mem_singleton] at this
      rcases this with h | rfl
      · obtain ⟨e, rfl⟩ := mem_encBits h; exact IncStep.obit
      · exact IncStep.otile2
    refine Run.accepts (s0 := .i0) rfl (Run.cons (IncStep.dso hD) ?_) rfl
    rw [encCell, List.append_assoc]
    refine (run_bits_cond fun e he => ?_).append (Run.cons IncStep.otile (Run.single hl1'))
    rw [ho e he]; exact IncStep.ones
  · have hinc : ¬Incr ds c.1 c'.1 := hviol.resolve_left ho
    simp only [Incr, not_forall] at hinc
    obtain ⟨d, hd, hne⟩ := hinc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    have hi' : ds[i]? = some ds[i] := by simp [hi]
    refine ⟨D :: (encCell ds c ++ encBits (ds.take (i + 1)) c'.1), infix_of_eq (P := P)
      (Q := encBits (ds.drop (i + 1)) c'.1 ++ .tile c'.2 :: Q) ?_, ?_⟩
    · have hc'enc : encCell ds c' = encBits (ds.take i) c'.1 ++
          .bit ds[i] (c'.1 ds[i]) :: encBits (ds.drop (i + 1)) c'.1 ++ [.tile c'.2] := by
        rw [encCell, encBits_split ds hi' c'.1]
      rw [hPQ, take_succ_bits ds hi' c'.1, hc'enc]
      simp
    · refine Run.accepts (s0 := .i0) rfl (Run.cons (IncStep.dsc hD) ?_) rfl
      rw [encCell, encBits_split ds hi' c.1, take_succ_bits ds hi' c'.1]
      simp only [List.append_assoc, List.cons_append]
      refine (run_bits_loop (fun e γ => IncStep.scan) _ c.1).append (Run.cons IncStep.pick ?_)
      refine (run_flag c.1 _ true).append (Run.cons IncStep.ctile ?_)
      refine (run_bits_loop (fun e γ => IncStep.dbit) _ c'.1).append (Run.single (IncStep.err ?_))
      rw [Bool.true_and, flag_all ds hnd hi' c.1]
      exact hne

/-! ## The bottom row -/

theorem run_bot_skip (c : Cell A) : Run (botNFA S) .b1 (encCell ds c) .b1 := by
  rw [encCell]
  cases ds with
  | nil => exact Run.single BotStep.skipT
  | cons d0 ds' =>
    simp only [encBits, List.map_cons, List.cons_append]
    exact Run.cons BotStep.skip1 ((run_bits_loop (fun e γ => BotStep.skip2) ds' c.1).append
      (Run.single BotStep.skip3))

theorem run_bot_row : ∀ cs : List (Cell A), Run (botNFA S) .b1 (encRow ds cs) .b1
  | [] => Run.nil _ _
  | c :: cs => (run_bot_skip ds S c).append (run_bot_row cs)

/-- From the start of a cell, reach `bN` after a nonempty prefix of bits. -/
theorem run_bot_bN (α : A → Bool) : ∀ (L : List A), L ≠ [] →
    Run (botNFA S) .b1 (encBits L α) .bN
  | [], h => absurd rfl h
  | e :: L, _ => Run.cons BotStep.ns1 (run_bits_loop (fun e γ => BotStep.ns2) L α)

theorem comp_bot (hrefl : ∀ x, S.le x x) (hdig : ∀ y, S.dig y → y ∈ ds)
    {rows : List (List (Cell A))} (h0 : rows ≠ []) {k : ℕ}
    (hk : k < (rows[0]'(List.length_pos_iff.mpr h0)).length)
    (hviol : BotErr ds S ((rows[0]'(List.length_pos_iff.mpr h0))[k]'hk).1
      ((rows[0]'(List.length_pos_iff.mpr h0))[k]'hk).2) :
    ∃ z, z <:+: enc ds rows ∧ z ∈ (botNFA S).accepts := by
  have hr : 0 < rows.length := List.length_pos_iff.mpr h0
  set c := (rows[0]'hr)[k]'hk with hc
  obtain ⟨P, Q, hPQ⟩ := enc_row ds rows 0 hr
  have hrow := encRow_split ds rows[0] k hk
  refine ⟨.start :: (encRow ds (rows[0].take k) ++ encCell ds c), infix_of_eq (P := P)
    (Q := encRow ds (rows[0].drop (k + 1)) ++ endL 0 rows.length :: Q)
    (by rw [hPQ, hrow]; simp [delimL, hc]), ?_⟩
  refine Run.accepts (s0 := .b0) rfl (Run.cons BotStep.st ((run_bot_row ds S _).append ?_)) rfl
  rw [encCell]
  rcases hviol with ⟨x, hok, hbits, hno⟩ | ⟨hv, hno⟩
  · cases hds : ds with
    | nil =>
      exfalso
      have := hdig x (hok.2 x hok.1 (hrefl x))
      rw [hds] at this; cases this
    | cons d0 ds' =>
      rw [hds] at hbits
      simp only [encBits, List.map_cons, List.cons_append]
      refine Run.cons (BotStep.seg1 hok (hbits d0 (List.mem_cons_self ..))) ?_
      refine (run_bits_cond fun e he => ?_).append (Run.single (BotStep.segE hno))
      exact BotStep.seg2 (hbits e (List.mem_cons_of_mem _ he))
  · have hend : Run (botNFA S) .bV (encBits (ds.drop 0) c.1 ++ [.tile c.2]) .bF := by
      exact (run_bits_loop (fun e γ => BotStep.vv) _ c.1).append (Run.single (BotStep.vE hno))
    rcases hv with ⟨e, he, he1, hvo⟩ | ⟨i, j, y, e, hij, hy, he, hy0, hyf, he1⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      have hi' : ds[i]? = some ds[i] := by simp [hi]
      rw [encBits_split ds hi' c.1, he1, List.append_assoc, List.cons_append]
      have htail : Run (botNFA S) .bV (encBits (ds.drop (i + 1)) c.1 ++ [.tile c.2]) .bF :=
        (run_bits_loop (fun e γ => BotStep.vv) _ c.1).append (Run.single (BotStep.vE hno))
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · simpa [encBits] using Run.cons (BotStep.nv1 hvo) htail
      · exact (run_bot_bN S c.1 _ (List.ne_nil_of_length_pos (by simp; omega))).append (Run.cons (BotStep.nv2 hvo) htail)
    · have hjl : j < ds.length := by
        by_contra hc; rw [List.getElem?_eq_none (by omega)] at he; cases he
      rw [encBits_split ds hy c.1, hy0, List.append_assoc, List.cons_append]
      have hsplit : encBits (ds.drop (i + 1)) c.1 = encBits ((ds.drop (i + 1)).take (j - (i + 1))) c.1 ++
          .bit e (c.1 e) :: encBits ((ds.drop (i + 1)).drop (j - (i + 1) + 1)) c.1 := by
        apply encBits_split
        rw [List.getElem?_drop, show i + 1 + (j - (i + 1)) = j by omega, he]
      have htail : Run (botNFA S) .bP (encBits (ds.drop (i + 1)) c.1 ++ [.tile c.2]) .bF := by
        rw [hsplit, he1, List.append_assoc, List.cons_append]
        exact (run_bits_loop (fun e γ => BotStep.pp) _ c.1).append (Run.cons BotStep.pv
          ((run_bits_loop (fun e γ => BotStep.vv) _ c.1).append (Run.single (BotStep.vE hno))))
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · simpa [encBits] using Run.cons (BotStep.np1 hyf) htail
      · exact (run_bot_bN S c.1 _ (List.ne_nil_of_length_pos (by simp; omega))).append (Run.cons (BotStep.np2 hyf) htail)

/-! ## Vertical errors -/

theorem comp_vert {rows : List (List (Cell A))} {r k : ℕ} (hr : r + 1 < rows.length)
    (hk : k < (rows[r]'(by omega)).length) (hk' : k < (rows[r + 1]'hr).length)
    (haeq : AEq ds ((rows[r]'(by omega))[k]'hk).1 ((rows[r + 1]'hr)[k]'hk').1)
    (hviol : ¬S.vert ((rows[r]'(by omega))[k]'hk).2 ((rows[r + 1]'hr)[k]'hk').2) :
    ∃ z, z <:+: enc ds rows ∧ z ∈ (vNFA S none).accepts ∧
      ∀ d ∈ ds, z ∈ (vNFA S (some d)).accepts := by
  set c := (rows[r]'(by omega))[k]'hk with hc
  set c' := (rows[r + 1]'hr)[k]'hk' with hc'
  obtain ⟨P, Q, hPQ⟩ := enc_two_rows ds rows r hr
  have hrow := encRow_split ds rows[r] k hk
  have hrow' := encRow_split ds rows[r + 1] k hk'
  refine ⟨encCell ds c ++ encRow ds (rows[r].drop (k + 1)) ++
    .sep :: (encRow ds (rows[r + 1].take k) ++ encCell ds c'),
    infix_of_eq (P := P ++ encRow ds (rows[r].take k))
      (Q := encRow ds (rows[r + 1].drop (k + 1)) ++ Q)
      (by rw [hPQ, hrow, hrow']; simp [hc, hc']), ?_, ?_⟩
  · refine Run.accepts (s0 := .w0) rfl ?_ rfl
    rw [encCell]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    refine (run_bits_loop (fun e γ => VStep.b) ds c.1).append (Run.cons (VStep.t0 rfl) ?_)
    refine (run_row_loop ds (fun e γ => VStep.b2) (fun t => VStep.t2) _).append
      (Run.cons VStep.sp ?_)
    refine (run_row_loop ds (fun e γ => VStep.b3) (fun t => VStep.t3) _).append ?_
    rw [encCell]
    exact (run_bits_loop (fun e γ => VStep.b3) ds c'.1).append (Run.single (VStep.e3 rfl hviol))
  · intro d hd
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    have hi' : ds[i]? = some ds[i] := by simp [hi]
    refine Run.accepts (s0 := .w0) rfl ?_ rfl
    rw [encCell, encBits_split ds hi' c.1]
    simp only [List.append_assoc, List.cons_append]
    refine (run_bits_loop (fun e γ => VStep.b) _ c.1).append (Run.cons (VStep.pick rfl) ?_)
    refine (run_bits_loop (fun e γ => VStep.b1) _ c.1).append (Run.cons VStep.t1 ?_)
    refine (run_row_loop ds (fun e γ => VStep.b2) (fun t => VStep.t2) _).append
      (Run.cons VStep.sp ?_)
    refine (run_row_loop ds (fun e γ => VStep.b3) (fun t => VStep.t3) _).append ?_
    rw [encCell, encBits_split ds hi' c'.1, haeq _ hd]
    simp only [List.append_assoc, List.cons_append]
    refine (run_bits_loop (fun e γ => VStep.b3) _ c'.1).append (Run.cons (VStep.pick2 rfl) ?_)
    exact (run_bits_loop (fun e γ => VStep.b4) _ c'.1).append (Run.single (VStep.e4 hviol))

end VM
