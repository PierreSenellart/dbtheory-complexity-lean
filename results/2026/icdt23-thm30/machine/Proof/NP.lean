import Proof.PolyVerifier
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import Mathlib.Data.Finset.Sort

/-!
# Membership in NP
-/

open Turing.MultiTapeTM Cslib.Complexity

namespace Problem

local notation "ET" => Spec.encTerm
local notation "EA" => Spec.encAtom

/-! ### Lists of atoms read from the encoding -/

open Classical in
/-- Decode an atom from its codeword (any atom on other words). -/
noncomputable def decA (w : List Bool) : Atom :=
  if h : ∃ a, Spec.encAtom a = w then Classical.choose h else default

theorem decA_enc (a : Atom) : decA (Spec.encAtom a) = a := by
  have h : ∃ b, Spec.encAtom b = Spec.encAtom a := ⟨a, rfl⟩
  simp only [decA, dif_pos h]
  exact Spec.encAtom.injective (Classical.choose_spec h)

/-- The atoms of a finite set, in the order of the encoding. -/
noncomputable def atomsL (s : Finset Atom) : List Atom := (Spec.atomWords s).map decA

theorem mem_atomWords {s : Finset Atom} {w : List Bool} :
    w ∈ Spec.atomWords s ↔ ∃ a ∈ s, Spec.encAtom a = w := by
  simp [Spec.atomWords, Finset.mem_sort, Finset.mem_map]

theorem atomsL_map_enc (s : Finset Atom) : (atomsL s).map Spec.encAtom = Spec.atomWords s := by
  rw [atomsL, List.map_map]
  conv_rhs => rw [← List.map_id (Spec.atomWords s)]
  apply List.map_congr_left
  intro w hw
  obtain ⟨a, -, rfl⟩ := mem_atomWords.1 hw
  simp [decA_enc]

theorem mem_atomsL {s : Finset Atom} {a : Atom} : a ∈ atomsL s ↔ a ∈ s := by
  constructor
  · intro h
    have : Spec.encAtom a ∈ Spec.atomWords s := by
      rw [← atomsL_map_enc]; exact List.mem_map_of_mem h
    obtain ⟨b, hb, he⟩ := mem_atomWords.1 this
    rw [← Spec.encAtom.injective he]; exact hb
  · intro h
    have : Spec.encAtom a ∈ Spec.atomWords s := mem_atomWords.2 ⟨a, h, rfl⟩
    simp only [atomsL, List.mem_map]
    exact ⟨_, this, decA_enc a⟩

theorem nodup_atomsL (s : Finset Atom) : (atomsL s).Nodup := by
  apply List.Nodup.of_map Spec.encAtom
  rw [atomsL_map_enc]
  exact Finset.sort_nodup _ _

theorem encList_atomsL (s : Finset Atom) :
    encList Spec.encAtom (atomsL s) = Spec.encAtoms s := by
  rw [encList_eq_encList_bits_map, atomsL_map_enc]
  rfl

theorem enc_eq (q : Query) :
    encPair (encList EA) (encList EA) (atomsL q.pos, atomsL q.neg) = Spec.enc q := by
  show _ = encPair Spec.encAtoms Spec.encAtoms (q.pos, q.neg)
  simp only [encPair_apply, encList_atomsL]

/-! ### The verifier on queries -/

/-- Witness encoding. -/
abbrev encW : List (List (Term × Term)) ↪ List Bool := encList (encList (encPair ET ET))

/-- The verifier on a query and a witness. -/
noncomputable def checkQ (k : ℕ) (x : Query × List (List (Term × Term))) : Bool :=
  checkL k ((atomsL x.1.pos, atomsL x.1.neg), x.2)

theorem pt_checkQ (k : ℕ) : ComputableInPolyTime (checkQ k) (encPair Spec.enc encW) encBool := by
  have hre : ComputableInPolyTime
      (fun x : Query × List (List (Term × Term)) => ((atomsL x.1.pos, atomsL x.1.neg), x.2))
      (encPair Spec.enc encW) encCIn :=
    ComputableInPolyTime.of_eq fun x => by simp only [encCIn, encPair_apply, ← enc_eq]
  have h := ComputableInPolyTime.comp (pt_checkL k) hre
  exact h

/-- Terms are a sum of variables and constants. -/
def sumToTerm : ℕ ⊕ ℕ → Term
  | .inl v => .var v
  | .inr c => .const c

/-- The decoder of terms. -/
def decT : Decoder Spec.encTerm :=
  Decoder.map (Decoder.sum Decoder.nat Decoder.nat) sumToTerm Spec.termToSum
    (fun t => by cases t <;> rfl) (fun s => by cases s <;> rfl)

/-- The decoder of witnesses. -/
def decW : Decoder encW := Decoder.list (Decoder.list (Decoder.pair decT decT))

/-! ### Correctness of the verifier -/

theorem card_eq_length {s : Finset Atom} {l : List Atom} (hl : ∀ a, a ∈ l ↔ a ∈ s)
    (hnd : l.Nodup) : s.card = l.length := by
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext a
  simp [hl]

theorem numUnifiable_eq {q : Query} {n : Atom} (hn : q.neg = {n}) {Pl : List Atom}
    (hPl : ∀ a, a ∈ Pl ↔ a ∈ q.pos) (hnd : Pl.Nodup) :
    q.numUnifiable = (unifL Pl n).length := by
  have hset : {a : Atom | a ∈ q.pos ∧ ∃ b ∈ q.neg, CanUnify a b} = ↑(unifL Pl n).toFinset := by
    ext a
    simp [unifL, hn, hPl, canUnifyB_iff]
  rw [Query.numUnifiable, hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup]
  exact hnd.filter _

theorem neg_of_list {q : Query} {Nl : List Atom} (hNl : ∀ a, a ∈ Nl ↔ a ∈ q.neg) {n : Atom}
    (h : Nl = [n]) : q.neg = {n} := by
  ext a
  simp [← hNl, h]

theorem checkL_sound {k : ℕ} {q : Query} {Pl Nl : List Atom} {W : List (List (Term × Term))}
    (hPl : ∀ a, a ∈ Pl ↔ a ∈ q.pos) (hNl : ∀ a, a ∈ Nl ↔ a ∈ q.neg) (hPnd : Pl.Nodup)
    (hNnd : Nl.Nodup) (h : checkL k ((Pl, Nl), W) = true) : IsYes k q := by
  simp only [checkL, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨⟨hsafe, hlen⟩, hrest⟩ := h
  have hq : q.InCQ1 := ⟨(safeB_iff hPl hNl).1 hsafe, by rw [card_eq_length hNl hNnd]; exact hlen⟩
  rcases Nl with _ | ⟨n, _ | ⟨m, rest⟩⟩
  · have hneg : q.neg = ∅ := by
      ext a; simp [← hNl]
    refine ⟨hq, ?_, inCQ1HT_of_neg_empty hq hneg⟩
    have : {a : Atom | a ∈ q.pos ∧ ∃ b ∈ q.neg, CanUnify a b} = ∅ := by
      ext a; simp [hneg]
    simp [Query.numUnifiable, this]
  swap
  · simp at hlen
  have hn := neg_of_list hNl rfl
  simp only [List.isEmpty_cons, Bool.false_eq_true, false_or, List.headD_cons] at hrest
  obtain ⟨hU, hall⟩ := hrest
  · refine ⟨hq, by rw [numUnifiable_eq hn hPl hPnd]; exact hU, ?_⟩
    have hU1 : ∀ a ∈ unifL Pl n, a ∈ q.pos := by
      intro a ha
      exact (hPl a).1 (List.mem_filter.1 ha).1
    have hU2 : ∀ a ∈ q.pos, CanUnify a n → a ∈ unifL Pl n := by
      intro a ha hc
      exact List.mem_filter.2 ⟨(hPl a).2 ha, (canUnifyB_iff n a).2 hc⟩
    rw [charact hq hn hPl hU1 hU2 default]
    intro I hI
    have hIk : I ∈ (List.range k).sublists :=
      List.mem_sublists.2 (hI.trans (List.range_sublist.2 hU))
    obtain ⟨j, hj, hjI⟩ := List.getElem_of_mem hIk
    have := List.all_eq_true.1 hall ((List.range k).sublists[j], j)
      (by rw [List.mem_iff_getElem]; exact ⟨j, by simpa using hj, by simp⟩)
    rw [hjI] at this
    rw [← selI_of_sublist hI]
    exact goodB_sound this

/-! ### Completeness and the witness -/

/-- The witness of an index list `J`. -/
noncomputable def witJ (Pl : List Atom) (n : Atom) (J : List ℕ) : List (Term × Term) :=
  open Classical in
  if h : ∃ σ : ℕ → Term, goodB Pl n (selI (unifL Pl n) J) (witOf (varsOf Pl) σ) = true ∧
      ∀ v ∈ varsOf Pl, σ v = Term.var v ∨
        ∃ a ∈ (unfoldB Pl n (selI (unifL Pl n) J)).2.1, σ v ∈ a.args then
    witOf (varsOf Pl) (Classical.choose h)
  else []

/-- The witness for a query. -/
noncomputable def witQ (k : ℕ) (q : Query) : List (List (Term × Term)) :=
  (List.range k).sublists.map fun J => witJ (atomsL q.pos) ((atomsL q.neg).headD default) J

theorem checkQ_complete {k : ℕ} {q : Query} (hY : IsYes k q) : checkQ k (q, witQ k q) = true := by
  obtain ⟨hq, hk, hHT⟩ := hY
  have hPl : ∀ a, a ∈ atomsL q.pos ↔ a ∈ q.pos := fun a => mem_atomsL
  have hNl : ∀ a, a ∈ atomsL q.neg ↔ a ∈ q.neg := fun a => mem_atomsL
  simp only [checkQ, checkL, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
  refine ⟨⟨(safeB_iff hPl hNl).2 hq.1, ?_⟩, ?_⟩
  · rw [← card_eq_length hNl (nodup_atomsL _)]; exact hq.2
  generalize hW : witQ k q = W
  have hlen : (atomsL q.neg).length ≤ 1 := by
    rw [← card_eq_length hNl (nodup_atomsL _)]; exact hq.2
  rcases hN : atomsL q.neg with _ | ⟨n, _ | ⟨m, rest⟩⟩
  · left; rfl
  swap
  · rw [hN] at hlen; simp at hlen
  right
  have hn := neg_of_list hNl hN
  simp only [List.headD_cons]
  set Pl := atomsL q.pos
  have hPnd : Pl.Nodup := nodup_atomsL _
  set U := unifL Pl n
  have hUk : U.length ≤ k := by rw [← numUnifiable_eq hn hPl hPnd]; exact hk
  refine ⟨hUk, ?_⟩
  have hU1 : ∀ a ∈ U, a ∈ q.pos := by
    intro a ha
    exact (hPl a).1 (List.mem_filter.1 ha).1
  have hU2 : ∀ a ∈ q.pos, CanUnify a n → a ∈ U := by
    intro a ha hc
    exact List.mem_filter.2 ⟨(hPl a).2 ha, (canUnifyB_iff n a).2 hc⟩
  have hgood := (charact hq hn hPl hU1 hU2 default).1 hHT
  have hnS : ∀ v, Term.var v ∈ n.args → ∃ a ∈ Pl, Term.var v ∈ a.args := by
    intro v hv
    obtain ⟨a, ha, hva⟩ := hq.1 n (by simp [hn]) v hv
    exact ⟨a, (hPl a).2 ha, hva⟩
  have hVs : ∀ a ∈ n :: Pl, ∀ v, Term.var v ∈ a.args → v ∈ varsOf Pl := by
    intro a ha v hv
    rcases List.mem_cons.1 ha with rfl | ha
    · exact mem_varsOf.2 (hnS v hv)
    · exact mem_varsOf.2 ⟨a, ha, hv⟩
  rw [List.all_eq_true]
  intro p hp
  rw [List.mem_iff_getElem] at hp
  obtain ⟨j, hj, rfl⟩ := hp
  simp only [List.getElem_zipIdx]
  simp only [List.length_zipIdx] at hj
  have hWj : W.getD (0 + j) [] = witJ Pl n (List.range k).sublists[j] := by
    rw [← hW, witQ, hN]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Pl]
  rw [hWj]
  set J := (List.range k).sublists[j]
  have hJ : J.Sublist (List.range k) := List.mem_sublists.1 (List.getElem_mem hj)
  have hI : (J.filter fun i => decide (i < U.length)).Sublist (List.range U.length) := by
    rw [← filter_range_lt hUk]
    exact hJ.filter _
  have hG : Good Pl n (selI U J) := by
    rw [selI_eq_filter]
    exact hgood _ hI
  have hex := goodB_complete (varsOf Pl) hVs hnS hG
  simp only [witJ]
  rw [dif_pos hex]
  exact (Classical.choose_spec hex).1

/-! ### Length of the witness -/

/-- All unfoldings computed by the verifier. -/
noncomputable def allUnf (k : ℕ) (q : Query) : List (Bool × List Atom × Atom) :=
  (List.range k).sublists.map fun J => unfoldB (atomsL q.pos) ((atomsL q.neg).headD default)
    (selI (unifL (atomsL q.pos) ((atomsL q.neg).headD default)) J)

theorem pt_allUnf (k : ℕ) : ComputableInPolyTime (allUnf k) Spec.enc (encList encUOut) := by
  have hre : ComputableInPolyTime (fun q : Query => (atomsL q.pos, atomsL q.neg)) Spec.enc
      (encPair (encList EA) (encList EA)) := ComputableInPolyTime.of_eq fun q => enc_eq q
  have h : ComputableInPolyTime (fun x : List Atom × List Atom => (List.range k).sublists.map
      fun J => unfoldB x.1 (x.2.headD default) (selI (unifL x.1 (x.2.headD default)) J))
      (encPair (encList EA) (encList EA)) (encList encUOut) := by
    fun_prop
  have h' := ComputableInPolyTime.comp h hre
  exact h'

theorem len_term_le_atom {a : Atom} {t : Term} (ht : t ∈ a.args) : (ET t).length ≤ (EA a).length := by
  rw [encAtom_eq, length_encPair]
  dsimp only
  have := length_le_encList ET ht
  omega

theorem len_pos_le (q : Query) : (encList EA (atomsL q.pos)).length ≤ (Spec.enc q).length := by
  rw [encList_atomsL, Spec.length_enc]
  omega

theorem len_varsOf_le (Pl : List Atom) : (varsOf Pl).length ≤ (encList EA Pl).length := by
  induction Pl with
  | nil => simp [varsOf]
  | cons a Pl ih =>
    have h1 : (a.args.filterMap varOf).length ≤ a.args.length := List.length_filterMap_le _ _
    have h2 : a.args.length ≤ (encList ET a.args).length := length_le_length_encList _ _
    have h3 : (encList ET a.args).length ≤ (EA a).length := by
      rw [encAtom_eq, length_encPair]; dsimp only; omega
    have : varsOf (a :: Pl) = a.args.filterMap varOf ++ varsOf Pl := by
      simp [varsOf]
    rw [this, List.length_append, encList_cons, List.length_append, length_frame]
    omega

theorem len_witJ_le (k : ℕ) (q : Query) (J : List ℕ) (hJ : J ∈ (List.range k).sublists) :
    (encList (encPair ET ET) (witJ (atomsL q.pos) ((atomsL q.neg).headD default) J)).length ≤
      (Spec.enc q).length * (2 * (3 * (Spec.enc q).length + 1 +
        (encList encUOut (allUnf k q)).length) + 1) := by
  set N := (Spec.enc q).length
  set Bq := (encList encUOut (allUnf k q)).length
  set Pl := atomsL q.pos
  set n := (atomsL q.neg).headD default
  simp only [witJ]
  split_ifs with hex
  swap
  · simp
  obtain ⟨-, hσ⟩ := Classical.choose_spec hex
  set σ := Classical.choose hex
  have hvar : ∀ v ∈ varsOf Pl, (ET (Term.var v)).length ≤ N := by
    intro v hv
    obtain ⟨a, ha, hva⟩ := mem_varsOf.1 hv
    exact (len_term_le_atom hva).trans ((length_le_encList EA ha).trans (len_pos_le q))
  have hval : ∀ v ∈ varsOf Pl, (ET (σ v)).length ≤ N + Bq := by
    intro v hv
    rcases hσ v hv with h | ⟨a, ha, hta⟩
    · rw [h]; have := hvar v hv; omega
    · have h1 := len_term_le_atom hta
      have h2 := length_le_encList EA ha
      have h3 : (encList EA (unfoldB Pl n (selI (unifL Pl n) J)).2.1).length ≤
          (encUOut (unfoldB Pl n (selI (unifL Pl n) J))).length := by
        simp only [encUOut, length_encPair]; omega
      have h4 : (encUOut (unfoldB Pl n (selI (unifL Pl n) J))).length ≤ Bq :=
        length_le_encList encUOut (List.mem_map_of_mem hJ)
      omega
  have := length_encList_le_mul (encPair ET ET) (witOf (varsOf Pl) σ) (3 * N + 1 + Bq) (by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp
    rw [length_encPair]
    dsimp only
    have := hvar v hv
    have := hval v hv
    omega)
  have hlen : (witOf (varsOf Pl) σ).length ≤ N := by
    rw [witOf, List.length_map]
    exact (len_varsOf_le Pl).trans (len_pos_le q)
  exact this.trans (Nat.mul_le_mul_right _ hlen)

theorem witQ_polyBounded (k : ℕ) :
    PolyBounded (fun q => (Spec.enc q).length) (fun q => (encW (witQ k q)).length) := by
  have hB := (pt_allUnf k).polyBounded_length
  have hF : PolyBounded (fun q => (Spec.enc q).length) (fun q =>
      (List.range k).sublists.length * (2 * ((Spec.enc q).length * (2 * (3 * (Spec.enc q).length + 1 +
        (encList encUOut (allUnf k q)).length) + 1)) + 1)) := by
    refine (PolyBounded.const _).mul (((PolyBounded.const 2).mul (PolyBounded.self.mul
      (((PolyBounded.const 2).mul ((((PolyBounded.const 3).mul PolyBounded.self).add
        (PolyBounded.const 1)).add hB)).add (PolyBounded.const 1)))).add (PolyBounded.const 1))
  refine hF.mono fun q => ?_
  have := length_encList_le_mul (encList (encPair ET ET)) (witQ k q) _ (by
    intro w hw
    obtain ⟨J, hJ, rfl⟩ := List.mem_map.1 hw
    exact len_witJ_le k q J hJ)
  simpa [witQ, encW] using this

/-- **Membership in NP** for every bound `k`. -/
theorem isYes_mem_NP (k : ℕ) : {i | IsYes k i} ∈ NP Spec.enc := by
  obtain ⟨p, hp⟩ := (witQ_polyBounded k).exists_polynomial
  refine mem_NP_of_check decW (pt_checkQ k) (fun q W h => ?_) (fun q hq => ⟨witQ k q,
    checkQ_complete hq, hp q⟩)
  exact checkL_sound (fun a => mem_atomsL) (fun a => mem_atomsL) (nodup_atomsL _)
    (nodup_atomsL _) h

end Problem
