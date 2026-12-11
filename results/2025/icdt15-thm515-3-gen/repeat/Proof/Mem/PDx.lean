import Proof.Mem.AnnFilt
import Proof.Mem.FOSEq4

/-!
# The positional description of an instance, read off its encoding
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Mem

open Spec

variable (x : Problem.Instance)

/-- Positions. -/
abbrev Wx := Fin (serialize x).length

theorem len_ann : (ann x).length = (serialize x).length := length_ann x

/-- The annotation of a position. -/
def annAt (p : Wx x) : Ann := (ann x)[p.val]'(by rw [len_ann]; exact p.isLt)

theorem annAt_tok (p : Wx x) : (annAt x p).tok = (serialize x)[p] := by
  have := congrArg (fun l => l[p.val]?) (ann_tok x)
  simp only [List.getElem?_map] at this
  rw [List.getElem?_eq_getElem (by rw [len_ann]; exact p.isLt),
    List.getElem?_eq_getElem p.isLt] at this
  simpa [annAt] using this

/-- Prefix counts of starts. -/
def pcB (p : Wx x) : ℕ := pc startB (ann x) p.val
def pcA (p : Wx x) : ℕ := pc startA (ann x) p.val
def pcN (p : Wx x) : ℕ := pc startN (ann x) p.val

theorem ann_eq_B : (blocksSB 0 (toBlocks x)).flatten = ann x := blocksSB_flatten 0 _
theorem ann_eq_A : (blocksSA 0 (toBlocks x)).flatten = ann x := blocksSA_flatten 0 _
theorem ann_eq_N : (blocksSN 0 (toBlocks x)).flatten = ann x := blocksSN_flatten 0 _

theorem pcB_iff (p q : Wx x) : pcB x p = pcB x q ↔ (annAt x p).blk = (annAt x q).blk := by
  have h := segs_sid_iff (segsB 0 (toBlocks x)) (p := p.val) (q := q.val)
    (by rw [ann_eq_B, len_ann]; exact p.isLt) (by rw [ann_eq_B, len_ann]; exact q.isLt)
  simp only [ann_eq_B] at h
  exact h.symm

theorem pcA_iff (p q : Wx x) : pcA x p = pcA x q ↔
    ((annAt x p).blk, (annAt x p).loc.aid) = ((annAt x q).blk, (annAt x q).loc.aid) := by
  have h := segs_sid_iff (segsA 0 (toBlocks x)) (p := p.val) (q := q.val)
    (by rw [ann_eq_A, len_ann]; exact p.isLt) (by rw [ann_eq_A, len_ann]; exact q.isLt)
  simp only [ann_eq_A] at h
  exact h.symm

theorem pcN_iff (p q : Wx x) : pcN x p = pcN x q ↔
    ((annAt x p).blk, (annAt x p).loc) = ((annAt x q).blk, (annAt x q).loc) := by
  have h := segs_sid_iff (segsN 0 (toBlocks x)) (p := p.val) (q := q.val)
    (by rw [ann_eq_N, len_ann]; exact p.isLt) (by rw [ann_eq_N, len_ann]; exact q.isLt)
  simp only [ann_eq_N] at h
  exact h.symm

/-- Filtering positions by a property of their annotations. -/
theorem filter_pos (Q : Ann → Bool) :
    ((List.finRange (serialize x).length).filter fun p => Q (annAt x p)).map (annAt x) =
      (ann x).filter Q := by
  have h1 : (List.finRange (serialize x).length).map (annAt x) = ann x := by
    apply List.ext_getElem (by simp [len_ann])
    intro i h1 h2
    simp [annAt]
  calc _ = ((List.finRange (serialize x).length).map (annAt x)).filter Q := by
        rw [List.filter_map]; rfl
    _ = _ := by rw [h1]

/-! ### Heads -/

variable {x}

theorem filter_zipIdx_fst {α β : Type} (l : List α) (P : α → Bool) (f : α → β) :
    ((l.zipIdx.filter fun p => P p.1).map fun p => f p.1) = (l.filter P).map f := by
  have : ((l.zipIdx.filter fun p => P p.1).map fun p => f p.1) =
      ((l.zipIdx.filter fun p => P p.1).map Prod.fst).map f := by simp [List.map_map]
  rw [this]
  congr 1
  calc _ = (l.zipIdx.map Prod.fst).filter P := by rw [List.filter_map]; rfl
    _ = _ := by rw [List.zipIdx_map_fst]

theorem ann_filter_head (K : Kind) :
    (ann x).filter (fun e => e.tok == Tok.head K) =
      ((toBlocks x).zipIdx.filter fun p => p.1.1 == K).map fun p => headA K p.2 := by
  rw [ann, blocksA_filter_head]

theorem toBlocks_filter (K : Kind) : (toBlocks x).filter (fun kb => kb.1 == K) =
    match K with
    | .query => [(.query, (x.query.answer, x.query.body))]
    | .pos => x.pos.map fun e => (.pos, (e.tuple, e.facts))
    | .neg => x.neg.map fun e => (.neg, (e.tuple, e.facts))
    | .cand => [(.cand, (x.candidate.answer, x.candidate.body))] := by
  have e1 : ∀ (l : List Problem.DataExample) (K K' : Kind), K ≠ K' →
      List.filter (fun _ => K == K') l = [] := by
    intro l K K' h; simp [h]
  cases K <;> simp [toBlocks, List.filter_cons, List.filter_append, List.filter_map,
    Function.comp_def, e1]

/-- The positions of the heads of a kind. -/
def headsK (K : Kind) : List (Wx x) :=
  (List.finRange (serialize x).length).filter fun p => (annAt x p).tok == Tok.head K

theorem headsK_ann (K : Kind) : (headsK (x := x) K).map (annAt x) =
    ((toBlocks x).zipIdx.filter fun p => p.1.1 == K).map fun p => headA K p.2 := by
  rw [headsK, filter_pos (x := x) (fun e => e.tok == Tok.head K), ann_filter_head]

theorem length_headsK (K : Kind) : (headsK (x := x) K).length =
    ((toBlocks x).filter fun kb => kb.1 == K).length := by
  have := congrArg List.length (headsK_ann (x := x) K)
  rw [List.length_map, List.length_map] at this
  rw [this]
  have h2 := congrArg List.length (filter_zipIdx_fst (toBlocks x) (fun kb => kb.1 == K) id)
  simp only [List.length_map] at h2
  exact h2

theorem mem_headsK {K : Kind} {p : Wx x} : p ∈ headsK K ↔ (annAt x p).tok = Tok.head K := by
  simp [headsK]

theorem headsK_spec {K : Kind} {h : Wx x} (hh : h ∈ headsK K) :
    ∃ i, ∃ hi : i < (toBlocks x).length, annAt x h = headA K i ∧ ((toBlocks x)[i]).1 = K := by
  have : annAt x h ∈ ((toBlocks x).zipIdx.filter fun p => p.1.1 == K).map fun p => headA K p.2 := by
    rw [← headsK_ann]; exact List.mem_map_of_mem hh
  simp only [List.mem_map, List.mem_filter, beq_iff_eq] at this
  obtain ⟨⟨kb, i⟩, ⟨hm, hk⟩, he⟩ := this
  obtain ⟨-, hi, hkb⟩ := List.mem_zipIdx hm
  refine ⟨i, by simpa using hi, he.symm, ?_⟩
  simp only [Nat.sub_zero] at hkb
  rw [← hkb]; exact hk

/-! ### The description -/

variable (x)

def tlx (h : Wx x) : List (Wx x) :=
  (List.finRange (serialize x).length).filter fun t => isTupLd (annAt x t).tok && pcB x t == pcB x h
def alx (h : Wx x) : List (Wx x) :=
  (List.finRange (serialize x).length).filter fun s => isSymLd (annAt x s).tok && pcB x s == pcB x h
def argsx (s : Wx x) : List (Wx x) :=
  (List.finRange (serialize x).length).filter fun b => isArgLd (annAt x b).tok && pcA x b == pcA x s

theorem toBlocks_ne : toBlocks x ≠ [] := by simp [toBlocks]

theorem toBlocks_zero : (toBlocks x)[0]'(by simp [toBlocks]) =
    (.query, (x.query.answer, x.query.body)) := by simp [toBlocks]

theorem len_pos : 0 < (serialize x).length := by
  rw [← len_ann, ann]
  simp [toBlocks, blocksA, blockA]

def hqx : Wx x := ⟨0, len_pos x⟩

theorem annAt_hqx : annAt x (hqx x) = headA .query 0 := by
  simp only [annAt, hqx, ann]
  simp [toBlocks, blocksA, blockA, headA]

theorem headsK_cand_ne : headsK (x := x) .cand ≠ [] := by
  intro h
  have := length_headsK (x := x) .cand
  rw [h, toBlocks_filter] at this
  simp at this

def hcx : Wx x := (headsK (x := x) .cand).head (headsK_cand_ne x)

theorem hcx_mem : hcx x ∈ headsK (x := x) .cand := List.head_mem _

variable {x}

theorem beq_congr' {a b : ℕ} {c d : ℕ} (h : a = b ↔ c = d) : (a == b) = (c == d) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact h

theorem beq_congr2 {a b : ℕ} {c d : ℕ × ℕ} (h : a = b ↔ c = d) : (a == b) = (c == d) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact h

/-- The data of a block, read off its head. -/
theorem block_data {h : Wx x} {k : Kind} {i : ℕ} (hi : i < (toBlocks x).length)
    (hh : annAt x h = headA k i) :
    (tlx x h).map (fun p => (annAt x p).val) = ((toBlocks x)[i]).2.1 ∧
    (alx x h).map (fun s => ((annAt x s).val, (argsx x s).map fun p => (annAt x p).val)) =
      ((toBlocks x)[i]).2.2 := by
  have hb : (annAt x h).blk = i := by rw [hh]; rfl
  have hfilt : ∀ Q : Ann → Bool, ((ann x).filter fun e => Q e && e.blk == i) =
      (blockA i (toBlocks x)[i]).filter Q := by
    intro Q
    rw [ann, blocksA_filter_blk _ i 0 _, dif_pos ⟨Nat.zero_le _, by simpa using hi⟩]
    simp
  constructor
  · have e1 : (tlx x h).map (annAt x) = (ann x).filter fun e => isTupLd e.tok && e.blk == i := by
      have : tlx x h = (List.finRange (serialize x).length).filter
          fun t => (fun e => isTupLd e.tok && e.blk == i) (annAt x t) := by
        apply List.filter_congr
        intro t _
        congr 1
        exact beq_congr' (by rw [pcB_iff, hb])
      rw [this]; exact filter_pos x (fun e => isTupLd e.tok && e.blk == i)
    rw [show (fun p => (annAt x p).val) = Ann.val ∘ annAt x from rfl, ← List.map_map, e1, hfilt]
    exact blockA_filter_tup i (toBlocks x)[i]
  · set ats := ((toBlocks x)[i]).2.2 with hats
    have e1 : (alx x h).map (annAt x) = (ann x).filter fun e => isSymLd e.tok && e.blk == i := by
      have : alx x h = (List.finRange (serialize x).length).filter
          fun t => (fun e => isSymLd e.tok && e.blk == i) (annAt x t) := by
        apply List.filter_congr
        intro t _
        congr 1
        exact beq_congr' (by rw [pcB_iff, hb])
      rw [this]; exact filter_pos x (fun e => isSymLd e.tok && e.blk == i)
    have hsym : ((alx x h).map (annAt x)).map (fun e => (e.val, e.loc)) =
        ats.mapIdx fun j at' => (at'.1, Loc.sym j) := by
      rw [e1, hfilt]
      exact blockA_filter_sym i (toBlocks x)[i]
    -- the arguments of an atom position
    let G : ℕ × Loc → Problem.Atom := fun vl => (vl.1, match vl.2 with
      | .sym j => if hj : j < ats.length then (ats[j]).2 else []
      | _ => [])
    have hG : ∀ s ∈ alx x h, ((annAt x s).val, (argsx x s).map fun p => (annAt x p).val) =
        G ((annAt x s).val, (annAt x s).loc) := by
      intro s hs
      have hmem : ((annAt x s).val, (annAt x s).loc) ∈ ats.mapIdx fun j at' => (at'.1, Loc.sym j) := by
        rw [← hsym, List.map_map]; exact List.mem_map_of_mem hs
      rw [List.mem_mapIdx] at hmem
      obtain ⟨j, hj, hje⟩ := hmem
      simp only [Prod.mk.injEq] at hje
      have hsb : (annAt x s).blk = i := by
        have hs' : annAt x s ∈ (ann x).filter fun e => isSymLd e.tok && e.blk == i := by
          rw [← e1]; exact List.mem_map_of_mem hs
        have := (List.mem_filter.mp hs').2
        simp only [Bool.and_eq_true, beq_iff_eq] at this
        exact this.2
      simp only [G, ← hje.2, dif_pos hj]
      refine Prod.ext rfl ?_
      have e2 : (argsx x s).map (annAt x) =
          (ann x).filter fun e => (isArgLd e.tok && e.loc.aid == j + 1) && e.blk == i := by
        have : argsx x s = (List.finRange (serialize x).length).filter
            fun b => (fun e => (isArgLd e.tok && e.loc.aid == j + 1) && e.blk == i) (annAt x b) := by
          apply List.filter_congr
          intro b _
          have hp : (pcA x b == pcA x s) = (((annAt x b).blk, (annAt x b).loc.aid) == (i, j + 1)) := by
            rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, pcA_iff, hsb, ← hje.2]; rfl
          rw [hp, Bool.eq_iff_iff]
          simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq]
          tauto
        rw [this]; exact filter_pos x (fun e => (isArgLd e.tok && e.loc.aid == j + 1) && e.blk == i)
      rw [show (fun p => (annAt x p).val) = Ann.val ∘ annAt x from rfl, ← List.map_map, e2, hfilt]
      have := blockA_filter_arg i (toBlocks x)[i] j
      rw [dif_pos hj] at this
      exact this
    rw [List.map_congr_left hG]
    have : (alx x h).map (fun s => G ((annAt x s).val, (annAt x s).loc)) =
        (((alx x h).map (annAt x)).map (fun e => (e.val, e.loc))).map G := by
      simp [List.map_map]
    rw [this, hsym]
    apply List.ext_getElem (by simp)
    intro j h1 h2
    simp only [List.getElem_map, List.getElem_mapIdx, G]
    rw [dif_pos (by simpa using h2)]

variable (x)

/-- **The positional description of an instance.** -/
noncomputable def PDx : PD (Wx x) where
  hq := hqx x
  hc := hcx x
  pos := headsK .pos
  neg := headsK .neg
  tl := tlx x
  al := alx x
  args := argsx x
  val p := (annAt x p).val
  tIdx t := if isTupLd (annAt x t).tok then (tlx x t).idxOf t else (serialize x).length + 1
  aIdx b := if isArgLd (annAt x b).tok then (argsx x b).idxOf b else (serialize x).length + 1

variable {x}

theorem cqOf_head {h : Wx x} {k : Kind} {i : ℕ} (hi : i < (toBlocks x).length)
    (hh : annAt x h = headA k i) :
    (PDx x).cqOf h = ⟨((toBlocks x)[i]).2.1, ((toBlocks x)[i]).2.2⟩ ∧
    (PDx x).exOf h = ⟨((toBlocks x)[i]).2.2, ((toBlocks x)[i]).2.1⟩ := by
  obtain ⟨h1, h2⟩ := block_data hi hh
  constructor
  · show (⟨(tlx x h).map (fun p => (annAt x p).val), (alx x h).map (fun s =>
      ((annAt x s).val, (argsx x s).map fun p => (annAt x p).val))⟩ : Problem.CQ) = _
    rw [h1, h2]
  · show (⟨(alx x h).map (fun s => ((annAt x s).val, (argsx x s).map fun p => (annAt x p).val)),
      (tlx x h).map (fun p => (annAt x p).val)⟩ : Problem.DataExample) = _
    rw [h1, h2]

theorem toBlocks_kind_unique {K : Kind} (hK : K = .query ∨ K = .cand) {i : ℕ}
    (hi : i < (toBlocks x).length) (he : ((toBlocks x)[i]).1 = K) :
    (toBlocks x)[i] = ((toBlocks x).filter fun kb => kb.1 == K).head (by
      intro h0; rw [toBlocks_filter] at h0; rcases hK with rfl | rfl <;> simp at h0) := by
  have hm : (toBlocks x)[i] ∈ (toBlocks x).filter fun kb => kb.1 == K := by
    simp [List.getElem_mem, he]
  rcases hK with rfl | rfl
  · simp only [toBlocks_filter, List.mem_singleton] at hm
    simp only [toBlocks_filter, List.head_cons]; exact hm
  · simp only [toBlocks_filter, List.mem_singleton] at hm
    simp only [toBlocks_filter, List.head_cons]; exact hm

theorem pdx_inst : (PDx x).inst = x := by
  obtain ⟨ic, hic, hhc, hkc⟩ := headsK_spec (hcx_mem x)
  have hcand : (toBlocks x)[ic] = (.cand, (x.candidate.answer, x.candidate.body)) := by
    rw [toBlocks_kind_unique (Or.inr rfl) hic hkc]; simp [toBlocks_filter]
  have hq0 : (toBlocks x)[0]'(by simp [toBlocks]) = (.query, (x.query.answer, x.query.body)) :=
    toBlocks_zero x
  -- examples
  let E : Ann → Problem.DataExample := fun a => match (toBlocks x)[a.blk]? with
    | some kb => (⟨kb.2.2, kb.2.1⟩ : Problem.DataExample)
    | none => ⟨[], []⟩
  have hex : ∀ K : Kind, ∀ h ∈ headsK (x := x) K, (PDx x).exOf h = (E ∘ annAt x) h := by
    intro K h hh
    obtain ⟨i, hi, hha, -⟩ := headsK_spec hh
    rw [(cqOf_head hi hha).2, Function.comp_apply, hha]
    simp [E, headA, List.getElem?_eq_getElem hi]
  have hexs : ∀ K : Kind, ((headsK (x := x) K).map (PDx x).exOf) =
      ((toBlocks x).filter fun kb => kb.1 == K).map fun kb => ⟨kb.2.2, kb.2.1⟩ := by
    intro K
    rw [List.map_congr_left (hex K), ← List.map_map, headsK_ann, List.map_map,
      ← filter_zipIdx_fst (toBlocks x) (fun kb => kb.1 == K)]
    apply List.map_congr_left
    intro p hp
    obtain ⟨-, hi, hkb⟩ := List.mem_zipIdx (List.mem_filter.mp hp).1
    simp only [Nat.sub_zero] at hkb
    simp only [Function.comp_apply, E, headA, List.getElem?_eq_getElem (by simpa using hi)]
    rw [← hkb]
  cases x with
  | mk q pos neg cand =>
    simp only [PD.inst]
    congr 1
    · have := (cqOf_head (x := ⟨q, pos, neg, cand⟩) (by simp [toBlocks]) (annAt_hqx _)).1
      rw [show (PDx ⟨q, pos, neg, cand⟩).hq = hqx _ from rfl, this]
      simp [toBlocks]
    · rw [show (PDx ⟨q, pos, neg, cand⟩).pos = headsK .pos from rfl, hexs, toBlocks_filter]
      simp [Function.comp_def]
    · rw [show (PDx ⟨q, pos, neg, cand⟩).neg = headsK .neg from rfl, hexs, toBlocks_filter]
      simp [Function.comp_def]
    · rw [show (PDx ⟨q, pos, neg, cand⟩).hc = hcx _ from rfl, (cqOf_head hic hhc).1, hcand]

theorem finRange_filter_nodup (n : ℕ) (P : Fin n → Bool) : ((List.finRange n).filter P).Nodup :=
  (List.nodup_finRange n).filter _

theorem pdx_good : (PDx x).Good := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h i hi
    set t := (tlx x h)[i] with ht
    have hmem : t ∈ tlx x h := List.getElem_mem _
    have hp := (List.mem_filter.mp hmem).2
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    have heq : tlx x t = tlx x h := by
      apply List.filter_congr; intro s _; rw [hp.2]
    show (if isTupLd (annAt x t).tok then (tlx x t).idxOf t else _) = i
    rw [if_pos hp.1, heq, ht]
    have := List.get_idxOf (finRange_filter_nodup _ _) ⟨i, hi⟩
    simpa [tlx] using this
  · intro h i hi
    set t := (argsx x h)[i] with ht
    have hmem : t ∈ argsx x h := List.getElem_mem _
    have hp := (List.mem_filter.mp hmem).2
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    have heq : argsx x t = argsx x h := by
      apply List.filter_congr; intro s _; rw [hp.2]
    show (if isArgLd (annAt x t).tok then (argsx x t).idxOf t else _) = i
    rw [if_pos hp.1, heq, ht]
    have := List.get_idxOf (finRange_filter_nodup _ _) ⟨i, hi⟩
    simpa [argsx] using this
  · intro h; exact finRange_filter_nodup _ _
  · intro s hs hs'
    have h1 := (List.mem_filter.mp hs).2
    have h2 := (List.mem_filter.mp hs').2
    simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
    have hb := (pcB_iff x (hqx x) (hcx x)).mp (h1.2.symm.trans h2.2)
    obtain ⟨ic, hic, hhc, hkc⟩ := headsK_spec (hcx_mem x)
    rw [annAt_hqx, hhc] at hb
    simp only [headA] at hb
    subst hb
    rw [toBlocks_zero] at hkc
    exact Kind.noConfusion hkc
  · intro he
    have h1 := annAt_hqx x
    obtain ⟨ic, hic, hhc, -⟩ := headsK_spec (hcx_mem x)
    have : annAt x (hqx x) = annAt x (hcx x) := by
      show annAt x (PDx x).hq = annAt x (PDx x).hc
      rw [he]
    rw [h1, hhc] at this
    simp only [headA, Ann.mk.injEq, Tok.head.injEq] at this
    exact Kind.noConfusion this.1

theorem pdx_card : 2 ≤ Fintype.card (Wx x) := by
  have hne := (pdx_good (x := x)).hq_ne_hc
  have : ({(PDx x).hq, (PDx x).hc} : Finset (Wx x)).card = 2 := Finset.card_pair hne
  rw [← this]
  exact Finset.card_le_univ _

/-- **Yes-instances, over the positions of their encoding.** -/
theorem isYes_iff_pos : Problem.IsYes x ↔ ∃ r1 : R1 (Wx x), ∀ r2 : R2 (Wx x),
    ∃ r3 : Intf.R3' (Wx x), (PDx x).intf.PsiFO (PDx x).hq (PDx x).hc r1 r2 r3 := by
  haveI : Inhabited (Wx x) := ⟨hqx x⟩
  have := (PDx x).isYes_iff_fo pdx_good pdx_card
  rwa [pdx_inst] at this

end Mem
