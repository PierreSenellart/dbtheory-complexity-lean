import Problem

/-!
# Attack-graph lemmas

* `Proof.attacks_iff`: attacks as reachability in the Gaifman graph restricted to variables
  outside the closure.
* `Proof.attack_trans`: if `F ⇝ G ⇝ H` then `F ⇝ H` or `G ⇝ F` (Koutris–Wijsen).
* `Proof.exists_strong_two_cycle`: a strong cycle yields a strong attack `F ⇝ G` with `G ⇝ F`.
-/

namespace Proof

open Problem

/-! ## Closures -/

theorem InClosure.trans {Λ : List (List ℕ × List ℕ)} {X Y : List ℕ} {z : ℕ}
    (hY : ∀ y ∈ Y, InClosure Λ X y) (h : InClosure Λ Y z) : InClosure Λ X z := by
  induction h with
  | base hx => exact hY _ hx
  | step hlr _ hx ih => exact .step hlr ih hx

theorem InClosure.mono {Λ Λ' : List (List ℕ × List ℕ)} {X : List ℕ} {z : ℕ}
    (hΛ : ∀ p ∈ Λ, p ∈ Λ') (h : InClosure Λ X z) : InClosure Λ' X z := by
  induction h with
  | base hx => exact .base hx
  | step hlr _ hx ih => exact .step (hΛ _ hlr) ih hx

theorem InClosure.of_fd {Λ : List (List ℕ × List ℕ)} {X l r : List ℕ} {z : ℕ}
    (hlr : (l, r) ∈ Λ) (hl : ∀ y ∈ l, InClosure Λ X y) (hz : z ∈ r) : InClosure Λ X z :=
  .step hlr hl hz

theorem mem_eraseIdx_of_ne {q : Query} {a : Atom} (ha : a ∈ q) (i : Fin q.length)
    (hne : a ≠ q[i]) : a ∈ q.eraseIdx i := by
  rw [List.mem_eraseIdx_iff_getElem]
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  refine ⟨j, hj, ?_, rfl⟩
  rintro rfl
  exact hne rfl

theorem mem_of_mem_eraseIdx {q : Query} {a : Atom} {i : ℕ} (h : a ∈ q.eraseIdx i) : a ∈ q :=
  List.mem_of_mem_eraseIdx h

theorem atomFD_mem_fdsWithout {keys : KeySpec} {q : Query} {a : Atom} (ha : a ∈ q)
    (i : Fin q.length) (hne : a ≠ q[i]) : atomFD keys a ∈ fdsWithout keys q i :=
  List.mem_map_of_mem (mem_eraseIdx_of_ne ha i hne)

theorem atomFD_mem_fdsAll {keys : KeySpec} {q : Query} {a : Atom} (ha : a ∈ q) :
    atomFD keys a ∈ fdsAll keys q :=
  List.mem_map_of_mem ha

theorem fdsWithout_sub_fdsAll {keys : KeySpec} {q : Query} (i : ℕ) :
    ∀ p ∈ fdsWithout keys q i, p ∈ fdsAll keys q := by
  intro p hp
  unfold fdsWithout at hp
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
  exact List.mem_map_of_mem (mem_of_mem_eraseIdx ha)

theorem keyVars_sub_args {keys : KeySpec} {a : Atom} {x : ℕ} (h : x ∈ keyVars keys a) :
    x ∈ a.args := List.mem_of_mem_take h

theorem nonKeyVars_sub_args {keys : KeySpec} {a : Atom} {x : ℕ} (h : x ∈ nonKeyVars keys a) :
    x ∈ a.args := List.mem_of_mem_drop h

theorem mem_key_or_nonKey {keys : KeySpec} {a : Atom} {x : ℕ} (h : x ∈ a.args) :
    x ∈ keyVars keys a ∨ x ∈ nonKeyVars keys a := by
  unfold keyVars nonKeyVars
  rw [← List.take_append_drop (keys a.rel) a.args] at h
  exact List.mem_append.1 h

theorem mem_vars {q : Query} {a : Atom} {x : ℕ} (ha : a ∈ q) (hx : x ∈ a.args) : x ∈ q.vars := by
  unfold Query.vars
  rw [List.mem_dedup, List.mem_flatMap]
  exact ⟨a, ha, hx⟩

/-! ## Attacks as reachability -/

/-- Adjacency in the Gaifman graph of `q` restricted to the variables satisfying `S`. -/
def Adj (q : Query) (S : ℕ → Prop) (x y : ℕ) : Prop :=
  S x ∧ S y ∧ ∃ a ∈ q, x ∈ a.args ∧ y ∈ a.args

theorem Adj.symm {q : Query} {S : ℕ → Prop} {x y : ℕ} (h : Adj q S x y) : Adj q S y x :=
  ⟨h.2.1, h.1, let ⟨a, ha, hx, hy⟩ := h.2.2; ⟨a, ha, hy, hx⟩⟩

theorem rtg_symm {q : Query} {S : ℕ → Prop} {x y : ℕ}
    (h : Relation.ReflTransGen (Adj q S) x y) : Relation.ReflTransGen (Adj q S) y x :=
  by
    induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact .head (Adj.symm hbc) ih

theorem rtg_end {q : Query} {S : ℕ → Prop} {x y : ℕ} (hx : S x)
    (h : Relation.ReflTransGen (Adj q S) x y) : S y := by
  induction h with
  | refl => exact hx
  | tail _ hbc _ => exact hbc.2.1

/-- The closure `F⁺` of the key of the `i`-th atom w.r.t. the other atoms. -/
def Plus (keys : KeySpec) (q : Query) (i : Fin q.length) (x : ℕ) : Prop :=
  InClosure (fdsWithout keys q i) (keyVars keys q[i]) x

theorem attacks_iff {keys : KeySpec} {q : Query} {i : Fin q.length} {x : ℕ} :
    Attacks keys q i x ↔ ∃ x₁ ∈ nonKeyVars keys q[i], ¬ Plus keys q i x₁ ∧
      Relation.ReflTransGen (Adj q (fun v => ¬ Plus keys q i v)) x₁ x := by
  constructor
  · rintro ⟨x₁, rest, hx₁, hlast, hadj, hnot⟩
    refine ⟨x₁, hx₁, (hnot x₁ (List.mem_cons_self)).2, ?_⟩
    rw [← hlast]
    apply List.relationReflTransGen_of_exists_isChain_cons
    · rw [List.isChain_iff_getElem]
      intro k hk
      obtain ⟨a, ha, h1, h2⟩ := hadj k hk
      exact ⟨(hnot _ (List.getElem_mem _)).2, (hnot _ (List.getElem_mem _)).2, a, ha, h1, h2⟩
    · rfl
  · rintro ⟨x₁, hx₁, hn, hr⟩
    obtain ⟨l, hl, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen hr
    refine ⟨x₁, l, hx₁, hlast, ?_, ?_⟩
    · intro k hk
      have := (List.isChain_iff_getElem.1 hl) k hk
      exact this.2.2
    · intro v hv
      have hgood : ¬ Plus keys q i v := by
        have := List.IsChain.induction (fun v => ¬ Plus keys q i v) (x₁ :: l) hl
          (fun _ _ h _ => h.2.1) (fun _ => hn)
        exact this v hv
      refine ⟨?_, hgood⟩
      -- every element of the chain lies in some atom
      rcases List.mem_cons.1 hv with rfl | hv'
      · exact mem_vars (List.getElem_mem i.isLt) (nonKeyVars_sub_args hx₁)
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv'
        have := (List.isChain_iff_getElem.1 hl) k (by simp; omega)
        obtain ⟨a, ha, _, h2⟩ := this.2.2
        exact mem_vars ha (by simpa using h2)

/-- Any variable of the `i`-th atom outside `F⁺` is a non-key variable of it. -/
theorem nonKey_of_not_plus {keys : KeySpec} {q : Query} {i : Fin q.length} {x : ℕ}
    (hx : x ∈ q[i].args) (hn : ¬ Plus keys q i x) : x ∈ nonKeyVars keys q[i] := by
  rcases mem_key_or_nonKey (keys := keys) hx with h | h
  · exact absurd (.base h) hn
  · exact h

theorem attacks_of_rtg {keys : KeySpec} {q : Query} {i : Fin q.length} {x₁ x : ℕ}
    (hx₁ : x₁ ∈ q[i].args) (hn : ¬ Plus keys q i x₁)
    (h : Relation.ReflTransGen (Adj q (fun v => ¬ Plus keys q i v)) x₁ x) :
    Attacks keys q i x :=
  attacks_iff.2 ⟨x₁, nonKey_of_not_plus hx₁ hn, hn, h⟩

/-! ## Composition of attacks -/

/-- If `F` attacks a key variable of `G`, then a variable of `F⁺` outside `G⁺` is reachable, outside
`G⁺`, from a key variable of `F` outside `G⁺`. -/
theorem plus_reach {keys : KeySpec} {q : Query} {iF iG : Fin q.length}
    (hkey : ∃ y ∈ keyVars keys q[iG], ¬ Plus keys q iF y) {u : ℕ}
    (hu : Plus keys q iF u) (hnu : ¬ Plus keys q iG u) :
    ∃ k ∈ keyVars keys q[iF], ¬ Plus keys q iG k ∧
      Relation.ReflTransGen (Adj q (fun v => ¬ Plus keys q iG v)) u k := by
  unfold Plus at hu
  induction hu with
  | base hx => exact ⟨_, hx, hnu, .refl⟩
  | @step l r x hlr hl hx ih =>
    unfold fdsWithout at hlr
    obtain ⟨a, ha, hfd⟩ := List.mem_map.1 hlr
    simp only [atomFD, Prod.mk.injEq] at hfd
    obtain ⟨rfl, rfl⟩ := hfd
    have haq : a ∈ q := mem_of_mem_eraseIdx ha
    by_cases hall : ∀ y ∈ keyVars keys a, Plus keys q iG y
    · exfalso
      by_cases haG : a = q[iG]
      · subst haG
        obtain ⟨y, hy, hny⟩ := hkey
        exact hny (hl y hy)
      · exact hnu (.step (atomFD_mem_fdsWithout haq iG haG) hall hx)
    · simp only [not_forall] at hall
      obtain ⟨y, hy, hny⟩ := hall
      obtain ⟨k, hk, hnk, hr⟩ := ih y hy hny
      exact ⟨k, hk, hnk, .head ⟨hnu, hny, a, haq, hx, keyVars_sub_args hy⟩ hr⟩

theorem attack_trans {keys : KeySpec} {q : Query} {iF iG iH : Fin q.length}
    (hFG : AttackEdge keys q iF iG) (hGH : AttackEdge keys q iG iH) :
    AttackEdge keys q iF iH ∨ AttackEdge keys q iG iF := by
  obtain ⟨hneFG, y, hy, hyatt⟩ := hFG
  obtain ⟨hneGH, w, hw, hwatt⟩ := hGH
  obtain ⟨x₁, hx₁, hnx₁, hrx⟩ := attacks_iff.1 hyatt
  obtain ⟨z₁, hz₁, hnz₁, hrz⟩ := attacks_iff.1 hwatt
  have hny : ¬ Plus keys q iF y := rtg_end hnx₁ hrx
  -- along the path of `G`, either `F` keeps attacking or the path meets `F⁺`
  have key : ∀ w', Relation.ReflTransGen (Adj q (fun v => ¬ Plus keys q iG v)) z₁ w' →
      Relation.ReflTransGen (Adj q (fun v => ¬ Plus keys q iF v)) x₁ w' ∨
      ∃ u, Plus keys q iF u ∧ ¬ Plus keys q iG u ∧
        Relation.ReflTransGen (Adj q (fun v => ¬ Plus keys q iG v)) z₁ u := by
    intro w' hw'
    induction hw' with
    | refl =>
      by_cases hz : Plus keys q iF z₁
      · exact .inr ⟨z₁, hz, hnz₁, .refl⟩
      · exact .inl (hrx.tail ⟨hny, hz, q[iG], List.getElem_mem _, keyVars_sub_args hy,
          nonKeyVars_sub_args hz₁⟩)
    | @tail b c hzb hbc ih =>
      rcases ih with h | h
      · by_cases hc : Plus keys q iF c
        · exact .inr ⟨c, hc, hbc.2.1, hzb.tail hbc⟩
        · exact .inl (h.tail ⟨rtg_end hnx₁ h, hc, hbc.2.2⟩)
      · exact .inr h
  rcases key w hrz with h | ⟨u, hu, hnu, hru⟩
  · by_cases hFH : iF = iH
    · subst hFH
      exact .inr ⟨hneFG.symm, w, hw, hwatt⟩
    · exact .inl ⟨hFH, w, hw, attacks_iff.2 ⟨x₁, hx₁, hnx₁, h⟩⟩
  · obtain ⟨k, hk, hnk, hr⟩ := plus_reach ⟨y, hy, hny⟩ hu hnu
    exact .inr ⟨hneFG.symm, k, hk, attacks_iff.2 ⟨z₁, hz₁, hnz₁, hru.trans hr⟩⟩

/-! ## Strong cycles of length two -/

/-- Paths of a given length. -/
inductive NPath {α : Type} (R : α → α → Prop) : ℕ → α → α → Prop
  | zero (a : α) : NPath R 0 a a
  | succ {n : ℕ} {a b c : α} : R a b → NPath R n b c → NPath R (n + 1) a c

theorem NPath.of_rtg {α : Type} {R : α → α → Prop} {a b : α} (h : Relation.ReflTransGen R a b) :
    ∃ n, NPath R n a b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .zero _⟩
  | head hab _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .succ hab hn⟩

theorem exists_strong_two_cycle {keys : KeySpec} {q : Query} (h : HasStrongCycle keys q) :
    ∃ iF iG : Fin q.length, StrongAttack keys q iF iG ∧ AttackEdge keys q iG iF := by
  classical
  let P : ℕ → Prop := fun n =>
    ∃ iF iG : Fin q.length, StrongAttack keys q iF iG ∧ NPath (AttackEdge keys q) n iG iF
  have hex : ∃ n, P n := by
    obtain ⟨i, j, hs, hr⟩ := h
    obtain ⟨n, hn⟩ := NPath.of_rtg hr
    exact ⟨n, i, j, hs, hn⟩
  obtain ⟨iF, iG, hs, hp⟩ := Nat.find_spec hex
  have hmin : ∀ m < Nat.find hex, ¬ P m := fun m hm => Nat.find_min hex hm
  generalize hk : Nat.find hex = k at hp hmin
  match k, hp with
  | 0, .zero _ => exact absurd rfl hs.1.1
  | 1, .succ hGF (.zero _) => exact ⟨iF, iG, hs, hGF⟩
  | n + 2, .succ (b := P1) hGP1 (.succ (b := P2) hP1P2 hrest) =>
    rcases attack_trans hs.1 hGP1 with hFP1 | hGF
    · -- `F ⇝ P1` is weak, otherwise a shorter strong cycle exists
      have hweak : ∀ y ∈ keyVars keys q[P1], InClosure (fdsAll keys q) (keyVars keys q[iF]) y := by
        by_contra hc
        exact hmin (n + 1) (by omega) ⟨iF, P1, ⟨hFP1, hc⟩, .succ hP1P2 hrest⟩
      rcases attack_trans hGP1 hP1P2 with hGP2 | hP1G
      · exact absurd ⟨iF, iG, hs, .succ hGP2 hrest⟩ (hmin (n + 1) (by omega))
      · refine ⟨P1, iG, ⟨hP1G, fun hall => hs.2 fun y hy => ?_⟩, hGP1⟩
        exact InClosure.trans hweak (hall y hy)
    · exact ⟨iF, iG, hs, hGF⟩

end Proof
