import Problem

/-!
# Attack-graph combinatorics

Closure lemmas for the functional dependencies of a query, an inductive form of the
attack relation, Wijsen's lemma `F ⇝ G ⇝ H → F ⇝ H ∨ G ⇝ F`, and the consequence
that a strong cycle yields a strong cycle of length two (Koutris–Wijsen).
-/

namespace Proof

open Problem

section Closure

/-- Closure is monotone in the set of dependencies. -/
theorem InClosure.mono {Λ Λ' : List (List ℕ × List ℕ)} {X : List ℕ} {x : ℕ}
    (hΛ : ∀ p ∈ Λ, p ∈ Λ') (h : InClosure Λ X x) : InClosure Λ' X x := by
  induction h with
  | base hx => exact InClosure.base hx
  | step hp _ hx ih => exact InClosure.step (hΛ _ hp) ih hx

/-- Closure is transitive. -/
theorem InClosure.trans {Λ : List (List ℕ × List ℕ)} {X Y : List ℕ} {x : ℕ}
    (hY : ∀ y ∈ Y, InClosure Λ X y) (h : InClosure Λ Y x) : InClosure Λ X x := by
  induction h with
  | base hx => exact hY _ hx
  | step hp _ hx ih => exact InClosure.step hp ih hx

end Closure

variable (keys : KeySpec) (q : Query)

/-- `F⁺`: the closure of the key of the `i`-th atom under the dependencies of the other
atoms. -/
def Plus (i : Fin q.length) (u : ℕ) : Prop :=
  InClosure (fdsWithout keys q i) (keyVars keys q[i]) u

/-- `F*`: the closure of the key of the `i`-th atom under all dependencies. -/
def Star (i : Fin q.length) (u : ℕ) : Prop :=
  InClosure (fdsAll keys q) (keyVars keys q[i]) u

/-- Inductive form of the attack relation. -/
inductive AttR (i : Fin q.length) : ℕ → Prop
  | start {x : ℕ} : x ∈ nonKeyVars keys q[i] → ¬ Plus keys q i x → AttR i x
  | step {y x : ℕ} : AttR i y → (∃ a ∈ q, y ∈ a.args ∧ x ∈ a.args) → ¬ Plus keys q i x →
      AttR i x

/-- Attack edges, with the inductive attack relation. -/
def AEdge (i j : Fin q.length) : Prop :=
  i ≠ j ∧ ∃ x ∈ keyVars keys q[j], AttR keys q i x

/-- `Σ(q) ⊨ key(F) → key(G)`. -/
def KeyImp (i j : Fin q.length) : Prop :=
  ∀ y ∈ keyVars keys q[j], Star keys q i y

variable {keys q}

theorem keyVars_subset (a : Atom) : ∀ x ∈ keyVars keys a, x ∈ a.args :=
  fun _ hx => List.mem_of_mem_take hx

theorem nonKeyVars_subset (a : Atom) : ∀ x ∈ nonKeyVars keys a, x ∈ a.args :=
  fun _ hx => List.mem_of_mem_drop hx

theorem mem_fdsWithout {i j : Fin q.length} (hij : j ≠ i) :
    atomFD keys q[j] ∈ fdsWithout keys q i := by
  unfold fdsWithout
  refine List.mem_map.mpr ⟨q[j], ?_, rfl⟩
  exact List.mem_eraseIdx_iff_getElem.mpr ⟨j, j.isLt, fun h => hij (Fin.ext h), rfl⟩

theorem exists_of_mem_fdsWithout {i : Fin q.length} {p : List ℕ × List ℕ}
    (hp : p ∈ fdsWithout keys q i) : ∃ j : Fin q.length, j ≠ i ∧ p = atomFD keys q[j] := by
  unfold fdsWithout at hp
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
  obtain ⟨j, hj, hji, rfl⟩ := List.mem_eraseIdx_iff_getElem.mp ha
  exact ⟨⟨j, hj⟩, fun h => hji (congrArg Fin.val h), rfl⟩

theorem mem_fdsAll (j : Fin q.length) : atomFD keys q[j] ∈ fdsAll keys q :=
  List.mem_map.mpr ⟨q[j], List.getElem_mem _, rfl⟩

theorem fdsWithout_subset (i : Fin q.length) :
    ∀ p ∈ fdsWithout keys q i, p ∈ fdsAll keys q := by
  intro p hp
  obtain ⟨j, -, rfl⟩ := exists_of_mem_fdsWithout hp
  exact mem_fdsAll j

theorem plus_of_key {i : Fin q.length} {u : ℕ} (h : u ∈ keyVars keys q[i]) : Plus keys q i u :=
  InClosure.base h

theorem star_of_plus {i : Fin q.length} {u : ℕ} (h : Plus keys q i u) : Star keys q i u :=
  InClosure.mono (fdsWithout_subset i) h

theorem plus_of_keys {i j : Fin q.length} (hij : j ≠ i)
    (h : ∀ k ∈ keyVars keys q[j], Plus keys q i k) {u : ℕ} (hu : u ∈ q[j].args) :
    Plus keys q i u :=
  InClosure.step (mem_fdsWithout hij) h hu

theorem star_of_keys {i j : Fin q.length}
    (h : ∀ k ∈ keyVars keys q[j], Star keys q i k) {u : ℕ} (hu : u ∈ q[j].args) :
    Star keys q i u :=
  InClosure.step (mem_fdsAll j) h hu

theorem star_of_args {i : Fin q.length} {u : ℕ} (hu : u ∈ q[i].args) : Star keys q i u :=
  star_of_keys (fun _ hk => InClosure.base hk) hu

theorem AttR.not_plus {i : Fin q.length} {x : ℕ} (h : AttR keys q i x) : ¬ Plus keys q i x := by
  cases h with
  | start _ h => exact h
  | step _ _ h => exact h

/-- From the list form to the inductive form of attacks. -/
theorem attR_of_chain (i : Fin q.length) :
    ∀ (l : List ℕ) (y : ℕ), AttR keys q i y →
      (∀ (k : ℕ) (h : k + 1 < (y :: l).length),
        ∃ a ∈ q, (y :: l)[k] ∈ a.args ∧ (y :: l)[k + 1] ∈ a.args) →
      (∀ v ∈ l, ¬ Plus keys q i v) →
      AttR keys q i ((y :: l).getLast (List.cons_ne_nil y l))
  | [], y, hy, _, _ => hy
  | z :: l, y, hy, hch, hv => by
    have hz : AttR keys q i z := by
      refine AttR.step hy ?_ (hv z List.mem_cons_self)
      simpa using hch 0 (by simp)
    have := attR_of_chain i l z hz (fun k hk => by
      obtain ⟨a, ha, h1, h2⟩ := hch (k + 1) (by simp at hk ⊢; omega)
      exact ⟨a, ha, by simpa using h1, by simpa [List.getElem_cons_succ] using h2⟩)
      (fun v hv' => hv v (List.mem_cons_of_mem _ hv'))
    simpa [List.getLast_cons] using this

theorem attR_of_attacks {i : Fin q.length} {x : ℕ} (h : Attacks keys q i x) :
    AttR keys q i x := by
  obtain ⟨x₁, rest, h1, hlast, hch, hv⟩ := h
  rw [← hlast]
  refine attR_of_chain i rest x₁ (AttR.start h1 (hv x₁ List.mem_cons_self).2) hch
    (fun v hv' => (hv v (List.mem_cons_of_mem _ hv')).2)

theorem aEdge_of_attackEdge {i j : Fin q.length} (h : AttackEdge keys q i j) :
    AEdge keys q i j := by
  obtain ⟨hij, x, hx, ha⟩ := h
  exact ⟨hij, x, hx, attR_of_attacks ha⟩

/-- If `G` attacks a variable of `F⁺`, and `key(G) ⊄ F⁺`, then `G` attacks a key variable
of `F`. -/
theorem attR_key_of_plus {F G : Fin q.length} (hkey : ∃ k ∈ keyVars keys q[G], ¬ Plus keys q F k)
    {u : ℕ} (hu : Plus keys q F u) (hatt : AttR keys q G u) :
    ∃ k ∈ keyVars keys q[F], AttR keys q G k := by
  unfold Plus at hu
  induction hu with
  | base hx => exact ⟨_, hx, hatt⟩
  | @step l r x hp hl hx ih =>
    obtain ⟨j, hjF, hpj⟩ := exists_of_mem_fdsWithout hp
    simp only [atomFD, Prod.mk.injEq] at hpj
    obtain ⟨rfl, rfl⟩ := hpj
    by_cases hjG : j = G
    · subst hjG
      obtain ⟨k, hk, hnk⟩ := hkey
      exact absurd (hl k hk) hnk
    · have hnot := hatt.not_plus
      by_cases hall : ∀ k ∈ keyVars keys q[j], Plus keys q G k
      · exact absurd (plus_of_keys hjG hall hx) hnot
      · push Not at hall
        obtain ⟨k, hk, hnk⟩ := hall
        refine ih k hk (AttR.step hatt ⟨q[j], List.getElem_mem _, hx, keyVars_subset _ k hk⟩ hnk)

/-- Wijsen's lemma: `F ⇝ G ⇝ H` implies `F ⇝ H` or `G ⇝ F`. -/
theorem aEdge_trans {F G H : Fin q.length} (hFG : AEdge keys q F G) (hGH : AEdge keys q G H) :
    AEdge keys q F H ∨ AEdge keys q G F := by
  obtain ⟨hFGne, w, hw, hwatt⟩ := hFG
  obtain ⟨-, h, hh, hhatt⟩ := hGH
  have hkey : ∃ k ∈ keyVars keys q[G], ¬ Plus keys q F k := ⟨w, hw, hwatt.not_plus⟩
  have key : ∀ u, AttR keys q G u →
      AttR keys q F u ∨ ∃ k ∈ keyVars keys q[F], AttR keys q G k := by
    intro u hu
    induction hu with
    | @start x hx hnx =>
      by_cases hp : Plus keys q F x
      · exact Or.inr (attR_key_of_plus hkey hp (AttR.start hx hnx))
      · exact Or.inl (AttR.step hwatt ⟨q[G], List.getElem_mem _, keyVars_subset _ w hw,
          nonKeyVars_subset _ x hx⟩ hp)
    | @step y x hy hco hnx ih =>
      rcases ih with ih | ih
      · by_cases hp : Plus keys q F x
        · exact Or.inr (attR_key_of_plus hkey hp (AttR.step hy hco hnx))
        · exact Or.inl (AttR.step ih hco hp)
      · exact Or.inr ih
  rcases key h hhatt with hF | ⟨k, hk, hkatt⟩
  · left
    refine ⟨?_, h, hh, hF⟩
    rintro rfl
    exact hF.not_plus (plus_of_key hh)
  · exact Or.inr ⟨Ne.symm hFGne, k, hk, hkatt⟩

theorem keyImp_trans {F G H : Fin q.length} (h1 : KeyImp keys q F G) (h2 : KeyImp keys q G H) :
    KeyImp keys q F H :=
  fun y hy => InClosure.trans h1 (h2 y hy)

/-- Paths of a given length in the attack graph. -/
inductive APath : ℕ → Fin q.length → Fin q.length → Prop
  | refl (a : Fin q.length) : APath 0 a a
  | head {n : ℕ} {a b c : Fin q.length} : AEdge keys q a b → APath n b c → APath (n + 1) a c

theorem aPath_of_reflTransGen {a b : Fin q.length}
    (h : Relation.ReflTransGen (AEdge keys q) a b) : ∃ n, APath (keys := keys) n a b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, APath.refl _⟩
  | head hac _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, APath.head hac hn⟩

/-- A strong attack `F ⇝ G` together with a path from `G` to `F` yields a strong cycle of
length two. -/
theorem two_cycle_of_path : ∀ (n : ℕ) (F G : Fin q.length), AEdge keys q F G →
    ¬ KeyImp keys q F G → APath (keys := keys) n G F →
    ∃ F' G' : Fin q.length, AEdge keys q F' G' ∧ AEdge keys q G' F' ∧ ¬ KeyImp keys q F' G'
  | 0, F, G, hFG, _, hp => by
    cases hp
    exact absurd rfl hFG.1
  | n + 1, F, G, hFG, hs, hp => by
    cases hp with
    | @head _ _ H1 _ hGH1 hH1F =>
      rcases aEdge_trans hFG hGH1 with hFH1 | hGF
      · by_cases hs1 : KeyImp keys q F H1
        · cases hH1F with
          | refl => exact ⟨F, G, hFG, hGH1, hs⟩
          | @head m _ H2 _ hH1H2 hH2F =>
            rcases aEdge_trans hGH1 hH1H2 with hGH2 | hH1G
            · exact two_cycle_of_path (m + 1) F G hFG hs (APath.head hGH2 hH2F)
            · refine ⟨H1, G, hH1G, hGH1, fun h => hs (keyImp_trans hs1 h)⟩
        · exact two_cycle_of_path n F H1 hFH1 hs1 hH1F
      · exact ⟨F, G, hFG, hGF, hs⟩

/-- A strong cycle yields a strong cycle of length two. -/
theorem exists_strong_two_cycle (h : HasStrongCycle keys q) :
    ∃ F G : Fin q.length, AEdge keys q F G ∧ AEdge keys q G F ∧ ¬ KeyImp keys q F G := by
  obtain ⟨i, j, ⟨hij, hs⟩, hpath⟩ := h
  have conv : ∀ {a b : Fin q.length}, Relation.ReflTransGen (AttackEdge keys q) a b →
      Relation.ReflTransGen (AEdge keys q) a b := by
    intro a b h
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail (aEdge_of_attackEdge h)
  have hpath' := conv hpath
  obtain ⟨n, hn⟩ := aPath_of_reflTransGen hpath'
  exact two_cycle_of_path n i j (aEdge_of_attackEdge hij) hs hn

end Proof
