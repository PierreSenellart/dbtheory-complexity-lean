# PROGRESS — proof of `MainStatement` (Theorem 5, CQfDP.3 undecidable)

## *** COMPLETE (session 1): `scripts/check.sh` prints CHECK PASSED; `main` uses only
## propext, Classical.choice, Quot.sound; no `sorry` anywhere. ***
Final chain: Proof.lean `main := main_proof` (Proof/Final.lean) ← `cqRed_iff` (both directions:
Proof/L2/A.lean + Proof/L2/B.lean through Green/L12 and Spider/L01) and `computable_cqRed`
(Proof/Comp.lean, `Comp.primrec_instOf_TList`).

## Overall strategy (decided in session 1)

Reduce the **halting problem** (`Nat.Partrec.Code`, `c.eval 0` defined) to `Problem.IsYes`,
through the rainworms `rainwormRed c` of `Proof/Rainworm/Main.lean` (specific family
`RW.Sim.delta M₀' (input (encode c))`, which is always a partial function and creeps forever iff
the code does not halt).  Using the specific family (rather than an arbitrary `∆`) gives for free
that an infinite run has arbitrarily long slime trails (configurations `cfg cs` with
`cs.length` unbounded, cf. `RW.Sim.creeps_iff_not_halts` proof, `key`).

    c ↦ ∆ := rainwormRed c ↦ T := T_M(∆) ++ gridRules  (level 2, green graph rules)
      ↦ R := precompile T                                (level 1, swarm rules)
      ↦ inst s R : Problem.Instance                      (level 0, CQs, Q0 = full spider, boolean)

Main equivalence: `IsYes (inst …) ↔ ¬ halts c`.

### Level 0 ↔ level 1 (theorem L01) — file Proof/Spider.lean (planned)
* ideal spider `Sp = (col : Color, up : Option ℕ, lo : Option ℕ)` (body colour, index of the
  upper / lower calf of opposite colour). Spider query `Q1 = (I J : Option ℕ)` = f^I_J.
  `appl f S := S.up ⊆ f.I ∧ S.lo ⊆ f.J` (Option-subset: none or equal);
  `app f S := (flip col, if S.up = none then f.I else none, if S.lo = none then f.J else none)`.
* level-1 rule `Rule = (amp : Bool, f1 f2 : Q1)`; amp = & (shared antenna, free tails),
  ¬amp = / (shared tail, free antennas). Semantics `Rule.Sat E` (both colours):
  & : E S1 x y → E S2 x' y → same colour → appl → ∃ y', E (app f1 S1) x y' ∧ E (app f2 S2) x' y'.
  / : E S1 x y → E S2 x y' → … → ∃ x', E (app f1 S1) x' y ∧ E (app f2 S2) x' y'.
* Signature for s legs: rel 0 = H (ternary, head,tail,antenna); TL i = 1+4i, TU i = 2+4i,
  CL i = 3+4i, CU i = 4+4i (binary); constants cL i = 2i, cU i = 2i+1; numConsts = 2s.
  Variable names: copy c∈{0,1}: head c, tail 2+c, antenna 4+c, kl i = 6+4i+c, ku i = 8+4i+c
  (n = 2*role + c). & : copy 1 antenna named 4; / : copy 1 tail named 2.
  query of a rule: body = spBody copy0 (omit CL J1, CU I1) ++ spBody copy1 (omit CL J2, CU I2);
  free = [tails or antennas] ++ knees at J1, I1, J2, I2. Q0 = full spider body, free = [].
* **L01**: for R with indices < s:
  `IsYes (inst s R) ↔ ∀ finite swarm E, (∀ ρ ∈ R, Sat) → (∃ ✩-edge) → ∃ ★-edge`.
  (⇐, "decompile"): E S x y := D has a homomorphic image of ideal spider S with tail x,
  antenna y.  (⇒, "compile"): Dom = V ⊕ edges(heads) ⊕ knees (Fin s × upper/lower × Color)
  ⊕ constants; head of edge (S,t,a) has H(head,t,a), TL i (head, knee(lo,i,calfcolour)) … in
  colour S.col; knee(lo,i,κ) has CL i (knee, cL i) in colour κ.  Key lemma: a homomorphic image
  of a spider-query copy in compile(E) is exactly an edge with an applicable spider.

### Level 1 ↔ level 2 (theorem L12) — file Proof/Green.lean (planned)
* green graph: `G : Option ℕ → V → V → Prop` (label none = ∅ = full spider ✩, some l = ✩^l).
  green rule `GRule = (amp, l1 l2 l3 l4 : Option ℕ)`, an equivalence:
  & : ∀ x x', (∃ y, G l1 x y ∧ G l2 x' y) ↔ (∃ y, G l3 x y ∧ G l4 x' y);
  / : ∀ y y', (∃ x, G l1 x y ∧ G l2 x y') ↔ (∃ x, G l3 x y ∧ G l4 x y').
  1-2 pattern: G (some 1) x y ∧ G (some 2) x' y.
* `precompile T` = [r1 = (&, f^1_1, f^2_2), r2 = (&, f^3_1, f^4_2), r3 = (&, f^3_∅, f^4_3)]
  ++ for rule i of T: (amp, f^{l1}_{K+2i}, f^{l2}_{K+2i+1}), (amp, f^{l3}_{K+2i}, f^{l4}_{K+2i+1}),
  K = 4.
* (A1) finite swarm ⊨ precompile T with ✩ ⇒ its green part (✩^l edges, ✩ edges) ⊨ T
  (composition of two precompiled rules), and 1-2 pattern ⇒ ★ by r1,r2,r3.  No minimality needed.
* (B1) G ⊨ T, no 1-2 pattern, no edge labelled 3 or 4, every rule of T has l1 ≠ l3, l2 ≠ l4
  ⇒ swarm = G (green) + for each precompiled rule and each green match a fresh vertex with the
  two red witnesses ⊨ precompile T, has ✩, has no ★.  Facts: f(f(S)) = S (involution); the red
  edges with lower index K+2i(+1) are created only by rule i with a fresh shared vertex; the
  partner precompiled rule applies to the red pair iff the green pair was a genuine l1/l2 match.

### Level 2, grid (Section VII of paper, own reconstruction) — file Proof/Grid.lean (planned)
Grid labels ⟨dir ∈ {n,e,s,w}, tag α?, dg (touches diagonal)?, bd (touches border)?⟩.
Grid with SE corner (0,0) (an antenna), vertex (i,j) antenna iff i+j even, south border row 0
(length m'), east border column 0 (length m); border edges carry the αβ-path labels
(α at the far end, then β1, β0 alternately, β0 at the SE corner).
horizontal edge h(i,j) = (i,j)–(i+1,j), j ≥ 1: dir e if i+j even else w; tag i = m'-1;
dg (i = j ∨ i+1 = j); bd (i = 0).  vertical v(i,j) = (i,j)–(i,j+1), i ≥ 1: dir s if i+j even
else n; tag j = m-1; dg (i = j ∨ i = j+1); bd (j = 0).
Square (i,j): S = (i,j)–(i+1,j), E = (i,j)–(i,j+1), W = (i+1,j)–(i+1,j+1), N = (i,j+1)–(i+1,j+1);
kind & if i+j even, else /; rule = (kind, lab S, lab E, lab W, lab N).  (W,N) labels are a
function F of (S,E) labels: interior W = (·, E.tag, S.dg, E.bd), N = (·, S.tag, E.dg, S.bd);
border S (row 0): S.tag := (S = α), S.dg := false, S.bd := true… (see Grid.lean).
gridRules = 32 interior + 4 south strip + 4 east strip + trigger (β0 &·· β0 ⇔ ⟨n,β,d,b⟩ &·· ⟨w,β,d,b⟩).
Labels 1 = ⟨n,α,d̄,b̄⟩, 2 = ⟨w,α,d̄,b̄⟩.
* (A2-grid) forward: two αβ-paths α(β1β0)^k, α(β1β0)^k' (k ≠ k') from the same vertex to the
  same vertex in a green graph ⊨ gridRules ⇒ grid built square by square ⇒ NW square gives 1-2.
* (B2-grid) for a simple αβ-path P = p_0..p_L, Grid(P) = P + one folded grid M_t (m = m' = 2t+1,
  borders identified (i,0) = (0,i) = p_{m-i}) per β0 edge: ⊨ gridRules, no 1-2 pattern.
  Principle: dir + (v is tail/antenna) gives the geometric position of a neighbour; interior
  vertices belong to one grid; at border vertices only strip/trigger rules can match, using the
  bd bit.

### Level 2, rainworm — file Proof/RWGreen.lean (planned)
Parity of symbols: even = α β0 γ0 η0 ω0 a0 qL0 qR0 qG0; odd = β1 γ1 η1 η11 a1 qL1 qR1 qG1.
T_M = (∅ &·· ∅ ⇔ α &·· η11) :: one rule per instruction of ∆:
d1: η11 /·· ∅ ⇔ γ1 /·· η0;  d2 b: η0 &·· ∅ ⇔ a0 b &·· η1;  d3 q: η1 /·· ∅ ⇔ qL1 q /·· ω0;
2-symbol instr: lhs ⋄ rhs, ⋄ = & if lhs[0] even, / if odd.
A word w read as a PG-path π(0)=a … π(|w|) with π(|w|) = b if last symbol even, a if odd; an even
symbol at p is the edge H(π p, π(p+1)), an odd one H(π(p+1), π p).
* (A2-RW) reachable w ⇒ path for w in any G ⊨ T_M containing ∅(a,b) (induction on Reach; uses
  the invariant "η's (and ω0) occur only at the last position").  Long trails + finiteness ⇒ two
  αβ-paths of different lengths to one vertex ⇒ (A2-grid).
* (B2-RW) ∆ partial function, u reachable and stuck.  C = {w | w ⇝* u} is FINITE (length ≤ |u|
  since |rhs| ≥ |lhs|; letters among letters of u and of ∆).  Tree: succ w (determinism, `RW.step_det`).
  Vertices a, b, U p (p interior of u), N w (fresh, created by w's step at positions (k,k+1),
  2-symbol lhs).  π_w(p) by recursion along the chain to u: = N w if w's step is 2-symbol at
  (p-1,p), else π_{succ w}(p) (1-symbol steps occur only at the end).
  Invariants on C (backward and forward): w[0]=α, α only at 0, η11 η0 η1 ω0 only last.
  **Side lemma**: words through an interior vertex x (position p) all have their head on the same
  side as its creator c; if left, they agree with c on positions ≥ p (letters and vertices), if
  right on positions ≤ p.  ⇒ any in-edge and out-edge at x lie on ONE word at (p-1,p).
  ⇒ M ⊨ T_M (case analysis above; a and b handled by the invariants).
  α/β edges of M are those of u; u = α (β1β0…) r with r free of α/β (forward invariants:
  parity alternation, γ/qG only at position 1+|trail|).  M̄ = M ∪ Grid(trail of u).

### Final assembly — Proof/Main… (planned)
computability of c ↦ inst (Primrec on lists; instrList from Rainworm.Spec), wellformedness,
`ComputablePred.halting_problem`.

## Status
* DONE (no sorry): Proof/Spider/{Basic,Sem,Compile,Decompile,L01}.lean.
  Main result: `Spider.isYes_inst_iff (s) (R) (hR : ∀ ρ ∈ R, ρ.Bnd s) :
  IsYes (inst s R) ↔ FinLeads R` where `FinLeads R := ∀ V [Finite V] (E : Sp → V → V → Prop),
  (∀ ρ ∈ R, Rule.Sat E ρ) → (∃ x y, E (full .green) x y) → ∃ x y, E (full .red) x y`.
* DONE (no sorry): Proof/Green/{Basic,Pre,L12}.lean (level 1 ↔ 2). Interface:
  - `Green.instOf T : Problem.Instance` (= `inst (sOf T) (precompile T)`)
  - `Green.isYes_instOf : FinLeads2 T → IsYes (instOf T)`
  - `Green.not_isYes_instOf (hT : GoodT T) (G : GG V) [Finite V] (hsat : ∀ r ∈ T, r.Sat G)
     (hg : ∃ x y, G none x y) (h12 : ¬ Pattern12 G) (h3 : ∀ x y, ¬ G (some 3) x y) : ¬ IsYes (instOf T)`
  - `GoodT T := ∀ r ∈ T, r.l1 ≠ r.l3 ∧ r.l2 ≠ r.l4 ∧ r.l2 ≠ some 3 ∧ r.l4 ≠ some 3`
  - `GRule.Sat G r := ∀ u u', (∃ w, G l1 (ed amp w u) ∧ G l2 (ed amp w u')) ↔ (same with l3 l4)`,
    `ed amp w u = if amp then (u, w) else (w, u)` (w shared vertex: antenna for &, tail for /).
* DONE (no sorry): Proof/L2/Defs.lean (labels `rlab : RSym → ℕ` (≥ 64), `glab : GLab → ℕ`
  (g1 ↦ 1, g2 ↦ 2, else 8+code < 40), `par`, `EdgePG`, `ruleOf`, `initRule`, `blab`, `hlab`,
  `vlab`, `labS/E/W/N`, `sqRule m m' i j`, `gridRules` (41 rules: trigger, irule, srule, erule)).
* DONE: Proof/L2/GridA.lean: `sqRule_mem` (every square rule ∈ gridRules, m m' odd ≥ 3),
  `pattern12_of_paths` (A2-grid: `ABPath G q m`, `ABPath G q' m'`, m ≠ m' odd ≥ 3, q 0 = q' 0,
  q m = q' m' ⇒ Pattern12 G). Grid vertices `gv` built by well-founded recursion + choice.
* DONE: Proof/L2/PathA.lean: `Path G u w v` (inductive PG path), `path_of_reach` (A2-RW:
  `(∀ i ∈ Δ, (ruleOf i).Sat G) → initRule.Sat G → G none a b → Reach Δ initial w →
  Path G a w (endv a b w)`), invariant `EndOK` (η11 η0 η1 ω0 only last), `endOK_reach`.
* DONE: Proof/L2/A.lean: `finLeads2_of (hM : ∀ i ∈ Δ, ruleOf i ∈ T) (hI : initRule ∈ T)
  (hgrid : ∀ r ∈ gridRules, r ∈ T) (hlong) : FinLeads2 T`; `long_trails M l (¬ TM0.Halts M l)`
  gives `hlong` for `RW.Sim.delta M l`.
  ⇒ direction (A) complete: ¬halts ⇒ IsYes (instOf T) for T ⊇ initRule, ruleOf ∆, gridRules.
* IN PROGRESS: Proof/L2/TreeB.lean (B2-RW). Done so far (compiles, no sorry): `one_back`,
  `AlphaOK`, `alphaOK_back/step`, `endOK_back`, `WInv` (One ∧ AlphaOK ∧ EndOK), `wInv_back`,
  `wInv_reach`, `decomp_unique`; section Tree: `C`, `succ`, `sdat`, `dist`, structure
  `Halt Δ u` (pf, reach, stuck), `C_wInv`, `C_step`, `C_succ_step`, `C_succ`, `sdat_spec`,
  `sdat_eq` (any decomposition is the sdat one), `dist_succ`, `dist_zero`; `Vtx`, `F`,
  `pv Δ u w p` (vertex at position p), `two_len`, `one_len`, `endv_two`, `pv_zero`, `pv_len`,
  `pv_inner`, `pv_lo`, `pv_mid`, `pv_hi`, `pv_one`.
  Also done: `cre`, `F_cases`, `pv_cases`, `pv_inner_ne`, `pv_end`, `pv_pos` (inner vertex
  determines its position), `hd`, `hd_split`, `rhs_split`, `hd_step`, `step_side`, `Side`,
  `side_cre`, **`two_path`** (in-edge and out-edge at an inner vertex lie on one word).
  Also done: `InE`, `GM` (green graph on `Vtx`), `GM_edge`, `GM_edge'`, `split_at`,
  `word_edges`, `match_word`, `keep_ends`, **`sat_two`** (rule of every two-letter instruction
  holds in GM).
  Also done: `InE_end`, `InE_alpha`, `fwd_one`, `bwd_one`, `one_fwd`, `one_bwd`, **`sat_one`**,
  **`sat_init`**. So (with `Halt Δ u`): `sat_two hi h2`, `sat_one hi h1`, `sat_init` give
  `∀ i ∈ Δ, (ruleOf i).Sat (GM Δ u)` and `initRule.Sat (GM Δ u)` — TreeB.lean has NO sorry.
  NEXT (new file Proof/L2/FinB.lean): restriction of GM to a finite subtype of used vertices
  (C finite: |w| ≤ |u|, letters from u and lhs's of ∆; vertices pv w p with p ≤ |w|; general
  lemma: restricting a green graph to a set containing all edge endpoints preserves GRule.Sat);
  α/β edges of GM are exactly u's trail edges (backward steps keep them; u = α :: trail ++ r).
* IN PROGRESS: Proof/L2/GridB.lean (B2-grid). Done (no sorry): `gridRules_rhs_fun`,
  `gridRules_lhs_fun` (by `decide`, ~2s), `mem_gridRules`, `gvx`, `tOK`, `GE`, `G1`, `Base`
  (hypotheses on the base graph G0: path injective, α/β edges = path edges, no glab edges),
  `blab_cases`, `G1_path`, `G1_rlab`, `G1_glab`.
  NOTE: gridRules was corrected in session 1: srule/erule only for (k=true, X=false) or
  (k=false, a=false) (the other combinations are never realised and broke functionality).
  Also done: `rhs_shape`, dir lemmas, `par_blab_m`, `sq_edges` (the 4 edges of a square exist
  in G1), **`rhs_square`** (RHS match ⇒ square, r = sqRule).
  Also done: `lhs_square`, **`G1_sat`** (`r ∈ gridRules → r.Sat (G1 p L G0)` given
  `hB : Base G0`), **`G1_no12`**. GridB.lean has NO sorry.
* IN PROGRESS: Proof/L2/FinB.lean: done `isG`, `isAB`, `TrailOK`, `trail_isAB`,
  `lhs_head_noAB`, `trailOK_initial`, `locate`, `rhs_no_eta11`, `plain_part`,
  **`trailOK_step`**, `trailOK_reach`, `lhs_noAB`, `get_left/right`, **`ab_edge`**,
  `prefix_blab`, **`base_GM`** (`Base (p := pv Δ u u) (L := n+1) (GM Δ u)` from
  `u = alpha :: trail n ++ r`, r AB-free) — no sorry.
  Also done in FinB: `NonGrid`, `G1_nonGrid`, `G1_transfer`, `restr`, `restr_sat`, `C_bound`,
  `C_finite`.
* DONE: Proof/L2/B.lean: `TList Δl := initRule :: (Δl.map ruleOf ++ gridRules)`,
  `goodT_TList`, **`not_isYes_of_halt (H : Halt Δ u) (hΔ : ∀ i, i ∈ Δl ↔ i ∈ Δ) :
  ¬ Problem.IsYes (instOf (TList Δl))`**.  ⇒ BOTH DIRECTIONS DONE.
* DONE: Proof/Final.lean: `cqRed c := instOf (TList (instrList (rainwormRed c)))`, `cqRed_iff`
  (IsYes (cqRed c) ↔ ¬ (c.eval 0).Dom), `computable_cqRed` (from `Comp.primrec_instOf_TList`),
  `main_proof : MainStatement`.  Proof.lean: `theorem main : MainStatement := main_proof`.
* DONE: Proof/Comp.lean `Comp.primrec_instOf_TList` (Primcodable instances for GRule, Q1, Rule
  via equivs; Primrec of spBody/query/sig/inst/precompile/sOf/ruleOf/TList).
* (old notes for the last step:)
  - for the family Δ_c := rainwormRed c (= RW.Sim.delta M₀' (input (encode c))), with
    Δl_c := RainwormSpec.instrList Δ_c (Primrec from the code, `instrList_spec`):
    (A) ¬ halts ⇒ IsYes (instOf (TList Δl_c)) via `isYes_instOf` + `finLeads2_of`
        (hM: ruleOf i ∈ TList for i ∈ Δ; hI; hgrid) + `long_trails` (from `TM0.Halts`);
    (B) halts ⇒ ¬ IsYes via `not_isYes_of_halt` with u from `RW.creeps_iff` (¬ creeps ⇒
        reachable stuck u) and `RW.Sim.pf`.  (see `rainwormRed_iff`, `creeps_iff_not_halts`.)
  - computability of c ↦ instOf (TList (instrList (rainwormRed c))) for Spec.primcodable:
    Primrec of ruleOf, rlab (Nat.pair), gridRules (constant), precompile (preList recursion),
    sOf, inst/query/spBody (List.range, flatMap) and the Spec equivs; then
    `ComputablePred.computable_of_manyOneReducible` + `ComputablePred.halting_problem` as in
    Proof/Rainworm/Main.lean.
  Original plan for FinB (for reference):
  (1) `Base` for G0 := GM Δ u with p := pv Δ u u, L := 1 + (length of the β-run after α in u):
      needs forward invariants for reachable u (parity alternation `par (w[q]) = q odd`, and
      u = α :: bs ++ r with bs all β, r free of α/β, γ/qG only right after bs), the fact that
      α/β edges of GM come only from u (backward steps never touch α/β: lhs has none; positions
      and pv of w1/w2 kept — use `pv_lo`/`pv_hi`), injectivity of pv u on [0, L] (pv_cases:
      U q are distinct, a = pv u 0, L < |u|), and "GM has no glab edges" (labels are rlab).
  (2) the T_M rules hold in G1 (their labels are rlab/none, G1 restricted to them is GM);
  (3) restriction to a finite subtype (C finite) — or prove `Finite` of the vertex subtype;
  (4) assemble (B): halts ⇒ ¬ IsYes (instOf T) via `Green.not_isYes_instOf`;
  then computability of c ↦ instOf (T c) and `main`.

## Files
* Proof/Spider/Basic.lean — Sp, Q1, appl, app, calfL/U, Rule, Rule.Sat, sig, spBody, query, inst.
* Proof/Spider/Sem.lean — SpAt (real spider), body_iff, query_iff, query0_iff.
* Proof/Spider/Compile.lean — compile (finite swarm → structure), not_isYes_of_swarm.
* Proof/Spider/Decompile.lean — dEdge (structure → swarm), dEdge_sat, dEdge_full.
* Proof/Spider/L01.lean — wellformedness, isYes_inst_iff.
* Proof/Green/Basic.lean — GG, GRule, Sat, Pattern12, FinLeads2, precompile, (A1) finLeads_precompile.
* Proof/Green/Pre.lean — (B1): swarm E' (green graph + one chase stage), Hyp, hyp_precompile.
* Proof/Green/L12.lean — sOf, instOf, isYes_instOf, not_isYes_instOf.

## Lemmas still `sorry`
(none)

## Lessons / gotchas
* `lake build` of the existing project takes ~25s.

## Detailed design of (B2-RW) (Proof/L2/TreeB.lean, to write)
Fix ∆ partial function, u reachable & stuck. `C w := ReflTransGen (Step ∆) w u`.
1. Facts on C: (i) finite (|w| ≤ |u| since |rhs| ≥ |lhs|; letters ⊆ letters(u) ∪ letters of lhs's
   of ∆; use `List.finite_length_le` on a subtype alphabet); (ii) `One w` (backward: Step w v →
   One v → One w, via `RW.split_unique` + `Instr.rhs_one`); (iii) w ≠ u → ∃! v, Step w v
   (`RW.step_det`), v ∈ C; (iv) invariants: w[0] = α, α only at 0, `EndOK w` (prove backward
   preservation like `endOK_step`); (v) uniqueness of the decomposition w = w1 ++ i.lhs ++ w2
   for One w and i ∈ ∆ (pre/st/post + `IsPartialFunction`).
2. `succ w` (choice), `sd w = (i, w1, w2)` (choice), `k w = |w1|`, `dist w` (Nat.find of
   `RW.Path ∆ n w u`; unique since u stuck, `RW.det_path`).
3. Vertices `Vtx := a | b | U p | N w`; `F 0 w p = U p`,
   `F (n+1) w p = if two i ∧ p = k w + 1 then N w else F n (succ w) p`;
   `π w p = if p = 0 then a else if p = |w| then endv a b w else F (dist w) w p`.
   Compatibility: p ≤ k ⇒ π w p = π (succ w) p; two-letter: π w (k+1) = N w, p ≥ k+2 ⇒ equal;
   one-letter (only at the end, by EndOK): π w (k+1) = endv.
4. Edges: `GM (some l) s t := ∃ x, l = rlab x ∧ ∃ w ∈ C, ∃ p < |w|, w[p] = x ∧
   (s,t) = ed (!par x) (π w (p+1)) (π w p)`; `GM none s t := s = a ∧ t = b`.
5. Position lemma: interior positions give U/N vertices; π w p = N c ⇒ p = k c + 1;
   π w p = U q ⇒ p = q.
6. Side lemma (induction on dist): for x = π w p interior with creator c (N c ↦ c, U q ↦ u):
   head(w) < p ↔ head(c) < p; if head(c) < p then drop p w = drop p c and π w q = π c q (q ≥ p),
   else take p w = take p c and π w q = π c q (q ≤ p).  (A step of a word through x never
   rewrites the pair (p-1,p) — else x would be N of that word — and heads stay in the
   rewritten pair.)  ⇒ 2-path lemma: an in-edge at x (from w) and an out-edge at x (from w')
   lie on one word (w or w') at positions (p-1, p).
7. Rule checks (all 4 kinds, both directions): see analysis in session-1 notes: two-letter rules
   via 2-path lemma + succ / predecessor; d1,d2,d3 use EndOK (η's last ⇒ ends a/b) and ∅ = (a,b);
   initRule uses α only at 0, η11 only last, word αη11 ∈ C.
8. α/β edges of M are u's (α, β never in lhs; backward steps keep positions/vertices of w1,w2),
   u = α :: trail ++ r (forward invariants: parity alternation, γ/qG only at 1+|trail|).

## Detailed design of (B2-grid) (Proof/L2/GridB.lean, to write)
Abstract setting: base green graph `G0` on `X`, path `p : ℕ → X` injective on [0, L], p 0 = a;
hypothesis: G0-edges with labels rlab α/β0/β1 are exactly the path edges
`G0 (some (rlab (blab k))) (ed (!par (blab k)) (p (k+1)) (p k))`, k < L; G0 has no edge with a
label in range glab.  Combined graph `G1` on `X ⊕ (ℕ × ℕ × ℕ)`: inl-copy of G0 plus grid
edges: for t ≥ 1, m = 2t+1 ≤ L, `gvx t i j := if i = 0 then inl (p (m-j)) else if j = 0 then
inl (p (m-i)) else inr (t,i,j)`; horizontal occurrence (t,i,j), i < m, 1 ≤ j ≤ m: label
glab (hlab m i j), ends `ed (decide ((i+j)%2=0)) (gvx t i j) (gvx t (i+1) j)`; vertical
(t,i,j), 1 ≤ i ≤ m, j < m: label glab (vlab m i j), ends `ed (…) (gvx t i j) (gvx t i (j+1))`.
Square (t,i,j), i,j < m: S = path (m-1-i) if j = 0 else hor t i j; E = path (m-1-j) if i = 0
else ver t i j; W = ver t (i+1) j; N = hor t i (j+1); kind = decide ((i+j)%2=0);
SE = gvx t i j, SW = gvx t (i+1) j, NE = gvx t i (j+1), NW = gvx t (i+1) (j+1);
S = ed k SE SW, E = ed k SE NE, W = ed k NW SW, N = ed k NW NE (labels labS/E/W/N, sqRule).
Lemmas: (F) rules of gridRules are determined by (amp,l1,l2) and by (amp,l3,l4) (try `decide`;
native_decide is NOT allowed); every rule has l3 = glab g with g.dir = dW amp, l4 = glab g' with
g'.dir = dN amp.  (RHS) uniform: an l3-edge and an l4-edge sharing w per amp are W,N of a
square (w interior ⇒ same grid).  (LHS) by the 4 rule forms (interior: w interior; south strip:
path edge + vertical bd edge; east strip: horizontal bd edge + path edge; trigger: two β0 path
edges = same edge, k0 = 2t).  No 1-2 pattern: the two edges would meet at (m, m), where dg = true.
T_M rules hold in G1 since their labels are not glab and G1 restricted to non-glab labels is G0.

## Detailed design of FinB (remaining part of (B), Proof/L2/FinB.lean, to write)
* Forward invariant for reachable words (prove `TrailOK initial`, `Step w v → TrailOK w →
  TrailOK v`): `TrailOK w := (eta11 ∈ w → w = initial) ∧ ∃ n r, w = alpha :: RW.trail n ++ r ∧
  (∀ y ∈ r, y ≠ alpha ∧ y ≠ beta0 ∧ y ≠ beta1) ∧ (∀ y ∈ r.tail, isG y = false) ∧
  (∀ g, r.head? = some g → isG g = true → par g = !n.bodd)` with isG = γ0 γ1 qG0 qG1.
  Locate the step: `List.append_eq_append_iff` on w1 ++ (lhs ++ w2) = (α :: trail n) ++ r;
  lhs[0] is never α/β so w1 = α :: trail n ++ c', r = c' ++ lhs ++ w2. ♦5/♦5'/♦6/♦6' need
  c' = [] (γ/qG only at the head); ♦5: n.bodd = false and trail (n+1) = trail n ++ [β1].
* α/β lemma (induction on dist): w ∈ C, w[q] ∈ {α,β0,β1} ⇒ q ≤ n ∧ w[q] = u[q] ∧
  pv w q = pv u q ∧ pv w (q+1) = pv u (q+1)  (lhs never contains α/β; pv_lo / pv_hi).
* Base (GridB) for G0 = GM Δ u, p = pv Δ u u, L = n+1 (< |u| since r ≠ [] by One u):
  inj from pv_pos/pv_inner_ne; path from α/β lemma + `(α :: trail n)[k] = blab k`
  (see `cfg_prefix`/`trail_get` in A.lean); noGrid from glab_ne_rlab.
* T_M rules in G1: G1 restricted to labels none/rlab is the inl-copy of GM.
* Finiteness: restrict a green graph to the set of edge endpoints (rules, ∅-edge, no 1-2, no 3
  preserved).  Endpoints: pv w q (w ∈ C, q ≤ |w|; C finite: |w| ≤ |u| and letters in
  u ∪ lhs's of ∆; use `List.finite_length_le` over a finset subtype) and gvx t i j
  (t ≤ L, i j ≤ 2t+1).
* T := initRule :: instrList(∆).map ruleOf ++ gridRules; GoodT T (cases / decide).
