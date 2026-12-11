import Proof.Defs
import CslibFrontier.Tactic.PolyTime

namespace Proof
open Problem Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev encVE := encPair (encList encNat) (encPair encNat encNat)

theorem isEnd_polyTime : ComputableInPolyTime (fun q : (List ℕ × (ℕ × ℕ)) × ℕ => isEnd q.1.2 q.2)
    (encPair encVE encNat) encBool := by
  unfold isEnd
  fun_prop

theorem markCell_polyTime : ComputableInPolyTime
    (fun q : (List ℕ × (ℕ × ℕ)) × ℕ => true :: false :: true :: isEnd q.1.2 q.2 :: [false])
    (encPair encVE encNat) encBits :=
  bitsCons (const _) (bitsCons (const _) (bitsCons (const _) (bitsCons isEnd_polyTime (const _))))

theorem lenRep_polyTime : ComputableInPolyTime
    (fun p : List ℕ × (ℕ × ℕ) => [true, false, false] ++ List.replicate p.1.length false)
    encVE encBits :=
  bitsAppend (const _) ((bitsReplicate false).comp (by fun_prop))

theorem markBits_polyTime : ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) => markBits p.1 p.2)
    encVE encBits := by
  unfold markBits
  exact bitsAppend (flatMapToBitsWithInput (fst _ _) markCell_polyTime) lenRep_polyTime


theorem srcBits_polyTime : ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) => srcBits p.1 p.2)
    encVE encBits := by
  unfold srcBits
  refine bitsCons (const _) (bitsCons (const _) (bitsAppend (bitsAppend
    (flatMapToBitsWithInput (fst _ _) ?_) lenRep_polyTime) (const _)))
  exact bitsCons (const _) (bitsCons (const _)
    (ite' isEnd_polyTime (markBits_polyTime.comp (fst _ _)) (const _)))

theorem mainBits_polyTime : ComputableInPolyTime mainBits encVertexCoverInstance encBits := by
  have hV : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.vertices)
      encVertexCoverInstance (encList encNat) := by fun_prop
  have hE : ComputableInPolyTime (fun x : VertexCoverInstance => goodEdges x.graph)
      encVertexCoverInstance (encList (encPair encNat encNat)) := by
    unfold goodEdges goodEdge
    fun_prop
  have hVE : ComputableInPolyTime
      (fun q : VertexCoverInstance × (ℕ × ℕ) => (q.1.graph.vertices, q.2))
      (encPair encVertexCoverInstance (encPair encNat encNat)) encVE :=
    (hV.comp (fst _ _)).prod (snd _ _)
  unfold mainBits
  refine bitsAppend (flatMapToBitsWithInput hE ?_) (bitsCons (const _) ?_)
  · exact bitsAppend (srcBits_polyTime.comp hVE) (markBits_polyTime.comp hVE)
  · exact encoding_comp (by fun_prop)


theorem of_enc_eq {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : α → β}
    {g : α → List Bool} (hg : ComputableInPolyTime g encA encBits) (h : ∀ a, encB (f a) = g a) :
    ComputableInPolyTime f encA encB := by
  obtain ⟨t, s, ht, hs, k, S, hfin, tm, htm⟩ := hg
  exact ⟨t, s, ht, hs, k, S, hfin, tm, fun a => by rw [h a]; exact htm a⟩

theorem cond_polyTime : ∃ c : VertexCoverInstance → Bool,
    ComputableInPolyTime c encVertexCoverInstance encBool ∧
    ∀ x, c x = decide (x.k ≤ x.graph.vertices.toFinset.card) := by
  have hn : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.vertices.toFinset.card)
      encVertexCoverInstance encUnary := by
    simp_rw [← Graph.length_distinctVertices]
    fun_prop
  have hmin : ComputableInPolyTime
      (fun x : VertexCoverInstance => Cslib.BitString.boundedBinaryValue
        x.graph.vertices.toFinset.card (encNat x.k).reverse) encVertexCoverInstance encUnary :=
    bitsBoundedBinaryValueWithInput hn
      (bitsReverse.comp (encoding_comp (by fun_prop)))
  have hk : ComputableInPolyTime (fun x : VertexCoverInstance => x.k)
      encVertexCoverInstance encNat := by fun_prop
  refine ⟨_, (unary_to_binary.comp hmin).decide_eq' hk, fun x => ?_⟩
  simp only [encNat_apply, Cslib.BitString.boundedBinaryValue_eq,
    Cslib.BitString.binaryValue_reverse_bits, decide_eq_decide, Function.comp_apply]
  exact min_eq_right_iff


/-! ## The bit-level description is the encoding -/

theorem encTree_node (a : Bool) (cs : List STree) :
    Spec.encTree (.node a cs) = true :: a :: (Spec.encForest cs ++ [false]) := by
  simp [Spec.encTree]

theorem encForest_nil : Spec.encForest [] = [] := by simp [Spec.encForest]

theorem encForest_cons (t : STree) (ts : List STree) :
    Spec.encForest (t :: ts) = Spec.encTree t ++ Spec.encForest ts := by
  simp [Spec.encForest]

theorem encTree_comb (L : List STree) : Spec.encTree (comb L) =
    L.flatMap (fun t => true :: false :: Spec.encTree t) ++
      ([true, false, false] ++ List.replicate L.length false) := by
  induction L with
  | nil => simp [comb, encTree_node, encForest_nil]
  | cons x L ih =>
    simp only [comb, encTree_node, encForest_cons, encForest_nil, ih, List.flatMap_cons,
      List.length_cons, List.replicate_succ', List.append_assoc, List.cons_append,
      List.nil_append, List.append_nil]

theorem encTree_lf (b : Bool) : Spec.encTree (lf b) = [true, b, false] := by
  simp [lf, encTree_node, encForest_nil]

theorem encTree_markT (V : List ℕ) (e : ℕ × ℕ) : Spec.encTree (markT V e) = markBits V e := by
  simp [markT, markBits, encTree_comb, List.flatMap_map, encTree_lf]

theorem encTree_srcT (V : List ℕ) (e : ℕ × ℕ) : Spec.encTree (srcT V e) = srcBits V e := by
  simp only [srcT, srcBits, encTree_node, encForest_cons, encForest_nil, encTree_comb, sides,
    List.flatMap_map, List.length_map, List.append_nil, List.append_assoc]
  congr 3
  refine List.flatMap_congr fun d _ => ?_
  split <;> simp [encTree_markT, encTree_lf]

theorem encForest_pairTrees_map {ι : Type} (l : List ι) (h : ι → STree × STree) :
    Spec.encForest (Spec.pairTrees (l.map h)) =
      l.flatMap (fun e => Spec.encTree (h e).1 ++ Spec.encTree (h e).2) := by
  induction l with
  | nil => simp [Spec.pairTrees, encForest_nil]
  | cons a l ih =>
    simp [Spec.pairTrees, encForest_cons, ih]

theorem encode_mainInst (x : VertexCoverInstance) : Spec.encode (mainInst x) = mainBits x := by
  simp only [Spec.encode, mainInst, mainBits, encForest_pairTrees_map, encTree_srcT,
    encTree_markT]

theorem red_polyTime : ComputableInPolyTime red encVertexCoverInstance Spec.enc := by
  obtain ⟨c, hc, hceq⟩ := cond_polyTime
  refine of_enc_eq (g := fun x => if c x then mainBits x else Spec.encode noInst)
    (ite' hc mainBits_polyTime (const _)) fun x => ?_
  change Spec.encode (red x) = _
  rw [hceq, red]
  split_ifs with h1 h2 h2
  · exact encode_mainInst x
  · simp at h2; omega
  · simp at h2; omega
  · rfl

end Proof
