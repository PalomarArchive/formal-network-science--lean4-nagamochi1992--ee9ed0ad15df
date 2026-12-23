module

public import Nagamochi1992.External.NagamochiIbaraki1992Sparse.Labels
public import Mathlib.Data.Set.Card.Arithmetic

/-! # Section 3: the procedure FOREST -/

@[expose] public section

namespace Nagamochi1992

open Graph External.NagamochiIbaraki1992Sparse

variable {α β : Type*} {G : Graph α β}

/-- FOREST can always be carried out: it goes on until every node is scanned. -/
theorem exists_forest (hG : IsMultigraph G) : ∃ l E, Forest G l E := by
  obtain ⟨l, q, hq⟩ := exists_isScan hG fun _ : β => 1
  exact ⟨l, labelSet G q, (forest_iff_isScan hG l _).2 ⟨q, hq, fun _ => rfl⟩⟩

/-- The sets that FOREST returns are the sets `E_i = {e | q(e) = i}` of the labels of a scan. -/
theorem Forest.exists_labelSet (hG : IsMultigraph G) {l : List α} {E : ℕ → Set β}
    (h : Forest G l E) : ∃ q : β → ℕ, IsScan G (fun _ => 1) l q ∧ E = labelSet G q := by
  obtain ⟨q, hq, hE⟩ := (forest_iff_isScan hG l E).1 h
  exact ⟨q, hq, funext hE⟩

/-- **Lemma 3.2** (`lem:3.2`), the partition: the sets `E_i` that FOREST returns are a partition as
stated before Lemma 3.1, where each `E_i` satisfies `|E_i| ≤ |V| - 1`. This is
[8, Theorem 2.1]. -/
theorem lemma3_2_partition (hG : IsMultigraph G) {l : List α} {E : ℕ → Set β}
    (h : Forest G l E) : IsForestPartition G E ∧ ∀ i, (E i).ncard ≤ V(G).ncard - 1 := by
  obtain ⟨q, hq, rfl⟩ := h.exists_labelSet hG
  exact ⟨isForestPartition_labelSet hG hq, ncard_labelSet_le hG hq⟩

/-- The comment in line 6 of FOREST and of CAPFOREST, for the state of a scan. -/
theorem IsRunState.unscanned {K : Type*} [AddCommMonoid K] [LE K] {w : β → K}
    {l : List α} {s : ScanState α β K} (h : IsRunState G w l s) {x y : α} {e : β} (hx : x ∉ s.nodes)
    (he : e ∉ s.edges) (hxy : G.IsLink e x y) :
    y ∉ s.nodes ∧ ∀ e', G.IsLink e' x y → e' ∉ s.edges := by
  have hyl : y ∉ l := fun hy => he ((h.mem_edges e).2 ⟨y, hy, x, hxy.symm⟩)
  exact ⟨fun hy => hyl ((h.mem_nodes y).1 hy),
    fun e' he' => h.notMem_edges he' (fun hx' => hx ((h.mem_nodes x).2 hx')) hyl⟩

/-- **FOREST, line 6** (`sec3:line-6`). When FOREST scans a node `x`, each node `y` adjacent to `x`
by an unscanned edge is unscanned, and so is every edge in `E_xy`. -/
theorem forest_line6 (hG : IsMultigraph G) {l : List α} {s : ForestState α β}
    (h : ForestRun G l s) {x y : α} {e : β} (hx : x ∉ s.nodes) (he : e ∉ s.edges)
    (hxy : G.IsLink e x y) : y ∉ s.nodes ∧ ∀ e', G.IsLink e' x y → e' ∉ s.edges := by
  obtain ⟨t, ht, rfl⟩ := forestRun_iff.1 h
  exact ((ht.mono fun _ _ _ => IsGroupedOrder.isEdgeOrder).isRunState hG).unscanned hx he hxy

/-- **CAPFOREST, line 6** (`sec5:line-6`). The same comment in CAPFOREST. -/
theorem capforest_line6 (hG : IsMultigraph G) {c : β → ℝ} {l : List α} {s : CapforestState α β}
    (h : CapforestRun G c l s) {x y : α} {e : β} (hx : x ∉ s.nodes) (he : e ∉ s.edges)
    (hxy : G.IsLink e x y) : y ∉ s.nodes ∧ ∀ e', G.IsLink e' x y → e' ∉ s.edges := by
  obtain ⟨t, ht, rfl⟩ := capforestRun_iff.1 h
  exact ((ht.mono fun _ _ _ => IsGroupedOrder.isEdgeOrder).isRunState hG).unscanned hx he hxy

/-- The runs of FOREST with the selection of edges of [8], which "has no rule as to how to select an
edge among all unscanned edges incident to `x`": `o` lists these edges, each once and each with its
other end, in any order.

Line 8 of the procedure of [8], which also updates the label `r(x)` of the node that is scanned, is
left out, as in the paper. It does not change the sets `E_i`: [8] remarks that FOREST "without line
8 also works correctly", since `r(x)` is not referred to again. -/
inductive UngroupedForestRun (G : Graph α β) : List α → ForestState α β → Prop
  | start : UngroupedForestRun G [] ⟨∅, ∅, fun _ => 0, fun _ => ∅⟩
  | iteration {l : List α} {s : ForestState α β} {x : α} {o : List (α × β)}
      (before : UngroupedForestRun G l s) (mem : x ∈ V(G)) (unscanned : x ∉ s.nodes)
      (largest : ∀ y ∈ V(G), y ∉ s.nodes → s.r y ≤ s.r x) (nodup : o.Nodup)
      (order : ∀ p, p ∈ o ↔ p.2 ∉ s.edges ∧ G.IsLink p.2 x p.1) :
      UngroupedForestRun G (l ++ [x])
        { o.foldl (fun s p => s.scan p.1 p.2) s with nodes := insert x s.nodes }

/-- A run of FOREST with the selection of edges of [8] is a scan with the weights `1` that takes the
edges of each node in any order. -/
theorem ungroupedForestRun_iff {l : List α} {s : ForestState α β} :
    UngroupedForestRun G l s ↔
      ∃ t, ScanRun G (fun _ => 1) (IsEdgeOrder G) l t ∧ t.toForest = s := by
  have key : ∀ (t : ScanState α β ℕ) x o, IsEdgeOrder G t.edges x o →
      o.foldl (fun s p => s.scan p.1 p.2) t.toForest =
        (t.scanList (fun _ => 1) o).toForest := fun t x o ho =>
    t.foldl_toForest o ho.nodup_edges fun p hp => ((ho.mem_iff p).1 hp).1
  constructor
  · intro h
    induction h with
    | start => exact ⟨_, .start, by simp [ScanState.toForest]⟩
    | iteration _ mem unscanned largest nodup order ih =>
      obtain ⟨t, ht, rfl⟩ := ih
      refine ⟨_, .iteration ht mem unscanned largest ⟨nodup, order⟩, ?_⟩
      rw [key _ _ _ ⟨nodup, order⟩]
      rfl
  · rintro ⟨t, h, rfl⟩
    induction h with
    | start =>
      have : (⟨∅, ∅, fun _ => 0, fun _ => 0⟩ : ScanState α β ℕ).toForest =
          ⟨∅, ∅, fun _ => 0, fun _ => ∅⟩ := by simp [ScanState.toForest]
      exact this ▸ .start
    | iteration _ mem unscanned largest order ih =>
      have := UngroupedForestRun.iteration ih mem unscanned largest order.nodup order.mem_iff
      rw [key _ _ _ order] at this
      exact this

/-- **Section 3** (`sec3:selection`). The restrictions of lines 6 and 7 on the order of the edges do
not influence what FOREST returns. -/
theorem forest_iff_ungrouped (hG : IsMultigraph G) (l : List α) (E : ℕ → Set β) :
    Forest G l E ↔ ∃ s, UngroupedForestRun G l s ∧ V(G) ⊆ s.nodes ∧ s.E = E := by
  constructor
  · rintro ⟨s, hs, hV, hE⟩
    obtain ⟨t, ht, hts⟩ := forestRun_iff.1 hs
    exact ⟨s, ungroupedForestRun_iff.2
      ⟨t, ht.mono fun _ _ _ => IsGroupedOrder.isEdgeOrder, hts⟩, hV, hE⟩
  · rintro ⟨s, hs, hV, rfl⟩
    obtain ⟨t, ht, rfl⟩ := ungroupedForestRun_iff.1 hs
    refine (forest_iff_isScan hG l _).2 ⟨t.q, ht.isScan hG hV, fun i => ?_⟩
    rw [← (ht.isRunState hG).edges_eq hV]
    rfl

/-- **Lemma 3.3 (1)** (`lem:3.3.1`). `λ(G_i) ≥ min {λ(G), i}`. By Lemma 3.2 the sets `E_i` are a
partition as in Lemma 3.1, whose inequality carries over to the minimum over the pairs of nodes,
(2.2). -/
theorem lemma3_3_1 (hG : IsMultigraph G) {l : List α} {E : ℕ → Set β} (h : Forest G l E) (i : ℕ) :
    min (edgeConnectivity G) i ≤ edgeConnectivity (prefixGraph G E i) := by
  obtain ⟨x, hx, y, hy, hxy, hmin⟩ := (equation2_2 (hG.prefixGraph E i)).1
  rw [← hmin]
  exact (min_le_min_right i ((equation2_2 hG).2 ⟨x, hx, y, hy, hxy, rfl⟩)).trans
    (lemma3_1 hG (lemma3_2_partition hG h).1 i hxy)

/-- **Proof of Lemma 3.3 (2)** (`lem:3.3.last`), [8, Lemma 2.6]. For the last node `t` scanned by
FOREST, `|E_i ∩ E(t)| = 1` for `i = 1, 2, …, |E(t)|`. -/
theorem ncard_inter_edgeCut_last (hG : IsMultigraph G) {l : List α} {t : α} {E : ℕ → Set β}
    (h : Forest G (l ++ [t]) E) {i : ℕ} (hi : 1 ≤ i) (hit : i ≤ (G.edgeCut {t}).ncard) :
    (E i ∩ G.edgeCut {t}).ncard = 1 := by
  obtain ⟨q, hq, rfl⟩ := h.exists_labelSet hG
  exact lemma2_6 hG hq hi hit

/-- **Lemma 3.3 (2)** (`lem:3.3.2`). `E_{δ(G)} ≠ ∅`. The paper's sets are `E_1, E_2, …`, so that the
statement supposes `δ(G) ≥ 1`. For the last node `t` scanned, `|E(t)| ≥ δ(G)` by the definition of
`δ(G)` (the paper prints this inequality as `|E(t)| ≤ δ(G)`), so that `E_{δ(G)}` contains one edge
of `E(t)`. -/
theorem lemma3_3_2 (hG : IsMultigraph G) {l : List α} {E : ℕ → Set β} (h : Forest G l E)
    (hδ : 1 ≤ minDegree G) : (E (minDegree G)).Nonempty := by
  obtain ⟨q, hq, -⟩ := h.exists_labelSet hG
  obtain ⟨x, hx⟩ := hG.nonempty_vertexSet
  rcases List.eq_nil_or_concat l with rfl | ⟨l', t, rfl⟩
  · exact absurd ((hq.mem_iff x).2 hx) List.not_mem_nil
  · rw [List.concat_eq_append] at h hq
    have ht : t ∈ V(G) := (hq.mem_iff t).1 (by simp)
    have hone := ncard_inter_edgeCut_last hG h hδ (minDegree_le ht)
    exact (Set.nonempty_of_ncard_ne_zero (hone.trans_ne one_ne_zero)).mono Set.inter_subset_left

/-- **Lemma 3.3 (3)** (`lem:3.3.3`). The paper refers to [8, Lemma 2.4 (a)], and the bound follows
from both parts of that lemma. Any edge `e = (u, v) ∈ E_i` satisfies
`λ(u, v; G) ≥ λ(u, v; G_i) ≥ i`. -/
theorem lemma3_3_3 (hG : IsMultigraph G) {l : List α} {E : ℕ → Set β} (h : Forest G l E) {i : ℕ}
    {e : β} {u v : α} (he : e ∈ E i) (huv : G.IsLink e u v) :
    localConnectivity (prefixGraph G E i) u v ≤ localConnectivity G u v ∧
      i ≤ localConnectivity (prefixGraph G E i) u v := by
  obtain ⟨q, hq, rfl⟩ := h.exists_labelSet hG
  obtain ⟨-, rfl⟩ := he
  refine ⟨localConnectivity_mono hG prefixGraph_le ?_, le_localConnectivity_label hG hq huv⟩
  rintro rfl
  exact hG.not_isLink_self e u huv

/-- `G_i` has at most `i (|V| - 1)` edges, as each of its sets `E_1, …, E_i` is a forest. -/
theorem ncard_edgeSet_prefixGraph_le (hG : IsMultigraph G) {l : List α} {E : ℕ → Set β}
    (h : Forest G l E) (i : ℕ) :
    E(prefixGraph G E i).ncard ≤ i * (V(G).ncard - 1) := by
  have hunion : E(prefixGraph G E i) ⊆ ⋃ j ∈ Finset.Icc 1 i, E j := by
    intro e he
    rw [edgeSet_prefixGraph, Set.mem_ofPred_eq] at he
    simpa [and_assoc] using he.1
  have hfin : (⋃ j ∈ Finset.Icc 1 i, E j).Finite := by
    refine (Finset.Icc 1 i).finite_toSet.biUnion fun j _ => hG.finite_edgeSet.subset ?_
    obtain ⟨q, -, rfl⟩ := h.exists_labelSet hG
    exact fun e he => he.1
  calc E(prefixGraph G E i).ncard ≤ (⋃ j ∈ Finset.Icc 1 i, E j).ncard :=
        Set.ncard_le_ncard hunion hfin
    _ ≤ ∑ j ∈ Finset.Icc 1 i, (E j).ncard := Finset.set_ncard_biUnion_le _ _
    _ ≤ (Finset.Icc 1 i).card • (V(G).ncard - 1) :=
        Finset.sum_le_card_nsmul _ _ _ fun j _ => (lemma3_2_partition hG h).2 j
    _ = i * (V(G).ncard - 1) := by simp

/-- **Section 1** (`sec1:sparse`). In a `k`-edge-connected multigraph, the first `k` sets that
FOREST returns form a `k`-edge-connected spanning subgraph with at most `k|V|` edges. -/
theorem isEdgeConnected_prefixGraph (hG : IsMultigraph G) {l : List α} {E : ℕ → Set β}
    (h : Forest G l E) {k : ℕ} (hk : IsEdgeConnected G k) :
    IsEdgeConnected (prefixGraph G E k) k ∧ V(prefixGraph G E k) = V(G) ∧
      E(prefixGraph G E k).ncard ≤ k * V(G).ncard := by
  refine ⟨(isEdgeConnected_iff_le (hG.prefixGraph E k)).2 ?_, rfl,
    (ncard_edgeSet_prefixGraph_le hG h k).trans (Nat.mul_le_mul_left k (Nat.sub_le _ _))⟩
  have hk' := (isEdgeConnected_iff_le hG).1 hk
  simpa [hk'] using lemma3_3_1 hG h k

end Nagamochi1992
