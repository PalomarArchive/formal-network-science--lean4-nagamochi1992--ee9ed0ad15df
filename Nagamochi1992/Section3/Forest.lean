module

public import Nagamochi1992.Section3.Scan

/-! # Section 3: the procedure FOREST -/

@[expose] public section

namespace Nagamochi1992

open Graph

variable {α β : Type*} {G : Graph α β}

/-- FOREST can always be carried out: it goes on until every node is scanned. -/
theorem exists_forest (hG : IsMultigraph G) : ∃ l E, Forest G l E := by
  sorry

/-- **Lemma 3.2** (`lem:3.2`), the partition: the sets `E_i` that FOREST returns are a partition as
stated before Lemma 3.1, where each `E_i` satisfies `|E_i| ≤ |V| - 1`. -/
theorem lemma3_2_partition (hG : IsMultigraph G) {l : List α} {E : ℕ → Set β}
    (h : Forest G l E) : IsForestPartition G E ∧ ∀ i, (E i).ncard ≤ V(G).ncard - 1 := by
  sorry

/-- The runs of FOREST as described in [8], which "has no rule as to how to select an edge among all
unscanned edges incident to `x`": `o` lists these edges, each once and each with its other end, in
any order. -/
inductive UngroupedForestRun (G : Graph α β) : List α → ForestState α β → Prop
  | start : UngroupedForestRun G [] ⟨∅, ∅, fun _ => 0, fun _ => ∅⟩
  | iteration {l : List α} {s : ForestState α β} {x : α} {o : List (α × β)}
      (before : UngroupedForestRun G l s) (mem : x ∈ V(G)) (unscanned : x ∉ s.nodes)
      (largest : ∀ y ∈ V(G), y ∉ s.nodes → s.r y ≤ s.r x) (nodup : o.Nodup)
      (order : ∀ p, p ∈ o ↔ p.2 ∉ s.edges ∧ G.IsLink p.2 x p.1) :
      UngroupedForestRun G (l ++ [x])
        { o.foldl (fun s p => s.scan p.1 p.2) s with nodes := insert x s.nodes }

/-- **Section 3** (`sec3:selection`). The restrictions of lines 6 and 7 on the order of the edges do
not influence what FOREST returns. -/
theorem forest_iff_ungrouped (hG : IsMultigraph G) (l : List α) (E : ℕ → Set β) :
    Forest G l E ↔ ∃ s, UngroupedForestRun G l s ∧ V(G) ⊆ s.nodes ∧ s.E = E := by
  sorry

/-- **Lemma 3.3 (1)** (`lem:3.3.1`). `λ(G_i) ≥ min {λ(G), i}`. -/
theorem lemma3_3_1 (hG : IsMultigraph G) {l : List α} {E : ℕ → Set β} (h : Forest G l E) (i : ℕ) :
    min (edgeConnectivity G) i ≤ edgeConnectivity (prefixGraph G E i) := by
  sorry

/-- **Proof of Lemma 3.3 (2)** (`lem:3.3.last`), [8, Lemma 2.6]. For the last node `t` scanned by
FOREST, `|E_i ∩ E(t)| = 1` for `i = 1, 2, …, |E(t)|`. -/
theorem ncard_inter_edgeCut_last (hG : IsMultigraph G) {l : List α} {t : α} {E : ℕ → Set β}
    (h : Forest G (l ++ [t]) E) {i : ℕ} (hi : 1 ≤ i) (hit : i ≤ (G.edgeCut {t}).ncard) :
    (E i ∩ G.edgeCut {t}).ncard = 1 := by
  sorry

/-- **Lemma 3.3 (2)** (`lem:3.3.2`). `E_{δ(G)} ≠ ∅`. The paper's sets are `E_1, E_2, …`, so that the
statement supposes `δ(G) ≥ 1`. -/
theorem lemma3_3_2 (hG : IsMultigraph G) {l : List α} {E : ℕ → Set β} (h : Forest G l E)
    (hδ : 1 ≤ minDegree G) : (E (minDegree G)).Nonempty := by
  sorry

/-- **Lemma 3.3 (3)** (`lem:3.3.3`), [8, Lemma 2.4 (a)]. Any edge `e = (u, v) ∈ E_i` satisfies
`λ(u, v; G) ≥ λ(u, v; G_i) ≥ i`. -/
theorem lemma3_3_3 (hG : IsMultigraph G) {l : List α} {E : ℕ → Set β} (h : Forest G l E) {i : ℕ}
    {e : β} {u v : α} (he : e ∈ E i) (huv : G.IsLink e u v) :
    localConnectivity (prefixGraph G E i) u v ≤ localConnectivity G u v ∧
      i ≤ localConnectivity (prefixGraph G E i) u v := by
  sorry

/-- **Section 1** (`sec1:sparse`). In a `k`-edge-connected multigraph, the first `k` sets that FOREST
returns form a `k`-edge-connected spanning subgraph with at most `k|V|` edges. -/
theorem isEdgeConnected_prefixGraph (hG : IsMultigraph G) {l : List α} {E : ℕ → Set β}
    (h : Forest G l E) {k : ℕ} (hk : IsEdgeConnected G k) :
    IsEdgeConnected (prefixGraph G E k) k ∧ V(prefixGraph G E k) = V(G) ∧
      E(prefixGraph G E k).ncard ≤ k * V(G).ncard := by
  sorry

end Nagamochi1992
