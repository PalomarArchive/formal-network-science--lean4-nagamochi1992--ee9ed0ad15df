module

public import Nagamochi1992.Section3.Forest

/-! # Section 4: contraction of two nodes, and Lemma 4.2 -/

@[expose] public section

namespace Nagamochi1992

open Graph

variable {α β : Type*} {G : Graph α β}

/-- **Section 4** (`sec4:two-nodes`). For a graph with `V = {x, y}`,
`λ(G) = δ(G) = |E| = |E(x)| = |E(y)|`. -/
theorem edgeConnectivity_of_two_nodes (hG : IsMultigraph G) {x y : α} (hxy : x ≠ y)
    (hV : V(G) = {x, y}) :
    edgeConnectivity G = E(G).ncard ∧ minDegree G = E(G).ncard ∧
      (G.edgeCut {x}).ncard = E(G).ncard ∧ (G.edgeCut {y}).ncard = E(G).ncard := by
  sorry

/-- The contraction of two nodes of a graph with at least three nodes is again a graph of the
paper, with one node less. -/
theorem isMultigraph_contract (hG : IsMultigraph G) (h3 : 3 ≤ V(G).ncard) {x y : α}
    (hx : x ∈ V(G)) (hy : y ∈ V(G)) (hxy : x ≠ y) :
    IsMultigraph (contract G x y) ∧ V(contract G x y).ncard = V(G).ncard - 1 := by
  sorry

/-- **Lemma 4.1 (1)** (`lem:4.1.1`). If `G/{x, y} - F` is disconnected, where `F` is a subset of the
edges of `G/{x, y}`, then `G - F` is disconnected. -/
theorem lemma4_1_1 (hG : IsMultigraph G) (h3 : 3 ≤ V(G).ncard) {x y : α} (hx : x ∈ V(G))
    (hy : y ∈ V(G)) (hxy : x ≠ y) {F : Set β} (hF : F ⊆ E(contract G x y))
    (h : ¬ Connected ((contract G x y).deleteEdges F)) : ¬ Connected (G.deleteEdges F) := by
  sorry

/-- **Lemma 4.1 (2)** (`lem:4.1.2`). `λ(G) ≤ λ(G/{x, y})`. -/
theorem lemma4_1_2 (hG : IsMultigraph G) (h3 : 3 ≤ V(G).ncard) {x y : α} (hx : x ∈ V(G))
    (hy : y ∈ V(G)) (hxy : x ≠ y) : edgeConnectivity G ≤ edgeConnectivity (contract G x y) := by
  sorry

/-- **Lemma 4.1 (3)** (`lem:4.1.3`). If `λ(x, y; G) ≥ k`, then `λ(G) ≥ k` if and only if
`λ(G/{x, y}) ≥ k`. -/
theorem lemma4_1_3 (hG : IsMultigraph G) (h3 : 3 ≤ V(G).ncard) {x y : α} (hx : x ∈ V(G))
    (hy : y ∈ V(G)) (hxy : x ≠ y) {k : ℕ} (hk : k ≤ localConnectivity G x y) :
    k ≤ edgeConnectivity G ↔ k ≤ edgeConnectivity (contract G x y) := by
  sorry

/-- A connected graph has such a sequence. In a disconnected graph the construction stops at a graph
`G^j` with `δ(G^j) = 0`, for which there is no set `E^j_{δ(G^j)}`. -/
theorem exists_isContractionSequence (hG : IsMultigraph G) (hc : Connected G) :
    ∃ H, IsContractionSequence G H := by
  sorry

namespace IsContractionSequence

variable {H : ℕ → Graph α β}

/-- The graphs of the sequence are graphs of the paper, and `G^j` has `|V| - j + 1` nodes. -/
theorem isMultigraph (hG : IsMultigraph G) (hH : IsContractionSequence G H) {j : ℕ} (hj : 1 ≤ j)
    (hjV : j ≤ V(G).ncard - 1) : IsMultigraph (H j) ∧ V(H j).ncard = V(G).ncard - j + 1 := by
  sorry

/-- **(4.2)** (`eq:4.2`). `λ(G^1) ≤ λ(G^2) ≤ ⋯ ≤ λ(G^{|V|-1})`. -/
theorem equation4_2 (hG : IsMultigraph G) (hH : IsContractionSequence G H) {j : ℕ} (hj : 1 ≤ j)
    (hjV : j + 1 ≤ V(G).ncard - 1) : edgeConnectivity (H j) ≤ edgeConnectivity (H (j + 1)) := by
  sorry

/-- **(4.3)** (`eq:4.3`). `λ(G^j) ≤ δ(G^j)`. -/
theorem equation4_3 (hG : IsMultigraph G) (hH : IsContractionSequence G H) {j : ℕ} (hj : 1 ≤ j)
    (hjV : j ≤ V(G).ncard - 1) : edgeConnectivity (H j) ≤ minDegree (H j) := by
  sorry

/-- **(4.4)** (`eq:4.4`), where `k` is the minimum **(4.1)** (`eq:4.1`) of the numbers `δ(G^j)`:
`λ(G) ≤ k`. -/
theorem equation4_4 (hG : IsMultigraph G) (hH : IsContractionSequence G H) :
    edgeConnectivity G ≤ sInf ((fun j => minDegree (H j)) '' Set.Icc 1 (V(G).ncard - 1)) := by
  sorry

/-- **(4.5)** (`eq:4.5`). `λ(G^{|V|-1}) = δ(G^{|V|-1}) ≥ k`. -/
theorem equation4_5 (hG : IsMultigraph G) (hH : IsContractionSequence G H) :
    edgeConnectivity (H (V(G).ncard - 1)) = minDegree (H (V(G).ncard - 1)) ∧
      sInf ((fun j => minDegree (H j)) '' Set.Icc 1 (V(G).ncard - 1)) ≤
        minDegree (H (V(G).ncard - 1)) := by
  sorry

/-- **(4.6)** (`eq:4.6`). `λ(u^j, v^j; G^j) ≥ δ(G^j)`, and `δ(G^j) ≥ k`: for an edge `(u, v)` of
the set `E^j_{δ(G^j)}`. -/
theorem equation4_6 (hG : IsMultigraph G) (hH : IsContractionSequence G H) {j : ℕ} (hj : 1 ≤ j)
    (hjV : j ≤ V(G).ncard - 1) {l : List α} {E : ℕ → Set β} (hE : Forest (H j) l E) {e : β}
    {u v : α} (huv : (H j).IsLink e u v) (he : e ∈ E (minDegree (H j))) :
    minDegree (H j) ≤ localConnectivity (H j) u v ∧
      sInf ((fun j => minDegree (H j)) '' Set.Icc 1 (V(G).ncard - 1)) ≤ minDegree (H j) := by
  sorry

/-- **(4.7)** (`eq:4.7`). `λ(G^j) ≥ k` for `j = |V| - 1, |V| - 2, …, 1`. -/
theorem equation4_7 (hG : IsMultigraph G) (hH : IsContractionSequence G H) {j : ℕ} (hj : 1 ≤ j)
    (hjV : j ≤ V(G).ncard - 1) :
    sInf ((fun j => minDegree (H j)) '' Set.Icc 1 (V(G).ncard - 1)) ≤ edgeConnectivity (H j) := by
  sorry

end IsContractionSequence

/-- **Lemma 4.2** (`lem:4.2`). `λ(G) = min {δ(G^1), δ(G^2), …, δ(G^{|V|-1})}`. -/
theorem lemma4_2 (hG : IsMultigraph G) {H : ℕ → Graph α β} (hH : IsContractionSequence G H) :
    IsLeast ((fun j => minDegree (H j)) '' Set.Icc 1 (V(G).ncard - 1)) (edgeConnectivity G) := by
  sorry

/-- **Section 4** (`sec4:minimum-cut`). For the index `j` that attains the minimum in (4.1), the set
of the edges incident to a node with the minimum degree in `G^j` is a minimum cut of `G`. -/
theorem isMinimumCut_edgeCut (hG : IsMultigraph G) {H : ℕ → Graph α β}
    (hH : IsContractionSequence G H) {j : ℕ} (hj : 1 ≤ j) (hjV : j ≤ V(G).ncard - 1)
    (hmin : ∀ i ∈ Set.Icc 1 (V(G).ncard - 1), minDegree (H j) ≤ minDegree (H i)) {w : α}
    (hw : w ∈ V(H j)) (hdeg : ((H j).edgeCut {w}).ncard = minDegree (H j)) :
    IsMinimumCut G ((H j).edgeCut {w}) := by
  sorry

end Nagamochi1992
