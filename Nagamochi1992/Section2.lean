module

public import Nagamochi1992.Cuts

/-! # Section 2: cuts, degrees and edge-connectivity -/

@[expose] public section

namespace Nagamochi1992

open Graph

variable {α β : Type*} {G : Graph α β}

/-! ### Cuts -/

/-- **Section 2** (`sec2:cut`). "Any `E(X) ≠ ∅` is a cut." -/
theorem isCut_edgeCut (hG : IsMultigraph G) {X : Set α} (hX : X ⊆ V(G))
    (hE : (G.edgeCut X).Nonempty) : IsCut G (G.edgeCut X) := by
  sorry

/-- **(2.1)** (`eq:2.1`). `G` is `k`-edge-connected if and only if `|E(X)| ≥ k` for all `X ⊆ V` with
`X ≠ ∅, V`. -/
theorem equation2_1 (hG : IsMultigraph G) (k : ℕ) :
    IsEdgeConnected G k ↔
      ∀ X ⊆ V(G), X.Nonempty → X ≠ V(G) → k ≤ (G.edgeCut X).ncard := by
  sorry

/-! ### The edge-connectivity -/

/-- **Section 2** (`sec2:lambda`). `λ(G)` is the only `k` such that `G` is `k`-edge-connected but
not `(k + 1)`-edge-connected. -/
theorem edgeConnectivity_eq_iff (hG : IsMultigraph G) (k : ℕ) :
    edgeConnectivity G = k ↔ IsEdgeConnected G k ∧ ¬ IsEdgeConnected G (k + 1) := by
  sorry

/-- **Section 2** (`sec2:minimum-cut`). "A cut `F` is minimum if and only if `|F| = λ(G)` holds." -/
theorem isMinimumCut_iff (hG : IsMultigraph G) {F : Set β} (hF : IsCut G F) :
    IsMinimumCut G F ↔ F.ncard = edgeConnectivity G := by
  sorry

/-- **(2.2)** (`eq:2.2`). `λ(G) = min {λ(x, y; G) | x, y ∈ V, x ≠ y}`. -/
theorem equation2_2 (hG : IsMultigraph G) :
    IsLeast {k | ∃ x ∈ V(G), ∃ y ∈ V(G), x ≠ y ∧ localConnectivity G x y = k}
      (edgeConnectivity G) := by
  sorry

/-- **(2.3)** (`eq:2.3`). `λ(G) ≤ δ(G) ≤ 2|E|/|V|`. -/
theorem equation2_3 (hG : IsMultigraph G) :
    edgeConnectivity G ≤ minDegree G ∧
      (minDegree G : ℚ) ≤ 2 * E(G).ncard / V(G).ncard := by
  sorry

/-- **Section 1** (`sec1:few-edges`). "`k|V|/2 > |E|` trivially implies that `G` is not
`k`-edge-connected." -/
theorem not_isEdgeConnected_of_card_lt (hG : IsMultigraph G) {k : ℕ}
    (h : (E(G).ncard : ℚ) < k * V(G).ncard / 2) : ¬ IsEdgeConnected G k := by
  sorry

end Nagamochi1992
