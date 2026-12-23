module

public import Nagamochi1992.Section4.Testec
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-! # Section 5: networks, minimum cuts and maximum flows -/

@[expose] public section

namespace Nagamochi1992

open Graph

variable {α β : Type*} {G : Graph α β} {c : β → ℝ}

/-- `c(x, y; N)`, the value of a minimum capacity cut separating `x` and `y`. -/
noncomputable def localMinCut (G : Graph α β) (c : β → ℝ) (x y : α) : ℝ :=
  sInf (capacity c '' {F | F ⊆ E(G) ∧ ¬ Joined (G.deleteEdges F) x y})

/-- **Section 5** (`sec5:max-flow-min-cut`), the max-flow min-cut theorem:
`f(x, y; N) = c(x, y; N)` for `x, y ∈ V` with `x ≠ y`, and both are attained. -/
theorem maxFlow_eq_localMinCut (hN : IsNetwork G c) {x y : α} (hx : x ∈ V(G)) (hy : y ∈ V(G))
    (hxy : x ≠ y) :
    maxFlow G c x y = localMinCut G c x y ∧
      (∃ f, IsFlow G c x y f ∧ outflow G f x = maxFlow G c x y) ∧
      ∃ F ⊆ E(G), ¬ Joined (G.deleteEdges F) x y ∧ capacity c F = localMinCut G c x y := by
  sorry

/-- **Section 5** (`sec5:minimum-cut`). `c(N) = min {c(x, y; N) | x, y ∈ V, x ≠ y}`. -/
theorem minCut_eq_min_localMinCut (hN : IsNetwork G c) :
    IsLeast {k | ∃ x ∈ V(G), ∃ y ∈ V(G), x ≠ y ∧ localMinCut G c x y = k} (minCut G c) := by
  sorry

/-- **Section 5** (`sec5:minimum-flow`). `c(N) = f(N) = min {f(x, y; N) | x, y ∈ V, x ≠ y}`. -/
theorem minCut_eq_min_maxFlow (hN : IsNetwork G c) :
    IsLeast {k | ∃ x ∈ V(G), ∃ y ∈ V(G), x ≠ y ∧ maxFlow G c x y = k} (minCut G c) := by
  sorry

/-- A multigraph is the network whose edges all have capacity `1`: its cuts have the capacity
`|F|`. -/
theorem capacity_one (F : Set β) : capacity (fun _ => 1) F = F.ncard := by
  sorry

/-- The minimum cut of the network of unit capacities is the edge-connectivity. -/
theorem minCut_one (hG : IsMultigraph G) : minCut G (fun _ => 1) = edgeConnectivity G := by
  sorry

/-- The multigraph `G(N) = (V, E')` of a network with integer capacities: each edge `e` is replaced
by `c(e)` parallel edges `(e, 0), …, (e, c(e) - 1)`, which the paper calls `e^1, …, e^{c(e)}`. -/
def expand (G : Graph α β) (c : β → ℕ) : Graph α (β × ℕ) where
  vertexSet := V(G)
  IsLink e x y := G.IsLink e.1 x y ∧ e.2 < c e.1
  isLink_symm := fun e _ => ⟨fun _ _ h => ⟨h.1.symm, h.2⟩⟩
  eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h h' => h.1.left_eq_or_eq h'.1
  left_mem_of_isLink := fun _ _ _ h => h.1.left_mem

/-- **Section 5** (`sec5:integer`). A network with integer capacities is equivalently represented by
`G(N)`: `c(N) = λ(G(N))`. Moreover `G(N)` has `∑ c(e)` edges. -/
theorem minCut_eq_edgeConnectivity_expand (hG : IsMultigraph G) {c : β → ℕ}
    (hc : ∀ e ∈ E(G), 0 < c e) :
    IsMultigraph (expand G c) ∧ E(expand G c).ncard = ∑ᶠ e ∈ E(G), c e ∧
      minCut G (fun e => c e) = edgeConnectivity (expand G c) := by
  sorry

/-- **Section 5** (`sec5:not-polynomial`). The bound `(∑ c(e))|V|` for TESTEC on `G(N)` "is not
polynomial in `∑ log c(e)`": no polynomial in `∑ log₂ c(e)` bounds it. -/
theorem not_polynomial_in_log_capacity (p : Polynomial ℕ) :
    ∃ (G : Graph ℕ ℕ) (c : ℕ → ℕ), IsMultigraph G ∧ (∀ e ∈ E(G), 0 < c e) ∧
      p.eval (∑ᶠ e ∈ E(G), Nat.log 2 (c e)) < (∑ᶠ e ∈ E(G), c e) * V(G).ncard := by
  sorry

end Nagamochi1992
