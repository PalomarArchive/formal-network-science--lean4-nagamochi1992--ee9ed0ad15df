module

public import Nagamochi1992.Section3.Partition

/-! # The outputs of FOREST and CAPFOREST

Both procedures scan the nodes in an order in which each node has the largest total weight of edges
to the nodes before it, and give to the edges between two nodes the partial sums of the weights.
`IsScan` says this of an order and of labels, with weights in any ordered semiring: `ℕ` and the
weights `1` for FOREST, `ℝ` and the capacities for CAPFOREST. -/

@[expose] public section

namespace Nagamochi1992

open Graph

variable {α β K : Type*} {G : Graph α β}

/-- The total weight of the edges between `y` and the nodes of `p`: the label `r(y)` when the nodes
of `p` are scanned. -/
noncomputable def backWeight [AddCommMonoid K] (G : Graph α β) (w : β → K) (p : List α) (y : α) :
    K :=
  ∑ᶠ e ∈ {e | ∃ x ∈ p, G.IsLink e x y}, w e

/-- `l` is an order of the nodes and `q` a labelling of the edges that a scan of `G` with the weights
`w` can produce. -/
structure IsScan [AddCommMonoid K] [LE K] (G : Graph α β) (w : β → K) (l : List α) (q : β → K) :
    Prop where
  nodup : l.Nodup
  mem_iff : ∀ v, v ∈ l ↔ v ∈ V(G)
  largest : ∀ p x s, l = p ++ x :: s → ∀ y ∈ s, backWeight G w p y ≤ backWeight G w p x
  label : ∀ p x s, l = p ++ x :: s → ∀ y ∈ s, ∃ es : List β, es.Nodup ∧
    (∀ e, e ∈ es ↔ G.IsLink e x y) ∧
      ∀ es₁ e es₂, es = es₁ ++ e :: es₂ → q e = backWeight G w p y + (es₁.map w).sum + w e

/-- What FOREST returns. -/
theorem forest_iff_isScan (hG : IsMultigraph G) (l : List α) (E : ℕ → Set β) :
    Forest G l E ↔
      ∃ q : β → ℕ, IsScan G (fun _ => 1) l q ∧ ∀ i, E i = {e ∈ E(G) | q e = i} := by
  sorry

/-- What CAPFOREST returns. -/
theorem capforest_iff_isScan (hG : IsMultigraph G) (c : β → ℝ) (l : List α) (q : β → ℝ) :
    Capforest G c l q ↔ IsScan G c l q ∧ ∀ e, e ∉ E(G) → q e = 0 := by
  sorry

/-- A scan exists, for any weights. -/
theorem exists_isScan [AddCommMonoid K] [LinearOrder K] (hG : IsMultigraph G) (w : β → K) :
    ∃ l q, IsScan G w l q := by
  sorry

end Nagamochi1992
