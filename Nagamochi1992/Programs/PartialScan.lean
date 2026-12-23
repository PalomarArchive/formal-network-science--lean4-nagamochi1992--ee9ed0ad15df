module

public import Nagamochi1992.Section3.ScanLemmas

/-! # The scan of a graph, node by node

What holds of the labels `r` and `q` when the nodes of a list `p` have been scanned, and how the scan
of one more node changes them. The edges between the node and its neighbours may come in any order. -/

@[expose] public section

namespace Nagamochi1992

open Graph

variable {α β K : Type*} [DecidableEq α] [DecidableEq β] {G : Graph α β}

/-- The nodes of `p` have been scanned, in this order, with the weights `w`: `r` holds the labels of
the other nodes, and `q` the labels of the edges with an end in `p`. -/
structure PartialScan [AddCommMonoid K] [LE K] (G : Graph α β) (w : β → K) (p : List α) (r : α → K)
    (q : β → K) : Prop where
  nodup : p.Nodup
  subset : ∀ x ∈ p, x ∈ V(G)
  largest : ∀ p₁ x p₂, p = p₁ ++ x :: p₂ → ∀ y ∈ V(G), y ∉ p₁ →
    backWeight G w p₁ y ≤ backWeight G w p₁ x
  r_eq : ∀ y ∈ V(G), y ∉ p → r y = backWeight G w p y
  label : ∀ p₁ x p₂, p = p₁ ++ x :: p₂ → ∀ y ∈ V(G), y ∉ p₁ → y ≠ x → ∃ es : List β, es.Nodup ∧
    (∀ e, e ∈ es ↔ G.IsLink e x y) ∧
      ∀ es₁ e es₂, es = es₁ ++ e :: es₂ → q e = backWeight G w p₁ y + (es₁.map w).sum + w e

/-- The scan of the pairs `(e, y)` of a list, each an edge with its other end: if `y` is not marked
in `done`, then `r(y)` grows by `w(e)`, and `q(e)` becomes the new value of `r(y)`. -/
def scanPairs [Add K] (w : β → K) (done : α → Prop) [DecidablePred done] (L : List (β × α))
    (l : (α → K) × (β → K)) : (α → K) × (β → K) :=
  L.foldl (fun l p => if done p.2 then l else
    (Function.update l.1 p.2 (l.1 p.2 + w p.1), Function.update l.2 p.1 (l.1 p.2 + w p.1))) l

theorem partialScan_nil [AddCommMonoid K] [LE K] {w : β → K} {r : α → K} {q : β → K}
    (hr : ∀ y ∈ V(G), r y = 0) : PartialScan G w [] r q := by
  sorry

/-- The scan of a node `x` of largest label, whose incident edges are listed by `L` in any order. -/
theorem PartialScan.append [AddCommMonoid K] [LinearOrder K] (hG : IsMultigraph G) {w : β → K}
    {p : List α} {r : α → K} {q : β → K} (h : PartialScan G w p r q) {x : α} (hx : x ∈ V(G))
    (hxp : x ∉ p) (hmax : ∀ y ∈ V(G), y ∉ p → r y ≤ r x) {L : List (β × α)}
    (hL : (L.map Prod.fst).Nodup) (hmem : ∀ e y, (e, y) ∈ L ↔ G.IsLink e x y)
    {done : α → Prop} [DecidablePred done] (hdone : ∀ y ∈ V(G), done y ↔ y ∈ p ∨ y = x) :
    PartialScan G w (p ++ [x]) (scanPairs w done L (r, q)).1 (scanPairs w done L (r, q)).2 := by
  sorry

/-- When all the nodes are scanned, the labels are those of a scan. -/
theorem PartialScan.isScan [AddCommMonoid K] [LE K] {w : β → K} {p : List α} {r : α → K}
    {q : β → K} (h : PartialScan G w p r q) (hp : ∀ x ∈ V(G), x ∈ p) : IsScan G w p q := by
  sorry

end Nagamochi1992
