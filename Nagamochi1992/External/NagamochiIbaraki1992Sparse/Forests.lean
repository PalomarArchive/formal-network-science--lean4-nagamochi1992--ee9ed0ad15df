module

public import Nagamochi1992.Cuts
public import Mathlib.Data.ZMod.Basic

/-! # Partitions into maximal spanning forests

H. Nagamochi and T. Ibaraki, *A linear-time algorithm for finding a sparse `k`-connected spanning
subgraph of a `k`-connected graph*, Algorithmica 7 (1992) 583–596,
<https://doi.org/10.1007/BF01758778>: the partitions of Section 2, and Lemma 2.1. -/

@[expose] public section

namespace Nagamochi1992

open Graph

variable {α β : Type*} {G : Graph α β}

/-- `G` has a cycle: distinct nodes `x_0, …, x_{k-1}` and distinct edges `e_0, …, e_{k-1}`, where
`e_i` joins `x_i` and `x_{i+1}`, the indices being taken modulo `k`. -/
def HasCycle (G : Graph α β) : Prop :=
  ∃ (k : ℕ) (x : ZMod k → α) (e : ZMod k → β), 1 ≤ k ∧ Function.Injective x ∧
    Function.Injective e ∧ ∀ i, G.IsLink (e i) (x i) (x (i + 1))

/-- `H` is a maximal spanning forest of `G`: a spanning subgraph without cycle that connects each
connected component of `G`. -/
structure IsMaximalSpanningForest (H G : Graph α β) : Prop where
  le : H ≤ G
  spanning : V(H) = V(G)
  not_hasCycle : ¬ HasCycle H
  joined : ∀ x ∈ V(G), ∀ y ∈ V(G), Joined G x y → Joined H x y

/-- `E_1, …, E_{|E|}` is a partition of the edge set such that `(V, E_i)` is a maximal spanning
forest in `G - E_1 ∪ ⋯ ∪ E_{i-1}` for `i = 1, …, |E|`. Some of the sets may be empty. The sets of
index `0` and of index above `|E|`, which the paper does not name, are empty. -/
structure IsForestPartition (G : Graph α β) (E : ℕ → Set β) : Prop where
  iUnion_eq : ⋃ i ∈ Set.Icc 1 E(G).ncard, E i = E(G)
  disjoint : Pairwise fun i j => Disjoint (E i) (E j)
  eq_empty : ∀ i, i ∉ Set.Icc 1 E(G).ncard → E i = ∅
  isMaximalSpanningForest : ∀ i ∈ Set.Icc 1 E(G).ncard,
    IsMaximalSpanningForest (G.restrict (E i)) (G.deleteEdges (⋃ j ∈ Set.Ico 1 i, E j))

/-- `G_i = (V, E_1 ∪ E_2 ∪ ⋯ ∪ E_i)`. -/
def prefixGraph (G : Graph α β) (E : ℕ → Set β) (i : ℕ) : Graph α β :=
  G.restrict (⋃ j ∈ Set.Icc 1 i, E j)

namespace External.NagamochiIbaraki1992Sparse

/-- **[8, Lemma 2.1]**. For a partition of the edges into maximal spanning forests,
`λ(x, y; G_i) ≥ min {λ(x, y; G), i}`. -/
theorem lemma2_1 (hG : IsMultigraph G) {E : ℕ → Set β} (hE : IsForestPartition G E) (i : ℕ)
    {x y : α} (hx : x ∈ V(G)) (hy : y ∈ V(G)) (hxy : x ≠ y) :
    min (localConnectivity G x y) i ≤ localConnectivity (prefixGraph G E i) x y := by
  sorry

end External.NagamochiIbaraki1992Sparse

end Nagamochi1992
