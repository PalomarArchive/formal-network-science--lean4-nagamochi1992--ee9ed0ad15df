module

public import Nagamochi1992.Section5.Mincut

/-! # The running times

A bound `O(f)` on the running time of a computation is stated as follows: there are one program `P`
and one constant `C` such that, for every input, `P` halts within `C · f` steps with the right
output. The input is a multigraph on the nodes `0, …, |V| - 1` with the edges `0, …, |E| - 1`, given
by the two arrays of the ends of the edges; the rest of the memory is arbitrary, so that a program
has to initialize what it uses.

Where a bound of the paper is `0` for a graph without edges, `f + 1` stands for `f`: a program takes
at least one step. -/

@[expose] public section

namespace Nagamochi1992

open Graph

/-- **Lemma 3.2** (`lem:3.2.time`), the time: FOREST runs in `O(|V| + |E|)` time. The program returns
the partition as the array `q`: the edge `e` is in `E_{q(e)}`. -/
theorem lemma3_2_time : ∃ (P : Program) (C : ℕ), ∀ G : Graph ℕ ℕ, IsMultigraph G →
    ∀ s : Memory, s.HoldsGraph G → ∃ t s', Runs P s t s' ∧ t ≤ C * (V(G).ncard + E(G).ncard) ∧
      ∃ l, Forest G l fun i => {e ∈ E(G) | s'.natArray "q" e = i} := by
  sorry

/-- **Section 1** (`sec1:sparse.time`), [8]. A `k`-edge-connected spanning subgraph `(V, E')` with
`|E'| ≤ k|V|` of a `k`-edge-connected multigraph can be found in `O(|E|)` time, for `k ≥ 1`. -/
theorem sparse_time : ∃ (P : Program) (C : ℕ), ∀ (G : Graph ℕ ℕ) (k : ℕ), IsMultigraph G →
    1 ≤ k → IsEdgeConnected G k → ∀ s : Memory, s.HoldsGraph G → s.nat "k" = k →
      ∃ t s', Runs P s t s' ∧ t ≤ C * E(G).ncard ∧
        IsEdgeConnected (G.restrict (s'.markedEdges G)) k ∧
          (s'.markedEdges G).ncard ≤ k * V(G).ncard := by
  sorry

/-- **Theorem 4.1** (`thm:4.1`). `λ(G)` and a minimum cut `F ⊆ E` of a multigraph `G = (V, E)` can be
found by TESTEC in `O(|E||V|)` time. On a connected graph, what the program returns is a conclusion
of TESTEC; on a disconnected graph, where TESTEC can stop without a conclusion, the program returns
`λ(G) = 0` and `F = ∅`. -/
theorem theorem4_1 : ∃ (P : Program) (C : ℕ), ∀ G : Graph ℕ ℕ, IsMultigraph G →
    ∀ s : Memory, s.HoldsGraph G → ∃ t s', Runs P s t s' ∧
      t ≤ C * (E(G).ncard * V(G).ncard + 1) ∧ s'.nat "k" = edgeConnectivity G ∧
        IsMinimumCut G (s'.markedEdges G) ∧
          (Connected G → ∃ i, Testec G i (s'.nat "k") (s'.markedEdges G)) := by
  sorry

/-- **Corollary 4.1 (1)** (`cor:4.1.1`). Given `k > 0`, checking `λ(G) ≥ k` can be computed in
`O(|E| + k|V|²)` time; if `λ(G) ≤ k`, then a minimum cut can be constructed in the same time. -/
theorem corollary4_1_1 : ∃ (P : Program) (C : ℕ), ∀ (G : Graph ℕ ℕ) (k : ℕ), IsMultigraph G →
    0 < k → ∀ s : Memory, s.HoldsGraph G → s.nat "k" = k → ∃ t s', Runs P s t s' ∧
      t ≤ C * (E(G).ncard + k * V(G).ncard ^ 2) ∧
        (s'.nat "answer" = 1 ↔ k ≤ edgeConnectivity G) ∧
          (edgeConnectivity G ≤ k → IsMinimumCut G (s'.markedEdges G)) := by
  sorry

/-- **Corollary 4.1 (2)** (`cor:4.1.2`). `λ(G)` and a minimum cut `F ⊆ E` of `G` can be computed in
`O(|E| + λ(G)|V|²)` time. -/
theorem corollary4_1_2 : ∃ (P : Program) (C : ℕ), ∀ G : Graph ℕ ℕ, IsMultigraph G →
    ∀ s : Memory, s.HoldsGraph G → ∃ t s', Runs P s t s' ∧
      t ≤ C * (E(G).ncard + edgeConnectivity G * V(G).ncard ^ 2 + 1) ∧
        s'.nat "k" = edgeConnectivity G ∧ IsMinimumCut G (s'.markedEdges G) := by
  sorry

/-- **Section 5** (`sec5:capforest.time`). CAPFOREST can be executed in `O(|E| + |V| log |V|)`
time. -/
theorem capforest_time : ∃ (P : Program) (C : ℕ), ∀ (G : Graph ℕ ℕ) (c : ℕ → ℝ), IsNetwork G c →
    ∀ s : Memory, s.HoldsNetwork G c → ∃ t s', Runs P s t s' ∧
      t ≤ C * (E(G).ncard + V(G).ncard * Nat.log 2 V(G).ncard) ∧
        ∃ l q, Capforest G c l q ∧ ∀ e ∈ E(G), s'.realArray "q" e = q e := by
  sorry

/-- **Theorem 5.1** (`thm:5.1`). A minimum cut `F` of a network `N = (G, c)` and its value `c(N)` can
be computed by MINCUT in `O(|E| + p|V| + |V|² log |V|)` time, where `p` is the number of pairs of
nodes between which `G` has an edge. The time is also `O(|E||V| + |V|² log |V|)`: the theorem says so
for a simple graph, where `p = |E|`, and the abstract for every network, since `p ≤ |E|`. On a
connected graph, what the program returns is a conclusion of MINCUT applied to the network whose
parallel edges are merged. -/
theorem theorem5_1 : ∃ (P : Program) (C : ℕ), ∀ (G : Graph ℕ ℕ) (c : ℕ → ℝ), IsNetwork G c →
    ∀ s : Memory, s.HoldsNetwork G c → ∃ t s', Runs P s t s' ∧
      t ≤ C * (E(G).ncard + adjacentPairs G * V(G).ncard +
        V(G).ncard ^ 2 * Nat.log 2 V(G).ncard) ∧
      t ≤ C * (E(G).ncard * V(G).ncard + V(G).ncard ^ 2 * Nat.log 2 V(G).ncard) ∧
        s'.real "k" = minCut G c ∧ IsMinimumCapacityCut G c (s'.markedEdges G) ∧
          (Connected G → ∃ R c', IsMerging G c R c' ∧
            ∃ i F, Mincut (G.restrict R) c' i (s'.real "k") F ∧ s'.markedEdges G =
              {e | ∃ e' ∈ F, ∃ x y, G.IsLink e x y ∧ G.IsLink e' x y}) := by
  sorry

/-- **Section 5** (`sec5:merge.time`). The merging of the parallel edges of a network "requires
`O(|E|)` time". The bound here is `O(|V| + |E|)`, which is the same for a graph without isolated
node. The array `F` marks the edges that remain, and `w` holds their capacities. -/
theorem merge_time : ∃ (P : Program) (C : ℕ), ∀ (G : Graph ℕ ℕ) (c : ℕ → ℝ), IsNetwork G c →
    ∀ s : Memory, s.HoldsNetwork G c → ∃ t s', Runs P s t s' ∧
      t ≤ C * (V(G).ncard + E(G).ncard) ∧
        IsMerging G c (s'.markedEdges G) (s'.realArray "w") := by
  sorry

/-- **Section 5** (`sec5:integer.time`). For a network `N` with integer capacities, TESTEC applied to
the multigraph `G(N)` finds `c(N)` in `O((∑ c(e))|V|)` time. The input is a copy `G'` of `G(N)`, whose
edges are numbered by `ι`. -/
theorem integer_time : ∃ (P : Program) (C : ℕ), ∀ (G : Graph ℕ ℕ) (c : ℕ → ℕ), IsMultigraph G →
    (∀ e ∈ E(G), 0 < c e) → ∀ (G' : Graph ℕ ℕ) (ι : ℕ → ℕ × ℕ), V(G') = V(G) →
      Set.BijOn ι E(G') E(expand G c) →
        (∀ i ∈ E(G'), ∀ x y, G'.IsLink i x y ↔ (expand G c).IsLink (ι i) x y) →
          ∀ s : Memory, s.HoldsGraph G' → ∃ t s', Runs P s t s' ∧
            t ≤ C * ((∑ᶠ e ∈ E(G), c e) * V(G).ncard + 1) ∧
              (s'.nat "k" : ℝ) = minCut G (fun e => c e) := by
  sorry

/-- **Corollary 5.1** (`cor:5.1`). The `λ(G)` of a multigraph `G = (V, E)` can be determined in
`O(|E| + min {λ(G)|V|², p|V| + |V|² log |V|})` time. The program also returns a minimum cut. -/
theorem corollary5_1 : ∃ (P : Program) (C : ℕ), ∀ G : Graph ℕ ℕ, IsMultigraph G →
    ∀ s : Memory, s.HoldsGraph G → ∃ t s', Runs P s t s' ∧
      t ≤ C * (E(G).ncard + min (edgeConnectivity G * V(G).ncard ^ 2)
        (adjacentPairs G * V(G).ncard + V(G).ncard ^ 2 * Nat.log 2 V(G).ncard) + 1) ∧
        s'.nat "k" = edgeConnectivity G ∧ IsMinimumCut G (s'.markedEdges G) := by
  sorry

/-- **Section 1** (`sec1:test`). Whether a multigraph `G = (V, E)` is `k`-edge-connected can be tested
in `O(|E| + min {k|V|², p|V| + |V|² log |V|})` time, for `k ≥ 1`. -/
theorem test_time : ∃ (P : Program) (C : ℕ), ∀ (G : Graph ℕ ℕ) (k : ℕ), IsMultigraph G →
    0 < k → ∀ s : Memory, s.HoldsGraph G → s.nat "k" = k → ∃ t s', Runs P s t s' ∧
      t ≤ C * (E(G).ncard + min (k * V(G).ncard ^ 2)
        (adjacentPairs G * V(G).ncard + V(G).ncard ^ 2 * Nat.log 2 V(G).ncard)) ∧
        (s'.nat "answer" = 1 ↔ IsEdgeConnected G k) := by
  sorry

end Nagamochi1992
