module

public import Nagamochi1992.Figures
public import Nagamochi1992.Machine.Basic
public import Nagamochi1992.RunningTimes

/-! # Nagamochi, Ibaraki 1992: the proofs of the statements of record

Each theorem of `Nagamochi1992.Challenge`, restated word for word in the namespace
`Nagamochi1992Challenge` and proved from the library, of which this module is the entry point. -/

@[expose] public section

open Nagamochi1992

namespace Nagamochi1992Challenge

open Graph

/-! ### The definitions and known facts -/

/-- **(2.1)**. `G` is `k`-edge-connected if and only if `|E(X)| ≥ k` for all `X ⊆ V` with
`X ≠ ∅, V`. -/
theorem equation2_1 {α β : Type*} {G : Graph α β} (hG : IsMultigraph G) (k : ℕ) :
    IsEdgeConnected G k ↔
      ∀ X ⊆ V(G), X.Nonempty → X ≠ V(G) → k ≤ (G.edgeCut X).ncard :=
  Nagamochi1992.equation2_1 hG k

/-- The max-flow min-cut theorem: the maximum flow value between two nodes of an undirected network
is the least capacity of a set of edges whose removal disconnects them. -/
theorem maxFlow_eq_minCut {α β : Type*} {G : Graph α β} {c : β → ℝ} (hN : IsNetwork G c) {x y : α}
    (hx : x ∈ V(G)) (hy : y ∈ V(G)) (hxy : x ≠ y) :
    maxFlow G c x y = sInf (capacity c '' {F | F ⊆ E(G) ∧ ¬ Joined (G.deleteEdges F) x y}) := by
  obtain ⟨h, -⟩ := maxFlow_eq_localMinCut hN hx hy hxy
  exact h

/-- The machine is deterministic. -/
theorem runs_unique {P : Program} {s s₁ s₂ : Memory} {t₁ t₂ : ℕ} (h₁ : Runs P s t₁ s₁)
    (h₂ : Runs P s t₂ s₂) : t₁ = t₂ ∧ s₁ = s₂ :=
  Nagamochi1992.runs_unique h₁ h₂

/-! ### Multigraphs -/

/-- A connected graph has a sequence of contractions as in Lemma 4.2. -/
theorem exists_isContractionSequence {α β : Type*} {G : Graph α β} (hG : IsMultigraph G)
    (hc : Connected G) : ∃ H, IsContractionSequence G H :=
  Nagamochi1992.exists_isContractionSequence hG hc

/-- **Lemma 4.2**. `λ(G) = min {δ(G^1), δ(G^2), …, δ(G^{|V|-1})}`. -/
theorem lemma4_2 {α β : Type*} {G : Graph α β} (hG : IsMultigraph G) {H : ℕ → Graph α β}
    (hH : IsContractionSequence G H) :
    IsLeast ((fun j => minDegree (H j)) '' Set.Icc 1 (V(G).ncard - 1)) (edgeConnectivity G) :=
  Nagamochi1992.lemma4_2 hG hH

/-- **Theorem 4.1**. `λ(G)` and a minimum cut `F ⊆ E` of a multigraph `G = (V, E)` can be found by
TESTEC in `O(|E||V|)` time. -/
theorem theorem4_1 : ∃ (P : Program) (C : ℕ), ∀ G : Graph ℕ ℕ, IsMultigraph G →
    ∀ s : Memory, s.HoldsGraph G → ∃ t s', Runs P s t s' ∧
      t ≤ C * (E(G).ncard * V(G).ncard + 1) ∧ s'.nat "k" = edgeConnectivity G ∧
        IsMinimumCut G (s'.markedEdges G) ∧
          (Connected G → ∃ i, Testec G i (s'.nat "k") (s'.markedEdges G)) :=
  Nagamochi1992.theorem4_1

/-- **Corollary 4.1 (1)**. Given `k > 0`, checking `λ(G) ≥ k` can be computed in `O(|E| + k|V|²)`
time; if `λ(G) ≤ k`, then a minimum cut can be constructed in the same time. -/
theorem corollary4_1_1 : ∃ (P : Program) (C : ℕ), ∀ (G : Graph ℕ ℕ) (k : ℕ), IsMultigraph G →
    0 < k → ∀ s : Memory, s.HoldsGraph G → s.nat "k" = k → ∃ t s', Runs P s t s' ∧
      t ≤ C * (E(G).ncard + k * V(G).ncard ^ 2) ∧
        (s'.nat "answer" = 1 ↔ k ≤ edgeConnectivity G) ∧
          (edgeConnectivity G ≤ k → IsMinimumCut G (s'.markedEdges G)) :=
  Nagamochi1992.corollary4_1_1

/-- **Corollary 4.1 (2)**. `λ(G)` and a minimum cut `F ⊆ E` of `G` can be computed in
`O(|E| + λ(G)|V|²)` time. -/
theorem corollary4_1_2 : ∃ (P : Program) (C : ℕ), ∀ G : Graph ℕ ℕ, IsMultigraph G →
    ∀ s : Memory, s.HoldsGraph G → ∃ t s', Runs P s t s' ∧
      t ≤ C * (E(G).ncard + edgeConnectivity G * V(G).ncard ^ 2 + 1) ∧
        s'.nat "k" = edgeConnectivity G ∧ IsMinimumCut G (s'.markedEdges G) :=
  Nagamochi1992.corollary4_1_2

/-! ### Networks -/

/-- **Lemma 5.1 (1)**. There exists an edge `e ∈ E` with `q(e) ≥ δ(N)`, if `G` has an edge. -/
theorem lemma5_1_1 {α β : Type*} {G : Graph α β} {c : β → ℝ} (hN : IsNetwork G c)
    (hE : E(G).Nonempty) {l : List α} {q : β → ℝ} (h : Capforest G c l q) :
    ∃ e ∈ E(G), minCapacityDegree G c ≤ q e :=
  Nagamochi1992.lemma5_1_1 hN hE h

/-- **Lemma 5.1 (2)**. `f(u, v; N) ≥ q(e)` for any `e = (u, v) ∈ E`. -/
theorem lemma5_1_2 {α β : Type*} {G : Graph α β} {c : β → ℝ} (hN : IsNetwork G c) {l : List α}
    {q : β → ℝ} (h : Capforest G c l q) {e : β} {u v : α} (huv : G.IsLink e u v) :
    q e ≤ maxFlow G c u v :=
  Nagamochi1992.lemma5_1_2 hN h huv

/-- A connected network has a sequence of contractions as in Lemma 5.3. -/
theorem exists_isNetworkContractionSequence {α β : Type*} {G : Graph α β} {c : β → ℝ}
    (hN : IsNetwork G c) (hc : Connected G) : ∃ H, IsNetworkContractionSequence G c H :=
  Nagamochi1992.exists_isNetworkContractionSequence hN hc

/-- **Lemma 5.3**. `c(N) = min {δ(N^1), δ(N^2), …, δ(N^{|V|-1})}`. -/
theorem lemma5_3 {α β : Type*} {G : Graph α β} {c : β → ℝ} (hN : IsNetwork G c)
    {H : ℕ → Graph α β} (hH : IsNetworkContractionSequence G c H) :
    IsLeast ((fun j => minCapacityDegree (H j) c) '' Set.Icc 1 (V(G).ncard - 1)) (minCut G c) :=
  Nagamochi1992.lemma5_3 hN hH

/-- **Theorem 5.1**. A minimum cut `F` of a network `N = (G, c)` and its value `c(N)` can be computed
by MINCUT in `O(|E| + p|V| + |V|² log |V|)` time, where `p` is the number of pairs of nodes between
which `G` has an edge. The time is also `O(|E||V| + |V|² log |V|)`: the theorem says so for a simple
graph, where `p = |E|`, and the abstract for every network. -/
theorem theorem5_1 : ∃ (P : Program) (C : ℕ), ∀ (G : Graph ℕ ℕ) (c : ℕ → ℝ), IsNetwork G c →
    ∀ s : Memory, s.HoldsNetwork G c → ∃ t s', Runs P s t s' ∧
      t ≤ C * (E(G).ncard + adjacentPairs G * V(G).ncard +
        V(G).ncard ^ 2 * Nat.log 2 V(G).ncard) ∧
      t ≤ C * (E(G).ncard * V(G).ncard + V(G).ncard ^ 2 * Nat.log 2 V(G).ncard) ∧
        s'.real "k" = minCut G c ∧ IsMinimumCapacityCut G c (s'.markedEdges G) ∧
          (Connected G → ∃ R c', IsMerging G c R c' ∧
            ∃ i F, Mincut (G.restrict R) c' i (s'.real "k") F ∧ s'.markedEdges G =
              {e | ∃ e' ∈ F, ∃ x y, G.IsLink e x y ∧ G.IsLink e' x y}) :=
  Nagamochi1992.theorem5_1

/-- **Corollary 5.1**. The `λ(G)` of a multigraph `G = (V, E)` can be determined in
`O(|E| + min {λ(G)|V|², p|V| + |V|² log |V|})` time. -/
theorem corollary5_1 : ∃ (P : Program) (C : ℕ), ∀ G : Graph ℕ ℕ, IsMultigraph G →
    ∀ s : Memory, s.HoldsGraph G → ∃ t s', Runs P s t s' ∧
      t ≤ C * (E(G).ncard + min (edgeConnectivity G * V(G).ncard ^ 2)
        (adjacentPairs G * V(G).ncard + V(G).ncard ^ 2 * Nat.log 2 V(G).ncard) + 1) ∧
        s'.nat "k" = edgeConnectivity G := by
  obtain ⟨P, C, h⟩ := Nagamochi1992.corollary5_1
  refine ⟨P, C, fun G hG s hs => ?_⟩
  obtain ⟨t, s', hrun, ht, hk, -⟩ := h G hG s hs
  exact ⟨t, s', hrun, ht, hk⟩

end Nagamochi1992Challenge
