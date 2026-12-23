module

public import Nagamochi1992.Section5.Mincut
public import Nagamochi1992.Programs.Lists

/-! # Preparations and results of the programs -/

@[expose] public section

namespace Nagamochi1992.Programs

open Graph

variable {s : Memory} {G : Graph ℕ ℕ}

/-- `loadGraph` makes the input the current graph, in time `O(|V| + |E|)`. -/
theorem loadGraph_spec : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ), IsMultigraph G → s.HoldsGraph G →
    Within loadGraph s (C * (V(G).ncard + E(G).ncard)) fun s' => Current s' G := by
  sorry

/-- `markCut` marks the edges between the nodes marked by `side` and the others, in time
`O(|E| + 1)`. -/
theorem markCut_spec : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ), IsMultigraph G → s.HoldsGraph G →
    SideIsBinary s → Within markCut s (C * (E(G).ncard + 1)) fun s' =>
      s'.markedEdges G = G.edgeCut (markedSide s) ∧
        ∀ e ∈ E(G), s'.natArray "F" e = 0 ∨ s'.natArray "F" e = 1 := by
  sorry

/-- `disconnected` returns the edge-connectivity and a minimum cut of a disconnected graph, in time
`O(|E| + 1)`. -/
theorem disconnected_spec : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ), IsMultigraph G →
    s.HoldsGraph G → ¬ Connected G → Within disconnected s (C * (E(G).ncard + 1)) fun s' =>
      s'.nat "k" = edgeConnectivity G ∧ IsMinimumCut G (s'.markedEdges G) := by
  sorry

/-- A graph with `|E| < |V| - 1` is disconnected. -/
theorem not_connected_of_card_lt (hG : IsMultigraph G) (h : E(G).ncard + 1 < V(G).ncard) :
    ¬ Connected G := by
  sorry

/-- The lists of the edges of each label: for `i ≤ |E|`, that of the edges `e` with `q e = i` starts
at `lhead[i]`. -/
def HasClasses (s : Memory) (G : Graph ℕ ℕ) (q : ℕ → ℕ) : Prop :=
  ∀ i ≤ E(G).ncard, ∃ l : List ℕ, Chain (s.natArray "lnext") (s.natArray "lhead" i) l ∧ l.Nodup ∧
    ∀ e, e ∈ l ↔ e ∈ E(G) ∧ q e = i

/-- `buildClasses` makes the lists of the edges of each label, in time `O(|E| + 1)`. -/
theorem buildClasses_spec : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ), IsMultigraph G →
    s.HoldsGraph G → (∀ e ∈ E(G), s.natArray "q" e ≤ E(G).ncard) →
      Within buildClasses s (C * (E(G).ncard + 1)) fun s' => HasClasses s' G (s.natArray "q") := by
  sorry

/-- `loadPrefix` makes `G_K = (V, E_1 ∪ ⋯ ∪ E_K)` the current graph, in time `O(K|V|)`, where the sets
`E_i` are those returned by FOREST. -/
theorem loadPrefix_spec : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ) (l : List ℕ) (q : ℕ → ℕ),
    IsMultigraph G → s.HoldsGraph G → Forest G l (fun i => {e ∈ E(G) | q e = i}) →
      HasClasses s G q → 1 ≤ s.nat "K" →
        Within loadPrefix s (C * (s.nat "K" * V(G).ncard)) fun s' =>
          Current s' (prefixGraph G (fun i => {e ∈ E(G) | q e = i}) (s.nat "K")) := by
  sorry

/-- `doubleBound` doubles the register `K`, in time `O(K)`. -/
theorem doubleBound_spec (s : Memory) : Within doubleBound s (3 * s.nat "K" + 2) fun s' =>
    s'.nat "K" = 2 * s.nat "K" := by
  sorry

/-- `mergeEdges` merges the parallel edges of the input, in time `O(|V| + |E|)`: the current graph
keeps one edge of each nonempty set `E_uv`, with the sum of their capacities. -/
theorem mergeEdges_spec : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ) (c : ℕ → ℝ), IsNetwork G c →
    s.HoldsNetwork G c → Within mergeEdges s (C * (V(G).ncard + E(G).ncard)) fun s' =>
      ∃ R, IsMerging G c R (s'.realArray "w") ∧ Current s' (G.restrict R) := by
  sorry

/-- `threshold` computes `T = ⌊p/n⌋ + ⌊log₂ n⌋ + 1` in time `O(p + n)`, where `p` is the number of
edges of the current graph. -/
theorem threshold_spec : ∃ C : ℕ, ∀ s : Memory, 2 ≤ s.nat "n" →
    Within threshold s (C * (s.nat "M" + s.nat "n")) fun s' =>
      s'.nat "T" = s.nat "M" / s.nat "n" + Nat.log 2 (s.nat "n") + 1 := by
  sorry

/-- `countCut` counts the marked edges, in time `O(|E| + 1)`. -/
theorem countCut_spec : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ), IsMultigraph G → s.HoldsGraph G →
    (∀ e ∈ E(G), s.natArray "F" e = 0 ∨ s.natArray "F" e = 1) →
      Within countCut s (C * (E(G).ncard + 1)) fun s' => s'.nat "k" = (s.markedEdges G).ncard := by
  sorry

/-- `unitCapacities` gives the capacity `1` to each edge, in time `O(|E| + 1)`. -/
theorem unitCapacities_spec : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ), IsMultigraph G →
    s.HoldsGraph G → Within unitCapacities s (C * (E(G).ncard + 1)) fun s' =>
      s'.HoldsNetwork G fun _ => 1 := by
  sorry

/-- The input is kept by a program that does not write it. -/
theorem holdsGraph_frame {s' : Memory} {P : Program} (h : s.HoldsGraph G) (hf : Frame P s s')
    (hn : "n" ∉ P.natWrites) (hm : "m" ∉ P.natWrites) (hu : "u" ∉ P.natArrayWrites)
    (hv : "v" ∉ P.natArrayWrites) : s'.HoldsGraph G :=
  ⟨by rw [hf.nat _ hn]; exact h.vertexSet_eq, by rw [hf.nat _ hm]; exact h.edgeSet_eq,
    by rw [hf.natArray _ hu, hf.natArray _ hv]; exact h.isLink⟩

end Nagamochi1992.Programs
