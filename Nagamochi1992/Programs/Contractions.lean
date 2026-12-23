module

public import Nagamochi1992.Section5.Mincut
public import Nagamochi1992.Programs.Capforest
public import Nagamochi1992.Programs.Forest

/-! # TESTEC and MINCUT -/

@[expose] public section

namespace Nagamochi1992.Programs

open Graph

/-- `testec` computes the edge-connectivity `k` and a minimum cut of the current graph `H`, whose
nodes are those of the input, in time `O(|V|(|V| + |E|))`. The minimum cut is formed by the edges
between the nodes marked by `side` and the others. If `H` is connected, this is a conclusion of
TESTEC. -/
theorem testec_spec : ∃ C : ℕ, ∀ (s : Memory) (H : Graph ℕ ℕ), IsMultigraph H → Current s H →
    V(H) = {x | x < s.nat "n"} →
      Within testec s (C * (V(H).ncard * (V(H).ncard + E(H).ncard))) fun s' =>
        s'.nat "k" = edgeConnectivity H ∧ SideIsBinary s' ∧ (markedSide s').Nonempty ∧
          markedSide s' ≠ V(H) ∧ IsMinimumCut H (H.edgeCut (markedSide s')) ∧
            (Connected H → ∃ i, Testec H i (s'.nat "k") (H.edgeCut (markedSide s'))) := by
  sorry

/-- `mincut` computes the value `k` of a minimum cut and a minimum cut of the current network
`(H, w)`, in time `O(|V|(|E| + |V| log |V|))`, as `testec` does for a multigraph. -/
theorem mincut_spec : ∃ C : ℕ, ∀ (s : Memory) (H : Graph ℕ ℕ), IsNetwork H (s.realArray "w") →
    Current s H → V(H) = {x | x < s.nat "n"} →
      Within mincut s (C * (V(H).ncard * (E(H).ncard + V(H).ncard * Nat.log 2 V(H).ncard)))
        fun s' => s'.real "k" = minCut H (s.realArray "w") ∧ SideIsBinary s' ∧
          (markedSide s').Nonempty ∧ markedSide s' ≠ V(H) ∧
            IsMinimumCapacityCut H (s.realArray "w") (H.edgeCut (markedSide s')) ∧
              (Connected H → ∃ i,
                Mincut H (s.realArray "w") i (s'.real "k") (H.edgeCut (markedSide s'))) := by
  sorry

end Nagamochi1992.Programs
