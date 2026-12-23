module

public import Nagamochi1992.Programs.Lists
public import Nagamochi1992.Programs.PartialScan

/-! # FOREST in linear time -/

@[expose] public section

namespace Nagamochi1992.Programs

open Graph

/-- `forest` computes the labels of a scan of the current graph with unit weights in time
`O(|V| + |E|)`, and `comps` is at most `1` if and only if the graph is connected. -/
theorem forest_spec : ∃ C : ℕ, ∀ (s : Memory) (H : Graph ℕ ℕ), IsMultigraph H → Current s H →
    Within forest s (C * (V(H).ncard + E(H).ncard)) fun s' =>
      (∃ l, IsScan H (fun _ => 1) l (s'.natArray "q")) ∧ (s'.nat "comps" ≤ 1 ↔ Connected H) := by
  sorry

end Nagamochi1992.Programs
