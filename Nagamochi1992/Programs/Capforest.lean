module

public import Nagamochi1992.External.FredmanTarjan1984.PriorityQueue
public import Nagamochi1992.Programs.Lists
public import Nagamochi1992.Programs.PartialScan

/-! # CAPFOREST with a priority queue -/

@[expose] public section

namespace Nagamochi1992.Programs

open Graph

/-- `capforest` computes the labels of a scan of the current graph with the capacities `w`, in time
`O(|E| + |V| log |V|)`. -/
theorem capforest_spec : ∃ C : ℕ, ∀ (s : Memory) (H : Graph ℕ ℕ),
    IsNetwork H (s.realArray "w") → Current s H →
      Within capforest s (C * (E(H).ncard + V(H).ncard * Nat.log 2 V(H).ncard)) fun s' =>
        ∃ l, IsScan H (s.realArray "w") l (s'.realArray "q") := by
  sorry

end Nagamochi1992.Programs
