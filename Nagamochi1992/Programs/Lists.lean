module

public import Nagamochi1992.Machine.Loops
public import Nagamochi1992.Programs.Representation

/-! # The lists of incident edges -/

@[expose] public section

namespace Nagamochi1992.Programs

open Graph

/-- `buildLists` makes the lists of the edges incident to the nodes of the current graph, in time
`O(|V| + |E|)`. -/
theorem buildLists_spec : ∃ C : ℕ, ∀ (s : Memory) (H : Graph ℕ ℕ), IsMultigraph H → Current s H →
    Within buildLists s (C * (V(H).ncard + E(H).ncard)) fun s' => ∃ adj, HasLists s' H adj := by
  sorry

end Nagamochi1992.Programs
