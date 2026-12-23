module

public import Nagamochi1992.External.NagamochiIbaraki1992Sparse.Forests
public import Nagamochi1992.Section2

/-! # Section 3: partitions into maximal spanning forests -/

@[expose] public section

namespace Nagamochi1992

open Graph

variable {α β : Type*} {G : Graph α β}

/-- **Lemma 3.1** (`lem:3.1`), with its display **(3.1)** (`eq:3.1`).
`λ(x, y; G_i) ≥ min {λ(x, y; G), i}` for all `x, y ∈ V` with `x ≠ y`. This is [8, Lemma 2.1]. -/
theorem lemma3_1 (hG : IsMultigraph G) {E : ℕ → Set β} (hE : IsForestPartition G E) (i : ℕ)
    {x y : α} (hx : x ∈ V(G)) (hy : y ∈ V(G)) (hxy : x ≠ y) :
    min (localConnectivity G x y) i ≤ localConnectivity (prefixGraph G E i) x y :=
  External.NagamochiIbaraki1992Sparse.lemma2_1 hG hE i hx hy hxy

end Nagamochi1992
