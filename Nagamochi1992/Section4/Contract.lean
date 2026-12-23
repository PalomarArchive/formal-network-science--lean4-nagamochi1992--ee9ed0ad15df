module

public import Nagamochi1992.Cuts

/-! # The graph `G / {x, y}`

The nodes, the edges and the cuts of the graph obtained by contracting two nodes `x` and `y`. The
new node keeps the name `x`, so that the nodes of `G / {x, y}` are those of `G` other than `y`. The
edges that leave a set `X` of nodes of `G / {x, y}` are the edges of `G` that leave `X`, if `x ∉ X`,
or `X ∪ {y}`, if `x ∈ X`. -/

@[expose] public section

namespace Nagamochi1992

open Graph Set

variable {α β : Type*} {G : Graph α β} {F : Set β} {X : Set α} {x y u v : α} {e : β}

/-! ### Nodes and edges -/

open scoped Classical in
/-- The node of `G / {x, y}` that the node `z` of `G` becomes: `x` for `y`, and `z` itself for the
other nodes. -/
noncomputable def contractNode (x y z : α) : α := if z = y then x else z

@[simp]
theorem contractNode_right (x y : α) : contractNode x y y = x := ite_eq_left rfl

@[simp]
theorem contractNode_left (x y : α) : contractNode x y x = x := by
  unfold contractNode; split <;> rfl

theorem contractNode_of_ne {z : α} (hz : z ≠ y) : contractNode x y z = z := ite_eq_right hz

theorem contractNode_ne (hxy : x ≠ y) (z : α) : contractNode x y z ≠ y := by
  unfold contractNode; split <;> assumption

theorem contractNode_mem (hx : x ∈ V(G)) {z : α} (hz : z ∈ V(G)) : contractNode x y z ∈ V(G) := by
  unfold contractNode; split <;> assumption

/-- If an edge joins `x` and `y`, then both of its ends become `x`. -/
theorem contractNode_eq_of_isLink (h : G.IsLink e x y) (huv : G.IsLink e u v) :
    contractNode x y u = x ∧ contractNode x y v = x := by
  rcases h.eq_and_eq_or_eq_and_eq huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

theorem contract_isLink : (contract G x y).IsLink e u v ↔ ¬ G.IsLink e x y ∧
    ∃ u' v', G.IsLink e u' v' ∧ contractNode x y u' = u ∧ contractNode x y v' = v := by
  rw [contract, deleteEdges_isLink, and_comm]
  rfl

/-- An edge of `G` that does not join `x` and `y` joins in `G / {x, y}` the nodes that its ends
become. -/
theorem isLink_contract (h : G.IsLink e u v) (he : ¬ G.IsLink e x y) :
    (contract G x y).IsLink e (contractNode x y u) (contractNode x y v) :=
  contract_isLink.2 ⟨he, u, v, h, rfl, rfl⟩

theorem vertexSet_contract (hx : x ∈ V(G)) (hxy : x ≠ y) : V(contract G x y) = V(G) \ {y} := by
  have h : V(contract G x y) = contractNode x y '' V(G) := rfl
  rw [h]
  ext z
  simp only [mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨contractNode_mem hx hw, contractNode_ne hxy w⟩
  · rintro ⟨hz, hzy⟩
    exact ⟨z, hz, contractNode_of_ne hzy⟩

theorem edgeSet_contract : E(contract G x y) = E(G) \ {e | G.IsLink e x y} := by
  rw [contract, edgeSet_deleteEdges, edgeSet_map]

theorem edgeSet_contract_subset : E(contract G x y) ⊆ E(G) := by
  rw [edgeSet_contract]
  exact Set.sdiff_subset

theorem mem_vertexSet_contract_left (hx : x ∈ V(G)) (hxy : x ≠ y) : x ∈ V(contract G x y) := by
  rw [vertexSet_contract hx hxy]
  exact ⟨hx, hxy⟩

theorem contractNode_mem_contract (hx : x ∈ V(G)) (hxy : x ≠ y) {z : α} (hz : z ∈ V(G)) :
    contractNode x y z ∈ V(contract G x y) := by
  rw [vertexSet_contract hx hxy]
  exact ⟨contractNode_mem hx hz, contractNode_ne hxy z⟩

theorem ncard_vertexSet_contract (hx : x ∈ V(G)) (hy : y ∈ V(G)) (hxy : x ≠ y) :
    V(contract G x y).ncard = V(G).ncard - 1 := by
  rw [vertexSet_contract hx hxy, Set.ncard_sdiff_singleton_of_mem hy]

/-- The contraction of two nodes of a graph with at least three nodes is a graph of the paper. -/
theorem isMultigraph_contract_of_three_le (hG : IsMultigraph G) (h3 : 3 ≤ V(G).ncard)
    (hx : x ∈ V(G)) (hy : y ∈ V(G)) (hxy : x ≠ y) : IsMultigraph (contract G x y) where
  finite_vertexSet := by
    rw [vertexSet_contract hx hxy]
    exact hG.finite_vertexSet.sdiff
  finite_edgeSet := hG.finite_edgeSet.subset edgeSet_contract_subset
  not_isLink_self e z h := by
    obtain ⟨he, u, v, huv, hu, hv⟩ := contract_isLink.1 h
    by_cases huy : u = y
    · subst huy
      rw [contractNode_right] at hu
      subst hu
      by_cases hvu : v = u
      · exact hG.not_isLink_self e u (hvu ▸ huv)
      · rw [contractNode_of_ne hvu] at hv
        exact he (hv ▸ huv.symm)
    · rw [contractNode_of_ne huy] at hu
      subst hu
      by_cases hvy : v = y
      · subst hvy
        rw [contractNode_right] at hv
        exact he (hv ▸ huv)
      · rw [contractNode_of_ne hvy] at hv
        exact hG.not_isLink_self e u (hv ▸ huv)
  two_le_ncard := by
    rw [ncard_vertexSet_contract hx hy hxy]
    omega

/-! ### Cuts -/

/-- The edges that leave a set `X` of nodes in `G / {x, y}` are those that leave in `G` the set of
the nodes that become nodes of `X`. -/
theorem edgeCut_contract (G : Graph α β) (x y : α) (X : Set α) :
    (contract G x y).edgeCut X = G.edgeCut (contractNode x y ⁻¹' X) := by
  ext e
  constructor
  · intro h
    obtain ⟨_, _, h, hu, hv⟩ := mem_edgeCut_iff.1 h
    obtain ⟨-, u, v, huv, rfl, rfl⟩ := contract_isLink.1 h
    exact mem_edgeCut_iff.2 ⟨u, v, huv, hu, hv⟩
  · intro h
    obtain ⟨u, v, huv, hu, hv⟩ := mem_edgeCut_iff.1 h
    refine mem_edgeCut_iff.2 ⟨_, _, isLink_contract huv fun he => ?_, hu, hv⟩
    obtain ⟨hu', hv'⟩ := contractNode_eq_of_isLink he huv
    rw [Set.mem_preimage, hu'] at hu
    rw [Set.mem_preimage, hv'] at hv
    exact hv hu

theorem contractNode_preimage_of_notMem (hxX : x ∉ X) (hyX : y ∉ X) :
    contractNode x y ⁻¹' X = X := by
  ext z
  rw [Set.mem_preimage]
  by_cases hz : z = y
  · subst hz
    simp [hxX, hyX]
  · rw [contractNode_of_ne hz]

theorem contractNode_preimage_of_mem (hxX : x ∈ X) : contractNode x y ⁻¹' X = insert y X := by
  ext z
  rw [Set.mem_preimage, Set.mem_insert_iff]
  by_cases hz : z = y
  · subst hz
    simp [hxX]
  · simp [contractNode_of_ne hz, hz]

/-- For a set `X` that contains neither `x` nor `y`, the set `E(X)` is the same in `G` and in
`G / {x, y}`. -/
theorem edgeCut_contract_of_notMem (hxX : x ∉ X) (hyX : y ∉ X) :
    (contract G x y).edgeCut X = G.edgeCut X := by
  rw [edgeCut_contract, contractNode_preimage_of_notMem hxX hyX]

/-- For a set `X` that contains the new node, the set `E(X)` in `G / {x, y}` is `E(X ∪ {y})` in
`G`. -/
theorem edgeCut_contract_of_mem (hxX : x ∈ X) :
    (contract G x y).edgeCut X = G.edgeCut (insert y X) := by
  rw [edgeCut_contract, contractNode_preimage_of_mem hxX]

/-- A set `X` of nodes of `G`, neither empty nor full, that does not separate `x` and `y` gives such
a set in `G / {x, y}` with the same edges between it and its complement. As `X` and `V - X` are
symmetric, `X` can be supposed to contain neither `x` nor `y`. -/
theorem exists_edgeCut_contract_eq (hx : x ∈ V(G)) (hy : y ∈ V(G)) (hxy : x ≠ y) (hX : X ⊆ V(G))
    (hne : X.Nonempty) (hV : X ≠ V(G)) (hsep : x ∈ X ↔ y ∈ X) :
    ∃ X' ⊆ V(contract G x y), X'.Nonempty ∧ X' ≠ V(contract G x y) ∧
      (contract G x y).edgeCut X' = G.edgeCut X := by
  wlog hxX : x ∉ X generalizing X
  · rw [not_not] at hxX
    obtain ⟨w, hwV, hwX⟩ := Set.exists_of_ssubset (hX.ssubset_of_ne hV)
    obtain ⟨X', h, h', h'', h'''⟩ := this (X := V(G) \ X) Set.sdiff_subset ⟨w, hwV, hwX⟩
      (fun h => (h.symm ▸ hx : x ∈ V(G) \ X).2 hxX) (by simp [hx, hy, hsep]) (fun h => h.2 hxX)
    exact ⟨X', h, h', h'', h'''.trans edgeCut_vertexSet_diff⟩
  · have hyX : y ∉ X := fun h => hxX (hsep.2 h)
    refine ⟨X, ?_, hne, ?_, edgeCut_contract_of_notMem hxX hyX⟩
    · rw [vertexSet_contract hx hxy]
      exact fun z hz => ⟨hX hz, fun h => hyX (h ▸ hz)⟩
    · exact fun h => hxX (h ▸ mem_vertexSet_contract_left hx hxy)

/-! ### Connection -/

/-- Removing edges and contracting two nodes can be done in either order. -/
theorem deleteEdges_contract (G : Graph α β) (x y : α) (F : Set β) :
    (contract G x y).deleteEdges F = contract (G.deleteEdges F) x y := by
  refine Graph.ext rfl fun e u v => ?_
  simp only [deleteEdges_isLink, contract_isLink]
  constructor
  · rintro ⟨⟨h, u', v', huv, hu, hv⟩, heF⟩
    exact ⟨fun h' => h h'.1, u', v', ⟨huv, heF⟩, hu, hv⟩
  · rintro ⟨h, u', v', ⟨huv, heF⟩, hu, hv⟩
    exact ⟨⟨fun h' => h ⟨h', heF⟩, u', v', huv, hu, hv⟩, heF⟩

/-- Nodes that are connected in `G` become nodes that are connected in `G / {x, y}`. -/
theorem joined_contract (h : Joined G u v) :
    Joined (contract G x y) (contractNode x y u) (contractNode x y v) := by
  induction h with
  | refl => exact .refl _
  | @tail b c _ h ih =>
    obtain ⟨e, he⟩ := h
    refine ih.trans ?_
    by_cases hxy : G.IsLink e x y
    · obtain ⟨hb, hc⟩ := contractNode_eq_of_isLink hxy he
      rw [hb, hc]
    · exact .of_isLink (isLink_contract he hxy)

/-- The contraction of two nodes keeps a connected graph connected. -/
theorem connected_contract (hx : x ∈ V(G)) (hxy : x ≠ y) (h : Connected G) :
    Connected (contract G x y) := by
  intro u hu v hv
  rw [vertexSet_contract hx hxy] at hu hv
  have := joined_contract (x := x) (y := y) (h u hu.1 v hv.1)
  rwa [contractNode_of_ne hu.2, contractNode_of_ne hv.2] at this

/-- A cut of `G / {x, y}` is a cut of `G`. -/
theorem isCut_of_contract (hx : x ∈ V(G)) (hxy : x ≠ y) (h : IsCut (contract G x y) F) :
    IsCut G F := by
  refine ⟨h.1.trans edgeSet_contract_subset, fun hc => h.2 ?_⟩
  rw [deleteEdges_contract]
  exact connected_contract (by simpa using hx) hxy hc

end Nagamochi1992
