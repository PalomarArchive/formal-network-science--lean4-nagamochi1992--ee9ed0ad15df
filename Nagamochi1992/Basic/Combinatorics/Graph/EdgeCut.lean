module

public import Mathlib.Combinatorics.Graph.Connected.EdgeCut
public import Mathlib.Combinatorics.Graph.Delete

/-! # Edge cuts of a graph: deleted edges, and sets with elements that are not vertices -/

public section

namespace Graph

variable {α β : Type*} {G : Graph α β} {F : Set β} {S : Set α}

theorem edgeCut_deleteEdges : (G.deleteEdges F).edgeCut S = G.edgeCut S \ F := by
  ext e
  simp only [mem_edgeCut_iff, deleteEdges_isLink, Set.mem_sdiff]
  tauto

/-- The edge cut of a set depends only on the vertices of the graph in this set. -/
theorem edgeCut_vertexSet_inter (G : Graph α β) (S : Set α) :
    G.edgeCut (V(G) ∩ S) = G.edgeCut S := by
  ext e
  simp only [mem_edgeCut_iff, Set.mem_inter_iff]
  constructor
  · rintro ⟨u, v, h, hu, hv⟩
    exact ⟨u, v, h, hu.2, fun hvS => hv ⟨h.right_mem, hvS⟩⟩
  · rintro ⟨u, v, h, hu, hv⟩
    exact ⟨u, v, h, ⟨h.left_mem, hu⟩, fun hvS => hv hvS.2⟩

end Graph
