module

public import Nagamochi1992.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Connection and separation in a multigraph

Basic facts on `Joined`, on the sets of edges that separate two nodes, and on capacities. A set `F`
of edges separates `x` from `y` if and only if it contains all the edges between some set of nodes
that contains `x` and not `y` and its complement. -/

@[expose] public section

namespace Nagamochi1992

open Graph Set

variable {α β : Type*} {G H : Graph α β} {F F' : Set β} {X : Set α} {x y z : α} {e : β}

/-! ### Connection -/

@[refl]
theorem Joined.refl (x : α) : Joined G x x := Relation.ReflTransGen.refl

theorem Joined.trans (h : Joined G x y) (h' : Joined G y z) : Joined G x z :=
  Relation.ReflTransGen.trans h h'

theorem Joined.symm (h : Joined G x y) : Joined G y x :=
  have : Std.Symm G.Adj := ⟨fun _ _ h => h.symm⟩
  Relation.ReflTransGen.stdSymm.symm _ _ h

theorem joined_comm : Joined G x y ↔ Joined G y x := ⟨Joined.symm, Joined.symm⟩

theorem Joined.of_isLink (h : G.IsLink e x y) : Joined G x y := Relation.ReflTransGen.single ⟨e, h⟩

/-- If the ends of every edge of `H` are connected in `G`, then so are all nodes connected in `H`. -/
theorem Joined.of_forall_isLink (h : Joined H x y)
    (hHG : ∀ e u v, H.IsLink e u v → Joined G u v) : Joined G x y := by
  induction h with
  | refl => exact .refl _
  | tail _ h ih => obtain ⟨e, he⟩ := h; exact ih.trans (hHG e _ _ he)

theorem Joined.mono (hHG : H ≤ G) (h : Joined H x y) : Joined G x y :=
  h.of_forall_isLink fun _ _ _ he => .of_isLink (hHG.isLink_mono he)

theorem Joined.deleteEdges_anti (hF : F ⊆ F') (h : Joined (G.deleteEdges F') x y) :
    Joined (G.deleteEdges F) x y :=
  h.of_forall_isLink fun e u v he => .of_isLink (e := e) <| by
    rw [deleteEdges_isLink] at he ⊢
    exact ⟨he.1, fun h => he.2 (hF h)⟩

/-- A set of nodes that no edge leaves keeps what is connected to its elements. -/
theorem Joined.mem_of_edgeCut_eq_empty (h : Joined G x y) (hX : G.edgeCut X = ∅) (hx : x ∈ X) :
    y ∈ X := by
  induction h with
  | refl => exact hx
  | tail _ h ih =>
    obtain ⟨e, he⟩ := h
    by_contra hy
    exact (Set.eq_empty_iff_forall_notMem.1 hX e) (mem_edgeCut_iff.2 ⟨_, _, he, ih, hy⟩)

theorem edgeCut_deleteEdges : (G.deleteEdges F).edgeCut X = G.edgeCut X \ F := by
  ext e
  simp only [mem_edgeCut_iff, deleteEdges_isLink, Set.mem_sdiff]
  tauto

/-- `F` separates `x` from `y` if and only if it contains the edges that leave some set of nodes
that contains `x` and not `y`. -/
theorem not_joined_deleteEdges_iff (hx : x ∈ V(G)) :
    ¬ Joined (G.deleteEdges F) x y ↔ ∃ X ⊆ V(G), x ∈ X ∧ y ∉ X ∧ G.edgeCut X ⊆ F := by
  constructor
  · intro h
    refine ⟨{z | z ∈ V(G) ∧ Joined (G.deleteEdges F) x z}, fun z hz => hz.1, ⟨hx, .refl _⟩,
      fun hy => h hy.2, ?_⟩
    intro e heX
    obtain ⟨u, v, he, hu, hv⟩ := mem_edgeCut_iff.1 heX
    by_contra heF
    refine hv ⟨he.right_mem, hu.2.trans (.of_isLink (e := e) ?_)⟩
    rw [deleteEdges_isLink]
    exact ⟨he, heF⟩
  · rintro ⟨X, -, hxX, hyX, hXF⟩ h
    refine hyX (h.mem_of_edgeCut_eq_empty ?_ hxX)
    rw [edgeCut_deleteEdges, Set.sdiff_eq_empty.2 hXF]

theorem not_joined_deleteEdges_edgeCut (hxX : x ∈ X) (hyX : y ∉ X) :
    ¬ Joined (G.deleteEdges (G.edgeCut X)) x y := fun h =>
  hyX (h.mem_of_edgeCut_eq_empty (by rw [edgeCut_deleteEdges, Set.sdiff_self]) hxX)

/-- `G - F` is disconnected if and only if `F` contains the edges between some set of nodes, neither
empty nor full, and its complement. -/
theorem not_connected_deleteEdges_iff :
    ¬ Connected (G.deleteEdges F) ↔
      ∃ X ⊆ V(G), X.Nonempty ∧ X ≠ V(G) ∧ G.edgeCut X ⊆ F := by
  constructor
  · intro h
    simp only [Connected, not_forall] at h
    obtain ⟨x, hx, y, hy, h⟩ := h
    obtain ⟨X, hXV, hxX, hyX, hXF⟩ := (not_joined_deleteEdges_iff (by simpa using hx)).1 h
    exact ⟨X, hXV, ⟨x, hxX⟩, fun h => hyX (h ▸ by simpa using hy), hXF⟩
  · rintro ⟨X, hXV, ⟨x, hx⟩, hne, hXF⟩ h
    obtain ⟨y, hyV, hyX⟩ := Set.exists_of_ssubset (hXV.ssubset_of_ne hne)
    exact (not_joined_deleteEdges_iff (hXV hx)).2 ⟨X, hXV, hx, hyX, hXF⟩
      (h x (by simpa using hXV hx) y (by simpa using hyV))

/-! ### Local edge-connectivity -/

theorem IsMultigraph.finite_edgeCut (hG : IsMultigraph G) (X : Set α) : (G.edgeCut X).Finite :=
  hG.finite_edgeSet.subset edgeCut_subset_edgeSet

/-- The edges between two nodes separated by a set of nodes: `λ(x, y; G) ≤ |E(X)|`. -/
theorem localConnectivity_le_ncard_edgeCut (hxX : x ∈ X) (hyX : y ∉ X) :
    localConnectivity G x y ≤ (G.edgeCut X).ncard :=
  Nat.sInf_le ⟨_, edgeCut_subset_edgeSet, not_joined_deleteEdges_edgeCut hxX hyX, rfl⟩

/-- `λ(x, y; G) = |E(X)|` for some set `X` of nodes that contains `x` and not `y`. -/
theorem exists_ncard_edgeCut_eq_localConnectivity (hG : IsMultigraph G) (hx : x ∈ V(G))
    (hxy : x ≠ y) :
    ∃ X ⊆ V(G), x ∈ X ∧ y ∉ X ∧ (G.edgeCut X).ncard = localConnectivity G x y := by
  have hne : {n | ∃ F ⊆ E(G), ¬ Joined (G.deleteEdges F) x y ∧ F.ncard = n}.Nonempty :=
    ⟨_, _, edgeCut_subset_edgeSet, not_joined_deleteEdges_edgeCut (X := {x}) rfl
      (fun h => hxy h.symm), rfl⟩
  obtain ⟨F, hFE, hF, hcard⟩ := Nat.sInf_mem hne
  obtain ⟨X, hXV, hxX, hyX, hXF⟩ := (not_joined_deleteEdges_iff hx).1 hF
  refine ⟨X, hXV, hxX, hyX, le_antisymm ?_ (localConnectivity_le_ncard_edgeCut hxX hyX)⟩
  exact (Set.ncard_le_ncard hXF (hG.finite_edgeSet.subset hFE)).trans_eq hcard

/-! ### Capacities -/

theorem capacity_mono {c : β → ℝ} (hF' : F'.Finite) (hF : F ⊆ F') (hc : ∀ e ∈ F', 0 ≤ c e) :
    capacity c F ≤ capacity c F' := by
  rw [capacity, capacity, finsum_mem_eq_finite_toFinset_sum _ (hF'.subset hF),
    finsum_mem_eq_finite_toFinset_sum _ hF']
  exact Finset.sum_le_sum_of_subset_of_nonneg (by simpa using hF)
    fun e he _ => hc e (by simpa using he)

end Nagamochi1992
