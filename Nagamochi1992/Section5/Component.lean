module

public import Nagamochi1992.Section3.ScanLemmas
public import Nagamochi1992.Section5.Network

/-! # Section 5: the reduction to a connected network

The proof of Lemma 5.1 (2) supposes that `G` is connected, "otherwise the argument is applied to
each component". The component that contains an edge `(u, v)` is a connected network, CAPFOREST can
scan its nodes in their order in `G` and then gives its edges the same labels, and the maximum flow
value between `u` and `v` is the same as in `G`. -/

@[expose] public section

namespace Nagamochi1992

open Graph

variable {α β : Type*} {G : Graph α β} {c : β → ℝ} {l : List α} {q : β → ℝ} {F : Set β}
  {u v x y : α} {e : β}

/-- The connected component of the node `u`: the subgraph induced on the nodes connected to `u`. -/
def component (G : Graph α β) (u : α) : Graph α β := G.induce {x ∈ V(G) | Joined G u x}

theorem mem_vertexSet_component : x ∈ V(component G u) ↔ x ∈ V(G) ∧ Joined G u x := Iff.rfl

theorem component_le (G : Graph α β) (u : α) : component G u ≤ G := induce_le fun _ hx => hx.1

/-- The edges of `G` with an end in the component of `u` are those of the component. -/
theorem component_isLink (hx : x ∈ V(component G u)) :
    (component G u).IsLink e x y ↔ G.IsLink e x y :=
  ⟨fun h => h.1, fun h => ⟨h, hx, h.right_mem, hx.2.trans (.of_isLink h)⟩⟩

theorem component_isLink_right (hy : y ∈ V(component G u)) :
    (component G u).IsLink e x y ↔ G.IsLink e x y := by
  rw [isLink_comm, component_isLink hy, isLink_comm]

/-- The nodes that stay connected to `u` when the edges of `F` are removed are the same in `G` and
in the component of `u`. -/
theorem joined_component_deleteEdges_iff :
    Joined ((component G u).deleteEdges F) u y ↔ Joined (G.deleteEdges F) u y := by
  constructor
  · intro h
    refine h.of_forall_isLink fun e a b he => .of_isLink (e := e) ?_
    rw [deleteEdges_isLink] at he ⊢
    exact ⟨he.1.1, he.2⟩
  · intro h
    induction h with
    | refl => exact .refl _
    | @tail a b hab h ih =>
      obtain ⟨e, he⟩ := h
      refine ih.trans (.of_isLink (e := e) ?_)
      rw [deleteEdges_isLink] at he ⊢
      have ha : Joined G u a := Joined.mono (deleteEdges_le) hab
      exact ⟨(component_isLink ⟨he.1.left_mem, ha⟩).2 he.1, he.2⟩

theorem connected_component (G : Graph α β) (u : α) : Connected (component G u) := by
  have h : ∀ x ∈ V(component G u), Joined (component G u) u x := fun x hx => by
    have := (joined_component_deleteEdges_iff (F := ∅) (y := x)).2
      (by simpa only [deleteEdges_empty] using hx.2)
    simpa only [deleteEdges_empty] using this
  exact fun x hx y hy => (h x hx).symm.trans (h y hy)

/-- The component of an end of an edge is a network: it has the two ends of the edge as nodes. -/
theorem isNetwork_component (hN : IsNetwork G c) (huv : G.IsLink e u v) :
    IsNetwork (component G u) c where
  finite_vertexSet := hN.finite_vertexSet.subset (component_le G u).vertexSet_mono
  finite_edgeSet := hN.finite_edgeSet.subset (component_le G u).edgeSet_mono
  not_isLink_self e x h := hN.not_isLink_self e x h.1
  two_le_ncard := by
    refine (Set.one_lt_ncard (hN.finite_vertexSet.subset (component_le G u).vertexSet_mono)).2
      ⟨u, ⟨huv.left_mem, .refl u⟩, v, ⟨huv.right_mem, .of_isLink huv⟩, ?_⟩
    rintro rfl
    exact hN.not_isLink_self e u huv
  capacity_pos e he := hN.capacity_pos e ((component_le G u).edgeSet_mono he)

/-! ### The scan of a component -/

open scoped Classical in
/-- When the nodes of `p` are scanned, the label `r(y)` of a node of the component depends on the
scanned nodes of the component only. -/
theorem backWeight_component (hy : y ∈ V(component G u)) (p : List α) :
    backWeight (component G u) c (p.filter (· ∈ V(component G u))) y = backWeight G c p y := by
  refine finsum_mem_congr (Set.ext fun e => ⟨?_, ?_⟩) fun _ _ => rfl
  · rintro ⟨x, hx, he⟩
    exact ⟨x, (List.mem_filter.1 hx).1, he.1⟩
  · rintro ⟨x, hx, he⟩
    have he' := (component_isLink_right hy).2 he
    exact ⟨x, List.mem_filter.2 ⟨hx, decide_eq_true he'.left_mem⟩, he'⟩

open scoped Classical in
/-- The nodes of a component can be scanned in the order in which a scan of `G` goes through them,
and the labels of the edges of the component are the same. -/
theorem isScan_component (h : IsScan G c l q) (u : α) :
    IsScan (component G u) c (l.filter (· ∈ V(component G u))) q := by
  have hsplit : ∀ p' x s', l.filter (· ∈ V(component G u)) = p' ++ x :: s' →
      ∃ p s, l = p ++ x :: s ∧ p.filter (· ∈ V(component G u)) = p' ∧
        x ∈ V(component G u) ∧
          ∀ y ∈ s', y ∈ s ∧ y ∈ V(component G u) := by
    intro p' x s' hl
    obtain ⟨l₁, l₂, rfl, rfl, hl₂⟩ := List.filter_eq_append_iff.1 hl
    obtain ⟨m, s, rfl, hm, hx, rfl⟩ := List.filter_eq_cons_iff.1 hl₂
    refine ⟨l₁ ++ m, s, by simp, ?_, of_decide_eq_true hx, fun y hy => ?_⟩
    · rw [List.filter_append, List.filter_eq_nil_iff.2 hm, List.append_nil]
    · exact ⟨(List.mem_filter.1 hy).1, of_decide_eq_true (List.mem_filter.1 hy).2⟩
  refine ⟨h.nodup.filter _, fun v => ?_, fun p' x s' hl y hy => ?_, fun p' x s' hl y hy => ?_⟩
  · rw [List.mem_filter, h.mem_iff, decide_eq_true_iff]
    exact ⟨fun hv => hv.2, fun hv => ⟨hv.1, hv⟩⟩
  · obtain ⟨p, s, hls, rfl, hx, hs⟩ := hsplit p' x s' hl
    rw [backWeight_component (hs y hy).2, backWeight_component hx]
    exact h.largest p x s hls y (hs y hy).1
  · obtain ⟨p, s, hls, rfl, hx, hs⟩ := hsplit p' x s' hl
    obtain ⟨es, hnd, hmem, hes⟩ := h.label p x s hls y (hs y hy).1
    refine ⟨es, hnd, fun e => (hmem e).trans (component_isLink hx).symm, ?_⟩
    rw [backWeight_component (hs y hy).2]
    exact hes

/-! ### Flows in a component -/

/-- `f(u, v; N)` is the maximum flow value in the component that contains the edge `(u, v)`: a set
of edges separates `u` and `v` in `G` if and only if its edges in the component do so there. -/
theorem maxFlow_component (hN : IsNetwork G c) (huv : G.IsLink e u v) :
    maxFlow (component G u) c u v = maxFlow G c u v := by
  have hH := isNetwork_component hN huv
  have hne : u ≠ v := by
    rintro rfl
    exact hN.not_isLink_self e u huv
  have huvH := (component_isLink (u := u) ⟨huv.left_mem, .refl u⟩).2 huv
  rw [(maxFlow_eq_localMinCut hN huv.left_mem huv.right_mem hne).1,
    (maxFlow_eq_localMinCut hH huvH.left_mem huvH.right_mem hne).1]
  obtain ⟨⟨F, ⟨hFE, hF⟩, hcF⟩, hmin⟩ := (isLeast_localMinCut hN huv.left_mem hne).1
  obtain ⟨⟨F', ⟨hFE', hF'⟩, hcF'⟩, hmin'⟩ := (isLeast_localMinCut hH huvH.left_mem hne).1
  apply le_antisymm
  · rw [← hcF]
    refine (hmin' ⟨F ∩ E(component G u), ⟨Set.inter_subset_right, fun h => hF ?_⟩, rfl⟩).trans
      (hN.capacity_mono Set.inter_subset_left hFE)
    refine joined_component_deleteEdges_iff.1
      (h.of_forall_isLink fun e a b he => .of_isLink (e := e) ?_)
    rw [deleteEdges_isLink] at he ⊢
    exact ⟨he.1, fun heF => he.2 ⟨heF, he.1.edge_mem⟩⟩
  · rw [← hcF']
    exact hmin ⟨F', ⟨hFE'.trans (component_le G u).edgeSet_mono,
      fun h => hF' (joined_component_deleteEdges_iff.2 h)⟩, rfl⟩

open scoped Classical in
/-- **Proof of Lemma 5.1 (2)** (`lem:5.1.2.connected`). "Without loss of generality, `G` is assumed
to be connected (otherwise the argument is applied to each component)." The component `H` of `G`
that contains the edge `e = (u, v)` is a connected network. CAPFOREST can scan its nodes in the
order in which it scans them in `G`, and then returns the numbers `q(e')` of the edges `e'` of `H`.
The maximum flow value between `u` and `v` is the same in `H` and in `G`. -/
theorem capforest_component (hN : IsNetwork G c) (h : Capforest G c l q) (huv : G.IsLink e u v) :
    IsNetwork (component G u) c ∧ Connected (component G u) ∧ (component G u).IsLink e u v ∧
      Capforest (component G u) c (l.filter (· ∈ V(component G u)))
        (E(component G u).indicator q) ∧
      maxFlow (component G u) c u v = maxFlow G c u v := by
  have hH := isNetwork_component hN huv
  refine ⟨hH, connected_component G u,
    (component_isLink ⟨huv.left_mem, .refl u⟩).2 huv, ?_, maxFlow_component hN huv⟩
  obtain ⟨hq, -⟩ := (capforest_iff_isScan hN.toIsMultigraph c l q).1 h
  exact (capforest_iff_isScan hH.toIsMultigraph c _ _).2
    ⟨(isScan_component hq u).congr (fun _ _ => rfl) fun e he => (Set.indicator_of_mem he q).symm,
      fun e he => Set.indicator_of_notMem he q⟩

end Nagamochi1992
