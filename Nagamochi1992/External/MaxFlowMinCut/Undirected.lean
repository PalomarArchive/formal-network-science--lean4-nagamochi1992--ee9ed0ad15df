module

public import Nagamochi1992.Cuts
import CslibFrontier.Algorithms.Lean.MaxFlow.RealFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The max-flow min-cut theorem for undirected networks

L. R. Ford and D. R. Fulkerson, *Maximal flow through a network*, Canadian J. Math. 8 (1956)
399–404, <https://doi.org/10.4153/CJM-1956-045-5>: the maximum value of a flow from `x` to `y` is
the minimum capacity of a set of edges that separates `x` from `y`.

The theorem is proved here for the networks `(G, c)` of the paper, undirected and with parallel
edges, from the theorem `Cslib.Algorithms.Lean.MaxFlow.isMaxRealFlow_minRealCutBetween` of the
library cslib-frontier, which treats a matrix `W` of capacities on the ordered pairs of nodes. The
matrix of `(G, c)` gives to a pair `(u, v)` the total capacity of the edges between `u` and `v`; a
flow for this matrix is turned into a flow of `(G, c)` by dividing the net flow from `u` to `v`
among the edges between `u` and `v` in proportion to their capacities. -/

@[expose] public section

namespace Nagamochi1992

open Graph Set Cslib.Algorithms.Lean.MaxFlow Cslib.WeightedCut

variable {α β : Type*} {G : Graph α β} {c : β → ℝ} {X : Set α} {x y : α}

/-! ### Sums over the edges, grouped by their ends -/

theorem IsMultigraph.finite_setOf_isLink (hG : IsMultigraph G) (u v : α) :
    {e | G.IsLink e u v}.Finite :=
  hG.finite_edgeSet.subset fun _ he => IsLink.edge_mem he

/-- The sum over the edges that leave `X`, grouped by their ends `u ∈ X` and `v ∉ X`. -/
theorem finsum_mem_edgeCut {M : Type*} [AddCommMonoid M] (hG : IsMultigraph G) (hX : X ⊆ V(G))
    (g : β → M) :
    ∑ᶠ e ∈ G.edgeCut X, g e =
      ∑ᶠ u ∈ X, ∑ᶠ v ∈ V(G) \ X, ∑ᶠ e ∈ {e | G.IsLink e u v}, g e := by
  have hcut : G.edgeCut X = ⋃ u ∈ X, ⋃ v ∈ V(G) \ X, {e | G.IsLink e u v} := by
    ext e
    simp only [mem_edgeCut_iff, mem_iUnion, mem_ofPred_eq, exists_prop, Set.mem_sdiff]
    exact ⟨fun ⟨u, v, h, hu, hv⟩ => ⟨u, hu, v, ⟨h.right_mem, hv⟩, h⟩,
      fun ⟨u, hu, v, hv, h⟩ => ⟨u, v, h, hu, hv.2⟩⟩
  have hfin := hG.finite_vertexSet
  rw [hcut, finsum_mem_biUnion ?_ (hfin.subset hX) fun u _ => (hfin.sdiff).biUnion fun v _ =>
    hG.finite_setOf_isLink u v]
  · refine finsum_mem_congr rfl fun u _ => finsum_mem_biUnion ?_ hfin.sdiff fun v _ =>
      hG.finite_setOf_isLink u v
    intro v _ v' _ hne
    refine Set.disjoint_left.2 fun e he he' => hne ?_
    exact IsLink.right_unique he he'
  · intro u hu u' hu' hne
    refine Set.disjoint_left.2 fun e he he' => hne ?_
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop, Set.mem_sdiff] at he he'
    obtain ⟨v, hv, h⟩ := he
    obtain ⟨v', hv', h'⟩ := he'
    rcases h.left_eq_or_eq h' with h | h
    · exact h
    · exact absurd (h ▸ hu) hv'.2

/-- What leaves `w`, grouped by the other end of the edge. -/
theorem outflow_eq (hG : IsMultigraph G) (f : β → α → α → ℝ) (w : α) :
    outflow G f w = ∑ᶠ v ∈ V(G), ∑ᶠ e ∈ {e | G.IsLink e w v}, f e w v := by
  have hset : {p : β × α | G.IsLink p.1 w p.2} =
      ⋃ v ∈ V(G), (fun e => (e, v)) '' {e | G.IsLink e w v} := by
    ext ⟨e, v⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_image, Prod.mk.injEq, exists_prop]
    exact ⟨fun h => ⟨v, h.right_mem, e, h, rfl, rfl⟩, by rintro ⟨v, -, e, h, rfl, rfl⟩; exact h⟩
  change ∑ᶠ p ∈ {p : β × α | G.IsLink p.1 w p.2}, f p.1 w p.2 = _
  rw [hset, finsum_mem_biUnion ?_ hG.finite_vertexSet fun v _ =>
    (hG.finite_setOf_isLink w v).image _]
  · exact finsum_mem_congr rfl fun v _ =>
      finsum_mem_image fun _ _ _ _ h => (Prod.mk.injEq _ _ _ _ ▸ h).1
  · intro v _ v' _ hne
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨e, -, rfl⟩ ⟨e', -, h⟩
    exact hne (Prod.mk.injEq _ _ _ _ ▸ h).2.symm

/-! ### The value of a flow is at most the capacity of a cut -/

/-- The sum of an antisymmetric matrix over a square block is `0`. -/
private theorem sum_sum_eq_zero_of_antisymm {S : Finset α} {h : α → α → ℝ}
    (hh : ∀ u v, h v u = -h u v) : ∑ u ∈ S, ∑ v ∈ S, h u v = 0 := by
  have key : ∑ u ∈ S, ∑ v ∈ S, h u v = -∑ u ∈ S, ∑ v ∈ S, h u v := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib, ← hh]
  linarith

/-- For an antisymmetric matrix whose rows add up to `0`, but for those of `x` and `y`, the row of
`x` has the same sum as the block that leads from a set `X`, which contains `x` and not `y`, to its
complement. -/
private theorem sum_row_eq_sum_block [DecidableEq α] {S X : Finset α} {h : α → α → ℝ}
    (hh : ∀ u v, h v u = -h u v) (hX : X ⊆ S) (hx : x ∈ X) (hy : y ∉ X)
    (hcons : ∀ w ∈ S, w ≠ x → w ≠ y → ∑ v ∈ S, h w v = 0) :
    ∑ v ∈ S, h x v = ∑ u ∈ X, ∑ v ∈ S \ X, h u v := by
  calc ∑ v ∈ S, h x v = ∑ u ∈ X, ∑ v ∈ S, h u v :=
        (Finset.sum_eq_single_of_mem x hx fun w hw hwx =>
          hcons w (hX hw) hwx fun e => hy (e ▸ hw)).symm
    _ = ∑ u ∈ X, (∑ v ∈ S \ X, h u v + ∑ v ∈ X, h u v) :=
        Finset.sum_congr rfl fun u _ => (Finset.sum_sdiff hX).symm
    _ = _ := by rw [Finset.sum_add_distrib, sum_sum_eq_zero_of_antisymm hh, add_zero]

/-- The max-flow min-cut theorem for a matrix `W` of capacities on a finite set `S` of nodes, stated
for the net flow `h u v` from `u` to `v`. -/
private theorem exists_net_flow [DecidableEq α] {S : Finset α} {W : α → α → ℝ}
    (hW : ∀ u ∈ S, ∀ v ∈ S, 0 ≤ W u v) (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    ∃ (h : α → α → ℝ) (X : Finset α), X ⊆ S ∧ x ∈ X ∧ y ∉ X ∧ (∀ u v, h v u = -h u v) ∧
      (∀ u ∈ S, ∀ v ∈ S, h u v ≤ W u v) ∧
      (∀ w ∈ S, w ≠ x → w ≠ y → ∑ v ∈ S, h w v = 0) ∧
      ∑ v ∈ S, h x v = ∑ u ∈ X, ∑ v ∈ S \ X, W u v := by
  have hW' : ∀ u v : S, 0 ≤ W u v := fun u v => hW u u.2 v v.2
  have hst : (⟨x, hx⟩ : S) ≠ ⟨y, hy⟩ := fun h => hxy (congrArg Subtype.val h)
  obtain ⟨f, hf, hmax⟩ := exists_isMaxRealFlow hW' ⟨x, hx⟩ ⟨y, hy⟩
  have hval := IsGreatest.unique hmax (isMaxRealFlow_minRealCutBetween hW' hst)
  obtain ⟨X, hxX, hyX, hX⟩ := exists_cutWeight_eq_minRealCutBetween (fun u v : S => W u v) hst
  set g : α × α → ℝ := fun p =>
    if hp : p.1 ∈ S ∧ p.2 ∈ S then f (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩) else 0 with hg
  have hgS : ∀ u v : S, g (u, v) = f (u, v) := fun u v => dite_eq_left ⟨u.2, v.2⟩
  have hsum : ∀ w : S, ∑ v ∈ S, (g (w, v) - g (v, w)) = realNetOut f w := by
    intro w
    rw [← Finset.sum_coe_sort S fun v => g (w, v) - g (v, w), realNetOut, ← Finset.sum_sub_distrib]
    simp only [hgS]
  refine ⟨fun u v => g (u, v) - g (v, u), X.map (Function.Embedding.subtype _),
    fun u hu => ?_, ?_, ?_, fun u v => (neg_sub _ _).symm, ?_, ?_, ?_⟩
  · obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 hu
    exact u.2
  · exact Finset.mem_map.2 ⟨_, hxX, rfl⟩
  · rintro h
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 h
    exact hyX hu
  · intro u hu v hv
    have := hf.1 ⟨v, hv⟩ ⟨u, hu⟩
    have := hf.2.1 ⟨u, hu⟩ ⟨v, hv⟩
    have := hgS ⟨u, hu⟩ ⟨v, hv⟩
    have := hgS ⟨v, hv⟩ ⟨u, hu⟩
    simp only at *
    linarith
  · intro w hw hwx hwy
    rw [hsum ⟨w, hw⟩]
    exact hf.realNetOut_eq_zero (fun h => hwx (congrArg Subtype.val h))
      fun h => hwy (congrArg Subtype.val h)
  · rw [hsum ⟨x, hx⟩, hval, ← hX, cutWeight, Finset.sum_map]
    refine Finset.sum_congr rfl fun u _ => ?_
    have : S \ X.map (Function.Embedding.subtype _) =
        (Finset.univ \ X).map (Function.Embedding.subtype _) := by
      ext v
      by_cases hv : v ∈ S <;> simp [hv]
    rw [this, Finset.sum_map]
    rfl

/-! ### The theorem -/

private theorem capacity_setOf_isLink_nonneg (hN : IsNetwork G c) (u v : α) :
    0 ≤ capacity c {e | G.IsLink e u v} :=
  finsum_nonneg fun _ => finsum_nonneg fun he => (hN.capacity_pos _ (IsLink.edge_mem he)).le

/-- The capacity of `E(X)`, grouped by the ends of the edges, with finite sums. -/
private theorem capacity_edgeCut_eq_sum [DecidableEq α] (hG : IsMultigraph G) {S X : Finset α}
    (hS : (S : Set α) = V(G)) (hX : X ⊆ S) :
    capacity c (G.edgeCut X) =
      ∑ u ∈ X, ∑ v ∈ S \ X, capacity c {e | G.IsLink e u v} := by
  rw [capacity, finsum_mem_edgeCut hG (by rw [← hS]; exact_mod_cast hX), finsum_mem_coe_finset]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← hS, ← Finset.coe_sdiff, finsum_mem_coe_finset]
  rfl

namespace External.MaxFlowMinCut

/-- The easy half of the theorem, by adding up the conservation of the flow over the nodes of `X`:
the value of a flow from `x` to `y` is at most the capacity of `E(X)` when `x ∈ X` and `y ∉ X`. -/
theorem outflow_le_capacity (hG : IsMultigraph G) {f : β → α → α → ℝ}
    (hf : IsFlow G c x y f) (hX : X ⊆ V(G)) (hx : x ∈ X) (hy : y ∉ X) :
    outflow G f x ≤ capacity c (G.edgeCut X) := by
  classical
  lift X to Finset α using hG.finite_vertexSet.subset hX
  obtain ⟨S, hS⟩ := hG.finite_vertexSet.exists_finset_coe
  have hXS : X ⊆ S := by rw [← hS] at hX; exact_mod_cast hX
  have hout : ∀ w, outflow G f w = ∑ v ∈ S, ∑ᶠ e ∈ {e | G.IsLink e w v}, f e w v := fun w => by
    rw [outflow_eq hG, ← hS, finsum_mem_coe_finset]
  rw [hout, sum_row_eq_sum_block (X := X) (y := y)
    (h := fun u v => ∑ᶠ e ∈ {e | G.IsLink e u v}, f e u v) (fun u v => ?_) hXS hx hy
    fun w hw hwx hwy => ?_, capacity_edgeCut_eq_sum hG hS hXS]
  · refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    have hfin := hG.finite_setOf_isLink u v
    rw [capacity, finsum_mem_eq_finite_toFinset_sum _ hfin,
      finsum_mem_eq_finite_toFinset_sum _ hfin]
    exact Finset.sum_le_sum fun e he => hf.le_capacity e u v (hfin.mem_toFinset.1 he)
  · rw [← finsum_mem_neg_distrib _ (hG.finite_setOf_isLink u v)]
    refine finsum_mem_congr (Set.ext fun e => isLink_comm) fun e he => ?_
    exact hf.antisymm e u v he
  · rw [← hout]
    exact hf.conservation w (by rw [← hS]; exact hw) hwx hwy

/-- **The max-flow min-cut theorem**: some flow from `x` to `y` has as its value the capacity of the
edges that leave some set `X` of nodes, which contains `x` and not `y`. -/
theorem exists_isFlow_outflow_eq_capacity (hN : IsNetwork G c) (hx : x ∈ V(G)) (hy : y ∈ V(G))
    (hxy : x ≠ y) :
    ∃ f, IsFlow G c x y f ∧ ∃ X ⊆ V(G), x ∈ X ∧ y ∉ X ∧
      outflow G f x = capacity c (G.edgeCut X) := by
  classical
  have hG := hN.toIsMultigraph
  obtain ⟨S, hS⟩ := hG.finite_vertexSet.exists_finset_coe
  rw [← hS] at hx hy
  obtain ⟨h, X, hXS, hxX, hyX, hanti, hle, hcons, hval⟩ :=
    exists_net_flow (W := fun u v => capacity c {e | G.IsLink e u v})
      (fun u _ v _ => capacity_setOf_isLink_nonneg hN u v) hx hy hxy
  have hcomm : ∀ u v, {e | G.IsLink e u v} = {e | G.IsLink e v u} := fun u v =>
    Set.ext fun e => isLink_comm
  set f : β → α → α → ℝ := fun e u v => h u v * (c e / capacity c {e | G.IsLink e u v}) with hf
  have hsum : ∀ u ∈ S, ∀ v ∈ S, ∑ᶠ e ∈ {e | G.IsLink e u v}, f e u v = h u v := by
    intro u hu v hv
    simp only [hf, div_eq_mul_inv]
    rw [← mul_finsum_mem, ← finsum_mem_mul]
    change h u v * (capacity c {e | G.IsLink e u v} * _) = _
    by_cases h0 : capacity c {e | G.IsLink e u v} = 0
    · have h1 := hle u hu v hv
      have h2 := hle v hv u hu
      rw [hanti, hcomm v u] at h2
      rw [h0] at h1 h2 ⊢
      linarith
    · rw [mul_inv_cancel₀ h0, mul_one]
  have hout : ∀ w ∈ S, outflow G f w = ∑ v ∈ S, h w v := fun w hw => by
    rw [outflow_eq hG, ← hS, finsum_mem_coe_finset]
    exact Finset.sum_congr rfl fun v hv => hsum w hw v hv
  refine ⟨f, ⟨fun e u v _ => ?_, fun e u v he => ?_, fun w hw hwx hwy => ?_⟩, X, ?_, hxX, hyX, ?_⟩
  · simp only [hf, hanti u v, hcomm v u, neg_mul]
  · have hu : u ∈ S := by rw [← Finset.mem_coe, hS]; exact he.left_mem
    have hv : v ∈ S := by rw [← Finset.mem_coe, hS]; exact he.right_mem
    have hce := hN.capacity_pos e he.edge_mem
    have hpos : c e ≤ capacity c {e | G.IsLink e u v} := by
      have := capacity_mono (c := c) (F := {e}) (hG.finite_setOf_isLink u v)
        (Set.singleton_subset_iff.2 he) fun e he => (hN.capacity_pos e (IsLink.edge_mem he)).le
      rwa [capacity, finsum_mem_singleton] at this
    calc h u v * (c e / capacity c {e | G.IsLink e u v})
        ≤ capacity c {e | G.IsLink e u v} * (c e / capacity c {e | G.IsLink e u v}) :=
          mul_le_mul_of_nonneg_right (hle u hu v hv) (div_nonneg hce.le (hce.le.trans hpos))
      _ = c e := mul_div_cancel₀ _ (hce.trans_le hpos).ne'
  · rw [← hS] at hw
    rw [hout w hw, hcons w hw hwx hwy]
  · rw [← hS]; exact_mod_cast hXS
  · rw [hout x hx, hval, capacity_edgeCut_eq_sum hG hS hXS]

end External.MaxFlowMinCut

end Nagamochi1992
