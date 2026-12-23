module

public import Nagamochi1992.Section3.Scan
public import Mathlib.Algebra.Order.BigOperators.Group.List

/-! # Facts on scans with weights in an ordered monoid

The labels of the edges between a node and the nodes before it are partial sums that end at the
total weight, and the graph is connected if and only if each node other than the first has an edge
to a node before it. -/

@[expose] public section

namespace Nagamochi1992

open Graph

variable {α β K : Type*} {G : Graph α β} {l p s : List α} {x y : α} {e : β}

section Basic

variable [AddCommMonoid K] [LE K] {w w' : β → K} {q q' : β → K}

/-- `IsScan` depends on the weights and the labels of the edges of `G` only. -/
theorem IsScan.congr (hw : ∀ e ∈ E(G), w e = w' e) (hq : ∀ e ∈ E(G), q e = q' e)
    (h : IsScan G w l q) : IsScan G w' l q' where
  nodup := h.nodup
  mem_iff := h.mem_iff
  largest p x s hl y hy := by
    rw [← backWeight_congr hw, ← backWeight_congr hw]
    exact h.largest p x s hl y hy
  label p x s hl y hy := by
    obtain ⟨es, hnd, hmem, hes⟩ := h.label p x s hl y hy
    refine ⟨es, hnd, hmem, fun es₁ e es₂ he => ?_⟩
    have hE : ∀ f ∈ es, f ∈ E(G) := fun f hf => IsLink.edge_mem ((hmem f).1 hf)
    rw [← hq e (hE e (by simp [he])), ← backWeight_congr hw, ← hw e (hE e (by simp [he])),
      hes es₁ e es₂ he]
    congr 3
    exact List.map_congr_left fun f hf => hw f (hE f (by simp [he, hf]))

theorem isScan_congr (hw : ∀ e ∈ E(G), w e = w' e) (hq : ∀ e ∈ E(G), q e = q' e) :
    IsScan G w l q ↔ IsScan G w' l q' :=
  ⟨.congr hw hq, .congr (fun e he => (hw e he).symm) fun e he => (hq e he).symm⟩

/-- The node `x` that follows the nodes of `p` is a new node of `G`. -/
theorem IsScan.next_mem (h : IsScan G w l q) (hl : l = p ++ x :: s) : x ∈ V(G) ∧ x ∉ p := by
  subst hl
  refine ⟨(h.mem_iff x).1 (by simp), fun hx => ?_⟩
  exact (List.nodup_append.1 h.nodup).2.2 x hx x (by simp) rfl

/-- The nodes of `s` in `l = p ++ x :: s` are new nodes of `G`. -/
theorem IsScan.rest_mem (h : IsScan G w l q) (hl : l = p ++ x :: s) (hy : y ∈ s) :
    y ∈ V(G) ∧ y ∉ p ∧ y ≠ x := by
  subst hl
  have hnd := List.nodup_append.1 h.nodup
  refine ⟨(h.mem_iff y).1 (by simp [hy]), fun hyp => hnd.2.2 y hyp y (by simp [hy]) rfl, ?_⟩
  rintro rfl
  exact (List.nodup_cons.1 hnd.2.1).1 hy

/-- A node of `G` that is not in the prefix `p` of the order is in the rest of the order. -/
theorem IsScan.mem_rest (h : IsScan G w l q) (hl : l = p ++ s) (hy : y ∈ V(G)) (hyp : y ∉ p) :
    y ∈ s := by
  have := (h.mem_iff y).2 hy
  rw [hl, List.mem_append] at this
  exact this.resolve_left hyp

/-- Each edge joins a node `x` of the order and a node after it. -/
theorem IsScan.exists_isLink (hG : IsMultigraph G) (h : IsScan G w l q) (he : e ∈ E(G)) :
    ∃ p x s y, l = p ++ x :: s ∧ y ∈ s ∧ G.IsLink e x y := by
  obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet he
  obtain ⟨p, s, hl⟩ := List.append_of_mem ((h.mem_iff u).2 huv.left_mem)
  by_cases hv : v ∈ p
  · obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem hv
    exact ⟨p₁, v, p₂ ++ u :: s, u, by simp [hl], by simp, huv.symm⟩
  · have hvs := h.mem_rest hl huv.right_mem hv
    refine ⟨p, u, s, v, hl, (List.mem_cons.1 hvs).resolve_left ?_, huv⟩
    rintro rfl
    exact hG.not_isLink_self e v huv

/-- The total weight at `y` after the scan of `x`, along the list of the edges between them. -/
theorem IsScan.backWeight_append (hG : IsMultigraph G) (h : IsScan G w l q)
    (hl : l = p ++ x :: s) {es : List β} (hnd : es.Nodup) (hmem : ∀ e, e ∈ es ↔ G.IsLink e x y) :
    backWeight G w (p ++ [x]) y = backWeight G w p y + (es.map w).sum := by
  rw [backWeight_append_singleton hG (h.next_mem hl).2, finsum_mem_isLink_eq_sum hnd hmem]

/-- If `x` and `y` are adjacent, some edge between them gets the total weight at `y` after the scan
of `x` as its label. -/
theorem IsScan.exists_label_eq (hG : IsMultigraph G) (h : IsScan G w l q) (hl : l = p ++ x :: s)
    (hy : y ∈ s) (hxy : G.IsLink e x y) :
    ∃ e, G.IsLink e x y ∧ q e = backWeight G w (p ++ [x]) y := by
  obtain ⟨es, hnd, hmem, hes⟩ := h.label p x s hl y hy
  obtain rfl | ⟨es', f, rfl⟩ := List.eq_nil_or_concat es
  · exact absurd ((hmem e).2 hxy) (by simp)
  · rw [List.concat_eq_append] at hnd hmem hes
    refine ⟨f, (hmem f).1 (by simp), ?_⟩
    rw [hes es' f [] rfl, h.backWeight_append hG hl hnd hmem]
    simp [add_assoc]

end Basic

section Ordered

variable [AddCommMonoid K] [PartialOrder K] {w : β → K} {q : β → K}

theorem backWeight_nonneg [IsOrderedAddMonoid K] (hw : ∀ e ∈ E(G), 0 ≤ w e) (p : List α) (y : α) :
    0 ≤ backWeight G w p y := by
  refine finsum_mem_induction (0 ≤ ·) le_rfl (fun _ _ => add_nonneg) fun e he => hw e ?_
  simp only [Set.mem_ofPred_eq] at he
  obtain ⟨_, _, he⟩ := he
  exact he.edge_mem

/-- `backWeight` grows with the set of scanned nodes. -/
theorem backWeight_le_backWeight [IsOrderedAddMonoid K] (hG : IsMultigraph G)
    (hw : ∀ e ∈ E(G), 0 ≤ w e) {p p' : List α} (hp : ∀ x ∈ p, x ∈ p') (y : α) :
    backWeight G w p y ≤ backWeight G w p' y := by
  have hfin := finite_setOf_isLink_mem hG p y
  have hfin' := finite_setOf_isLink_mem hG p' y
  rw [backWeight, backWeight, finsum_mem_eq_finite_toFinset_sum _ hfin,
    finsum_mem_eq_finite_toFinset_sum _ hfin']
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e he _ => hw e ?_
  · rw [Set.Finite.toFinset_subset_toFinset]
    exact fun e ⟨x, hx, he⟩ => ⟨x, hp x hx, he⟩
  · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he
    obtain ⟨_, _, he⟩ := he
    exact he.edge_mem

/-- With positive weights, `backWeight` is positive at the nodes with an edge to a node of `p`. -/
theorem backWeight_pos_iff [IsOrderedCancelAddMonoid K] (hG : IsMultigraph G)
    (hw : ∀ e ∈ E(G), 0 < w e) :
    0 < backWeight G w p y ↔ ∃ x ∈ p, ∃ e, G.IsLink e x y := by
  have hfin := finite_setOf_isLink_mem hG p y
  rw [backWeight, finsum_mem_eq_finite_toFinset_sum _ hfin]
  constructor
  · intro h
    obtain ⟨e, he, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
    obtain ⟨x, hx, he⟩ := hfin.mem_toFinset.1 he
    exact ⟨x, hx, e, he⟩
  · rintro ⟨x, hx, e, he⟩
    refine Finset.sum_pos (fun f hf => ?_) ⟨e, hfin.mem_toFinset.2 ⟨x, hx, he⟩⟩
    obtain ⟨_, _, hf⟩ := hfin.mem_toFinset.1 hf
    exact hw f hf.edge_mem

/-- The label of an edge between `x` and `y` is at least its weight added to the total weight at `y`
before the scan of `x`. -/
theorem IsScan.le_label [IsOrderedAddMonoid K] (hw : ∀ e ∈ E(G), 0 ≤ w e) (h : IsScan G w l q)
    (hl : l = p ++ x :: s) (hy : y ∈ s) (hxy : G.IsLink e x y) :
    backWeight G w p y + w e ≤ q e := by
  obtain ⟨es, -, hmem, hes⟩ := h.label p x s hl y hy
  obtain ⟨es₁, es₂, rfl⟩ := List.append_of_mem ((hmem e).2 hxy)
  rw [hes es₁ e es₂ rfl]
  refine add_le_add_left (le_add_of_nonneg_right (List.sum_nonneg fun a ha => ?_)) _
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
  exact hw f (IsLink.edge_mem ((hmem f).1 (by simp [hf])))

/-- The label of an edge between `x` and `y` is at most the total weight at `y` after the scan of
`x`. -/
theorem IsScan.label_le [IsOrderedAddMonoid K] (hG : IsMultigraph G) (hw : ∀ e ∈ E(G), 0 ≤ w e)
    (h : IsScan G w l q) (hl : l = p ++ x :: s) (hy : y ∈ s) (hxy : G.IsLink e x y) :
    q e ≤ backWeight G w (p ++ [x]) y := by
  obtain ⟨es, hnd, hmem, hes⟩ := h.label p x s hl y hy
  obtain ⟨es₁, es₂, rfl⟩ := List.append_of_mem ((hmem e).2 hxy)
  rw [hes es₁ e es₂ rfl, h.backWeight_append hG hl hnd hmem]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, ← add_assoc]
  refine le_add_of_nonneg_right (List.sum_nonneg fun a ha => ?_)
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
  exact hw f (IsLink.edge_mem ((hmem f).1 (by simp [hf])))

/-- With positive weights, `G` is connected if and only if each node of the order other than the
first has a positive total weight of edges to the nodes before it. -/
theorem IsScan.connected_iff [IsOrderedCancelAddMonoid K] (hG : IsMultigraph G)
    (hw : ∀ e ∈ E(G), 0 < w e) (h : IsScan G w l q) :
    Connected G ↔ ∀ p x s, l = p ++ x :: s → p ≠ [] → 0 < backWeight G w p x := by
  constructor
  · intro hc p x s hl hp
    obtain ⟨hxV, hxp⟩ := h.next_mem hl
    by_contra hx
    have hx0 : backWeight G w p x = 0 :=
      (eq_or_lt_of_le (backWeight_nonneg (fun e he => (hw e he).le) p x)).elim Eq.symm
        fun h => absurd h hx
    have hcut : G.edgeCut {v | v ∈ p} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun e he => ?_
      obtain ⟨u, v, huv, hu, hv⟩ := mem_edgeCut_iff.1 he
      simp only [Set.mem_ofPred_eq] at hu hv
      have hpos := (backWeight_pos_iff hG hw).2 ⟨u, hu, e, huv⟩
      rcases List.mem_cons.1 (h.mem_rest hl huv.right_mem hv) with rfl | hvs
      · exact hx hpos
      · exact absurd (hpos.trans_le (h.largest p x s hl v hvs)) hx
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil p hp
    have haV : a ∈ V(G) := (h.mem_iff a).1 (by simp [hl, ha])
    exact hxp ((hc a haV x hxV).mem_of_edgeCut_eq_empty hcut ha)
  · intro hpos
    have key : ∀ p s, l = p ++ s → ∀ u ∈ p, ∀ v ∈ p, Joined G u v := by
      intro p
      induction p using List.reverseRecOn with
      | nil => simp
      | append_singleton p x ih =>
        intro s hl
        rw [List.append_assoc, List.singleton_append] at hl
        have hx : ∀ u ∈ p, Joined G u x := by
          intro u hu
          obtain ⟨z, hz, e, he⟩ :=
            (backWeight_pos_iff hG hw).1 (hpos p x s hl (List.ne_nil_of_mem hu))
          exact (ih _ hl u hu z hz).trans (.of_isLink he)
        intro u hu v hv
        simp only [List.mem_append, List.mem_singleton] at hu hv
        rcases hu with hu | rfl <;> rcases hv with hv | rfl
        exacts [ih _ hl u hu v hv, hx u hu, (hx v hv).symm, .refl _]
    exact fun u hu v hv => key l [] (by simp) u ((h.mem_iff u).2 hu) v ((h.mem_iff v).2 hv)

end Ordered

end Nagamochi1992
