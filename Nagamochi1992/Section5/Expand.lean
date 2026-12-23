module

public import Nagamochi1992.Section5.Labels
public import Nagamochi1992.Section5.Network

/-! # Section 5: cuts and scans of the multigraph `G(N)`

For a network `N = (G, c)` with integer capacities, a set of edges of `G` that separates two nodes
gives one of `G(N)` whose size is its capacity, and conversely; and a scan of `N` gives a scan of
`G(N)` under the same order of the nodes. -/

@[expose] public section

namespace Nagamochi1992

open Graph

variable {α β : Type*} {G : Graph α β} {c : β → ℕ}

/-- The copies `(e, 0), …, (e, c(e) - 1)` of the edges of `F`. -/
def copies (c : β → ℕ) (F : Set β) : Set (β × ℕ) := {e | e.1 ∈ F ∧ e.2 < c e.1}

theorem mem_copies {F : Set β} {e : β × ℕ} : e ∈ copies c F ↔ e.1 ∈ F ∧ e.2 < c e.1 := Iff.rfl

theorem expand_isLink {e : β × ℕ} {x y : α} :
    (expand G c).IsLink e x y ↔ G.IsLink e.1 x y ∧ e.2 < c e.1 := Iff.rfl

theorem edgeSet_expand_eq_copies : E(expand G c) = copies c E(G) := by
  ext e
  simp only [mem_copies, edge_mem_iff_exists_isLink, expand_isLink, exists_and_right]

theorem copies_subset_edgeSet {F : Set β} (hF : F ⊆ E(G)) : copies c F ⊆ E(expand G c) := by
  rw [edgeSet_expand_eq_copies]
  exact fun _ he => ⟨hF he.1, he.2⟩

theorem finite_copies {F : Set β} (hF : F.Finite) : (copies c F).Finite := by
  refine (hF.biUnion fun e _ => (Set.finite_Iio (c e)).image (Prod.mk e)).subset ?_
  rintro ⟨e, i⟩ ⟨he, hi⟩
  exact Set.mem_biUnion he ⟨i, hi, rfl⟩

/-- The number of the copies of the edges of `F` is the capacity of `F`. -/
theorem ncard_copies {F : Set β} (hF : F.Finite) : (copies c F).ncard = ∑ᶠ e ∈ F, c e := by
  rw [Set.ncard_eq_toFinset_card _ (finite_copies hF), finsum_mem_eq_finite_toFinset_sum _ hF,
    Finset.card_eq_sum_ones,
    Finset.sum_finset_product _ hF.toFinset (fun e => Finset.range (c e)) fun p => by
      simp [mem_copies]]
  simp

theorem capacity_natCast {F : Set β} (hF : F.Finite) :
    capacity (fun e => (c e : ℝ)) F = (copies c F).ncard := by
  rw [ncard_copies hF, capacity]
  exact ((Nat.castAddMonoidHom ℝ).map_finsum_mem c hF).symm

/-- If the edges of `F` separate `x` from `y` in `G`, then their copies do so in `G(N)`. -/
theorem not_joined_copies {F : Set β} {x y : α} (h : ¬ Joined (G.deleteEdges F) x y) :
    ¬ Joined ((expand G c).deleteEdges (copies c F)) x y := by
  refine fun h' => h (Relation.ReflTransGen.mono (fun u v => ?_) _ _ h')
  rintro ⟨e, he⟩
  rw [deleteEdges_isLink, expand_isLink, mem_copies] at he
  refine ⟨e.1, ?_⟩
  rw [deleteEdges_isLink]
  exact ⟨he.1.1, fun h => he.2 ⟨h, he.1.2⟩⟩

/-- If the edges of `F'` separate `x` from `y` in `G(N)`, then the edges with all their copies in
`F'` do so in `G`. -/
theorem not_joined_of_not_joined_expand {F' : Set (β × ℕ)} {x y : α}
    (h : ¬ Joined ((expand G c).deleteEdges F') x y) :
    ¬ Joined (G.deleteEdges {e ∈ E(G) | ∀ i < c e, (e, i) ∈ F'}) x y := by
  refine fun h' => h (Relation.ReflTransGen.mono (fun u v => ?_) _ _ h')
  rintro ⟨e, he⟩
  rw [deleteEdges_isLink] at he
  obtain ⟨he, hF⟩ := he
  simp only [Set.mem_ofPred_eq, not_and, not_forall] at hF
  obtain ⟨i, hi, hiF⟩ := hF he.edge_mem
  refine ⟨(e, i), ?_⟩
  rw [deleteEdges_isLink]
  exact ⟨⟨he, hi⟩, hiF⟩

/-- For integer capacities, `c(x, y; N) = λ(x, y; G(N))`. -/
theorem localMinCut_eq_localConnectivity_expand (hG : IsMultigraph G) (c : β → ℕ) {x y : α}
    (hxy : x ≠ y) :
    localMinCut G (fun e => c e) x y = localConnectivity (expand G c) x y := by
  have hsep : ¬ Joined (G.deleteEdges (G.edgeCut {x})) x y :=
    not_joined_deleteEdges_edgeCut rfl hxy.symm
  apply le_antisymm
  · have hne : {n | ∃ F ⊆ E(expand G c), ¬ Joined ((expand G c).deleteEdges F) x y ∧
        F.ncard = n}.Nonempty :=
      ⟨_, _, copies_subset_edgeSet edgeCut_subset_edgeSet, not_joined_copies hsep, rfl⟩
    obtain ⟨F', hF'E, hF', hcard⟩ := Nat.sInf_mem hne
    have hfin : F'.Finite :=
      (finite_copies hG.finite_edgeSet).subset (hF'E.trans edgeSet_expand_eq_copies.subset)
    have hbdd : BddBelow (capacity (fun e => (c e : ℝ)) ''
        {F | F ⊆ E(G) ∧ ¬ Joined (G.deleteEdges F) x y}) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨F, -, rfl⟩
      exact finsum_nonneg fun e => finsum_nonneg fun _ => Nat.cast_nonneg _
    refine (csInf_le hbdd ⟨_, ⟨Set.sep_subset _ _, not_joined_of_not_joined_expand hF'⟩, rfl⟩).trans
      ?_
    rw [capacity_natCast (hG.finite_edgeSet.subset (Set.sep_subset _ _)), localConnectivity,
      ← hcard]
    exact Nat.cast_le.2 (Set.ncard_le_ncard (fun e he => he.1.2 _ he.2) hfin)
  · refine le_csInf ⟨_, _, ⟨edgeCut_subset_edgeSet, hsep⟩, rfl⟩ ?_
    rintro _ ⟨F, ⟨hFE, hF⟩, rfl⟩
    rw [capacity_natCast (hG.finite_edgeSet.subset hFE)]
    exact Nat.cast_le.2 (Nat.sInf_le ⟨_, copies_subset_edgeSet hFE, not_joined_copies hF, rfl⟩)

/-! ### The scan of `G(N)` -/

theorem backWeight_expand (hG : IsMultigraph G) (c : β → ℕ) (p : List α) (y : α) :
    backWeight (expand G c) (fun _ => 1) p y = backWeight G c p y := by
  have h : backEdges (expand G c) p y = copies c (backEdges G p y) := by
    ext e
    simp only [mem_backEdges, mem_copies, expand_isLink, ← and_assoc, exists_and_right]
  calc backWeight (expand G c) (fun _ => 1) p y = (copies c (backEdges G p y)).ncard := by
        rw [← h, Set.ncard_eq_toFinset_card _ (h ▸ finite_copies (hG.finite_backEdges p y)),
          Finset.card_eq_sum_ones, ← finsum_mem_eq_finite_toFinset_sum]
        rfl
    _ = backWeight G c p y := ncard_copies (hG.finite_backEdges p y)

/-- The copies of the edge `e`, in increasing order. -/
def copyList (c : β → ℕ) (e : β) : List (β × ℕ) := (List.range (c e)).map (Prod.mk e)

theorem mem_copyList {e : β} {e' : β × ℕ} : e' ∈ copyList c e ↔ e'.1 = e ∧ e'.2 < c e := by
  obtain ⟨e', i⟩ := e'
  simp only [copyList, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, rfl, rfl⟩
    exact ⟨rfl, hj⟩
  · rintro ⟨rfl, hj⟩
    exact ⟨i, hj, rfl, rfl⟩

theorem nodup_flatMap_copyList {es : List β} (h : es.Nodup) : (es.flatMap (copyList c)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun e _ => List.nodup_range.map (Prod.mk_right_injective e), h.imp ?_⟩
  intro e e' hne x hx hx'
  exact hne ((mem_copyList.1 hx).1.symm.trans (mem_copyList.1 hx').1)

/-- The label of the copy `(e, i)`, the edge `e^{i+1}` of the paper, is `q(e) - c(e) + (i + 1)`. -/
def copyLabel (c q : β → ℕ) (e : β × ℕ) : ℕ := q e.1 - c e.1 + (e.2 + 1)

/-- The copies of an edge, scanned in increasing order from the label `b = q(e) - c(e)`, get the
labels `q(e) - c(e) + 1, …, q(e)`. -/
theorem partialSums_copies {q : β → ℕ} {e : β} {b : ℕ} (he : q e = b + c e) (n : ℕ) :
    PartialSums (fun _ => 1) (copyLabel c q) b ((List.range n).map (Prod.mk e)) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [List.range_succ, List.map_append, partialSums_append]
    refine ⟨ih, ?_, trivial⟩
    simp only [copyLabel, List.map_map, Function.comp_def, List.map_const', List.length_range,
      List.sum_replicate, smul_eq_mul, mul_one]
    omega

/-- When the parallel edges of the list `es` are scanned one after the other, their copies can be
scanned edge by edge, those of each edge in increasing order. -/
theorem PartialSums.expand {q : β → ℕ} {es : List β} {b : ℕ} (h : PartialSums c q b es) :
    PartialSums (fun _ => 1) (copyLabel c q) b (es.flatMap (copyList c)) := by
  induction es generalizing b with
  | nil => trivial
  | cons e es ih =>
    rw [List.flatMap_cons, partialSums_append]
    refine ⟨partialSums_copies h.1 (c e), ?_⟩
    have : ((copyList c e).map fun _ => 1).sum = c e := by
      simp [copyList, Function.comp_def]
    rw [this]
    exact ih h.2

/-- FOREST can scan `G(N)` in the order of a scan of `N`: it goes through the edges `e` between two
nodes in the order of the scan of `N`, and through the copies of each in increasing order. -/
theorem IsScan.expand (hG : IsMultigraph G) {l : List α} {q : β → ℕ} (h : IsScan G c l q) :
    IsScan (expand G c) (fun _ => 1) l (copyLabel c q) where
  nodup := h.nodup
  mem_iff := h.mem_iff
  largest p x s hl y hy := by
    rw [backWeight_expand hG, backWeight_expand hG]
    exact h.largest p x s hl y hy
  label p x s hl y hy := by
    obtain ⟨es, hnd, hmem, hes⟩ := h.label p x s hl y hy
    refine ⟨es.flatMap (copyList c), nodup_flatMap_copyList hnd, fun e => ?_, ?_⟩
    · simp only [List.mem_flatMap, mem_copyList, hmem, expand_isLink]
      constructor
      · rintro ⟨e', he', rfl, hi⟩
        exact ⟨he', hi⟩
      · rintro ⟨he, hi⟩
        exact ⟨e.1, he, rfl, hi⟩
    · rw [← partialSums_iff, backWeight_expand hG]
      exact (partialSums_iff.2 hes).expand

end Nagamochi1992
