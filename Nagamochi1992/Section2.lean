module

public import Nagamochi1992.Cuts
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! # Section 2: cuts, degrees and edge-connectivity -/

@[expose] public section

namespace Nagamochi1992

open Graph

variable {α β : Type*} {G : Graph α β}

/-! ### Cuts -/

/-- For a set `X` of nodes, neither empty nor full, removing `E(X)` leaves a disconnected graph. -/
theorem isCut_edgeCut_of_ne {X : Set α} (hX : X ⊆ V(G)) (hne : X.Nonempty) (hV : X ≠ V(G)) :
    IsCut G (G.edgeCut X) :=
  ⟨edgeCut_subset_edgeSet, not_connected_deleteEdges_iff.2 ⟨X, hX, hne, hV, subset_rfl⟩⟩

set_option linter.unusedVariables false in
/-- **Section 2** (`sec2:cut`). "Any `E(X) ≠ ∅` is a cut." -/
theorem isCut_edgeCut (hG : IsMultigraph G) {X : Set α} (hX : X ⊆ V(G))
    (hE : (G.edgeCut X).Nonempty) : IsCut G (G.edgeCut X) := by
  obtain ⟨e, he⟩ := hE
  obtain ⟨u, v, huv, hu, hv⟩ := mem_edgeCut_iff.1 he
  exact isCut_edgeCut_of_ne hX ⟨u, hu⟩ fun h => hv (h ▸ huv.right_mem)

/-- **(2.1)** (`eq:2.1`). `G` is `k`-edge-connected if and only if `|E(X)| ≥ k` for all `X ⊆ V` with
`X ≠ ∅, V`. -/
theorem equation2_1 (hG : IsMultigraph G) (k : ℕ) :
    IsEdgeConnected G k ↔
      ∀ X ⊆ V(G), X.Nonempty → X ≠ V(G) → k ≤ (G.edgeCut X).ncard := by
  constructor
  · intro h X hX hne hV
    by_contra! hlt
    exact (isCut_edgeCut_of_ne hX hne hV).2 (h _ edgeCut_subset_edgeSet hlt)
  · intro h F hF hlt
    by_contra hc
    obtain ⟨X, hX, hne, hV, hXF⟩ := not_connected_deleteEdges_iff.1 hc
    exact absurd ((h X hX hne hV).trans (Set.ncard_le_ncard hXF (hG.finite_edgeSet.subset hF)))
      hlt.not_ge

/-! ### The edge-connectivity -/

theorem IsMultigraph.nonempty_vertexSet (hG : IsMultigraph G) : V(G).Nonempty :=
  Set.nonempty_of_ncard_ne_zero (by have := hG.two_le_ncard; omega)

theorem IsMultigraph.singleton_ne_vertexSet (hG : IsMultigraph G) (x : α) : {x} ≠ V(G) := by
  intro h
  have := hG.two_le_ncard
  rw [← h, Set.ncard_singleton] at this
  omega

/-- `λ(G)` is the least number of edges `|E(X)|` between a set `X` of nodes, neither empty nor full,
and its complement. -/
theorem isLeast_edgeConnectivity (hG : IsMultigraph G) :
    IsLeast {k | ∃ X ⊆ V(G), X.Nonempty ∧ X ≠ V(G) ∧ (G.edgeCut X).ncard = k}
      (edgeConnectivity G) := by
  obtain ⟨x, hx⟩ := hG.nonempty_vertexSet
  have hne : {k | ∃ X ⊆ V(G), X.Nonempty ∧ X ≠ V(G) ∧ (G.edgeCut X).ncard = k}.Nonempty :=
    ⟨_, {x}, Set.singleton_subset_iff.2 hx, Set.singleton_nonempty x,
      hG.singleton_ne_vertexSet x, rfl⟩
  have hset : {k | IsEdgeConnected G k} =
      Set.Iic (sInf {k | ∃ X ⊆ V(G), X.Nonempty ∧ X ≠ V(G) ∧ (G.edgeCut X).ncard = k}) := by
    ext k
    rw [Set.mem_ofPred_eq, equation2_1 hG, Set.mem_Iic]
    refine ⟨fun h => ?_, fun h X hX hXne hV => h.trans (Nat.sInf_le ⟨X, hX, hXne, hV, rfl⟩)⟩
    obtain ⟨X, hX, hXne, hV, hcard⟩ := Nat.sInf_mem hne
    exact hcard ▸ h X hX hXne hV
  rw [edgeConnectivity, hset, csSup_Iic]
  exact ⟨Nat.sInf_mem hne, fun k hk => Nat.sInf_le hk⟩

/-- `G` is `k`-edge-connected if and only if `λ(G) ≥ k`. -/
theorem isEdgeConnected_iff_le (hG : IsMultigraph G) {k : ℕ} :
    IsEdgeConnected G k ↔ k ≤ edgeConnectivity G := by
  obtain ⟨⟨X, hX, hne, hV, hcard⟩, hmin⟩ := isLeast_edgeConnectivity hG
  rw [equation2_1 hG]
  exact ⟨fun h => hcard ▸ h X hX hne hV,
    fun h Y hY hYne hYV => h.trans (hmin ⟨Y, hY, hYne, hYV, rfl⟩)⟩

/-- `λ(G) ≤ |E(X)|` for a set `X` of nodes, neither empty nor full. -/
theorem edgeConnectivity_le_ncard_edgeCut (hG : IsMultigraph G) {X : Set α} (hX : X ⊆ V(G))
    (hne : X.Nonempty) (hV : X ≠ V(G)) : edgeConnectivity G ≤ (G.edgeCut X).ncard :=
  (isLeast_edgeConnectivity hG).2 ⟨X, hX, hne, hV, rfl⟩

/-- **Section 2** (`sec2:lambda`). `λ(G)` is the only `k` such that `G` is `k`-edge-connected but
not `(k + 1)`-edge-connected. -/
theorem edgeConnectivity_eq_iff (hG : IsMultigraph G) (k : ℕ) :
    edgeConnectivity G = k ↔ IsEdgeConnected G k ∧ ¬ IsEdgeConnected G (k + 1) := by
  rw [isEdgeConnected_iff_le hG, isEdgeConnected_iff_le hG]
  omega

/-- A cut has at least `λ(G)` edges. -/
theorem edgeConnectivity_le_ncard (hG : IsMultigraph G) {F : Set β} (hF : IsCut G F) :
    edgeConnectivity G ≤ F.ncard := by
  by_contra! h
  exact hF.2 ((isEdgeConnected_iff_le hG).2 le_rfl F hF.1 h)

/-- **Section 2** (`sec2:minimum-cut`). "A cut `F` is minimum if and only if `|F| = λ(G)` holds." -/
theorem isMinimumCut_iff (hG : IsMultigraph G) {F : Set β} (hF : IsCut G F) :
    IsMinimumCut G F ↔ F.ncard = edgeConnectivity G := by
  constructor
  · intro h
    obtain ⟨X, hX, hne, hV, hcard⟩ := (isLeast_edgeConnectivity hG).1
    exact le_antisymm (hcard ▸ h.2 _ (isCut_edgeCut_of_ne hX hne hV))
      (edgeConnectivity_le_ncard hG hF)
  · exact fun h => ⟨hF, fun F' hF' => h.trans_le (edgeConnectivity_le_ncard hG hF')⟩

/-- `λ(G) ≤ λ(x, y; G)`. -/
theorem edgeConnectivity_le_localConnectivity (hG : IsMultigraph G) {x y : α} (hx : x ∈ V(G))
    (hy : y ∈ V(G)) (hxy : x ≠ y) : edgeConnectivity G ≤ localConnectivity G x y := by
  obtain ⟨X, hX, hxX, hyX, hcard⟩ := exists_ncard_edgeCut_eq_localConnectivity hG hx hxy
  exact hcard ▸ edgeConnectivity_le_ncard_edgeCut hG hX ⟨x, hxX⟩ fun h => hyX (h ▸ hy)

/-- **(2.2)** (`eq:2.2`). `λ(G) = min {λ(x, y; G) | x, y ∈ V, x ≠ y}`. -/
theorem equation2_2 (hG : IsMultigraph G) :
    IsLeast {k | ∃ x ∈ V(G), ∃ y ∈ V(G), x ≠ y ∧ localConnectivity G x y = k}
      (edgeConnectivity G) := by
  constructor
  · obtain ⟨X, hX, ⟨x, hxX⟩, hV, hcard⟩ := (isLeast_edgeConnectivity hG).1
    obtain ⟨y, hyV, hyX⟩ := Set.exists_of_ssubset (hX.ssubset_of_ne hV)
    have hxy : x ≠ y := fun h => hyX (h ▸ hxX)
    exact ⟨x, hX hxX, y, hyV, hxy, le_antisymm
      ((localConnectivity_le_ncard_edgeCut hxX hyX).trans_eq hcard)
      (edgeConnectivity_le_localConnectivity hG (hX hxX) hyV hxy)⟩
  · rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
    exact edgeConnectivity_le_localConnectivity hG hx hy hxy

theorem minDegree_le {x : α} (hx : x ∈ V(G)) : minDegree G ≤ (G.edgeCut {x}).ncard :=
  Nat.sInf_le ⟨x, hx, rfl⟩

/-- Some node has the minimum degree. -/
theorem exists_ncard_edgeCut_eq_minDegree (hG : IsMultigraph G) :
    ∃ x ∈ V(G), (G.edgeCut {x}).ncard = minDegree G :=
  Nat.sInf_mem (hG.nonempty_vertexSet.image _)

theorem edgeConnectivity_le_minDegree (hG : IsMultigraph G) :
    edgeConnectivity G ≤ minDegree G := by
  obtain ⟨x, hx, hdeg⟩ := exists_ncard_edgeCut_eq_minDegree hG
  exact hdeg ▸ edgeConnectivity_le_ncard_edgeCut hG (Set.singleton_subset_iff.2 hx)
    (Set.singleton_nonempty x) (hG.singleton_ne_vertexSet x)

/-- The sum of the degrees is `2|E|`, as every edge has two ends. -/
theorem sum_ncard_edgeCut_singleton (hG : IsMultigraph G) :
    ∑ x ∈ hG.finite_vertexSet.toFinset, (G.edgeCut {x}).ncard = 2 * E(G).ncard := by
  classical
  have hdeg : ∀ x ∈ hG.finite_vertexSet.toFinset, (G.edgeCut {x}).ncard =
      (hG.finite_edgeSet.toFinset.bipartiteAbove (fun x e => e ∈ G.edgeCut {x}) x).card := by
    intro x _
    rw [← Set.ncard_coe_finset]
    congr 1
    ext e
    simp only [Finset.coe_bipartiteAbove, Set.mem_ofPred_eq, Set.Finite.mem_toFinset]
    exact ⟨fun h => ⟨edgeCut_subset_edgeSet h, h⟩, fun h => h.2⟩
  have hends : ∀ e ∈ hG.finite_edgeSet.toFinset,
      (hG.finite_vertexSet.toFinset.bipartiteBelow (fun x e => e ∈ G.edgeCut {x}) e).card = 2 := by
    intro e he
    obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet ((Set.Finite.mem_toFinset _).1 he)
    have hne : u ≠ v := fun h => hG.not_isLink_self e v (h ▸ huv)
    rw [← Finset.card_pair hne]
    congr 1
    ext x
    simp only [Finset.mem_bipartiteBelow, Set.Finite.mem_toFinset, huv.mem_edgeCut_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩
      · exact .inl h.symm
      · exact .inr h.symm
    · rintro (rfl | rfl)
      · exact ⟨huv.left_mem, .inl ⟨rfl, hne.symm⟩⟩
      · exact ⟨huv.right_mem, .inr ⟨rfl, hne⟩⟩
  rw [Finset.sum_congr rfl hdeg, Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow,
    Finset.sum_congr rfl hends, Finset.sum_const, smul_eq_mul, mul_comm,
    Set.ncard_eq_toFinset_card _ hG.finite_edgeSet]

theorem ncard_mul_minDegree_le (hG : IsMultigraph G) :
    V(G).ncard * minDegree G ≤ 2 * E(G).ncard := by
  rw [← sum_ncard_edgeCut_singleton hG, Set.ncard_eq_toFinset_card _ hG.finite_vertexSet,
    ← smul_eq_mul]
  exact Finset.card_nsmul_le_sum _ _ _ fun x hx => minDegree_le ((Set.Finite.mem_toFinset _).1 hx)

/-- **(2.3)** (`eq:2.3`). `λ(G) ≤ δ(G) ≤ 2|E|/|V|`. -/
theorem equation2_3 (hG : IsMultigraph G) :
    edgeConnectivity G ≤ minDegree G ∧
      (minDegree G : ℚ) ≤ 2 * E(G).ncard / V(G).ncard := by
  refine ⟨edgeConnectivity_le_minDegree hG, ?_⟩
  have hV : (0 : ℚ) < V(G).ncard := by
    have := hG.two_le_ncard
    exact_mod_cast (by omega : 0 < V(G).ncard)
  rw [le_div_iff₀ hV, mul_comm]
  exact_mod_cast ncard_mul_minDegree_le hG

/-- **Section 1** (`sec1:few-edges`). "`k|V|/2 > |E|` trivially implies that `G` is not
`k`-edge-connected." -/
theorem not_isEdgeConnected_of_card_lt (hG : IsMultigraph G) {k : ℕ}
    (h : (E(G).ncard : ℚ) < k * V(G).ncard / 2) : ¬ IsEdgeConnected G k := by
  intro hk
  have hδ : (k : ℚ) ≤ 2 * E(G).ncard / V(G).ncard :=
    (Nat.cast_le.2 (((isEdgeConnected_iff_le hG).1 hk).trans (equation2_3 hG).1)).trans
      (equation2_3 hG).2
  have hV : (0 : ℚ) < V(G).ncard := by
    have := hG.two_le_ncard
    exact_mod_cast (by omega : 0 < V(G).ncard)
  rw [le_div_iff₀ hV] at hδ
  linarith

end Nagamochi1992
