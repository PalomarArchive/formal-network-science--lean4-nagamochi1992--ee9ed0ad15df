module

public import Nagamochi1992.Section4.Testec
public import Nagamochi1992.External.MaxFlowMinCut.Undirected
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Section 5: networks, minimum cuts and maximum flows -/

@[expose] public section

namespace Nagamochi1992

open Graph External.MaxFlowMinCut

variable {α β : Type*} {G : Graph α β} {c : β → ℝ}

/-! ### Minimum cuts and sets of nodes -/

theorem IsNetwork.capacity_mono (hN : IsNetwork G c) {F F' : Set β} (hF : F ⊆ F')
    (hF' : F' ⊆ E(G)) : capacity c F ≤ capacity c F' :=
  Nagamochi1992.capacity_mono (hN.finite_edgeSet.subset hF') hF
    fun e he => (hN.capacity_pos e (hF' he)).le

theorem IsNetwork.capacity_nonneg (hN : IsNetwork G c) {F : Set β} (hF : F ⊆ E(G)) :
    0 ≤ capacity c F :=
  finsum_nonneg fun e => finsum_nonneg fun he => (hN.capacity_pos e (hF he)).le

/-- Among the sets of nodes of `G` with some property, one has the least capacity of `E(X)`. -/
private theorem exists_isLeast_capacity_edgeCut (hN : IsNetwork G c) {P : Set α → Prop}
    (hP : ∃ X ⊆ V(G), P X) :
    ∃ X ⊆ V(G), P X ∧ ∀ Y ⊆ V(G), P Y → capacity c (G.edgeCut X) ≤ capacity c (G.edgeCut Y) := by
  have hfin : {X | X ⊆ V(G) ∧ P X}.Finite :=
    hN.finite_vertexSet.finite_subsets.subset fun X hX => hX.1
  obtain ⟨X, hX, hmin⟩ := hfin.exists_minimalFor (fun X => capacity c (G.edgeCut X)) _ hP
  exact ⟨X, hX.1, hX.2, fun Y hY hPY => (le_total _ _).elim id fun h => hmin ⟨hY, hPY⟩ h⟩

/-- `c(N)` is the minimum of the capacities of the cuts, and also that of the capacities of the sets
`E(X)` with `X ≠ ∅, V`. -/
theorem isLeast_minCut (hN : IsNetwork G c) :
    IsLeast (capacity c '' {F | IsCut G F}) (minCut G c) ∧
      IsLeast {k | ∃ X ⊆ V(G), X.Nonempty ∧ X ≠ V(G) ∧ capacity c (G.edgeCut X) = k}
        (minCut G c) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := (Set.one_lt_ncard hN.finite_vertexSet).1 hN.two_le_ncard
  obtain ⟨X, hXV, ⟨hne, hV⟩, hmin⟩ := exists_isLeast_capacity_edgeCut hN
    (P := fun X => X.Nonempty ∧ X ≠ V(G)) ⟨{x}, Set.singleton_subset_iff.2 hx, ⟨x, rfl⟩,
      fun h => hxy (Set.mem_singleton_iff.1 (h ▸ hy)).symm⟩
  have hleast : IsLeast (capacity c '' {F | IsCut G F}) (capacity c (G.edgeCut X)) := by
    refine ⟨⟨_, isCut_edgeCut_of_ne hXV hne hV, rfl⟩, ?_⟩
    rintro _ ⟨F, hF, rfl⟩
    obtain ⟨Y, hYV, hY, hY', hYF⟩ := not_connected_deleteEdges_iff.1 hF.2
    exact (hmin Y hYV ⟨hY, hY'⟩).trans (hN.capacity_mono hYF hF.1)
  have heq : minCut G c = capacity c (G.edgeCut X) := hleast.csInf_eq
  rw [heq]
  refine ⟨hleast, ⟨X, hXV, hne, hV, rfl⟩, ?_⟩
  rintro _ ⟨Y, hYV, hY, hY', rfl⟩
  exact hmin Y hYV ⟨hY, hY'⟩

/-- `c(N) ≤ ∑_{e ∈ E(X)} c(e)` when `X` is neither empty nor full. -/
theorem minCut_le_capacity_edgeCut (hN : IsNetwork G c) {X : Set α} (hX : X ⊆ V(G))
    (hne : X.Nonempty) (hV : X ≠ V(G)) : minCut G c ≤ capacity c (G.edgeCut X) :=
  (isLeast_minCut hN).2.2 ⟨X, hX, hne, hV, rfl⟩

/-- `c(N) = ∑_{e ∈ E(X)} c(e)` for some set `X` of nodes, neither empty nor full. -/
theorem exists_capacity_edgeCut_eq_minCut (hN : IsNetwork G c) :
    ∃ X ⊆ V(G), X.Nonempty ∧ X ≠ V(G) ∧ capacity c (G.edgeCut X) = minCut G c :=
  (isLeast_minCut hN).2.1

/-- `c(x, y; N)`, the value of a minimum capacity cut separating `x` and `y`. -/
noncomputable def localMinCut (G : Graph α β) (c : β → ℝ) (x y : α) : ℝ :=
  sInf (capacity c '' {F | F ⊆ E(G) ∧ ¬ Joined (G.deleteEdges F) x y})

/-- `c(x, y; N)` is the minimum of the capacities of the sets `E(X)` with `x ∈ X` and `y ∉ X`. -/
theorem isLeast_localMinCut (hN : IsNetwork G c) {x y : α} (hx : x ∈ V(G)) (hxy : x ≠ y) :
    IsLeast (capacity c '' {F | F ⊆ E(G) ∧ ¬ Joined (G.deleteEdges F) x y})
        (localMinCut G c x y) ∧
      IsLeast {k | ∃ X ⊆ V(G), x ∈ X ∧ y ∉ X ∧ capacity c (G.edgeCut X) = k}
        (localMinCut G c x y) := by
  obtain ⟨X, hXV, ⟨hxX, hyX⟩, hmin⟩ := exists_isLeast_capacity_edgeCut hN
    (P := fun X => x ∈ X ∧ y ∉ X) ⟨{x}, Set.singleton_subset_iff.2 hx, rfl,
      fun h => hxy (Set.mem_singleton_iff.1 h).symm⟩
  have hleast : IsLeast (capacity c '' {F | F ⊆ E(G) ∧ ¬ Joined (G.deleteEdges F) x y})
      (capacity c (G.edgeCut X)) := by
    refine ⟨⟨_, ⟨edgeCut_subset_edgeSet, not_joined_deleteEdges_edgeCut hxX hyX⟩, rfl⟩, ?_⟩
    rintro _ ⟨F, hF, rfl⟩
    obtain ⟨Y, hYV, hxY, hyY, hYF⟩ := (not_joined_deleteEdges_iff hx).1 hF.2
    exact (hmin Y hYV ⟨hxY, hyY⟩).trans (hN.capacity_mono hYF hF.1)
  have heq : localMinCut G c x y = capacity c (G.edgeCut X) := hleast.csInf_eq
  rw [heq]
  refine ⟨hleast, ⟨X, hXV, hxX, hyX, rfl⟩, ?_⟩
  rintro _ ⟨Y, hYV, hxY, hyY, rfl⟩
  exact hmin Y hYV ⟨hxY, hyY⟩

/-- `c(x, y; N) ≤ ∑_{e ∈ E(X)} c(e)` when `x ∈ X` and `y ∉ X`. -/
theorem localMinCut_le_capacity_edgeCut (hN : IsNetwork G c) {X : Set α} {x y : α}
    (hX : X ⊆ V(G)) (hx : x ∈ X) (hy : y ∉ X) :
    localMinCut G c x y ≤ capacity c (G.edgeCut X) :=
  (isLeast_localMinCut (y := y) hN (hX hx) fun h => hy (h ▸ hx)).2.2 ⟨X, hX, hx, hy, rfl⟩

/-- **Section 5** (`sec5:max-flow-min-cut`), the max-flow min-cut theorem:
`f(x, y; N) = c(x, y; N)` for `x, y ∈ V` with `x ≠ y`, and both are attained. -/
theorem maxFlow_eq_localMinCut (hN : IsNetwork G c) {x y : α} (hx : x ∈ V(G)) (hy : y ∈ V(G))
    (hxy : x ≠ y) :
    maxFlow G c x y = localMinCut G c x y ∧
      (∃ f, IsFlow G c x y f ∧ outflow G f x = maxFlow G c x y) ∧
      ∃ F ⊆ E(G), ¬ Joined (G.deleteEdges F) x y ∧ capacity c F = localMinCut G c x y := by
  obtain ⟨⟨⟨F, ⟨hFE, hF⟩, hFc⟩, -⟩, ⟨X, hXV, hxX, hyX, hX⟩, hmin⟩ := isLeast_localMinCut hN hx hxy
  obtain ⟨f, hf, Y, hYV, hxY, hyY, hfY⟩ := exists_isFlow_outflow_eq_capacity hN hx hy hxy
  have hle : ∀ f', IsFlow G c x y f' → outflow G f' x ≤ localMinCut G c x y := fun f' hf' =>
    (outflow_le_capacity hN.toIsMultigraph hf' hXV hxX hyX).trans_eq hX
  have hval : outflow G f x = localMinCut G c x y :=
    le_antisymm (hle f hf) (hfY ▸ hmin ⟨Y, hYV, hxY, hyY, rfl⟩)
  have hmax : maxFlow G c x y = localMinCut G c x y := by
    refine IsGreatest.csSup_eq ⟨⟨f, hf, hval⟩, ?_⟩
    rintro _ ⟨f', hf', rfl⟩
    exact hle f' hf'
  exact ⟨hmax, ⟨f, hf, hval.trans hmax.symm⟩, F, hFE, hF, hFc⟩

/-- **Section 5** (`sec5:minimum-cut`). `c(N) = min {c(x, y; N) | x, y ∈ V, x ≠ y}`. -/
theorem minCut_eq_min_localMinCut (hN : IsNetwork G c) :
    IsLeast {k | ∃ x ∈ V(G), ∃ y ∈ V(G), x ≠ y ∧ localMinCut G c x y = k} (minCut G c) := by
  constructor
  · obtain ⟨X, hXV, ⟨x, hx⟩, hV, hX⟩ := exists_capacity_edgeCut_eq_minCut hN
    obtain ⟨y, hyV, hyX⟩ := Set.exists_of_ssubset (hXV.ssubset_of_ne hV)
    have hxy : x ≠ y := fun h => hyX (h ▸ hx)
    refine ⟨x, hXV hx, y, hyV, hxy, le_antisymm ?_ ?_⟩
    · exact hX ▸ localMinCut_le_capacity_edgeCut hN hXV hx hyX
    · obtain ⟨Y, hYV, hxY, hyY, hY⟩ := (isLeast_localMinCut hN (hXV hx) hxy).2.1
      exact hY ▸ minCut_le_capacity_edgeCut hN hYV ⟨x, hxY⟩ fun h => hyY (h ▸ hyV)
  · rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
    obtain ⟨Y, hYV, hxY, hyY, hY⟩ := (isLeast_localMinCut hN hx hxy).2.1
    exact hY ▸ minCut_le_capacity_edgeCut hN hYV ⟨x, hxY⟩ fun h => hyY (h ▸ hy)

/-- **Section 5** (`sec5:minimum-flow`). `c(N) = f(N) = min {f(x, y; N) | x, y ∈ V, x ≠ y}`. -/
theorem minCut_eq_min_maxFlow (hN : IsNetwork G c) :
    IsLeast {k | ∃ x ∈ V(G), ∃ y ∈ V(G), x ≠ y ∧ maxFlow G c x y = k} (minCut G c) := by
  convert minCut_eq_min_localMinCut hN using 1
  ext k
  constructor <;> rintro ⟨x, hx, y, hy, hxy, h⟩ <;> refine ⟨x, hx, y, hy, hxy, ?_⟩
  · rw [← h, (maxFlow_eq_localMinCut hN hx hy hxy).1]
  · rw [← h, (maxFlow_eq_localMinCut hN hx hy hxy).1]

/-- A multigraph is the network whose edges all have capacity `1`: its cuts have the capacity
`|F|`. -/
theorem capacity_one (F : Set β) : capacity (fun _ => 1) F = F.ncard := by
  rw [capacity]
  by_cases hF : F.Finite
  · rw [finsum_mem_eq_finite_toFinset_sum _ hF, Finset.sum_const, nsmul_one,
      Set.ncard_eq_toFinset_card _ hF]
  · have hF' : F.Infinite := hF
    rw [hF'.ncard, finsum_mem_eq_zero_of_infinite]
    · simp
    · convert hF'
      ext
      simp

theorem isNetwork_one (hG : IsMultigraph G) : IsNetwork G (fun _ => 1) :=
  ⟨hG, fun _ _ => one_pos⟩

/-- The minimum cut of the network of unit capacities is the edge-connectivity. -/
theorem minCut_one (hG : IsMultigraph G) : minCut G (fun _ => 1) = edgeConnectivity G := by
  have hN := isNetwork_one hG
  obtain ⟨X, hXV, hne, hV, hX⟩ := exists_capacity_edgeCut_eq_minCut hN
  rw [capacity_one] at hX
  rw [← hX, Nat.cast_inj, eq_comm, edgeConnectivity_eq_iff hG, equation2_1 hG, equation2_1 hG]
  refine ⟨fun Y hYV hY hY' => ?_, fun h => absurd (h X hXV hne hV) (by omega)⟩
  have := minCut_le_capacity_edgeCut hN hYV hY hY'
  rw [← hX, capacity_one] at this
  exact_mod_cast this

/-- The multigraph `G(N) = (V, E')` of a network with integer capacities: each edge `e` is replaced
by `c(e)` parallel edges `(e, 0), …, (e, c(e) - 1)`, which the paper calls `e^1, …, e^{c(e)}`. -/
def expand (G : Graph α β) (c : β → ℕ) : Graph α (β × ℕ) where
  vertexSet := V(G)
  IsLink e x y := G.IsLink e.1 x y ∧ e.2 < c e.1
  isLink_symm := fun e _ => ⟨fun _ _ h => ⟨h.1.symm, h.2⟩⟩
  eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h h' => h.1.left_eq_or_eq h'.1
  left_mem_of_isLink := fun _ _ _ h => h.1.left_mem

/-- A set `F` of edges, each replaced by `c(e)` edges, gives `∑_{e ∈ F} c(e)` edges. -/
private theorem ncard_setOf_lt (c : β → ℕ) {F : Set β} (hF : F.Finite) :
    {p : β × ℕ | p.1 ∈ F ∧ p.2 < c p.1}.Finite ∧
      {p : β × ℕ | p.1 ∈ F ∧ p.2 < c p.1}.ncard = ∑ᶠ e ∈ F, c e := by
  classical
  lift F to Finset β using hF
  have h : {p : β × ℕ | p.1 ∈ (F : Set β) ∧ p.2 < c p.1} =
      ↑((F.sigma fun e => Finset.range (c e)).map (Equiv.sigmaEquivProd β ℕ).toEmbedding) := by
    ext ⟨e, i⟩
    simp
  rw [h]
  refine ⟨Finset.finite_toSet _, ?_⟩
  rw [Set.ncard_coe_finset, Finset.card_map, Finset.card_sigma, finsum_mem_coe_finset]
  simp

private theorem edgeSet_expand (c : β → ℕ) :
    E(expand G c) = {p : β × ℕ | p.1 ∈ E(G) ∧ p.2 < c p.1} := by
  ext p
  constructor
  · intro h
    obtain ⟨x, y, h⟩ := exists_isLink_of_mem_edgeSet h
    exact ⟨h.1.edge_mem, h.2⟩
  · rintro ⟨h, hp⟩
    obtain ⟨x, y, h⟩ := exists_isLink_of_mem_edgeSet h
    exact IsLink.edge_mem (G := expand G c) (x := x) (y := y) ⟨h, hp⟩

private theorem edgeCut_expand (c : β → ℕ) (X : Set α) :
    (expand G c).edgeCut X = {p : β × ℕ | p.1 ∈ G.edgeCut X ∧ p.2 < c p.1} := by
  ext p
  simp only [mem_edgeCut_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨u, v, h, hu, hv⟩ => ⟨⟨u, v, h.1, hu, hv⟩, h.2⟩,
    fun ⟨⟨u, v, h, hu, hv⟩, hp⟩ => ⟨u, v, ⟨h, hp⟩, hu, hv⟩⟩

theorem isMultigraph_expand (hG : IsMultigraph G) (c : β → ℕ) : IsMultigraph (expand G c) where
  finite_vertexSet := hG.finite_vertexSet
  finite_edgeSet := by
    rw [edgeSet_expand]
    exact (ncard_setOf_lt c hG.finite_edgeSet).1
  not_isLink_self e x h := hG.not_isLink_self e.1 x h.1
  two_le_ncard := hG.two_le_ncard

/-- `E(X)` has in `G(N)` as many edges as its capacity in `N`. -/
theorem capacity_edgeCut_expand (hG : IsMultigraph G) (c : β → ℕ) (X : Set α) :
    capacity (fun _ => 1) ((expand G c).edgeCut X) = capacity (fun e => c e) (G.edgeCut X) := by
  rw [capacity_one, edgeCut_expand, (ncard_setOf_lt c (hG.finite_edgeCut X)).2, capacity,
    Nat.cast_finsum_mem (hG.finite_edgeCut X)]

/-- **Section 5** (`sec5:integer`). A network with integer capacities is equivalently represented by
`G(N)`: `c(N) = λ(G(N))`. Moreover `G(N)` has `∑ c(e)` edges. -/
theorem minCut_eq_edgeConnectivity_expand (hG : IsMultigraph G) {c : β → ℕ}
    (hc : ∀ e ∈ E(G), 0 < c e) :
    IsMultigraph (expand G c) ∧ E(expand G c).ncard = ∑ᶠ e ∈ E(G), c e ∧
      minCut G (fun e => c e) = edgeConnectivity (expand G c) := by
  have hE := isMultigraph_expand hG c
  refine ⟨hE, ?_, ?_⟩
  · rw [edgeSet_expand, (ncard_setOf_lt c hG.finite_edgeSet).2]
  · have hN : IsNetwork G (fun e => (c e : ℝ)) := ⟨hG, fun e he => Nat.cast_pos.2 (hc e he)⟩
    rw [← minCut_one hE]
    refine IsLeast.unique (isLeast_minCut hN).2 ?_
    convert (isLeast_minCut (isNetwork_one hE)).2 using 1
    simp only [capacity_edgeCut_expand hG]
    rfl

open Filter Asymptotics in
/-- A polynomial is smaller than the powers of `2` at some number. -/
private theorem exists_eval_lt_two_pow (p : Polynomial ℕ) : ∃ n : ℕ, p.eval n < 2 ^ n := by
  have h : (fun n : ℕ => ((p.eval n : ℕ) : ℝ)) =o[atTop] fun n : ℕ => (2 : ℝ) ^ n := by
    simp only [Polynomial.eval_eq_sum_range, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
    refine IsLittleO.fun_sum fun i _ => ?_
    exact (isLittleO_pow_const_const_pow_of_one_lt i one_lt_two).const_mul_left _
  obtain ⟨n, hn⟩ := (h.bound (c := 1 / 2) (by norm_num)).exists
  refine ⟨n, ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)] at hn
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have : ((p.eval n : ℕ) : ℝ) < (2 : ℝ) ^ n := by linarith
  exact_mod_cast this

/-- **Section 5** (`sec5:not-polynomial`). The bound `(∑ c(e))|V|` for TESTEC on `G(N)` "is not
polynomial in `∑ log c(e)`": on any graph with an edge, no polynomial in the size of the network,
with the capacities written in binary, bounds it. -/
theorem not_polynomial_in_log_capacity (hG : IsMultigraph G) (hE : E(G).Nonempty)
    (p : Polynomial ℕ) :
    ∃ c : β → ℕ, (∀ e ∈ E(G), 0 < c e) ∧
      p.eval (V(G).ncard + E(G).ncard + ∑ᶠ e ∈ E(G), Nat.log 2 (c e)) <
        (∑ᶠ e ∈ E(G), c e) * V(G).ncard := by
  classical
  obtain ⟨e₀, he₀⟩ := hE
  obtain ⟨n, hn⟩ := exists_eval_lt_two_pow
    (p.comp (Polynomial.C (V(G).ncard + E(G).ncard) + Polynomial.X))
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X] at hn
  set c : β → ℕ := fun e => if e = e₀ then 2 ^ n else 1 with hc
  have hc₀ : c e₀ = 2 ^ n := ite_eq_left rfl
  have hmem := hG.finite_edgeSet.mem_toFinset.2 he₀
  have hlog : ∑ᶠ e ∈ E(G), Nat.log 2 (c e) = n := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hG.finite_edgeSet, Finset.sum_eq_single_of_mem e₀ hmem,
      hc₀, Nat.log_pow one_lt_two]
    intro e _ he
    simp [hc, he]
  have hsum : 2 ^ n ≤ ∑ᶠ e ∈ E(G), c e := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hG.finite_edgeSet, ← hc₀]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
  refine ⟨c, fun e _ => ?_, ?_⟩
  · simp only [hc]
    split <;> positivity
  · rw [hlog]
    exact hn.trans_le (hsum.trans (Nat.le_mul_of_pos_right _ (by have := hG.two_le_ncard; omega)))

end Nagamochi1992
