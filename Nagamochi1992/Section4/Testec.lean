module

public import Nagamochi1992.Section4.Contraction
public import Mathlib.Data.ENat.Lattice

/-! # Section 4: the procedure TESTEC -/

@[expose] public section

namespace Nagamochi1992

open Graph

variable {α β : Type*} {G : Graph α β}

/-- A run of the loop of TESTEC goes through a sequence of contractions `G^1, …, G^{|V|-1}` of
Lemma 4.2 that starts at `G'`. Either no `δ(G^j)` is smaller than the initial value of `k`, and then
`k` and `F` do not change, or `k` ends as the minimum of the numbers `δ(G^j)`, and `F` as the set of
the edges incident to a node with the minimum degree in a graph `G^j` that attains it. -/
theorem TestecLoop.exists_isContractionSequence {i : ℕ} {G' : Graph α β} {k k₁ : ℕ∞} {F F₁ : Set β}
    (h : TestecLoop i G' k F k₁ F₁) (hG : IsMultigraph G') :
    ∃ H, IsContractionSequence G' H ∧
      ((k₁ = k ∧ F₁ = F ∧ ∀ j ∈ Set.Icc 1 (V(G').ncard - 1), k ≤ minDegree (H j)) ∨
        ∃ j ∈ Set.Icc 1 (V(G').ncard - 1), k₁ = minDegree (H j) ∧
          (∀ i ∈ Set.Icc 1 (V(G').ncard - 1), minDegree (H j) ≤ minDegree (H i)) ∧
          (minDegree (H j) : ℕ∞) < k ∧
          ∃ w ∈ V(H j), ((H j).edgeCut {w}).ncard = minDegree (H j) ∧
            F₁ = (H j).edgeCut {w}) := by
  induction h with
  | @conclusion G' k F two =>
    have hIcc : ∀ j, j ∈ Set.Icc 1 (V(G').ncard - 1) ↔ j = 1 := fun j => by
      rw [two, Set.mem_Icc]; omega
    refine ⟨fun _ => G', ⟨rfl, fun j hj hjV => by omega⟩, ?_⟩
    by_cases hk : (minDegree G' : ℕ∞) < k
    · obtain ⟨x, y, hxy, hV⟩ := Set.ncard_eq_two.1 two
      obtain ⟨-, hδ, hx, -⟩ := edgeConnectivity_of_two_nodes hG hxy hV
      refine .inr ⟨1, (hIcc 1).2 rfl, min_eq_right hk.le, fun _ _ => le_rfl, hk, x,
        by simp [hV], hx.trans hδ.symm, ?_⟩
      rw [ite_eq_left hk, edgeCut_eq_edgeSet_of_two_nodes hG hV]
    · exact .inl ⟨min_eq_left (not_lt.1 hk), ite_eq_right hk, fun _ _ => not_lt.1 hk⟩
  | @iteration i G' k k₁ F F₁ l E w u v e three_le forest mem degree_eq isLink mem_forest _ ih =>
    have hne := hG.ne_of_isLink isLink
    obtain ⟨hG', hV'⟩ := isMultigraph_contract hG three_le isLink.left_mem isLink.right_mem hne
    obtain ⟨H, hH, hcase⟩ := ih hG'
    refine ⟨_, hH.cons hG forest isLink mem_forest, ?_⟩
    have hsucc : ∀ {j}, j ∈ Set.Icc 1 (V(contract G' u v).ncard - 1) →
        j + 1 ∈ Set.Icc 1 (V(G').ncard - 1) ∧
          (if j + 1 ≤ 1 then G' else H (j + 1 - 1)) = H j := by
      intro j hj
      rw [Set.mem_Icc] at hj ⊢
      exact ⟨by omega, by rw [ite_eq_right (by omega), Nat.add_sub_cancel]⟩
    have hall : ∀ {n : ℕ∞}, n ≤ minDegree G' →
        (∀ j ∈ Set.Icc 1 (V(contract G' u v).ncard - 1), n ≤ minDegree (H j)) →
        ∀ j ∈ Set.Icc 1 (V(G').ncard - 1),
          n ≤ minDegree (if j ≤ 1 then G' else H (j - 1)) := by
      intro n h1 h j hj
      rw [Set.mem_Icc] at hj
      split
      · exact h1
      · exact h _ ⟨by omega, by omega⟩
    rcases hcase with ⟨hk₁, hF₁, hk⟩ | ⟨j, hj, hk₁, hmin, hlt, w', hw', hdeg, hF₁⟩
    · by_cases hδ : (minDegree G' : ℕ∞) < k
      · rw [min_eq_right hδ.le] at hk₁ hk
        rw [ite_eq_left hδ] at hF₁
        refine .inr ⟨1, ⟨le_rfl, by omega⟩, hk₁, fun j hj => ?_, hδ, w, mem, degree_eq, hF₁⟩
        exact_mod_cast hall le_rfl hk j hj
      · rw [min_eq_left (not_lt.1 hδ)] at hk₁ hk
        rw [ite_eq_right hδ] at hF₁
        exact .inl ⟨hk₁, hF₁, hall (not_lt.1 hδ) hk⟩
    · obtain ⟨hj', hjH⟩ := hsucc hj
      rw [lt_min_iff] at hlt
      refine .inr ⟨j + 1, hj', ?_⟩
      simp only [hjH]
      refine ⟨hk₁, fun i hi => ?_, hlt.1, w', hw', hdeg, hF₁⟩
      exact_mod_cast hall (n := (minDegree (H j) : ℕ∞)) hlt.2.le
        (fun i hi => by exact_mod_cast hmin i hi) i hi

/-- **Section 4** (`sec4:testec`). The conclusions of TESTEC are right: `λ(G) = k` and `F` is a
minimum cut of `G`. The run goes through a sequence of contractions, `k` ends as the minimum (4.1)
of the numbers `δ(G^j)`, which is `λ(G)` by Lemma 4.2, and `F` as the set of the edges incident to a
node with the minimum degree in a graph `G^j` that attains this minimum, which is a minimum cut of
`G` by the discussion after Lemma 4.2. -/
theorem Testec.correct (hG : IsMultigraph G) {i : ℕ} {k : ℕ∞} {F : Set β} (h : Testec G i k F) :
    k = edgeConnectivity G ∧ IsMinimumCut G F := by
  obtain ⟨H, hH, ⟨-, -, hk⟩ | ⟨j, hj, rfl, hmin, -, w, hw, hdeg, rfl⟩⟩ :=
    TestecLoop.exists_isContractionSequence h hG
  · have := hk 1 ⟨le_rfl, by have := hG.two_le_ncard; omega⟩
    exact absurd this (by simp)
  · have hleast : IsLeast ((fun j => minDegree (H j)) '' Set.Icc 1 (V(G).ncard - 1))
        (minDegree (H j)) :=
      ⟨⟨j, hj, rfl⟩, by rintro _ ⟨i, hi, rfl⟩; exact hmin i hi⟩
    exact ⟨by rw [hleast.unique (lemma4_2 hG hH)],
      isMinimumCut_edgeCut hG hH hj.1 hj.2 hmin hw hdeg⟩

/-- **Proof of Theorem 4.1** (`thm:4.1.iterations`). The loop of TESTEC iterates `|V| - 2` times. -/
theorem Testec.iterations (hG : IsMultigraph G) {i : ℕ} {k : ℕ∞} {F : Set β}
    (h : Testec G i k F) : i = V(G).ncard - 2 := by
  unfold Testec at h
  generalize (⊤ : ℕ∞) = k₀ at h
  generalize (∅ : Set β) = F₀ at h
  induction h with
  | conclusion two => rw [two]
  | iteration three_le _ _ _ isLink _ _ ih =>
    obtain ⟨hG', hV'⟩ := isMultigraph_contract hG three_le isLink.left_mem isLink.right_mem
      (hG.ne_of_isLink isLink)
    rw [ih hG', hV']
    omega

/-- The loop of TESTEC comes to an end on every connected graph, for any values of `k` and `F`. -/
theorem exists_testecLoop (n : ℕ) (hG : IsMultigraph G) (hc : Connected G)
    (hn : V(G).ncard = n + 2) (k : ℕ∞) (F : Set β) : ∃ i k₁ F₁, TestecLoop i G k F k₁ F₁ := by
  induction n generalizing G k F with
  | zero => exact ⟨_, _, _, .conclusion hn⟩
  | succ n ih =>
    obtain ⟨l, E, e, u, v, hE, huv, he⟩ := exists_isLink_mem_forest hG hc
    obtain ⟨w, hw, hdeg⟩ := exists_ncard_edgeCut_eq_minDegree hG
    have hne := hG.ne_of_isLink huv
    obtain ⟨hG', hV'⟩ := isMultigraph_contract hG (by omega) huv.left_mem huv.right_mem hne
    obtain ⟨i, k₁, F₁, h⟩ := ih hG' (connected_contract huv.left_mem hne hc) (by omega) _ _
    exact ⟨_, _, _, .iteration (by omega) hE hw hdeg huv he h⟩

/-- TESTEC comes to its conclusion on every connected graph. On a disconnected graph it can meet a
graph `G'` with `δ(G') = 0`, and then there is no set `E_{δ(G')}` to choose the edge from. -/
theorem exists_testec (hG : IsMultigraph G) (hc : Connected G) : ∃ i k F, Testec G i k F :=
  exists_testecLoop (V(G).ncard - 2) hG hc (by have := hG.two_le_ncard; omega) _ _

/-- **Section 4** (`sec4:last-node`). The edge to contract can be chosen at the last node `t`
scanned by FOREST: `E(t) ∩ E_{δ(G')} ≠ ∅`. -/
theorem inter_edgeCut_last_nonempty (hG : IsMultigraph G) {l : List α} {t : α} {E : ℕ → Set β}
    (h : Forest G (l ++ [t]) E) (hδ : 1 ≤ minDegree G) :
    (G.edgeCut {t} ∩ E (minDegree G)).Nonempty := by
  obtain ⟨q, hq, -⟩ := (forest_iff_isScan hG _ _).1 h
  have ht : t ∈ V(G) := (hq.mem_iff t).1 (by simp)
  have h1 := ncard_inter_edgeCut_last hG h hδ (minDegree_le ht)
  rw [Set.inter_comm]
  exact Set.nonempty_of_ncard_ne_zero (by omega)

/-- By the minimality of a minimum cut `F`, a set `E(X) ⊆ F`, for `X` neither empty nor full, is the
whole of `F`. -/
theorem IsMinimumCut.eq_edgeCut (hG : IsMultigraph G) {F : Set β} (hF : IsMinimumCut G F)
    {X : Set α} (hX : X ⊆ V(G)) (hne : X.Nonempty) (hV : X ≠ V(G)) (hXF : G.edgeCut X ⊆ F) :
    F = G.edgeCut X :=
  (Set.eq_of_subset_of_ncard_le hXF (hF.2 _ (isCut_edgeCut_of_ne hX hne hV))
    (hG.finite_edgeSet.subset hF.1.1)).symm

/-- A minimum cut `F` is `E(X)` for some set `X` of nodes, neither empty nor full, and
`λ(x, y) = |F|` for any `x ∈ X` and `y ∈ V - X`. The graph can be disconnected, and then `F = ∅`. -/
theorem IsMinimumCut.exists_eq_edgeCut (hG : IsMultigraph G) {F : Set β} (hF : IsMinimumCut G F) :
    ∃ X ⊆ V(G), X.Nonempty ∧ X ≠ V(G) ∧ F = G.edgeCut X ∧
      ∀ x ∈ X, ∀ y ∈ V(G) \ X, localConnectivity G x y = F.ncard := by
  obtain ⟨X, hX, hne, hV, hXF⟩ := not_connected_deleteEdges_iff.1 hF.1.2
  have hFX := hF.eq_edgeCut hG hX hne hV hXF
  refine ⟨X, hX, hne, hV, hFX, fun x hx y hy => le_antisymm ?_ ?_⟩
  · rw [hFX]
    exact localConnectivity_le_ncard_edgeCut hx hy.2
  · rw [(isMinimumCut_iff hG hF.1).1 hF]
    exact edgeConnectivity_le_localConnectivity hG (hX hx) hy.1 fun h => hy.2 (h ▸ hx)

/-- Two connected nodes are both in, or both out of, a set of nodes that no edge leaves. -/
theorem Joined.mem_iff_of_edgeCut_eq_empty {X : Set α} {x y : α} (h : Joined G x y)
    (hX : G.edgeCut X = ∅) : x ∈ X ↔ y ∈ X :=
  ⟨h.mem_of_edgeCut_eq_empty hX, h.symm.mem_of_edgeCut_eq_empty hX⟩

/-- **(4.8)** (`eq:4.8`). A minimum cut `F` of a connected graph splits it into two connected
components `X` and `V - X`, and `λ(x, y) = |F|` for any `x ∈ X` and `y ∈ V - X`. -/
theorem equation4_8 (hG : IsMultigraph G) (hc : Connected G) {F : Set β} (hF : IsMinimumCut G F) :
    ∃ X ⊆ V(G), X.Nonempty ∧ X ≠ V(G) ∧ F = G.edgeCut X ∧
      (∀ x ∈ X, ∀ y ∈ X, Joined (G.deleteEdges F) x y) ∧
      (∀ x ∈ V(G) \ X, ∀ y ∈ V(G) \ X, Joined (G.deleteEdges F) x y) ∧
      ∀ x ∈ X, ∀ y ∈ V(G) \ X, localConnectivity G x y = F.ncard := by
  obtain ⟨X, hX, hne, hV, hFX, hloc⟩ := hF.exists_eq_edgeCut hG
  -- The only sets of nodes that `F` separates from their complements are `X` and `V - X`.
  have key : ∀ x ∈ V(G), ∀ y ∈ V(G), ¬ Joined (G.deleteEdges F) x y → ¬ (x ∈ X ↔ y ∈ X) := by
    intro x hx y hy hxy
    obtain ⟨Y, hY, hxY, hyY, hYF⟩ := (not_joined_deleteEdges_iff hx).1 hxy
    have hFY := hF.eq_edgeCut hG hY ⟨x, hxY⟩ (fun h => hyY (h ▸ hy)) hYF
    have h0 : G.edgeCut (symmDiff X Y) = ∅ := by
      rw [edgeCut_symmDiff, ← hFX, ← hFY, symmDiff_self, Set.bot_eq_empty]
    have hsame := (hc x hx y hy).mem_iff_of_edgeCut_eq_empty h0
    rw [Set.mem_symmDiff, Set.mem_symmDiff] at hsame
    tauto
  refine ⟨X, hX, hne, hV, hFX, fun x hx y hy => ?_, fun x hx y hy => ?_, hloc⟩
  · by_contra h
    exact key x (hX hx) y (hX hy) h ⟨fun _ => hy, fun _ => hx⟩
  · by_contra h
    exact key x hx.1 y hy.1 h ⟨fun h => absurd h hx.2, fun h => absurd h hy.2⟩

theorem isMultigraph_prefixGraph (hG : IsMultigraph G) (E : ℕ → Set β) (k : ℕ) :
    IsMultigraph (prefixGraph G E k) where
  finite_vertexSet := hG.finite_vertexSet
  finite_edgeSet := hG.finite_edgeSet.subset restrict_le.edgeSet_mono
  not_isLink_self e x h := hG.not_isLink_self e x (restrict_le.isLink_mono h)
  two_le_ncard := hG.two_le_ncard

/-- `λ(G_k) ≤ λ(G)`, as `G_k` is a spanning subgraph of `G`. -/
theorem edgeConnectivity_prefixGraph_le (hG : IsMultigraph G) (E : ℕ → Set β) (k : ℕ) :
    edgeConnectivity (prefixGraph G E k) ≤ edgeConnectivity G := by
  obtain ⟨X, hX, hne, hV, hcard⟩ := (isLeast_edgeConnectivity hG).1
  refine (edgeConnectivity_le_ncard_edgeCut (isMultigraph_prefixGraph hG E k) hX hne hV).trans ?_
  rw [← hcard]
  refine Set.ncard_le_ncard ?_ (hG.finite_edgeCut X)
  have hle : prefixGraph G E k ≤ G := restrict_le
  rw [hle.edgeCut_eq_inter]
  exact Set.inter_subset_right

/-- **Proof of Corollary 4.1 (1)** (`cor:4.1.1.reduction`). `λ(G) ≥ k` if and only if
`λ(G_k) ≥ k`. -/
theorem le_edgeConnectivity_iff_prefixGraph (hG : IsMultigraph G) {l : List α} {E : ℕ → Set β}
    (h : Forest G l E) (k : ℕ) :
    k ≤ edgeConnectivity G ↔ k ≤ edgeConnectivity (prefixGraph G E k) :=
  ⟨fun hk => (le_min hk le_rfl).trans (lemma3_3_1 hG h k),
    fun hk => hk.trans (edgeConnectivity_prefixGraph_le hG E k)⟩

/-- **Proof of Corollary 4.1 (1)** (`cor:4.1.1.cut`). If `λ(G_k) < k`, then a minimum cut of `G_k`
is a minimum cut of `G`. As `λ(G) ≥ λ(G_k) = |F|`, it suffices that `G - F` is disconnected. For
`F = E(X)` in `G_k`, an edge of `G - F` between `u ∈ X` and `v ∈ V - X` would give
`λ(u, v; G) > |F|`, and then (3.1) and `k > |F|` would give `λ(u, v; G_k) > |F|`, against (4.8).

Departure from the paper: `G_k` can be disconnected, and then `F = ∅` and `G_k - F` can have more
than the two connected components that the paper mentions. The proof uses of `X` only that
`F = E(X)` in `G_k`, with `X` neither empty nor full, and the equality (4.8), which hold for every
minimum cut. -/
theorem isMinimumCut_of_prefixGraph (hG : IsMultigraph G) {l : List α} {E : ℕ → Set β}
    (h : Forest G l E) {k : ℕ} (hk : edgeConnectivity (prefixGraph G E k) < k) {F : Set β}
    (hF : IsMinimumCut (prefixGraph G E k) F) : IsMinimumCut G F := by
  have hGk := isMultigraph_prefixGraph hG E k
  have hle : prefixGraph G E k ≤ G := restrict_le
  have hcard := (isMinimumCut_iff hGk hF.1).1 hF
  obtain ⟨X, hX, hne, hV, hFX, hloc⟩ := hF.exists_eq_edgeCut hGk
  have hFE : F ⊆ E(G) := hF.1.1.trans hle.edgeSet_mono
  have hXG : X ⊆ V(G) := hX
  have hcut : IsCut G F := by
    refine ⟨hFE, fun hc => ?_⟩
    obtain ⟨x, hx⟩ := hne
    obtain ⟨y, hyV, hyX⟩ := Set.exists_of_ssubset (hX.ssubset_of_ne hV)
    have hnot : ¬ G.edgeCut X ⊆ F := fun hXF =>
      (not_joined_deleteEdges_iff (hXG hx)).2 ⟨X, hXG, hx, hyX, hXF⟩ (hc x (hXG hx) y hyV)
    obtain ⟨e, he, heF⟩ := Set.not_subset.1 hnot
    obtain ⟨u, v, huv, hu, hv⟩ := mem_edgeCut_iff.1 he
    have hne : u ≠ v := fun h => hv (h ▸ hu)
    have heE : e ∉ E(prefixGraph G E k) := fun heE =>
      heF (by rw [hFX, hle.edgeCut_eq_inter]; exact ⟨heE, he⟩)
    -- A set of edges that separates `u` and `v` in `G` contains `e` and a cut of `G_k`.
    have hlt : F.ncard < localConnectivity G u v := by
      obtain ⟨Y, hY, huY, hvY, hYcard⟩ :=
        exists_ncard_edgeCut_eq_localConnectivity hG huv.left_mem hne
      rw [← hYcard, hcard]
      refine (edgeConnectivity_le_ncard_edgeCut hGk hY ⟨u, huY⟩
        fun h => hvY (h ▸ huv.right_mem)).trans_lt (Set.ncard_lt_ncard ?_ (hG.finite_edgeCut Y))
      rw [hle.edgeCut_eq_inter]
      exact ⟨Set.inter_subset_right,
        fun h => heE (h (mem_edgeCut_iff.2 ⟨u, v, huv, huY, hvY⟩)).1⟩
    have h31 := lemma3_1 hG (lemma3_2_partition hG h).1 k huv.left_mem huv.right_mem hne
    rw [hloc u hu v ⟨huv.right_mem, hv⟩] at h31
    exact absurd h31 (by rw [not_le, lt_min_iff]; exact ⟨hlt, hcard ▸ hk⟩)
  exact ⟨hcut, fun F' hF' => (hcard.trans_le (edgeConnectivity_prefixGraph_le hG E k)).trans
    (edgeConnectivity_le_ncard hG hF')⟩

end Nagamochi1992
