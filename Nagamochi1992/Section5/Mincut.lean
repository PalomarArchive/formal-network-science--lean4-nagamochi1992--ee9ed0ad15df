module

public import Nagamochi1992.Section5.Capforest
public import Mathlib.Data.EReal.Basic

/-! # Section 5: Lemmas 5.2 and 5.3, and the procedure MINCUT -/

@[expose] public section

namespace Nagamochi1992

open Graph

variable {α β : Type*} {G : Graph α β} {c : β → ℝ}

/-! ### Minimum cuts and minimum capacities `δ(N)` -/

theorem isMinimumCapacityCut_iff (hN : IsNetwork G c) {F : Set β} :
    IsMinimumCapacityCut G c F ↔ IsCut G F ∧ capacity c F = minCut G c := by
  have hleast := (isLeast_minCut hN).1
  constructor
  · rintro ⟨hF, hmin⟩
    obtain ⟨F', hF', h⟩ := hleast.1
    exact ⟨hF, le_antisymm (h ▸ hmin F' hF') (hleast.2 ⟨F, hF, rfl⟩)⟩
  · rintro ⟨hF, h⟩
    exact ⟨hF, fun F' hF' => h ▸ hleast.2 ⟨F', hF', rfl⟩⟩

theorem isLeast_minCapacityDegree (hG : IsMultigraph G) (c : β → ℝ) :
    IsLeast ((fun v => capacity c (G.edgeCut {v})) '' V(G)) (minCapacityDegree G c) := by
  have hne : V(G).Nonempty := Set.nonempty_of_ncard_ne_zero (by have := hG.two_le_ncard; omega)
  have hfin := hG.finite_vertexSet.image fun v => capacity c (G.edgeCut {v})
  exact ⟨(hne.image _).csInf_mem hfin, fun _ h => csInf_le hfin.bddBelow h⟩

/-- `c(N) ≤ δ(N)`, as in (4.3). -/
theorem minCut_le_minCapacityDegree (hN : IsNetwork G c) :
    minCut G c ≤ minCapacityDegree G c := by
  obtain ⟨v, hv, h⟩ := (isLeast_minCapacityDegree hN.toIsMultigraph c).1
  refine h ▸ minCut_le_capacity_edgeCut hN (Set.singleton_subset_iff.2 hv) ⟨v, rfl⟩ fun h => ?_
  have := hN.two_le_ncard
  rw [← h, Set.ncard_singleton] at this
  omega

/-- For a network with two nodes, `c(N) = δ(N) = ∑_{e ∈ E} c(e)`, and `E` is a cut. -/
theorem minCut_of_two_nodes (hN : IsNetwork G c) (hV : V(G).ncard = 2) :
    minCapacityDegree G c = capacity c E(G) ∧ minCut G c = capacity c E(G) ∧ IsCut G E(G) := by
  obtain ⟨x, y, hxy, hV⟩ := Set.ncard_eq_two.1 hV
  have hx := edgeCut_eq_edgeSet_of_two_nodes hN.toIsMultigraph hV
  have hy := edgeCut_eq_edgeSet_of_two_nodes hN.toIsMultigraph (hV.trans (Set.pair_comm x y))
  have hcut : ∀ v ∈ V(G), G.edgeCut {v} = E(G) := by
    intro v hv
    rw [hV] at hv
    rcases hv with rfl | rfl
    · exact hx
    · exact hy
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨v, hv, h⟩ := (isLeast_minCapacityDegree hN.toIsMultigraph c).1
    rw [← h]
    exact congrArg _ (hcut v hv)
  · obtain ⟨X, hXV, ⟨v, hv⟩, hne, h⟩ := exists_capacity_edgeCut_eq_minCut hN
    have hXv : X = {v} := by
      obtain ⟨w, hw, hwX⟩ := Set.exists_of_ssubset (hXV.ssubset_of_ne hne)
      refine Set.eq_singleton_iff_unique_mem.2 ⟨hv, fun z hz => ?_⟩
      have hzV := hXV hz
      have hvV := hXV hv
      rw [hV] at hw hzV hvV
      rcases hw with rfl | rfl <;> rcases hzV with rfl | rfl <;> rcases hvV with rfl | rfl <;>
        first | rfl | exact absurd hz hwX | exact absurd hv hwX
    rw [← h, hXv, hcut v (hXV hv)]
  · rw [← hx]
    refine isCut_edgeCut_of_ne (by simp [hV]) ⟨x, rfl⟩ fun h => hxy ?_
    exact (Set.mem_singleton_iff.1 (h ▸ hV ▸ Set.mem_insert_of_mem x rfl : y ∈ ({x} : Set α))).symm

/-! ### Lemma 5.2 -/

theorem isNetwork_contract (hN : IsNetwork G c) (h3 : 3 ≤ V(G).ncard) {x y : α} (hx : x ∈ V(G))
    (hy : y ∈ V(G)) (hxy : x ≠ y) : IsNetwork (contract G x y) c :=
  ⟨isMultigraph_contract_of_three_le hN.toIsMultigraph h3 hx hy hxy,
    fun e he => hN.capacity_pos e (edgeSet_contract_subset he)⟩

/-- **Lemma 5.2 (1)** (`lem:5.2.1`). `c(N) ≤ c(N')` for `N' = (G/{x, y}, c)`. -/
theorem lemma5_2_1 (hN : IsNetwork G c) (h3 : 3 ≤ V(G).ncard) {x y : α} (hx : x ∈ V(G))
    (hy : y ∈ V(G)) (hxy : x ≠ y) : minCut G c ≤ minCut (contract G x y) c := by
  obtain ⟨F, hF, h⟩ := (isLeast_minCut (isNetwork_contract hN h3 hx hy hxy)).1.1
  exact h ▸ (isLeast_minCut hN).1.2 ⟨F, isCut_of_contract hx hxy hF, rfl⟩

/-- **Lemma 5.2 (2)** (`lem:5.2.2`). If `c(x, y; N) ≥ k`, then `c(N) ≥ k` if and only if
`c(N') ≥ k`. -/
theorem lemma5_2_2 (hN : IsNetwork G c) (h3 : 3 ≤ V(G).ncard) {x y : α} (hx : x ∈ V(G))
    (hy : y ∈ V(G)) (hxy : x ≠ y) {k : ℝ} (hk : k ≤ localMinCut G c x y) :
    k ≤ minCut G c ↔ k ≤ minCut (contract G x y) c := by
  refine ⟨fun h => h.trans (lemma5_2_1 hN h3 hx hy hxy), fun h => ?_⟩
  by_contra! hlt
  obtain ⟨X, hX, hne, hV, hXc⟩ := exists_capacity_edgeCut_eq_minCut hN
  have hsep : x ∈ X ↔ y ∈ X := by
    by_contra hsep
    have hle : localMinCut G c x y ≤ capacity c (G.edgeCut X) := by
      by_cases hxX : x ∈ X
      · exact localMinCut_le_capacity_edgeCut hN hX hxX
          fun hyX => hsep ⟨fun _ => hyX, fun _ => hxX⟩
      · have hyX : y ∈ X := by
          by_contra hyX
          exact hsep ⟨fun h => absurd h hxX, fun h => absurd h hyX⟩
        rw [← edgeCut_vertexSet_diff]
        exact localMinCut_le_capacity_edgeCut hN Set.sdiff_subset ⟨hx, hxX⟩ fun h => h.2 hyX
    exact absurd (hk.trans (hle.trans_eq hXc)) (not_le.2 hlt)
  obtain ⟨X', hX', hne', hV', hcut⟩ := exists_edgeCut_contract_eq hx hy hxy hX hne hV hsep
  have := minCut_le_capacity_edgeCut (isNetwork_contract hN h3 hx hy hxy) hX' hne' hV'
  rw [hcut, hXc] at this
  exact absurd (h.trans this) (not_le.2 hlt)

/-! ### Lemma 5.3 -/

namespace IsNetworkContractionSequence

variable {H : ℕ → Graph α β}

/-- `N^j` is a network with `|V| - j + 1` nodes. -/
theorem isNetwork (hN : IsNetwork G c) (hH : IsNetworkContractionSequence G c H) {j : ℕ}
    (hj : 1 ≤ j) (hjV : j ≤ V(G).ncard - 1) :
    IsNetwork (H j) c ∧ V(H j).ncard = V(G).ncard - j + 1 := by
  induction j, hj using Nat.le_induction with
  | base =>
    have := hN.two_le_ncard
    exact ⟨hH.start ▸ hN, by rw [hH.start]; omega⟩
  | succ j hj ih =>
    obtain ⟨hNj, hVj⟩ := ih (by omega)
    obtain ⟨e, u, v, huv, -, h⟩ := hH.contract j hj hjV
    have hne := hNj.ne_of_isLink huv
    have hV := ncard_vertexSet_contract huv.left_mem huv.right_mem hne
    rw [h]
    exact ⟨isNetwork_contract hNj (by omega) huv.left_mem huv.right_mem hne, by omega⟩

/-- `c(N^1) ≤ c(N^j)`, as in (4.2). -/
theorem minCut_le (hN : IsNetwork G c) (hH : IsNetworkContractionSequence G c H) {j : ℕ}
    (hj : 1 ≤ j) (hjV : j ≤ V(G).ncard - 1) : minCut G c ≤ minCut (H j) c := by
  induction j, hj using Nat.le_induction with
  | base => rw [hH.start]
  | succ j hj ih =>
    obtain ⟨hNj, hVj⟩ := hH.isNetwork hN hj (by omega)
    obtain ⟨e, u, v, huv, -, h⟩ := hH.contract j hj hjV
    rw [h]
    exact (ih (by omega)).trans
      (lemma5_2_1 hNj (by omega) huv.left_mem huv.right_mem (hNj.ne_of_isLink huv))

/-- `c(N^j) ≥ k` for `j = |V| - 1, |V| - 2, …, 1`, as in (4.7), if `k ≤ δ(N^j)` for all `j`: by
(4.5) for `j = |V| - 1`, and by `f(u^j, v^j; N^j) ≥ δ(N^j) ≥ k` and Lemma 5.2 (2) for the others. -/
theorem le_minCut (hN : IsNetwork G c) (hH : IsNetworkContractionSequence G c H) {k : ℝ}
    (hk : ∀ j ∈ Set.Icc 1 (V(G).ncard - 1), k ≤ minCapacityDegree (H j) c) {j : ℕ} (hj : 1 ≤ j)
    (hjV : j ≤ V(G).ncard - 1) : k ≤ minCut (H j) c := by
  induction hjV using Nat.decreasingInduction with
  | self =>
    obtain ⟨hNj, hVj⟩ := hH.isNetwork hN hj le_rfl
    have htwo := minCut_of_two_nodes hNj (by omega)
    rw [htwo.2.1, ← htwo.1]
    exact hk _ ⟨hj, le_rfl⟩
  | of_succ j hjV ih =>
    obtain ⟨hNj, hVj⟩ := hH.isNetwork hN hj (by omega)
    obtain ⟨e, u, v, huv, hflow, h⟩ := hH.contract j hj hjV
    have hne := hNj.ne_of_isLink huv
    rw [(maxFlow_eq_localMinCut hNj huv.left_mem huv.right_mem hne).1] at hflow
    refine (lemma5_2_2 hNj (by omega) huv.left_mem huv.right_mem hne
      ((hk j ⟨hj, by omega⟩).trans hflow)).2 ?_
    rw [← h]
    exact ih (by omega)

end IsNetworkContractionSequence

open scoped Classical in
/-- A network can be put before a sequence of contractions of the network that the contraction of an
edge `(u, v)` with `f(u, v; N) ≥ δ(N)` gives. -/
theorem IsNetworkContractionSequence.cons (hN : IsNetwork G c) {e : β} {u v : α}
    (huv : G.IsLink e u v) (hflow : minCapacityDegree G c ≤ maxFlow G c u v) {H : ℕ → Graph α β}
    (hH : IsNetworkContractionSequence (Nagamochi1992.contract G u v) c H) :
    IsNetworkContractionSequence G c fun j => if j ≤ 1 then G else H (j - 1) where
  start := by simp
  contract j hj hjV := by
    rcases hj.eq_or_lt with rfl | hj
    · exact ⟨e, u, v, by simpa using huv, by simpa using hflow, by simpa using hH.start⟩
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hV := ncard_vertexSet_contract huv.left_mem huv.right_mem (hN.ne_of_isLink huv)
      have h := hH.contract i (by omega) (by omega)
      rwa [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- A connected graph has an edge. -/
private theorem nonempty_edgeSet_of_connected (hG : IsMultigraph G) (hc : Connected G) :
    E(G).Nonempty := by
  obtain ⟨x, hx, y, hy, hxy⟩ := (Set.one_lt_ncard hG.finite_vertexSet).1 hG.two_le_ncard
  by_contra h
  have hX : G.edgeCut {x} = ∅ :=
    Set.eq_empty_of_subset_empty
      (edgeCut_subset_edgeSet.trans_eq (Set.not_nonempty_iff_eq_empty.1 h))
  exact hxy (Set.mem_singleton_iff.1 ((hc x hx y hy).mem_of_edgeCut_eq_empty hX rfl)).symm

/-- In a connected network, CAPFOREST can be carried out, and some edge `e` satisfies
`q(e) ≥ δ(N)`, by Lemma 5.1 (1). -/
private theorem exists_capforest_edge (hN : IsNetwork G c) (hc : Connected G) :
    ∃ l q e u v, Capforest G c l q ∧ G.IsLink e u v ∧ minCapacityDegree G c ≤ q e := by
  obtain ⟨l, q, h⟩ := exists_capforest hN
  obtain ⟨e, he, hq⟩ := lemma5_1_1 hN (nonempty_edgeSet_of_connected hN.toIsMultigraph hc) h
  obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet he
  exact ⟨l, q, e, u, v, h, huv, hq⟩

/-- A connected network has such a sequence. -/
theorem exists_isNetworkContractionSequence (hN : IsNetwork G c) (hc : Connected G) :
    ∃ H, IsNetworkContractionSequence G c H := by
  obtain ⟨n, hn⟩ : ∃ n, V(G).ncard = n + 2 := ⟨V(G).ncard - 2, by have := hN.two_le_ncard; omega⟩
  induction n generalizing G with
  | zero => exact ⟨fun _ => G, rfl, fun j hj hjV => by omega⟩
  | succ n ih =>
    obtain ⟨l, q, e, u, v, h, huv, hq⟩ := exists_capforest_edge hN hc
    have hne := hN.ne_of_isLink huv
    have hV := ncard_vertexSet_contract huv.left_mem huv.right_mem hne
    obtain ⟨H, hH⟩ := ih (isNetwork_contract hN (by omega) huv.left_mem huv.right_mem hne)
      (connected_contract huv.left_mem hne hc) (by omega)
    exact ⟨_, hH.cons hN huv (hq.trans (lemma5_1_2 hN h huv))⟩

/-- **Lemma 5.3** (`lem:5.3`). `c(N) = min {δ(N^1), δ(N^2), …, δ(N^{|V|-1})}`. -/
theorem lemma5_3 (hN : IsNetwork G c) {H : ℕ → Graph α β}
    (hH : IsNetworkContractionSequence G c H) :
    IsLeast ((fun j => minCapacityDegree (H j) c) '' Set.Icc 1 (V(G).ncard - 1)) (minCut G c) := by
  have hV := hN.two_le_ncard
  obtain ⟨j, hj, hmin⟩ := (Set.finite_Icc 1 (V(G).ncard - 1)).exists_minimalFor
    (fun j => minCapacityDegree (H j) c) _ ⟨1, le_rfl, by omega⟩
  have hmin' : ∀ i ∈ Set.Icc 1 (V(G).ncard - 1),
      minCapacityDegree (H j) c ≤ minCapacityDegree (H i) c :=
    fun i hi => (le_total _ _).elim id fun h => hmin hi h
  have hle : ∀ i ∈ Set.Icc 1 (V(G).ncard - 1), minCut G c ≤ minCapacityDegree (H i) c :=
    fun i hi => (hH.minCut_le hN hi.1 hi.2).trans
      (minCut_le_minCapacityDegree (hH.isNetwork hN hi.1 hi.2).1)
  have hge := hH.le_minCut hN hmin' le_rfl (by omega)
  rw [hH.start] at hge
  refine ⟨⟨j, hj, le_antisymm hge (hle j hj)⟩, ?_⟩
  rintro _ ⟨i, hi, rfl⟩
  exact hle i hi

/-! ### The procedure MINCUT -/

/-- The minimum of `δ(N^1), …, δ(N^{|V|-1})` for the sequence of
`IsNetworkContractionSequence.cons`. -/
private theorem isLeast_cons {G' : Graph α β} (hV : V(G').ncard = V(G).ncard - 1)
    {H : ℕ → Graph α β} {d : ℝ}
    (hd : IsLeast ((fun j => minCapacityDegree (H j) c) '' Set.Icc 1 (V(G').ncard - 1)) d) :
    IsLeast ((fun j => minCapacityDegree (if j ≤ 1 then G else H (j - 1)) c) ''
      Set.Icc 1 (V(G).ncard - 1)) (min (minCapacityDegree G c) d) := by
  obtain ⟨⟨i, ⟨hi, hiV⟩, hid⟩, hmin⟩ := hd
  constructor
  · rcases min_choice (minCapacityDegree G c) d with h | h
    · exact ⟨1, ⟨le_rfl, by omega⟩, by simp [h]⟩
    · refine ⟨i + 1, ⟨by omega, by omega⟩, ?_⟩
      rw [h, ← hid]
      simp only [ite_eq_right (show ¬ i + 1 ≤ 1 by omega), Nat.add_sub_cancel]
  · rintro _ ⟨j, ⟨hj, hjV⟩, rfl⟩
    by_cases h : j ≤ 1
    · simp [h]
    · simp only [ite_eq_right h]
      exact (min_le_right _ _).trans (hmin ⟨j - 1, ⟨by omega, by omega⟩, rfl⟩)

/-- What the loop of MINCUT computes. The networks `N'` of its iterations are a sequence
`N^1, N^2, …` as in Lemma 5.3, since `f(u, v; N') ≥ q(e) ≥ δ(N')` by Lemma 5.1 (2). With `d` the
minimum of the numbers `δ(N^j)`, the variable `k` becomes `min {k, d}`, and `F` becomes a cut of
capacity `d` if `d < k`, and stays the same otherwise. -/
private theorem MincutLoop.exists_sequence {i : ℕ} {k k₁ : EReal} {F F₁ : Set β}
    (h : MincutLoop c i G k F k₁ F₁) (hN : IsNetwork G c) :
    ∃ H, IsNetworkContractionSequence G c H ∧ ∃ d : ℝ,
      IsLeast ((fun j => minCapacityDegree (H j) c) '' Set.Icc 1 (V(G).ncard - 1)) d ∧
      k₁ = min k d ∧ ((d : EReal) < k → IsCut G F₁ ∧ capacity c F₁ = d) ∧
      (¬ (d : EReal) < k → F₁ = F) := by
  induction h with
  | @conclusion G' k F two =>
    obtain ⟨hδ, -, hcut⟩ := minCut_of_two_nodes hN two
    refine ⟨fun _ => G', ⟨rfl, fun j hj hjV => by omega⟩, minCapacityDegree G' c, ?_, rfl,
      fun h => ?_, fun h => ite_eq_right h⟩
    · refine ⟨⟨1, ⟨le_rfl, by omega⟩, rfl⟩, ?_⟩
      rintro _ ⟨j, -, rfl⟩
      exact le_rfl
    · rw [ite_eq_left h]
      exact ⟨hcut, hδ.symm⟩
  | @iteration i G' k k₁ F F₁ l q w u v e h3 capforest mem hw huv hq rest ih =>
    have hne := hN.ne_of_isLink huv
    have hV := ncard_vertexSet_contract huv.left_mem huv.right_mem hne
    obtain ⟨H, hH, d, hd, hk₁, hlt, hge⟩ :=
      ih (isNetwork_contract hN h3 huv.left_mem huv.right_mem hne)
    refine ⟨_, hH.cons hN huv (hq.trans (lemma5_1_2 hN capforest huv)),
      min (minCapacityDegree G' c) d, isLeast_cons hV hd, ?_, fun h => ?_, fun h => ?_⟩
    · rw [hk₁, EReal.coe_strictMono.monotone.map_min, min_assoc]
    · rw [EReal.coe_strictMono.monotone.map_min] at h
      by_cases hdlt : (d : EReal) < min k (minCapacityDegree G' c)
      · obtain ⟨hF, hFd⟩ := hlt hdlt
        refine ⟨isCut_of_contract huv.left_mem hne hF, hFd.trans (min_eq_right ?_).symm⟩
        exact EReal.coe_le_coe_iff.1 (hdlt.le.trans (min_le_right _ _))
      · have hδd : minCapacityDegree G' c ≤ d := by
          by_contra! hlt'
          have hlt'' := EReal.coe_lt_coe_iff.2 hlt'
          rw [min_eq_right hlt''.le] at h
          exact hdlt (lt_min h hlt'')
        rw [min_eq_left (EReal.coe_le_coe_iff.2 hδd)] at h
        rw [hge hdlt, ite_eq_left h, min_eq_left hδd]
        refine ⟨isCut_edgeCut_of_ne (Set.singleton_subset_iff.2 mem) ⟨w, rfl⟩ fun hw => ?_, hw⟩
        rw [← hw, Set.ncard_singleton] at h3
        omega
    · rw [EReal.coe_strictMono.monotone.map_min, not_lt, le_min_iff] at h
      rw [hge (not_lt.2 ((min_le_left _ _).trans h.2)), ite_eq_right (not_lt.2 h.1)]

/-- **Section 5** (`sec5:mincut`), the validity of MINCUT: `c(N) = k` and `F` is a minimum cut
of `N`. -/
theorem Mincut.correct (hN : IsNetwork G c) {i : ℕ} {k : EReal} {F : Set β}
    (h : Mincut G c i k F) : k = minCut G c ∧ IsMinimumCapacityCut G c F := by
  obtain ⟨H, hH, d, hd, hk, hF, -⟩ := MincutLoop.exists_sequence h hN
  obtain rfl := hd.unique (lemma5_3 hN hH)
  exact ⟨hk.trans (min_eq_right le_top),
    (isMinimumCapacityCut_iff hN).2 (hF (EReal.coe_lt_top _))⟩

/-- The loop of MINCUT iterates `|V| - 2` times. -/
theorem Mincut.iterations (hN : IsNetwork G c) {i : ℕ} {k : EReal} {F : Set β}
    (h : Mincut G c i k F) : i = V(G).ncard - 2 := by
  rw [Mincut] at h
  generalize (⊤ : EReal) = k₀, (∅ : Set β) = F₀ at h
  induction h with
  | conclusion two => omega
  | iteration h3 _ _ _ huv _ _ ih =>
    have hne := hN.ne_of_isLink huv
    have hV := ncard_vertexSet_contract huv.left_mem huv.right_mem hne
    have := ih (isNetwork_contract hN h3 huv.left_mem huv.right_mem hne)
    omega

/-- The loop of MINCUT comes to an end on every connected network: CAPFOREST can be carried out, an
edge with `q(e) ≥ δ(N')` exists by Lemma 5.1 (1), and its contraction leaves the network
connected. -/
private theorem exists_mincutLoop (hN : IsNetwork G c) (hc : Connected G) (k : EReal)
    (F : Set β) : ∃ i k₁ F₁, MincutLoop c i G k F k₁ F₁ := by
  obtain ⟨n, hn⟩ : ∃ n, V(G).ncard = n + 2 := ⟨V(G).ncard - 2, by have := hN.two_le_ncard; omega⟩
  induction n generalizing G k F with
  | zero => exact ⟨0, _, _, .conclusion hn⟩
  | succ n ih =>
    obtain ⟨l, q, e, u, v, h, huv, hq⟩ := exists_capforest_edge hN hc
    obtain ⟨w, hw, hδ⟩ := (isLeast_minCapacityDegree hN.toIsMultigraph c).1
    have hne := hN.ne_of_isLink huv
    have hV := ncard_vertexSet_contract huv.left_mem huv.right_mem hne
    obtain ⟨i, k₁, F₁, hrest⟩ := ih
      (isNetwork_contract hN (by omega) huv.left_mem huv.right_mem hne)
      (connected_contract huv.left_mem hne hc) _ _ (by omega)
    exact ⟨i + 1, k₁, F₁, .iteration (by omega) h hw hδ huv hq hrest⟩

/-- MINCUT comes to its conclusion on every connected network. -/
theorem exists_mincut (hN : IsNetwork G c) (hc : Connected G) : ∃ i k F, Mincut G c i k F :=
  exists_mincutLoop hN hc ⊤ ∅

/-! ### Merging the parallel edges -/

/-- An edge between `x` and `y` is parallel to the edges between `x` and `y`, and only to these. -/
private theorem isLink_eq_iff {e e' : β} {x y : α} (h : G.IsLink e x y) :
    G.IsLink e' = G.IsLink e ↔ G.IsLink e' x y := by
  refine ⟨fun h' => h' ▸ h, fun h' => ?_⟩
  ext u v
  rw [h.isLink_iff, h'.isLink_iff]

private theorem restrict_isLink_iff {R : Set β} {e : β} {x y : α} :
    (G.restrict R).IsLink e x y ↔ e ∈ R ∧ G.IsLink e x y := Iff.rfl

set_option linter.unusedVariables false in
/-- The parallel edges of a network can be merged. -/
theorem exists_isMerging (hN : IsNetwork G c) : ∃ R c', IsMerging G c R c' := by
  obtain ⟨R, hR, hbij⟩ := Set.exists_subset_bijOn E(G) G.IsLink
  refine ⟨R, fun e => capacity c {e' | G.IsLink e' = G.IsLink e}, hR, fun e x y h => ?_,
    fun e he e' he' x y h h' => hbij.injOn he he' ((isLink_eq_iff h').2 h), fun e _ x y h => ?_⟩
  · obtain ⟨e', he', heq⟩ := hbij.surjOn ⟨e, h.edge_mem, rfl⟩
    exact ⟨e', he', (isLink_eq_iff h).1 heq⟩
  · exact congrArg _ (Set.ext fun e' => isLink_eq_iff h)

namespace IsMerging

variable {R : Set β} {c' : β → ℝ}

/-- The edges parallel to those of a set `F ⊆ E'` have together the capacity of `F`. -/
theorem capacity_parallel (hG : IsMultigraph G) (h : IsMerging G c R c') {F : Set β}
    (hF : F ⊆ R) :
    capacity c {e | ∃ e' ∈ F, ∃ x y, G.IsLink e x y ∧ G.IsLink e' x y} = capacity c' F := by
  have hset : {e | ∃ e' ∈ F, ∃ x y, G.IsLink e x y ∧ G.IsLink e' x y} =
      ⋃ e' ∈ F, {e | ∃ x y, G.IsLink e x y ∧ G.IsLink e' x y} := by
    ext e
    simp
  rw [hset, capacity, finsum_mem_biUnion ?_ (hG.finite_edgeSet.subset (hF.trans h.subset))
    fun e' _ => hG.finite_edgeSet.subset ?_]
  · refine finsum_mem_congr rfl fun e' he' => ?_
    obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet (h.subset (hF he'))
    rw [h.capacity_eq e' (hF he') x y hxy, capacity]
    refine finsum_mem_congr (Set.ext fun e => ?_) fun _ _ => rfl
    constructor
    · rintro ⟨x', y', he, he''⟩
      exact (isLink_eq_iff hxy).1 (((isLink_eq_iff he'').2 he))
    · exact fun he => ⟨x, y, he, hxy⟩
  · intro e₁ he₁ e₂ he₂ hne
    refine Set.disjoint_left.2 ?_
    rintro e ⟨x, y, he, h₁⟩ ⟨x', y', he', h₂⟩
    refine hne (h.unique e₁ (hF he₁) e₂ (hF he₂) x' y' ?_ h₂)
    exact (isLink_eq_iff he').1 ((isLink_eq_iff he).2 h₁)
  · rintro e ⟨x, y, he, -⟩
    exact he.edge_mem

/-- The edges of `G` that leave `X` are those parallel to the edges of `G'` that leave `X`. -/
theorem edgeCut_eq (h : IsMerging G c R c') (X : Set α) :
    G.edgeCut X =
      {e | ∃ e' ∈ (G.restrict R).edgeCut X, ∃ x y, G.IsLink e x y ∧ G.IsLink e' x y} := by
  ext e
  constructor
  · intro he
    obtain ⟨u, v, huv, hu, hv⟩ := mem_edgeCut_iff.1 he
    obtain ⟨e', he', huv'⟩ := h.exists_mem e u v huv
    exact ⟨e', mem_edgeCut_iff.2 ⟨u, v, restrict_isLink_iff.2 ⟨he', huv'⟩, hu, hv⟩, u, v, huv, huv'⟩
  · rintro ⟨e', he', x, y, he, hxy⟩
    obtain ⟨u, v, huv, hu, hv⟩ := mem_edgeCut_iff.1 he'
    have huv' := (restrict_isLink_iff.1 huv).2
    exact mem_edgeCut_iff.2 ⟨u, v, (hxy.isLink_iff.1 huv').elim
      (fun h => h.1 ▸ h.2 ▸ he) fun h => h.1 ▸ h.2 ▸ he.symm, hu, hv⟩

/-- The set `E(X)` has the same capacity in `N` and in `(G', c')`. -/
theorem capacity_edgeCut (hG : IsMultigraph G) (h : IsMerging G c R c') (X : Set α) :
    capacity c' ((G.restrict R).edgeCut X) = capacity c (G.edgeCut X) := by
  rw [h.edgeCut_eq X, h.capacity_parallel hG]
  exact edgeCut_subset_edgeSet.trans Set.inter_subset_right

/-- `(G', c')` is a network. -/
theorem isNetwork (hN : IsNetwork G c) (h : IsMerging G c R c') : IsNetwork (G.restrict R) c' where
  finite_vertexSet := hN.finite_vertexSet
  finite_edgeSet := hN.finite_edgeSet.subset Set.inter_subset_left
  not_isLink_self e x he := hN.not_isLink_self e x (restrict_isLink_iff.1 he).2
  two_le_ncard := hN.two_le_ncard
  capacity_pos e he := by
    obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet (h.subset he.2)
    have hle := hN.capacity_mono (F := {e}) (F' := {e | G.IsLink e x y})
      (Set.singleton_subset_iff.2 hxy) fun e he => IsLink.edge_mem he
    rw [capacity, finsum_mem_singleton] at hle
    rw [h.capacity_eq e he.2 x y hxy]
    exact (hN.capacity_pos e he.1).trans_le hle

/-- `c(N') = c(N)` for the network `N' = (G', c')`. -/
theorem minCut_eq (hN : IsNetwork G c) (h : IsMerging G c R c') :
    minCut (G.restrict R) c' = minCut G c := by
  refine IsLeast.unique (isLeast_minCut (h.isNetwork hN)).2 ?_
  simp only [h.capacity_edgeCut hN.toIsMultigraph]
  exact (isLeast_minCut hN).2

/-- The edges of `G'` are as many as the pairs of nodes between which `G` has an edge. -/
theorem ncard_eq (h : IsMerging G c R c') : R.ncard = adjacentPairs G := by
  have hends : ∀ e ∈ R, ∃ x y, G.IsLink e x y := fun e he =>
    exists_isLink_of_mem_edgeSet (h.subset he)
  choose x y hxy using hends
  refine Set.ncard_congr (fun e he => s(x e he, y e he)) (fun e he => ⟨_, _, (hxy e he).adj, rfl⟩)
    (fun e e' he he' heq => ?_) ?_
  · exact h.unique e he e' he' _ _ (hxy e he) (((hxy e' he').isLink_iff_sym2_eq).2 heq.symm)
  · rintro _ ⟨u, v, ⟨e, huv⟩, rfl⟩
    obtain ⟨e', he', huv'⟩ := h.exists_mem e u v huv
    exact ⟨e', he', ((hxy e' he').isLink_iff_sym2_eq).1 huv'⟩

end IsMerging

/-- **Section 1** (`sec1:pairs`). `p ≤ |E|`. -/
theorem adjacentPairs_le (hG : IsMultigraph G) : adjacentPairs G ≤ E(G).ncard := by
  obtain ⟨R, c', h⟩ := exists_isMerging (isNetwork_one hG)
  exact h.ncard_eq ▸ Set.ncard_le_ncard h.subset hG.finite_edgeSet

/-- **Section 5** (`sec5:merge`). `G'` is simple, `|E'| = p`, and a minimum cut `F` of the network
`(G', c')` gives one of `N`: the edges parallel to those of `F`. -/
theorem IsMerging.spec (hN : IsNetwork G c) {R : Set β} {c' : β → ℝ} (h : IsMerging G c R c') :
    (G.restrict R).Simple ∧ E(G.restrict R).ncard = adjacentPairs G ∧
      IsNetwork (G.restrict R) c' ∧ minCut (G.restrict R) c' = minCut G c ∧
      ∀ F, IsMinimumCapacityCut (G.restrict R) c' F →
        IsMinimumCapacityCut G c {e | ∃ e' ∈ F, ∃ x y, G.IsLink e x y ∧ G.IsLink e' x y} := by
  have hN' := h.isNetwork hN
  refine ⟨{ not_isLoopAt := fun e x he => hN'.not_isLink_self e x he, eq_of_isLink := ?_ }, ?_,
    hN', h.minCut_eq hN, fun F hF => ?_⟩
  · intro e e' x y he he'
    rw [restrict_isLink_iff] at he he'
    exact h.unique e he.1 e' he'.1 x y he.2 he'.2
  · rw [edgeSet_restrict, Set.inter_eq_right.2 h.subset, h.ncard_eq]
  · obtain ⟨hcut, hcap⟩ := (isMinimumCapacityCut_iff hN').1 hF
    refine (isMinimumCapacityCut_iff hN).2 ⟨⟨fun e ⟨_, _, _, _, he, _⟩ => he.edge_mem, ?_⟩, ?_⟩
    · obtain ⟨X, hXV, hne, hV, hXF⟩ := not_connected_deleteEdges_iff.1 hcut.2
      refine not_connected_deleteEdges_iff.2 ⟨X, hXV, hne, hV, ?_⟩
      rw [h.edgeCut_eq X]
      exact fun e ⟨e', he', hee'⟩ => ⟨e', hXF he', hee'⟩
    · rw [h.capacity_parallel hN.toIsMultigraph (hcut.1.trans Set.inter_subset_right), hcap,
        h.minCut_eq hN]

end Nagamochi1992
