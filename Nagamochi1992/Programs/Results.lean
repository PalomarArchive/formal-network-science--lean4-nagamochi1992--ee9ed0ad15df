module

public import Nagamochi1992.Programs.Phases

/-! # The computations of Theorems 4.1 and 5.1

The programs of Theorem 4.1, of Theorem 5.1, of the running times of FOREST, of CAPFOREST and of the
merging of parallel edges, and of the sparse subgraph of Section 1. -/

@[expose] public section

namespace Nagamochi1992.Programs

open Graph Program

variable {s s' : Memory} {G : Graph ℕ ℕ}

/-! ### The size of the input -/

theorem one_le_log (hG : IsMultigraph G) : 1 ≤ Nat.log 2 V(G).ncard :=
  Nat.log_pos one_lt_two hG.two_le_ncard

/-- The size of a graph that passes the first test of the computations: `|V| ≤ |E| + 1`, so that
`|E| ≥ 1`. -/
theorem card_bounds (hG : IsMultigraph G) (h : ¬ E(G).ncard + 1 < V(G).ncard) :
    2 ≤ V(G).ncard ∧ V(G).ncard ≤ E(G).ncard + 1 ∧ 1 ≤ E(G).ncard := by
  have := hG.two_le_ncard
  omega

/-! ### Theorem 4.1 -/

/-- `computeConnectivity` computes `λ(G)` and a minimum cut in time `O(|E||V| + 1)`.

Departure from the paper: the paper runs TESTEC on every graph. The program first tests
`|E| < |V| - 1`, which only a disconnected graph satisfies, since for a graph without edges the bound
leaves no time to look at the nodes. Its loop stops at a graph with minimum degree `0`, in which
there is no edge to choose for the contraction. -/
theorem computeConnectivity_spec : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ), IsMultigraph G →
    s.HoldsGraph G → Within computeConnectivity s (C * (E(G).ncard * V(G).ncard + 1)) fun s' =>
      s'.nat "k" = edgeConnectivity G ∧ IsMinimumCut G (s'.markedEdges G) ∧
        (Connected G → ∃ i, Testec G i (s'.nat "k") (s'.markedEdges G)) := by
  obtain ⟨C₀, h₀⟩ := disconnected_spec
  obtain ⟨C₁, h₁⟩ := loadGraph_spec
  obtain ⟨C₂, h₂⟩ := testec_spec
  obtain ⟨C₃, h₃⟩ := markCut_spec
  refine ⟨C₀ + 3 * C₁ + 3 * C₂ + 2 * C₃ + 1, fun s G hG hs => ?_⟩
  have hn := ncard_vertexSet_of_holds hs
  have hm := ncard_edgeSet_of_holds hs
  have hV := hG.two_le_ncard
  refine (Within.cond (T := (C₀ + 3 * C₁ + 3 * C₂ + 2 * C₃) * (E(G).ncard * V(G).ncard + 1))
    (fun hb => ?_) fun hb => ?_).mono ?_ fun _ h => h
  · have hc : ¬ Connected G := not_connected_of_card_lt hG (by simpa [hn, hm] using hb)
    refine (h₀ s G hG hs hc).mono ?_ fun s' h => ⟨h.1, h.2, fun h => absurd h hc⟩
    have : E(G).ncard ≤ E(G).ncard * V(G).ncard := Nat.le_mul_of_pos_right _ (by omega)
    gcongr
    omega
  · obtain ⟨-, hVE, hE⟩ := card_bounds hG (by simpa [hn, hm] using hb)
    refine ((h₁ s G hG hs).seq fun s₁ hs₁ hf₁ => (h₂ s₁ G hG hs₁ ?_).seq
      fun s₂ ⟨hk, hbin, _, _, hcut, htestec⟩ hf₂ => (h₃ s₂ G hG ?_ hbin).frame.mono le_rfl
        ?_).mono ?_ fun _ h => h
    · rw [hf₁.nat _ (by decide)]
      exact hs.vertexSet_eq
    · refine holdsGraph_frame (holdsGraph_frame hs hf₁ ?_ ?_ ?_ ?_) hf₂ ?_ ?_ ?_ ?_ <;> decide
    · rintro s₃ ⟨⟨hF, -⟩, hf₃⟩
      rw [hf₃.nat _ (by decide), hF]
      exact ⟨hk, hcut, htestec⟩
    · generalize E(G).ncard = m at *
      generalize V(G).ncard = n at *
      have h1 : m ≤ m * n := Nat.le_mul_of_pos_right _ (by omega)
      have h2 : n ≤ m * n := Nat.le_mul_of_pos_left _ hE
      calc C₁ * (n + m) + (C₂ * (n * (n + m)) + C₃ * (m + 1))
          ≤ C₁ * (3 * (m * n + 1)) + (C₂ * (n * (3 * m)) + C₃ * (2 * (m * n + 1))) := by
            gcongr <;> omega
        _ ≤ (C₀ + 3 * C₁ + 3 * C₂ + 2 * C₃) * (m * n + 1) := by nlinarith
  · nlinarith

/-- The edge-connectivity does not depend on the names of the edges: if `ι` renames the edges of `G`
into those of `H`, a graph on the same nodes, then the sets `E(X)` have the same sizes in both. -/
theorem edgeConnectivity_eq_of_bijOn {β : Type*} {H : Graph ℕ β} (hH : IsMultigraph H) {ι : ℕ → β}
    (hV : V(G) = V(H)) (hι : Set.BijOn ι E(G) E(H))
    (hlink : ∀ e ∈ E(G), ∀ x y, G.IsLink e x y ↔ H.IsLink (ι e) x y) :
    IsMultigraph G ∧ E(G).ncard = E(H).ncard ∧ edgeConnectivity G = edgeConnectivity H := by
  have hG : IsMultigraph G :=
    { finite_vertexSet := hV ▸ hH.finite_vertexSet
      finite_edgeSet := hι.finite_iff_finite.2 hH.finite_edgeSet
      not_isLink_self := fun e x he => hH.not_isLink_self _ x ((hlink e he.edge_mem x x).1 he)
      two_le_ncard := hV ▸ hH.two_le_ncard }
  refine ⟨hG, by rw [← hι.image_eq, hι.injOn.ncard_image], ?_⟩
  have hcut : ∀ X, (G.edgeCut X).ncard = (H.edgeCut X).ncard := fun X => by
    have himage : ι '' G.edgeCut X = H.edgeCut X := by
      ext f
      constructor
      · rintro ⟨e, he, rfl⟩
        obtain ⟨u, v, huv, hu, hv⟩ := mem_edgeCut_iff.1 he
        exact mem_edgeCut_iff.2 ⟨u, v, (hlink e huv.edge_mem u v).1 huv, hu, hv⟩
      · intro hf
        obtain ⟨u, v, huv, hu, hv⟩ := mem_edgeCut_iff.1 hf
        obtain ⟨e, he, rfl⟩ := hι.surjOn huv.edge_mem
        exact ⟨e, mem_edgeCut_iff.2 ⟨u, v, (hlink e he u v).2 huv, hu, hv⟩, rfl⟩
    rw [← himage, (hι.injOn.mono edgeCut_subset_edgeSet).ncard_image]
  refine (isLeast_edgeConnectivity hG).unique ?_
  simp only [hcut, hV]
  exact isLeast_edgeConnectivity hH

/-! ### The first `k` forests -/

/-- The last loop of `sparseSubgraph` marks the edges `e` with `q(e) ≤ k`. -/
private theorem markPrefix_spec (hs : s.HoldsGraph G) :
    Within (forLt "e" "m" (.cond ("k" <ₙ "q"⟪"e"⟫) ("F"⟦"e"⟧ ≔ 𝟎) ("F"⟦"e"⟧ ≔ 𝟏))) s
      ((2 + 2) * E(G).ncard + 2) fun s' => ∀ e ∈ E(G),
        (s'.natArray "F" e = 1 ↔ s.natArray "q" e ≤ s.nat "k") := by
  refine (Within.forLt (N := E(G).ncard) (c := 2) (fun j s' => s'.nat "k" = s.nat "k" ∧
    s'.natArray "q" = s.natArray "q" ∧ ∀ e < j,
      (s'.natArray "F" e = 1 ↔ s.natArray "q" e ≤ s.nat "k")) (by decide)
    (ncard_edgeSet_of_holds hs).symm (by simp) ?_).mono le_rfl ?_
  · rintro j s' hj hi hn ⟨hk, hq, hF⟩
    refine Within.of_wp (wp_cond.2 ⟨by omega, fun hb => ?_, fun hb => ?_⟩) <;>
      simp only [Test.Holds, NatExpr.eval, hk, hq, hi, not_lt] at hb <;>
      simp only [wp_setNatArray, NatExpr.eval, Memory.nat_setNatArray, Memory.natArray_setNat,
        Memory.natArray_setNatArray, Memory.nat_setNat, hi, hn, hk, hq] <;>
      refine ⟨by omega, trivial, trivial, by simp, by simp, fun e he => ?_⟩ <;>
      rcases Nat.lt_succ_iff_lt_or_eq.1 he with he | rfl
    · simp [Function.update_of_ne he.ne, hF e he]
    · simp [hb]
    · simp [Function.update_of_ne he.ne, hF e he]
    · simp [hb]
  · rintro s' ⟨⟨-, -, hF⟩, -, -⟩ e he
    refine hF e ?_
    rw [hs.edgeSet_eq] at he
    rwa [ncard_edgeSet_of_holds hs]

/-- `sparseSubgraph` marks the edges of `E_1 ∪ ⋯ ∪ E_k`, in time `O(|V| + |E|)`. -/
theorem sparseSubgraph_spec : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ), IsMultigraph G →
    s.HoldsGraph G → Within sparseSubgraph s (C * (V(G).ncard + E(G).ncard)) fun s' =>
      ∃ l E, Forest G l E ∧ s'.markedEdges G = ⋃ i ∈ Set.Icc 1 (s.nat "k"), E i := by
  obtain ⟨C, h⟩ := loadGraph_forest_spec
  refine ⟨C + 6, fun s G hG hs => Within.seq_assoc (((h s G hG hs).seq fun s₂ hs₂ hf =>
    (markPrefix_spec hs₂.1).mono le_rfl fun s' hs' => ?_).mono ?_ fun _ h => h)⟩
  · obtain ⟨-, ⟨l, hl⟩, hq, -⟩ := hs₂
    refine ⟨l, _, hl, ?_⟩
    rw [hf.nat _ (by decide)] at hs'
    ext e
    simp only [Memory.markedEdges, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨he, hFe⟩
      exact ⟨_, ⟨(hq e he).1, (hs' e he).1 hFe⟩, he, rfl⟩
    · rintro ⟨i, hi, he, rfl⟩
      exact ⟨he, (hs' e he).2 hi.2⟩
  · have := hG.two_le_ncard
    nlinarith

/-! ### CAPFOREST on the input -/

/-- `runCapforest` applies CAPFOREST to the input, in time `O(|E| + |V| log |V|)`. -/
theorem runCapforest_spec : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ) (c : ℕ → ℝ), IsNetwork G c →
    s.HoldsNetwork G c →
      Within runCapforest s (C * (E(G).ncard + V(G).ncard * Nat.log 2 V(G).ncard)) fun s' =>
        ∃ l, IsScan G c l (s'.realArray "q") := by
  obtain ⟨C₁, h₁⟩ := loadGraph_spec
  obtain ⟨C₂, h₂⟩ := capforest_spec
  refine ⟨C₁ + 5 + C₂, fun s G c hN hs => ?_⟩
  have hG := hN.toIsMultigraph
  refine ((h₁ s G hG hs.toHoldsGraph).seq (T' := (1 + 2) * E(G).ncard + 2 +
    C₂ * (E(G).ncard + V(G).ncard * Nat.log 2 V(G).ncard)) fun s₁ hs₁ hf₁ => ?_).mono ?_
      fun _ h => h
  · have hm : s₁.nat "m" = E(G).ncard := by
      rw [hf₁.nat _ (by decide), ncard_edgeSet_of_holds hs.toHoldsGraph]
    refine (Within.forLt (N := E(G).ncard) (c := 1) (fun j s' =>
      s'.realArray "c" = s.realArray "c" ∧ ∀ e < j, s'.realArray "w" e = s.realArray "c" e)
      (by decide) hm (by simp [hf₁.realArray "c" (by decide)]) ?_).seq ?_
    · rintro j s' hj hi hn ⟨hc, hw⟩
      refine Within.of_wp ?_
      simp only [wp_setRealArray, NatExpr.eval, RealExpr.eval, Memory.nat_setRealArray,
        Memory.realArray_setNat, Memory.realArray_setRealArray, hi, hn, hc]
      refine ⟨le_rfl, trivial, trivial, by simp, fun e he => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 he with he | rfl
      · simp [Function.update_of_ne he.ne, hw e he]
      · simp
    · rintro s₂ ⟨⟨-, hw⟩, -, -⟩ hf₂
      have hwc : ∀ e ∈ E(G), s₂.realArray "w" e = c e := by
        intro e he
        rw [← hs.capacity_eq e he]
        refine hw e ?_
        rw [hs.edgeSet_eq] at he
        rwa [ncard_edgeSet_of_holds hs.toHoldsGraph]
      refine (h₂ s₂ G ⟨hG, fun e he => hwc e he ▸ hN.capacity_pos e he⟩ (hs₁.frame hf₂ ?_ ?_ ?_ ?_
        ?_ ?_)).mono le_rfl fun s₃ ⟨l, hl⟩ => ⟨l, hl.congr hwc fun _ _ => rfl⟩ <;> decide
  · have h1 := one_le_log hG
    have h2 := hG.two_le_ncard
    have h3 : V(G).ncard ≤ V(G).ncard * Nat.log 2 V(G).ncard := Nat.le_mul_of_pos_right _ h1
    nlinarith

/-! ### The merging of the parallel edges -/

/-- `F` becomes the set of the edges of the current graph. -/
def markCurrent : Program :=
  forLt "e" "m" ("F"⟦"e"⟧ ≔ 𝟎) ;; forLt "j" "M" ("F"⟦"eid"⟪"j"⟫⟧ ≔ 𝟏)

/-- `markCurrent` marks the edges of the current graph, which form the set `R`, in time
`O(|E| + 1)`. It does not use the nodes of the current graph. -/
theorem markCurrent_spec {R : Set ℕ} (hG : IsMultigraph G) (hs : s.HoldsGraph G)
    (hR : Set.BijOn (s.natArray "eid") {j | j < s.nat "M"} R) (hRG : R ⊆ E(G)) :
    Within markCurrent s (6 * E(G).ncard + 4) fun s' => s'.markedEdges G = R := by
  have hM : s.nat "M" ≤ E(G).ncard := by
    refine le_trans (le_of_eq ?_) (Set.ncard_le_ncard hRG hG.finite_edgeSet)
    rw [← hR.image_eq, hR.injOn.ncard_image]
    exact ((Set.ncard_eq_toFinset_card' _).trans (by simp)).symm
  refine Within.mono (T := (1 + 2) * E(G).ncard + 2 + ((1 + 2) * s.nat "M" + 2)) ?_ (by omega)
    fun _ h => h
  refine (Within.forLt (N := E(G).ncard) (c := 1) (fun j s' => ∀ e < j, s'.natArray "F" e = 0)
    (by decide) (ncard_edgeSet_of_holds hs).symm (by simp) ?_).seq ?_
  · rintro j s' hj hi hn hF
    refine Within.of_wp ?_
    simp only [wp_setNatArray, NatExpr.eval, Memory.nat_setNatArray, Memory.natArray_setNat,
      Memory.natArray_setNatArray, hi, hn]
    refine ⟨le_rfl, trivial, trivial, fun e he => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 he with he | rfl
    · simp [Function.update_of_ne he.ne, hF e he]
    · simp
  · rintro s₁ ⟨hF, -, -⟩ hf₁
    refine (Within.forLt (N := s.nat "M") (c := 1) (fun j s' =>
      s'.natArray "eid" = s.natArray "eid" ∧ ∀ e < E(G).ncard,
        (s'.natArray "F" e = 1 ↔ ∃ i < j, s.natArray "eid" i = e)) (by decide)
      (hf₁.nat _ (by decide)) ⟨by simp [hf₁.natArray "eid" (by decide)], fun e he => by
        simp [hF e he]⟩ ?_).mono le_rfl ?_
    · rintro j s' hj hi hn ⟨heid, hF⟩
      refine Within.of_wp ?_
      simp only [wp_setNatArray, NatExpr.eval, Memory.nat_setNatArray, Memory.natArray_setNat,
        Memory.natArray_setNatArray, hi, hn, heid]
      refine ⟨le_rfl, trivial, trivial, by simp, fun e he => ?_⟩
      have hsucc : (∃ i < j + 1, s.natArray "eid" i = e) ↔
          (∃ i < j, s.natArray "eid" i = e) ∨ s.natArray "eid" j = e := by
        constructor
        · rintro ⟨i, hij, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hij with hij | rfl
          exacts [.inl ⟨i, hij, h⟩, .inr h]
        · rintro (⟨i, hij, h⟩ | h)
          exacts [⟨i, by omega, h⟩, ⟨j, by omega, h⟩]
      rw [hsucc, ← hF e he]
      by_cases hej : s.natArray "eid" j = e
      · simp [hej]
      · simp [Function.update_of_ne (Ne.symm hej), hej]
    · rintro s₂ ⟨⟨-, hF₂⟩, -, -⟩
      ext e
      have hlt : e ∈ E(G) ↔ e < E(G).ncard := by
        rw [ncard_edgeSet_of_holds hs, hs.edgeSet_eq, Set.mem_ofPred_eq]
      rw [Memory.markedEdges, Set.mem_ofPred_eq, ← hR.image_eq]
      constructor
      · rintro ⟨he, hFe⟩
        exact (hF₂ e (hlt.1 he)).1 hFe
      · rintro ⟨i, hi, rfl⟩
        have he := hRG (hR.mapsTo hi)
        exact ⟨he, (hF₂ _ (hlt.1 he)).2 ⟨i, hi, rfl⟩⟩

/-- `mergeParallel` and `markCurrent` merge the parallel edges and mark those that remain, in time
`O(|E| + 1)`. -/
theorem mergeParallel_markCurrent_spec : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ) (c : ℕ → ℝ),
    IsNetwork G c → s.HoldsNetwork G c →
      Within (mergeParallel ;; markCurrent) s (C * (E(G).ncard + 1)) fun s' =>
        IsMerging G c (s'.markedEdges G) (s'.realArray "w") := by
  obtain ⟨C, h⟩ := mergeParallel_spec
  refine ⟨C + 6, fun s G c hN hs => ?_⟩
  refine ((h s G c hN hs).seq fun s₁ ⟨R, hR, heid, _⟩ hf₁ => ((markCurrent_spec hN.toIsMultigraph
    (holdsGraph_frame hs.toHoldsGraph hf₁ ?_ ?_ ?_ ?_) heid
      hR.subset).frame.mono le_rfl ?_)).mono ?_ fun _ h => h
  any_goals decide
  · rintro s₂ ⟨hF, hf₂⟩
    rw [hF, hf₂.realArray _ (by decide)]
    exact hR
  · rw [add_mul]
    omega

/-! ### Theorem 5.1 -/

/-- The costs of the merging of the edges, of MINCUT on a network with `n` nodes and `p` edges, and
of the last loop add up to `O(m + p n + n² log n)`, as `n ≤ n² log n`. -/
private theorem minCut_cost {C₁ C₂ C₃ n m p : ℕ} (hn : 2 ≤ n) :
    C₁ * (n + m) + (C₂ * (n * (p + n * Nat.log 2 n)) + C₃ * (m + 1)) ≤
      (C₁ + C₂ + C₃) * (m + p * n + n ^ 2 * Nat.log 2 n) := by
  have hlog : 1 ≤ Nat.log 2 n := Nat.log_pos one_lt_two hn
  generalize Nat.log 2 n = L at *
  have h1 : n ≤ n ^ 2 * L := (Nat.le_self_pow two_ne_zero n).trans (Nat.le_mul_of_pos_right _ hlog)
  have h2 : n + m ≤ m + p * n + n ^ 2 * L := by omega
  have h3 : n * (p + n * L) ≤ m + p * n + n ^ 2 * L := by
    have : n * (p + n * L) = p * n + n ^ 2 * L := by ring
    omega
  have h4 : m + 1 ≤ m + p * n + n ^ 2 * L := by omega
  rw [add_mul, add_mul, add_assoc]
  gcongr

/-- `computeMinCut` computes `c(N)` and a minimum cut in time `O(|E| + p|V| + |V|² log |V|)`. The
array `F` holds only zeros and ones on the edges. -/
theorem computeMinCut_spec : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ) (c : ℕ → ℝ), IsNetwork G c →
    s.HoldsNetwork G c → Within computeMinCut s (C * (E(G).ncard + adjacentPairs G * V(G).ncard +
        V(G).ncard ^ 2 * Nat.log 2 V(G).ncard)) fun s' =>
      s'.real "k" = minCut G c ∧ IsMinimumCapacityCut G c (s'.markedEdges G) ∧
        (∀ e ∈ E(G), s'.natArray "F" e = 0 ∨ s'.natArray "F" e = 1) ∧
          (Connected G → ∃ R c', IsMerging G c R c' ∧
            ∃ i F, Mincut (G.restrict R) c' i (s'.real "k") F ∧ s'.markedEdges G =
              {e | ∃ e' ∈ F, ∃ x y, G.IsLink e x y ∧ G.IsLink e' x y}) := by
  obtain ⟨C₁, h₁⟩ := mergeEdges_spec
  obtain ⟨C₂, h₂⟩ := mincut_spec
  obtain ⟨C₃, h₃⟩ := markCut_spec
  refine ⟨C₁ + C₂ + C₃, fun s G c hN hs => ?_⟩
  have hG := hN.toIsMultigraph
  refine ((h₁ s G c hN hs).seq (T' := C₂ * (V(G).ncard * (adjacentPairs G +
      V(G).ncard * Nat.log 2 V(G).ncard)) + C₃ * (E(G).ncard + 1))
    fun s₁ ⟨R, hR, hcur⟩ hf₁ => ?_).mono (minCut_cost hG.two_le_ncard) fun _ h => h
  obtain ⟨-, hp, hN', -, hmin⟩ := hR.spec hN
  have hmc := h₂ s₁ (G.restrict R) hN' hcur (by
    rw [hf₁.nat _ (by decide)]; exact hs.vertexSet_eq)
  rw [hp] at hmc
  refine hmc.seq fun s₂ ⟨hk, hbin, _, _, hcut, hmincut⟩ hf₂ => ?_
  have hs₂ : s₂.HoldsGraph G := by
    refine holdsGraph_frame (holdsGraph_frame hs.toHoldsGraph hf₁ ?_ ?_ ?_ ?_) hf₂ ?_ ?_ ?_ ?_ <;>
      decide
  refine (h₃ s₂ G hG hs₂ hbin).frame.mono le_rfl ?_
  rintro s₃ ⟨⟨hF, hFbin⟩, hf₃⟩
  rw [hf₃.real _ (by decide), hF, hR.edgeCut_eq]
  refine ⟨hk.trans (hR.minCut_eq hN), hmin _ hcut, hFbin, fun hc => ⟨R, _, hR, ?_⟩⟩
  obtain ⟨i, hi⟩ := hmincut fun x hx y hy => (hc x hx y hy).of_forall_isLink fun e u v huv => by
    obtain ⟨e', he', huv'⟩ := hR.exists_mem e u v huv
    exact .of_isLink (e := e') (by rw [restrict_isLink]; exact ⟨he', huv'⟩)
  exact ⟨i, _, hi, rfl⟩

end Nagamochi1992.Programs
