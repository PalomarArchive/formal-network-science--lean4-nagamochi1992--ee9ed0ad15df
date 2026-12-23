module

public import Nagamochi1992.Machine.Compose
public import Nagamochi1992.Programs.Contractions
public import Nagamochi1992.Programs.Preparations

/-! # The phases of the computations of edge-connectivity

The computations of Corollaries 4.1 and 5.1 and of Section 1 apply FOREST to the input `G` once, and
then TESTEC to a graph `G_K = (V, E_1 ∪ ⋯ ∪ E_K)`, for one or several values of `K`. -/

@[expose] public section

namespace Nagamochi1992

open Graph

variable {α β : Type*} {G : Graph α β} {l : List α} {E : ℕ → Set β} {K : ℕ} {X : Set α}

/-! ### The cuts of `G_K` -/

/-- If fewer than `K` edges of `G_K` leave `X`, then these are all the edges of `G` that leave `X`:
an edge `(u, v)` of a set `E_l` with `l > K` has its ends connected by each of the forests
`E_1, …, E_K`, so that each of them has an edge that leaves `X`. -/
theorem edgeCut_prefixGraph_eq (hG : IsMultigraph G) (h : Forest G l E)
    (hX : ((prefixGraph G E K).edgeCut X).ncard < K) :
    (prefixGraph G E K).edgeCut X = G.edgeCut X := by
  have hE := (lemma3_2_partition hG h).1
  have hle : prefixGraph G E K ≤ G := prefixGraph_le
  obtain ⟨j, hj, hjK, hdisj⟩ := Set.exists_disjoint_of_ncard_lt hE.disjoint
    ((hG.prefixGraph E K).finite_edgeCut X) hX
  refine (hle.edgeCut_eq_inter).trans (Set.inter_eq_right.2 fun e he => ?_)
  by_contra heK
  obtain ⟨u, v, huv, hu, hv⟩ := mem_edgeCut_iff.1 he
  have heE := huv.edge_mem
  rw [edgeSet_prefixGraph, Set.mem_ofPred_eq, not_and'] at heK
  have hlt : ∀ i, 1 ≤ i → i ≤ K → e ∉ E i := fun i hi hiK hei => heK heE ⟨i, hi, hiK, hei⟩
  rw [← hE.iUnion_eq] at heE
  simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop] at heE
  obtain ⟨i, ⟨hi, hiE⟩, hei⟩ := heE
  have hKi : K < i := not_le.1 fun hiK => hlt i hi hiK hei
  have hjoin : Joined (G.restrict (E j)) u v := by
    refine (hE.isMaximalSpanningForest j ⟨hj, by omega⟩).joined u huv.left_mem v huv.right_mem
      (.of_isLink (e := e) ?_)
    rw [deleteEdges_isLink]
    refine ⟨huv, fun hmem => ?_⟩
    simp only [Set.mem_iUnion, Set.mem_Ico, exists_prop] at hmem
    obtain ⟨m, ⟨hm, hmj⟩, hem⟩ := hmem
    exact hlt m hm (by omega) hem
  refine hv (hjoin.mem_of_edgeCut_eq_empty (Set.eq_empty_iff_forall_notMem.2 fun f hf => ?_) hu)
  obtain ⟨x, y, hxy, hx, hy⟩ := mem_edgeCut_iff.1 hf
  rw [restrict_isLink] at hxy
  exact Set.disjoint_left.1 hdisj hxy.1
    (mem_edgeCut_iff.2 ⟨x, y, prefixGraph_isLink.2 ⟨⟨j, hj, hjK, hxy.1⟩, hxy.2⟩, hx, hy⟩)

/-- If `λ(G_K) < K`, then `λ(G) = λ(G_K)`, by Lemma 3.3 (1). -/
theorem edgeConnectivity_eq_of_prefixGraph (hG : IsMultigraph G) (h : Forest G l E)
    (hK : edgeConnectivity (prefixGraph G E K) < K) :
    edgeConnectivity (prefixGraph G E K) = edgeConnectivity G := by
  have h1 := lemma3_3_1 hG h K
  have h2 := edgeConnectivity_prefixGraph_le hG E K
  omega

/-- If `λ(G_K) < K` and the edges of `G_K` that leave `X` are a minimum cut of `G_K`, then the edges
of `G` that leave `X` are a minimum cut of `G`. -/
theorem isMinimumCut_edgeCut_of_prefixGraph (hG : IsMultigraph G) (h : Forest G l E)
    (hK : edgeConnectivity (prefixGraph G E K) < K)
    (hX : IsMinimumCut (prefixGraph G E K) ((prefixGraph G E K).edgeCut X)) :
    IsMinimumCut G (G.edgeCut X) := by
  have hcard := (isMinimumCut_iff (hG.prefixGraph E K) hX.1).1 hX
  rw [← edgeCut_prefixGraph_eq hG h (hcard.trans_lt hK)]
  exact isMinimumCut_of_prefixGraph hG h hK hX

/-- A connected graph is `1`-edge-connected. -/
theorem one_le_edgeConnectivity (hG : IsMultigraph G) (hc : Connected G) :
    1 ≤ edgeConnectivity G := by
  rw [← isEdgeConnected_iff_le hG]
  intro F hF hcard
  rw [(Set.ncard_eq_zero (hG.finite_edgeSet.subset hF)).1 (by omega), deleteEdges_empty]
  exact hc

/-- A graph with `λ(G) ≥ 1`, in particular a connected one, has at least `|V|/2` edges. -/
theorem ncard_vertexSet_le (hG : IsMultigraph G) (h : 1 ≤ edgeConnectivity G) :
    V(G).ncard ≤ 2 * E(G).ncard :=
  (Nat.le_mul_of_pos_right _ (h.trans (edgeConnectivity_le_minDegree hG))).trans
    (ncard_mul_minDegree_le hG)

namespace Programs

variable {s s' : Memory} {G : Graph ℕ ℕ} {l : List ℕ} {q : ℕ → ℕ} {K : ℕ}

/-! ### FOREST on the input -/

/-- `loadGraph` and `forest` apply FOREST to the input, in time `O(|V| + |E|)`: the edge `e` is in
the set `E_{q(e)}`. -/
theorem loadGraph_forest_spec : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ), IsMultigraph G →
    s.HoldsGraph G → Within (loadGraph ;; forest) s (C * (V(G).ncard + E(G).ncard)) fun s' =>
      s'.HoldsGraph G ∧ (∃ l, Forest G l fun i => {e ∈ E(G) | s'.natArray "q" e = i}) ∧
        (∀ e ∈ E(G), s'.natArray "q" e ∈ Set.Icc 1 E(G).ncard) ∧
          (s'.nat "comps" ≤ 1 ↔ Connected G) := by
  obtain ⟨C₁, h₁⟩ := loadGraph_spec
  obtain ⟨C₂, h₂⟩ := forest_spec
  refine ⟨C₁ + C₂, fun s G hG hs => ?_⟩
  refine ((h₁ s G hG hs).seq fun s₁ hs₁ hf₁ =>
    ((h₂ s₁ G hG hs₁).frame.mono le_rfl ?_)).mono (by rw [add_mul]) fun _ h => h
  rintro s₂ ⟨⟨⟨l, hl⟩, hc⟩, hf₂⟩
  have hs₁' := holdsGraph_frame hs hf₁ (by decide) (by decide) (by decide) (by decide)
  refine ⟨holdsGraph_frame hs₁' hf₂ (by decide) (by decide) (by decide) (by decide),
    ⟨l, (forest_iff_isScan hG l _).2 ⟨_, hl, fun _ => rfl⟩⟩, fun e he => ?_, hc⟩
  exact External.NagamochiIbaraki1992Sparse.label_mem_Icc hG hl he

/-! ### TESTEC on `G_K` -/

/-- The memory holds the input `G`, and for a run of FOREST on it, in which the edge `e` enters the
set `E_{q(e)}`, the lists of the edges of these sets. -/
structure HasForests (s : Memory) (G : Graph ℕ ℕ) (l : List ℕ) (q : ℕ → ℕ) : Prop where
  holdsGraph : s.HoldsGraph G
  forest : Forest G l fun i => {e ∈ E(G) | q e = i}
  hasClasses : HasClasses s G q

/-- The input and the lists of the sets `E_i` are kept by a program that does not write them. -/
theorem HasForests.frame {P : Program} (h : HasForests s G l q) (hf : Frame P s s')
    (hn : "n" ∉ P.natWrites) (hm : "m" ∉ P.natWrites) (hu : "u" ∉ P.natArrayWrites)
    (hv : "v" ∉ P.natArrayWrites) (hnext : "lnext" ∉ P.natArrayWrites)
    (hhead : "lhead" ∉ P.natArrayWrites) : HasForests s' G l q where
  holdsGraph := holdsGraph_frame h.holdsGraph hf hn hm hu hv
  forest := h.forest
  hasClasses := by
    rw [HasClasses, hf.natArray _ hnext, hf.natArray _ hhead]
    exact h.hasClasses

/-- The register `k` holds `λ(H)`, and the edges of `H` between the nodes marked by `side` and the
others are a minimum cut of `H`. -/
structure HasCut (s : Memory) (H : Graph ℕ ℕ) : Prop where
  k_eq : s.nat "k" = edgeConnectivity H
  sideIsBinary : SideIsBinary s
  isMinimumCut : IsMinimumCut H (H.edgeCut (markedSide s))

/-- The cut found is kept by a program that does not write it. -/
theorem HasCut.frame {P : Program} {H : Graph ℕ ℕ} (h : HasCut s H) (hf : Frame P s s')
    (hk : "k" ∉ P.natWrites) (hn : "n" ∉ P.natWrites) (hside : "side" ∉ P.natArrayWrites) :
    HasCut s' H where
  k_eq := by rw [hf.nat _ hk]; exact h.k_eq
  sideIsBinary := by rw [SideIsBinary, hf.nat _ hn, hf.natArray _ hside]; exact h.sideIsBinary
  isMinimumCut := by
    rw [markedSide, hf.nat _ hn, hf.natArray _ hside]
    exact h.isMinimumCut

/-- When `q` holds the result of FOREST on the input, `buildClasses` makes the lists of the edges of
the sets `E_i`, in time `O(|E| + 1)`. -/
theorem buildClasses_hasForests : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ), IsMultigraph G →
    s.HoldsGraph G → (∃ l, Forest G l fun i => {e ∈ E(G) | s.natArray "q" e = i}) →
      (∀ e ∈ E(G), s.natArray "q" e ∈ Set.Icc 1 E(G).ncard) →
        Within buildClasses s (C * (E(G).ncard + 1)) fun s' => ∃ l q, HasForests s' G l q := by
  obtain ⟨C, h⟩ := buildClasses_spec
  refine ⟨C, fun s G hG hs ⟨l, hl⟩ hq => ?_⟩
  refine (h s G hG hs fun e he => (hq e he).2).frame.mono le_rfl ?_
  rintro s' ⟨hs', hf⟩
  exact ⟨l, _, holdsGraph_frame hs hf (by decide) (by decide) (by decide) (by decide), hl, hs'⟩

/-- `loadGraph`, `forest` and `buildClasses` apply FOREST to the input and make the lists of the
edges of the sets `E_i`, in time `O(|V| + |E|)`. -/
theorem loadForests_spec : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ), IsMultigraph G →
    s.HoldsGraph G → Within ((loadGraph ;; forest) ;; buildClasses) s
      (C * (V(G).ncard + E(G).ncard)) fun s' => ∃ l q, HasForests s' G l q := by
  obtain ⟨C₁, h₁⟩ := loadGraph_forest_spec
  obtain ⟨C₂, h₂⟩ := buildClasses_hasForests
  refine ⟨C₁ + C₂, fun s G hG hs => ((h₁ s G hG hs).seq fun s₁ ⟨hs₁, hl, hq, _⟩ _ =>
    h₂ s₁ G hG hs₁ hl hq).mono ?_ fun _ h => h⟩
  have := hG.two_le_ncard
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _).trans_eq (add_mul ..).symm

/-- The set of marked edges is kept by a program that does not write `F`. -/
theorem markedEdges_frame {P : Program} (hf : Frame P s s') (hF : "F" ∉ P.natArrayWrites) :
    s'.markedEdges G = s.markedEdges G := by
  rw [Memory.markedEdges, Memory.markedEdges, hf.natArray _ hF]

/-- **Corollary 4.1 (1)** (`cor:4.1.1`), the algorithm after FOREST: `loadPrefix` and `testec` apply
TESTEC to `G_K`, in time `O(K|V|²)`: `G_K` has at most `K(|V| - 1)` edges. -/
theorem loadPrefix_testec_spec : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ) (l : List ℕ) (q : ℕ → ℕ),
    IsMultigraph G → HasForests s G l q → 1 ≤ s.nat "K" →
      Within (loadPrefix ;; testec) s (C * (s.nat "K" * V(G).ncard ^ 2)) fun s' =>
        HasForests s' G l q ∧ s'.nat "K" = s.nat "K" ∧
          HasCut s' (prefixGraph G (fun i => {e ∈ E(G) | q e = i}) (s.nat "K")) := by
  obtain ⟨C₁, h₁⟩ := loadPrefix_spec
  obtain ⟨C₂, h₂⟩ := testec_spec
  refine ⟨C₁ + 2 * C₂, fun s G l q hG hs hK => ?_⟩
  set H := prefixGraph G (fun i => {e ∈ E(G) | q e = i}) (s.nat "K") with hH
  have hHG : IsMultigraph H := hG.prefixGraph _ _
  refine ((h₁ s G l q hG hs.holdsGraph hs.forest hs.hasClasses hK).seq fun s₁ hs₁ hf₁ =>
    ((h₂ s₁ H hHG hs₁ ?_).frame.mono le_rfl ?_)).mono ?_ fun _ h => h
  · rw [hf₁.nat _ (by decide)]
    exact hs.holdsGraph.vertexSet_eq
  · rintro s₂ ⟨⟨hk, hbin, -, -, hcut, -⟩, hf₂⟩
    refine ⟨(hs.frame hf₁ ?_ ?_ ?_ ?_ ?_ ?_).frame hf₂ ?_ ?_ ?_ ?_ ?_ ?_,
      (hf₂.nat _ ?_).trans (hf₁.nat _ ?_), hk, hbin, hcut⟩ <;> decide
  · have hE : E(H).ncard ≤ s.nat "K" * (V(G).ncard - 1) :=
      ncard_edgeSet_prefixGraph_le hG hs.forest _
    have hV : V(H).ncard = V(G).ncard := rfl
    rw [hV]
    generalize E(H).ncard = m at *
    generalize s.nat "K" = K at *
    have hV2 := hG.two_le_ncard
    generalize V(G).ncard = n at *
    have h1 : n + m ≤ 2 * (K * n) := by
      have : K * (n - 1) ≤ K * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have : n ≤ K * n := Nat.le_mul_of_pos_left _ hK
      omega
    have h2 : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
    calc C₁ * (K * n) + C₂ * (n * (n + m))
        ≤ C₁ * (K * n ^ 2) + C₂ * (n * (2 * (K * n))) := by gcongr
      _ = (C₁ + 2 * C₂) * (K * n ^ 2) := by ring

/-- When `λ(G_K) < K`, `markCut` marks a minimum cut of `G`, and `k` is `λ(G)`. -/
theorem markCut_hasCut : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ) (l : List ℕ) (q : ℕ → ℕ) (K : ℕ),
    IsMultigraph G → HasForests s G l q →
      HasCut s (prefixGraph G (fun i => {e ∈ E(G) | q e = i}) K) →
        Within markCut s (C * (E(G).ncard + 1)) fun s' => s'.nat "k" = s.nat "k" ∧
          (s.nat "k" < K → s'.nat "k" = edgeConnectivity G ∧
            IsMinimumCut G (s'.markedEdges G)) := by
  obtain ⟨C, h⟩ := markCut_spec
  refine ⟨C, fun s G l q K hG hs hc => ?_⟩
  refine (h s G hG hs.holdsGraph hc.sideIsBinary).frame.mono le_rfl ?_
  rintro s' ⟨⟨hF, -⟩, hf⟩
  have hk := hf.nat "k" (by decide)
  refine ⟨hk, fun hK => ?_⟩
  rw [hc.k_eq] at hK
  rw [hk, hc.k_eq, hF]
  exact ⟨edgeConnectivity_eq_of_prefixGraph hG hs.forest hK,
    isMinimumCut_edgeCut_of_prefixGraph hG hs.forest hK hc.isMinimumCut⟩

end Programs

end Nagamochi1992
