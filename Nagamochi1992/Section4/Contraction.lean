module

public import Nagamochi1992.Section3.Forest
public import Nagamochi1992.Section4.Contract

/-! # Section 4: contraction of two nodes, and Lemma 4.2 -/

@[expose] public section

namespace Nagamochi1992

open Graph

variable {α β : Type*} {G : Graph α β}

/-- In a graph with two nodes, every edge joins them. -/
theorem edgeCut_eq_edgeSet_of_two_nodes (hG : IsMultigraph G) {x y : α} (hV : V(G) = {x, y}) :
    G.edgeCut {x} = E(G) := by
  refine edgeCut_subset_edgeSet.antisymm fun e he => ?_
  obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet he
  have hne : u ≠ v := fun h => hG.not_isLink_self e v (h ▸ huv)
  have hu : u = x ∨ u = y := by simpa [hV] using huv.left_mem
  have hv : v = x ∨ v = y := by simpa [hV] using huv.right_mem
  rw [huv.mem_edgeCut_iff, Set.mem_singleton_iff, Set.mem_singleton_iff]
  rcases hu with rfl | rfl
  · exact .inl ⟨rfl, hne.symm⟩
  · rcases hv with rfl | rfl
    · exact .inr ⟨rfl, hne⟩
    · exact absurd rfl hne

/-- **Section 4** (`sec4:two-nodes`). For a graph with `V = {x, y}`,
`λ(G) = δ(G) = |E| = |E(x)| = |E(y)|`. -/
theorem edgeConnectivity_of_two_nodes (hG : IsMultigraph G) {x y : α} (hxy : x ≠ y)
    (hV : V(G) = {x, y}) :
    edgeConnectivity G = E(G).ncard ∧ minDegree G = E(G).ncard ∧
      (G.edgeCut {x}).ncard = E(G).ncard ∧ (G.edgeCut {y}).ncard = E(G).ncard := by
  have hx := edgeCut_eq_edgeSet_of_two_nodes hG hV
  have hy := edgeCut_eq_edgeSet_of_two_nodes hG (hV.trans (Set.pair_comm x y))
  have hδ : minDegree G = E(G).ncard := by
    obtain ⟨w, hw, hdeg⟩ := exists_ncard_edgeCut_eq_minDegree hG
    rw [hV, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · rw [← hdeg, hx]
    · rw [← hdeg, hy]
  refine ⟨le_antisymm ((edgeConnectivity_le_minDegree hG).trans_eq hδ) ?_, hδ, by rw [hx],
    by rw [hy]⟩
  obtain ⟨⟨X, hX, hne, hXV, hcard⟩, -⟩ := isLeast_edgeConnectivity hG
  rw [hV] at hX hXV
  rcases Set.subset_pair_iff_eq.1 hX with rfl | rfl | rfl | rfl
  · exact absurd hne Set.not_nonempty_empty
  · rw [← hcard, hx]
  · rw [← hcard, hy]
  · exact absurd rfl hXV

/-- The contraction of two nodes of a graph with at least three nodes is again a graph of the
paper, with one node less. -/
theorem isMultigraph_contract (hG : IsMultigraph G) (h3 : 3 ≤ V(G).ncard) {x y : α}
    (hx : x ∈ V(G)) (hy : y ∈ V(G)) (hxy : x ≠ y) :
    IsMultigraph (contract G x y) ∧ V(contract G x y).ncard = V(G).ncard - 1 :=
  ⟨isMultigraph_contract_of_three_le hG h3 hx hy hxy, ncard_vertexSet_contract hx hy hxy⟩

set_option linter.unusedVariables false in
/-- **Lemma 4.1 (1)** (`lem:4.1.1`). If `G/{x, y} - F` is disconnected, where `F` is a subset of the
edges of `G/{x, y}`, then `G - F` is disconnected. -/
theorem lemma4_1_1 (hG : IsMultigraph G) (h3 : 3 ≤ V(G).ncard) {x y : α} (hx : x ∈ V(G))
    (hy : y ∈ V(G)) (hxy : x ≠ y) {F : Set β} (hF : F ⊆ E(contract G x y))
    (h : ¬ Connected ((contract G x y).deleteEdges F)) : ¬ Connected (G.deleteEdges F) :=
  (isCut_of_contract hx hxy ⟨hF, h⟩).2

/-- **Lemma 4.1 (2)** (`lem:4.1.2`). `λ(G) ≤ λ(G/{x, y})`. -/
theorem lemma4_1_2 (hG : IsMultigraph G) (h3 : 3 ≤ V(G).ncard) {x y : α} (hx : x ∈ V(G))
    (hy : y ∈ V(G)) (hxy : x ≠ y) : edgeConnectivity G ≤ edgeConnectivity (contract G x y) := by
  rw [← isEdgeConnected_iff_le (isMultigraph_contract hG h3 hx hy hxy).1]
  intro F hF hlt
  by_contra hc
  exact lemma4_1_1 hG h3 hx hy hxy hF hc
    ((isEdgeConnected_iff_le hG).2 le_rfl F (hF.trans edgeSet_contract_subset) hlt)

/-- **Lemma 4.1 (3)** (`lem:4.1.3`). If `λ(x, y; G) ≥ k`, then `λ(G) ≥ k` if and only if
`λ(G/{x, y}) ≥ k`. -/
theorem lemma4_1_3 (hG : IsMultigraph G) (h3 : 3 ≤ V(G).ncard) {x y : α} (hx : x ∈ V(G))
    (hy : y ∈ V(G)) (hxy : x ≠ y) {k : ℕ} (hk : k ≤ localConnectivity G x y) :
    k ≤ edgeConnectivity G ↔ k ≤ edgeConnectivity (contract G x y) := by
  refine ⟨fun h => h.trans (lemma4_1_2 hG h3 hx hy hxy), fun h => ?_⟩
  by_contra! hlt
  obtain ⟨X, hX, hne, hV, hcard⟩ := (isLeast_edgeConnectivity hG).1
  have hsep : x ∈ X ↔ y ∈ X := by
    by_contra hsep
    have hle : localConnectivity G x y ≤ (G.edgeCut X).ncard := by
      by_cases hxX : x ∈ X
      · exact localConnectivity_le_ncard_edgeCut hxX fun hyX => hsep ⟨fun _ => hyX, fun _ => hxX⟩
      · have hyX : y ∈ X := by
          by_contra hyX
          exact hsep ⟨fun h => absurd h hxX, fun h => absurd h hyX⟩
        rw [← edgeCut_vertexSet_diff]
        exact localConnectivity_le_ncard_edgeCut ⟨hx, hxX⟩ fun h => h.2 hyX
    omega
  obtain ⟨X', hX', hne', hV', hcut⟩ := exists_edgeCut_contract_eq hx hy hxy hX hne hV hsep
  have := edgeConnectivity_le_ncard_edgeCut (isMultigraph_contract hG h3 hx hy hxy).1 hX' hne' hV'
  rw [hcut] at this
  omega

theorem one_le_minDegree (hG : IsMultigraph G) (hc : Connected G) : 1 ≤ minDegree G := by
  refine le_trans ?_ (edgeConnectivity_le_minDegree hG)
  rw [← isEdgeConnected_iff_le hG]
  intro F hF hlt
  have hF0 : F = ∅ := (Set.ncard_eq_zero (hG.finite_edgeSet.subset hF)).1 (by omega)
  rwa [hF0, deleteEdges_empty]

/-- In a connected graph `G`, FOREST can be carried out, and there is an edge in `E_{δ(G)}`. -/
theorem exists_isLink_mem_forest (hG : IsMultigraph G) (hc : Connected G) :
    ∃ l E e u v, Forest G l E ∧ G.IsLink e u v ∧ e ∈ E (minDegree G) := by
  obtain ⟨l, E, h⟩ := exists_forest hG
  obtain ⟨e, he⟩ := lemma3_3_2 hG h (one_le_minDegree hG hc)
  have hE := (lemma3_2_partition hG h).1
  have hi : minDegree G ∈ Set.Icc 1 E(G).ncard := by
    by_contra hi
    rw [hE.eq_empty _ hi] at he
    exact he
  have heG : e ∈ E(G) := hE.iUnion_eq ▸ Set.mem_biUnion hi he
  obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet heG
  exact ⟨l, E, e, u, v, h, huv, he⟩

theorem IsMultigraph.ne_of_isLink (hG : IsMultigraph G) {e : β} {u v : α} (h : G.IsLink e u v) :
    u ≠ v := fun huv => hG.not_isLink_self e v (huv ▸ h)

/-- The first graph of a sequence of contractions of a graph with at least three nodes can be put
before a sequence of contractions of the graph that the first contraction gives. -/
theorem IsContractionSequence.cons (hG : IsMultigraph G) {l : List α} {E : ℕ → Set β} {e : β}
    {u v : α} (hE : Forest G l E) (huv : G.IsLink e u v) (he : e ∈ E (minDegree G))
    {H : ℕ → Graph α β} (hH : IsContractionSequence (Nagamochi1992.contract G u v) H) :
    IsContractionSequence G fun j => if j ≤ 1 then G else H (j - 1) where
  start := by simp
  contract j hj hjV := by
    rcases hj.eq_or_lt with rfl | hj
    · exact ⟨l, E, e, u, v, by simpa using hE, by simpa using huv, by simpa using he,
        by simpa using hH.start⟩
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hV := ncard_vertexSet_contract huv.left_mem huv.right_mem (hG.ne_of_isLink huv)
      have h := hH.contract i (by omega) (by omega)
      rwa [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- A connected graph has such a sequence. In a disconnected graph the construction stops at a graph
`G^j` with `δ(G^j) = 0`, for which there is no set `E^j_{δ(G^j)}`. -/
theorem exists_isContractionSequence (hG : IsMultigraph G) (hc : Connected G) :
    ∃ H, IsContractionSequence G H := by
  obtain ⟨n, hn⟩ : ∃ n, V(G).ncard = n + 2 := ⟨V(G).ncard - 2, by have := hG.two_le_ncard; omega⟩
  induction n generalizing G with
  | zero => exact ⟨fun _ => G, rfl, fun j hj hjV => by omega⟩
  | succ n ih =>
    obtain ⟨l, E, e, u, v, hE, huv, he⟩ := exists_isLink_mem_forest hG hc
    have hne := hG.ne_of_isLink huv
    obtain ⟨hG', hV'⟩ := isMultigraph_contract hG (by omega) huv.left_mem huv.right_mem hne
    obtain ⟨H, hH⟩ := ih hG' (connected_contract huv.left_mem hne hc) (by omega)
    exact ⟨_, hH.cons hG hE huv he⟩

namespace IsContractionSequence

variable {H : ℕ → Graph α β}

/-- The graphs of the sequence are graphs of the paper, and `G^j` has `|V| - j + 1` nodes. -/
theorem isMultigraph (hG : IsMultigraph G) (hH : IsContractionSequence G H) {j : ℕ} (hj : 1 ≤ j)
    (hjV : j ≤ V(G).ncard - 1) : IsMultigraph (H j) ∧ V(H j).ncard = V(G).ncard - j + 1 := by
  induction j, hj using Nat.le_induction with
  | base =>
    have := hG.two_le_ncard
    exact ⟨hH.start ▸ hG, by rw [hH.start]; omega⟩
  | succ j hj ih =>
    obtain ⟨hGj, hVj⟩ := ih (by omega)
    obtain ⟨l, E, e, u, v, -, huv, -, h⟩ := hH.contract j hj hjV
    have := isMultigraph_contract hGj (by omega) huv.left_mem huv.right_mem (hGj.ne_of_isLink huv)
    rw [h]
    exact ⟨this.1, by omega⟩

/-- **(4.2)** (`eq:4.2`). `λ(G^1) ≤ λ(G^2) ≤ ⋯ ≤ λ(G^{|V|-1})`. -/
theorem equation4_2 (hG : IsMultigraph G) (hH : IsContractionSequence G H) {j : ℕ} (hj : 1 ≤ j)
    (hjV : j + 1 ≤ V(G).ncard - 1) : edgeConnectivity (H j) ≤ edgeConnectivity (H (j + 1)) := by
  obtain ⟨hGj, hVj⟩ := hH.isMultigraph hG hj (by omega)
  obtain ⟨l, E, e, u, v, -, huv, -, h⟩ := hH.contract j hj hjV
  rw [h]
  exact lemma4_1_2 hGj (by omega) huv.left_mem huv.right_mem (hGj.ne_of_isLink huv)

/-- **(4.3)** (`eq:4.3`). `λ(G^j) ≤ δ(G^j)`. -/
theorem equation4_3 (hG : IsMultigraph G) (hH : IsContractionSequence G H) {j : ℕ} (hj : 1 ≤ j)
    (hjV : j ≤ V(G).ncard - 1) : edgeConnectivity (H j) ≤ minDegree (H j) :=
  edgeConnectivity_le_minDegree (hH.isMultigraph hG hj hjV).1

theorem nonempty_Icc (hG : IsMultigraph G) : (Set.Icc 1 (V(G).ncard - 1)).Nonempty :=
  ⟨1, le_rfl, by have := hG.two_le_ncard; omega⟩

/-- **(4.4)** (`eq:4.4`), where `k` is the minimum **(4.1)** (`eq:4.1`) of the numbers `δ(G^j)`:
`λ(G) ≤ k`. -/
theorem equation4_4 (hG : IsMultigraph G) (hH : IsContractionSequence G H) :
    edgeConnectivity G ≤ sInf ((fun j => minDegree (H j)) '' Set.Icc 1 (V(G).ncard - 1)) := by
  refine le_csInf ((nonempty_Icc hG).image _) ?_
  rintro _ ⟨j, ⟨hj, hjV⟩, rfl⟩
  refine le_trans ?_ (hH.equation4_3 hG hj hjV)
  induction j, hj using Nat.le_induction with
  | base => rw [hH.start]
  | succ j hj ih => exact (ih (by omega)).trans (hH.equation4_2 hG hj hjV)

/-- **(4.5)** (`eq:4.5`). `λ(G^{|V|-1}) = δ(G^{|V|-1}) ≥ k`. -/
theorem equation4_5 (hG : IsMultigraph G) (hH : IsContractionSequence G H) :
    edgeConnectivity (H (V(G).ncard - 1)) = minDegree (H (V(G).ncard - 1)) ∧
      sInf ((fun j => minDegree (H j)) '' Set.Icc 1 (V(G).ncard - 1)) ≤
        minDegree (H (V(G).ncard - 1)) := by
  have h2 := hG.two_le_ncard
  obtain ⟨hGj, hVj⟩ := hH.isMultigraph hG (j := V(G).ncard - 1) (by omega) le_rfl
  obtain ⟨x, y, hxy, hV⟩ := Set.ncard_eq_two.1 (by omega : V(H (V(G).ncard - 1)).ncard = 2)
  obtain ⟨hl, hδ, -, -⟩ := edgeConnectivity_of_two_nodes hGj hxy hV
  exact ⟨hl.trans hδ.symm, Nat.sInf_le ⟨_, ⟨by omega, le_rfl⟩, rfl⟩⟩

/-- **(4.6)** (`eq:4.6`). `λ(u^j, v^j; G^j) ≥ δ(G^j)`, and `δ(G^j) ≥ k`: for an edge `(u, v)` of
the set `E^j_{δ(G^j)}`. -/
theorem equation4_6 (hG : IsMultigraph G) (hH : IsContractionSequence G H) {j : ℕ} (hj : 1 ≤ j)
    (hjV : j ≤ V(G).ncard - 1) {l : List α} {E : ℕ → Set β} (hE : Forest (H j) l E) {e : β}
    {u v : α} (huv : (H j).IsLink e u v) (he : e ∈ E (minDegree (H j))) :
    minDegree (H j) ≤ localConnectivity (H j) u v ∧
      sInf ((fun j => minDegree (H j)) '' Set.Icc 1 (V(G).ncard - 1)) ≤ minDegree (H j) := by
  obtain ⟨h, h'⟩ := lemma3_3_3 (hH.isMultigraph hG hj hjV).1 hE he huv
  exact ⟨h'.trans h, Nat.sInf_le ⟨j, ⟨hj, hjV⟩, rfl⟩⟩

/-- **(4.7)** (`eq:4.7`). `λ(G^j) ≥ k` for `j = |V| - 1, |V| - 2, …, 1`. -/
theorem equation4_7 (hG : IsMultigraph G) (hH : IsContractionSequence G H) {j : ℕ} (hj : 1 ≤ j)
    (hjV : j ≤ V(G).ncard - 1) :
    sInf ((fun j => minDegree (H j)) '' Set.Icc 1 (V(G).ncard - 1)) ≤ edgeConnectivity (H j) := by
  induction hjV using Nat.decreasingInduction with
  | self =>
    obtain ⟨h, h'⟩ := hH.equation4_5 hG
    exact h'.trans_eq h.symm
  | of_succ j hjV ih =>
    obtain ⟨hGj, hVj⟩ := hH.isMultigraph hG hj (by omega)
    obtain ⟨l, E, e, u, v, hE, huv, he, h⟩ := hH.contract j hj hjV
    obtain ⟨hδ, hk⟩ := hH.equation4_6 hG hj (by omega) hE huv he
    rw [lemma4_1_3 hGj (by omega) huv.left_mem huv.right_mem (hGj.ne_of_isLink huv) (hk.trans hδ),
      ← h]
    exact ih (by omega)

/-- A cut of a graph of the sequence is a cut of `G`, by repeated applications of
Lemma 4.1 (1). -/
theorem isCut_of_isCut (hG : IsMultigraph G) (hH : IsContractionSequence G H) {j : ℕ} (hj : 1 ≤ j)
    (hjV : j ≤ V(G).ncard - 1) {F : Set β} (hF : IsCut (H j) F) : IsCut G F := by
  induction j, hj using Nat.le_induction with
  | base => rwa [hH.start] at hF
  | succ j hj ih =>
    obtain ⟨hGj, hVj⟩ := hH.isMultigraph hG hj (by omega)
    obtain ⟨l, E, e, u, v, -, huv, -, h⟩ := hH.contract j hj hjV
    rw [h] at hF
    exact ih (by omega) ⟨hF.1.trans edgeSet_contract_subset, lemma4_1_1 hGj (by omega)
      huv.left_mem huv.right_mem (hGj.ne_of_isLink huv) hF.1 hF.2⟩

end IsContractionSequence

/-- **Lemma 4.2** (`lem:4.2`). `λ(G) = min {δ(G^1), δ(G^2), …, δ(G^{|V|-1})}`. -/
theorem lemma4_2 (hG : IsMultigraph G) {H : ℕ → Graph α β} (hH : IsContractionSequence G H) :
    IsLeast ((fun j => minDegree (H j)) '' Set.Icc 1 (V(G).ncard - 1)) (edgeConnectivity G) := by
  have h2 := hG.two_le_ncard
  have h7 := hH.equation4_7 hG le_rfl (by omega)
  rw [hH.start] at h7
  rw [le_antisymm (hH.equation4_4 hG) h7]
  exact ⟨Nat.sInf_mem ((IsContractionSequence.nonempty_Icc hG).image _),
    fun k hk => Nat.sInf_le hk⟩

/-- **Section 4** (`sec4:minimum-cut`). For the index `j` that attains the minimum in (4.1), the set
of the edges incident to a node with the minimum degree in `G^j` is a minimum cut of `G`. -/
theorem isMinimumCut_edgeCut (hG : IsMultigraph G) {H : ℕ → Graph α β}
    (hH : IsContractionSequence G H) {j : ℕ} (hj : 1 ≤ j) (hjV : j ≤ V(G).ncard - 1)
    (hmin : ∀ i ∈ Set.Icc 1 (V(G).ncard - 1), minDegree (H j) ≤ minDegree (H i)) {w : α}
    (hw : w ∈ V(H j)) (hdeg : ((H j).edgeCut {w}).ncard = minDegree (H j)) :
    IsMinimumCut G ((H j).edgeCut {w}) := by
  have hGj := (hH.isMultigraph hG hj hjV).1
  have hcut : IsCut (H j) ((H j).edgeCut {w}) := isCut_edgeCut_of_ne
    (Set.singleton_subset_iff.2 hw) (Set.singleton_nonempty w) (hGj.singleton_ne_vertexSet w)
  rw [isMinimumCut_iff hG (hH.isCut_of_isCut hG hj hjV hcut), hdeg]
  have hleast : IsLeast ((fun j => minDegree (H j)) '' Set.Icc 1 (V(G).ncard - 1))
      (minDegree (H j)) :=
    ⟨⟨j, ⟨hj, hjV⟩, rfl⟩, by rintro _ ⟨i, hi, rfl⟩; exact hmin i hi⟩
  exact hleast.unique (lemma4_2 hG hH)

end Nagamochi1992
