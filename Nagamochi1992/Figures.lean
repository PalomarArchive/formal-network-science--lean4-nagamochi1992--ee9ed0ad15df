module

public import Nagamochi1992.Section4.Testec

/-! # Figures 1, 2 and 3

The multigraph of Figure 1, its labels by FOREST in Figure 2, and the run of TESTEC in Figure 3,
which finds its edge-connectivity and a minimum cut. The nodes `x_1, …, x_8` and the edges
`e_1, …, e_30` of Figure 2 are named by their indices.

The figures are checked on tables: a finite graph is given by the list of its nodes and the list of
its edges with their ends, and the degrees, the scans and the contractions are computed on these
lists. -/

@[expose] public section

namespace Nagamochi1992

open Graph

/-! ### Graphs given by tables -/

/-- The nodes of `G` are the entries of `V`, and its edges are listed in `T`, each once, with their
two ends. -/
structure IsTable (G : Graph ℕ ℕ) (V : List ℕ) (T : List (ℕ × ℕ × ℕ)) : Prop where
  mem_vertexSet : ∀ x, x ∈ V(G) ↔ x ∈ V
  isLink : ∀ e x y, G.IsLink e x y ↔ (e, x, y) ∈ T ∨ (e, y, x) ∈ T
  nodup_nodes : V.Nodup
  nodup_edges : (T.map Prod.fst).Nodup

namespace IsTable

/-- The names of the edges of the table with exactly one end at `x`. -/
def edgesAt (T : List (ℕ × ℕ × ℕ)) (x : ℕ) : List ℕ :=
  (T.filter fun t => (t.2.1 == x) != (t.2.2 == x)).map Prod.fst

/-- The number of edges of the table between `y` and the nodes of `p`. -/
def label (T : List (ℕ × ℕ × ℕ)) (p : List ℕ) (y : ℕ) : ℕ :=
  (T.filter fun t => (p.contains t.2.1 && t.2.2 == y) || (p.contains t.2.2 && t.2.1 == y)).length

/-- The names of the edges of the table between `x` and `y`. -/
def between (T : List (ℕ × ℕ × ℕ)) (x y : ℕ) : List ℕ :=
  (T.filter fun t => (t.2.1 == x && t.2.2 == y) || (t.2.2 == x && t.2.1 == y)).map Prod.fst

/-- The table of `G / {x, y}`. -/
def contractEdges (T : List (ℕ × ℕ × ℕ)) (x y : ℕ) : List (ℕ × ℕ × ℕ) :=
  (T.filter fun t => !((t.2.1 == x && t.2.2 == y) || (t.2.2 == x && t.2.1 == y))).map
    fun t => (t.1, if t.2.1 = y then x else t.2.1, if t.2.2 = y then x else t.2.2)

variable {G : Graph ℕ ℕ} {V : List ℕ} {T : List (ℕ × ℕ × ℕ)}

theorem mem_edgeSet (h : IsTable G V T) (e : ℕ) : e ∈ E(G) ↔ e ∈ T.map Prod.fst := by
  rw [G.edge_mem_iff_exists_isLink]
  simp only [h.isLink, List.mem_map, Prod.exists]
  constructor
  · rintro ⟨x, y, h | h⟩ <;> exact ⟨_, _, _, h, rfl⟩
  · rintro ⟨e, x, y, h, rfl⟩
    exact ⟨x, y, .inl h⟩

theorem isMultigraph (h : IsTable G V T) (hT : ∀ t ∈ T, t.2.1 ≠ t.2.2) (hV : 2 ≤ V.length) :
    IsMultigraph G where
  finite_vertexSet := V.toFinset.finite_toSet.subset fun x hx => by
    simpa using (h.mem_vertexSet x).1 hx
  finite_edgeSet := (T.map Prod.fst).toFinset.finite_toSet.subset fun e he => by
    simpa using (h.mem_edgeSet e).1 he
  not_isLink_self e x he := by
    rcases (h.isLink e x x).1 he with he | he <;> exact hT _ he rfl
  two_le_ncard := by
    rwa [show V(G) = (V.toFinset : Set ℕ) by ext; simp [h.mem_vertexSet],
      Set.ncard_coe_finset, List.toFinset_card_of_nodup h.nodup_nodes]

theorem ncard_vertexSet (h : IsTable G V T) : V(G).ncard = V.length := by
  rw [show V(G) = (V.toFinset : Set ℕ) by ext; simp [h.mem_vertexSet],
    Set.ncard_coe_finset, List.toFinset_card_of_nodup h.nodup_nodes]

/-- The set of the names that a part of the table lists has as many elements as this part. -/
theorem ncard_filter (h : IsTable G V T) (p : ℕ × ℕ × ℕ → Bool) :
    {e | e ∈ (T.filter p).map Prod.fst}.ncard = (T.filter p).length := by
  have hn : ((T.filter p).map Prod.fst).Nodup := h.nodup_edges.sublist (List.filter_sublist.map _)
  rw [show {e | e ∈ (T.filter p).map Prod.fst} = (((T.filter p).map Prod.fst).toFinset : Set ℕ) by
    ext; simp, Set.ncard_coe_finset, List.toFinset_card_of_nodup hn, List.length_map]

theorem edgeCut_singleton (h : IsTable G V T) (x : ℕ) :
    G.edgeCut {x} = {e | e ∈ edgesAt T x} := by
  ext e
  simp only [mem_edgeCut_iff, Set.mem_singleton_iff, h.isLink, edgesAt, Set.mem_ofPred_eq,
    List.mem_map, List.mem_filter, Prod.exists]
  constructor
  · rintro ⟨u, v, he | he, rfl, hv⟩
    · exact ⟨_, _, _, ⟨he, by simpa using hv⟩, rfl⟩
    · exact ⟨_, _, _, ⟨he, by simpa using hv⟩, rfl⟩
  · rintro ⟨e, u, v, ⟨he, huv⟩, rfl⟩
    by_cases hu : u = x
    · exact ⟨u, v, .inl he, hu, fun hv => by simp [hu, hv] at huv⟩
    · exact ⟨v, u, .inr he, by simpa [hu] using huv, hu⟩

theorem ncard_edgeCut_singleton (h : IsTable G V T) (x : ℕ) :
    (G.edgeCut {x}).ncard = (edgesAt T x).length := by
  rw [h.edgeCut_singleton, edgesAt, h.ncard_filter, List.length_map]

/-- The minimum degree, read on the table. -/
theorem minDegree_eq (h : IsTable G V T) {d w : ℕ} (hw : w ∈ V) (hd : (edgesAt T w).length = d)
    (hV : ∀ x ∈ V, d ≤ (edgesAt T x).length) : minDegree G = d := by
  refine IsLeast.csInf_eq ⟨⟨w, (h.mem_vertexSet w).2 hw, ?_⟩, ?_⟩
  · simp [h.ncard_edgeCut_singleton, hd]
  rintro _ ⟨x, hx, rfl⟩
  simpa [h.ncard_edgeCut_singleton] using hV x ((h.mem_vertexSet x).1 hx)

theorem backWeight_eq (h : IsTable G V T) (hG : IsMultigraph G) (p : List ℕ) (y : ℕ) :
    backWeight G (fun _ => 1) p y = label T p y := by
  rw [backWeight_one hG, label, ← h.ncard_filter]
  congr 1
  ext e
  simp only [h.isLink, Set.mem_ofPred_eq, List.mem_map, List.mem_filter, Prod.exists]
  constructor
  · rintro ⟨x, hx, he | he⟩
    · exact ⟨_, _, _, ⟨he, by simp [hx]⟩, rfl⟩
    · exact ⟨_, _, _, ⟨he, by simp [hx]⟩, rfl⟩
  · rintro ⟨e, u, v, ⟨he, huv⟩, rfl⟩
    simp only [List.contains_eq_mem, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at huv
    rcases huv with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    exacts [⟨u, hu, .inl he⟩, ⟨v, hv, .inr he⟩]

theorem mem_between (h : IsTable G V T) (e x y : ℕ) : e ∈ between T x y ↔ G.IsLink e x y := by
  simp only [h.isLink, between, List.mem_map, List.mem_filter, Prod.exists]
  constructor
  · rintro ⟨e, u, v, ⟨he, huv⟩, rfl⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.inl he, .inr he]
  · rintro (he | he)
    exacts [⟨_, _, _, ⟨he, by simp⟩, rfl⟩, ⟨_, _, _, ⟨he, by simp⟩, rfl⟩]

/-- `l` and `q` are the order and the labels of a run of FOREST, checked on the table. -/
def IsLabelling (T : List (ℕ × ℕ × ℕ)) (l : List ℕ) (q : ℕ → ℕ) : Prop :=
  ∀ i < l.length, ∀ y ∈ l.drop (i + 1),
    label T (l.take i) y ≤ label T (l.take i) (l.getD i 0) ∧
      (between T (l.getD i 0) y).map q =
        List.range' (label T (l.take i) y + 1) (between T (l.getD i 0) y).length

instance (T : List (ℕ × ℕ × ℕ)) (l : List ℕ) (q : ℕ → ℕ) : Decidable (IsLabelling T l q) :=
  inferInstanceAs (Decidable (∀ i < l.length, ∀ y ∈ l.drop (i + 1), _ ∧ _))

theorem forest (h : IsTable G V T) (hG : IsMultigraph G) {l : List ℕ} {q : ℕ → ℕ}
    (hl : l.Perm V) (hq : IsLabelling T l q) : Forest G l fun i => {e ∈ E(G) | q e = i} := by
  refine (forest_iff_isScan hG l _).2 ⟨q, ⟨hl.nodup_iff.2 h.nodup_nodes,
    fun v => hl.mem_iff.trans (h.mem_vertexSet v).symm, ?_, ?_⟩, fun _ => rfl⟩
  all_goals
    rintro p x s rfl y hy
    have := hq p.length (by simp) y (by simpa using hy)
    simp only [List.take_left, List.getD_eq_getElem?_getD, le_refl, List.getElem?_append_right,
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at this
  · rw [h.backWeight_eq hG, h.backWeight_eq hG]
    exact this.1
  · refine ⟨between T x y, h.nodup_edges.sublist (List.filter_sublist.map _),
      fun e => h.mem_between e x y, fun es₁ e es₂ hes => ?_⟩
    have h2 := congrArg (fun l => l[es₁.length]?) this.2
    simp only [hes, List.map_append, List.map_cons, List.length_append, List.length_cons] at h2
    rw [List.getElem?_append_right (by simp), List.getElem?_range' (by omega)] at h2
    simp only [List.length_map, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h2
    rw [h.backWeight_eq hG, h2]
    simp
    omega

/-- Two entries of the table with the same name are the same. -/
theorem eq_of_mem (h : IsTable G V T) {e u v u' v' : ℕ} (he : (e, u, v) ∈ T)
    (he' : (e, u', v') ∈ T) : u = u' ∧ v = v' := by
  simpa using List.inj_on_of_nodup_map h.nodup_edges he he' rfl

/-- The table of a contracted graph. -/
theorem contract (h : IsTable G V T) {x y : ℕ} (hx : x ∈ V) (hxy : x ≠ y) :
    IsTable (contract G x y) (V.filter (· != y)) (contractEdges T x y) where
  mem_vertexSet z := by
    rw [vertexSet_contract ((h.mem_vertexSet x).2 hx) hxy]
    simp [h.mem_vertexSet]
  isLink e u v := by
    have hc : ∀ z, contractNode x y z = if z = y then x else z := fun z => by
      unfold contractNode; split <;> rfl
    rw [contract_isLink, ← h.mem_between]
    simp only [contractEdges, List.mem_map, List.mem_filter, Prod.exists, h.isLink, hc,
      Prod.mk.injEq]
    have key : ∀ e u v, (e, u, v) ∈ T → (e ∉ between T x y ↔
        (!((u == x && v == y) || (v == x && u == y))) = true) := fun e u v he => by
      rw [← not_iff_not, not_not]
      simp only [between, List.mem_map, List.mem_filter, Prod.exists]
      constructor
      · rintro ⟨e, u', v', ⟨he', huv⟩, rfl⟩
        obtain ⟨rfl, rfl⟩ := h.eq_of_mem he he'
        simp [huv]
      · exact fun hn => ⟨e, u, v, ⟨he, by
          simpa only [Bool.not_eq_true', Bool.not_eq_false] using hn⟩, rfl⟩
    constructor
    · rintro ⟨hne, u', v', he | he, rfl, rfl⟩
      · exact .inl ⟨e, u', v', ⟨he, (key _ _ _ he).1 hne⟩, rfl, rfl, rfl⟩
      · exact .inr ⟨e, v', u', ⟨he, (key _ _ _ he).1 hne⟩, rfl, rfl, rfl⟩
    · rintro (⟨e, u', v', ⟨he, hne⟩, rfl, rfl, rfl⟩ | ⟨e, u', v', ⟨he, hne⟩, rfl, rfl, rfl⟩)
      · exact ⟨(key _ _ _ he).2 hne, u', v', .inl he, rfl, rfl⟩
      · exact ⟨(key _ _ _ he).2 hne, v', u', .inr he, rfl, rfl⟩
  nodup_nodes := h.nodup_nodes.filter _
  nodup_edges := by
    rw [contractEdges, List.map_map]
    exact h.nodup_edges.sublist (List.filter_sublist.map _)

end IsTable

/-! ### The graph of the figures -/

/-- The edges `e_1, …, e_30` of Figure 2, each with its two ends. -/
def figureEdges : List (ℕ × ℕ × ℕ) :=
  [(1, 1, 4), (2, 1, 3), (3, 1, 2), (4, 1, 2), (5, 1, 2), (6, 1, 5), (7, 1, 6), (8, 2, 3),
    (9, 2, 3), (10, 2, 3), (11, 2, 5), (12, 3, 4), (13, 3, 4), (14, 3, 4), (15, 4, 7), (16, 4, 7),
    (17, 4, 6), (18, 5, 6), (19, 5, 6), (20, 5, 6), (21, 5, 6), (22, 5, 8), (23, 5, 8),
    (24, 6, 7), (25, 6, 7), (26, 6, 8), (27, 7, 8), (28, 7, 8), (29, 7, 8), (30, 7, 8)]

/-- The multigraph `G` of Figure 1, with the names of the nodes and of the edges of Figure 2. -/
def figureGraph : Graph ℕ ℕ where
  vertexSet := {x | 1 ≤ x ∧ x ≤ 8}
  IsLink e x y := (e, x, y) ∈ figureEdges ∨ (e, y, x) ∈ figureEdges
  isLink_symm _ _ := ⟨fun _ _ h => h.symm⟩
  eq_or_eq_of_isLink_of_isLink e x y v w h h' := by
    have key : ∀ s ∈ figureEdges, ∀ t ∈ figureEdges, s.1 = t.1 → s = t := by decide +kernel
    rcases h with h | h <;> rcases h' with h' | h' <;>
      · have := key _ h _ h' rfl
        simp_all
  left_mem_of_isLink e x y h := by
    have key : ∀ t ∈ figureEdges, (1 ≤ t.2.1 ∧ t.2.1 ≤ 8) ∧ 1 ≤ t.2.2 ∧ t.2.2 ≤ 8 := by
      decide +kernel
    rcases h with h | h
    exacts [(key _ h).1, (key _ h).2]

/-- The minimum cut that Section 4 obtains. -/
def figureCut : Set ℕ := {6, 7, 11, 15, 16, 17}

theorem isTable_figureGraph : IsTable figureGraph [1, 2, 3, 4, 5, 6, 7, 8] figureEdges where
  mem_vertexSet x := by
    change 1 ≤ x ∧ x ≤ 8 ↔ _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  isLink _ _ _ := .rfl
  nodup_nodes := by decide
  nodup_edges := by decide +kernel

/-- The graph of Figure 1 is a multigraph in the sense of the paper. -/
theorem isMultigraph_figureGraph : IsMultigraph figureGraph :=
  isTable_figureGraph.isMultigraph (by decide +kernel) (by decide)

/-- The labels of the edges `e_1, …, e_30` in Figure 2. -/
def figureLabels : List ℕ :=
  [1, 1, 1, 2, 3, 1, 1, 2, 3, 4, 2, 2, 3, 4, 1, 2, 2, 3, 4, 5, 6, 1, 2, 3, 4, 3, 4, 5, 6, 7]

/-- **Figure 2** (`fig:2`). FOREST, applied to the graph of Figure 1, can scan the nodes in the
order `x_1, …, x_8` and return the sets `E_i` of the figure. -/
theorem figure2 : Forest figureGraph [1, 2, 3, 4, 5, 6, 7, 8]
    fun i => {e ∈ E(figureGraph) | figureLabels.getD (e - 1) 0 = i} :=
  isTable_figureGraph.forest isMultigraph_figureGraph .rfl (by decide +kernel)

/-! ### The run of TESTEC -/

/-- The node of `G^j` that is contracted with `x_7`, for `j = 1, …, 6`. -/
def figureNext (j : ℕ) : ℕ := [0, 8, 6, 5, 4, 3, 2].getD j 0

/-- The edge of `G^j` that is contracted, drawn as a thick line, for `j = 1, …, 6`. -/
def figureContracted (j : ℕ) : ℕ := [0, 30, 26, 22, 17, 14, 11].getD j 0

/-- The graphs `G^1, …, G^7` of Figures 2 and 3, where `G^{j+1}` is obtained by contracting the
thick edge of `G^j`. The contracted node, drawn as a square, keeps the name `7`. -/
noncomputable def figureSequence : ℕ → Graph ℕ ℕ
  | 0 | 1 => figureGraph
  | j + 2 => contract (figureSequence (j + 1)) 7 (figureNext (j + 1))

/-- The orders in which FOREST scans the nodes of `G^1, …, G^6`. -/
def figureOrder (j : ℕ) : List ℕ :=
  [[], [1, 2, 3, 4, 5, 6, 7, 8], [1, 2, 3, 4, 5, 6, 7], [1, 2, 3, 4, 7, 5], [1, 2, 3, 4, 7],
    [1, 2, 3, 7], [1, 7, 2]].getD j []

/-- The labels of the edges `e_1, …, e_30` of `G^1, …, G^6`, with `0` for the edges that have been
deleted. -/
def figureLabel (j e : ℕ) : ℕ :=
  ([[], figureLabels,
    [1, 1, 1, 2, 3, 1, 1, 2, 3, 4, 2, 2, 3, 4, 1, 2, 2, 3, 4, 5, 6, 3, 4, 5, 6, 7],
    [1, 1, 1, 2, 3, 1, 1, 2, 3, 4, 2, 2, 3, 4, 2, 3, 4, 3, 4, 5, 6, 7, 8],
    [1, 1, 1, 2, 3, 1, 2, 2, 3, 4, 3, 2, 3, 4, 4, 5, 6],
    [1, 1, 1, 2, 3, 2, 3, 2, 3, 4, 4, 5, 6, 7],
    [1, 2, 1, 2, 3, 3, 4, 4, 5, 6, 7]].getD j []).getD (e - 1) 0

/-- The minimum degrees of `G^1, …, G^7`. -/
def figureDegree (j : ℕ) : ℕ := [0, 7, 7, 7, 6, 7, 7, 7].getD j 0

/-- A node with the minimum degree in `G^1, …, G^7`. -/
private def lowNode (j : ℕ) : ℕ := if j = 4 then 7 else 1

/-- The tables of the graphs of the sequence. -/
private def figureTables : ℕ → List ℕ × List (ℕ × ℕ × ℕ)
  | 0 | 1 => ([1, 2, 3, 4, 5, 6, 7, 8], figureEdges)
  | j + 2 => ((figureTables (j + 1)).1.filter (· != figureNext (j + 1)),
      IsTable.contractEdges (figureTables (j + 1)).2 7 (figureNext (j + 1)))

private theorem isTable_figureSequence {j : ℕ} (hj : j ≤ 7) :
    IsTable (figureSequence j) (figureTables j).1 (figureTables j).2 := by
  induction j using Nat.twoStepInduction with
  | zero => exact isTable_figureGraph
  | one => exact isTable_figureGraph
  | more j _ ih =>
    have key : ∀ j < 6, 7 ∈ (figureTables (j + 1)).1 ∧ 7 ≠ figureNext (j + 1) := by decide +kernel
    exact (ih (by omega)).contract (key j (by omega)).1 (key j (by omega)).2

private theorem isMultigraph_figureSequence {j : ℕ} (hj : j ≤ 7) :
    IsMultigraph (figureSequence j) := by
  have key : ∀ j ≤ 7, (∀ t ∈ (figureTables j).2, t.2.1 ≠ t.2.2) ∧
      2 ≤ (figureTables j).1.length := by decide +kernel
  exact (isTable_figureSequence hj).isMultigraph (key j hj).1 (key j hj).2

private theorem ncard_figureSequence {j : ℕ} (hj : j ≤ 7) (h1 : 1 ≤ j) :
    V(figureSequence j).ncard = 9 - j := by
  have key : ∀ j ≤ 7, 1 ≤ j → (figureTables j).1.length = 9 - j := by decide +kernel
  rw [(isTable_figureSequence hj).ncard_vertexSet, key j hj h1]

private theorem degree_figureSequence {j : ℕ} (hj : j ≤ 7) (h1 : 1 ≤ j) :
    lowNode j ∈ V(figureSequence j) ∧ ((figureSequence j).edgeCut {lowNode j}).ncard =
      figureDegree j ∧ minDegree (figureSequence j) = figureDegree j := by
  have key : ∀ j ≤ 7, 1 ≤ j → lowNode j ∈ (figureTables j).1 ∧
      (IsTable.edgesAt (figureTables j).2 (lowNode j)).length = figureDegree j ∧
        ∀ x ∈ (figureTables j).1,
          figureDegree j ≤ (IsTable.edgesAt (figureTables j).2 x).length := by decide +kernel
  have h := isTable_figureSequence hj
  obtain ⟨hw, hd, hle⟩ := key j hj h1
  exact ⟨(h.mem_vertexSet _).2 hw, (h.ncard_edgeCut_singleton _).trans hd, h.minDegree_eq hw hd hle⟩

/-- **Figure 3** (`fig:3.forest`). FOREST, applied to the graph `G^j` of the sequence, can return
the sets `E_i` of Figures 2 and 3(a) to 3(e). -/
theorem figure3_forest {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ 6) :
    Forest (figureSequence j) (figureOrder j)
      fun i => {e ∈ E(figureSequence j) | figureLabel j e = i} := by
  have key : ∀ j ≤ 6, 1 ≤ j → (figureOrder j).Perm (figureTables j).1 ∧
      IsTable.IsLabelling (figureTables j).2 (figureOrder j) (figureLabel j) := by decide +kernel
  exact (isTable_figureSequence (by omega)).forest (isMultigraph_figureSequence (by omega))
    (key j hj h1).1 (key j hj h1).2

/-- **Figure 3** (`fig:3.degree`). The minimum degrees of `G^1, …, G^7` are `7, 7, 7, 6, 7, 7, 7`.
-/
theorem figure3_degree {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ 7) :
    minDegree (figureSequence j) = figureDegree j := (degree_figureSequence hj h1).2.2

/-- The edge contracted in `G^j` belongs to the set `E_{δ(G^j)}`. -/
private theorem contracted_figureSequence {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ 6) :
    (figureSequence j).IsLink (figureContracted j) 7 (figureNext j) ∧
      figureLabel j (figureContracted j) = figureDegree j := by
  have key : ∀ j ≤ 6, 1 ≤ j →
      figureContracted j ∈ IsTable.between (figureTables j).2 7 (figureNext j) ∧
        figureLabel j (figureContracted j) = figureDegree j := by decide +kernel
  exact ⟨((isTable_figureSequence (by omega)).mem_between _ _ _).1 (key j hj h1).1,
    (key j hj h1).2⟩

/-- **Figure 3** (`fig:3`). The graphs of Figures 2 and 3 are a sequence `G^1, …, G^7` as defined
before Lemma 4.2. -/
theorem figure3 : IsContractionSequence figureGraph figureSequence where
  start := rfl
  contract j h1 hj := by
    have hV : V(figureGraph).ncard = 8 := ncard_figureSequence (j := 1) (by omega) le_rfl
    rw [hV] at hj
    obtain ⟨hlink, hlabel⟩ := contracted_figureSequence h1 (by omega)
    refine ⟨_, _, _, _, _, figure3_forest h1 (by omega), hlink, ?_, ?_⟩
    · exact ⟨hlink.edge_mem, by rw [hlabel, figure3_degree h1 (by omega)]⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
      rfl

/-- **Figure 3(c)** (`fig:3.cut`). The cut `F` is formed by the edges incident to the contracted
node of `G^4`. -/
theorem figure3_cut : (figureSequence 4).edgeCut {7} = figureCut := by
  have key : IsTable.edgesAt (figureTables 4).2 7 = [6, 7, 11, 15, 16, 17] := by decide +kernel
  rw [(isTable_figureSequence (by omega)).edgeCut_singleton, key]
  ext e
  simp [figureCut]

/-- **Section 4** (`sec4:example`). TESTEC, applied to the graph of Figure 1, can obtain
`λ(G) = 6` and `F = {e_6, e_7, e_11, e_15, e_16, e_17}`. -/
theorem testec_figureGraph : Testec figureGraph 6 6 figureCut := by
  have step : ∀ (j : ℕ) {i : ℕ} {k k₁ : ℕ∞} {F F₁ : Set ℕ}, 1 ≤ j → j ≤ 6 →
      TestecLoop i (figureSequence (j + 1)) (min k (figureDegree j))
        (if (figureDegree j : ℕ∞) < k then (figureSequence j).edgeCut {lowNode j} else F) k₁ F₁ →
      TestecLoop (i + 1) (figureSequence j) k F k₁ F₁ := fun j i k k₁ F F₁ h1 hj h => by
    obtain ⟨hw, hd, hδ⟩ := degree_figureSequence (j := j) (by omega) h1
    obtain ⟨hlink, hlabel⟩ := contracted_figureSequence h1 hj
    refine .iteration (by rw [ncard_figureSequence (by omega) h1]; omega)
      (figure3_forest h1 hj) hw (hd.trans hδ.symm) hlink ⟨hlink.edge_mem, hlabel.trans hδ.symm⟩ ?_
    rw [hδ]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
    exact h
  have hcut := figure3_cut
  have last := TestecLoop.conclusion (G' := figureSequence 7) (k := 6) (F := figureCut)
    (ncard_figureSequence le_rfl (by omega))
  rw [figure3_degree (by omega) le_rfl] at last
  refine step 1 le_rfl (by omega) (step 2 (by omega) (by omega) (step 3 (by omega) (by omega)
    (step 4 (by omega) (by omega) (step 5 (by omega) (by omega) (step 6 (by omega) le_rfl ?_)))))
  have h67 : (6 : ℕ∞) < 7 := by exact_mod_cast (by omega : 6 < 7)
  simpa [figureDegree, lowNode, hcut, h67, h67.le, h67.not_gt] using last

/-- **Section 4** (`sec4:example.result`). The edge-connectivity of the graph of Figure 1 is `6`,
and `F = {e_6, e_7, e_11, e_15, e_16, e_17}` is a minimum cut. -/
theorem isMinimumCut_figureCut :
    edgeConnectivity figureGraph = 6 ∧ IsMinimumCut figureGraph figureCut := by
  obtain ⟨h, hF⟩ := testec_figureGraph.correct isMultigraph_figureGraph
  exact ⟨by exact_mod_cast h.symm, hF⟩

/-- **Figure 1** (`fig:1`). The multigraph `G` of Figure 1 has `δ(G) = 7` and `λ(G) = 6`. -/
theorem figure1 : minDegree figureGraph = 7 ∧ edgeConnectivity figureGraph = 6 :=
  ⟨figure3_degree (j := 1) le_rfl (by omega), isMinimumCut_figureCut.1⟩

end Nagamochi1992
