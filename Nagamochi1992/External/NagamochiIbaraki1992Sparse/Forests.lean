module

public import Nagamochi1992.Cuts
public import Mathlib.Data.ZMod.Basic

/-! # Partitions into maximal spanning forests

H. Nagamochi and T. Ibaraki, *A linear-time algorithm for finding a sparse `k`-connected spanning
subgraph of a `k`-connected graph*, Algorithmica 7 (1992) 583–596,
<https://doi.org/10.1007/BF01758778>: the partitions of Section 2, and Lemma 2.1. -/

@[expose] public section

namespace Nagamochi1992

open Graph

variable {α β : Type*} {G : Graph α β}

/-- `G` has a cycle: distinct nodes `x_0, …, x_{k-1}` and distinct edges `e_0, …, e_{k-1}`, where
`e_i` joins `x_i` and `x_{i+1}`, the indices being taken modulo `k`. -/
def HasCycle (G : Graph α β) : Prop :=
  ∃ (k : ℕ) (x : ZMod k → α) (e : ZMod k → β), 1 ≤ k ∧ Function.Injective x ∧
    Function.Injective e ∧ ∀ i, G.IsLink (e i) (x i) (x (i + 1))

/-- `H` is a maximal spanning forest of `G`: a spanning subgraph without cycle that connects each
connected component of `G`. -/
structure IsMaximalSpanningForest (H G : Graph α β) : Prop where
  le : H ≤ G
  spanning : V(H) = V(G)
  not_hasCycle : ¬ HasCycle H
  joined : ∀ x ∈ V(G), ∀ y ∈ V(G), Joined G x y → Joined H x y

/-- `E_1, …, E_{|E|}` is a partition of the edge set such that `(V, E_i)` is a maximal spanning
forest in `G - E_1 ∪ ⋯ ∪ E_{i-1}` for `i = 1, …, |E|`. Some of the sets may be empty. The sets of
index `0` and of index above `|E|`, which the paper does not name, are empty. -/
structure IsForestPartition (G : Graph α β) (E : ℕ → Set β) : Prop where
  iUnion_eq : ⋃ i ∈ Set.Icc 1 E(G).ncard, E i = E(G)
  disjoint : Pairwise fun i j => Disjoint (E i) (E j)
  eq_empty : ∀ i, i ∉ Set.Icc 1 E(G).ncard → E i = ∅
  isMaximalSpanningForest : ∀ i ∈ Set.Icc 1 E(G).ncard,
    IsMaximalSpanningForest (G.restrict (E i)) (G.deleteEdges (⋃ j ∈ Set.Ico 1 i, E j))

/-- `G_i = (V, E_1 ∪ E_2 ∪ ⋯ ∪ E_i)`. -/
def prefixGraph (G : Graph α β) (E : ℕ → Set β) (i : ℕ) : Graph α β :=
  G.restrict (⋃ j ∈ Set.Icc 1 i, E j)

/-! ### The first sets of a sequence of sets of edges -/

section PrefixGraph

variable {E : ℕ → Set β} {F : Set β} {i j : ℕ} {e : β} {x y u v : α}

theorem prefixGraph_isLink :
    (prefixGraph G E i).IsLink e x y ↔ (∃ j, 1 ≤ j ∧ j ≤ i ∧ e ∈ E j) ∧ G.IsLink e x y := by
  simp only [prefixGraph, restrict_isLink, Set.mem_iUnion, Set.mem_Icc, exists_prop, and_assoc]

theorem prefixGraph_le : prefixGraph G E i ≤ G := restrict_le

@[simp]
theorem vertexSet_prefixGraph : V(prefixGraph G E i) = V(G) := rfl

theorem edgeSet_prefixGraph :
    E(prefixGraph G E i) = {e | (∃ j, 1 ≤ j ∧ j ≤ i ∧ e ∈ E j) ∧ e ∈ E(G)} := by
  ext e
  simp only [prefixGraph, edgeSet_restrict, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_Icc,
    exists_prop, and_assoc, Set.mem_ofPred_eq, and_comm (a := e ∈ E(G))]

theorem IsMultigraph.prefixGraph (hG : IsMultigraph G) (E : ℕ → Set β) (i : ℕ) :
    IsMultigraph (prefixGraph G E i) where
  finite_vertexSet := hG.finite_vertexSet
  finite_edgeSet := hG.finite_edgeSet.subset prefixGraph_le.edgeSet_mono
  not_isLink_self e x h := hG.not_isLink_self e x (prefixGraph_le.isLink_mono h)
  two_le_ncard := hG.two_le_ncard

/-- What the set `E_j` connects stays connected in `G_i` without the edges of `F`, if `j ≤ i` and
`E_j` has no edge in `F`. -/
theorem Joined.prefixGraph_deleteEdges (h : Joined (G.restrict (E j)) u v) (hj : 1 ≤ j)
    (hji : j ≤ i) (hF : Disjoint (E j) F) :
    Joined ((prefixGraph G E i).deleteEdges F) u v := by
  refine h.of_forall_isLink fun e x y he => .of_isLink (e := e) ?_
  rw [restrict_isLink] at he
  rw [deleteEdges_isLink, prefixGraph_isLink]
  exact ⟨⟨⟨j, hj, hji, he.1⟩, he.2⟩, Set.disjoint_left.1 hF he.1⟩

/-- Among `i` disjoint sets, one has no element in a set `F` of fewer than `i` elements. -/
theorem exists_disjoint_of_ncard_lt (hE : Pairwise fun i j => Disjoint (E i) (E j))
    (hF : F.Finite) (h : F.ncard < i) : ∃ j, 1 ≤ j ∧ j ≤ i ∧ Disjoint (E j) F := by
  by_contra! hne
  have hne : ∀ j, ∃ e, j ∈ Set.Icc 1 i → e ∈ E j ∧ e ∈ F := by
    intro j
    by_cases hj : j ∈ Set.Icc 1 i
    · obtain ⟨e, he⟩ := Set.not_disjoint_iff.1 (hne j hj.1 hj.2)
      exact ⟨e, fun _ => he⟩
    · have hi : 1 ≤ i := by omega
      obtain ⟨e, -⟩ := Set.not_disjoint_iff.1 (hne 1 le_rfl hi)
      exact ⟨e, fun h => absurd h hj⟩
  choose f hf using hne
  have hle : (Set.Icc 1 i).ncard ≤ F.ncard := by
    refine Set.ncard_le_ncard_of_injOn f (fun j hj => (hf j hj).2) (fun j hj j' hj' h => ?_) hF
    by_contra hjj'
    exact Set.disjoint_left.1 (hE hjj') (hf j hj).1 (h ▸ (hf j' hj').1)
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_Icc, Nat.card_Icc] at hle
  omega

end PrefixGraph

/-! ### Bounds on the local edge-connectivity -/

section LocalConnectivity

variable {H : Graph α β} {F : Set β} {x y : α} {m : ℕ}

/-- Fewer than `λ(x, y; G)` edges do not separate `x` from `y`. -/
theorem joined_deleteEdges_of_ncard_lt (hF : F ⊆ E(G))
    (h : F.ncard < localConnectivity G x y) : Joined (G.deleteEdges F) x y := by
  by_contra hxy
  exact (Nat.sInf_le ⟨F, hF, hxy, rfl⟩ : localConnectivity G x y ≤ F.ncard).not_gt h

/-- `λ(x, y; G) ≥ m` if no set of fewer than `m` edges separates `x` from `y`. -/
theorem le_localConnectivity_of_forall_joined (hxy : x ≠ y)
    (h : ∀ F ⊆ E(G), F.ncard < m → Joined (G.deleteEdges F) x y) :
    m ≤ localConnectivity G x y := by
  refine le_csInf ⟨_, _, edgeCut_subset_edgeSet, not_joined_deleteEdges_edgeCut (X := {x}) rfl
    (fun h => hxy h.symm), rfl⟩ ?_
  rintro _ ⟨F, hF, hFxy, rfl⟩
  by_contra! hlt
  exact hFxy (h F hF hlt)

/-- `λ(x, y; H) ≤ λ(x, y; G)` for a subgraph `H` of `G`. -/
theorem localConnectivity_mono (hG : IsMultigraph G) (hHG : H ≤ G) (hxy : x ≠ y) :
    localConnectivity H x y ≤ localConnectivity G x y := by
  refine le_localConnectivity_of_forall_joined hxy fun F hF hcard => ?_
  have hle : (F ∩ E(H)).ncard ≤ F.ncard :=
    Set.ncard_le_ncard Set.inter_subset_left (hG.finite_edgeSet.subset hF)
  have h := joined_deleteEdges_of_ncard_lt Set.inter_subset_right (hle.trans_lt hcard)
  refine h.of_forall_isLink fun e u v he => .of_isLink (e := e) ?_
  rw [deleteEdges_isLink] at he ⊢
  exact ⟨hHG.isLink_mono he.1, fun heF => he.2 ⟨heF, he.1.edge_mem⟩⟩

end LocalConnectivity

namespace External.NagamochiIbaraki1992Sparse

/-- **[8, Lemma 2.1]**. For a partition of the edges into maximal spanning forests,
`λ(x, y; G_i) ≥ min {λ(x, y; G), i}`.

As in the source, a separating set `W` of `G_i` that is too small misses one of the forests, whose
maximality an edge of `G` across the separation contradicts. The source argues by induction on `i`,
so that the forest is the last one. Here, since `|W| < i`, some `E_j` with `j ≤ i` has no edge in
`W`. Each edge of `G - W` is in `G_i - W`, or in a later set than `E_j`, and then `E_j` connects its
ends. Hence `G_i - W` connects `x` and `y`, as `G - W` does. -/
theorem lemma2_1 (hG : IsMultigraph G) {E : ℕ → Set β} (hE : IsForestPartition G E) (i : ℕ)
    {x y : α} (_hx : x ∈ V(G)) (_hy : y ∈ V(G)) (hxy : x ≠ y) :
    min (localConnectivity G x y) i ≤ localConnectivity (prefixGraph G E i) x y := by
  refine le_localConnectivity_of_forall_joined hxy fun W hW hcard => ?_
  have hWG : W ⊆ E(G) := hW.trans prefixGraph_le.edgeSet_mono
  obtain ⟨j, hj, hji, hjW⟩ := exists_disjoint_of_ncard_lt hE.disjoint
    (hG.finite_edgeSet.subset hWG) (hcard.trans_le (min_le_right _ _))
  have hG' := joined_deleteEdges_of_ncard_lt hWG (hcard.trans_le (min_le_left _ _))
  refine hG'.of_forall_isLink fun e u v he => ?_
  rw [deleteEdges_isLink] at he
  by_cases hei : ∃ l, 1 ≤ l ∧ l ≤ i ∧ e ∈ E l
  · refine .of_isLink (e := e) ?_
    rw [deleteEdges_isLink, prefixGraph_isLink]
    exact ⟨⟨hei, he.1⟩, he.2⟩
  · have heE := he.1.edge_mem
    rw [← hE.iUnion_eq] at heE
    simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop] at heE
    obtain ⟨l, ⟨hl, hlE⟩, hel⟩ := heE
    have hil : i < l := by
      by_contra! hli
      exact hei ⟨l, hl, hli, hel⟩
    refine Joined.prefixGraph_deleteEdges ?_ hj hji hjW
    refine (hE.isMaximalSpanningForest j ⟨hj, by omega⟩).joined u he.1.left_mem v he.1.right_mem
      (.of_isLink (e := e) ?_)
    rw [deleteEdges_isLink]
    refine ⟨he.1, fun hlt => ?_⟩
    simp only [Set.mem_iUnion, Set.mem_Ico, exists_prop] at hlt
    obtain ⟨m, ⟨hm, hmj⟩, hem⟩ := hlt
    exact hei ⟨m, hm, by omega, hem⟩

end External.NagamochiIbaraki1992Sparse

end Nagamochi1992
