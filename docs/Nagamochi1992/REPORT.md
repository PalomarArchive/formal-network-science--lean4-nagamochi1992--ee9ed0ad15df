# Audit of the paper and the formalization

Paper: Hiroshi Nagamochi and Toshihide Ibaraki, *Computing Edge-Connectivity in Multigraphs and Capacitated Graphs*,
SIAM Journal on Discrete Mathematics 5 (1992), 54–66, <https://doi.org/10.1137/0405004>, received 10 January 1990. The
audit was made against a scan of the journal: the paper has no TeX source. Page numbers are the journal's. Every claim
has a label of this formalization, after the paper's number (`lem:4.1.2` is part (2) of Lemma 4.1) or, for a claim
without one, after its section (`sec4:testec`). The label is in the docstring of the Lean statement and in
[`paper_routes.tsv`](paper_routes.tsv). [8] and [3] are the paper's references, listed in Section 2.

Status of the formalization:

- Every mathematical claim that the paper makes itself is stated and proved: the graph theory, the correctness of TESTEC
  and MINCUT, the running times, and the figures. Section 9 lists the citations for context that are left out. The
  numbered statements that fail in a degenerate case are proved in the closest correct form: Lemma 3.3 (2) for
  `δ(G) ≥ 1` (E1), Lemma 5.1 (1) for a graph with an edge (E9), and the bounds that are `0` for a graph without edges
  with `+ 1` (E4).
- The running times are theorems about programs of a random-access machine, which the formalization defines: a bound
  `O(f)` says that one program and one constant work for every input (Section 6).
- Every result that the paper's proofs cite is proved, in [`Nagamochi1992/External/`](../../Nagamochi1992/External), and
  the running times of [8] in [`Nagamochi1992/RunningTimes.lean`](../../Nagamochi1992/RunningTimes.lean) (Section 2).
- There is no `sorry` outside the Challenge and no `axiom`. [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that
  every declaration of the library, and of the modules it uses from the libraries it requires beyond Mathlib, depends
  only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
  [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and
  [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- Comparator accepts the Solution against the Challenge, with Lean's kernel and with NanoDa.
- The proofs follow the paper's arguments. Section 7 lists the steps where a gap or an error of the paper made another
  argument necessary, and the main claims for which the paper gives no argument.

## 1. Summary

| Kind | Findings |
| --- | --- |
| False as printed in a degenerate case | Lemma 5.1 (1) for a graph without edges (E9); Lemma 3.3 (2) has no meaning for a minimum degree `0` (E1); the bounds of Theorem 4.1 and of Corollaries 4.1 (2) and 5.1 are `0` for a graph without edges (E4) |
| Gap in a proof, the result stands | Corollary 4.1 (1) when `λ(G) = k` (E5); Corollaries 4.1 (2) and 5.1 when `λ(G) = 0` (E7); (5.6) for parallel edges (E10); disconnected graphs in Sections 4 and 5 (E3, E6, E9) |
| Claim without proof | the test of `k`-edge-connectivity of Section 1 (E13) |
| Imprecise step or reference | E2, E8, E11, E12 |
| Misprints and small slips | E14 |
| Missing hypotheses | Section 4 |
| Redundant hypotheses | Section 5 |
| Use of cited results | correct, with one reference to complete (Section 2) |

The results of the paper stand. The gap with the most consequences is E5: the proof of Corollary 4.1 (1) gives a minimum
cut for `λ(G) < k`, and the statement promises one for `λ(G) ≤ k`. The same argument with `G_{k+1}` in place of `G_k`
proves it. The other findings concern disconnected graphs, graphs without edges and parallel edges.

## 2. Results from prior work and how the paper uses them

### The results and their proofs

[8] is H. Nagamochi and T. Ibaraki, "A linear-time algorithm for finding a sparse k-connected spanning subgraph of a
k-connected graph", Algorithmica 7 (1992), 583–596, <https://doi.org/10.1007/BF01758778>. The numbers are those of the
published article.

| Result | Where the paper uses it | Source | Theorem | Argument |
| --- | --- | --- | --- | --- |
| `λ(x, y; G_i) ≥ min {λ(x, y; G), i}` for a partition into maximal spanning forests | Lemma 3.1, p. 56 | [8, Lemma 2.1], and Nishizeki and Poljak [10] | [`External.NagamochiIbaraki1992Sparse.lemma2_1`](../../Nagamochi1992/External/NagamochiIbaraki1992Sparse/Forests.lean#L134) | the source's, with the forest that the removed edges miss found directly instead of by induction |
| FOREST returns such a partition, with `\|E_i\| ≤ \|V\| - 1` | Lemma 3.2, p. 56 | [8, Theorem 2.1] | [`External.NagamochiIbaraki1992Sparse.isForestPartition_labelSet`](../../Nagamochi1992/External/NagamochiIbaraki1992Sparse/Labels.lean#L225), [`External.NagamochiIbaraki1992Sparse.ncard_labelSet_le`](../../Nagamochi1992/External/NagamochiIbaraki1992Sparse/Labels.lean#L239) | the source's for the partition; the sizes by counting along the scan |
| FOREST runs in time `O(\|V\| + \|E\|)` | Lemma 3.2, p. 56 | [8, Theorem 2.1] | [`lemma3_2_time`](../../Nagamochi1992/RunningTimes.lean#L24), in the paper's library | buckets by labels, as in the source |
| A `k`-edge-connected multigraph has a `k`-edge-connected spanning subgraph with at most `k\|V\|` edges, found in time `O(\|E\|)` | Section 1, p. 54 | [8, Section 2] | [`isEdgeConnected_prefixGraph`](../../Nagamochi1992/Section3/Forest.lean#L186), [`sparse_time`](../../Nagamochi1992/RunningTimes.lean#L34), in the paper's library | the first `k` forests, as in the source |
| `\|E_i ∩ E(t)\| = 1` for the last node `t` and `i ≤ \|E(t)\|` | Lemma 3.3 (2), p. 57 | [8, Lemma 2.6], in its proof | [`External.NagamochiIbaraki1992Sparse.lemma2_6`](../../Nagamochi1992/External/NagamochiIbaraki1992Sparse/Labels.lean#L318) | the source's |
| `λ(u, v; G_i) ≥ i` for an edge `(u, v)` of `E_i` | Lemma 3.3 (3), p. 57 | [8, Lemma 2.4] | [`External.NagamochiIbaraki1992Sparse.le_localConnectivity_label`](../../Nagamochi1992/External/NagamochiIbaraki1992Sparse/Labels.lean#L291) | an induction on the scanned nodes; the source compares the roots of two trees |
| The maximum value of a flow is the minimum capacity of a cut | pp. 60, 62 | "the max-flow min-cut theorem", without a reference: L. R. Ford and D. R. Fulkerson, Canad. J. Math. 8 (1956), 399–404, <https://doi.org/10.4153/CJM-1956-045-5> | [`External.MaxFlowMinCut.exists_isFlow_outflow_eq_capacity`](../../Nagamochi1992/External/MaxFlowMinCut/Undirected.lean#L197), [`External.MaxFlowMinCut.outflow_le_capacity`](../../Nagamochi1992/External/MaxFlowMinCut/Undirected.lean#L172) | from the theorem of CSLib Frontier for real capacities |
| A priority queue on which `\|V\|` operations INSERT, FINDMAX and DELETEMAX and `\|E\|` operations INCREASE take time `O(\|E\| + \|V\| log \|V\|)` | the time of CAPFOREST, p. 61 | [3, Theorem 1]: M. L. Fredman and R. E. Tarjan, FOCS 1984, and J. ACM 34 (1987), 596–615, <https://doi.org/10.1145/28869.28874> | [`External.FredmanTarjan1984.heapInsert_spec`](../../Nagamochi1992/External/FredmanTarjan1984/PriorityQueue.lean#L112), [`External.FredmanTarjan1984.heapIncrease_spec`](../../Nagamochi1992/External/FredmanTarjan1984/PriorityQueue.lean#L127), [`External.FredmanTarjan1984.heapDeleteMax_spec`](../../Nagamochi1992/External/FredmanTarjan1984/PriorityQueue.lean#L155) | hollow heaps, a later structure: T. D. Hansen, H. Kaplan, R. E. Tarjan and U. Zwick, ACM Trans. Algorithms 13 (2017), 42, <https://doi.org/10.1145/3093240>, with a variant of their analysis |

The paper uses the statements of these results, but for [8, Lemma 2.6], where it uses a fact from the proof (E2). [8]
was read. The articles of Ford and Fulkerson and of Fredman and Tarjan were not: the paper's use of them is standard.

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| A set `F` of edges separates two nodes exactly when it contains `E(X)` for a set `X` with one of the two | pp. 57, 60, 62 | [`not_joined_deleteEdges_iff`](../../Nagamochi1992/Cuts.lean#L66) |
| `λ(G)` is the least of the numbers `\|E(X)\|` for `X ≠ ∅, V`, so that `λ(G) < k` gives an `X` with `\|E(X)\| = λ(G)` | p. 57 | [`isLeast_edgeConnectivity`](../../Nagamochi1992/Section2.lean#L58), from (2.1) |
| The degrees add up to `2\|E\|` | (2.3), p. 55 | [`sum_ncard_edgeCut_singleton`](../../Nagamochi1992/Section2.lean#L146) |
| A connected graph has at least `\|V\| - 1` edges, so that `O(\|V\| + \|E\|)` is `O(\|E\|)` | p. 59 | [`Programs.not_connected_of_card_lt`](../../Nagamochi1992/Programs/Preparations.lean#L137) |
| The value of a flow is at most the capacity of any set of edges that separates its ends | p. 63 | [`maxFlow_le_capacity`](../../Nagamochi1992/Section5/Capforest.lean#L304) |
| Rational capacities have a common denominator, and there are rational numbers in every interval | pp. 62, 65 | [`exists_common_denominator`](../../Nagamochi1992/Section5/Capforest.lean#L254), [`exists_equationA3`](../../Nagamochi1992/Appendix.lean#L73) |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| [8, Lemma 2.1] | pp. 56, 60 | correct |
| [8, Theorem 2.1] | pp. 56, 59 | correct; the time is `O(\|V\| + \|E\|)`, and the proof of Theorem 4.1 uses `O(\|E\|)` (E4) |
| [8, Lemma 2.4 (a)] | p. 57 | incomplete: both parts of the lemma are needed (E2) |
| [8, Lemma 2.6] | p. 57 | correct: the fact used is in the proof of that lemma (E2) |
| the max-flow min-cut theorem | pp. 60, 62 | correct |
| [3, Theorem 1] | p. 61 | correct |

The other references give context: earlier algorithms and their times ([2], [4], [5], [6], [7], [11]), terminology
([1]), the independent discovery of Lemma 3.1 ([10]), and an algorithm that counts the minimum cuts ([9]).

## 3. Errors and gaps in the paper

### E1. Lemma 3.3 (2) when the minimum degree is zero (p. 56)

"(2) `E_{δ(G)} ≠ ∅`." The sets are `E_1, E_2, …`. When `G` has an isolated node, `δ(G) = 0`, and `E_0` is not defined.
[`lemma3_3_2`](../../Nagamochi1992/Section3/Forest.lean#L141) supposes `δ(G) ≥ 1`. A connected graph satisfies this.

### E2. The references in the proof of Lemma 3.3 (p. 57)

For part (3) the paper says "See [8, Lemma 2.4 (a)]". Part (a) of that lemma gives, for an edge `(u, v)` that enters
`E_i`, a path from `u` to `v` in `E_{i-1}`. The bound `λ(u, v; G_i) ≥ i` needs a path in each of the disjoint sets
`E_1, …, E_{i-1}`, besides the edge itself, and these come from part (b), by which a path in `E_j` gives one in each
earlier set. For part (2), the fact that "it is known [8, Lemma 2.6]" is in the proof of that lemma, not in its
statement. Imprecise references; both facts hold.

### E3. Disconnected graphs in the sequences of contractions (pp. 57–58, 63)

"By Lemma 3.3 (2), there is an edge `e¹ = (u¹, v¹) ∈ E¹_{δ(G¹)}`", and the same for the following graphs. When `G` is
disconnected and has at least three nodes, every contraction of an edge keeps the number of components, so that a graph
with three nodes, if the construction reaches it, has an isolated node. There `δ = 0`, and there is no set `E_0` to
choose the edge from. So the sequence `G^1, …, G^{|V|-1}` does not exist, and TESTEC stops without a conclusion. MINCUT
asks for an edge with `q(e) ≥ δ(N')`, which exists as long as some edge is left (E9), so that it stops only at a graph
without edges and with at least three nodes. The paper states the procedures for every multigraph. The formalization
proves that the sequences exist, and that the procedures come to a conclusion, for a connected graph
([`exists_isContractionSequence`](../../Nagamochi1992/Section4/Contraction.lean#L144),
[`exists_testec`](../../Nagamochi1992/Section4/Testec.lean#L124),
[`exists_isNetworkContractionSequence`](../../Nagamochi1992/Section5/Mincut.lean#L204),
[`exists_mincut`](../../Nagamochi1992/Section5/Mincut.lean#L345)). The programs stop as soon as the minimum degree is
`0`, with `λ(G) = 0` and `F = ∅`, or `c(N) = 0`, which is right. In Theorems 4.1 and 5.1 "found by TESTEC" and "computed
by MINCUT" are therefore stated for a connected graph, and the result and its time for every graph.

### E4. The time of an iteration of TESTEC (p. 59)

"The time to compute the partition […] from `G'` requires `O(|E'|) ≤ O(|E|)` time by Lemma 3.2." Lemma 3.2 gives
`O(|V'| + |E'|)`. The two agree up to a constant when no node is isolated, since then `|V'| ≤ 2|E'|`, and TESTEC can go
on only in that case (E3). So the bound holds for every graph with an edge: a graph with an isolated node costs at most
one more application of FOREST, in time `O(|V| + |E|)`, which is `O(|E||V|)`. The proof does not say this. For a graph
without edges the bound is `0`, which no program meets. The formalization writes `|E||V| + 1`, and also `+ 1` in
Corollaries 4.1 (2) and 5.1, whose bounds are `0` for such a graph too. Constant time does not allow a look at the
nodes, so that [`Programs.computeConnectivity`](../../Nagamochi1992/Programs/Code.lean#L421) first tests
`|E| < |V| - 1`, which only a disconnected graph satisfies.

### E5. The minimum cut of Corollary 4.1 (1) when `λ(G) = k` (pp. 59–60)

The statement: "if `λ(G) ≤ k`, then a minimum cut can be constructed in the same time." The proof: "We show that, if
`λ(G_k) < k` (i.e., `λ(G) < k`), a minimum cut `F` of `G_k` is a minimum cut of `G`." For `λ(G) = k` this fails. Let `G`
have the nodes `0, 1, 2`, two edges `a` and `b` between `1` and `2`, and an edge `d` between `0` and `2`, and let
`k = 1`. Then `λ(G) = 1`, FOREST can return `E_1 = {b, d}` and `E_2 = {a}`, and `{b}` is a minimum cut of `G_1`, but not
a cut of `G`. The statement is true. With `K = k + 1`, `λ(G) ≤ k` gives `λ(G_K) < K`, so that the paper's argument
applies to `G_K`, and `λ(G) ≥ k` if and only if `λ(G_K) ≥ k`. The time does not change. The proof of part (2) finds the
cut after a test with `λ(G) < k`, so that it is not affected.
[`corollary4_1_1`](../../Nagamochi1992/RunningTimes.lean#L65) is the statement as printed, and
[`Programs.checkConnectivity`](../../Nagamochi1992/Programs/Code.lean#L434) applies TESTEC to `G_{k+1}`.

### E6. The components of `G_k - F` (p. 60)

"From the minimality of `F`, `G_k - F` consists of two connected components `X` and `V - X`." This holds when `G_k` is
connected ([`equation4_8`](../../Nagamochi1992/Section4/Testec.lean#L168)). When it is not, `F = ∅`, and `G_k` can have
more components. The argument needs only a set `X`, neither empty nor full, with `F = E(X)` in `G_k`, which exists for
every minimum cut ([`IsMinimumCut.exists_eq_edgeCut`](../../Nagamochi1992/Section4/Testec.lean#L149)). The next
sentence, "If `G - F` is connected, `λ(u, v; G) > |F|` for some `u ∈ X` and `v ∈ V - X`", has no reason given. The ends
`u`, `v` of an edge `e` of `G - F` that leaves `X` have this property: a set of edges that separates them in `G`
contains `e`, which is not in `G_k`, and a cut of `G_k`. Gap; the claim holds
([`isMinimumCut_of_prefixGraph`](../../Nagamochi1992/Section4/Testec.lean#L222)).

### E7. Corollaries 4.1 (2) and 5.1 when `λ(G) = 0` (pp. 60, 64)

Part (2) tests `λ(G) ≥ k` for `k = 2, 2², …` "to find the integer `i` satisfying `2^i ≤ λ(G) < 2^{i+1}`", in total time
`O(|E|) + O(2|V|²) + ⋯ = O(|E| + λ(G)|V|²)`. For `λ(G) = 0` there is no such `i`, and the term `2|V|²` is not `O(|E|)`.
The proof of Corollary 5.1 has the same sum. For `λ(G) = 1` the first test, with `k = 2`, finds the answer. The
statements hold: a graph with `|E| < |V| - 1` is disconnected, and for the others FOREST says in time `O(|E| + 1)`
whether the graph is connected. The programs do this first.

### E8. The edges of `G(N)` when `G` has parallel edges (pp. 61–62)

`G(N)` is defined "by creating set `E'_uv` of edges joining `u` and `v`, for each `e = (u, v) ∈ E`, such that
`E'_uv = {e¹, e², …, e^{c(e)}}`." For two parallel edges `e`, `f` this gives two values to `E'_uv`. The set belongs to
the edge `e`, and `E'_uv` is the union of these sets. The formalization names the copies by the edge and a number
([`expand`](../../Nagamochi1992/Section5/Network.lean#L174)).

### E9. Lemma 5.1 (1) without edges, and its proof for an isolated last node (p. 62)

"There exists an edge `e ∈ E` with `q(e) ≥ δ(N)`." There is none in a graph without edges, which the paper does not
exclude. The proof takes an edge of `E(t)`, for the last node `t` that CAPFOREST scans. When `G` is disconnected, `t`
can be isolated, and the maximum over `E(t)` does not exist. Then `δ(N) = 0`, and any edge will do.
[`lemma5_1_1`](../../Nagamochi1992/Section5/Capforest.lean#L148) supposes that `G` has an edge.

### E10. The order of parallel edges (pp. 62–63)

"By (5.4) and (5.5), `q(e) < q'(e)`, `e ∈ E` holds, where `q'` is computed by CAPFOREST applied to `N'`." (5.5) says
that the nodes are scanned in the same order. With parallel edges this is not enough: for two edges `e₁`, `e₂` between
two nodes, `c = (1, 10)` and `c' = (1.1, 10.1)`, the order `e₁, e₂` in `N` gives `q(e₂) = 11`, and the order `e₂, e₁` in
`N'` gives `q'(e₂) = 10.1`. CAPFOREST leaves the order open (line 7). The claims on p. 62 that the sets `E'_i` are "the
partition obtained by FOREST when it is directly applied to `G(N)` […] under the same node order", and that
`q̃(e) = M·q(e)`, need the same reading. The argument holds with the edges between each two nodes also taken in the same
order, which is possible: [`equation5_6`](../../Nagamochi1992/Section5/Capforest.lean#L176),
[`forest_expand`](../../Nagamochi1992/Section5/Capforest.lean#L49) and
[`capforest_mul`](../../Nagamochi1992/Section5/Capforest.lean#L276) say that CAPFOREST or FOREST *can* return these
values.

### E11. The sets `E⁻(x_i)` in the Appendix (p. 65)

"`|E⁻(x_i)| ≥ 1`, for all `i` by connectedness of `G`." Connectedness alone does not give this: for the path `a, b, c`
and the order `a, c, b`, `E⁻(c)` is empty. The choice of the node with the largest label, (A.1), which comes two lines
later, is also needed: by connectedness some node not yet scanned has a positive label, and then so has `x_i`. Imprecise
reason; the claim holds ([`one_le_ncard_backEdges`](../../Nagamochi1992/Appendix.lean#L51)).

### E12. The inequality (A.3) (p. 65)

(A.3) allows `c'(e) = c(e) + θ(|V| - i)/|E⁻(x_i)|`. For `i = |V|` this is `c'(e) = c(e)`, and then the strict inequality
`c(e) < c'(e)` of (5.4), which Lemma A claims and (5.6) uses, fails. It is enough to make the left inequality of (A.3)
strict ([`EquationA3`](../../Nagamochi1992/Appendix.lean#L64)); the rest of the proof does not change. Lemma 5.1 (2)
does not depend on this: with `c(e) ≤ c'(e)` in (5.4), (5.6) becomes `q(e) ≤ q'(e)`, and the contradiction on p. 63
remains, since its first inequality is strict.

### E13. The test of Section 1 (p. 54)

Section 1 announces "time bounds `O(|E| + min {k|V|², p|V| + |V|² log |V|})` for testing whether a multigraph […] is
`k`-edge-connected". The body proves this for `k|V|²` alone (Corollary 4.1 (1)), and Corollary 5.1 has the minimum with
`λ(G)`, not with `k`. The claim follows from Corollary 4.1 (1) and Theorem 5.1: with `T = ⌊p/|V|⌋ + ⌊log₂ |V|⌋ + 1`,
apply TESTEC to `G_k` when `k ≤ T`, and MINCUT to `N(G)` otherwise
([`test_time`](../../Nagamochi1992/RunningTimes.lean#L162)).

### E14. Misprints and small slips

- P. 57, proof of Lemma 3.3 (2): "`|E(t)| ≤ δ(G)` by definition" should be `|E(t)| ≥ δ(G)`.
- P. 56, after FOREST: "lines 6 and 7 are slightly different from the original description". The update of `r(x)`, line
  8 of the procedure in [8], is also left out. [8] remarks that it is not needed.
- P. 61, header of CAPFOREST: "output: `f(e)`" should be `q(e)`.
- P. 61, "DELETEMAX: […] (line 10)" should be line 11, and "are performed in FOREST" should be CAPFOREST.
- P. 63, MINCUT: `Σ_{e ∈ E'(w)} c(e) = δ(N')` should have `c'(e)`.
- P. 63, "This implies `f'(u*, v*; N') < q'(e*)` by `f'(u*, v*; N') ≤ …`": `f'` should be `f`.
- P. 64, proof of Corollary 5.1: "we test `λ(G) ≤ k` by using TESTEC" should be `λ(G) ≥ k`, as in Corollary 4.1.

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| Lemma 3.3 (2) | `δ(G) ≥ 1` | a graph with an isolated node (E1) | hypothesis `hδ` of [`lemma3_3_2`](../../Nagamochi1992/Section3/Forest.lean#L141) |
| Lemma 5.1 (1) | `G` has an edge | two nodes and no edge (E9) | hypothesis `hE` of [`lemma5_1_1`](../../Nagamochi1992/Section5/Capforest.lean#L148) |
| (5.6) | the order of the parallel edges is the same | two parallel edges (E10) | [`equation5_6`](../../Nagamochi1992/Section5/Capforest.lean#L176) gives a `q'` that CAPFOREST can compute |
| existence of the sequences of Lemmas 4.2 and 5.3 | `G` connected | three nodes and no edge (E3) | hypothesis `hc` of [`exists_isContractionSequence`](../../Nagamochi1992/Section4/Contraction.lean#L144), [`exists_testec`](../../Nagamochi1992/Section4/Testec.lean#L124), [`exists_isNetworkContractionSequence`](../../Nagamochi1992/Section5/Mincut.lean#L204) and [`exists_mincut`](../../Nagamochi1992/Section5/Mincut.lean#L345) |
| "`E(t) ∩ E_{δ(G')} ≠ ∅`" (p. 58) | `δ(G') ≥ 1` | a graph with an isolated node (E1) | hypothesis `hδ` of [`inter_edgeCut_last_nonempty`](../../Nagamochi1992/Section4/Testec.lean#L129) |
| "`G_k - F` consists of two connected components" (p. 60) | `G_k` connected | three nodes and no edge (E6) | hypothesis `hc` of [`equation4_8`](../../Nagamochi1992/Section4/Testec.lean#L168); [`IsMinimumCut.exists_eq_edgeCut`](../../Nagamochi1992/Section4/Testec.lean#L149) gives a set `X` without it |
| the maximum of `q` over `E(t)`, in the proof of Lemma 5.1 (1) (p. 62) | `E(t) ≠ ∅` | an isolated last node (E9) | hypothesis `ht` of [`isGreatest_last`](../../Nagamochi1992/Section5/Capforest.lean#L115) |
| Section 1, a sparse subgraph with `\|E'\| ≤ k\|V\|` in time `O(\|E\|)`, and the test of `k`-edge-connectivity | `k ≥ 1` | `k = 0` and a graph without edges | hypothesis of [`sparse_time`](../../Nagamochi1992/RunningTimes.lean#L34) and [`test_time`](../../Nagamochi1992/RunningTimes.lean#L162); the paper calls `k` positive in the sentence before |

Lemmas 4.2 and 5.3 themselves suppose the sequence, and need no hypothesis of connectedness.

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| "Any `E(X) ≠ ∅` is a cut" (p. 55) | that `G` is finite and has no self-loop | dropped in [`isCut_edgeCut`](../../Nagamochi1992/Section2.lean#L24) |
| Lemma 3.1 | that `x` and `y` are nodes of `G` | dropped in [`lemma3_1`](../../Nagamochi1992/Section3/Partition.lean#L18) |
| Lemma 4.1 (1) | `\|V\| ≥ 3`; that `y` is a node; that `G` is a finite multigraph | dropped in [`lemma4_1_1`](../../Nagamochi1992/Section4/Contraction.lean#L64) |
| Lemma A | that `G` is connected, which the proof uses | [`lemmaA`](../../Nagamochi1992/Appendix.lean#L255) has no such hypothesis; [`lemmaA_of_connected`](../../Nagamochi1992/Appendix.lean#L241) is the paper's proof (Section 7) |
| Lemma 5.3 | `\|V\| ≥ 3` | dropped in [`lemma5_3`](../../Nagamochi1992/Section5/Mincut.lean#L218): for two nodes it says `c(N) = δ(N)` |
| The merging of parallel edges (p. 64) | that the capacities are positive | dropped in [`exists_isMerging`](../../Nagamochi1992/Section5/Mincut.lean#L361) |
| Theorem 5.1, second bound | that `G` is simple: `O(\|E\|\|V\| + \|V\|² log \|V\|)` holds for every network, as the abstract says, since `p ≤ \|E\|` | [`theorem5_1`](../../Nagamochi1992/RunningTimes.lean#L102) |

In the Challenge, Lemma 5.3 and the second bound of Theorem 5.1 are stated without these hypotheses. The other results
of the table are not in it.

## 6. How the formalization reads the paper

- *Graphs.* Mathlib's `Graph α β`: a set of nodes in `α` and a set of edges in `β`, so that parallel edges are different
  objects, with the hypothesis [`IsMultigraph`](../../palomar/Nagamochi1992/Challenge.lean#L72) (finite, no self-loop,
  `|V| ≥ 2`). The hypothesis makes no assumption of connectedness.
- *`E(X)`.* Mathlib's `Graph.edgeCut`. A cut is a set of edges whose removal leaves a disconnected graph
  ([`IsCut`](../../palomar/Nagamochi1992/Challenge.lean#L85)). For a disconnected graph the empty set is one. The paper
  defines cuts for a connected graph and uses them for all.
- *`λ(G)`.* The largest `k` for which `G` is `k`-edge-connected, as the paper defines it
  ([`edgeConnectivity`](../../palomar/Nagamochi1992/Challenge.lean#L102),
  [`edgeConnectivity_eq_iff`](../../Nagamochi1992/Section2.lean#L90)).
- *Contraction.* `G/{x, y}` keeps the name `x` for the new node
  ([`contract`](../../palomar/Nagamochi1992/Challenge.lean#L112)). The edges keep their names, so that a cut of
  `G/{x, y}` is a set of edges of `G`, which Lemma 4.1 (1) needs.
- *FOREST and CAPFOREST.* Inductive definitions of the runs
  ([`ForestRun`](../../palomar/Nagamochi1992/Challenge.lean#L197),
  [`CapforestRun`](../../palomar/Nagamochi1992/Challenge.lean#L227)), line by line. The choices that the paper leaves
  open, the node of largest label and the order of the neighbours and of the parallel edges, are open there too. A
  theorem about `Forest G l E` is about every run that scans the nodes in the order `l` and returns the sets `E`.
  [`forest_iff_isScan`](../../Nagamochi1992/Section3/Scan.lean#L675) and
  [`capforest_iff_isScan`](../../Nagamochi1992/Section3/Scan.lean#L694) describe the results without the runs.
- *TESTEC and MINCUT.* Inductive definitions of the runs of the loop
  ([`TestecLoop`](../../palomar/Nagamochi1992/Challenge.lean#L277),
  [`MincutLoop`](../../palomar/Nagamochi1992/Challenge.lean#L295)), with `k = +∞` at the start.
- *The sequences `G^j` and `N^j`.* Functions from the natural numbers whose values outside `1, …, |V| - 1` do not matter
  ([`IsContractionSequence`](../../palomar/Nagamochi1992/Challenge.lean#L252),
  [`IsNetworkContractionSequence`](../../palomar/Nagamochi1992/Challenge.lean#L259)). "`min`" is the least element of
  the set of the values.
- *Flows.* A flow in an undirected network gives to each edge and each of its two directions a real number,
  antisymmetric, at most the capacity, and conserved at the other nodes
  ([`IsFlow`](../../palomar/Nagamochi1992/Challenge.lean#L153)). `f(x, y; N)` is the supremum of the values, which is
  attained.
- *Running times.* `Runs P s t s'` says that the program `P` takes the memory `s` to the memory `s'` in `t` steps, each
  assignment and each test counting for one. A program is a fixed text that does not depend on the input. On natural
  numbers it can add or subtract one, copy, compare, and address arrays, and on real numbers it can copy, add and
  compare; the constants are `0` and `1`. The input is the list of the edges with their two ends, in any order, and the
  numbers `|V|` and `|E|`, with the array of the capacities for a network and the number `k` for a test. All other
  memory is arbitrary, so that a program has to initialize what it reads. This is the usual unit-cost model of the
  paper's field, which the paper does not spell out. Real numbers are added at unit cost whatever their size, as the
  paper supposes for the capacities. The programs for multigraphs use them only for the network `N(G)`, in the merging
  of the parallel edges and in MINCUT, with integers at most `|E|`.
- *The sets `E_i`.* The paper names `E_1, …, E_{|E|}` and uses `G_k` for every `k > 0`. The sets with `i = 0` or
  `i > |E|` are empty (field `eq_empty` of
  [`IsForestPartition`](../../Nagamochi1992/External/NagamochiIbaraki1992Sparse/Forests.lean#L38)).
- *Parallel edges in Theorem 5.1.* MINCUT runs on the network with the parallel edges merged
  ([`IsMerging`](../../palomar/Nagamochi1992/Challenge.lean#L316)). The cut returned is the set of all the edges of `G`
  parallel to the edges that MINCUT finds, a last step that the paper does not mention (p. 64).
- *Logarithm.* `Nat.log 2 |V|`, the integer part of the binary logarithm, which is at least `1` for `|V| ≥ 2`, and at
  least half of the logarithm.
- *"`O(f)` time" where `f` can be `0`.* `f + 1` (E4).
- *The figures.* Figure 1 is [`figureGraph`](../../Nagamochi1992/Figures.lean#L217), with the names of the nodes and
  edges of Figure 2. The partition of Figure 2, the graphs, orders, partitions and degrees of Figure 3 and the cut `F`
  are checked by computation, and so is that TESTEC can go through these graphs
  ([`testec_figureGraph`](../../Nagamochi1992/Figures.lean#L378)).

## 7. Departures from the paper's proofs

At these steps the paper's argument has a gap or an error, and the formalization repairs the step and keeps the rest of
the argument:

| Result | The paper's argument | The formalization's | Why it is necessary | E-item |
| --- | --- | --- | --- | --- |
| Corollary 4.1 (1), the cut for `λ(G) = k` | TESTEC on `G_k` | TESTEC on `G_{k+1}`, with the same argument | a minimum cut of `G_k` need not be a cut of `G` | E5 |
| Corollary 4.1 (1), the cut for `λ(G) < k` | the two components of `G_k - F` | a set `X` with `F = E(X)`, and the ends of an edge of `G - F` that leaves `X` | there can be more components; the last claim has no reason | E6 |
| Corollaries 4.1 (2) and 5.1 | the tests for `k = 2, 2², …` | a test of connectedness before them | the sum is too large for `λ(G) = 0` | E7 |
| Theorem 4.1, the time | `O(\|E'\|)` for each iteration | a graph with `\|E\| < \|V\| - 1` is recognized first; the loop stops at a graph with minimum degree `0` | constant time for a graph without edges; no edge to choose | E3, E4 |
| Lemma 5.1 (1) | an edge of `E(t)` | the same, and any edge when `E(t) = ∅` | the last node can be isolated | E9 |
| (5.6) and Lemma 5.1 (2) | the same order of the nodes | also the same order of the parallel edges | false otherwise | E10 |
| (A.3) | `≤` on the left | `<` | (5.4) is strict | E12 |
| `\|E⁻(x_i)\| ≥ 1` (p. 65) | connectedness | connectedness and (A.1) | connectedness alone does not give it for every order | E11 |

Among the claims for which the paper gives no argument, or only says that they are clear, these need one, which is the
formalization's:

| Claim | The formalization's argument |
| --- | --- |
| (2.1), (2.2), and that `F` is a minimum cut if and only if `\|F\| = λ(G)` | a disconnected graph has a component `X`, with `E(X) = ∅` |
| the order of the edges in lines 6 and 7 does not matter (p. 56) | the label of an edge depends only on the numbers of edges to the nodes scanned before |
| the sets `E'_i` are the partition for `G(N)` (p. 62) | the labels of the copies of an edge are consecutive numbers, which follow those of the earlier edges |
| the maximum flow is multiplied by `M` with the capacities (p. 62) | multiplication of a flow by a number |
| Lemmas 5.2 and 5.3 (p. 63) | those of Lemmas 4.1 and 4.2, "directly extended", as the paper says |
| the reduction of Lemma 5.1 (2) to a connected graph (p. 62) | CAPFOREST scans the component of the edge as it would alone, and a flow between nodes of a component uses only its edges ([`capforest_component`](../../Nagamochi1992/Section5/Component.lean#L151)) |
| the merging of the parallel edges in time `O(\|E\|)` (p. 64) | the lists of the edges by one end are read once, with an array that says which neighbors were met |
| the test of Section 1 (p. 54) | TESTEC on `G_k` for `k ≤ T`, MINCUT otherwise (E13) |
| "not polynomial in `Σ log c(e)`" (p. 60) | on any graph with an edge, one capacity `2ⁿ` exceeds every polynomial in the length of the input |
| Figures 1 to 3 | computation |

In Corollary 5.1 the program uses `T = ⌊p/|V|⌋ + ⌊log₂ |V|⌋ + 1` in place of the power of two of (5.7): the doubling
goes on while `K ≤ T`. The argument is the paper's, since `T|V|²` is of the order of `p|V| + |V|² log |V|`
([`Programs.threshold_bounds`](../../Nagamochi1992/Programs/Threshold.lean#L22)).

[`lemmaA`](../../Nagamochi1992/Appendix.lean#L255) goes beyond the paper: it treats also a disconnected graph, where
some `E⁻(x_i)` is empty, and no other proof uses it. For cited results the arguments are in Section 2, and those that
differ from the source's are named there.

## 8. What each result depends on

"Another form" is a second statement of the same claim: the specification of a program, or a more general statement used
in the proofs.

| Label | Lean | Results from prior work used |
| --- | --- | --- |
| `sec1:sparse` | [`isEdgeConnected_prefixGraph`](../../Nagamochi1992/Section3/Forest.lean#L186) | [8, Lemma 2.1], [8, Theorem 2.1] |
| `sec1:sparse.time` | [`sparse_time`](../../Nagamochi1992/RunningTimes.lean#L34) | [8, Lemma 2.1], [8, Theorem 2.1] |
| `sec1:few-edges` | [`not_isEdgeConnected_of_card_lt`](../../Nagamochi1992/Section2.lean#L197) | none |
| `sec1:pairs` | [`adjacentPairs_le`](../../Nagamochi1992/Section5/Mincut.lean#L457) | none |
| `sec1:test` | [`test_time`](../../Nagamochi1992/RunningTimes.lean#L162) | [8, Lemma 2.1], [8, Lemma 2.4], [8, Lemma 2.6], [8, Theorem 2.1], max-flow min-cut, [3, Theorem 1] |
| `sec2:cut` | [`isCut_edgeCut`](../../Nagamochi1992/Section2.lean#L24) | none |
| `eq:2.1` | [`equation2_1`](../../Nagamochi1992/Section2.lean#L32) | none |
| `sec2:lambda` | [`edgeConnectivity_eq_iff`](../../Nagamochi1992/Section2.lean#L90) | none |
| `sec2:minimum-cut` | [`isMinimumCut_iff`](../../Nagamochi1992/Section2.lean#L102) | none |
| `eq:2.2` | [`equation2_2`](../../Nagamochi1992/Section2.lean#L118) | none |
| `eq:2.3` | [`equation2_3`](../../Nagamochi1992/Section2.lean#L185) | none |
| `fig:1` | [`figure1`](../../Nagamochi1992/Figures.lean#L407) | [8, Lemma 2.4] |
| `lem:3.1` | [`lemma3_1`](../../Nagamochi1992/Section3/Partition.lean#L18) | [8, Lemma 2.1] |
| `sec3:line-6` | [`forest_line6`](../../Nagamochi1992/Section3/Forest.lean#L46) | none |
| `sec3:selection` | [`forest_iff_ungrouped`](../../Nagamochi1992/Section3/Forest.lean#L106) | none |
| `sec3:prepare` | [`Programs.prepare_time`](../../Nagamochi1992/Programs/ParallelClasses.lean#L513) | none |
| `lem:3.2` | [`lemma3_2_partition`](../../Nagamochi1992/Section3/Forest.lean#L30) | [8, Theorem 2.1] |
| `lem:3.2.time` | [`lemma3_2_time`](../../Nagamochi1992/RunningTimes.lean#L24) | none |
| `lem:3.2.time`, another form | [`Programs.forest_spec`](../../Nagamochi1992/Programs/Forest.lean#L386) | none |
| `fig:2` | [`figure2`](../../Nagamochi1992/Figures.lean#L254) | none |
| `lem:3.3.1` | [`lemma3_3_1`](../../Nagamochi1992/Section3/Forest.lean#L122) | [8, Lemma 2.1], [8, Theorem 2.1] |
| `lem:3.3.last` | [`ncard_inter_edgeCut_last`](../../Nagamochi1992/Section3/Forest.lean#L131) | [8, Lemma 2.6] |
| `lem:3.3.2` | [`lemma3_3_2`](../../Nagamochi1992/Section3/Forest.lean#L141) | [8, Lemma 2.6] |
| `lem:3.3.3` | [`lemma3_3_3`](../../Nagamochi1992/Section3/Forest.lean#L155) | [8, Lemma 2.4] |
| `sec4:two-nodes` | [`edgeConnectivity_of_two_nodes`](../../Nagamochi1992/Section4/Contraction.lean#L33) | none |
| `lem:4.1.1` | [`lemma4_1_1`](../../Nagamochi1992/Section4/Contraction.lean#L64) | none |
| `lem:4.1.2` | [`lemma4_1_2`](../../Nagamochi1992/Section4/Contraction.lean#L70) | none |
| `lem:4.1.3` | [`lemma4_1_3`](../../Nagamochi1992/Section4/Contraction.lean#L80) | none |
| `eq:4.2` | [`IsContractionSequence.equation4_2`](../../Nagamochi1992/Section4/Contraction.lean#L175) | none |
| `eq:4.3` | [`IsContractionSequence.equation4_3`](../../Nagamochi1992/Section4/Contraction.lean#L183) | none |
| `eq:4.4` | [`IsContractionSequence.equation4_4`](../../Nagamochi1992/Section4/Contraction.lean#L192) | none |
| `eq:4.5` | [`IsContractionSequence.equation4_5`](../../Nagamochi1992/Section4/Contraction.lean#L202) | none |
| `eq:4.6` | [`IsContractionSequence.equation4_6`](../../Nagamochi1992/Section4/Contraction.lean#L214) | [8, Lemma 2.4] |
| `eq:4.7` | [`IsContractionSequence.equation4_7`](../../Nagamochi1992/Section4/Contraction.lean#L223) | [8, Lemma 2.4] |
| `lem:4.2` | [`lemma4_2`](../../Nagamochi1992/Section4/Contraction.lean#L254) | [8, Lemma 2.4] |
| `sec4:minimum-cut` | [`isMinimumCut_edgeCut`](../../Nagamochi1992/Section4/Contraction.lean#L265) | [8, Lemma 2.4] |
| `sec4:testec` | [`Testec.correct`](../../Nagamochi1992/Section4/Testec.lean#L83) | [8, Lemma 2.4] |
| `sec4:last-node` | [`inter_edgeCut_last_nonempty`](../../Nagamochi1992/Section4/Testec.lean#L129) | [8, Lemma 2.6] |
| `sec4:example` | [`testec_figureGraph`](../../Nagamochi1992/Figures.lean#L378) | none |
| `sec4:example.result` | [`isMinimumCut_figureCut`](../../Nagamochi1992/Figures.lean#L401) | [8, Lemma 2.4] |
| `fig:3` | [`figure3`](../../Nagamochi1992/Figures.lean#L357) | none |
| `fig:3.forest` | [`figure3_forest`](../../Nagamochi1992/Figures.lean#L332) | none |
| `fig:3.degree` | [`figure3_degree`](../../Nagamochi1992/Figures.lean#L342) | none |
| `fig:3.cut` | [`figure3_cut`](../../Nagamochi1992/Figures.lean#L370) | none |
| `thm:4.1.iterations` | [`Testec.iterations`](../../Nagamochi1992/Section4/Testec.lean#L96) | none |
| `thm:4.1` | [`theorem4_1`](../../Nagamochi1992/RunningTimes.lean#L55) | [8, Lemma 2.4], [8, Lemma 2.6] |
| `thm:4.1`, another form | [`Programs.testec_spec`](../../Nagamochi1992/Programs/Contractions.lean#L303) | [8, Lemma 2.4], [8, Lemma 2.6] |
| `cor:4.1.1.reduction` | [`le_edgeConnectivity_iff_prefixGraph`](../../Nagamochi1992/Section4/Testec.lean#L204) | [8, Lemma 2.1], [8, Theorem 2.1] |
| `cor:4.1.1.reduction`, another form | [`edgeConnectivity_prefixGraph_le`](../../Nagamochi1992/Section4/Testec.lean#L192) | none |
| `eq:4.8` | [`equation4_8`](../../Nagamochi1992/Section4/Testec.lean#L168) | none |
| `eq:4.8`, another form | [`IsMinimumCut.exists_eq_edgeCut`](../../Nagamochi1992/Section4/Testec.lean#L149) | none |
| `cor:4.1.1.cut` | [`isMinimumCut_of_prefixGraph`](../../Nagamochi1992/Section4/Testec.lean#L222) | [8, Lemma 2.1], [8, Theorem 2.1] |
| `cor:4.1.1` | [`corollary4_1_1`](../../Nagamochi1992/RunningTimes.lean#L65) | [8, Lemma 2.1], [8, Lemma 2.4], [8, Lemma 2.6], [8, Theorem 2.1] |
| `cor:4.1.1`, another form | [`Programs.loadPrefix_testec_spec`](../../Nagamochi1992/Programs/Phases.lean#L180) | [8, Lemma 2.4], [8, Lemma 2.6], [8, Theorem 2.1] |
| `cor:4.1.2` | [`corollary4_1_2`](../../Nagamochi1992/RunningTimes.lean#L75) | [8, Lemma 2.1], [8, Lemma 2.4], [8, Lemma 2.6], [8, Theorem 2.1] |
| `sec5:max-flow-min-cut` | [`maxFlow_eq_localMinCut`](../../Nagamochi1992/Section5/Network.lean#L103) | max-flow min-cut |
| `sec5:minimum-cut` | [`minCut_eq_min_localMinCut`](../../Nagamochi1992/Section5/Network.lean#L121) | none |
| `sec5:minimum-flow` | [`minCut_eq_min_maxFlow`](../../Nagamochi1992/Section5/Network.lean#L136) | max-flow min-cut |
| `sec5:integer` | [`minCut_eq_edgeConnectivity_expand`](../../Nagamochi1992/Section5/Network.lean#L230) | none |
| `sec5:integer.time` | [`integer_time`](../../Nagamochi1992/RunningTimes.lean#L135) | [8, Lemma 2.4], [8, Lemma 2.6] |
| `sec5:not-polynomial` | [`not_polynomial_in_log_capacity`](../../Nagamochi1992/Section5/Network.lean#L261) | none |
| `sec5:line-6` | [`capforest_line6`](../../Nagamochi1992/Section3/Forest.lean#L53) | none |
| `heap:insert` | [`External.FredmanTarjan1984.heapInsert_spec`](../../Nagamochi1992/External/FredmanTarjan1984/PriorityQueue.lean#L112) | none |
| `heap:increase` | [`External.FredmanTarjan1984.heapIncrease_spec`](../../Nagamochi1992/External/FredmanTarjan1984/PriorityQueue.lean#L127) | none |
| `heap:delete-max` | [`External.FredmanTarjan1984.heapDeleteMax_spec`](../../Nagamochi1992/External/FredmanTarjan1984/PriorityQueue.lean#L155) | none |
| `sec5:capforest.time` | [`capforest_time`](../../Nagamochi1992/RunningTimes.lean#L84) | [3, Theorem 1] |
| `sec5:capforest.time`, another form | [`Programs.capforest_spec`](../../Nagamochi1992/Programs/Capforest.lean#L476) | [3, Theorem 1] |
| `sec5:partition` | [`forest_expand`](../../Nagamochi1992/Section5/Capforest.lean#L49) | none |
| `lem:5.1.last` | [`isGreatest_last`](../../Nagamochi1992/Section5/Capforest.lean#L115) | none |
| `lem:5.1.1` | [`lemma5_1_1`](../../Nagamochi1992/Section5/Capforest.lean#L148) | none |
| `lem:5.1.2.scaling` | [`capforest_mul`](../../Nagamochi1992/Section5/Capforest.lean#L276) | none |
| `lem:5.1.2.flow` | [`maxFlow_mul`](../../Nagamochi1992/Section5/Capforest.lean#L227) | none |
| `eq:5.6` | [`equation5_6`](../../Nagamochi1992/Section5/Capforest.lean#L176) | none |
| `lem:5.1.2.connected` | [`capforest_component`](../../Nagamochi1992/Section5/Component.lean#L151) | max-flow min-cut |
| `lem:5.1.2` | [`lemma5_1_2`](../../Nagamochi1992/Section5/Capforest.lean#L355) | [8, Lemma 2.4], max-flow min-cut |
| `lem:5.2.1` | [`lemma5_2_1`](../../Nagamochi1992/Section5/Mincut.lean#L81) | none |
| `lem:5.2.2` | [`lemma5_2_2`](../../Nagamochi1992/Section5/Mincut.lean#L88) | none |
| `lem:5.3` | [`lemma5_3`](../../Nagamochi1992/Section5/Mincut.lean#L218) | max-flow min-cut |
| `sec5:mincut` | [`Mincut.correct`](../../Nagamochi1992/Section5/Mincut.lean#L306) | [8, Lemma 2.4], max-flow min-cut |
| `sec5:merge` | [`IsMerging.spec`](../../Nagamochi1992/Section5/Mincut.lean#L463) | none |
| `sec5:merge.time` | [`merge_time`](../../Nagamochi1992/RunningTimes.lean#L125) | none |
| `sec5:merge.time`, another form | [`Programs.mergeParallel_spec`](../../Nagamochi1992/Programs/Merge.lean#L392) | none |
| `thm:5.1` | [`theorem5_1`](../../Nagamochi1992/RunningTimes.lean#L102) | [8, Lemma 2.4], max-flow min-cut, [3, Theorem 1] |
| `thm:5.1`, another form | [`Programs.mincut_spec`](../../Nagamochi1992/Programs/Contractions.lean#L333) | [8, Lemma 2.4], max-flow min-cut, [3, Theorem 1] |
| `cor:5.1` | [`corollary5_1`](../../Nagamochi1992/RunningTimes.lean#L152) | [8, Lemma 2.1], [8, Lemma 2.4], [8, Lemma 2.6], [8, Theorem 2.1], max-flow min-cut, [3, Theorem 1] |
| `app:union` | [`iUnion_backEdges`](../../Nagamochi1992/Appendix.lean#L37) | none |
| `app:nonempty` | [`one_le_ncard_backEdges`](../../Nagamochi1992/Appendix.lean#L51) | none |
| `eq:A.4` | [`equationA_4`](../../Nagamochi1992/Appendix.lean#L97) | none |
| `eq:A.5` | [`equationA_5`](../../Nagamochi1992/Appendix.lean#L114) | none |
| `lem:A` | [`lemmaA`](../../Nagamochi1992/Appendix.lean#L255) | none |
| `lem:A`, another form | [`lemmaA_of_connected`](../../Nagamochi1992/Appendix.lean#L241) | none |

[`scripts/route_check.py`](../../scripts/route_check.py) compares the results that each formal proof uses with those
that the paper's proof cites ([`paper_routes.tsv`](paper_routes.tsv)). They agree, except for the differences in
[`route_differences.tsv`](route_differences.tsv), each with its reason.

## 9. Not formalized

These are citations for context and announcements, which no proof uses:

- the computation of `λ(G)` by `O(|V|)` maximum flows ([2], [4], [7], [11]), and the times of [7] and [2] for `λ(G)` and
  for testing `λ(G) ≥ k` (p. 54);
- all the values `f(x, y; N)` by `|V| - 1` maximum flows [6], and the time of [5] for one (p. 60);
- the bound `O(|E| + min {k, (k|V|)^{1/2}} k|V|²)` of [8] for testing `k`-edge-connectivity (p. 54), which rests on the
  test of [2];
- the algorithm of [9] that counts the minimum cuts (p. 65).

## 10. The paper in the literature

From the paper's own account and a search of 2026-12-23: arXiv, the web, Crossref, GitHub, the Archive of Formal Proofs,
Mathlib and the Palomar registry. Citation indexes, MathSciNet and zbMATH were not consulted. Works read only through
another one are marked with it.

### Before the paper

- W. Mader, "Grad und lokaler Zusammenhang in endlichen Graphen", Math. Ann. 205 (1973), 9–11,
  <https://doi.org/10.1007/BF01432512> (read through Lo and Schmidt, below), showed that a graph has two nodes `x`, `y`
  with `λ(x, y)` equal to the degree of `x`, "as early as 1972", according to A. Frank's note below. The paper finds
  such a pair by a search of the graph.
- R. E. Gomory and T. C. Hu, "Multi-terminal network flows", J. SIAM 9 (1961), 551–570,
  <https://doi.org/10.1137/0109047>: all the values `f(x, y; N)` from `|V| - 1` maximum flows, the way to a minimum cut
  that the paper replaces.
- S. Even and R. E. Tarjan, "Network flow and testing graph connectivity", SIAM J. Comput. 4 (1975), 507–518,
  <https://doi.org/10.1137/0204043>: `O(|E|^{3/2}|V|)` for multigraphs, which the paper improves.
- D. W. Matula, "Determining edge connectivity in O(nm)", FOCS 1987, 249–251, <https://doi.org/10.1109/SFCS.1987.19>:
  `O(λ(G)|V|²)` for simple graphs. The paper reaches this bound for multigraphs. For simple graphs its own bound is not
  lower, since `λ(G)|V| ≤ 2|E|` and `p = |E|`.
- V. D. Podderyugin (1973) already had the bound `O(λ(G)|V|²)` for simple graphs, according to Kawarabayashi and Thorup
  (below). A. V. Karzanov and E. A. Timofeev, "Efficient algorithm for finding all minimal edge cuts of a nonoriented
  graph", Cybernetics 22 (1986), 156–162, <https://doi.org/10.1007/BF01074775>, state it for finding all the minimum
  cuts of a graph "possibly with multiple edges". Their analysis counts at most `|V| - 2` paths of three or more edges
  in the flows, which holds for simple graphs, and fails for a circuit with every edge taken many times. Kawarabayashi
  and Thorup credit the bound for simple graphs only. The paper cites neither work.
- The order in which FOREST scans the nodes of a simple graph is that of the maximum cardinality search of R. E. Tarjan
  and M. Yannakakis, SIAM J. Comput. 13 (1984), 566–579, <https://doi.org/10.1137/0213035>, as Lo and Schmidt note
  (below).
- [8], submitted in September 1989, has the procedure FOREST and its properties. T. Nishizeki and S. Poljak found Lemma
  3.1 independently: "k-connectivity and decomposition of graphs into forests", Discrete Appl. Math. 55 (1994), 295–301,
  <https://doi.org/10.1016/0166-218X(94)90015-9>.

The paper replaces the maximum flows by searches, and for networks gives the bound `O(|V||E| + |V|² log |V|)`, below the
one of `|V| - 1` maximum flows that it quotes. A first version appeared in the proceedings of SIGAL 1990, Lecture Notes
in Computer Science 450, 12–20, <https://doi.org/10.1007/3-540-52921-7_51>, which was not read.

### Concurrent work

- H. N. Gabow, "A matroid approach to finding edge connectivity and packing arborescences", STOC 1991 and J. Comput.
  Syst. Sci. 50 (1995), 259–273, <https://doi.org/10.1006/jcss.1995.1022>: `O(m + λ²n log (n/λ))` for a simple
  undirected graph with `n` nodes and `m` edges, with the sparse subgraph of [8]; for multigraphs, `O(m + λ²n log n)`,
  according to Kawarabayashi and Thorup.
- J. Hao and J. B. Orlin, "A faster algorithm for finding the minimum cut in a directed graph", SODA 1992 and J.
  Algorithms 17 (1994), 424–446, <https://doi.org/10.1006/jagm.1994.1043>: `O(nm log (n²/m))`, with maximum flows (read
  through later papers).

### Since the paper

Simpler proofs and extensions:

- A. Frank, "On the edge-connectivity algorithm of Nagamochi and Ibaraki" (1994), EGRES Quick-Proof 2009-01,
  <https://egres.elte.hu/qp/egresqp-09-01.pdf>, for multigraphs, and M. Stoer and F. Wagner, "A simple min-cut
  algorithm", J. ACM 44 (1997), 585–591, <https://doi.org/10.1145/263867.263872>, for real capacities, prove by a short
  induction that the last node `t` of the scan and the one before it satisfy `λ(s, t) = |E(t)|`. This gives an algorithm
  with the same time without the sets `E_i`.
- M. Queyranne, "Minimizing symmetric submodular functions", Math. Programming 82 (1998), 3–12,
  <https://doi.org/10.1007/BF01585863>, extends the method to symmetric submodular functions (read through S. Fujishige,
  J. Oper. Res. Soc. Japan 41 (1998), 626–628, who gives another proof).
- H. Nagamochi, T. Ono and T. Ibaraki, "Implementing an efficient minimum capacity cut algorithm", Math. Programming 67
  (1994), 325–341, <https://doi.org/10.1007/BF01582226>, contract all the edges `e` with `q(e)` at least the best cut
  found, and report good running times in practice.
- O.-H. S. Lo and J. M. Schmidt, "Cut tree structures with applications on contraction-based sparsification",
  <https://arxiv.org/abs/1707.00572>: a simple graph with minimum degree `δ ≥ 5` has at least a constant times `δn`
  pairs of nodes `x`, `y` with `λ(x, y)` equal to the smaller of their degrees. The authors conjecture that more than a
  constant number of them can be found in linear time, which would speed up the algorithm of the paper.
- H. Nagamochi and T. Ibaraki, *Algorithmic Aspects of Graph Connectivity*, Cambridge University Press (2008),
  <https://doi.org/10.1017/CBO9780511721649>, a book on the method, which was not read.

Faster algorithms for undirected graphs with `n` nodes and `m` edges:

- D. R. Karger, "Global min-cuts in RNC, and other ramifications of a simple min-cut algorithm", SODA 1993, contracts
  random edges, in time `O(mn²)` up to logarithmic factors, and D. R. Karger and C. Stein, "A new approach to the
  minimum cut problem", STOC 1993 and J. ACM 43 (1996), 601–640, <https://doi.org/10.1145/234533.234534>, in time
  `O(n² log³ n)`.
- D. R. Karger, "Minimum cuts in near-linear time", J. ACM 47 (2000), 46–76, <https://arxiv.org/abs/cs/9812007>:
  randomized, `O(m log³ n)`.
- K. Kawarabayashi and M. Thorup, "Deterministic edge connectivity in near-linear time", J. ACM 66 (2019),
  <https://arxiv.org/abs/1411.5123>, for simple graphs, with the certificates of [8].
- J. Li, "Deterministic mincut in almost-linear time", STOC 2021, <https://arxiv.org/abs/2106.05513>, and M. Henzinger,
  J. Li, S. Rao and D. Wang, "Deterministic near-linear time minimum cut in weighted graphs", SODA 2024,
  <https://arxiv.org/abs/2401.05627>. Li supposes capacities between `1/poly(n)` and `poly(n)`. Henzinger, Li, Rao and
  Wang suppose that the sum `W` of the capacities is polynomial in `n`, and lose a factor `O(log W)` otherwise.
- I. Gholami, M. Hajiaghayi and D. Mittal, "Linear minimum cut and near-linear single-source shortest paths",
  <https://arxiv.org/abs/2611.34911> (preprint, fourth version of 14 December 2026), claim a deterministic algorithm in
  time `O(m + n)` for real capacities, with the orders of the scan and the certificates of [8] among its tools. The
  second and third versions have a randomized algorithm for real capacities, the first none. The proof was not checked
  here.

The search found no published correction of the findings of Section 3.

### Formalizations

None is of the paper as a whole, of the programs FOREST and CAPFOREST, or of the bound `O(|V||E| + |V|² log |V|)`. The
lemma behind the method, that the last two nodes of the scan are separated by no cut smaller than the degree of the
last, and, for simple graphs, the partition into forests are formalized in others. This work uses only the max-flow
min-cut theorem of the first.

| Where | What it has |
| --- | --- |
| [CSLib Frontier](https://github.com/cslib-community/cslib-frontier) (Lean 4, since October 2026) | the lemma on the last two nodes for weights in the natural numbers, attributed to Nagamochi and Ibaraki; the algorithm of Stoer and Wagner with a bound `O(n³)` on a word RAM; the algorithm of Queyranne, with real weights as a case; Fibonacci heaps as word-RAM programs with amortized bounds, and Dijkstra's algorithm with them in time `O(m + n log n)`; the max-flow min-cut theorem, used here |
| [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) (Lean 4, December 2026, `PaperLib/Combinatorics/Network/GlobalMinCut.lean`) | the orders of the scan, the lemma on the last two nodes and the recursion by contraction, for weights in an ordered monoid, without running times |
| [google-deepmind/formal-papers-2026](https://github.com/google-deepmind/formal-papers-2026) (Lean 4, December 2026, `arxiv/2608.03643`, after A. D. W. Clay and T. Jordán) | for simple graphs: the orders of the scan, the forests `E_1, E_2, …` as maximal spanning forests, and the certificates for `k`-edge-connectivity and `k`-connectivity, without running times |
| [igholami/mincut-lean](https://github.com/igholami/mincut-lean) (Lean 4, December 2026) | the orders of the scan and sparse certificates for real capacities; programs on a word RAM with real registers for the order, in time `O(n² + nm)`, and for Matula's 3-approximation by repeated scans and contractions, in time `O(n³ + n²m)`; the correctness of a randomized exact algorithm, with its expected work as a hypothesis |
| [Tau Ceti](https://github.com/TauCetiProject/TauCeti) (Lean 4) | cuts and Menger's theorem for the edges of multigraphs, and Gomory–Hu trees |
| [Archive of Formal Proofs](https://www.isa-afp.org) (Isabelle/HOL) | maximum flows and minimum cuts between two nodes, with verified algorithms; no global minimum cut |

The search found no formalization of hollow heaps.

## 11. What's next

### Open directions

- *Counting minimum cuts.* The paper announces an algorithm that counts the minimum cuts by the same method, in time
  `O(|E| + λ(G)|V|² + α λ(G)|V|)` for `α` cuts (p. 65; H. Nagamochi, Z. Sun and T. Ibaraki, IEEE Trans. Reliability 40
  (1991), 610–614, <https://doi.org/10.1109/24.106785>). It could be formalized on the programs and the lemmas of this
  repository.
- *A strongly polynomial deterministic algorithm below `|V||E| + |V|² log |V|`.* The published faster deterministic
  algorithms are stated for capacities bounded by a polynomial in `n`, or with a factor `log W`. The preprint of
  Gholami, Hajiaghayi and Mittal claims a linear one (Section 10).
- *The number of rounds.* Nagamochi, Ono and Ibaraki contract in each round all the edges with `q(e)` at least the best
  cut found so far. The paper's lemma promises one edge in each round, and a circuit has no more, so that it needs
  `|V| - 2` rounds. How many are needed for graphs of large minimum degree? In the experiments of M. S. Levine,
  *Experimental study of minimum cut algorithms* (MIT-LCS-TR-719, 1997), the number of scans grows about linearly with
  `|V|` on random regular graphs.

### Simpler proofs

These are checked on paper, but for the one that is marked as proved.

| Result | The paper's argument | A simpler one | What it saves |
| --- | --- | --- | --- |
| Lemma 5.1 (2) for real capacities | integers, then rationals, then a rational approximation that keeps the order of the scan (Lemma A) | an induction along the order of the scan, directly over the reals. Stoer and Wagner prove it for the last two nodes (Frank for multigraphs); for an edge between `x_i` and a later node `y`, their lemma applies to the subgraph on `x_1, …, x_i, y`, which can be scanned in this order, and there the capacity at `y` is at least `q(e)` | Lemma A, (5.3) to (5.6), the network `G(N)` and the reduction to a component in this proof |
| Corollary 4.1 (1), a minimum cut `F = E(X)` of `G_k` with `\|F\| < k` is a cut of `G` | (3.1) and (4.8) | an edge `e` of `G - F` that leaves `X` is in some `E_j` with `j > k`, so that `λ(u, v; G_k) ≥ k` for its ends, by the forests `E_1, …, E_k` | (3.1) and (4.8) |
| The same | (3.1) and (4.8) | since `\|F\| < k`, one of the forests `E_1, …, E_k` has no edge that leaves `X`; as it is maximal, no edge of a later set leaves `X`, so that `E(X)` is the same in `G` and in `G_k` ([`edgeCut_prefixGraph_eq`](../../Nagamochi1992/Programs/Phases.lean#L25), proved) | the local connectivities |
| The correctness of TESTEC | the sequence of all the graphs, with (4.2) to (4.7) | for each contraction `λ(G') = min {δ(G'), λ(G'/{u, v})}`, by Lemmas 4.1 and 3.3, and an induction on `\|V'\|` | the inequalities along the sequence |

### The formalization

- [`Nagamochi1992/Machine/`](../../Nagamochi1992/Machine) is a small language of programs with a unit-cost semantics and
  a program logic for time bounds ([`Within`](../../Nagamochi1992/Machine/Basic.lean#L202), amortized costs in the
  invariants of loops). Nothing in it is about graphs, and another formalization of an algorithm and its running time
  can use it.
- [`Nagamochi1992/External/FredmanTarjan1984/`](../../Nagamochi1992/External/FredmanTarjan1984) has a priority queue
  with constant amortized time for the increase of a key, as a verified program. The algorithms of Dijkstra and Prim
  need the same operations.
- [`Nagamochi1992/Basic/`](../../Nagamochi1992/Basic) holds lemmas on Mathlib's multigraphs, lists and finite sets that
  could go to Mathlib.
- (2.1), (2.2) and the lemmas on contraction, [`Nagamochi1992/Cuts.lean`](../../Nagamochi1992/Cuts.lean),
  [`Nagamochi1992/Section2.lean`](../../Nagamochi1992/Section2.lean) and
  [`Nagamochi1992/Section4/Contract.lean`](../../Nagamochi1992/Section4/Contract.lean), are the natural start of a
  shared library on the edge-connectivity of multigraphs in the hub.
