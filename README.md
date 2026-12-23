# Nagamochi and Ibaraki 1992, in Lean

[![Lean Action CI](https://github.com/formal-network-science/lean4-nagamochi1992/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-network-science/lean4-nagamochi1992/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of Hiroshi Nagamochi and Toshihide Ibaraki (1992), "Computing Edge-Connectivity in Multigraphs
and Capacitated Graphs", SIAM Journal on Discrete Mathematics 5, 54–66, <https://doi.org/10.1137/0405004>. It belongs to
the hub [lean4-netsci-graph-theory](https://github.com/formal-network-science/lean4-netsci-graph-theory) (Graph theory),
in the collection rooted at [lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

The edge-connectivity `λ(G)` of a multigraph is the least number of edges whose removal disconnects it. The paper
computes it, with a minimum cut, without any maximum flow: a search of the graph, FOREST, finds two nodes that no cut
smaller than the minimum degree separates, the two nodes are contracted into one, and this is repeated. The least of the
minimum degrees met on the way is `λ(G)`. A version of the search with real numbers, CAPFOREST, gives a minimum capacity
cut of a network in the same way.

Every mathematical claim that the paper makes itself is formalized and proved, the running times included, and so is
every result that its proofs cite. The running times are theorems about programs of a random-access machine with unit
costs, which this repository defines. The paper's results stand. One proof has a gap that needs another subgraph in the
algorithm (E5 below), the running times need a test of connectedness before the search (E4, E7), and one lemma is false
for a graph without edges (E9).

## Status

| Part of the paper | Formalization |
| --- | --- |
| Section 1, p. 54: the test of `k`-edge-connectivity and its time, which the paper does not prove; the sparse subgraph of [8] | proved |
| Section 2, p. 55: cuts, `λ(G)`, (2.1) to (2.3) | proved |
| Section 3, pp. 56–57: FOREST, Lemmas 3.1 to 3.3 | proved; Lemma 3.3 (2) for a minimum degree of at least one (E1) |
| Section 4, pp. 57–60: Lemmas 4.1 and 4.2, TESTEC, Theorem 4.1, Corollary 4.1 | proved |
| Section 5, pp. 60–64: CAPFOREST, Lemmas 5.1 to 5.3, MINCUT, Theorem 5.1, Corollary 5.1 | proved; Lemma 5.1 (1) for a graph with an edge (E9) |
| Appendix, p. 65: Lemma A | proved |
| Figures 1 to 3 | checked by computation |
| Cited results: those of [8] on edge-connectivity, the max-flow min-cut theorem, a priority queue with the bounds of Fibonacci heaps | proved |

## Main results

`p` is the number of pairs of adjacent nodes, and `δ` the minimum degree or, for a network, the least total capacity of
the edges at a node. In Lean the bounds of Theorem 4.1 and of Corollaries 4.1 (2) and 5.1 have `+ 1`, for a graph
without edges (E4). All of these results are in the Challenge, [`Challenge.lean`](palomar/Nagamochi1992/Challenge.lean).

| Paper | Lean | Statement |
| --- | --- | --- |
| Lemma 4.2 | [`lemma4_2`](Nagamochi1992/Section4/Contraction.lean#L254), [`exists_isContractionSequence`](Nagamochi1992/Section4/Contraction.lean#L144) | `λ(G)` is the least of the minimum degrees of the graphs obtained by contracting, again and again, an edge chosen with FOREST |
| Theorem 4.1 | [`theorem4_1`](Nagamochi1992/RunningTimes.lean#L55) | TESTEC finds `λ(G)` and a minimum cut in time `O(\|E\|\|V\|)` |
| Corollary 4.1 | [`corollary4_1_1`](Nagamochi1992/RunningTimes.lean#L65), [`corollary4_1_2`](Nagamochi1992/RunningTimes.lean#L75) | whether `λ(G) ≥ k`, with a minimum cut if `λ(G) ≤ k`, in time `O(\|E\| + k\|V\|²)`; `λ(G)` and a minimum cut in time `O(\|E\| + λ(G)\|V\|²)` |
| Lemma 5.1 | [`lemma5_1_1`](Nagamochi1992/Section5/Capforest.lean#L148), [`lemma5_1_2`](Nagamochi1992/Section5/Capforest.lean#L355) | for the numbers `q(e)` that CAPFOREST computes: some `q(e)` is at least `δ(N)`, if there is an edge, and the maximum flow between the ends of `e` is at least `q(e)` |
| Lemma 5.3 | [`lemma5_3`](Nagamochi1992/Section5/Mincut.lean#L218), [`exists_isNetworkContractionSequence`](Nagamochi1992/Section5/Mincut.lean#L204) | Lemma 4.2 for networks |
| Theorem 5.1 | [`theorem5_1`](Nagamochi1992/RunningTimes.lean#L102) | MINCUT finds a minimum capacity cut and its value in time `O(\|E\| + p\|V\| + \|V\|² log \|V\|)` |
| Corollary 5.1 | [`corollary5_1`](Nagamochi1992/RunningTimes.lean#L152) | `λ(G)` in time `O(\|E\| + min {λ(G)\|V\|², p\|V\| + \|V\|² log \|V\|})` |

Every claim of the paper with its Lean name and its dependencies is in [`REPORT.md`](docs/Nagamochi1992/REPORT.md),
Section 8.

## What the audit found

| | Finding |
| --- | --- |
| E5 | Corollary 4.1 (1) promises a minimum cut when `λ(G) ≤ k`, and its proof gives one when `λ(G) < k`: for `λ(G) = k` a minimum cut of the subgraph `G_k` need not be a cut of `G`. With `G_{k+1}` the argument works |
| E3 | On a disconnected graph TESTEC and MINCUT can meet a graph in which there is no edge to contract. The programs stop at a graph with an isolated node, with `λ(G) = 0` |
| E7 | For `λ(G) = 0` the proofs of Corollaries 4.1 (2) and 5.1 do not give the stated time. A test of connectedness before the others repairs this |
| E9 | Lemma 5.1 (1) fails for a graph without edges |
| E10 | (5.6) needs the same order of the parallel edges, not only of the nodes |

The full list is in [`REPORT.md`](docs/Nagamochi1992/REPORT.md), Sections 3 to 5. The formal proofs follow the paper's;
where the paper has a gap, or gives no argument, one is added (Section 7).

## Trust

- `lake build` succeeds. The only `sorry`s are the Challenge's, by design, and there is no `axiom`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library, and of the modules it uses
  from the libraries it requires beyond Mathlib, depends only on
  [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
  [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and
  [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results that the paper's proof
  cites; the differences, with their reasons, are in
  [`route_differences.tsv`](docs/Nagamochi1992/route_differences.tsv).
- Comparator accepts the Solution against the Challenge, with Lean's kernel and with NanoDa.
- The statements, the proofs, the programs, the findings and the account of the literature were checked against the scan
  of the paper and against the sources that were read, by AI reviewers other than their writers. No person has reviewed
  the proofs.

## Dependencies

| Library | Provides |
| --- | --- |
| Mathlib | multigraphs with named edges and their edge cuts, finite sums, the real numbers |
| [CSLib Frontier](https://github.com/cslib-community/cslib-frontier) (`cslib-frontier`) | the max-flow min-cut theorem for real capacities |
| [lean4-netsci](https://github.com/formal-network-science/lean4-netsci) (`NetworkScience`), [lean4-netsci-graph-theory](https://github.com/formal-network-science/lean4-netsci-graph-theory) (`NetSciGraphTheory`) | the libraries of the collection and of the hub, which every paper of the hub requires |

## Palomar

The submission is in [`palomar/Nagamochi1992/`](palomar/Nagamochi1992):
[`Challenge.lean`](palomar/Nagamochi1992/Challenge.lean) states the theorems of record in Mathlib's vocabulary,
[`Solution.lean`](palomar/Nagamochi1992/Solution.lean) proves them from the library, and
[`comparator.json`](palomar/Nagamochi1992/comparator.json) configures Comparator. To run it:

```sh
lake env lake comparator --config=palomar/Nagamochi1992/comparator.json
```

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain), [`lake-manifest.json`](lake-manifest.json)).

## Layout

| Path | Contents |
| --- | --- |
| [`Nagamochi1992/`](Nagamochi1992) | the paper's library: `Defs` (the definitions of the Challenge), `Cuts`, `Section2` to `Section5`, `Appendix`, `Figures`, `RunningTimes` |
| [`Nagamochi1992/Machine/`](Nagamochi1992/Machine) | the programs, their semantics and a logic for their running times |
| [`Nagamochi1992/Programs/`](Nagamochi1992/Programs) | the programs of the paper's algorithms, with their specifications |
| [`Nagamochi1992/Basic/`](Nagamochi1992/Basic) | general mathematics, in Mathlib's namespaces |
| [`Nagamochi1992/External/`](Nagamochi1992/External) | the cited results, one directory for each source |
| [`palomar/Nagamochi1992/`](palomar/Nagamochi1992) | the Palomar submission |
| [`docs/Nagamochi1992/`](docs/Nagamochi1992) | the report, the credits, the routes |
| [`scripts/`](scripts) | the audit, the route check and the checks of the documentation |

## Related work and credits

- The best bounds before the paper came from maximum flows: Gomory and Hu (1961), Even and Tarjan (1975), Matula (1987).
  Karzanov and Timofeev (1986) state the bound `O(λ(G)|V|²)`, with an analysis that covers simple graphs; the paper does
  not mention them. Frank (1994) and Stoer and Wagner (1997) gave a much shorter proof of the method. Deterministic
  near-linear algorithms came with Kawarabayashi and Thorup (2019) for simple graphs, and with Henzinger, Li, Rao and
  Wang (2024) for capacities.
- Other Lean formalizations, from October to December 2026, have the lemma behind the method, the partition into forests
  for simple graphs, and the algorithm of Stoer and Wagner:
  [CSLib Frontier](https://github.com/cslib-community/cslib-frontier),
  [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers),
  [google-deepmind/formal-papers-2026](https://github.com/google-deepmind/formal-papers-2026) and
  [igholami/mincut-lean](https://github.com/igholami/mincut-lean). None has the paper as a whole, the programs of its
  procedures, or its bound for networks. Only the max-flow min-cut theorem of the first is used here.
- The full account, with sources, is in [`REPORT.md`](docs/Nagamochi1992/REPORT.md), Section 10; what could come next is
  in its Section 11.
- Written by Claude Code (Claude Opus 5.6) with the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, at the request of The-Anh Vu-Le, who
  maintains it. Details in [`CREDITS.md`](docs/Nagamochi1992/CREDITS.md).
- License: Apache-2.0 ([`LICENSE`](LICENSE)).
