# The max-flow min-cut theorem

L. R. Ford and D. R. Fulkerson, "Maximal flow through a network", Canadian Journal of Mathematics 8
(1956) 399–404, <https://doi.org/10.4153/CJM-1956-045-5>: the maximum value of a flow from `x` to `y` is
the minimum capacity of a set of edges that separates `x` from `y`. The paper uses it without a
reference, for `f(x, y; N) = c(x, y; N)` (p. 60) and in the proof of Lemma 5.1 (2) (p. 62).

[`Undirected.lean`](Undirected.lean) states it for the networks of the paper, undirected and with
parallel edges: `exists_isFlow_outflow_eq_capacity` gives a flow from `x` to `y` whose value is the
capacity of the edges that leave some set of nodes, which contains `x` and not `y`, and
`outflow_le_capacity` gives the other inequality.

The theorem is proved from `Cslib.Algorithms.Lean.MaxFlow.isMaxRealFlow_minRealCutBetween` of
[CSLib Frontier](https://github.com/cslib-community/cslib-frontier), which treats a matrix of real
capacities on the ordered pairs of nodes. The matrix of a network gives to the pair `(u, v)` the total
capacity of the edges between `u` and `v`. A flow for this matrix becomes a flow of the network when the
net flow from `u` to `v` is divided among the edges between them in proportion to their capacities.
