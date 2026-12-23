# Sparse subgraphs that keep the connectivity: Nagamochi and Ibaraki 1992

Hiroshi Nagamochi and Toshihide Ibaraki, "A linear-time algorithm for finding a sparse k-connected
spanning subgraph of a k-connected graph", Algorithmica 7 (1992) 583–596,
<https://doi.org/10.1007/BF01758778>. It is reference [8] of the paper, which gives Lemma 3.1 as "[8,
Lemma 2.1]", Lemma 3.2 as "[8, Thm. 2.1]", and refers to [8, Lemma 2.6] and [8, Lemma 2.4 (a)] for parts (2)
and (3) of Lemma 3.3.

| Source | Lean | Argument |
| --- | --- | --- |
| Lemma 2.1: `λ(x, y; G_i) ≥ min {λ(x, y; G), i}` for a partition into maximal spanning forests | [`lemma2_1`](Forests.lean) | the source's: a set `W` of fewer than `min {λ(x, y; G), i}` edges leaves one of the forests whole, and its maximality joins the ends of each edge of `G - W`. The source reaches the forest by induction on `i`; here it is found directly among `E_1, …, E_i` |
| Lemma 2.2: the edges between an unscanned node `y` and the scanned nodes have the labels `1, …, r(y)`, each once (the source also has scanned nodes `y`, whose labels its procedure goes on to update) | [`lemma2_2`](Labels.lean) | the source's |
| Lemma 2.3: `(V, E_i)` has no cycle | [`lemma2_3`](Labels.lean) | the source's |
| Lemma 2.4: the ends of an edge of `E_i` are connected in `(V, E_j)` for `j ≤ i`, and hence `λ(u, v; G_i) ≥ i` by both parts of the lemma | [`lemma2_4`](Labels.lean), [`le_localConnectivity_label`](Labels.lean) | an induction on the scanned nodes, which shows that the node that is scanned and each unscanned node of label at least `i` are connected in `(V, E_i)`. The source compares the roots of two trees |
| Lemma 2.5: `(V, E_i)` is a maximal spanning forest of `G - E_1 ∪ ⋯ ∪ E_{i-1}` | [`lemma2_5`](Labels.lean) | the source's |
| Theorem 2.1: FOREST returns such a partition, with `\|E_i\| ≤ \|V\| - 1` | [`isForestPartition_labelSet`](Labels.lean), [`ncard_labelSet_le`](Labels.lean) | the source's for the partition. The source has the sizes because each `(V, E_i)` is a forest; here the edges are counted in the order of the scan |
| Lemma 2.6, in its proof: `\|E_i ∩ E(t)\| = 1` for the last node `t` and `i ≤ \|E(t)\|` | [`lemma2_6`](Labels.lean) | the source's, by Lemma 2.2 |

The linear running time of Theorem 2.1 is proved with the other running times, in
[`RunningTimes.lean`](../../RunningTimes.lean). The program keeps the unscanned nodes in buckets by their labels,
as the source does; a node whose label grows gets a second entry, where the source moves it.

[`Forests.lean`](Forests.lean) has the definitions (cycles, maximal spanning forests, the partition) and
Lemma 2.1. [`Labels.lean`](Labels.lean) has the properties of the sets that FOREST returns, for the
labels of a scan, [`IsScan`](../../Section3/Scan.lean#L34) of [`Section3/Scan.lean`](../../Section3/Scan.lean), which takes the edges of
the scanned node in any order, as the source does.
