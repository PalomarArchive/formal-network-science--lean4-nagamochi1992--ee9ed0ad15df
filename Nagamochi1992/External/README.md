# The results from prior work

The results of other works that the proofs of the paper use. One directory per source,
`Nagamochi1992/External/<Source>/`, with modules `Nagamochi1992.External.<Source>.…`, declarations in
the namespace `External.<Source>`, and a [`README.md`](README.md) that gives the source, the statement, the argument
that proves it, and how the paper uses it. Each result is stated in its source's terms and proved.

| Directory | Result | Where the paper uses it |
| --- | --- | --- |
| [`NagamochiIbaraki1992Sparse/`](NagamochiIbaraki1992Sparse) | the partition of the edges into maximal spanning forests, and the properties of the partition that FOREST returns | Lemmas 3.1 to 3.3, pp. 56–57 |
| [`MaxFlowMinCut/`](MaxFlowMinCut) | the max-flow min-cut theorem for undirected networks | Section 5, pp. 60, 62 |
| [`FredmanTarjan1984/`](FredmanTarjan1984) | a priority queue with constant amortized time for the increase of a key | the running time of CAPFOREST, p. 61 |

These results are about the objects of the paper: multigraphs with named edges, the procedure FOREST,
and programs. Their modules import, besides Mathlib and the libraries this repository requires, the
modules that define these objects and their basic properties:
[`Defs.lean`](../Defs.lean), [`Cuts.lean`](../Cuts.lean), [`Section3/Scan.lean`](../Section3/Scan.lean),
[`Section3/ScanLemmas.lean`](../Section3/ScanLemmas.lean), [`Machine/`](../Machine), and the programs of
the heap in [`Programs/Code.lean`](../Programs/Code.lean). They import no result of the paper.
