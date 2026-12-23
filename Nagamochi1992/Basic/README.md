# General mathematics

Lemmas that say nothing about network science, filed by field as Mathlib files them
(`Combinatorics/`, `Probability/`, … in `Nagamochi1992/Basic/`) and named as Mathlib would name
them, so that they can be contributed to Mathlib. They import only Mathlib.

| Module | Contents |
| --- | --- |
| [`Combinatorics/Graph/EdgeCut.lean`](Combinatorics/Graph/EdgeCut.lean) | the edge cuts of a multigraph after some edges are deleted, and of a set with elements that are not vertices |
| [`Data/List/Basic.lean`](Data/List/Basic.lean) | the decompositions of a list around an element, and the list of the first values of a function |
| [`Data/Set/Card.lean`](Data/Set/Card.lean) | among `i` disjoint sets, one misses a given set of fewer than `i` elements |

Before adding one, search Mathlib and lean4-netsci (`NetworkScience/ForMathlib/`): a lemma that a
second repository of the collection needs moves up the tree, to the lowest hub above both
(lean4-netsci, docs/CONVENTIONS.md, Section 4).
