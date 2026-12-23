# A priority queue: Fredman and Tarjan 1984

Michael L. Fredman and Robert E. Tarjan, "Fibonacci heaps and their uses in improved network optimization
algorithms", Journal of the ACM 34 (1987) 596–615, <https://doi.org/10.1145/28869.28874>. Reference [3] of
the paper is the version of the conference FOCS 1984. The paper uses it on p. 61: on a heap of at most
`|V|` nodes, INSERT, INCREASE and FINDMAX take constant amortized time, and DELETEMAX takes
`O(log |V|)` amortized time.

| Operation | Lean |
| --- | --- |
| an empty heap, in time linear in the number of nodes that can be created | `heapInit_spec` |
| INSERT, in constant amortized time | `heapInsert_spec` |
| INCREASE, in constant amortized time | `heapIncrease_spec` |
| FINDMAX and DELETEMAX together, in logarithmic amortized time | `heapDeleteMax_spec` |

The statements, in [`PriorityQueue.lean`](PriorityQueue.lean), are about the programs `heapInit`,
`heapInsert`, `heapIncrease` and `heapDeleteMax` of [`Programs/Code.lean`](../../Programs/Code.lean).
`IsHeap B s X κ Φ` says that the memory `s` holds a heap with the items `X` and the keys `κ`, in which at
most `B` nodes are created in all, and that `Φ` steps are saved for later operations. The logarithm is that
of `B`. An execution of CAPFOREST makes a node for each INSERT and each INCREASE, so there `B` is
`|V| + |E|`, and its time is `O(|E| + |V| log |V|)` because `|V| log (|V| + |E|)` is of that order.

## The argument

The programs implement a structure other than the Fibonacci heap, with the same bounds: the hollow heap
of Thomas Dueholm Hansen, Haim Kaplan, Robert E. Tarjan and Uri Zwick, "Hollow heaps", ACM Transactions on
Algorithms 13 (2017) 42, <https://doi.org/10.1145/3093240>, in its version with several roots. An increase
of a key moves the item to a new node and leaves a hollow node behind, which a later deletion destroys.

| Module | Contents |
| --- | --- |
| [`HollowHeap/Trees.lean`](HollowHeap/Trees.lean) | the trees, the order of the keys, and how each step keeps them |
| [`HollowHeap/Rank.lean`](HollowHeap/Rank.lean) | the ranks are at most logarithmic: at least as many nodes have the rank `r` as have the rank `r + 1` or `r + 2` |
| [`HollowHeap/Slots.lean`](HollowHeap/Slots.lean) | the roots linked during a deletion, one for each rank |
| [`HollowHeap/Heap.lean`](HollowHeap/Heap.lean) | the heap with its items and its potential |
| [`HollowHeap/DeleteMax.lean`](HollowHeap/DeleteMax.lean) | the loops of the deletion |
