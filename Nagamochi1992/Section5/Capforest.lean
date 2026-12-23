module

public import Nagamochi1992.Section5.Network

/-! # Section 5: the procedure CAPFOREST, Lemma 5.1, and Lemma A of the Appendix -/

@[expose] public section

namespace Nagamochi1992

open Graph

variable {α β : Type*} {G : Graph α β} {c : β → ℝ}

/-- CAPFOREST can always be carried out: it goes on until every node is scanned. -/
theorem exists_capforest (hN : IsNetwork G c) : ∃ l q, Capforest G c l q := by
  sorry

/-- FOREST is CAPFOREST with unit capacities, where `q(e)` is the index of the set `E_i` that `e`
belongs to. -/
theorem forest_iff_capforest_one (hG : IsMultigraph G) (l : List α) (q : β → ℕ)
    (hq : ∀ e, e ∉ E(G) → q e = 0) :
    Forest G l (fun i => {e ∈ E(G) | q e = i}) ↔ Capforest G (fun _ => 1) l (fun e => q e) := by
  sorry

/-- **Section 5** (`sec5:partition`). For a network with integer capacities, the sets `E'_i` of the
edges of `G(N)` such that `e^1 ∈ E'_{q(e) - c(e) + 1}, …, e^{c(e)} ∈ E'_{q(e)}` are the partition
obtained by FOREST when it is applied to `G(N)` under the same node order. -/
theorem forest_expand (hG : IsMultigraph G) {c : β → ℕ} (hc : ∀ e ∈ E(G), 0 < c e) {l : List α}
    {q : β → ℝ} (h : Capforest G (fun e => c e) l q) :
    Forest (expand G c) l
      (fun i => {e ∈ E(expand G c) | (i : ℝ) = q e.1 - c e.1 + (e.2 + 1)}) := by
  sorry

/-- **Proof of Lemma 5.1 (1)** (`lem:5.1.last`). `max {q(e) | e ∈ E(t)} = ∑_{e ∈ E(t)} c(e)` for the
last node `t` scanned by CAPFOREST. The maximum exists when `E(t) ≠ ∅`. -/
theorem isGreatest_last (hN : IsNetwork G c) {l : List α} {t : α} {q : β → ℝ}
    (h : Capforest G c (l ++ [t]) q) (ht : (G.edgeCut {t}).Nonempty) :
    IsGreatest (q '' G.edgeCut {t}) (capacity c (G.edgeCut {t})) := by
  sorry

/-- **Lemma 5.1 (1)** (`lem:5.1.1`), with its display **(5.1)** (`eq:5.1`). There exists an edge
`e ∈ E` with `q(e) ≥ δ(N)`. The statement supposes that `G` has an edge. -/
theorem lemma5_1_1 (hN : IsNetwork G c) (hE : E(G).Nonempty) {l : List α} {q : β → ℝ}
    (h : Capforest G c l q) : ∃ e ∈ E(G), minCapacityDegree G c ≤ q e := by
  sorry

/-- **Lemma A** (`lem:A`). For any `α > 0` there is a rational capacity vector `c'` that satisfies
**(5.4)** (`eq:5.4`), `c(e) < c'(e) < c(e) + α`, and **(5.5)** (`eq:5.5`): CAPFOREST can scan the
nodes of `(G, c')` in the same order as those of `(G, c)`. -/
theorem lemmaA (hN : IsNetwork G c) {l : List α} {q : β → ℝ} (h : Capforest G c l q) {a : ℝ}
    (ha : 0 < a) :
    ∃ c' : β → ℚ, (∀ e ∈ E(G), c e < c' e ∧ (c' e : ℝ) < c e + a) ∧
      ∃ q', Capforest G (fun e => c' e) l q' := by
  sorry

/-- **(5.6)** (`eq:5.6`). If `c(e) < c'(e)` for all the edges, and CAPFOREST scans the nodes of the
two networks in the same order, then `q(e) < q'(e)`, provided that it also scans the edges between
each pair of nodes in the same order: this is a choice of `q'` for the given `q`. -/
theorem equation5_6 (hN : IsNetwork G c) {c' : β → ℝ} (hc : ∀ e ∈ E(G), c e < c' e) {l : List α}
    {q q₀ : β → ℝ} (h : Capforest G c l q) (h' : Capforest G c' l q₀) :
    ∃ q', Capforest G c' l q' ∧ ∀ e ∈ E(G), q e < q' e := by
  sorry

/-- **Lemma 5.1 (2)** (`lem:5.1.2`), with its display **(5.2)** (`eq:5.2`). `f(u, v; N) ≥ q(e)` for
any `e = (u, v) ∈ E`. -/
theorem lemma5_1_2 (hN : IsNetwork G c) {l : List α} {q : β → ℝ} (h : Capforest G c l q) {e : β}
    {u v : α} (huv : G.IsLink e u v) : q e ≤ maxFlow G c u v := by
  sorry

end Nagamochi1992
