module

public import Nagamochi1992.Section4.Contraction
public import Mathlib.Data.ENat.Lattice

/-! # Section 4: the procedure TESTEC -/

@[expose] public section

namespace Nagamochi1992

open Graph

variable {α β : Type*} {G : Graph α β}

open scoped Classical in
/-- The loop of TESTEC and what follows it, started with the variables `G'`, `k` and `F`:
`TestecLoop i G' k F k₁ F₁` when it can iterate `i` times and conclude with the values `k₁` and `F₁`
of `k` and `F`. -/
inductive TestecLoop : ℕ → Graph α β → ℕ∞ → Set β → ℕ∞ → Set β → Prop
  | iteration {i : ℕ} {G' : Graph α β} {k k₁ : ℕ∞} {F F₁ : Set β} {l : List α} {E : ℕ → Set β}
      {w u v : α} {e : β} (three_le : 3 ≤ V(G').ncard) (forest : Forest G' l E) (mem : w ∈ V(G'))
      (degree_eq : (G'.edgeCut {w}).ncard = minDegree G') (isLink : G'.IsLink e u v)
      (mem_forest : e ∈ E (minDegree G'))
      (rest : TestecLoop i (contract G' u v) (min k (minDegree G'))
        (if (minDegree G' : ℕ∞) < k then G'.edgeCut {w} else F) k₁ F₁) :
      TestecLoop (i + 1) G' k F k₁ F₁
  | conclusion {G' : Graph α β} {k : ℕ∞} {F : Set β} (two : V(G').ncard = 2) :
      TestecLoop 0 G' k F (min k (minDegree G')) (if (minDegree G' : ℕ∞) < k then E(G') else F)

/-- TESTEC, applied to `G`, can iterate its loop `i` times and conclude that `λ(G) = k` and that `F`
is a minimum cut. Before the loop, `k = +∞`, and `F`, which has no value yet, is given as empty. -/
def Testec (G : Graph α β) (i : ℕ) (k : ℕ∞) (F : Set β) : Prop := TestecLoop i G ⊤ ∅ k F

/-- **Section 4** (`sec4:testec`). The conclusions of TESTEC are right: `λ(G) = k` and `F` is a
minimum cut of `G`. -/
theorem Testec.correct (hG : IsMultigraph G) {i : ℕ} {k : ℕ∞} {F : Set β} (h : Testec G i k F) :
    k = edgeConnectivity G ∧ IsMinimumCut G F := by
  sorry

/-- **Proof of Theorem 4.1** (`thm:4.1.iterations`). The loop of TESTEC iterates `|V| - 2` times. -/
theorem Testec.iterations (hG : IsMultigraph G) {i : ℕ} {k : ℕ∞} {F : Set β}
    (h : Testec G i k F) : i = V(G).ncard - 2 := by
  sorry

/-- TESTEC comes to its conclusion on every connected graph. On a disconnected graph it can meet a
graph `G'` with `δ(G') = 0`, and then there is no set `E_{δ(G')}` to choose the edge from. -/
theorem exists_testec (hG : IsMultigraph G) (hc : Connected G) : ∃ i k F, Testec G i k F := by
  sorry

/-- **Section 4** (`sec4:last-node`). The edge to contract can be chosen at the last node `t` scanned
by FOREST: `E(t) ∩ E_{δ(G')} ≠ ∅`. -/
theorem inter_edgeCut_last_nonempty (hG : IsMultigraph G) {l : List α} {t : α} {E : ℕ → Set β}
    (h : Forest G (l ++ [t]) E) (hδ : 1 ≤ minDegree G) :
    (G.edgeCut {t} ∩ E (minDegree G)).Nonempty := by
  sorry

/-- **(4.8)** (`eq:4.8`). A minimum cut `F` of a connected graph splits it into two connected
components `X` and `V - X`, and `λ(x, y) = |F|` for any `x ∈ X` and `y ∈ V - X`. -/
theorem equation4_8 (hG : IsMultigraph G) (hc : Connected G) {F : Set β} (hF : IsMinimumCut G F) :
    ∃ X ⊆ V(G), X.Nonempty ∧ X ≠ V(G) ∧ F = G.edgeCut X ∧
      (∀ x ∈ X, ∀ y ∈ X, Joined (G.deleteEdges F) x y) ∧
      (∀ x ∈ V(G) \ X, ∀ y ∈ V(G) \ X, Joined (G.deleteEdges F) x y) ∧
      ∀ x ∈ X, ∀ y ∈ V(G) \ X, localConnectivity G x y = F.ncard := by
  sorry

/-- **Proof of Corollary 4.1 (1)** (`cor:4.1.1.reduction`). `λ(G) ≥ k` if and only if
`λ(G_k) ≥ k`. -/
theorem le_edgeConnectivity_iff_prefixGraph (hG : IsMultigraph G) {l : List α} {E : ℕ → Set β}
    (h : Forest G l E) (k : ℕ) :
    k ≤ edgeConnectivity G ↔ k ≤ edgeConnectivity (prefixGraph G E k) := by
  sorry

/-- **Proof of Corollary 4.1 (1)** (`cor:4.1.1.cut`). If `λ(G_k) < k`, then a minimum cut of `G_k`
is a minimum cut of `G`. -/
theorem isMinimumCut_of_prefixGraph (hG : IsMultigraph G) {l : List α} {E : ℕ → Set β}
    (h : Forest G l E) {k : ℕ} (hk : edgeConnectivity (prefixGraph G E k) < k) {F : Set β}
    (hF : IsMinimumCut (prefixGraph G E k) F) : IsMinimumCut G F := by
  sorry

end Nagamochi1992
