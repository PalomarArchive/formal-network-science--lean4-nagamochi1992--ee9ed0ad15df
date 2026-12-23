module

public import Nagamochi1992.Section5.Capforest
public import Mathlib.Data.EReal.Basic

/-! # Section 5: Lemmas 5.2 and 5.3, and the procedure MINCUT -/

@[expose] public section

namespace Nagamochi1992

open Graph

variable {α β : Type*} {G : Graph α β} {c : β → ℝ}

/-- **Lemma 5.2 (1)** (`lem:5.2.1`). `c(N) ≤ c(N')` for `N' = (G/{x, y}, c)`. -/
theorem lemma5_2_1 (hN : IsNetwork G c) (h3 : 3 ≤ V(G).ncard) {x y : α} (hx : x ∈ V(G))
    (hy : y ∈ V(G)) (hxy : x ≠ y) : minCut G c ≤ minCut (contract G x y) c := by
  sorry

/-- **Lemma 5.2 (2)** (`lem:5.2.2`). If `c(x, y; N) ≥ k`, then `c(N) ≥ k` if and only if
`c(N') ≥ k`. -/
theorem lemma5_2_2 (hN : IsNetwork G c) (h3 : 3 ≤ V(G).ncard) {x y : α} (hx : x ∈ V(G))
    (hy : y ∈ V(G)) (hxy : x ≠ y) {k : ℝ} (hk : k ≤ localMinCut G c x y) :
    k ≤ minCut G c ↔ k ≤ minCut (contract G x y) c := by
  sorry

/-- **Lemma 5.3** (`lem:5.3`). `c(N) = min {δ(N^1), δ(N^2), …, δ(N^{|V|-1})}`. -/
theorem lemma5_3 (hN : IsNetwork G c) {H : ℕ → Graph α β}
    (hH : IsNetworkContractionSequence G c H) :
    IsLeast ((fun j => minCapacityDegree (H j) c) '' Set.Icc 1 (V(G).ncard - 1)) (minCut G c) := by
  sorry

open scoped Classical in
/-- The loop of MINCUT and what follows it, started with the variables `N' = (G', c)`, `k` and `F`,
as in `TestecLoop`. -/
inductive MincutLoop (c : β → ℝ) :
    ℕ → Graph α β → EReal → Set β → EReal → Set β → Prop
  | iteration {i : ℕ} {G' : Graph α β} {k k₁ : EReal} {F F₁ : Set β} {l : List α} {q : β → ℝ}
      {w u v : α} {e : β} (three_le : 3 ≤ V(G').ncard) (capforest : Capforest G' c l q)
      (mem : w ∈ V(G')) (degree_eq : capacity c (G'.edgeCut {w}) = minCapacityDegree G' c)
      (isLink : G'.IsLink e u v) (le : minCapacityDegree G' c ≤ q e)
      (rest : MincutLoop c i (contract G' u v) (min k (minCapacityDegree G' c))
        (if (minCapacityDegree G' c : EReal) < k then G'.edgeCut {w} else F) k₁ F₁) :
      MincutLoop c (i + 1) G' k F k₁ F₁
  | conclusion {G' : Graph α β} {k : EReal} {F : Set β} (two : V(G').ncard = 2) :
      MincutLoop c 0 G' k F (min k (minCapacityDegree G' c))
        (if (minCapacityDegree G' c : EReal) < k then E(G') else F)

/-- MINCUT, applied to `(G, c)`, can iterate its loop `i` times and conclude that `c(N) = k` and that
`F` is a minimum cut of `N`. -/
def Mincut (G : Graph α β) (c : β → ℝ) (i : ℕ) (k : EReal) (F : Set β) : Prop :=
  MincutLoop c i G ⊤ ∅ k F

/-- **Section 5** (`sec5:mincut`), the validity of MINCUT: `c(N) = k` and `F` is a minimum cut
of `N`. -/
theorem Mincut.correct (hN : IsNetwork G c) {i : ℕ} {k : EReal} {F : Set β}
    (h : Mincut G c i k F) : k = minCut G c ∧ IsMinimumCapacityCut G c F := by
  sorry

/-- The loop of MINCUT iterates `|V| - 2` times. -/
theorem Mincut.iterations (hN : IsNetwork G c) {i : ℕ} {k : EReal} {F : Set β}
    (h : Mincut G c i k F) : i = V(G).ncard - 2 := by
  sorry

/-- MINCUT comes to its conclusion on every connected network. -/
theorem exists_mincut (hN : IsNetwork G c) (hc : Connected G) : ∃ i k F, Mincut G c i k F := by
  sorry

/-- The simple graph `G' = (V, E')` that replaces each nonempty set `E_uv` of parallel edges by one
edge, named by the pair of its ends. -/
def mergeParallel (G : Graph α β) : Graph α (Sym2 α) where
  vertexSet := V(G)
  IsLink e x y := e = s(x, y) ∧ G.Adj x y
  isLink_symm := fun _ _ => ⟨fun _ _ h => ⟨h.1.trans Sym2.eq_swap, h.2.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w ⟨rfl, -⟩ ⟨h, -⟩
    rcases Sym2.eq_iff.1 h with h | h
    · exact .inl h.1
    · exact .inr h.1
  left_mem_of_isLink := fun _ _ _ h => h.2.left_mem

/-- The capacity `c(e') = ∑_{e ∈ E_uv} c(e)` of the edge `e' = (u, v)` that replaces `E_uv`. -/
noncomputable def mergedCapacity (G : Graph α β) (c : β → ℝ) (z : Sym2 α) : ℝ :=
  ∑ᶠ e ∈ {e | ∃ x y, G.IsLink e x y ∧ z = s(x, y)}, c e

/-- **Section 5** (`sec5:merge`). `G'` is simple, `|E'| = p`, and a minimum cut of the network
`(G', c')` gives one of `N`: the edges whose pairs of ends it contains. -/
theorem mergeParallel_spec (hN : IsNetwork G c) :
    (mergeParallel G).Simple ∧ E(mergeParallel G).ncard = adjacentPairs G ∧
      IsNetwork (mergeParallel G) (mergedCapacity G c) ∧
      minCut (mergeParallel G) (mergedCapacity G c) = minCut G c ∧
      ∀ F, IsMinimumCapacityCut (mergeParallel G) (mergedCapacity G c) F →
        IsMinimumCapacityCut G c {e | ∃ x y, G.IsLink e x y ∧ s(x, y) ∈ F} := by
  sorry

end Nagamochi1992
