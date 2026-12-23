module

public import Nagamochi1992.External.FredmanTarjan1984.HollowHeap.Trees
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The ranks and the hollow nodes of a hollow heap

The ranks of the nodes are at most logarithmic in the number of nodes. Hansen, Kaplan, Tarjan and
Zwick, *Hollow heaps*, bound from below the number of the descendants of a node by its rank. The
proof here counts the nodes of each rank: a node of rank `r + 1` and a node of rank `r + 2` both
have a child of rank `r`, and different nodes have different children. Hence at least as many nodes
have the rank `r` as have the rank `r + 1` or `r + 2`, and in particular at least twice as many as
have the rank `r + 2`.

The module also defines the part of the potential that the hollow nodes contribute. -/

@[expose] public section

namespace Nagamochi1992.External.FredmanTarjan1984.HollowHeap

open Function

variable {item sib kid rank item' : ℕ → ℕ} {key : ℕ → ℝ} {L T : Finset ℕ}
  {ch ch' : ℕ → List ℕ} {ν μ n c : ℕ}

/-- The number of nodes of rank `r`. -/
def countRank (rank : ℕ → ℕ) (L : Finset ℕ) (r : ℕ) : ℕ := (L.filter fun ν => rank ν = r).card

namespace Trees

/-- Different nodes have different children, so that a rank which some child of each node of `S` has
is the rank of at least `|S|` nodes. -/
theorem card_le_countRank (h : Trees item sib kid rank key L T ch) {S : Finset ℕ} (hS : S ⊆ L)
    {r : ℕ} (hr : ∀ ν ∈ S, ∃ c ∈ ch ν, rank c = r) : S.card ≤ countRank rank L r := by
  choose! g hg hgr using hr
  refine Finset.card_le_card_of_injOn g (fun ν hν => ?_) fun ν hν ν' hν' e => ?_
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨h.child_mem ν (hS hν) _ (hg ν hν), hgr ν hν⟩
  · exact h.parent_unique ν (hS hν) ν' (hS hν') (g ν) (hg ν hν) (by rw [e]; exact hg ν' hν')

theorem countRank_succ_le (h : Trees item sib kid rank key L T ch) (r : ℕ) :
    countRank rank L (r + 1) ≤ countRank rank L r := by
  refine h.card_le_countRank (Finset.filter_subset ..) fun ν hν => ?_
  rw [Finset.mem_filter] at hν
  exact h.exists_child hν.1 hν.2

theorem countRank_add_le (h : Trees item sib kid rank key L T ch) (r : ℕ) :
    countRank rank L (r + 1) + countRank rank L (r + 2) ≤ countRank rank L r := by
  rw [countRank, countRank, ← Finset.card_union_of_disjoint]
  · refine h.card_le_countRank (Finset.union_subset (Finset.filter_subset ..)
      (Finset.filter_subset ..)) fun ν hν => ?_
    simp only [Finset.mem_union, Finset.mem_filter] at hν
    obtain hν | hν := hν
    · exact h.exists_child hν.1 hν.2
    · exact h.exists_child_two hν.1 hν.2
  · refine Finset.disjoint_filter.2 fun ν _ h₁ h₂ => ?_
    omega

theorem two_pow_mul_countRank_le (h : Trees item sib kid rank key L T ch) (i r : ℕ) :
    2 ^ i * countRank rank L (r + 2 * i) ≤ countRank rank L r := by
  induction i generalizing r with
  | zero => simp
  | succ i ih =>
    have h₁ := ih (r + 2)
    have h₂ := h.countRank_add_le r
    have h₃ := h.countRank_succ_le (r + 1)
    rw [show r + 2 * (i + 1) = r + 2 + 2 * i by ring, pow_succ]
    lia

theorem countRank_pos (hν : ν ∈ L) : 0 < countRank rank L (rank ν) :=
  Finset.card_pos.2 ⟨ν, by simp [hν]⟩

/-- A node has a rank less than the number of nodes. -/
theorem rank_lt_card (h : Trees item sib kid rank key L T ch) (hν : ν ∈ L) : rank ν < L.card := by
  have hpos : ∀ i r, 0 < countRank rank L (r + i) → 0 < countRank rank L r := by
    intro i
    induction i with
    | zero => exact fun _ => id
    | succ i ih => exact fun r hr => ih r (hr.trans_le (h.countRank_succ_le (r + i)))
  have hsub : Finset.range (rank ν + 1) ⊆ L.image rank := by
    intro r hr
    rw [Finset.mem_range] at hr
    have := hpos (rank ν - r) r (by rw [Nat.add_sub_cancel' (by omega)]; exact countRank_pos hν)
    obtain ⟨μ, hμ⟩ := Finset.card_pos.1 this
    rw [Finset.mem_filter] at hμ
    exact Finset.mem_image.2 ⟨μ, hμ⟩
  have := (Finset.card_le_card hsub).trans Finset.card_image_le
  rwa [Finset.card_range] at this

/-- The rank of a node is at most logarithmic in the number of nodes. -/
theorem rank_le_log (h : Trees item sib kid rank key L T ch) (hν : ν ∈ L) :
    rank ν ≤ 2 * Nat.log 2 L.card + 1 := by
  have h₁ := h.two_pow_mul_countRank_le (rank ν / 2) (rank ν % 2)
  rw [Nat.mod_add_div] at h₁
  have h₂ : 2 ^ (rank ν / 2) ≤ L.card :=
    calc 2 ^ (rank ν / 2) ≤ 2 ^ (rank ν / 2) * countRank rank L (rank ν) :=
          Nat.le_mul_of_pos_right _ (countRank_pos hν)
      _ ≤ countRank rank L (rank ν % 2) := h₁
      _ ≤ L.card := Finset.card_filter_le ..
  have h₃ := Nat.le_log_of_pow_le (by norm_num) h₂
  omega

/-- By the heap order, the key of a node is at most the key of some root. -/
theorem exists_root_key_le (h : Trees item sib kid rank key L T ch) (hν : ν ∈ L) :
    ∃ t ∈ T, key ν ≤ key t := by
  induction hd : L.card - rank ν using Nat.strong_induction_on generalizing ν with
  | _ d ih =>
    by_cases hT : ν ∈ T
    · exact ⟨ν, hT, le_rfl⟩
    · obtain ⟨μ, hμ, hνμ⟩ := h.exists_parent ν hν hT
      have h₁ := h.rank_lt hμ hνμ
      have h₂ := h.rank_lt_card hμ
      obtain ⟨t, ht, hle⟩ := ih _ (by omega) hμ rfl
      exact ⟨t, ht, (h.key_le μ hμ ν hνμ).trans hle⟩

end Trees

/-! ### The hollow nodes -/

/-- The number of hollow nodes, each counted with its children: what is saved for the time when the
hollow nodes are destroyed. -/
def hollowCost (item : ℕ → ℕ) (L : Finset ℕ) (ch : ℕ → List ℕ) : ℕ :=
  ∑ ν ∈ L, if item ν = 0 then (ch ν).length + 1 else 0

theorem hollowCost_congr (hitem : ∀ ν ∈ L, item' ν = item ν)
    (hch : ∀ ν ∈ L, item ν = 0 → ch' ν = ch ν) :
    hollowCost item' L ch' = hollowCost item L ch := by
  refine Finset.sum_congr rfl fun ν hν => ?_
  rw [hitem ν hν]
  split_ifs with h
  · rw [hch ν hν h]
  · rfl

theorem hollowCost_insert (hn : n ∉ L) (hitem : item n ≠ 0) :
    hollowCost item (insert n L) ch = hollowCost item L ch := by
  rw [hollowCost, Finset.sum_insert hn, ite_eq_right hitem, zero_add, hollowCost]

theorem hollowCost_erase (hν : ν ∈ L) (hitem : item ν = 0) :
    hollowCost item (L.erase ν) ch + ((ch ν).length + 1) = hollowCost item L ch := by
  rw [hollowCost, hollowCost, ← Finset.sum_erase_add _ _ hν, ite_eq_left hitem]

/-- A full node that becomes hollow adds itself and its children to the cost. -/
theorem hollowCost_setHollow (hν : ν ∈ L) (hitem : item ν ≠ 0) (hitem' : item' ν = 0)
    (ho : ∀ ξ ∈ L, ξ ≠ ν → item' ξ = item ξ) (hch : ∀ ξ ∈ L, ξ ≠ ν → ch' ξ = ch ξ) :
    hollowCost item' L ch' = hollowCost item L ch + ((ch' ν).length + 1) := by
  rw [hollowCost, hollowCost, ← Finset.sum_erase_add _ _ hν, ← Finset.sum_erase_add _ _ hν,
    ite_eq_left hitem', ite_eq_right hitem, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun ξ hξ => ?_
  rw [Finset.mem_erase] at hξ
  rw [ho ξ hξ.2 hξ.1, hch ξ hξ.2 hξ.1]

end Nagamochi1992.External.FredmanTarjan1984.HollowHeap
