module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat

/-! # Disjoint sets and a small finite set -/

public section

namespace Set

variable {β : Type*} {E : ℕ → Set β} {F : Set β} {i : ℕ}

/-- Among `i` disjoint sets, one has no element in a set `F` of fewer than `i` elements. -/
theorem exists_disjoint_of_ncard_lt (hE : Pairwise fun i j => Disjoint (E i) (E j))
    (hF : F.Finite) (h : F.ncard < i) : ∃ j, 1 ≤ j ∧ j ≤ i ∧ Disjoint (E j) F := by
  by_contra! hne
  have hne : ∀ j, ∃ e, j ∈ Set.Icc 1 i → e ∈ E j ∧ e ∈ F := by
    intro j
    by_cases hj : j ∈ Set.Icc 1 i
    · obtain ⟨e, he⟩ := Set.not_disjoint_iff.1 (hne j hj.1 hj.2)
      exact ⟨e, fun _ => he⟩
    · have hi : 1 ≤ i := by omega
      obtain ⟨e, -⟩ := Set.not_disjoint_iff.1 (hne 1 le_rfl hi)
      exact ⟨e, fun h => absurd h hj⟩
  choose f hf using hne
  have hle : (Set.Icc 1 i).ncard ≤ F.ncard := by
    refine Set.ncard_le_ncard_of_injOn f (fun j hj => (hf j hj).2) (fun j hj j' hj' h => ?_) hF
    by_contra hjj'
    exact Set.disjoint_left.1 (hE hjj') (hf j hj).1 (h ▸ (hf j' hj').1)
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_Icc, Nat.card_Icc] at hle
  omega

end Set
