module

public import Nagamochi1992.Machine.Loops
public import Nagamochi1992.Programs.Representation

/-! # A priority queue with constant amortized time for the increase of a key

M. L. Fredman and R. E. Tarjan, *Fibonacci heaps and their uses in improved network optimization
algorithms*, J. ACM 34 (1987) 596–615 (FOCS 1984), Theorem 1: a heap can be maintained so that the
insertion of an item, the search for a best item and the improvement of a key take `O(1)` amortized
time, and the deletion of a best item takes `O(log n)` amortized time.

The programs `heapInit`, `heapInsert`, `heapIncrease` and `heapDeleteMax` implement another structure
with the same bounds, the hollow heaps of T. D. Hansen, H. Kaplan, R. E. Tarjan and U. Zwick, *Hollow
heaps*, ACM Trans. Algorithms 13 (2017), 42:1–42:27, in the version with several roots. -/

@[expose] public section

namespace Nagamochi1992.External.FredmanTarjan1984

open Programs

/-- The memory holds a heap with the items `X`, where the item `x` has the key `κ x`. At most `B` nodes
can be created, and `Φ` steps are saved for later operations. -/
def IsHeap (B : ℕ) (s : Memory) (X : Set ℕ) (κ : ℕ → ℝ) (Φ : ℕ) : Prop := sorry

variable {B Φ : ℕ} {s s' : Memory} {X : Set ℕ} {κ κ' : ℕ → ℝ}

/-- The heap depends only on the registers and arrays that represent it. -/
theorem IsHeap.congr (h : IsHeap B s X κ Φ) (hsize : s'.nat "size" = s.nat "size")
    (hroots : s'.nat "roots" = s.nat "roots")
    (harray : ∀ a ∈ ["item", "where", "sib", "kid", "rank", "slot"],
      s'.natArray a = s.natArray a)
    (hkey : s'.realArray "key" = s.realArray "key") (hκ : ∀ x ∈ X, κ' x = κ x) :
    IsHeap B s' X κ' Φ := by
  sorry

/-- A heap without items is made in time `O(B)`, for `B = N + M`. -/
theorem heapInit_spec : ∃ C : ℕ, ∀ (s : Memory) (κ : ℕ → ℝ),
    Within heapInit s (C * (s.nat "N" + s.nat "M" + 1)) fun s' =>
      IsHeap (s.nat "N" + s.nat "M") s' ∅ κ 0 ∧ s'.nat "size" = 0 := by
  sorry

/-- INSERT takes constant amortized time. -/
theorem heapInsert_spec : ∃ C : ℕ, ∀ {B Φ : ℕ} {s : Memory} {X : Set ℕ} {κ : ℕ → ℝ},
    IsHeap B s X κ Φ → s.nat "y" ∉ X → s.nat "size" < B →
      Within heapInsert s C fun s' => IsHeap B s' (insert (s.nat "y") X)
        (Function.update κ (s.nat "y") (s.realArray "r" (s.nat "y"))) (Φ + C) ∧
          s'.nat "size" = s.nat "size" + 1 := by
  sorry

/-- INCREASE takes constant amortized time. -/
theorem heapIncrease_spec : ∃ C : ℕ, ∀ {B Φ : ℕ} {s : Memory} {X : Set ℕ} {κ : ℕ → ℝ},
    IsHeap B s X κ Φ → s.nat "y" ∈ X → κ (s.nat "y") ≤ s.realArray "r" (s.nat "y") →
      s.nat "size" < B →
      Within heapIncrease s C fun s' => IsHeap B s' X
        (Function.update κ (s.nat "y") (s.realArray "r" (s.nat "y"))) (Φ + C) ∧
          s'.nat "size" = s.nat "size" + 1 := by
  sorry

/-- FINDMAX followed by DELETEMAX takes logarithmic amortized time. -/
theorem heapDeleteMax_spec : ∃ C : ℕ, ∀ {B Φ k : ℕ} {s : Memory} {X : Set ℕ} {κ : ℕ → ℝ},
    IsHeap B s X κ Φ → X.Nonempty → Φ + C * (Nat.log 2 B + 1) ≤ k →
      wp heapDeleteMax (fun s' k' => ∃ Φ', IsHeap B s' (X \ {s'.nat "x"}) κ Φ' ∧
        s'.nat "x" ∈ X ∧ (∀ y ∈ X, κ y ≤ κ (s'.nat "x")) ∧ s'.nat "size" = s.nat "size" ∧
          k + Φ' ≤ k' + Φ + C * (Nat.log 2 B + 1)) s k := by
  sorry

end Nagamochi1992.External.FredmanTarjan1984
