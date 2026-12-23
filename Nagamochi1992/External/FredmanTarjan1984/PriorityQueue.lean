module

public import Nagamochi1992.External.FredmanTarjan1984.HollowHeap.DeleteMax
public import Nagamochi1992.External.FredmanTarjan1984.HollowHeap.Heap

/-! # A priority queue with constant amortized time for the increase of a key

M. L. Fredman and R. E. Tarjan, *Fibonacci heaps and their uses in improved network optimization
algorithms*, J. ACM 34 (1987) 596–615 (FOCS 1984), Theorem 1: a heap can be maintained so that the
insertion of an item, the search for a best item and the improvement of a key take `O(1)` amortized
time, and the deletion of a best item takes `O(log n)` amortized time.

The programs `heapInit`, `heapInsert`, `heapIncrease` and `heapDeleteMax` implement another
structure, the hollow heaps of T. D. Hansen, H. Kaplan, R. E. Tarjan and U. Zwick, *Hollow heaps*,
ACM Trans. Algorithms 13 (2017), 42:1–42:27, in the version with several roots. As in that version,
the logarithm in the time of a deletion is that of the number of nodes created, which counts the
increases of keys besides the insertions; for the bound of CAPFOREST this makes no difference. The
search for a best item is part of the deletion: no pointer to it is kept between the operations.

The amortized analysis is a variant of theirs. The potential counts the roots, the hollow nodes and
the children of the hollow nodes. An increase of a key makes one hollow node, which keeps at most
two children. A deletion destroys the hollow roots and links the others until their ranks are
distinct. The ranks are at most logarithmic by a counting argument: every node of rank `r + 1` or
`r + 2` has a child of rank `r`, so that at least twice as many nodes have the rank `r` as have the
rank `r + 2`. -/

@[expose] public section

namespace Nagamochi1992.External.FredmanTarjan1984

open Programs HollowHeap Function

/-- The memory holds a heap with the items `X`, where the item `x` has the key `κ x`. At most `B`
nodes can be created, and `Φ` steps are saved for later operations. -/
def IsHeap (B : ℕ) (s : Memory) (X : Set ℕ) (κ : ℕ → ℝ) (Φ : ℕ) : Prop :=
  ∃ L T ch R, Heap B (s.nat "size") (s.nat "roots") Φ (s.natArray "item") (s.natArray "where")
    (s.natArray "sib") (s.natArray "kid") (s.natArray "rank") (s.natArray "slot")
    (s.realArray "key") X κ L T ch R

variable {B Φ : ℕ} {s s' : Memory} {X : Set ℕ} {κ κ' : ℕ → ℝ}

/-- The heap depends only on the registers and arrays that represent it. -/
theorem IsHeap.congr (h : IsHeap B s X κ Φ) (hsize : s'.nat "size" = s.nat "size")
    (hroots : s'.nat "roots" = s.nat "roots")
    (harray : ∀ a ∈ ["item", "where", "sib", "kid", "rank", "slot"],
      s'.natArray a = s.natArray a)
    (hkey : s'.realArray "key" = s.realArray "key") (hκ : ∀ x ∈ X, κ' x = κ x) :
    IsHeap B s' X κ' Φ := by
  obtain ⟨L, T, ch, R, h⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at harray
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := harray
  refine ⟨L, T, ch, R, ?_⟩
  rw [hsize, hroots, h₁, h₂, h₃, h₄, h₅, h₆, hkey]
  refine { h with of_item := fun ν hν y hy => ?_ }
  obtain ⟨h₁, h₂, h₃⟩ := h.of_item ν hν y hy
  exact ⟨h₁, h₂, h₃.trans (hκ y h₁).symm⟩

/-- A heap without items is made in time `O(B)`, for `B = N + M`. -/
theorem heapInit_spec : ∃ C : ℕ, ∀ (s : Memory) (κ : ℕ → ℝ),
    Within heapInit s (C * (s.nat "N" + s.nat "M" + 1)) fun s' =>
      IsHeap (s.nat "N" + s.nat "M") s' ∅ κ 0 ∧ s'.nat "size" = 0 := by
  refine ⟨20, fun s κ => Within.of_wp ?_⟩
  rw [heapInit]
  simp only [wp_seq, wp_setNat]
  refine ⟨by omega, by omega, Within.wp (Within.forLt (N := s.nat "N") (c := 1)
    (fun j s' => s'.nat "size" = 0 ∧ s'.nat "roots" = 0 ∧ s'.nat "M" = s.nat "M" ∧
      ∀ i < j, s'.natArray "slot" i = 0) (by decide) (by simp) (by simp) ?_) (by omega) ?_⟩
  · rintro j s₁ - hj hN ⟨h₁, h₂, h₃, h₄⟩
    refine Within.of_wp ?_
    rw [wp_setNatArray]
    refine ⟨le_rfl, by simpa using hj, by simpa using hN, by simpa using h₁, by simpa using h₂,
      by simpa using h₃, fun i hi => ?_⟩
    obtain hi | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi
    · simp [hj, update_apply, h₄ i hi]
    · simp [hj]
  · rintro s₁ k₁ ⟨⟨h₁, h₂, h₃, h₄⟩, -, hj⟩ - hk₁
    simp only [wp_seq, wp_setNat]
    refine ⟨by omega, wp_loop (fun s' k' => s'.nat "size" = 0 ∧ s'.nat "roots" = 0 ∧
      s'.nat "M" = s.nat "M" ∧ s'.nat "j" = s.nat "N" + s'.nat "i" ∧
      s'.nat "i" ≤ s.nat "M" + 1 ∧ (∀ i < s'.nat "j", s'.natArray "slot" i = 0) ∧
      4 * (s.nat "M" + 1 - s'.nat "i") + 1 ≤ k') ?_ ?_⟩
    · simp only [Memory.nat_setNat, Memory.natArray_setNat]
      simp only [NatExpr.eval, reduceIte, String.reduceEq]
      exact ⟨h₁, h₂, h₃, hj, Nat.zero_le _, by rwa [hj], by omega⟩
    · rintro s₂ k₂ ⟨h₁, h₂, h₃, h₄, h₅, h₆, hk₂⟩
      refine ⟨by omega, fun hb => ?_, fun hb => ?_⟩
      · have hb : s₂.nat "i" < s.nat "M" + 1 := by simpa [h₃] using hb
        simp only [wp_seq, wp_setNat, wp_setNatArray]
        refine ⟨by omega, by omega, by omega, by simpa using h₁, by simpa using h₂,
          by simpa using h₃, by simp [h₄, add_assoc], by simpa using hb, ?_, by simp; omega⟩
        simp only [Memory.nat_setNat, Memory.natArray_setNat, Memory.natArray_setNatArray]
        simp only [NatExpr.eval, reduceIte, String.reduceEq, Memory.nat_setNatArray]
        intro i hi
        obtain hi | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi
        · rw [update_of_ne (by omega), h₆ i hi]
        · simp
      · have hb : ¬ s₂.nat "i" < s.nat "M" + 1 := by simpa [h₃] using hb
        refine ⟨⟨∅, ∅, fun _ => [], [], ?_⟩, h₁⟩
        exact
          { trees := .empty ..
            chain := h₂
            nodup := List.nodup_nil
            mem_iff := by simp
            lt_size := by simp
            size_le := by simp [h₁]
            of_item := by simp
            of_mem := by simp
            slot_eq := fun i hi => h₆ i (by omega)
            potential := by simp [hollowCost] }

/-- **[3, Theorem 1]** (`heap:insert`). INSERT takes constant amortized time. -/
theorem heapInsert_spec : ∃ C : ℕ, ∀ {B Φ : ℕ} {s : Memory} {X : Set ℕ} {κ : ℕ → ℝ},
    IsHeap B s X κ Φ → s.nat "y" ∉ X → s.nat "size" < B →
      Within heapInsert s C fun s' => IsHeap B s' (insert (s.nat "y") X)
        (Function.update κ (s.nat "y") (s.realArray "r" (s.nat "y"))) (Φ + C) ∧
          s'.nat "size" = s.nat "size" + 1 := by
  refine ⟨18, ?_⟩
  rintro B Φ s X κ ⟨L, T, ch, R, h⟩ hy hsize
  refine Within.of_wp ?_
  rw [heapInsert, heapNode]
  simp only [wp_seq, wp_setNat, wp_setNatArray, wp_setRealArray]
  have h' := h.insertItem hsize hy (s.realArray "r" (s.nat "y"))
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    ⟨_, _, _, _, by simpa using h'⟩, by simp⟩

/-- **[3, Theorem 1]** (`heap:increase`). INCREASE takes constant amortized time. -/
theorem heapIncrease_spec : ∃ C : ℕ, ∀ {B Φ : ℕ} {s : Memory} {X : Set ℕ} {κ : ℕ → ℝ},
    IsHeap B s X κ Φ → s.nat "y" ∈ X → κ (s.nat "y") ≤ s.realArray "r" (s.nat "y") →
      s.nat "size" < B →
      Within heapIncrease s C fun s' => IsHeap B s' X
        (Function.update κ (s.nat "y") (s.realArray "r" (s.nat "y"))) (Φ + C) ∧
          s'.nat "size" = s.nat "size" + 1 := by
  refine ⟨87, ?_⟩
  rintro B Φ s X κ ⟨L, T, ch, R, h⟩ hy hk hsize
  refine Within.of_wp ?_
  rw [heapIncrease, heapNode]
  simp only [wp_seq, wp_setNat, wp_setNatArray, wp_setRealArray, wp_cond]
  refine ⟨by omega, by omega, by omega, fun hb => ?_, fun hb => ?_⟩
  · have hb : 1 < s.natArray "rank" (s.natArray "where" (s.nat "y")) := by simpa using hb
    obtain ⟨L', T', ch', R', h'⟩ := h.increase_of_two_le_rank hsize hy hb hk rfl
    have hne : s.natArray "where" (s.nat "y") ≠ s.nat "size" :=
      ne_of_mem_of_not_mem (h.of_mem _ hy).1 h.size_notMem
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, ⟨L', T', ch', R', ?_⟩, by simp⟩
    simpa [hne] using h'
  · have hb : s.natArray "rank" (s.natArray "where" (s.nat "y")) ≤ 1 := by simpa using hb
    obtain ⟨L', T', ch', R', h'⟩ :=
      h.increase_of_rank_le_one hsize hy hb (s.realArray "r" (s.nat "y"))
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      ⟨L', T', ch', R', ?_⟩, by simp⟩
    simpa using h'

/-- **[3, Theorem 1]** (`heap:delete-max`). FINDMAX followed by DELETEMAX takes logarithmic
amortized time. -/
theorem heapDeleteMax_spec : ∃ C : ℕ, ∀ {B Φ k : ℕ} {s : Memory} {X : Set ℕ} {κ : ℕ → ℝ},
    IsHeap B s X κ Φ → X.Nonempty → Φ + C * (Nat.log 2 B + 1) ≤ k →
      wp heapDeleteMax (fun s' k' => ∃ Φ', IsHeap B s' (X \ {s'.nat "x"}) κ Φ' ∧
        s'.nat "x" ∈ X ∧ (∀ y ∈ X, κ y ≤ κ (s'.nat "x")) ∧ s'.nat "size" = s.nat "size" ∧
          k + Φ' ≤ k' + Φ + C * (Nat.log 2 B + 1)) s k := by
  refine ⟨92, ?_⟩
  rintro B Φ k s X κ ⟨L, T, ch, R, h⟩ ⟨y, hy⟩ hk
  have hΦ := h.potential
  obtain ⟨D, hD⟩ : ∃ D, D + 18 * R.length + 23 * hollowCost (s.natArray "item") L ch +
      10 * (2 * Nat.log 2 B + 2) + 10 = k := ⟨k - (18 * R.length +
        23 * hollowCost (s.natArray "item") L ch + 10 * (2 * Nat.log 2 B + 2) + 10), by omega⟩
  rw [heapDeleteMax]
  simp only [wp_seq, wp_setNat]
  refine ⟨by omega, by omega, wp_call (heapRoots_wp (B := B) (L := L) (T := T) (ch := ch) (P := R)
    (Z := ∅) (H := hollowCost (s.natArray "item") L ch)
    (D := D + 10 * (2 * Nat.log 2 B + 2) + 7) ?_ (by simpa using fun t => (h.mem_iff t).symm)
    (by rw [Finset.card_empty]; omega)) ?_⟩
  · have h' : Work B 0 (s.nat "roots") (s.natArray "item") (s.natArray "sib") (s.natArray "kid")
        (s.natArray "rank") (s.natArray "slot") (s.realArray "key") L T ch R ∅
        (hollowCost (s.natArray "item") L ch) :=
      ⟨h.trees, .empty B _ _ h.slot_eq, h.chain, h.nodup, by simp, h.card_le, rfl⟩
    simpa [WorkIn] using h'
  -- the hollow roots have been destroyed, and the others linked
  rintro s₁ k₁ ⟨L₁, T₁, ch₁, Z, H, hw, hT₁, hsub, hful, hk₁⟩ hf₁
  have hitem₁ := hf₁.natArray "item" (by decide)
  have hloc₁ := hf₁.natArray "where" (by decide)
  have hkey₁ := hf₁.realArray "key" (by decide)
  have hsize₁ := hf₁.nat "size" (by decide)
  simp only [Memory.nat_setNat, Memory.natArray_setNat, Memory.realArray_setNat, reduceIte,
    String.reduceEq] at hitem₁ hloc₁ hkey₁ hsize₁ hful
  have hhigh := hw.slots.high_le_log
  have hZ := hw.slots.card_le
  rw [wp_seq]
  refine wp_call (heapCollect_wp (D := D + 23 * H + 10 * Z.card + 3) hw hT₁ (by omega)) ?_
  -- the processed roots are the roots of the heap
  rintro s₂ k₂ ⟨R₂, hR₂, hmem, hchain, hsib, hslot, hbest, hk₂⟩ hf₂
  have hitem₂ := (hf₂.natArray "item" (by decide)).trans hitem₁
  have hloc₂ := (hf₂.natArray "where" (by decide)).trans hloc₁
  have hkey₂ := (hf₂.realArray "key" (by decide)).trans hkey₁
  have hsize₂ := (hf₂.nat "size" (by decide)).trans hsize₁
  have hkid₂ := hf₂.natArray "kid" (by decide)
  have hrank₂ := hf₂.natArray "rank" (by decide)
  have hitemL : ∀ z ∈ X, s.natArray "where" z ∈ L₁ := fun z hz =>
    hful _ (h.of_mem z hz).1 (by rw [(h.of_mem z hz).2]; omega)
  obtain ⟨t, ht, -⟩ := hw.trees.exists_root_key_le (hitemL y hy)
  obtain ⟨b, hb, hbb, hbk⟩ := hbest ⟨t, ht⟩
  have hbL := hw.trees.root_mem b hb
  obtain ⟨x, hx⟩ : ∃ x, s.natArray "item" b = x + 1 :=
    Nat.exists_eq_succ_of_ne_zero (hitem₁ ▸ hw.slots.full b ((hT₁ b).1 hb))
  obtain ⟨hxX, -, hbx⟩ := h.of_item b (hsub hbL) x hx
  have hcard : R₂.length ≤ Z.card := by
    rw [← List.toFinset_card_of_nodup hR₂]
    exact Finset.card_le_card fun t ht => (hT₁ t).1 ((hmem t).1 (List.mem_toFinset.1 ht))
  have hrank := hw.trees.rank_le_log hbL
  have hlog := Nat.log_mono_right (b := 2) hw.card_le
  have hcost := hw.cost
  have htrees := hw.trees.congr_sib hsib
  rw [hitem₁] at htrees hcost
  rw [hkey₁] at htrees hbk
  have h' := h.removeItem htrees hsub hful hchain hR₂ hmem hslot hbL hx le_rfl
  rw [hcost] at h'
  simp only [wp_seq, wp_setNat, wp_setNatArray]
  refine ⟨by omega, by omega, by omega,
    18 * R₂.length + 23 * (H + (s₁.natArray "rank" b + 1)), ⟨L₁, T₁, ch₁, R₂, ?_⟩, ?_⟩
  · simpa [hbb, hitem₂, hx, hloc₂, hkey₂, hsize₂, hkid₂, hrank₂] using h'
  · have hxe : (s₂.natArray "item" b) - 1 = x := by rw [hitem₂, hx, Nat.add_sub_cancel]
    refine ⟨by simpa [hbb, hxe] using hxX, fun z hz => ?_, by simpa using hsize₂, by omega⟩
    obtain ⟨t, ht, hle⟩ := hw.trees.exists_root_key_le (hitemL z hz)
    rw [hkey₁, (h.of_item _ (h.of_mem z hz).1 z (h.of_mem z hz).2).2.2] at hle
    simpa [hbb, hxe, hbx] using hle.trans (hbk t ht)

end Nagamochi1992.External.FredmanTarjan1984
