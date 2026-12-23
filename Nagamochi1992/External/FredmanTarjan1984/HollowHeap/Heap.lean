module

public import Nagamochi1992.External.FredmanTarjan1984.HollowHeap.Rank

/-! # The items of a hollow heap

The items of a hollow heap are those of its full nodes. This module describes the whole heap by
functions on the natural numbers, with the potential of the amortized analysis, and gives the
effect of the insertion of an item and of the increase of a key (Hansen, Kaplan, Tarjan and Zwick,
*Hollow heaps*), and of the removal of an item from a root. -/

@[expose] public section

namespace Nagamochi1992.External.FredmanTarjan1984.HollowHeap

open Programs Function

/-- A hollow heap with the items `X`, where the item `y` has the key `κ y` and is at the node
`loc y`. The nodes `L` are among the first `size` numbers, and `R` lists the roots `T`. The
potential of the heap, `18` for each root and `23` for each hollow node and each child of a hollow
node, is at most `Φ`. -/
structure Heap (B size roots Φ : ℕ) (item loc sib kid rank slot : ℕ → ℕ) (key : ℕ → ℝ) (X : Set ℕ)
    (κ : ℕ → ℝ) (L T : Finset ℕ) (ch : ℕ → List ℕ) (R : List ℕ) : Prop where
  trees : Trees item sib kid rank key L T ch
  chain : Chain sib roots R
  nodup : R.Nodup
  mem_iff : ∀ t, t ∈ R ↔ t ∈ T
  lt_size : ∀ ν ∈ L, ν < size
  size_le : size ≤ B
  of_item : ∀ ν ∈ L, ∀ y, item ν = y + 1 → y ∈ X ∧ loc y = ν ∧ key ν = κ y
  of_mem : ∀ y ∈ X, loc y ∈ L ∧ item (loc y) = y + 1
  slot_eq : ∀ i ≤ B, slot i = 0
  potential : 18 * R.length + 23 * hollowCost item L ch ≤ Φ

variable {B size roots Φ : ℕ} {item loc sib kid rank slot item' sib' kid' rank' : ℕ → ℕ}
  {key key' : ℕ → ℝ} {X : Set ℕ} {κ : ℕ → ℝ} {L T : Finset ℕ} {ch ch' : ℕ → List ℕ} {R : List ℕ}
  {y c : ℕ} {k : ℝ}

namespace Heap

theorem card_le (h : Heap B size roots Φ item loc sib kid rank slot key X κ L T ch R) :
    L.card ≤ B := by
  refine le_trans ?_ h.size_le
  rw [← Finset.card_range size]
  exact Finset.card_le_card fun ν hν => Finset.mem_range.2 (h.lt_size ν hν)

theorem size_notMem (h : Heap B size roots Φ item loc sib kid rank slot key X κ L T ch R) :
    size ∉ L := fun hs => (h.lt_size _ hs).false

/-- The item `y` moves from its node, if it has one, to a new root. -/
theorem addNode (h : Heap B size roots Φ item loc sib kid rank slot key X κ L T ch R)
    (hsize : size < B)
    (ht : Trees item' sib' kid' rank' key' (insert size L) (insert size T) ch')
    (hsib : ∀ t ∈ T, sib' t = sib t) (hsibn : sib' size = roots) (hitemn : item' size = y + 1)
    (hkeyn : key' size = k) (hitem : ∀ ν ∈ L, item' ν = if item ν = y + 1 then 0 else item ν)
    (hkey : ∀ ν ∈ L, key' ν = key ν) (hcost : hollowCost item' L ch' ≤ hollowCost item L ch + c) :
    Heap B (size + 1) (size + 1) (Φ + (18 + 23 * c)) item' (update loc y size) sib' kid' rank' slot
      key' (insert y X) (update κ y k) (insert size L) (insert size T) ch' (size :: R) where
  trees := ht
  chain := by
    refine ⟨rfl, ?_⟩
    rw [hsibn]
    exact Chain.congr h.chain fun t ht => hsib t ((h.mem_iff t).1 ht)
  nodup := List.nodup_cons.2
    ⟨fun hs => h.size_notMem (h.trees.root_mem _ ((h.mem_iff _).1 hs)), h.nodup⟩
  mem_iff t := by rw [List.mem_cons, Finset.mem_insert, h.mem_iff]
  lt_size := by
    simp only [Finset.mem_insert, forall_eq_or_imp]
    exact ⟨Nat.lt_succ_self _, fun ν hν => (h.lt_size ν hν).trans (Nat.lt_succ_self _)⟩
  size_le := hsize
  of_item := by
    simp only [Finset.mem_insert, forall_eq_or_imp, hitemn, Nat.add_right_cancel_iff]
    refine ⟨by simp [hkeyn], fun ν hν z hz => ?_⟩
    rw [hitem ν hν] at hz
    split_ifs at hz with e
    obtain ⟨h₁, h₂, h₃⟩ := h.of_item ν hν z hz
    have hzy : z ≠ y := fun e' => e (by rw [hz, e'])
    rw [update_of_ne hzy, update_of_ne hzy, hkey ν hν]
    exact ⟨Set.mem_insert_of_mem _ h₁, h₂, h₃⟩
  of_mem z hz := by
    by_cases hzy : z = y
    · subst hzy
      simp [hitemn]
    · obtain ⟨h₁, h₂⟩ := h.of_mem z (hz.resolve_left hzy)
      rw [update_of_ne hzy, hitem _ h₁, h₂, ite_eq_right (by omega)]
      exact ⟨Finset.mem_insert_of_mem h₁, rfl⟩
  slot_eq := h.slot_eq
  potential := by
    have := h.potential
    rw [hollowCost_insert h.size_notMem (by omega), List.length_cons]
    omega

/-- INSERT. -/
theorem insertItem (h : Heap B size roots Φ item loc sib kid rank slot key X κ L T ch R)
    (hsize : size < B) (hy : y ∉ X) (k : ℝ) :
    Heap B (size + 1) (size + 1) (Φ + 18) (update item size (y + 1)) (update loc y size)
      (update sib size roots) (update kid size 0) (update rank size 0) slot (update key size k)
      (insert y X) (update κ y k) (insert size L) (insert size T) (update ch size [])
      (size :: R) := by
  have hL : ∀ ν ∈ L, ν ≠ size := fun ν hν => ne_of_mem_of_not_mem hν h.size_notMem
  have hitem : ∀ ν ∈ L, update item size (y + 1) ν = item ν := fun ν hν =>
    update_of_ne (hL ν hν) ..
  have hch : ∀ ν ∈ L, update ch size [] ν = ch ν := fun ν hν => update_of_ne (hL ν hν) ..
  refine h.addNode (c := 0) hsize ?_ (fun t ht => update_of_ne (hL t (h.trees.root_mem t ht)) ..)
    (update_self ..) (update_self ..) (update_self ..) (fun ν hν => ?_)
    (fun ν hν => update_of_ne (hL ν hν) ..) (hollowCost_congr hitem fun ν hν _ => hch ν hν).le
  · exact (h.trees.congr hitem (fun ν hν _ => update_of_ne (hL ν hν) ..)
      (fun ν hν => update_of_ne (hL ν hν) ..) (fun ν hν => update_of_ne (hL ν hν) ..)
      (fun ν hν => update_of_ne (hL ν hν) ..) hch).insertLeaf h.size_notMem (update_self ..)
      (update_self ..) (update_self ..)
  · rw [hitem ν hν, ite_eq_right fun e => hy (h.of_item ν hν y e).1]

theorem item_eq_iff (h : Heap B size roots Φ item loc sib kid rank slot key X κ L T ch R)
    (hy : y ∈ X) {ν : ℕ} (hν : ν ∈ L) : item ν = y + 1 ↔ ν = loc y :=
  ⟨fun e => (h.of_item ν hν y e).2.1.symm, fun e => e ▸ (h.of_mem y hy).2⟩

/-- INCREASE, when the node of the item has rank at most one: this node keeps its children. -/
theorem increase_of_rank_le_one
    (h : Heap B size roots Φ item loc sib kid rank slot key X κ L T ch R) (hsize : size < B)
    (hy : y ∈ X) (hrank : rank (loc y) ≤ 1) (k : ℝ) :
    ∃ L' T' ch' R', Heap B (size + 1) (size + 1) (Φ + 87)
      (update (update item (loc y) 0) size (y + 1)) (update loc y size) (update sib size roots)
      (update kid size 0) (update rank size 0) slot (update key size k) X (update κ y k)
      L' T' ch' R' := by
  have hL : ∀ ν ∈ L, ν ≠ size := fun ν hν => ne_of_mem_of_not_mem hν h.size_notMem
  obtain ⟨hν, hνy⟩ := h.of_mem y hy
  have hitem : ∀ ν ∈ L, update (update item (loc y) 0) size (y + 1) ν = update item (loc y) 0 ν :=
    fun ν hν => update_of_ne (hL ν hν) ..
  have hch : ∀ ν ∈ L, update ch size [] ν = ch ν := fun ν hν => update_of_ne (hL ν hν) ..
  have h₁ := ((h.trees.setHollow (loc y)).congr (sib' := update sib size roots)
      (key' := update key size k) hitem (fun ν hν _ => update_of_ne (hL ν hν) ..)
      (fun ν hν => update_of_ne (hL ν hν) ..) (fun ν hν => update_of_ne (hL ν hν) ..)
      (fun ν hν => update_of_ne (hL ν hν) ..) hch).insertLeaf h.size_notMem (update_self ..)
      (update_self ..) (update_self ..)
  have h₂ := h.addNode (y := y) (k := k) (c := 3) (key' := update key size k) hsize h₁
    (fun t ht => update_of_ne (hL t (h.trees.root_mem t ht)) ..)
    (update_self ..) (update_self ..) (update_self ..) (fun ν hν => ?_)
    (fun ν hν => update_of_ne (hL ν hν) ..) ?_
  · rw [Set.insert_eq_of_mem hy] at h₂
    exact ⟨_, _, _, _, h₂⟩
  · simp only [hitem ν hν, h.item_eq_iff hy hν, update_apply]
  · rw [hollowCost_setHollow (item := item) hν (by omega) (by simp [hL _ hν]) (fun ξ hξ hne => by
      rw [hitem ξ hξ, update_of_ne hne]) fun ξ hξ _ => hch ξ hξ, hch _ hν]
    have := h.trees.length_le hν
    omega

/-- INCREASE, when the node of the item has rank at least two: the new node takes all its children
but the first two. -/
theorem increase_of_two_le_rank
    (h : Heap B size roots Φ item loc sib kid rank slot key X κ L T ch R) (hsize : size < B)
    (hy : y ∈ X) (hrank : 1 < rank (loc y)) (hk : κ y ≤ k) {μ : ℕ}
    (hμ : μ = sib (kid (loc y) - 1) - 1) :
    ∃ L' T' ch' R', Heap B (size + 1) (size + 1) (Φ + 87)
      (update (update item (loc y) 0) size (y + 1)) (update loc y size)
      (update (update sib μ 0) size roots) (update kid size (sib μ))
      (update rank size (rank (loc y) - 1 - 1)) slot (update key size k) X (update κ y k)
      L' T' ch' R' := by
  have hL : ∀ ν ∈ L, ν ≠ size := fun ν hν => ne_of_mem_of_not_mem hν h.size_notMem
  obtain ⟨hν, hνy⟩ := h.of_mem y hy
  have hkey := (h.of_item _ hν y hνy).2.2
  obtain ⟨r, hr⟩ : ∃ r, rank (loc y) = r + 2 := ⟨rank (loc y) - 2, by omega⟩
  -- the first two children
  obtain ⟨c₁, c₂, l, hch⟩ : ∃ c₁ c₂ l, ch (loc y) = c₁ :: c₂ :: l := by
    have h' := (h.trees.rank_eq _ hν).resolve_right fun h' => by omega
    rw [hr] at h'
    match hc : ch (loc y), h' with
    | [], h' => simp [down] at h'
    | [_], h' => simp [down] at h'
    | c₁ :: c₂ :: l, _ => exact ⟨c₁, c₂, l, rfl⟩
  have hchain := h.trees.chain _ hν
  rw [hch] at hchain
  obtain rfl : μ = c₂ := by simp [hμ, hchain.1, hchain.2.1]
  have hμT : μ ∉ T := h.trees.child_notMem _ hν _ (by simp [hch])
  have hitem : ∀ ν ∈ L, update (update item (loc y) 0) size (y + 1) ν =
      if ν = loc y then 0 else item ν := fun ν hν => by
    rw [update_of_ne (hL ν hν), update_apply]
  have h₁ := h.trees.cut (key' := update key size k)
    (sib' := update (update sib μ 0) size roots) (kid' := update kid size (sib μ))
    (rank' := update rank size (rank (loc y) - 1 - 1)) h.size_notMem hν hch hr (by omega) hitem
    (fun ν hν => by rw [update_of_ne (hL ν hν), update_apply])
    (fun ν hν => update_of_ne (hL ν hν) ..) (update_self ..)
    (fun ν hν => update_of_ne (hL ν hν) ..) (by rw [update_self]; omega)
    (fun ν hν => update_of_ne (hL ν hν) ..) (by rw [update_self, hkey]; exact hk)
  have h₂ := h.addNode (y := y) (k := k) (c := 3) (key' := update key size k) hsize h₁
    (fun t ht => ?_) (update_self ..) (update_self ..) (update_self ..) (fun ν hν => ?_)
    (fun ν hν => update_of_ne (hL ν hν) ..) ?_
  · rw [Set.insert_eq_of_mem hy] at h₂
    exact ⟨_, _, _, _, h₂⟩
  · rw [update_of_ne (hL t (h.trees.root_mem t ht)), update_of_ne (ne_of_mem_of_not_mem ht hμT)]
  · simp only [hitem ν hν, h.item_eq_iff hy hν]
  · rw [hollowCost_setHollow (item := item) hν (by omega) (by simp [hL _ hν]) (fun ξ hξ hne => by
      rw [hitem ξ hξ, ite_eq_right hne]) fun ξ hξ hne => by
        rw [update_of_ne (hL ξ hξ), update_of_ne hne]]
    simp [hL _ hν]

/-- DELETEMAX: once the hollow roots have been destroyed and the others linked, which keeps the full
nodes, the root `b` of the item `x` becomes hollow. -/
theorem removeItem (h : Heap B size roots Φ item loc sib kid rank slot key X κ L T ch R)
    {roots' Φ' b x : ℕ} {slot' : ℕ → ℕ} {L' T' : Finset ℕ} {R' : List ℕ}
    (ht : Trees item sib' kid' rank' key L' T' ch') (hsub : L' ⊆ L)
    (hful : ∀ ν ∈ L, item ν ≠ 0 → ν ∈ L') (hchain : Chain sib' roots' R') (hR' : R'.Nodup)
    (hmem : ∀ t, t ∈ R' ↔ t ∈ T') (hslot : ∀ i ≤ B, slot' i = 0) (hb : b ∈ L')
    (hx : item b = x + 1)
    (hΦ : 18 * R'.length + 23 * (hollowCost item L' ch' + (rank' b + 1)) ≤ Φ') :
    Heap B size roots' Φ' (update item b 0) loc sib' kid' rank' slot' key (X \ {x}) κ L' T' ch'
      R' where
  trees := ht.setHollow b
  chain := hchain
  nodup := hR'
  mem_iff := hmem
  lt_size ν hν := h.lt_size ν (hsub hν)
  size_le := h.size_le
  of_item ν hν y hy := by
    rw [update_apply] at hy
    split_ifs at hy with e
    obtain ⟨h₁, h₂, h₃⟩ := h.of_item ν (hsub hν) y hy
    refine ⟨⟨h₁, fun hyx => e ?_⟩, h₂, h₃⟩
    rw [← h₂, hyx, (h.of_item b (hsub hb) x hx).2.1]
  of_mem y hy := by
    obtain ⟨h₁, h₂⟩ := h.of_mem y hy.1
    refine ⟨hful _ h₁ (by omega), ?_⟩
    rw [update_of_ne, h₂]
    intro e
    rw [e, hx] at h₂
    exact hy.2 (Nat.succ_injective h₂).symm
  slot_eq := hslot
  potential := by
    have := ht.length_le hb
    rw [hollowCost_setHollow (item := item) (ch := ch') hb (by omega) (update_self ..)
      (fun ξ _ hne => update_of_ne hne ..) fun _ _ _ => rfl]
    omega

end Heap

end Nagamochi1992.External.FredmanTarjan1984.HollowHeap
