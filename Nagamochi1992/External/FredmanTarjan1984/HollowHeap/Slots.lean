module

public import Nagamochi1992.External.FredmanTarjan1984.HollowHeap.Rank

/-! # The processed roots of a hollow heap

The deletion of a best item goes through the roots. The processed roots have distinct ranks, and the
array `slot` gives for each rank the processed root that has it. This module describes the state of
this computation, on functions, and shows that a link of two roots of the same rank keeps the
description. The algorithm is that of Hansen, Kaplan, Tarjan and Zwick, *Hollow heaps*. -/

@[expose] public section

namespace Nagamochi1992.External.FredmanTarjan1984.HollowHeap

open Programs Function

variable {B high high' pend pend' H ν μ w l : ℕ} {item sib sib' kid rank slot : ℕ → ℕ}
  {key : ℕ → ℝ} {L T T' Z : Finset ℕ} {ch : ℕ → List ℕ} {P P' : List ℕ}

/-- The array `slot` holds the full roots `Z`, each at its rank, and all ranks are below `high`. -/
structure Slots (B high : ℕ) (slot rank item : ℕ → ℕ) (Z : Finset ℕ) : Prop where
  eq_zero_or : ∀ i ≤ B, slot i = 0 ∨ ∃ ν ∈ Z, slot i = ν + 1 ∧ rank ν = i
  slot_rank : ∀ ν ∈ Z, slot (rank ν) = ν + 1
  full : ∀ ν ∈ Z, item ν ≠ 0
  rank_lt : ∀ ν ∈ Z, rank ν < high
  high_le : high ≤ B
  high_le_log : high ≤ 2 * Nat.log 2 B + 2

namespace Slots

theorem empty (B : ℕ) {slot : ℕ → ℕ} (rank item : ℕ → ℕ) (h : ∀ i ≤ B, slot i = 0) :
    Slots B 0 slot rank item ∅ where
  eq_zero_or i hi := .inl (h i hi)
  slot_rank := by simp
  full := by simp
  rank_lt := by simp
  high_le := Nat.zero_le _
  high_le_log := Nat.zero_le _

theorem eq_of_rank_eq (h : Slots B high slot rank item Z) (hν : ν ∈ Z) (hμ : μ ∈ Z)
    (e : rank ν = rank μ) : ν = μ := by
  have h₁ := h.slot_rank ν hν
  rw [e, h.slot_rank μ hμ] at h₁
  omega

/-- There are at most as many processed roots as ranks. -/
theorem card_le (h : Slots B high slot rank item Z) : Z.card ≤ high := by
  rw [← Finset.card_range high]
  exact Finset.card_le_card_of_injOn rank (fun ν hν => by simpa using h.rank_lt ν hν)
    fun ν hν μ hμ e => h.eq_of_rank_eq hν hμ e

/-- The root `μ` leaves its place, and the rank of a node outside of the other places changes. -/
theorem erase (h : Slots B high slot rank item Z) (hμ : μ ∈ Z) (hw : w ∉ Z.erase μ) (v : ℕ) :
    Slots B high (update slot (rank μ) 0) (update rank w v) item (Z.erase μ) where
  eq_zero_or i hi := by
    by_cases e : i = rank μ
    · exact .inl (by simp [e])
    · rw [update_of_ne e]
      refine (h.eq_zero_or i hi).imp id ?_
      rintro ⟨ν, hν, h₁, h₂⟩
      have hν' : ν ∈ Z.erase μ := Finset.mem_erase.2 ⟨fun e' => e (by rw [← h₂, e']), hν⟩
      exact ⟨ν, hν', h₁, by rw [update_of_ne (ne_of_mem_of_not_mem hν' hw), h₂]⟩
  slot_rank ν hν := by
    have hν' := Finset.mem_erase.1 hν
    rw [update_of_ne (ne_of_mem_of_not_mem hν hw),
      update_of_ne fun e => hν'.1 (h.eq_of_rank_eq hν'.2 hμ e), h.slot_rank ν hν'.2]
  full ν hν := h.full ν (Finset.mem_of_mem_erase hν)
  rank_lt ν hν := by
    rw [update_of_ne (ne_of_mem_of_not_mem hν hw)]
    exact h.rank_lt ν (Finset.mem_of_mem_erase hν)
  high_le := h.high_le
  high_le_log := h.high_le_log

/-- A full root goes to the empty place of its rank. -/
theorem insert (h : Slots B high slot rank item Z) (hν : item ν ≠ 0) (h₀ : slot (rank ν) = 0)
    (hle : high ≤ high') (hlt : rank ν < high') (hB : high' ≤ B)
    (hlog : high' ≤ 2 * Nat.log 2 B + 2) :
    Slots B high' (update slot (rank ν) (ν + 1)) rank item (insert ν Z) where
  eq_zero_or i hi := by
    by_cases e : i = rank ν
    · exact .inr ⟨ν, by simp, by simp [e], e.symm⟩
    · rw [update_of_ne e]
      refine (h.eq_zero_or i hi).imp id ?_
      rintro ⟨μ, hμ, h'⟩
      exact ⟨μ, Finset.mem_insert_of_mem hμ, h'⟩
  slot_rank := by
    simp only [Finset.mem_insert, forall_eq_or_imp, update_self, true_and]
    intro μ hμ
    rw [update_of_ne, h.slot_rank μ hμ]
    intro e
    have := h.slot_rank μ hμ
    rw [e, h₀] at this
    omega
  full := by
    simp only [Finset.mem_insert, forall_eq_or_imp]
    exact ⟨hν, h.full⟩
  rank_lt := by
    simp only [Finset.mem_insert, forall_eq_or_imp]
    exact ⟨hlt, fun μ hμ => (h.rank_lt μ hμ).trans_le hle⟩
  high_le := hB
  high_le_log := hlog

end Slots

/-- The state of the deletion: the trees, whose roots are the pending roots `P`, in the list that
starts at `pend`, and the processed roots `Z`. The hollow nodes have the cost `H`. -/
structure Work (B high pend : ℕ) (item sib kid rank slot : ℕ → ℕ) (key : ℕ → ℝ) (L T : Finset ℕ)
    (ch : ℕ → List ℕ) (P : List ℕ) (Z : Finset ℕ) (H : ℕ) : Prop where
  trees : Trees item sib kid rank key L T ch
  slots : Slots B high slot rank item Z
  chain : Chain sib pend P
  nodup : P.Nodup
  notMem : ∀ t ∈ P, t ∉ Z
  card_le : L.card ≤ B
  cost : hollowCost item L ch = H

namespace Work

/-- When a hollow root is destroyed, its children become pending roots. -/
theorem destroy (h : Work B high pend item sib kid rank slot key L T ch P Z H)
    (hT : ∀ t, t ∈ T ↔ t = ν ∨ t ∈ P ∨ t ∈ Z) (hν : item ν = 0) (hνP : ν ∉ P)
    (hsib : ∀ c, c ∉ ch ν → sib' c = sib c) (hP' : Chain sib' pend' ((ch ν).reverse ++ P)) :
    ∃ L' T' H', L' ⊆ L ∧ (∀ ξ ∈ L, item ξ ≠ 0 → ξ ∈ L') ∧ H' + ((ch ν).length + 1) = H ∧
      Work B high pend' item sib' kid rank slot key L' T' ch ((ch ν).reverse ++ P) Z H' ∧
      ∀ t, t ∈ T' ↔ t ∈ (ch ν).reverse ++ P ∨ t ∈ Z := by
  have hνT : ν ∈ T := (hT ν).2 (.inl rfl)
  have hνL := h.trees.root_mem ν hνT
  have hνZ : ν ∉ Z := fun hZ => h.slots.full ν hZ hν
  have hcT := h.trees.child_notMem ν hνL
  refine ⟨L.erase ν, T.erase ν ∪ (ch ν).toFinset, _, Finset.erase_subset .., fun ξ hξ hf =>
    Finset.mem_erase.2 ⟨fun e => hf (e ▸ hν), hξ⟩, (hollowCost_erase hνL hν).trans h.cost,
    ⟨h.trees.destroy hνT hsib, h.slots, hP', ?_, ?_, ?_, rfl⟩, fun t => ?_⟩
  · refine List.nodup_append.2 ⟨List.nodup_reverse.2 (h.trees.nodup hνL), h.nodup, ?_⟩
    rintro c hc _ hc' rfl
    exact hcT c (List.mem_reverse.1 hc) ((hT c).2 (.inr (.inl hc')))
  · intro t ht
    simp only [List.mem_append, List.mem_reverse] at ht
    obtain ht | ht := ht
    · exact fun hZ => hcT t ht ((hT t).2 (.inr (.inr hZ)))
    · exact h.notMem t ht
  · exact (Finset.card_le_card (Finset.erase_subset ..)).trans h.card_le
  · simp only [Finset.mem_union, Finset.mem_erase, List.mem_toFinset, List.mem_append,
      List.mem_reverse, hT]
    have h₁ : t ∈ P → t ≠ ν := fun ht => ne_of_mem_of_not_mem ht hνP
    have h₂ : t ∈ Z → t ≠ ν := fun ht => ne_of_mem_of_not_mem ht hνZ
    tauto

/-- The root `ν` and the processed root `μ` of the same rank are linked: `w` is the one of larger
key, and `l` the other. -/
theorem link (h : Work B high pend item sib kid rank slot key L T ch P Z H)
    (hT : ∀ t, t ∈ T ↔ t = ν ∨ t ∈ P ∨ t ∈ Z) (hν : item ν ≠ 0) (hνP : ν ∉ P) (hνZ : ν ∉ Z)
    (hμ : μ ∈ Z) (hrank : rank μ = rank ν) (hwl : w = ν ∧ l = μ ∨ w = μ ∧ l = ν)
    (hkey : key l ≤ key w) :
    Work B high pend item (update sib l (kid w)) (update kid w (l + 1))
      (update rank w (rank w + 1)) (update slot (rank ν) 0) key L (T.erase l)
      (update ch w (l :: ch w)) P (Z.erase μ) H ∧
    (∀ t, t ∈ T.erase l ↔ t = w ∨ t ∈ P ∨ t ∈ Z.erase μ) ∧ item w ≠ 0 ∧ w ∉ P ∧
      w ∉ Z.erase μ := by
  have hne : ν ≠ μ := fun e => hνZ (e ▸ hμ)
  have hμP : μ ∉ P := fun hP => h.notMem μ hP hμ
  have hw : item w ≠ 0 ∧ w ∉ P ∧ w ∉ Z.erase μ ∧ w ∈ T := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hwl
    · exact ⟨hν, hνP, fun h' => hνZ (Finset.mem_of_mem_erase h'), (hT _).2 (.inl rfl)⟩
    · exact ⟨h.slots.full _ hμ, hμP, Finset.notMem_erase _ _, (hT _).2 (.inr (.inr hμ))⟩
  have hl : l ∈ T ∧ l ∉ P ∧ w ≠ l ∧ rank l = rank w := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hwl
    · exact ⟨(hT _).2 (.inr (.inr hμ)), hμP, hne, hrank⟩
    · exact ⟨(hT _).2 (.inl rfl), hνP, hne.symm, hrank.symm⟩
  refine ⟨⟨h.trees.link hw.2.2.2 hl.1 hl.2.2.1 hw.1 hl.2.2.2 hkey,
    hrank ▸ h.slots.erase hμ hw.2.2.1 _, Chain.congr h.chain fun i hi =>
      update_of_ne (ne_of_mem_of_not_mem hi hl.2.1) .., h.nodup, fun t ht ht' =>
      h.notMem t ht (Finset.mem_of_mem_erase ht'), h.card_le, ?_⟩, fun t => ?_, hw.1, hw.2.1,
    hw.2.2.1⟩
  · rw [hollowCost_congr (fun _ _ => rfl) fun ξ _ hξ => ?_, h.cost]
    exact update_of_ne (fun e : ξ = w => hw.1 (e ▸ hξ)) ..
  · rw [Finset.mem_erase, Finset.mem_erase, hT]
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hwl
    · have h₁ : t ∈ P → t ≠ l := fun ht => ne_of_mem_of_not_mem ht hμP
      have h₂ : t = w → t ≠ l := fun ht => ht ▸ hne
      tauto
    · have h₁ : t ∈ P → t ≠ l := fun ht => ne_of_mem_of_not_mem ht hνP
      have h₂ : t ∈ Z → t ≠ l := fun ht => ne_of_mem_of_not_mem ht hνZ
      have h₃ : t = w → t ∈ Z := fun ht => ht ▸ hμ
      tauto

/-- A full root goes to the empty place of its rank. -/
theorem place (h : Work B high pend item sib kid rank slot key L T ch P Z H)
    (hT : ∀ t, t ∈ T ↔ t = ν ∨ t ∈ P ∨ t ∈ Z) (hν : item ν ≠ 0) (hνP : ν ∉ P)
    (h₀ : slot (rank ν) = 0) (hhigh : high' = if rank ν < high then high else rank ν + 1) :
    Work B high' pend item sib kid rank (update slot (rank ν) (ν + 1)) key L T ch P
      (insert ν Z) H ∧ ∀ t, t ∈ T ↔ t ∈ P ∨ t ∈ insert ν Z := by
  have hνL := h.trees.root_mem ν ((hT ν).2 (.inl rfl))
  have h₁ := h.trees.rank_lt_card hνL
  have h₂ := h.trees.rank_le_log hνL
  have h₃ := Nat.log_mono_right (b := 2) h.card_le
  have h₄ := h.slots.high_le
  have h₅ := h.slots.high_le_log
  have h₆ := h.card_le
  have h₇ : high ≤ high' ∧ rank ν < high' ∧ high' ≤ B ∧ high' ≤ 2 * Nat.log 2 B + 2 := by
    rw [hhigh]
    split_ifs <;> omega
  refine ⟨⟨h.trees, h.slots.insert hν h₀ h₇.1 h₇.2.1 h₇.2.2.1 h₇.2.2.2, h.chain, h.nodup,
    fun t ht ht' => ?_, h.card_le, h.cost⟩, fun t => ?_⟩
  · obtain rfl | ht' := Finset.mem_insert.1 ht'
    · exact hνP ht
    · exact h.notMem t ht ht'
  · rw [hT, Finset.mem_insert]
    tauto

end Work

end Nagamochi1992.External.FredmanTarjan1984.HollowHeap
