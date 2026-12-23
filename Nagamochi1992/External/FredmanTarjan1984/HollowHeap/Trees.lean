module

public import Nagamochi1992.Programs.Representation

/-! # The trees of a hollow heap

T. D. Hansen, H. Kaplan, R. E. Tarjan and U. Zwick, *Hollow heaps*, ACM Trans. Algorithms 13 (2017),
42:1–42:27. A hollow heap is a set of heap-ordered trees whose nodes have ranks. A node is full when
it holds an item, and hollow otherwise. The children of a full node of rank `r` have the ranks
`r - 1, …, 1, 0`. A hollow node has kept all its children, or only the first two.

This module describes the trees by functions on the natural numbers, which are the contents of the
arrays of the programs, and shows that each operation keeps the description. -/

@[expose] public section

namespace Nagamochi1992.External.FredmanTarjan1984.HollowHeap

open Programs Function

/-! ### Linked lists -/

/-- A linked list depends only on the pointers of its entries. -/
theorem chain_congr {next next' : ℕ → ℕ} {p : ℕ} {l : List ℕ} (h : Chain next p l)
    (hn : ∀ i ∈ l, next' i = next i) : Chain next' p l := by
  induction l generalizing p with
  | nil => exact h
  | cons i l ih =>
    refine ⟨h.1, ?_⟩
    rw [hn i List.mem_cons_self]
    exact ih h.2 fun j hj => hn j (List.mem_cons_of_mem _ hj)

/-- The numbers `r - 1, …, 1, 0`: the ranks of the children of a full node of rank `r`. -/
def down : ℕ → List ℕ
  | 0 => []
  | r + 1 => r :: down r

@[simp] theorem length_down (r : ℕ) : (down r).length = r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [down, ih]

@[simp] theorem mem_down {r i : ℕ} : i ∈ down r ↔ i < r := by
  induction r with
  | zero => simp [down]
  | succ r ih => simp only [down, List.mem_cons, ih]; omega

theorem nodup_down (r : ℕ) : (down r).Nodup := by
  induction r with
  | zero => exact List.nodup_nil
  | succ r ih => exact List.nodup_cons.2 ⟨by simp, ih⟩

/-! ### The invariant -/

/-- The nodes `L` form heap-ordered trees with the roots `T`, where `ch ν` lists the children of
`ν`. The list `ch ν` starts at `kid ν` and goes on by `sib`, and `item ν = 0` when `ν` is hollow. -/
structure Trees (item sib kid rank : ℕ → ℕ) (key : ℕ → ℝ) (L T : Finset ℕ) (ch : ℕ → List ℕ) :
    Prop where
  chain : ∀ ν ∈ L, Chain sib (kid ν) (ch ν)
  root_mem : ∀ t ∈ T, t ∈ L
  child_mem : ∀ ν ∈ L, ∀ c ∈ ch ν, c ∈ L
  child_notMem : ∀ ν ∈ L, ∀ c ∈ ch ν, c ∉ T
  parent_unique : ∀ ν ∈ L, ∀ ν' ∈ L, ∀ c, c ∈ ch ν → c ∈ ch ν' → ν = ν'
  exists_parent : ∀ c ∈ L, c ∉ T → ∃ ν ∈ L, c ∈ ch ν
  rank_eq : ∀ ν ∈ L, (ch ν).map rank = down (rank ν) ∨
    item ν = 0 ∧ ∃ r, rank ν = r + 2 ∧ (ch ν).map rank = [r + 1, r]
  key_le : ∀ ν ∈ L, ∀ c ∈ ch ν, key c ≤ key ν

variable {item sib kid rank item' sib' kid' rank' : ℕ → ℕ} {key key' : ℕ → ℝ} {L T : Finset ℕ}
  {ch ch' : ℕ → List ℕ} {ν μ n c : ℕ}

namespace Trees

theorem empty (item sib kid rank : ℕ → ℕ) (key : ℕ → ℝ) (ch : ℕ → List ℕ) :
    Trees item sib kid rank key ∅ ∅ ch := by
  constructor <;> simp

/-- The trees depend only on the values at their nodes, and on `sib` only at the children. -/
theorem congr (h : Trees item sib kid rank key L T ch) (hitem : ∀ ν ∈ L, item' ν = item ν)
    (hsib : ∀ ν ∈ L, ν ∉ T → sib' ν = sib ν) (hkid : ∀ ν ∈ L, kid' ν = kid ν)
    (hrank : ∀ ν ∈ L, rank' ν = rank ν) (hkey : ∀ ν ∈ L, key' ν = key ν)
    (hch : ∀ ν ∈ L, ch' ν = ch ν) : Trees item' sib' kid' rank' key' L T ch' where
  chain ν hν := by
    rw [hkid ν hν, hch ν hν]
    exact chain_congr (h.chain ν hν) fun c hc =>
      hsib c (h.child_mem ν hν c hc) (h.child_notMem ν hν c hc)
  root_mem := h.root_mem
  child_mem ν hν := by rw [hch ν hν]; exact h.child_mem ν hν
  child_notMem ν hν := by rw [hch ν hν]; exact h.child_notMem ν hν
  parent_unique ν hν ν' hν' := by rw [hch ν hν, hch ν' hν']; exact h.parent_unique ν hν ν' hν'
  exists_parent c hc hcT := by
    obtain ⟨ν, hν, hcν⟩ := h.exists_parent c hc hcT
    exact ⟨ν, hν, by rwa [hch ν hν]⟩
  rank_eq ν hν := by
    rw [hch ν hν, hitem ν hν, hrank ν hν,
      List.map_congr_left fun c hc => hrank c (h.child_mem ν hν c hc)]
    exact h.rank_eq ν hν
  key_le ν hν := by
    rw [hch ν hν]
    intro c hc
    rw [hkey ν hν, hkey c (h.child_mem ν hν c hc)]
    exact h.key_le ν hν c hc

/-- The pointers `sib` of the roots do not matter. -/
theorem congr_sib (h : Trees item sib kid rank key L T ch) (hsib : ∀ ν, ν ∉ T → sib' ν = sib ν) :
    Trees item sib' kid rank key L T ch :=
  h.congr (fun _ _ => rfl) (fun ν _ hν => hsib ν hν) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) fun _ _ => rfl

/-! ### Consequences of the invariant -/

theorem rank_lt (h : Trees item sib kid rank key L T ch) (hν : ν ∈ L) (hc : c ∈ ch ν) :
    rank c < rank ν := by
  have hm : rank c ∈ (ch ν).map rank := List.mem_map_of_mem hc
  obtain h' | ⟨-, r, hr, h'⟩ := h.rank_eq ν hν
  · simpa [h'] using hm
  · rw [h'] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    omega

theorem nodup (h : Trees item sib kid rank key L T ch) (hν : ν ∈ L) : (ch ν).Nodup := by
  refine List.Nodup.of_map rank ?_
  obtain h' | ⟨-, r, hr, h'⟩ := h.rank_eq ν hν
  · exact h' ▸ nodup_down _
  · simp [h']

theorem length_le (h : Trees item sib kid rank key L T ch) (hν : ν ∈ L) :
    (ch ν).length ≤ rank ν := by
  rw [← List.length_map (f := rank)]
  obtain h' | ⟨-, r, hr, h'⟩ := h.rank_eq ν hν
  · simp [h']
  · simp [h', hr]

/-- A node of positive rank has a child whose rank is one less. -/
theorem exists_child (h : Trees item sib kid rank key L T ch) (hν : ν ∈ L) {r : ℕ}
    (hr : rank ν = r + 1) : ∃ c ∈ ch ν, rank c = r := by
  rw [← List.mem_map]
  obtain h' | ⟨-, r', hr', h'⟩ := h.rank_eq ν hν
  · simp [h', hr]
  · rw [h']
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

/-- A node of rank at least two has a child whose rank is two less. -/
theorem exists_child_two (h : Trees item sib kid rank key L T ch) (hν : ν ∈ L) {r : ℕ}
    (hr : rank ν = r + 2) : ∃ c ∈ ch ν, rank c = r := by
  rw [← List.mem_map]
  obtain h' | ⟨-, r', hr', h'⟩ := h.rank_eq ν hν
  · simp [h', hr]
  · rw [h']
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

theorem notMem_children (h : Trees item sib kid rank key L T ch) (hν : ν ∈ L) : ν ∉ ch ν :=
  fun hc => (h.rank_lt hν hc).false

/-! ### The operations -/

/-- A node without children becomes a root. -/
theorem insertLeaf (h : Trees item sib kid rank key L T ch) (hn : n ∉ L) (hkid : kid n = 0)
    (hrank : rank n = 0) (hch : ch n = []) :
    Trees item sib kid rank key (insert n L) (insert n T) ch where
  chain := by
    simp only [Finset.mem_insert, forall_eq_or_imp]
    exact ⟨by rw [hch]; exact hkid, h.chain⟩
  root_mem := by
    simp only [Finset.mem_insert, forall_eq_or_imp]
    exact ⟨.inl trivial, fun t ht => .inr (h.root_mem t ht)⟩
  child_mem := by
    simp only [Finset.mem_insert, forall_eq_or_imp]
    exact ⟨by simp [hch], fun ν hν c hc => .inr (h.child_mem ν hν c hc)⟩
  child_notMem := by
    simp only [Finset.mem_insert, forall_eq_or_imp, not_or]
    exact ⟨by simp [hch], fun ν hν c hc =>
      ⟨ne_of_mem_of_not_mem (h.child_mem ν hν c hc) hn, h.child_notMem ν hν c hc⟩⟩
  parent_unique := by
    simp only [Finset.mem_insert, forall_eq_or_imp, hch, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, true_and]
    exact h.parent_unique
  exists_parent c hc hcT := by
    simp only [Finset.mem_insert, not_or] at hc hcT
    obtain ⟨ν, hν, hcν⟩ := h.exists_parent c (hc.resolve_left hcT.1) hcT.2
    exact ⟨ν, Finset.mem_insert_of_mem hν, hcν⟩
  rank_eq := by
    simp only [Finset.mem_insert, forall_eq_or_imp]
    exact ⟨.inl (by simp [hch, hrank, down]), h.rank_eq⟩
  key_le := by
    simp only [Finset.mem_insert, forall_eq_or_imp]
    exact ⟨by simp [hch], h.key_le⟩

/-- A node can become hollow. -/
theorem setHollow (h : Trees item sib kid rank key L T ch) (ν : ℕ) :
    Trees (update item ν 0) sib kid rank key L T ch where
  __ := h
  rank_eq ξ hξ := by
    refine (h.rank_eq ξ hξ).imp id fun h' => ⟨?_, h'.2⟩
    rw [update_apply, h'.1, ite_self]

/-- The hollow node `ν` keeps its first two children, and a new root `n` takes the others. -/
theorem cut (h : Trees item sib kid rank key L T ch) (hn : n ∉ L) (hν : ν ∈ L) {c₁ c₂ r : ℕ}
    {l : List ℕ} (hch : ch ν = c₁ :: c₂ :: l) (hrank : rank ν = r + 2)
    (hfull : item ν ≠ 0) (hitem' : ∀ ξ ∈ L, item' ξ = if ξ = ν then 0 else item ξ)
    (hsib : ∀ ξ ∈ L, sib' ξ = if ξ = c₂ then 0 else sib ξ)
    (hkid : ∀ ξ ∈ L, kid' ξ = kid ξ) (hkidn : kid' n = sib c₂)
    (hrank' : ∀ ξ ∈ L, rank' ξ = rank ξ) (hrankn : rank' n = r)
    (hkey : ∀ ξ ∈ L, key' ξ = key ξ) (hkeyn : key ν ≤ key' n) :
    Trees item' sib' kid' rank' key' (insert n L) (insert n T)
      (update (update ch ν [c₁, c₂]) n l) := by
  have hnν : n ≠ ν := fun e => hn (e ▸ hν)
  have hL : ∀ ξ ∈ L, ξ ≠ n := fun ξ hξ => ne_of_mem_of_not_mem hξ hn
  -- the children of the nodes
  have hchn : (update (update ch ν [c₁, c₂]) n l) n = l := by simp
  have hchν : (update (update ch ν [c₁, c₂]) n l) ν = [c₁, c₂] := by simp [hnν.symm]
  have hcho : ∀ ξ ∈ L, ξ ≠ ν → (update (update ch ν [c₁, c₂]) n l) ξ = ch ξ := fun ξ hξ hne => by
    simp [hL ξ hξ, hne]
  generalize update (update ch ν [c₁, c₂]) n l = ch' at hchn hchν hcho ⊢
  have hnd := h.nodup hν
  rw [hch] at hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  have hcL : ∀ c ∈ ch ν, c ∈ L := h.child_mem ν hν
  have hcT : ∀ c ∈ ch ν, c ∉ T := h.child_notMem ν hν
  have hck : ∀ c ∈ ch ν, key c ≤ key ν := h.key_le ν hν
  have hchain := h.chain ν hν
  have hranks : (ch ν).map rank = down (rank ν) :=
    (h.rank_eq ν hν).resolve_right fun h' => hfull h'.1
  rw [hch] at hcL hcT hck hchain hranks
  simp only [List.mem_cons, forall_eq_or_imp] at hcL hcT hck
  simp only [hrank, down, List.map_cons, List.cons.injEq] at hranks
  -- the new list of children in terms of the former one
  have hsub : ∀ ξ ∈ L, ∀ c, c ∈ ch' ξ → c ∈ ch ξ := by
    intro ξ hξ c hc
    by_cases e : ξ = ν
    · subst e
      rw [hchν] at hc
      rw [hch]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
      tauto
    · rwa [hcho ξ hξ e] at hc
  have hln : ∀ ξ ∈ L, ∀ c, c ∈ l → c ∉ ch' ξ := by
    intro ξ hξ c hc hc'
    obtain rfl : ξ = ν := h.parent_unique ξ hξ ν hν c (hsub ξ hξ c hc') (by simp [hch, hc])
    rw [hchν] at hc'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl
    · exact hnd.1.2 hc
    · exact hnd.2.1 hc
  constructor
  · simp only [Finset.mem_insert, forall_eq_or_imp]
    refine ⟨?_, fun ξ hξ => ?_⟩
    · rw [hchn, hkidn]
      refine chain_congr hchain.2.2 fun c hc => ?_
      rw [hsib c (hcL.2.2 c hc), ite_eq_right fun e : c = c₂ => hnd.2.1 (e ▸ hc)]
    · by_cases e : ξ = ν
      · subst e
        rw [hchν, hkid ξ hξ]
        refine ⟨hchain.1, ?_, ?_⟩
        · rw [hsib c₁ hcL.1, ite_eq_right hnd.1.1]
          exact hchain.2.1
        · simp [Chain, hsib c₂ hcL.2.1]
      · rw [hcho ξ hξ e, hkid ξ hξ]
        refine chain_congr (h.chain ξ hξ) fun c hc => ?_
        rw [hsib c (h.child_mem ξ hξ c hc), ite_eq_right]
        rintro rfl
        exact e (h.parent_unique ξ hξ ν hν c hc (by simp [hch]))
  · simp only [Finset.mem_insert, forall_eq_or_imp]
    exact ⟨.inl trivial, fun t ht => .inr (h.root_mem t ht)⟩
  · simp only [Finset.mem_insert, forall_eq_or_imp, hchn]
    exact ⟨fun c hc => .inr (hcL.2.2 c hc),
      fun ξ hξ c hc => .inr (h.child_mem ξ hξ c (hsub ξ hξ c hc))⟩
  · simp only [Finset.mem_insert, forall_eq_or_imp, hchn, not_or]
    exact ⟨fun c hc => ⟨hL c (hcL.2.2 c hc), hcT.2.2 c hc⟩, fun ξ hξ c hc =>
      ⟨hL c (h.child_mem ξ hξ c (hsub ξ hξ c hc)), h.child_notMem ξ hξ c (hsub ξ hξ c hc)⟩⟩
  · simp only [Finset.mem_insert, forall_eq_or_imp, hchn]
    exact ⟨⟨fun _ _ _ => trivial, fun ξ hξ c hc hc' => absurd hc' (hln ξ hξ c hc)⟩,
      fun ξ hξ => ⟨fun c hc hc' => absurd hc (hln ξ hξ c hc'), fun ξ' hξ' c hc hc' =>
        h.parent_unique ξ hξ ξ' hξ' c (hsub ξ hξ c hc) (hsub ξ' hξ' c hc')⟩⟩
  · intro c hc hcT'
    simp only [Finset.mem_insert, not_or] at hc hcT'
    obtain ⟨ξ, hξ, hcξ⟩ := h.exists_parent c (hc.resolve_left hcT'.1) hcT'.2
    by_cases e : ξ = ν
    · subst e
      rw [hch] at hcξ
      simp only [List.mem_cons] at hcξ
      rcases hcξ with rfl | rfl | hcl
      · exact ⟨ξ, Finset.mem_insert_of_mem hξ, by simp [hchν]⟩
      · exact ⟨ξ, Finset.mem_insert_of_mem hξ, by simp [hchν]⟩
      · exact ⟨n, Finset.mem_insert_self .., by rwa [hchn]⟩
    · exact ⟨ξ, Finset.mem_insert_of_mem hξ, by rwa [hcho ξ hξ e]⟩
  · simp only [Finset.mem_insert, forall_eq_or_imp, hchn, hrankn]
    refine ⟨.inl ?_, fun ξ hξ => ?_⟩
    · rw [List.map_congr_left fun c hc => hrank' c (hcL.2.2 c hc)]
      exact hranks.2.2
    · rw [hrank' ξ hξ, hitem' ξ hξ]
      by_cases e : ξ = ν
      · subst e
        refine .inr ⟨ite_eq_left rfl, r, hrank, ?_⟩
        rw [hchν]
        simp [hrank' _ hcL.1, hrank' _ hcL.2.1, hranks.1, hranks.2.1]
      · rw [hcho ξ hξ e, ite_eq_right e,
          List.map_congr_left fun c hc => hrank' c (h.child_mem ξ hξ c hc)]
        exact h.rank_eq ξ hξ
  · simp only [Finset.mem_insert, forall_eq_or_imp, hchn]
    refine ⟨fun c hc => ?_, fun ξ hξ c hc => ?_⟩
    · rw [hkey c (hcL.2.2 c hc)]
      exact (hck.2.2 c hc).trans hkeyn
    · rw [hkey ξ hξ, hkey c (h.child_mem ξ hξ c (hsub ξ hξ c hc))]
      exact h.key_le ξ hξ c (hsub ξ hξ c hc)

/-- When a root is destroyed, its children become roots. -/
theorem destroy (h : Trees item sib kid rank key L T ch) (hν : ν ∈ T)
    (hsib : ∀ ξ, ξ ∉ ch ν → sib' ξ = sib ξ) :
    Trees item sib' kid rank key (L.erase ν) (T.erase ν ∪ (ch ν).toFinset) ch := by
  have hνL := h.root_mem ν hν
  constructor
  · intro ξ hξ
    rw [Finset.mem_erase] at hξ
    exact chain_congr (h.chain ξ hξ.2) fun c hc => hsib c fun hc' =>
      hξ.1 (h.parent_unique ξ hξ.2 ν hνL c hc hc')
  · intro t ht
    simp only [Finset.mem_union, Finset.mem_erase, List.mem_toFinset] at ht ⊢
    rcases ht with ht | ht
    · exact ⟨ht.1, h.root_mem t ht.2⟩
    · exact ⟨fun e => h.notMem_children hνL (e ▸ ht), h.child_mem ν hνL t ht⟩
  · intro ξ hξ c hc
    rw [Finset.mem_erase] at hξ ⊢
    exact ⟨fun e => h.child_notMem ξ hξ.2 c hc (e ▸ hν), h.child_mem ξ hξ.2 c hc⟩
  · intro ξ hξ c hc
    rw [Finset.mem_erase] at hξ
    simp only [Finset.mem_union, Finset.mem_erase, List.mem_toFinset, not_or, not_and]
    exact ⟨fun _ => h.child_notMem ξ hξ.2 c hc, fun hc' =>
      hξ.1 (h.parent_unique ξ hξ.2 ν hνL c hc hc')⟩
  · intro ξ hξ ξ' hξ'
    exact h.parent_unique ξ (Finset.mem_of_mem_erase hξ) ξ' (Finset.mem_of_mem_erase hξ')
  · intro c hc hcT
    rw [Finset.mem_erase] at hc
    simp only [Finset.mem_union, Finset.mem_erase, List.mem_toFinset, not_or, not_and] at hcT
    obtain ⟨ξ, hξ, hcξ⟩ := h.exists_parent c hc.2 (hcT.1 hc.1)
    exact ⟨ξ, Finset.mem_erase.2 ⟨fun e => hcT.2 (e ▸ hcξ), hξ⟩, hcξ⟩
  · exact fun ξ hξ => h.rank_eq ξ (Finset.mem_of_mem_erase hξ)
  · exact fun ξ hξ => h.key_le ξ (Finset.mem_of_mem_erase hξ)

/-- Two full roots of the same rank are linked: that of smaller key becomes the first child of the
other, whose rank increases. -/
theorem link (h : Trees item sib kid rank key L T ch) (hν : ν ∈ T) (hμ : μ ∈ T) (hne : ν ≠ μ)
    (hfull : item ν ≠ 0) (hrank : rank μ = rank ν) (hkey : key μ ≤ key ν) :
    Trees item (update sib μ (kid ν)) (update kid ν (μ + 1)) (update rank ν (rank ν + 1)) key L
      (T.erase μ) (update ch ν (μ :: ch ν)) := by
  have hνL := h.root_mem ν hν
  have hμL := h.root_mem μ hμ
  have hchν : (update ch ν (μ :: ch ν)) ν = μ :: ch ν := by simp
  have hcho : ∀ ξ, ξ ≠ ν → (update ch ν (μ :: ch ν)) ξ = ch ξ := fun ξ e => by simp [e]
  generalize update ch ν (μ :: ch ν) = ch' at hchν hcho ⊢
  have hmem : ∀ ξ c, c ∈ ch' ξ ↔ (ξ = ν ∧ c = μ) ∨ c ∈ ch ξ := by
    intro ξ c
    by_cases e : ξ = ν
    · subst e; simp [hchν]
    · simp [hcho ξ e, e]
  have hsib : ∀ ξ ∈ L, ∀ c ∈ ch ξ, update sib μ (kid ν) c = sib c := fun ξ hξ c hc =>
    update_of_ne (fun e : c = μ => h.child_notMem ξ hξ c hc (e ▸ hμ)) ..
  have hrk : ∀ ξ ∈ L, ∀ c ∈ ch ξ, update rank ν (rank ν + 1) c = rank c := fun ξ hξ c hc =>
    update_of_ne (fun e : c = ν => h.child_notMem ξ hξ c hc (e ▸ hν)) ..
  constructor
  · intro ξ hξ
    by_cases e : ξ = ν
    · subst e
      rw [hchν, update_self]
      refine ⟨rfl, ?_⟩
      rw [update_self]
      exact chain_congr (h.chain ξ hξ) (hsib ξ hξ)
    · rw [hcho ξ e, update_of_ne e]
      exact chain_congr (h.chain ξ hξ) (hsib ξ hξ)
  · exact fun t ht => h.root_mem t (Finset.mem_of_mem_erase ht)
  · intro ξ hξ c hc
    obtain ⟨-, rfl⟩ | hc := (hmem ξ c).1 hc
    · exact hμL
    · exact h.child_mem ξ hξ c hc
  · intro ξ hξ c hc
    rw [Finset.mem_erase, not_and]
    obtain ⟨-, rfl⟩ | hc := (hmem ξ c).1 hc
    · exact fun e => absurd rfl e
    · exact fun _ => h.child_notMem ξ hξ c hc
  · intro ξ hξ ξ' hξ' c hc hc'
    obtain ⟨rfl, rfl⟩ | hc := (hmem ξ c).1 hc <;> obtain ⟨rfl, e⟩ | hc' := (hmem ξ' c).1 hc'
    · rfl
    · exact absurd hμ (h.child_notMem ξ' hξ' c hc')
    · exact absurd hμ (h.child_notMem ξ hξ μ (e ▸ hc))
    · exact h.parent_unique ξ hξ ξ' hξ' c hc hc'
  · intro c hc hcT
    by_cases e : c = μ
    · exact ⟨ν, hνL, (hmem ν c).2 (.inl ⟨rfl, e⟩)⟩
    · obtain ⟨ξ, hξ, hcξ⟩ := h.exists_parent c hc fun h' => hcT (Finset.mem_erase.2 ⟨e, h'⟩)
      exact ⟨ξ, hξ, (hmem ξ c).2 (.inr hcξ)⟩
  · intro ξ hξ
    by_cases e : ξ = ν
    · subst e
      rw [hchν, update_self, List.map_cons, List.map_congr_left (hrk ξ hξ),
        update_of_ne hne.symm, hrank]
      left
      rw [(h.rank_eq ξ hξ).resolve_right fun h' => hfull h'.1, down]
    · rw [hcho ξ e, update_of_ne e, List.map_congr_left (hrk ξ hξ)]
      exact h.rank_eq ξ hξ
  · intro ξ hξ c hc
    obtain ⟨rfl, rfl⟩ | hc := (hmem ξ c).1 hc
    · exact hkey
    · exact h.key_le ξ hξ c hc

end Trees

end Nagamochi1992.External.FredmanTarjan1984.HollowHeap
