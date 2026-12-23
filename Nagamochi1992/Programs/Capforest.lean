module

public import Nagamochi1992.External.FredmanTarjan1984.PriorityQueue
public import Nagamochi1992.Programs.Lists
public import Nagamochi1992.Programs.PartialScan

/-! # CAPFOREST with a priority queue

The unscanned nodes are the items of the heap, with their labels `r` as keys. The heap creates a
node for each node of the graph, and one more for each edge, when the first of its ends is scanned:
at most `|V| + |E|` in all. The time is that of `|V|` insertions and deletions and of at most `|E|`
increases of a key, and a constant for each entry of the lists of incident edges. -/

@[expose] public section

namespace Nagamochi1992.Programs

open Graph Program External.FredmanTarjan1984

/-! ### The scan of a node -/

/-- What remains of the scan of a node when the entries `l` of its list have not been read. The
entry `h` stands for the edge `he h` to the node `tgt h`, `dn` marks the scanned nodes, and `R` is
the result of the scan. The heap has the potential `Φ`, and at most `S` nodes at the end of the
scan. -/
private structure NodeScan (nx tgt he dn : ℕ → ℕ) (w : ℕ → ℝ) (X : Set ℕ) (B S : ℕ)
    (R : (ℕ → ℝ) × (ℕ → ℝ)) (l : List ℕ) (Φ : ℕ) (s : Memory) : Prop where
  hnext : s.natArray "hnext" = nx
  hto : s.natArray "hto" = tgt
  hedge : s.natArray "hedge" = he
  done : s.natArray "done" = dn
  weight : s.realArray "w" = w
  labels : scanPairs w (fun y => dn y ≠ 0) (l.map fun h => (he h, tgt h))
    (s.realArray "r", s.realArray "q") = R
  heap : IsHeap B s X (s.realArray "r") Φ
  size_le : s.nat "size" + (l.filter fun h => dn (tgt h) = 0).length ≤ S

/-- The scan of a node with the list `l` takes a constant amortized time for each entry of `l`. -/
private theorem capScanNode_spec : ∃ C : ℕ, ∀ {B S Φ : ℕ} {s : Memory} {X : Set ℕ} {l : List ℕ}
    {nx tgt he dn : ℕ → ℕ} {w : ℕ → ℝ} {R : (ℕ → ℝ) × (ℕ → ℝ)},
    NodeScan nx tgt he dn w X B S R l Φ s → S ≤ B →
    Chain nx (s.natArray "hhead" (s.nat "x")) l →
    (∀ h ∈ l, dn (tgt h) = 0 → tgt h ∈ X) → (∀ h ∈ l, 0 ≤ w (he h)) →
    Within capScanNode s (C * l.length + C) fun s' =>
      ∃ Φ' ≤ Φ + C * l.length, NodeScan nx tgt he dn w X B S R [] Φ' s' := by
  obtain ⟨C, hC⟩ := heapIncrease_spec
  refine ⟨C + 8, ?_⟩
  intro B S Φ s X l nx tgt he dn w R hs hS hl hX hpos
  apply Within.of_wp
  rw [capScanNode, wp_seq, wp_setNat]
  refine ⟨by omega, wp_loop (fun s₁ k => ∃ l₁ Φ₁, Chain nx (s₁.nat "h") l₁ ∧ (∀ h ∈ l₁, h ∈ l) ∧
    NodeScan nx tgt he dn w X B S R l₁ Φ₁ s₁ ∧
    Φ₁ + (C + 8) * l₁.length ≤ Φ + (C + 8) * l.length ∧ (C + 8) * l₁.length + 1 ≤ k) ?_ ?_⟩
  · refine ⟨l, Φ, by simpa using hl, fun h hh => hh, ?_, le_rfl, by omega⟩
    exact ⟨hs.1, hs.2, hs.3, hs.4, hs.5, hs.6,
      hs.heap.congr rfl rfl (fun _ _ => rfl) rfl fun _ _ => rfl, hs.8⟩
  rintro s₁ k ⟨l₁, Φ₁, hl₁, hsub, hs₁, hΦ, hk⟩
  rcases l₁ with - | ⟨i, l₂⟩
  · have h0 : s₁.nat "h" = 0 := hl₁
    exact ⟨by omega, fun h => absurd h (by simp [h0]),
      fun _ => ⟨Φ₁, by simpa using hΦ, hs₁⟩⟩
  obtain ⟨hi, hl₂⟩ := hl₁
  have hil : i ∈ l := hsub i (by simp)
  have hsub₂ : ∀ h ∈ l₂, h ∈ l := fun h hh => hsub h (by simp [hh])
  simp only [List.length_cons, Nat.mul_succ] at hk hΦ
  refine ⟨by omega, fun _ => ?_, fun h => absurd h (by simp [hi])⟩
  simp only [wp_seq, wp_setNat, wp_cond, wp_setRealArray, wp_skip]
  obtain ⟨hnx₁, hto₁, hhe₁, hdn₁, hw₁, hR₁, hheap₁, hsize₁⟩ := hs₁
  refine ⟨by omega, by omega, fun hd => ⟨by omega, by omega, ?_⟩,
    fun hd => ⟨by omega, by omega, ?_⟩⟩
  · have hd' : dn (tgt i) = 0 := by simpa [hi, hto₁, hdn₁] using hd
    rw [List.filter_cons_of_pos (by simpa using hd'), List.length_cons] at hsize₁
    simp only [List.map_cons, scanPairs, List.foldl_cons, hd', ne_eq, not_true_eq_false,
      ite_false] at hR₁
    simp only [NatExpr.eval, RealExpr.eval, hi, Nat.add_sub_cancel, hto₁, hhe₁,
      Memory.nat_setNat, Memory.natArray_setNat, Memory.realArray_setNat, Memory.nat_setRealArray,
      Memory.natArray_setRealArray, Memory.realArray_setRealArray, ite_true, hw₁,
      Function.update_self, show ("h" = "y") = False by simp, ite_false]
    refine Within.wp (hC (B := B) (Φ := Φ₁) (X := X) (κ := s₁.realArray "r") ?_ ?_ ?_ ?_)
      (by omega) ?_
    · exact hheap₁.congr rfl rfl (fun _ _ => rfl) (by simp) fun _ _ => rfl
    · simpa using hX i hil hd'
    · simpa using hpos i hil
    · simp only [Memory.nat_setRealArray, Memory.nat_setNat, show ("size" = "y") = False by simp,
        ite_false]
      omega
    rintro s₂ k₂ ⟨hheap₂, hsize₂⟩ hf hk₂
    have hr := hf.realArray "r" (by decide)
    have hq := hf.realArray "q" (by decide)
    simp only [Memory.nat_setNat, Memory.nat_setRealArray, Memory.realArray_setNat,
      Memory.realArray_setRealArray, ite_true, Function.update_self,
      show ("r" = "q") = False by simp, show ("q" = "r") = False by simp, ite_false,
      show ("size" = "y") = False by simp] at hr hq hheap₂ hsize₂
    rw [wp_setNat]
    refine ⟨by omega, l₂, Φ₁ + C, ?_, hsub₂, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega, by omega⟩
    · simpa [hf.nat "h" (by decide), hi, hf.natArray "hnext" (by decide), hnx₁] using hl₂
    · simpa [hf.natArray "hnext" (by decide)] using hnx₁
    · simpa [hf.natArray "hto" (by decide)] using hto₁
    · simpa [hf.natArray "hedge" (by decide)] using hhe₁
    · simpa [hf.natArray "done" (by decide)] using hdn₁
    · simpa [hf.realArray "w" (by decide)] using hw₁
    · rw [Memory.realArray_setNat, hr, hq, ← hR₁]
      rfl
    · refine hheap₂.congr rfl rfl (fun _ _ => rfl) rfl fun _ _ => ?_
      rw [Memory.realArray_setNat, hr]
    · simp only [Memory.nat_setNat, show ("size" = "h") = False by simp, ite_false]
      omega
  · have hd' : ¬ dn (tgt i) = 0 := by simpa [hi, hto₁, hdn₁] using hd
    rw [List.filter_cons_of_neg (by simpa using hd')] at hsize₁
    simp only [List.map_cons, scanPairs, List.foldl_cons, hd', ne_eq, not_false_eq_true,
      ite_true] at hR₁
    refine ⟨l₂, Φ₁, by simpa [hi, hnx₁] using hl₂, hsub₂, ?_, by omega, by omega⟩
    exact ⟨hnx₁, hto₁, hhe₁, hdn₁, hw₁, hR₁,
      hheap₁.congr rfl rfl (fun _ _ => rfl) rfl fun _ _ => rfl, hsize₁⟩

/-! ### The iterations of CAPFOREST -/

variable {H : Graph ℕ ℕ} {s s' : Memory} {adj : ℕ → List ℕ}

/-- The lists of the incident edges depend only on the arrays that represent them. -/
private theorem HasLists.congr_arrays (h : HasLists s H adj)
    (ha : ∀ a ∈ ["hnext", "hhead", "hedge", "hto"], s'.natArray a = s.natArray a) :
    HasLists s' H adj where
  chain := by rw [ha "hnext" (by simp), ha "hhead" (by simp)]; exact h.chain
  nodup := by rw [ha "hedge" (by simp)]; exact h.nodup
  mem_iff := by rw [ha "hedge" (by simp), ha "hto" (by simp)]; exact h.mem_iff
  sum_length_le := h.sum_length_le

/-- The edges with an end in `p`: those that are scanned when the nodes of `p` are. -/
private def touched (H : Graph ℕ ℕ) (p : List ℕ) : Set ℕ := {e | ∃ x ∈ p, ∃ y, H.IsLink e x y}

private theorem touched_subset (p : List ℕ) : touched H p ⊆ E(H) := by
  rintro e ⟨x, -, y, h⟩
  exact h.edge_mem

/-- The edges from `x` to the unscanned nodes are scanned with `x`, not before. -/
private theorem ncard_touched_append (hH : IsMultigraph H) (hs : HasLists s H adj) {p : List ℕ}
    {x : ℕ} (hx : x ∈ V(H)) (hxp : x ∉ p) {dn : ℕ → ℕ}
    (hdn : ∀ y ∈ V(H), dn y ≠ 0 ↔ y ∈ p ∨ y = x) :
    (touched H p).ncard +
      ((adj x).filter fun h => dn (s.natArray "hto" h) = 0).length ≤
        (touched H (p ++ [x])).ncard := by
  classical
  have hfin : ∀ p, (touched H p).Finite := fun p => hH.finite_edgeSet.subset (touched_subset p)
  set f := (adj x).filter fun h => dn (s.natArray "hto" h) = 0 with hf
  have hnd : (f.map (s.natArray "hedge")).Nodup :=
    (hs.nodup x hx).sublist (List.filter_sublist.map _)
  have hlen : f.length = ((f.map (s.natArray "hedge")).toFinset : Set ℕ).ncard := by
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd, List.length_map]
  have hlink : ∀ e ∈ f.map (s.natArray "hedge"), ∃ y, H.IsLink e x y ∧ y ∉ p := by
    intro e he
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 he
    rw [hf, List.mem_filter, decide_eq_true_iff] at hh
    have hl := (hs.mem_iff x hx _ _).1 ⟨h, hh.1, rfl, rfl⟩
    exact ⟨_, hl, fun hp => (hdn _ hl.right_mem).2 (.inl hp) hh.2⟩
  rw [hlen, ← Set.ncard_union_eq ?_ (hfin p) (Finset.finite_toSet _)]
  · refine Set.ncard_le_ncard (Set.union_subset ?_ ?_) (hfin _)
    · rintro e ⟨z, hz, y, h⟩
      exact ⟨z, by simp [hz], y, h⟩
    · intro e he
      obtain ⟨y, h, -⟩ := hlink e (by simpa using he)
      exact ⟨x, by simp, y, h⟩
  · rw [Set.disjoint_left]
    rintro e ⟨z, hz, y', h'⟩ he
    obtain ⟨y, h, hy⟩ := hlink e (by simpa using he)
    rcases h.left_eq_or_eq h' with rfl | rfl
    · exact hxp hz
    · rcases h'.left_eq_or_eq h with rfl | rfl
      · exact hxp hz
      · exact hy hz

/-- The memory between two iterations of CAPFOREST, when the nodes of `p` have been scanned and the
heap has the potential `Φ`. -/
private structure Scanned (H : Graph ℕ ℕ) (w : ℕ → ℝ) (adj : ℕ → List ℕ) (p : List ℕ) (Φ : ℕ)
    (s : Memory) : Prop where
  lists : HasLists s H adj
  weight : s.realArray "w" = w
  labels : PartialScan H w p (s.realArray "r") (s.realArray "q")
  done_iff : ∀ y ∈ V(H), s.natArray "done" y ≠ 0 ↔ y ∈ p
  heap : IsHeap (V(H).ncard + E(H).ncard) s (V(H) \ {x | x ∈ p}) (s.realArray "r") Φ
  size_le : s.nat "size" ≤ V(H).ncard + (touched H p).ncard

/-- An iteration of CAPFOREST scans a node `x` in amortized time `O(log (|V| + |E|))`, plus a
constant for each edge incident to `x`. -/
private theorem iteration_spec : ∃ C : ℕ, ∀ {H : Graph ℕ ℕ} {w : ℕ → ℝ} {adj : ℕ → List ℕ}
    {p : List ℕ} {Φ : ℕ} {s : Memory} {k : ℕ}, IsNetwork H w → Scanned H w adj p Φ s →
    p.length < V(H).ncard →
    Φ + C * (Nat.log 2 (V(H).ncard + E(H).ncard) + 1) + C * (2 * E(H).ncard) ≤
      k + C * (p.map fun x => (adj x).length).sum →
    wp (heapDeleteMax ;; "done"⟦"x"⟧ ≔ 𝟏 ;; capScanNode) (fun s' k' => ∃ x Φ',
      Scanned H w adj (p ++ [x]) Φ' s' ∧
      k + Φ' ≤ k' + Φ + C * (Nat.log 2 (V(H).ncard + E(H).ncard) + 1) + C * (adj x).length)
      s k := by
  obtain ⟨C₁, h₁⟩ := heapDeleteMax_spec
  obtain ⟨C₂, h₂⟩ := capScanNode_spec
  refine ⟨C₁ + 2 * C₂ + 1, ?_⟩
  intro H w adj p Φ s k hH hs hp hk
  have hne : (V(H) \ {x | x ∈ p}).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro h0
    rw [Set.sdiff_eq_empty] at h0
    have h1 := Set.ncard_le_ncard h0 (List.finite_toSet p)
    have h2 : {x | x ∈ p}.ncard ≤ p.length := by
      rw [← List.coe_toFinset, Set.ncard_coe_finset]
      exact List.toFinset_card_le p
    omega
  have hdel := @h₁ _ _ k _ _ _ hs.heap hne
  generalize Nat.log 2 (V(H).ncard + E(H).ncard) = L at hk hdel ⊢
  have hsum₀ := Nat.mul_le_mul_left (C₁ + 2 * C₂ + 1)
    (hs.lists.sum_length_le p hs.labels.nodup hs.labels.subset)
  have e₁ : (C₁ + 2 * C₂ + 1) * (L + 1) = C₁ * (L + 1) + 2 * (C₂ * (L + 1)) + (L + 1) := by ring
  have e₂ : C₂ ≤ C₂ * (L + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hsum (x : ℕ) (hx : x ∈ V(H)) (hxp : x ∉ p) :
      (C₁ + 2 * C₂ + 1) * (p.map fun x => (adj x).length).sum +
        (C₁ * (adj x).length + 2 * (C₂ * (adj x).length) + (adj x).length) ≤
          (C₁ + 2 * C₂ + 1) * (2 * E(H).ncard) := by
    have h := hs.lists.sum_length_le (x :: p) (List.nodup_cons.2 ⟨hxp, hs.labels.nodup⟩)
      (by simpa [hx] using hs.labels.subset)
    refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_left (C₁ + 2 * C₂ + 1) h)
    rw [List.map_cons, List.sum_cons]
    ring
  rw [wp_seq]
  refine wp_call (hdel (by omega)) ?_
  rintro s₁ k₁ ⟨Φ₁, hheap₁, ⟨hx, hxp⟩, hmax, hsize₁, hk₁⟩ hf
  have hr₁ := hf.realArray "r" (by decide)
  have hq₁ := hf.realArray "q" (by decide)
  have hw₁ := hf.realArray "w" (by decide)
  have hdone₁ := hf.natArray "done" (by decide)
  generalize hx' : s₁.nat "x" = x at hx hxp hmax hheap₁
  replace hxp : x ∉ p := hxp
  specialize hsum x hx hxp
  have hlists₁ : HasLists s₁ H adj := hs.lists.congr_arrays (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hf.natArray _ (by decide), hf.natArray _ (by decide), hf.natArray _ (by decide),
      hf.natArray _ (by decide)⟩)
  rw [wp_seq, wp_setNatArray]
  refine ⟨by omega, ?_⟩
  simp only [NatExpr.eval, hx', Nat.zero_add]
  have hdn : ∀ y ∈ V(H), Function.update (s₁.natArray "done") x 1 y ≠ 0 ↔ y ∈ p ∨ y = x := by
    intro y hy
    rcases eq_or_ne y x with rfl | hyx
    · simp
    · rw [Function.update_of_ne hyx, hdone₁, hs.done_iff y hy]
      simp [hyx]
  have hcount := ncard_touched_append hH.toIsMultigraph hlists₁ hx hxp hdn
  have hE := Set.ncard_le_ncard (touched_subset (H := H) (p ++ [x])) hH.finite_edgeSet
  have hsize := hs.size_le
  have hnode : NodeScan (s₁.natArray "hnext") (s₁.natArray "hto") (s₁.natArray "hedge")
      (Function.update (s₁.natArray "done") x 1) w (V(H) \ {y | y ∈ p ++ [x]})
      (V(H).ncard + E(H).ncard) (V(H).ncard + (touched H (p ++ [x])).ncard)
      (scanPairs w (fun y => Function.update (s₁.natArray "done") x 1 y ≠ 0)
        ((adj x).map fun h => (s₁.natArray "hedge" h, s₁.natArray "hto" h))
        (s.realArray "r", s.realArray "q")) (adj x) Φ₁ (s₁.setNatArray "done" x 1) := by
    refine ⟨by simp, by simp, by simp, by simp, by simp [hw₁, hs.weight], by simp [hr₁, hq₁],
      ?_, ?_⟩
    · have hX : V(H) \ {y | y ∈ p ++ [x]} = (V(H) \ {y | y ∈ p}) \ {x} := by
        ext y
        simp [and_assoc]
      rw [hX]
      refine hheap₁.congr rfl rfl (by simp) rfl fun _ _ => ?_
      simp [hr₁]
    · simp only [Memory.nat_setNatArray]
      omega
  have hlink : ∀ h ∈ adj x, H.IsLink (s₁.natArray "hedge" h) x (s₁.natArray "hto" h) :=
    fun h hh => (hlists₁.mem_iff x hx _ _).1 ⟨h, hh, rfl, rfl⟩
  refine Within.wp (h₂ hnode (by omega) ?_ ?_ ?_) (by omega) ?_
  · simpa [hx'] using hlists₁.chain x hx
  · intro h hh hd
    have hy := (hlink h hh).right_mem
    refine ⟨hy, fun hmem => (hdn _ hy).2 ?_ hd⟩
    simpa using hmem
  · exact fun h hh => (hH.capacity_pos _ (hlink h hh).edge_mem).le
  rintro s₃ k₃ ⟨Φ₃, hΦ₃, hnode₃⟩ hf₃ hk₃
  have hlabels : PartialScan H w (p ++ [x]) (s₃.realArray "r") (s₃.realArray "q") := by
    have h := hs.labels.append hH.toIsMultigraph hx hxp
      (fun y hy hyp => hmax y ⟨hy, hyp⟩)
      (L := (adj x).map fun h => (s₁.natArray "hedge" h, s₁.natArray "hto" h))
      (by simpa [List.map_map, Function.comp_def] using hlists₁.nodup x hx)
      (fun e y => by simpa using hlists₁.mem_iff x hx e y) hdn
    rw [← hnode₃.labels] at h
    exact h
  refine ⟨x, Φ₃, ⟨?_, hnode₃.weight, hlabels, ?_, hnode₃.heap, by simpa using hnode₃.size_le⟩, ?_⟩
  · refine hlists₁.congr_arrays ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨hnode₃.hnext, ?_, hnode₃.hedge, hnode₃.hto⟩
    simpa using hf₃.natArray "hhead" (by decide)
  · intro y hy
    rw [hnode₃.done, hdn y hy]
    simp
  · have e₃ : (C₁ + 2 * C₂ + 1) * (adj x).length =
        C₁ * (adj x).length + 2 * (C₂ * (adj x).length) + (adj x).length := by ring
    omega

/-! ### The insertions -/

/-- The memory when the first `j` nodes of the graph have been inserted in the heap. -/
private structure Inserted (H : Graph ℕ ℕ) (w : ℕ → ℝ) (adj : ℕ → List ℕ) (nd : ℕ → ℕ) (C j : ℕ)
    (s : Memory) : Prop where
  lists : HasLists s H adj
  weight : s.realArray "w" = w
  node : s.natArray "node" = nd
  zero : ∀ i < j, s.realArray "r" (nd i) = 0 ∧ s.natArray "done" (nd i) = 0
  heap : ∃ Φ ≤ C * j, IsHeap (V(H).ncard + E(H).ncard) s (nd '' {i | i < j}) (s.realArray "r") Φ
  size_eq : s.nat "size" = j

private theorem insertions_spec : ∃ C : ℕ, ∀ {H : Graph ℕ ℕ} {w : ℕ → ℝ} {adj : ℕ → List ℕ}
    {κ : ℕ → ℝ} {s : Memory}, Current s H → HasLists s H adj → s.realArray "w" = w →
    IsHeap (V(H).ncard + E(H).ncard) s ∅ κ 0 → s.nat "size" = 0 →
    Within (forLt "j" "N" (
        "y" ≔ "node"⟪"j"⟫ ;; "r"⟦"y"⟧ ≔ᵣ .zero ;; "done"⟦"y"⟧ ≔ 𝟎 ;; heapInsert))
      s ((C + 2) * V(H).ncard + 2) fun s' =>
        (∃ Φ ≤ C * V(H).ncard, Scanned H w adj [] Φ s') ∧ s'.nat "N" = V(H).ncard := by
  obtain ⟨C, hC⟩ := heapInsert_spec
  refine ⟨C + 3, ?_⟩
  intro H w adj κ s hs hlists hw hheap hsize
  have hN := hs.ncard_vertexSet
  have hbij := hs.bijOn_node
  rw [← hN] at hbij
  refine (Within.forLt (c := C + 3) (Inserted H w adj (s.natArray "node") (C + 3)) (by simp)
    hN.symm ?_ ?_).mono le_rfl ?_
  · refine ⟨hlists.congr_arrays fun _ _ => rfl, hw, rfl, by simp, ⟨0, by simp, ?_⟩, hsize⟩
    simpa using hheap.congr (s' := s.setNat "j" 0) (κ' := s.realArray "r") rfl rfl
      (fun _ _ => rfl) rfl (by simp)
  · rintro j s₁ hj hj₁ hN₁ ⟨hlists₁, hw₁, hnode₁, hzero₁, ⟨Φ₁, hΦ₁, hheap₁⟩, hsize₁⟩
    have hfresh : s.natArray "node" j ∉ s.natArray "node" '' {i | i < j} := by
      rintro ⟨i, hi, hij⟩
      have hi' : i < j := hi
      exact hi'.ne (hbij.injOn (show i < _ by omega) hj hij)
    apply Within.of_wp
    simp only [wp_seq, wp_setNat, wp_setNatArray, wp_setRealArray, NatExpr.eval, RealExpr.eval,
      hj₁, hnode₁, Memory.nat_setNat, Memory.nat_setRealArray, ite_true]
    refine ⟨by omega, by omega, by omega, ?_⟩
    refine Within.wp (hC (B := V(H).ncard + E(H).ncard) (Φ := Φ₁)
      (X := s.natArray "node" '' {i | i < j}) (κ := s₁.realArray "r") ?_ ?_ ?_) (by omega) ?_
    · exact hheap₁.congr rfl rfl (by simp) (by simp) fun _ _ => rfl
    · simpa using hfresh
    · simp only [Memory.nat_setNatArray, Memory.nat_setRealArray, Memory.nat_setNat,
        show ("size" = "y") = False by simp, ite_false]
      omega
    rintro s₂ k₂ ⟨hheap₂, hsize₂⟩ hf hk₂
    have hr := hf.realArray "r" (by decide)
    have hdone := hf.natArray "done" (by decide)
    simp only [Memory.nat_setNatArray, Memory.nat_setRealArray, Memory.nat_setNat, ite_true,
      show ("size" = "y") = False by simp, ite_false, Memory.realArray_setNatArray,
      Memory.realArray_setRealArray, Memory.realArray_setNat, Memory.natArray_setNatArray,
      Memory.natArray_setRealArray, Memory.natArray_setNat, Function.update_self]
      at hr hdone hheap₂ hsize₂
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨Φ₁ + C, ?_, ?_⟩, ?_⟩
    · simpa [hj₁] using hf.nat "j" (by decide)
    · simpa [hN₁] using hf.nat "N" (by decide)
    · refine hlists₁.congr_arrays ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using hf.natArray "hnext" (by decide)
      · simpa using hf.natArray "hhead" (by decide)
      · simpa using hf.natArray "hedge" (by decide)
      · simpa using hf.natArray "hto" (by decide)
    · simpa [hw₁] using hf.realArray "w" (by decide)
    · simpa [hnode₁] using hf.natArray "node" (by decide)
    · intro i hi
      rw [Memory.realArray_setNat, Memory.natArray_setNat, hr, hdone]
      rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi | rfl
      · have hij : s.natArray "node" i ≠ s.natArray "node" j := fun h => hfresh ⟨i, hi, h⟩
        rw [Function.update_of_ne hij, Function.update_of_ne hij]
        exact hzero₁ i hi
      · simp
    · rw [Nat.mul_succ]
      omega
    · have hX : s.natArray "node" '' {i | i < j + 1} =
          insert (s.natArray "node" j) (s.natArray "node" '' {i | i < j}) := by
        rw [← Set.image_insert_eq]
        congr 1
        ext i
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
        omega
      rw [hX]
      refine hheap₂.congr rfl rfl (fun _ _ => rfl) rfl fun _ _ => ?_
      rw [Memory.realArray_setNat, hr]
    · simp only [Memory.nat_setNat, show ("size" = "j") = False by simp, ite_false]
      omega
  · rintro s₁ ⟨⟨hlists₁, hw₁, hnode₁, hzero₁, ⟨Φ₁, hΦ₁, hheap₁⟩, hsize₁⟩, hN₁, -⟩
    have hzero : ∀ y ∈ V(H), s₁.realArray "r" y = 0 ∧ s₁.natArray "done" y = 0 := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := hbij.surjOn hy
      exact hzero₁ i hi
    refine ⟨⟨Φ₁, hΦ₁, hlists₁, hw₁, partialScan_nil fun y hy => (hzero y hy).1, ?_, ?_, ?_⟩, hN₁⟩
    · intro y hy
      simp [(hzero y hy).2]
    · rw [hbij.image_eq] at hheap₁
      simpa using hheap₁
    · omega

/-! ### The whole program -/

/-- `n log (n + m) = O(m + n log n)`: if `n + m ≥ 2 ^ t n`, then `m ≥ t n`. -/
private theorem mul_log_add_le {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    n * (Nat.log 2 (n + m) + 1) ≤ 3 * (m + n * Nat.log 2 n) := by
  have ha : 1 ≤ Nat.log 2 n := Nat.log_pos (by omega) hn
  have hna : n ≤ n * Nat.log 2 n := Nat.le_mul_of_pos_right _ ha
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
  have hle : 2 ^ Nat.log 2 (n + m) ≤ n + m := Nat.pow_log_le_self 2 (by omega)
  rcases le_total (Nat.log 2 (n + m)) (Nat.log 2 n + 1) with h | h
  · have := Nat.mul_le_mul_left n h
    rw [Nat.mul_succ] at this
    rw [Nat.mul_succ]
    omega
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h
    have h1 : n * (t + 1) ≤ n + m :=
      calc n * (t + 1) ≤ 2 ^ (Nat.log 2 n + 1) * 2 ^ t :=
            Nat.mul_le_mul hlt.le (Nat.lt_two_pow_self (n := t))
        _ = 2 ^ Nat.log 2 (n + m) := by rw [ht, ← pow_add]
        _ ≤ n + m := hle
    rw [ht]
    have h2 : n * (Nat.log 2 n + 1 + t + 1) = n * Nat.log 2 n + n + n * (t + 1) := by ring
    omega

private theorem Scanned.setNat {w : ℕ → ℝ} {p : List ℕ} {Φ : ℕ} (h : Scanned H w adj p Φ s)
    {x : String} (hx : "size" ≠ x) (hx' : "roots" ≠ x) (v : ℕ) :
    Scanned H w adj p Φ (s.setNat x v) where
  lists := h.lists.congr_arrays fun _ _ => rfl
  weight := h.weight
  labels := h.labels
  done_iff := h.done_iff
  heap := h.heap.congr (by simp [hx]) (by simp [hx']) (fun _ _ => rfl) rfl fun _ _ => rfl
  size_le := by simpa [hx] using h.size_le

/-- The loop of CAPFOREST: `|V|` iterations, which together take a constant for each entry of the
lists of incident edges, and `O(log (|V| + |E|))` for each node. -/
private theorem scanLoop_spec : ∃ C : ℕ, ∀ {H : Graph ℕ ℕ} {w : ℕ → ℝ} {adj : ℕ → List ℕ} {Φ : ℕ}
    {s : Memory}, IsNetwork H w → Scanned H w adj [] Φ s → s.nat "N" = V(H).ncard →
    Within (forLt "j" "N" (heapDeleteMax ;; "done"⟦"x"⟧ ≔ 𝟏 ;; capScanNode)) s
      (Φ + C * (V(H).ncard * (Nat.log 2 (V(H).ncard + E(H).ncard) + 1)) + C * E(H).ncard + 2)
      fun s' => ∃ l, IsScan H w l (s'.realArray "q") := by
  obtain ⟨C, hC⟩ := iteration_spec
  refine ⟨2 * C + 2, ?_⟩
  intro H w adj Φ s hH hs hN
  have hiter := @hC H w adj
  generalize Nat.log 2 (V(H).ncard + E(H).ncard) = L at hiter ⊢
  apply Within.of_wp
  refine wp_forLt (fun j s k => ∃ p Φ d, p.length = j ∧ j + d = V(H).ncard ∧
    Scanned H w adj p Φ s ∧ Φ + d * (C * (L + 1) + 2) + C * (2 * E(H).ncard) + 1 ≤
      k + C * (p.map fun x => (adj x).length).sum) (by simp) hN ⟨by omega, ?_⟩ ?_ ?_
  · refine ⟨[], Φ, V(H).ncard, rfl, by omega, hs.setNat (by simp) (by simp) 0, ?_⟩
    have h : (2 * C + 2) * (V(H).ncard * (L + 1)) + (2 * C + 2) * E(H).ncard =
      V(H).ncard * (C * (L + 1) + 2) + C * (2 * E(H).ncard) +
        (V(H).ncard * (C * (L + 1)) + 2 * (V(H).ncard * L) + 2 * E(H).ncard) := by ring
    simp only [List.map_nil, List.sum_nil]
    omega
  · rintro j s₁ k₁ hj hj₁ hN₁ ⟨p, Φ₁, d, rfl, hd, hs₁, hk₁⟩
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have hsum := Nat.mul_le_mul_left C
      (hs₁.lists.sum_length_le p hs₁.labels.nodup hs₁.labels.subset)
    rw [Nat.succ_mul] at hk₁
    refine ⟨by omega, wp_call (hiter hH hs₁ hj (by omega)) ?_⟩
    rintro s₂ k₂ ⟨x, Φ₂, hs₂, hk₂⟩ hf
    have hsum₂ := Nat.mul_le_mul_left C
      (hs₂.lists.sum_length_le (p ++ [x]) hs₂.labels.nodup hs₂.labels.subset)
    have h : C * ((p ++ [x]).map fun x => (adj x).length).sum =
        C * (p.map fun x => (adj x).length).sum + C * (adj x).length := by
      simp [Nat.mul_add]
    rw [h] at hsum₂
    refine ⟨(hf.nat "j" (by decide)).trans hj₁, (hf.nat "N" (by decide)).trans hN₁, by omega,
      p ++ [x], Φ₂, d, by simp, by omega, hs₂.setNat (by simp) (by simp) _, ?_⟩
    rw [h]
    omega
  · rintro s₁ k₁ - - ⟨p, Φ₁, d, hp, hd, hs₁, hk₁⟩
    have hsum := Nat.mul_le_mul_left C
      (hs₁.lists.sum_length_le p hs₁.labels.nodup hs₁.labels.subset)
    refine ⟨by omega, p, hs₁.labels.isScan fun x hx => ?_⟩
    have h : (p.toFinset : Set ℕ) = V(H) := by
      refine Set.eq_of_subset_of_ncard_le (fun x hx => hs₁.labels.subset x (by simpa using hx)) ?_
        hH.finite_vertexSet
      rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hs₁.labels.nodup, hp]
    rw [← h] at hx
    simpa using hx

/-- `capforest` computes the labels of a scan of the current graph with the capacities `w`, in time
`O(|E| + |V| log |V|)`. -/
theorem capforest_spec : ∃ C : ℕ, ∀ (s : Memory) (H : Graph ℕ ℕ),
    IsNetwork H (s.realArray "w") → Current s H →
      Within capforest s (C * (E(H).ncard + V(H).ncard * Nat.log 2 V(H).ncard)) fun s' =>
        ∃ l, IsScan H (s.realArray "w") l (s'.realArray "q") := by
  obtain ⟨C₁, h₁⟩ := buildLists_spec
  obtain ⟨C₂, h₂⟩ := heapInit_spec
  obtain ⟨C₃, h₃⟩ := insertions_spec
  obtain ⟨C₄, h₄⟩ := scanLoop_spec
  refine ⟨2 * C₁ + 3 * C₂ + 2 * C₃ + 4 * C₄ + 6, ?_⟩
  intro s H hH hs
  have hn := hH.two_le_ncard
  have hlog := mul_log_add_le hn E(H).ncard
  have hN : V(H).ncard ≤ V(H).ncard * Nat.log 2 V(H).ncard :=
    Nat.le_mul_of_pos_right _ (Nat.log_pos (by omega) hn)
  refine (Within.of_wp (T := C₁ * (V(H).ncard + E(H).ncard) + C₂ * (V(H).ncard + E(H).ncard + 1) +
    ((C₃ + 2) * V(H).ncard + 2) + (C₃ * V(H).ncard +
      C₄ * (V(H).ncard * (Nat.log 2 (V(H).ncard + E(H).ncard) + 1)) + C₄ * E(H).ncard + 2))
        ?_).mono ?_ fun _ h => h
  · rw [capforest, wp_seq]
    refine (h₁ s H hH.toIsMultigraph hs).wp (by omega) ?_
    rintro s₁ k₁ ⟨adj, hlists₁⟩ hf₁ hk₁
    have hs₁ : Current s₁ H := hs.frame hf₁ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have hinit := h₂ s₁ 0
    rw [← hs₁.ncard_vertexSet, ← hs₁.ncard_edgeSet] at hinit
    rw [wp_seq]
    refine hinit.wp (by omega) ?_
    rintro s₂ k₂ ⟨hheap₂, hsize₂⟩ hf₂ hk₂
    have hs₂ : Current s₂ H := hs₁.frame hf₂ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have hlists₂ : HasLists s₂ H adj := hlists₁.congr_arrays (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hf₂.natArray _ (by decide), hf₂.natArray _ (by decide),
        hf₂.natArray _ (by decide), hf₂.natArray _ (by decide)⟩)
    have hw₂ : s₂.realArray "w" = s.realArray "w" :=
      (hf₂.realArray _ (by decide)).trans (hf₁.realArray _ (by decide))
    rw [wp_seq]
    refine (h₃ hs₂ hlists₂ hw₂ hheap₂ hsize₂).wp (by omega) ?_
    rintro s₃ k₃ ⟨⟨Φ, hΦ, hs₃⟩, hN₃⟩ - hk₃
    exact (h₄ hH hs₃ hN₃).wp (by omega) fun _ _ h _ _ => h
  · nlinarith

end Nagamochi1992.Programs
