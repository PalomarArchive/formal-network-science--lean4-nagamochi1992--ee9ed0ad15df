module

public import Mathlib.Data.Nat.Count
public import Nagamochi1992.Section5.Mincut
public import Nagamochi1992.Programs.Chain
public import Nagamochi1992.Programs.Merge

/-! # Preparations and results of the programs -/

@[expose] public section

namespace Nagamochi1992.Programs

open Graph

variable {s : Memory} {G : Graph ℕ ℕ}

/-! ### Cuts -/

/-- `markCut` marks the edges between the nodes marked by `side` and the others, in time
`O(|E| + 1)`. -/
theorem markCut_spec : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ), IsMultigraph G → s.HoldsGraph G →
    SideIsBinary s → Within markCut s (C * (E(G).ncard + 1)) fun s' =>
      s'.markedEdges G = G.edgeCut (markedSide s) ∧
        ∀ e ∈ E(G), s'.natArray "F" e = 0 ∨ s'.natArray "F" e = 1 := by
  refine ⟨4, fun s G hG h hside => ?_⟩
  rw [ncard_edgeSet_of_holds h]
  have hmem : ∀ e, e ∈ G.edgeCut (markedSide s) ↔ e ∈ E(G) ∧
      s.natArray "side" (s.natArray "u" e) ≠ s.natArray "side" (s.natArray "v" e) := by
    intro e
    constructor
    · intro he
      have heE := edgeCut_subset_edgeSet he
      refine ⟨heE, ?_⟩
      obtain ⟨x, y, hxy, hx, hy⟩ := mem_edgeCut_iff.1 he
      have hy' : s.natArray "side" y ≠ 1 := fun h' =>
        hy ⟨(holds_mem_vertexSet h).1 hxy.right_mem, h'⟩
      rcases (h.isLink e heE).eq_and_eq_or_eq_and_eq hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, hx.2]; exact hy'.symm
      · rw [h1, h2, hx.2]; exact hy'
    · rintro ⟨heE, hne⟩
      have hl := h.isLink e heE
      have hu := (holds_mem_vertexSet h).1 hl.left_mem
      have hv := (holds_mem_vertexSet h).1 hl.right_mem
      rcases hside _ hu with h0 | h1
      · have h1 : s.natArray "side" (s.natArray "v" e) = 1 :=
          (hside _ hv).resolve_left fun h' => hne (h0.trans h'.symm)
        exact mem_edgeCut_iff.2 ⟨_, _, hl.symm, ⟨hv, h1⟩,
          fun h' => absurd (h0.symm.trans h'.2) (by simp)⟩
      · exact mem_edgeCut_iff.2 ⟨_, _, hl, ⟨hu, h1⟩, fun h' => hne (h1.trans h'.2.symm)⟩
  rw [markCut]
  refine (Within.forLt (c := 2) (N := s.nat "m") (fun j s' =>
    s'.natArray "u" = s.natArray "u" ∧ s'.natArray "v" = s.natArray "v" ∧
      s'.natArray "side" = s.natArray "side" ∧ ∀ e < j, s'.natArray "F" e =
        if s.natArray "side" (s.natArray "u" e) = s.natArray "side" (s.natArray "v" e)
          then 0 else 1) (by simp) rfl (by simp) ?_).mono (by omega) ?_
  · rintro j s' hj he hm ⟨hu, hv, hs, hI⟩
    apply Within.of_wp
    have key : ∀ i, i < j + 1 → i ≠ j → s'.natArray "F" i =
        if s.natArray "side" (s.natArray "u" i) = s.natArray "side" (s.natArray "v" i)
          then 0 else 1 := fun i hi hij => hI i (by omega)
    simp only [wp_cond, wp_setNatArray, NatExpr.eval, Test.Holds, he, hu, hv, hs]
    refine ⟨by omega, fun ht => ⟨by omega, by simp [he], by simp [hm], by simp [hu], by simp [hv],
      by simp [hs], fun i hi => ?_⟩, fun ht => ⟨by omega, by simp [he], by simp [hm], by simp [hu],
        by simp [hv], by simp [hs], fun i hi => ?_⟩⟩ <;>
    · by_cases hij : i = j
      · subst hij
        simp [ht]
      · simp only [Memory.natArray_setNat, Memory.natArray_setNatArray, ite_true,
          Function.update_of_ne hij, key i hi hij]
  · rintro s' ⟨⟨-, -, -, hI⟩, -, -⟩
    refine ⟨?_, fun e he => ?_⟩
    · ext e
      rw [hmem, Memory.markedEdges, Set.mem_ofPred_eq]
      refine and_congr_right fun he => ?_
      rw [hI e ((holds_mem_edgeSet h).1 he)]
      split_ifs with h' <;> simp [h']
    · rw [hI e ((holds_mem_edgeSet h).1 he)]
      split_ifs <;> simp

/-- `disconnected` returns the edge-connectivity and a minimum cut of a disconnected graph, in time
`O(|E| + 1)`. -/
theorem disconnected_spec : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ), IsMultigraph G →
    s.HoldsGraph G → ¬ Connected G → Within disconnected s (C * (E(G).ncard + 1)) fun s' =>
      s'.nat "k" = edgeConnectivity G ∧ IsMinimumCut G (s'.markedEdges G) := by
  refine ⟨3, fun s G hG h hc => ?_⟩
  rw [ncard_edgeSet_of_holds h]
  have hcut : IsCut G ∅ := ⟨Set.empty_subset _, by simpa using hc⟩
  have h0 : edgeConnectivity G = 0 := by simpa using edgeConnectivity_le_ncard hG hcut
  apply Within.of_wp
  rw [disconnected, wp_seq, wp_setNat]
  refine ⟨by omega, (Within.forLt (c := 1) (N := s.nat "m") (fun j s' => s'.nat "k" = 0 ∧
    ∀ e < j, s'.natArray "F" e = 0) (by simp) (by simp) (by simp) ?_).wp (by omega) ?_⟩
  · rintro j s' hj he hm ⟨hk, hI⟩
    apply Within.of_wp
    simp only [wp_setNatArray, NatExpr.eval, he]
    refine ⟨by omega, by simp [he], by simp [hm], by simp [hk], fun i hij => ?_⟩
    simp only [Memory.natArray_setNat, Memory.natArray_setNatArray, ite_true, Function.update_apply]
    split_ifs
    · rfl
    · exact hI i (by omega)
  · rintro s' k ⟨⟨hk, hI⟩, -, -⟩ - -
    have : s'.markedEdges G = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun e he => ?_
      have := hI e ((holds_mem_edgeSet h).1 he.1)
      have := he.2
      omega
    rw [this, hk, h0]
    exact ⟨rfl, hcut, fun F' _ => by simp⟩

/-- `countCut` counts the marked edges, in time `O(|E| + 1)`. -/
theorem countCut_spec : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ), IsMultigraph G → s.HoldsGraph G →
    (∀ e ∈ E(G), s.natArray "F" e = 0 ∨ s.natArray "F" e = 1) →
      Within countCut s (C * (E(G).ncard + 1)) fun s' => s'.nat "k" = (s.markedEdges G).ncard := by
  refine ⟨4, fun s G hG h hF => ?_⟩
  rw [ncard_edgeSet_of_holds h]
  apply Within.of_wp
  rw [countCut, wp_seq, wp_setNat]
  refine ⟨by omega, (Within.forLt (c := 2) (N := s.nat "m") (fun j s' =>
    s'.natArray "F" = s.natArray "F" ∧ s'.nat "k" = Nat.count (fun e => s.natArray "F" e = 1) j)
    (by simp) (by simp) (by simp) ?_).wp (by omega) ?_⟩
  · rintro j s' hj he hm ⟨hF', hk⟩
    apply Within.of_wp
    have hFj := hF j ((holds_mem_edgeSet h).2 hj)
    simp only [wp_cond, wp_skip, wp_setNat, NatExpr.eval, Test.Holds, he, hF', Nat.count_succ]
    refine ⟨by omega, fun ht => ⟨by omega, by simp, by simp [hm], by simp [hF'], ?_⟩,
      fun ht => ⟨by omega, by simp [he], by simp [hm], by simp [hF'], ?_⟩⟩
    · simp [ht, hk]
    · simp [hFj.resolve_left ht, hk]
  · rintro s' k ⟨⟨-, hk⟩, -, -⟩ - -
    rw [hk, Nat.count_eq_card_filter_range, ← Set.ncard_coe_finset]
    congr 1
    ext e
    simp [Memory.markedEdges, holds_mem_edgeSet h]

/-- A graph with `|E| < |V| - 1` is disconnected. -/
theorem not_connected_of_card_lt (hG : IsMultigraph G) (h : E(G).ncard + 1 < V(G).ncard) :
    ¬ Connected G := by
  intro hc
  have key : ∀ k, k + 1 ≤ V(G).ncard → ∃ X ⊆ V(G), ∃ F ⊆ E(G), X.ncard = k + 1 ∧ F.ncard = k ∧
      ∀ e ∈ F, ∀ x y, G.IsLink e x y → x ∈ X := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨x, hx⟩ := hG.nonempty_vertexSet
      exact ⟨{x}, by simpa using hx, ∅, by simp, by simp, by simp, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨X, hXV, F, hFE, hX, hF, hFX⟩ := ih (by omega)
      obtain ⟨x, hx⟩ : X.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨y, hy, hyX⟩ := Set.exists_of_ssubset
        (hXV.ssubset_of_ne fun h => by rw [h] at hX; omega)
      have hne : (G.edgeCut X).Nonempty := Set.ne_empty_iff_nonempty.1 fun h0 =>
        hyX ((hc x (hXV hx) y hy).mem_of_edgeCut_eq_empty h0 hx)
      obtain ⟨e, he⟩ := hne
      obtain ⟨u, v, huv, hu, hv⟩ := mem_edgeCut_iff.1 he
      have heF : e ∉ F := fun h => hv (hFX e h v u huv.symm)
      refine ⟨insert v X, Set.insert_subset huv.right_mem hXV, insert e F,
        Set.insert_subset huv.edge_mem hFE, ?_, ?_, ?_⟩
      · rw [Set.ncard_insert_of_notMem hv (hG.finite_vertexSet.subset hXV), hX]
      · rw [Set.ncard_insert_of_notMem heF (hG.finite_edgeSet.subset hFE), hF]
      · rintro e' (rfl | he') a b hab
        · rcases huv.eq_and_eq_or_eq_and_eq hab with ⟨rfl, -⟩ | ⟨-, rfl⟩
          · exact .inr hu
          · exact .inl rfl
        · exact .inr (hFX e' he' a b hab)
  obtain ⟨-, -, F, hFE, -, hF, -⟩ := key (V(G).ncard - 1) (by omega)
  have := Set.ncard_le_ncard hFE hG.finite_edgeSet
  omega

/-! ### The lists of the edges of each label -/

/-- The lists of the edges of each label: for `i ≤ |E|`, that of the edges `e` with `q e = i` starts
at `lhead[i]`. -/
def HasClasses (s : Memory) (G : Graph ℕ ℕ) (q : ℕ → ℕ) : Prop :=
  ∀ i ≤ E(G).ncard, ∃ l : List ℕ, Chain (s.natArray "lnext") (s.natArray "lhead" i) l ∧ l.Nodup ∧
    ∀ e, e ∈ l ↔ e ∈ E(G) ∧ q e = i

/-- `buildClasses` makes the lists of the edges of each label, in time `O(|E| + 1)`. -/
theorem buildClasses_spec : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ), IsMultigraph G →
    s.HoldsGraph G → (∀ e ∈ E(G), s.natArray "q" e ≤ E(G).ncard) →
      Within buildClasses s (C * (E(G).ncard + 1)) fun s' => HasClasses s' G (s.natArray "q") := by
  refine ⟨8, fun s G hG h hq => ?_⟩
  simp only [HasClasses, ncard_edgeSet_of_holds h] at hq ⊢
  simp only [h.edgeSet_eq, Set.mem_ofPred_eq] at hq ⊢
  apply Within.of_wp
  rw [buildClasses, wp_seq, wp_setNat, wp_seq]
  refine ⟨by omega, wp_loop (fun s' k => s'.nat "m" = s.nat "m" ∧
    s'.natArray "q" = s.natArray "q" ∧ s'.nat "i" ≤ s.nat "m" + 1 ∧
      (∀ i < s'.nat "i", s'.natArray "lhead" i = 0) ∧
        3 * (s.nat "m" + 1 - s'.nat "i") + 4 * s.nat "m" + 3 ≤ k)
    ⟨by simp, by simp, by simp, by simp, by simp; omega⟩ ?_⟩
  rintro s₁ k₁ ⟨hm, hq₁, hi, h0, hk₁⟩
  simp only [wp_seq, wp_setNatArray, wp_setNat, NatExpr.eval, Test.Holds, hm]
  refine ⟨by omega, fun ht => ⟨by omega, by omega, by simp [hm], by simp [hq₁], by simp; omega,
    fun i hi' => ?_, by simp; omega⟩, fun ht => (Within.forLt (c := 2) (N := s.nat "m")
      (fun j s' => s'.natArray "q" = s.natArray "q" ∧ ∀ i ≤ s.nat "m", ∃ l : List ℕ,
        Chain (s'.natArray "lnext") (s'.natArray "lhead" i) l ∧ l.Nodup ∧
          ∀ e, e ∈ l ↔ e < j ∧ s.natArray "q" e = i) (by simp) hm ?_ ?_).wp (by omega)
      fun s' _ hs' _ _ => hs'.1.2⟩
  · simp only [Memory.nat_setNat, ite_true, Memory.nat_setNatArray] at hi'
    simp only [Memory.natArray_setNat, Memory.natArray_setNatArray, ite_true,
      Function.update_apply]
    split_ifs
    · rfl
    · exact h0 i (by omega)
  · exact ⟨by simp [hq₁], fun i hi' => ⟨[], by simpa [Chain] using h0 i (by omega), by simp,
      by simp⟩⟩
  · rintro j s' hj he hm' ⟨hq', hI⟩
    apply Within.of_wp
    simp only [wp_seq, wp_setNatArray, NatExpr.eval, Memory.natArray_setNatArray,
      Memory.nat_setNatArray, he, hq']
    refine ⟨by omega, by omega, by simp, by simp [hm'], by simp [hq'], fun i hi' => ?_⟩
    obtain ⟨l, hl, hnd, hmem⟩ := hI i hi'
    have hjl : j ∉ l := fun h => by have := (hmem j).1 h; omega
    by_cases hij : i = s.natArray "q" j
    · subst hij
      refine ⟨j :: l, ⟨by simp, ?_⟩, List.nodup_cons.2 ⟨hjl, hnd⟩, fun e => ?_⟩
      · simpa using hl.update hjl
      · rw [List.mem_cons, hmem]
        constructor
        · rintro (rfl | h)
          · exact ⟨by omega, rfl⟩
          · exact ⟨by omega, h.2⟩
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h1 | h1
          · exact .inr ⟨h1, h2⟩
          · exact .inl h1
    · refine ⟨l, by simpa [Function.update_of_ne hij] using hl.update hjl, hnd, fun e => ?_⟩
      rw [hmem]
      constructor
      · exact fun h => ⟨by omega, h.2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨lt_of_le_of_ne (by omega) ?_, h2⟩
        rintro rfl
        exact hij h2.symm

/-! ### `loadPrefix` -/

/-- The inner loop of `loadPrefix`: the edges of the list `l` that starts at `c` are appended to the
list of the edges of the current graph. -/
private theorem loadClass_within (l : List ℕ) (s : Memory)
    (hl : Chain (s.natArray "lnext") (s.nat "c") l) (hnd : l.Nodup) :
    Within (.loop (𝟎 <ₙ "c") (
      "e" ≔ .pred "c" ;;
      "a"⟦"e"⟧ ≔ "u"⟪"e"⟫ ;;
      "b"⟦"e"⟧ ≔ "v"⟪"e"⟫ ;;
      "eid"⟦"M"⟧ ≔ "e" ;;
      "M" ≔ .succ "M" ;;
      "c" ≔ "lnext"⟪"e"⟫)) s (7 * l.length + 1) fun s' =>
        (List.range (s'.nat "M")).map (s'.natArray "eid") =
          (List.range (s.nat "M")).map (s.natArray "eid") ++ l ∧
        ∀ e, (e ∈ l → s'.natArray "a" e = s.natArray "u" e ∧
            s'.natArray "b" e = s.natArray "v" e) ∧
          (e ∉ l → s'.natArray "a" e = s.natArray "a" e ∧
            s'.natArray "b" e = s.natArray "b" e) := by
  induction l generalizing s with
  | nil =>
    have hl : s.nat "c" = 0 := hl
    apply Within.of_wp
    exact wp_loop_unfold (by omega) (fun h => by simp [hl] at h) fun _ => by simp
  | cons e l ih =>
    obtain ⟨hc, hl⟩ := hl
    obtain ⟨hel, hnd⟩ := List.nodup_cons.1 hnd
    apply Within.of_wp
    refine wp_loop_unfold (by omega) (fun _ => ?_) fun h => by simp [hc] at h
    simp only [wp_seq, wp_setNatArray, wp_setNat, NatExpr.eval, List.length_cons]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      (ih _ (by simpa [hc] using hl) hnd).wp (by omega) ?_⟩
    rintro s' k' ⟨hmap, hab⟩ - -
    simp only [Memory.nat_setNat, Memory.nat_setNatArray, Memory.natArray_setNat,
      Memory.natArray_setNatArray, hc] at hmap hab
    simp only [String.reduceEq, ite_true, ite_false, Nat.add_sub_cancel, List.map_range_succ_update]
      at hmap hab
    refine ⟨by simpa using hmap, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
    · rcases List.mem_cons.1 hi with rfl | hi
      · simpa using (hab i).2 hel
      · exact (hab i).1 hi
    · rw [List.mem_cons, not_or] at hi
      simpa [Function.update_of_ne hi.1] using (hab i).2 hi.2

/-- `loadPrefix` makes `G_K = (V, E_1 ∪ ⋯ ∪ E_K)` the current graph, in time `O(K|V|)`, where the
sets `E_i` are those returned by FOREST. -/
theorem loadPrefix_spec : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ) (l : List ℕ) (q : ℕ → ℕ),
    IsMultigraph G → s.HoldsGraph G → Forest G l (fun i => {e ∈ E(G) | q e = i}) →
      HasClasses s G q → 1 ≤ s.nat "K" →
        Within loadPrefix s (C * (s.nat "K" * V(G).ncard)) fun s' =>
          Current s' (prefixGraph G (fun i => {e ∈ E(G) | q e = i}) (s.nat "K")) := by
  refine ⟨14, fun s G l q hG h hforest hcl hK => ?_⟩
  obtain ⟨hpart, hcard⟩ := lemma3_2_partition hG hforest
  have hn := ncard_vertexSet_of_holds h
  have hm := ncard_edgeSet_of_holds h
  have h2 := hG.two_le_ncard
  have hq : ∀ e ∈ E(G), 1 ≤ q e ∧ q e ≤ s.nat "m" := by
    intro e he
    have := he
    rw [← hpart.iUnion_eq] at this
    simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop, Set.mem_ofPred_eq] at this
    obtain ⟨i, hi, -, rfl⟩ := this
    omega
  rw [HasClasses, hm] at hcl
  choose! cls hcls using hcl
  have hlen : ∀ i ≤ s.nat "m", (cls i).length ≤ s.nat "n" - 1 := by
    intro i hi
    obtain ⟨-, hnd, hmem⟩ := hcls i hi
    refine le_trans (le_of_eq ?_) ((hcard i).trans_eq (by rw [hn]))
    rw [← List.toFinset_card_of_nodup hnd, ← Set.ncard_coe_finset]
    congr 1
    ext e
    simp [hmem]
  rw [hn] at h2 ⊢
  have hmul : 1 * s.nat "n" ≤ s.nat "K" * s.nat "n" := Nat.mul_le_mul_right _ hK
  obtain ⟨T, hT⟩ : ∃ T, T = min (s.nat "m") (s.nat "K") := ⟨_, rfl⟩
  have hmul' : (7 * (s.nat "n" - 1) + 2 + 2) * T ≤ 7 * (s.nat "K" * s.nat "n") := by
    calc _ ≤ (7 * s.nat "n") * s.nat "K" := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  apply Within.of_wp
  rw [loadPrefix, wp_seq]
  refine (loadNodes_within s).wp (by omega) ?_
  rintro s₁ k₁ ⟨hN, hnode⟩ hf hk₁
  have hm₁ : s₁.nat "m" = s.nat "m" := hf.nat _ (by decide)
  have hK₁ : s₁.nat "K" = s.nat "K" := hf.nat _ (by decide)
  have hu₁ : s₁.natArray "u" = s.natArray "u" := hf.natArray _ (by decide)
  have hv₁ : s₁.natArray "v" = s.natArray "v" := hf.natArray _ (by decide)
  have hh₁ : s₁.natArray "lhead" = s.natArray "lhead" := hf.natArray _ (by decide)
  have hx₁ : s₁.natArray "lnext" = s.natArray "lnext" := hf.natArray _ (by decide)
  clear hf
  have key : ∀ (s₂ : Memory) (k₂ : ℕ), (∀ x, x ≠ "l" → x ≠ "M" → s₂.nat x = s₁.nat x) →
      s₂.nat "l" = T → s₂.nat "M" = 0 → s₂.natArray = s₁.natArray →
      7 * (s.nat "K" * s.nat "n") + 2 ≤ k₂ →
      wp (.forLt "i" "l" (
        "c" ≔ "lhead"⟪.succ "i"⟫ ;;
        .loop (𝟎 <ₙ "c") (
          "e" ≔ .pred "c" ;;
          "a"⟦"e"⟧ ≔ "u"⟪"e"⟫ ;;
          "b"⟦"e"⟧ ≔ "v"⟪"e"⟫ ;;
          "eid"⟦"M"⟧ ≔ "e" ;;
          "M" ≔ .succ "M" ;;
          "c" ≔ "lnext"⟪"e"⟫))) (fun s' _ =>
          Current s' (prefixGraph G (fun i => {e ∈ E(G) | q e = i}) (s.nat "K"))) s₂ k₂ := by
    intro s₂ k₂ hnat hl hM harr hk₂
    refine (Within.forLt (c := 7 * (s.nat "n" - 1) + 2) (N := T) (fun j s' =>
      s'.nat "N" = s.nat "n" ∧ s'.natArray "node" = s₁.natArray "node" ∧
      s'.natArray "u" = s.natArray "u" ∧ s'.natArray "v" = s.natArray "v" ∧
      s'.natArray "lhead" = s.natArray "lhead" ∧ s'.natArray "lnext" = s.natArray "lnext" ∧
      ∃ L : List ℕ, (List.range (s'.nat "M")).map (s'.natArray "eid") = L ∧ L.Nodup ∧
        (∀ e, e ∈ L ↔ e ∈ E(G) ∧ q e ≤ j) ∧
        ∀ e ∈ L, s'.natArray "a" e = s.natArray "u" e ∧ s'.natArray "b" e = s.natArray "v" e)
      (by simp) hl ?_ ?_).wp (by omega) ?_
    · refine ⟨by simp [hnat, hN], by simp [harr], by simp [harr, hu₁], by simp [harr, hv₁],
        by simp [harr, hh₁], by simp [harr, hx₁], [], by simp [hM], by simp, fun e => ?_, by simp⟩
      simp only [List.not_mem_nil, false_iff, not_and]
      intro he
      have := hq e he
      omega
    · rintro j s' hj hi hl' ⟨hN', hnode', hu, hv, hh, hx, L, hL, hLnd, hLmem, hLab⟩
      obtain ⟨hchain, hnd, hmem⟩ := hcls (j + 1) (by omega)
      apply Within.of_wp
      rw [wp_seq, wp_setNat]
      refine ⟨by omega, (loadClass_within (cls (j + 1)) _ (by simpa [hi, hh, hx] using hchain)
        hnd).wp ?_ ?_⟩
      · have := hlen (j + 1) (by omega)
        omega
      · rintro s₃ k₃ ⟨hmap, hab⟩ hf -
        have fi := hf.nat "i" (by simp [Program.natWrites])
        have fl := hf.nat "l" (by simp [Program.natWrites])
        have fN := hf.nat "N" (by simp [Program.natWrites])
        have fnode := hf.natArray "node" (by simp [Program.natArrayWrites])
        have fu := hf.natArray "u" (by simp [Program.natArrayWrites])
        have fv := hf.natArray "v" (by simp [Program.natArrayWrites])
        have fh := hf.natArray "lhead" (by simp [Program.natArrayWrites])
        have fx := hf.natArray "lnext" (by simp [Program.natArrayWrites])
        clear hf
        simp only [Memory.nat_setNat, String.reduceEq, ite_false, Memory.natArray_setNat, hL, hi,
          hl', hN', hnode', hu, hv, hh, hx] at fi fl fN fnode fu fv fh fx hmap hab
        refine ⟨fi, fl, by simpa using fN, fnode, fu, fv, fh, fx, L ++ cls (j + 1),
          by simpa using hmap, ?_, fun e => ?_, fun e he => ?_⟩
        · refine List.nodup_append.2 ⟨hLnd, hnd, ?_⟩
          rintro e he _ he' rfl
          have h1 := (hLmem e).1 he
          have h2 := (hmem e).1 he'
          omega
        · rw [List.mem_append, hLmem, hmem, ← and_or_left]
          exact and_congr_right fun _ => by omega
        · simp only [Memory.natArray_setNat]
          rcases List.mem_append.1 he with he | he
          · by_cases he' : e ∈ cls (j + 1)
            · exact (hab e).1 he'
            · rw [((hab e).2 he').1, ((hab e).2 he').2]
              exact hLab e he
          · exact (hab e).1 he
    · rintro s' k' ⟨⟨hN', hnode', -, -, -, -, L, hL, hLnd, hLmem, hLab⟩, -, -⟩ - -
      have hmemE : ∀ e, e ∈ L ↔
          e ∈ E(prefixGraph G (fun i => {e ∈ E(G) | q e = i}) (s.nat "K")) := by
        intro e
        rw [hLmem, edgeSet_prefixGraph]
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨he, hqe⟩
          exact ⟨⟨q e, (hq e he).1, by omega, he, rfl⟩, he⟩
        · rintro ⟨⟨j, -, hj, -, rfl⟩, he⟩
          have := hq e he
          exact ⟨he, by omega⟩
      refine ⟨?_, List.bijOn_of_map_range hL hLnd hmemE, fun e he => ?_⟩
      · rw [vertexSet_prefixGraph, h.vertexSet_eq, hN', hnode']
        exact (Set.bijOn_id _).congr fun i hi => (hnode i hi).symm
      · have heL := (hmemE e).2 he
        rw [edgeSet_prefixGraph] at he
        rw [(hLab e heL).1, (hLab e heL).2, prefixGraph_isLink]
        exact ⟨he.1, h.isLink e he.2⟩
  simp only [wp_seq, wp_setNat, wp_cond, NatExpr.eval, Test.Holds]
  refine ⟨by omega, by omega, fun ht => ⟨by omega, key _ _ ?_ ?_ ?_ ?_ ?_⟩,
    fun ht => ⟨by omega, key _ _ ?_ ?_ ?_ ?_ ?_⟩⟩
  all_goals simp [hm₁, hK₁] at ht ⊢
  all_goals first | omega | (intro x h1 h2; simp [h1, h2])

/-- `doubleBound` doubles the register `K`, in time `O(K)`. -/
theorem doubleBound_spec (s : Memory) : Within doubleBound s (3 * s.nat "K" + 2) fun s' =>
    s'.nat "K" = 2 * s.nat "K" := by
  apply Within.of_wp
  rw [doubleBound, wp_seq, wp_setNat]
  refine ⟨by omega, wp_loop (fun s' k => s'.nat "K" + s'.nat "i" = 2 * s.nat "K" ∧
    3 * s'.nat "i" + 1 ≤ k) (by simp; omega) ?_⟩
  rintro s' k ⟨hK, hk⟩
  simp
  omega

/-! ### `threshold` -/

/-- `i := i - l` by unit steps. -/
private theorem subtractLoop_within (s : Memory) :
    Within (.loop (𝟎 <ₙ "l") ("i" ≔ .pred "i" ;; "l" ≔ .pred "l")) s (3 * s.nat "l" + 1)
      fun s' => s'.nat "i" = s.nat "i" - s.nat "l" := by
  apply Within.of_wp
  refine wp_loop (fun s' k => s'.nat "i" - s'.nat "l" = s.nat "i" - s.nat "l" ∧
    3 * s'.nat "l" + 1 ≤ k) ⟨rfl, le_rfl⟩ ?_
  rintro s' k ⟨hi, hk⟩
  simp
  omega

/-- `i := ⌊l/2⌋` by unit steps, when `i` starts at zero. -/
private theorem halveLoop_within (s : Memory) (hi : s.nat "i" = 0) :
    Within (.loop (𝟏 <ₙ "l") ("l" ≔ .pred (.pred "l") ;; "i" ≔ .succ "i")) s
      (3 * (s.nat "l" / 2) + 1) fun s' => s'.nat "i" = s.nat "l" / 2 := by
  apply Within.of_wp
  refine wp_loop (fun s' k => s'.nat "i" + s'.nat "l" / 2 = s.nat "l" / 2 ∧
    3 * (s'.nat "l" / 2) + 1 ≤ k) ⟨by omega, le_rfl⟩ ?_
  rintro s' k ⟨hi, hk⟩
  simp
  omega

/-- `threshold` computes `T = ⌊p/n⌋ + ⌊log₂ n⌋ + 1` in time `O(p + n)`, where `p` is the number of
edges of the current graph. -/
theorem threshold_spec : ∃ C : ℕ, ∀ s : Memory, 2 ≤ s.nat "n" →
    Within threshold s (C * (s.nat "M" + s.nat "n")) fun s' =>
      s'.nat "T" = s.nat "M" / s.nat "n" + Nat.log 2 (s.nat "n") + 1 := by
  refine ⟨11, fun s h2 => ?_⟩
  apply Within.of_wp
  rw [threshold]
  simp only [wp_seq, wp_setNat, NatExpr.eval]
  refine ⟨by omega, by omega, wp_loop (fun s' k => s'.nat "n" = s.nat "n" ∧
    s'.nat "T" + s'.nat "i" / s.nat "n" = 1 + s.nat "M" / s.nat "n" ∧
      5 * s'.nat "i" + 8 * s.nat "n" + 4 ≤ k) ⟨by simp, by simp, by simp; omega⟩ ?_⟩
  rintro s' k ⟨hn, hT, hk⟩
  simp only [wp_seq, wp_setNat, NatExpr.eval, Test.Holds, hn]
  refine ⟨by omega, fun ht => ⟨by omega, by omega, (subtractLoop_within _).wp ?_ ?_⟩, fun ht =>
    ⟨by omega, wp_loop (fun s' k => 1 ≤ s'.nat "i" ∧ s'.nat "T" + Nat.log 2 (s'.nat "i") =
      s.nat "M" / s.nat "n" + Nat.log 2 (s.nat "n") + 1 ∧ 8 * s'.nat "i" + 1 ≤ k) ?_ ?_⟩⟩
  · simp [hn]
    omega
  · intro s'' k'' hi hf hk''
    have hn' := hf.nat "n" (by simp [Program.natWrites])
    have hT' := hf.nat "T" (by simp [Program.natWrites])
    simp [hn] at hi hn' hT' hk''
    refine ⟨hn', ?_, by omega⟩
    rw [hi, hT']
    have := Nat.div_eq_sub_div (a := s'.nat "i") (b := s.nat "n") (by omega) (by omega)
    omega
  · have : s'.nat "i" / s.nat "n" = 0 := Nat.div_eq_of_lt (by omega)
    simp
    omega
  · rintro s'' k'' ⟨hi, hT, hk⟩
    simp only [wp_seq, wp_setNat, NatExpr.eval, Test.Holds]
    refine ⟨by omega, fun ht => ⟨by omega, by omega, by omega,
      (halveLoop_within _ (by simp)).wp ?_ ?_⟩, fun ht => ?_⟩
    · simp
      omega
    · intro s₁ k₁ hi₁ hf hk₁
      have hT' := hf.nat "T" (by simp [Program.natWrites])
      simp at hi₁ hT' hk₁
      refine ⟨by omega, ?_, by omega⟩
      rw [hi₁, hT', ← hT, Nat.log_of_one_lt_of_le one_lt_two (by omega : 2 ≤ s''.nat "i")]
      omega
    · have : s''.nat "i" = 1 := by omega
      simpa [this] using hT

/-! ### The input -/

/-- `unitCapacities` gives the capacity `1` to each edge, in time `O(|E| + 1)`. -/
theorem unitCapacities_spec : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ), IsMultigraph G →
    s.HoldsGraph G → Within unitCapacities s (C * (E(G).ncard + 1)) fun s' =>
      s'.HoldsNetwork G fun _ => 1 := by
  refine ⟨3, fun s G hG h => ?_⟩
  rw [ncard_edgeSet_of_holds h, unitCapacities]
  refine (Within.forLt (c := 1) (N := s.nat "m") (fun j s' =>
    s'.nat "n" = s.nat "n" ∧ s'.natArray = s.natArray ∧ ∀ e < j, s'.realArray "c" e = 1)
    (by simp) (by simp) (by simp) ?_).mono (by omega) ?_
  · rintro j s' hj he hm ⟨hn, ha, hI⟩
    apply Within.of_wp
    simp only [wp_setRealArray, NatExpr.eval, RealExpr.eval, he]
    refine ⟨by omega, by simp [he], by simp [hm], by simp [hn], by simp [ha], fun i hij => ?_⟩
    simp only [Memory.realArray_setNat, Memory.realArray_setRealArray, ite_true,
      Function.update_apply]
    split_ifs
    · rfl
    · exact hI i (by omega)
  · rintro s' ⟨⟨hn, ha, hI⟩, hm, -⟩
    exact ⟨⟨by rw [hn]; exact h.vertexSet_eq, by rw [hm]; exact h.edgeSet_eq,
      by rw [ha]; exact h.isLink⟩, fun e he => hI e ((holds_mem_edgeSet h).1 he)⟩

/-- The input is kept by a program that does not write it. -/
theorem holdsGraph_frame {s' : Memory} {P : Program} (h : s.HoldsGraph G) (hf : Frame P s s')
    (hn : "n" ∉ P.natWrites) (hm : "m" ∉ P.natWrites) (hu : "u" ∉ P.natArrayWrites)
    (hv : "v" ∉ P.natArrayWrites) : s'.HoldsGraph G :=
  ⟨by rw [hf.nat _ hn]; exact h.vertexSet_eq, by rw [hf.nat _ hm]; exact h.edgeSet_eq,
    by rw [hf.natArray _ hu, hf.natArray _ hv]; exact h.isLink⟩

end Nagamochi1992.Programs
