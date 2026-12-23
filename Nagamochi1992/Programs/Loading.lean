module

public import Nagamochi1992.Machine.Loops
public import Nagamochi1992.Programs.Representation

/-! # The input as the current graph -/

@[expose] public section

namespace Nagamochi1992.Programs

open Graph

variable {s : Memory} {G : Graph ℕ ℕ}

/-! ### The input graph of the memory -/

theorem holds_mem_edgeSet (h : s.HoldsGraph G) {e : ℕ} : e ∈ E(G) ↔ e < s.nat "m" := by
  rw [h.edgeSet_eq, Set.mem_ofPred_eq]

theorem holds_mem_vertexSet (h : s.HoldsGraph G) {x : ℕ} : x ∈ V(G) ↔ x < s.nat "n" := by
  rw [h.vertexSet_eq, Set.mem_ofPred_eq]

theorem ncard_vertexSet_of_holds (h : s.HoldsGraph G) : V(G).ncard = s.nat "n" := by
  rw [h.vertexSet_eq]
  exact (Set.ncard_eq_toFinset_card' _).trans (by simp)

theorem ncard_edgeSet_of_holds (h : s.HoldsGraph G) : E(G).ncard = s.nat "m" := by
  rw [h.edgeSet_eq]
  exact (Set.ncard_eq_toFinset_card' _).trans (by simp)

/-! ### Loops and lists of edges -/

/-- One turn of a loop. A proof by induction on the list that a loop reads goes through the turns
one by one. -/
theorem wp_loop_unfold {b : Test} {P : Program} {Q : Memory → ℕ → Prop} {k : ℕ}
    (hk : 1 ≤ k) (h : b.Holds s → wp P (wp (.loop b P) Q) s (k - 1))
    (h' : ¬ b.Holds s → Q s (k - 1)) : wp (.loop b P) Q s k := by
  by_cases hb : b.Holds s
  · obtain ⟨t, s', hr, ht, t', s'', hr', ht', hQ⟩ := h hb
    refine ⟨_, _, .loopTrue hb hr hr', by omega, ?_⟩
    convert hQ using 1
    omega
  · exact ⟨_, _, .loopFalse hb, hk, h' hb⟩

/-- An array whose first `M` entries make a list without repetition of the elements of `F` is a
bijection from the indices below `M` onto `F`. -/
theorem bijOn_of_map_range {f : ℕ → ℕ} {M : ℕ} {L : List ℕ} {F : Set ℕ}
    (h : (List.range M).map f = L) (hL : L.Nodup) (hF : ∀ e, e ∈ L ↔ e ∈ F) :
    Set.BijOn f {j | j < M} F := by
  subst h
  refine ⟨fun j hj => (hF _).1 (List.mem_map_of_mem (List.mem_range.2 hj)), ?_, fun e he => ?_⟩
  · exact fun i hi j hj hij => List.inj_on_of_nodup_map hL (List.mem_range.2 hi)
      (List.mem_range.2 hj) hij
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ((hF e).2 he)
    exact ⟨j, List.mem_range.1 hj, rfl⟩

/-- The list of the first entries of an array, after a new one is written at the end. -/
theorem map_range_update (f : ℕ → ℕ) (M e : ℕ) :
    (List.range (M + 1)).map (Function.update f M e) = (List.range M).map f ++ [e] := by
  rw [List.range_succ, List.map_append, List.map_singleton, Function.update_self]
  congr 1
  refine List.map_congr_left fun j hj => Function.update_of_ne ?_ _ _
  exact (List.mem_range.1 hj).ne

/-! ### `loadGraph` -/

/-- `loadNodes` makes the nodes of the input those of the current graph, in time `O(|V| + 1)`. -/
theorem loadNodes_within (s : Memory) : Within loadNodes s (3 * s.nat "n" + 3) fun s' =>
    s'.nat "N" = s.nat "n" ∧ ∀ i < s.nat "n", s'.natArray "node" i = i := by
  apply Within.of_wp
  rw [loadNodes, wp_seq, wp_setNat]
  refine ⟨by omega, (Within.forLt (c := 1) (N := s.nat "n") (fun j s' => s'.nat "N" = s.nat "n" ∧
    ∀ i < j, s'.natArray "node" i = i) (by simp) (by simp) (by simp) ?_).wp (by omega)
    fun s' _ h _ _ => h.1⟩
  rintro j s' hj hi hn ⟨hN, hI⟩
  apply Within.of_wp
  simp only [wp_setNatArray, NatExpr.eval, hi]
  refine ⟨by omega, by simp [hi], by simp [hn], by simp [hN], fun i hij => ?_⟩
  simp only [Memory.natArray_setNat, Memory.natArray_setNatArray, ite_true, Function.update_apply]
  split_ifs with h
  · exact h.symm
  · exact hI i (by omega)

/-- `loadGraph` makes the input the current graph, in time `O(|V| + |E|)`. -/
theorem loadGraph_spec : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ), IsMultigraph G → s.HoldsGraph G →
    Within loadGraph s (C * (V(G).ncard + E(G).ncard)) fun s' => Current s' G := by
  refine ⟨8, fun s G hG h => ?_⟩
  have hn := ncard_vertexSet_of_holds h
  have hm := ncard_edgeSet_of_holds h
  have h2 := hG.two_le_ncard
  rw [hn, hm]
  apply Within.of_wp
  rw [loadGraph, wp_seq]
  refine (loadNodes_within s).wp (by omega) ?_
  rintro s₁ k₁ ⟨hN, hnode⟩ hf hk₁
  have hm₁ : s₁.nat "m" = s.nat "m" := hf.nat _ (by decide)
  have hu : s₁.natArray "u" = s.natArray "u" := hf.natArray _ (by decide)
  have hv : s₁.natArray "v" = s.natArray "v" := hf.natArray _ (by decide)
  clear hf
  rw [wp_seq, wp_setNat]
  refine ⟨by omega, (Within.forLt (c := 3) (N := s.nat "m") (fun j s' =>
    s'.nat "N" = s.nat "n" ∧ s'.nat "M" = s.nat "m" ∧
      s'.natArray "node" = s₁.natArray "node" ∧ s'.natArray "u" = s.natArray "u" ∧
        s'.natArray "v" = s.natArray "v" ∧ ∀ e < j, s'.natArray "eid" e = e ∧
          s'.natArray "a" e = s.natArray "u" e ∧ s'.natArray "b" e = s.natArray "v" e)
    (by simp) (by simp [hm₁]) (by simp [*]) ?_).wp (by omega) ?_⟩
  · rintro j s' hj he hm ⟨hN, hM, hnode, hu, hv, hI⟩
    apply Within.of_wp
    simp only [wp_seq, wp_setNatArray, NatExpr.eval, he]
    refine ⟨by omega, by omega, by omega, by simp [he], by simp [hm], by simp [hN], by simp [hM],
      by simp [hnode], by simp [hu], by simp [hv], fun e hej => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hej with hej | rfl
    · simpa [he, hej.ne] using hI e hej
    · simp [he, hu, hv]
  · rintro s' k' ⟨⟨hN, hM, hnode', -, -, hI⟩, -, -⟩ - -
    refine ⟨?_, ?_, ?_⟩
    · rw [h.vertexSet_eq, hN, hnode']
      exact (Set.bijOn_id _).congr fun i hi => (hnode i hi).symm
    · rw [h.edgeSet_eq, hM]
      exact (Set.bijOn_id _).congr fun i hi => ((hI i hi).1).symm
    · intro e he
      have := hI e ((holds_mem_edgeSet h).1 he)
      rw [this.2.1, this.2.2]
      exact h.isLink e he

end Nagamochi1992.Programs
