module

public import Nagamochi1992.Section3.ScanLemmas

/-! # The sets that FOREST returns

H. Nagamochi and T. Ibaraki, *A linear-time algorithm for finding a sparse `k`-connected spanning
subgraph of a `k`-connected graph*, Algorithmica 7 (1992) 583–596,
<https://doi.org/10.1007/BF01758778>: Lemmas 2.2 to 2.6 and Theorem 2.1, on the procedure FOREST.

The output of FOREST is described by a scan `IsScan` with the weights `1`, whose labels `q` give the
sets `E_i = {e | q(e) = i}`. The edges between a node and the nodes before it have the labels
`1, 2, …`, each once. -/

@[expose] public section

namespace Nagamochi1992.External.NagamochiIbaraki1992Sparse

open Graph

variable {α β : Type*} {G : Graph α β} {l p s : List α} {q : β → ℕ} {x y t u v : α} {e : β}
  {i j : ℕ}

/-- The set `E_i` of the edges with the label `i`. -/
def labelSet (G : Graph α β) (q : β → ℕ) (i : ℕ) : Set β := {e ∈ E(G) | q e = i}

theorem mem_labelSet : e ∈ labelSet G q i ↔ e ∈ E(G) ∧ q e = i := Iff.rfl

theorem joined_labelSet_of_isLink (he : G.IsLink e x y) (hq : q e = i) :
    Joined (G.restrict (labelSet G q i)) x y :=
  .of_isLink (e := e) <| by
    rw [restrict_isLink]
    exact ⟨⟨he.edge_mem, hq⟩, he⟩

/-! ### The labels at a node -/

/-- The edges between `x` and a later node `y`, in the order of the scan, have the labels that
follow those of the edges between `y` and the nodes before `x`. -/
theorem exists_edges_label (hG : IsMultigraph G) (h : IsScan G (fun _ => 1) l q)
    (hl : l = p ++ x :: s) (hy : y ∈ s) :
    ∃ es : List β, (∀ e, e ∈ es ↔ G.IsLink e x y) ∧
      backWeight G (fun _ => 1) (p ++ [x]) y = backWeight G (fun _ => 1) p y + es.length ∧
      ∀ (k : ℕ) (hk : k < es.length), q es[k] = backWeight G (fun _ => 1) p y + k + 1 := by
  obtain ⟨es, hnd, hmem, hes⟩ := h.label p x s hl y hy
  refine ⟨es, hmem, by simp [h.backWeight_append hG hl hnd hmem], fun k hk => ?_⟩
  rw [hes (es.take k) es[k] (es.drop (k + 1)) (by simp)]
  simp [hk.le]

/-- **[8, Lemma 2.2]**. When the nodes of `p` are scanned, `E(y)` meets the sets `E_1, …, E_{r(y)}`
and no others, for a node `y` not yet scanned: the edges between `y` and the nodes of `p` have the
labels `1, 2, …, r(y)`, each once. The source states this for the scanned nodes too, whose labels
its procedure goes on to update; the procedure of the paper does not. -/
theorem lemma2_2 (hG : IsMultigraph G) (h : IsScan G (fun _ => 1) l q) (hl : l = p ++ s)
    (hy : y ∈ s) :
    Set.BijOn q {e | ∃ x ∈ p, G.IsLink e x y} (Set.Icc 1 (backWeight G (fun _ => 1) p y)) := by
  induction p using List.reverseRecOn generalizing s with
  | nil => simp
  | append_singleton p x ih =>
    rw [List.append_assoc, List.singleton_append] at hl
    have ih := ih hl (List.mem_cons_of_mem x hy)
    obtain ⟨es, hmem, hbw, hes⟩ := exists_edges_label hG h hl hy
    have hx : Set.BijOn q {e | G.IsLink e x y} (Set.Icc (backWeight G (fun _ => 1) p y + 1)
        (backWeight G (fun _ => 1) p y + es.length)) := by
      refine ⟨fun e he => ?_, fun e he e' he' hq => ?_, fun i hi => ?_⟩
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((hmem e).2 he)
        rw [hes k hk, Set.mem_Icc]
        omega
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((hmem e).2 he)
        obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem ((hmem e').2 he')
        rw [hes k hk, hes k' hk'] at hq
        obtain rfl : k = k' := by omega
        rfl
      · rw [Set.mem_Icc] at hi
        have hk : i - backWeight G (fun _ => 1) p y - 1 < es.length := by omega
        refine ⟨es[i - backWeight G (fun _ => 1) p y - 1], (hmem _).1 (List.getElem_mem hk), ?_⟩
        rw [hes _ hk]
        omega
    have hU : {e | ∃ z ∈ p ++ [x], G.IsLink e z y} =
        {e | ∃ z ∈ p, G.IsLink e z y} ∪ {e | G.IsLink e x y} := by
      ext e
      simp [or_and_right, exists_or]
    have hI : Set.Icc 1 (backWeight G (fun _ => 1) (p ++ [x]) y) =
        Set.Icc 1 (backWeight G (fun _ => 1) p y) ∪ Set.Icc (backWeight G (fun _ => 1) p y + 1)
          (backWeight G (fun _ => 1) p y + es.length) := by
      ext i
      simp only [hbw, Set.mem_Icc, Set.mem_union]
      omega
    rw [hU, hI]
    refine ih.union hx fun e he e' he' hq => ?_
    rcases he with he | he <;> rcases he' with he' | he'
    · exact ih.injOn he he' hq
    · have h₁ := ih.mapsTo he
      have h₂ := hx.mapsTo he'
      rw [Set.mem_Icc] at h₁ h₂
      omega
    · have h₁ := ih.mapsTo he'
      have h₂ := hx.mapsTo he
      rw [Set.mem_Icc] at h₁ h₂
      omega
    · exact hx.injOn he he' hq

/-- Two edges with the same label between a node and nodes before it are equal. -/
theorem eq_of_label_eq (hG : IsMultigraph G) (h : IsScan G (fun _ => 1) l q)
    (hl : l = p ++ y :: s) {e' : β} {x' : α} (hx : x ∈ p) (hx' : x' ∈ p) (he : G.IsLink e x y)
    (he' : G.IsLink e' x' y) (hq : q e = q e') : e = e' :=
  (lemma2_2 hG h hl List.mem_cons_self).injOn ⟨x, hx, he⟩ ⟨x', hx', he'⟩ hq

/-- The labels are between `1` and `|E|`. -/
theorem label_mem_Icc (hG : IsMultigraph G) (h : IsScan G (fun _ => 1) l q) (he : e ∈ E(G)) :
    q e ∈ Set.Icc 1 E(G).ncard := by
  obtain ⟨p, x, s, y, hl, hy, hxy⟩ := h.exists_isLink hG he
  have hle : backWeight G (fun _ => 1) (p ++ [x]) y ≤ E(G).ncard := by
    rw [backWeight_one hG]
    exact Set.ncard_le_ncard (fun e ⟨_, _, he⟩ => he.edge_mem) hG.finite_edgeSet
  have hq := (lemma2_2 hG h (p := p ++ [x]) (s := s) (by simp [hl]) hy).mapsTo
    (show e ∈ {e | ∃ z ∈ p ++ [x], G.IsLink e z y} from ⟨x, by simp, hxy⟩)
  exact ⟨hq.1, hq.2.trans hle⟩

/-! ### The sets are forests -/

/-- Among the elements of a list with a property, one is the last. -/
private theorem exists_last {P : α → Prop} (l : List α) (h : ∃ v ∈ l, P v) :
    ∃ p y s, l = p ++ y :: s ∧ P y ∧ ∀ z ∈ s, ¬ P z := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases hl : ∃ v ∈ l, P v
    · obtain ⟨p, y, s, rfl, hy, hs⟩ := ih hl
      exact ⟨a :: p, y, s, rfl, hy, hs⟩
    · refine ⟨[], a, l, rfl, ?_, fun z hz hPz => hl ⟨z, hz, hPz⟩⟩
      obtain ⟨v, hv, hPv⟩ := h
      rcases List.mem_cons.1 hv with rfl | hv
      exacts [hPv, absurd ⟨v, hv, hPv⟩ hl]

/-- **[8, Lemma 2.3]**. `(V, E_i)` has no cycle. When an edge of a cycle in `E_i` is added at the
node `y`, no other edge of `E_i` is incident to `y`; but the node of the cycle that is scanned last
has two edges of the cycle to nodes scanned before it. -/
theorem lemma2_3 (hG : IsMultigraph G) (h : IsScan G (fun _ => 1) l q) (i : ℕ) :
    ¬ HasCycle (G.restrict (labelSet G q i)) := by
  rintro ⟨k, x, e, -, hx, he, hlink⟩
  simp only [restrict_isLink, mem_labelSet] at hlink
  obtain ⟨p, y, s, hl, ⟨j, rfl⟩, hlast⟩ := exists_last (P := fun v => ∃ j, x j = v) l
    ⟨x 0, (h.mem_iff _).2 (hlink 0).2.left_mem, 0, rfl⟩
  have hbefore : ∀ j' f, G.IsLink f (x j') (x j) → x j' ∈ p := by
    intro j' f hf
    by_contra hp
    rcases List.mem_cons.1 (h.mem_rest hl hf.left_mem hp) with hxj | hs
    · exact hG.not_isLink_self f (x j) (hxj ▸ hf)
    · exact hlast _ hs ⟨j', rfl⟩
  have h₁ := (hlink j).2.symm
  have h₂ := (hlink (j - 1)).2
  rw [sub_add_cancel] at h₂
  have heq : j = j - 1 := he <| eq_of_label_eq hG h hl (hbefore _ _ h₁) (hbefore _ _ h₂) h₁ h₂
    ((hlink j).1.2.trans (hlink (j - 1)).1.2.symm)
  have h10 : (1 : ZMod k) = 0 := sub_eq_self.1 heq.symm
  rw [h10, add_zero] at h₁
  exact hG.not_isLink_self _ _ h₁

/-! ### The sets are maximal forests -/

/-- The node `x` that is scanned and each later node `y` whose label is then at least `i` are
connected in `(V, E_i)`, by induction on the scanned nodes. If `r(y) < i` before the scan of `x`,
then an edge between `x` and `y` gets the label `i`. Otherwise `r(x) ≥ i` too, as `x` has the
largest label, and both nodes are connected to the node scanned before `x`. -/
theorem joined_labelSet_of_le_backWeight (hG : IsMultigraph G) (h : IsScan G (fun _ => 1) l q)
    (hl : l = p ++ x :: s) (hy : y ∈ s) (hi : 1 ≤ i)
    (hiy : i ≤ backWeight G (fun _ => 1) (p ++ [x]) y) :
    Joined (G.restrict (labelSet G q i)) x y := by
  induction p using List.reverseRecOn generalizing x s y with
  | nil =>
    obtain ⟨es, hmem, hbw, hes⟩ := exists_edges_label hG h hl hy
    rw [hbw, backWeight_nil] at hiy
    have hk : i - 1 < es.length := by omega
    refine joined_labelSet_of_isLink ((hmem _).1 (List.getElem_mem hk)) ?_
    rw [hes _ hk, backWeight_nil]
    omega
  | append_singleton p z ih =>
    by_cases hiy' : i ≤ backWeight G (fun _ => 1) (p ++ [z]) y
    · have hl' : l = p ++ z :: x :: s := by simp [hl]
      exact (ih hl' List.mem_cons_self (hiy'.trans (h.largest _ x s hl y hy))).symm.trans
        (ih hl' (List.mem_cons_of_mem x hy) hiy')
    · obtain ⟨es, hmem, hbw, hes⟩ := exists_edges_label hG h hl hy
      have hk : i - backWeight G (fun _ => 1) (p ++ [z]) y - 1 < es.length := by omega
      refine joined_labelSet_of_isLink ((hmem _).1 (List.getElem_mem hk)) ?_
      rw [hes _ hk]
      omega

/-- **[8, Lemma 2.4]**. The ends of an edge of `E_i` are connected in `(V, E_j)` for each `j ≤ i`.
The source compares the roots of two trees of `E_j`; the argument here is the induction of
`joined_labelSet_of_le_backWeight`. -/
theorem lemma2_4 (hG : IsMultigraph G) (h : IsScan G (fun _ => 1) l q) (huv : G.IsLink e u v)
    (hj : 1 ≤ j) (hje : j ≤ q e) : Joined (G.restrict (labelSet G q j)) u v := by
  obtain ⟨p, x, s, y, hl, hy, hxy⟩ := h.exists_isLink hG huv.edge_mem
  have hJ := joined_labelSet_of_le_backWeight hG h hl hy hj
    (hje.trans (h.label_le hG (fun _ _ => zero_le_one) hl hy hxy))
  rcases huv.eq_and_eq_or_eq_and_eq hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hJ, hJ.symm]

/-- **[8, Lemma 2.5]**. `(V, E_i)` is a maximal spanning forest of `G - E_1 ∪ ⋯ ∪ E_{i-1}`. -/
theorem lemma2_5 (hG : IsMultigraph G) (h : IsScan G (fun _ => 1) l q) (hi : 1 ≤ i) :
    IsMaximalSpanningForest (G.restrict (labelSet G q i))
      (G.deleteEdges (⋃ j ∈ Set.Ico 1 i, labelSet G q j)) where
  le := by
    refine ⟨le_rfl, fun e x y he => ?_⟩
    rw [restrict_isLink] at he
    rw [deleteEdges_isLink]
    refine ⟨he.2, fun hlt => ?_⟩
    simp only [Set.mem_iUnion, Set.mem_Ico, exists_prop, mem_labelSet] at hlt
    obtain ⟨j, hj, hej⟩ := hlt
    have := he.1.2
    omega
  spanning := rfl
  not_hasCycle := lemma2_3 hG h i
  joined x _ y _ hxy := by
    refine hxy.of_forall_isLink fun e u v he => ?_
    rw [deleteEdges_isLink] at he
    refine lemma2_4 hG h he.1 hi ?_
    by_contra! hlt
    refine he.2 ?_
    simp only [Set.mem_iUnion, Set.mem_Ico, exists_prop, mem_labelSet]
    exact ⟨q e, ⟨(label_mem_Icc hG h he.1.edge_mem).1, hlt⟩, he.1.edge_mem, rfl⟩

/-- **[8, Theorem 2.1]**, the partition: the sets `E_i` that FOREST returns are a partition into
maximal spanning forests. -/
theorem isForestPartition_labelSet (hG : IsMultigraph G) (h : IsScan G (fun _ => 1) l q) :
    IsForestPartition G (labelSet G q) where
  iUnion_eq := by
    ext e
    simp only [Set.mem_iUnion, exists_prop, mem_labelSet]
    exact ⟨fun ⟨_, _, he, _⟩ => he, fun he => ⟨q e, label_mem_Icc hG h he, he, rfl⟩⟩
  disjoint i j hij := Set.disjoint_left.2 fun e he he' => hij (he.2.symm.trans he'.2)
  eq_empty i hi := Set.eq_empty_iff_forall_notMem.2 fun e he =>
    hi (he.2 ▸ label_mem_Icc hG h he.1)
  isMaximalSpanningForest _ hi := lemma2_5 hG h hi.1

/-- **[8, Theorem 2.1]**, the sizes: `|E_i| ≤ |V| - 1`. The source has this bound because `(V, E_i)`
is a forest. Here the edges are counted in the order of the scan: when a node is added to those
before it, at most one edge of `E_i` is added between them, and none with the first node. -/
theorem ncard_labelSet_le (hG : IsMultigraph G) (h : IsScan G (fun _ => 1) l q) (i : ℕ) :
    (labelSet G q i).ncard ≤ V(G).ncard - 1 := by
  classical
  have key : ∀ p s, l = p ++ s →
      {e | q e = i ∧ ∃ x ∈ p, ∃ y ∈ p, G.IsLink e x y}.ncard ≤ p.length - 1 := by
    intro p
    induction p using List.reverseRecOn with
    | nil => simp
    | append_singleton p y ih =>
      intro s hl
      rw [List.append_assoc, List.singleton_append] at hl
      have hsub : {e | q e = i ∧ ∃ x ∈ p ++ [y], ∃ y' ∈ p ++ [y], G.IsLink e x y'} ⊆
          {e | q e = i ∧ ∃ x ∈ p, ∃ y ∈ p, G.IsLink e x y} ∪
            {e | q e = i ∧ ∃ x ∈ p, G.IsLink e x y} := by
        rintro e ⟨hq, x, hx, y', hy', he⟩
        rw [List.mem_append, List.mem_singleton] at hx hy'
        rcases hx with hx | rfl <;> rcases hy' with hy' | rfl
        exacts [.inl ⟨hq, x, hx, y', hy', he⟩, .inr ⟨hq, x, hx, he⟩, .inr ⟨hq, y', hy', he.symm⟩,
          absurd he (hG.not_isLink_self e _)]
      have hfin : ({e | q e = i ∧ ∃ x ∈ p, ∃ y ∈ p, G.IsLink e x y} ∪
          {e | q e = i ∧ ∃ x ∈ p, G.IsLink e x y}).Finite := by
        refine hG.finite_edgeSet.subset ?_
        rintro e (⟨-, x, -, y, -, he⟩ | ⟨-, x, -, he⟩) <;> exact he.edge_mem
      have hle := (Set.ncard_le_ncard hsub hfin).trans (Set.ncard_union_le _ _)
      have hone : {e | q e = i ∧ ∃ x ∈ p, G.IsLink e x y}.ncard ≤ min 1 p.length := by
        rcases List.eq_nil_or_concat p with rfl | ⟨p', z, rfl⟩
        · simp
        · rw [List.length_concat, min_eq_left (by omega)]
          refine (Set.ncard_le_one (hfin.subset Set.subset_union_right)).2 ?_
          rintro e ⟨hq, x, hx, he⟩ e' ⟨hq', x', hx', he'⟩
          exact eq_of_label_eq hG h hl hx hx' he he' (hq.trans hq'.symm)
      have := ih _ hl
      rw [List.length_append, List.length_singleton]
      omega
  have hV : V(G).ncard = l.length := by
    rw [← List.toFinset_card_of_nodup h.nodup, ← Set.ncard_coe_finset]
    congr 1
    ext v
    simp [h.mem_iff]
  rw [hV]
  convert key l [] (by simp) using 2
  ext e
  rw [mem_labelSet, and_comm]
  refine and_congr_right fun _ => ⟨fun he => ?_, fun ⟨_, _, _, _, he⟩ => he.edge_mem⟩
  obtain ⟨x, y, he⟩ := exists_isLink_of_mem_edgeSet he
  exact ⟨x, (h.mem_iff x).2 he.left_mem, y, (h.mem_iff y).2 he.right_mem, he⟩

/-! ### Edge-connectivity -/

/-- The consequence of **[8, Lemma 2.4]**, both parts, for the local edge-connectivity: the ends of
an edge of `E_i` satisfy `λ(u, v; G_i) ≥ i`. The sets `E_1, …, E_i` each connect them, and fewer
than `i` edges miss one of these sets. -/
theorem le_localConnectivity_label (hG : IsMultigraph G) (h : IsScan G (fun _ => 1) l q)
    (huv : G.IsLink e u v) :
    q e ≤ localConnectivity (prefixGraph G (labelSet G q) (q e)) u v := by
  have hne : u ≠ v := by
    rintro rfl
    exact hG.not_isLink_self e u huv
  refine le_localConnectivity_of_forall_joined hne fun F hF hcard => ?_
  obtain ⟨j, hj, hje, hjF⟩ := Set.exists_disjoint_of_ncard_lt
    (isForestPartition_labelSet hG h).disjoint
    ((hG.prefixGraph _ _).finite_edgeSet.subset hF) hcard
  exact (lemma2_4 hG h huv hj hje).prefixGraph_deleteEdges hj hje hjF

/-- The edges at the last node `t` are the edges between `t` and the nodes before it. -/
theorem edgeCut_last (hG : IsMultigraph G) (h : IsScan G (fun _ => 1) (p ++ [t]) q) :
    G.edgeCut {t} = {e | ∃ x ∈ p, G.IsLink e x t} := by
  ext e
  rw [mem_edgeCut_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, v, huv, rfl, hv⟩
    have := (h.mem_iff v).2 huv.right_mem
    rw [List.mem_append, List.mem_singleton] at this
    exact ⟨v, this.resolve_right hv, huv.symm⟩
  · rintro ⟨x, -, hx⟩
    exact ⟨t, x, hx.symm, rfl, fun hxt => hG.not_isLink_self e t (by rwa [hxt] at hx)⟩

/-- **[8, Lemma 2.6]**, in its proof. Each `E_i` with `i ≤ |E(t)|` has exactly one edge at the node
`t` scanned last, since the edges of `t` have the labels `1, 2, …, |E(t)|`, each once. -/
theorem lemma2_6 (hG : IsMultigraph G) (h : IsScan G (fun _ => 1) (p ++ [t]) q) (hi : 1 ≤ i)
    (hit : i ≤ (G.edgeCut {t}).ncard) : (labelSet G q i ∩ G.edgeCut {t}).ncard = 1 := by
  have hbij := lemma2_2 hG h rfl (List.mem_singleton_self t)
  rw [backWeight_one hG, ← edgeCut_last hG h] at hbij
  obtain ⟨e, he, rfl⟩ := hbij.surjOn ⟨hi, hit⟩
  refine Set.ncard_eq_one.2 ⟨e, Set.eq_singleton_iff_unique_mem.2
    ⟨⟨⟨edgeCut_subset_edgeSet he, rfl⟩, he⟩, fun e' he' => hbij.injOn he'.2 he he'.1.2⟩⟩

end Nagamochi1992.External.NagamochiIbaraki1992Sparse
