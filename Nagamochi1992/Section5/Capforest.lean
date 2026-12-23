module

public import Nagamochi1992.Appendix
public import Nagamochi1992.Section5.Component
public import Nagamochi1992.Section5.Expand
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Pointwise

/-! # Section 5: the procedure CAPFOREST and Lemma 5.1 -/

@[expose] public section

namespace Nagamochi1992

open Graph

variable {α β : Type*} {G : Graph α β} {c : β → ℝ}

/-- CAPFOREST can always be carried out: it goes on until every node is scanned. -/
theorem exists_capforest (hN : IsNetwork G c) : ∃ l q, Capforest G c l q := by
  obtain ⟨l, q, h⟩ := exists_isScan hN.toIsMultigraph c
  obtain ⟨q', hq', hq'0, -⟩ := h.exists_same_order hN.toIsMultigraph h.largest
  exact ⟨l, q', (capforest_iff_isScan hN.toIsMultigraph c l q').2 ⟨hq', hq'0⟩⟩

/-- FOREST is CAPFOREST with unit capacities, where `q(e)` is the index of the set `E_i` that `e`
belongs to. -/
theorem forest_iff_capforest_one (hG : IsMultigraph G) (l : List α) (q : β → ℕ)
    (hq : ∀ e, e ∉ E(G) → q e = 0) :
    Forest G l (fun i => {e ∈ E(G) | q e = i}) ↔ Capforest G (fun _ => 1) l (fun e => q e) := by
  rw [forest_iff_isScan hG, capforest_iff_isScan hG]
  constructor
  · rintro ⟨q', hq', h⟩
    have hqq' : ∀ e ∈ E(G), q' e = q e := fun e he => by
      have : e ∈ {e ∈ E(G) | q' e = q e} := (h (q e)).subset ⟨he, rfl⟩
      exact this.2
    refine ⟨?_, fun e he => by rw [hq e he, Nat.cast_zero]⟩
    have := (hq'.congr (fun _ _ => rfl) hqq').map hG (Nat.castAddMonoidHom ℝ)
      fun a b hab => Nat.cast_le.2 hab
    exact this.congr (fun _ _ => Nat.cast_one) fun _ _ => rfl
  · rintro ⟨h, -⟩
    obtain ⟨q', hq', hqq'⟩ := (h.congr (w' := fun _ => ((1 : ℕ) : ℝ)) (fun _ _ => Nat.cast_one.symm)
      fun _ _ => rfl).exists_nat hG (w := fun _ => 1)
    exact ⟨q, hq'.congr (fun _ _ => rfl) fun e he => Nat.cast_injective (hqq' e he).1.symm,
      fun _ => rfl⟩

/-- **Section 5** (`sec5:partition`). For a network with integer capacities, the sets `E'_i` of the
edges of `G(N)` such that `e^1 ∈ E'_{q(e) - c(e) + 1}, …, e^{c(e)} ∈ E'_{q(e)}` are the partition
obtained by FOREST when it is applied to `G(N)` under the same node order. -/
theorem forest_expand (hG : IsMultigraph G) {c : β → ℕ} (hc : ∀ e ∈ E(G), 0 < c e) {l : List α}
    {q : β → ℝ} (h : Capforest G (fun e => c e) l q) :
    Forest (expand G c) l
      (fun i => {e ∈ E(expand G c) | (i : ℝ) = q e.1 - c e.1 + (e.2 + 1)}) := by
  obtain ⟨q', hq', hqq'⟩ := ((capforest_iff_isScan hG _ l q).1 h).1.exists_nat hG
  refine (forest_iff_isScan (minCut_eq_edgeConnectivity_expand hG hc).1 l _).2
    ⟨copyLabel c q', hq'.expand hG, fun i => ?_⟩
  ext e
  refine and_congr_right fun he => ?_
  rw [edgeSet_expand_eq_copies] at he
  obtain ⟨hq, hle⟩ := hqq' e.1 he.1
  have : q e.1 - c e.1 + (e.2 + 1) = (copyLabel c q' e : ℕ) := by
    rw [hq, copyLabel]
    push_cast [Nat.cast_sub hle]
    ring
  rw [this, Nat.cast_inj, eq_comm]

/-- `E(t)` is the set of the edges that have `t` as an end. -/
theorem mem_edgeCut_singleton_iff (hG : IsMultigraph G) {t : α} {e : β} :
    e ∈ G.edgeCut {t} ↔ ∃ x, G.IsLink e x t := by
  rw [mem_edgeCut_iff]
  constructor
  · rintro ⟨u, v, he, rfl, -⟩
    exact ⟨v, he.symm⟩
  · rintro ⟨x, he⟩
    refine ⟨t, x, he.symm, rfl, ?_⟩
    rintro rfl
    exact hG.not_isLink_self e _ he

theorem mem_of_isLink_last (hG : IsMultigraph G) {l : List α} {t x : α} {q : β → ℝ}
    (h : IsScan G c (l ++ [t]) q) {e : β} (he : G.IsLink e x t) : x ∈ l := by
  have hx := (h.mem_iff x).2 he.left_mem
  rw [List.mem_append, List.mem_singleton] at hx
  refine hx.resolve_right ?_
  rintro rfl
  exact hG.not_isLink_self e x he

/-- All the edges in `E(t)` have been scanned when CAPFOREST scans the last node `t`, so that all
their capacities have been added to `r(t)`. -/
theorem capacity_edgeCut_last (hG : IsMultigraph G) {l : List α} {t : α} {q : β → ℝ}
    (h : IsScan G c (l ++ [t]) q) : capacity c (G.edgeCut {t}) = backWeight G c l t := by
  refine finsum_mem_congr (Set.ext fun e => ?_) fun _ _ => rfl
  rw [mem_edgeCut_singleton_iff hG]
  constructor
  · rintro ⟨x, he⟩
    exact ⟨x, mem_of_isLink_last hG h he, he⟩
  · rintro ⟨x, -, he⟩
    exact ⟨x, he⟩

/-- The last element of a list with a given property. -/
private theorem exists_last_of_mem {P : α → Prop} {l : List α} {x : α} (hx : x ∈ l) (hP : P x) :
    ∃ p y s, l = p ++ y :: s ∧ P y ∧ ∀ z ∈ s, ¬ P z := by
  induction l using List.reverseRecOn with
  | nil => simp at hx
  | append_singleton l a ih =>
    by_cases ha : P a
    · exact ⟨l, a, [], rfl, ha, by simp⟩
    · rw [List.mem_append, List.mem_singleton] at hx
      obtain ⟨p, y, s, rfl, hy, hs⟩ := ih (hx.resolve_right (by rintro rfl; exact ha hP))
      refine ⟨p, y, s ++ [a], by simp, hy, fun z hz => ?_⟩
      rcases List.mem_append.1 hz with hz | hz
      · exact hs z hz
      · rwa [List.mem_singleton.1 hz]

/-- **Proof of Lemma 5.1 (1)** (`lem:5.1.last`). `max {q(e) | e ∈ E(t)} = ∑_{e ∈ E(t)} c(e)` for the
last node `t` scanned by CAPFOREST. The maximum exists when `E(t) ≠ ∅`. -/
theorem isGreatest_last (hN : IsNetwork G c) {l : List α} {t : α} {q : β → ℝ}
    (h : Capforest G c (l ++ [t]) q) (ht : (G.edgeCut {t}).Nonempty) :
    IsGreatest (q '' G.edgeCut {t}) (capacity c (G.edgeCut {t})) := by
  have hG := hN.toIsMultigraph
  obtain ⟨hq, -⟩ := (capforest_iff_isScan hG c _ q).1 h
  rw [capacity_edgeCut_last hG hq]
  constructor
  · obtain ⟨e₀, he₀⟩ := ht
    obtain ⟨x₀, he₀⟩ := (mem_edgeCut_singleton_iff hG).1 he₀
    obtain ⟨p, x, s, rfl, ⟨e₁, he₁⟩, hs⟩ := exists_last_of_mem (P := fun x => G.Adj x t)
      (mem_of_isLink_last hG hq he₀) ⟨e₀, he₀⟩
    obtain ⟨e, he, hqe⟩ := hq.exists_label_eq hG (p := p) (s := s ++ [t]) (by simp) (by simp) he₁
    refine ⟨e, (mem_edgeCut_singleton_iff hG).2 ⟨x, he⟩, hqe.trans ?_⟩
    refine finsum_mem_congr (Set.ext fun e => ⟨?_, ?_⟩) fun _ _ => rfl
    · rintro ⟨y, hy, he⟩
      exact ⟨y, by simp only [List.mem_append, List.mem_cons] at hy ⊢; tauto, he⟩
    · rintro ⟨y, hy, he⟩
      have hys : y ∉ s := fun hys => hs y hys ⟨e, he⟩
      exact ⟨y, by simp only [List.mem_append, List.mem_cons] at hy ⊢; tauto, he⟩
  · rintro _ ⟨e, he, rfl⟩
    have hpos : ∀ e ∈ E(G), 0 ≤ c e := fun e he => (hN.capacity_pos e he).le
    obtain ⟨x, hx⟩ := (mem_edgeCut_singleton_iff hG).1 he
    obtain ⟨p, s, rfl⟩ := List.append_of_mem (mem_of_isLink_last hG hq hx)
    refine (hq.label_le hG hpos (p := p) (s := s ++ [t]) (by simp) (by simp) hx).trans ?_
    refine backWeight_le_backWeight hG hpos (fun y hy => ?_) t
    simp only [List.mem_append, List.mem_cons] at hy ⊢
    tauto

/-- **Lemma 5.1 (1)** (`lem:5.1.1`), with its display **(5.1)** (`eq:5.1`). There exists an edge
`e ∈ E` with `q(e) ≥ δ(N)`. The statement supposes that `G` has an edge, which the paper does not
say: without edges there is none to find. Departure from the paper: the paper takes an edge of
`E(t)` for the last node `t`. If `G` is not connected, `E(t) = ∅` is possible; then `δ(N) = 0`, and
any edge will do. -/
theorem lemma5_1_1 (hN : IsNetwork G c) (hE : E(G).Nonempty) {l : List α} {q : β → ℝ}
    (h : Capforest G c l q) : ∃ e ∈ E(G), minCapacityDegree G c ≤ q e := by
  have hG := hN.toIsMultigraph
  have hq := ((capforest_iff_isScan hG c l q).1 h).1
  obtain ⟨e₀, he₀⟩ := hE
  rcases l.eq_nil_or_concat' with rfl | ⟨l, t, rfl⟩
  · obtain ⟨u, v, he₀⟩ := exists_isLink_of_mem_edgeSet he₀
    exact absurd ((hq.mem_iff u).2 he₀.left_mem) (by simp)
  · have hδ : minCapacityDegree G c ≤ capacity c (G.edgeCut {t}) :=
      csInf_le (hG.finite_vertexSet.image _).bddBelow ⟨t, (hq.mem_iff t).1 (by simp), rfl⟩
    rcases (G.edgeCut {t}).eq_empty_or_nonempty with ht | ht
    · have hpos : ∀ e ∈ E(G), 0 ≤ c e := fun e he => (hN.capacity_pos e he).le
      obtain ⟨p, x, s, y, hl, hy, hxy⟩ := hq.exists_isLink hG he₀
      refine ⟨e₀, he₀, hδ.trans ?_⟩
      rw [ht, capacity, finsum_mem_empty]
      exact (add_nonneg (backWeight_nonneg hpos p y) (hpos e₀ he₀)).trans
        (hq.le_label hpos hl hy hxy)
    · obtain ⟨e, he, hqe⟩ := (isGreatest_last hN h ht).1
      exact ⟨e, edgeCut_subset_edgeSet he, hδ.trans_eq hqe.symm⟩

/-- **(5.6)** (`eq:5.6`). If `c(e) < c'(e)` for all the edges, and CAPFOREST scans the nodes of the
two networks in the same order, then `q(e) < q'(e)`, for a `q'` that CAPFOREST can compute.

Departure from the paper: the paper derives (5.6) from the order of the nodes alone. With parallel
edges this is not enough. For two edges `e₁, e₂` between two nodes, `c = (1, 10)` and
`c' = (1.1, 10.1)`, the order `e₁, e₂` in `N` gives `q(e₂) = 11`, and the order `e₂, e₁` in `N'`
gives `q'(e₂) = 10.1`. Here `q'` belongs to the run on `N'` that also scans the edges between each
pair of nodes in the same order as the run on `N`. -/
theorem equation5_6 (hN : IsNetwork G c) {c' : β → ℝ} (hc : ∀ e ∈ E(G), c e < c' e) {l : List α}
    {q q₀ : β → ℝ} (h : Capforest G c l q) (h' : Capforest G c' l q₀) :
    ∃ q', Capforest G c' l q' ∧ ∀ e ∈ E(G), q e < q' e := by
  have hG := hN.toIsMultigraph
  obtain ⟨h, -⟩ := (capforest_iff_isScan hG c l q).1 h
  obtain ⟨h', -⟩ := (capforest_iff_isScan hG c' l q₀).1 h'
  obtain ⟨q', hq', hq'0, hqq'⟩ := h.exists_same_order hG h'.largest
  refine ⟨q', (capforest_iff_isScan hG c' l q').2 ⟨hq', hq'0⟩, fun e he => ?_⟩
  obtain ⟨p, y, es, hes, hqe, hqe'⟩ := hqq' e he
  rw [hqe, hqe']
  refine add_lt_add_of_le_of_lt (add_le_add ?_ ?_) (hc e he)
  · rw [backWeight_eq_sum hG, backWeight_eq_sum hG]
    exact Finset.sum_le_sum fun e he =>
      (hc e (backEdges_subset p y (by simpa using he))).le
  · exact List.sum_le_sum fun e he => (hc e (hes e he)).le

/-! ### Lemma 5.1 (2) -/

/-- **Lemma 5.1 (2)** for an integer vector `c`: it follows from Lemma 3.3 (3), applied to the edge
`e^{c(e)} ∈ E'_{q(e)}` of `G(N)`. -/
theorem lemma5_1_2_nat (hG : IsMultigraph G) {c : β → ℕ} (hc : ∀ e ∈ E(G), 0 < c e) {l : List α}
    {q : β → ℝ} (h : Capforest G (fun e => c e) l q) {e : β} {u v : α} (huv : G.IsLink e u v) :
    q e ≤ maxFlow G (fun e => c e) u v := by
  have hN : IsNetwork G (fun e => (c e : ℝ)) := ⟨hG, fun e he => Nat.cast_pos.2 (hc e he)⟩
  have huv' : u ≠ v := by
    rintro rfl
    exact hG.not_isLink_self e u huv
  obtain ⟨q', -, hq'⟩ := ((capforest_iff_isScan hG _ l q).1 h).1.exists_nat hG
  have hqe := (hq' e huv.edge_mem).1
  have hce := hc e huv.edge_mem
  have hlink : (expand G c).IsLink (e, c e - 1) u v := ⟨huv, Nat.sub_lt hce one_pos⟩
  have hlam := lemma3_3_3 (minCut_eq_edgeConnectivity_expand hG hc).1 (forest_expand hG hc h)
    (i := q' e) ⟨hlink.edge_mem, by push_cast [Nat.cast_sub hce]; linarith⟩ hlink
  rw [(maxFlow_eq_localMinCut hN huv.left_mem huv.right_mem huv').1,
    localMinCut_eq_localConnectivity_expand hG c huv', hqe]
  exact Nat.cast_le.2 (hlam.2.trans hlam.1)

theorem outflow_mul (G : Graph α β) (M : ℝ) (f : β → α → α → ℝ) (w : α) :
    outflow G (fun e u v => M * f e u v) w = M * outflow G f w := by
  rw [outflow, outflow, mul_finsum]
  refine finsum_congr fun p => ?_
  by_cases hp : G.IsLink p.1 w p.2 <;> simp [hp]

theorem IsFlow.mul {x y : α} {f : β → α → α → ℝ} (h : IsFlow G c x y f) {M : ℝ} (hM : 0 ≤ M) :
    IsFlow G (fun e => M * c e) x y (fun e u v => M * f e u v) where
  antisymm e u v he := by rw [h.antisymm e u v he, mul_neg]
  le_capacity e u v he := mul_le_mul_of_nonneg_left (h.le_capacity e u v he) hM
  conservation w hw hx hy := by rw [outflow_mul, h.conservation w hw hx hy, mul_zero]

/-- **Proof of Lemma 5.1 (2)** (`lem:5.1.2.flow`). `f(x, y; Ñ) = M f(x, y; N)` for the network `Ñ`
with the capacities `c̃(e) = M c(e)`. -/
theorem maxFlow_mul (G : Graph α β) (c : β → ℝ) (x y : α) {M : ℝ} (hM : 0 < M) :
    maxFlow G (fun e => M * c e) x y = M * maxFlow G c x y := by
  rw [maxFlow, maxFlow, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg hM.le]
  congr 1
  ext k
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨_, ⟨fun e u v => M⁻¹ * f e u v, ?_, rfl⟩, ?_⟩
    · have := IsFlow.mul hf (inv_nonneg.2 hM.le)
      simp only [inv_mul_cancel_left₀ hM.ne'] at this
      exact this
    · simp only [outflow_mul, smul_eq_mul, mul_inv_cancel_left₀ hM.ne']
  · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨_, IsFlow.mul hf hM.le, outflow_mul G M f x⟩

/-- Only the capacities of the edges of `G` matter. -/
theorem maxFlow_congr {c' : β → ℝ} (h : ∀ e ∈ E(G), c e = c' e) (x y : α) :
    maxFlow G c x y = maxFlow G c' x y := by
  have : ∀ f, IsFlow G c x y f ↔ IsFlow G c' x y f := fun f =>
    ⟨fun hf => ⟨hf.antisymm, fun e u v he => h e he.edge_mem ▸ hf.le_capacity e u v he,
      hf.conservation⟩,
    fun hf => ⟨hf.antisymm, fun e u v he => (h e he.edge_mem).symm ▸ hf.le_capacity e u v he,
      hf.conservation⟩⟩
  simp only [maxFlow, this]

/-- A common denominator `M` of rational capacities, and the integer capacities `M c(e)`. -/
theorem exists_common_denominator (hG : IsMultigraph G) {c : β → ℚ} (hc : ∀ e ∈ E(G), 0 < c e) :
    ∃ M : ℕ, 0 < M ∧ ∃ c' : β → ℕ, ∀ e ∈ E(G), (c' e : ℝ) = M * (c e : ℝ) := by
  refine ⟨∏ e ∈ hG.finite_edgeSet.toFinset, (c e).den, Finset.prod_pos fun e _ => (c e).den_pos,
    ?_⟩
  have : ∀ e, ∃ n : ℕ, e ∈ E(G) →
      (n : ℚ) = (∏ e ∈ hG.finite_edgeSet.toFinset, (c e).den : ℕ) * c e := by
    intro e
    by_cases he : e ∈ E(G)
    · obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun e => (c e).den)
        (hG.finite_edgeSet.mem_toFinset.2 he)
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 (hc e he).le)
      refine ⟨k * m, fun _ => ?_⟩
      have hden : ((c e).den : ℚ) * c e = m := by
        rw [Rat.den_mul_eq_num, hm, Int.cast_natCast]
      rw [hk, Nat.cast_mul, Nat.cast_mul, ← hden]
      ring
    · exact ⟨0, fun h => absurd h he⟩
  choose c' hc' using this
  exact ⟨c', fun e he => by exact_mod_cast hc' e he⟩

/-- **Proof of Lemma 5.1 (2)** (`lem:5.1.2.scaling`). CAPFOREST can scan the nodes of the network
with the capacities `c̃(e) = M c(e)` in the previous order, and then `q̃(e) = M q(e)`. -/
theorem capforest_mul (hG : IsMultigraph G) {M : ℝ} (hM : 0 < M) {l : List α} {q : β → ℝ}
    (h : Capforest G c l q) : Capforest G (fun e => M * c e) l (fun e => M * q e) := by
  obtain ⟨hq, hq0⟩ := (capforest_iff_isScan hG _ l q).1 h
  exact (capforest_iff_isScan hG _ l _).2 ⟨hq.map hG (AddMonoidHom.mulLeft M) fun a b hab =>
    mul_le_mul_of_nonneg_left hab hM.le, fun e he => by rw [hq0 e he, mul_zero]⟩

/-- **Lemma 5.1 (2)** for a rational vector `c`: CAPFOREST scans the nodes of `Ñ = (G, c̃)`, where
`c̃(e) = M c(e)` for a common denominator `M`, in the same order, with the labels
`q̃(e) = M q(e)`. -/
theorem lemma5_1_2_rat (hG : IsMultigraph G) {c : β → ℚ} (hc : ∀ e ∈ E(G), 0 < c e) {l : List α}
    {q : β → ℝ} (h : Capforest G (fun e => c e) l q) {e : β} {u v : α} (huv : G.IsLink e u v) :
    q e ≤ maxFlow G (fun e => c e) u v := by
  obtain ⟨M, hM, c', hc'⟩ := exists_common_denominator hG hc
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hscan : Capforest G (fun e => (c' e : ℝ)) l (fun e => M * q e) := by
    obtain ⟨hq, hq0⟩ := (capforest_iff_isScan hG _ l _).1 (capforest_mul hG hM' h)
    exact (capforest_iff_isScan hG _ l _).2
      ⟨hq.congr (fun e he => (hc' e he).symm) fun _ _ => rfl, hq0⟩
  have hpos : ∀ e ∈ E(G), 0 < c' e := fun e he => by
    have : (0 : ℝ) < c' e := by
      rw [hc' e he]
      exact mul_pos hM' (Rat.cast_pos.2 (hc e he))
    exact_mod_cast this
  have := lemma5_1_2_nat hG hpos hscan huv
  rw [maxFlow_congr hc', maxFlow_mul G _ u v hM'] at this
  exact le_of_mul_le_mul_left this hM'

/-- `f(x, y; N) ≤ ∑_{e ∈ F} c(e)` for every cut `F` that separates `x` and `y`. -/
theorem maxFlow_le_capacity (hN : IsNetwork G c) {x y : α} (hx : x ∈ V(G)) (hy : y ∈ V(G))
    (hxy : x ≠ y) {F : Set β} (hFE : F ⊆ E(G)) (hF : ¬ Joined (G.deleteEdges F) x y) :
    maxFlow G c x y ≤ capacity c F := by
  rw [(maxFlow_eq_localMinCut hN hx hy hxy).1]
  refine csInf_le ⟨0, ?_⟩ ⟨F, ⟨hFE, hF⟩, rfl⟩
  rintro _ ⟨F', ⟨hF'E, -⟩, rfl⟩
  exact finsum_nonneg fun e => finsum_nonneg fun he => (hN.capacity_pos e (hF'E he)).le

/-- **Lemma 5.1 (2)** for a connected graph `G` and a real vector `c`. If (5.2) does not hold for
`e`, there is a cut `F` that separates `u` and `v` with **(5.3)** (`eq:5.3`),
`Δ = q(e) - ∑_{e' ∈ F} c(e') > 0`, and the rational vector `c'` of Lemma A for `α = Δ/|E|`
contradicts the rational case: `∑_{e' ∈ F} c'(e') ≤ q(e) < q'(e)`. -/
theorem lemma5_1_2_of_connected (hN : IsNetwork G c) (hconn : Connected G) {l : List α}
    {q : β → ℝ} (h : Capforest G c l q) {e : β} {u v : α} (huv : G.IsLink e u v) :
    q e ≤ maxFlow G c u v := by
  have hG := hN.toIsMultigraph
  have huv' : u ≠ v := by
    rintro rfl
    exact hG.not_isLink_self e u huv
  by_contra! hlt
  obtain ⟨hmax, -, F, hFE, hF, hcF⟩ := maxFlow_eq_localMinCut hN huv.left_mem huv.right_mem huv'
  have hΔ : 0 < q e - capacity c F := by
    rw [hcF, ← hmax]
    exact sub_pos.2 hlt
  have hEpos : (0 : ℝ) < E(G).ncard :=
    Nat.cast_pos.2 ((Set.ncard_pos hG.finite_edgeSet).2 ⟨e, huv.edge_mem⟩)
  obtain ⟨c', hc', q₀, hq₀⟩ :=
    lemmaA_of_connected hN hconn h (div_pos hΔ hEpos)
  obtain ⟨q', hq', hqq'⟩ := equation5_6 hN (fun e he => (hc' e he).1) h hq₀
  have hpos : ∀ e ∈ E(G), (0 : ℝ) < c' e := fun e he => (hN.capacity_pos e he).trans (hc' e he).1
  have hflow := maxFlow_le_capacity ⟨hG, hpos⟩ huv.left_mem huv.right_mem huv' hFE hF
  have hrat := lemma5_1_2_rat hG (fun e he => Rat.cast_pos.1 (hpos e he)) hq' huv
  have hsum : capacity (fun e => (c' e : ℝ)) F ≤ q e := by
    have hFfin := hG.finite_edgeSet.subset hFE
    calc capacity (fun e => (c' e : ℝ)) F
        ≤ ∑ e' ∈ hFfin.toFinset, (c e' + (q e - capacity c F) / E(G).ncard) := by
          rw [capacity, finsum_mem_eq_finite_toFinset_sum _ hFfin]
          exact Finset.sum_le_sum fun e' he' => (hc' e' (hFE (by simpa using he'))).2.le
      _ = capacity c F + F.ncard * ((q e - capacity c F) / E(G).ncard) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            ← Set.ncard_eq_toFinset_card _ hFfin, capacity,
            finsum_mem_eq_finite_toFinset_sum _ hFfin]
      _ ≤ capacity c F + E(G).ncard * ((q e - capacity c F) / E(G).ncard) := by
          have := Set.ncard_le_ncard hFE hG.finite_edgeSet
          gcongr
      _ = q e := by rw [mul_div_cancel₀ _ hEpos.ne', add_sub_cancel]
  exact (hrat.trans (hflow.trans hsum)).not_gt (hqq' e huv.edge_mem)

/-- **Lemma 5.1 (2)** (`lem:5.1.2`), with its display **(5.2)** (`eq:5.2`). `f(u, v; N) ≥ q(e)` for
any `e = (u, v) ∈ E`. If `G` is not connected, the argument is applied to the component that
contains `e`. -/
theorem lemma5_1_2 (hN : IsNetwork G c) {l : List α} {q : β → ℝ} (h : Capforest G c l q) {e : β}
    {u v : α} (huv : G.IsLink e u v) : q e ≤ maxFlow G c u v := by
  classical
  obtain ⟨hH, hconn, huvH, hscan, hflow⟩ := capforest_component hN h huv
  have := lemma5_1_2_of_connected hH hconn hscan huvH
  rwa [Set.indicator_of_mem huvH.edge_mem, hflow] at this

end Nagamochi1992
