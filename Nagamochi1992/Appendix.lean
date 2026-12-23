module

public import Nagamochi1992.Section5.Labels

/-! # The Appendix: Lemma A

For a network `N = (G, c)` whose nodes CAPFOREST scans in the order `x_1, …, x_{|V|}`, there are
rational capacities `c'`, as close to `c` from above as one likes, for which CAPFOREST can scan the
nodes in the same order.

A position `l = p ++ x_i :: s` in the order `l` of the nodes gives the nodes `p` before `x_i` and
the nodes `s` after it, so that `|s| = |V| - i`; `E⁻(x_i)` is `backEdges G p x_i`, and the label
`r(x_j)` after `x_1, …, x_{i-1}` are scanned is `backWeight G c p x_j`. -/

@[expose] public section

namespace Nagamochi1992

open Graph

variable {α β : Type*} {G : Graph α β} {c : β → ℝ}

/-- Each edge belongs to one set `E⁻(x_i)` only. -/
theorem position_unique_of_mem_backEdges {l p s p' s' : List α} {y y' : α} {e : β} (hl : l.Nodup)
    (h : l = p ++ y :: s) (h' : l = p' ++ y' :: s') (he : e ∈ backEdges G p y)
    (he' : e ∈ backEdges G p' y') : p = p' ∧ y = y' ∧ s = s' := by
  obtain ⟨x, hx, he⟩ := he
  obtain ⟨x', hx', he'⟩ := he'
  obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem hx
  obtain ⟨p₁', p₂', rfl⟩ := List.append_of_mem hx'
  obtain ⟨-, -, -, rfl⟩ := scan_order_unique (p := p₁) (s := p₂ ++ y :: s) (p' := p₁')
    (s' := p₂' ++ y' :: s') hl (by simp [h]) (by simp) (by simp [h']) (by simp) he he'
  obtain ⟨hp, hs⟩ := hl.eq_and_eq_of_append_cons h h'
  exact ⟨hp, rfl, hs⟩

/-- **Appendix** (`app:union`). `E⁻(x_2) ∪ E⁻(x_3) ∪ ⋯ ∪ E⁻(x_{|V|}) = E`. -/
theorem iUnion_backEdges (hG : IsMultigraph G) {l : List α} {q : β → ℝ} (h : Capforest G c l q) :
    {e | ∃ p y s, l = p ++ y :: s ∧ p ≠ [] ∧ e ∈ backEdges G p y} = E(G) := by
  have hq := ((capforest_iff_isScan hG c l q).1 h).1
  ext e
  constructor
  · rintro ⟨p, y, -, -, -, he⟩
    exact backEdges_subset p y he
  · intro he
    obtain ⟨p, x, s, y, hl, hy, hxy⟩ := hq.exists_isLink hG he
    obtain ⟨s₁, s₂, rfl⟩ := List.append_of_mem hy
    exact ⟨p ++ x :: s₁, y, s₂, by simp [hl], by simp, x, by simp, hxy⟩

/-- **Appendix** (`app:nonempty`). `|E⁻(x_i)| ≥ 1` for `i = 2, …, |V|`, by the connectedness of `G`
and (A.1): some node not yet scanned has a positive label, and `x_i` has the largest. -/
theorem one_le_ncard_backEdges (hN : IsNetwork G c) (hc : Connected G) {l : List α} {q : β → ℝ}
    (h : Capforest G c l q) {p s : List α} {x : α} (hl : l = p ++ x :: s) (hp : p ≠ []) :
    1 ≤ (backEdges G p x).ncard := by
  have hG := hN.toIsMultigraph
  have hq := ((capforest_iff_isScan hG c l q).1 h).1
  have hpos := (hq.connected_iff hG hN.capacity_pos).1 hc p x s hl hp
  obtain ⟨z, hz, e, he⟩ := (backWeight_pos_iff hG hN.capacity_pos).1 hpos
  exact (Set.ncard_pos (hG.finite_backEdges p x)).2 ⟨e, z, hz, he⟩

/-- **(A.3)** (`eq:A.3`), the rational capacities of the proof of Lemma A:
`c(e) + θ(|V| - i)/|E⁻(x_i)| < c'(e) < c(e) + θ(|V| - i + 1)/|E⁻(x_i)|` for each `e ∈ E⁻(x_i)`.
Departure from the paper: the paper allows equality on the left, and then `c'(e) = c(e)` is possible
for `i = |V|`, where (5.4) asks for `c(e) < c'(e)`. -/
def EquationA3 (G : Graph α β) (c : β → ℝ) (l : List α) (θ : ℝ) (c' : β → ℚ) : Prop :=
  ∀ p y s, l = p ++ y :: s → ∀ e ∈ backEdges G p y,
    c e + θ * s.length / (backEdges G p y).ncard < c' e ∧
      (c' e : ℝ) < c e + θ * (s.length + 1) / (backEdges G p y).ncard

theorem IsMultigraph.ncard_backEdges_pos (hG : IsMultigraph G) {p : List α} {y : α}
    (h : (backEdges G p y).Nonempty) : (0 : ℝ) < (backEdges G p y).ncard :=
  Nat.cast_pos.2 ((Set.ncard_pos (hG.finite_backEdges p y)).2 h)

theorem exists_equationA3 (hG : IsMultigraph G) (c : β → ℝ) {l : List α} (hl : l.Nodup) {θ : ℝ}
    (hθ : 0 < θ) : ∃ c' : β → ℚ, EquationA3 G c l θ c' := by
  have : ∀ e, ∃ r : ℚ, ∀ p y s, l = p ++ y :: s → e ∈ backEdges G p y →
      c e + θ * s.length / (backEdges G p y).ncard < r ∧
        (r : ℝ) < c e + θ * (s.length + 1) / (backEdges G p y).ncard := by
    intro e
    by_cases h : ∃ p y s, l = p ++ y :: s ∧ e ∈ backEdges G p y
    · obtain ⟨p, y, s, h, he⟩ := h
      have hlt : c e + θ * s.length / (backEdges G p y).ncard <
          c e + θ * (s.length + 1) / (backEdges G p y).ncard := by
        have := hG.ncard_backEdges_pos ⟨e, he⟩
        gcongr
        linarith
      obtain ⟨r, hr⟩ := exists_rat_btwn hlt
      refine ⟨r, fun p' y' s' h' he' => ?_⟩
      obtain ⟨rfl, rfl, rfl⟩ := position_unique_of_mem_backEdges hl h h' he he'
      exact hr
    · exact ⟨0, fun p y s hl he => absurd ⟨p, y, s, hl, he⟩ h⟩
  choose c' hc' using this
  exact ⟨c', fun p y s h e he => hc' e p y s h he⟩

/-- **(A.4)** (`eq:A.4`). After `x_1, …, x_{i-1}` are scanned, `r'(x_i) ≥ r(x_i) + θ(|V| - i)`, by
(A.2) and (A.3). The statement supposes `E⁻(x_i) ≠ ∅`, which holds for `i ≥ 2` when `G` is
connected. -/
theorem equationA_4 (hG : IsMultigraph G) {l : List α} {θ : ℝ} {c' : β → ℚ}
    (hc' : EquationA3 G c l θ c') {p s : List α} {x : α} (hl : l = p ++ x :: s)
    (hx : (backEdges G p x).Nonempty) :
    backWeight G c p x + θ * s.length ≤ backWeight G (fun e => (c' e : ℝ)) p x := by
  have hpos := hG.ncard_backEdges_pos hx
  calc backWeight G c p x + θ * s.length
      = ∑ e ∈ (hG.finite_backEdges p x).toFinset,
          (c e + θ * s.length / (backEdges G p x).ncard) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Set.ncard_eq_toFinset_card _ (hG.finite_backEdges p x), backWeight_eq_sum hG,
          mul_div_cancel₀ _ hpos.ne']
    _ ≤ backWeight G (fun e => (c' e : ℝ)) p x := by
        rw [backWeight_eq_sum hG]
        exact Finset.sum_le_sum fun e he => (hc' p x s hl e (by simpa using he)).1.le

/-- **(A.5)** (`eq:A.5`). After `x_1, …, x_{i-1}` are scanned,
`r'(x_j) < r(x_j) + θ(|V| - j + 1)` for `j = i + 1, …, |V|`, by (A.3). -/
theorem equationA_5 (hG : IsMultigraph G) {l : List α} {θ : ℝ} (hθ : 0 < θ) {c' : β → ℚ}
    (hc' : EquationA3 G c l θ c') {p s₁ s₂ : List α} {x y : α}
    (hl : l = p ++ x :: (s₁ ++ y :: s₂)) :
    backWeight G (fun e => (c' e : ℝ)) p y < backWeight G c p y + θ * (s₂.length + 1) := by
  have hθs : 0 < θ * (s₂.length + 1) := by positivity
  rcases (backEdges G p y).eq_empty_or_nonempty with h | h
  · have h0 : ∀ w : β → ℝ, backWeight G w p y = 0 := fun w =>
      (congrArg (fun F => ∑ᶠ e ∈ F, w e) h).trans finsum_mem_empty
    rwa [h0, h0, zero_add]
  · have hsub : backEdges G p y ⊆ backEdges G (p ++ x :: s₁) y := backEdges_mono (by simp) y
    have hpos := hG.ncard_backEdges_pos (h.mono hsub)
    have hle : ((backEdges G p y).ncard : ℝ) ≤ (backEdges G (p ++ x :: s₁) y).ncard :=
      Nat.cast_le.2 (Set.ncard_le_ncard hsub (hG.finite_backEdges _ y))
    calc backWeight G (fun e => (c' e : ℝ)) p y
        < ∑ e ∈ (hG.finite_backEdges p y).toFinset,
            (c e + θ * (s₂.length + 1) / (backEdges G (p ++ x :: s₁) y).ncard) := by
          rw [backWeight_eq_sum hG]
          refine Finset.sum_lt_sum_of_nonempty (by simpa using h) fun e he => ?_
          exact (hc' (p ++ x :: s₁) y s₂ (by simp [hl]) e (hsub (by simpa using he))).2
      _ = backWeight G c p y + (backEdges G p y).ncard *
            (θ * (s₂.length + 1) / (backEdges G (p ++ x :: s₁) y).ncard) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            ← Set.ncard_eq_toFinset_card _ (hG.finite_backEdges p y), backWeight_eq_sum hG]
      _ ≤ backWeight G c p y + θ * (s₂.length + 1) := by
          refine add_le_add_right ?_ _
          rw [mul_div_assoc', div_le_iff₀ hpos, mul_comm]
          exact mul_le_mul_of_nonneg_left hle hθs.le

/-- A label is zero only if no edge to the scanned nodes has contributed to it. -/
theorem IsNetwork.backEdges_eq_empty (hN : IsNetwork G c) {p : List α} {y : α}
    (h : backWeight G c p y ≤ 0) : backEdges G p y = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun e ⟨x, hx, he⟩ => h.not_gt ?_
  exact (backWeight_pos_iff hN.toIsMultigraph hN.capacity_pos).2 ⟨x, hx, e, he⟩

/-- The induction step of Lemma A: CAPFOREST applied to `N' = (G, c')` can choose `x_i` after
`x_{i-1}`, if `E⁻(x_i) ≠ ∅`. By (A.5), (A.1) and (A.4),
`r'(x_j) < r(x_j) + θ(|V| - j + 1) ≤ r(x_j) + θ(|V| - i) ≤ r(x_i) + θ(|V| - i) ≤ r'(x_i)`. -/
theorem largest_of_equationA3 (hG : IsMultigraph G) {l : List α} {q : β → ℝ} (h : IsScan G c l q)
    {θ : ℝ} (hθ : 0 < θ) {c' : β → ℚ} (hc' : EquationA3 G c l θ c') {p s : List α} {x : α}
    (hl : l = p ++ x :: s) (hx : (backEdges G p x).Nonempty) {y : α} (hy : y ∈ s) :
    backWeight G (fun e => (c' e : ℝ)) p y ≤ backWeight G (fun e => (c' e : ℝ)) p x := by
  have hA1 := h.largest p x s hl y hy
  obtain ⟨s₁, s₂, rfl⟩ := List.append_of_mem hy
  calc backWeight G (fun e => (c' e : ℝ)) p y
      ≤ backWeight G c p y + θ * (s₂.length + 1) := (equationA_5 hG hθ hc' hl).le
    _ ≤ backWeight G c p y + θ * (s₁ ++ y :: s₂).length := by
        gcongr
        simp
    _ ≤ backWeight G c p x + θ * (s₁ ++ y :: s₂).length := by gcongr
    _ ≤ backWeight G (fun e => (c' e : ℝ)) p x := equationA_4 hG hc' hl hx

/-- The induction of Lemma A for a connected graph `G`. For `x_1` the claim is obvious, all the
labels being zero, and `|E⁻(x_i)| ≥ 1` for `i ≥ 2`. -/
theorem largest_of_connected (hN : IsNetwork G c) (hconn : Connected G) {l : List α} {q : β → ℝ}
    (h : Capforest G c l q) {θ : ℝ} (hθ : 0 < θ) {c' : β → ℚ} (hc' : EquationA3 G c l θ c')
    {p s : List α} {x : α} (hl : l = p ++ x :: s) {y : α} (hy : y ∈ s) :
    backWeight G (fun e => (c' e : ℝ)) p y ≤ backWeight G (fun e => (c' e : ℝ)) p x := by
  have hG := hN.toIsMultigraph
  rcases eq_or_ne p [] with rfl | hp
  · rw [backWeight_nil, backWeight_nil]
  · have hx := one_le_ncard_backEdges hN hconn h hl hp
    exact largest_of_equationA3 hG ((capforest_iff_isScan hG c l q).1 h).1 hθ hc' hl
      ((Set.ncard_pos (hG.finite_backEdges p x)).1 hx) hy

/-- If `E⁻(x_i) = ∅`, then `r(x_i) = 0` is the largest label, hence no unscanned node has an edge to
a scanned one, and the labels of the unscanned nodes are zero for any capacities. -/
theorem largest_of_backEdges_eq_empty (hN : IsNetwork G c) {l : List α} {q : β → ℝ}
    (h : IsScan G c l q) (c' : β → ℝ) {p s : List α} {x : α} (hl : l = p ++ x :: s)
    (hx : backEdges G p x = ∅) {y : α} (hy : y ∈ s) :
    backWeight G c' p y ≤ backWeight G c' p x := by
  have h0 : ∀ {z : α}, backEdges G p z = ∅ → ∀ w : β → ℝ, backWeight G w p z = 0 := fun hz w =>
    (congrArg (fun F => ∑ᶠ e ∈ F, w e) hz).trans finsum_mem_empty
  rw [h0 hx, h0 (hN.backEdges_eq_empty ((h.largest p x s hl y hy).trans_eq (h0 hx c)))]

/-- The rational capacities of (A.3) satisfy (5.4) for `θ = α/|V|`. -/
theorem equation5_4_of_equationA3 (hG : IsMultigraph G) {l : List α} {q : β → ℝ}
    (h : IsScan G c l q) {a : ℝ} (ha : 0 < a) {c' : β → ℚ}
    (hc' : EquationA3 G c l (a / l.length) c') {e : β} (he : e ∈ E(G)) :
    c e < c' e ∧ (c' e : ℝ) < c e + a := by
  obtain ⟨p, x, s, y, hl, hy, hxy⟩ := h.exists_isLink hG he
  obtain ⟨s₁, s₂, rfl⟩ := List.append_of_mem hy
  have heB : e ∈ backEdges G (p ++ x :: s₁) y := ⟨x, by simp, hxy⟩
  obtain ⟨h₁, h₂⟩ := hc' (p ++ x :: s₁) y s₂ (by simp [hl]) e heB
  have hB : (1 : ℝ) ≤ (backEdges G (p ++ x :: s₁) y).ncard := by
    exact_mod_cast hG.ncard_backEdges_pos ⟨e, heB⟩
  have hlen : (s₂.length : ℝ) + 1 ≤ l.length := by
    rw [hl]
    norm_cast
    simp only [List.length_append, List.length_cons]
    omega
  have hl0 : (0 : ℝ) < l.length := by linarith [(Nat.cast_nonneg s₂.length : (0 : ℝ) ≤ _)]
  constructor
  · refine lt_of_le_of_lt ?_ h₁
    have : 0 ≤ a / l.length * s₂.length / (backEdges G (p ++ x :: s₁) y).ncard := by positivity
    linarith
  · refine h₂.trans_le ?_
    gcongr
    calc a / l.length * (s₂.length + 1) / (backEdges G (p ++ x :: s₁) y).ncard
        ≤ a / l.length * (s₂.length + 1) := div_le_self (by positivity) hB
      _ ≤ a / l.length * l.length := by gcongr
      _ = a := div_mul_cancel₀ _ hl0.ne'

/-- The common part of the proof of Lemma A: the choice of `θ` and of the capacities of (A.3), and
the run on `N' = (G, c')` once each node of the order has the largest label `r'` when it is
scanned. -/
theorem exists_capacity_of_largest (hN : IsNetwork G c) {l : List α} {q : β → ℝ}
    (h : Capforest G c l q) {a : ℝ} (ha : 0 < a)
    (hlargest : ∀ θ : ℝ, 0 < θ → ∀ c' : β → ℚ, EquationA3 G c l θ c' →
      ∀ p x s, l = p ++ x :: s → ∀ y ∈ s,
        backWeight G (fun e => (c' e : ℝ)) p y ≤ backWeight G (fun e => (c' e : ℝ)) p x) :
    ∃ c' : β → ℚ, (∀ e ∈ E(G), c e < c' e ∧ (c' e : ℝ) < c e + a) ∧
      ∃ q', Capforest G (fun e => c' e) l q' := by
  have hG := hN.toIsMultigraph
  obtain ⟨hq, -⟩ := (capforest_iff_isScan hG c l q).1 h
  have hl : 0 < l.length := by
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (two_pos.trans_le hG.two_le_ncard).ne'
    exact List.length_pos_of_mem ((hq.mem_iff x).2 hx)
  have hθ : 0 < a / l.length := by positivity
  obtain ⟨c', hc'⟩ := exists_equationA3 hG c hq.nodup hθ
  refine ⟨c', fun e he => equation5_4_of_equationA3 hG hq ha hc' he, ?_⟩
  obtain ⟨q', hq', hq'0, -⟩ := hq.exists_same_order hG (hlargest _ hθ c' hc')
  exact ⟨q', (capforest_iff_isScan hG _ l q').2 ⟨hq', hq'0⟩⟩

/-- **Lemma A** (`lem:A`) for a connected graph `G`, as the paper proves it: the graph is the one of
the proof of Lemma 5.1 (2), which is supposed to be connected. For any `α > 0` there is a rational
capacity vector `c'` that satisfies (5.4), `c(e) < c'(e) < c(e) + α`, and (5.5): CAPFOREST can scan
the nodes of `(G, c')` in the same order as those of `(G, c)`. -/
theorem lemmaA_of_connected (hN : IsNetwork G c) (hconn : Connected G) {l : List α} {q : β → ℝ}
    (h : Capforest G c l q) {a : ℝ} (ha : 0 < a) :
    ∃ c' : β → ℚ, (∀ e ∈ E(G), c e < c' e ∧ (c' e : ℝ) < c e + a) ∧
      ∃ q', Capforest G (fun e => c' e) l q' :=
  exists_capacity_of_largest hN h ha fun _ hθ _ hc' _ _ _ hl _ hy =>
    largest_of_connected hN hconn h hθ hc' hl hy

/-- **Lemma A** (`lem:A`). For any `α > 0` there is a rational capacity vector `c'` that satisfies
**(5.4)** (`eq:5.4`), `c(e) < c'(e) < c(e) + α`, and **(5.5)** (`eq:5.5`): CAPFOREST can scan the
nodes of `(G, c')` in the same order as those of `(G, c)`.

The paper supposes `G` connected, so that `|E⁻(x_i)| ≥ 1` for `i ≥ 2` (`lemmaA_of_connected`). The
statement holds without this assumption: the case `E⁻(x_i) = ∅` for some `i ≥ 2`, which only a
disconnected graph has, goes beyond the paper. -/
theorem lemmaA (hN : IsNetwork G c) {l : List α} {q : β → ℝ} (h : Capforest G c l q) {a : ℝ}
    (ha : 0 < a) :
    ∃ c' : β → ℚ, (∀ e ∈ E(G), c e < c' e ∧ (c' e : ℝ) < c e + a) ∧
      ∃ q', Capforest G (fun e => c' e) l q' := by
  have hG := hN.toIsMultigraph
  have hq := ((capforest_iff_isScan hG c l q).1 h).1
  refine exists_capacity_of_largest hN h ha fun θ hθ c' hc' p x s hl y hy => ?_
  rcases (backEdges G p x).eq_empty_or_nonempty with hx | hx
  · exact largest_of_backEdges_eq_empty hN hq _ hl hx hy
  · exact largest_of_equationA3 hG hq hθ hc' hl hx hy

end Nagamochi1992
