module

public import Nagamochi1992.Section5.Mincut
public import Nagamochi1992.Machine.Loops
public import Nagamochi1992.Programs.Representation

/-! # The minimum degree of the current graph

`measureNat` and `measureReal` compute `δ(G')` for the current graph `G'` and a node that attains
it. The degree of a node `x` is accumulated edge by edge, over the ends of the edges at `x`. -/

@[expose] public section

namespace Nagamochi1992.Programs

open Graph Program

variable {K : Type*} [AddCommMonoid K] {s s' : Memory} {H : Graph ℕ ℕ} {w : ℕ → K}
  {eid a b : ℕ → ℕ} {x j : ℕ}

/-! ### The weight at a node -/

/-- The weight of the edges `eid 0, …, eid (j - 1)` at the node `x`, counted at each end. -/
private def endSum (w : ℕ → K) (eid a b : ℕ → ℕ) (x j : ℕ) : K :=
  ∑ i ∈ Finset.range j,
    ((if a (eid i) = x then w (eid i) else 0) + (if b (eid i) = x then w (eid i) else 0))

@[simp]
private theorem endSum_zero : endSum w eid a b x 0 = 0 := by simp [endSum]

private theorem endSum_succ : endSum w eid a b x (j + 1) = endSum w eid a b x j +
    ((if a (eid j) = x then w (eid j) else 0) + (if b (eid j) = x then w (eid j) else 0)) := by
  rw [endSum, Finset.sum_range_succ, endSum]

/-- Over all the edges of the current graph, the weight at `x` is that of `E(x)`. -/
private theorem Current.endSum_eq (hG : IsMultigraph H) (h : Current s H) (w : ℕ → K) (x : ℕ) :
    endSum w (s.natArray "eid") (s.natArray "a") (s.natArray "b") x (s.nat "M") =
      ∑ᶠ e ∈ H.edgeCut {x}, w e := by
  classical
  have hsum : endSum w (s.natArray "eid") (s.natArray "a") (s.natArray "b") x (s.nat "M") =
      ∑ᶠ i ∈ {j | j < s.nat "M"}, (if s.natArray "eid" i ∈ H.edgeCut {x} then
        w (s.natArray "eid" i) else 0) := by
    have hset : {j | j < s.nat "M"} = (Finset.range (s.nat "M") : Set ℕ) := by ext; simp
    rw [hset, finsum_mem_coe_finset, endSum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have he := h.bijOn_eid.mapsTo (Finset.mem_range.1 hi)
    have hlink := h.isLink _ he
    have hne := hG.ne_of_isLink hlink
    simp only [hlink.mem_edgeCut_iff, Set.mem_singleton_iff]
    by_cases ha : s.natArray "a" (s.natArray "eid" i) = x
    · have hb : s.natArray "b" (s.natArray "eid" i) ≠ x := fun hb => hne (ha.trans hb.symm)
      simp [ha, hb]
    · simp [ha]
  rw [hsum, finsum_mem_eq_of_bijOn (g := fun e => if e ∈ H.edgeCut {x} then w e else 0) _
    h.bijOn_eid fun _ _ => rfl]
  have hE := hG.finite_edgeSet
  rw [finsum_mem_eq_finite_toFinset_sum _ hE,
    finsum_mem_eq_finite_toFinset_sum _ (hG.finite_edgeCut {x}), ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext e
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
  exact ⟨fun h => h.2, fun h => ⟨edgeCut_subset_edgeSet h, h⟩⟩

private theorem Current.node_mem (h : Current s H) (hj : j < s.nat "N") :
    s.natArray "node" j ∈ V(H) := h.bijOn_node.mapsTo hj

private theorem Current.exists_node (h : Current s H) (hx : x ∈ V(H)) :
    ∃ j < s.nat "N", s.natArray "node" j = x := h.bijOn_node.surjOn hx

/-! ### The loops of `measureNat` -/

private theorem zeroDegNat_spec (h : Current s H) :
    Within (forLt "j" "N" ("deg"⟦"node"⟪"j"⟫⟧ ≔ 𝟎)) s (3 * s.nat "N" + 2) fun s' =>
      ∀ x ∈ V(H), s'.natArray "deg" x = 0 := by
  refine (Within.forLt (c := 1) (fun j s' => s'.natArray "node" = s.natArray "node" ∧
    ∀ i < j, s'.natArray "deg" (s.natArray "node" i) = 0) (by decide) rfl (by simp) ?_).mono
    le_rfl ?_
  · rintro j s₁ hj hi hn ⟨hnode, hdeg⟩
    refine Within.of_wp ?_
    simp only [wp_setNatArray, NatExpr.eval, hi, hnode]
    refine ⟨le_rfl, by simpa using hi, by simpa using hn, by simpa using hnode, fun i hij => ?_⟩
    simp only [Memory.natArray_setNat, Memory.natArray_setNatArray, ite_true, Function.update_apply]
    split
    · rfl
    · next hne =>
      refine hdeg i ((Nat.lt_succ_iff_lt_or_eq.1 hij).resolve_right ?_)
      rintro rfl
      exact hne rfl
  · rintro s' ⟨⟨-, h'⟩, -, -⟩ x hx
    obtain ⟨j, hj, rfl⟩ := h.exists_node hx
    exact h' j hj

private theorem countDegNat_spec (h0 : ∀ x ∈ V(H), s.natArray "deg" x = 0) :
    Within (forLt "j" "M" (
      "e" ≔ "eid"⟪"j"⟫ ;;
      "deg"⟦"a"⟪"e"⟫⟧ ≔ .succ ("deg"⟪"a"⟪"e"⟫⟫) ;;
      "deg"⟦"b"⟪"e"⟫⟧ ≔ .succ ("deg"⟪"b"⟪"e"⟫⟫))) s (5 * s.nat "M" + 2) fun s' =>
      ∀ x ∈ V(H), s'.natArray "deg" x = endSum (fun _ => 1) (s.natArray "eid") (s.natArray "a")
        (s.natArray "b") x (s.nat "M") := by
  refine (Within.forLt (c := 3) (fun j s' => s'.natArray "eid" = s.natArray "eid" ∧
    s'.natArray "a" = s.natArray "a" ∧ s'.natArray "b" = s.natArray "b" ∧
    ∀ x ∈ V(H), s'.natArray "deg" x = endSum (fun _ => 1) (s.natArray "eid") (s.natArray "a")
        (s.natArray "b") x j) (by decide) rfl (by simpa using h0) ?_).mono le_rfl
    fun s' h' => h'.1.2.2.2
  rintro j s₁ hj hi hn ⟨heid, ha, hb, hdeg⟩
  refine Within.of_wp ?_
  simp [hi, hn, heid, ha, hb]
  intro x hx
  rw [endSum_succ, ← hdeg x hx]
  simp only [Function.update_apply, eq_comm (a := x)]
  split_ifs <;> simp_all [add_assoc]

private theorem minDegNat_spec (h : Current s H) (hw : s.nat "wmin" ∈ V(H)) :
    Within (forLt "j" "N" (
      .cond ("deg"⟪"node"⟪"j"⟫⟫ <ₙ "deg"⟪"wmin"⟫) ("wmin" ≔ "node"⟪"j"⟫) .skip)) s
      (4 * s.nat "N" + 2) fun s' => s'.nat "wmin" ∈ V(H) ∧
        ∀ x ∈ V(H), s.natArray "deg" (s'.nat "wmin") ≤ s.natArray "deg" x := by
  refine (Within.forLt (c := 2) (fun j s' => s'.natArray = s.natArray ∧ s'.nat "wmin" ∈ V(H) ∧
    ∀ i < j, s.natArray "deg" (s'.nat "wmin") ≤ s.natArray "deg" (s.natArray "node" i))
    (by decide) rfl (by simpa using hw) ?_).mono le_rfl ?_
  · rintro j s₁ hj hi hn ⟨harr, hw, hmin⟩
    refine Within.of_wp ?_
    simp only [wp_cond, wp_setNat, wp_skip, NatExpr.eval, Test.Holds, hi, harr]
    refine ⟨by omega, fun hlt => ⟨by omega, by simpa using hi, by simpa using hn, ?_⟩,
      fun hlt => ⟨by omega, trivial, hn, ?_⟩⟩
    · simp only [Memory.natArray_setNat, Memory.nat_setNat]
      refine ⟨harr, by simpa using h.node_mem hj, fun i hij => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with hij | rfl
      · simpa using hlt.le.trans (hmin i hij)
      · simp
    · simp only [Memory.natArray_setNat, Memory.nat_setNat]
      refine ⟨harr, by simpa using hw, fun i hij => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with hij | rfl
      · simpa using hmin i hij
      · simpa using hlt
  · rintro s' ⟨⟨-, hw, hmin⟩, -, -⟩
    refine ⟨hw, fun x hx => ?_⟩
    obtain ⟨j, hj, rfl⟩ := h.exists_node hx
    exact hmin j hj

/-! ### The loops of `measureReal` -/

private theorem zeroDegReal_spec (h : Current s H) :
    Within (forLt "j" "N" ("deg"⟦"node"⟪"j"⟫⟧ ≔ᵣ .zero)) s (3 * s.nat "N" + 2) fun s' =>
      ∀ x ∈ V(H), s'.realArray "deg" x = 0 := by
  refine (Within.forLt (c := 1) (fun j s' => s'.natArray "node" = s.natArray "node" ∧
    ∀ i < j, s'.realArray "deg" (s.natArray "node" i) = 0) (by decide) rfl (by simp) ?_).mono
    le_rfl ?_
  · rintro j s₁ hj hi hn ⟨hnode, hdeg⟩
    refine Within.of_wp ?_
    simp only [wp_setRealArray, NatExpr.eval, RealExpr.eval, hi, hnode]
    refine ⟨le_rfl, by simpa using hi, by simpa using hn, by simpa using hnode, fun i hij => ?_⟩
    simp only [Memory.realArray_setNat, Memory.realArray_setRealArray, ite_true,
      Function.update_apply]
    split
    · rfl
    · next hne =>
      refine hdeg i ((Nat.lt_succ_iff_lt_or_eq.1 hij).resolve_right ?_)
      rintro rfl
      exact hne rfl
  · rintro s' ⟨⟨-, h'⟩, -, -⟩ x hx
    obtain ⟨j, hj, rfl⟩ := h.exists_node hx
    exact h' j hj

private theorem countDegReal_spec (h0 : ∀ x ∈ V(H), s.realArray "deg" x = 0) :
    Within (forLt "j" "M" (
      "e" ≔ "eid"⟪"j"⟫ ;;
      "deg"⟦"a"⟪"e"⟫⟧ ≔ᵣ "deg"⟪"a"⟪"e"⟫⟫ᵣ +ᵣ "w"⟪"e"⟫ᵣ ;;
      "deg"⟦"b"⟪"e"⟫⟧ ≔ᵣ "deg"⟪"b"⟪"e"⟫⟫ᵣ +ᵣ "w"⟪"e"⟫ᵣ)) s (5 * s.nat "M" + 2) fun s' =>
      ∀ x ∈ V(H), s'.realArray "deg" x = endSum (s.realArray "w") (s.natArray "eid")
        (s.natArray "a") (s.natArray "b") x (s.nat "M") := by
  refine (Within.forLt (c := 3) (fun j s' => s'.natArray = s.natArray ∧
    s'.realArray "w" = s.realArray "w" ∧
    ∀ x ∈ V(H), s'.realArray "deg" x = endSum (s.realArray "w") (s.natArray "eid")
      (s.natArray "a") (s.natArray "b") x j) (by decide) rfl (by simpa using h0) ?_).mono le_rfl
    fun s' h' => h'.1.2.2
  rintro j s₁ hj hi hn ⟨harr, hw, hdeg⟩
  refine Within.of_wp ?_
  simp [hi, hn, harr, hw]
  intro x hx
  rw [endSum_succ, ← hdeg x hx]
  simp only [Function.update_apply, eq_comm (a := x)]
  split_ifs <;> simp_all [add_assoc]

private theorem minDegReal_spec (h : Current s H) (hw : s.nat "wmin" ∈ V(H)) :
    Within (forLt "j" "N" (
      .cond ("deg"⟪"node"⟪"j"⟫⟫ᵣ <ᵣ "deg"⟪"wmin"⟫ᵣ) ("wmin" ≔ "node"⟪"j"⟫) .skip)) s
      (4 * s.nat "N" + 2) fun s' => s'.nat "wmin" ∈ V(H) ∧
        ∀ x ∈ V(H), s.realArray "deg" (s'.nat "wmin") ≤ s.realArray "deg" x := by
  refine (Within.forLt (c := 2) (fun j s' => s'.natArray = s.natArray ∧
    s'.realArray = s.realArray ∧ s'.nat "wmin" ∈ V(H) ∧
    ∀ i < j, s.realArray "deg" (s'.nat "wmin") ≤ s.realArray "deg" (s.natArray "node" i))
    (by decide) rfl (by simpa using hw) ?_).mono le_rfl ?_
  · rintro j s₁ hj hi hn ⟨harr, harr', hw, hmin⟩
    refine Within.of_wp ?_
    simp only [wp_cond, wp_setNat, wp_skip, NatExpr.eval, RealExpr.eval, Test.Holds, hi, harr,
      harr']
    refine ⟨by omega, fun hlt => ⟨by omega, by simpa using hi, by simpa using hn, ?_⟩,
      fun hlt => ⟨by omega, trivial, hn, ?_⟩⟩
    · simp only [Memory.natArray_setNat, Memory.realArray_setNat, Memory.nat_setNat]
      refine ⟨harr, harr', by simpa using h.node_mem hj, fun i hij => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with hij | rfl
      · simpa using hlt.le.trans (hmin i hij)
      · simp
    · simp only [Memory.natArray_setNat, Memory.realArray_setNat, Memory.nat_setNat]
      refine ⟨harr, harr', by simpa using hw, fun i hij => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with hij | rfl
      · simpa using hmin i hij
      · simpa using hlt
  · rintro s' ⟨⟨-, -, hw, hmin⟩, -, -⟩
    refine ⟨hw, fun x hx => ?_⟩
    obtain ⟨j, hj, rfl⟩ := h.exists_node hx
    exact hmin j hj

/-! ### The minimum degrees -/

/-- `measureNat` computes the minimum degree `d` of the current graph and a node `wmin` that attains
it, compares `d` with the former value of `k`, where `has = 0` stands for `k = +∞`, and with `0`,
and replaces `k` by the minimum of both. -/
theorem measureNat_spec (hG : IsMultigraph H) (h : Current s H) :
    Within measureNat s (12 * (s.nat "N" + s.nat "M") + 20) fun s' =>
      s'.nat "wmin" ∈ V(H) ∧ (H.edgeCut {s'.nat "wmin"}).ncard = minDegree H ∧
      s'.nat "d" = minDegree H ∧
      (0 < s'.nat "better" ↔ s.nat "has" = 0 ∨ minDegree H < s.nat "k") ∧
      (s.nat "has" = 0 ∨ minDegree H < s.nat "k" → s'.nat "k" = minDegree H) ∧
      (¬ (s.nat "has" = 0 ∨ minDegree H < s.nat "k") → s'.nat "k" = s.nat "k") ∧
      (0 < s'.nat "pos" ↔ 0 < minDegree H) := by
  have hN : 0 < s.nat "N" := by have := h.ncard_vertexSet; have := hG.two_le_ncard; omega
  refine Within.of_wp ?_
  rw [measureNat, wp_seq]
  refine (zeroDegNat_spec h).wp (by omega) fun s₁ k₁ h₁ f₁ hk₁ => ?_
  have hM₁ : s₁.nat "M" = s.nat "M" := f₁.nat _ (by decide)
  rw [wp_seq]
  refine (countDegNat_spec h₁).wp (by omega) fun s₂ k₂ h₂ f₂ hk₂ => ?_
  have c₁ : Current s₁ H := h.frame f₁ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have c₂ : Current s₂ H := c₁.frame f₂ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have hN₂ : s₂.nat "N" = s.nat "N" := (f₂.nat _ (by decide)).trans (f₁.nat _ (by decide))
  have hdeg : ∀ x ∈ V(H), s₂.natArray "deg" x = (H.edgeCut {x}).ncard := fun x hx => by
    rw [h₂ x hx, c₁.endSum_eq hG, finsum_mem_eq_finite_toFinset_sum _ (hG.finite_edgeCut {x}),
      Finset.sum_const, smul_eq_mul, mul_one, Set.ncard_eq_toFinset_card _ (hG.finite_edgeCut {x})]
  have hk' : s₂.nat "k" = s.nat "k" := (f₂.nat _ (by decide)).trans (f₁.nat _ (by decide))
  have hh' : s₂.nat "has" = s.nat "has" := (f₂.nat _ (by decide)).trans (f₁.nat _ (by decide))
  rw [wp_seq, wp_setNat]
  refine ⟨by omega, ?_⟩
  rw [wp_seq]
  simp only [NatExpr.eval]
  have c₃ : Current (s₂.setNat "wmin" (s₂.natArray "node" 0)) H :=
    c₂.congr (by simp) (by simp) rfl rfl rfl rfl
  refine (minDegNat_spec c₃ (by simpa using c₂.node_mem (hN₂ ▸ hN))).wp (by simp; omega)
    fun s₄ k₄ h₄ f₄ hk₄ => ?_
  simp only [Memory.nat_setNat, Memory.natArray_setNat, ite_eq_right (by decide : ¬ "N" = "wmin")]
    at h₄ hk₄
  obtain ⟨hw, hmin⟩ := h₄
  have hdeg₄ : s₄.natArray "deg" = s₂.natArray "deg" := f₄.natArray _ (by decide)
  have hk₅ : s₄.nat "k" = s.nat "k" := (f₄.nat _ (by decide)).trans (by simpa using hk')
  have hh₅ : s₄.nat "has" = s.nat "has" := (f₄.nat _ (by decide)).trans (by simpa using hh')
  have hδ : s₂.natArray "deg" (s₄.nat "wmin") = minDegree H := by
    obtain ⟨x, hx, hδ⟩ := exists_ncard_edgeCut_eq_minDegree hG
    refine le_antisymm ((hmin x hx).trans_eq ((hdeg x hx).trans hδ)) ?_
    rw [hdeg _ hw]
    exact minDegree_le hw
  have hδ' := hδ
  rw [hdeg _ hw] at hδ'
  obtain ⟨k, rfl⟩ : ∃ k, k₄ = k + 12 := ⟨k₄ - 12, by omega⟩
  by_cases hh : s.nat "has" = 0 <;> by_cases hlt : minDegree H < s.nat "k" <;>
    by_cases hpos : 0 < minDegree H <;>
      simp [wp_cond, hdeg₄, hδ, hδ', hw, hk₅, hh₅, hh, hlt, hpos]

/-- `measureReal` does for the current network `(H, w)` what `measureNat` does for a multigraph. -/
theorem measureReal_spec (hG : IsMultigraph H) (h : Current s H) :
    Within measureReal s (12 * (s.nat "N" + s.nat "M") + 20) fun s' =>
      s'.nat "wmin" ∈ V(H) ∧
      capacity (s.realArray "w") (H.edgeCut {s'.nat "wmin"}) =
        minCapacityDegree H (s.realArray "w") ∧
      s'.real "d" = minCapacityDegree H (s.realArray "w") ∧
      (0 < s'.nat "better" ↔
        s.nat "has" = 0 ∨ minCapacityDegree H (s.realArray "w") < s.real "k") ∧
      (s.nat "has" = 0 ∨ minCapacityDegree H (s.realArray "w") < s.real "k" →
        s'.real "k" = minCapacityDegree H (s.realArray "w")) ∧
      (¬ (s.nat "has" = 0 ∨ minCapacityDegree H (s.realArray "w") < s.real "k") →
        s'.real "k" = s.real "k") ∧
      (0 < s'.nat "pos" ↔ 0 < minCapacityDegree H (s.realArray "w")) := by
  have hN : 0 < s.nat "N" := by have := h.ncard_vertexSet; have := hG.two_le_ncard; omega
  refine Within.of_wp ?_
  rw [measureReal, wp_seq]
  refine (zeroDegReal_spec h).wp (by omega) fun s₁ k₁ h₁ f₁ hk₁ => ?_
  have hM₁ : s₁.nat "M" = s.nat "M" := f₁.nat _ (by decide)
  have hw₁ : s₁.realArray "w" = s.realArray "w" := f₁.realArray _ (by decide)
  rw [wp_seq]
  refine (countDegReal_spec h₁).wp (by omega) fun s₂ k₂ h₂ f₂ hk₂ => ?_
  have c₁ : Current s₁ H := h.frame f₁ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have c₂ : Current s₂ H := c₁.frame f₂ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have hN₂ : s₂.nat "N" = s.nat "N" := (f₂.nat _ (by decide)).trans (f₁.nat _ (by decide))
  have hdeg : ∀ x ∈ V(H),
      s₂.realArray "deg" x = capacity (s.realArray "w") (H.edgeCut {x}) := fun x hx => by
    rw [h₂ x hx, c₁.endSum_eq hG, hw₁, capacity]
  have hk' : s₂.real "k" = s.real "k" := (f₂.real _ (by decide)).trans (f₁.real _ (by decide))
  have hh' : s₂.nat "has" = s.nat "has" := (f₂.nat _ (by decide)).trans (f₁.nat _ (by decide))
  rw [wp_seq, wp_setNat]
  refine ⟨by omega, ?_⟩
  rw [wp_seq]
  simp only [NatExpr.eval]
  have c₃ : Current (s₂.setNat "wmin" (s₂.natArray "node" 0)) H :=
    c₂.congr (by simp) (by simp) rfl rfl rfl rfl
  refine (minDegReal_spec c₃ (by simpa using c₂.node_mem (hN₂ ▸ hN))).wp (by simp; omega)
    fun s₄ k₄ h₄ f₄ hk₄ => ?_
  simp only [Memory.nat_setNat, Memory.realArray_setNat,
    ite_eq_right (by decide : ¬ "N" = "wmin")] at h₄ hk₄
  obtain ⟨hw, hmin⟩ := h₄
  have hdeg₄ : s₄.realArray "deg" = s₂.realArray "deg" := f₄.realArray _ (by decide)
  have hk₅ : s₄.real "k" = s.real "k" := (f₄.real _ (by decide)).trans (by simpa using hk')
  have hh₅ : s₄.nat "has" = s.nat "has" := (f₄.nat _ (by decide)).trans (by simpa using hh')
  have hleast := isLeast_minCapacityDegree hG (s.realArray "w")
  have hδ : s₂.realArray "deg" (s₄.nat "wmin") = minCapacityDegree H (s.realArray "w") := by
    obtain ⟨x, hx, hδ⟩ := hleast.1
    refine le_antisymm ((hmin x hx).trans_eq ((hdeg x hx).trans hδ)) ?_
    rw [hdeg _ hw]
    exact hleast.2 ⟨_, hw, rfl⟩
  have hδ' := hδ
  rw [hdeg _ hw] at hδ'
  obtain ⟨k, rfl⟩ : ∃ k, k₄ = k + 12 := ⟨k₄ - 12, by omega⟩
  by_cases hh : s.nat "has" = 0 <;>
    by_cases hlt : minCapacityDegree H (s.realArray "w") < s.real "k" <;>
    by_cases hpos : 0 < minCapacityDegree H (s.realArray "w") <;>
      simp [wp_cond, hdeg₄, hδ, hδ', hw, hk₅, hh₅, hh, hlt, hpos]

end Nagamochi1992.Programs
