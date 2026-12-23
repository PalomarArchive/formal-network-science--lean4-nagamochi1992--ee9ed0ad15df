module

public import Nagamochi1992.Section5.Mincut
public import Nagamochi1992.Programs.Capforest
public import Nagamochi1992.Programs.Forest
public import Nagamochi1992.Programs.Measure
public import Nagamochi1992.Programs.ContractionLoop

/-! # TESTEC and MINCUT -/

@[expose] public section

namespace Nagamochi1992.Programs

open Graph

variable {s : Memory} {H : Graph ℕ ℕ}

/-! ### The choice of the edge -/

/-- `chooseNat` finds an edge of the set `E_{δ(G')}`, if there is one. -/
private theorem chooseNat_spec (h : Current s H) (hex : ∃ e ∈ E(H), s.natArray "q" e = s.nat "d") :
    Within chooseNat s (6 * s.nat "M" + 2) fun s' => ∃ e ∈ E(H), s.natArray "q" e = s.nat "d" ∧
      s'.nat "x" = s.natArray "a" e ∧ s'.nat "y" = s.natArray "b" e := by
  refine (Within.forLt (c := 4) (fun j s' => s'.natArray = s.natArray ∧
    s'.nat "d" = s.nat "d" ∧ ((∃ i < j, s.natArray "q" (s.natArray "eid" i) = s.nat "d") →
      ∃ e ∈ E(H), s.natArray "q" e = s.nat "d" ∧
        s'.nat "x" = s.natArray "a" e ∧ s'.nat "y" = s.natArray "b" e))
    (by decide) rfl (by simp) ?_).mono le_rfl ?_
  · rintro j s₁ hj hi hn ⟨harr, hd, hxy⟩
    refine Within.of_wp ?_
    by_cases hq : s.natArray "q" (s.natArray "eid" j) = s.nat "d"
    · simp only [wp_seq, wp_cond, wp_setNat, NatExpr.eval, Test.Holds, hi, harr]
      simp only [Memory.nat_setNat, Memory.natArray_setNat, String.reduceEq, ite_true, ite_false,
        harr, hd, hq]
      refine ⟨by omega, by omega, fun _ => ⟨by omega, by omega, hi, hn, trivial, trivial,
        fun _ => ⟨_, h.bijOn_eid.mapsTo hj, hq, rfl, rfl⟩⟩, fun h => absurd trivial h⟩
    · simp only [wp_seq, wp_cond, wp_setNat, wp_skip, NatExpr.eval, Test.Holds, hi, harr]
      simp only [Memory.nat_setNat, Memory.natArray_setNat, String.reduceEq, ite_true, ite_false,
        harr, hd, hq]
      refine ⟨by omega, by omega, fun h => h.elim, fun _ => ⟨by omega, hi, hn, trivial, trivial,
        fun ⟨i, hij, hqi⟩ => hxy ⟨i, ?_, hqi⟩⟩⟩
      refine (Nat.lt_succ_iff_lt_or_eq.1 hij).resolve_right ?_
      rintro rfl
      exact hq hqi
  · rintro s' ⟨⟨-, -, h'⟩, -, -⟩
    obtain ⟨e, he, hq⟩ := hex
    obtain ⟨i, hi, rfl⟩ := h.bijOn_eid.surjOn he
    exact h' ⟨i, hi, hq⟩

/-- `chooseReal` finds an edge with `q(e) ≥ δ(N')`, if there is one. -/
private theorem chooseReal_spec (h : Current s H)
    (hex : ∃ e ∈ E(H), s.real "d" ≤ s.realArray "q" e) :
    Within chooseReal s (6 * s.nat "M" + 2) fun s' => ∃ e ∈ E(H), s.real "d" ≤ s.realArray "q" e ∧
      s'.nat "x" = s.natArray "a" e ∧ s'.nat "y" = s.natArray "b" e := by
  refine (Within.forLt (c := 4) (fun j s' => s'.natArray = s.natArray ∧
    s'.realArray = s.realArray ∧ s'.real "d" = s.real "d" ∧
    ((∃ i < j, s.real "d" ≤ s.realArray "q" (s.natArray "eid" i)) →
      ∃ e ∈ E(H), s.real "d" ≤ s.realArray "q" e ∧
        s'.nat "x" = s.natArray "a" e ∧ s'.nat "y" = s.natArray "b" e))
    (by decide) rfl (by simp) ?_).mono le_rfl ?_
  · rintro j s₁ hj hi hn ⟨harr, harr', hd, hxy⟩
    refine Within.of_wp ?_
    by_cases hq : s.realArray "q" (s.natArray "eid" j) < s.real "d"
    · simp only [wp_seq, wp_cond, wp_setNat, wp_skip, NatExpr.eval, RealExpr.eval, Test.Holds, hi,
        harr]
      simp only [Memory.nat_setNat, Memory.natArray_setNat, Memory.realArray_setNat,
        Memory.real_setNat, String.reduceEq, ite_true, ite_false, harr, harr', hd, hq]
      refine ⟨by omega, by omega, fun _ => ⟨by omega, hi, hn, trivial, trivial, trivial,
        fun ⟨i, hij, hqi⟩ => hxy ⟨i, ?_, hqi⟩⟩, fun h => absurd trivial h⟩
      refine (Nat.lt_succ_iff_lt_or_eq.1 hij).resolve_right ?_
      rintro rfl
      exact absurd hqi (not_le.2 hq)
    · simp only [wp_seq, wp_cond, wp_setNat, NatExpr.eval, RealExpr.eval, Test.Holds, hi, harr]
      simp only [Memory.nat_setNat, Memory.natArray_setNat, Memory.realArray_setNat,
        Memory.real_setNat, String.reduceEq, ite_true, ite_false, harr, harr', hd, hq]
      refine ⟨by omega, by omega, fun h => h.elim, fun _ => ⟨by omega, by omega, hi, hn, trivial,
        trivial, trivial, fun _ => ⟨_, h.bijOn_eid.mapsTo hj, not_lt.1 hq, rfl, rfl⟩⟩⟩
  · rintro s' ⟨⟨-, -, -, h'⟩, -, -⟩
    obtain ⟨e, he, hq⟩ := hex
    obtain ⟨i, hi, rfl⟩ := h.bijOn_eid.surjOn he
    exact h' ⟨i, hi, hq⟩

/-! ### TESTEC -/

/-- An edge of the set `E_{δ(G')}` that FOREST returns. -/
def TestecChoice (H : Graph ℕ ℕ) (e : ℕ) : Prop :=
  ∃ l E, Forest H l E ∧ e ∈ E (minDegree H)

/-- One iteration of TESTEC chooses an edge of `E_{δ(G')}`, which exists for `δ(G') > 0` by
Lemma 3.3 (2). -/
theorem testecChoose_spec {C : ℕ} (hC : ∀ (s : Memory) (H : Graph ℕ ℕ), IsMultigraph H →
    Current s H → Within forest s (C * (V(H).ncard + E(H).ncard)) fun s' =>
      (∃ l, IsScan H (fun _ => 1) l (s'.natArray "q")) ∧ (s'.nat "comps" ≤ 1 ↔ Connected H))
    (hG : IsMultigraph H) (h : Current s H) (hδ : 0 < minDegree H) (hd : s.nat "d" = minDegree H) :
    Within (forest ;; chooseNat) s ((C + 7) * (V(H).ncard + E(H).ncard)) fun s' =>
      ∃ e, H.IsLink e (s'.nat "x") (s'.nat "y") ∧ TestecChoice H e := by
  have h2 := hG.two_le_ncard
  have hM := h.ncard_edgeSet
  have hmul : (C + 7) * (V(H).ncard + E(H).ncard) =
      C * (V(H).ncard + E(H).ncard) + 7 * (V(H).ncard + E(H).ncard) := by ring
  refine Within.of_wp ?_
  rw [wp_seq]
  refine (hC s H hG h).wp (by omega) fun s₁ k₁ h₁ f₁ hk₁ => ?_
  obtain ⟨⟨l, hl⟩, -⟩ := h₁
  have c₁ : Current s₁ H := h.frame f₁ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have hd₁ : s₁.nat "d" = minDegree H := (f₁.nat _ (by decide)).trans hd
  have hM₁ : s₁.nat "M" = s.nat "M" := f₁.nat _ (by decide)
  have hF : Forest H l fun i => {e ∈ E(H) | s₁.natArray "q" e = i} :=
    (forest_iff_isScan hG _ _).2 ⟨_, hl, fun _ => rfl⟩
  obtain ⟨e, he, hq⟩ := lemma3_3_2 hG hF hδ
  refine (chooseNat_spec c₁ ⟨e, he, by rw [hd₁, hq]⟩).wp (by omega) fun s₂ k₂ h₂ _ _ => ?_
  obtain ⟨e, he, hq, hx, hy⟩ := h₂
  exact ⟨e, by rw [hx, hy]; exact c₁.isLink e he, l, _, hF, he, by rw [hq, hd₁]⟩

/-- TESTEC, as a procedure for the loop of `contractions`. -/
noncomputable def testecProcedure {C : ℕ} (hC : ∀ (s : Memory) (H : Graph ℕ ℕ), IsMultigraph H →
    Current s H → Within forest s (C * (V(H).ncard + E(H).ncard)) fun s' =>
      (∃ l, IsScan H (fun _ => 1) l (s'.natArray "q")) ∧ (s'.nat "comps" ≤ 1 ↔ Connected H))
    (H : Graph ℕ ℕ) (w : ℕ → ℝ) : Procedure ℕ∞ measureNat (forest ;; chooseNat) H w
      ((C + 22) * (V(H).ncard + E(H).ncard)) where
  Good := IsMultigraph
  read n _ := n
  degree H' := minDegree H'
  size F := F.ncard
  Loop := TestecLoop
  Choice := TestecChoice
  isMultigraph h := h
  good_contract h h3 he :=
    isMultigraph_contract_of_three_le h h3 he.left_mem he.right_mem (h.ne_of_isLink he)
  degree_lt_top _ := ENat.natCast_lt_top _
  iteration := by
    rintro i H' k k₁ F F' F₁ e x y v - h3 ⟨l, E, hF, he⟩ hxy hv hdeg hlt hge hrun
    refine .iteration h3 hF hv (by exact_mod_cast hdeg) hxy he ?_
    convert hrun using 1
    split_ifs with h
    · exact (hlt h).symm
    · exact (hge h).symm
  conclusion := by
    intro H' k F F' v hG two hv hlt hge
    have hF : F' = if (minDegree H' : ℕ∞) < k then E(H') else F := by
      split_ifs with h
      · obtain ⟨x, y, hxy, hV⟩ := Set.ncard_eq_two.1 two
        rw [hlt h]
        rw [hV] at hv
        rcases hv with rfl | rfl
        · exact edgeCut_eq_edgeSet_of_two_nodes hG hV
        · exact edgeCut_eq_edgeSet_of_two_nodes hG (hV.trans (Set.pair_comm x v))
      · exact hge h
    rw [hF]
    exact .conclusion two
  measure_kept f := by
    refine ⟨?_, f.nat _ (by decide), f.natArray _ (by decide)⟩
    constructor <;> first | exact f.nat _ (by decide) | exact f.natArray _ (by decide) |
      exact f.realArray _ (by decide)
  choose_kept f := by
    refine ⟨⟨?_, f.nat _ (by decide), f.natArray _ (by decide)⟩, f.nat _ (by decide),
      f.real _ (by decide)⟩
    constructor <;> first | exact f.nat _ (by decide) | exact f.natArray _ (by decide) |
      exact f.realArray _ (by decide)
  measure_spec := by
    intro s H' hG h _ hV hE
    have h2 := hG.two_le_ncard
    have hN := h.ncard_vertexSet
    have hM := h.ncard_edgeSet
    refine (measureNat_spec hG h).mono ?_ fun s' h' => ?_
    · calc 12 * (s.nat "N" + s.nat "M") + 20 ≤ 22 * (V(H).ncard + E(H).ncard) := by omega
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    · simpa using h'
  choose_spec := by
    intro s H' hG h _ hV hE hδ hd
    refine (testecChoose_spec hC hG h (by exact_mod_cast hδ) (by exact_mod_cast hd)).mono ?_
      fun _ h => h
    exact Nat.mul_le_mul (by omega) (by omega)

/-! ### MINCUT -/

private theorem le_mul_log {n : ℕ} (hn : 2 ≤ n) : n ≤ n * Nat.log 2 n :=
  Nat.le_mul_of_pos_right n (Nat.log_pos (by omega) hn)

/-- An edge with `q(e) ≥ δ(N')`, for the labels that CAPFOREST returns. -/
def MincutChoice (w : ℕ → ℝ) (H : Graph ℕ ℕ) (e : ℕ) : Prop :=
  ∃ l q, Capforest H w l q ∧ minCapacityDegree H w ≤ q e

/-- One iteration of MINCUT chooses an edge with `q(e) ≥ δ(N')`, which exists for `δ(N') > 0` by
Lemma 5.1 (1). -/
theorem mincutChoose_spec {C : ℕ} (hC : ∀ (s : Memory) (H : Graph ℕ ℕ),
    IsNetwork H (s.realArray "w") → Current s H →
      Within capforest s (C * (E(H).ncard + V(H).ncard * Nat.log 2 V(H).ncard)) fun s' =>
        ∃ l, IsScan H (s.realArray "w") l (s'.realArray "q"))
    (hN : IsNetwork H (s.realArray "w")) (h : Current s H)
    (hδ : 0 < minCapacityDegree H (s.realArray "w"))
    (hd : s.real "d" = minCapacityDegree H (s.realArray "w")) :
    Within (capforest ;; chooseReal) s
      ((C + 7) * (E(H).ncard + V(H).ncard * Nat.log 2 V(H).ncard)) fun s' =>
        ∃ e, H.IsLink e (s'.nat "x") (s'.nat "y") ∧ MincutChoice (s.realArray "w") H e := by
  classical
  have hG := hN.toIsMultigraph
  have h2 := hG.two_le_ncard
  have hM := h.ncard_edgeSet
  have hlog := le_mul_log h2
  have hmul : (C + 7) * (E(H).ncard + V(H).ncard * Nat.log 2 V(H).ncard) =
      C * (E(H).ncard + V(H).ncard * Nat.log 2 V(H).ncard) +
        7 * (E(H).ncard + V(H).ncard * Nat.log 2 V(H).ncard) := by ring
  have hE : E(H).Nonempty := by
    obtain ⟨v, hv, hcap⟩ := (isLeast_minCapacityDegree hG (s.realArray "w")).1
    by_contra hE
    have hcut : H.edgeCut {v} = ∅ := Set.eq_empty_of_subset_empty
      (edgeCut_subset_edgeSet.trans_eq (Set.not_nonempty_iff_eq_empty.1 hE))
    rw [← hcap] at hδ
    simp [hcut, capacity] at hδ
  refine Within.of_wp ?_
  rw [wp_seq]
  refine (hC s H hN h).wp (by omega) fun s₁ k₁ h₁ f₁ hk₁ => ?_
  obtain ⟨l, hl⟩ := h₁
  have c₁ : Current s₁ H := h.frame f₁ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have hd₁ : s₁.real "d" = minCapacityDegree H (s.realArray "w") :=
    (f₁.real _ (by decide)).trans hd
  have hM₁ : s₁.nat "M" = s.nat "M" := f₁.nat _ (by decide)
  have hF : Capforest H (s.realArray "w") l
      fun e => if e ∈ E(H) then s₁.realArray "q" e else 0 :=
    (capforest_iff_isScan hG _ _ _).2 ⟨hl.congr (fun _ _ => rfl) fun e he => (ite_eq_left he).symm,
      fun e he => ite_eq_right he⟩
  obtain ⟨e, he, hq⟩ := lemma5_1_1 hN hE hF
  rw [ite_eq_left he] at hq
  refine (chooseReal_spec c₁ ⟨e, he, by rwa [hd₁]⟩).wp (by omega) fun s₂ k₂ h₂ _ _ => ?_
  obtain ⟨e, he, hq, hx, hy⟩ := h₂
  exact ⟨e, by rw [hx, hy]; exact c₁.isLink e he, l, _, hF, by rwa [ite_eq_left he, ← hd₁]⟩

/-- MINCUT, as a procedure for the loop of `contractions`. -/
noncomputable def mincutProcedure {C : ℕ} (hC : ∀ (s : Memory) (H : Graph ℕ ℕ),
    IsNetwork H (s.realArray "w") → Current s H →
      Within capforest s (C * (E(H).ncard + V(H).ncard * Nat.log 2 V(H).ncard)) fun s' =>
        ∃ l, IsScan H (s.realArray "w") l (s'.realArray "q"))
    (H : Graph ℕ ℕ) (w : ℕ → ℝ) : Procedure EReal measureReal (capforest ;; chooseReal) H w
      ((C + 22) * (E(H).ncard + V(H).ncard * Nat.log 2 V(H).ncard)) where
  Good H' := IsNetwork H' w
  read _ r := r
  degree H' := minCapacityDegree H' w
  size F := capacity w F
  Loop := MincutLoop w
  Choice := MincutChoice w
  isMultigraph h := h.toIsMultigraph
  good_contract h h3 he :=
    isNetwork_contract h h3 he.left_mem he.right_mem (h.ne_of_isLink he)
  degree_lt_top _ := EReal.coe_lt_top _
  iteration := by
    rintro i H' k k₁ F F' F₁ e x y v - h3 ⟨l, q, hF, he⟩ hxy hv hdeg hlt hge hrun
    refine .iteration h3 hF hv (by exact_mod_cast hdeg) hxy he ?_
    convert hrun using 1
    split_ifs with h
    · exact (hlt h).symm
    · exact (hge h).symm
  conclusion := by
    intro H' k F F' v hN two hv hlt hge
    have hF : F' = if (minCapacityDegree H' w : EReal) < k then E(H') else F := by
      split_ifs with h
      · obtain ⟨x, y, hxy, hV⟩ := Set.ncard_eq_two.1 two
        rw [hlt h]
        rw [hV] at hv
        rcases hv with rfl | rfl
        · exact edgeCut_eq_edgeSet_of_two_nodes hN.toIsMultigraph hV
        · exact edgeCut_eq_edgeSet_of_two_nodes hN.toIsMultigraph
            (hV.trans (Set.pair_comm x v))
      · exact hge h
    rw [hF]
    exact .conclusion two
  measure_kept f := by
    refine ⟨?_, f.nat _ (by decide), f.natArray _ (by decide)⟩
    constructor <;> first | exact f.nat _ (by decide) | exact f.natArray _ (by decide) |
      exact f.realArray _ (by decide)
  choose_kept f := by
    refine ⟨⟨?_, f.nat _ (by decide), f.natArray _ (by decide)⟩, f.nat _ (by decide),
      f.real _ (by decide)⟩
    constructor <;> first | exact f.nat _ (by decide) | exact f.natArray _ (by decide) |
      exact f.realArray _ (by decide)
  measure_spec := by
    rintro s H' hN h rfl hV hE
    have h2 := hN.two_le_ncard
    have hN' := h.ncard_vertexSet
    have hM := h.ncard_edgeSet
    have hlog := le_mul_log (h2.trans hV)
    refine (measureReal_spec hN.toIsMultigraph h).mono ?_ fun s' h' => ?_
    · calc 12 * (s.nat "N" + s.nat "M") + 20
          ≤ 22 * (E(H).ncard + V(H).ncard * Nat.log 2 V(H).ncard) := by omega
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    · simpa using h'
  choose_spec := by
    rintro s H' hN h rfl hV hE hδ hd
    refine (mincutChoose_spec hC hN h (by exact_mod_cast hδ) (by exact_mod_cast hd)).mono ?_
      fun _ h => h
    exact Nat.mul_le_mul (by omega)
      (Nat.add_le_add hE (Nat.mul_le_mul hV (Nat.log_mono_right hV)))

/-! ### The specifications -/

/-- **Theorem 4.1** (`thm:4.1`), for the current graph. `testec` computes the edge-connectivity `k`
and a minimum cut of the current graph `H`, whose nodes are those of the input, in time
`O(|V|(|V| + |E|))`. The minimum cut is formed by the edges between the nodes marked by `side` and
the others. If `H` is connected, this is a conclusion of TESTEC. -/
theorem testec_spec : ∃ C : ℕ, ∀ (s : Memory) (H : Graph ℕ ℕ), IsMultigraph H → Current s H →
    V(H) = {x | x < s.nat "n"} →
      Within testec s (C * (V(H).ncard * (V(H).ncard + E(H).ncard))) fun s' =>
        s'.nat "k" = edgeConnectivity H ∧ SideIsBinary s' ∧ (markedSide s').Nonempty ∧
          markedSide s' ≠ V(H) ∧ IsMinimumCut H (H.edgeCut (markedSide s')) ∧
            (Connected H → ∃ i, Testec H i (s'.nat "k") (H.edgeCut (markedSide s'))) := by
  obtain ⟨C, hC⟩ := forest_spec
  refine ⟨80 * (C + 22), fun s H hG hc hV => ?_⟩
  refine ((testecProcedure hC H (s.realArray "w")).contractions_spec hG hc rfl hV
    (Nat.le_mul_of_pos_left _ (by omega))).mono (le_of_eq (by ring)) ?_
  rintro s' ⟨⟨hbin, hne, hnV, hsize⟩, hsub, hrun⟩
  have hcard : (H.edgeCut (markedSide s')).ncard = s'.nat "k" :=
    ENat.natCast_inj.1 hsize
  rcases hrun with h0 | ⟨i, hrun⟩
  · have hk : s'.nat "k" = 0 := by
      have : ((s'.nat "k" : ℕ) : ℕ∞) ≤ 0 := h0
      simpa using this
    have hcut := isCut_edgeCut_of_ne hsub hne hnV
    have hle := edgeConnectivity_le_ncard hG hcut
    refine ⟨by omega, hbin, hne, hnV, (isMinimumCut_iff hG hcut).2 (by omega), fun hc => ?_⟩
    have hempty : H.edgeCut (markedSide s') = ∅ :=
      (Set.ncard_eq_zero (hG.finite_edgeCut _)).1 (by omega)
    rw [hempty] at hcut
    exact absurd hc (by simpa using hcut.2)
  · obtain ⟨hk, hmin⟩ := Testec.correct hG hrun
    exact ⟨ENat.natCast_inj.1 hk, hbin, hne, hnV, hmin, fun _ => ⟨i, hrun⟩⟩

/-- **Theorem 5.1** (`thm:5.1`), for the current network, without the merging of the parallel edges.
`mincut` computes the value `k` of a minimum cut and a minimum cut of the current network `(H, w)`,
in time `O(|V|(|E| + |V| log |V|))`, as `testec` does for a multigraph. -/
theorem mincut_spec : ∃ C : ℕ, ∀ (s : Memory) (H : Graph ℕ ℕ), IsNetwork H (s.realArray "w") →
    Current s H → V(H) = {x | x < s.nat "n"} →
      Within mincut s (C * (V(H).ncard * (E(H).ncard + V(H).ncard * Nat.log 2 V(H).ncard)))
        fun s' => s'.real "k" = minCut H (s.realArray "w") ∧ SideIsBinary s' ∧
          (markedSide s').Nonempty ∧ markedSide s' ≠ V(H) ∧
            IsMinimumCapacityCut H (s.realArray "w") (H.edgeCut (markedSide s')) ∧
              (Connected H → ∃ i,
                Mincut H (s.realArray "w") i (s'.real "k") (H.edgeCut (markedSide s'))) := by
  obtain ⟨C, hC⟩ := capforest_spec
  refine ⟨80 * (C + 22), fun s H hN hc hV => ?_⟩
  have hG := hN.toIsMultigraph
  have hlog := le_mul_log hG.two_le_ncard
  refine ((mincutProcedure hC H (s.realArray "w")).contractions_spec hN hc rfl hV
    (le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega)))).mono (le_of_eq (by ring)) ?_
  rintro s' ⟨⟨hbin, hne, hnV, hsize⟩, hsub, hrun⟩
  have hcard : capacity (s.realArray "w") (H.edgeCut (markedSide s')) = s'.real "k" :=
    EReal.coe_eq_coe_iff.1 hsize
  rcases hrun with h0 | ⟨i, hrun⟩
  · have hk : s'.real "k" ≤ 0 := by
      have : ((s'.real "k" : ℝ) : EReal) ≤ 0 := h0
      exact_mod_cast this
    have hcut := isCut_edgeCut_of_ne hsub hne hnV
    have hmin0 : 0 ≤ minCut H (s.realArray "w") := by
      obtain ⟨X, -, -, -, hX⟩ := exists_capacity_edgeCut_eq_minCut hN
      exact hX ▸ hN.capacity_nonneg edgeCut_subset_edgeSet
    have hle := minCut_le_capacity_edgeCut hN hsub hne hnV
    refine ⟨by linarith, hbin, hne, hnV, (isMinimumCapacityCut_iff hN).2 ⟨hcut, by linarith⟩,
      fun hc => ?_⟩
    have hempty : H.edgeCut (markedSide s') = ∅ := by
      by_contra hne
      obtain ⟨e, he⟩ := Set.ne_empty_iff_nonempty.1 hne
      have h1 := hN.capacity_mono (Set.singleton_subset_iff.2 he) edgeCut_subset_edgeSet
      have h2 := hN.capacity_pos e (edgeCut_subset_edgeSet he)
      rw [capacity, finsum_mem_singleton] at h1
      linarith
    rw [hempty] at hcut
    exact absurd hc (by simpa using hcut.2)
  · obtain ⟨hk, hmin⟩ := Mincut.correct hN hrun
    exact ⟨EReal.coe_eq_coe_iff.1 hk, hbin, hne, hnV, hmin, fun _ => ⟨i, hrun⟩⟩

end Nagamochi1992.Programs
