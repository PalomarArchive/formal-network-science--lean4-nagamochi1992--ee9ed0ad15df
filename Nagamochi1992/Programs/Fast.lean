module

public import Nagamochi1992.Programs.Threshold

/-! # The computation of Corollary 5.1

The program applies TESTEC to the graphs `G_K` for `K = 2, 4, 8, …`, as that of Corollary 4.1 (2),
but it goes on only while `K ≤ T`. If `λ(G)` is not found by then, it applies MINCUT. -/

@[expose] public section

namespace Nagamochi1992.Programs

open Graph Program

/-- `setGoOn` says whether the doubling goes on. -/
theorem setGoOn_spec (s : Memory) : Within setGoOn s 4 fun s' =>
    (0 < s'.nat "go" ↔ s.nat "K" ≤ s.nat "k" ∧ s.nat "K" ≤ s.nat "T") := by
  refine Within.of_wp ?_
  simp only [setGoOn, wp_seq, wp_setNat, wp_cond, wp_skip, Test.Holds, NatExpr.eval,
    Memory.nat_setNat, Nat.lt_succ_iff]
  refine ⟨by omega, by omega, fun h => ⟨by omega, fun h' => ?_, fun h' => ?_⟩, fun h => ?_⟩ <;>
    simp_all

/-- The state of the loop of `computeConnectivityFast`: `K ≤ 2 min {λ(G), T}`, `k` is `λ(G_K)`, and
`go` says whether `K ≤ λ(G_K)` and `K ≤ T`. -/
structure DoublingState (s : Memory) (G : Graph ℕ ℕ) (l : List ℕ) (q : ℕ → ℕ) (T : ℕ) :
    Prop where
  hasForests : HasForests s G l q
  holdsNetwork : s.HoldsNetwork G fun _ => 1
  T_eq : s.nat "T" = T
  one_le : 1 ≤ s.nat "K"
  le : s.nat "K" ≤ 2 * min (edgeConnectivity G) T
  hasCut : HasCut s (prefixGraph G (fun i => {e ∈ E(G) | q e = i}) (s.nat "K"))
  go_iff : 0 < s.nat "go" ↔ s.nat "K" ≤ s.nat "k" ∧ s.nat "K" ≤ T

/-- One round of the doubling: TESTEC on `G_K`, and the decision whether to go on, in time
`O(K|V|²)`. -/
theorem doublingRound_spec : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ) (l : List ℕ) (q : ℕ → ℕ)
    (T : ℕ), IsMultigraph G → HasForests s G l q → s.HoldsNetwork G (fun _ => 1) →
      s.nat "T" = T → 1 ≤ s.nat "K" → s.nat "K" ≤ 2 * min (edgeConnectivity G) T →
        Within (loadPrefix ;; testec ;; setGoOn) s (C * (s.nat "K" * V(G).ncard ^ 2)) fun s' =>
          DoublingState s' G l q T ∧ s'.nat "K" = s.nat "K" := by
  obtain ⟨C, h⟩ := loadPrefix_testec_spec
  refine ⟨C + 4, fun s G l q T hG hs hN hT hK hK' => Within.seq_assoc (((h s G l q hG hs hK).seq
    fun s₁ ⟨hs₁, hK₁, hc₁⟩ hf₁ => (setGoOn_spec s₁).frame.mono le_rfl ?_).mono ?_ fun _ h => h)⟩
  · rintro s₂ ⟨hgo, hf₂⟩
    have hK₂ : s₂.nat "K" = s.nat "K" := (hf₂.nat _ (by decide)).trans hK₁
    have hT₁ : s₁.nat "T" = T := (hf₁.nat _ (by decide)).trans hT
    refine ⟨⟨?_, ?_, (hf₂.nat _ (by decide)).trans hT₁, hK₂ ▸ hK, hK₂ ▸ hK', ?_, ?_⟩, hK₂⟩
    · refine hs₁.frame hf₂ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
    · refine holdsNetwork_frame (holdsNetwork_frame hN hf₁ ?_ ?_ ?_ ?_ ?_) hf₂ ?_ ?_ ?_ ?_ ?_ <;>
        decide
    · rw [hK₂]
      refine hc₁.frame hf₂ ?_ ?_ ?_ <;> decide
    · rw [hgo, hf₂.nat "K" (by decide), hf₂.nat "k" (by decide), hT₁]
  · have h1 : 1 ≤ s.nat "K" * V(G).ncard ^ 2 :=
      Nat.mul_pos hK (Nat.pow_pos (by have := hG.two_le_ncard; omega))
    rw [add_mul]
    omega

/-- The doubling, with what comes before and after it, applied to the result of FOREST on a
connected graph. With `B = p|V| + |V|² log |V|`, of the same order as `T|V|²`, the applications of
TESTEC take the time `O(min {λ(G), T}|V|²)`. If `K ≤ T` and `λ(G_K) < K` for some `K` of the
sequence, then `λ(G)` is found. Otherwise `T < λ(G)`, and MINCUT takes the time `O(|E| + B)`, which
is `O(|E| + min {λ(G), T}|V|²)`. -/
theorem doublingFast_spec : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ) (l : List ℕ) (q : ℕ → ℕ)
    (T : ℕ), IsMultigraph G → Connected G → HasForests s G l q → s.HoldsNetwork G (fun _ => 1) →
      s.nat "T" = T → 1 ≤ T →
        adjacentPairs G * V(G).ncard + V(G).ncard ^ 2 * Nat.log 2 V(G).ncard ≤ T * V(G).ncard ^ 2 →
          Within ("K" ≔ .succ 𝟏 ;; loadPrefix ;; testec ;; setGoOn ;;
            .loop (𝟎 <ₙ "go") (doubleBound ;; loadPrefix ;; testec ;; setGoOn) ;;
            .cond ("k" <ₙ "K") markCut (computeMinCut ;; countCut)) s
              (C * (E(G).ncard + min (edgeConnectivity G) T * V(G).ncard ^ 2)) fun s' =>
                s'.nat "k" = edgeConnectivity G ∧ IsMinimumCut G (s'.markedEdges G) := by
  obtain ⟨C₁, h₁⟩ := doublingRound_spec
  obtain ⟨C₂, h₂⟩ := markCut_hasCut
  obtain ⟨C₃, h₃⟩ := computeMinCut_countCut_spec
  refine ⟨6 * C₁ + C₂ + C₃ + 15, fun s G l q T hG hc hs hN hT hT1 hB => ?_⟩
  have hlam := one_le_edgeConnectivity hG hc
  have hV := hG.two_le_ncard
  have h1 : 1 ≤ V(G).ncard ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hμ : 1 ≤ min (edgeConnectivity G) T := le_min hlam hT1
  refine ((Within.setNat (R := fun s' => s'.nat "K" = 2) (by simp)).seq
    (T' := C₁ * (2 * V(G).ncard ^ 2) + (((2 * C₁ + 5) * V(G).ncard ^ 2 + 1) *
      (2 * min (edgeConnectivity G) T) + 1 + ((C₂ + C₃) *
        (E(G).ncard + min (edgeConnectivity G) T * V(G).ncard ^ 2) + 1))) fun s₁ hK hf₁ => ?_).mono
          ?_ fun _ h => h
  · have hs₁ : HasForests s₁ G l q := by refine hs.frame hf₁ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
    have hN₁ : s₁.HoldsNetwork G fun _ => 1 := by
      refine holdsNetwork_frame hN hf₁ ?_ ?_ ?_ ?_ ?_ <;> decide
    have h := h₁ s₁ G l q T hG hs₁ hN₁ ((hf₁.nat _ (by decide)).trans hT) (by omega) (by omega)
    rw [hK] at h
    refine Within.seq_assoc₃ (h.seq fun s₂ ⟨hI, _⟩ _ => ?_)
    refine (Within.loop_doubling (I := fun s => DoublingState s G l q T)
      (K := fun s => s.nat "K") hI (fun s hI => ⟨hI.one_le, hI.le⟩) ?_).seq ?_
    · intro s hI hb
      have hgo := hI.go_iff.1 (by simpa using hb)
      rw [hI.hasCut.k_eq] at hgo
      have hle := hgo.1.trans (edgeConnectivity_prefixGraph_le hG _ _)
      refine ((doubleBound_spec s).seq (T' := C₁ * (2 * s.nat "K" * V(G).ncard ^ 2))
        fun s₁ hK₁ hf₁ => ?_).mono ?_ fun _ h => h
      · have h := h₁ s₁ G l q T hG
          (by refine hI.hasForests.frame hf₁ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide)
          (by refine holdsNetwork_frame hI.holdsNetwork hf₁ ?_ ?_ ?_ ?_ ?_ <;> decide)
          ((hf₁.nat _ (by decide)).trans hI.T_eq) (by have := hI.one_le; omega)
          (by have := le_min hle hgo.2; omega)
        rw [hK₁] at h
        exact h
      · have hK1 := hI.one_le
        generalize V(G).ncard ^ 2 = N at *
        generalize s.nat "K" = K at *
        have h2 : K ≤ N * K := Nat.le_mul_of_pos_left _ h1
        nlinarith
    · rintro s₃ ⟨hI₃, hb₃⟩ -
      set S := E(G).ncard + min (edgeConnectivity G) T * V(G).ncard ^ 2 with hS
      refine Within.cond (fun hb => ?_) fun hb => ?_
      · refine (h₂ s₃ G l q _ hG hI₃.hasForests hI₃.hasCut).mono ?_ fun s₄ h => h.2 (by
          simpa using hb)
        have h2 : 1 * 1 ≤ min (edgeConnectivity G) T * V(G).ncard ^ 2 := Nat.mul_le_mul hμ h1
        have h3 := Nat.mul_le_mul_left C₂ (show E(G).ncard + 1 ≤ S by omega)
        nlinarith
      · refine (h₃ s₃ G hG hI₃.holdsNetwork).mono ?_ fun _ h => h
        have hkK : s₃.nat "K" ≤ s₃.nat "k" := by simpa using hb
        have hTK : T < s₃.nat "K" := by
          by_contra hle
          exact hb₃ (by simpa using hI₃.go_iff.2 ⟨hkK, not_lt.1 hle⟩)
        rw [hI₃.hasCut.k_eq] at hkK
        have hle := hkK.trans (edgeConnectivity_prefixGraph_le hG _ _)
        have h3 := Nat.mul_le_mul_left C₃ (show E(G).ncard + (adjacentPairs G * V(G).ncard +
          V(G).ncard ^ 2 * Nat.log 2 V(G).ncard) ≤ S by
            rw [hS, min_eq_right (hTK.le.trans hle)]; omega)
        nlinarith
  · generalize min (edgeConnectivity G) T = L at *
    generalize V(G).ncard ^ 2 = N at *
    generalize E(G).ncard = m
    have h2 : 1 * N ≤ L * N := Nat.mul_le_mul_right _ hμ
    have h3 : L ≤ L * N := Nat.le_mul_of_pos_right _ h1
    have h4 := Nat.mul_le_mul_left C₁ (show 2 * N ≤ 2 * (m + L * N) by omega)
    have h5 := Nat.mul_le_mul_left C₁ (show L * N ≤ m + L * N by omega)
    nlinarith

/-- `computeConnectivityFast` computes `λ(G)` and a minimum cut in time
`O(|E| + min {λ(G)|V|², p|V| + |V|² log |V|})`. A disconnected graph is recognized before the
doubling, as in `computeConnectivityDoubling`. -/
theorem computeConnectivityFast_spec : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ),
    IsMultigraph G → s.HoldsGraph G → Within computeConnectivityFast s
      (C * (E(G).ncard + min (edgeConnectivity G * V(G).ncard ^ 2)
        (adjacentPairs G * V(G).ncard + V(G).ncard ^ 2 * Nat.log 2 V(G).ncard) + 1)) fun s' =>
          s'.nat "k" = edgeConnectivity G ∧ IsMinimumCut G (s'.markedEdges G) := by
  obtain ⟨C₀, h₀⟩ := disconnected_spec
  obtain ⟨C₁, h₁⟩ := thresholdPhase_spec
  obtain ⟨C₂, h₂⟩ := loadGraph_forest_spec
  obtain ⟨C₃, h₃⟩ := buildClasses_hasForests
  obtain ⟨C₄, h₄⟩ := doublingFast_spec
  refine ⟨C₀ + 2 * C₁ + 2 * C₂ + C₃ + 2 * C₄ + 1 + 1, fun s G hG hs => ?_⟩
  have hn := ncard_vertexSet_of_holds hs
  have hm := ncard_edgeSet_of_holds hs
  obtain ⟨hT₁, hT₂⟩ := threshold_bounds (p := adjacentPairs G) hG.two_le_ncard
  set B := adjacentPairs G * V(G).ncard + V(G).ncard ^ 2 * Nat.log 2 V(G).ncard with hB
  set T := adjacentPairs G / V(G).ncard + Nat.log 2 V(G).ncard + 1 with hT
  set S := E(G).ncard + min (edgeConnectivity G * V(G).ncard ^ 2) B + 1 with hS
  have hE : E(G).ncard + 1 ≤ S := by omega
  have hE₀ := Nat.mul_le_mul_left C₀ hE
  have hE₃ := Nat.mul_le_mul_left C₃ hE
  refine (Within.cond (T := (C₀ + 2 * C₁ + 2 * C₂ + C₃ + 2 * C₄ + 1) * S) (fun hb => ?_)
    fun hb => ?_).mono (by
      rw [add_mul (C₀ + 2 * C₁ + 2 * C₂ + C₃ + 2 * C₄ + 1) 1 S]; omega) fun _ h => h
  · have hc : ¬ Connected G := not_connected_of_card_lt hG (by simpa [hn, hm] using hb)
    exact (h₀ s G hG hs hc).mono (by nlinarith) fun _ h => h
  · have hVE := (card_bounds hG (by simpa [hn, hm] using hb)).2.1
    have hVE' : V(G).ncard + E(G).ncard ≤ 2 * S := by omega
    have hE₁ := Nat.mul_le_mul_left C₁ hVE'
    have hE₂ := Nat.mul_le_mul_left C₂ hVE'
    refine Within.seq_assoc (Within.seq_assoc (((h₁ s G hG hs).seq
      (T' := (C₀ + 2 * C₂ + C₃ + 2 * C₄ + 1) * S) fun s₁ ⟨hs₁, hTs⟩ hf₁ => ?_).mono (by nlinarith)
        fun _ h => h))
    refine Within.seq_assoc (((h₂ s₁ G hG hs₁.toHoldsGraph).seq
      fun s₂ ⟨hs₂, hl, hq, hcomps⟩ hf₂ => Within.cond (T := (C₀ + C₃ + 2 * C₄) * S)
        (fun hb₂ => ?_) fun hb₂ => ?_).mono (by nlinarith) fun _ h => h)
    · have hc : ¬ Connected G := by
        rw [← hcomps]
        simpa using hb₂
      exact (h₀ s₂ G hG hs₂ hc).mono (by nlinarith) fun _ h => h
    · have hc : Connected G := hcomps.1 (by simpa using hb₂)
      refine ((h₃ s₂ G hG hs₂ hl hq).seq fun s₃ ⟨l, q, hs₃⟩ hf₃ =>
        h₄ s₃ G l q T hG hc hs₃ ?_ ?_ (Nat.le_add_left _ _) hT₁).mono ?_ fun _ h => h
      · refine holdsNetwork_frame (holdsNetwork_frame hs₁ hf₂ ?_ ?_ ?_ ?_ ?_) hf₃ ?_ ?_ ?_ ?_ ?_ <;>
          decide
      · rw [hf₃.nat _ (by decide), hf₂.nat _ (by decide), hTs]
      · have hmin : min (edgeConnectivity G) T * V(G).ncard ^ 2 ≤
            2 * min (edgeConnectivity G * V(G).ncard ^ 2) B := by
          have h5 := Nat.mul_le_mul_right (V(G).ncard ^ 2) (min_le_left (edgeConnectivity G) T)
          have h6 := Nat.mul_le_mul_right (V(G).ncard ^ 2) (min_le_right (edgeConnectivity G) T)
          omega
        have h7 := Nat.mul_le_mul_left C₄ (show E(G).ncard + min (edgeConnectivity G) T *
          V(G).ncard ^ 2 ≤ 2 * S by omega)
        nlinarith

end Nagamochi1992.Programs
