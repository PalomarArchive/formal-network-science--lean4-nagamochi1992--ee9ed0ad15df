module

public import Nagamochi1992.Programs.Doubling

/-! # The computations of Corollary 5.1 and of Section 1

The number `T = ⌊p/|V|⌋ + ⌊log₂ |V|⌋ + 1` separates the values of `K` for which TESTEC on `G_K` is
faster from those for which MINCUT is: `T|V|²` is `p|V| + |V|² log |V|` up to a constant factor. It
plays the part of the power of two in (5.7). -/

@[expose] public section

namespace Nagamochi1992.Programs

open Graph Program

variable {s s' : Memory} {G : Graph ℕ ℕ} {l : List ℕ} {q : ℕ → ℕ}

/-! ### The threshold -/

/-- `T|V|²` lies between `p|V| + |V|² log |V|` and its double. -/
theorem threshold_bounds {n p : ℕ} (hn : 2 ≤ n) :
    p * n + n ^ 2 * Nat.log 2 n ≤ (p / n + Nat.log 2 n + 1) * n ^ 2 ∧
      (p / n + Nat.log 2 n + 1) * n ^ 2 ≤ 2 * (p * n + n ^ 2 * Nat.log 2 n) := by
  have hlog : 1 ≤ Nat.log 2 n := Nat.log_pos one_lt_two hn
  generalize Nat.log 2 n = L at *
  have h1 : p / n * n ≤ p := Nat.div_mul_le_self p n
  have h2 : p ≤ (p / n + 1) * n := (Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by omega)).le
  generalize p / n = d at *
  have h3 := Nat.mul_le_mul_right n h1
  have h4 := Nat.mul_le_mul_right n h2
  have h5 := Nat.mul_le_mul_left (n ^ 2) hlog
  constructor <;> nlinarith

/-- The input as a network is kept by a program that does not write it. -/
theorem holdsNetwork_frame {c : ℕ → ℝ} {P : Program} (h : s.HoldsNetwork G c) (hf : Frame P s s')
    (hn : "n" ∉ P.natWrites) (hm : "m" ∉ P.natWrites) (hu : "u" ∉ P.natArrayWrites)
    (hv : "v" ∉ P.natArrayWrites) (hc : "c" ∉ P.realArrayWrites) : s'.HoldsNetwork G c where
  toHoldsGraph := holdsGraph_frame h.toHoldsGraph hf hn hm hu hv
  capacity_eq := by rw [hf.realArray _ hc]; exact h.capacity_eq

/-- The first phase of the computations: the input gets unit capacities, its parallel edges are
merged, and `T` is computed, in time `O(|V| + |E|)`. -/
theorem thresholdPhase_spec : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ), IsMultigraph G →
    s.HoldsGraph G → Within ((unitCapacities ;; mergeEdges) ;; threshold) s
      (C * (V(G).ncard + E(G).ncard)) fun s' => s'.HoldsNetwork G (fun _ => 1) ∧
        s'.nat "T" = adjacentPairs G / V(G).ncard + Nat.log 2 V(G).ncard + 1 := by
  obtain ⟨C₁, h₁⟩ := unitCapacities_spec
  obtain ⟨C₂, h₂⟩ := mergeEdges_spec
  obtain ⟨C₃, h₃⟩ := threshold_spec
  refine ⟨C₁ + C₂ + C₃, fun s G hG hs => ?_⟩
  have hN := isNetwork_one hG
  have hV := hG.two_le_ncard
  refine (((h₁ s G hG hs).seq fun s₁ hs₁ _ => (h₂ s₁ G _ hN hs₁).frame.mono le_rfl
    fun s₂ h => And.intro (?_ : s₂.HoldsNetwork G fun _ => 1) h.1).seq
      (T' := C₃ * (V(G).ncard + E(G).ncard)) fun s₂ ⟨hs₂, R, hR, hcur⟩ _ => ?_).mono ?_
        fun _ h => h
  · refine holdsNetwork_frame hs₁ h.2 ?_ ?_ ?_ ?_ ?_ <;> decide
  · have hn := ncard_vertexSet_of_holds hs₂.toHoldsGraph
    have hM : s₂.nat "M" = adjacentPairs G := by
      rw [← hcur.ncard_edgeSet, (hR.spec hN).2.1]
    refine (h₃ s₂ (hn ▸ hV)).frame.mono ?_ fun s₃ ⟨hT, hf₃⟩ => ⟨?_, ?_⟩
    · rw [hM, ← hn, Nat.add_comm]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (adjacentPairs_le hG) _)
    · refine holdsNetwork_frame hs₂ hf₃ ?_ ?_ ?_ ?_ ?_ <;> decide
    · rw [hT, hM, hn]
  · rw [add_mul, add_mul]
    have := Nat.mul_le_mul_left C₁ (show E(G).ncard + 1 ≤ V(G).ncard + E(G).ncard by omega)
    omega

/-! ### MINCUT on a multigraph -/

/-- A minimum cut of the network of unit capacities is a minimum cut of the multigraph. -/
theorem isMinimumCapacityCut_one_iff {F : Set ℕ} :
    IsMinimumCapacityCut G (fun _ => 1) F ↔ IsMinimumCut G F := by
  simp only [IsMinimumCapacityCut, IsMinimumCut, capacity_one, Nat.cast_le]

/-- `computeMinCut` and `countCut` compute `λ(G)` and a minimum cut of the multigraph `G`, given
with unit capacities, in time `O(|E| + p|V| + |V|² log |V|)`. -/
theorem computeMinCut_countCut_spec : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ), IsMultigraph G →
    s.HoldsNetwork G (fun _ => 1) → Within (computeMinCut ;; countCut) s
      (C * (E(G).ncard + (adjacentPairs G * V(G).ncard + V(G).ncard ^ 2 * Nat.log 2 V(G).ncard)))
        fun s' => s'.nat "k" = edgeConnectivity G ∧ IsMinimumCut G (s'.markedEdges G) := by
  obtain ⟨C₁, h₁⟩ := computeMinCut_spec
  obtain ⟨C₂, h₂⟩ := countCut_spec
  refine ⟨C₁ + C₂, fun s G hG hs => ?_⟩
  refine ((h₁ s G _ (isNetwork_one hG) hs).seq fun s₁ ⟨_, hcut, hbin, _⟩ hf₁ =>
    (h₂ s₁ G hG ?_ hbin).frame.mono le_rfl ?_).mono ?_ fun _ h => h
  · refine holdsGraph_frame hs.toHoldsGraph hf₁ ?_ ?_ ?_ ?_ <;> decide
  · rintro s₂ ⟨hk, hf₂⟩
    rw [isMinimumCapacityCut_one_iff] at hcut
    rw [hk, markedEdges_frame hf₂ (by decide)]
    exact ⟨(isMinimumCut_iff hG hcut.1).1 hcut, hcut⟩
  · have h := Nat.mul_le_mul_left (V(G).ncard ^ 2) (one_le_log hG)
    have h' : 1 ≤ V(G).ncard ^ 2 := Nat.one_le_pow _ _ (by have := hG.two_le_ncard; omega)
    rw [add_mul, ← add_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

/-! ### Section 1: the test of `k`-edge-connectivity -/

/-- `testConnectivity` decides whether `λ(G) ≥ k` in time
`O(|E| + min {k|V|², p|V| + |V|² log |V|})`: for `k ≤ T` by TESTEC on `G_k`, and for `k > T` by
MINCUT. -/
theorem testConnectivity_spec : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ) (k : ℕ), IsMultigraph G →
    0 < k → s.HoldsGraph G → s.nat "k" = k → Within testConnectivity s
      (C * (E(G).ncard + min (k * V(G).ncard ^ 2)
        (adjacentPairs G * V(G).ncard + V(G).ncard ^ 2 * Nat.log 2 V(G).ncard))) fun s' =>
          (s'.nat "answer" = 1 ↔ k ≤ edgeConnectivity G) := by
  obtain ⟨C₁, h₁⟩ := thresholdPhase_spec
  obtain ⟨C₂, h₂⟩ := loadForests_spec
  obtain ⟨C₃, h₃⟩ := loadPrefix_testec_spec
  obtain ⟨C₄, h₄⟩ := computeMinCut_countCut_spec
  refine ⟨C₁ + C₂ + 2 * C₃ + C₄ + 5, fun s G k hG hk hs hks => ?_⟩
  have hV := hG.two_le_ncard
  obtain ⟨hT₁, hT₂⟩ := threshold_bounds (p := adjacentPairs G) hV
  set B := adjacentPairs G * V(G).ncard + V(G).ncard ^ 2 * Nat.log 2 V(G).ncard with hB
  set T := adjacentPairs G / V(G).ncard + Nat.log 2 V(G).ncard + 1 with hT
  set S := E(G).ncard + min (k * V(G).ncard ^ 2) B with hS
  have hVS : V(G).ncard ≤ min (k * V(G).ncard ^ 2) B := by
    have h1 : V(G).ncard ≤ V(G).ncard ^ 2 := Nat.le_self_pow two_ne_zero _
    refine le_min (h1.trans (Nat.le_mul_of_pos_left _ hk)) ?_
    exact (h1.trans (Nat.le_mul_of_pos_right _ (one_le_log hG))).trans (Nat.le_add_left _ _)
  have hVE : V(G).ncard + E(G).ncard ≤ S := by omega
  refine ((Within.setNat (R := fun s' => s'.nat "K₀" = k) (by simp [hks])).seq
    (T' := C₁ * S + ((C₂ + 2 * C₃ + C₄ + 1) * S + 1 + 2)) fun s₀ hk₀ hf₀ => ?_).mono
      (by nlinarith) fun _ h => h
  have hs₀ : s₀.HoldsGraph G := by refine holdsGraph_frame hs hf₀ ?_ ?_ ?_ ?_ <;> decide
  refine Within.seq_assoc (Within.seq_assoc (((h₁ s₀ G hG hs₀).mono
    (Nat.mul_le_mul_left _ hVE) fun _ h => h).seq fun s₁ ⟨hs₁, hTs⟩ hf₁ => ?_))
  have hk₁ : s₁.nat "K₀" = k := (hf₁.nat _ (by decide)).trans hk₀
  refine Within.seq (R := fun s' => s'.nat "K₀" = k ∧ (k ≤ s'.nat "k" ↔ k ≤ edgeConnectivity G))
    (Within.cond (fun hb => ?_) fun hb => ?_) fun s₂ ⟨hk₂, h⟩ _ =>
      (compareBound_spec s₂).mono le_rfl fun s₃ h' => h'.trans (hk₂ ▸ h)
  · have hkT : k ≤ T := by simpa [hk₁, hTs, Nat.lt_succ_iff] using hb
    have hkS : k * V(G).ncard ^ 2 ≤ 2 * S := by
      have h1 := Nat.mul_le_mul_right (V(G).ncard ^ 2) hkT
      omega
    refine Within.seq_assoc (Within.seq_assoc (((h₂ s₁ G hG hs₁.toHoldsGraph).seq
      (T' := 1 + C₃ * (k * V(G).ncard ^ 2)) fun s₂ ⟨l, q, hs₂⟩ hf₂ => ?_).mono ?_ fun _ h => h))
    · have hk₂ : s₂.nat "K₀" = k := (hf₂.nat _ (by decide)).trans hk₁
      refine (Within.setNat (R := fun s' => s'.nat "K" = k) (by simp [hk₂])).seq
        fun s₃ hK hf₃ => ?_
      have hs₃ : HasForests s₃ G l q := by refine hs₂.frame hf₃ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
      have h := (h₃ s₃ G l q hG hs₃ (by omega)).frame
      rw [hK] at h
      refine h.mono le_rfl fun s₄ ⟨⟨_, _, hc⟩, hf₄⟩ => ⟨?_, ?_⟩
      · rw [hf₄.nat _ (by decide), hf₃.nat _ (by decide), hk₂]
      · rw [hc.k_eq]
        exact (le_edgeConnectivity_iff_prefixGraph hG hs₂.forest k).symm
    · have h1 := Nat.mul_le_mul_left C₂ hVE
      have h2 := Nat.mul_le_mul_left C₃ hkS
      nlinarith
  · have hkT : T < k := by simpa [hk₁, hTs, Nat.lt_succ_iff] using hb
    have hBS : E(G).ncard + B ≤ S := by
      have h1 := Nat.mul_le_mul_right (V(G).ncard ^ 2) hkT.le
      rw [hS, min_eq_right (hT₁.trans h1)]
    refine (h₄ s₁ G hG hs₁).frame.mono ?_ fun s₂ ⟨⟨hk₂, _⟩, hf₂⟩ => ⟨?_, by rw [hk₂]⟩
    · have h1 := Nat.mul_le_mul_left C₄ hBS
      nlinarith
    · rw [hf₂.nat _ (by decide), hk₁]

end Nagamochi1992.Programs
