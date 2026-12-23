module

public import Nagamochi1992.Programs.Results

/-! # The computations of Corollary 4.1

The program of (1) applies TESTEC to one graph `G_K`, and that of (2) to the graphs `G_K` for
`K = 2, 4, 8, …`, until `λ(G_K) < K`. -/

@[expose] public section

namespace Nagamochi1992.Programs

open Graph Program

variable {s s' : Memory} {G : Graph ℕ ℕ} {l : List ℕ} {q : ℕ → ℕ}

/-! ### Corollary 4.1 (1) -/

/-- `compareBound` compares `k` and `K₀`. -/
theorem compareBound_spec (s : Memory) : Within compareBound s 2 fun s' =>
    (s'.nat "answer" = 1 ↔ s.nat "K₀" ≤ s.nat "k") := by
  refine Within.of_wp (wp_cond.2 ⟨by omega, fun hb => ?_, fun hb => ?_⟩) <;>
    simp only [Test.Holds, NatExpr.eval, not_lt] at hb <;> simp [hb]

/-- `checkConnectivity` decides whether `λ(G) ≥ k`, and gives a minimum cut when `λ(G) ≤ k`, in time
`O(|E| + k|V|²)`.

Departure from the paper: the program applies TESTEC to `G_{k+1}` instead of `G_k`. The proof of the
paper obtains a minimum cut from `G_k` when `λ(G) < k` only, and for `λ(G) = k` a minimum cut of
`G_k` need not be a cut of `G`. With `K = k + 1`, `λ(G) ≤ k` implies `λ(G_K) < K`, so that the
argument of the paper applies to `G_K`, and `λ(G) ≥ k` if and only if `λ(G_K) ≥ k`, by
Lemma 3.3 (1). -/
theorem checkConnectivity_spec : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ) (k : ℕ), IsMultigraph G →
    0 < k → s.HoldsGraph G → s.nat "k" = k →
      Within checkConnectivity s (C * (E(G).ncard + k * V(G).ncard ^ 2)) fun s' =>
        (s'.nat "answer" = 1 ↔ k ≤ edgeConnectivity G) ∧
          (edgeConnectivity G ≤ k → IsMinimumCut G (s'.markedEdges G)) := by
  obtain ⟨C₁, h₁⟩ := loadForests_spec
  obtain ⟨C₂, h₂⟩ := loadPrefix_testec_spec
  obtain ⟨C₃, h₃⟩ := markCut_hasCut
  refine ⟨C₁ + 2 * C₂ + C₃ + 4, fun s G k hG hk hs hks => ?_⟩
  refine ((Within.setNat (R := fun s' => s'.nat "K₀" = k) (by simp [hks])).seq
    fun s₀ hk₀ hf₀ => Within.seq_assoc (Within.seq_assoc ((h₁ s₀ G hG ?_).seq
      fun s₁ ⟨l, q, hs₁⟩ hf₁ => (Within.setNat (R := fun s' => s'.nat "K" = k + 1) ?_).seq
        (T' := C₂ * ((k + 1) * V(G).ncard ^ 2) + (C₃ * (E(G).ncard + 1) + 2))
        fun s₂ hK hf₂ => ?_))).mono ?_ fun _ h => h
  · exact holdsGraph_frame hs hf₀ (by decide) (by decide) (by decide) (by decide)
  · simp [hf₁.nat "K₀" (by decide), hk₀]
  · have hs₂ : HasForests s₂ G l q := by refine hs₁.frame hf₂ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
    have h := h₂ s₂ G l q hG hs₂ (by omega)
    rw [hK] at h
    refine Within.seq_assoc (h.seq fun s₃ ⟨hs₃, _, hc⟩ hf₃ => (h₃ s₃ G l q _ hG hs₃ hc).seq
      fun s₄ ⟨hk₄, hcut⟩ hf₄ => (compareBound_spec s₄).frame.mono le_rfl ?_)
    rintro s₅ ⟨hans, hf₅⟩
    have hK₀ : s₄.nat "K₀" = k := by
      rw [hf₄.nat _ (by decide), hf₃.nat _ (by decide), hf₂.nat _ (by decide),
        hf₁.nat _ (by decide), hk₀]
    have hle := edgeConnectivity_prefixGraph_le hG (fun i => {e ∈ E(G) | q e = i}) (k + 1)
    have hge := lemma3_3_1 hG hs₃.forest (k + 1)
    rw [hK₀, hk₄, hc.k_eq] at hans
    refine ⟨hans.trans ⟨fun h => h.trans hle, fun h => ?_⟩, fun h => ?_⟩
    · exact (le_min h (Nat.le_succ k)).trans hge
    · rw [markedEdges_frame hf₅ (by decide)]
      exact (hcut (by rw [hc.k_eq]; omega)).2
  · have hV := hG.two_le_ncard
    generalize E(G).ncard = m
    generalize V(G).ncard = n at *
    have h1 : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
    have h2 : n ^ 2 ≤ k * n ^ 2 := Nat.le_mul_of_pos_left _ hk
    have h3 : (k + 1) * n ^ 2 ≤ 2 * (m + k * n ^ 2) := by rw [add_mul]; omega
    have h4 : n + m ≤ m + k * n ^ 2 := by omega
    have h5 : m + 1 ≤ m + k * n ^ 2 := by omega
    generalize m + k * n ^ 2 = S at *
    have h6 := Nat.mul_le_mul_left C₁ h4
    have h7 := Nat.mul_le_mul_left C₂ h3
    have h8 := Nat.mul_le_mul_left C₃ h5
    nlinarith

/-! ### Corollary 4.1 (2) -/

/-- The loop that doubles `K` until `λ(G_K) < K`, with what comes before and after it, applied to
the result of FOREST on a connected graph, takes the time `O(|E| + λ(G)|V|²)`. As `K ≤ 2λ(G)`, the
times `O(K|V|²)` of the applications of TESTEC form a geometric series with this sum. -/
theorem doubling_spec : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ) (l : List ℕ) (q : ℕ → ℕ),
    IsMultigraph G → Connected G → HasForests s G l q →
      Within ("K" ≔ .succ 𝟏 ;; loadPrefix ;; testec ;;
        .loop ("K" <ₙ .succ "k") (doubleBound ;; loadPrefix ;; testec) ;; markCut) s
        (C * (E(G).ncard + edgeConnectivity G * V(G).ncard ^ 2)) fun s' =>
          s'.nat "k" = edgeConnectivity G ∧ IsMinimumCut G (s'.markedEdges G) := by
  obtain ⟨C₁, h₁⟩ := loadPrefix_testec_spec
  obtain ⟨C₂, h₂⟩ := markCut_hasCut
  refine ⟨6 * C₁ + C₂ + 14, fun s G l q hG hc hs => ?_⟩
  have hlam := one_le_edgeConnectivity hG hc
  have hV := hG.two_le_ncard
  let I : Memory → Prop := fun s => HasForests s G l q ∧
    (1 ≤ s.nat "K" ∧ s.nat "K" ≤ 2 * edgeConnectivity G) ∧
      HasCut s (prefixGraph G (fun i => {e ∈ E(G) | q e = i}) (s.nat "K"))
  refine ((Within.setNat (R := fun s' => s'.nat "K" = 2) (by simp)).seq
    (T' := C₁ * (2 * V(G).ncard ^ 2) + (((2 * C₁ + 5) * V(G).ncard ^ 2 + 1) *
      (2 * edgeConnectivity G) + 1 + C₂ * (E(G).ncard + 1))) fun s₁ hK hf₁ => ?_).mono ?_
      fun _ h => h
  · have hs₁ : HasForests s₁ G l q := by refine hs.frame hf₁ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
    have h := h₁ s₁ G l q hG hs₁ (by omega)
    rw [hK] at h
    refine Within.seq_assoc (h.seq fun s₂ ⟨hs₂, hK₂, hc₂⟩ _ => ?_)
    refine (Within.loop_doubling (I := I) (K := fun s => s.nat "K") ⟨hs₂, by omega, ?_⟩
      (fun s hI => hI.2.1) ?_).seq ?_
    · rwa [hK₂]
    · rintro s ⟨hs, ⟨hK1, -⟩, hc⟩ hb
      simp only [Test.Holds, NatExpr.eval, Nat.lt_succ_iff, hc.k_eq] at hb
      have hle := hb.trans (edgeConnectivity_prefixGraph_le hG _ _)
      refine ((doubleBound_spec s).seq (T' := C₁ * (2 * s.nat "K" * V(G).ncard ^ 2))
        fun s₁ hK₁ hf₁ => ?_).mono ?_ fun _ h => h
      · have := h₁ s₁ G l q hG (by refine hs.frame hf₁ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide) (by omega)
        rw [hK₁] at this
        refine this.mono le_rfl fun s₂ ⟨hs₂, hK₂, hc₂⟩ => ⟨⟨hs₂, by omega, ?_⟩, hK₂⟩
        rwa [hK₂]
      · have h1 : 1 ≤ V(G).ncard ^ 2 := Nat.one_le_pow _ _ (by omega)
        generalize V(G).ncard ^ 2 = N at *
        generalize s.nat "K" = K at *
        have h2 : K ≤ N * K := Nat.le_mul_of_pos_left _ h1
        nlinarith
    · rintro s₃ ⟨⟨hs₃, _, hc₃⟩, hb⟩ -
      refine (h₂ s₃ G l q _ hG hs₃ hc₃).mono le_rfl fun s₄ h => h.2 ?_
      simpa [Nat.lt_succ_iff] using hb
  · have h1 : 1 ≤ V(G).ncard ^ 2 := Nat.one_le_pow _ _ (by omega)
    generalize V(G).ncard ^ 2 = N at *
    generalize edgeConnectivity G = L at *
    generalize E(G).ncard = m
    have h2 : 1 * N ≤ L * N := Nat.mul_le_mul_right _ hlam
    have h3 : L ≤ L * N := Nat.le_mul_of_pos_right _ h1
    have h4 : 2 * N ≤ 2 * (m + L * N) := by omega
    have h5 := Nat.mul_le_mul_left C₁ h4
    have h6 : m + 1 ≤ m + L * N := by omega
    have h7 := Nat.mul_le_mul_left C₂ h6
    have h8 : L * N ≤ m + L * N := Nat.le_add_left _ _
    have h9 := Nat.mul_le_mul_left C₁ h8
    nlinarith

/-- `computeConnectivityDoubling` computes `λ(G)` and a minimum cut in time `O(|E| + λ(G)|V|²)`.

Departure from the paper: the sum of the paper, which starts with the term `2|V|²`, is
`O(|E| + λ(G)|V|²)` when `λ(G) ≥ 1` only. The program recognizes a disconnected graph before the
doubling, in time `O(|E| + 1)`, by its number of edges or by FOREST. -/
theorem computeConnectivityDoubling_spec : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ),
    IsMultigraph G → s.HoldsGraph G → Within computeConnectivityDoubling s
      (C * (E(G).ncard + edgeConnectivity G * V(G).ncard ^ 2 + 1)) fun s' =>
        s'.nat "k" = edgeConnectivity G ∧ IsMinimumCut G (s'.markedEdges G) := by
  obtain ⟨C₀, h₀⟩ := disconnected_spec
  obtain ⟨C₁, h₁⟩ := loadGraph_forest_spec
  obtain ⟨C₂, h₂⟩ := buildClasses_hasForests
  obtain ⟨C₃, h₃⟩ := doubling_spec
  refine ⟨C₀ + 2 * C₁ + C₂ + C₃ + 1 + 1, fun s G hG hs => ?_⟩
  have hn := ncard_vertexSet_of_holds hs
  have hm := ncard_edgeSet_of_holds hs
  set S := E(G).ncard + edgeConnectivity G * V(G).ncard ^ 2 + 1 with hS
  have hE : E(G).ncard + 1 ≤ S := by omega
  have hE₀ := Nat.mul_le_mul_left C₀ hE
  have hE₂ := Nat.mul_le_mul_left C₂ hE
  refine (Within.cond (T := (C₀ + 2 * C₁ + C₂ + C₃ + 1) * S) (fun hb => ?_) fun hb => ?_).mono
    (by rw [add_mul (C₀ + 2 * C₁ + C₂ + C₃ + 1) 1 S]; omega) fun _ h => h
  · have hc : ¬ Connected G := not_connected_of_card_lt hG (by simpa [hn, hm] using hb)
    exact (h₀ s G hG hs hc).mono (by nlinarith) fun _ h => h
  · have hVE := (card_bounds hG (by simpa [hn, hm] using hb)).2.1
    have hE₁ := Nat.mul_le_mul_left C₁ (show V(G).ncard + E(G).ncard ≤ 2 * S by omega)
    refine Within.seq_assoc (((h₁ s G hG hs).seq fun s₁ ⟨hs₁, hl, hq, hcomps⟩ _ =>
      Within.cond (T := (C₀ + C₂ + C₃) * S) (fun hb₁ => ?_) fun hb₁ => ?_).mono (by nlinarith)
        fun _ h => h)
    · have hc : ¬ Connected G := by
        rw [← hcomps]
        simpa using hb₁
      exact (h₀ s₁ G hG hs₁ hc).mono (by nlinarith) fun _ h => h
    · have hc : Connected G := hcomps.1 (by simpa using hb₁)
      refine ((h₂ s₁ G hG hs₁ hl hq).seq fun s₂ ⟨l, q, hs₂⟩ _ => h₃ s₂ G l q hG hc hs₂).mono ?_
        fun _ h => h
      have := Nat.mul_le_mul_left C₃ (show E(G).ncard + edgeConnectivity G * V(G).ncard ^ 2 ≤ S by
        omega)
      nlinarith

end Nagamochi1992.Programs
