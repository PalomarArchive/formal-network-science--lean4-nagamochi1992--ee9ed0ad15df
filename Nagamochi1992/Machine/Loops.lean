module

public import Nagamochi1992.Machine.Notation

/-! # The rule of the loop `forLt` -/

@[expose] public section

namespace Nagamochi1992

variable {P : Program} {Q : Memory → ℕ → Prop} {s : Memory} {k : ℕ} {i n : String}

/-- The loop `for i < n`, with an invariant `I j` for the beginning of the iteration `j`. The
invariant sees the memory in which `i` has the value `j`, and the rest of the budget. -/
theorem wp_forLt {N : ℕ} (I : ℕ → Memory → ℕ → Prop) (hin : n ≠ i) (hn : s.nat n = N)
    (start : 1 ≤ k ∧ I 0 (s.setNat i 0) (k - 1))
    (step : ∀ j s k, j < N → s.nat i = j → s.nat n = N → I j s k → 1 ≤ k ∧
      wp P (fun s' k' => s'.nat i = j ∧ s'.nat n = N ∧ 1 ≤ k' ∧
        I (j + 1) (s'.setNat i (j + 1)) (k' - 1)) s (k - 1))
    (stop : ∀ s k, s.nat i = N → s.nat n = N → I N s k → 1 ≤ k ∧ Q s (k - 1)) :
    wp (.forLt i n P) Q s k := by
  rw [Program.forLt, wp_seq, wp_setNat]
  refine ⟨start.1, wp_loop
    (fun s k => ∃ j ≤ N, s.nat i = j ∧ s.nat n = N ∧ I j s k)
    ⟨0, Nat.zero_le _, by simp, by simp [hin, hn], by simpa using start.2⟩ ?_⟩
  rintro s k ⟨j, hj, hi, hn, hI⟩
  rcases hj.lt_or_eq with hj | rfl
  · obtain ⟨hk, h⟩ := step j s k hj hi hn hI
    refine ⟨hk, fun _ => ?_, fun h => absurd (by simp [hi, hn, hj]) h⟩
    rw [wp_seq]
    refine wp_mono h ?_
    rintro s' k' - ⟨hi', hn', hk', hI'⟩
    rw [wp_setNat]
    refine ⟨hk', j + 1, hj, by simp [hi'], by simp [hin, hn'], ?_⟩
    simpa [hi'] using hI'
  · obtain ⟨hk, h⟩ := stop s k hi hn hI
    exact ⟨hk, fun h => absurd h (by simp [hi, hn]), fun _ => h⟩

/-- The loop `for i < n` whose iterations take at most `c` steps each, tests included. -/
theorem Within.forLt {N c : ℕ} (I : ℕ → Memory → Prop) (hin : n ≠ i) (hn : s.nat n = N)
    (start : I 0 (s.setNat i 0))
    (step : ∀ j s, j < N → s.nat i = j → s.nat n = N → I j s →
      Within P s c fun s' => s'.nat i = j ∧ s'.nat n = N ∧ I (j + 1) (s'.setNat i (j + 1))) :
    Within (.forLt i n P) s ((c + 2) * N + 2) fun s' => I N s' ∧ s'.nat n = N ∧ s'.nat i = N := by
  apply Within.of_wp
  refine wp_forLt (fun j s k => I j s ∧ (c + 2) * (N - j) + 1 ≤ k) hin hn
    ⟨by omega, start, by simp⟩ ?_ ?_
  · rintro j s k hj hi hn ⟨hI, hk⟩
    obtain ⟨d, hd⟩ : ∃ d, N - j = d + 1 := ⟨N - j - 1, by omega⟩
    have hd' : N - (j + 1) = d := by omega
    rw [hd, Nat.mul_succ] at hk
    refine ⟨by omega, (step j s hj hi hn hI).wp (by omega) ?_⟩
    rintro s' k' ⟨hi', hn', hI'⟩ - hk'
    refine ⟨hi', hn', by omega, hI', ?_⟩
    rw [hd']
    omega
  · rintro s k hi hn ⟨hI, hk⟩
    exact ⟨by omega, hI, hn, hi⟩

end Nagamochi1992
