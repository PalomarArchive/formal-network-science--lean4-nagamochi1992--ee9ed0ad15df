module

public import Nagamochi1992.Machine.Basic

/-! # The composition of specifications

Rules that build the specification `Within P s T R` of a program from those of its parts, and the
rule of a loop that doubles a number at each iteration, whose time is a geometric series. -/

@[expose] public section

namespace Nagamochi1992

variable {P P' P'' Q : Program} {s : Memory} {b : Test} {T T' : ℕ} {R R' : Memory → Prop}

/-- The rule of sequences: the times add up. -/
theorem Within.seq (h : Within P s T R)
    (h' : ∀ s', R s' → Frame P s s' → Within P' s' T' R') : Within (.seq P P') s (T + T') R' := by
  obtain ⟨t, s', hr, ht, hs⟩ := h
  obtain ⟨t', s'', hr', ht', hs'⟩ := h' s' hs hr.frame
  exact ⟨_, _, .seq hr hr', by omega, hs'⟩

/-- Sequences can be read with their first two parts put together. -/
theorem Within.seq_assoc (h : Within (.seq (.seq P P') P'') s T R) :
    Within (.seq P (.seq P' P'')) s T R := by
  obtain ⟨t, s', hr, ht, hs⟩ := h
  cases hr with
  | seq h₁₂ h₃ =>
    cases h₁₂ with
    | seq h₁ h₂ => exact ⟨_, _, .seq h₁ (.seq h₂ h₃), by omega, hs⟩

/-- Sequences can be read with their first three parts put together. -/
theorem Within.seq_assoc₃ (h : Within (.seq (.seq P (.seq P' P'')) Q) s T R) :
    Within (.seq P (.seq P' (.seq P'' Q))) s T R := by
  obtain ⟨t, s', hr, ht, hs⟩ := h
  cases hr with
  | seq h₁₂₃ h₄ =>
    cases h₁₂₃ with
    | seq h₁ h₂₃ =>
      cases h₂₃ with
      | seq h₂ h₃ => exact ⟨_, _, .seq h₁ (.seq h₂ (.seq h₃ h₄)), by omega, hs⟩

/-- The rule of conditionals: both branches are given the same time. -/
theorem Within.cond (h : b.Holds s → Within P s T R) (h' : ¬ b.Holds s → Within P' s T R) :
    Within (.cond b P P') s (T + 1) R := by
  by_cases hb : b.Holds s
  · obtain ⟨t, s', hr, ht, hs⟩ := h hb
    exact ⟨_, _, .condTrue hb hr, by omega, hs⟩
  · obtain ⟨t, s', hr, ht, hs⟩ := h' hb
    exact ⟨_, _, .condFalse hb hr, by omega, hs⟩

theorem Within.setNat {x : String} {e : NatExpr} (h : R (s.setNat x (e.eval s))) :
    Within (.setNat x e) s 1 R :=
  ⟨_, _, .setNat s x e, le_rfl, h⟩

/-- The frame of a program can be added to its specification. -/
theorem Within.frame (h : Within P s T R) : Within P s T fun s' => R s' ∧ Frame P s s' := by
  obtain ⟨t, s', hr, ht, hs⟩ := h
  exact ⟨t, s', hr, ht, hs, hr.frame⟩

/-- A loop whose iterations double a positive number `K` that stays at most `2M`, in time `A K`
each, halts in time `O(A M)`, by the sum of a geometric series. -/
theorem Within.loop_doubling {I : Memory → Prop} {K : Memory → ℕ} {A M : ℕ} (start : I s)
    (bounds : ∀ s, I s → 1 ≤ K s ∧ K s ≤ 2 * M)
    (step : ∀ s, I s → b.Holds s → Within P s (A * K s) fun s' => I s' ∧ K s' = 2 * K s) :
    Within (.loop b P) s ((A + 1) * (2 * M) + 1) fun s' => I s' ∧ ¬ b.Holds s' := by
  apply Within.of_wp
  refine wp_loop (fun s k => I s ∧ (A + 1) * (2 * M) + 1 ≤ k + (A + 1) * K s)
    ⟨start, Nat.le_add_right _ _⟩ ?_
  rintro s k ⟨hI, hk⟩
  have hK := Nat.mul_le_mul_left (A + 1) (bounds s hI).2
  refine ⟨by omega, fun hb => ?_, fun hb => ⟨hI, hb⟩⟩
  obtain ⟨t, s', hr, ht, hI', hK'⟩ := step s hI hb
  have h1 := (bounds s hI).1
  have h2 := Nat.mul_le_mul_left (A + 1) (hK' ▸ (bounds s' hI').2)
  have h3 : (A + 1) * K s = A * K s + K s := by ring
  have h4 : (A + 1) * (2 * K s) = (A + 1) * K s + (A + 1) * K s := by ring
  refine ⟨t, s', hr, by omega, hI', ?_⟩
  rw [hK']
  omega

end Nagamochi1992
