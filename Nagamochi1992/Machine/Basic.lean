module

public import Nagamochi1992.Defs

/-! # Reasoning on the programs of the machine

`wp P Q s k` says that the program `P`, started on the memory `s` with a budget of `k` steps, halts
within its budget with a memory `s'` and a rest `k'` of the budget such that `Q s' k'`. A proof goes
through a program backwards, by the rules `wp_skip`, `wp_setNat`, …, `wp_cond`, and `wp_loop` for a
loop. The invariant of a loop speaks of the memory and of the budget: a bound `Φ s ≤ k` in it is an
amortized analysis with the potential `Φ`. No other argument is needed for the termination of a
loop, since each iteration takes a step.

`wp_frame` adds to a postcondition that the registers and arrays that the text of the program does
not write keep their values. -/

@[expose] public section

namespace Nagamochi1992

variable {P P' : Program} {Q Q' : Memory → ℕ → Prop} {s s' : Memory} {b : Test} {k k' t : ℕ}

/-! ### Assignments to the memory -/

namespace Memory

/-- The memory after `x := v` for a register `x` of natural numbers. -/
def setNat (s : Memory) (x : String) (v : ℕ) : Memory := { s with nat := Function.update s.nat x v }

/-- The memory after `a[i] := v` for an array `a` of natural numbers. -/
def setNatArray (s : Memory) (a : String) (i v : ℕ) : Memory :=
  { s with natArray := Function.update s.natArray a (Function.update (s.natArray a) i v) }

/-- The memory after `x := v` for a register `x` of real numbers. -/
noncomputable def setReal (s : Memory) (x : String) (v : ℝ) : Memory :=
  { s with real := Function.update s.real x v }

/-- The memory after `a[i] := v` for an array `a` of real numbers. -/
noncomputable def setRealArray (s : Memory) (a : String) (i : ℕ) (v : ℝ) : Memory :=
  { s with realArray := Function.update s.realArray a (Function.update (s.realArray a) i v) }

section

variable (s : Memory) (x y a a' : String) (i v : ℕ) (w : ℝ)

@[simp] theorem nat_setNat : (s.setNat x v).nat y = if y = x then v else s.nat y := by
  simp [setNat, Function.update_apply]
@[simp] theorem natArray_setNat : (s.setNat x v).natArray = s.natArray := rfl
@[simp] theorem real_setNat : (s.setNat x v).real = s.real := rfl
@[simp] theorem realArray_setNat : (s.setNat x v).realArray = s.realArray := rfl

@[simp] theorem nat_setNatArray : (s.setNatArray a i v).nat = s.nat := rfl
@[simp] theorem natArray_setNatArray : (s.setNatArray a i v).natArray a' =
    if a' = a then Function.update (s.natArray a) i v else s.natArray a' := by
  simp [setNatArray, Function.update_apply]
@[simp] theorem real_setNatArray : (s.setNatArray a i v).real = s.real := rfl
@[simp] theorem realArray_setNatArray : (s.setNatArray a i v).realArray = s.realArray := rfl

@[simp] theorem nat_setReal : (s.setReal x w).nat = s.nat := rfl
@[simp] theorem natArray_setReal : (s.setReal x w).natArray = s.natArray := rfl
@[simp] theorem real_setReal : (s.setReal x w).real y = if y = x then w else s.real y := by
  simp [setReal, Function.update_apply]
@[simp] theorem realArray_setReal : (s.setReal x w).realArray = s.realArray := rfl

@[simp] theorem nat_setRealArray : (s.setRealArray a i w).nat = s.nat := rfl
@[simp] theorem natArray_setRealArray : (s.setRealArray a i w).natArray = s.natArray := rfl
@[simp] theorem real_setRealArray : (s.setRealArray a i w).real = s.real := rfl
@[simp] theorem realArray_setRealArray : (s.setRealArray a i w).realArray a' =
    if a' = a then Function.update (s.realArray a) i w else s.realArray a' := by
  simp [setRealArray, Function.update_apply]

end

end Memory

attribute [simp] NatExpr.eval RealExpr.eval Test.Holds

/-! ### Determinism -/

/-- The machine is deterministic. -/
theorem runs_unique {P : Program} {s s₁ s₂ : Memory} {t₁ t₂ : ℕ} (h₁ : Runs P s t₁ s₁)
    (h₂ : Runs P s t₂ s₂) : t₁ = t₂ ∧ s₁ = s₂ := by
  induction h₁ generalizing t₂ s₂ with
  | skip | setNat | setNatArray | setReal | setRealArray => cases h₂; exact ⟨rfl, rfl⟩
  | seq _ _ ih ih' =>
    cases h₂ with
    | seq h h' =>
      obtain ⟨rfl, rfl⟩ := ih h
      obtain ⟨rfl, rfl⟩ := ih' h'
      exact ⟨rfl, rfl⟩
  | condTrue hb _ ih =>
    cases h₂ with
    | condTrue _ h => obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩
    | condFalse hb' _ => exact absurd hb hb'
  | condFalse hb _ ih =>
    cases h₂ with
    | condTrue hb' _ => exact absurd hb' hb
    | condFalse _ h => obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩
  | loopTrue hb _ _ ih ih' =>
    cases h₂ with
    | loopTrue _ h h' =>
      obtain ⟨rfl, rfl⟩ := ih h
      obtain ⟨rfl, rfl⟩ := ih' h'
      exact ⟨rfl, rfl⟩
    | loopFalse hb' => exact absurd hb hb'
  | loopFalse hb =>
    cases h₂ with
    | loopTrue hb' _ _ => exact absurd hb' hb
    | loopFalse _ => exact ⟨rfl, rfl⟩

/-! ### Executions within a budget -/

/-- `P`, started on `s` with a budget of `k` steps, halts within it with a memory and a rest of the
budget that satisfy `Q`. -/
def wp (P : Program) (Q : Memory → ℕ → Prop) (s : Memory) (k : ℕ) : Prop :=
  ∃ t s', Runs P s t s' ∧ t ≤ k ∧ Q s' (k - t)

theorem wp_mono (h : wp P Q s k) (hQ : ∀ s' k', k' ≤ k → Q s' k' → Q' s' k') : wp P Q' s k := by
  obtain ⟨t, s', hr, ht, hs⟩ := h
  exact ⟨t, s', hr, ht, hQ _ _ (Nat.sub_le ..) hs⟩

@[simp]
theorem wp_skip : wp .skip Q s k ↔ 1 ≤ k ∧ Q s (k - 1) :=
  ⟨fun ⟨_, _, hr, h⟩ => by cases hr; exact h, fun h => ⟨_, _, .skip s, h⟩⟩

@[simp]
theorem wp_setNat {x : String} {e : NatExpr} :
    wp (.setNat x e) Q s k ↔ 1 ≤ k ∧ Q (s.setNat x (e.eval s)) (k - 1) :=
  ⟨fun ⟨_, _, hr, h⟩ => by cases hr; exact h, fun h => ⟨_, _, .setNat s x e, h⟩⟩

@[simp]
theorem wp_setNatArray {a : String} {i e : NatExpr} :
    wp (.setNatArray a i e) Q s k ↔
      1 ≤ k ∧ Q (s.setNatArray a (i.eval s) (e.eval s)) (k - 1) :=
  ⟨fun ⟨_, _, hr, h⟩ => by cases hr; exact h, fun h => ⟨_, _, .setNatArray s a i e, h⟩⟩

@[simp]
theorem wp_setReal {x : String} {e : RealExpr} :
    wp (.setReal x e) Q s k ↔ 1 ≤ k ∧ Q (s.setReal x (e.eval s)) (k - 1) :=
  ⟨fun ⟨_, _, hr, h⟩ => by cases hr; exact h, fun h => ⟨_, _, .setReal s x e, h⟩⟩

@[simp]
theorem wp_setRealArray {a : String} {i : NatExpr} {e : RealExpr} :
    wp (.setRealArray a i e) Q s k ↔
      1 ≤ k ∧ Q (s.setRealArray a (i.eval s) (e.eval s)) (k - 1) :=
  ⟨fun ⟨_, _, hr, h⟩ => by cases hr; exact h, fun h => ⟨_, _, .setRealArray s a i e, h⟩⟩

@[simp]
theorem wp_seq : wp (.seq P P') Q s k ↔ wp P (wp P' Q) s k := by
  constructor
  · rintro ⟨_, _, hr, ht, hQ⟩
    cases hr with
    | seq h h' =>
      exact ⟨_, _, h, by omega, _, _, h', by omega, by simpa [Nat.sub_sub] using hQ⟩
  · rintro ⟨t, s', h, ht, t', s'', h', ht', hQ⟩
    exact ⟨_, _, .seq h h', by omega, by simpa [Nat.sub_sub] using hQ⟩

/-- The rule of sequences, as an equality of postconditions. -/
theorem wp_seq_eq (P P' : Program) (Q : Memory → ℕ → Prop) :
    wp (.seq P P') Q = wp P (wp P' Q) := by
  ext s k
  exact wp_seq

theorem wp_cond : wp (.cond b P P') Q s k ↔
    1 ≤ k ∧ (b.Holds s → wp P Q s (k - 1)) ∧ (¬ b.Holds s → wp P' Q s (k - 1)) := by
  constructor
  · rintro ⟨_, _, hr, ht, hQ⟩
    cases hr with
    | condTrue hb h =>
      refine ⟨by omega, fun _ => ⟨_, _, h, by omega, ?_⟩, fun hb' => absurd hb hb'⟩
      rwa [Nat.sub_sub, Nat.add_comm 1]
    | condFalse hb h =>
      refine ⟨by omega, fun hb' => absurd hb' hb, fun _ => ⟨_, _, h, by omega, ?_⟩⟩
      rwa [Nat.sub_sub, Nat.add_comm 1]
  · rintro ⟨hk, h, h'⟩
    by_cases hb : b.Holds s
    · obtain ⟨t, s', hr, ht, hQ⟩ := h hb
      refine ⟨_, _, .condTrue hb hr, by omega, ?_⟩
      rwa [Nat.add_comm t, ← Nat.sub_sub]
    · obtain ⟨t, s', hr, ht, hQ⟩ := h' hb
      refine ⟨_, _, .condFalse hb hr, by omega, ?_⟩
      rwa [Nat.add_comm t, ← Nat.sub_sub]

/-- The rule of loops, with an invariant `I` on the memory and the rest of the budget. -/
theorem wp_loop (I : Memory → ℕ → Prop) (hI : I s k)
    (step : ∀ s k, I s k → 1 ≤ k ∧ (b.Holds s → wp P I s (k - 1)) ∧ (¬ b.Holds s → Q s (k - 1))) :
    wp (.loop b P) Q s k := by
  induction k using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    obtain ⟨hk, h, h'⟩ := step s k hI
    by_cases hb : b.Holds s
    · obtain ⟨t, s', hr, ht, hI'⟩ := h hb
      obtain ⟨t', s'', hr', ht', hQ⟩ := ih (k - 1 - t) (by omega) hI'
      refine ⟨_, _, .loopTrue hb hr hr', by omega, ?_⟩
      convert hQ using 1
      omega
    · exact ⟨_, _, .loopFalse hb, hk, h' hb⟩

/-! ### Specifications of programs -/

/-- `P`, started on `s`, halts within `T` steps with a memory that satisfies `R`. -/
def Within (P : Program) (s : Memory) (T : ℕ) (R : Memory → Prop) : Prop :=
  ∃ t s', Runs P s t s' ∧ t ≤ T ∧ R s'

/-- A specification follows from an execution with the budget `T`. -/
theorem Within.of_wp {T : ℕ} {R : Memory → Prop} (h : wp P (fun s' _ => R s') s T) :
    Within P s T R := h

theorem Within.mono {T T' : ℕ} {R R' : Memory → Prop} (h : Within P s T R) (hT : T ≤ T')
    (hR : ∀ s', R s' → R' s') : Within P s T' R' := by
  obtain ⟨t, s', hr, ht, hs⟩ := h
  exact ⟨t, s', hr, ht.trans hT, hR _ hs⟩

/-! ### What a program does not write -/

namespace Program

/-- The registers of natural numbers that the text of the program assigns. -/
def natWrites : Program → List String
  | setNat x _ => [x]
  | seq P Q => P.natWrites ++ Q.natWrites
  | cond _ P Q => P.natWrites ++ Q.natWrites
  | loop _ P => P.natWrites
  | _ => []

/-- The arrays of natural numbers that the text of the program assigns. -/
def natArrayWrites : Program → List String
  | setNatArray a _ _ => [a]
  | seq P Q => P.natArrayWrites ++ Q.natArrayWrites
  | cond _ P Q => P.natArrayWrites ++ Q.natArrayWrites
  | loop _ P => P.natArrayWrites
  | _ => []

/-- The registers of real numbers that the text of the program assigns. -/
def realWrites : Program → List String
  | setReal x _ => [x]
  | seq P Q => P.realWrites ++ Q.realWrites
  | cond _ P Q => P.realWrites ++ Q.realWrites
  | loop _ P => P.realWrites
  | _ => []

/-- The arrays of real numbers that the text of the program assigns. -/
def realArrayWrites : Program → List String
  | setRealArray a _ _ => [a]
  | seq P Q => P.realArrayWrites ++ Q.realArrayWrites
  | cond _ P Q => P.realArrayWrites ++ Q.realArrayWrites
  | loop _ P => P.realArrayWrites
  | _ => []

end Program

/-- The registers and arrays that `P` does not write have the same values in `s` and in `s'`. -/
structure Frame (P : Program) (s s' : Memory) : Prop where
  nat : ∀ x, x ∉ P.natWrites → s'.nat x = s.nat x
  natArray : ∀ a, a ∉ P.natArrayWrites → s'.natArray a = s.natArray a
  real : ∀ x, x ∉ P.realWrites → s'.real x = s.real x
  realArray : ∀ a, a ∉ P.realArrayWrites → s'.realArray a = s.realArray a

theorem Runs.frame (h : Runs P s t s') : Frame P s s' := by
  induction h with
  | skip => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | setNat | setNatArray | setReal | setRealArray =>
    constructor <;> intro x hx <;>
      simp_all [Program.natWrites, Program.natArrayWrites, Program.realWrites,
        Program.realArrayWrites, Function.update_of_ne]
  | seq _ _ ih ih' =>
    constructor <;> intro x hx <;>
      simp only [Program.natWrites, Program.natArrayWrites, Program.realWrites,
        Program.realArrayWrites, List.mem_append, not_or] at hx
    exacts [(ih'.nat x hx.2).trans (ih.nat x hx.1),
      (ih'.natArray x hx.2).trans (ih.natArray x hx.1),
      (ih'.real x hx.2).trans (ih.real x hx.1),
      (ih'.realArray x hx.2).trans (ih.realArray x hx.1)]
  | condTrue _ _ ih =>
    constructor <;> intro x hx <;>
      simp only [Program.natWrites, Program.natArrayWrites, Program.realWrites,
        Program.realArrayWrites, List.mem_append, not_or] at hx
    exacts [ih.nat x hx.1, ih.natArray x hx.1, ih.real x hx.1, ih.realArray x hx.1]
  | condFalse _ _ ih =>
    constructor <;> intro x hx <;>
      simp only [Program.natWrites, Program.natArrayWrites, Program.realWrites,
        Program.realArrayWrites, List.mem_append, not_or] at hx
    exacts [ih.nat x hx.2, ih.natArray x hx.2, ih.real x hx.2, ih.realArray x hx.2]
  | loopTrue _ _ _ ih ih' =>
    exact ⟨fun x hx => (ih'.nat x hx).trans (ih.nat x hx),
      fun x hx => (ih'.natArray x hx).trans (ih.natArray x hx),
      fun x hx => (ih'.real x hx).trans (ih.real x hx),
      fun x hx => (ih'.realArray x hx).trans (ih.realArray x hx)⟩
  | loopFalse => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- What `P` does not write can be used unchanged after it. -/
theorem wp_frame (h : wp P (fun s' k' => Frame P s s' → Q s' k') s k) : wp P Q s k := by
  obtain ⟨t, s', hr, ht, hQ⟩ := h
  exact ⟨t, s', hr, ht, hQ hr.frame⟩

/-- The use of a specification: a program that halts within `T` steps with `R` can be run when the
budget is at least `T`, and leaves at least the difference. -/
theorem Within.wp {T : ℕ} {R : Memory → Prop} (h : Within P s T R) (hT : T ≤ k)
    (hQ : ∀ s' k', R s' → Frame P s s' → k ≤ k' + T → Q s' k') : wp P Q s k := by
  obtain ⟨t, s', hr, ht, hR⟩ := h
  exact ⟨t, s', hr, ht.trans hT, hQ _ _ hR hr.frame (by omega)⟩

/-- The use of a specification stated with a budget. -/
theorem wp_call {R : Memory → ℕ → Prop} (h : wp P R s k)
    (hQ : ∀ s' k', R s' k' → Frame P s s' → Q s' k') : wp P Q s k := by
  obtain ⟨t, s', hr, ht, hR⟩ := h
  exact ⟨t, s', hr, ht, hQ _ _ hR hr.frame⟩

end Nagamochi1992
