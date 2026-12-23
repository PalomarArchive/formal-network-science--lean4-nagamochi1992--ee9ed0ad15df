module

public import Nagamochi1992.Programs.Representation

/-! # Linked lists

Facts on `Chain`: a list is determined by the pointer to it, it has no repetition, it does not
change when `next` changes outside it, and an entry can be put before it. -/

@[expose] public section

namespace Nagamochi1992.Programs

variable {next next' : ℕ → ℕ} {p i v : ℕ} {l l' l₁ l₂ : List ℕ}

@[simp]
theorem chain_nil : Chain next p [] ↔ p = 0 := .rfl

@[simp]
theorem chain_cons : Chain next p (i :: l) ↔ p = i + 1 ∧ Chain next (next i) l := .rfl

/-- The pointer `0` leads to the empty list only. -/
@[simp]
theorem chain_zero : Chain next 0 l ↔ l = [] := by cases l <;> simp

/-- The list that starts at the entry `i`. -/
theorem chain_succ : Chain next (i + 1) l ↔ ∃ l', l = i :: l' ∧ Chain next (next i) l' := by
  cases l with
  | nil => simp
  | cons j l => simp +contextual [eq_comm (a := i)]

theorem Chain.eq_zero_iff (h : Chain next p l) : p = 0 ↔ l = [] := by
  cases l with
  | nil => simpa using h
  | cons i l => simp [h.1]

theorem Chain.pos_iff (h : Chain next p l) : 0 < p ↔ l ≠ [] := by
  rw [Nat.pos_iff_ne_zero, ne_eq, h.eq_zero_iff]

/-- A pointer other than `0` points to the first entry of the list. -/
theorem Chain.eq_cons (h : Chain next p l) (hp : p ≠ 0) :
    ∃ l', l = (p - 1) :: l' ∧ Chain next (next (p - 1)) l' := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  exact chain_succ.1 h

/-- A pointer leads to a single list. -/
theorem Chain.unique (h : Chain next p l) (h' : Chain next p l') : l = l' := by
  induction l generalizing p l' with
  | nil => rw [chain_nil] at h; subst h; exact (chain_zero.1 h').symm
  | cons i l ih =>
    obtain ⟨rfl, h⟩ := h
    obtain ⟨l₂, rfl, h₂⟩ := chain_succ.1 h'
    rw [ih h h₂]

/-- The list depends only on the values of `next` at its entries. -/
theorem Chain.congr (h : Chain next p l) (hn : ∀ i ∈ l, next' i = next i) : Chain next' p l := by
  induction l generalizing p with
  | nil => exact h
  | cons i l ih =>
    refine ⟨h.1, ?_⟩
    rw [hn i List.mem_cons_self]
    exact ih h.2 fun j hj => hn j (List.mem_cons_of_mem i hj)

/-- A change of `next` outside the list does not change the list. -/
theorem Chain.update (h : Chain next p l) (hi : i ∉ l) :
    Chain (Function.update next i v) p l :=
  h.congr fun _ hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _

/-- The new entry `i`, with a pointer to the first entry of `l`, comes before `l`. -/
theorem Chain.push (h : Chain next p l) (hi : i ∉ l) :
    Chain (Function.update next i p) (i + 1) (i :: l) :=
  ⟨rfl, by rw [Function.update_self]; exact h.update hi⟩

/-- The end of a list is the list to which its pointer leads. -/
theorem Chain.right (h : Chain next p (l₁ ++ l₂)) : ∃ p', Chain next p' l₂ := by
  induction l₁ generalizing p with
  | nil => exact ⟨p, h⟩
  | cons i l ih => exact ih h.2

/-- The list that follows an entry. -/
theorem Chain.of_append_cons (h : Chain next p (l₁ ++ i :: l₂)) : Chain next (next i) l₂ :=
  h.right.choose_spec.2

/-- No entry comes twice in a list. -/
theorem Chain.nodup (h : Chain next p l) : l.Nodup := by
  induction l generalizing p with
  | nil => exact List.nodup_nil
  | cons i l ih =>
    refine List.nodup_cons.2 ⟨fun hi => ?_, ih h.2⟩
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hi
    have := congrArg List.length (h.2.unique h.2.of_append_cons)
    simp only [List.length_append, List.length_cons] at this
    omega

end Nagamochi1992.Programs
