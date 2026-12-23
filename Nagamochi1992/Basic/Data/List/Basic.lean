module

public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Range
public import Mathlib.Data.Set.Function

/-! # Decompositions of a list, and lists of the first values of a function -/

public section

namespace List

variable {α : Type*}

/-- The decompositions of `l ++ [x]`. -/
theorem append_singleton_eq_append_cons {l p t : List α} {x z : α}
    (h : l ++ [x] = p ++ z :: t) :
    (l = p ∧ x = z ∧ t = []) ∨ ∃ t', l = p ++ z :: t' ∧ t = t' ++ [x] := by
  rcases List.eq_nil_or_concat t with rfl | ⟨t', y, rfl⟩
  · exact .inl ((List.append_inj' h rfl).imp_right fun h => ⟨by simpa using h, rfl⟩)
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at h
    obtain ⟨h, h'⟩ := List.append_inj' h rfl
    refine .inr ⟨t', h, ?_⟩
    rw [List.concat_eq_append, List.singleton_inj.1 h']

/-- In a list without repetitions, an element determines those before it and those after it. -/
theorem Nodup.eq_and_eq_of_append_cons {l p s p' s' : List α} {x : α} (hl : l.Nodup)
    (h : l = p ++ x :: s) (h' : l = p' ++ x :: s') : p = p' ∧ s = s' := by
  rw [h, List.nodup_append, List.nodup_cons] at hl
  have hx : x ∉ p := fun hx => hl.2.2 x hx x (by simp) rfl
  have := (List.append_cons_inj_of_notMem hx hl.2.1.1).1 (h.symm.trans h')
  exact ⟨this.1, this.2.2⟩

/-- A function whose first `M` values make a list without repetition of the elements of `F` is a
bijection from the numbers below `M` onto `F`. -/
theorem bijOn_of_map_range {f : ℕ → α} {M : ℕ} {L : List α} {F : Set α}
    (h : (List.range M).map f = L) (hL : L.Nodup) (hF : ∀ e, e ∈ L ↔ e ∈ F) :
    Set.BijOn f {j | j < M} F := by
  subst h
  refine ⟨fun j hj => (hF _).1 (List.mem_map_of_mem (List.mem_range.2 hj)), ?_, fun e he => ?_⟩
  · exact fun i hi j hj hij => List.inj_on_of_nodup_map hL (List.mem_range.2 hi)
      (List.mem_range.2 hj) hij
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ((hF e).2 he)
    exact ⟨j, List.mem_range.1 hj, rfl⟩

/-- The list of the first values of a function, after a new one is put at the end. -/
theorem map_range_succ_update (f : ℕ → α) (M : ℕ) (e : α) :
    (List.range (M + 1)).map (Function.update f M e) = (List.range M).map f ++ [e] := by
  rw [List.range_succ, List.map_append, List.map_singleton, Function.update_self]
  congr 1
  refine List.map_congr_left fun j hj => Function.update_of_ne ?_ _ _
  exact (List.mem_range.1 hj).ne

end List
