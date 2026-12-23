module

public import Nagamochi1992.Section3.ScanLemmas

/-! # The labels of a scan

Consequences of the description `IsScan` of the outputs of FOREST and CAPFOREST: the order of the
nodes determines which end of an edge is scanned first, and a network that admits the same order of
the nodes can be scanned with the same order of the parallel edges. -/

@[expose] public section

namespace Nagamochi1992

open Graph

variable {α β K K' : Type*} {G : Graph α β}

/-! ### Partial sums along a list of edges -/

/-- The labels `q` of the edges of the list are the partial sums of the weights `w`, started
from `b`. -/
def PartialSums [AddCommMonoid K] (w q : β → K) : K → List β → Prop
  | _, [] => True
  | b, e :: es => q e = b + w e ∧ PartialSums w q (b + w e) es

theorem partialSums_append [AddCommMonoid K] {w q : β → K} {b : K} {es es' : List β} :
    PartialSums w q b (es ++ es') ↔
      PartialSums w q b es ∧ PartialSums w q (b + (es.map w).sum) es' := by
  induction es generalizing b with
  | nil => simp [PartialSums]
  | cons e es ih => simp [PartialSums, ih, and_assoc, add_assoc]

theorem partialSums_iff [AddCommMonoid K] {w q : β → K} {b : K} {es : List β} :
    PartialSums w q b es ↔
      ∀ es₁ e es₂, es = es₁ ++ e :: es₂ → q e = b + (es₁.map w).sum + w e := by
  constructor
  · rintro h es₁ e es₂ rfl
    exact (partialSums_append.1 h).2.1
  · intro h
    induction es generalizing b with
    | nil => trivial
    | cons e es ih =>
      refine ⟨by simpa using h [] e es rfl, ih fun es₁ e' es₂ he => ?_⟩
      simpa [add_assoc] using h (e :: es₁) e' es₂ (by simp [he])

/-! ### The order of the nodes -/

/-- In a list without repetitions, a node determines the nodes before it and those after it. -/
theorem eq_and_eq_of_append_cons {l p s p' s' : List α} {x : α} (hl : l.Nodup)
    (h : l = p ++ x :: s) (h' : l = p' ++ x :: s') : p = p' ∧ s = s' := by
  rw [h, List.nodup_append, List.nodup_cons] at hl
  have hx : x ∉ p := fun hx => hl.2.2 x hx x (by simp) rfl
  have := (List.append_cons_inj_of_notMem hx hl.2.1.1).1 (h.symm.trans h')
  exact ⟨this.1, this.2.2⟩

/-- Only one of the ends of an edge is scanned before the other. -/
theorem scan_order_unique {l p s p' s' : List α} {x y x' y' : α} {e : β} (hl : l.Nodup)
    (h : l = p ++ x :: s) (hy : y ∈ s) (h' : l = p' ++ x' :: s') (hy' : y' ∈ s')
    (he : G.IsLink e x y) (he' : G.IsLink e x' y') : p = p' ∧ x = x' ∧ s = s' ∧ y = y' := by
  rcases he.eq_and_eq_or_eq_and_eq he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨hp, hs⟩ := eq_and_eq_of_append_cons hl h h'
    exact ⟨hp, rfl, hs, rfl⟩
  · exfalso
    obtain ⟨s₁, s₂, rfl⟩ := List.append_of_mem hy
    obtain ⟨-, rfl⟩ := eq_and_eq_of_append_cons (p := p ++ x :: s₁) (s := s₂) hl (by simp [h]) h'
    rw [h, List.nodup_append, List.nodup_cons] at hl
    exact hl.2.1.1 (by simp [hy'])

/-! ### The edges to the nodes scanned before -/

/-- `E⁻(y)`: the edges between `y` and the nodes of `p`. -/
def backEdges (G : Graph α β) (p : List α) (y : α) : Set β := {e | ∃ x ∈ p, G.IsLink e x y}

theorem mem_backEdges {p : List α} {y : α} {e : β} :
    e ∈ backEdges G p y ↔ ∃ x ∈ p, G.IsLink e x y := Iff.rfl

theorem backEdges_subset (p : List α) (y : α) : backEdges G p y ⊆ E(G) :=
  fun _ ⟨_, _, h⟩ => h.edge_mem

theorem IsMultigraph.finite_backEdges (hG : IsMultigraph G) (p : List α) (y : α) :
    (backEdges G p y).Finite := hG.finite_edgeSet.subset (backEdges_subset p y)

theorem backEdges_mono {p p' : List α} (h : p ⊆ p') (y : α) :
    backEdges G p y ⊆ backEdges G p' y := fun _ ⟨x, hx, he⟩ => ⟨x, h hx, he⟩

section BackWeight

variable [AddCommMonoid K] [AddCommMonoid K']

theorem backWeight_eq_sum (hG : IsMultigraph G) (w : β → K) (p : List α) (y : α) :
    backWeight G w p y = ∑ e ∈ (hG.finite_backEdges p y).toFinset, w e :=
  finsum_mem_eq_finite_toFinset_sum _ _

theorem map_backWeight (hG : IsMultigraph G) (f : K →+ K') (w : β → K) (p : List α) (y : α) :
    f (backWeight G w p y) = backWeight G (fun e => f (w e)) p y :=
  f.map_finsum_mem w (hG.finite_backEdges p y)

end BackWeight

/-! ### Scans with other weights -/

section IsScan

variable [AddCommMonoid K] [LE K] [AddCommMonoid K'] [LE K'] {w : β → K} {w' : β → K'}
  {l : List α} {q : β → K}

/-- If `l` is also an order in which each node has the largest label for the weights `w'`, then the
scan with the weights `w` gives one with the weights `w'` that goes through the nodes, and through
the edges between each pair of nodes, in the same order: `es` lists the edges between the ends
`x` and `y` of `e` that are scanned before `e`. -/
theorem IsScan.exists_same_order (hG : IsMultigraph G) (h : IsScan G w l q)
    (hw' : ∀ p x s, l = p ++ x :: s → ∀ y ∈ s, backWeight G w' p y ≤ backWeight G w' p x) :
    ∃ q', IsScan G w' l q' ∧ (∀ e, e ∉ E(G) → q' e = 0) ∧ ∀ e ∈ E(G), ∃ p y, ∃ es : List β,
      (∀ e' ∈ es, e' ∈ E(G)) ∧ q e = backWeight G w p y + (es.map w).sum + w e ∧
        q' e = backWeight G w' p y + (es.map w').sum + w' e := by
  have hES : ∀ x y, ∃ es : List β, ∀ p s, l = p ++ x :: s → y ∈ s → es.Nodup ∧
      (∀ e, e ∈ es ↔ G.IsLink e x y) ∧
        ∀ es₁ e es₂, es = es₁ ++ e :: es₂ → q e = backWeight G w p y + (es₁.map w).sum + w e := by
    intro x y
    by_cases hxy : ∃ p s, l = p ++ x :: s ∧ y ∈ s
    · obtain ⟨p, s, hl, hy⟩ := hxy
      obtain ⟨es, hes⟩ := h.label p x s hl y hy
      refine ⟨es, fun p' s' hl' _ => ?_⟩
      obtain ⟨rfl, rfl⟩ := eq_and_eq_of_append_cons h.nodup hl hl'
      exact hes
    · exact ⟨[], fun p s hl hy => absurd ⟨p, s, hl, hy⟩ hxy⟩
  choose ES hES using hES
  have hq : ∀ e, ∃ v : K', (e ∉ E(G) → v = 0) ∧ ∀ p x s, l = p ++ x :: s → ∀ y ∈ s,
      ∀ es₁ es₂, ES x y = es₁ ++ e :: es₂ → v = backWeight G w' p y + (es₁.map w').sum + w' e := by
    intro e
    by_cases he : ∃ p x s, l = p ++ x :: s ∧ ∃ y ∈ s, ∃ es₁ es₂, ES x y = es₁ ++ e :: es₂
    · obtain ⟨p, x, s, hl, y, hy, es₁, es₂, hes⟩ := he
      obtain ⟨hnd, hmem, -⟩ := hES x y p s hl hy
      have hxy : G.IsLink e x y := (hmem e).1 (by simp [hes])
      refine ⟨backWeight G w' p y + (es₁.map w').sum + w' e, fun he => absurd hxy.edge_mem he,
        fun p' x' s' hl' y' hy' es₁' es₂' hes' => ?_⟩
      have hxy' : G.IsLink e x' y' := ((hES x' y' p' s' hl' hy').2.1 e).1 (by simp [hes'])
      obtain ⟨rfl, rfl, rfl, rfl⟩ := scan_order_unique h.nodup hl hy hl' hy' hxy hxy'
      obtain ⟨rfl, -⟩ := eq_and_eq_of_append_cons hnd hes hes'
      rfl
    · exact ⟨0, fun _ => rfl, fun p x s hl y hy es₁ es₂ hes =>
        absurd ⟨p, x, s, hl, y, hy, es₁, es₂, hes⟩ he⟩
  choose q' hq'0 hq' using hq
  refine ⟨q', ⟨h.nodup, h.mem_iff, hw', fun p x s hl y hy => ?_⟩, hq'0, fun e he => ?_⟩
  · obtain ⟨hnd, hmem, -⟩ := hES x y p s hl hy
    exact ⟨ES x y, hnd, hmem, fun es₁ e es₂ hes => hq' e p x s hl y hy es₁ es₂ hes⟩
  · obtain ⟨p, x, s, y, hl, hy, hxy⟩ := h.exists_isLink hG he
    obtain ⟨-, hmem, hlab⟩ := hES x y p s hl hy
    obtain ⟨es₁, es₂, hes⟩ := List.append_of_mem ((hmem e).2 hxy)
    exact ⟨p, y, es₁, fun e' he' => ((hmem e').1 (by simp [hes, he'])).edge_mem,
      hlab es₁ e es₂ hes, hq' e p x s hl y hy es₁ es₂ hes⟩

/-- A map of the weights that preserves the sums and the order preserves the scans. -/
theorem IsScan.map (hG : IsMultigraph G) (h : IsScan G w l q) (f : K →+ K')
    (hf : ∀ a b, a ≤ b → f a ≤ f b) : IsScan G (fun e => f (w e)) l (fun e => f (q e)) where
  nodup := h.nodup
  mem_iff := h.mem_iff
  largest p x s hl y hy := by
    rw [← map_backWeight hG, ← map_backWeight hG]
    exact hf _ _ (h.largest p x s hl y hy)
  label p x s hl y hy := by
    obtain ⟨es, hnd, hmem, hes⟩ := h.label p x s hl y hy
    refine ⟨es, hnd, hmem, fun es₁ e es₂ he => ?_⟩
    rw [hes es₁ e es₂ he, map_add, map_add, map_backWeight hG, map_list_sum, List.map_map]
    rfl

end IsScan

/-- A scan with weights that are natural numbers gives labels that are natural numbers: they are the
labels of a scan over `ℕ`. -/
theorem IsScan.exists_nat (hG : IsMultigraph G) {w : β → ℕ} {l : List α} {q : β → ℝ}
    (h : IsScan G (fun e => (w e : ℝ)) l q) :
    ∃ q' : β → ℕ, IsScan G w l q' ∧ ∀ e ∈ E(G), q e = q' e ∧ w e ≤ q' e := by
  have hcast : ∀ p y, backWeight G (fun e => (w e : ℝ)) p y = (backWeight G w p y : ℕ) :=
    fun p y => (map_backWeight hG (Nat.castAddMonoidHom ℝ) w p y).symm
  obtain ⟨q', hq', -, hqq'⟩ := h.exists_same_order hG (w' := w) fun p x s hl y hy => by
    have := h.largest p x s hl y hy
    rw [hcast, hcast] at this
    exact_mod_cast this
  refine ⟨q', hq', fun e he => ?_⟩
  obtain ⟨p, y, es, -, hq, hq'⟩ := hqq' e he
  rw [hq, hq', hcast]
  have : (es.map fun e => (w e : ℝ)).sum = ((es.map w).sum : ℕ) := by
    rw [← Nat.coe_castAddMonoidHom, map_list_sum, List.map_map]
    rfl
  rw [this]
  exact ⟨by push_cast; rfl, by omega⟩

end Nagamochi1992
