module

public import Nagamochi1992.Section3.ScanLemmas

/-! # The scan of a graph, node by node

What holds of the labels `r` and `q` when the nodes of a list `p` have been scanned, and how the
scan of one more node changes them. The edges between the node and its neighbours may come in any
order. -/

@[expose] public section

namespace Nagamochi1992

open Graph

variable {α β K : Type*} [DecidableEq α] [DecidableEq β] {G : Graph α β}

/-- The nodes of `p` have been scanned, in this order, with the weights `w`: `r` holds the labels of
the other nodes, and `q` the labels of the edges with an end in `p`. -/
structure PartialScan [AddCommMonoid K] [LE K] (G : Graph α β) (w : β → K) (p : List α) (r : α → K)
    (q : β → K) : Prop where
  nodup : p.Nodup
  subset : ∀ x ∈ p, x ∈ V(G)
  largest : ∀ p₁ x p₂, p = p₁ ++ x :: p₂ → ∀ y ∈ V(G), y ∉ p₁ →
    backWeight G w p₁ y ≤ backWeight G w p₁ x
  r_eq : ∀ y ∈ V(G), y ∉ p → r y = backWeight G w p y
  label : ∀ p₁ x p₂, p = p₁ ++ x :: p₂ → ∀ y ∈ V(G), y ∉ p₁ → y ≠ x → ∃ es : List β, es.Nodup ∧
    (∀ e, e ∈ es ↔ G.IsLink e x y) ∧
      ∀ es₁ e es₂, es = es₁ ++ e :: es₂ → q e = backWeight G w p₁ y + (es₁.map w).sum + w e

/-- The scan of the pairs `(e, y)` of a list, each an edge with its other end: if `y` is not marked
in `done`, then `r(y)` grows by `w(e)`, and `q(e)` becomes the new value of `r(y)`. -/
def scanPairs [Add K] (w : β → K) (done : α → Prop) [DecidablePred done] (L : List (β × α))
    (l : (α → K) × (β → K)) : (α → K) × (β → K) :=
  L.foldl (fun l p => if done p.2 then l else
    (Function.update l.1 p.2 (l.1 p.2 + w p.1), Function.update l.2 p.1 (l.1 p.2 + w p.1))) l

omit [DecidableEq α] [DecidableEq β] in
theorem partialScan_nil [AddCommMonoid K] [LE K] {w : β → K} {r : α → K} {q : β → K}
    (hr : ∀ y ∈ V(G), r y = 0) : PartialScan G w [] r q where
  nodup := List.nodup_nil
  subset := by simp
  largest p₁ x p₂ hp := by simp at hp
  r_eq y hy _ := by rw [hr y hy, backWeight_nil]
  label p₁ x p₂ hp := by simp at hp

section ScanPairs

variable [AddCommMonoid K] {w : β → K} {done : α → Prop} [DecidablePred done] {L : List (β × α)}
  {r : α → K} {q : β → K} {e : β} {y : α}

theorem scanPairs_cons_of_done {a : β × α} (h : done a.2) :
    scanPairs w done (a :: L) (r, q) = scanPairs w done L (r, q) := by
  simp [scanPairs, h]

theorem scanPairs_cons_of_not_done {a : β × α} (h : ¬ done a.2) :
    scanPairs w done (a :: L) (r, q) = scanPairs w done L
      (Function.update r a.2 (r a.2 + w a.1), Function.update q a.1 (r a.2 + w a.1)) := by
  simp [scanPairs, h]

/-- The label `r(y)` of a node that is not marked grows by the weights of the edges of the list
with the end `y`. -/
theorem scanPairs_fst (hy : ¬ done y) :
    (scanPairs w done L (r, q)).1 y =
      r y + (((L.filter fun a => a.2 = y).map Prod.fst).map w).sum := by
  induction L generalizing r q with
  | nil => simp [scanPairs]
  | cons a L ih =>
    by_cases ha : done a.2
    · have hay : a.2 ≠ y := fun h => hy (h ▸ ha)
      rw [scanPairs_cons_of_done ha, ih, List.filter_cons_of_neg (by simpa using hay)]
    · rw [scanPairs_cons_of_not_done ha, ih]
      by_cases hay : a.2 = y
      · subst hay
        simp [add_assoc]
      · rw [List.filter_cons_of_neg (by simpa using hay), Function.update_of_ne (Ne.symm hay)]

/-- The label `q(e)` does not change when the list has `e` with marked ends only. -/
theorem scanPairs_snd_of_done (he : ∀ a ∈ L, a.1 = e → done a.2) :
    (scanPairs w done L (r, q)).2 e = q e := by
  induction L generalizing r q with
  | nil => rfl
  | cons a L ih =>
    have hL : ∀ b ∈ L, b.1 = e → done b.2 := fun b hb => he b (List.mem_cons_of_mem a hb)
    by_cases ha : done a.2
    · rw [scanPairs_cons_of_done ha, ih hL]
    · have hae : e ≠ a.1 := fun h => ha (he a List.mem_cons_self h.symm)
      rw [scanPairs_cons_of_not_done ha, ih hL, Function.update_of_ne hae]

/-- The labels of the edges with an end `y` that is not marked are the partial sums of their weights
in the order of the list, started from `r(y)`. -/
theorem scanPairs_snd (hL : (L.map Prod.fst).Nodup) (hy : ¬ done y) {es₁ es₂ : List β}
    (h : (L.filter fun a => a.2 = y).map Prod.fst = es₁ ++ e :: es₂) :
    (scanPairs w done L (r, q)).2 e = r y + (es₁.map w).sum + w e := by
  induction L generalizing r q es₁ with
  | nil => simp at h
  | cons a L ih =>
    rw [List.map_cons, List.nodup_cons] at hL
    by_cases hay : a.2 = y
    · subst hay
      rw [List.filter_cons_of_pos (by simp), List.map_cons] at h
      rw [scanPairs_cons_of_not_done hy]
      rcases es₁ with _ | ⟨e₁, es₁⟩
      · obtain ⟨rfl, -⟩ := List.cons.inj h
        rw [scanPairs_snd_of_done fun b hb hba =>
          absurd (List.mem_map.2 ⟨b, hb, hba⟩) hL.1]
        simp
      · obtain ⟨rfl, h'⟩ := List.cons.inj h
        rw [ih hL.2 h']
        simp [add_assoc]
    · rw [List.filter_cons_of_neg (by simpa using hay)] at h
      by_cases ha : done a.2
      · rw [scanPairs_cons_of_done ha, ih hL.2 h]
      · rw [scanPairs_cons_of_not_done ha, ih hL.2 h, Function.update_of_ne (Ne.symm hay)]

end ScanPairs

omit [DecidableEq β] in
/-- The edges between `x` and `y`, in the order of a list of the edges of `x` with their other
ends. -/
theorem nodup_and_mem_filter_pairs {L : List (β × α)} {x : α} (hL : (L.map Prod.fst).Nodup)
    (hmem : ∀ e y, (e, y) ∈ L ↔ G.IsLink e x y) (y : α) :
    ((L.filter fun a => a.2 = y).map Prod.fst).Nodup ∧
      ∀ e, e ∈ (L.filter fun a => a.2 = y).map Prod.fst ↔ G.IsLink e x y := by
  refine ⟨hL.sublist (List.filter_sublist.map _), fun e => ?_⟩
  rw [← hmem]
  simp

/-- The scan of a node `x` of largest label, whose incident edges are listed by `L` in any order. -/
theorem PartialScan.append [AddCommMonoid K] [LinearOrder K] (hG : IsMultigraph G) {w : β → K}
    {p : List α} {r : α → K} {q : β → K} (h : PartialScan G w p r q) {x : α} (hx : x ∈ V(G))
    (hxp : x ∉ p) (hmax : ∀ y ∈ V(G), y ∉ p → r y ≤ r x) {L : List (β × α)}
    (hL : (L.map Prod.fst).Nodup) (hmem : ∀ e y, (e, y) ∈ L ↔ G.IsLink e x y)
    {done : α → Prop} [DecidablePred done] (hdone : ∀ y ∈ V(G), done y ↔ y ∈ p ∨ y = x) :
    PartialScan G w (p ++ [x]) (scanPairs w done L (r, q)).1 (scanPairs w done L (r, q)).2 := by
  have hnot : ∀ y ∈ V(G), y ∉ p → y ≠ x → ¬ done y := fun y hy hyp hyx => by
    rw [hdone y hy]
    exact not_or.2 ⟨hyp, hyx⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact List.nodup_append.2 ⟨h.nodup, List.nodup_singleton x, fun a ha b hb hab =>
      hxp (List.mem_singleton.1 hb ▸ hab ▸ ha)⟩
  · intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact h.subset y hy
    · exact List.mem_singleton.1 hy ▸ hx
  · intro p₁ z p₂ hp y hy hyp
    obtain ⟨rfl, rfl, -⟩ | ⟨t, hp, -⟩ := List.append_singleton_eq_append_cons hp
    · rw [← h.r_eq y hy hyp, ← h.r_eq x hx hxp]
      exact hmax y hy hyp
    · exact h.largest p₁ z t hp y hy hyp
  · intro y hy hyp
    rw [List.mem_append, List.mem_singleton, not_or] at hyp
    obtain ⟨hnd, hes⟩ := nodup_and_mem_filter_pairs hL hmem y
    rw [scanPairs_fst (hnot y hy hyp.1 hyp.2), h.r_eq y hy hyp.1,
      backWeight_append_singleton hG hxp, finsum_mem_isLink_eq_sum hnd hes]
  · intro p₁ z p₂ hp y hy hyp hyz
    obtain ⟨rfl, rfl, -⟩ | ⟨t, hp, -⟩ := List.append_singleton_eq_append_cons hp
    · obtain ⟨hnd, hes⟩ := nodup_and_mem_filter_pairs hL hmem y
      refine ⟨_, hnd, hes, fun es₁ e es₂ he => ?_⟩
      rw [scanPairs_snd hL (hnot y hy hyp hyz) he, h.r_eq y hy hyp]
    · obtain ⟨es, hnd, hes, hlab⟩ := h.label p₁ z t hp y hy hyp hyz
      refine ⟨es, hnd, hes, fun es₁ e es₂ he => ?_⟩
      have hzy : G.IsLink e z y := (hes e).1 (by simp [he])
      have hzp : z ∈ p := by simp [hp]
      rw [scanPairs_snd_of_done, hlab es₁ e es₂ he]
      rintro ⟨e', y'⟩ ha rfl
      have hxy' := (hmem _ _).1 ha
      rcases hzy.eq_and_eq_or_eq_and_eq hxy' with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact absurd hzp hxp
      · exact (hdone z hzy.left_mem).2 (.inl hzp)

omit [DecidableEq α] [DecidableEq β] in
/-- When all the nodes are scanned, the labels are those of a scan. -/
theorem PartialScan.isScan [AddCommMonoid K] [LE K] {w : β → K} {p : List α} {r : α → K}
    {q : β → K} (h : PartialScan G w p r q) (hp : ∀ x ∈ V(G), x ∈ p) : IsScan G w p q := by
  have hnew : ∀ p₁ x s, p = p₁ ++ x :: s → ∀ y ∈ s, y ∈ V(G) ∧ y ∉ p₁ ∧ y ≠ x := by
    rintro p₁ x s rfl y hy
    obtain ⟨-, hnd, hdisj⟩ := List.nodup_append.1 h.nodup
    refine ⟨h.subset y (by simp [hy]), fun hyp => hdisj y hyp y (by simp [hy]) rfl, ?_⟩
    rintro rfl
    exact (List.nodup_cons.1 hnd).1 hy
  refine ⟨h.nodup, fun v => ⟨h.subset v, hp v⟩, fun p₁ x s hs y hy => ?_, fun p₁ x s hs y hy => ?_⟩
  · obtain ⟨hyV, hyp, -⟩ := hnew p₁ x s hs y hy
    exact h.largest p₁ x s hs y hyV hyp
  · obtain ⟨hyV, hyp, hyx⟩ := hnew p₁ x s hs y hy
    exact h.label p₁ x s hs y hyV hyp hyx

end Nagamochi1992
