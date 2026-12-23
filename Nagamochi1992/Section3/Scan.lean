module

public import Nagamochi1992.Section3.Partition

/-! # The outputs of FOREST and CAPFOREST

Both procedures scan the nodes in an order in which each node has the largest total weight of edges
to the nodes before it, and give to the edges between two nodes the partial sums of the weights.
`IsScan` says this of an order and of labels, with weights in any ordered additive monoid: `ℕ`
and the weights `1` for FOREST, `ℝ` and the capacities for CAPFOREST.

The two procedures are instances of the runs `ScanRun`, whose labels are in an ordered additive
monoid, and which can go through the unscanned edges of a node in any order that a given condition
allows: the grouped orders `IsScanOrder` of lines 6 and 7, or all the orders `IsEdgeOrder`. A run
with any order gives an `IsScan`, and an `IsScan` comes from a run with grouped orders. -/

@[expose] public section

namespace Nagamochi1992

open Graph

variable {α β K : Type*} {G : Graph α β}

/-- The total weight of the edges between `y` and the nodes of `p`: the label `r(y)` when the nodes
of `p` are scanned. -/
noncomputable def backWeight [AddCommMonoid K] (G : Graph α β) (w : β → K) (p : List α) (y : α) :
    K :=
  ∑ᶠ e ∈ {e | ∃ x ∈ p, G.IsLink e x y}, w e

/-- `l` is an order of the nodes and `q` a labelling of the edges that a scan of `G` with the
weights `w` can produce. -/
structure IsScan [AddCommMonoid K] [LE K] (G : Graph α β) (w : β → K) (l : List α) (q : β → K) :
    Prop where
  nodup : l.Nodup
  mem_iff : ∀ v, v ∈ l ↔ v ∈ V(G)
  largest : ∀ p x s, l = p ++ x :: s → ∀ y ∈ s, backWeight G w p y ≤ backWeight G w p x
  label : ∀ p x s, l = p ++ x :: s → ∀ y ∈ s, ∃ es : List β, es.Nodup ∧
    (∀ e, e ∈ es ↔ G.IsLink e x y) ∧
      ∀ es₁ e es₂, es = es₁ ++ e :: es₂ → q e = backWeight G w p y + (es₁.map w).sum + w e

/-! ### The weight of the edges to the nodes before -/

section BackWeight

variable [AddCommMonoid K] {w w' : β → K} {p : List α} {x y : α}

@[simp]
theorem backWeight_nil : backWeight G w [] y = 0 := by simp [backWeight]

/-- `backWeight` depends on the weights of the edges of `G` only. -/
theorem backWeight_congr (hw : ∀ e ∈ E(G), w e = w' e) (p : List α) (y : α) :
    backWeight G w p y = backWeight G w' p y := by
  refine finsum_mem_congr rfl fun e he => hw e ?_
  simp only [Set.mem_ofPred_eq] at he
  obtain ⟨x, -, he⟩ := he
  exact he.edge_mem

theorem finite_setOf_isLink_mem (hG : IsMultigraph G) (p : List α) (y : α) :
    {e | ∃ x ∈ p, G.IsLink e x y}.Finite :=
  hG.finite_edgeSet.subset fun _ ⟨_, _, he⟩ => he.edge_mem

theorem finite_setOf_isLink (hG : IsMultigraph G) (x y : α) : {e | G.IsLink e x y}.Finite :=
  hG.finite_edgeSet.subset fun _ he => IsLink.edge_mem he

/-- The recursion of `backWeight`: scanning `x` adds the weight of the edges between `x` and `y`. -/
theorem backWeight_append_singleton (hG : IsMultigraph G) (hx : x ∉ p) :
    backWeight G w (p ++ [x]) y = backWeight G w p y + ∑ᶠ e ∈ {e | G.IsLink e x y}, w e := by
  have hU : {e | ∃ z ∈ p ++ [x], G.IsLink e z y} =
      {e | ∃ z ∈ p, G.IsLink e z y} ∪ {e | G.IsLink e x y} := by
    ext e
    simp only [List.mem_append, List.mem_singleton, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨z, hz | rfl, he⟩
      exacts [.inl ⟨z, hz, he⟩, .inr he]
    · rintro (⟨z, hz, he⟩ | he)
      exacts [⟨z, .inl hz, he⟩, ⟨x, .inr rfl, he⟩]
  rw [backWeight, hU, finsum_mem_union _ (finite_setOf_isLink_mem hG p y)
    (finite_setOf_isLink hG x y), backWeight]
  refine Set.disjoint_left.2 fun e he he' => ?_
  simp only [Set.mem_ofPred_eq] at he he'
  obtain ⟨z, hz, he⟩ := he
  exact hx (he.left_unique he' ▸ hz)

/-- The weight of the edges between `x` and `y` is the sum of the weights along any list of them. -/
theorem finsum_mem_isLink_eq_sum {es : List β} (hes : es.Nodup)
    (hmem : ∀ e, e ∈ es ↔ G.IsLink e x y) :
    ∑ᶠ e ∈ {e | G.IsLink e x y}, w e = (es.map w).sum := by
  classical
  have : {e | G.IsLink e x y} = ↑es.toFinset := by
    ext e; simp [hmem]
  rw [this, finsum_mem_coe_finset, List.sum_toFinset _ hes]

/-- For the weights `1`, `backWeight` is the number of edges between `y` and the nodes of `p`. -/
theorem backWeight_one (hG : IsMultigraph G) (p : List α) (y : α) :
    backWeight G (fun _ => 1 : β → ℕ) p y = {e | ∃ x ∈ p, G.IsLink e x y}.ncard := by
  have hfin := finite_setOf_isLink_mem hG p y
  rw [backWeight, finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_const, smul_eq_mul, mul_one,
    Set.ncard_eq_toFinset_card _ hfin]

end BackWeight

/-! ### The runs of a procedure of scanning -/

section Runs

/-- The variables of a scan: the scanned nodes and edges, and the labels `r` and `q`. -/
structure ScanState (α β K : Type*) where
  nodes : Set α
  edges : Set β
  r : α → K
  q : β → K

open scoped Classical in
/-- `q(e) := r(y) + w(e)`, `r(y) := r(y) + w(e)`, `e` is scanned. -/
noncomputable def ScanState.scan [Add K] (w : β → K) (s : ScanState α β K) (y : α) (e : β) :
    ScanState α β K where
  nodes := s.nodes
  edges := insert e s.edges
  r := Function.update s.r y (s.r y + w e)
  q := Function.update s.q e (s.r y + w e)

/-- The state after the scan of the edges of `o`, each given with its end that gets a new label. -/
noncomputable def ScanState.scanList [Add K] (w : β → K) (s : ScanState α β K)
    (o : List (α × β)) : ScanState α β K :=
  o.foldl (fun s p => s.scan w p.1 p.2) s

/-- `o` lists, each once, the edges of `x` outside `S`, each with its other end. -/
structure IsEdgeOrder (G : Graph α β) (S : Set β) (x : α) (o : List (α × β)) : Prop where
  nodup : o.Nodup
  mem_iff : ∀ p, p ∈ o ↔ p.2 ∉ S ∧ G.IsLink p.2 x p.1

/-- The list of the edges, each with its other end, that a list of nodes with lists of edges
gives. -/
def flatOrder (o : List (α × List β)) : List (α × β) :=
  o.flatMap fun p => p.2.map fun e => (p.1, e)

/-- `o` lists the edges of `x` outside `S` as in lines 6 and 7: other end by other end. -/
def IsGroupedOrder (G : Graph α β) (S : Set β) (x : α) (o : List (α × β)) : Prop :=
  ∃ o', IsScanOrder G S x o' ∧ o = flatOrder o'

/-- The runs of a scan with the weights `w`: `ScanRun G w Order l s` when the iterations can scan
the nodes of `l`, in this order, and leave the variables in the state `s`. The edges of the scanned
node are taken in any order that satisfies `Order`. -/
inductive ScanRun [AddCommMonoid K] [LE K] (G : Graph α β) (w : β → K)
    (Order : Set β → α → List (α × β) → Prop) : List α → ScanState α β K → Prop
  | start : ScanRun G w Order [] ⟨∅, ∅, fun _ => 0, fun _ => 0⟩
  | iteration {l : List α} {s : ScanState α β K} {x : α} {o : List (α × β)}
      (before : ScanRun G w Order l s) (mem : x ∈ V(G)) (unscanned : x ∉ s.nodes)
      (largest : ∀ y ∈ V(G), y ∉ s.nodes → s.r y ≤ s.r x) (order : Order s.edges x o) :
      ScanRun G w Order (l ++ [x]) { s.scanList w o with nodes := insert x s.nodes }

theorem ScanRun.mono [AddCommMonoid K] [LE K] {w : β → K}
    {P Q : Set β → α → List (α × β) → Prop} (hPQ : ∀ S x o, P S x o → Q S x o) {l : List α}
    {s : ScanState α β K} (h : ScanRun G w P l s) : ScanRun G w Q l s := by
  induction h with
  | start => exact .start
  | iteration _ mem unscanned largest order ih =>
    exact .iteration ih mem unscanned largest (hPQ _ _ _ order)

/-! ### The scan of a list of edges -/

section ScanList

variable [AddCommMonoid K] {w : β → K} {s : ScanState α β K} {o : List (α × β)} {y : α} {e : β}

theorem ScanState.edges_scanList :
    (s.scanList w o).edges = s.edges ∪ {e | e ∈ o.map Prod.snd} := by
  induction o generalizing s with
  | nil => simp [scanList]
  | cons p o ih =>
    rw [show s.scanList w (p :: o) = (s.scan w p.1 p.2).scanList w o from rfl, ih]
    ext e
    simp only [scan, Set.mem_union, Set.mem_insert_iff, List.map_cons, List.mem_cons,
      Set.mem_ofPred_eq]
    tauto

open scoped Classical in
theorem ScanState.r_scanList :
    (s.scanList w o).r y =
      s.r y + (((o.filter fun p => p.1 = y).map Prod.snd).map w).sum := by
  induction o generalizing s with
  | nil => simp [scanList]
  | cons p o ih =>
    rw [show s.scanList w (p :: o) = (s.scan w p.1 p.2).scanList w o from rfl, ih]
    by_cases h : p.1 = y
    · subst h
      simp [scan, add_assoc]
    · simp [scan, h, Function.update_of_ne (Ne.symm h)]

open scoped Classical in
theorem ScanState.q_scanList_of_notMem (he : e ∉ o.map Prod.snd) :
    (s.scanList w o).q e = s.q e := by
  induction o generalizing s with
  | nil => rfl
  | cons p o ih =>
    rw [List.map_cons, List.mem_cons, not_or] at he
    rw [show s.scanList w (p :: o) = (s.scan w p.1 p.2).scanList w o from rfl, ih he.2]
    simp [scan, Function.update_of_ne he.1]

open scoped Classical in
/-- The label that `e` gets: the label of `y` at the start, and the weights of the edges with the
end `y` up to `e`. -/
theorem ScanState.q_scanList (ho : (o.map Prod.snd).Nodup) {es₁ es₂ : List β}
    (h : (o.filter fun p => p.1 = y).map Prod.snd = es₁ ++ e :: es₂) :
    (s.scanList w o).q e = s.r y + (es₁.map w).sum + w e := by
  induction o generalizing s es₁ with
  | nil => simp at h
  | cons p o ih =>
    rw [List.map_cons, List.nodup_cons] at ho
    rw [show s.scanList w (p :: o) = (s.scan w p.1 p.2).scanList w o from rfl]
    by_cases hp : p.1 = y
    · subst hp
      rw [List.filter_cons_of_pos (by simp), List.map_cons] at h
      cases es₁ with
      | nil =>
        rw [List.nil_append, List.cons.injEq] at h
        rw [← h.1, q_scanList_of_notMem ho.1]
        simp [scan]
      | cons f es₁ =>
        rw [List.cons_append, List.cons.injEq] at h
        rw [ih ho.2 h.2, ← h.1]
        simp [scan, add_assoc]
    · rw [List.filter_cons_of_neg (by simpa using hp)] at h
      rw [ih ho.2 h]
      simp [scan, Function.update_of_ne (Ne.symm hp)]

end ScanList

/-! ### Orders of the edges -/

section Orders

variable {S : Set β} {x y : α} {e : β} {o : List (α × β)} {o' : List (α × List β)}

theorem mem_flatOrder {p : α × β} : p ∈ flatOrder o' ↔ ∃ es, (p.1, es) ∈ o' ∧ p.2 ∈ es := by
  simp only [flatOrder, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨y, es⟩, h, e, he, rfl⟩
    exact ⟨es, h, he⟩
  · rintro ⟨es, h, he⟩
    exact ⟨_, h, _, he, rfl⟩

theorem IsEdgeOrder.nodup_edges (h : IsEdgeOrder G S x o) : (o.map Prod.snd).Nodup := by
  refine (List.nodup_map_iff_inj_on h.nodup).2 fun p hp p' hp' hpp' => ?_
  exact Prod.ext (((h.mem_iff p).1 hp).2.right_unique (hpp' ▸ ((h.mem_iff p').1 hp').2)) hpp'

/-- Going through the edges other end by other end is an order of the edges. -/
theorem IsGroupedOrder.isEdgeOrder (h : IsGroupedOrder G S x o) : IsEdgeOrder G S x o := by
  obtain ⟨o', h, rfl⟩ := h
  constructor
  · rw [flatOrder, List.nodup_flatMap]
    refine ⟨fun p hp => (h.nodup_edges p hp).map fun _ _ h => (Prod.ext_iff.1 h).2, ?_⟩
    refine (List.pairwise_map.1 h.nodup_nodes).imp fun {p p'} hpp' => ?_
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro _ ⟨e, -, rfl⟩ ⟨e', -, he⟩
    exact hpp' (Prod.ext_iff.1 he).1.symm
  · intro p
    rw [mem_flatOrder]
    constructor
    · rintro ⟨es, hes, hp⟩
      exact (h.mem_edges _ hes _).1 hp
    · intro hp
      obtain ⟨⟨y, es⟩, hes, hy⟩ := List.mem_map.1 ((h.mem_nodes p.1).2 ⟨p.2, hp⟩)
      obtain rfl : y = p.1 := hy
      exact ⟨es, hes, (h.mem_edges _ hes _).2 hp⟩

open scoped Classical in
/-- The edges with the other end `y`, in a list given node by node. -/
theorem filter_flatOrder_map (ys : List α) (hys : ys.Nodup) (es : α → List β) (hy : y ∈ ys) :
    ((flatOrder (ys.map fun y => (y, es y))).filter fun p => p.1 = y).map Prod.snd = es y := by
  induction ys with
  | nil => simp at hy
  | cons z ys ih =>
    rw [List.nodup_cons] at hys
    have hz : ∀ z y, (((es z).map fun e => (z, e)).filter fun p => p.1 = y) =
        if z = y then (es z).map fun e => (z, e) else [] := by
      intro z y
      split_ifs with h
      · simp [h]
      · simp [h]
    have hcons : flatOrder ((z :: ys).map fun y => (y, es y)) =
        ((es z).map fun e => (z, e)) ++ flatOrder (ys.map fun y => (y, es y)) := by
      simp [flatOrder]
    rw [hcons, List.filter_append, List.map_append, hz]
    by_cases h : z = y
    · subst h
      have : (flatOrder (ys.map fun y => (y, es y))).filter (fun p => p.1 = z) = [] := by
        rw [List.filter_eq_nil_iff]
        rintro p hp hpz
        obtain ⟨es', hes', -⟩ := mem_flatOrder.1 hp
        obtain ⟨u, hu, hu'⟩ := List.mem_map.1 hes'
        rw [Prod.ext_iff] at hu'
        have hpz' : p.1 = z := by simpa using hpz
        exact hys.1 (hpz' ▸ hu'.1 ▸ hu)
      simp [this, Function.comp_def]
    · rw [ite_eq_right h, List.map_nil, List.nil_append]
      exact ih hys.2 ((List.mem_cons.1 hy).resolve_left (Ne.symm h))

/-- Any choice of lists of the edges between `x` and its neighbours gives a grouped order. -/
theorem exists_isScanOrder_map (hG : IsMultigraph G) (S : Set β) (x : α) (es : α → List β)
    (hes : ∀ y, (∃ e, e ∉ S ∧ G.IsLink e x y) →
      (es y).Nodup ∧ ∀ e, e ∈ es y ↔ e ∉ S ∧ G.IsLink e x y) :
    ∃ ys : List α, ys.Nodup ∧ (∀ y, y ∈ ys ↔ ∃ e, e ∉ S ∧ G.IsLink e x y) ∧
      IsScanOrder G S x (ys.map fun y => (y, es y)) := by
  have hfin : {y | ∃ e, e ∉ S ∧ G.IsLink e x y}.Finite :=
    hG.finite_vertexSet.subset fun y ⟨_, _, he⟩ => he.right_mem
  have hmem : ∀ y, y ∈ hfin.toFinset.toList ↔ ∃ e, e ∉ S ∧ G.IsLink e x y := by simp
  refine ⟨hfin.toFinset.toList, Finset.nodup_toList _, hmem, ?_⟩
  have hfst : (hfin.toFinset.toList.map fun y => (y, es y)).map Prod.fst =
      hfin.toFinset.toList := by simp [Function.comp_def]
  constructor
  · rw [hfst]
    exact Finset.nodup_toList _
  · rw [hfst]
    exact hmem
  · intro p hp
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hp
    exact (hes y ((hmem y).1 hy)).1
  · intro p hp
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hp
    exact (hes y ((hmem y).1 hy)).2

/-- Lines 6 and 7 can go through the unscanned edges of any node. -/
theorem exists_isScanOrder (hG : IsMultigraph G) (S : Set β) (x : α) :
    ∃ o, IsScanOrder G S x o := by
  have hfin : ∀ y, {e | e ∉ S ∧ G.IsLink e x y}.Finite := fun y =>
    hG.finite_edgeSet.subset fun e he => he.2.edge_mem
  obtain ⟨ys, -, -, h⟩ := exists_isScanOrder_map hG S x (fun y => (hfin y).toFinset.toList)
    fun y _ => ⟨Finset.nodup_toList _, by simp⟩
  exact ⟨_, h⟩

end Orders

/-! ### What a run computes -/

section Invariant

/-- The state of the variables after the scan of the nodes of `l`. -/
structure IsRunState [AddCommMonoid K] [LE K] (G : Graph α β) (w : β → K) (l : List α)
    (s : ScanState α β K) : Prop where
  nodup : l.Nodup
  mem_vertexSet : ∀ v ∈ l, v ∈ V(G)
  mem_nodes : ∀ v, v ∈ s.nodes ↔ v ∈ l
  mem_edges : ∀ e, e ∈ s.edges ↔ ∃ x ∈ l, ∃ y, G.IsLink e x y
  r_eq : ∀ y, y ∉ l → s.r y = backWeight G w l y
  q_eq_zero : ∀ e, e ∉ s.edges → s.q e = 0
  largest : ∀ p x t, l = p ++ x :: t → ∀ y ∈ V(G), y ∉ p → backWeight G w p y ≤ backWeight G w p x
  label : ∀ p x t, l = p ++ x :: t → ∀ y, y ∉ p → y ≠ x → ∃ es : List β, es.Nodup ∧
    (∀ e, e ∈ es ↔ G.IsLink e x y) ∧
      ∀ es₁ e es₂, es = es₁ ++ e :: es₂ → s.q e = backWeight G w p y + (es₁.map w).sum + w e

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

variable [AddCommMonoid K] [LE K] {w : β → K} {l : List α} {s : ScanState α β K}

/-- An edge between nodes that are not scanned is not scanned. -/
theorem IsRunState.notMem_edges (h : IsRunState G w l s) {e : β} {x y : α}
    (he : G.IsLink e x y) (hx : x ∉ l) (hy : y ∉ l) : e ∉ s.edges := by
  rw [h.mem_edges]
  rintro ⟨x', hx', y', he'⟩
  rcases he'.left_eq_or_eq he with rfl | rfl
  exacts [hx hx', hy hx']

open scoped Classical in
/-- One iteration: the scan of the edges of a node of largest label. -/
theorem IsRunState.iteration (hG : IsMultigraph G) (h : IsRunState G w l s) {x : α}
    {o : List (α × β)} (hx : x ∈ V(G)) (hxs : x ∉ s.nodes)
    (hmax : ∀ y ∈ V(G), y ∉ s.nodes → s.r y ≤ s.r x) (ho : IsEdgeOrder G s.edges x o) :
    IsRunState G w (l ++ [x]) { s.scanList w o with nodes := insert x s.nodes } := by
  have hxl : x ∉ l := fun hxl => hxs ((h.mem_nodes x).2 hxl)
  have hes : ∀ y, y ∉ l → y ≠ x → ∀ e,
      e ∈ (o.filter fun p => p.1 = y).map Prod.snd ↔ G.IsLink e x y := by
    intro y hy hyx e
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨p, ⟨hp, rfl⟩, rfl⟩
      exact ((ho.mem_iff p).1 hp).2
    · exact fun he => ⟨(y, e), ⟨(ho.mem_iff _).2 ⟨h.notMem_edges he hxl hy, he⟩, rfl⟩, rfl⟩
  have hnodup : ∀ y, ((o.filter fun p => p.1 = y).map Prod.snd).Nodup := fun y =>
    ho.nodup_edges.sublist (List.filter_sublist.map _)
  have hmem : ∀ e, e ∈ o.map Prod.snd ↔ e ∉ s.edges ∧ ∃ y, G.IsLink e x y := by
    intro e
    rw [List.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨((ho.mem_iff p).1 hp).1, _, ((ho.mem_iff p).1 hp).2⟩
    · rintro ⟨he, y, hy⟩
      exact ⟨(y, e), (ho.mem_iff _).2 ⟨he, hy⟩, rfl⟩
  constructor
  · refine List.nodup_append.2 ⟨h.nodup, by simp, ?_⟩
    simpa using fun a ha (hax : a = x) => hxl (hax ▸ ha)
  · intro v hv
    rcases List.mem_append.1 hv with hv | hv
    exacts [h.mem_vertexSet v hv, List.mem_singleton.1 hv ▸ hx]
  · intro v
    simp only [Set.mem_insert_iff, h.mem_nodes, List.mem_append, List.mem_singleton, or_comm]
  · intro e
    simp only [ScanState.edges_scanList, Set.mem_union, Set.mem_ofPred_eq, hmem, h.mem_edges,
      List.mem_append, List.mem_singleton]
    constructor
    · rintro (⟨z, hz, he⟩ | ⟨-, he⟩)
      exacts [⟨z, .inl hz, he⟩, ⟨x, .inr rfl, he⟩]
    · rintro ⟨z, hz | rfl, he⟩
      · exact .inl ⟨z, hz, he⟩
      · by_cases hes : ∃ z ∈ l, ∃ y, G.IsLink e z y
        exacts [.inl hes, .inr ⟨hes, he⟩]
  · intro y hy
    simp only [List.mem_append, List.mem_singleton, not_or] at hy
    simp only [ScanState.r_scanList, h.r_eq y hy.1, backWeight_append_singleton hG hxl,
      finsum_mem_isLink_eq_sum (hnodup y) (hes y hy.1 hy.2)]
  · intro e he
    simp only [ScanState.edges_scanList, Set.mem_union, Set.mem_ofPred_eq, not_or] at he
    exact (ScanState.q_scanList_of_notMem he.2).trans (h.q_eq_zero e he.1)
  · intro p z t hl y hy hyp
    rcases append_singleton_eq_append_cons hl with ⟨rfl, rfl, -⟩ | ⟨t', hl, -⟩
    · rw [← h.r_eq y hyp, ← h.r_eq x hxl]
      exact hmax y hy fun hys => hyp ((h.mem_nodes y).1 hys)
    · exact h.largest p z t' hl y hy hyp
  · intro p z t hl y hyp hyz
    rcases append_singleton_eq_append_cons hl with ⟨rfl, rfl, -⟩ | ⟨t', hl, -⟩
    · refine ⟨_, hnodup y, hes y hyp hyz, fun es₁ e es₂ he => ?_⟩
      rw [← h.r_eq y hyp]
      exact ScanState.q_scanList ho.nodup_edges he
    · obtain ⟨es, hnd, hmem', hq⟩ := h.label p z t' hl y hyp hyz
      refine ⟨es, hnd, hmem', fun es₁ e es₂ he => ?_⟩
      rw [← hq es₁ e es₂ he]
      refine ScanState.q_scanList_of_notMem fun heo => ((hmem e).1 heo).1 ?_
      refine (h.mem_edges e).2 ⟨z, by simp [hl], y, (hmem' e).1 (by simp [he])⟩

/-- The variables after any run. -/
theorem ScanRun.isRunState (hG : IsMultigraph G) (h : ScanRun G w (IsEdgeOrder G) l s) :
    IsRunState G w l s := by
  induction h with
  | start => constructor <;> simp
  | iteration _ mem unscanned largest order ih =>
    exact ih.iteration hG mem unscanned largest order

/-- A run that scans every node gives an `IsScan`. -/
theorem ScanRun.isScan (hG : IsMultigraph G) (h : ScanRun G w (IsEdgeOrder G) l s)
    (hs : V(G) ⊆ s.nodes) : IsScan G w l s.q := by
  have h := h.isRunState hG
  have hsub : ∀ p x t, l = p ++ x :: t → ∀ y ∈ t, y ∈ V(G) ∧ y ∉ p ∧ y ≠ x := by
    rintro p x t rfl y hy
    have hnd := h.nodup
    rw [List.nodup_append] at hnd
    refine ⟨h.mem_vertexSet y (by simp [hy]), fun hyp => hnd.2.2 y hyp y (by simp [hy]) rfl, ?_⟩
    rintro rfl
    exact (List.nodup_cons.1 hnd.2.1).1 hy
  refine ⟨h.nodup, fun v => ⟨h.mem_vertexSet v, fun hv => (h.mem_nodes v).1 (hs hv)⟩, ?_, ?_⟩
  · intro p x t hl y hy
    obtain ⟨hyV, hyp, -⟩ := hsub p x t hl y hy
    exact h.largest p x t hl y hyV hyp
  · intro p x t hl y hy
    obtain ⟨-, hyp, hyx⟩ := hsub p x t hl y hy
    exact h.label p x t hl y hyp hyx

/-- When every node is scanned, so is every edge. -/
theorem IsRunState.edges_eq (h : IsRunState G w l s) (hs : V(G) ⊆ s.nodes) :
    s.edges = E(G) := by
  ext e
  rw [h.mem_edges]
  constructor
  · rintro ⟨_, _, _, he⟩
    exact he.edge_mem
  · intro he
    obtain ⟨x, y, he⟩ := exists_isLink_of_mem_edgeSet he
    exact ⟨x, (h.mem_nodes x).1 (hs he.left_mem), y, he⟩

end Invariant

/-! ### Building runs -/

section Build

/-- Every `IsScan` comes from a run that goes through the edges as in lines 6 and 7. -/
theorem IsScan.exists_scanRun [AddCommMonoid K] [Preorder K] (hG : IsMultigraph G) {w : β → K}
    {l : List α} {q : β → K} (h : IsScan G w l q) :
    ∃ s, ScanRun G w (IsGroupedOrder G) l s ∧ V(G) ⊆ s.nodes ∧ ∀ e ∈ E(G), s.q e = q e := by
  classical
  have key : ∀ p t, l = p ++ t →
      ∃ s, ScanRun G w (IsGroupedOrder G) p s ∧ ∀ e ∈ s.edges, s.q e = q e := by
    intro p
    induction p using List.reverseRecOn with
    | nil => exact fun _ _ => ⟨_, .start, by simp⟩
    | append_singleton p x ih =>
      intro t hl
      rw [List.append_assoc, List.singleton_append] at hl
      obtain ⟨s, hs, hsq⟩ := ih _ hl
      have hI := (hs.mono fun _ _ _ => IsGroupedOrder.isEdgeOrder).isRunState hG
      have hnd := hl ▸ h.nodup
      have hxp : x ∉ p := fun hxp => (List.nodup_append.1 hnd).2.2 x hxp x (by simp) rfl
      have hmem : ∀ y ∈ V(G), y ∉ p → y = x ∨ y ∈ t := by
        intro y hy hyp
        have := hl ▸ (h.mem_iff y).2 hy
        simpa [hyp] using this
      choose! es hes using h.label p x t hl
      have hnew : ∀ y, (∃ e, e ∉ s.edges ∧ G.IsLink e x y) → y ∈ t ∧ y ∉ p := by
        rintro y ⟨e, he, hxy⟩
        have hyp : y ∉ p := fun hyp => he ((hI.mem_edges e).2 ⟨y, hyp, x, hxy.symm⟩)
        refine ⟨(hmem y hxy.right_mem hyp).resolve_left ?_, hyp⟩
        rintro rfl
        exact hG.not_isLink_self e y hxy
      obtain ⟨ys, hys, hmemys, ho⟩ := exists_isScanOrder_map hG s.edges x es fun y hy =>
        ⟨(hes y (hnew y hy).1).1, fun e => by
          rw [(hes y (hnew y hy).1).2.1 e, iff_and_self]
          exact fun he => hI.notMem_edges he hxp (hnew y hy).2⟩
      have ho' : IsGroupedOrder G s.edges x (flatOrder (ys.map fun y => (y, es y))) :=
        ⟨_, ho, rfl⟩
      refine ⟨_, .iteration hs ((h.mem_iff x).1 (by simp [hl])) (fun hx => hxp <|
        (hI.mem_nodes x).1 hx) (fun y hy hys => ?_) ho', fun e he => ?_⟩
      · have hyp : y ∉ p := fun hyp => hys ((hI.mem_nodes y).2 hyp)
        rcases hmem y hy hyp with rfl | hyt
        · exact le_rfl
        · rw [hI.r_eq y hyp, hI.r_eq x hxp]
          exact h.largest p x t hl y hyt
      · by_cases heo : e ∈ (flatOrder (ys.map fun y => (y, es y))).map Prod.snd
        · obtain ⟨⟨y, e'⟩, hye, rfl⟩ := List.mem_map.1 heo
          have hy := (ho'.isEdgeOrder.mem_iff _).1 hye
          have hyt := hnew y ⟨_, hy⟩
          obtain ⟨es₁, es₂, hsplit⟩ := List.append_of_mem (((hes y hyt.1).2.1 _).2 hy.2)
          have hyys : y ∈ ys := (hmemys y).2 ⟨_, hy⟩
          rw [(hes y hyt.1).2.2 es₁ _ es₂ hsplit, ← hI.r_eq y hyt.2]
          exact ScanState.q_scanList ho'.isEdgeOrder.nodup_edges
            ((filter_flatOrder_map ys hys es hyys).trans hsplit)
        · simp only [ScanState.edges_scanList, Set.mem_union, Set.mem_ofPred_eq, heo,
            or_false] at he
          exact (ScanState.q_scanList_of_notMem heo).trans (hsq e he)
  obtain ⟨s, hs, hsq⟩ := key l [] (by simp)
  have hI := (hs.mono fun _ _ _ => IsGroupedOrder.isEdgeOrder).isRunState hG
  have hV : V(G) ⊆ s.nodes := fun v hv => (hI.mem_nodes v).2 ((h.mem_iff v).2 hv)
  exact ⟨s, hs, hV, fun e he => hsq e (hI.edges_eq hV ▸ he)⟩

/-- A scan goes on until every node is scanned. -/
theorem exists_scanRun [AddCommMonoid K] [LinearOrder K] (hG : IsMultigraph G) (w : β → K) :
    ∃ l s, ScanRun G w (IsGroupedOrder G) l s ∧ V(G) ⊆ s.nodes := by
  have key : ∀ n : ℕ, ∃ l s, ScanRun G w (IsGroupedOrder G) l s ∧
      (V(G) ⊆ s.nodes ∨ l.length = n) := by
    intro n
    induction n with
    | zero => exact ⟨_, _, .start, .inr rfl⟩
    | succ n ih =>
      obtain ⟨l, s, hs, h | h⟩ := ih
      · exact ⟨l, s, hs, .inl h⟩
      by_cases hV : V(G) ⊆ s.nodes
      · exact ⟨l, s, hs, .inl hV⟩
      have hfin := hG.finite_vertexSet.subset (Set.sdiff_subset (t := s.nodes))
      obtain ⟨x, hx, hmax⟩ := hfin.toFinset.exists_max_image s.r
        (hfin.toFinset_nonempty.2 (Set.sdiff_nonempty.2 hV))
      simp only [hfin.mem_toFinset, Set.mem_sdiff] at hx hmax
      obtain ⟨o, ho⟩ := exists_isScanOrder hG s.edges x
      exact ⟨_, _, .iteration hs hx.1 hx.2 (fun y hy hys => hmax y ⟨hy, hys⟩) ⟨o, ho, rfl⟩,
        .inr (by simp [h])⟩
  obtain ⟨l, s, hs, h | h⟩ := key (V(G).ncard + 1)
  · exact ⟨l, s, hs, h⟩
  · classical
    have hI := (hs.mono fun _ _ _ => IsGroupedOrder.isEdgeOrder).isRunState hG
    have hle : (↑l.toFinset : Set α).ncard ≤ V(G).ncard :=
      Set.ncard_le_ncard (fun v hv => hI.mem_vertexSet v (by simpa using hv)) hG.finite_vertexSet
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hI.nodup] at hle
    omega

end Build

/-! ### FOREST and CAPFOREST as runs of a scan -/

section Procedures

/-- Two nested loops, over the nodes and over the edges of each node, are one loop. -/
theorem foldl_flatOrder {σ : Type*} (f : σ → α → β → σ) (o : List (α × List β)) (s : σ) :
    o.foldl (fun s p => p.2.foldl (fun s e => f s p.1 e) s) s =
      (flatOrder o).foldl (fun s p => f s p.1 p.2) s := by
  simp [flatOrder, List.foldl_flatMap, List.foldl_map]

/-- The variables of CAPFOREST. -/
def ScanState.toCapforest (t : ScanState α β ℝ) : CapforestState α β :=
  ⟨t.nodes, t.edges, t.r, t.q⟩

/-- The variables of FOREST, where `E_i` is the set of the scanned edges with the label `i`. -/
def ScanState.toForest (t : ScanState α β ℕ) : ForestState α β :=
  ⟨t.nodes, t.edges, t.r, fun i => {e ∈ t.edges | t.q e = i}⟩

theorem ScanState.foldl_toCapforest (c : β → ℝ) (t : ScanState α β ℝ) (o : List (α × List β)) :
    o.foldl (fun s p => p.2.foldl (fun s e => s.scan c p.1 e) s) t.toCapforest =
      (t.scanList c (flatOrder o)).toCapforest := by
  rw [foldl_flatOrder fun (s : CapforestState α β) y e => s.scan c y e]
  exact List.foldl_hom ScanState.toCapforest fun _ _ => rfl

theorem ScanState.toForest_scan (t : ScanState α β ℕ) (y : α) {e : β} (he : e ∉ t.edges) :
    t.toForest.scan y e = (t.scan (fun _ => 1) y e).toForest := by
  classical
  simp only [ForestState.scan, toForest, scan, ForestState.mk.injEq, true_and]
  ext i f
  by_cases hi : i = t.r y + 1
  · subst hi
    by_cases hf : f = e
    · simp [hf]
    · simp [hf]
  · by_cases hf : f = e
    · simp [hf, he, Function.update_of_ne hi, Ne.symm hi]
    · simp [hf, Function.update_of_ne hi]

theorem ScanState.foldl_toForest (t : ScanState α β ℕ) (o : List (α × β))
    (ho : (o.map Prod.snd).Nodup) (hot : ∀ p ∈ o, p.2 ∉ t.edges) :
    o.foldl (fun s p => s.scan p.1 p.2) t.toForest =
      (t.scanList (fun _ => 1) o).toForest := by
  induction o generalizing t with
  | nil => rfl
  | cons p o ih =>
    rw [List.map_cons, List.nodup_cons] at ho
    rw [List.foldl_cons, toForest_scan t p.1 (hot p (by simp)), ih _ ho.2]
    · rfl
    · intro p' hp'
      simp only [scan, Set.mem_insert_iff, not_or]
      exact ⟨fun h => ho.1 (h ▸ List.mem_map_of_mem hp'), hot p' (by simp [hp'])⟩

theorem capforestRun_iff {c : β → ℝ} {l : List α} {s : CapforestState α β} :
    CapforestRun G c l s ↔ ∃ t, ScanRun G c (IsGroupedOrder G) l t ∧ t.toCapforest = s := by
  constructor
  · intro h
    induction h with
    | start => exact ⟨_, .start, rfl⟩
    | iteration _ mem unscanned largest order ih =>
      obtain ⟨t, ht, rfl⟩ := ih
      refine ⟨_, .iteration ht mem unscanned largest ⟨_, order, rfl⟩, ?_⟩
      rw [ScanState.foldl_toCapforest]
      rfl
  · rintro ⟨t, h, rfl⟩
    induction h with
    | start => exact .start
    | iteration _ mem unscanned largest order ih =>
      obtain ⟨o, order, rfl⟩ := order
      have := CapforestRun.iteration ih mem unscanned largest order
      rw [ScanState.foldl_toCapforest] at this
      exact this

theorem forestRun_iff {l : List α} {s : ForestState α β} :
    ForestRun G l s ↔
      ∃ t, ScanRun G (fun _ => 1) (IsGroupedOrder G) l t ∧ t.toForest = s := by
  have key : ∀ (t : ScanState α β ℕ) x o, IsScanOrder G t.edges x o →
      o.foldl (fun s p => p.2.foldl (fun s e => s.scan p.1 e) s) t.toForest =
        (t.scanList (fun _ => 1) (flatOrder o)).toForest := by
    intro t x o ho
    have ho' := IsGroupedOrder.isEdgeOrder ⟨o, ho, rfl⟩
    rw [foldl_flatOrder fun (s : ForestState α β) y e => s.scan y e,
      ScanState.foldl_toForest _ _ ho'.nodup_edges]
    exact fun p hp => ((ho'.mem_iff p).1 hp).1
  constructor
  · intro h
    induction h with
    | start => exact ⟨_, .start, by simp [ScanState.toForest]⟩
    | iteration _ mem unscanned largest order ih =>
      obtain ⟨t, ht, rfl⟩ := ih
      refine ⟨_, .iteration ht mem unscanned largest ⟨_, order, rfl⟩, ?_⟩
      rw [key _ _ _ order]
      rfl
  · rintro ⟨t, h, rfl⟩
    induction h with
    | start =>
      have : (⟨∅, ∅, fun _ => 0, fun _ => 0⟩ : ScanState α β ℕ).toForest =
          ⟨∅, ∅, fun _ => 0, fun _ => ∅⟩ := by simp [ScanState.toForest]
      exact this ▸ .start
    | iteration _ mem unscanned largest order ih =>
      obtain ⟨o, order, rfl⟩ := order
      have := ForestRun.iteration ih mem unscanned largest order
      rw [key _ _ _ order] at this
      exact this

end Procedures

end Runs

/-! ### The outputs -/

/-- What FOREST returns. -/
theorem forest_iff_isScan (hG : IsMultigraph G) (l : List α) (E : ℕ → Set β) :
    Forest G l E ↔
      ∃ q : β → ℕ, IsScan G (fun _ => 1) l q ∧ ∀ i, E i = {e ∈ E(G) | q e = i} := by
  constructor
  · rintro ⟨s, hs, hV, rfl⟩
    obtain ⟨t, ht, rfl⟩ := forestRun_iff.1 hs
    have ht := ht.mono fun _ _ _ => IsGroupedOrder.isEdgeOrder
    refine ⟨t.q, ht.isScan hG hV, fun i => ?_⟩
    rw [← (ht.isRunState hG).edges_eq hV]
    rfl
  · rintro ⟨q, hq, hE⟩
    obtain ⟨t, ht, hV, htq⟩ := hq.exists_scanRun hG
    refine ⟨_, forestRun_iff.2 ⟨t, ht, rfl⟩, hV, funext fun i => ?_⟩
    have ht := ht.mono fun _ _ _ => IsGroupedOrder.isEdgeOrder
    ext e
    simp only [ScanState.toForest, (ht.isRunState hG).edges_eq hV, hE, Set.mem_ofPred_eq]
    exact and_congr_right fun he => by rw [htq e he]

/-- What CAPFOREST returns. -/
theorem capforest_iff_isScan (hG : IsMultigraph G) (c : β → ℝ) (l : List α) (q : β → ℝ) :
    Capforest G c l q ↔ IsScan G c l q ∧ ∀ e, e ∉ E(G) → q e = 0 := by
  constructor
  · rintro ⟨s, hs, hV, rfl⟩
    obtain ⟨t, ht, rfl⟩ := capforestRun_iff.1 hs
    have ht := ht.mono fun _ _ _ => IsGroupedOrder.isEdgeOrder
    have hI := ht.isRunState hG
    exact ⟨ht.isScan hG hV, fun e he => hI.q_eq_zero e (by rwa [hI.edges_eq hV])⟩
  · rintro ⟨hq, hq0⟩
    obtain ⟨t, ht, hV, htq⟩ := hq.exists_scanRun hG
    refine ⟨_, capforestRun_iff.2 ⟨t, ht, rfl⟩, hV, funext fun e => ?_⟩
    have hI := (ht.mono fun _ _ _ => IsGroupedOrder.isEdgeOrder).isRunState hG
    by_cases he : e ∈ E(G)
    · exact htq e he
    · rw [hq0 e he]
      exact hI.q_eq_zero e (by rwa [hI.edges_eq hV])

/-- A scan exists, for any weights. -/
theorem exists_isScan [AddCommMonoid K] [LinearOrder K] (hG : IsMultigraph G) (w : β → K) :
    ∃ l q, IsScan G w l q := by
  obtain ⟨l, s, hs, hV⟩ := exists_scanRun hG w
  exact ⟨l, s.q, (hs.mono fun _ _ _ => IsGroupedOrder.isEdgeOrder).isScan hG hV⟩

end Nagamochi1992
