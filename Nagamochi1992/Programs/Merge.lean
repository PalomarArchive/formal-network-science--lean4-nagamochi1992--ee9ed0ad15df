module

public import Nagamochi1992.Programs.Lists
public import Nagamochi1992.Programs.Loading

/-! # The merging of parallel edges -/

@[expose] public section

namespace Nagamochi1992.Programs

open Graph

variable {s : Memory} {G : Graph ℕ ℕ}

/-! ### A loop with a cost for each iteration -/

private theorem sum_map_range_mono (f : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) :
    ((List.range i).map f).sum ≤ ((List.range j).map f).sum := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [List.sum_range_succ]; omega

/-- The loop `for i < n` whose iteration `j` takes at most `f j` steps. -/
private theorem within_forLt_sum {P : Program} {i n : String} {N : ℕ} (f : ℕ → ℕ)
    (I : ℕ → Memory → Prop) (hin : n ≠ i) (hn : s.nat n = N) (start : I 0 (s.setNat i 0))
    (step : ∀ j s, j < N → s.nat i = j → s.nat n = N → I j s →
      Within P s (f j) fun s' => s'.nat i = j ∧ s'.nat n = N ∧ I (j + 1) (s'.setNat i (j + 1))) :
    Within (.forLt i n P) s (((List.range N).map f).sum + 2 * N + 2) fun s' => I N s' := by
  apply Within.of_wp
  refine wp_forLt (fun j s k => I j s ∧ ((List.range N).map f).sum + 2 * N + 1 ≤
    k + ((List.range j).map f).sum + 2 * j) hin hn ⟨by omega, start, by simp⟩ ?_ ?_
  · rintro j s k hj hi hn ⟨hI, hk⟩
    have hle := sum_map_range_mono f hj
    rw [List.sum_range_succ] at hle
    refine ⟨by omega, (step j s hj hi hn hI).wp (by omega) ?_⟩
    rintro s' k' ⟨hi', hn', hI'⟩ - hk'
    refine ⟨hi', hn', by omega, hI', ?_⟩
    rw [List.sum_range_succ]
    omega
  · rintro s k hi hn ⟨hI, hk⟩
    exact ⟨by omega, hI⟩

private theorem isLink_congr {e e' a b x y : ℕ} (h : G.IsLink e a b) (h' : G.IsLink e x y) :
    G.IsLink e' a b ↔ G.IsLink e' x y := by
  rcases h.eq_and_eq_or_eq_and_eq h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- What `mergeEdges` has computed when it goes through the list of the node `x`: `P` is the set of
the edges read, each at its smaller end, which is at most `x`, and `L` the list of the edges kept,
one of each set of parallel edges in `P`, with the sum of their capacities in `w`. The neighbours
`y > x` of `x` by an edge of `P` are those with `seen y = x + 1`, and `kept y` is then the edge kept
between `x` and `y`. -/
private structure MergeState (G : Graph ℕ ℕ) (c : ℕ → ℝ) (x : ℕ) (P : Set ℕ) (L : List ℕ)
    (w : ℕ → ℝ) (seen kept : ℕ → ℕ) : Prop where
  nodup : L.Nodup
  mem : ∀ e ∈ L, e ∈ P
  exists_isLink : ∀ e ∈ P, ∃ a b, G.IsLink e a b ∧ a < b ∧ a ≤ x
  exists_mem : ∀ e ∈ P, ∀ a b, G.IsLink e a b → ∃ e' ∈ L, G.IsLink e' a b
  unique : ∀ e ∈ L, ∀ e' ∈ L, ∀ a b, G.IsLink e a b → G.IsLink e' a b → e = e'
  capacity_eq : ∀ e ∈ L, ∀ a b, G.IsLink e a b →
    w e = capacity c {e' | e' ∈ P ∧ G.IsLink e' a b}
  seen_le : ∀ y ∈ V(G), seen y ≤ x + 1
  kept_spec : ∀ y ∈ V(G), seen y = x + 1 → kept y ∈ L ∧ G.IsLink (kept y) x y
  seen_eq : ∀ e ∈ L, ∀ y, x < y → G.IsLink e x y → seen y = x + 1

namespace MergeState

variable {c w : ℕ → ℝ} {x y e : ℕ} {P : Set ℕ} {L : List ℕ} {seen kept : ℕ → ℕ}

/-- Nothing is read. -/
private theorem start (h : ∀ y ∈ V(G), seen y = 0) : MergeState G c 0 ∅ [] w seen kept where
  nodup := .nil
  mem := by simp
  exists_isLink := by simp
  exists_mem := by simp
  unique := by simp
  capacity_eq := by simp
  seen_le y hy := by simp [h y hy]
  kept_spec y hy h' := by simp [h y hy] at h'
  seen_eq := by simp

/-- The list of the next node begins. -/
private theorem next (h : MergeState G c x P L w seen kept) :
    MergeState G c (x + 1) P L w seen kept where
  nodup := h.nodup
  mem := h.mem
  exists_isLink e he := by
    obtain ⟨a, b, hab, hlt, hle⟩ := h.exists_isLink e he
    exact ⟨a, b, hab, hlt, by omega⟩
  exists_mem := h.exists_mem
  unique := h.unique
  capacity_eq := h.capacity_eq
  seen_le y hy := (h.seen_le y hy).trans (by omega)
  kept_spec y hy h' := by have := h.seen_le y hy; omega
  seen_eq e he y hy hl := by
    obtain ⟨a, b, hab, hlt, hle⟩ := h.exists_isLink e (h.mem e he)
    rcases hab.eq_and_eq_or_eq_and_eq hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- An edge to a neighbour already met is read: its capacity is added to that of the edge kept. -/
private theorem read_seen (hG : IsMultigraph G) (h : MergeState G c x P L w seen kept)
    (he : G.IsLink e x y) (hxy : x < y) (heP : e ∉ P) (hy : seen y = x + 1) :
    MergeState G c x (insert e P) L (Function.update w (kept y) (w (kept y) + c e)) seen kept := by
  obtain ⟨hkL, hk⟩ := h.kept_spec y he.right_mem hy
  have hfin : ∀ a b, {e' | e' ∈ P ∧ G.IsLink e' a b}.Finite := fun a b =>
    hG.finite_edgeSet.subset fun e' he' => he'.2.edge_mem
  have hnot : ∀ a b, e ∉ {e' | e' ∈ P ∧ G.IsLink e' a b} := fun a b hi => heP hi.1
  refine ⟨h.nodup, fun e' he' => .inr (h.mem e' he'), ?_, ?_, h.unique, ?_, h.seen_le, h.kept_spec,
    h.seen_eq⟩
  · rintro e' (rfl | he')
    · exact ⟨x, y, he, hxy, le_rfl⟩
    · exact h.exists_isLink e' he'
  · rintro e' (rfl | he') a b hab
    · exact ⟨kept y, hkL, (isLink_congr hab he).2 hk⟩
    · exact h.exists_mem e' he' a b hab
  · intro e' he' a b hab
    by_cases heq : e' = kept y
    · subst heq
      have hset : {e' | e' ∈ insert e P ∧ G.IsLink e' a b} =
          insert e {e' | e' ∈ P ∧ G.IsLink e' a b} := by
        ext i
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
        constructor
        · rintro ⟨rfl | hi, hi'⟩
          · exact .inl rfl
          · exact .inr ⟨hi, hi'⟩
        · rintro (rfl | ⟨hi, hi'⟩)
          · exact ⟨.inl rfl, (isLink_congr hab hk).2 he⟩
          · exact ⟨.inr hi, hi'⟩
      rw [Function.update_self, hset, h.capacity_eq _ he' a b hab, capacity, capacity,
        finsum_mem_insert _ (hnot a b) (hfin a b), add_comm]
    · have hset : {e' | e' ∈ insert e P ∧ G.IsLink e' a b} =
          {e' | e' ∈ P ∧ G.IsLink e' a b} := by
        ext i
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
        refine ⟨?_, fun hi => ⟨.inr hi.1, hi.2⟩⟩
        rintro ⟨rfl | hi, hi'⟩
        · exact absurd (h.unique e' he' _ hkL a b hab ((isLink_congr hi' he).2 hk)) heq
        · exact ⟨hi, hi'⟩
      rw [Function.update_of_ne heq, hset, h.capacity_eq _ he' a b hab]

/-- An edge to a neighbour not met yet is read: it is kept. -/
private theorem read_new (h : MergeState G c x P L w seen kept)
    (he : G.IsLink e x y) (hxy : x < y) (heP : e ∉ P) (hy : seen y ≠ x + 1) :
    MergeState G c x (insert e P) (L ++ [e]) (Function.update w e (c e))
      (Function.update seen y (x + 1)) (Function.update kept y e) := by
  have hnot : ∀ e' ∈ P, ¬ G.IsLink e' x y := fun e' he' hl => by
    obtain ⟨e₁, he₁, hl₁⟩ := h.exists_mem e' he' x y hl
    exact hy (h.seen_eq e₁ he₁ y hxy hl₁)
  have hnot' : ∀ e' ∈ P, ∀ a b, G.IsLink e' a b → ¬ G.IsLink e a b := fun e' he' a b hab hl =>
    hnot e' he' ((isLink_congr hl he).1 hab)
  have heL : e ∉ L := fun h' => heP (h.mem e h')
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun z hz => ?_, fun z hz hsz => ?_, fun e' he' z hz hl => ?_⟩
  · exact List.nodup_append.2 ⟨h.nodup, by simp, by
      rintro a ha b hb rfl; exact heL (List.mem_singleton.1 hb ▸ ha)⟩
  · intro e' he'
    rcases List.mem_append.1 he' with he' | he'
    · exact .inr (h.mem e' he')
    · exact .inl (List.mem_singleton.1 he')
  · rintro e' (rfl | he')
    · exact ⟨x, y, he, hxy, le_rfl⟩
    · exact h.exists_isLink e' he'
  · rintro e' (rfl | he') a b hab
    · exact ⟨e', by simp, hab⟩
    · obtain ⟨e₁, he₁, hl₁⟩ := h.exists_mem e' he' a b hab
      exact ⟨e₁, List.mem_append_left _ he₁, hl₁⟩
  · intro e₁ he₁ e₂ he₂ a b h₁ h₂
    simp only [List.mem_append, List.mem_singleton] at he₁ he₂
    rcases he₁ with he₁ | rfl <;> rcases he₂ with he₂ | rfl
    · exact h.unique e₁ he₁ e₂ he₂ a b h₁ h₂
    · exact absurd h₂ (hnot' e₁ (h.mem _ he₁) a b h₁)
    · exact absurd h₁ (hnot' e₂ (h.mem _ he₂) a b h₂)
    · rfl
  · intro e' he₁ a b hab
    rcases List.mem_append.1 he₁ with he' | he'
    · have hne : e' ≠ e := fun h' => heL (h' ▸ he')
      have hset : {e' | e' ∈ insert e P ∧ G.IsLink e' a b} =
          {e' | e' ∈ P ∧ G.IsLink e' a b} := by
        ext i
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
        refine ⟨?_, fun hi => ⟨.inr hi.1, hi.2⟩⟩
        rintro ⟨rfl | hi, hi'⟩
        · exact absurd hi' (hnot' e' (h.mem _ he') a b hab)
        · exact ⟨hi, hi'⟩
      rw [Function.update_of_ne hne, hset, h.capacity_eq _ he' a b hab]
    · obtain rfl := List.mem_singleton.1 he'
      have hset : {i | i ∈ insert e' P ∧ G.IsLink i a b} = {e'} := by
        ext i
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨?_, fun hi => ⟨.inl hi, hi ▸ hab⟩⟩
        rintro ⟨rfl | hi, hi'⟩
        · rfl
        · exact absurd hab (hnot' i hi a b hi')
      rw [Function.update_self, hset, capacity, finsum_mem_singleton]
  · rw [Function.update_apply]
    split_ifs
    · rfl
    · exact h.seen_le z hz
  · by_cases hzy : z = y
    · subst hzy
      simpa using he
    · rw [Function.update_of_ne hzy] at hsz ⊢
      obtain ⟨h1, h2⟩ := h.kept_spec z hz hsz
      exact ⟨List.mem_append_left _ h1, h2⟩
  · by_cases hzy : z = y
    · subst hzy
      exact Function.update_self ..
    · rw [Function.update_of_ne hzy]
      rcases List.mem_append.1 he' with he' | he'
      · exact h.seen_eq e' he' z hz hl
      · obtain rfl := List.mem_singleton.1 he'
        exact absurd (hl.right_unique he) hzy

/-- When all the edges are read, the edges kept are those of a merging. -/
private theorem isMerging (h : MergeState G c x E(G) L w seen kept) :
    IsMerging G c {e | e ∈ L} w where
  subset := h.mem
  exists_mem e a b hab := h.exists_mem e hab.edge_mem a b hab
  unique := h.unique
  capacity_eq e he a b hab := by
    rw [h.capacity_eq e he a b hab]
    congr 1
    ext i
    exact and_iff_right_of_imp fun hi => hi.edge_mem

end MergeState

/-- The state of the merging that the memory holds. -/
private def Merges (s : Memory) (G : Graph ℕ ℕ) (c : ℕ → ℝ) (x : ℕ) (P : Set ℕ) : Prop :=
  MergeState G c x P ((List.range (s.nat "M")).map (s.natArray "eid")) (s.realArray "w")
    (s.natArray "seen") (s.natArray "kept")

/-- The body of the inner loop of `mergeEdges`. -/
private def mergeEntry : Program :=
  "y" ≔ "hto"⟪.pred "h"⟫ ;;
  "e" ≔ "hedge"⟪.pred "h"⟫ ;;
  .cond ("x" <ₙ "y")
    (.cond ("seen"⟪"y"⟫ =ₙ .succ "x")
      ("w"⟦"kept"⟪"y"⟫⟧ ≔ᵣ "w"⟪"kept"⟪"y"⟫⟫ᵣ +ᵣ "c"⟪"e"⟫ᵣ)
      ("seen"⟦"y"⟧ ≔ .succ "x" ;;
        "kept"⟦"y"⟧ ≔ "e" ;;
        "w"⟦"e"⟧ ≔ᵣ "c"⟪"e"⟫ᵣ ;;
        "eid"⟦"M"⟧ ≔ "e" ;;
        "M" ≔ .succ "M"))
    .skip ;;
  "h" ≔ "hnext"⟪.pred "h"⟫

open scoped Classical in
private theorem mergeEntry_within {c : ℕ → ℝ} {x i : ℕ} {P : Set ℕ} (hG : IsMultigraph G)
    (hc : ∀ e ∈ E(G), s.realArray "c" e = c e) (hx : s.nat "x" = x) (hi : s.nat "h" = i + 1)
    (hl : G.IsLink (s.natArray "hedge" i) x (s.natArray "hto" i))
    (hP : x < s.natArray "hto" i → s.natArray "hedge" i ∉ P) (h : Merges s G c x P) :
    Within mergeEntry s 10 fun s' => s'.nat "h" = s.natArray "hnext" i ∧
      Merges s' G c x
        (if x < s.natArray "hto" i then insert (s.natArray "hedge" i) P else P) := by
  apply Within.of_wp
  simp only [mergeEntry, wp_seq, wp_cond, wp_setNat, wp_setNatArray, wp_setRealArray, wp_skip,
    NatExpr.eval, RealExpr.eval, Test.Holds, hi, Nat.add_sub_cancel]
  refine ⟨by omega, by omega, by omega, fun hxy => ⟨by omega, fun hs => ?_, fun hs => ?_⟩,
    fun hxy => ?_⟩
  · simp [hx] at hxy hs
    refine ⟨by omega, by omega, by simp [hi], ?_⟩
    simp only [hxy, ite_true]
    have := h.read_seen hG hl hxy (hP hxy) hs
    simpa [Merges, hi, hc _ hl.edge_mem] using this
  · simp [hx] at hxy hs
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by simp [hi], ?_⟩
    simp only [hxy, ite_true]
    have := h.read_new hl hxy (hP hxy) hs
    simpa [Merges, hi, hc _ hl.edge_mem, hx, map_range_update] using this
  · simp [hx] at hxy
    refine ⟨by omega, by omega, by simp [hi], ?_⟩
    simpa [Merges, hxy.not_gt] using h

/-- The inner loop of `mergeEdges`: the list `l` of the node `x` is read. -/
private theorem mergeList_within {c : ℕ → ℝ} {x : ℕ} (hG : IsMultigraph G) (l : List ℕ)
    (s : Memory) (P : Set ℕ) (hc : ∀ e ∈ E(G), s.realArray "c" e = c e) (hx : s.nat "x" = x)
    (hl : Chain (s.natArray "hnext") (s.nat "h") l)
    (hnd : (l.map (s.natArray "hedge")).Nodup)
    (hlink : ∀ i ∈ l, G.IsLink (s.natArray "hedge" i) x (s.natArray "hto" i))
    (hP : ∀ i ∈ l, x < s.natArray "hto" i → s.natArray "hedge" i ∉ P) (h : Merges s G c x P) :
    Within (.loop (𝟎 <ₙ "h") mergeEntry) s (11 * l.length + 1) fun s' => Merges s' G c x
      (P ∪ {e | ∃ i ∈ l, s.natArray "hedge" i = e ∧ x < s.natArray "hto" i}) := by
  classical
  induction l generalizing s P with
  | nil =>
    have hl : s.nat "h" = 0 := hl
    apply Within.of_wp
    exact wp_loop_unfold (by omega) (fun h => by simp [hl] at h) fun _ => by simpa using h
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := hl
    obtain ⟨hil, hnd⟩ := List.nodup_cons.1 hnd
    apply Within.of_wp
    refine wp_loop_unfold (by omega) (fun _ => ?_) fun h => by simp [hi] at h
    rw [List.length_cons]
    refine (mergeEntry_within hG hc hx hi (hlink i (by simp)) (hP i (by simp)) h).wp (by omega) ?_
    rintro s₁ k₁ ⟨hh, hM⟩ hf hk₁
    have fc := hf.realArray "c" (by simp [mergeEntry, Program.realArrayWrites])
    have fx := hf.nat "x" (by simp [mergeEntry, Program.natWrites])
    have fnext := hf.natArray "hnext" (by simp [mergeEntry, Program.natArrayWrites])
    have fedge := hf.natArray "hedge" (by simp [mergeEntry, Program.natArrayWrites])
    have fto := hf.natArray "hto" (by simp [mergeEntry, Program.natArrayWrites])
    refine (ih s₁ _ (by rwa [fc]) (by rwa [fx]) (by rwa [fnext, hh]) (by rwa [fedge])
      (fun j hj => by rw [fedge, fto]; exact hlink j (.tail _ hj)) (fun j hj hxj hmem => ?_)
      hM).wp (by omega) fun s' _ hs' _ _ => ?_
    · rw [fto] at hxj
      rw [fedge] at hmem
      have hne : s.natArray "hedge" j ≠ s.natArray "hedge" i := fun h' =>
        hil (List.mem_map.2 ⟨j, hj, h'⟩)
      split_ifs at hmem
      · exact hP j (.tail _ hj) hxj (hmem.resolve_left hne)
      · exact hP j (.tail _ hj) hxj hmem
    · rw [fedge, fto] at hs'
      convert hs' using 1
      ext e
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.exists_mem_cons_iff]
      split_ifs with hxi
      · simp only [hxi, and_true, Set.mem_insert_iff, eq_comm (a := e)]
        tauto
      · simp only [hxi, and_false, false_or]

/-- `mergeEdges` merges the parallel edges of the input, in time `O(|V| + |E|)`: the current graph
keeps one edge of each nonempty set `E_uv`, with the sum of their capacities. -/
theorem mergeEdges_spec : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ) (c : ℕ → ℝ), IsNetwork G c →
    s.HoldsNetwork G c → Within mergeEdges s (C * (V(G).ncard + E(G).ncard)) fun s' =>
      ∃ R, IsMerging G c R (s'.realArray "w") ∧ Current s' (G.restrict R) := by
  obtain ⟨C₁, h₁⟩ := loadGraph_spec
  obtain ⟨C₂, h₂⟩ := buildLists_spec
  refine ⟨C₁ + C₂ + 30, fun s G c hN h => ?_⟩
  have hG := hN.toIsMultigraph
  have hn := ncard_vertexSet_of_holds h.toHoldsGraph
  have hge := hG.two_le_ncard
  rw [add_mul, add_mul]
  apply Within.of_wp
  rw [mergeEdges, wp_seq]
  refine (h₁ s G hG h.toHoldsGraph).wp (by omega) ?_
  intro s₁ k₁ hcur₁ hf₁ hk₁
  have fn₁ := hf₁.nat "n" (by decide)
  have fc₁ := hf₁.realArray "c" (by decide)
  clear hf₁
  rw [wp_seq]
  refine (h₂ s₁ G hG hcur₁).wp (by omega) ?_
  rintro s₂ k₂ ⟨adj, hadj⟩ hf₂ hk₂
  have hcur₂ : Current s₂ G := hcur₁.frame hf₂ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have fn₂ := (hf₂.nat "n" (by decide)).trans fn₁
  have fc₂ := (hf₂.realArray "c" (by decide)).trans fc₁
  have hsum := hadj.sum_length_le (List.range (s.nat "n")) List.nodup_range
    fun x hx => (holds_mem_vertexSet h.toHoldsGraph).2 (List.mem_range.1 hx)
  clear hf₂ fn₁ fc₁ hcur₁
  rw [wp_seq]
  refine (Within.forLt (c := 1) (N := s.nat "n") (fun j s' => ∀ i < j, s'.natArray "seen" i = 0)
    (by simp) fn₂ (by simp) ?_).wp (by omega) ?_
  · rintro j s' hj hi hn' hI
    apply Within.of_wp
    simp only [wp_setNatArray, NatExpr.eval, hi]
    refine ⟨by omega, by simp [hi], by simp [hn'], fun i hij => ?_⟩
    simp only [Memory.natArray_setNat, Memory.natArray_setNatArray, ite_true, Function.update_apply]
    split_ifs
    · rfl
    · exact hI i (by omega)
  rintro s₃ k₃ ⟨hseen, fn₃, -⟩ hf₃ hk₃
  have hcur : Current s₃ G := hcur₂.frame hf₃ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have fc₃ := (hf₃.realArray "c" (by decide)).trans fc₂
  have hadj₃ : HasLists s₃ G adj := by
    refine ⟨?_, ?_, ?_, hadj.sum_length_le⟩
    · rw [hf₃.natArray "hnext" (by decide), hf₃.natArray "hhead" (by decide)]
      exact hadj.chain
    · rw [hf₃.natArray "hedge" (by decide)]
      exact hadj.nodup
    · rw [hf₃.natArray "hedge" (by decide), hf₃.natArray "hto" (by decide)]
      exact hadj.mem_iff
  clear hf₃ hcur₂ hadj fn₂ fc₂
  rw [wp_seq, wp_setNat]
  refine ⟨by omega, (within_forLt_sum (N := s.nat "n") (fun j => 11 * (adj j).length + 2)
    (fun j s' => s'.nat "N" = s₃.nat "N" ∧ s'.realArray "c" = s₃.realArray "c" ∧
      (∀ a ∈ ["node", "a", "b", "hhead", "hnext", "hedge", "hto"],
        s'.natArray a = s₃.natArray a) ∧
      Merges s' G c j {e | ∃ a b, G.IsLink e a b ∧ a < b ∧ a < j}) (by simp) (by simpa using fn₃)
    ?_ ?_).wp ?_ ?_⟩
  · refine ⟨by simp, by simp, by simp, ?_⟩
    have := MergeState.start (c := c) (w := s₃.realArray "w") (kept := s₃.natArray "kept")
      (seen := s₃.natArray "seen") (G := G)
      fun y hy => hseen y ((holds_mem_vertexSet h.toHoldsGraph).1 hy)
    simpa [Merges] using this
  · rintro j s' hj hx hn' ⟨hN, hc, harr, hM⟩
    have hjV : j ∈ V(G) := (holds_mem_vertexSet h.toHoldsGraph).2 hj
    have hlink : ∀ i ∈ adj j, G.IsLink (s₃.natArray "hedge" i) j (s₃.natArray "hto" i) :=
      fun i hi => (hadj₃.mem_iff j hjV _ _).1 ⟨i, hi, rfl, rfl⟩
    have a₁ := harr "hhead" (by simp)
    have a₂ := harr "hnext" (by simp)
    have a₃ := harr "hedge" (by simp)
    have a₄ := harr "hto" (by simp)
    apply Within.of_wp
    rw [wp_seq, wp_setNat]
    have hM₀ : Merges (s'.setNat "h" (s'.natArray "hhead" (s'.nat "x"))) G c j
        {e | ∃ a b, G.IsLink e a b ∧ a < b ∧ a < j} := by simpa [Merges] using hM
    refine ⟨by omega, (mergeList_within hG (adj j) _ _ ?_ (by simpa using hx) ?_ ?_ ?_ ?_ hM₀).wp
      (by omega) ?_⟩
    · intro e he
      simp [hc, fc₃, h.capacity_eq e he]
    · simpa [a₁, a₂, hx] using hadj₃.chain j hjV
    · simpa [a₃] using hadj₃.nodup j hjV
    · simpa [a₃, a₄] using hlink
    · simp only [Memory.natArray_setNat, a₃, a₄]
      rintro i hi hji ⟨a, b, hab, hlt, haj⟩
      rcases hab.eq_and_eq_or_eq_and_eq (hlink i hi) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · rintro s₄ k₄ hM' hf -
      have hset : {e | ∃ a b, G.IsLink e a b ∧ a < b ∧ a < j} ∪
          {e | ∃ i ∈ adj j, s₃.natArray "hedge" i = e ∧ j < s₃.natArray "hto" i} =
            {e | ∃ a b, G.IsLink e a b ∧ a < b ∧ a < j + 1} := by
        ext e
        simp only [Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · rintro (⟨a, b, hab, hlt, haj⟩ | ⟨i, hi, rfl, hji⟩)
          · exact ⟨a, b, hab, hlt, by omega⟩
          · exact ⟨j, _, hlink i hi, hji, by omega⟩
        · rintro ⟨a, b, hab, hlt, haj⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 haj with haj | rfl
          · exact .inl ⟨a, b, hab, hlt, haj⟩
          · obtain ⟨i, hi, h1, h2⟩ := (hadj₃.mem_iff a hjV e b).2 hab
            exact .inr ⟨i, hi, h1, by omega⟩
      simp only [Memory.natArray_setNat, a₃, a₄, hset] at hM'
      refine ⟨(hf.nat "x" (by decide)).trans (by simpa using hx),
        (hf.nat "n" (by decide)).trans (by simpa using hn'),
        (hf.nat "N" (by decide)).trans (by simpa using hN),
        (hf.realArray "c" (by decide)).trans (by simpa using hc), fun a ha => ?_, hM'.next⟩
      exact (hf.natArray a (by revert a; decide)).trans (harr a ha)
  · simp only [List.sum_map_add, List.sum_map_mul_left, List.map_const', List.sum_replicate,
      List.length_range, smul_eq_mul]
    omega
  · rintro s' k' ⟨hN, -, harr, hM⟩ - -
    have hall : {e | ∃ a b, G.IsLink e a b ∧ a < b ∧ a < s.nat "n"} = E(G) := by
      ext e
      constructor
      · rintro ⟨a, b, hab, -⟩
        exact hab.edge_mem
      · intro he
        have hl := hcur.isLink e he
        have hu := (holds_mem_vertexSet h.toHoldsGraph).1 hl.left_mem
        have hv := (holds_mem_vertexSet h.toHoldsGraph).1 hl.right_mem
        rcases lt_trichotomy (s₃.natArray "a" e) (s₃.natArray "b" e) with hlt | heq | hlt
        · exact ⟨_, _, hl, hlt, hu⟩
        · exact absurd (heq ▸ hl) (hG.not_isLink_self e _)
        · exact ⟨_, _, hl.symm, hlt, hv⟩
    rw [Merges, hall] at hM
    refine ⟨_, hM.isMerging, ?_, bijOn_of_map_range rfl hM.nodup fun e => ?_, fun e he => ?_⟩
    · rw [hN, harr "node" (by simp)]
      exact hcur.bijOn_node
    · rw [edgeSet_restrict]
      exact ⟨fun he => ⟨hM.mem e he, he⟩, fun he => he.2⟩
    · rw [edgeSet_restrict] at he
      rw [restrict_isLink, harr "a" (by simp), harr "b" (by simp)]
      exact ⟨he.2, hcur.isLink e he.1⟩

end Nagamochi1992.Programs
