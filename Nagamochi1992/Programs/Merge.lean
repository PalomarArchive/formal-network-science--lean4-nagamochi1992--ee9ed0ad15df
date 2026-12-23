module

public import Nagamochi1992.Programs.Lists
public import Nagamochi1992.Programs.Loading

/-! # The merging of parallel edges

`mergeParallel` merges the parallel edges in time `O(|E| + 1)`: it reaches the nodes through the
edges only. `mergeEdges` also loads the nodes, and leaves the merged graph as the current graph. -/

@[expose] public section

namespace Nagamochi1992.Programs

open Graph

variable {s : Memory} {G : Graph ℕ ℕ} {a b : ℕ → ℕ} {c : ℕ → ℝ} {m : ℕ}

/-! ### The edges kept -/

/-- What the merging has computed when the edges of `P` are read. The edges are the numbers below
`m`, and `e` has the ends `a e < b e`, so that parallel edges have the same `a` and the same `b`.
`L` is the list of the edges kept, one of each set of parallel edges in `P`, with the sum of their
capacities in `w`. The mark `seen y = x + 1` says that `kept y` is the edge kept between `x` and
`y`. -/
private structure MergeState (a b : ℕ → ℕ) (c : ℕ → ℝ) (m : ℕ) (P : Set ℕ) (L : List ℕ)
    (w : ℕ → ℝ) (seen kept : ℕ → ℕ) : Prop where
  nodup : L.Nodup
  mem : ∀ e ∈ L, e ∈ P
  exists_mem : ∀ e ∈ P, ∃ e' ∈ L, a e' = a e ∧ b e' = b e
  unique : ∀ e ∈ L, ∀ e' ∈ L, a e = a e' → b e = b e' → e = e'
  capacity_eq : ∀ e ∈ L, w e = capacity c {i | i ∈ P ∧ a i = a e ∧ b i = b e}
  kept_spec : ∀ e < m, ∀ x, seen (b e) = x + 1 →
    kept (b e) ∈ L ∧ a (kept (b e)) = x ∧ b (kept (b e)) = b e

namespace MergeState

variable {w : ℕ → ℝ} {e : ℕ} {P : Set ℕ} {L : List ℕ} {seen kept : ℕ → ℕ}

/-- Nothing is read. -/
private theorem start (h : ∀ e < m, seen (b e) = 0) : MergeState a b c m ∅ [] w seen kept where
  nodup := .nil
  mem := by simp
  exists_mem := by simp
  unique := by simp
  capacity_eq := by simp
  kept_spec e he x hx := by simp [h e he] at hx

/-- The edges of `P` parallel to `e'` when an edge `e` that is not parallel to it is read. -/
private theorem parallel_insert {e' : ℕ} (h : ¬ (a e = a e' ∧ b e = b e')) :
    {i | i ∈ insert e P ∧ a i = a e' ∧ b i = b e'} = {i | i ∈ P ∧ a i = a e' ∧ b i = b e'} := by
  ext i
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
  refine ⟨?_, fun hi => ⟨.inr hi.1, hi.2⟩⟩
  rintro ⟨rfl | hi, hi'⟩
  exacts [absurd hi' h, ⟨hi, hi'⟩]

/-- An edge parallel to an edge kept is read: its capacity is added to that of the edge kept. -/
private theorem read_seen (h : MergeState a b c m P L w seen kept) (hP : P.Finite) (he : e < m)
    (heP : e ∉ P) (hs : seen (b e) = a e + 1) :
    MergeState a b c m (insert e P) L
      (Function.update w (kept (b e)) (w (kept (b e)) + c e)) seen kept := by
  obtain ⟨hkL, hka, hkb⟩ := h.kept_spec e he _ hs
  refine ⟨h.nodup, fun e' he' => .inr (h.mem e' he'), ?_, h.unique, fun e' he' => ?_, h.kept_spec⟩
  · rintro e' (rfl | he')
    exacts [⟨_, hkL, hka, hkb⟩, h.exists_mem e' he']
  · by_cases heq : e' = kept (b e)
    · subst heq
      have hset : {i | i ∈ insert e P ∧ a i = a (kept (b e)) ∧ b i = b (kept (b e))} =
          insert e {i | i ∈ P ∧ a i = a (kept (b e)) ∧ b i = b (kept (b e))} := by
        ext i
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
        constructor
        · rintro ⟨rfl | hi, hi'⟩
          exacts [.inl rfl, .inr ⟨hi, hi'⟩]
        · rintro (rfl | ⟨hi, hi'⟩)
          exacts [⟨.inl rfl, hka.symm, hkb.symm⟩, ⟨.inr hi, hi'⟩]
      have hnot : e ∉ {i | i ∈ P ∧ a i = a (kept (b e)) ∧ b i = b (kept (b e))} :=
        fun hi => heP hi.1
      rw [Function.update_self, hset, h.capacity_eq _ he', capacity, capacity,
        finsum_mem_insert _ hnot (hP.subset fun _ hi => hi.1), add_comm]
    · rw [Function.update_of_ne heq, parallel_insert, h.capacity_eq _ he']
      exact fun h' => heq (h.unique e' he' _ hkL (h'.1.symm.trans hka.symm)
        (h'.2.symm.trans hkb.symm))

/-- An edge parallel to no edge kept is read: it is kept. -/
private theorem read_new (h : MergeState a b c m P L w seen kept) (heP : e ∉ P)
    (hnew : ∀ e' ∈ L, a e' = a e → b e' ≠ b e) :
    MergeState a b c m (insert e P) (L ++ [e]) (Function.update w e (c e))
      (Function.update seen (b e) (a e + 1)) (Function.update kept (b e) e) := by
  have hnot : ∀ i ∈ P, ¬ (a i = a e ∧ b i = b e) := fun i hi h' => by
    obtain ⟨e', he', ha, hb⟩ := h.exists_mem i hi
    exact hnew e' he' (ha.trans h'.1) (hb.trans h'.2)
  have heL : e ∉ L := fun h' => heP (h.mem e h')
  refine ⟨List.nodup_append.2 ⟨h.nodup, by simp, ?_⟩, fun e' he' => ?_, ?_, ?_, fun e' he' => ?_,
    fun e' he' x hx => ?_⟩
  · rintro i hi j hj rfl
    exact heL (List.mem_singleton.1 hj ▸ hi)
  · rcases List.mem_append.1 he' with he' | he'
    exacts [.inr (h.mem e' he'), .inl (List.mem_singleton.1 he')]
  · rintro e' (rfl | he')
    · exact ⟨e', by simp, rfl, rfl⟩
    · obtain ⟨i, hi, hi'⟩ := h.exists_mem e' he'
      exact ⟨i, List.mem_append_left _ hi, hi'⟩
  · intro i hi j hj ha hb
    simp only [List.mem_append, List.mem_singleton] at hi hj
    rcases hi with hi | rfl <;> rcases hj with hj | rfl
    · exact h.unique i hi j hj ha hb
    · exact absurd ⟨ha, hb⟩ (hnot i (h.mem i hi))
    · exact absurd ⟨ha.symm, hb.symm⟩ (hnot j (h.mem j hj))
    · rfl
  · rcases List.mem_append.1 he' with he' | he'
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem he' heL), parallel_insert,
        h.capacity_eq _ he']
      exact fun h' => hnot e' (h.mem e' he') ⟨h'.1.symm, h'.2.symm⟩
    · obtain rfl := List.mem_singleton.1 he'
      have hset : {i | i ∈ insert e' P ∧ a i = a e' ∧ b i = b e'} = {e'} := by
        ext i
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨?_, fun hi => ⟨.inl hi, by rw [hi], by rw [hi]⟩⟩
        rintro ⟨rfl | hi, hi'⟩
        exacts [rfl, absurd hi' (hnot i hi)]
      rw [Function.update_self, hset, capacity, finsum_mem_singleton]
  · by_cases hb : b e' = b e
    · rw [hb, Function.update_self] at hx ⊢
      exact ⟨by simp, by omega, rfl⟩
    · rw [Function.update_of_ne hb] at hx ⊢
      obtain ⟨h₁, h₂⟩ := h.kept_spec e' he' x hx
      exact ⟨List.mem_append_left _ h₁, h₂⟩

/-- When all the edges are read, the edges kept are those of a merging. -/
private theorem isMerging (h : MergeState a b c m {e | e < m} L w seen kept)
    (hE : E(G) = {e | e < m}) (hlink : ∀ e < m, G.IsLink e (a e) (b e) ∧ a e < b e) :
    IsMerging G c {e | e ∈ L} w := by
  have key : ∀ e x y, G.IsLink e x y → ∀ i < m,
      (G.IsLink i x y ↔ a i = a e ∧ b i = b e) := by
    intro e x y hxy i hi
    have he : e < m := by simpa [hE] using hxy.edge_mem
    obtain ⟨h₁, hlt₁⟩ := hlink e he
    obtain ⟨h₂, hlt₂⟩ := hlink i hi
    constructor
    · intro hi'
      rcases h₁.eq_and_eq_or_eq_and_eq hxy with h₁ | h₁ <;>
        rcases h₂.eq_and_eq_or_eq_and_eq hi' with h₂ | h₂ <;> omega
    · rintro ⟨ha, hb⟩
      rw [ha, hb] at h₂
      rcases h₁.eq_and_eq_or_eq_and_eq hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h₂, h₂.symm]
  have hlt : ∀ e x y, G.IsLink e x y → e < m := fun e x y he => by simpa [hE] using he.edge_mem
  refine ⟨fun e he => hE ▸ h.mem e he, fun e x y he => ?_, fun e he e' he' x y hl hl' => ?_,
    fun e he x y hl => ?_⟩
  · obtain ⟨e', he', hab⟩ := h.exists_mem e (hlt e x y he)
    exact ⟨e', he', (key e x y he e' (h.mem e' he')).2 hab⟩
  · obtain ⟨ha, hb⟩ := (key e' x y hl' e (h.mem e he)).1 hl
    exact h.unique e he e' he' ha hb
  · rw [h.capacity_eq e he]
    congr 1
    ext i
    exact ⟨fun hi => (key e x y hl i hi.1).2 hi.2,
      fun hi => ⟨hlt i x y hi, (key e x y hl i (hlt i x y hi)).1 hi⟩⟩

end MergeState

/-! ### The list of a node -/

/-- The edges kept, in the memory. -/
private def keptList (s : Memory) : List ℕ := (List.range (s.nat "M")).map (s.natArray "eid")

/-- The state of the merging that the memory holds. -/
private def Merges (s : Memory) (a b : ℕ → ℕ) (c : ℕ → ℝ) (m : ℕ) (P : Set ℕ) : Prop :=
  MergeState a b c m P (keptList s) (s.realArray "w") (s.natArray "seen") (s.natArray "kept")

/-- The edges kept at the smaller end `x` have marked their larger ends. -/
private def Marked (s : Memory) (a b : ℕ → ℕ) (x : ℕ) : Prop :=
  ∀ e ∈ keptList s, a e = x → s.natArray "seen" (b e) = x + 1

/-- The entry `e` of the lists stands for the edge `e`, which leads to `b e`. -/
private structure Entries (s : Memory) (b : ℕ → ℕ) (c : ℕ → ℝ) (m : ℕ) : Prop where
  hedge : ∀ e < m, s.natArray "hedge" e = e
  hto : ∀ e < m, s.natArray "hto" e = b e
  capacity : ∀ e < m, s.realArray "c" e = c e

private theorem Entries.frame {P : Program} {s' : Memory} (h : Entries s b c m) (hf : Frame P s s')
    (h₁ : "hedge" ∉ P.natArrayWrites) (h₂ : "hto" ∉ P.natArrayWrites)
    (h₃ : "c" ∉ P.realArrayWrites) : Entries s' b c m :=
  ⟨by rw [hf.natArray _ h₁]; exact h.hedge, by rw [hf.natArray _ h₂]; exact h.hto,
    by rw [hf.realArray _ h₃]; exact h.capacity⟩

/-- `mergeEntry` reads the edge `e` from the list of its smaller end. -/
private theorem mergeEntry_within {e : ℕ} {P : Set ℕ} (hP : P.Finite) (hs : Entries s b c m)
    (hx : s.nat "x" = a e) (hh : s.nat "h" = e + 1) (he : e < m) (heP : e ∉ P)
    (h : Merges s a b c m P) (hm : Marked s a b (a e)) :
    Within mergeEntry s 9 fun s' => s'.nat "h" = s.natArray "hnext" e ∧
      Merges s' a b c m (insert e P) ∧ Marked s' a b (a e) := by
  have h₁ := hs.hedge e he
  have h₂ := hs.hto e he
  have h₃ := hs.capacity e he
  apply Within.of_wp
  simp only [mergeEntry, wp_seq, wp_cond, wp_setNat, wp_setNatArray, wp_setRealArray,
    NatExpr.eval, RealExpr.eval, Test.Holds, hh, Nat.add_sub_cancel]
  refine ⟨by omega, by omega, by omega, fun hseen => ?_, fun hseen => ?_⟩ <;>
    simp [hx, hh, h₂] at hseen
  · refine ⟨by omega, by omega, by simp [hh], ?_, ?_⟩
    · simpa [Merges, keptList, hh, h₁, h₂, h₃] using h.read_seen hP he heP hseen
    · simpa [Marked, keptList] using hm
  · have hL : ∀ e' ∈ keptList s ++ [e], a e' = a e →
        Function.update (s.natArray "seen") (b e) (a e + 1) (b e') = a e + 1 := by
      intro e' he' ha
      rcases List.mem_append.1 he' with he' | he'
      · rw [Function.update_apply, hm e' he' ha, ite_self]
      · rw [List.mem_singleton.1 he', Function.update_self]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by simp [hh], ?_, ?_⟩
    · have := h.read_new heP fun e' he' ha hb => hseen (hb ▸ hm e' he' ha)
      simpa [Merges, keptList, hh, h₁, h₂, h₃, hx, List.map_range_succ_update] using this
    · simpa only [Marked, keptList, hh, h₁, h₂, hx, List.map_range_succ_update, Memory.nat_setNat,
        Memory.natArray_setNat, Memory.nat_setNatArray, Memory.natArray_setNatArray,
        Memory.nat_setRealArray, Memory.natArray_setRealArray, Nat.add_sub_cancel, ite_true,
        ite_false, reduceIte, String.reduceEq] using hL

/-- The list `l` of the node `x` is read: it has edges whose smaller end is `x`. -/
private theorem mergeList_within {x : ℕ} (l : List ℕ) (s : Memory) (P : Set ℕ) (hP : P.Finite)
    (hs : Entries s b c m) (hx : s.nat "x" = x)
    (hl : Chain (s.natArray "hnext") (s.nat "h") l) (hmem : ∀ e ∈ l, e < m ∧ a e = x ∧ e ∉ P)
    (h : Merges s a b c m P) (hm : l ≠ [] → Marked s a b x) :
    Within (.loop (𝟎 <ₙ "h") mergeEntry) s (10 * l.length + 1) fun s' =>
      Merges s' a b c m (P ∪ {e | e ∈ l}) := by
  induction l generalizing s P with
  | nil =>
    have hl : s.nat "h" = 0 := hl
    apply Within.of_wp
    exact wp_loop_unfold (by omega) (fun h => by simp [hl] at h) fun _ => by simpa using h
  | cons e l ih =>
    have hnd := hl.nodup
    obtain ⟨hh, hl⟩ := hl
    obtain ⟨he, rfl, heP⟩ := hmem e (by simp)
    apply Within.of_wp
    refine wp_loop_unfold (by omega) (fun _ => ?_) fun h => by simp [hh] at h
    rw [List.length_cons]
    refine (mergeEntry_within hP hs hx hh he heP h (hm (by simp))).wp (by omega) ?_
    rintro s₁ k₁ ⟨hh₁, h₁, hm₁⟩ hf hk₁
    refine (ih s₁ (insert e P) (hP.insert e) (hs.frame hf (by decide) (by decide) (by decide))
      ((hf.nat "x" (by decide)).trans hx) ?_ (fun i hi => ?_) h₁ fun _ => hm₁).wp (by omega)
      fun s' _ hs' _ _ => ?_
    · rwa [hh₁, hf.natArray "hnext" (by decide)]
    · obtain ⟨him, hia, hiP⟩ := hmem i (by simp [hi])
      refine ⟨him, hia, ?_⟩
      rintro (rfl | hi')
      exacts [(List.nodup_cons.1 hnd).1 hi, hiP hi']
    · convert hs' using 1
      ext i
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff]
      tauto

/-! ### The loop on the edges -/

/-- `orientEdges` loads the edges, each with its smaller end first, in time `O(|E| + 1)`. -/
private theorem orientEdges_within (hG : IsMultigraph G) (hs : s.HoldsGraph G)
    (hm : s.nat "m" = m) : Within orientEdges s (8 * m + 3) fun s' => s'.nat "M" = m ∧
      ∀ e < m, s'.natArray "eid" e = e ∧
        (G.IsLink e (s'.natArray "a" e) (s'.natArray "b" e) ∧
          s'.natArray "a" e < s'.natArray "b" e) ∧
            s'.natArray "hhead" (s'.natArray "a" e) = 0 ∧
              s'.natArray "seen" (s'.natArray "b" e) = 0 := by
  apply Within.of_wp
  rw [orientEdges, wp_seq, wp_setNat]
  refine ⟨by omega, (Within.forLt (c := 6) (N := m) (fun j s' => s'.nat "M" = m ∧
    s'.natArray "u" = s.natArray "u" ∧ s'.natArray "v" = s.natArray "v" ∧
      ∀ e < j, s'.natArray "eid" e = e ∧
        s'.natArray "a" e = min (s.natArray "u" e) (s.natArray "v" e) ∧
        s'.natArray "b" e = max (s.natArray "u" e) (s.natArray "v" e) ∧
          s'.natArray "hhead" (s'.natArray "a" e) = 0 ∧
            s'.natArray "seen" (s'.natArray "b" e) = 0)
    (by simp) (by simp [hm]) (by simp [hm]) ?_).wp (by omega) ?_⟩
  · rintro j s' hj hi hn ⟨hM, hu, hv, hI⟩
    apply Within.of_wp
    simp only [wp_seq, wp_cond, wp_setNatArray, NatExpr.eval, Test.Holds, hi]
    refine ⟨by omega, by omega, fun hlt => ?_, fun hlt => ?_⟩ <;>
      simp [hi, hu, hv] at hlt <;>
      refine ⟨by omega, by omega, by omega, by omega, by simp [hi], by simp [hn], by simp [hM],
        by simp [hu], by simp [hv], fun e he => ?_⟩ <;>
      rcases Nat.lt_succ_iff_lt_or_eq.1 he with he | rfl
    · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hI e he
      simpa [hi, he.ne, Function.update_apply, h₄, h₅] using ⟨h₁, h₂, h₃⟩
    · simp [hi, hu, hv, hlt.le]
    · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hI e he
      simpa [hi, he.ne, Function.update_apply, h₄, h₅] using ⟨h₁, h₂, h₃⟩
    · simp [hi, hu, hv, hlt]
  · rintro s' k' ⟨⟨hM, -, -, hI⟩, -, -⟩ - -
    refine ⟨hM, fun e he => ?_⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hI e he
    refine ⟨h₁, ?_, h₄⟩
    have hl := hs.isLink e ((holds_mem_edgeSet hs).2 (hm ▸ he))
    rw [h₂, h₃]
    rcases lt_trichotomy (s.natArray "u" e) (s.natArray "v" e) with hlt | heq | hlt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]
      exact ⟨hl, hlt⟩
    · exact absurd (heq ▸ hl) (hG.not_isLink_self e _)
    · rw [min_eq_right hlt.le, max_eq_left hlt.le]
      exact ⟨hl.symm, hlt⟩

/-- The edges read before the turn `j` of the last loop: their smaller end is that of one of the
first `j` edges. -/
private def readBefore (a : ℕ → ℕ) (m j : ℕ) : Set ℕ := {e | e < m ∧ ∃ i < j, a i = a e}

private theorem finite_readBefore {j : ℕ} : (readBefore a m j).Finite :=
  (Set.finite_lt_nat m).subset fun _ he => he.1

private theorem ncard_readBefore_le {j : ℕ} : (readBefore a m j).ncard ≤ m := by
  have hsub : readBefore a m j ⊆ {e | e < m} := fun _ he => he.1
  refine (Set.ncard_le_ncard hsub (Set.finite_lt_nat m)).trans_eq ?_
  exact (Set.ncard_eq_toFinset_card' _).trans (by simp)

/-- What the memory holds at the turn `j` of the last loop. The list of a node has the edges that
are not read and whose smaller end is this node. -/
private structure ReadState (s : Memory) (a b : ℕ → ℕ) (c : ℕ → ℝ) (m j : ℕ) : Prop where
  ends : s.natArray "a" = a
  entries : Entries s b c m
  merges : Merges s a b c m (readBefore a m j)
  lists : ∀ e < m, ∃ l, Chain (s.natArray "hnext") (s.natArray "hhead" (a e)) l ∧
    ∀ i, i ∈ l ↔ i < m ∧ a i = a e ∧ i ∉ readBefore a m j

/-- One turn of the last loop. -/
private theorem ReadState.turn {j : ℕ} (h : ReadState s a b c m j) (hj : j < m)
    (hi : s.nat "i" = j) : ∃ l : List ℕ, (readBefore a m j).ncard + l.length ≤
        (readBefore a m (j + 1)).ncard ∧
      Within ("x" ≔ "a"⟪"i"⟫ ;; "h" ≔ "hhead"⟪"x"⟫ ;; .loop (𝟎 <ₙ "h") mergeEntry ;;
        "hhead"⟦"x"⟧ ≔ 𝟎) s (10 * l.length + 4) fun s' => ReadState s' a b c m (j + 1) := by
  obtain ⟨l, hl, hmem⟩ := h.lists j hj
  have hread : readBefore a m (j + 1) = readBefore a m j ∪ {e | e ∈ l} := by
    ext e
    simp only [readBefore, Set.mem_union, Set.mem_ofPred_eq, hmem, not_and, not_exists]
    constructor
    · rintro ⟨he, i, hij, hie⟩
      by_cases h' : ∃ i < j, a i = a e
      · exact .inl ⟨he, h'⟩
      · push Not at h'
        obtain rfl : i = j := by
          by_contra hne
          exact h' i (by omega) hie
        exact .inr ⟨he, hie.symm, fun _ => h'⟩
    · rintro (⟨he, i, hij, hie⟩ | ⟨he, hae, -⟩)
      exacts [⟨he, i, by omega, hie⟩, ⟨he, j, by omega, hae.symm⟩]
  refine ⟨l, ?_, ?_⟩
  · have hdisj : Disjoint (readBefore a m j) {e | e ∈ l} :=
      Set.disjoint_left.2 fun e he he' => ((hmem e).1 he').2.2 he
    rw [hread, Set.ncard_union_eq hdisj finite_readBefore (List.finite_toSet l),
      ← List.coe_toFinset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hl.nodup]
  · apply Within.of_wp
    simp only [wp_seq, wp_setNat, NatExpr.eval, hi, h.ends, Memory.natArray_setNat,
      Memory.nat_setNat, reduceIte]
    obtain ⟨t, ht⟩ : ∃ t, (s.setNat "x" (a j)).setNat "h" (s.natArray "hhead" (a j)) = t := ⟨_, rfl⟩
    have htx : t.nat "x" = a j := by simp [← ht]
    have hth : t.nat "h" = s.natArray "hhead" (a j) := by simp [← ht]
    have hta : t.natArray = s.natArray := by simp [← ht]
    have hte : Entries t b c m := by rw [← ht]; exact ⟨h.entries.1, h.entries.2, h.entries.3⟩
    have htm : Merges t a b c m (readBefore a m j) := by
      simpa [← ht, Merges, keptList] using h.merges
    rw [ht]
    refine ⟨by omega, by omega, (mergeList_within l t _ finite_readBefore hte htx
      (by rwa [hta, hth]) (fun e he => (hmem e).1 he) htm fun hne e he hae => ?_).wp (by omega) ?_⟩
    · obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil l hne
      obtain ⟨him, hia, hi⟩ := (hmem i).1 hi
      obtain ⟨-, i', hi', h'⟩ := htm.mem e he
      exact absurd ⟨him, i', hi', h'.trans (hae.trans hia.symm)⟩ hi
    · rintro s' k' hs' hf hk'
      have hx' : s'.nat "x" = a j := (hf.nat "x" (by decide)).trans htx
      have hhead : s'.natArray "hhead" = s.natArray "hhead" := by
        rw [hf.natArray "hhead" (by decide), hta]
      have hnext : s'.natArray "hnext" = s.natArray "hnext" := by
        rw [hf.natArray "hnext" (by decide), hta]
      have hends : s'.natArray "a" = a := by rw [hf.natArray "a" (by decide), hta, h.ends]
      have he' := hte.frame hf (by decide) (by decide) (by decide)
      rw [wp_setNatArray]
      refine ⟨by omega, by simpa using hends, ⟨by simpa using he'.1, by simpa using he'.2,
        by simpa using he'.3⟩, by simpa [Merges, keptList, hread] using hs', fun e he => ?_⟩
      simp only [NatExpr.eval, hx', Memory.natArray_setNatArray, hhead, hnext, reduceIte,
        String.reduceEq]
      by_cases hej : a e = a j
      · refine ⟨[], by simp [hej], fun i => ?_⟩
        simp only [List.not_mem_nil, false_iff, not_and, not_not]
        exact fun hi hie => ⟨hi, j, by omega, (hie.trans hej).symm⟩
      · obtain ⟨l', hl', hmem'⟩ := h.lists e he
        refine ⟨l', by rwa [Function.update_of_ne hej], fun i => ?_⟩
        rw [hmem', hread]
        refine and_congr_right fun _ => and_congr_right fun hie => not_congr ?_
        refine ⟨.inl, fun h' => h'.resolve_right fun hil => hej ?_⟩
        exact hie.symm.trans ((hmem i).1 hil).2.1

/-- **Section 5** (`sec5:merge.time`). `mergeParallel` merges the parallel edges of the input in
time `O(|E| + 1)`: the first `M` entries of `eid` are the edges kept, one of each nonempty set
`E_uv`, `w` holds the sums of the capacities, and `a` and `b` hold the ends of the edges. -/
theorem mergeParallel_spec : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ) (c : ℕ → ℝ), IsNetwork G c →
    s.HoldsNetwork G c → Within mergeParallel s (C * (E(G).ncard + 1)) fun s' =>
      ∃ R, IsMerging G c R (s'.realArray "w") ∧
        Set.BijOn (s'.natArray "eid") {j | j < s'.nat "M"} R ∧
          ∀ e ∈ E(G), G.IsLink e (s'.natArray "a" e) (s'.natArray "b" e) := by
  refine ⟨33, fun s G c hN h => ?_⟩
  have hG := hN.toIsMultigraph
  have hs := h.toHoldsGraph
  obtain ⟨m, hm⟩ : ∃ m, s.nat "m" = m := ⟨_, rfl⟩
  have hE : E(G) = {e | e < m} := hm ▸ hs.edgeSet_eq
  have hmem : ∀ {e}, e ∈ E(G) ↔ e < m := by simp [hE]
  rw [ncard_edgeSet_of_holds hs, hm]
  apply Within.of_wp
  rw [mergeParallel, wp_seq]
  refine (orientEdges_within hG hs hm).wp (by omega) ?_
  rintro s₁ k₁ ⟨hM, h₁⟩ hf₁ hk₁
  have hm₁ := (hf₁.nat "m" (by decide)).trans hm
  have hc₁ := hf₁.realArray "c" (by decide)
  clear hf₁
  obtain ⟨a, ha⟩ : ∃ a, s₁.natArray "a" = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, s₁.natArray "b" = b := ⟨_, rfl⟩
  rw [ha, hb] at h₁
  rw [wp_seq, wp_setNat, wp_seq]
  refine ⟨by omega, (addHalfEdges_spec (V := a '' {e | e < m}) (ent := fun e => (a e, e, b e))
    (h := 0) (M := m) (by simp [hM]) ⟨by simp, by simp, by simp, ?_⟩ (by decide) (by decide)
    ?_).wp (by omega) ?_⟩
  · rintro _ ⟨e, he, rfl⟩
    exact ⟨[], by simpa using (h₁ e he).2.2.1, by simp⟩
  · intro j hj
    simp [(h₁ j hj).1, ha, hb]
  rintro s₂ k₂ h₂ hf₂ hk₂
  rw [zero_add] at h₂
  have hm₂ : s₂.nat "m" = m := (hf₂.nat "m" (by decide)).trans (by simpa using hm₁)
  have ha₂ : s₂.natArray "a" = a := (hf₂.natArray "a" (by decide)).trans (by simpa using ha)
  have hb₂ : s₂.natArray "b" = b := (hf₂.natArray "b" (by decide)).trans (by simpa using hb)
  have hc₂ : s₂.realArray "c" = s.realArray "c" :=
    (hf₂.realArray "c" (by decide)).trans (by simpa using hc₁)
  have hseen₂ : s₂.natArray "seen" = s₁.natArray "seen" :=
    (hf₂.natArray "seen" (by decide)).trans (by simp)
  clear hf₂
  rw [wp_seq, wp_setNat]
  refine ⟨by omega, wp_frame (wp_forLt (N := m) (fun j s' k => ReadState s' a b c m j ∧
    10 * m + 6 * (m - j) + 1 ≤ k + 10 * (readBefore a m j).ncard) (by simp) (by simpa using hm₂)
    ⟨by omega, ⟨by simpa using ha₂, ⟨h₂.hedge, h₂.hto, ?_⟩, ?_, ?_⟩, ?_⟩ ?_ ?_)⟩
  · intro e he
    simpa [hc₂] using h.capacity_eq e (hmem.2 he)
  · have h₀ : readBefore a m 0 = ∅ := by simp [readBefore]
    simpa [Merges, keptList, h₀] using MergeState.start (a := a) (c := c)
      (w := s₂.realArray "w") (kept := s₂.natArray "kept") (seen := s₂.natArray "seen")
      fun e he => by rw [hseen₂]; exact (h₁ e he).2.2.2
  · intro e he
    simpa [readBefore] using h₂.chain (a e) ⟨e, he, rfl⟩
  · omega
  · rintro j s' k hj hi hn ⟨hR, hk⟩
    obtain ⟨l, hcard, hturn⟩ := hR.turn hj hi
    have hle := ncard_readBefore_le (a := a) (m := m) (j := j + 1)
    refine ⟨by omega, hturn.wp (by omega) fun s₃ k₃ hR₃ hf₃ hk₃ => ?_⟩
    refine ⟨(hf₃.nat "i" (by decide)).trans hi, (hf₃.nat "m" (by decide)).trans hn, by omega,
      ⟨hR₃.ends, ⟨hR₃.entries.1, hR₃.entries.2, hR₃.entries.3⟩, ?_, hR₃.lists⟩, by omega⟩
    simpa [Merges, keptList] using hR₃.merges
  · rintro s' k - - ⟨hR, hk⟩
    have hle := ncard_readBefore_le (a := a) (m := m) (j := m)
    refine ⟨by omega, fun hf => ?_⟩
    have hall : readBefore a m m = {e | e < m} := by
      ext e
      exact ⟨fun he => he.1, fun he => ⟨he, e, he, rfl⟩⟩
    have hM := hR.merges
    have hb' : s'.natArray "b" = b := (hf.natArray "b" (by decide)).trans (by simpa using hb₂)
    rw [Merges, hall] at hM
    refine ⟨_, hM.isMerging hE fun e he => (h₁ e he).2.1,
      List.bijOn_of_map_range rfl hM.nodup fun e => .rfl, fun e he => ?_⟩
    rw [hR.ends, hb']
    exact (h₁ e (hmem.1 he)).2.1.1

/-- `mergeEdges` merges the parallel edges of the input and makes the result the current graph, in
time `O(|V| + |E|)`. -/
theorem mergeEdges_spec : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ) (c : ℕ → ℝ), IsNetwork G c →
    s.HoldsNetwork G c → Within mergeEdges s (C * (V(G).ncard + E(G).ncard)) fun s' =>
      ∃ R, IsMerging G c R (s'.realArray "w") ∧ Current s' (G.restrict R) := by
  obtain ⟨C, hC⟩ := mergeParallel_spec
  refine ⟨C + 6, fun s G c hN h => ?_⟩
  have hn := ncard_vertexSet_of_holds h.toHoldsGraph
  have hge := hN.two_le_ncard
  apply Within.of_wp
  rw [mergeEdges, wp_seq]
  refine (loadNodes_within s).wp (by nlinarith) ?_
  rintro s₁ k₁ ⟨hN₁, hnode₁⟩ hf₁ hk₁
  have h₁ : s₁.HoldsNetwork G c := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hf₁.nat "n" (by decide)]
      exact h.vertexSet_eq
    · rw [hf₁.nat "m" (by decide)]
      exact h.edgeSet_eq
    · rw [hf₁.natArray "u" (by decide), hf₁.natArray "v" (by decide)]
      exact h.isLink
    · rw [hf₁.realArray "c" (by decide)]
      exact h.capacity_eq
  refine (hC s₁ G c hN h₁).wp (by nlinarith) ?_
  rintro s₂ k₂ ⟨R, hR, heid, hlink⟩ hf₂ -
  refine ⟨R, hR, ?_, ?_, fun e he => ?_⟩
  · rw [hf₂.nat "N" (by decide), hf₂.natArray "node" (by decide), hN₁]
    change Set.BijOn _ _ V(G)
    rw [h.vertexSet_eq]
    exact (Set.bijOn_id _).congr fun i hi => (hnode₁ i hi).symm
  · rwa [edgeSet_restrict, Set.inter_eq_right.2 hR.subset]
  · rw [edgeSet_restrict] at he
    rw [restrict_isLink]
    exact ⟨he.2, hlink e he.1⟩

end Nagamochi1992.Programs
