module

public import Nagamochi1992.Machine.Loops
public import Nagamochi1992.Programs.Chain

/-! # The lists of incident edges

The entries of the lists are numbered in the order of their creation, and the entry `i` is given by
a triple `ent i = (x, e, y)`: it is in the list of `x` and stands for the edge `e` from `x` to
`y`. -/

@[expose] public section

namespace Nagamochi1992.Programs

open Graph

/-- The lists of the nodes of `V` hold the entries below `h`, and `ent` describes the entries. -/
structure HoldsEntries (s : Memory) (V : Set ℕ) (ent : ℕ → ℕ × ℕ × ℕ) (h : ℕ) : Prop where
  size : s.nat "h" = h
  hedge : ∀ i < h, s.natArray "hedge" i = (ent i).2.1
  hto : ∀ i < h, s.natArray "hto" i = (ent i).2.2
  chain : ∀ x ∈ V, ∃ l, Chain (s.natArray "hnext") (s.natArray "hhead" x) l ∧
    ∀ i, i ∈ l ↔ i < h ∧ (ent i).1 = x

/-- The new entry `h` at the beginning of the list of `x`. -/
private theorem chain_newEntry {next head : ℕ → ℕ} {V : Set ℕ} {src : ℕ → ℕ} {h : ℕ}
    (hc : ∀ x ∈ V, ∃ l, Chain next (head x) l ∧ ∀ i, i ∈ l ↔ i < h ∧ src i = x) (y : ℕ)
    (hy : y ∈ V) :
    ∃ l, Chain (Function.update next h (head (src h)))
      (Function.update head (src h) (h + 1) y) l ∧ ∀ i, i ∈ l ↔ i < h + 1 ∧ src i = y := by
  obtain ⟨l, hl, hmem⟩ := hc y hy
  have hhl : h ∉ l := fun h' => lt_irrefl _ ((hmem h).1 h').1
  by_cases hyx : y = src h
  · subst hyx
    refine ⟨h :: l, by simpa using hl.push hhl, fun i => ?_⟩
    rw [List.mem_cons, hmem, Nat.lt_succ_iff_lt_or_eq]
    constructor
    · rintro (rfl | h')
      exacts [⟨.inr rfl, rfl⟩, ⟨.inl h'.1, h'.2⟩]
    · rintro ⟨h' | rfl, h''⟩
      exacts [.inr ⟨h', h''⟩, .inl rfl]
  · refine ⟨l, by simpa [hyx] using hl.update hhl, fun i => ?_⟩
    rw [hmem, Nat.lt_succ_iff_lt_or_eq]
    constructor
    · exact fun h' => ⟨.inl h'.1, h'.2⟩
    · rintro ⟨h' | rfl, h''⟩
      exacts [⟨h', h''⟩, absurd h''.symm hyx]

/-- `addHalfEdges p p'` adds an entry for each edge `e`, in the list of `p[e]`. -/
theorem addHalfEdges_spec {s : Memory} {V : Set ℕ} {ent : ℕ → ℕ × ℕ × ℕ} {h M : ℕ} {p p' : String}
    (hM : s.nat "M" = M) (hs : HoldsEntries s V ent h)
    (hp : p ∉ ["hto", "hedge", "hnext", "hhead"]) (hp' : p' ∉ ["hto", "hedge", "hnext", "hhead"])
    (hent : ∀ j < M, ent (h + j) = (s.natArray p (s.natArray "eid" j), s.natArray "eid" j,
      s.natArray p' (s.natArray "eid" j))) :
    Within (addHalfEdges p p') s (9 * M + 2) fun s' => HoldsEntries s' V ent (h + M) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hp hp'
  obtain ⟨hp₁, hp₂, hp₃, hp₄⟩ := hp
  obtain ⟨hq₁, hq₂, hq₃, hq₄⟩ := hp'
  refine (Within.forLt (c := 7) (fun j t => HoldsEntries t V ent (h + j) ∧
    t.natArray "eid" = s.natArray "eid" ∧ t.natArray p = s.natArray p ∧
    t.natArray p' = s.natArray p') (by decide) hM ?_ ?_).mono le_rfl fun _ h' => h'.1.1
  · exact ⟨⟨by simpa using hs.size, hs.hedge, hs.hto, hs.chain⟩, rfl, rfl, rfl⟩
  · rintro j t hj hj' hM' ⟨ht, heid, hpt, hpt'⟩
    have he := hent j hj
    apply Within.of_wp
    have hsize := ht.size
    have hnew := chain_newEntry ht.chain
    simp only [he] at hnew
    simp [hp₁, hp₂, hp₃, hp₄, hq₁, hq₂, hq₃, hq₄, hj', hM', heid, hpt, hpt', hsize]
    refine ⟨by simp [add_assoc], fun i hi => ?_, fun i hi => ?_, fun y hy => ?_⟩
    · rcases (by omega : i < h + j ∨ i = h + j) with hi | rfl
      · simpa [hi.ne] using ht.hedge i hi
      · simp [he]
    · rcases (by omega : i < h + j ∨ i = h + j) with hi | rfl
      · simpa [hi.ne] using ht.hto i hi
      · simp [he]
    · simpa [← add_assoc] using hnew y hy

/-- The lists of the entries that stand for the edges of `H` in both directions. -/
theorem HoldsEntries.hasLists {s : Memory} {H : Graph ℕ ℕ} {ent : ℕ → ℕ × ℕ × ℕ} {h : ℕ}
    (hs : HoldsEntries s V(H) ent h) (hcard : h ≤ 2 * E(H).ncard)
    (hent : ∀ x e y, (∃ i < h, ent i = (x, e, y)) ↔ H.IsLink e x y)
    (hinj : ∀ i < h, ∀ j < h, (ent i).1 = (ent j).1 → (ent i).2.1 = (ent j).2.1 → i = j) :
    ∃ adj, HasLists s H adj := by
  classical
  choose! adj hadj hmem using hs.chain
  refine ⟨adj, hadj, fun x hx => ?_, fun x hx e y => ?_, fun l hl hlV => ?_⟩
  · refine (hadj x hx).nodup.map_on fun i hi j hj hij => ?_
    obtain ⟨hi, hix⟩ := (hmem x hx i).1 hi
    obtain ⟨hj, hjx⟩ := (hmem x hx j).1 hj
    rw [hs.hedge i hi, hs.hedge j hj] at hij
    exact hinj i hi j hj (hix.trans hjx.symm) hij
  · rw [← hent]
    constructor
    · rintro ⟨i, hi, rfl, rfl⟩
      obtain ⟨hi, hix⟩ := (hmem x hx i).1 hi
      exact ⟨i, hi, by rw [hs.hedge i hi, hs.hto i hi, ← hix]⟩
    · rintro ⟨i, hi, hix⟩
      exact ⟨i, (hmem x hx i).2 ⟨hi, by rw [hix]⟩, by rw [hs.hedge i hi, hix],
        by rw [hs.hto i hi, hix]⟩
  · refine le_trans ?_ hcard
    rw [← List.length_flatMap]
    have hnd : (l.flatMap adj).Nodup := by
      refine List.nodup_flatMap.2 ⟨fun x hx => (hadj x (hlV x hx)).nodup, ?_⟩
      refine hl.pairwise_of_forall_ne fun x hx y hy hxy => ?_
      refine List.disjoint_left.2 fun i hi hi' => hxy ?_
      rw [← ((hmem x (hlV x hx) i).1 hi).2, ((hmem y (hlV y hy) i).1 hi').2]
    rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_range h]
    refine Finset.card_le_card fun i hi => ?_
    rw [List.mem_toFinset] at hi
    obtain ⟨x, hx, hi⟩ := List.mem_flatMap.1 hi
    simpa using ((hmem x (hlV x hx) i).1 hi).1

/-- `buildLists` makes the lists of the edges incident to the nodes of the current graph, in time
`O(|V| + |E|)`. -/
theorem buildLists_spec : ∃ C : ℕ, ∀ (s : Memory) (H : Graph ℕ ℕ), IsMultigraph H → Current s H →
    Within buildLists s (C * (V(H).ncard + E(H).ncard)) fun s' => ∃ adj, HasLists s' H adj := by
  refine ⟨18, fun s H hH hs => ?_⟩
  obtain ⟨M, hM⟩ : ∃ M, s.nat "M" = M := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, s.nat "N" = N := ⟨_, rfl⟩
  have hE := hs.ncard_edgeSet
  have hV := hs.ncard_vertexSet
  have hV₂ := hH.two_le_ncard
  have hnode := hs.bijOn_node
  have heid := hs.bijOn_eid
  rw [hN] at hV hnode
  rw [hM] at hE heid
  rw [hV] at hV₂
  rw [hV, hE]
  -- the entries: first those of the ends `a`, then those of the ends `b`
  let ent : ℕ → ℕ × ℕ × ℕ := fun i =>
    if i < M then (s.natArray "a" (s.natArray "eid" i), s.natArray "eid" i,
      s.natArray "b" (s.natArray "eid" i))
    else (s.natArray "b" (s.natArray "eid" (i - M)), s.natArray "eid" (i - M),
      s.natArray "a" (s.natArray "eid" (i - M)))
  have ent₁ : ∀ i < M, ent i = (s.natArray "a" (s.natArray "eid" i), s.natArray "eid" i,
      s.natArray "b" (s.natArray "eid" i)) := fun i hi => by simp [ent, hi]
  have ent₂ : ∀ i, ent (M + i) = (s.natArray "b" (s.natArray "eid" i), s.natArray "eid" i,
      s.natArray "a" (s.natArray "eid" i)) := fun i => by simp [ent]
  apply Within.of_wp
  rw [buildLists, wp_seq]
  -- the lists are emptied
  refine (Within.forLt (c := 1) (fun j t =>
    (∀ i < j, t.natArray "hhead" (s.natArray "node" i) = 0) ∧
      t.natArray "node" = s.natArray "node") (by decide) hN (by simp) ?_).wp (by omega) ?_
  · rintro j t hj hj' hN' ⟨ht, hnode'⟩
    apply Within.of_wp
    simp [hj', hnode', hN']
    intro i hi
    rcases (by omega : i < j ∨ i = j) with hi | rfl
    · by_cases h : s.natArray "node" i = s.natArray "node" j <;> simp [h, ht i hi]
    · simp
  rintro t k ⟨⟨ht, -⟩, -, -⟩ hf hk
  have hzero : ∀ x ∈ V(H), t.natArray "hhead" x = 0 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := hnode.surjOn hx
    exact ht i hi
  rw [wp_seq, wp_setNat, wp_seq]
  refine ⟨by omega, ?_⟩
  have heid' := hf.natArray "eid" (by decide)
  have ha := hf.natArray "a" (by decide)
  have hb := hf.natArray "b" (by decide)
  have hMt := (hf.nat "M" (by decide)).trans hM
  refine (addHalfEdges_spec (V := V(H)) (ent := ent) (h := 0) (M := M) (by simp [hMt])
    ⟨by simp, by simp, by simp, fun x hx => ⟨[], by simp [hzero x hx], by simp⟩⟩
    (by decide) (by decide) ?_).wp (by omega) ?_
  · intro j hj
    simpa [heid', ha, hb] using ent₁ j hj
  rintro t₁ k₁ h₁ hf₁ hk₁
  rw [zero_add] at h₁
  refine (addHalfEdges_spec (V := V(H)) (ent := ent) (h := M) (M := M) ?_ h₁
    (by decide) (by decide) ?_).wp (by omega) ?_
  · simp [hf₁.nat "M" (by decide), hMt]
  · intro j hj
    simpa [heid', ha, hb, hf₁.natArray "eid" (by decide), hf₁.natArray "a" (by decide),
      hf₁.natArray "b" (by decide)] using ent₂ j
  rintro t₂ k₂ h₂ - -
  have hlink : ∀ i < M, H.IsLink (s.natArray "eid" i) (s.natArray "a" (s.natArray "eid" i))
      (s.natArray "b" (s.natArray "eid" i)) := fun i hi =>
    hs.isLink _ (heid.mapsTo hi)
  refine h₂.hasLists (by omega) (fun x e y => ?_) ?_
  · constructor
    · rintro ⟨i, hi, h⟩
      by_cases hiM : i < M
      · rw [ent₁ i hiM] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact hlink i hiM
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hiM)
        rw [ent₂] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact (hlink i (by omega)).symm
    · intro h
      obtain ⟨i, hi, rfl⟩ := heid.surjOn h.edge_mem
      rcases h.eq_and_eq_or_eq_and_eq (hlink i hi) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨i, Nat.lt_add_right _ hi, ent₁ i hi⟩
      · exact ⟨M + i, Nat.add_lt_add_left hi _, ent₂ i⟩
  · have hinj : ∀ i < M, ∀ j < M, s.natArray "eid" i = s.natArray "eid" j → i = j :=
      fun i hi j hj h => heid.injOn hi hj h
    have hne : ∀ i < M, s.natArray "a" (s.natArray "eid" i) ≠ s.natArray "b" (s.natArray "eid" i) :=
      fun i hi h => hH.not_isLink_self _ _ (h ▸ hlink i hi)
    intro i hi j hj h h'
    by_cases hiM : i < M <;> by_cases hjM : j < M
    · rw [ent₁ i hiM, ent₁ j hjM] at h'
      exact hinj i hiM j hjM h'
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hjM)
      rw [ent₁ i hiM, ent₂] at h h'
      rw [← hinj i hiM j (by omega) h'] at h
      exact absurd h (hne i hiM)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hiM)
      rw [ent₁ j hjM, ent₂] at h h'
      rw [hinj i (by omega) j hjM h'] at h
      exact absurd h.symm (hne j hjM)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hiM)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hjM)
      rw [ent₂, ent₂] at h'
      rw [hinj i (by omega) j (by omega) h']

end Nagamochi1992.Programs
