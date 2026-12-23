module

public import Nagamochi1992.Machine.Loops
public import Nagamochi1992.Programs.Chain

/-! # The bucket queue of FOREST

The unscanned nodes are in buckets by their labels. The bucket `i` is a linked list of entries, and
the entry `h` stands for the node `bnode[h]`. When the label of a node grows, a new entry is made in
the bucket of its new label, and the former entry stays where it is. An entry of an unscanned node
is thus in a bucket of index at most the label of the node, and each unscanned node has an entry in
the bucket of its label. In [8] the node itself moves to its new bucket, and the nonempty buckets
are linked to each other; both ways take linear time in all. -/

@[expose] public section

namespace Nagamochi1992.Programs

open Function

/-- The buckets `0, …, M`, whose lists of entries are given by `L`, represent the set `U` of
unscanned nodes with the labels `r`. The entries are numbers below `z` that stand for nodes of `V`,
and `top` is at least the largest label. -/
structure Buckets (V U : Set ℕ) (M : ℕ) (r bhead bnext bnode : ℕ → ℕ) (z top : ℕ)
    (L : ℕ → List ℕ) : Prop where
  chain : ∀ i ≤ M, Chain bnext (bhead i) (L i)
  lt : ∀ i ≤ M, ∀ h ∈ L i, h < z
  disjoint : ∀ i ≤ M, ∀ j ≤ M, ∀ h, h ∈ L i → h ∈ L j → i = j
  mem_nodes : ∀ i ≤ M, ∀ h ∈ L i, bnode h ∈ V
  le_label : ∀ i ≤ M, ∀ h ∈ L i, bnode h ∈ U → i ≤ r (bnode h)
  exists_entry : ∀ y ∈ U, ∃ h ∈ L (r y), bnode h = y
  le_top : ∀ y ∈ U, r y ≤ top
  top_le : top ≤ M

/-- The number of entries of the buckets `0, …, M`. -/
def bucketSize (M : ℕ) (L : ℕ → List ℕ) : ℕ := ∑ i ∈ Finset.range (M + 1), (L i).length

theorem bucketSize_update {M : ℕ} (L : ℕ → List ℕ) {i : ℕ} (hi : i ≤ M) (l : List ℕ) :
    bucketSize M (update L i l) + (L i).length = bucketSize M L + l.length := by
  have hi' : i ∈ Finset.range (M + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hi)
  rw [bucketSize, bucketSize, ← Finset.add_sum_erase _ _ hi', ← Finset.add_sum_erase _ _ hi',
    update_self, Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]]
  omega

section

variable {V U : Set ℕ} {M : ℕ} {r bhead bnext bnode : ℕ → ℕ} {z top : ℕ} {L : ℕ → List ℕ}

/-- The empty buckets. -/
theorem buckets_empty (hb : ∀ i ≤ M, bhead i = 0) :
    Buckets ∅ ∅ M r bhead bnext bnode z 0 fun _ => [] where
  chain i hi := hb i hi
  lt := by simp
  disjoint := by simp
  mem_nodes := by simp
  le_label := by simp
  exists_entry := by simp
  le_top := by simp
  top_le := Nat.zero_le M

/-- A new entry for the node `y`, whose label becomes `v`. -/
theorem Buckets.push (hB : Buckets V U M r bhead bnext bnode z top L) {y v top' : ℕ} (hv : v ≤ M)
    (hy : y ∈ V → y ∈ U ∧ r y ≤ v) (htop : top ≤ top') (hvt : v ≤ top') (htM : top' ≤ M) :
    Buckets (insert y V) (insert y U) M (update r y v) (update bhead v (z + 1))
      (update bnext z (bhead v)) (update bnode z y) (z + 1) top' (update L v (z :: L v)) := by
  have hz : ∀ i ≤ M, z ∉ L i := fun i hi h => lt_irrefl z (hB.lt i hi z h)
  have hne : ∀ i ≤ M, ∀ h ∈ L i, h ≠ z := fun i hi h hh => (hB.lt i hi h hh).ne
  -- an entry is `z`, in the bucket `v`, or an entry of the former buckets
  have key : ∀ i ≤ M, ∀ h, h ∈ update L v (z :: L v) i ↔ (h = z ∧ i = v) ∨ h ∈ L i := by
    intro i hi h
    by_cases hiv : i = v
    · subst hiv; simp
    · simp [hiv]
  refine ⟨fun i hi => ?_, fun i hi h hh => ?_, fun i hi j hj h hh hh' => ?_, fun i hi h hh => ?_,
    fun i hi h hh hU => ?_, fun x hx => ?_, fun x hx => ?_, htM⟩
  · by_cases hiv : i = v
    · subst hiv
      simpa using (hB.chain i hi).push (hz i hi)
    · simpa [hiv] using (hB.chain i hi).update (hz i hi)
  · rcases (key i hi h).1 hh with ⟨rfl, -⟩ | hh
    exacts [Nat.lt_succ_self h, (hB.lt i hi h hh).trans (Nat.lt_succ_self z)]
  · rcases (key i hi h).1 hh with ⟨h₁, h₂⟩ | h₁ <;> rcases (key j hj h).1 hh' with ⟨h₃, h₄⟩ | h₃
    exacts [h₂.trans h₄.symm, absurd (h₁ ▸ h₃) (hz j hj), absurd (h₃ ▸ h₁) (hz i hi),
      hB.disjoint i hi j hj h h₁ h₃]
  · rcases (key i hi h).1 hh with ⟨rfl, -⟩ | hh
    · simp
    · rw [update_of_ne (hne i hi h hh)]
      exact .inr (hB.mem_nodes i hi h hh)
  · rcases (key i hi h).1 hh with ⟨rfl, rfl⟩ | hh
    · simp
    · rw [update_of_ne (hne i hi h hh)] at hU ⊢
      have hV := hB.mem_nodes i hi h hh
      by_cases hyh : bnode h = y
      · obtain ⟨hyU, hyv⟩ := hy (hyh ▸ hV)
        rw [hyh, update_self]
        exact (hyh ▸ hB.le_label i hi h hh (hyh ▸ hyU)).trans hyv
      · rw [update_of_ne hyh]
        exact hB.le_label i hi h hh (hU.resolve_left hyh)
  · by_cases hxy : x = y
    · subst hxy
      exact ⟨z, by simp, by simp⟩
    · have hxU := hx.resolve_left hxy
      obtain ⟨h, hh, hhx⟩ := hB.exists_entry x hxU
      have hxM := (hB.le_top x hxU).trans hB.top_le
      rw [update_of_ne hxy]
      exact ⟨h, (key _ hxM h).2 (.inr hh), by rw [update_of_ne (hne _ hxM h hh), hhx]⟩
  · by_cases hxy : x = y
    · subst hxy
      simpa using hvt
    · rw [update_of_ne hxy]
      exact (hB.le_top x (hx.resolve_left hxy)).trans htop

/-- The label of an unscanned node is below `top` when the bucket `top` is empty. -/
theorem Buckets.lt_top (hB : Buckets V U M r bhead bnext bnode z top L) (hL : L top = [])
    {y : ℕ} (hy : y ∈ U) : r y < top := by
  refine lt_of_le_of_ne (hB.le_top y hy) fun h => ?_
  obtain ⟨h', hh', -⟩ := hB.exists_entry y hy
  rw [h, hL] at hh'
  exact absurd hh' List.not_mem_nil

/-- An empty bucket `top` is left for the bucket below it. -/
theorem Buckets.pred_top (hB : Buckets V U M r bhead bnext bnode z top L) (hL : L top = []) :
    Buckets V U M r bhead bnext bnode z (top - 1) L :=
  { hB with
    le_top := fun _ hy => Nat.le_sub_one_of_lt (hB.lt_top hL hy)
    top_le := (Nat.sub_le _ _).trans hB.top_le }

/-- The first entry of the bucket `top` is removed, and its node leaves the set of the unscanned
nodes. -/
theorem Buckets.pop (hB : Buckets V U M r bhead bnext bnode z top L) {h : ℕ} {l : List ℕ}
    (hL : L top = h :: l) :
    Buckets V (U \ {bnode h}) M r (update bhead top (bnext h)) bnext bnode z top
      (update L top l) := by
  have hc := hB.chain top hB.top_le
  rw [hL] at hc
  have hsub : ∀ i, ∀ h', h' ∈ update L top l i → h' ∈ L i := by
    intro i h' hh'
    by_cases hi : i = top
    · subst hi
      rw [update_self] at hh'
      rw [hL]
      exact List.mem_cons_of_mem h hh'
    · rwa [update_of_ne hi] at hh'
  refine ⟨fun i hi => ?_, fun i hi h' hh' => hB.lt i hi h' (hsub i h' hh'),
    fun i hi j hj h' hh' hh'' => hB.disjoint i hi j hj h' (hsub i h' hh') (hsub j h' hh''),
    fun i hi h' hh' => hB.mem_nodes i hi h' (hsub i h' hh'),
    fun i hi h' hh' hU => hB.le_label i hi h' (hsub i h' hh') hU.1, fun y hy => ?_,
    fun y hy => hB.le_top y hy.1, hB.top_le⟩
  · by_cases hi' : i = top
    · subst hi'
      simpa using hc.2
    · simpa [hi'] using hB.chain i hi
  · obtain ⟨h', hh', hy'⟩ := hB.exists_entry y hy.1
    refine ⟨h', ?_, hy'⟩
    by_cases hr : r y = top
    · rw [hr, hL, List.mem_cons] at hh'
      rw [hr, update_self]
      exact hh'.resolve_left fun h'' => hy.2 (by rw [← hy', h'']; rfl)
    · rwa [update_of_ne hr]

/-- The node of the first entry of the bucket `top` has the largest label, if it is unscanned. -/
theorem Buckets.label_eq_top (hB : Buckets V U M r bhead bnext bnode z top L) {h : ℕ} {l : List ℕ}
    (hL : L top = h :: l) (hU : bnode h ∈ U) : r (bnode h) = top :=
  (hB.le_top _ hU).antisymm (hB.le_label top hB.top_le h (by simp [hL]) hU)

end

/-- `popBucket` finds an unscanned node `x` of largest label and removes it from the buckets. Each
entry pays for its removal, and each unit of `top` for its decrease. -/
theorem popBucket_spec {V U : Set ℕ} {M : ℕ} {L : ℕ → List ℕ} {s : Memory} {k D : ℕ}
    (hB : Buckets V U M (s.natArray "r") (s.natArray "bhead") (s.natArray "bnext")
      (s.natArray "bnode") (s.nat "z") (s.nat "top") L) (hU : U.Nonempty)
    (hdone : ∀ y ∈ V, s.natArray "done" y = 0 ↔ y ∈ U)
    (hk : 3 * s.nat "top" + 6 * bucketSize M L + 2 + D ≤ k) :
    wp popBucket (fun s' k' => ∃ x ∈ U, s'.nat "x" = x ∧
      (∀ y ∈ U, s.natArray "r" y ≤ s.natArray "r" x) ∧ ∃ L', Buckets V (U \ {x}) M (s'.natArray "r")
        (s'.natArray "bhead") (s'.natArray "bnext") (s'.natArray "bnode") (s'.nat "z")
        (s'.nat "top") L' ∧ 3 * s'.nat "top" + 6 * bucketSize M L' + D ≤ k') s k := by
  rw [popBucket, wp_seq, wp_setNat]
  refine ⟨by omega, wp_loop (fun t k' => ∃ L', t.natArray "r" = s.natArray "r" ∧
    t.natArray "done" = s.natArray "done" ∧ 3 * t.nat "top" + 6 * bucketSize M L' + 1 + D ≤ k' ∧
    ((t.nat "found" = 0 ∧ Buckets V U M (t.natArray "r") (t.natArray "bhead") (t.natArray "bnext")
        (t.natArray "bnode") (t.nat "z") (t.nat "top") L') ∨
      (t.nat "found" = 1 ∧ t.nat "x" ∈ U ∧
        (∀ y ∈ U, s.natArray "r" y ≤ s.natArray "r" (t.nat "x")) ∧
        Buckets V (U \ {t.nat "x"}) M (t.natArray "r") (t.natArray "bhead") (t.natArray "bnext")
        (t.natArray "bnode") (t.nat "z") (t.nat "top") L'))) ?_ ?_⟩
  · exact ⟨L, by simp, by simp, by simp; omega, .inl ⟨by simp, by simpa using hB⟩⟩
  rintro t k ⟨L, hr, hd, hk, ⟨hf, hB⟩ | ⟨hf, hx, hmax, hB⟩⟩
  · refine ⟨by omega, fun _ => ?_, fun h => absurd (by simp [hf]) h⟩
    rw [wp_cond]
    have hc := hB.chain _ hB.top_le
    by_cases hL : L (t.nat "top") = []
    · obtain ⟨y, hy⟩ := hU
      have := hB.lt_top hL hy
      refine ⟨by omega, fun _ => ?_, fun hb => absurd (hc.eq_zero_iff.2 hL) (by simpa using hb)⟩
      rw [wp_setNat]
      exact ⟨by omega, L, by simpa using hr, by simpa using hd, by simp; omega,
        .inl ⟨by simpa using hf, by simpa using hB.pred_top hL⟩⟩
    · have hp := mt hc.eq_zero_iff.1 hL
      obtain ⟨l, hL, -⟩ := hc.eq_cons hp
      have hsize := bucketSize_update L hB.top_le l
      rw [hL, List.length_cons] at hsize
      have hpop := hB.pop hL
      have hV := hB.mem_nodes _ hB.top_le _ (hL ▸ List.mem_cons_self)
      have hx := hB.label_eq_top hL
      have hdx := hdone _ hV
      rw [← hd] at hdx
      refine ⟨by omega, fun hb => absurd (by simpa using hb) hp, fun _ => ?_⟩
      simp only [wp_seq, wp_setNat, wp_setNatArray, wp_cond, wp_skip]
      refine ⟨by omega, by omega, by omega, fun hb => ⟨by omega, ?_⟩, fun hb => ⟨by omega, ?_⟩⟩
      · have hxU := hdx.1 (by simpa using hb)
        refine ⟨_, by simpa using hr, by simpa using hd, ?_, .inr ⟨by simp, by simpa using hxU, ?_,
          by simpa using hpop⟩⟩
        · simp; omega
        · intro y hy
          have := hB.le_top y hy
          rw [← hx hxU, hr] at this
          simpa using this
      · have hxU : t.natArray "bnode" (t.natArray "bhead" (t.nat "top") - 1) ∉ U :=
          fun h => hb (by simpa using hdx.2 h)
        rw [Set.sdiff_singleton_eq_self hxU] at hpop
        refine ⟨_, by simpa using hr, by simpa using hd, ?_, .inl ⟨by simpa using hf,
          by simpa using hpop⟩⟩
        simp; omega
  · exact ⟨by omega, fun h => absurd h (by simp [hf]), fun _ => ⟨_, hx, rfl, hmax, L, hB, by omega⟩⟩

end Nagamochi1992.Programs
