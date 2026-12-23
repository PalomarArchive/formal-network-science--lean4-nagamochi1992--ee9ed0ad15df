module

public import Nagamochi1992.Programs.Buckets
public import Nagamochi1992.Programs.Lists
public import Nagamochi1992.Programs.PartialScan

/-! # FOREST in linear time

The program keeps the unscanned nodes in buckets. Each scanned edge makes at most one new entry and
raises `top` by at most one, and each step of `popBucket` removes an entry or lowers `top`, so that
the total time is linear. -/

@[expose] public section

namespace Nagamochi1992.Programs

open Graph Program Function

/-! ### The scan of a list of pairs -/

section ScanPairs

variable {w : ℕ → ℕ} {done : ℕ → Prop} [DecidablePred done] {K L : List (ℕ × ℕ)}
  {l : (ℕ → ℕ) × (ℕ → ℕ)}

theorem scanPairs_append :
    scanPairs w done (K ++ L) l = scanPairs w done L (scanPairs w done K l) :=
  List.foldl_append

/-- The labels of the nodes only grow. -/
theorem le_scanPairs (y : ℕ) : l.1 y ≤ (scanPairs w done L l).1 y := by
  induction L generalizing l with
  | nil => exact le_rfl
  | cons a L ih =>
    refine le_trans ?_ ih
    dsimp only
    split_ifs
    · exact le_rfl
    · by_cases h : y = a.2
      · subst h; simp
      · simp [h]

end ScanPairs

/-! ### The scan of a node -/

/-- The labels after the scan of the edges of the entries of `l`, started with the memory `s`. -/
def scanEntries (s : Memory) (l : List ℕ) : (ℕ → ℕ) × (ℕ → ℕ) :=
  scanPairs (fun _ => 1) (fun y => s.natArray "done" y ≠ 0)
    (l.map fun h => (s.natArray "hedge" h, s.natArray "hto" h)) (s.natArray "r", s.natArray "q")

theorem scanEntries_concat (s : Memory) (l : List ℕ) (h : ℕ) :
    scanEntries s (l ++ [h]) =
      if s.natArray "done" (s.natArray "hto" h) ≠ 0 then scanEntries s l else
      (update (scanEntries s l).1 (s.natArray "hto" h)
          ((scanEntries s l).1 (s.natArray "hto" h) + 1),
        update (scanEntries s l).2 (s.natArray "hedge" h)
          ((scanEntries s l).1 (s.natArray "hto" h) + 1)) := by
  rw [scanEntries, List.map_append, scanPairs_append]
  rfl

/-- `scanNode` scans the entries of the list of `x`, in the order of the list. -/
theorem scanNode_spec {V U : Set ℕ} {M : ℕ} {L : ℕ → List ℕ} {s : Memory} {k D : ℕ} {l : List ℕ}
    (hB : Buckets V U M (s.natArray "r") (s.natArray "bhead") (s.natArray "bnext")
      (s.natArray "bnode") (s.nat "z") (s.nat "top") L)
    (hdone : ∀ y ∈ V, s.natArray "done" y = 0 ↔ y ∈ U)
    (hl : Chain (s.natArray "hnext") (s.natArray "hhead" (s.nat "x")) l)
    (hlV : ∀ h ∈ l, s.natArray "hto" h ∈ V) (hM : ∀ y ∈ U, (scanEntries s l).1 y ≤ M)
    (hk : 3 * s.nat "top" + 6 * bucketSize M L + 21 * l.length + 2 + D ≤ k) :
    wp scanNode (fun s' k' => s'.natArray "r" = (scanEntries s l).1 ∧
      s'.natArray "q" = (scanEntries s l).2 ∧ ∃ L', Buckets V U M (s'.natArray "r")
        (s'.natArray "bhead") (s'.natArray "bnext") (s'.natArray "bnode") (s'.nat "z")
        (s'.nat "top") L' ∧ 3 * s'.nat "top" + 6 * bucketSize M L' + D ≤ k') s k := by
  rw [scanNode, wp_seq, wp_setNat]
  refine ⟨by omega, wp_loop (fun t k' => ∃ l₁ l₂ L', l = l₁ ++ l₂ ∧
    Chain (s.natArray "hnext") (t.nat "h") l₂ ∧ t.natArray "r" = (scanEntries s l₁).1 ∧
    t.natArray "q" = (scanEntries s l₁).2 ∧ t.natArray "done" = s.natArray "done" ∧
    t.natArray "hto" = s.natArray "hto" ∧ t.natArray "hedge" = s.natArray "hedge" ∧
    t.natArray "hnext" = s.natArray "hnext" ∧
    Buckets V U M (t.natArray "r") (t.natArray "bhead") (t.natArray "bnext")
      (t.natArray "bnode") (t.nat "z") (t.nat "top") L' ∧
    3 * t.nat "top" + 6 * bucketSize M L' + 21 * l₂.length + 1 + D ≤ k') ?_ ?_⟩
  · exact ⟨[], l, L, rfl, by simpa using hl, rfl, rfl, rfl, rfl, rfl, rfl, by simpa using hB,
      by simp; omega⟩
  rintro t k ⟨l₁, l₂, L, rfl, hc, hr, hq, hd, hto, hhedge, hnext, hB, hk⟩
  refine ⟨by omega, fun hb => ?_, fun hb => ?_⟩
  · obtain ⟨h, hh⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 (by simpa using hb))
    rw [hh] at hc
    obtain ⟨l₂', rfl, hc'⟩ := chain_succ.1 hc
    rw [List.length_cons] at hk
    have hyV := hlV h (by simp)
    have hdy := hdone _ hyV
    have hstep := scanEntries_concat s l₁ h
    rw [← hr, ← hq] at hstep
    obtain ⟨y, hy⟩ : ∃ y, s.natArray "hto" h = y := ⟨_, rfl⟩
    rw [hy] at hyV hdy hstep
    simp only [wp_seq, wp_setNat, wp_setNatArray, wp_cond, wp_skip, pushBucket]
    refine ⟨by omega, by omega, fun hb => ?_, fun hb => ?_⟩
    · have hy0 : s.natArray "done" y = 0 := by simpa [hh, hto, hd, hy] using hb
      have hyU := hdy.1 hy0
      rw [ite_eq_right (by simpa using hy0)] at hstep
      -- the label of `y` stays at most `M`
      have hyM : t.natArray "r" y + 1 ≤ M := by
        refine le_trans ?_ (hM y hyU)
        rw [← List.singleton_append, ← List.append_assoc, scanEntries, List.map_append,
          scanPairs_append]
        refine le_trans ?_ (le_scanPairs y)
        change _ ≤ (scanEntries s (l₁ ++ [h])).1 y
        rw [hstep]
        simp
      have hsize := bucketSize_update L hyM (t.nat "z" :: L (t.natArray "r" y + 1))
      rw [List.length_cons] at hsize
      have hpush := fun top' h₁ h₂ h₃ => hB.push (y := y) (top' := top') hyM
        (fun _ => ⟨hyU, Nat.le_succ _⟩) h₁ h₂ h₃
      rw [Set.insert_eq_of_mem hyU, Set.insert_eq_of_mem hyV] at hpush
      simp [hh, hto, hhedge, hd, hy, hnext]
      have hrt := hB.le_top y hyU
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun hlt => ?_,
        fun hlt => ?_⟩
      · exact ⟨by omega, by omega, l₁ ++ [h], l₂', by simp, hc', by rw [hstep], by rw [hstep], _,
          hpush _ (by omega) le_rfl hyM, by omega⟩
      · exact ⟨by omega, by omega, l₁ ++ [h], l₂', by simp, hc', by rw [hstep], by rw [hstep], _,
          hpush _ le_rfl hlt hB.top_le, by omega⟩
    · have hy0 : s.natArray "done" y ≠ 0 := by simpa [hh, hto, hd, hy] using hb
      rw [ite_eq_left hy0] at hstep
      refine ⟨by omega, by omega, l₁ ++ [h], l₂', L, by simp, by simpa [hh, hnext] using hc',
        by simpa [hstep] using hr, by simpa [hstep] using hq, by simpa using hd, by simpa using hto,
        by simpa using hhedge, by simpa using hnext, by simpa using hB, by simp; omega⟩
  · have : l₂ = [] := hc.eq_zero_iff.1 (by simpa using hb)
    subst this
    rw [List.append_nil]
    exact ⟨hr, hq, L, hB, by omega⟩

/-! ### The iterations of FOREST -/

/-- The lists of incident edges depend only on the arrays that represent them. -/
theorem HasLists.congr {s s' : Memory} {H : Graph ℕ ℕ} {adj : ℕ → List ℕ} (h : HasLists s H adj)
    (h₁ : s'.natArray "hnext" = s.natArray "hnext") (h₂ : s'.natArray "hhead" = s.natArray "hhead")
    (h₃ : s'.natArray "hedge" = s.natArray "hedge") (h₄ : s'.natArray "hto" = s.natArray "hto") :
    HasLists s' H adj :=
  ⟨by rw [h₁, h₂]; exact h.chain, by rw [h₃]; exact h.nodup, by rw [h₃, h₄]; exact h.mem_iff,
    h.sum_length_le⟩

/-- What the counter `c` of the nodes scanned with the label `0` says of the scanned nodes `p`: it
is `0` before the first scan and positive after it, and it is at most `1` if and only if each node
of `p` other than the first had a positive label. -/
def CountsZeros (H : Graph ℕ ℕ) (p : List ℕ) (c : ℕ) : Prop :=
  (p = [] → c = 0) ∧ (p ≠ [] → 1 ≤ c ∧ (c ≤ 1 ↔ ∀ p₁ x p₂, p = p₁ ++ x :: p₂ → p₁ ≠ [] →
    0 < backWeight H (fun _ => 1 : ℕ → ℕ) p₁ x))

theorem CountsZeros.concat {H : Graph ℕ ℕ} {p : List ℕ} {c : ℕ} (h : CountsZeros H p c) (x : ℕ) :
    CountsZeros H (p ++ [x])
      (if backWeight H (fun _ => 1 : ℕ → ℕ) p x = 0 then c + 1 else c) := by
  refine ⟨by simp, fun _ => ?_⟩
  by_cases hp : p = []
  · subst hp
    simp only [backWeight_nil, ite_true, h.1 rfl, List.nil_append]
    refine ⟨le_rfl, iff_of_true le_rfl fun p₁ y p₂ hp hp₁ => ?_⟩
    have := congrArg List.length hp
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    exact absurd (List.length_eq_zero_iff.1 (by omega)) hp₁
  · obtain ⟨h₁, h₂⟩ := h.2 hp
    split_ifs with h0
    · refine ⟨by omega, iff_of_false (by omega) fun h => ?_⟩
      exact absurd h0 (h p x [] rfl hp).ne'
    · refine ⟨h₁, h₂.trans ⟨fun h p₁ y p₂ hp hp₁ => ?_, fun h p₁ y p₂ hp hp₁ => ?_⟩⟩
      · rcases List.eq_nil_or_concat p₂ with rfl | ⟨p₂, z, rfl⟩
        · obtain ⟨rfl, hxy⟩ := List.append_inj' hp rfl
          rw [← List.singleton_inj.1 hxy]
          exact Nat.pos_of_ne_zero h0
        · refine h p₁ y p₂ ?_ hp₁
          rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at hp
          exact (List.append_inj' hp rfl).1
      · exact h p₁ y (p₂ ++ [x]) (by simp [hp]) hp₁

/-- The memory between two iterations of FOREST on `H`: the nodes of `p` have been scanned. -/
structure ForestMemory (s : Memory) (H : Graph ℕ ℕ) (adj : ℕ → List ℕ) (p : List ℕ)
    (L : ℕ → List ℕ) : Prop where
  lists : HasLists s H adj
  scan : PartialScan H (fun _ => 1) p (s.natArray "r") (s.natArray "q")
  done_iff : ∀ y ∈ V(H), s.natArray "done" y = 0 ↔ y ∉ p
  buckets : Buckets V(H) {y | y ∈ V(H) ∧ y ∉ p} E(H).ncard (s.natArray "r") (s.natArray "bhead")
    (s.natArray "bnext") (s.natArray "bnode") (s.nat "z") (s.nat "top") L
  comps : CountsZeros H p (s.nat "comps")

/-- The counter `j` of the iterations is not a variable of FOREST. -/
theorem ForestMemory.setNat_j {s : Memory} {H : Graph ℕ ℕ} {adj : ℕ → List ℕ} {p : List ℕ}
    {L : ℕ → List ℕ} (hs : ForestMemory s H adj p L) (v : ℕ) :
    ForestMemory (s.setNat "j" v) H adj p L :=
  ⟨hs.lists.congr rfl rfl rfl rfl, hs.scan, hs.done_iff, by simpa using hs.buckets,
    by simpa using hs.comps⟩

/-- An iteration of FOREST scans one more node. -/
theorem ForestMemory.iteration {H : Graph ℕ ℕ} (hH : IsMultigraph H) {s : Memory}
    {adj : ℕ → List ℕ} {p : List ℕ} {L : ℕ → List ℕ} {k D : ℕ} (hs : ForestMemory s H adj p L)
    (hp : p.length < V(H).ncard)
    (hk : 3 * s.nat "top" + 6 * bucketSize E(H).ncard L +
      21 * (2 * E(H).ncard - (p.map fun x => (adj x).length).sum) + 7 + D ≤ k) :
    wp (popBucket ;;
      .cond ("r"⟪"x"⟫ =ₙ 𝟎) ("comps" ≔ .succ "comps") .skip ;;
      "done"⟦"x"⟧ ≔ 𝟏 ;;
      scanNode) (fun s' k' => ∃ p' L', p'.length = p.length + 1 ∧ ForestMemory s' H adj p' L' ∧
        3 * s'.nat "top" + 6 * bucketSize E(H).ncard L' +
          21 * (2 * E(H).ncard - (p'.map fun x => (adj x).length).sum) + D ≤ k') s k := by
  have hU : {y | y ∈ V(H) ∧ y ∉ p}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at h
    have hsub : V(H) ⊆ ↑p.toFinset := fun y hy => by
      by_contra hyp
      exact h y ⟨hy, by simpa using hyp⟩
    have := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at this
    exact absurd (this.trans p.toFinset_card_le) (by omega)
  rw [wp_seq]
  refine wp_call (popBucket_spec (D := 21 * (2 * E(H).ncard -
    (p.map fun x => (adj x).length).sum) + 5 + D) hs.buckets hU (fun y hy => ?_) (by omega)) ?_
  · rw [hs.done_iff y hy]
    exact ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩
  rintro t k₁ ⟨x, ⟨hxV, hxp⟩, hx, hmax, L₁, hB, hk₁⟩ hf
  have hr := hf.natArray "r" (by decide)
  have hq := hf.natArray "q" (by decide)
  have hd := hf.natArray "done" (by decide)
  have hto := hf.natArray "hto" (by decide)
  have hhedge := hf.natArray "hedge" (by decide)
  have hnext := hf.natArray "hnext" (by decide)
  have hhead := hf.natArray "hhead" (by decide)
  have hcomps := hf.nat "comps" (by decide)
  have hU' : {y | y ∈ V(H) ∧ y ∉ p} \ {x} = {y | y ∈ V(H) ∧ y ∉ p ++ [x]} := by
    ext y
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, List.mem_append,
      List.mem_singleton]
    tauto
  rw [hU'] at hB
  have hmax' : ∀ y ∈ V(H), y ∉ p → s.natArray "r" y ≤ s.natArray "r" x :=
    fun y hy hyp => hmax y ⟨hy, hyp⟩
  -- the scan of `x`, whatever the value of `comps`
  have key : ∀ c k₂, CountsZeros H (p ++ [x]) c → k₁ ≤ k₂ + 2 →
      wp ("done"⟦"x"⟧ ≔ 𝟏 ;; scanNode) (fun s' k' => ∃ p' L', p'.length = p.length + 1 ∧
        ForestMemory s' H adj p' L' ∧ 3 * s'.nat "top" + 6 * bucketSize E(H).ncard L' +
          21 * (2 * E(H).ncard - (p'.map fun x => (adj x).length).sum) + D ≤ k')
        (t.setNat "comps" c) k₂ := by
    intro c k₂ hc hk₂
    rw [wp_seq, wp_setNatArray]
    refine ⟨by omega, ?_⟩
    obtain ⟨u, hu⟩ : ∃ u, (t.setNat "comps" c).setNatArray "done"
      (NatExpr.eval (t.setNat "comps" c) "x") (NatExpr.eval (t.setNat "comps" c) 𝟏) = u := ⟨_, rfl⟩
    have hur : u.natArray "r" = s.natArray "r" := by simp [← hu, hr]
    have huq : u.natArray "q" = s.natArray "q" := by simp [← hu, hq]
    have hud : ∀ y, u.natArray "done" y = if y = x then 1 else s.natArray "done" y := by
      intro y
      simp [← hu, hd, hx, update_apply]
    have hul : HasLists u H adj :=
      hs.lists.congr (by simp [← hu, hnext]) (by simp [← hu, hhead]) (by simp [← hu, hhedge])
        (by simp [← hu, hto])
    have hdone : ∀ y ∈ V(H), u.natArray "done" y = 0 ↔ y ∉ p ++ [x] := by
      intro y hy
      rw [hud, List.mem_append, List.mem_singleton]
      split_ifs with hyx
      · simp [hyx]
      · simp [hyx, hs.done_iff y hy]
    have hscan : PartialScan H (fun _ => 1) (p ++ [x]) (scanEntries u (adj x)).1
        (scanEntries u (adj x)).2 := by
      rw [scanEntries, hur, huq]
      refine hs.scan.append hH hxV hxp hmax' ?_ (fun e y => ?_) fun y hy => ?_
      · rw [List.map_map]
        exact hul.nodup x hxV
      · rw [← hul.mem_iff x hxV, List.mem_map]
        simp only [Prod.mk.injEq]
      · rw [ne_eq, hdone y hy, not_not, List.mem_append, List.mem_singleton]
    have hsum := hs.lists.sum_length_le (p ++ [x]) hscan.nodup hscan.subset
    have hsum' : ((p ++ [x]).map fun x => (adj x).length).sum =
        (p.map fun x => (adj x).length).sum + (adj x).length := by simp
    rw [hu]
    refine wp_call (scanNode_spec (V := V(H)) (U := {y | y ∈ V(H) ∧ y ∉ p ++ [x]})
      (M := E(H).ncard) (L := L₁) (l := adj x)
      (D := 21 * (2 * E(H).ncard - ((p ++ [x]).map fun x => (adj x).length).sum) + D)
      ?_ (fun y hy => ?_) ?_ (fun h hh => ?_) (fun y hy => ?_) ?_) ?_
    · simpa [← hu] using hB
    · rw [hdone y hy]
      exact ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩
    · have hux : u.nat "x" = x := by simp [← hu, hx]
      rw [hux]
      exact hul.chain x hxV
    · exact ((hul.mem_iff x hxV _ _).1 ⟨h, hh, rfl, rfl⟩).right_mem
    · rw [hscan.r_eq y hy.1 hy.2, backWeight_one hH]
      exact Set.ncard_le_ncard (fun e ⟨_, _, he⟩ => he.edge_mem) hH.finite_edgeSet
    · have hut : u.nat "top" = t.nat "top" := by simp [← hu]
      rw [hut]
      omega
    · rintro v k₃ ⟨hvr, hvq, L', hB', hk₃⟩ hf'
      refine ⟨p ++ [x], L', by simp, ⟨?_, by rw [hvr, hvq]; exact hscan, ?_, hB', ?_⟩, by omega⟩
      · exact hul.congr (hf'.natArray _ (by decide)) (hf'.natArray _ (by decide))
          (hf'.natArray _ (by decide)) (hf'.natArray _ (by decide))
      · rw [hf'.natArray "done" (by decide)]
        exact hdone
      · rw [hf'.nat "comps" (by decide)]
        simpa [← hu] using hc
  have hcount := hs.comps.concat x
  rw [← hs.scan.r_eq x hxV hxp] at hcount
  rw [wp_seq, wp_cond]
  refine ⟨by omega, fun hb => ?_, fun hb => ?_⟩
  · have h0 : s.natArray "r" x = 0 := by simpa [hx, hr] using hb
    rw [ite_eq_left h0] at hcount
    rw [wp_setNat]
    refine ⟨by omega, key _ _ ?_ (by omega)⟩
    simpa [hcomps] using hcount
  · have h0 : s.natArray "r" x ≠ 0 := by simpa [hx, hr] using hb
    rw [ite_eq_right h0, ← hcomps] at hcount
    have ht : t.setNat "comps" (t.nat "comps") = t := by simp [Memory.setNat]
    have := key _ (k₁ - 1 - 1) hcount (by omega)
    rw [ht] at this
    rw [wp_skip]
    exact ⟨by omega, this⟩

/-! ### The preparation of the buckets -/

/-- The buckets `0, …, M` are emptied. -/
theorem clearBuckets_spec {s : Memory} {k M : ℕ} (hM : s.nat "M" = M)
    (hk : 3 * M + 5 ≤ k) :
    wp ("j" ≔ 𝟎 ;; .loop ("j" <ₙ .succ "M") ("bhead"⟦"j"⟧ ≔ 𝟎 ;; "j" ≔ .succ "j"))
      (fun s' k' => (∀ i ≤ M, s'.natArray "bhead" i = 0) ∧ k ≤ k' + (3 * M + 5)) s k := by
  rw [wp_seq, wp_setNat]
  refine ⟨by omega, wp_loop (fun t k' => t.nat "j" ≤ M + 1 ∧ t.nat "M" = M ∧
    (∀ i < t.nat "j", t.natArray "bhead" i = 0) ∧
    k = k' + 3 * t.nat "j" + 1) (by simp [hM]; omega) ?_⟩
  rintro t k' ⟨hj, hM', ht, hk'⟩
  refine ⟨by omega, fun hb => ?_, fun hb => ?_⟩
  · have hj' : t.nat "j" ≤ M := by simpa [hM', Nat.lt_succ_iff] using hb
    simp only [wp_seq, wp_setNat, wp_setNatArray]
    refine ⟨by omega, by omega, by simpa using hj', by simpa using hM', fun i hi => ?_, ?_⟩
    · have hi' : i ≤ t.nat "j" := by simpa [Nat.lt_succ_iff] using hi
      by_cases h : i = t.nat "j"
      · simp [h]
      · simpa [h] using ht i (by omega)
    · simp; omega
  · have hj' : M < t.nat "j" := by simpa [hM'] using hb
    exact ⟨fun i hi => ht i (by omega), by omega⟩

/-- Each node enters the bucket `0`. -/
theorem fillBuckets_spec {s : Memory} {N M : ℕ} (hN : s.nat "N" = N)
    (hinj : Set.InjOn (s.natArray "node") {j | j < N})
    (hb : ∀ i ≤ M, s.natArray "bhead" i = 0) :
    Within (forLt "j" "N" (
      "y" ≔ "node"⟪"j"⟫ ;; "r"⟦"y"⟧ ≔ 𝟎 ;; "done"⟦"y"⟧ ≔ 𝟎 ;; pushBucket)) s (9 * N + 2)
      fun s' => (∀ y ∈ s.natArray "node" '' {j | j < N},
        s'.natArray "r" y = 0 ∧ s'.natArray "done" y = 0) ∧
        ∃ L, bucketSize M L = N ∧ Buckets (s.natArray "node" '' {j | j < N})
          (s.natArray "node" '' {j | j < N}) M (s'.natArray "r") (s'.natArray "bhead")
          (s'.natArray "bnext") (s'.natArray "bnode") (s'.nat "z") 0 L := by
  refine (Within.forLt (c := 7) (fun j t => t.natArray "node" = s.natArray "node" ∧
    (∀ y ∈ s.natArray "node" '' {i | i < j}, t.natArray "r" y = 0 ∧ t.natArray "done" y = 0) ∧
    ∃ L, bucketSize M L = j ∧ Buckets (s.natArray "node" '' {i | i < j})
      (s.natArray "node" '' {i | i < j}) M (t.natArray "r") (t.natArray "bhead")
      (t.natArray "bnext") (t.natArray "bnode") (t.nat "z") 0 L) (by decide) hN ?_ ?_).mono le_rfl
    fun _ h => h.1.2
  · refine ⟨rfl, by simp, fun _ => [], by simp [bucketSize], ?_⟩
    simpa using buckets_empty hb
  · rintro j t hj hj' hN' ⟨hnode, hzero, L, hL, hB⟩
    obtain ⟨y, hy⟩ : ∃ y, s.natArray "node" j = y := ⟨_, rfl⟩
    have hyV : y ∉ s.natArray "node" '' {i | i < j} := by
      rintro ⟨i, hi, hiy⟩
      have hi' : i < j := hi
      exact hi'.ne (hinj (hi'.trans hj) hj (hiy.trans hy.symm))
    have himage : s.natArray "node" '' {i | i < j + 1} =
        insert y (s.natArray "node" '' {i | i < j}) := by
      rw [← hy, ← Set.image_insert_eq]
      congr 1
      ext i
      simp [le_iff_eq_or_lt]
    have hsize := bucketSize_update L (Nat.zero_le M) (t.nat "z" :: L 0)
    rw [List.length_cons, hL] at hsize
    have hpush := hB.push (y := y) (top' := 0) (Nat.zero_le M) (fun h => absurd h hyV) le_rfl
      le_rfl (Nat.zero_le M)
    rw [himage]
    apply Within.of_wp
    simp only [pushBucket, wp_seq, wp_setNat, wp_setNatArray]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by simp [hj'],
      by simp [hN'], by simp [hnode], fun x hx => ?_, update L 0 (t.nat "z" :: L 0), by omega, ?_⟩
    · by_cases hxy : x = y
      · simp [hxy, hnode, hj', hy]
      · simpa [hxy, hnode, hj', hy] using hzero x (hx.resolve_left hxy)
    · simpa [hnode, hj', hy] using hpush

/-! ### FOREST -/

/-- `wp_seq` for programs in sequence, whichever two are read first. -/
private theorem wp_seq_assoc {P P' P'' : Program} {Q : Memory → ℕ → Prop} {s : Memory} {k : ℕ} :
    wp (P ;; P' ;; P'') Q s k ↔ wp (P ;; P') (wp P'' Q) s k := by
  have h : wp (P' ;; P'') Q = wp P' (wp P'' Q) := by
    funext s k
    exact propext wp_seq
  rw [wp_seq, wp_seq, h]

/-- `forest` computes the labels of a scan of the current graph with unit weights in time
`O(|V| + |E|)`, and `comps` is at most `1` if and only if the graph is connected. -/
theorem forest_spec : ∃ C : ℕ, ∀ (s : Memory) (H : Graph ℕ ℕ), IsMultigraph H → Current s H →
    Within forest s (C * (V(H).ncard + E(H).ncard)) fun s' =>
      (∃ l, IsScan H (fun _ => 1) l (s'.natArray "q")) ∧ (s'.nat "comps" ≤ 1 ↔ Connected H) := by
  obtain ⟨C, hC⟩ := buildLists_spec
  refine ⟨C + 60, fun s H hH hs => ?_⟩
  obtain ⟨M, hM⟩ : ∃ M, E(H).ncard = M := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, V(H).ncard = N := ⟨_, rfl⟩
  have hsM := hs.ncard_edgeSet
  have hsN := hs.ncard_vertexSet
  have hN₂ := hH.two_le_ncard
  have hlists := hC s H hH hs
  rw [hN] at hN₂ hsN hlists
  rw [hM] at hsM hlists
  rw [hM, hN, Nat.add_mul]
  obtain ⟨T, hT⟩ : ∃ T, C * (N + M) = T := ⟨_, rfl⟩
  rw [hT] at hlists ⊢
  apply Within.of_wp
  rw [forest, wp_seq]
  refine hlists.wp (by omega) ?_
  rintro s₁ k₁ ⟨adj, hadj⟩ hf₁ hk₁
  have hcurr : Current s₁ H := hs.frame hf₁ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have hnode := hcurr.bijOn_node
  have hsN₁ := hcurr.ncard_vertexSet
  have hsM₁ := hcurr.ncard_edgeSet
  rw [hN] at hsN₁
  rw [hM] at hsM₁
  rw [← hsN₁] at hnode
  -- the buckets
  rw [wp_seq_assoc]
  refine wp_call (clearBuckets_spec hsM₁.symm (by omega)) ?_
  rintro s₂ k₂ ⟨hb₂, hk₂⟩ hf₂
  rw [wp_seq, wp_setNat, wp_seq]
  refine ⟨by omega, ?_⟩
  have hnode₂ := hf₂.natArray "node" (by decide)
  rw [← hnode₂] at hnode
  refine (fillBuckets_spec (s := s₂.setNat "z" _) (N := N) (M := M)
    (by simp [hf₂.nat "N" (by decide), hsN₁]) (by simpa using hnode.injOn)
    (by simpa using hb₂)).wp (by omega) ?_
  rintro s₃ k₃ ⟨hzero, L, hL, hB⟩ hf₃ hk₃
  simp only [Memory.natArray_setNat, hnode.image_eq] at hzero hB
  simp only [wp_seq, wp_setNat]
  refine ⟨by omega, by omega, ?_⟩
  -- the scan of the nodes
  refine wp_forLt (N := N) (fun j t k => ∃ p L, p.length = j ∧ ForestMemory t H adj p L ∧
    3 * t.nat "top" + 6 * bucketSize E(H).ncard L +
      21 * (2 * E(H).ncard - (p.map fun x => (adj x).length).sum) + (9 * (N - j) + 1) ≤ k)
    (by decide) ?_ ⟨by omega, [], L, rfl, .setNat_j ?_ 0, ?_⟩ ?_ ?_
  · simp [hf₃.nat "N" (by decide), hf₂.nat "N" (by decide), hsN₁]
  · refine ⟨?_, partialScan_nil fun y hy => by simpa using (hzero y hy).1,
      fun y hy => by simpa using (hzero y hy).2, ?_, by simp [CountsZeros]⟩
    · exact hadj.congr
        (by simp [hf₃.natArray "hnext" (by decide), hf₂.natArray "hnext" (by decide)])
        (by simp [hf₃.natArray "hhead" (by decide), hf₂.natArray "hhead" (by decide)])
        (by simp [hf₃.natArray "hedge" (by decide), hf₂.natArray "hedge" (by decide)])
        (by simp [hf₃.natArray "hto" (by decide), hf₂.natArray "hto" (by decide)])
    · simpa [hM] using hB
  · simp [hM, hL]
    omega
  · rintro j t k₄ hj hj' hN' ⟨p, L, rfl, hs, hk₄⟩
    refine ⟨by omega, wp_call (hs.iteration hH (D := 9 * (N - (p.length + 1)) + 1 + 1) (by omega)
      (by omega)) ?_⟩
    rintro t' k₅ ⟨p', L', hp', hs', hk₅⟩ hf
    refine ⟨(hf.nat "j" (by decide)).trans hj', (hf.nat "N" (by decide)).trans hN', by omega,
      p', L', hp', hs'.setNat_j _, ?_⟩
    simp
    omega
  · rintro t k₄ - - ⟨p, L, hp, hs, hk₄⟩
    have hpV : ∀ x ∈ V(H), x ∈ p := by
      have hsub : (↑p.toFinset : Set ℕ) ⊆ V(H) := fun x hx => hs.scan.subset x (by simpa using hx)
      have heq := Set.eq_of_subset_of_ncard_le hsub (by
        rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hs.scan.nodup, hp, hN])
        hH.finite_vertexSet
      intro x hx
      rw [← heq] at hx
      simpa using hx
    have hscan := hs.scan.isScan hpV
    have hp0 : p ≠ [] := List.length_pos_iff.1 (by omega)
    exact ⟨by omega, ⟨p, hscan⟩, (hs.comps.2 hp0).2.trans
      (hscan.connected_iff hH fun _ _ => Nat.one_pos).symm⟩

end Nagamochi1992.Programs
