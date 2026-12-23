module

public import Nagamochi1992.Programs.ContractNodes

/-! # The loop of TESTEC and MINCUT

`contractions measure choose` contracts the current graph until two nodes are left, or until the
minimum degree is `0`. TESTEC and MINCUT differ in the values that they compare, natural numbers or
real numbers, and in the programs `measure` and `choose`. `Procedure` gathers what the loop needs to
know of them, and `Procedure.contractions_spec` is the common specification: the loop ends with the
best cut that it met and its value, and either this value is `0`, or the loop is a run of the
procedure of the paper. -/

@[expose] public section

namespace Nagamochi1992.Programs

open Graph Program

/-! ### The parts common to TESTEC and MINCUT -/

/-- The rule of sequences, as an equality of postconditions. -/
private theorem wp_seq_eq (P P' : Program) (Q : Memory → ℕ → Prop) :
    wp (.seq P P') Q = wp P (wp P' Q) := by
  ext s k
  exact wp_seq

/-- `record` marks the nodes of the input contracted into `wmin`, if `better` says so. -/
private theorem record_spec (s : Memory) :
    Within record s (4 * s.nat "n" + 5) fun s' =>
      (0 < s.nat "better" → s'.nat "has" ≠ 0 ∧ ∀ i < s.nat "n", s'.natArray "side" i =
        if s.natArray "rep" i = s.nat "wmin" then 1 else 0) ∧
      (¬ 0 < s.nat "better" → s'.nat "has" = s.nat "has" ∧
        s'.natArray "side" = s.natArray "side") := by
  refine Within.of_wp ?_
  simp only [record, wp_cond, wp_seq, wp_setNat, wp_skip, NatExpr.eval, Test.Holds]
  refine ⟨by omega, fun hb => ⟨by omega, ?_⟩, fun hb => ⟨by omega, by simp [hb]⟩⟩
  refine (Within.forLt (c := 2) (N := s.nat "n") (fun j s' => s'.nat "has" = 1 ∧
    s'.nat "wmin" = s.nat "wmin" ∧ s'.natArray "rep" = s.natArray "rep" ∧
    ∀ i < j, s'.natArray "side" i = if s.natArray "rep" i = s.nat "wmin" then 1 else 0)
    (by decide) (by simp) (by simp) ?_).wp (by omega) fun s' k' h _ _ => ?_
  · rintro j s₁ hj hi hn ⟨hh, hw, hrep, hside⟩
    refine Within.of_wp ?_
    have hold : ∀ i < j + 1, i ≠ j → s₁.natArray "side" i =
        if s.natArray "rep" i = s.nat "wmin" then 1 else 0 := fun i hi hij => hside i (by omega)
    by_cases h : s.natArray "rep" j = s.nat "wmin"
    · simp only [wp_cond, wp_setNatArray, NatExpr.eval, Test.Holds, hi, hw, hrep, h,
        true_implies, not_true_eq_false, false_implies, and_true]
      refine ⟨by omega, by omega, by simpa using hi, by simpa using hn, by simpa using hh,
        by simpa using hw, by simpa using hrep, fun i hij => ?_⟩
      by_cases hij' : i = j
      · subst hij'
        simp [h]
      · simpa [Function.update_of_ne hij'] using hold i hij hij'
    · simp only [wp_cond, wp_setNatArray, NatExpr.eval, Test.Holds, hi, hw, hrep, h,
        not_false_eq_true, true_implies, false_implies, true_and]
      refine ⟨by omega, by omega, by simpa using hi, by simpa using hn, by simpa using hh,
        by simpa using hw, by simpa using hrep, fun i hij => ?_⟩
      by_cases hij' : i = j
      · subst hij'
        simp [h]
      · simpa [Function.update_of_ne hij'] using hold i hij hij'
  · obtain ⟨⟨hh, -, -, hside⟩, -, -⟩ := h
    exact ⟨fun _ => ⟨by omega, hside⟩, fun h => absurd hb h⟩

private theorem setGo_spec (s : Memory) :
    Within setGo s 5 fun s' => 0 < s'.nat "go" ↔ 2 < s.nat "N" ∧ 0 < s.nat "pos" := by
  refine Within.of_wp ?_
  by_cases hN : 2 < s.nat "N" <;> by_cases hp : 0 < s.nat "pos" <;>
    simp [setGo, wp_cond, hN, hp]

/-- At the beginning, each node of the input is contracted into itself. -/
private theorem initRep_spec (s : Memory) :
    Within (forLt "i" "n" ("rep"⟦"i"⟧ ≔ "i")) s (3 * s.nat "n" + 2) fun s' =>
      ∀ i < s.nat "n", s'.natArray "rep" i = i := by
  refine (Within.forLt (c := 1) (fun j s' => ∀ i < j, s'.natArray "rep" i = i)
    (by decide) rfl (by simp) ?_).mono le_rfl fun s' h' => h'.1
  rintro j s₁ hj hi hn hrep
  refine Within.of_wp ?_
  simp only [wp_setNatArray, NatExpr.eval, hi]
  refine ⟨le_rfl, by simpa using hi, by simpa using hn, fun i hij => ?_⟩
  by_cases hij' : i = j
  · simp [hij']
  · simpa [Function.update_of_ne hij'] using hrep i (by omega)

/-! ### What the loop relies on -/

/-- The registers and arrays that hold the current graph, the contractions done and the capacities
are the same in both memories. -/
structure SameGraph (s s' : Memory) : Prop where
  n : s'.nat "n" = s.nat "n"
  N : s'.nat "N" = s.nat "N"
  M : s'.nat "M" = s.nat "M"
  node : s'.natArray "node" = s.natArray "node"
  eid : s'.natArray "eid" = s.natArray "eid"
  a : s'.natArray "a" = s.natArray "a"
  b : s'.natArray "b" = s.natArray "b"
  rep : s'.natArray "rep" = s.natArray "rep"
  w : s'.realArray "w" = s.realArray "w"

/-- Besides, the marks of the best cut are the same in both memories. -/
structure Kept (s s' : Memory) : Prop extends SameGraph s s' where
  has : s'.nat "has" = s.nat "has"
  side : s'.natArray "side" = s.natArray "side"

theorem SameGraph.trans {s s' s'' : Memory} (h : SameGraph s s') (h' : SameGraph s' s'') :
    SameGraph s s'' :=
  ⟨h'.n.trans h.n, h'.N.trans h.N, h'.M.trans h.M, h'.node.trans h.node, h'.eid.trans h.eid,
    h'.a.trans h.a, h'.b.trans h.b, h'.rep.trans h.rep, h'.w.trans h.w⟩

theorem Current.sameGraph {s s' : Memory} {H : Graph ℕ ℕ} (h : Current s H)
    (hs : SameGraph s s') : Current s' H :=
  h.congr hs.N hs.M hs.node hs.eid hs.a hs.b

/-- The marks depend only on the number of nodes and the array `side`. -/
private theorem markedSide_congr {s s' : Memory} (hn : s'.nat "n" = s.nat "n")
    (hside : s'.natArray "side" = s.natArray "side") : markedSide s' = markedSide s := by
  rw [markedSide, markedSide, hn, hside]

/-- A procedure of the paper, TESTEC or MINCUT, on the input `H` with the capacities `w`, and the
programs `measure` and `choose` that make `contractions measure choose` a program for it. The values
of cuts are in `T`, and `read` reads them in the two registers of a name. The programs take at most
`B` steps on the graphs that are not larger than `H`. -/
structure Procedure (T : Type*) [LinearOrder T] [OrderTop T] [Zero T] (measure choose : Program)
    (H : Graph ℕ ℕ) (w : ℕ → ℝ) (B : ℕ) where
  /-- The multigraphs, or the networks. -/
  Good : Graph ℕ ℕ → Prop
  /-- The value of the registers of a name. -/
  read : ℕ → ℝ → T
  /-- `δ(G')`. -/
  degree : Graph ℕ ℕ → T
  /-- The value of a set of edges. -/
  size : Set ℕ → T
  /-- The runs of the loop of the paper. -/
  Loop : ℕ → Graph ℕ ℕ → T → Set ℕ → T → Set ℕ → Prop
  /-- The loop can contract the edge. -/
  Choice : Graph ℕ ℕ → ℕ → Prop
  isMultigraph : ∀ {H'}, Good H' → IsMultigraph H'
  good_contract : ∀ {H' e x y}, Good H' → 3 ≤ V(H').ncard → H'.IsLink e x y →
    Good (contract H' x y)
  degree_lt_top : ∀ H', degree H' < ⊤
  iteration : ∀ {i H' k k₁ F F' F₁ e x y v}, Good H' → 3 ≤ V(H').ncard → Choice H' e →
    H'.IsLink e x y → v ∈ V(H') → size (H'.edgeCut {v}) = degree H' →
      (degree H' < k → F' = H'.edgeCut {v}) → (¬ degree H' < k → F' = F) →
        Loop i (contract H' x y) (min k (degree H')) F' k₁ F₁ → Loop (i + 1) H' k F k₁ F₁
  conclusion : ∀ {H' k F F' v}, Good H' → V(H').ncard = 2 → v ∈ V(H') →
    (degree H' < k → F' = H'.edgeCut {v}) → (¬ degree H' < k → F' = F) →
      Loop 0 H' k F (min k (degree H')) F'
  measure_kept : ∀ {s s'}, Frame measure s s' → Kept s s'
  choose_kept : ∀ {s s'}, Frame choose s s' →
    Kept s s' ∧ s'.nat "k" = s.nat "k" ∧ s'.real "k" = s.real "k"
  measure_spec : ∀ {s H'}, Good H' → Current s H' → s.realArray "w" = w →
    V(H').ncard ≤ V(H).ncard → E(H').ncard ≤ E(H).ncard → Within measure s B fun s' =>
      s'.nat "wmin" ∈ V(H') ∧ size (H'.edgeCut {s'.nat "wmin"}) = degree H' ∧
      read (s'.nat "d") (s'.real "d") = degree H' ∧
      (0 < s'.nat "better" ↔ s.nat "has" = 0 ∨ degree H' < read (s.nat "k") (s.real "k")) ∧
      (s.nat "has" = 0 ∨ degree H' < read (s.nat "k") (s.real "k") →
        read (s'.nat "k") (s'.real "k") = degree H') ∧
      (¬ (s.nat "has" = 0 ∨ degree H' < read (s.nat "k") (s.real "k")) →
        read (s'.nat "k") (s'.real "k") = read (s.nat "k") (s.real "k")) ∧
      (0 < s'.nat "pos" ↔ 0 < degree H')
  choose_spec : ∀ {s H'}, Good H' → Current s H' → s.realArray "w" = w →
    V(H').ncard ≤ V(H).ncard → E(H').ncard ≤ E(H).ncard → 0 < degree H' →
      read (s.nat "d") (s.real "d") = degree H' → Within choose s B fun s' =>
        ∃ e, H'.IsLink e (s'.nat "x") (s'.nat "y") ∧ Choice H' e

namespace Procedure

variable {T : Type*} [LinearOrder T] [OrderTop T] [Zero T] {measure choose : Program}
  {H H' : Graph ℕ ℕ} {w : ℕ → ℝ} {B : ℕ} (P : Procedure T measure choose H w B) {s s' : Memory}

/-- The value of the best cut. -/
def value (s : Memory) : T := P.read (s.nat "k") (s.real "k")

/-- The current graph `H'` comes from the input `H` by contractions. -/
structure Reached (s : Memory) (H' : Graph ℕ ℕ) : Prop where
  good : P.Good H'
  current : Current s H'
  w_eq : s.realArray "w" = w
  vertexSet_eq : V(H) = {x | x < s.nat "n"}
  contractedBy : ContractedBy H (s.natArray "rep") H'
  ncard_vertexSet_le : V(H').ncard ≤ V(H).ncard
  ncard_edgeSet_le : E(H').ncard ≤ E(H).ncard

/-- `side` marks a cut of the input, whose value is `k`. -/
structure Marked (s : Memory) : Prop where
  binary : SideIsBinary s
  nonempty : (markedSide s).Nonempty
  ne : markedSide s ≠ V(H)
  size_eq : P.size (H.edgeCut (markedSide s)) = P.value s

/-- A run of the loop of the paper that goes on with `H'`, `k` and `F` can be completed at its
beginning to a run on the input. -/
def Continues (H' : Graph ℕ ℕ) (k : T) (F : Set ℕ) : Prop :=
  ∀ i k₁ F₁, P.Loop i H' k F k₁ F₁ → ∃ i', P.Loop i' H ⊤ ∅ k₁ F₁

/-- The state before the minimum degree of `H'` is measured. -/
structure Before (s : Memory) (H' : Graph ℕ ℕ) : Prop extends P.Reached s H' where
  run : ∃ k F, P.Continues H' k F ∧ ((s.nat "has" = 0 ∧ k = ⊤) ∨
    (s.nat "has" ≠ 0 ∧ k = P.value s ∧ F = H.edgeCut (markedSide s) ∧ P.Marked s))

/-- The state once the minimum degree of `H'` is recorded. -/
structure After (s : Memory) (H' : Graph ℕ ℕ) : Prop extends P.Reached s H', P.Marked s where
  has_ne : s.nat "has" ≠ 0
  go_iff : 0 < s.nat "go" ↔ 2 < V(H').ncard ∧ 0 < P.degree H'
  degree_eq : P.read (s.nat "d") (s.real "d") = P.degree H'
  run : ∃ k F v, P.Continues H' k F ∧ v ∈ V(H') ∧ P.size (H'.edgeCut {v}) = P.degree H' ∧
    P.value s = min k (P.degree H') ∧
    (P.degree H' < k → H.edgeCut (markedSide s) = H'.edgeCut {v}) ∧
    (¬ P.degree H' < k → H.edgeCut (markedSide s) = F)

variable {P}

theorem Reached.sameGraph (h : P.Reached s H') (hs : SameGraph s s') : P.Reached s' H' where
  good := h.good
  current := h.current.sameGraph hs
  w_eq := hs.w.trans h.w_eq
  vertexSet_eq := by rw [hs.n]; exact h.vertexSet_eq
  contractedBy := by rw [hs.rep]; exact h.contractedBy
  ncard_vertexSet_le := h.ncard_vertexSet_le
  ncard_edgeSet_le := h.ncard_edgeSet_le

theorem Marked.congr (h : P.Marked s) (hn : s'.nat "n" = s.nat "n")
    (hside : s'.natArray "side" = s.natArray "side") (hk : P.value s' = P.value s) :
    P.Marked s' where
  binary := by rw [SideIsBinary, hn, hside]; exact h.binary
  nonempty := by rw [markedSide_congr hn hside]; exact h.nonempty
  ne := by rw [markedSide_congr hn hside]; exact h.ne
  size_eq := by rw [markedSide_congr hn hside, hk]; exact h.size_eq

/-- The measure of the minimum degree of the current graph, and the record of the cut that it
gives. -/
theorem Before.wp_measure (h : P.Before s H') {Q : Memory → ℕ → Prop} {k : ℕ}
    (hk : B + 4 * s.nat "n" + 10 ≤ k)
    (hQ : ∀ s' k', P.After s' H' → k ≤ k' + (B + 4 * s.nat "n" + 10) → Q s' k') :
    wp measure (wp record (wp setGo Q)) s k := by
  refine (P.measure_spec h.good h.current h.w_eq h.ncard_vertexSet_le h.ncard_edgeSet_le).wp
    (by omega) fun s₁ k₁ h₁ f₁ hk₁ => ?_
  have K₁ := P.measure_kept f₁
  have hn₁ := K₁.n
  refine (record_spec s₁).wp (by omega) fun s₂ k₂ h₂ f₂ hk₂ => ?_
  refine (setGo_spec s₂).wp (by omega) fun s₃ k₃ h₃ f₃ hk₃ => hQ s₃ k₃ ?_ (by omega)
  obtain ⟨hv, hsize, hd, hbetter, hkt, hkf, hpos⟩ := h₁
  obtain ⟨ht, hf⟩ := h₂
  have K₂ : SameGraph s₁ s₂ := by
    constructor <;> first | exact f₂.nat _ (by decide) | exact f₂.natArray _ (by decide) |
      exact f₂.realArray _ (by decide)
  have K₃ : Kept s₂ s₃ := by
    refine ⟨?_, f₃.nat _ (by decide), f₃.natArray _ (by decide)⟩
    constructor <;> first | exact f₃.nat _ (by decide) | exact f₃.natArray _ (by decide) |
      exact f₃.realArray _ (by decide)
  have hR := h.toReached.sameGraph ((K₁.toSameGraph.trans K₂).trans K₃.toSameGraph)
  have hd₃ : P.read (s₃.nat "d") (s₃.real "d") = P.degree H' := by
    rw [f₃.nat _ (by decide), f₃.real _ (by decide), f₂.nat _ (by decide), f₂.real _ (by decide),
      hd]
  have hval₃ : P.value s₃ = P.value s₁ := by
    rw [value, value, f₃.nat _ (by decide), f₃.real _ (by decide), f₂.nat _ (by decide),
      f₂.real _ (by decide)]
  have hgo : 0 < s₃.nat "go" ↔ 2 < V(H').ncard ∧ 0 < P.degree H' := by
    rw [h₃, (h.current.sameGraph (K₁.toSameGraph.trans K₂)).ncard_vertexSet, ← hpos,
      f₂.nat "pos" (by decide)]
  obtain ⟨k₀, F₀, hcont, hcase⟩ := h.run
  by_cases hlt : s.nat "has" = 0 ∨ P.degree H' < P.value s
  · obtain ⟨hhas, hside⟩ := ht (hbetter.2 hlt)
    have hside₃ : ∀ i < s₃.nat "n", s₃.natArray "side" i =
        if s₃.natArray "rep" i = s₁.nat "wmin" then 1 else 0 := fun i hi => by
      rw [K₃.side, K₃.rep, K₂.rep]
      exact hside i (by rwa [← K₂.n, ← K₃.n])
    have hmarked : markedSide s₃ =
        {i | i ∈ V(H) ∧ s₃.natArray "rep" i ∈ ({s₁.nat "wmin"} : Set ℕ)} := by
      ext i
      simp only [markedSide, hR.vertexSet_eq, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine and_congr_right fun hi => ?_
      rw [hside₃ i hi]
      split <;> simp_all
    have hcut : H.edgeCut (markedSide s₃) = H'.edgeCut {s₁.nat "wmin"} := by
      rw [hmarked, hR.contractedBy.edgeCut_eq]
    have hval : P.value s₃ = P.degree H' := hval₃.trans (hkt hlt)
    have hk₀ : P.degree H' < k₀ := by
      rcases hcase with ⟨-, rfl⟩ | ⟨hne, rfl, -, -⟩
      · exact P.degree_lt_top _
      · exact hlt.resolve_left hne
    exact ⟨hR, ⟨fun i hi => by rw [hside₃ i hi]; split <;> simp,
      hmarked ▸ hR.contractedBy.fiber_nonempty hv,
      hmarked ▸ hR.contractedBy.fiber_ne (P.isMultigraph h.good) _, by rw [hcut, hsize, hval]⟩,
      K₃.has ▸ hhas, hgo, hd₃, k₀, F₀, _, hcont, hv, hsize, by rw [hval, min_eq_right hk₀.le],
      fun _ => hcut, fun h => absurd hk₀ h⟩
  · obtain ⟨hhas, hside⟩ := hf fun h => hlt (hbetter.1 h)
    have hval : P.value s₃ = P.value s := hval₃.trans (hkf hlt)
    have hside₃ := K₃.side.trans (hside.trans K₁.side)
    have hn₃ := K₃.n.trans (K₂.n.trans K₁.n)
    rcases hcase with ⟨h0, -⟩ | ⟨hne, rfl, rfl, hM⟩
    · exact absurd (.inl h0) hlt
    · have hle : P.value s ≤ P.degree H' := not_lt.1 fun h => hlt (.inr h)
      exact ⟨hR, hM.congr hn₃ hside₃ hval, by rwa [K₃.has, hhas, K₁.has], hgo, hd₃, _, _, _,
        hcont, hv, hsize, by rw [hval, min_eq_left hle], fun h => absurd h (not_lt.2 hle),
        fun _ => by rw [markedSide_congr hn₃ hside₃]⟩

/-- One iteration, up to the measure of the new graph: an edge `(x, y)` is chosen, and `H'` becomes
`H' / {x, y}`. -/
theorem After.wp_contract (h : P.After s H') (h3 : 2 < V(H').ncard) (hδ : 0 < P.degree H')
    {Q : Memory → ℕ → Prop} {k : ℕ}
    (hk : B + (12 * (2 * V(H).ncard + E(H).ncard) + 20) ≤ k)
    (hQ : ∀ s' k' H'', P.Before s' H'' → V(H'').ncard + 1 = V(H').ncard →
      s'.nat "n" = s.nat "n" →
        k ≤ k' + (B + (12 * (2 * V(H).ncard + E(H).ncard) + 20)) → Q s' k') :
    wp choose (wp contractNodes Q) s k := by
  refine (P.choose_spec h.good h.current h.w_eq h.ncard_vertexSet_le h.ncard_edgeSet_le hδ
    h.degree_eq).wp (by omega) fun s₁ k₁ h₁ f₁ hk₁ => ?_
  obtain ⟨e, hxy, he⟩ := h₁
  obtain ⟨K₁, hkn, hkr⟩ := P.choose_kept f₁
  have hR := h.toReached.sameGraph K₁.toSameGraph
  have hG := P.isMultigraph h.good
  have hne := hG.ne_of_isLink hxy
  have hn₁ : V(H).ncard = s₁.nat "n" := by
    rw [hR.vertexSet_eq]
    exact (Set.ncard_eq_toFinset_card' _).trans (by simp)
  have hN₁ := hR.current.ncard_vertexSet
  have hM₁ := hR.current.ncard_edgeSet
  have hV := h.ncard_vertexSet_le
  have hE := h.ncard_edgeSet_le
  refine (contractNodes_spec hG hR.current hxy).wp (by omega) fun s₂ k₂ h₂ f₂ hk₂ => ?_
  obtain ⟨hc, hrep⟩ := h₂
  have hn₂ : s₂.nat "n" = s₁.nat "n" := f₂.nat _ (by decide)
  have hside₂ : s₂.natArray "side" = s₁.natArray "side" := f₂.natArray _ (by decide)
  have hhas₂ : s₂.nat "has" = s₁.nat "has" := f₂.nat _ (by decide)
  have hval₂ : P.value s₂ = P.value s := by
    rw [value, value, f₂.nat _ (by decide), f₂.real _ (by decide), hkn, hkr]
  have hV' := ncard_vertexSet_contract hxy.left_mem hxy.right_mem hne
  have hE' : E(contract H' (s₁.nat "x") (s₁.nat "y")).ncard ≤ E(H').ncard :=
    Set.ncard_le_ncard edgeSet_contract_subset hG.finite_edgeSet
  obtain ⟨k₀, F₀, v, hcont, hv, hsize, hval, hlt, hge⟩ := h.run
  refine hQ s₂ k₂ _ ⟨⟨P.good_contract h.good h3 hxy, hc, ?_, ?_, ?_, by omega, by omega⟩, ?_⟩
    (by omega) (hn₂.trans K₁.n) (by omega)
  · rw [f₂.realArray _ (by decide), hR.w_eq]
  · rw [hn₂, hR.vertexSet_eq]
  · refine hR.contractedBy.contract hxy.left_mem hne fun i hi => hrep i ?_
    rwa [hR.vertexSet_eq] at hi
  · refine ⟨P.value s, H.edgeCut (markedSide s), fun i k₁ F₁ hrun => ?_, .inr
      ⟨by rw [hhas₂, K₁.has]; exact h.has_ne, hval₂.symm, ?_,
        h.toMarked.congr (hn₂.trans K₁.n) (hside₂.trans K₁.side) hval₂⟩⟩
    · rw [hval] at hrun
      exact hcont _ _ _ (P.iteration h.good h3 he hxy hv hsize hlt hge hrun)
    · rw [markedSide_congr (hn₂.trans K₁.n) (hside₂.trans K₁.side)]

/-- The specification of the loop. The best cut that it met is recorded with its value, and either
the loop stopped at a graph with minimum degree `0`, or it is a run of the procedure of the
paper. -/
theorem contractions_spec (hgood : P.Good H) (hc : Current s H) (hw : s.realArray "w" = w)
    (hV : V(H) = {x | x < s.nat "n"}) (hB : V(H).ncard + E(H).ncard ≤ B) :
    Within (contractions measure choose) s (80 * (V(H).ncard * B)) fun s' => P.Marked s' ∧
      markedSide s' ⊆ V(H) ∧ (P.value s' ≤ 0 ∨
        ∃ i, P.Loop i H ⊤ ∅ (P.value s') (H.edgeCut (markedSide s'))) := by
  have hn : V(H).ncard = s.nat "n" := by
    rw [hV]
    exact (Set.ncard_eq_toFinset_card' _).trans (by simp)
  have h2 := (P.isMultigraph hgood).two_le_ncard
  obtain ⟨m, hm⟩ : ∃ m, V(H).ncard = m + 2 := ⟨V(H).ncard - 2, by omega⟩
  have hmB : V(H).ncard * B = B * m + 2 * B := by rw [hm]; ring
  refine Within.of_wp ?_
  rw [contractions, wp_seq, wp_setNat]
  refine ⟨by omega, ?_⟩
  rw [wp_seq]
  refine (initRep_spec _).wp (by simp; omega) fun s₁ k₁ h₁ f₁ hk₁ => ?_
  simp only [Memory.nat_setNat, String.reduceEq, ite_false] at h₁ hk₁
  have hn₁ : s₁.nat "n" = s.nat "n" := (f₁.nat _ (by decide)).trans (by simp)
  have hbefore : P.Before s₁ H := by
    refine ⟨⟨hgood, ?_, ?_, by rw [hn₁]; exact hV, .refl fun i hi => h₁ i ?_, le_rfl, le_rfl⟩,
      ⊤, ∅, fun i k₁ F₁ h => ⟨i, h⟩, .inl ⟨(f₁.nat _ (by decide)).trans (by simp), rfl⟩⟩
    · exact (hc.congr (s' := s.setNat "has" 0) (by simp) (by simp) rfl rfl rfl rfl).frame f₁
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [f₁.realArray _ (by decide)]
      exact hw
    · rwa [hV] at hi
  simp only [wp_seq_eq]
  refine hbefore.wp_measure (by omega) fun s₂ k₂ h₂ hk₂ => ?_
  refine wp_loop (fun s k => ∃ H', P.After s H' ∧ 60 * (B * (V(H').ncard - 2)) + 1 ≤ k)
    ⟨H, h₂, by rw [hm, Nat.add_sub_cancel]; omega⟩ ?_
  rintro s₃ k₃ ⟨H', h₃, hk₃⟩
  have hG' := P.isMultigraph h₃.good
  have h2' := hG'.two_le_ncard
  refine ⟨by omega, fun hgo => ?_, fun hgo => ?_⟩
  · obtain ⟨h3, hδ⟩ := h₃.go_iff.1 hgo
    obtain ⟨m', hm'⟩ : ∃ m', V(H').ncard = m' + 3 := ⟨V(H').ncard - 3, by omega⟩
    have hB' : B * (V(H').ncard - 2) = B * m' + B := by
      rw [hm', show m' + 3 - 2 = m' + 1 by omega]; ring
    have hn₃ : V(H).ncard = s₃.nat "n" := by
      rw [h₃.vertexSet_eq]
      exact (Set.ncard_eq_toFinset_card' _).trans (by simp)
    simp only [wp_seq_eq]
    refine h₃.wp_contract h3 hδ (by omega) fun s₄ k₄ H'' h₄ hV₄ hn₄ hk₄ => ?_
    refine h₄.wp_measure (by omega) fun s₅ k₅ h₅ hk₅ => ⟨H'', h₅, ?_⟩
    rw [show V(H'').ncard - 2 = m' by omega]
    omega
  · refine ⟨h₃.toMarked, fun x hx => by rw [h₃.vertexSet_eq]; exact hx.1, ?_⟩
    obtain ⟨k₀, F₀, v, hcont, hv, hsize, hval, hlt, hge⟩ := h₃.run
    by_cases h3 : 2 < V(H').ncard
    · left
      rw [hval]
      exact (min_le_right _ _).trans (not_lt.1 fun hδ => hgo (h₃.go_iff.2 ⟨h3, hδ⟩))
    · right
      rw [hval]
      exact hcont _ _ _ (P.conclusion h₃.good (by omega) hv hlt hge)

end Procedure

end Nagamochi1992.Programs
