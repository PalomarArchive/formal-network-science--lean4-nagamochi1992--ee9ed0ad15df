module

public import Nagamochi1992.Section4.Contraction
public import Nagamochi1992.Machine.Loops
public import Nagamochi1992.Programs.Representation

/-! # The contraction of the current graph

`contractNodes` replaces the current graph `H` by `H / {x, y}`, and the node into which each node of
the input is contracted accordingly. It moves the nodes other than `y`, and the edges that do not
join `x` and `y`, to the front of their arrays. -/

@[expose] public section

namespace Nagamochi1992.Programs

open Graph Program

variable {s s' : Memory} {H H' : Graph ℕ ℕ}

/-! ### Entries moved to the front of an array -/

/-- The array `f` has become `g` after its first `j` entries have been examined, and those that
satisfy `P` moved to the front: they are the first `t` entries of `g`. -/
structure Compacted (f : ℕ → ℕ) (P : ℕ → Prop) (j t : ℕ) (g : ℕ → ℕ) : Prop where
  le : t ≤ j
  rest : ∀ i, j ≤ i → g i = f i
  bijOn : Set.BijOn g {i | i < t} {z | (∃ i < j, f i = z) ∧ P z}

namespace Compacted

variable {f g : ℕ → ℕ} {P : ℕ → Prop} {j t N : ℕ}

theorem zero : Compacted f P 0 0 f :=
  ⟨le_rfl, fun _ _ => rfl, by simp [Set.bijOn_empty_iff_left]⟩

theorem skip (h : Compacted f P j t g) (hj : ¬ P (f j)) : Compacted f P (j + 1) t g where
  le := h.le.trans j.le_succ
  rest i hi := h.rest i (by omega)
  bijOn := by
    convert h.bijOn using 1
    ext z
    simp only [Set.mem_ofPred_eq]
    refine and_congr_left fun hz => ⟨?_, fun ⟨i, hi, h⟩ => ⟨i, by omega, h⟩⟩
    rintro ⟨i, hi, rfl⟩
    refine ⟨i, (Nat.lt_succ_iff_lt_or_eq.1 hi).resolve_right ?_, rfl⟩
    rintro rfl
    exact hj hz

theorem keep (h : Compacted f P j t g) (hf : Set.InjOn f {i | i < N}) (hjN : j < N)
    (hj : P (f j)) : Compacted f P (j + 1) (t + 1) (Function.update g t (f j)) where
  le := by have := h.le; omega
  rest i hi := by
    have := h.le
    rw [Function.update_of_ne (by omega), h.rest i (by omega)]
  bijOn := by
    have hset : {i | i < t + 1} = insert t {i | i < t} := by
      ext i; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]; omega
    have hset' : {z | (∃ i < j + 1, f i = z) ∧ P z} =
        insert (f j) {z | (∃ i < j, f i = z) ∧ P z} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩, hz⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact .inr ⟨⟨i, hi, rfl⟩, hz⟩
        · exact .inl rfl
      · rintro (rfl | ⟨⟨i, hi, rfl⟩, hz⟩)
        · exact ⟨⟨j, by omega, rfl⟩, hj⟩
        · exact ⟨⟨i, by omega, rfl⟩, hz⟩
    have heq : Set.EqOn g (Function.update g t (f j)) {i | i < t} := fun i hi => by
      rw [Function.update_of_ne (ne_of_lt hi)]
    have := (h.bijOn.congr heq).insert (a := t) ?_
    · rwa [Function.update_self, ← hset, ← hset'] at this
    · rw [Function.update_self]
      rintro ⟨⟨i, hi, hij⟩, -⟩
      exact absurd (hf (show i < N by omega) hjN hij) (by omega)

theorem final (h : Compacted f P N t g) {S : Set ℕ} (hf : Set.BijOn f {i | i < N} S) :
    Set.BijOn g {i | i < t} {z | z ∈ S ∧ P z} := by
  convert h.bijOn using 1
  ext z
  simp only [Set.mem_ofPred_eq, ← hf.image_eq, Set.mem_image]

end Compacted

/-! ### The nodes of the input contracted into a node -/

/-- `H'` comes from `H` by contractions, after which the node `i` of `H` is a part of the node
`rep i` of `H'`: the edges of `H'` that leave a set of nodes are those of `H` that leave the set of
their parts. -/
structure ContractedBy (H : Graph ℕ ℕ) (rep : ℕ → ℕ) (H' : Graph ℕ ℕ) : Prop where
  mem : ∀ i ∈ V(H), rep i ∈ V(H')
  surj : ∀ w ∈ V(H'), ∃ i ∈ V(H), rep i = w
  edgeCut_eq : ∀ X, H'.edgeCut X = H.edgeCut {i | i ∈ V(H) ∧ rep i ∈ X}

namespace ContractedBy

variable {rep rep' : ℕ → ℕ}

/-- The edges that leave a set of nodes depend only on the nodes of the graph in this set. -/
theorem edgeCut_inter_vertexSet (H : Graph ℕ ℕ) (X : Set ℕ) :
    H.edgeCut {i | i ∈ V(H) ∧ i ∈ X} = H.edgeCut X := by
  ext e
  simp only [mem_edgeCut_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, v, h, hu, hv⟩
    exact ⟨u, v, h, hu.2, fun hvX => hv ⟨h.right_mem, hvX⟩⟩
  · rintro ⟨u, v, h, hu, hv⟩
    exact ⟨u, v, h, ⟨h.left_mem, hu⟩, fun hvX => hv hvX.2⟩

theorem refl (h : ∀ i ∈ V(H), rep i = i) : ContractedBy H rep H where
  mem i hi := (h i hi).symm ▸ hi
  surj i hi := ⟨i, hi, h i hi⟩
  edgeCut_eq X := by
    rw [← edgeCut_inter_vertexSet H X]
    congr 1
    ext i
    exact and_congr_right fun hi => by rw [h i hi]

theorem contract (h : ContractedBy H rep H') {x y : ℕ} (hx : x ∈ V(H')) (hxy : x ≠ y)
    (hrep : ∀ i ∈ V(H), rep' i = contractNode x y (rep i)) :
    ContractedBy H rep' (contract H' x y) where
  mem i hi := by
    rw [hrep i hi]
    exact contractNode_mem_contract hx hxy (h.mem i hi)
  surj w hw := by
    rw [vertexSet_contract hx hxy] at hw
    obtain ⟨i, hi, rfl⟩ := h.surj w hw.1
    exact ⟨i, hi, by rw [hrep i hi, contractNode_of_ne hw.2]⟩
  edgeCut_eq X := by
    rw [edgeCut_contract, h.edgeCut_eq]
    congr 1
    ext i
    exact and_congr_right fun hi => by rw [hrep i hi, Set.mem_preimage]

/-- Some node of the input is contracted into the node `w`. -/
theorem fiber_nonempty (h : ContractedBy H rep H') {w : ℕ} (hw : w ∈ V(H')) :
    {i | i ∈ V(H) ∧ rep i ∈ ({w} : Set ℕ)}.Nonempty := by
  obtain ⟨i, hi, hiw⟩ := h.surj w hw
  exact ⟨i, hi, hiw⟩

/-- Not all the nodes of the input are contracted into the node `w`. -/
theorem fiber_ne (h : ContractedBy H rep H') (hG : IsMultigraph H') (w : ℕ) :
    {i | i ∈ V(H) ∧ rep i ∈ ({w} : Set ℕ)} ≠ V(H) := by
  obtain ⟨z, hz, hzw⟩ := Set.exists_ne_of_one_lt_ncard hG.two_le_ncard w
  obtain ⟨i, hi, rfl⟩ := h.surj z hz
  exact fun heq => hzw (heq.symm ▸ hi : i ∈ {i | i ∈ V(H) ∧ rep i ∈ ({w} : Set ℕ)}).2

end ContractedBy

/-! ### The loops -/

private theorem contractRep_spec (s : Memory) :
    Within (forLt "i" "n" (.cond ("rep"⟪"i"⟫ =ₙ "y") ("rep"⟦"i"⟧ ≔ "x") .skip)) s
      (4 * s.nat "n" + 2) fun s' => ∀ i < s.nat "n",
        s'.natArray "rep" i = contractNode (s.nat "x") (s.nat "y") (s.natArray "rep" i) := by
  refine (Within.forLt (c := 2) (fun j s' => s'.nat "x" = s.nat "x" ∧ s'.nat "y" = s.nat "y" ∧
    (∀ i, j ≤ i → s'.natArray "rep" i = s.natArray "rep" i) ∧
    ∀ i < j, s'.natArray "rep" i = contractNode (s.nat "x") (s.nat "y") (s.natArray "rep" i))
    (by decide) rfl (by simp) ?_).mono le_rfl fun s' h => h.1.2.2.2
  rintro j s₁ hj hi hn ⟨hx, hy, hrest, hrep⟩
  refine Within.of_wp ?_
  have hold : ∀ i < j + 1, i ≠ j → s₁.natArray "rep" i =
      contractNode (s.nat "x") (s.nat "y") (s.natArray "rep" i) := fun i hi hij =>
    hrep i (by omega)
  by_cases h : s.natArray "rep" j = s.nat "y"
  · simp only [wp_cond, wp_setNatArray, NatExpr.eval, Test.Holds, hi, hx, hy, hrest j le_rfl, h,
      true_implies, not_true_eq_false, false_implies, and_true]
    refine ⟨by omega, by omega, by simpa using hi, by simpa using hn, by simpa using hx,
      by simpa using hy, fun i hij => ?_, fun i hij => ?_⟩
    · simpa [Function.update_of_ne (show i ≠ j by omega)] using hrest i (by omega)
    · by_cases hij' : i = j
      · subst hij'
        simp [h]
      · simpa [Function.update_of_ne hij'] using hold i hij hij'
  · simp only [wp_cond, wp_skip, NatExpr.eval, Test.Holds, hi, hy, hrest j le_rfl, h,
      not_false_eq_true, true_implies, false_implies, true_and]
    refine ⟨by omega, by omega, hn, by simpa using hx, by simpa using hy, fun i hij => ?_,
      fun i hij => ?_⟩
    · simpa using hrest i (by omega)
    · by_cases hij' : i = j
      · subst hij'
        simpa [contractNode_of_ne h] using hrest i le_rfl
      · simpa using hold i hij hij'

private theorem compactNodes_spec (h : Current s H) (ht : s.nat "t" = 0) :
    Within (forLt "j" "N" (.cond ("node"⟪"j"⟫ =ₙ "y") .skip
      ("node"⟦"t"⟧ ≔ "node"⟪"j"⟫ ;; "t" ≔ .succ "t"))) s (5 * s.nat "N" + 2) fun s' =>
        Set.BijOn (s'.natArray "node") {j | j < s'.nat "t"} {z | z ∈ V(H) ∧ z ≠ s.nat "y"} := by
  refine (Within.forLt (c := 3) (fun j s' => s'.nat "y" = s.nat "y" ∧
    Compacted (s.natArray "node") (· ≠ s.nat "y") j (s'.nat "t") (s'.natArray "node"))
    (by decide) rfl (by simpa [ht] using Compacted.zero) ?_).mono le_rfl
    fun s' h' => h'.1.2.final h.bijOn_node
  rintro j s₁ hj hi hn ⟨hy, hc⟩
  refine Within.of_wp ?_
  have hnode := hc.rest j le_rfl
  by_cases hjy : s.natArray "node" j = s.nat "y"
  · have := hc.skip (by simpa using hjy)
    simpa [wp_cond, hi, hn, hy, hnode, hjy] using this
  · have := hc.keep h.bijOn_node.injOn hj hjy
    simpa [wp_cond, hi, hn, hy, hnode, hjy] using this

/-- An end of the edge `e` becomes the node of `H / {x, y}` that it is a part of. -/
private theorem wp_renameEnd {Q : Memory → ℕ → Prop} {k : ℕ} (a : String) :
    wp (.cond (a⟪"e"⟫ =ₙ "y") (a⟦"e"⟧ ≔ "x") .skip) Q s k ↔ 2 ≤ k ∧
      Q (s.setNatArray a (s.nat "e")
        (contractNode (s.nat "x") (s.nat "y") (s.natArray a (s.nat "e")))) (k - 2) := by
  have hk : 1 ≤ k ∧ 1 ≤ k - 1 ↔ 2 ≤ k := by omega
  simp only [wp_cond, wp_setNatArray, wp_skip, NatExpr.eval, Test.Holds]
  by_cases h : s.natArray a (s.nat "e") = s.nat "y"
  · simp [h, ← and_assoc, hk, Nat.sub_sub]
  · have : s.setNatArray a (s.nat "e") (s.natArray a (s.nat "e")) = s := by
      simp [Memory.setNatArray]
    simp [h, contractNode_of_ne h, this, ← and_assoc, hk, Nat.sub_sub]

/-- The ends of an edge become the same node of `H / {x, y}` if and only if the edge joins `x`
and `y`. -/
private theorem contractNode_eq_iff (hG : IsMultigraph H) {e x y u v : ℕ} (h : H.IsLink e u v) :
    contractNode x y u = contractNode x y v ↔ H.IsLink e x y := by
  refine ⟨fun heq => ?_, fun he => ?_⟩
  · have hne := hG.ne_of_isLink h
    by_cases hu : u = y
    · subst hu
      rw [contractNode_right, contractNode_of_ne hne.symm] at heq
      exact heq ▸ h.symm
    · rw [contractNode_of_ne hu] at heq
      by_cases hv : v = y
      · subst hv
        rw [contractNode_right] at heq
        exact heq ▸ h
      · rw [contractNode_of_ne hv] at heq
        exact absurd heq hne
  · obtain ⟨hu, hv⟩ := contractNode_eq_of_isLink he h
    rw [hu, hv]

private theorem compactEdges_spec (hG : IsMultigraph H)
    (hbij : Set.BijOn (s.natArray "eid") {j | j < s.nat "M"} E(H))
    (hlink : ∀ e ∈ E(H), H.IsLink e (s.natArray "a" e) (s.natArray "b" e)) (ht : s.nat "t" = 0) :
    Within (forLt "j" "M" (
      "e" ≔ "eid"⟪"j"⟫ ;;
      .cond ("a"⟪"e"⟫ =ₙ "y") ("a"⟦"e"⟧ ≔ "x") .skip ;;
      .cond ("b"⟪"e"⟫ =ₙ "y") ("b"⟦"e"⟧ ≔ "x") .skip ;;
      .cond ("a"⟪"e"⟫ =ₙ "b"⟪"e"⟫) .skip ("eid"⟦"t"⟧ ≔ "e" ;; "t" ≔ .succ "t"))) s
      (10 * s.nat "M" + 2) fun s' =>
        Set.BijOn (s'.natArray "eid") {j | j < s'.nat "t"}
          {e | e ∈ E(H) ∧ ¬ H.IsLink e (s.nat "x") (s.nat "y")} ∧
        ∀ e ∈ E(H),
          s'.natArray "a" e = contractNode (s.nat "x") (s.nat "y") (s.natArray "a" e) ∧
          s'.natArray "b" e = contractNode (s.nat "x") (s.nat "y") (s.natArray "b" e) := by
  refine (Within.forLt (c := 8) (fun j s' => s'.nat "x" = s.nat "x" ∧ s'.nat "y" = s.nat "y" ∧
    Compacted (s.natArray "eid") (fun e => ¬ H.IsLink e (s.nat "x") (s.nat "y")) j (s'.nat "t")
      (s'.natArray "eid") ∧
    ∀ i < s.nat "M", ∀ a ∈ ["a", "b"], s'.natArray a (s.natArray "eid" i) =
      if i < j then contractNode (s.nat "x") (s.nat "y") (s.natArray a (s.natArray "eid" i))
        else s.natArray a (s.natArray "eid" i))
    (by decide) rfl (by simpa [ht] using Compacted.zero) ?_).mono le_rfl ?_
  · rintro j s₁ hj hi hn ⟨hx, hy, hc, hab⟩
    refine Within.of_wp ?_
    have heid := hc.rest j le_rfl
    have ha := hab j hj "a" (by simp)
    have hb := hab j hj "b" (by simp)
    simp only [lt_self_iff_false, ite_false] at ha hb
    have hiff := contractNode_eq_iff hG (x := s.nat "x") (y := s.nat "y")
      (hlink _ (hbij.mapsTo hj))
    have heq : ∀ i < s.nat "M", (s.natArray "eid" i = s.natArray "eid" j ↔ i = j) :=
      fun i hiM => hbij.injOn.eq_iff hiM hj
    have hab' : ∀ i < s.nat "M", ∀ a ∈ ["a", "b"],
        Function.update (s₁.natArray a) (s.natArray "eid" j)
          (contractNode (s.nat "x") (s.nat "y") (s₁.natArray a (s.natArray "eid" j)))
          (s.natArray "eid" i) =
        if i ≤ j then contractNode (s.nat "x") (s.nat "y") (s.natArray a (s.natArray "eid" i))
          else s.natArray a (s.natArray "eid" i) := by
      intro i hiM a haa
      rw [Function.update_apply]
      simp only [heq i hiM]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, ite_eq_left le_rfl, hab i hiM a haa, ite_eq_right (lt_irrefl i)]
      · rw [ite_eq_right hij, hab i hiM a haa]
        exact if_congr (by omega) rfl rfl
    have hab₂ := fun i hiM => And.intro (hab' i hiM "a" (by simp)) (hab' i hiM "b" (by simp))
    rw [← ha, ← hb] at hiff
    simp only [wp_seq, wp_setNat, wp_renameEnd]
    refine ⟨by omega, by omega, by omega, ?_⟩
    by_cases he : H.IsLink (s.natArray "eid" j) (s.nat "x") (s.nat "y")
    · have := hc.skip (not_not.2 he)
      simpa [wp_cond, hi, hn, hx, hy, heid, hiff, he] using ⟨this, hab₂⟩
    · have := hc.keep hbij.injOn hj he
      simpa [wp_cond, hi, hn, hx, hy, heid, hiff, he] using ⟨this, hab₂⟩
  · rintro s' ⟨⟨-, -, hc, hab⟩, -, -⟩
    refine ⟨hc.final hbij, fun e he => ?_⟩
    obtain ⟨i, hi, rfl⟩ := hbij.surjOn he
    have ha := hab i hi "a" (by simp)
    have hb := hab i hi "b" (by simp)
    rw [ite_eq_left (show i < s.nat "M" from hi)] at ha hb
    exact ⟨ha, hb⟩

/-! ### The contraction -/

/-- `contractNodes` replaces the current graph `H` by `H / {x, y}`, for an edge `(x, y)`, in time
`O(|V| + |E|)`. -/
theorem contractNodes_spec (hG : IsMultigraph H) (h : Current s H) {e : ℕ}
    (hxy : H.IsLink e (s.nat "x") (s.nat "y")) :
    Within contractNodes s (12 * (s.nat "n" + s.nat "N" + s.nat "M") + 20) fun s' =>
      Current s' (contract H (s.nat "x") (s.nat "y")) ∧ ∀ i < s.nat "n",
        s'.natArray "rep" i = contractNode (s.nat "x") (s.nat "y") (s.natArray "rep" i) := by
  have hne := hG.ne_of_isLink hxy
  refine Within.of_wp ?_
  rw [contractNodes, wp_seq]
  refine (contractRep_spec s).wp (by omega) fun s₁ k₁ h₁ f₁ hk₁ => ?_
  rw [wp_seq, wp_setNat]
  refine ⟨by omega, ?_⟩
  rw [wp_seq]
  have c₁ : Current (s₁.setNat "t" 0) H := (h.frame f₁ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).congr (by simp) (by simp) rfl rfl rfl rfl
  have hN₁ : s₁.nat "N" = s.nat "N" := f₁.nat _ (by decide)
  have hM₁ : s₁.nat "M" = s.nat "M" := f₁.nat _ (by decide)
  have hx₁ : s₁.nat "x" = s.nat "x" := f₁.nat _ (by decide)
  have hy₁ : s₁.nat "y" = s.nat "y" := f₁.nat _ (by decide)
  refine (compactNodes_spec c₁ (by simp)).wp (by simp; omega) fun s₂ k₂ h₂ f₂ hk₂ => ?_
  simp only [Memory.nat_setNat, String.reduceEq, ite_false, hN₁, hy₁] at h₂ hk₂
  have heid₂ : s₂.natArray "eid" = s.natArray "eid" :=
    (f₂.natArray _ (by decide)).trans (f₁.natArray _ (by decide))
  have ha₂ : s₂.natArray "a" = s.natArray "a" :=
    (f₂.natArray _ (by decide)).trans (f₁.natArray _ (by decide))
  have hb₂ : s₂.natArray "b" = s.natArray "b" :=
    (f₂.natArray _ (by decide)).trans (f₁.natArray _ (by decide))
  have hM₂ : s₂.nat "M" = s.nat "M" := (f₂.nat _ (by decide)).trans (by simpa using hM₁)
  have hx₂ : s₂.nat "x" = s.nat "x" := (f₂.nat _ (by decide)).trans (by simpa using hx₁)
  have hy₂ : s₂.nat "y" = s.nat "y" := (f₂.nat _ (by decide)).trans (by simpa using hy₁)
  have hrep₂ : s₂.natArray "rep" = s₁.natArray "rep" := f₂.natArray _ (by decide)
  rw [wp_seq, wp_setNat]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_setNat]
  refine ⟨by omega, ?_⟩
  rw [wp_seq]
  refine (compactEdges_spec (H := H) hG (by simpa [heid₂, hM₂] using h.bijOn_eid)
    (by simpa [ha₂, hb₂] using h.isLink) (by simp)).wp (by simp; omega) fun s₃ k₃ h₃ f₃ hk₃ => ?_
  simp only [Memory.nat_setNat, Memory.natArray_setNat, String.reduceEq, ite_false, hx₂, hy₂,
    ha₂, hb₂, hM₂, NatExpr.eval] at h₃ hk₃
  have hN₃ : s₃.nat "N" = s₂.nat "t" := (f₃.nat _ (by decide)).trans (by simp)
  have hnode₃ : s₃.natArray "node" = s₂.natArray "node" := f₃.natArray _ (by decide)
  have hrep₃ : s₃.natArray "rep" = s₂.natArray "rep" := f₃.natArray _ (by decide)
  rw [wp_setNat]
  refine ⟨by omega, ⟨?_, ?_, fun e he => ?_⟩, ?_⟩
  · rw [vertexSet_contract hxy.left_mem hne]
    simp only [Memory.nat_setNat, Memory.natArray_setNat, String.reduceEq, ite_false, hN₃, hnode₃]
    exact h₂
  · rw [edgeSet_contract]
    simp only [Memory.nat_setNat, Memory.natArray_setNat, ite_true]
    exact h₃.1
  · rw [edgeSet_contract] at he
    obtain ⟨ha, hb⟩ := h₃.2 e he.1
    simp only [Memory.natArray_setNat, ha, hb]
    exact isLink_contract (h.isLink e he.1) he.2
  · simpa [hrep₃, hrep₂] using h₁

end Nagamochi1992.Programs
