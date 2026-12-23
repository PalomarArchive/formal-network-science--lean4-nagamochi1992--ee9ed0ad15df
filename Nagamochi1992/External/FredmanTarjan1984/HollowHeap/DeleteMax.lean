module

public import Nagamochi1992.External.FredmanTarjan1984.HollowHeap.Slots
public import Nagamochi1992.Machine.Loops

/-! # The deletion of a best item from a hollow heap

The parts `heapDestroy`, `heapLink` and `heapCollect` of the program `heapDeleteMax`, and its first
loop, with their costs. The destruction of hollow roots and the links are those of Hansen, Kaplan,
Tarjan and Zwick, *Hollow heaps*, where they follow the removal of the best item. Here they precede
it, and the node of that item stays, hollow, until the next deletion. A hollow root that is
destroyed pays for itself and for its children, and a link is paid by the root that it removes.

A cost is stated additively: if `D + c` steps are left before the program, then `D + c'` steps are
left after it, where `c` and `c'` are the potentials before and after. -/

@[expose] public section

namespace Nagamochi1992.External.FredmanTarjan1984.HollowHeap

open Programs Function Program

variable {B D H k : ℕ} {s : Memory} {L T Z : Finset ℕ} {ch : ℕ → List ℕ} {P l : List ℕ}

/-- The state of the deletion in the memory `s`. -/
abbrev WorkIn (B : ℕ) (s : Memory) (L T : Finset ℕ) (ch : ℕ → List ℕ) (P : List ℕ) (Z : Finset ℕ)
    (H : ℕ) : Prop :=
  Work B (s.nat "high") (s.nat "pend") (s.natArray "item") (s.natArray "sib") (s.natArray "kid")
    (s.natArray "rank") (s.natArray "slot") (s.realArray "key") L T ch P Z H

/-- The children of a hollow root enter the list of the pending roots. -/
theorem heapDestroy_wp (hl : Chain (s.natArray "sib") (s.natArray "kid" (s.nat "ν")) l)
    (hP : Chain (s.natArray "sib") (s.nat "pend") P) (hnd : (l ++ P).Nodup)
    (hk : D + 5 * l.length + 2 ≤ k) :
    wp heapDestroy (fun s' k' =>
      Chain (s'.natArray "sib") (s'.nat "pend") (l.reverse ++ P) ∧
      (∀ c, c ∉ l → s'.natArray "sib" c = s.natArray "sib" c) ∧ D ≤ k') s k := by
  rw [heapDestroy, wp_seq, wp_setNat]
  refine ⟨by omega, wp_loop (fun s' k' => ∃ l₁ l₂, l = l₁ ++ l₂ ∧
    Chain (s'.natArray "sib") (s'.nat "κ") l₂ ∧
    Chain (s'.natArray "sib") (s'.nat "pend") (l₁.reverse ++ P) ∧
    (∀ c, c ∉ l → s'.natArray "sib" c = s.natArray "sib" c) ∧ D + 5 * l₂.length + 1 ≤ k')
    ⟨[], l, rfl, by simpa using hl, by simpa using hP, by simp, by omega⟩ ?_⟩
  rintro s₁ k₁ ⟨l₁, l₂, rfl, h₁, h₂, h₃, hk₁⟩
  refine ⟨by omega, fun hb => ?_, fun hb => ?_⟩
  · cases l₂ with
    | nil => simp [Chain] at h₁; simp [h₁] at hb
    | cons c l₂ =>
      obtain ⟨hc, h₁⟩ := h₁
      rw [List.length_cons] at hk₁
      simp only [wp_seq, wp_setNat, wp_setNatArray]
      refine ⟨by omega, by omega, by omega, by omega, l₁ ++ [c], l₂, by simp, ?_, ?_, ?_, by omega⟩
      · have hcl : c ∉ l₂ := by
          intro hc'
          simp only [List.nodup_append, List.nodup_cons] at hnd
          exact hnd.1.2.1.1 hc'
        have := Chain.congr (next' := update (s₁.natArray "sib") c (s₁.nat "pend")) h₁
          fun i hi => update_of_ne (ne_of_mem_of_not_mem hi hcl) ..
        simpa [hc] using this
      · have hcl : c ∉ l₁.reverse ++ P := by
          intro hc'
          simp only [List.mem_append, List.mem_reverse] at hc'
          simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons] at hnd
          obtain hc' | hc' := hc'
          · exact hnd.1.2.2 c hc' c (.inl rfl) rfl
          · exact hnd.2.2 c (.inr (.inl rfl)) c hc' rfl
        have := Chain.congr (next' := update (s₁.natArray "sib") c (s₁.nat "pend")) h₂
          fun i hi => update_of_ne (ne_of_mem_of_not_mem hi hcl) ..
        simpa [hc, Chain] using this
      · intro i hi
        rw [← h₃ i hi]
        have : i ≠ c := fun e => hi (by simp [e])
        simp [hc, this]
  · cases l₂ with
    | nil => exact ⟨by simpa using h₂, h₃, by omega⟩
    | cons c l₂ => simp [h₁.1] at hb

/-- The root `ν` is linked until no processed root has its rank, and becomes a processed root. -/
theorem heapLink_wp (h : WorkIn B s L T ch P Z H)
    (hT : ∀ t, t ∈ T ↔ t = s.nat "ν" ∨ t ∈ P ∨ t ∈ Z)
    (hν : s.natArray "item" (s.nat "ν") ≠ 0) (hνP : s.nat "ν" ∉ P) (hνZ : s.nat "ν" ∉ Z)
    (hk : D + 10 * Z.card + 14 ≤ k) :
    wp heapLink (fun s' k' => ∃ T' Z' ch', WorkIn B s' L T' ch' P Z' H ∧
      (∀ t, t ∈ T' ↔ t ∈ P ∨ t ∈ Z') ∧ D + 10 * Z'.card ≤ k') s k := by
  rw [heapLink, wp_seq]
  refine wp_loop (fun s' k' => ∃ T' Z' ch', WorkIn B s' L T' ch' P Z' H ∧
    (∀ t, t ∈ T' ↔ t = s'.nat "ν" ∨ t ∈ P ∨ t ∈ Z') ∧ s'.natArray "item" (s'.nat "ν") ≠ 0 ∧
    s'.nat "ν" ∉ P ∧ s'.nat "ν" ∉ Z' ∧ D + 10 * Z'.card + 14 ≤ k')
    ⟨T, Z, ch, h, hT, hν, hνP, hνZ, hk⟩ ?_
  clear hk hνZ hνP hν hT h
  rintro s k ⟨T, Z, ch, h, hT, hν, hνP, hνZ, hk⟩
  have hrB : s.natArray "rank" (s.nat "ν") ≤ B :=
    (h.trees.rank_lt_card (h.trees.root_mem _ ((hT _).2 (.inl rfl)))).le.trans h.card_le
  refine ⟨by omega, fun hb => ?_, fun hb => ?_⟩
  · -- one link
    simp only [Test.Holds, NatExpr.eval] at hb
    obtain ⟨μ, hμ, hslot, hrank⟩ := (h.slots.eq_zero_or _ hrB).resolve_left hb.ne'
    have hcard := Finset.card_erase_add_one hμ
    simp only [wp_seq, wp_setNat, wp_setNatArray, wp_cond, wp_skip]
    refine ⟨by omega, by omega, by omega, fun hb' => ⟨by omega, by omega, by omega, by omega,
      by omega, by omega, ?_⟩, fun hb' => ⟨by omega, by omega, by omega, by omega, ?_⟩⟩
    · have hb' : s.realArray "key" (s.nat "ν") < s.realArray "key" μ := by
        simpa [hslot] using hb'
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h.link hT hν hνP hνZ hμ hrank (.inr ⟨rfl, rfl⟩) hb'.le
      refine ⟨_, _, _, by simpa [WorkIn, hslot] using h₁, by simpa [hslot] using h₂,
        by simpa [hslot] using h₃, by simpa [hslot] using h₄, by simp [hslot], by omega⟩
    · have hb' : s.realArray "key" μ ≤ s.realArray "key" (s.nat "ν") := by
        simpa [hslot] using hb'
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h.link hT hν hνP hνZ hμ hrank (.inl ⟨rfl, rfl⟩) hb'
      refine ⟨_, _, _, by simpa [WorkIn, hslot] using h₁, by simpa [hslot] using h₂,
        by simpa [hslot] using h₃, by simpa [hslot] using h₄, by simpa [hslot] using h₅, by omega⟩
  · -- the root goes to its place
    have hb : s.natArray "slot" (s.natArray "rank" (s.nat "ν")) = 0 := by simpa using hb
    have hcard := Finset.card_insert_of_notMem hνZ
    simp only [wp_seq, wp_setNat, wp_setNatArray, wp_cond, wp_skip]
    refine ⟨by omega, by omega, fun hb' => ⟨by omega, ?_⟩, fun hb' => ⟨by omega, ?_⟩⟩
    · have hb' : s.natArray "rank" (s.nat "ν") < s.nat "high" := by simpa using hb'
      obtain ⟨h₁, h₂⟩ := h.place hT hν hνP hb (ite_eq_left hb').symm
      exact ⟨_, _, _, by simpa [WorkIn] using h₁, h₂, by omega⟩
    · have hb' : ¬ s.natArray "rank" (s.nat "ν") < s.nat "high" := by simpa using hb'
      obtain ⟨h₁, h₂⟩ := h.place hT hν hνP hb (ite_eq_right hb').symm
      exact ⟨_, _, _, by simpa [WorkIn] using h₁, h₂, by omega⟩

/-- The first loop of `heapDeleteMax`: the hollow roots are destroyed, and the full ones linked. -/
theorem heapRoots_wp (h : WorkIn B s L T ch P Z H) (hT : ∀ t, t ∈ T ↔ t ∈ P ∨ t ∈ Z)
    (hk : D + 18 * P.length + 10 * Z.card + 23 * H + 1 ≤ k) :
    wp (.loop (𝟎 <ₙ "pend") (
      "ν" ≔ .pred "pend" ;;
      "pend" ≔ "sib"⟪"ν"⟫ ;;
      .cond ("item"⟪"ν"⟫ =ₙ 𝟎) heapDestroy heapLink))
      (fun s' k' => ∃ L' T' ch' Z' H', WorkIn B s' L' T' ch' [] Z' H' ∧ (∀ t, t ∈ T' ↔ t ∈ Z') ∧
        L' ⊆ L ∧ (∀ ξ ∈ L, s.natArray "item" ξ ≠ 0 → ξ ∈ L') ∧
        D + 10 * Z'.card + 23 * H' ≤ k') s k := by
  refine wp_loop (fun s' k' => ∃ L' T' ch' P' Z' H', WorkIn B s' L' T' ch' P' Z' H' ∧
    (∀ t, t ∈ T' ↔ t ∈ P' ∨ t ∈ Z') ∧ L' ⊆ L ∧
    (∀ ξ ∈ L, s.natArray "item" ξ ≠ 0 → ξ ∈ L') ∧ s'.natArray "item" = s.natArray "item" ∧
    D + 18 * P'.length + 10 * Z'.card + 23 * H' + 1 ≤ k')
    ⟨L, T, ch, P, Z, H, h, hT, subset_rfl, fun _ h' _ => h', rfl, hk⟩ ?_
  clear hk hT h
  rintro s₁ k ⟨L', T, ch, P, Z, H, h, hT, hsub, hful, hitem, hk⟩
  refine ⟨by omega, fun hb => ?_, fun hb => ?_⟩
  · -- the first pending root
    cases P with
    | nil => simp [show s₁.nat "pend" = 0 from h.chain] at hb
    | cons ν P =>
      obtain ⟨hpend, hP⟩ := h.chain
      have hnd := List.nodup_cons.1 h.nodup
      rw [List.length_cons] at hk
      have hνT : ν ∈ T := (hT ν).2 (.inl List.mem_cons_self)
      have hνZ : ν ∉ Z := h.notMem ν List.mem_cons_self
      have hT' : ∀ t, t ∈ T ↔ t = ν ∨ t ∈ P ∨ t ∈ Z := fun t => by
        rw [hT, List.mem_cons, or_assoc]
      have hchain := h.trees.chain ν (h.trees.root_mem ν hνT)
      have h' : Work B (s₁.nat "high") (s₁.natArray "sib" ν) (s₁.natArray "item")
          (s₁.natArray "sib") (s₁.natArray "kid") (s₁.natArray "rank") (s₁.natArray "slot")
          (s₁.realArray "key") L' T ch P Z H :=
        ⟨h.trees, h.slots, hP, hnd.2, fun t ht => h.notMem t (List.mem_cons_of_mem _ ht),
          h.card_le, h.cost⟩
      simp only [wp_seq, wp_setNat, wp_cond]
      refine ⟨by omega, by omega, by omega, fun hb => ?_, fun hb => ?_⟩
      · -- a hollow root
        have hν : s₁.natArray "item" ν = 0 := by simpa [hpend] using hb
        have hcost := hollowCost_erase (ch := ch) (h.trees.root_mem ν hνT) hν
        rw [h.cost] at hcost
        refine wp_call (heapDestroy_wp (D := D + 18 * ((ch ν).reverse ++ P).length + 10 * Z.card +
          23 * hollowCost (s₁.natArray "item") (L'.erase ν) ch + 1) (l := ch ν) (P := P)
          (by simpa [hpend] using hchain) (by simpa [hpend] using hP) ?_ ?_) ?_
        · refine List.nodup_append.2 ⟨h.trees.nodup (h.trees.root_mem ν hνT), hnd.2, ?_⟩
          rintro c hc _ hc' rfl
          exact h.trees.child_notMem ν (h.trees.root_mem ν hνT) c hc
            ((hT c).2 (.inl (List.mem_cons_of_mem _ hc')))
        · simp only [List.length_append, List.length_reverse]
          omega
        · rintro s₂ k₂ ⟨h₁, h₂, h₃⟩ hf
          have hhigh := hf.nat "high" (by decide)
          have hitem₂ := hf.natArray "item" (by decide)
          have hkid := hf.natArray "kid" (by decide)
          have hrank := hf.natArray "rank" (by decide)
          have hslot := hf.natArray "slot" (by decide)
          have hkey := hf.realArray "key" (by decide)
          simp only [Memory.nat_setNat, Memory.natArray_setNat, Memory.realArray_setNat] at *
          obtain ⟨L₂, T₂, H₂, hL₂, hful₂, hH, hw, hT₂⟩ := h'.destroy hT' hν hnd.1 h₂ h₁
          refine ⟨L₂, T₂, ch, _, Z, H₂, ?_, hT₂, hL₂.trans hsub, fun ξ hξ hξ' =>
            hful₂ ξ (hful ξ hξ hξ') (by rwa [hitem]), hitem₂.trans hitem, by omega⟩
          simpa [WorkIn, hhigh, hitem₂, hkid, hrank, hslot, hkey] using hw
      · -- a full root
        have hν : s₁.natArray "item" ν ≠ 0 := by simpa [hpend] using hb
        refine wp_call (heapLink_wp (D := D + 18 * P.length + 23 * H + 1) (P := P) (Z := Z)
          (by simpa [WorkIn, hpend] using h') (by simpa [hpend] using hT')
          (by simpa [hpend] using hν) (by simpa [hpend] using hnd.1)
          (by simpa [hpend] using hνZ) (by omega)) ?_
        rintro s₂ k₂ ⟨T₂, Z₂, ch₂, h₁, h₂, h₃⟩ hf
        have hitem₂ := hf.natArray "item" (by decide)
        exact ⟨L', T₂, ch₂, P, Z₂, H, h₁, h₂, hsub, hful, by simpa using hitem₂.trans hitem,
          by omega⟩
  · cases P with
    | nil =>
      rw [List.length_nil] at hk
      exact ⟨L', T, ch, Z, H, h, by simpa using hT, hsub, hful, by omega⟩
    | cons ν P => simp [h.chain.1] at hb

/-- The processed roots become the roots of the heap, and `best` points to one of largest key. -/
theorem heapCollect_wp (h : WorkIn B s L T ch [] Z H) (hT : ∀ t, t ∈ T ↔ t ∈ Z)
    (hk : D + 10 * s.nat "high" + 4 ≤ k) :
    wp heapCollect (fun s' k' => ∃ R : List ℕ, R.Nodup ∧ (∀ t, t ∈ R ↔ t ∈ T) ∧
      Chain (s'.natArray "sib") (s'.nat "roots") R ∧
      (∀ c, c ∉ T → s'.natArray "sib" c = s.natArray "sib" c) ∧
      (∀ i ≤ B, s'.natArray "slot" i = 0) ∧
      (T.Nonempty → ∃ b ∈ T, s'.nat "best" = b + 1 ∧
        ∀ t ∈ T, s.realArray "key" t ≤ s.realArray "key" b) ∧ D ≤ k') s k := by
  have hslots := h.slots
  rw [heapCollect]
  simp only [wp_seq, wp_setNat]
  refine ⟨by omega, by omega, wp_forLt (N := s.nat "high") (fun j s' k' => ∃ R : List ℕ,
    R.Nodup ∧ (∀ t, t ∈ R ↔ t ∈ Z ∧ s.natArray "rank" t < j) ∧
    Chain (s'.natArray "sib") (s'.nat "roots") R ∧
    (∀ c, c ∉ T → s'.natArray "sib" c = s.natArray "sib" c) ∧
    (∀ i, i < j → s'.natArray "slot" i = 0) ∧
    (∀ i, j ≤ i → s'.natArray "slot" i = s.natArray "slot" i) ∧
    s'.realArray "key" = s.realArray "key" ∧
    (R = [] ∧ s'.nat "best" = 0 ∨ ∃ b ∈ R, s'.nat "best" = b + 1 ∧
      ∀ t ∈ R, s.realArray "key" t ≤ s.realArray "key" b) ∧
    D + 10 * (s.nat "high" - j) + 1 ≤ k') (by decide) (by simp) ?_ ?_ ?_⟩
  · refine ⟨by omega, [], ?_⟩
    simp only [Chain]
    simp
    omega
  · rintro j s₁ k₁ hj hi hn ⟨R, hR, hmem, hchain, hsib, hslot₀, hslot₁, hkey, hbest, hk₁⟩
    refine ⟨by omega, ?_⟩
    have hjB : j ≤ B := hj.le.trans hslots.high_le
    simp only [wp_cond, wp_seq, wp_setNat, wp_setNatArray, wp_skip]
    refine ⟨by omega, fun hb => ?_, fun hb => ?_⟩
    · have hb : 0 < s.natArray "slot" j := by simpa [hi, hslot₁ j le_rfl] using hb
      obtain ⟨z, hz, hzs, hzr⟩ := (hslots.eq_zero_or j hjB).resolve_left hb.ne'
      have hzs₁ : s₁.natArray "slot" j = z + 1 := (hslot₁ j le_rfl).trans hzs
      have hzR : z ∉ R := fun h' => by
        have := ((hmem z).1 h').2
        omega
      have hmem' : ∀ t, t ∈ z :: R ↔ t ∈ Z ∧ s.natArray "rank" t < j + 1 := by
        intro t
        rw [List.mem_cons, hmem]
        constructor
        · rintro (rfl | h')
          · exact ⟨hz, by omega⟩
          · exact ⟨h'.1, by omega⟩
        · rintro ⟨h₁, h₂⟩
          obtain h₂ | h₂ := Nat.lt_succ_iff_lt_or_eq.1 h₂
          · exact .inr ⟨h₁, h₂⟩
          · exact .inl (hslots.eq_of_rank_eq h₁ hz (h₂.trans hzr.symm))
      have hchain' : Chain (update (s₁.natArray "sib") z (s₁.nat "roots")) (z + 1) (z :: R) :=
        ⟨rfl, by
          rw [update_self]
          exact Chain.congr hchain fun i hi => update_of_ne (ne_of_mem_of_not_mem hi hzR) ..⟩
      have hsib' : ∀ c, c ∉ T →
          update (s₁.natArray "sib") z (s₁.nat "roots") c = s.natArray "sib" c := fun c hc => by
        rw [update_of_ne fun e : c = z => hc (e ▸ (hT z).2 hz), hsib c hc]
      have hslot₀' : ∀ i, i < j + 1 → update (s₁.natArray "slot") j 0 i = 0 := fun i hi' => by
        by_cases e : i = j
        · simp [e]
        · rw [update_of_ne e, hslot₀ i (by omega)]
      have hslot₁' : ∀ i, j + 1 ≤ i →
          update (s₁.natArray "slot") j 0 i = s.natArray "slot" i := fun i hi' => by
        rw [update_of_ne (by omega), hslot₁ i (by omega)]
      refine ⟨by omega, by omega, by omega, by omega, by omega, fun hb' => ?_, fun hb' => ?_⟩
      · have hR₀ : R = [] := by
          obtain h' | ⟨b, -, h', -⟩ := hbest
          · exact h'.1
          · simp [h'] at hb'
        refine ⟨by omega, by simpa using hi, by simpa using hn, by omega, z :: R,
          List.nodup_cons.2 ⟨hzR, hR⟩, hmem', by simpa [hi, hzs₁] using hchain',
          by simpa [hi, hzs₁] using hsib', by simpa [hi, hzs₁] using hslot₀',
          by simpa [hi, hzs₁] using hslot₁', by simpa using hkey, .inr ⟨z, by simp, ?_, ?_⟩,
          by omega⟩
        · simp [hi, hzs₁]
        · simp [hR₀]
      · obtain ⟨-, h'⟩ | ⟨b, hbR, hbb, hbk⟩ := hbest
        · simp [h'] at hb'
        refine ⟨by omega, fun hb₂ => ?_, fun hb₂ => ?_⟩
        · have hb₂ : s.realArray "key" b < s.realArray "key" z := by
            simpa [hi, hzs₁, hbb, hkey] using hb₂
          refine ⟨by omega, by simpa using hi, by simpa using hn, by omega, z :: R,
            List.nodup_cons.2 ⟨hzR, hR⟩, hmem', by simpa [hi, hzs₁] using hchain',
            by simpa [hi, hzs₁] using hsib', by simpa [hi, hzs₁] using hslot₀',
            by simpa [hi, hzs₁] using hslot₁', by simpa using hkey,
            .inr ⟨z, by simp, by simp [hi, hzs₁], ?_⟩, by omega⟩
          simp only [List.mem_cons, forall_eq_or_imp, le_rfl, true_and]
          exact fun t ht => (hbk t ht).trans hb₂.le
        · have hb₂ : s.realArray "key" z ≤ s.realArray "key" b := by
            simpa [hi, hzs₁, hbb, hkey] using hb₂
          refine ⟨by omega, by simpa using hi, by simpa using hn, by omega, z :: R,
            List.nodup_cons.2 ⟨hzR, hR⟩, hmem', by simpa [hi, hzs₁] using hchain',
            by simpa [hi, hzs₁] using hsib', by simpa [hi, hzs₁] using hslot₀',
            by simpa [hi, hzs₁] using hslot₁', by simpa using hkey,
            .inr ⟨b, by simp [hbR], by simpa using hbb, ?_⟩, by omega⟩
          simp only [List.mem_cons, forall_eq_or_imp]
          exact ⟨hb₂, hbk⟩
    · have hb : s.natArray "slot" j = 0 := by simpa [hi, hslot₁ j le_rfl] using hb
      have hmem' : ∀ t, t ∈ R ↔ t ∈ Z ∧ s.natArray "rank" t < j + 1 := by
        intro t
        rw [hmem]
        refine and_congr_right fun ht => ⟨fun h' => by omega, fun h' => ?_⟩
        refine (Nat.lt_succ_iff_lt_or_eq.1 h').resolve_right fun e => ?_
        have := hslots.slot_rank t ht
        rw [e, hb] at this
        omega
      refine ⟨by omega, hi, hn, by omega, R, hR, hmem', by simpa using hchain,
        by simpa using hsib, ?_, ?_, by simpa using hkey, by simpa using hbest, by omega⟩
      · intro i hi'
        obtain hi' | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi'
        · simpa using hslot₀ i hi'
        · simpa [hslot₁ i le_rfl] using hb
      · intro i hi'
        simpa using hslot₁ i (by omega)
  · rintro s₁ k₁ hi hn ⟨R, hR, hmem, hchain, hsib, hslot₀, hslot₁, hkey, hbest, hk₁⟩
    have hmem' : ∀ t, t ∈ R ↔ t ∈ T := fun t => by
      rw [hmem, hT]
      exact and_iff_left_of_imp (hslots.rank_lt t)
    refine ⟨by omega, R, hR, hmem', hchain, hsib, fun i hiB => ?_, fun hne => ?_, by omega⟩
    · by_cases hi' : i < s.nat "high"
      · exact hslot₀ i hi'
      · rw [hslot₁ i (by omega)]
        refine (hslots.eq_zero_or i hiB).resolve_right ?_
        rintro ⟨z, hz, -, hzr⟩
        have := hslots.rank_lt z hz
        omega
    · obtain ⟨t, ht⟩ := hne
      obtain ⟨rfl, -⟩ | ⟨b, hb, hbb, hbk⟩ := hbest
      · exact absurd ((hmem' t).2 ht) List.not_mem_nil
      · exact ⟨b, (hmem' b).1 hb, hbb, fun t ht => hbk t ((hmem' t).2 ht)⟩

end Nagamochi1992.External.FredmanTarjan1984.HollowHeap
