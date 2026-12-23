module

public import Nagamochi1992.Section3.ScanLemmas
public import Nagamochi1992.Programs.Code

/-! # What the memory of the programs represents -/

@[expose] public section

namespace Nagamochi1992.Programs

open Graph

/-- The pointer `p` leads through the array `next` to the entries of the list `l`, in order. A
pointer to the entry `i` is `i + 1`, and `0` is the end of a list. -/
def Chain (next : ℕ → ℕ) : ℕ → List ℕ → Prop
  | p, [] => p = 0
  | p, i :: l => p = i + 1 ∧ Chain next (next i) l

/-- The current graph of the memory is `H`: its nodes are the first `N` entries of `node`, its edges
the first `M` entries of `eid`, without repetition, and `a` and `b` give the ends of the edges. -/
structure Current (s : Memory) (H : Graph ℕ ℕ) : Prop where
  bijOn_node : Set.BijOn (s.natArray "node") {j | j < s.nat "N"} V(H)
  bijOn_eid : Set.BijOn (s.natArray "eid") {j | j < s.nat "M"} E(H)
  isLink : ∀ e ∈ E(H), H.IsLink e (s.natArray "a" e) (s.natArray "b" e)

/-- The lists of the edges incident to the nodes of `H`: that of `x` has the entries `adj x`, and
its entry `h` stands for the edge `hedge[h]` from `x` to `hto[h]`. -/
structure HasLists (s : Memory) (H : Graph ℕ ℕ) (adj : ℕ → List ℕ) : Prop where
  chain : ∀ x ∈ V(H), Chain (s.natArray "hnext") (s.natArray "hhead" x) (adj x)
  nodup : ∀ x ∈ V(H), ((adj x).map (s.natArray "hedge")).Nodup
  mem_iff : ∀ x ∈ V(H), ∀ e y,
    (∃ h ∈ adj x, s.natArray "hedge" h = e ∧ s.natArray "hto" h = y) ↔ H.IsLink e x y
  sum_length_le : ∀ l : List ℕ, l.Nodup → (∀ x ∈ l, x ∈ V(H)) →
    (l.map fun x => (adj x).length).sum ≤ 2 * E(H).ncard

/-- The nodes of the input that `side` marks. -/
def markedSide (s : Memory) : Set ℕ := {x | x < s.nat "n" ∧ s.natArray "side" x = 1}

/-- `side` holds only zeros and ones on the nodes of the input. -/
def SideIsBinary (s : Memory) : Prop :=
  ∀ x < s.nat "n", s.natArray "side" x = 0 ∨ s.natArray "side" x = 1

variable {s s' : Memory} {H : Graph ℕ ℕ}

/-- The current graph depends only on the registers and arrays that represent it. -/
theorem Current.congr (h : Current s H) (hN : s'.nat "N" = s.nat "N")
    (hM : s'.nat "M" = s.nat "M") (hnode : s'.natArray "node" = s.natArray "node")
    (heid : s'.natArray "eid" = s.natArray "eid") (ha : s'.natArray "a" = s.natArray "a")
    (hb : s'.natArray "b" = s.natArray "b") : Current s' H :=
  ⟨by rw [hN, hnode]; exact h.bijOn_node, by rw [hM, heid]; exact h.bijOn_eid,
    by rw [ha, hb]; exact h.isLink⟩

/-- A program that writes none of the registers and arrays of the current graph keeps it. -/
theorem Current.frame {P : Program} (h : Current s H) (hf : Frame P s s')
    (hN : "N" ∉ P.natWrites) (hM : "M" ∉ P.natWrites) (hnode : "node" ∉ P.natArrayWrites)
    (heid : "eid" ∉ P.natArrayWrites) (ha : "a" ∉ P.natArrayWrites)
    (hb : "b" ∉ P.natArrayWrites) : Current s' H :=
  h.congr (hf.nat _ hN) (hf.nat _ hM) (hf.natArray _ hnode) (hf.natArray _ heid)
    (hf.natArray _ ha) (hf.natArray _ hb)

theorem Current.ncard_vertexSet (h : Current s H) : V(H).ncard = s.nat "N" := by
  rw [← h.bijOn_node.image_eq, h.bijOn_node.injOn.ncard_image]
  exact (Set.ncard_eq_toFinset_card' _).trans (by simp)

theorem Current.ncard_edgeSet (h : Current s H) : E(H).ncard = s.nat "M" := by
  rw [← h.bijOn_eid.image_eq, h.bijOn_eid.injOn.ncard_image]
  exact (Set.ncard_eq_toFinset_card' _).trans (by simp)

/-- The lists of incident edges depend only on the arrays that represent them. -/
theorem HasLists.congr {adj : ℕ → List ℕ} (h : HasLists s H adj)
    (h₁ : s'.natArray "hnext" = s.natArray "hnext") (h₂ : s'.natArray "hhead" = s.natArray "hhead")
    (h₃ : s'.natArray "hedge" = s.natArray "hedge") (h₄ : s'.natArray "hto" = s.natArray "hto") :
    HasLists s' H adj :=
  ⟨by rw [h₁, h₂]; exact h.chain, by rw [h₃]; exact h.nodup, by rw [h₃, h₄]; exact h.mem_iff,
    h.sum_length_le⟩

end Nagamochi1992.Programs
