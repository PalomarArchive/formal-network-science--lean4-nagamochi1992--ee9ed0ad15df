module

public import Nagamochi1992.Programs.Lists
public import Nagamochi1992.Programs.Loading

/-! # The sets of parallel edges

Lines 6 and 7 of FOREST and of CAPFOREST go through the unscanned edges of a node `x` neighbour by
neighbour: for each node `y` adjacent to `x`, the edges of `E_xy`. The program `prepareClasses`
makes the lists of the neighbours of the nodes, and the list of the edges of each nonempty set
`E_xy`, as the paper remarks on p. 56. The programs `forest` and `capforest` do without these lists,
since the order of the edges of `x` does not matter (`forest_iff_ungrouped`). It goes through the
list of the edges incident to each node `x`; the array `seen` marks the neighbours of `x` that have
been found, and `kept` gives their entries in the list of `x`. -/

@[expose] public section

namespace Nagamochi1992.Programs

open Graph Program

/-! ### The program -/

/-- The edges incident to the node `x` are grouped by their other ends. The entry `h - 1` of the
list of `x`, with `y = hto[h - 1]`, enters the list of the edges of a neighbour of `x`: that of the
entry `kept[y]` if `y` has been found, which `seen[y] = x + 1` says, and otherwise that of the new
entry `z`, which enters the list of the neighbours of `x`. -/
def groupNode : Program :=
  "h" ≔ "hhead"⟪"x"⟫ ;;
  .loop (𝟎 <ₙ "h") (
    "y" ≔ "hto"⟪.pred "h"⟫ ;;
    .cond ("seen"⟪"y"⟫ =ₙ .succ "x")
      ("enext"⟦.pred "h"⟧ ≔ "ehead"⟪"kept"⟪"y"⟫⟫ ;;
        "ehead"⟦"kept"⟪"y"⟫⟧ ≔ "h")
      ("seen"⟦"y"⟧ ≔ .succ "x" ;;
        "kept"⟦"y"⟧ ≔ "z" ;;
        "nto"⟦"z"⟧ ≔ "y" ;;
        "nnext"⟦"z"⟧ ≔ "nhead"⟪"x"⟫ ;;
        "nhead"⟦"x"⟧ ≔ .succ "z" ;;
        "enext"⟦.pred "h"⟧ ≔ 𝟎 ;;
        "ehead"⟦"z"⟧ ≔ "h" ;;
        "z" ≔ .succ "z") ;;
    "h" ≔ "hnext"⟪.pred "h"⟫)

/-- The lists of the neighbours of the nodes of the input, and the lists of the edges of the sets
`E_xy`. The list of the neighbours of `x` starts at `nhead[x]` and goes on by `nnext`; its entry `i`
stands for the node `y = nto[i]`, and the list of the edges between `x` and `y` starts at `ehead[i]`
and goes on by `enext`; its entry `h` stands for the edge `hedge[h]`. -/
def prepareClasses : Program :=
  loadGraph ;;
  buildLists ;;
  forLt "i" "n" ("seen"⟦"i"⟧ ≔ 𝟎 ;; "nhead"⟦"i"⟧ ≔ 𝟎) ;;
  "z" ≔ 𝟎 ;;
  forLt "x" "n" groupNode

/-! ### Entries grouped by target -/

/-- The entries `h` of the set `S`, each with a source `own h` and a target `tgt h`, are grouped:
for each source `x < n`, the list `nb x` has one entry `i` for each target `nto i` of the entries
of `x`, and the list `ed i` holds the entries of `S` from `x` to `nto i`. The entries `i` are below
`z`. -/
private structure Groups (n : ℕ) (own tgt : ℕ → ℕ) (S : Set ℕ)
    (nnext nhead enext ehead nto : ℕ → ℕ) (z : ℕ) (nb ed : ℕ → List ℕ) : Prop where
  neighbours : ∀ x < n, Chain nnext (nhead x) (nb x)
  lt : ∀ x < n, ∀ i ∈ nb x, i < z
  edges : ∀ x < n, ∀ i ∈ nb x, Chain enext (ehead i) (ed i)
  ne_nil : ∀ x < n, ∀ i ∈ nb x, ed i ≠ []
  mem_iff : ∀ x < n, ∀ i ∈ nb x, ∀ h, h ∈ ed i ↔ h ∈ S ∧ own h = x ∧ tgt h = nto i
  exists_mem : ∀ h ∈ S, own h < n → ∃ i ∈ nb (own h), nto i = tgt h
  nodup : ∀ x < n, ((nb x).map nto).Nodup

namespace Groups

variable {n : ℕ} {own tgt : ℕ → ℕ} {S : Set ℕ} {nnext nhead enext ehead nto : ℕ → ℕ} {z : ℕ}
  {nb ed : ℕ → List ℕ} {h i : ℕ}

private theorem empty (hhead : ∀ x < n, nhead x = 0) :
    Groups n own tgt ∅ nnext nhead enext ehead nto 0 (fun _ => []) ed where
  neighbours x hx := hhead x hx
  lt := by simp
  edges := by simp
  ne_nil := by simp
  mem_iff := by simp
  exists_mem := by simp
  nodup := by simp

/-- A source without entries has no targets. -/
private theorem eq_nil (hg : Groups n own tgt S nnext nhead enext ehead nto z nb ed) {x : ℕ}
    (hx : x < n) (hS : ∀ h ∈ S, own h ≠ x) : nb x = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun i hi => ?_
  obtain ⟨h, hh⟩ := List.exists_mem_of_ne_nil _ (hg.ne_nil x hx i hi)
  have := (hg.mem_iff x hx i hi h).1 hh
  exact hS h this.1 this.2.1

/-- An entry for a target has a single source. -/
private theorem source_unique (hg : Groups n own tgt S nnext nhead enext ehead nto z nb ed)
    {x x' : ℕ} (hx : x < n) (hx' : x' < n) (hi : i ∈ nb x) (hi' : i ∈ nb x') : x = x' := by
  obtain ⟨h, hh⟩ := List.exists_mem_of_ne_nil _ (hg.ne_nil x hx i hi)
  rw [← ((hg.mem_iff x hx i hi h).1 hh).2.1, ((hg.mem_iff x' hx' i hi' h).1 hh).2.1]

/-- A new entry whose target has the entry `i` enters the list `ed i`. -/
private theorem push (hg : Groups n own tgt S nnext nhead enext ehead nto z nb ed) (hh : h ∉ S)
    (hx : own h < n) (hi : i ∈ nb (own h)) (hto : nto i = tgt h) :
    Groups n own tgt (insert h S) nnext nhead (Function.update enext h (ehead i))
      (Function.update ehead i (h + 1)) nto z nb (Function.update ed i (h :: ed i)) := by
  have hnot : ∀ x < n, ∀ j ∈ nb x, h ∉ ed j := fun x hx j hj hmem =>
    hh ((hg.mem_iff x hx j hj h).1 hmem).1
  refine ⟨hg.neighbours, hg.lt, fun x' hx' j hj => ?_, fun x' hx' j hj => ?_,
    fun x' hx' j hj g => ?_, fun g hg' hx' => ?_, hg.nodup⟩
  · by_cases hji : j = i
    · subst hji
      simpa using (hg.edges x' hx' j hj).push (hnot x' hx' j hj)
    · simpa [hji] using (hg.edges x' hx' j hj).update (hnot x' hx' j hj)
  · by_cases hji : j = i
    · simp [hji]
    · simpa [hji] using hg.ne_nil x' hx' j hj
  · by_cases hji : j = i
    · subst hji
      obtain rfl := hg.source_unique hx hx' hi hj
      rw [Function.update_self, List.mem_cons, hg.mem_iff _ hx _ hi, Set.mem_insert_iff]
      constructor
      · rintro (rfl | h')
        exacts [⟨.inl rfl, rfl, hto.symm⟩, ⟨.inr h'.1, h'.2⟩]
      · rintro ⟨rfl | h', h''⟩
        exacts [.inl rfl, .inr ⟨h', h''⟩]
    · rw [Function.update_of_ne hji, hg.mem_iff x' hx' j hj, Set.mem_insert_iff]
      refine ⟨fun h' => ⟨.inr h'.1, h'.2⟩, ?_⟩
      rintro ⟨rfl | h', rfl, h''⟩
      · exact absurd (List.inj_on_of_nodup_map (hg.nodup _ hx) hj hi (h''.symm.trans hto.symm)) hji
      · exact ⟨h', rfl, h''⟩
  · rcases hg' with rfl | hg'
    · exact ⟨i, hi, hto⟩
    · exact hg.exists_mem g hg' hx'

/-- A new entry whose target has no entry makes the entry `z` for it. -/
private theorem pushNew (hg : Groups n own tgt S nnext nhead enext ehead nto z nb ed) (hh : h ∉ S)
    (hx : own h < n) (hnew : ∀ i ∈ nb (own h), nto i ≠ tgt h) :
    Groups n own tgt (insert h S) (Function.update nnext z (nhead (own h)))
      (Function.update nhead (own h) (z + 1)) (Function.update enext h 0)
      (Function.update ehead z (h + 1)) (Function.update nto z (tgt h)) (z + 1)
      (Function.update nb (own h) (z :: nb (own h))) (Function.update ed z [h]) := by
  have hz : ∀ x < n, z ∉ nb x := fun x hx h' => lt_irrefl _ (hg.lt x hx z h')
  have hmem : ∀ x < n, ∀ j, j ∈ Function.update nb (own h) (z :: nb (own h)) x →
      (j = z ∧ x = own h) ∨ (j ≠ z ∧ j ∈ nb x) := by
    intro x hx' j hj
    by_cases hxx : x = own h
    · subst hxx
      rw [Function.update_self, List.mem_cons] at hj
      rcases hj with rfl | hj
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨ne_of_mem_of_not_mem hj (hz _ hx'), hj⟩
    · rw [Function.update_of_ne hxx] at hj
      exact .inr ⟨ne_of_mem_of_not_mem hj (hz _ hx'), hj⟩
  have hnot : ∀ x < n, ∀ j ∈ nb x, h ∉ ed j := fun x hx j hj hmem =>
    hh ((hg.mem_iff x hx j hj h).1 hmem).1
  have hmap : ∀ x < n, (nb x).map (Function.update nto z (tgt h)) = (nb x).map nto :=
    fun x hx => List.map_congr_left fun j hj =>
      Function.update_of_ne (ne_of_mem_of_not_mem hj (hz x hx)) _ _
  refine ⟨fun x hx' => ?_, fun x hx' j hj => ?_, fun x hx' j hj => ?_, fun x hx' j hj => ?_,
    fun x hx' j hj g => ?_, fun g hg' hx' => ?_, fun x hx' => ?_⟩
  · by_cases hxx : x = own h
    · subst hxx
      simpa using (hg.neighbours _ hx).push (hz _ hx)
    · simpa [hxx] using (hg.neighbours x hx').update (hz x hx')
  · rcases hmem x hx' j hj with ⟨rfl, -⟩ | ⟨-, hj⟩
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hg.lt x hx' j hj)
  · rcases hmem x hx' j hj with ⟨rfl, -⟩ | ⟨hjz, hj⟩
    · simp
    · simpa [hjz] using (hg.edges x hx' j hj).update (hnot x hx' j hj)
  · rcases hmem x hx' j hj with ⟨rfl, -⟩ | ⟨hjz, hj⟩
    · simp
    · simpa [hjz] using hg.ne_nil x hx' j hj
  · rcases hmem x hx' j hj with ⟨rfl, rfl⟩ | ⟨hjz, hj'⟩
    · rw [Function.update_self, Function.update_self, List.mem_singleton, Set.mem_insert_iff]
      constructor
      · rintro rfl
        exact ⟨.inl rfl, rfl, rfl⟩
      · rintro ⟨h' | h', h₁, h₂⟩
        · exact h'
        · obtain ⟨i, hi, hto⟩ := hg.exists_mem g h' (h₁ ▸ hx)
          exact absurd (hto.trans h₂) (hnew i (h₁ ▸ hi))
    · rw [Function.update_of_ne hjz, Function.update_of_ne hjz, hg.mem_iff x hx' j hj',
        Set.mem_insert_iff]
      refine ⟨fun h' => ⟨.inr h'.1, h'.2⟩, ?_⟩
      rintro ⟨rfl | h', rfl, h''⟩
      · exact absurd h''.symm (hnew j hj')
      · exact ⟨h', rfl, h''⟩
  · rcases hg' with rfl | hg'
    · exact ⟨z, by simp, by simp⟩
    · obtain ⟨i, hi, hto⟩ := hg.exists_mem g hg' hx'
      refine ⟨i, ?_, by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi (hz _ hx')), hto]⟩
      by_cases hgh : own g = own h
      · rw [hgh, Function.update_self, ← hgh]
        exact List.mem_cons_of_mem _ hi
      · rwa [Function.update_of_ne hgh]
  · by_cases hxx : x = own h
    · subst hxx
      rw [Function.update_self, List.map_cons, hmap _ hx, Function.update_self, List.nodup_cons]
      refine ⟨fun h' => ?_, hg.nodup _ hx⟩
      obtain ⟨i, hi, hto⟩ := List.mem_map.1 h'
      exact hnew i hi hto
    · rw [Function.update_of_ne hxx, hmap x hx']
      exact hg.nodup x hx'

end Groups

/-! ### The scan of a list -/

/-- The nodes `y < n` with `seen y = x + 1` are the targets of the entries of `l`, and `kept y` is
the entry of `y`. -/
private structure Marks (n x : ℕ) (seen kept nto : ℕ → ℕ) (l : List ℕ) : Prop where
  le : ∀ y < n, seen y ≤ x + 1
  kept : ∀ y < n, seen y = x + 1 → kept y ∈ l ∧ nto (kept y) = y
  seen : ∀ i ∈ l, seen (nto i) = x + 1

private theorem Marks.push {n x z y : ℕ} {seen kept nto : ℕ → ℕ} {l : List ℕ}
    (h : Marks n x seen kept nto l) (hz : ∀ i ∈ l, i < z) :
    Marks n x (Function.update seen y (x + 1)) (Function.update kept y z)
      (Function.update nto z y) (z :: l) where
  le y' hy' := by
    by_cases hyy : y' = y
    · simp [hyy]
    · simpa [hyy] using h.le y' hy'
  kept y' hy' hs := by
    by_cases hyy : y' = y
    · simp [hyy]
    · rw [Function.update_of_ne hyy] at hs
      obtain ⟨h₁, h₂⟩ := h.kept y' hy' hs
      rw [Function.update_of_ne hyy, Function.update_of_ne (hz _ h₁).ne]
      exact ⟨List.mem_cons_of_mem _ h₁, h₂⟩
  seen i hi := by
    rcases List.mem_cons.1 hi with rfl | hi
    · simp
    · rw [Function.update_of_ne (hz i hi).ne]
      by_cases hyy : nto i = y
      · simp [hyy]
      · rw [Function.update_of_ne hyy]
        exact h.seen i hi

/-- The memory when the entries of `S` have been grouped. The arrays `nx`, `hd` and `tgt` are those
of the lists of incident edges. -/
private structure Grouping (n : ℕ) (own nx hd tgt : ℕ → ℕ) (S : Set ℕ) (nb ed : ℕ → List ℕ)
    (s : Memory) : Prop where
  hnext : s.natArray "hnext" = nx
  hhead : s.natArray "hhead" = hd
  hto : s.natArray "hto" = tgt
  groups : Groups n own tgt S (s.natArray "nnext") (s.natArray "nhead") (s.natArray "enext")
    (s.natArray "ehead") (s.natArray "nto") (s.nat "z") nb ed

/-- `groupNode` groups the entries of the list `l` of the node `x`, in a constant time for each. -/
private theorem groupNode_spec {n x : ℕ} {own nx hd tgt : ℕ → ℕ} {S : Set ℕ} {nb ed : ℕ → List ℕ}
    {s : Memory} {l : List ℕ} (hs : Grouping n own nx hd tgt S nb ed s) (hxs : s.nat "x" = x)
    (hx : x < n) (hl : Chain nx (hd x) l) (hown : ∀ h ∈ l, own h = x) (htgt : ∀ h ∈ l, tgt h < n)
    (hS : ∀ h ∈ S, own h ≠ x) (hseen : ∀ y < n, s.natArray "seen" y ≤ x) :
    Within groupNode s (12 * l.length + 2) fun s' => ∃ nb ed,
      Grouping n own nx hd tgt (S ∪ {h | h ∈ l}) nb ed s' ∧
        ∀ y < n, s'.natArray "seen" y ≤ x + 1 := by
  apply Within.of_wp
  rw [groupNode, wp_seq, wp_setNat]
  refine ⟨by omega, wp_loop (fun s₁ k => ∃ l₁ S₁ nb ed, Chain nx (s₁.nat "h") l₁ ∧
    (∀ h ∈ l₁, h ∈ l ∧ h ∉ S₁) ∧ S₁ ∪ {h | h ∈ l₁} = S ∪ {h | h ∈ l} ∧ s₁.nat "x" = x ∧
    Grouping n own nx hd tgt S₁ nb ed s₁ ∧
    Marks n x (s₁.natArray "seen") (s₁.natArray "kept") (s₁.natArray "nto") (nb x) ∧
    12 * l₁.length + 1 ≤ k) ?_ ?_⟩
  · refine ⟨l, S, nb, ed, by simpa [hs.hhead, hxs] using hl,
      fun h hh => ⟨hh, fun h' => hS h h' (hown h hh)⟩, rfl, by simpa using hxs,
      ⟨hs.1, hs.2, hs.3, by simpa using hs.4⟩, ?_, by omega⟩
    rw [hs.groups.eq_nil hx hS]
    exact ⟨fun y hy => (hseen y hy).trans (Nat.le_succ x),
      fun y hy h => absurd (hseen y hy) (by simp only [Memory.natArray_setNat] at h; omega),
      by simp⟩
  rintro s₁ k ⟨l₁, S₁, nb, ed, hl₁, hsub, hunion, hx₁, ⟨hnx₁, hhd₁, hto₁, hg⟩, hm, hk⟩
  rcases l₁ with - | ⟨i, l₂⟩
  · have h0 : s₁.nat "h" = 0 := hl₁
    refine ⟨by omega, fun h => absurd h (by simp [h0]),
      fun _ => ⟨nb, ed, ⟨hnx₁, hhd₁, hto₁, ?_⟩, hm.le⟩⟩
    rw [← hunion]
    simpa using hg
  have hnd := hl₁.nodup
  obtain ⟨hi, hl₂⟩ := hl₁
  obtain ⟨hil, hiS⟩ := hsub i (by simp)
  have hsub₂ : ∀ h ∈ l₂, h ∈ l ∧ h ∉ insert i S₁ := fun h hh =>
    ⟨(hsub h (by simp [hh])).1, fun h' => (Set.mem_insert_iff.1 h').elim
      (fun h' => (List.nodup_cons.1 hnd).1 (h' ▸ hh)) (hsub h (by simp [hh])).2⟩
  have hunion₂ : insert i S₁ ∪ {h | h ∈ l₂} = S ∪ {h | h ∈ l} := by
    rw [← hunion]
    ext h
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, List.mem_cons]
    tauto
  have hix := hown i hil
  subst hix
  simp only [List.length_cons, Nat.mul_succ] at hk
  refine ⟨by omega, fun _ => ?_, fun h => absurd h (by simp [hi])⟩
  simp only [wp_seq, wp_setNat, wp_cond, wp_setNatArray]
  refine ⟨by omega, by omega, fun hd => ⟨by omega, by omega, by omega, ?_⟩, fun hd =>
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩⟩
  · have hd' : s₁.natArray "seen" (tgt i) = own i + 1 := by simpa [hi, hto₁, hx₁] using hd
    obtain ⟨h₁, h₂⟩ := hm.kept _ (htgt i hil) hd'
    refine ⟨l₂, insert i S₁, nb, Function.update ed (s₁.natArray "kept" (tgt i))
      (i :: ed (s₁.natArray "kept" (tgt i))), ?_, hsub₂, hunion₂, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_,
      by omega⟩
    rotate_left 5
    · simpa [hi, hto₁] using hg.push hiS hx h₁ h₂
    · simpa [hi, hto₁] using hm
    · simpa [hi, hnx₁] using hl₂
    · simpa using hx₁
    · simpa using hnx₁
    · simpa using hhd₁
    · simpa using hto₁
  · have hd' : s₁.natArray "seen" (tgt i) ≠ own i + 1 := by simpa [hi, hto₁, hx₁] using hd
    have hnew : ∀ j ∈ nb (own i), s₁.natArray "nto" j ≠ tgt i := fun j hj h =>
      hd' (h ▸ hm.seen j hj)
    refine ⟨l₂, insert i S₁, Function.update nb (own i) (s₁.nat "z" :: nb (own i)),
      Function.update ed (s₁.nat "z") [i], ?_, hsub₂, hunion₂, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, by omega⟩
    rotate_left 5
    · simpa [hi, hto₁, hx₁] using hg.pushNew hiS hx hnew
    · simpa [hi, hto₁, hx₁] using hm.push (y := tgt i) (hg.lt _ hx)
    · simpa [hi, hnx₁] using hl₂
    · simpa using hx₁
    · simpa using hnx₁
    · simpa using hhd₁
    · simpa using hto₁

/-! ### The whole program -/

variable {G : Graph ℕ ℕ} {s : Memory} {adj : ℕ → List ℕ} {n : ℕ} {own : ℕ → ℕ}

/-- An entry is in the list of one node only. -/
private theorem HasLists.exists_source (h : HasLists s G adj) :
    ∃ own : ℕ → ℕ, ∀ x ∈ V(G), ∀ i ∈ adj x, own i = x := by
  have hex : ∀ i, ∃ y, ∀ x ∈ V(G), i ∈ adj x → y = x := by
    intro i
    by_cases hi : ∃ y ∈ V(G), i ∈ adj y
    · obtain ⟨y, hy, hiy⟩ := hi
      exact ⟨y, fun x hx hix => ((h.mem_iff y hy _ _).1 ⟨i, hiy, rfl, rfl⟩).left_unique
        ((h.mem_iff x hx _ _).1 ⟨i, hix, rfl, rfl⟩)⟩
    · exact ⟨0, fun x hx hix => absurd ⟨x, hx, hix⟩ hi⟩
  choose own hown using hex
  exact ⟨own, fun x hx i hi => hown i x hx hi⟩

/-- When all the entries are grouped, the lists of the neighbours `y` of `x` and of the edges of the
sets `E_xy` are an order in which `x` can be scanned. -/
private theorem isScanOrder_of_groups (hl : HasLists s G adj) (hV : V(G) = {x | x < n})
    (hown : ∀ x ∈ V(G), ∀ h ∈ adj x, own h = x) {nnext nhead enext ehead nto : ℕ → ℕ} {z : ℕ}
    {nb ed : ℕ → List ℕ}
    (hg : Groups n own (s.natArray "hto") {h | ∃ x < n, h ∈ adj x} nnext nhead enext ehead nto z
      nb ed) {x : ℕ} (hx : x ∈ V(G)) :
    IsScanOrder G ∅ x ((nb x).map fun i => (nto i, (ed i).map (s.natArray "hedge"))) := by
  have hxn : x < n := by simpa [hV] using hx
  have hed : ∀ i ∈ nb x, ∀ h, h ∈ ed i ↔ h ∈ adj x ∧ s.natArray "hto" h = nto i := by
    intro i hi h
    rw [hg.mem_iff x hxn i hi]
    constructor
    · rintro ⟨⟨x', hx', hh⟩, rfl, hto⟩
      have := hown x' (by simpa [hV] using hx') h hh
      exact ⟨this ▸ hh, hto⟩
    · rintro ⟨hh, hto⟩
      exact ⟨⟨x, hxn, hh⟩, hown x hx h hh, hto⟩
  have hedges : ∀ i ∈ nb x, ∀ e, e ∈ (ed i).map (s.natArray "hedge") ↔ G.IsLink e x (nto i) := by
    intro i hi e
    rw [List.mem_map, ← hl.mem_iff x hx]
    constructor
    · rintro ⟨h, hh, he⟩
      exact ⟨h, ((hed i hi h).1 hh).1, he, ((hed i hi h).1 hh).2⟩
    · rintro ⟨h, hh, he, hto⟩
      exact ⟨h, (hed i hi h).2 ⟨hh, hto⟩, he⟩
  refine ⟨by simpa [List.map_map, Function.comp_def] using hg.nodup x hxn, fun y => ?_, ?_, ?_⟩
  · simp only [List.map_map, Function.comp_def, List.mem_map, Set.mem_empty_iff_false,
      not_false_eq_true, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨h, hh⟩ := List.exists_mem_of_ne_nil _ (hg.ne_nil x hxn i hi)
      exact ⟨_, (hedges i hi _).1 (List.mem_map_of_mem hh)⟩
    · rintro ⟨e, he⟩
      obtain ⟨h, hh, -, rfl⟩ := (hl.mem_iff x hx e y).2 he
      have hxh := hown x hx h hh
      have := hg.exists_mem h ⟨x, hxn, hh⟩ (hxh ▸ hxn)
      rwa [hxh] at this
  · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro i hi
    refine (hg.edges x hxn i hi).nodup.map_on fun h hh h' hh' heq => ?_
    exact List.inj_on_of_nodup_map (hl.nodup x hx) ((hed i hi h).1 hh).1 ((hed i hi h').1 hh').1 heq
  · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro i hi e
    rw [← List.mem_map, hedges i hi e]
    simp

/-- The entries of all the nodes are grouped, in time `O(|V| + |E|)`. -/
private theorem groupNodes_spec (hl : HasLists s G adj) (hV : V(G) = {x | x < n})
    (hown : ∀ x ∈ V(G), ∀ h ∈ adj x, own h = x) (hn : s.nat "n" = n) (hz : s.nat "z" = 0)
    (hzero : ∀ x < n, s.natArray "seen" x = 0 ∧ s.natArray "nhead" x = 0) :
    Within (forLt "x" "n" groupNode) s (4 * n + 24 * E(G).ncard + 2) fun s' => ∃ nb ed,
      Grouping n own (s.natArray "hnext") (s.natArray "hhead") (s.natArray "hto")
        {h | ∃ x < n, h ∈ adj x} nb ed s' := by
  have hmem : ∀ x < n, x ∈ V(G) := fun x hx => by rwa [hV]
  have hlink : ∀ x < n, ∀ h ∈ adj x, G.IsLink (s.natArray "hedge" h) x (s.natArray "hto" h) :=
    fun x hx h hh => (hl.mem_iff x (hmem x hx) _ _).1 ⟨h, hh, rfl, rfl⟩
  have hsum : ∀ j ≤ n, ((List.range j).map fun x => (adj x).length).sum ≤ 2 * E(G).ncard :=
    fun j hj => hl.sum_length_le _ List.nodup_range fun x hx =>
      hmem x ((List.mem_range.1 hx).trans_le hj)
  apply Within.of_wp
  refine wp_forLt (fun j t k => ∃ nb ed, Grouping n own (s.natArray "hnext") (s.natArray "hhead")
    (s.natArray "hto") {h | ∃ x < j, h ∈ adj x} nb ed t ∧ (∀ y < n, t.natArray "seen" y ≤ j) ∧
    4 * (n - j) + 24 * E(G).ncard + 1 ≤
      k + 12 * ((List.range j).map fun x => (adj x).length).sum) (by simp) hn
    ⟨by omega, ?_⟩ ?_ ?_
  · refine ⟨fun _ => [], fun _ => [], ⟨rfl, rfl, rfl, ?_⟩, ?_, by simp⟩
    · have h0 : {h | ∃ x < 0, h ∈ adj x} = ∅ := by simp
      rw [h0]
      simpa [hz] using Groups.empty fun x hx => (hzero x hx).2
    · exact fun y hy => (hzero y hy).1.le
  · rintro j t k hj hjt hnt ⟨nb, ed, hg, hseen, hk⟩
    have hjV := hmem j hj
    have hsum₁ := hsum (j + 1) hj
    rw [List.range_succ, List.map_append, List.sum_append] at hsum₁
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hsum₁
    refine ⟨by omega, (groupNode_spec hg hjt hj (hl.chain j hjV) (hown j hjV)
      (fun h hh => ?_) ?_ hseen).wp (by omega) ?_⟩
    · simpa [hV] using (hlink j hj h hh).right_mem
    · rintro h ⟨x, hx, hh⟩ hhj
      rw [hown x (hmem x (hx.trans hj)) h hh] at hhj
      exact hx.ne hhj
    rintro t' k' ⟨nb', ed', hg', hseen'⟩ hf hk'
    refine ⟨(hf.nat "x" (by decide)).trans hjt, (hf.nat "n" (by decide)).trans hnt, by omega,
      nb', ed', ⟨hg'.1, hg'.2, hg'.3, ?_⟩, hseen', ?_⟩
    · have hS : {h | ∃ x < j + 1, h ∈ adj x} = {h | ∃ x < j, h ∈ adj x} ∪ {h | h ∈ adj j} := by
        ext h
        simp only [Set.mem_union, Set.mem_ofPred_eq, Nat.lt_succ_iff_lt_or_eq, or_and_right,
          exists_or, exists_eq_left]
      rw [hS]
      simpa using hg'.4
    · rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      omega
  · rintro t k - - ⟨nb, ed, hg, -, hk⟩
    have := hsum n le_rfl
    exact ⟨by omega, nb, ed, hg⟩

/-- `prepareClasses` makes, for each node `x` of the input, the list `nb x` of its neighbours and,
for each entry `i` of it, the list `ed i` of the edges between `x` and the neighbour `nto[i]`, in
time `O(|V| + |E|)`. -/
theorem prepareClasses_spec : ∃ C : ℕ, ∀ (s : Memory) (G : Graph ℕ ℕ), IsMultigraph G →
    s.HoldsGraph G → Within prepareClasses s (C * (V(G).ncard + E(G).ncard)) fun s' =>
      ∃ nb ed : ℕ → List ℕ, ∀ x ∈ V(G),
        Chain (s'.natArray "nnext") (s'.natArray "nhead" x) (nb x) ∧
          (∀ i ∈ nb x, Chain (s'.natArray "enext") (s'.natArray "ehead" i) (ed i)) ∧
            IsScanOrder G ∅ x ((nb x).map fun i =>
              (s'.natArray "nto" i, (ed i).map (s'.natArray "hedge"))) := by
  obtain ⟨C₁, h₁⟩ := loadGraph_spec
  obtain ⟨C₂, h₂⟩ := buildLists_spec
  refine ⟨C₁ + C₂ + 24, fun s G hG hs => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, s.nat "n" = n := ⟨_, rfl⟩
  have hV := hs.vertexSet_eq
  rw [hn] at hV
  have hcard : V(G).ncard = n := by
    rw [hV]
    exact (Set.ncard_eq_toFinset_card' _).trans (by simp)
  have hn₂ := hG.two_le_ncard
  have e₁ : (C₁ + C₂ + 24) * (V(G).ncard + E(G).ncard) = C₁ * (V(G).ncard + E(G).ncard) +
    C₂ * (V(G).ncard + E(G).ncard) + 24 * (V(G).ncard + E(G).ncard) := by ring
  apply Within.of_wp
  rw [prepareClasses, wp_seq, e₁]
  refine (h₁ s G hG hs).wp (by omega) ?_
  rintro s₁ k₁ hs₁ hf₁ hk₁
  rw [wp_seq]
  refine (h₂ s₁ G hG hs₁).wp (by omega) ?_
  rintro s₂ k₂ ⟨adj, hl₂⟩ hf₂ hk₂
  have hn₂' : s₂.nat "n" = n :=
    ((hf₂.nat _ (by decide)).trans (hf₁.nat _ (by decide))).trans hn
  rw [wp_seq]
  refine (Within.forLt (c := 2) (fun j t => ∀ i < j, t.natArray "seen" i = 0 ∧
    t.natArray "nhead" i = 0) (by simp) hn₂' (by simp) ?_).wp (by omega) ?_
  · rintro j t hj hjt hnt ht
    apply Within.of_wp
    simp only [wp_seq, wp_setNatArray]
    refine ⟨by omega, by omega, by simpa using hjt, by simpa using hnt, fun i hi => ?_⟩
    rcases (by omega : i < j ∨ i = j) with hi | rfl
    · simpa [hjt, hi.ne] using ht i hi
    · simp [hjt]
  rintro s₃ k₃ ⟨hzero, hn₃, -⟩ hf₃ hk₃
  have hl₃ : HasLists s₃ G adj := by
    refine ⟨?_, ?_, ?_, hl₂.sum_length_le⟩
    · rw [hf₃.natArray "hnext" (by decide), hf₃.natArray "hhead" (by decide)]
      exact hl₂.chain
    · rw [hf₃.natArray "hedge" (by decide)]
      exact hl₂.nodup
    · rw [hf₃.natArray "hedge" (by decide), hf₃.natArray "hto" (by decide)]
      exact hl₂.mem_iff
  obtain ⟨own, hown⟩ := hl₃.exists_source
  rw [wp_seq, wp_setNat]
  refine ⟨by omega, (groupNodes_spec (s := s₃.setNat "z" 0) ⟨hl₃.1, hl₃.2, hl₃.3, hl₃.4⟩ hV hown
    (by simpa using hn₃) (by simp) (by simpa using hzero)).wp (by omega) ?_⟩
  rintro s₄ k₄ ⟨nb, ed, hg⟩ hf₄ -
  refine ⟨nb, ed, fun x hx => ?_⟩
  have hxn : x < n := by simpa [hV] using hx
  have hedge : s₄.natArray "hedge" = s₃.natArray "hedge" := by
    simpa using hf₄.natArray "hedge" (by decide)
  refine ⟨hg.groups.neighbours x hxn, hg.groups.edges x hxn, ?_⟩
  rw [hedge]
  exact isScanOrder_of_groups hl₃ hV hown hg.groups hx

/-- **Section 3** (`sec3:prepare`). The "sets `E_uv` for all `u, v ∈ V` can be prepared in linear
time at the beginning of the algorithm", so that lines 6 and 7 of FOREST and of CAPFOREST can go
through the unscanned edges of a node `x` neighbour by neighbour.

The memory holds, for each node `x`, a list `nb x` with an entry `i` for each node `y` adjacent to
`x`, and for each such entry a list `ed i` with an entry `h` for each edge of `E_xy`. In a linked
list, the pointer `i + 1` leads to the entry `i`, and `0` is the end: the list `nb x` starts at
`nhead[x]` and goes on by `nnext`, and `nto[i]` is `y`; the list `ed i` starts at `ehead[i]` and
goes on by `enext`, and `hedge[h]` is the edge. `IsScanOrder G ∅ x` says that these are the nodes
adjacent to `x`, each once, each with the edges of `E_xy`, each once. -/
theorem prepare_time : ∃ (P : Program) (C : ℕ), ∀ G : Graph ℕ ℕ, IsMultigraph G →
    ∀ s : Memory, s.HoldsGraph G → ∃ t s', Runs P s t s' ∧ t ≤ C * (V(G).ncard + E(G).ncard) ∧
      ∃ nb ed : ℕ → List ℕ, ∀ x ∈ V(G),
        Chain (s'.natArray "nnext") (s'.natArray "nhead" x) (nb x) ∧
          (∀ i ∈ nb x, Chain (s'.natArray "enext") (s'.natArray "ehead" i) (ed i)) ∧
            IsScanOrder G ∅ x ((nb x).map fun i =>
              (s'.natArray "nto" i, (ed i).map (s'.natArray "hedge"))) := by
  obtain ⟨C, h⟩ := prepareClasses_spec
  exact ⟨prepareClasses, C, fun G hG s hs => h s G hG hs⟩

end Nagamochi1992.Programs
