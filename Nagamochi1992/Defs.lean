module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.Graph.Connected.EdgeCut
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Logic.Relation
public import Mathlib.Order.Lattice.Nat

/-! # The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/Nagamochi1992/Challenge.lean`.

This module imports exactly what the Challenge imports: Lean, Mathlib, and nothing from this
project, from `NetworkScience` or from any other repository of the collection. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS

namespace Nagamochi1992

open Graph

/-! ### Multigraphs, cuts and edge-connectivity -/

section Graphs

variable {α β : Type*}

/-- The graphs of the paper: finite undirected multigraphs with no self-loop and `|V| ≥ 2`.
`α` is the type of the nodes and `β` that of the edges, so that parallel edges are distinct. -/
structure IsMultigraph (G : Graph α β) : Prop where
  finite_vertexSet : V(G).Finite
  finite_edgeSet : E(G).Finite
  not_isLink_self : ∀ e x, ¬ G.IsLink e x x
  two_le_ncard : 2 ≤ V(G).ncard

/-- `x` and `y` are connected in `G`: a sequence of edges leads from `x` to `y`. -/
def Joined (G : Graph α β) (x y : α) : Prop := Relation.ReflTransGen G.Adj x y

/-- `G` is connected. -/
def Connected (G : Graph α β) : Prop := ∀ x ∈ V(G), ∀ y ∈ V(G), Joined G x y

/-- `F` is a cut of `G`: a set of edges whose removal leaves a disconnected graph. -/
def IsCut (G : Graph α β) (F : Set β) : Prop := F ⊆ E(G) ∧ ¬ Connected (G.deleteEdges F)

/-- `F` is a minimum cut of `G`: `|F|` is minimum among all the cuts of `G`. -/
def IsMinimumCut (G : Graph α β) (F : Set β) : Prop :=
  IsCut G F ∧ ∀ F', IsCut G F' → F.ncard ≤ F'.ncard

/-- `δ(G)`, the minimum degree of `G`: the minimum of `|E(x)|` over the nodes `x`. The set `E(X)`
of the edges with one end in `X` and the other outside is Mathlib's `G.edgeCut X`. -/
noncomputable def minDegree (G : Graph α β) : ℕ :=
  sInf ((fun x => (G.edgeCut {x}).ncard) '' V(G))

/-- `G` is `k`-edge-connected: it stays connected when fewer than `k` edges are removed. -/
def IsEdgeConnected (G : Graph α β) (k : ℕ) : Prop :=
  ∀ F ⊆ E(G), F.ncard < k → Connected (G.deleteEdges F)

/-- `λ(G)`, the edge-connectivity of `G`: the `k` such that `G` is `k`-edge-connected but not
`(k + 1)`-edge-connected. -/
noncomputable def edgeConnectivity (G : Graph α β) : ℕ := sSup {k | IsEdgeConnected G k}

/-- `λ(x, y; G)`, the local edge-connectivity: the least number of edges whose removal
disconnects `x` and `y`. -/
noncomputable def localConnectivity (G : Graph α β) (x y : α) : ℕ :=
  sInf {n | ∃ F ⊆ E(G), ¬ Joined (G.deleteEdges F) x y ∧ F.ncard = n}

open scoped Classical in
/-- `G / {x, y}`: the nodes `x` and `y` are contracted into one, and the self-loops that this
creates, the edges between `x` and `y`, are deleted. The new node keeps the name `x`. -/
noncomputable def contract (G : Graph α β) (x y : α) : Graph α β :=
  (G.map fun z => if z = y then x else z).deleteEdges {e | G.IsLink e x y}

/-- `p`, the number of pairs of nodes between which `G` has an edge. -/
noncomputable def adjacentPairs (G : Graph α β) : ℕ :=
  {z : Sym2 α | ∃ x y, G.Adj x y ∧ z = s(x, y)}.ncard

end Graphs

/-! ### Networks: cut capacities and flows -/

section Networks

variable {α β : Type*}

/-- The network `N = (G, c)`: a multigraph with a positive real capacity on each edge. -/
structure IsNetwork (G : Graph α β) (c : β → ℝ) : Prop extends IsMultigraph G where
  capacity_pos : ∀ e ∈ E(G), 0 < c e

/-- `∑_{e ∈ F} c(e)`. -/
noncomputable def capacity (c : β → ℝ) (F : Set β) : ℝ := ∑ᶠ e ∈ F, c e

/-- `c(N)`, the value of a minimum capacity cut of the network. -/
noncomputable def minCut (G : Graph α β) (c : β → ℝ) : ℝ := sInf (capacity c '' {F | IsCut G F})

/-- `F` is a minimum capacity cut of the network. -/
def IsMinimumCapacityCut (G : Graph α β) (c : β → ℝ) (F : Set β) : Prop :=
  IsCut G F ∧ ∀ F', IsCut G F' → capacity c F ≤ capacity c F'

/-- `δ(N)`, the minimum over the nodes `v` of the capacity of `E(v)`. -/
noncomputable def minCapacityDegree (G : Graph α β) (c : β → ℝ) : ℝ :=
  sInf ((fun v => capacity c (G.edgeCut {v})) '' V(G))

/-- What leaves the node `w` in a flow `f`, where `f e u v` is the amount that goes through the
edge `e` from its end `u` to its end `v`. -/
noncomputable def outflow (G : Graph α β) (f : β → α → α → ℝ) (w : α) : ℝ :=
  ∑ᶠ (p : β × α) (_ : G.IsLink p.1 w p.2), f p.1 w p.2

/-- `f` is a flow from `x` to `y` in the undirected network: through each edge goes at most its
capacity, in one direction or the other (counted negatively in the opposite direction), and what
enters a node other than `x` and `y` leaves it. -/
structure IsFlow (G : Graph α β) (c : β → ℝ) (x y : α) (f : β → α → α → ℝ) : Prop where
  antisymm : ∀ e u v, G.IsLink e u v → f e v u = -f e u v
  le_capacity : ∀ e u v, G.IsLink e u v → f e u v ≤ c e
  conservation : ∀ w ∈ V(G), w ≠ x → w ≠ y → outflow G f w = 0

/-- `f(x, y; N)`, the maximum flow value between `x` and `y`. -/
noncomputable def maxFlow (G : Graph α β) (c : β → ℝ) (x y : α) : ℝ :=
  sSup ((fun f => outflow G f x) '' {f | IsFlow G c x y f})

end Networks

/-! ### The procedures FOREST and CAPFOREST -/

section Scan

variable {α β : Type*}

/-- The order in which lines 6 and 7 go through the unscanned edges of the node `x`, the edges of
`S` being scanned: `l` lists, each once, the nodes `y` adjacent to `x` by an unscanned edge, each
with the list, each once, of the unscanned edges between `x` and `y`. -/
structure IsScanOrder (G : Graph α β) (S : Set β) (x : α) (l : List (α × List β)) : Prop where
  nodup_nodes : (l.map Prod.fst).Nodup
  mem_nodes : ∀ y, y ∈ l.map Prod.fst ↔ ∃ e, e ∉ S ∧ G.IsLink e x y
  nodup_edges : ∀ p ∈ l, p.2.Nodup
  mem_edges : ∀ p ∈ l, ∀ e, e ∈ p.2 ↔ e ∉ S ∧ G.IsLink e x p.1

/-- The variables of FOREST: the scanned nodes and edges, the labels `r`, and the sets `E_i`. -/
structure ForestState (α β : Type*) where
  nodes : Set α
  edges : Set β
  r : α → ℕ
  E : ℕ → Set β

open scoped Classical in
/-- Lines 8 to 10 of FOREST: `e` enters `E_{r(y) + 1}`, `r(y)` grows by one, `e` is scanned. -/
noncomputable def ForestState.scan (s : ForestState α β) (y : α) (e : β) : ForestState α β where
  nodes := s.nodes
  edges := insert e s.edges
  r := Function.update s.r y (s.r y + 1)
  E := Function.update s.E (s.r y + 1) (insert e (s.E (s.r y + 1)))

/-- The runs of FOREST: `ForestRun G l s` when the iterations of its loop can scan the nodes of `l`,
in this order, and leave the variables in the state `s`. The procedure leaves open which node of
largest label it chooses (line 5), and the order of the edges (lines 6 and 7). -/
inductive ForestRun (G : Graph α β) : List α → ForestState α β → Prop
  | start : ForestRun G [] ⟨∅, ∅, fun _ => 0, fun _ => ∅⟩
  | iteration {l : List α} {s : ForestState α β} {x : α} {o : List (α × List β)}
      (before : ForestRun G l s) (mem : x ∈ V(G)) (unscanned : x ∉ s.nodes)
      (largest : ∀ y ∈ V(G), y ∉ s.nodes → s.r y ≤ s.r x) (order : IsScanOrder G s.edges x o) :
      ForestRun G (l ++ [x])
        { o.foldl (fun s p => p.2.foldl (fun s e => s.scan p.1 e) s) s with
          nodes := insert x s.nodes }

/-- FOREST, applied to `G`, can scan the nodes in the order `l` and return the sets `E_i`. -/
def Forest (G : Graph α β) (l : List α) (E : ℕ → Set β) : Prop :=
  ∃ s, ForestRun G l s ∧ V(G) ⊆ s.nodes ∧ s.E = E

/-- The variables of CAPFOREST: the scanned nodes and edges, and the labels `r` and `q`. -/
structure CapforestState (α β : Type*) where
  nodes : Set α
  edges : Set β
  r : α → ℝ
  q : β → ℝ

open scoped Classical in
/-- Lines 8 to 10 of CAPFOREST: `q(e) := r(y) + c(e)`, `r(y) := r(y) + c(e)`, `e` is scanned. -/
noncomputable def CapforestState.scan (c : β → ℝ) (s : CapforestState α β) (y : α) (e : β) :
    CapforestState α β where
  nodes := s.nodes
  edges := insert e s.edges
  r := Function.update s.r y (s.r y + c e)
  q := Function.update s.q e (s.r y + c e)

/-- The runs of CAPFOREST, as those of FOREST. -/
inductive CapforestRun (G : Graph α β) (c : β → ℝ) : List α → CapforestState α β → Prop
  | start : CapforestRun G c [] ⟨∅, ∅, fun _ => 0, fun _ => 0⟩
  | iteration {l : List α} {s : CapforestState α β} {x : α} {o : List (α × List β)}
      (before : CapforestRun G c l s) (mem : x ∈ V(G)) (unscanned : x ∉ s.nodes)
      (largest : ∀ y ∈ V(G), y ∉ s.nodes → s.r y ≤ s.r x) (order : IsScanOrder G s.edges x o) :
      CapforestRun G c (l ++ [x])
        { o.foldl (fun s p => p.2.foldl (fun s e => s.scan c p.1 e) s) s with
          nodes := insert x s.nodes }

/-- CAPFOREST, applied to `(G, c)`, can scan the nodes in the order `l` and return the numbers
`q(e)`. -/
def Capforest (G : Graph α β) (c : β → ℝ) (l : List α) (q : β → ℝ) : Prop :=
  ∃ s, CapforestRun G c l s ∧ V(G) ⊆ s.nodes ∧ s.q = q

end Scan

/-! ### The sequences of contractions -/

section Sequences

variable {α β : Type*}

/-- The sequence `G^1, G^2, …, G^{|V|-1}` of Section 4: `G^1 = G`, and `G^{j+1} = G^j/{u^j, v^j}`,
where `(u^j, v^j)` is an edge of the set `E^j_{δ(G^j)}` of a partition obtained by applying FOREST
to `G^j`. The values of the sequence outside `1, …, |V| - 1` are irrelevant. -/
structure IsContractionSequence (G : Graph α β) (H : ℕ → Graph α β) : Prop where
  start : H 1 = G
  contract : ∀ j, 1 ≤ j → j + 1 ≤ V(G).ncard - 1 → ∃ l E e u v, Forest (H j) l E ∧
    (H j).IsLink e u v ∧ e ∈ E (minDegree (H j)) ∧ H (j + 1) = contract (H j) u v

/-- The sequence `N^1, …, N^{|V|-1}` of Lemma 5.3, `N^j = (G^j, c)`: `N^1 = N`, and `N^{j+1}` is
obtained by contracting an edge `(u^j, v^j)` that satisfies `f(u^j, v^j; N^j) ≥ δ(N^j)`. -/
structure IsNetworkContractionSequence (G : Graph α β) (c : β → ℝ) (H : ℕ → Graph α β) :
    Prop where
  start : H 1 = G
  contract : ∀ j, 1 ≤ j → j + 1 ≤ V(G).ncard - 1 → ∃ e u v, (H j).IsLink e u v ∧
    minCapacityDegree (H j) c ≤ maxFlow (H j) c u v ∧ H (j + 1) = contract (H j) u v

end Sequences

/-! ### The procedures TESTEC and MINCUT -/

section Procedures

variable {α β : Type*}

open scoped Classical in
/-- The loop of TESTEC and what follows it, started with the variables `G'`, `k` and `F`:
`TestecLoop i G' k F k₁ F₁` when it can iterate `i` times and conclude with the values `k₁` and `F₁`
of `k` and `F`. -/
inductive TestecLoop : ℕ → Graph α β → ℕ∞ → Set β → ℕ∞ → Set β → Prop
  | iteration {i : ℕ} {G' : Graph α β} {k k₁ : ℕ∞} {F F₁ : Set β} {l : List α} {E : ℕ → Set β}
      {w u v : α} {e : β} (three_le : 3 ≤ V(G').ncard) (forest : Forest G' l E) (mem : w ∈ V(G'))
      (degree_eq : (G'.edgeCut {w}).ncard = minDegree G') (isLink : G'.IsLink e u v)
      (mem_forest : e ∈ E (minDegree G'))
      (rest : TestecLoop i (contract G' u v) (min k (minDegree G'))
        (if (minDegree G' : ℕ∞) < k then G'.edgeCut {w} else F) k₁ F₁) :
      TestecLoop (i + 1) G' k F k₁ F₁
  | conclusion {G' : Graph α β} {k : ℕ∞} {F : Set β} (two : V(G').ncard = 2) :
      TestecLoop 0 G' k F (min k (minDegree G')) (if (minDegree G' : ℕ∞) < k then E(G') else F)

/-- TESTEC, applied to `G`, can iterate its loop `i` times and conclude that `λ(G) = k` and that `F`
is a minimum cut. Before the loop, `k = +∞`, and `F`, which has no value yet, is given as empty. -/
def Testec (G : Graph α β) (i : ℕ) (k : ℕ∞) (F : Set β) : Prop := TestecLoop i G ⊤ ∅ k F

open scoped Classical in
/-- The loop of MINCUT and what follows it, started with the variables `N' = (G', c)`, `k` and `F`,
as in `TestecLoop`. -/
inductive MincutLoop (c : β → ℝ) :
    ℕ → Graph α β → EReal → Set β → EReal → Set β → Prop
  | iteration {i : ℕ} {G' : Graph α β} {k k₁ : EReal} {F F₁ : Set β} {l : List α} {q : β → ℝ}
      {w u v : α} {e : β} (three_le : 3 ≤ V(G').ncard) (capforest : Capforest G' c l q)
      (mem : w ∈ V(G')) (degree_eq : capacity c (G'.edgeCut {w}) = minCapacityDegree G' c)
      (isLink : G'.IsLink e u v) (le : minCapacityDegree G' c ≤ q e)
      (rest : MincutLoop c i (contract G' u v) (min k (minCapacityDegree G' c))
        (if (minCapacityDegree G' c : EReal) < k then G'.edgeCut {w} else F) k₁ F₁) :
      MincutLoop c (i + 1) G' k F k₁ F₁
  | conclusion {G' : Graph α β} {k : EReal} {F : Set β} (two : V(G').ncard = 2) :
      MincutLoop c 0 G' k F (min k (minCapacityDegree G' c))
        (if (minCapacityDegree G' c : EReal) < k then E(G') else F)

/-- MINCUT, applied to `(G, c)`, can iterate its loop `i` times and conclude that `c(N) = k` and
that `F` is a minimum cut of `N`. -/
def Mincut (G : Graph α β) (c : β → ℝ) (i : ℕ) (k : EReal) (F : Set β) : Prop :=
  MincutLoop c i G ⊤ ∅ k F

/-- The simple graph `G' = (V, E')` that replaces each nonempty set `E_uv` of parallel edges by one
edge `e'` with the capacity `c(e') = ∑_{e ∈ E_uv} c(e)`: `e'` is named after one of the edges
of `E_uv`, so that `E'` is a subset `R` of `E`. -/
structure IsMerging (G : Graph α β) (c : β → ℝ) (R : Set β) (c' : β → ℝ) : Prop where
  subset : R ⊆ E(G)
  exists_mem : ∀ e x y, G.IsLink e x y → ∃ e' ∈ R, G.IsLink e' x y
  unique : ∀ e ∈ R, ∀ e' ∈ R, ∀ x y, G.IsLink e x y → G.IsLink e' x y → e = e'
  capacity_eq : ∀ e ∈ R, ∀ x y, G.IsLink e x y → c' e = capacity c {e | G.IsLink e x y}

end Procedures

/-! ### The machine

The running times are those of programs on a random-access machine with unit costs. Its memory has
registers and arrays of natural numbers, which can be addresses, and registers and arrays of real
numbers. A program can copy, compare, and address indirectly. On natural numbers it can only add
or subtract one, so that the numbers it computes exceed those of the input by at most a constant
times the number of steps. On real numbers it can only add, at unit cost whatever their size, as the
paper supposes for the capacities. -/

/-- The memory of the machine. Registers and arrays have names. -/
@[ext]
structure Memory where
  nat : String → ℕ
  natArray : String → ℕ → ℕ
  real : String → ℝ
  realArray : String → ℕ → ℝ

/-- The expressions whose values are natural numbers. -/
inductive NatExpr
  | zero
  | reg (x : String)
  | get (a : String) (i : NatExpr)
  | succ (e : NatExpr)
  | pred (e : NatExpr)

/-- The value of an expression. -/
def NatExpr.eval (s : Memory) : NatExpr → ℕ
  | zero => 0
  | reg x => s.nat x
  | get a i => s.natArray a (i.eval s)
  | succ e => e.eval s + 1
  | pred e => e.eval s - 1

/-- The expressions whose values are real numbers. -/
inductive RealExpr
  | zero
  | one
  | reg (x : String)
  | get (a : String) (i : NatExpr)
  | add (e e' : RealExpr)

/-- The value of an expression. -/
noncomputable def RealExpr.eval (s : Memory) : RealExpr → ℝ
  | zero => 0
  | one => 1
  | reg x => s.real x
  | get a i => s.realArray a (i.eval s)
  | add e e' => e.eval s + e'.eval s

/-- The tests: comparisons of two numbers. -/
inductive Test
  | natLt (e e' : NatExpr)
  | natEq (e e' : NatExpr)
  | realLt (e e' : RealExpr)

/-- The test succeeds. -/
def Test.Holds (s : Memory) : Test → Prop
  | natLt e e' => e.eval s < e'.eval s
  | natEq e e' => e.eval s = e'.eval s
  | realLt e e' => e.eval s < e'.eval s

/-- The programs. -/
inductive Program
  | skip
  | setNat (x : String) (e : NatExpr)
  | setNatArray (a : String) (i e : NatExpr)
  | setReal (x : String) (e : RealExpr)
  | setRealArray (a : String) (i : NatExpr) (e : RealExpr)
  | seq (P Q : Program)
  | cond (b : Test) (P Q : Program)
  | loop (b : Test) (P : Program)

/-- `Runs P s t s'`: started on the memory `s`, the program `P` halts after `t` steps with the
memory `s'`. Each assignment and each test takes one step. (A program is a fixed finite text, so
that counting the operations inside its expressions would change `t` by a constant factor only.) -/
inductive Runs : Program → Memory → ℕ → Memory → Prop
  | skip (s) : Runs .skip s 1 s
  | setNat (s x e) : Runs (.setNat x e) s 1 { s with nat := Function.update s.nat x (e.eval s) }
  | setNatArray (s a i e) : Runs (.setNatArray a i e) s 1
      { s with
        natArray := Function.update s.natArray a
          (Function.update (s.natArray a) (i.eval s) (e.eval s)) }
  | setReal (s x e) : Runs (.setReal x e) s 1
      { s with real := Function.update s.real x (e.eval s) }
  | setRealArray (s a i e) : Runs (.setRealArray a i e) s 1
      { s with
        realArray := Function.update s.realArray a
          (Function.update (s.realArray a) (i.eval s) (e.eval s)) }
  | seq {P Q s s' s'' t t'} (first : Runs P s t s') (second : Runs Q s' t' s'') :
      Runs (.seq P Q) s (t + t') s''
  | condTrue {b P Q s s' t} (test : b.Holds s) (branch : Runs P s t s') :
      Runs (.cond b P Q) s (t + 1) s'
  | condFalse {b P Q s s' t} (test : ¬ b.Holds s) (branch : Runs Q s t s') :
      Runs (.cond b P Q) s (t + 1) s'
  | loopTrue {b P s s' s'' t t'} (test : b.Holds s) (body : Runs P s t s')
      (rest : Runs (.loop b P) s' t' s'') : Runs (.loop b P) s (t + t' + 1) s''
  | loopFalse {b P s} (test : ¬ b.Holds s) : Runs (.loop b P) s 1 s

/-- The memory holds the multigraph `G`: its nodes are the numbers below the register `n`, its edges
the numbers below the register `m`, and the arrays `u` and `v` give the two ends of each edge. -/
structure Memory.HoldsGraph (s : Memory) (G : Graph ℕ ℕ) : Prop where
  vertexSet_eq : V(G) = {x | x < s.nat "n"}
  edgeSet_eq : E(G) = {e | e < s.nat "m"}
  isLink : ∀ e ∈ E(G), G.IsLink e (s.natArray "u" e) (s.natArray "v" e)

/-- The memory holds the network `(G, c)`: the array `c` gives the capacities. -/
structure Memory.HoldsNetwork (s : Memory) (G : Graph ℕ ℕ) (c : ℕ → ℝ) : Prop
    extends s.HoldsGraph G where
  capacity_eq : ∀ e ∈ E(G), s.realArray "c" e = c e

/-- The set of edges that a program returns, marked by ones in the array `F`. -/
def Memory.markedEdges (s : Memory) (G : Graph ℕ ℕ) : Set ℕ :=
  {e | e ∈ E(G) ∧ s.natArray "F" e = 1}

end Nagamochi1992

-- END SHARED DEFINITIONS
