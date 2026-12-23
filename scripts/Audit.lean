module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `Nagamochi1992/`
-- (`External/` and the paper's library), the paper's Solution in `palomar/`, and the modules of the
-- libraries this repository requires (of CSLib Frontier, those that the max-flow min-cut theorem
-- needs), but no Challenge, which holds a copy of the paper's definitions under the library's
-- names. Generate the lines of this repository with
--   { find Nagamochi1992 -name '*.lean'; cd palomar && find . -name Solution.lean; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort
import all NetworkScience
import all NetworkScience.ForMathlib.Algebra.BigOperators.FinPairs
import all NetworkScience.ForMathlib.Algebra.BigOperators.Sym2
import all NetworkScience.ForMathlib.Combinatorics.ClassCount
import all NetworkScience.ForMathlib.Combinatorics.Pairing
import all NetworkScience.ForMathlib.MeasureTheory.Integral.Dirichlet
import all NetworkScience.ForMathlib.Probability.Poisson
import all NetworkScience.ForMathlib.Probability.PoissonSplitting
import all NetworkScience.Multigraph.Basic
import all NetworkScience.Multigraph.Blocks
import all NetworkScience.Multigraph.Configuration
import all NetworkScience.Multigraph.Directed
import all NetworkScience.Partition.Basic
import all NetSciGraphTheory
import all CslibFrontier.Algorithms.Lean.MaxFlow.RealFlow
import all CslibFrontier.Foundations.Combinatorics.WeightedCut
import all CslibFrontier.Foundations.Combinatorics.WeightedCut.MinCutBetween
import all CslibFrontier.Foundations.Combinatorics.WeightedCut.RealCut
import all CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import all CslibFrontier.Foundations.LinearAlgebra.Matrix.FourierMotzkin
import all CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import all CslibFrontier.Init
import all Nagamochi1992.Appendix
import all Nagamochi1992.Basic.Combinatorics.Graph.EdgeCut
import all Nagamochi1992.Basic.Data.List.Basic
import all Nagamochi1992.Basic.Data.Set.Card
import all Nagamochi1992.Cuts
import all Nagamochi1992.Defs
import all Nagamochi1992.External.FredmanTarjan1984.HollowHeap.DeleteMax
import all Nagamochi1992.External.FredmanTarjan1984.HollowHeap.Heap
import all Nagamochi1992.External.FredmanTarjan1984.HollowHeap.Rank
import all Nagamochi1992.External.FredmanTarjan1984.HollowHeap.Slots
import all Nagamochi1992.External.FredmanTarjan1984.HollowHeap.Trees
import all Nagamochi1992.External.FredmanTarjan1984.PriorityQueue
import all Nagamochi1992.External.MaxFlowMinCut.Undirected
import all Nagamochi1992.External.NagamochiIbaraki1992Sparse.Forests
import all Nagamochi1992.External.NagamochiIbaraki1992Sparse.Labels
import all Nagamochi1992.Figures
import all Nagamochi1992.Machine.Basic
import all Nagamochi1992.Machine.Compose
import all Nagamochi1992.Machine.Loops
import all Nagamochi1992.Machine.Notation
import all Nagamochi1992.Programs.Buckets
import all Nagamochi1992.Programs.Capforest
import all Nagamochi1992.Programs.Chain
import all Nagamochi1992.Programs.Code
import all Nagamochi1992.Programs.ContractNodes
import all Nagamochi1992.Programs.ContractionLoop
import all Nagamochi1992.Programs.Contractions
import all Nagamochi1992.Programs.Doubling
import all Nagamochi1992.Programs.Fast
import all Nagamochi1992.Programs.Forest
import all Nagamochi1992.Programs.Lists
import all Nagamochi1992.Programs.Loading
import all Nagamochi1992.Programs.Measure
import all Nagamochi1992.Programs.Merge
import all Nagamochi1992.Programs.ParallelClasses
import all Nagamochi1992.Programs.PartialScan
import all Nagamochi1992.Programs.Phases
import all Nagamochi1992.Programs.Preparations
import all Nagamochi1992.Programs.Representation
import all Nagamochi1992.Programs.Results
import all Nagamochi1992.Programs.Threshold
import all Nagamochi1992.RunningTimes
import all Nagamochi1992.Section2
import all Nagamochi1992.Section3.Forest
import all Nagamochi1992.Section3.Partition
import all Nagamochi1992.Section3.Scan
import all Nagamochi1992.Section3.ScanLemmas
import all Nagamochi1992.Section4.Contract
import all Nagamochi1992.Section4.Contraction
import all Nagamochi1992.Section4.Testec
import all Nagamochi1992.Section5.Capforest
import all Nagamochi1992.Section5.Component
import all Nagamochi1992.Section5.Expand
import all Nagamochi1992.Section5.Labels
import all Nagamochi1992.Section5.Mincut
import all Nagamochi1992.Section5.Network
import all Nagamochi1992.Solution

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every numbered result of the paper, this prints the axioms it depends on and the results from
prior work (`External/`) that it uses. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every numbered result to `.lake/route_deps.tsv`: the other
numbered results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at numbered results, together with the TeX label that the result's docstring
names in backticks. `route_check.py` compares these routes with the results that
the paper's proofs cite.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

Keep one `import all` line per module of the libraries, each on its own line: a module that is
missing is still imported through the others, but without its proofs, and the audit then misses the
axioms and the routes inside them. The CI template checks the list.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/`.
The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  [("[8, Lemma 2.1]", ``Nagamochi1992.External.NagamochiIbaraki1992Sparse.lemma2_1),
   ("[8, Lemma 2.4 (a)]",
     ``Nagamochi1992.External.NagamochiIbaraki1992Sparse.le_localConnectivity_label),
   ("[8, Lemma 2.5]", ``Nagamochi1992.External.NagamochiIbaraki1992Sparse.lemma2_5),
   ("[8, Lemma 2.6]", ``Nagamochi1992.External.NagamochiIbaraki1992Sparse.lemma2_6),
   ("[8, Theorem 2.1], partition",
     ``Nagamochi1992.External.NagamochiIbaraki1992Sparse.isForestPartition_labelSet),
   ("[8, Theorem 2.1], sizes",
     ``Nagamochi1992.External.NagamochiIbaraki1992Sparse.ncard_labelSet_le),
   ("max-flow min-cut, bound", ``Nagamochi1992.External.MaxFlowMinCut.outflow_le_capacity),
   ("max-flow min-cut", ``Nagamochi1992.External.MaxFlowMinCut.exists_isFlow_outflow_eq_capacity),
   ("[3, Theorem 1], insert", ``Nagamochi1992.External.FredmanTarjan1984.heapInsert_spec),
   ("[3, Theorem 1], increase", ``Nagamochi1992.External.FredmanTarjan1984.heapIncrease_spec),
   ("[3, Theorem 1], delete max", ``Nagamochi1992.External.FredmanTarjan1984.heapDeleteMax_spec)]

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("sec1:sparse", ``Nagamochi1992.isEdgeConnected_prefixGraph),
   ("sec1:sparse.time", ``Nagamochi1992.sparse_time),
   ("sec1:few-edges", ``Nagamochi1992.not_isEdgeConnected_of_card_lt),
   ("sec1:pairs", ``Nagamochi1992.adjacentPairs_le),
   ("sec1:test", ``Nagamochi1992.test_time),
   ("sec2:cut", ``Nagamochi1992.isCut_edgeCut),
   ("eq:2.1", ``Nagamochi1992.equation2_1),
   ("sec2:lambda", ``Nagamochi1992.edgeConnectivity_eq_iff),
   ("sec2:minimum-cut", ``Nagamochi1992.isMinimumCut_iff),
   ("eq:2.2", ``Nagamochi1992.equation2_2),
   ("eq:2.3", ``Nagamochi1992.equation2_3),
   ("fig:1", ``Nagamochi1992.figure1),
   ("lem:3.1", ``Nagamochi1992.lemma3_1),
   ("sec3:line-6", ``Nagamochi1992.forest_line6),
   ("sec3:selection", ``Nagamochi1992.forest_iff_ungrouped),
   ("sec3:prepare", ``Nagamochi1992.Programs.prepare_time),
   ("lem:3.2", ``Nagamochi1992.lemma3_2_partition),
   ("lem:3.2.time", ``Nagamochi1992.lemma3_2_time),
   ("lem:3.2.time, other form", ``Nagamochi1992.Programs.forest_spec),
   ("fig:2", ``Nagamochi1992.figure2),
   ("lem:3.3.1", ``Nagamochi1992.lemma3_3_1),
   ("lem:3.3.last", ``Nagamochi1992.ncard_inter_edgeCut_last),
   ("lem:3.3.2", ``Nagamochi1992.lemma3_3_2),
   ("lem:3.3.3", ``Nagamochi1992.lemma3_3_3),
   ("sec4:two-nodes", ``Nagamochi1992.edgeConnectivity_of_two_nodes),
   ("lem:4.1.1", ``Nagamochi1992.lemma4_1_1),
   ("lem:4.1.2", ``Nagamochi1992.lemma4_1_2),
   ("lem:4.1.3", ``Nagamochi1992.lemma4_1_3),
   ("eq:4.2", ``Nagamochi1992.IsContractionSequence.equation4_2),
   ("eq:4.3", ``Nagamochi1992.IsContractionSequence.equation4_3),
   ("eq:4.4", ``Nagamochi1992.IsContractionSequence.equation4_4),
   ("eq:4.5", ``Nagamochi1992.IsContractionSequence.equation4_5),
   ("eq:4.6", ``Nagamochi1992.IsContractionSequence.equation4_6),
   ("eq:4.7", ``Nagamochi1992.IsContractionSequence.equation4_7),
   ("lem:4.2", ``Nagamochi1992.lemma4_2),
   ("sec4:minimum-cut", ``Nagamochi1992.isMinimumCut_edgeCut),
   ("sec4:testec", ``Nagamochi1992.Testec.correct),
   ("sec4:last-node", ``Nagamochi1992.inter_edgeCut_last_nonempty),
   ("sec4:example", ``Nagamochi1992.testec_figureGraph),
   ("sec4:example.result", ``Nagamochi1992.isMinimumCut_figureCut),
   ("fig:3", ``Nagamochi1992.figure3),
   ("fig:3.forest", ``Nagamochi1992.figure3_forest),
   ("fig:3.degree", ``Nagamochi1992.figure3_degree),
   ("fig:3.cut", ``Nagamochi1992.figure3_cut),
   ("thm:4.1.iterations", ``Nagamochi1992.Testec.iterations),
   ("thm:4.1", ``Nagamochi1992.theorem4_1),
   ("thm:4.1, other form", ``Nagamochi1992.Programs.testec_spec),
   ("cor:4.1.1.reduction", ``Nagamochi1992.le_edgeConnectivity_iff_prefixGraph),
   ("cor:4.1.1.reduction, other form", ``Nagamochi1992.edgeConnectivity_prefixGraph_le),
   ("eq:4.8", ``Nagamochi1992.equation4_8),
   ("eq:4.8, other form", ``Nagamochi1992.IsMinimumCut.exists_eq_edgeCut),
   ("cor:4.1.1.cut", ``Nagamochi1992.isMinimumCut_of_prefixGraph),
   ("cor:4.1.1", ``Nagamochi1992.corollary4_1_1),
   ("cor:4.1.1, other form", ``Nagamochi1992.Programs.loadPrefix_testec_spec),
   ("cor:4.1.2", ``Nagamochi1992.corollary4_1_2),
   ("sec5:max-flow-min-cut", ``Nagamochi1992.maxFlow_eq_localMinCut),
   ("sec5:minimum-cut", ``Nagamochi1992.minCut_eq_min_localMinCut),
   ("sec5:minimum-flow", ``Nagamochi1992.minCut_eq_min_maxFlow),
   ("sec5:integer", ``Nagamochi1992.minCut_eq_edgeConnectivity_expand),
   ("sec5:integer.time", ``Nagamochi1992.integer_time),
   ("sec5:not-polynomial", ``Nagamochi1992.not_polynomial_in_log_capacity),
   ("sec5:line-6", ``Nagamochi1992.capforest_line6),
   ("heap:insert", ``Nagamochi1992.External.FredmanTarjan1984.heapInsert_spec),
   ("heap:increase", ``Nagamochi1992.External.FredmanTarjan1984.heapIncrease_spec),
   ("heap:delete-max", ``Nagamochi1992.External.FredmanTarjan1984.heapDeleteMax_spec),
   ("sec5:capforest.time", ``Nagamochi1992.capforest_time),
   ("sec5:capforest.time, other form", ``Nagamochi1992.Programs.capforest_spec),
   ("sec5:partition", ``Nagamochi1992.forest_expand),
   ("lem:5.1.last", ``Nagamochi1992.isGreatest_last),
   ("lem:5.1.1", ``Nagamochi1992.lemma5_1_1),
   ("lem:5.1.2.scaling", ``Nagamochi1992.capforest_mul),
   ("lem:5.1.2.flow", ``Nagamochi1992.maxFlow_mul),
   ("eq:5.6", ``Nagamochi1992.equation5_6),
   ("lem:5.1.2.connected", ``Nagamochi1992.capforest_component),
   ("lem:5.1.2", ``Nagamochi1992.lemma5_1_2),
   ("lem:5.2.1", ``Nagamochi1992.lemma5_2_1),
   ("lem:5.2.2", ``Nagamochi1992.lemma5_2_2),
   ("lem:5.3", ``Nagamochi1992.lemma5_3),
   ("sec5:mincut", ``Nagamochi1992.Mincut.correct),
   ("sec5:merge", ``Nagamochi1992.IsMerging.spec),
   ("sec5:merge.time", ``Nagamochi1992.merge_time),
   ("sec5:merge.time, other form", ``Nagamochi1992.Programs.mergeParallel_spec),
   ("thm:5.1", ``Nagamochi1992.theorem5_1),
   ("thm:5.1, other form", ``Nagamochi1992.Programs.mincut_spec),
   ("cor:5.1", ``Nagamochi1992.corollary5_1),
   ("app:union", ``Nagamochi1992.iUnion_backEdges),
   ("app:nonempty", ``Nagamochi1992.one_le_ncard_backEdges),
   ("eq:A.4", ``Nagamochi1992.equationA_4),
   ("eq:A.5", ``Nagamochi1992.equationA_5),
   ("lem:A", ``Nagamochi1992.lemmaA),
   ("lem:A, other form", ``Nagamochi1992.lemmaA_of_connected)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/Nagamochi1992/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``Nagamochi1992Challenge.equation2_1,
   ``Nagamochi1992Challenge.maxFlow_eq_minCut,
   ``Nagamochi1992Challenge.runs_unique,
   ``Nagamochi1992Challenge.exists_isContractionSequence,
   ``Nagamochi1992Challenge.lemma4_2,
   ``Nagamochi1992Challenge.theorem4_1,
   ``Nagamochi1992Challenge.corollary4_1_1,
   ``Nagamochi1992Challenge.corollary4_1_2,
   ``Nagamochi1992Challenge.lemma5_1_1,
   ``Nagamochi1992Challenge.lemma5_1_2,
   ``Nagamochi1992Challenge.exists_isNetworkContractionSequence,
   ``Nagamochi1992Challenge.lemma5_3,
   ``Nagamochi1992Challenge.theorem5_1,
   ``Nagamochi1992Challenge.corollary5_1]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `Nagamochi1992` (`External/`, the
paper's library and the Solution), but not the Challenge, or of a library that this repository
requires beyond Mathlib and CSLib. -/
meta def isLibraryModule (m : Name) : Bool :=
  m != `Nagamochi1992.Challenge &&
    [`Nagamochi1992, `NetworkScience, `NetSciGraphTheory, `CslibFrontier].any (·.isPrefixOf m)

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
