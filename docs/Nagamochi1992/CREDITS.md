# Credits

How this formalization was made, from the run log and the session transcripts.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of the paper.
- Formalization: Claude Code 2.1.354, in the VS Code extension, in one session. The model of the main session and of the
  sub-agents was Claude Opus 5.6 (`claude-opus-5-6`).
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, version 4.8.2, with the
  conventions of the collection. The choices that they leave open were made without questions to the maintainer: every
  result that the proofs cite is proved, the running times are theorems about programs of a machine defined here, and
  each statement that fails as printed is stated in the closest correct form.
- Review: no person has reviewed the proofs. Sub-agents other than the writers, all Claude Opus 5.6, checked the
  statements against the scan, compared the proofs and the programs with the paper's arguments, and checked the report,
  with its findings and its account of the literature, against the scan and the sources.

## First formalization (2026-12-23)

How it was made:

- The main session read the scan of the paper, which has no TeX source, wrote the inventory of its claims and of the
  results that it cites, the definitions, the machine and its program logic, and the statements, with the Challenge. A
  sub-agent compared the statements with the scan while the first proofs were written, and its corrections were applied.
- Sub-agents proved the graph theory in parallel: Sections 2 and 4, Section 3 with the results of [8], the networks with
  the maximum flows and MINCUT, and CAPFOREST with Lemma 5.1 and Lemma A.
- Others wrote the proofs of the programs: the lists of edges and FOREST, the priority queue, CAPFOREST, TESTEC and
  MINCUT, the preparation of the input, the merging of parallel edges, and from them the running times. The main session
  checked the programs on random graphs with an interpreter before the proofs, and proved the figures.
- A sub-agent compared the proofs of the graph theory with the paper's, and another the programs, the running times and
  the priority queue, with an interpreter of its own. Their findings led to a reduction of Lemma 5.1 (2) to a connected
  graph that follows the paper, to the bound `O(|E|)` for the merging, and to corrections of docstrings.
- The main session ran the audit of the axioms, the route check and Comparator, and wrote the report, the README and the
  metadata of the submission.
- A sub-agent searched the literature. Two others checked the report and the README: one the findings, the readings and
  the departures against the scan and the Lean code, the other the account of the literature against the sources.

Figures, from the start (2026-12-23 09:17 PST) to the commit that completes [`REPORT.md`](REPORT.md) (2026-12-23 10:48
PST):

- Elapsed time: 1.5 h.
- Sub-agents: 17, at most 7 at once, with 2.9 h of work in all; two of them were resumed, for three further tasks.

| | Tool calls | Output tokens | Input tokens | Cache reads |
| --- | --- | --- | --- | --- |
| Main session | 380 | 0.50 M | 2.02 M | 48 M |
| Sub-agents | 806 | 1.14 M | 4.65 M | 69 M |

- Model calls: Claude Opus 5.6, 213 by the main session and 439 by sub-agents.

The figures come from the transcript of the session (`session_stats.py` of the skill). They leave out what came after
that commit: these credits, the metadata of the submission and the last checks.
