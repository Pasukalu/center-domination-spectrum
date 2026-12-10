# Can AI discover new mathematics?

[![Pasukalu AI Research Lab — research preview](docs/banner.svg)](https://github.com/Pasukalu/center-domination-spectrum/releases/tag/v0.9.1)

[English](README.md) · [简体中文](README.zh-CN.md) · [Research preview v0.9.1](https://github.com/Pasukalu/center-domination-spectrum/releases/tag/v0.9.1) · [Reviewer packet](verification/expert-review-packet.md)

**An open experiment in AI-assisted mathematical discovery, with reproducible Lean 4 checks.** We investigate two graph theory conjectures announced in 2007, establish the strict mean-center-distance bound corresponding to no. 268, and study exact spectra and constrained center realizations. No. 269 remains partially resolved. Originality remains under review; 84 audited declarations are not 84 original theorems.

### Try the Graph Center Explorer

The dependency-free [interactive site source](docs/) lets you generate exact spectrum examples or toggle edges in a custom graph, computing shortest paths, the center and the minimum total dominating set independently of Lean. To run it locally: `python -m http.server 8000 --directory docs` and open `http://localhost:8000`. Public GitHub Pages deployment requires enabling the Actions source under Settings → Pages. [Explorer tests](tests/explorer.test.mjs) run in CI; do not mistake a finite experiment for a proof.

### Research paper: Distances between central vertices in graphs with small total domination number

> **The Phase IV attribution revision is available as alphaXiv v2 and GitHub research preview v0.9.1.** [CI #120](https://github.com/Pasukalu/center-domination-spectrum/actions/runs/45871760984) passed all three jobs, including 84 audited declaration dependencies and independent fresh kernel replay. This is a proof-verification result, not a guarantee of academic priority or publication readiness. See [independent audit](verification/phase2-independent-audit-2026-11-26.md) and [Phase III verification record](verification/phase3-preview.md).

[alphaXiv v2](https://www.alphaxiv.org/abs/2611.central-vertex-distances-total-domination) · [DOI 10.83249/29wm-tm29](https://doi.org/10.83249/29wm-tm29) · [Current revised manuscript PDF](paper/main.pdf) · [Frozen v0.9.0 release PDF](https://github.com/Pasukalu/center-domination-spectrum/releases/download/v0.9.0/main.pdf) · [SHA-256 manifest](paper/main.pdf.sha256) · [Phase IV PDF archive run](https://github.com/Pasukalu/center-domination-spectrum/actions/runs/45878046555) · [LaTeX source](paper/main.tex) · [Selection and priority audit](research/selection-and-priority.md) · [Proof review](verification/proof-review.md) · [Research checks](https://github.com/Pasukalu/center-domination-spectrum/actions/workflows/research.yml)

Let *C* be the vertices of minimum eccentricity in a finite connected simple graph, and let `mean(C)` average their ambient distances over distinct unordered pairs. The manuscript uses zero for a singleton center. A dominating edge is an edge whose endpoints together supply a neighbor to every vertex.

| Question | Result |
| --- | --- |
| Written on the Wall II, no. 268 | The mean is strictly smaller than the minimum size of a total dominating set. This gives the proposed floor inequality. The unconditional `claim268` theorem passed Lean verification in CI #82. |
| Which graphs occur as an induced center when the total domination number is two? | A finite graph with at least two vertices occurs exactly when it contains a dominating edge. Every specified dominating edge is preserved in an explicit realization with four additional vertices, radius two and diameter three. |
| When are four added vertices necessary? | If both ends of the specified dominating edge have pendant neighbors, exactly four vertices are necessary. For every double star with both sides nonempty, the unconstrained minimum is two and the edge-preserving minimum is four. |
| What is the minimum number of added vertices with a fixed dominating edge? | It is 0, 2 or 4. For a non-self-centered graph, two additions suffice exactly when there is a partition into two ordinary dominating sets separating the marked endpoints and keeping all distance-three pairs together. The two-vertex criterion and three-to-two reduction passed Lean verification in Phase II. The integrated cardinality-minimum theorem passed Phase III CI #48. |
| Which means occur for exactly *m* central vertices and total domination number two? | For *m* ≥ 2, set *M* = binom(*m*, 2). The attainable values are 2 − *j*/*M* for every integer *j* from *m* − 1 through *M*. The sharp maximum is 2 − 2/*m*. Every value has a realization with only two noncentral vertices. |
| Written on the Wall II, no. 269 | The ceiling inequality holds for odd total domination number and in the four-cycle-free case of total domination number two. Even values of at least four remain open here. |

The catalogue search and follow-up priority audit cover eight sources. The 2007 radius bound and the classical unconstrained center extension are prior work. The exact spectrum, specified-edge realization and sharp four-vertex lower bound are candidates for originality. The manuscript is an AI-generated research preprint.

## Phase IV review material

- [Independent mathematical reviewer packet](verification/expert-review-packet.md): statement-to-Lean map, eight targeted review questions, response form, and verification scope.
- [Priority review](verification/phase4-priority-review-2026-11-27.md): source attribution, related literature and unresolved novelty questions.
- [Journal and AI policy review](research/journal-and-ai-policy-review.md): five candidate venues and required human contribution/accountability checks.

These documents request independent review; no human review, authorship approval or publication submission is claimed.

## Formal coverage

`CenterRealization.lean` states and proves both directions of the induced-center characterization. The file also proves the advertised radius and diameter of the construction. `CenterObstruction.lean` proves the four-vertex lower bound and counts exactly four noncentral vertices in the matching construction. `CenterDomination.lean` gives the bridge to Mathlib shortest-path distances. `CenterCounts.lean` proves the pair-sum identity and a strict-average lemma. `CenterFan.lean` verifies the centers, domination and distances in the spectrum construction. The odd-cardinality strengthening and integrated partial no. 269 passed [CI #87](https://github.com/Pasukalu/center-domination-spectrum/actions/runs/45864787755), including 65 audited dependencies and fresh kernel replay. Actual center-pair counting, the mean-edge formula, spectrum attainment, the extremal tree characterization and the proper-center order lower bound passed [CI #114](https://github.com/Pasukalu/center-domination-spectrum/actions/runs/45869576150). `spectrum_exact` states the exact attainable rational means, `spectrum_max_iff_tree` identifies equality, `spectrum_attainment` supplies an ambient graph of order m+2, and `proper_center_order_bound` proves that this order is minimal when the center is proper. All 84 named dependency closures use only the standard allowed axioms; the full import graph was replayed from a fresh environment. The marked two-vertex equivalence and three-to-two reduction passed Phase II CI. Phase III adds the exact outside-cardinality predicate `MarkedAppendage`, the least-cardinality predicate `MarkedMinimum`, and the integrated `marked_minimum_classification`; these seven declarations passed [Phase III CI #48](https://github.com/Pasukalu/center-domination-spectrum/actions/runs/45856994349), including all 42 audited closures and fresh kernel replay. The later no-four-cycle ceiling proof and the spanning-midpoint transfer lemmas passed [Phase III CI #59](https://github.com/Pasukalu/center-domination-spectrum/actions/runs/45858117974), with 50 audited dependency closures and fresh kernel replay. The finite-induction spine construction, tree midpoint theorem, and unconditional `CenterDomination.claim268` passed [CI #82](https://github.com/Pasukalu/center-domination-spectrum/actions/runs/45863839856): 1,187 successful build jobs, 62 audited dependency closures, and fresh kernel replay. This proves the actual rational strict inequality for every total dominating set of every finite connected graph, using a parity-sensitive spine rather than the paper's sharper component-count lemma. The latter lemma is not separately machine checked.

A Lean 4.28.1 web session accepted the five source files assembled into one input and reported the dependencies of 18 declarations. [Session record](verification/lean-web.txt). The separate CI workflow builds the original module boundaries, checks each dependency list and runs Lean's independent kernel replay from an empty environment. Its job log gives the status for each commit. The baseline [CI run](https://github.com/Pasukalu/center-domination-spectrum/actions/runs/45851727702) completed with 18 checked declaration dependencies and a fresh kernel replay. The [Phase II final CI run](https://github.com/Pasukalu/center-domination-spectrum/actions/runs/45853532994) completed with all 35 audited declaration dependencies, a successful 944-job Lake build, fresh kernel replay, manuscript and experiments. The historical [formal coverage report](verification/formal-coverage-round2.md) maps the earlier gaps. [Phase III coverage](verification/phase3-preview.md) records the new declarations separately.

## Reproduce

With Elan, Python 3.10 or newer, Node.js, and an internet connection for the pinned Mathlib cache, run these commands from the repository root.

```sh
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Metric Mathlib.Combinatorics.SimpleGraph.Acyclic Mathlib.Tactic.DeriveFintype Mathlib.Algebra.Order.Field.Rat Mathlib.Algebra.Order.BigOperators.Group.Finset
python3 scripts/verify_lean.py
python3 experiments/enumerate_graphs.py --out reproduced.json
python3 -c "import json; assert json.load(open('reproduced.json')) == json.load(open('experiments/results.json'))"
python3 experiments/independent_check.py
python3 experiments/check_appendages.py
node experiments/check_marked_classification.js
node experiments/check_spanning_spine.js
```

The first enumerator uses integers and rational numbers. It checks 27,475 connected labelled graphs on two through six vertices, plus 240 seeded larger graphs, 833 instances of the spectrum construction and 238 specified-edge extensions. The independent checker computes distances with Floyd–Warshall and enumerates spanning trees using Prüfer words on up to five vertices. A third script examines all 32,768 labelled extensions of the four-vertex path by three vertices. Twelve have the required center and none preserves its dominating edge. With two new vertices, exactly two of the 512 labelled extensions have the required center and neither preserves the edge.

The new dependency-free Node.js check independently enumerates all 238 labelled graphs of orders 2–5 with fixed dominating edge 0–1. Counts for minima 0/2/4 are 48/170/20. For all 190 non-self-centered cases it compares the partition criterion with exhaustive two-vertex realizability; all 17 non-self-centered cases of orders 2–4 also have exhaustive three-vertex searches, with no three-only example. Four follows from the construction and classification proof, not a four-vertex exhaustive search. See [the follow-up audit](verification/marked-classification-audit.md).

The constructive spanning-spine checker executes Lemma 2.1 on 100,365 total dominating set certificates across 27,475 connected labelled graphs: all total dominating sets for orders 2–5 and all minimum total dominating sets for order 6. It verifies the constructed tree's edge count, diameter and midpoint conditions. The implementation was executed before commit; the saved Node script is now included in CI. This finite experiment does not formalize the universal construction.

Verify the archived PDF from the repository root with `sha256sum -c paper/main.pdf.sha256`.

Compile the manuscript with TeX Live's `pdflatex`, the Latin Modern fonts and the packages declared in its preamble.

```sh
cd paper
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

For the candidate-by-candidate record, the seven score columns and the five preliminary explorations, see [the 41-row table](research/candidates.csv) and [research notes](research/selection-and-priority.md). See [LICENSE](LICENSE) for the terms of reuse.

