# Maximal independent sets in twin-free graphs

**Sinity · 28 December 2026 · Research preprint**

[Paper (PDF)](twin-free-graphs.pdf) · [LaTeX](twin-free-graphs.tex) · [Programs](programs/) · Lean: [Conjecture 15](../twin-free-cliques/Trace.lean), [vertex covers](../twin-free/lean/Twin.lean), [graphs without a four-clique](../twin-free-cliques/Clique.lean)

How few maximal independent sets can a graph have if no two vertices have the same neighbours? The questions and Conjecture 15 are from [Cambie and Wagner](https://arxiv.org/pdf/2211.04357v2).

- **Triangle-free graphs** (Theorem 1.1). With $n$ vertices, none of them isolated, there are at least $\lceil n/2\rceil+1$. For even $n$ equality forces the graph to be bipartite. This is Conjecture 15.
- **Small cliques** (Theorem 1.2). For graphs without a four-clique, and for graphs without a five-clique, the paper finds the order of the logarithm of the minimum. The second case uses recent preprints on Ramsey numbers.
- **Other classes** (Theorem 1.4). Graphs with a fixed number of colours, disjoint boxes, posets and Cartesian products.
- **Vertex covers** (Theorem 1.5). A twin-free graph with $k$ maximal independent sets may need about $2^{k/2}$ vertices to touch every edge, but not more. This gives the growth rate asked for in Question 24.

This paper replaces two earlier ones: [vertex covers and four classes](../twin-free/), now Theorems 1.4 and 1.5, and [small cliques](../twin-free-cliques/), now Theorems 1.1 to 1.3. Their folders stay, since they contain the Lean proofs.

## What is proved in Lean

| Paper | Declaration | Scope |
| --- | --- | --- |
| Theorem 1.1, both parts | `CW15.Graph.theorem2` | complete |
| Theorem 1.5, both bounds | `Twin.lower`, `Twin.sharp`, `Twin.beyondQuadratic`, `Twin.sixty` | complete |
| Theorem 1.2 without four-cliques | `Clique4.lowerScale`, `Clique4.upperScale` | conditional: two published estimates are hypotheses, and the last step to the order of the minimum is written |

**Written proofs, not in Lean:** the other cases of Theorem 1.2, and Theorems 1.3 and 1.4.

A separate AI session of the same model family read the paper, tested the statements with programs of its own and ran both Lean scripts on clean copies. It read the Lean statements, not every Lean proof line by line. There was no human review, and we make no claim of priority.

## Reproduce

From the root of the repository:

```sh
lake exe cache get
lake env bash twin-free/lean/check.sh          # Twin.lean, 8 reports
bash twin-free-cliques/check.sh                # Trace.lean and Clique.lean, 16 and 24 reports, no Mathlib
python3 -I -B twin-free-graphs/programs/examples.py
python3 -I -B twin-free-graphs/programs/traces.py
```

The two programs test examples and small cases. No proof depends on them. To typeset the paper, run `pdflatex twin-free-graphs.tex` three times in this folder.

AI systems developed the proofs, code and text under Sinity's direction. Text is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under [Apache 2.0](../LICENSE).
