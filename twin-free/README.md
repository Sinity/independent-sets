# Maximal independent sets and vertex covers in twin-free graphs

> This paper is now part of [*Maximal independent sets in twin-free graphs*](../twin-free-graphs/README.md), as Theorems 1.4 and 1.5. This page, the PDF and the Lean proofs stay as they were.

Sinity · 28 December 2026 · Research preprint

[Paper](twin-free.pdf) · [LaTeX source](twin-free.tex) · [Exact examples](check.py)

How many vertices do you need to touch every edge if you know how many maximal independent sets there are? Suppose distinct vertices have distinct open neighbourhoods. With $k$ maximal independent sets the largest possible minimum vertex cover has order $2^{k/2}$. The proof counts matching edges between two independent sets, reserving one coordinate per local maximal independent set.

This determines the growth rate in [Cambie and Wagner, Question 24](https://arxiv.org/pdf/2211.04357v2#page=15) and disproves both suggested bounds. The exact maximum remains open here.

For their [Question 23](https://arxiv.org/pdf/2211.04357v2#page=14), the paper also treats four graph classes.

| Class, always twin-free | Result |
| --- | --- |
| Fixed $r\ge2$ colours | Minimum $k$ on $n$ vertices has order $n^{1/(r-1)}$. Cambie and Wagner already give sharper results for two colours. |
| Incomparability graphs | Maximum order $3k-3$ for $k\ge2$, with equality described by two binary trees. |
| Disjointness graphs of axis-parallel boxes in fixed dimension $b$ | Minimum $k$ has order $n^{1/(2b)}$. |
| Cartesian products of connected factors of order $m$ each | Minimum $k$ grows exponentially in $m$. |

[Lean](lean/Twin.lean) proves the order of growth in Question 24. The results on Question 23 have written proofs. Run `bash check.sh` here with Python 3 to enumerate the six examples on the last page. The program enumerates maximal cliques of the complement by the Bron–Kerbosch recursion and checks twin-freeness, independence and maximality. These examples illustrate the proofs. To build the PDF, run `pdflatex -halt-on-error twin-free.tex` three times with TeX Live.

OpenAI Codex agents developed the proofs, code and text under Sinity’s direction and performed a separate proof review. No independent human review or claim of priority. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) for the text and [Apache 2.0](../LICENSE) for the code.

## Vertex covers in Lean

For each k ≥ 4, `lower` constructs a finite twin-free graph with exactly k maximal independent sets whose minimum cover has size at least 2^(⌊k/2⌋ − 1). In the other direction `sharp` gives a cover of size at most 2306 · 2^⌊k/2⌋ in every finite twin-free graph with k maximal independent sets. These constants suffice for the order of growth. The theorem `sixty` gives the 60-vertex example with k = 15 and minimum cover 44.

From the repository root run `lake exe cache get` and `lake env bash twin-free/lean/check.sh`. AI agents developed and checked this supplement under Sinity’s direction. No independent human review is claimed.
