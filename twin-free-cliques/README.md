# Maximal independent sets in twin-free graphs with small cliques

> This paper is now part of [*Maximal independent sets in twin-free graphs*](../twin-free-graphs/README.md), as Theorems 1.1 to 1.3. This page, the PDF and the Lean proofs stay as they were.

Sinity · 28 December 2026 · Research preprint

[Paper](twin-free-cliques.pdf) · [LaTeX source](twin-free-cliques.tex) · [Finite checks](check.py) · [Conjecture 15 in Lean](Trace.lean) · [Reductions for Theorem 3 in Lean](Clique.lean)

How few maximal independent sets can a graph have if no two vertices have the same neighbours? For triangle-free graphs on *n* vertices without isolated vertices the answer is at least ⌈*n*/2⌉ + 1, and equality at even *n* forces the graph to be bipartite. This is [Conjecture 15 of Cambie and Wagner](https://arxiv.org/pdf/2211.04357v2). If only four-cliques are forbidden, the logarithm of the minimum has order √(log *n*) · log log *n*.

## What Lean proves

| Paper | Lean | Status |
| --- | --- | --- |
| Lemma 1, both bounds for the traces | `CW15.Graph.lemma1` in [Trace.lean](Trace.lean) | proved |
| Theorem 2 (Conjecture 15), both parts | `CW15.Graph.theorem2` | proved, no hypotheses beyond those in the paper |
| At least ⌊*n*/2⌋ + 1 if one isolated vertex is allowed | `CW15.Graph.allowingIsolates` | proved |
| Theorem 3, lower bound | `Clique4.lowerScale` in [Clique.lean](Clique.lean) | conditional on `DegreeInput` |
| Theorem 3, upper bound | `Clique4.upperScale` | proved for a given triangle-free graph with few independent sets |
| Theorems 5 and 6, Lemma 4 | none | written proofs |

`CW15.Graph.maximal_iff` shows that the count in Theorem 2 is the number of inclusion-maximal independent sets. The Lean proof of Lemma 1 uses parities in place of the rank argument (1).

**Theorem 3 is not fully formalized.** `DegreeInput` is an assumption of `lowerScale`: a triangle-free graph with at most *m* independent sets and neighbourhoods with at most *m* subsets has at most *B* vertices. The paper takes this estimate from Davies, Jenssen, Perkins and Roberts. The upper bound starts from a triangle-free graph with few independent sets, which the paper takes from Cooper, Dutta and Mubayi. Lean states both bounds with integer logarithms and explicit constants. Passing from them to the order of the minimum is done by hand.

## Checking it

```sh
bash check.sh
python3 check.py
```

The first command needs Lean 4.37.1 on the path and no other library. It accepts only the axioms `propext`, `Classical.choice` and `Quot.sound` in 16 reports for `Trace.lean` and 24 for `Clique.lean`. The second one tests small examples and intermediate identities. To build the paper, run pdfLaTeX three times (TeX Live 2025).

AI systems developed the proofs, code and text under Sinity's direction. A second AI session compiled both Lean files again, repaired an error in the proof of `Clique4.rankInput` and compared the statements of Theorems 2 and 3 with the paper. No human has reviewed them. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) for the text and [Apache 2.0](../LICENSE) for the code.
