# Extending independent sets of a fixed size

> This paper is now part of [*Extending independent sets of a fixed size through maximum degree nine*](../fixed-size-through-nine/README.md). This page, the PDF and the Lean proofs stay as they were.

**Sinity · 27 December 2026 · Research preprint**

[Paper (PDF)](fixed-size.pdf) · [LaTeX](fixed-size.tex) · [Theorem in Lean](FixedSize/Main.lean) · [Scalar check](check_scalars.py) · [Exchange tests](check_exchange.py) · [Weight tests](check_weights.py)

Let $a_k$ count the independent $k$-sets of a finite graph in which, for every $d$, the number of vertices of degree $d$ is divisible by $d+1$. Let $b_k$ count them in the disjoint union of complete graphs with the same degree sequence. [Davies, Sandhu and Tan](https://arxiv.org/pdf/2505.13396v2#page=6) call it plausible that

$$a_{k+1}b_k\ \ge\ a_kb_{k+1}\qquad\text{for every }k.$$

In words, a uniformly random independent $k$-set of the graph has on average at least as many one-vertex extensions as one of the union of complete graphs.

**Theorem 1.** This holds at every $k$ for all sufficiently large graphs of maximum degree at most eight. It also holds whenever the components that are not complete graphs have at least $5\cdot10^9$ vertices in total. The first threshold is not explicit.

**Theorem 2.** This holds at every $k$, and for graphs of every order, if the vertices outside the complete components have at most two different closed degrees $s\le s'\le2s$. The closed degree is the degree plus one. For example, all degrees may be 3 or 6.

Small graphs with three or more degrees, two degrees that are further apart, and large graphs of maximum degree above eight remain open here.

## Lean

Both theorems are verified in Lean 4 with Mathlib. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

| Statement | Declaration in `FixedSize` |
| --- | --- |
| All sufficiently large graphs of maximum degree at most eight | `fixed_size` in [Main](FixedSize/Main.lean) |
| At least $5\cdot10^9$ vertices in components that are not complete | `fixed_size_of_large_noncomplete` in [Main](FixedSize/Main.lean) |
| Any order and any maximum degree $\Delta$, for $4(k-1)(\Delta+1)\le n$ | `fixed_size_of_small_rank` in [Main](FixedSize/Main.lean) |
| Two closed degrees $s\le s'\le2s$ outside the complete components, any order | `two_degrees` in [TwoDegrees](FixedSize/TwoDegrees.lean) |
| Example: $N$ disjoint three-vertex paths, $3\mid N$, with the explicit polynomial $(1+2t)^N(1+3t)^{N/3}$ | `threePaths_fixed_size` in [Examples](FixedSize/Examples.lean) |

The proofs are organized as follows.

| Step | File |
| --- | --- |
| Small $k$, by a recurrence | [LowRank](FixedSize/LowRank.lean) |
| Reduction to vertices with at least two selected neighbors | [Paths](FixedSize/Paths.lean), [Bench](FixedSize/Bench.lean), [Reduce](FixedSize/Reduce.lean) |
| Circuits of a hypergraph and their decoding. These two files do not mention graphs of bounded degree and can be reused. | [Circuits](FixedSize/Circuits.lean), [Decode](FixedSize/Decode.lean) |
| Exchanges between independent sets of the same size | [Exchange](FixedSize/Exchange.lean) |
| The inequality for closed degrees at most nine | [Overlap](FixedSize/Overlap.lean), with rational arithmetic in [ScalarData](FixedSize/ScalarData.lean) and [Scalars](FixedSize/Scalars.lean) |
| Complete components and the limit of many of them | [Peel](FixedSize/Peel.lean), [Padding](FixedSize/Padding.lean), [Core](FixedSize/Core.lean) |
| Two degrees: weights | [Weights](FixedSize/Weights.lean), [Levels](FixedSize/Levels.lean), [Costs](FixedSize/Costs.lean) |
| Two degrees: exchanges and the final balance | [Pairs](FixedSize/Pairs.lean), [Transfer](FixedSize/Transfer.lean), [TwoDegrees](FixedSize/TwoDegrees.lean) |

With the dependencies from the [main page](../README.md#reproduction), run this in the repository root. It compiles all files that are needed in a fresh temporary directory and checks the axioms.

```sh
lake env bash fixed-size/check.sh
```

## Independent programs

[check_scalars.py](check_scalars.py) checks the inequalities between rational functions with 88,323 exact comparisons. [check_exchange.py](check_exchange.py) tests the exchanges, circuits and multiplicities on 260 random graphs. [check_weights.py](check_weights.py) tests the weights for two degrees in 5796 cases. None of them is needed for the Lean proofs. They use only the Python standard library, and the second takes about half a minute.

```sh
python3 -I -B fixed-size/check_scalars.py
python3 -I -B fixed-size/check_exchange.py
python3 -I -B fixed-size/check_weights.py
```

The text of the paper has had no independent human review.

## Prior work and provenance

The question is due to Davies, Sandhu and Tan. The regular case follows from [Cutler and Radcliffe, Lemma 2.2](https://arxiv.org/pdf/1306.1803v1#page=4). One step uses the strict comparison of mean sizes proved, also in Lean, by [OpenAI Codex and Cinna Davis](https://itsdavis.com/solved-conjectures/results/davies-kang-occupancy/). A search on 27 December 2026 found no earlier proof of the mixed-degree case, which is not a claim of priority.

AI systems developed the argument, programs and text under Sinity's direction. Text is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under [Apache 2.0](../LICENSE).
