# Extending independent sets of a fixed size in graphs of maximum degree nine

> This paper is now part of [*Extending independent sets of a fixed size through maximum degree nine*](../fixed-size-through-nine/README.md), which has better numbers. This page, the PDF and the Lean proofs stay as they were.

Sinity · Research preprint · 28 December 2026

[Paper](fixed-size-nine.pdf) · [LaTeX](fixed-size-nine.tex) · [Theorem in Lean](lean/FixedNine/Main.lean) · [Exact certificate](check.py) · [Earlier degree-eight paper and Lean proofs](../fixed-size/)

Suppose a finite simple graph has maximum degree at most nine and each degree d occurs a multiple of d+1 times. Compare it with the disjoint union of cliques with the same degree sequence. If their independent k-set counts are aₖ and bₖ respectively, then

$$a_{k+1}b_k \ge a_k b_{k+1}\qquad(k\ge0)$$

whenever the graph has at least **54,189 vertices**, or at least **2,136 vertices in noncomplete components**. Lean proves both. The written proof in the paper has weaker numbers: 750,000,000 vertices in noncomplete components, or a sufficiently large total order with no explicit cutoff. The question for smaller graphs remains open.

## What Lean proves

| Statement, for maximum degree at most nine | Declaration in `FixedSize` |
| --- | --- |
| Every k, at least 54,189 vertices | `fixed_size_nine` in [Main](lean/FixedNine/Main.lean) |
| Every k, at least 2,136 vertices in noncomplete components | `fixed_size_nine_of_noncomplete` in [Main](lean/FixedNine/Main.lean) |
| Every k ≥ 100 and every order, no complete component | `fixed_size_nine_of_rank` in [Main](lean/FixedNine/Main.lean) |
| Any maximum degree Δ, for k small against W = n/(Δ+1): 2k + 2 ≤ W and W − 1 ≤ (W − 2k − 1)² | `fixed_size_of_low_rank` in [Main](lean/FixedNine/Main.lean) |

The first two rows contain Theorem 1 of the paper. The Lean proof also counts circuits in both directions and prices pairs and triples separately. For low ranks and complete components it uses other arguments. It does not check the written proof step by step, nor the Python certificate.

[AuditNine.lean](lean/AuditNine.lean) states the same results again with Mathlib notions only. It also shows that bₖ counts the independent sets when all components are complete.

The files import the [degree-eight proofs](../fixed-size/FixedSize). With the dependencies from the [main page](../README.md#reproduction), run this in the repository root. It compiles everything in a fresh temporary directory and accepts only the axioms `propext`, `Classical.choice` and `Quot.sound` in 16 reports.

```sh
lake env bash fixed-size-nine/lean/check.sh
```

## The written proof

It combines separate prices for pair cycles and triple circuits, a random inverse in both directions and correlated choices at conflicts. The paper includes the rank reductions and padding proof from the degree-eight paper. Only the eventual result uses the strict mean theorem of [OpenAI Codex and Davis](https://itsdavis.com/solved-conjectures/results/davies-kang-occupancy/). The fixed-size question comes from [Davies, Sandhu and Tan](https://arxiv.org/pdf/2505.13396v2#page=6).

Run `./check.sh` (Python 3.10+, standard library). It checks 22,810 cases including 35 thinning cases using integers and fractions. The least local surplus per excess hit is 2479/2100000. This verifies the local arithmetic only. Build the paper with three runs of `pdflatex fixed-size-nine.tex`.

AI systems developed and reviewed the argument, text and code under Sinity’s direction. A second AI session compiled the Lean files again from source and compared the statements with the definitions in the paper. It did not read the Lean proofs line by line. No independent human review or claim of priority. Text [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), code [Apache 2.0](../LICENSE).
