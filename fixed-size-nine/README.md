# Extending independent sets of a fixed size in graphs of maximum degree nine

Sinity · Research preprint · 28 December 2026

[Paper](fixed-size-nine.pdf) · [LaTeX](fixed-size-nine.tex) · [Exact certificate](check.py) · [Earlier degree-eight paper and Lean proofs](../fixed-size/)

Suppose a finite simple graph has maximum degree at most nine and each degree d occurs a multiple of d+1 times. Compare it with the disjoint union of cliques with the same degree sequence. If their independent k-set counts are aₖ and bₖ respectively, then

$$a_{k+1}b_k \ge a_k b_{k+1}\qquad(k\ge0)$$

whenever at least **750,000,000 vertices belong to noncomplete components**. The comparison also holds for all sufficiently large total orders, with no explicit cutoff. The general question at smaller orders remains open.

The proof combines separate prices for pair cycles and triple circuits, a random inverse in both directions and correlated choices at conflicts. The paper includes the rank reductions and padding proof from the degree-eight paper. Only the eventual result uses the strict mean theorem of [OpenAI Codex and Davis](https://itsdavis.com/solved-conjectures/results/davies-kang-occupancy/). The fixed-size question comes from [Davies, Sandhu and Tan](https://arxiv.org/pdf/2505.13396v2#page=6).

Run `./check.sh` (Python 3.10+, standard library). It checks 22,810 cases including 35 thinning cases using integers and fractions. The least local surplus per excess hit is 2479/2100000. This verifies the local arithmetic only. The combinatorial argument is written and the earlier Lean proofs do not cover degree nine. Build the paper with two runs of `pdflatex fixed-size-nine.tex`.

AI systems developed and reviewed the argument, text and code under Sinity’s direction. No independent human review or claim of priority. Text [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), code [Apache 2.0](../LICENSE).
