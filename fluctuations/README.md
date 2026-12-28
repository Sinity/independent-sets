# Fluctuations of random independent sets and matchings

**Sinity · 28 December 2026 · Research preprint**

[Paper (PDF)](fluctuations.pdf) · [LaTeX](fluctuations.tex) · [Programs](programs) · [Lean for claws](lean/Scores) · [Lean for activity rays](lean/LogRay.lean)

Give each vertex $v$ of a finite graph an activity $x_v\ge0$ and draw an independent set $I$ with probability proportional to the product of its activities. Let $H_v$ be one plus the sum of the activities of $v$ and its neighbours.

1. **Steps of equal size.** If inserting a vertex always moves a statistic $f$ by at least one, in a direction that belongs to the vertex, then $\operatorname{Var}f(I)\ge\sum_v x_v/H_v^2$. All cases of equality are known.
2. **Steps of different sizes.** With $g_v^2$ in the numerators the bound still holds if the largest $g_v^2$ is at most twice the smallest. The number two cannot be raised.
3. **All scores.** For sums of arbitrary real vertex scores the bound holds exactly on the graphs without an induced claw $K_{1,3}$. With a corrected denominator it holds on every graph.
4. **Matchings.** Random matchings are a special case. If all perfect matchings have the same score, matchings with one edge less miss it by a definite amount on average.

## This paper replaces three

| Earlier paper | Now |
| --- | --- |
| *A degree-sequence lower bound for hard-core variance*, [PDF](../variance.pdf) | Corollary 1.2, Sections 2 and 8, Appendices B and C |
| *Variance bounds for statistics of a random independent set*, [PDF](../statistics/statistics.pdf) | Theorems 1.1, 1.5 and 1.8, Section 10. Its open question on the critical ratio is answered by Theorem 1.4 |
| *Score deficits of near-perfect matchings*, [PDF](../matching-scores/matching-scores.pdf) | Theorem 1.7 and Section 9 |

## What is proved in Lean

Section 12 of the paper lists every declaration and its scope. In short:

- **Lean:** steps of equal size, claw-free graphs, the corrected bound for all graphs, the size, the mean, the partition function and the two largest sizes, with their cases of equality. Also the diagonal lower bound for the covariance matrix (Theorem 1.8). The files in [`lean/`](lean) are new with this paper. All others are in the [main project](../README.md) and in [`statistics`](../statistics).
- **Written proof with an integer interval computation:** the exact ratio two (Theorems 1.4 and 5.1). The computation is [`pair.py`](programs/pair.py).
- **Written proof:** the score deficits of matchings (Theorem 1.7), and for general $f$ the second bound of Proposition 2.2 with its matrix form.

A separate AI session of the same model family read the proofs, compared the Lean statements with the text, rebuilt the Lean files from source and repeated the interval computation with a program of its own. There was no human review, and we make no claim of priority.

## Reproduce

From the root of the repository:

```sh
lake exe cache get
lake build IndependentSets Statistics
bash fluctuations/lean/check_scores.sh .          # Theorem 1.6 and Example 7.2
lake env lean fluctuations/lean/LogRay.lean       # Theorem 8.2, prints axiom reports
python3 -I -B fluctuations/programs/pair.py       # needed by a proof, a few seconds
```

The other programs in [`programs`](programs) test the statements on small graphs in exact arithmetic. [`replay.py`](programs/replay.py) repeats the interval computation on another grid. No proof depends on them. All use the Python standard library only. To typeset the paper, run `pdflatex fluctuations.tex` three times in this folder.

## Provenance

The test function, the comparison of squares and the ordering of a minimal counterexample are due to [OpenAI Codex and Cinna Davis](https://itsdavis.com/solved-conjectures/results/davies-kang-occupancy/). The [MIT notice](../LICENSE.upstream) applies to that material. AI systems developed the other arguments, the formal proofs, the programs and the text under Sinity's direction. Original code is under [Apache 2.0](../LICENSE) and text under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
